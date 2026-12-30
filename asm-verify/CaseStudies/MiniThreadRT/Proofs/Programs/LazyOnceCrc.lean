/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Spec.Top
import CaseStudies.MiniThreadRT.Generated.MtAtoms
import CaseStudies.MiniThreadRT.Generated.LazyOnceCrcAtoms
import CaseStudies.MiniThreadRT.Generated.LazyOnceCrcPlacement
import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
import CaseStudies.MiniThreadRT.Proofs.Runtime.Impl
import CaseStudies.MiniThreadRT.Proofs.Programs.LazyOnceCrcHelpers
import CaseStudies.MiniThreadRT.Proofs.Programs.LazyOnceCrcCrc
import CaseStudies.MiniThreadRT.Proofs.Programs.LazyOnceCrcWorker
import CaseStudies.MiniThreadRT.Proofs.Programs.LazyOnceCrcMainLoops
import CaseStudies.MiniThreadRT.Proofs.Programs.LazyOnceCrcMain
import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Arm64.Concurrent.Lib.SeqLift
import ProofLib.Arm64.Concurrent.Lib.Steps
import ProofLib.Arm64.Concurrent.Lib.ElfBridge
import ProofLib.Core.Process.FastElfCore
import ProofLib.Core.Process.ElfInitCore
import Iris.BI.DerivedLaws

/-!
# End-to-End Multi-Threaded Panic-Freedom Proof for `lazy_once_crc`

Verifies the real compiled AArch64 static binary `lazy_once_crc_c.elf` under `Program.pureMem`
(`MtStep` + `Syscall.standard`, zero external hooks):

- Every program-level specification (`init_crc_table_spec`, `crc32_table_update_spec`,
  `crc_worker_spec`, `c_main_epilogue`, `c_main_spawn_loop`, `c_main_verify_loop`, `c_main_spec`)
  is proved **parametrically** over an abstract `rt : MiniThreadRTIface Extra lazyOnceCrcAddrs`
  in `LazyOnceCrc{Crc,Worker,MainLoops,Main}.lean` without importing any runtime implementation
  module.
- Only in this top-level whole-binary `ElfBridge` link module is `rt` instantiated to
  `miniThreadRTImpl (Extra := MtDefaultExtra) lazyOnceCrcAddrs`, discharging `rt.RuntimeCode`
  directly from the carved static ELF code atoms via `runtimeCode_of_atoms` and
  `mtRuntimeCodeFromAtoms_eq`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000
local stepindex Nat

open AsmCore AsmCore.Process
open Arm64 Arm64.Process
open AtomSep.MtIris AtomSep.ObjLink
open AtomSep (MachineRegs fragStdin fragStdout fragStderr fragFsEntries fragSigAltStack fragSigMask)
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open CaseStudies.MiniThreadRT
open CaseStudies.MiniThreadRT.Mt
open CaseStudies.MiniThreadRT.LazyOnceCrc
open CaseStudies.MiniThreadRT.Proofs.Runtime
open Iris Iris.BI

namespace CaseStudies.MiniThreadRT.Proofs.Programs.LazyOnceCrc

private def lazyOnceCrcFastDesc : FastElfCore.FastElfDesc :=
  { entry     := startPc
    phdrVaddr := 0x1000040#64
    phent     := 56
    phnum     := 5
    segments  :=
      [ { start      := 0x1000000#64
          perm       := { r := true, w := false, x := false }
          regionSize := 4096
          fileStart  := 0
          fileLen    := 3552
          padLen     := 544
          nonAnonLen := 4096 }
      , { start      := 0x1010000#64
          perm       := { r := true, w := false, x := true }
          regionSize := 4096
          fileStart  := 0
          fileLen    := 3552
          padLen     := 544
          nonAnonLen := 4096 }
      , { start      := 0x1020000#64
          perm       := { r := true, w := true, x := false }
          regionSize := 0x19000
          fileStart  := 0
          fileLen    := 0
          padLen     := 0x19000
          nonAnonLen := 0 } ]
    brkStart  := 0x1039000#64 }

private theorem lazyOnceCrc_parse_ok :
    ∃ img, ElfImage.parse lazyOnceCrcBytes = .ok img ∧
      img.entry = startPc ∧ img.brkStart.toNat ≤ STACK_BASE_MIN := by
  obtain ⟨img, hparse, _, hentry, _, _, _, hbrk⟩ :=
    FastElfCore.parseFor_ok_of_fastCheckElfDesc (cfg := Arm64.Process.arm64ElfCfg)
      (bytes := lazyOnceCrcBytes) (desc := lazyOnceCrcFastDesc) (bound := STACK_BASE_MIN)
      (by exact_refl_true) (by decide)
  exact ⟨img, hparse, hentry, hbrk⟩

private noncomputable abbrev lazyOnceCrcAllSlices : List (Nat × List (BitVec 8)) :=
  [ (0, lazyOnceCrcHdrBytes)
  , (0x1d8, lazyOnceCrcMtReadStdinLimitSlice)
  , (0x214, lazyOnceCrcStartSlice)
  , (0x224, lazyOnceCrcMtCrc32UpdateSlice)
  , (0x26c, lazyOnceCrcMtWgInitSlice)
  , (0x274, lazyOnceCrcMtWgAddSlice)
  , (0x27c, lazyOnceCrcMtWgDoneSlice)
  , (0x2a0, lazyOnceCrcMtWgWaitSlice)
  , (0x2cc, lazyOnceCrcMtOnceInitSlice)
  , (0x2d4, lazyOnceCrcMtOnceCallSlice)
  , (0x34c, lazyOnceCrcMtSpawnSlice)
  , (0x394, lazyOnceCrcInitCrcTableSlice)
  , (0x3d8, lazyOnceCrcCrc32TableUpdateSlice)
  , (0x40c, lazyOnceCrcCrcWorkerSlice)
  , (0x458, lazyOnceCrcCMainSlice) ]

private theorem lazyOnceCrc_allSlices_ok :
    FastElfCore.checkSortedSubslices lazyOnceCrcBytes lazyOnceCrcAllSlices = true := by
  exact_refl_true

private theorem lazyOnceCrc_slice_eq {off : Nat} {sl : List (BitVec 8)} {len : Nat}
    (hmem : (off, sl) ∈ lazyOnceCrcAllSlices) (hlen : sl.length = len) :
    sl = (lazyOnceCrcBytes.drop off).take len := by
  have h := (FastElfCore.checkSortedSubslices_mem_sound lazyOnceCrc_allSlices_ok hmem).2
  rw [← hlen]; exact h.symm

private theorem lazyOnceCrc_hdr_eq :
    lazyOnceCrcHdrBytes = lazyOnceCrcBytes.take (64 + 56 * 5) := by
  have hlen : lazyOnceCrcHdrBytes.length = 344 :=
    beq_iff_eq.mp (by exact_refl_true : (lazyOnceCrcHdrBytes.length == 344) = true)
  simpa using lazyOnceCrc_slice_eq (off := 0) (sl := lazyOnceCrcHdrBytes) (len := 344) (by simp) hlen

private theorem lazyOnceCrc_initCrcTable_words_eq :
    bytesToWords32 lazyOnceCrcInitCrcTableSlice = initCrcTableWords := by
  have h : (bytesToWords32 lazyOnceCrcInitCrcTableSlice == initCrcTableWords) = true := by exact_refl_true
  exact beq_iff_eq.mp h

private theorem lazyOnceCrc_crc32TableUpdate_words_eq :
    bytesToWords32 lazyOnceCrcCrc32TableUpdateSlice = crc32TableUpdateWords := by
  have h : (bytesToWords32 lazyOnceCrcCrc32TableUpdateSlice == crc32TableUpdateWords) = true := by exact_refl_true
  exact beq_iff_eq.mp h

private theorem lazyOnceCrc_crcWorker_words_eq :
    bytesToWords32 lazyOnceCrcCrcWorkerSlice = crcWorkerWords := by
  have h : (bytesToWords32 lazyOnceCrcCrcWorkerSlice == crcWorkerWords) = true := by exact_refl_true
  exact beq_iff_eq.mp h

private theorem lazyOnceCrc_cMain_words_eq :
    bytesToWords32 lazyOnceCrcCMainSlice = cMainWords := by
  have h : (bytesToWords32 lazyOnceCrcCMainSlice == cMainWords) = true := by exact_refl_true
  exact beq_iff_eq.mp h

private abbrev lazyOnceCrcCarveIvs : List (BitVec 64 × Nat) :=
  [ (readStdinPc, 60)
  , (startPc, 16)
  , (mtCrc32UpdatePc, 72)
  , (mtWgInitPc, 8)
  , (mtWgAddPc, 8)
  , (mtWgDonePc, 36)
  , (mtWgWaitPc, 44)
  , (mtOnceInitPc, 8)
  , (mtOnceCallPc, 120)
  , (mtSpawnPc, 72)
  , (initCrcTablePc, 68)
  , (crc32TableUpdatePc, 52)
  , (crcWorkerPc, 76)
  , (cMainPc, 296)
  , (gCrcTblAddr, 1024)
  , (gOnceAddr, 4)
  , (gPartCrcAddr, 16)
  , (gWgAddr, 4)
  , (gDataAddr, 65536)
  , (gArgsAddr, 96)
  , (gStacksAddr, 32768) ]

private theorem lazyOnceCrc_carveIvs_disjoint :
    rangesDisjointIn lazyOnceCrcCarveIvs STACK_BASE_MIN = true := by decide

private theorem lazyOnceCrc_carve_initial {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : Arm64.State}
    (hparse : ElfImage.parse lazyOnceCrcBytes = .ok img)
    (hvalid : inputs.Valid) (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs cpu = .ok s0) :
    iprop(ownMtFrag (Extra := MtDefaultExtra) (atTid mainTid (fullStateFragAtConc .gib64 s0)) ∗ mtCpuLse) ⊢
      iprop(regsOwnAt mainTid (MachineRegs.ofState s0) ∗
            tpidrOwnAt mainTid .discard 0#64 ∗
            ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
            ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗
            ownMtFrag (atTid mainTid (fragStdin inputs.stdin)) ∗
            ownMtFrag (atTid mainTid (fragStdout [])) ∗
            ownMtFrag (atTid mainTid (fragStderr [])) ∗
            ownMtFrag (atTid mainTid (fragFsEntries (.own 1) (initFsState inputs).entries)) ∗
            (miniThreadRTImpl (Extra := MtDefaultExtra) lazyOnceCrcAddrs).RuntimeCode ∗
            codeWords initCrcTablePc initCrcTableWords ∗
            codeWords crc32TableUpdatePc crc32TableUpdateWords ∗
            codeWords crcWorkerPc crcWorkerWords ∗
            codeWords cMainPc cMainWords ∗
            ptsToBytes gCrcTblAddr (.own 1) (zeroBytes 1024) ∗
            ptsTo32 gOnceAddr (.own 1) 0#32 ∗
            ptsToBytes gPartCrcAddr (.own 1) (zeroBytes 16) ∗
            ptsTo32 gWgAddr (.own 1) 0#32 ∗
            ptsToBytes gDataAddr (.own 1) (zeroBytes 65536) ∗
            ptsToBytes gArgsAddr (.own 1) (zeroBytes 96) ∗
            ptsToBytes gStacksAddr (.own 1) (zeroBytes 32768) ∗
            ptsToBytes (s0.sp - 80#64) (.own 1) (zeroBytes 80)) := by
  obtain ⟨_, _, _, _, hstkCap, hreg0, _, _, _, _, _, _⟩ := elfLoadState_state_props hvalid hbrk hload
  have hMainStk := loadState_mainStack_ptsToBytes (Extra := MtDefaultExtra) hvalid hbrk hload 80 (by omega)
  have hLower := mtMemPool_carve_below (Extra := MtDefaultExtra) (m := s0.mem)
    (ivs := lazyOnceCrcCarveIvs) (bound := STACK_BASE_MIN) (by decide) lazyOnceCrc_carveIvs_disjoint
  -- Helper for zero-reloc runtime code atoms -> `mtOptCode`
  have mkMtSlot : ∀ (atom : CodeAtom) (fileOff : Nat) (pc : BitVec 64) (len : Nat)
      (sl : List (BitVec 8)) (ws : List (BitVec 32)),
      (fileOff, sl) ∈ lazyOnceCrcAllSlices → sl.length = atom.bytes.length →
      checkPhdrSliceCodeAtom lazyOnceCrcHdrBytes fileOff atom lazyOnceCrcPl sl = true →
      Nat.max atom.align 4 % 4 = 0 → atom.relocs = [] → atom.bytes = wordsToBytes ws →
      lazyOnceCrcPl.atomAddr atom.id = pc → atom.bytes.length = len →
      ownMtFrag (Extra := MtDefaultExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom pc len))) ⊢
        mtOptCode (some pc) ws := by
    intro atom fileOff pc len sl ws hmem hslLen hchk halign4 hrel hbytes ha hl
    have hreal : codeAtomRealizesSlice atom lazyOnceCrcPl sl = true := by
      unfold checkPhdrSliceCodeAtom at hchk; simp only [Bool.and_eq_true] at hchk; exact hchk.2
    have hmp := mtMemPool_of_checkPhdrSliceCodeAtom (Extra := MtDefaultExtra) (ePhnum := 5)
      hparse hload lazyOnceCrc_hdr_eq (lazyOnceCrc_slice_eq hmem hslLen) hchk
    have hslot := mtCodeSlot_of_noReloc_codeAtom (Extra := MtDefaultExtra) hreal halign4 hrel hbytes
    rw [ha, hl] at hmp; rw [ha] at hslot
    rw [hmp]; exact sep_elim_left.trans hslot
  have hReadStdin := mkMtSlot mt_read_stdin_limitAtom 0x1d8 readStdinPc 60
    lazyOnceCrcMtReadStdinLimitSlice MtImplWords.readStdinLimit
    (by simp) (beq_iff_eq.mp (by exact_refl_true)) lazyOnceCrc_mt_read_stdin_limit_slice_ok
    (by decide) rfl (by decide) (by decide) rfl
  have hStart : ownMtFrag (Extra := MtDefaultExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom startPc 16))) ⊢
      mtStartSlot startPc cMainPc := by
    have hchk := lazyOnceCrc_start_slice_ok
    have hreal : codeAtomRealizesSlice startAtom lazyOnceCrcPl lazyOnceCrcStartSlice = true := by
      unfold checkPhdrSliceCodeAtom at hchk; simp only [Bool.and_eq_true] at hchk; exact hchk.2
    have hmp := mtMemPool_of_checkPhdrSliceCodeAtom (Extra := MtDefaultExtra) (ePhnum := 5)
      hparse hload lazyOnceCrc_hdr_eq
      (lazyOnceCrc_slice_eq (by simp) (beq_iff_eq.mp (by exact_refl_true))) hchk
    have hslot := mtStartSlot_of_codeAtom (Extra := MtDefaultExtra) (sym := "c_main")
      hreal (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)
    have haStart : lazyOnceCrcPl.atomAddr startAtom.id = startPc := by decide
    have haCMainSym : lazyOnceCrcPl.symAddr "c_main" = cMainPc := by decide
    have hl : startAtom.bytes.length = 16 := rfl
    rw [haStart, hl] at hmp; rw [haStart, haCMainSym] at hslot
    rw [hmp]; exact sep_elim_left.trans hslot
  have hCrc32 := mkMtSlot mt_crc32_updateAtom 0x224 mtCrc32UpdatePc 72
    lazyOnceCrcMtCrc32UpdateSlice MtImplWords.crc32Update
    (by simp) (beq_iff_eq.mp (by exact_refl_true)) lazyOnceCrc_mt_crc32_update_slice_ok
    (by decide) rfl (by decide) (by decide) rfl
  have hWgInit := mkMtSlot mt_wg_initAtom 0x26c mtWgInitPc 8
    lazyOnceCrcMtWgInitSlice MtImplWords.wgInit
    (by simp) (beq_iff_eq.mp (by exact_refl_true)) lazyOnceCrc_mt_wg_init_slice_ok
    (by decide) rfl (by decide) (by decide) rfl
  have hWgAdd := mkMtSlot mt_wg_addAtom 0x274 mtWgAddPc 8
    lazyOnceCrcMtWgAddSlice MtImplWords.wgAdd
    (by simp) (beq_iff_eq.mp (by exact_refl_true)) lazyOnceCrc_mt_wg_add_slice_ok
    (by decide) rfl (by decide) (by decide) rfl
  have hWgDone := mkMtSlot mt_wg_doneAtom 0x27c mtWgDonePc 36
    lazyOnceCrcMtWgDoneSlice MtImplWords.wgDone
    (by simp) (beq_iff_eq.mp (by exact_refl_true)) lazyOnceCrc_mt_wg_done_slice_ok
    (by decide) rfl (by decide) (by decide) rfl
  have hWgWait := mkMtSlot mt_wg_waitAtom 0x2a0 mtWgWaitPc 44
    lazyOnceCrcMtWgWaitSlice MtImplWords.wgWait
    (by simp) (beq_iff_eq.mp (by exact_refl_true)) lazyOnceCrc_mt_wg_wait_slice_ok
    (by decide) rfl (by decide) (by decide) rfl
  have hOnceInit := mkMtSlot mt_once_initAtom 0x2cc mtOnceInitPc 8
    lazyOnceCrcMtOnceInitSlice MtImplWords.onceInit
    (by simp) (beq_iff_eq.mp (by exact_refl_true)) lazyOnceCrc_mt_once_init_slice_ok
    (by decide) rfl (by decide) (by decide) rfl
  have hOnceCall := mkMtSlot mt_once_callAtom 0x2d4 mtOnceCallPc 120
    lazyOnceCrcMtOnceCallSlice MtImplWords.onceCall
    (by simp) (beq_iff_eq.mp (by exact_refl_true)) lazyOnceCrc_mt_once_call_slice_ok
    (by decide) rfl (by decide) (by decide) rfl
  have hSpawn := mkMtSlot mt_spawnAtom 0x34c mtSpawnPc 72
    lazyOnceCrcMtSpawnSlice MtImplWords.spawn
    (by simp) (beq_iff_eq.mp (by exact_refl_true)) lazyOnceCrc_mt_spawn_slice_ok
    (by decide) rfl (by decide) (by decide) rfl
  -- Program-local code atoms
  have hInitTbl : ownMtFrag (Extra := MtDefaultExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom initCrcTablePc 68))) ⊢
      codeWords initCrcTablePc initCrcTableWords := by
    have h := mtOwnCodeWords_of_checkPhdrSliceCodeAtom (Extra := MtDefaultExtra) (ePhnum := 5)
      hparse hload lazyOnceCrc_hdr_eq (lazyOnceCrc_slice_eq (by simp) (beq_iff_eq.mp (by exact_refl_true)))
      lazyOnceCrc_init_crc_table_slice_ok
    have ha : lazyOnceCrcPl.atomAddr init_crc_tableAtom.id = initCrcTablePc := by decide
    have hl : init_crc_tableAtom.bytes.length = 68 := rfl
    rw [ha, hl, lazyOnceCrc_initCrcTable_words_eq] at h; exact h
  have hUpdTbl : ownMtFrag (Extra := MtDefaultExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom crc32TableUpdatePc 52))) ⊢
      codeWords crc32TableUpdatePc crc32TableUpdateWords := by
    have h := mtOwnCodeWords_of_checkPhdrSliceCodeAtom (Extra := MtDefaultExtra) (ePhnum := 5)
      hparse hload lazyOnceCrc_hdr_eq (lazyOnceCrc_slice_eq (by simp) (beq_iff_eq.mp (by exact_refl_true)))
      lazyOnceCrc_crc32_table_update_slice_ok
    have ha : lazyOnceCrcPl.atomAddr crc32_table_updateAtom.id = crc32TableUpdatePc := by decide
    have hl : crc32_table_updateAtom.bytes.length = 52 := rfl
    rw [ha, hl, lazyOnceCrc_crc32TableUpdate_words_eq] at h; exact h
  have hWorker : ownMtFrag (Extra := MtDefaultExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom crcWorkerPc 76))) ⊢
      codeWords crcWorkerPc crcWorkerWords := by
    have h := mtOwnCodeWords_of_checkPhdrSliceCodeAtom (Extra := MtDefaultExtra) (ePhnum := 5)
      hparse hload lazyOnceCrc_hdr_eq (lazyOnceCrc_slice_eq (by simp) (beq_iff_eq.mp (by exact_refl_true)))
      lazyOnceCrc_crc_worker_slice_ok
    have ha : lazyOnceCrcPl.atomAddr crc_workerAtom.id = crcWorkerPc := by decide
    have hl : crc_workerAtom.bytes.length = 76 := rfl
    rw [ha, hl, lazyOnceCrc_crcWorker_words_eq] at h; exact h
  have hCMain : ownMtFrag (Extra := MtDefaultExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom cMainPc 296))) ⊢
      codeWords cMainPc cMainWords := by
    have h := mtOwnCodeWords_of_checkPhdrSliceCodeAtom (Extra := MtDefaultExtra) (ePhnum := 5)
      hparse hload lazyOnceCrc_hdr_eq (lazyOnceCrc_slice_eq (by simp) (beq_iff_eq.mp (by exact_refl_true)))
      lazyOnceCrc_c_main_slice_ok
    have ha : lazyOnceCrcPl.atomAddr c_mainAtom.id = cMainPc := by decide
    have hl : c_mainAtom.bytes.length = 296 := rfl
    rw [ha, hl, lazyOnceCrc_cMain_words_eq] at h; exact h
  -- BSS globals
  have hGCrcTbl : ownMtFrag (Extra := MtDefaultExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom gCrcTblAddr 1024))) ⊢
      ptsToBytes gCrcTblAddr (.own 1) (zeroBytes 1024) := by
    have h := mtMemPool_of_checkPhdrBssDataAtom (Extra := MtDefaultExtra) (ePhnum := 5)
      hparse hload lazyOnceCrc_hdr_eq lazyOnceCrc_g_crc_tbl_bss_ok
    have ha : lazyOnceCrcPl.atomAddr g_crc_tblAtom.id = gCrcTblAddr := by decide
    have hl : g_crc_tblAtom.size = 1024 := rfl
    rw [ha, hl] at h; rw [h]; rfl
  have hGOnce : ownMtFrag (Extra := MtDefaultExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom gOnceAddr 4))) ⊢
      ptsTo32 gOnceAddr (.own 1) 0#32 := by
    have h := mtMemPool_of_checkPhdrBssDataAtom (Extra := MtDefaultExtra) (ePhnum := 5)
      hparse hload lazyOnceCrc_hdr_eq lazyOnceCrc_g_once_bss_ok
    have ha : lazyOnceCrcPl.atomAddr g_onceAtom.id = gOnceAddr := by decide
    have hl : g_onceAtom.size = 4 := rfl
    rw [ha, hl] at h; rw [h]; exact ptsToBytes_rep4_to_ptsTo32 gOnceAddr
  have hGPartCrc : ownMtFrag (Extra := MtDefaultExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom gPartCrcAddr 16))) ⊢
      ptsToBytes gPartCrcAddr (.own 1) (zeroBytes 16) := by
    have h := mtMemPool_of_checkPhdrBssDataAtom (Extra := MtDefaultExtra) (ePhnum := 5)
      hparse hload lazyOnceCrc_hdr_eq lazyOnceCrc_g_part_crc_bss_ok
    have ha : lazyOnceCrcPl.atomAddr g_part_crcAtom.id = gPartCrcAddr := by decide
    have hl : g_part_crcAtom.size = 16 := rfl
    rw [ha, hl] at h; rw [h]; rfl
  have hGWg : ownMtFrag (Extra := MtDefaultExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom gWgAddr 4))) ⊢
      ptsTo32 gWgAddr (.own 1) 0#32 := by
    have h := mtMemPool_of_checkPhdrBssDataAtom (Extra := MtDefaultExtra) (ePhnum := 5)
      hparse hload lazyOnceCrc_hdr_eq lazyOnceCrc_g_wg_bss_ok
    have ha : lazyOnceCrcPl.atomAddr g_wgAtom.id = gWgAddr := by decide
    have hl : g_wgAtom.size = 4 := rfl
    rw [ha, hl] at h; rw [h]; exact ptsToBytes_rep4_to_ptsTo32 gWgAddr
  have hGData : ownMtFrag (Extra := MtDefaultExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom gDataAddr 65536))) ⊢
      ptsToBytes gDataAddr (.own 1) (zeroBytes 65536) := by
    have h := mtMemPool_of_checkPhdrBssDataAtom (Extra := MtDefaultExtra) (ePhnum := 5)
      hparse hload lazyOnceCrc_hdr_eq lazyOnceCrc_g_data_bss_ok
    have ha : lazyOnceCrcPl.atomAddr g_dataAtom.id = gDataAddr := by decide
    have hl : g_dataAtom.size = 65536 := rfl
    rw [ha, hl] at h; rw [h]; rfl
  have hGArgs : ownMtFrag (Extra := MtDefaultExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom gArgsAddr 96))) ⊢
      ptsToBytes gArgsAddr (.own 1) (zeroBytes 96) := by
    have h := mtMemPool_of_checkPhdrBssDataAtom (Extra := MtDefaultExtra) (ePhnum := 5)
      hparse hload lazyOnceCrc_hdr_eq lazyOnceCrc_g_args_bss_ok
    have ha : lazyOnceCrcPl.atomAddr g_argsAtom.id = gArgsAddr := by decide
    have hl : g_argsAtom.size = 96 := rfl
    rw [ha, hl] at h; rw [h]; rfl
  have hGStacks : ownMtFrag (Extra := MtDefaultExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom gStacksAddr 32768))) ⊢
      ptsToBytes gStacksAddr (.own 1) (zeroBytes 32768) := by
    have h := mtMemPool_of_checkPhdrBssDataAtom (Extra := MtDefaultExtra) (ePhnum := 5)
      hparse hload lazyOnceCrc_hdr_eq lazyOnceCrc_g_stacks_bss_ok
    have ha : lazyOnceCrcPl.atomAddr g_stacksAtom.id = gStacksAddr := by decide
    have hl : g_stacksAtom.size = 32768 := rfl
    rw [ha, hl] at h; rw [h]; rfl
  mt_start as ⟨hFull, #hLse⟩
  mt_apply (entails_cut (loadState_fullStateFragAtConc_extract_with_stdin (Extra := MtDefaultExtra) .gib64 hvalid hbrk hload))
  mt_splitl [hFull]; (focus mt_exact hFull)
  mt_intro ⟨hRegs, ⟨hTp, ⟨hSas, ⟨hSm, ⟨_, ⟨hIn, ⟨hOut, ⟨hErr, ⟨hFs, hPool⟩⟩⟩⟩⟩⟩⟩⟩⟩
  rw [mtMemPool_split_at_bound s0.mem STACK_BASE_MIN] at *
  mt_cases hPool as ⟨hLo, hHi⟩
  mt_apply (entails_cut hMainStk); mt_splitl [hHi]; (focus mt_exact hHi); mt_intro hMStk
  mt_apply (entails_cut hLower); mt_splitl [hLo]; (focus mt_exact hLo)
  simp only [lazyOnceCrcCarveIvs, List.map_cons, List.map_nil, sepBigMt_cons, sepBigMt_nil]
  mt_intro ⟨p0, ⟨p1, ⟨p2, ⟨p3, ⟨p4, ⟨p5, ⟨p6, ⟨p7, ⟨p8, ⟨p9, ⟨p10, ⟨p11, ⟨p12, ⟨p13, ⟨p14, ⟨p15,
    ⟨p16, ⟨p17, ⟨p18, ⟨p19, ⟨p20, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply (entails_cut hReadStdin); mt_splitl [p0]; (focus mt_exact p0); mt_intro #c0
  mt_apply (entails_cut hStart); mt_splitl [p1]; (focus mt_exact p1); mt_intro #c1
  mt_apply (entails_cut hCrc32); mt_splitl [p2]; (focus mt_exact p2); mt_intro #c2
  mt_apply (entails_cut hWgInit); mt_splitl [p3]; (focus mt_exact p3); mt_intro #c3
  mt_apply (entails_cut hWgAdd); mt_splitl [p4]; (focus mt_exact p4); mt_intro #c4
  mt_apply (entails_cut hWgDone); mt_splitl [p5]; (focus mt_exact p5); mt_intro #c5
  mt_apply (entails_cut hWgWait); mt_splitl [p6]; (focus mt_exact p6); mt_intro #c6
  mt_apply (entails_cut hOnceInit); mt_splitl [p7]; (focus mt_exact p7); mt_intro #c7
  mt_apply (entails_cut hOnceCall); mt_splitl [p8]; (focus mt_exact p8); mt_intro #c8
  mt_apply (entails_cut hSpawn); mt_splitl [p9]; (focus mt_exact p9); mt_intro #c9
  mt_apply (entails_cut hInitTbl); mt_splitl [p10]; (focus mt_exact p10); mt_intro #c10
  mt_apply (entails_cut hUpdTbl); mt_splitl [p11]; (focus mt_exact p11); mt_intro #c11
  mt_apply (entails_cut hWorker); mt_splitl [p12]; (focus mt_exact p12); mt_intro #c12
  mt_apply (entails_cut hCMain); mt_splitl [p13]; (focus mt_exact p13); mt_intro #c13
  mt_apply (entails_cut hGCrcTbl); mt_splitl [p14]; (focus mt_exact p14); mt_intro g0
  mt_apply (entails_cut hGOnce); mt_splitl [p15]; (focus mt_exact p15); mt_intro g1
  mt_apply (entails_cut hGPartCrc); mt_splitl [p16]; (focus mt_exact p16); mt_intro g2
  mt_apply (entails_cut hGWg); mt_splitl [p17]; (focus mt_exact p17); mt_intro g3
  mt_apply (entails_cut hGData); mt_splitl [p18]; (focus mt_exact p18); mt_intro g4
  mt_apply (entails_cut hGArgs); mt_splitl [p19]; (focus mt_exact p19); mt_intro g5
  mt_apply (entails_cut hGStacks); mt_splitl [p20]; (focus mt_exact p20); mt_intro g6
  have hRtCode : iprop(mtCpuLse (Extra := MtDefaultExtra) ∗
      mtStartSlot (Extra := MtDefaultExtra) startPc cMainPc ∗
      mtOptCode (some readStdinPc) MtImplWords.readStdinLimit ∗
      mtOptCode (some mtSpawnPc) MtImplWords.spawn ∗
      mtOptCode (some mtCrc32UpdatePc) MtImplWords.crc32Update ∗
      mtOptCode (some mtWgInitPc) MtImplWords.wgInit ∗
      mtOptCode (some mtWgAddPc) MtImplWords.wgAdd ∗
      mtOptCode (some mtWgDonePc) MtImplWords.wgDone ∗
      mtOptCode (some mtWgWaitPc) MtImplWords.wgWait ∗
      mtOptCode (some mtOnceInitPc) MtImplWords.onceInit ∗
      mtOptCode (some mtOnceCallPc) MtImplWords.onceCall) ⊢
      (miniThreadRTImpl (Extra := MtDefaultExtra) lazyOnceCrcAddrs).RuntimeCode := by
    refine Entails.trans ?_ (runtimeCode_of_atoms lazyOnceCrcAddrs)
    rw [mtRuntimeCodeFromAtoms_eq]
    simp only [mtOptCode_none, mtOptCodeBound_none, mtOptSortU64Slot_none,
      mtOptChanSendSlot_none, mtOptChanRecvSlot_none, mtOptChanCloseSlot_none,
      mtOptCondWaitSlot_none, mtOptBarrierWaitSlot_none]
    mt_start as ⟨#hLse', ⟨#s1, ⟨#s0, ⟨#s9, ⟨#s2, ⟨#s3, ⟨#s4, ⟨#s5, ⟨#s6, ⟨#s7, #s8⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    mt_splitl []; · mt_exact hLse'
    mt_frame
    repeat (first | mt_splitl [] | mt_frame)
  mt_apply (entails_cut hRtCode); mt_splitl []; (focus mt_frame); mt_intro #hRT
  rw [hreg0]
  mt_splitl [hRegs]; (focus mt_exact hRegs)
  mt_splitl [hTp]; (focus mt_exact hTp)
  mt_splitl [hSas]; (focus mt_exact hSas)
  mt_splitl [hSm]; (focus mt_exact hSm)
  mt_splitl [hIn]; (focus mt_exact hIn)
  mt_splitl [hOut]; (focus mt_exact hOut)
  mt_splitl [hErr]; (focus mt_exact hErr)
  mt_splitl [hFs]; (focus mt_exact hFs)
  mt_splitl []; (focus mt_exact hRT)
  mt_splitl []; (focus mt_exact c10)
  mt_splitl []; (focus mt_exact c11)
  mt_splitl []; (focus mt_exact c12)
  mt_splitl []; (focus mt_exact c13)
  mt_splitl [g0]; (focus mt_exact g0)
  mt_splitl [g1]; (focus mt_exact g1)
  mt_splitl [g2]; (focus mt_exact g2)
  mt_splitl [g3]; (focus mt_exact g3)
  mt_splitl [g4]; (focus mt_exact g4)
  mt_splitl [g5]; (focus mt_exact g5)
  mt_splitl [g6]; (focus mt_exact g6)
  mt_exact hMStk

/-- End-to-end whole-binary multi-threaded panic-freedom theorem for `lazy_once_crc_c.elf`. -/
public theorem lazyOnceCrc_panicFree : CaseStudies.MiniThreadRT.LazyOnceCrcPanicFreeStmt := by
  unfold LazyOnceCrcPanicFreeStmt MtPanicFreeStmt MtPre MtPanicFreePost
  obtain ⟨img, hparse, hentry, hbrk⟩ := lazyOnceCrc_parse_ok
  refine mt_elf_partial_adequacy_loadState_cpu (Extra := MtDefaultExtra) MtCpuPre .gib64 hparse hbrk
    fun cpu inputs s0 hcpu hvalid _hauxv hload => ?_
  rw [hentry]; simp only [and_true]
  suffices hMain :
      iprop(ownMtFrag (Extra := MtDefaultExtra) (atTid mainTid (fullStateFragAtConc .gib64 s0)) ∗
            mtCpuProfileOwn cpu ∗
            singleThread (.own 1) ∗ erasedTrace ∗ exclMonAt mainTid none) ⊢
        iprop(|={⊤}=> wpStop Program.pureMem (termStop MtPanicFreeExitPhi) mainTid ⊤ startPc) by
    refine hMain.trans (Iris.fupd_mono ?_)
    have hphi : MtPanicFreeExitPhi = fun _ term _ =>
        match term with
        | TermOutcome.exited out => out.exitCode = 0#64 ∧ out.signal = none ∧ out.stderr = []
        | TermOutcome.oom _ => False := by
      funext _ term _; cases term <;> rfl
    rw [hphi]; exact .rfl
  obtain ⟨_, _, _, hsp16, _, _, _, _, _, _, _, _⟩ := elfLoadState_state_props hvalid hbrk hload
  have hCarve := lazyOnceCrc_carve_initial hparse hvalid hbrk hload
  mt_start as ⟨hFull, ⟨#hCpu, ⟨hSingle, ⟨#hEr, hEx⟩⟩⟩⟩
  mt_apply (entails_cut hCarve); mt_splitl [hFull]
  · mt_splitl [hFull]; (focus mt_exact hFull)
    mt_apply (mtCpuLse_of_profile (Extra := MtDefaultExtra) hcpu.2); mt_exact hCpu
  mt_intro ⟨hRegs, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hIn, ⟨hOut, ⟨hErr, ⟨hFs,
    ⟨#hRT, ⟨#hInitCode, ⟨#hUpdCode, ⟨#hWCode, ⟨#hMainCode,
    ⟨hTbl, ⟨hOnceRaw, ⟨hParts, ⟨hWgRaw, ⟨hData, ⟨hArgs, ⟨hStacks, hMStk⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_modintro
  let rt := miniThreadRTImpl (Extra := MtDefaultExtra) lazyOnceCrcAddrs
  mt_apply (rt.start_spec_panicFree (rb := MachineRegs.ofState s0))
  mt_splitl []; (focus mt_exact hRT)
  mt_splitl []; (focus mt_exact hEr)
  mt_splitl [hRegs]; (focus mt_exact hRegs)
  mt_intro hRegs' hExitK
  mt_apply (c_main_spec rt (stop := termStop MtPanicFreeExitPhi) (tid := mainTid)
    (rb0 := { MachineRegs.ofState s0 with x30 := startPc + 4#64 }) (r0 := none)
    (stdinBs := inputs.stdin) (stkBs := zeroBytes 80)
    (dqTp := .discard) (tp := 0#64) (sas := {}) (sm := 0#64)
    hsp16 (zeroBytes_length 80))
  mt_splitl []; (focus mt_exact hRT)
  mt_splitl []; (focus mt_exact hInitCode)
  mt_splitl []; (focus mt_exact hUpdCode)
  mt_splitl []; (focus mt_exact hWCode)
  mt_splitl []; (focus mt_exact hMainCode)
  mt_splitl []; (focus mt_exact hEr)
  mt_splitl [hSingle]; (focus mt_exact hSingle)
  mt_splitl [hRegs']; (focus mt_exact hRegs')
  mt_splitl [hEx]; (focus mt_exact hEx)
  mt_splitl [hTp]; (focus mt_exact hTp)
  mt_splitl [hIn]; (focus mt_exact hIn)
  mt_splitl [hSas]; (focus mt_exact hSas)
  mt_splitl [hSm]; (focus mt_exact hSm)
  mt_splitl [hMStk]; (focus mt_exact hMStk)
  mt_splitl [hTbl]; (focus mt_exact hTbl)
  mt_splitl [hOnceRaw]; (focus mt_exact hOnceRaw)
  mt_splitl [hParts]; (focus mt_exact hParts)
  mt_splitl [hWgRaw]; (focus mt_exact hWgRaw)
  mt_splitl [hData]; (focus mt_exact hData)
  mt_splitl [hArgs]; (focus mt_exact hArgs)
  mt_splitl [hStacks]; (focus mt_exact hStacks)
  mt_intro %rbRet hRRet
  mt_specialize hExitK with %rbRet %([] : List (BitVec 8)) %(.own 1) %(initFsState inputs).entries hRRet hOut hErr hFs
  mt_exact hExitK

end CaseStudies.MiniThreadRT.Proofs.Programs.LazyOnceCrc
