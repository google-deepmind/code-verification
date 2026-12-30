/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import ProofLib.Arm64.Core.MtWpUnified
public import ProofLib.Arm64.Concurrent.Lib.SeqLift
public import VerifiedLibraries.Musl.Proofs.Pure.StrCaseCmp
public import VerifiedLibraries.Musl.Proofs.StrCaseCmpAtoms
public import VerifiedLibraries.Musl.Proofs.NoRelocTemplate

import VerifiedLibraries.Musl.Proofs.StrCaseCmp
import ProofLib.Arm64.Core.MtAdequacyUnified
import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Arm64.Concurrent.Lib.CompiledProtocols
import ProofLib.Arm64.Concurrent.Lib.ElfBridge
import ProofLib.Arm64.Concurrent.Lib.Steps
import ProofLib.Arm64.Concurrent.Lib.SyscallSteps
import Iris.BI.DerivedLaws

/-!
# Cross-Package ProofLib V5 + Fractional Shared-Read Concurrent `strcasecmp` Deployment

Validates zero-reproof deployment of the unmodified ProofLib V5 verified musl proof
`VerifiedLibraries.Musl.Proofs.StrCaseCmp.strcasecmp_codeAtom_ok` (`32` insns, `128` B,
`stackNeed = 16`, fractional read-only inputs `dq1`/`dq2`) inside multi-threaded `MtWpUnified`:

1. **`mtWpU_bl_strcasecmp`**: reusable 1-call concurrent `BL strcasecmp` wrapper (wand-continuation
   form) for arbitrary `{Extra}`, `WpMode`, mask `E`, `LinkPlacement`, matching `CodeAtom`,
   arbitrary fractional/discard `dq1 dq2 : DFrac` (returned intact), and 16-byte scratch stack
   `mtPtsToUninit (rb.sp - 16#64) 16`.
2. **`concurrent_strcasecmp_shared_ro_partialRunsTo`**: closed 2-thread `ProcessPartialRunsTo`
   theorem where `main` splits full `.own 1` ownership of `"Hello\0"` into two
   `DFrac.own (Iris.Qp.half 1)` halves, spawns a worker via `SYS_clone(0x50f00)` with a disjoint
   16-byte stack, BOTH threads concurrently execute real V5-verified musl `BL strcasecmp` against
   the same shared string buffer (`"Hello"` vs `"HELLO"` and `"Hello"` vs `"hello"`) with zero
   locking, the worker transfers its half back via `CompiledLatchInv` (`STLR` + `FUTEX_WAKE_PRIVATE`)
   and exits with `x0 = 0`, and `main` waits (`LDAR` + `FUTEX_WAIT_PRIVATE`), rejoins both halves
   back into full `.own 1` ownership, and exits via `SYS_exit_group(0)`.
-/

set_option autoImplicit false
local stepindex Nat

namespace VerifiedLibraries.Musl

open AsmCore AsmCore.Process Arm64 Arm64.Process
open AtomSep (MachineRegs MachineFrag CalleeSavedPreservedFor GroundHoldsAt
  UserVaMapped SigStateInvCore stdioOutFdEntry
  fragSigAltStack fragSigMask fragSigPending fragStdout fragStderr fragFsEntries)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded codeAtomRealizesSlice)
open AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open VerifiedLibraries.Musl.Pure
open Iris Iris.BI

/-! ## Part 1: Reusable 1-Call Concurrent `BL strcasecmp` Wrapper -/

private theorem codeAtomIsPureSeq_strcasecmpCanon :
    codeAtomIsPureSeq strcasecmpCanonAtom = true := by
  decide +kernel

private theorem codeAtomIsPureSeq_of_matchesStrcasecmp {atom : CodeAtom}
    (hMatch : matchesNoRelocAtom strcasecmpCanonAtom atom = true) :
    codeAtomIsPureSeq atom = true := by
  unfold matchesNoRelocAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hMatch
  obtain ⟨⟨hBytes, hRelocs⟩, hAlign4⟩ := hMatch
  have hcanon := codeAtomIsPureSeq_strcasecmpCanon
  unfold codeAtomIsPureSeq at hcanon ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.isEmpty_iff] at hcanon ⊢
  refine ⟨⟨⟨hRelocs, ?_⟩, ?_⟩, ?_⟩
  · rw [hBytes]; exact hcanon.1.1.2
  · by_cases hle : atom.align ≤ 4
    · exact Or.inr hle
    · have hmax : Nat.max atom.align 4 = atom.align := Nat.max_eq_left (by omega)
      rw [hmax] at hAlign4
      exact Or.inl hAlign4
  · rw [hBytes]; exact hcanon.2

private theorem entails_cut {Extra : Nat → Iris.GFunctor} {A B Q : MtIPropFor Extra}
    (h : A ⊢ B) : iprop(A ∗ (B -∗ Q)) ⊢ Q :=
  (sep_mono h .rfl).trans (sep_comm.mp.trans (wand_elim .rfl))

/-- Reusable 1-call concurrent `BL strcasecmp` wrapper (wand-continuation form) lifting the
    unmodified ProofLib V5 proof `strcasecmp_codeAtom_ok` into `wpModeStop m Program.pureMem`
    for arbitrary `{Extra}`, `WpMode`, mask `E`, `LinkPlacement`, matching `CodeAtom`,
    arbitrary fractional/discard `dq1 dq2 : DFrac` (returned with exact fractions intact),
    and 16-byte scratch stack `mtPtsToUninit (rb.sp - 16#64) 16`. -/
public theorem mtWpU_bl_strcasecmp {Extra : Nat → Iris.GFunctor.{0, 0, 0}}
    {m : WpMode} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {blWord : BitVec 32}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    {rb : MachineRegs} {p1 p2 : BitVec 64} {dq1 dq2 : DFrac}
    {s1 s2 : List (BitVec 8)} {r0 : ExclRes}
    (hMatch : matchesNoRelocAtom strcasecmpCanonAtom atom = true)
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode blWord = some (.bl (pl.atomAddr atom.id - pc)))
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp16 : 16 ≤ rb.sp.toNat)
    (hx0 : rb.x0 = p1)
    (hx1 : rb.x1 = p2)
    (hnul1 : 0#8 ∉ s1)
    (hnul2 : 0#8 ∉ s2)
    (hb1 : p1.toNat + (s1 ++ [0#8]).length ≤ 2 ^ 64)
    (hb2 : p2.toNat + (s2 ++ [0#8]).length ≤ 2 ^ 64) :
    iprop(codeWord (Extra := Extra) pc blWord ∗
          regsOwnAt tid rb ∗
          mtPtsToUninit (rb.sp - 16#64) 16 ∗
          mtCodeBytes (pl.atomAddr atom.id) slice ∗
          mtPtsToBytes p1 dq1 (s1 ++ [0#8]) ∗
          mtPtsToBytes p2 dq2 (s2 ++ [0#8]) ∗
          erasedTrace ∗
          exclMonAt tid r0 ∗
          (∀ rb' : MachineRegs,
            ⌜CalleeSavedPreservedFor .sysv rb rb' ∧
             rb'.x0 = (cStrcasecmp s1 s2).zeroExtend 64⌝ -∗
            regsOwnAt tid rb' -∗
            mtPtsToUninit (rb.sp - 16#64) 16 -∗
            mtPtsToBytes p1 dq1 (s1 ++ [0#8]) -∗
            mtPtsToBytes p2 dq2 (s2 ++ [0#8]) -∗
            exclMonAt tid none -∗
            wpModeStop (Extra := Extra) m Program.pureMem stop tid E (pc + 4#64))) ⊢
      wpModeStop (Extra := Extra) m Program.pureMem stop tid E pc := by
  have hpure : codeAtomIsPureSeq atom = true := codeAtomIsPureSeq_of_matchesStrcasecmp hMatch
  have hlen1 : (s1 ++ [0#8]).length ≤ 2 ^ 64 := by omega
  have hlen2 : (s2 ++ [0#8]).length ≤ 2 ^ 64 := by omega
  let roCode : MtRoFrame := MtRoFrame.codeAtom atom pl slice hreal hpure
  let ro1 : MtRoFrame := MtRoFrame.ptsToBytes p1 dq1 (s1 ++ [0#8]) hlen1
  let ro2 : MtRoFrame := MtRoFrame.ptsToBytes p2 dq2 (s2 ++ [0#8]) hlen2
  let roData : MtRoFrame := ro1.sep ro2
  let roFrame : MtRoFrame := roCode.sep roData
  haveI : AtomSep.SepNoStop
      ((strcasecmpSpec p1 p2 .discarded .discarded s1 s2).pre { rb with x30 := pc + 4#64 }) := by
    dsimp only [strcasecmpSpec]; infer_instance
  haveI : ∀ rb', AtomSep.SepNoStop
      ((strcasecmpSpec p1 p2 .discarded .discarded s1 s2).post { rb with x30 := pc + 4#64 } rb') := fun _ => by
    dsimp only [strcasecmpSpec]; infer_instance
  have hcall := mtWpU_bl_abiCallOk_wand (Extra := Extra) (m := m) (stop := stop)
    (tid := tid) (E := E) (pc := pc) (entryPc := pl.atomAddr atom.id) (blWord := blWord)
    (rb := rb) (cap := 16) (rw := MtRwFrame.empty) (ro := roFrame)
    (ctx := CodeAtomLoaded atom pl)
    (spec := strcasecmpSpec p1 p2 .discarded .discarded s1 s2) (flavor := .sysv) (r0 := r0)
    halign hdec hsp (by simp [strcasecmpSpec]) hsp16
    (fun mem hmin =>
      AtomSep.Entails.trans (Q := AtomSep.memPool mem roCode.roDom)
        (AtomSep.memPool_sub mem fun a ha => by
          simp only [roFrame, MtRoFrame.sep_roDom]
          rw [ha])
        (MtRoFrame.memPool_codeAtom hreal hpure hmin.sep_left))
    (fun mem _ hmo => by
      dsimp only [strcasecmpSpec]
      refine AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
      refine AtomSep.Entails.trans (Q := AtomSep.memPool mem roData.roDom)
        (AtomSep.memPool_sub mem fun a ha => by
          simp only [roFrame, MtRoFrame.sep_roDom]
          rw [ha]; exact Bool.or_true _) ?_
      have hboth : AtomSep.memPool mem roData.roDom ⊢ |==>
          (AtomSep.ptsTo p1 .discarded (s1 ++ [0#8]) ∗ AtomSep.ptsTo p2 .discarded (s2 ++ [0#8])) :=
        MtRoFrame.memPool_sep hmo.sep_right
          (fun h1 => MtRoFrame.memPool_ptsTo_discarded h1)
          (fun h2 => MtRoFrame.memPool_ptsTo_discarded h2)
      refine AtomSep.Entails.trans hboth (AtomSep.bupd_mono ?_)
      exact AtomSep.pure_sepConj_intro_left ⟨hx0, hx1, hnul1, hnul2, hb1, hb2⟩ AtomSep.Entails.rfl)
    (strcasecmp_codeAtom_ok (fun _ => False) atom pl p1 p2 .discarded .discarded s1 s2 hMatch)
  mt_start as ⟨#hBl, ⟨hR, ⟨hSt, ⟨#hC, ⟨hP1, ⟨hP2, ⟨#hTr, ⟨hEx, hK⟩⟩⟩⟩⟩⟩⟩⟩
  mt_apply hcall
  simp only [roFrame, roData, roCode, ro1, ro2, MtRwFrame.preProp_empty,
    MtRoFrame.ownFrag_sep, MtRoFrame.ownFrag_codeAtom, MtRoFrame.ownFrag_ptsToBytes]
  mt_frame
  mt_splitl []; · mt_frame
  · mt_intro %sf %h_post %hPost #hBl' hR' hSt' _ hRo #hTr' hEx'
    obtain ⟨_, hcs, _, hholds⟩ := hPost
    dsimp only [strcasecmpSpec] at hholds
    obtain ⟨hx0', _⟩ := GroundHoldsAt.pure_sep_elim hholds
    mt_cases hRo as ⟨#hC', ⟨hP1', hP2'⟩⟩
    mt_specialize hK with %(MachineRegs.ofState sf)
    have hPureEnt : (iprop(emp) : MtIPropFor Extra) ⊢
        iprop(⌜CalleeSavedPreservedFor .sysv rb (MachineRegs.ofState sf) ∧
               (MachineRegs.ofState sf).x0 = (cStrcasecmp s1 s2).zeroExtend 64⌝) :=
      pure_intro ⟨hcs, hx0'⟩
    mt_apply (entails_cut hPureEnt)
    mt_splitl []; · mt_frame
    · mt_intro hPure
      mt_specialize hK with hPure hR' hSt' hP1' hP2' hEx'
      mt_exact hK

/-! ## Part 2: Closed 2-Thread Fractional Shared-Read `ProcessPartialRunsTo` Theorem -/

private abbrev ConcExtra : Nat → Iris.GFunctor
  | 0 => ⟨Iris.constOF (OneShotUR Unit)⟩
  | 1 => ⟨Iris.constOF ExclTokUR⟩
  | _ => ⟨Iris.constOF Unit⟩

local instance : InConstG ConcExtra (OneShotUR Unit) := ⟨0, rfl⟩
local instance : InConstG ConcExtra ExclTokUR := ⟨1, rfl⟩

-- Code layout (`0x1000 .. 0x1124`, 292 bytes)
private abbrev strcasecmpPc : BitVec 64 := 0x1000#64
private abbrev mainPc       : BitVec 64 := 0x1080#64
private abbrev waitLoopPc   : BitVec 64 := 0x10b0#64
private abbrev donePc       : BitVec 64 := 0x10d4#64
private abbrev failPc       : BitVec 64 := 0x10e0#64
private abbrev workerPc     : BitVec 64 := 0x10ec#64

-- Data & stack layout (`0x4000 .. 0x4040`, 64 bytes)
private abbrev flagAddr      : BitVec 64 := 0x4000#64
private abbrev sharedBufAddr : BitVec 64 := 0x4004#64
private abbrev qParentAddr   : BitVec 64 := 0x400a#64
private abbrev qChildAddr    : BitVec 64 := 0x4010#64
private abbrev parentStackLo : BitVec 64 := 0x4020#64
private abbrev parentSp      : BitVec 64 := 0x4030#64
private abbrev childStackLo  : BitVec 64 := 0x4030#64
private abbrev childSp       : BitVec 64 := 0x4040#64

-- String payloads: `"Hello"`, `"HELLO"`, `"hello"` (NUL-free bodies)
private abbrev sHello : List (BitVec 8) := [0x48#8, 0x65#8, 0x6c#8, 0x6c#8, 0x6f#8]
private abbrev sUpper : List (BitVec 8) := [0x48#8, 0x45#8, 0x4c#8, 0x4c#8, 0x4f#8]
private abbrev sLower : List (BitVec 8) := [0x68#8, 0x65#8, 0x6c#8, 0x6c#8, 0x6f#8]

private abbrev sharedBufBytes : List (BitVec 8) := sHello ++ [0#8]
private abbrev qParentBytes   : List (BitVec 8) := sUpper ++ [0#8]
private abbrev qChildBytes    : List (BitVec 8) := sLower ++ [0#8]

private def concInitDataBytes : List (BitVec 8) :=
  leBytes32 0#32 ++ sharedBufBytes ++ qParentBytes ++ qChildBytes ++ List.replicate 10 0#8

private def concAllDataBytes : List (BitVec 8) :=
  concInitDataBytes ++ List.replicate 16 0#8 ++ List.replicate 16 0#8

private theorem concAllDataBytes_length : concAllDataBytes.length = 64 := by decide

-- Driver machine code
private abbrev wLdarW8X20   : BitVec 32 := 0x88dffe88#32 -- ldar w8, [x20]
private abbrev wCbnzW8P20   : BitVec 32 := 0x35000108#32 -- cbnz w8, #+0x20 (0x10b4 -> 0x10d4)
private abbrev wStlrW8X0    : BitVec 32 := 0x889ffc08#32 -- stlr w8, [x0]
private abbrev wBlParent    : BitVec 32 := 0x97ffffd7#32 -- bl #-0xa4 (0x10a4 -> 0x1000)
private abbrev wBlWorker    : BitVec 32 := 0x97ffffc3#32 -- bl #-0xf4 (0x10f4 -> 0x1000)

private abbrev concMainWords : List (BitVec 32) :=
  [ 0xd281e000#32, 0xf2a000a0#32, 0xd2880801#32, 0xd2801b88#32, svc0WordU,
    0xb40002c0#32, 0xb7f80240#32,
    0xd2880080#32, 0xd2880141#32, wBlParent, 0xaa0003f3#32, 0xd2880014#32,
    wLdarW8X20, wCbnzW8P20, 0xaa1403e0#32, 0xd2801001#32, 0xd2800002#32,
    0xd2800003#32, 0xd2800c48#32, svc0WordU, 0x17fffff8#32,
    0xaa1303e0#32, 0xd2800bc8#32, svc0WordU ]

private abbrev concFailWords : List (BitVec 32) :=
  [ 0xd2800160#32, 0xd2800bc8#32, svc0WordU ] -- movz x0,#11; movz x8,#94; svc #0

private abbrev concWorkerWords : List (BitVec 32) :=
  [ 0xd2880080#32, 0xd2880201#32, wBlWorker, 0xaa0003f3#32,
    0xd2880000#32, 0x52800028#32, wStlrW8X0,
    0xd2801021#32, 0xd2800022#32, 0xd2800c48#32, svc0WordU,
    0xaa1303e0#32, 0xd2800ba8#32, svc0WordU ]

private abbrev concDriverWords : List (BitVec 32) :=
  concMainWords ++ concFailWords ++ concWorkerWords

private def concCodeBytes : List (BitVec 8) :=
  strcasecmpBytes ++ wordsToBytes concDriverWords

private theorem strcasecmpBytes_length : strcasecmpBytes.length = 128 := by
  decide +kernel

private theorem concCodeBytes_length : concCodeBytes.length = 292 := by
  dsimp only [concCodeBytes]
  rw [List.length_append, strcasecmpBytes_length, wordsToBytes_length]
  decide

private def concPlacement : LinkPlacement :=
  { atomAddr := fun _ => strcasecmpPc, symAddr := fun _ => strcasecmpPc, gotSlot := fun _ => 0#64 }

private theorem matches_strcasecmpCanon :
    matchesNoRelocAtom strcasecmpCanonAtom strcasecmpCanonAtom = true := by
  simp [matchesNoRelocAtom, strcasecmpCanonAtom]

private theorem conc_strcasecmp_realizes :
    codeAtomRealizesSlice strcasecmpCanonAtom concPlacement strcasecmpBytes = true := by
  decide +kernel

private theorem cStrcasecmp_hello_upper :
    (cStrcasecmp sHello sUpper).zeroExtend 64 = 0#64 := by decide

private theorem cStrcasecmp_hello_lower :
    (cStrcasecmp sHello sLower).zeroExtend 64 = 0#64 := by decide

private theorem mtPtsToBytes_split_halves {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (bs : List (BitVec 8)) :
    mtPtsToBytes (Extra := Extra) addr (.own 1) bs =
      iprop(mtPtsToBytes addr (.own (Iris.Qp.half 1)) bs ∗
            mtPtsToBytes addr (.own (Iris.Qp.half 1)) bs) := by
  have h1 : (DFrac.own (Iris.Qp.half 1) • DFrac.own (Iris.Qp.half 1) : DFrac) = DFrac.own 1 :=
    congrArg DFrac.own (Iris.Qp.half_add_half 1)
  rw [← h1]
  simp only [mtPtsToBytes, AtomSep.fragPtsTo_op_dfrac, atTid_op, ownMtFrag_op]

private theorem mtPtsToBytes_rejoin_halves {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (bs : List (BitVec 8)) :
    iprop(mtPtsToBytes (Extra := Extra) addr (.own (Iris.Qp.half 1)) bs ∗
          mtPtsToBytes addr (.own (Iris.Qp.half 1)) bs) ⊢
      mtPtsToBytes (Extra := Extra) addr (.own 1) bs := by
  rw [mtPtsToBytes_split_halves addr bs]

private theorem writeReg_w32_x8 (rb : MachineRegs) (v : BitVec 32) :
    rb.writeReg .W32 .x8 (v.zeroExtend 64) = { rb with x8 := v.zeroExtend 64 } := by
  simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

/-- Symbolic non-zero `CBNZ W8, #+0x20` (`0x10b4 -> 0x10d4`) step rule. -/
private theorem wpStop_cbnz_w8_p20_nz {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {rb : MachineRegs}
    (hnz : rb.x8.truncate 32 ≠ 0#32) :
    iprop(codeWord (Extra := Extra) 0x10b4#64 wCbnzW8P20 ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      (regsOwnAt tid rb -∗ wpStop prog stop tid E donePc)) ⊢
      wpStop prog stop tid E 0x10b4#64 := by
  have heval : evalPureWord? 0x10b4#64 wCbnzW8P20 rb = some (donePc, rb) := by
    have hneq : ((rb.x8.truncate 32).zeroExtend 64 == 0#64) = false := beq_false_of_ne fun h =>
      hnz (by simpa using congrArg (BitVec.truncate 32) h)
    dsimp only [evalPureWord?]
    rw [show Arm64.decode wCbnzW8P20 = some (.cbz .W32 true .x8 0x20#64) by decide]
    dsimp only [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg32,
      MachineRegs.readReg64, MachineRegs.readGpr]
    change some (if ((BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x8) == 0#64) != true) = true then
      0x10b4#64 + 0x20#64 else 0x10b4#64 + 4#64, rb) = some (donePc, rb)
    simp only [hneq]; rfl
  refine wpStop_step_run_lc (wpOneStep_evalPureWord (by decide) heval)
    (R := iprop(regsOwnAt tid rb -∗ wpStop prog stop tid E donePc))
    (by mt_start as ⟨#hC, ⟨#hE, ⟨hR, hK⟩⟩⟩; mt_frame) ?_
  mt_start as ⟨_, ⟨hR, hK⟩⟩; mt_specialize hK with hR; mt_exact hK

local macro "mt_norm" : tactic =>
  `(tactic| simp [-codeWords_cons, -codeWords_nil,
    strcasecmpPc, mainPc, waitLoopPc, donePc, failPc, workerPc,
    flagAddr, sharedBufAddr, qParentAddr, qChildAddr, parentStackLo, parentSp, childStackLo, childSp,
    wCbnzW8P20, AtomSep.applyOptPState, AtomSep.evalLogicalPure, AtomSep.evalAddSubImmPure,
    AtomSep.evalAddSubNoCarry, MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64,
    MachineRegs.readGpr, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
    shiftVal, shift64, RegWidth.ofBool, LogicalOp.ofBits, AddSubOp.ofBits, ShiftType.ofBits,
    Reg.fromZRBits, Reg.fromSPBits, Reg.lr, BitVec.zero_or])

/-- Initial AArch64 machine state hosting the real compiled musl `strcasecmp` (`128` B at `0x1000`),
    2-thread driver (`164` B at `0x1080`), latch flag + shared `"Hello\0"` + `"HELLO\0"` +
    `"hello\0"` (`0x4000..0x4020`), and two disjoint 16-byte stacks (`0x4020..0x4040`). -/
public def concStrcasecmpInitState : Arm64.State :=
  { regs := RegFile.empty, vregs := VRegFile.empty, sp := parentSp, pc := mainPc,
    pstate := PState.zero,
    mem := Mem.ofFn
      (fun a =>
        if h : (a - strcasecmpPc).toNat < concCodeBytes.length then
          concCodeBytes[(a - strcasecmpPc).toNat]'h
        else if h2 : (a - flagAddr).toNat < concAllDataBytes.length then
          concAllDataBytes[(a - flagAddr).toNat]'h2
        else 0#8)
      (fun a =>
        if (a - strcasecmpPc).toNat < concCodeBytes.length then some Perm.rx
        else if (a - flagAddr).toNat < concAllDataBytes.length then some Perm.rw
        else none),
    tpidrEl0 := 0#64, fpsr := 0#32, dit := false, exclFails := [], sve := SveState.empty,
    status := .Running,
    os := { fs := (AsmCore.Process.initFsState {}).setTree { names := [] } } }

/-- Postcondition: clean exit with code `0` (both concurrent `strcasecmp` calls matched)
    or `11` on OS `clone` failure (`-EAGAIN`/`-ENOMEM`). -/
public def concStrcasecmpOutcomePost (out : ProcessOutcome) : Prop :=
  out.signal = none ∧ out.stdout = [] ∧ out.stderr = [] ∧
  (out.exitCode = 0#64 ∨ out.exitCode = 11#64)

private abbrev concExitPhi : MtState → TermOutcome → List Arm64.Effect → Prop :=
  fun _ term _ => match term with
    | .exited out => concStrcasecmpOutcomePost out
    | .oom _ => False

private def concInitRegs : MachineRegs :=
  MachineRegs.ofState ({
    regs := RegFile.empty, vregs := VRegFile.empty, sp := parentSp, pc := mainPc,
    pstate := PState.zero, mem := Mem.empty, tpidrEl0 := 0#64, fpsr := 0#32, dit := false,
    exclFails := [], sve := SveState.empty, status := .Running, os := {} } : Arm64.State)

private def strcasecmpCodeRes : MtIPropFor ConcExtra :=
  mtCodeBytes strcasecmpPc strcasecmpBytes

private theorem strcasecmpCodeRes_eq :
    strcasecmpCodeRes = mtCodeBytes (Extra := ConcExtra) strcasecmpPc strcasecmpBytes := rfl

local instance : Persistent strcasecmpCodeRes := by
  unfold strcasecmpCodeRes; infer_instance

private def concInitRestFrag : MachineFrag :=
  AtomSep.fragRegs concInitRegs •
  (AtomSep.fragTpidr .discard 0#64 • (fragSigAltStack {} • (fragSigMask 0#64 •
  (fragStdout [] • (fragStderr [] • fragFsEntries (.own 1) (fun _ => none))))))

private def concInitFrag : MachineFrag :=
  AtomSep.fragCodeAt strcasecmpPc concCodeBytes •
  (AtomSep.fragPtsTo flagAddr (.own 1) concInitDataBytes •
  (AtomSep.fragPtsToUninit parentStackLo 16 •
  (AtomSep.fragPtsToUninit childStackLo 16 • concInitRestFrag)))

private def concInitFragRaw : MachineFrag :=
  AtomSep.fragCodeAt strcasecmpPc concCodeBytes •
  (AtomSep.fragPtsTo flagAddr (.own 1) concAllDataBytes • concInitRestFrag)

private theorem concStrcasecmpInitState_valid :
    let s0 := concStrcasecmpInitState; let f0 := atTid mainTid concInitFrag
    s0.status = .Running ∧ UserVaMapped s0.mem ∧ SigStateInvCore s0.os ∧
    MtMachineRelProp (GhostMtState.ofSingle s0) f0 ∧ MtTpidrDiscardOnly f0 ∧
    MtDitRel (GhostMtState.ofSingle s0) f0 ∧ MtExclMonUnknownOnly f0 := by
  have hclen : concCodeBytes.length = 292 := concCodeBytes_length
  have hdlen : concAllDataBytes.length = 64 := concAllDataBytes_length
  have hraw : AtomSep.MachineRelProp concStrcasecmpInitState concInitFragRaw := by
    rw [AtomSep.machineRelProp_iff_cpu_linux _ _ (fun _ => rfl)]
    refine ⟨⟨rfl, ⟨trivial, rfl⟩, ?_, ?_, fun _ hk => (by cases hk),
      fun _ _ _ => Nat.le_refl _, fun _ _ hr => by change none = some _ at hr; cases hr⟩, ?_⟩
    · intro a mc hmc
      have hmc' : (AtomSep.fragPtsTo flagAddr (.own 1) concAllDataBytes).dataMem a = some mc := by
        have hEq : concInitFragRaw.dataMem a =
            (AtomSep.fragPtsTo flagAddr (.own 1) concAllDataBytes).dataMem a := by
          change ((none : Option AtomSep.DataCellUR) •
            ((AtomSep.fragPtsTo flagAddr (.own 1) concAllDataBytes).dataMem a •
              (none : Option AtomSep.DataCellUR))) = _
          cases (AtomSep.fragPtsTo flagAddr (.own 1) concAllDataBytes).dataMem a <;> rfl
        exact hEq ▸ hmc
      simp only [AtomSep.fragPtsTo, show concAllDataBytes.length ≤ 2 ^ 64 by rw [hdlen]; omega, ↓reduceIte] at hmc'
      by_cases hIdx : (a - flagAddr).toNat < concAllDataBytes.length
      · simp only [hIdx, ↓reduceDIte] at hmc'
        have hnotCode : ¬ ((a - strcasecmpPc).toNat < concCodeBytes.length) := by
          rw [hclen]; rw [hdlen] at hIdx; revert hIdx; bv_omega
        have hmcEq : mc = Iris.Csum.inr (Iris.DFrac.own 1, Iris.toAgree ⟨concAllDataBytes[(a - flagAddr).toNat]'hIdx⟩) :=
          (Option.some.inj hmc').symm
        subst hmcEq
        exact ⟨Iris.DFrac.valid_own_one, concAllDataBytes[(a - flagAddr).toNat]'hIdx, rfl,
          by simp only [AtomSep.linuxCpuView, concStrcasecmpInitState, Mem.ofFn, Mem.metaReadable,
              hnotCode, hIdx, ↓reduceIte]; rfl,
          by simp only [AtomSep.linuxCpuView, concStrcasecmpInitState, Mem.ofFn, Mem.read8,
              hnotCode, hIdx, ↓reduceDIte],
          by simp only [AtomSep.linuxCpuView, concStrcasecmpInitState, Mem.ofFn, Mem.perm,
              hnotCode, hIdx, ↓reduceIte]; rfl⟩
      · simp only [hIdx, ↓reduceDIte] at hmc'; cases hmc'
    · intro a ag ha
      have ha' : (AtomSep.fragCodeAt strcasecmpPc concCodeBytes).codeMem a = some ag := by
        have hEq : concInitFragRaw.codeMem a = (AtomSep.fragCodeAt strcasecmpPc concCodeBytes).codeMem a := by
          change ((AtomSep.fragCodeAt strcasecmpPc concCodeBytes).codeMem a • (none : Option AtomSep.CodeCellUR)) = _
          cases (AtomSep.fragCodeAt strcasecmpPc concCodeBytes).codeMem a <;> rfl
        exact hEq ▸ ha
      simp only [AtomSep.fragCodeAt, show concCodeBytes.length ≤ 2 ^ 64 by rw [hclen]; omega, ↓reduceIte] at ha'
      by_cases hIdx : (a - strcasecmpPc).toNat < concCodeBytes.length
      · simp only [hIdx, ↓reduceDIte] at ha'
        exact ⟨concCodeBytes[(a - strcasecmpPc).toNat]'hIdx, (Option.some.inj ha').symm,
          by simp only [AtomSep.linuxCpuView, concStrcasecmpInitState, Mem.ofFn, Mem.perm, hIdx, ↓reduceIte]; rfl,
          by simp only [AtomSep.linuxCpuView, concStrcasecmpInitState, Mem.ofFn, Mem.metaReadable, hIdx, ↓reduceIte]; rfl,
          by simp only [AtomSep.linuxCpuView, concStrcasecmpInitState, Mem.ofFn, Mem.read8, hIdx, ↓reduceDIte]⟩
      · simp only [hIdx, ↓reduceDIte] at ha'; cases ha'
    · exact ⟨fun _ _ h => (by cases h), trivial, Nat.zero_le _,
        ⟨fun _ => AtomSep.fsOfdInv_setTree (AtomSep.fsOfdInv_initFsState {}) _, fun _ _ h => (by cases h)⟩,
        Nat.zero_le _, trivial,
        ⟨by dsimp only [concStrcasecmpInitState]; decide, ⟨stdioOutFdEntry, rfl, rfl, rfl⟩, rfl⟩,
        ⟨by dsimp only [concStrcasecmpInitState]; decide, ⟨stdioOutFdEntry, rfl, rfl, rfl⟩, rfl⟩,
        ⟨Iris.DFrac.valid_own_one, ⟨.plain (fun _ => none), rfl, ⟨rfl, rfl, rfl⟩⟩⟩,
        ⟨.gib64,
          fun _ _ => ⟨by simp [concInitFragRaw, concInitRestFrag, AtomSep.fragCodeAt, AtomSep.fragPtsTo,
              AtomSep.fragRegs, AtomSep.fragRegsCore, AtomSep.fragTpidr, fragSigAltStack, fragSigMask,
              fragStdout, fragStderr, fragFsEntries, AtomSep.VaPool.add],
            fun _ _ => by simp [concInitFragRaw, concInitRestFrag, AtomSep.fragCodeAt, AtomSep.fragPtsTo,
              AtomSep.fragRegs, AtomSep.fragRegsCore, AtomSep.fragTpidr, fragSigAltStack, fragSigMask,
              fragStdout, fragStderr, fragFsEntries, AtomSep.VaPool.add]⟩,
          Or.inl ⟨by simp [concInitFragRaw, concInitRestFrag, AtomSep.fragCodeAt, AtomSep.fragPtsTo,
              AtomSep.fragRegs, AtomSep.fragRegsCore, AtomSep.fragTpidr, fragSigAltStack, fragSigMask,
              fragStdout, fragStderr, fragFsEntries, AtomSep.VaPool.add],
            fun _ _ => by simp [concInitFragRaw, concInitRestFrag, AtomSep.fragCodeAt, AtomSep.fragPtsTo,
              AtomSep.fragRegs, AtomSep.fragRegsCore, AtomSep.fragTpidr, fragSigAltStack, fragSigMask,
              fragStdout, fragStderr, fragFsEntries, AtomSep.VaPool.add]⟩⟩,
        trivial, rfl, rfl, trivial, fun _ h => (by cases h), fun _ => trivial⟩
  have hrelUninit : AtomSep.MachineRelProp concStrcasecmpInitState concInitFrag := by
    letI : Std.Associative (Iris.ORA.op (α := MachineFrag)) := ⟨fun a b c => Iris.ORA.assoc.symm⟩
    letI : Std.Commutative (Iris.ORA.op (α := MachineFrag)) := ⟨fun a b => Iris.ORA.comm⟩
    have hsplit : AtomSep.fragPtsTo flagAddr (.own 1) concAllDataBytes =
        AtomSep.fragPtsTo flagAddr (.own 1) concInitDataBytes •
        (AtomSep.fragPtsTo parentStackLo (.own 1) (List.replicate 16 0#8) •
         AtomSep.fragPtsTo childStackLo (.own 1) (List.replicate 16 0#8)) := by
      dsimp only [concAllDataBytes]
      rw [AtomSep.fragPtsTo_append (by decide), AtomSep.fragPtsTo_append (by decide)]
      have h1 : flagAddr + BitVec.ofNat 64 concInitDataBytes.length = parentStackLo := by decide
      have h2 : flagAddr + BitVec.ofNat 64 (concInitDataBytes ++ List.replicate 16 0#8).length = childStackLo := by decide
      rw [h1, h2, Iris.ORA.assoc]
    have hstep0 : AtomSep.MachineRelProp concStrcasecmpInitState
        (AtomSep.fragPtsTo parentStackLo (.own 1) (List.replicate 16 0#8) •
         (AtomSep.fragPtsTo childStackLo (.own 1) (List.replicate 16 0#8) •
          (AtomSep.fragCodeAt strcasecmpPc concCodeBytes •
           (AtomSep.fragPtsTo flagAddr (.own 1) concInitDataBytes • concInitRestFrag)))) := by
      have heq : concInitFragRaw =
          AtomSep.fragPtsTo parentStackLo (.own 1) (List.replicate 16 0#8) •
          (AtomSep.fragPtsTo childStackLo (.own 1) (List.replicate 16 0#8) •
           (AtomSep.fragCodeAt strcasecmpPc concCodeBytes •
            (AtomSep.fragPtsTo flagAddr (.own 1) concInitDataBytes • concInitRestFrag))) := by
        dsimp only [concInitFragRaw]; rw [hsplit]; ac_rfl
      exact heq ▸ hraw
    have hstep1 := ptsTo_to_uninit_rel (by decide) hstep0
    have hstep2 : AtomSep.MachineRelProp concStrcasecmpInitState
        (AtomSep.fragPtsTo childStackLo (.own 1) (List.replicate 16 0#8) •
         (AtomSep.fragPtsToUninit parentStackLo 16 •
          (AtomSep.fragCodeAt strcasecmpPc concCodeBytes •
           (AtomSep.fragPtsTo flagAddr (.own 1) concInitDataBytes • concInitRestFrag)))) := by
      have heq :
          (AtomSep.fragPtsToUninit parentStackLo (List.replicate 16 0#8).length •
           (AtomSep.fragPtsTo childStackLo (.own 1) (List.replicate 16 0#8) •
            (AtomSep.fragCodeAt strcasecmpPc concCodeBytes •
             (AtomSep.fragPtsTo flagAddr (.own 1) concInitDataBytes • concInitRestFrag)))) =
          (AtomSep.fragPtsTo childStackLo (.own 1) (List.replicate 16 0#8) •
           (AtomSep.fragPtsToUninit parentStackLo 16 •
            (AtomSep.fragCodeAt strcasecmpPc concCodeBytes •
             (AtomSep.fragPtsTo flagAddr (.own 1) concInitDataBytes • concInitRestFrag)))) := by
        simp only [List.length_replicate]; ac_rfl
      exact heq ▸ hstep1
    have hstep3 := ptsTo_to_uninit_rel (by decide) hstep2
    have heqFin :
        (AtomSep.fragPtsToUninit childStackLo (List.replicate 16 0#8).length •
         (AtomSep.fragPtsToUninit parentStackLo 16 •
          (AtomSep.fragCodeAt strcasecmpPc concCodeBytes •
           (AtomSep.fragPtsTo flagAddr (.own 1) concInitDataBytes • concInitRestFrag)))) =
        concInitFrag := by
      dsimp only [concInitFrag]; simp only [List.length_replicate]; ac_rfl
    exact heqFin ▸ hstep3
  refine ⟨rfl, ?_, ⟨by dsimp only [concStrcasecmpInitState]; decide,
    by dsimp only [concStrcasecmpInitState]; decide, rfl⟩,
    (mtMachineRelProp_ofSingle_iff _ _).mpr ⟨hrelUninit, ⟨trivial, trivial, trivial, trivial, trivial⟩⟩,
    (mtTpidrDiscardOnly_atTid_iff _ _).mpr (tpidrDiscardOnly_discard _),
    mtDitRel_atTid _ _ _, (mtExclMonUnknownOnly_atTid_iff _ _).mpr trivial⟩
  intro a hm; dsimp only [concStrcasecmpInitState, Mem.ofFn, Mem.perm] at hm
  change a.toNat < USER_VA_LIMIT
  by_cases h1 : (a - strcasecmpPc).toNat < concCodeBytes.length
  · rw [hclen] at h1; dsimp only [USER_VA_LIMIT]; bv_omega
  · by_cases h2 : (a - flagAddr).toNat < concAllDataBytes.length
    · rw [hdlen] at h2; dsimp only [USER_VA_LIMIT]; bv_omega
    · simp only [h1, h2, ↓reduceIte, Option.map_none] at hm; cases hm

private abbrev concSharedHalf : MtIPropFor ConcExtra :=
  mtPtsToBytes sharedBufAddr (.own (Iris.Qp.half 1)) sharedBufBytes

/-- Unpack the initial concrete machine fragment into code, latch flag, shared/query strings,
    two disjoint 16-byte stacks, registers, and Linux OS resources. -/
private theorem conc_unpack_initFrag :
    ownMtFrag (Extra := ConcExtra) (atTid mainTid concInitFrag) ⊢
      iprop(strcasecmpCodeRes ∗
            codeWords mainPc concMainWords ∗
            codeWords failPc concFailWords ∗
            codeWords workerPc concWorkerWords ∗
            ptsTo32 flagAddr (.own 1) 0#32 ∗
            mtPtsToBytes sharedBufAddr (.own 1) sharedBufBytes ∗
            mtPtsToBytes qParentAddr (.own 1) qParentBytes ∗
            mtPtsToBytes qChildAddr (.own 1) qChildBytes ∗
            mtPtsToUninit parentStackLo 16 ∗
            mtPtsToUninit childStackLo 16 ∗
            regsOwnAt mainTid concInitRegs ∗
            tpidrOwnAt mainTid .discard 0#64 ∗
            ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
            ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗
            ownMtFrag (atTid mainTid (fragStdout [])) ∗
            ownMtFrag (atTid mainTid (fragStderr [])) ∗
            ownMtFrag (atTid mainTid (fragFsEntries (.own 1) (fun _ => none)))) := by
  have hCode : ownMtFrag (Extra := ConcExtra)
      (atTid mainTid (AtomSep.fragCodeAt strcasecmpPc concCodeBytes)) ⊢
      iprop(strcasecmpCodeRes ∗
            codeWords mainPc concMainWords ∗
            codeWords failPc concFailWords ∗
            codeWords workerPc concWorkerWords) := by
    dsimp only [concCodeBytes]
    rw [AtomSep.fragCodeAt_append (by rw [strcasecmpBytes_length, wordsToBytes_length]; decide),
      atTid_op, ownMtFrag_op]
    have hOff : strcasecmpPc + BitVec.ofNat 64 strcasecmpBytes.length = mainPc := by
      rw [strcasecmpBytes_length]; decide
    rw [hOff]
    change iprop(strcasecmpCodeRes ∗ _) ⊢ _
    have hDrv : ownMtFrag (Extra := ConcExtra)
        (atTid mainTid (AtomSep.fragCodeAt mainPc (wordsToBytes concDriverWords))) ⊢
        iprop(codeWords mainPc concMainWords ∗
              codeWords failPc concFailWords ∗
              codeWords workerPc concWorkerWords) := by
      refine (codeWords_of_frag (Extra := ConcExtra) mainPc concDriverWords (by decide)).trans ?_
      simp only [concDriverWords, codeWords_append, List.length_append, List.length_cons, List.length_nil]
      mt_start as ⟨⟨#hM, #hF⟩, #hWk⟩; mt_frame
    mt_start as ⟨#hStr, hD⟩
    mt_apply (entails_cut hDrv); mt_splitl [hD]; · mt_exact hD
    · mt_intro ⟨#hM, ⟨#hF, #hWk⟩⟩; mt_frame
  have hData : ownMtFrag (Extra := ConcExtra)
      (atTid mainTid (AtomSep.fragPtsTo flagAddr (.own 1) concInitDataBytes)) ⊢
      iprop(ptsTo32 flagAddr (.own 1) 0#32 ∗
            mtPtsToBytes sharedBufAddr (.own 1) sharedBufBytes ∗
            mtPtsToBytes qParentAddr (.own 1) qParentBytes ∗
            mtPtsToBytes qChildAddr (.own 1) qChildBytes) := by
    dsimp only [concInitDataBytes]
    rw [AtomSep.fragPtsTo_append (by decide),
        AtomSep.fragPtsTo_append (by decide),
        AtomSep.fragPtsTo_append (by decide),
        AtomSep.fragPtsTo_append (by decide)]
    have ha1 : flagAddr + BitVec.ofNat 64 (leBytes32 0#32).length = sharedBufAddr := by decide
    have ha2 : flagAddr + BitVec.ofNat 64 (leBytes32 0#32 ++ sharedBufBytes).length = qParentAddr := by decide
    have ha3 : flagAddr + BitVec.ofNat 64 (leBytes32 0#32 ++ sharedBufBytes ++ qParentBytes).length = qChildAddr := by decide
    rw [ha1, ha2, ha3]
    simp only [atTid_op, ownMtFrag_op, ← ptsTo32_eq]
    mt_start as ⟨⟨⟨⟨hFl, hSh⟩, hQp⟩, hQc⟩, _⟩
    mt_frame
  dsimp only [concInitFrag, concInitRestFrag]; simp only [atTid_op, ownMtFrag_op]
  mt_start as ⟨hC, ⟨hD, ⟨hPSt, ⟨hCSt, hRest⟩⟩⟩⟩
  mt_apply (entails_cut hCode); mt_splitl [hC]; · mt_exact hC
  · mt_intro ⟨#hStr, ⟨#hM, ⟨#hF, #hWk⟩⟩⟩
    mt_apply (entails_cut hData); mt_splitl [hD]; · mt_exact hD
    · mt_intro ⟨hFl, ⟨hSh, ⟨hQp, hQc⟩⟩⟩
      mt_cases hRest as ⟨hR, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hOut, ⟨hErr, hFs⟩⟩⟩⟩⟩⟩
      rw [regsOwnAt_eq, tpidrOwnAt_eq]
      mt_splitl []; · mt_exact hStr
      · mt_splitl []; · mt_exact hM
        · mt_splitl []; · mt_exact hF
          · mt_splitl []; · mt_exact hWk
            · mt_splitl [hFl]; · mt_exact hFl
              · mt_splitl [hSh]; · mt_exact hSh
                · mt_splitl [hQp]; · mt_exact hQp
                  · mt_splitl [hQc]; · mt_exact hQc
                    · mt_splitl [hPSt]; · mt_exact hPSt
                      · mt_splitl [hCSt]; · mt_exact hCSt
                        · mt_splitl [hR]; · mt_exact hR
                          · mt_splitl [hTp]; · mt_exact hTp
                            · mt_splitl [hSas]; · mt_exact hSas
                              · mt_splitl [hSm]; · mt_exact hSm
                                · mt_splitl [hOut]; · mt_exact hOut
                                  · mt_splitl [hErr]; · mt_exact hErr
                                    · mt_exact hFs

/-- Worker thread (`2 ≤ childTid`, `sp = childSp`): calls real V5-verified musl
    `BL strcasecmp("Hello", "hello")` using its `DFrac.own (Qp.half 1)` half of `sharedBuf`,
    transfers that half back to parent via `CompiledLatchInv` (`STLR` + `FUTEX_WAKE_PRIVATE`),
    and exits with `x0 = 0` via `SYS_exit`. -/
private theorem conc_worker_spec (childTid : Tid) (hChildLo : 2 ≤ childTid)
    (γl : CompiledLatchHandle) :
    iprop(strcasecmpCodeRes ∗
          codeWords workerPc concWorkerWords ∗
          CompiledLatchInv nsRoot flagAddr γl concSharedHalf ∗
          erasedTrace ∗
          multiThreaded ∗
          regsOwnAt childTid { concInitRegs with x0 := 0#64, x1 := childSp, x8 := 220#64, sp := childSp } ∗
          exclMonAt childTid none ∗
          concSharedHalf ∗
          mtPtsToBytes qChildAddr (.own 1) qChildBytes ∗
          mtPtsToUninit childStackLo 16 ∗
          LatchProducer γl) ⊢
      wpStop Program.pureMem (termStop concExitPhi) childTid ⊤ workerPc := by
  mt_start as ⟨#hStrCode, ⟨#hWork, ⟨#hLatch, ⟨#hErased, ⟨#hMt,
    ⟨hWR, ⟨hWEx, ⟨hShCh, ⟨hQCh, ⟨hChStack, hProd⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_step; mt_step; mt_norm
  let rbWCall : MachineRegs :=
    { concInitRegs with x0 := sharedBufAddr, x1 := qChildAddr, x8 := 220#64, sp := childSp }
  have hWBl := mtWpU_bl_strcasecmp (Extra := ConcExtra) (m := .div)
    (stop := termStop concExitPhi) (tid := childTid) (E := ⊤) (pc := 0x10f4#64)
    (blWord := wBlWorker) (atom := strcasecmpCanonAtom) (pl := concPlacement)
    (slice := strcasecmpBytes) (rb := rbWCall)
    (p1 := sharedBufAddr) (p2 := qChildAddr)
    (dq1 := .own (Iris.Qp.half 1)) (dq2 := .own 1)
    (s1 := sHello) (s2 := sLower) (r0 := none)
    matches_strcasecmpCanon conc_strcasecmp_realizes (by decide) (by decide)
    (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)
  rw [wpModeStop_div,
      show rbWCall.sp - 16#64 = childStackLo by decide,
      show concPlacement.atomAddr strcasecmpCanonAtom.id = strcasecmpPc from rfl,
      ← strcasecmpCodeRes_eq] at hWBl
  mt_apply hWBl
  mt_splitl []
  · mt_apply (codeWords_lookup (pc := workerPc) (ws := concWorkerWords) 2 rfl (by decide))
    mt_exact hWork
  · mt_splitl [hWR]; · mt_exact hWR
    mt_splitl [hChStack]; · mt_exact hChStack
    mt_splitl []; · mt_exact hStrCode
    mt_splitl [hShCh]; · mt_exact hShCh
    mt_splitl [hQCh]; · mt_exact hQCh
    mt_splitl []; · mt_exact hErased
    mt_splitl [hWEx]; · mt_exact hWEx
    mt_intro %rbW1 %hWPost hWR1 hChStack' hShCh' hQCh' hWEx1
    obtain ⟨_, hx0W⟩ := hWPost
    rw [cStrcasecmp_hello_lower] at hx0W
    mt_step; mt_step; mt_step; mt_norm
    let rbWSig : MachineRegs :=
      { rbW1 with x0 := flagAddr, x8 := 1#64, x19 := rbW1.x0 }
    mt_apply (compiledLatch_stlr_signal_step_div (Extra := ConcExtra)
      (prog := Program.pureMem) (stop := termStop concExitPhi) (tid := childTid)
      (N := nsRoot) (E := ⊤) (pc := 0x1104#64) (flag := flagAddr) (γ := γl)
      (word := wStlrW8X0) (rn := .x0) (rt := .x8) (rb := rbWSig) (r := none) (R := concSharedHalf)
      (F := iprop(codeWords workerPc concWorkerWords ∗ CompiledLatchInv nsRoot flagAddr γl concSharedHalf ∗
        erasedTrace ∗ multiThreaded))
      (by decide) (by decide) (by decide) rfl
      (by simp [rbWSig, MachineRegs.readReg64, MachineRegs.readGpr]) nsRoot.sub_top .rfl ?_)
    · mt_splitl []; · mt_exact hLatch
      mt_splitl []
      · mt_apply (codeWords_lookup (pc := workerPc) (ws := concWorkerWords) 6 rfl (by decide))
        mt_exact hWork
      · mt_splitl [hWR1]; · mt_exact hWR1
        mt_splitl [hWEx1]; · mt_exact hWEx1
        mt_splitl []; · mt_exact hErased
        mt_splitl [hProd]; · mt_exact hProd
        mt_splitl [hShCh']; · mt_exact hShCh'
        mt_frame
    · mt_start as ⟨hWR2, ⟨_, ⟨_, ⟨#hWk', ⟨#hL', ⟨#hTr', #hMt'⟩⟩⟩⟩⟩⟩
      mt_norm; mt_steps; mt_norm
      let rbWWake : MachineRegs :=
        { rbW1 with x0 := flagAddr, x1 := 129#64, x2 := 1#64, x8 := 98#64, x19 := rbW1.x0 }
      mt_apply (compiledLatch_futex_wake_step_lc (Extra := ConcExtra)
        (prog := Program.pureMem) (stop := termStop concExitPhi) (tid := childTid)
        (N := nsRoot) (E := ⊤) (pc := 0x1114#64) (flag := flagAddr) (γ := γl)
        (rb := rbWWake) (R := concSharedHalf)
        (F := iprop(codeWords workerPc concWorkerWords ∗ erasedTrace ∗ multiThreaded))
        rfl (by decide) rfl (show (129#64 : BitVec 64).truncate 32 = FUTEX_WAKE_PRIVATE by decide) rfl .rfl fun n _ => ?_)
      · mt_frame
        mt_apply (codeWords_lookup (pc := workerPc) (ws := concWorkerWords) 10 rfl (by decide))
        mt_exact hWk'
      · mt_start as ⟨_, ⟨hWR3, ⟨#hWk2, ⟨#hTr2, #hMt2⟩⟩⟩⟩
        mt_norm; mt_steps; mt_norm
        mt_apply (wpStop_exit_thread (prog := Program.pureMem) (tid := childTid) (E := ⊤)
          (pc := 0x1120#64)
          (rb := { rbW1 with x0 := rbW1.x0, x1 := 129#64, x2 := 1#64, x8 := 93#64, x19 := rbW1.x0 })
          rfl (by decide) (by dsimp only [Arm64.Process.Tid, mainTid] at hChildLo ⊢; omega) rfl)
        mt_splitl []
        · mt_apply (codeWords_lookup (pc := workerPc) (ws := concWorkerWords) 13 rfl (by decide))
          mt_exact hWk2
        · mt_frame

/-- Parent wait loop (`LDAR` + `CBNZ` + `FUTEX_WAIT_PRIVATE` + `B`): awaits the worker's
    `CompiledLatchInv` signal, rejoins both `DFrac.own (Qp.half 1)` halves of `sharedBuf`
    back into full `.own 1` ownership, and exits with `x0 = 0` via `SYS_exit_group`. -/
private theorem conc_parent_wait_loop_spec (γl : CompiledLatchHandle) (rbP1 : MachineRegs) :
    iprop(codeWords mainPc concMainWords ∗
          CompiledLatchInv nsRoot flagAddr γl concSharedHalf ∗
          erasedTrace ∗
          multiThreaded) ⊢
      iprop(∀ (x0v x1v x2v x3v x8v : BitVec 64),
        (£ 1 : MtIPropFor ConcExtra) -∗
        regsOwnAt mainTid { rbP1 with x0 := x0v, x1 := x1v, x2 := x2v, x3 := x3v, x8 := x8v,
                                      x19 := 0#64, x20 := flagAddr } -∗
        LatchConsumer γl -∗
        concSharedHalf -∗
        ownMtFrag (atTid mainTid (fragStdout [])) -∗
        ownMtFrag (atTid mainTid (fragStderr [])) -∗
        ownMtFrag (atTid mainTid (fragFsEntries (.own 1) (fun _ => none))) -∗
        wpStop Program.pureMem (termStop concExitPhi) mainTid ⊤ waitLoopPc) := by
  let Loop : MtIPropFor ConcExtra := iprop(∀ (x0v x1v x2v x3v x8v : BitVec 64),
    (£ 1 : MtIPropFor ConcExtra) -∗
    regsOwnAt mainTid { rbP1 with x0 := x0v, x1 := x1v, x2 := x2v, x3 := x3v, x8 := x8v,
                                  x19 := 0#64, x20 := flagAddr } -∗
    LatchConsumer γl -∗
    concSharedHalf -∗
    ownMtFrag (atTid mainTid (fragStdout [])) -∗
    ownMtFrag (atTid mainTid (fragStderr [])) -∗
    ownMtFrag (atTid mainTid (fragFsEntries (.own 1) (fun _ => none))) -∗
    wpStop Program.pureMem (termStop concExitPhi) mainTid ⊤ waitLoopPc)
  change _ ⊢ Loop
  mt_start as ⟨#hM0, ⟨#hL0, ⟨#hE0, #hMt0⟩⟩⟩
  mt_loeb as IH
  dsimp only [Loop]
  mt_intro %x0v %x1v %x2v %x3v %x8v hLc hR hC hShP hO hEr hFsL
  let rbL : MachineRegs :=
    { rbP1 with x0 := x0v, x1 := x1v, x2 := x2v, x3 := x3v, x8 := x8v,
                x19 := 0#64, x20 := flagAddr }
  mt_apply (compiledLatch_ldar_poll_step_lc_later (Extra := ConcExtra)
    (prog := Program.pureMem) (stop := termStop concExitPhi) (tid := mainTid)
    (N := nsRoot) (E := ⊤) (pc := waitLoopPc) (flag := flagAddr) (γ := γl)
    (word := wLdarW8X20) (rn := .x20) (rt := .x8) (rb := rbL) (R := concSharedHalf) (L := Loop)
    (F := iprop(codeWords mainPc concMainWords ∗ CompiledLatchInv nsRoot flagAddr γl concSharedHalf ∗
      erasedTrace ∗ multiThreaded ∗ concSharedHalf ∗
      ownMtFrag (atTid mainTid (fragStdout [])) ∗
      ownMtFrag (atTid mainTid (fragStderr [])) ∗
      ownMtFrag (atTid mainTid (fragFsEntries (.own 1) (fun _ => none)))))
    (by decide) (by decide) (by decide) rfl
    nsRoot.sub_top .rfl ?_ fun v hv => ?_)
  · mt_splitl []; · mt_exact hL0
    mt_splitl [hLc]; · mt_exact hLc
    mt_splitl []
    · mt_apply (codeWords_lookup (pc := mainPc) (ws := concMainWords) 12 rfl (by decide))
      mt_exact hM0
    · mt_splitl [hR]; · mt_exact hR
      mt_splitl []; · mt_exact hE0
      mt_splitl [hC]; · mt_exact hC
      mt_splitl []; · mt_exact IH
      mt_splitl []; · mt_exact hM0
      mt_splitl []; · mt_exact hL0
      mt_splitl []; · mt_exact hE0
      mt_splitl []; · mt_exact hMt0
      mt_splitl [hShP]; · mt_exact hShP
      mt_splitl [hO]; · mt_exact hO
      mt_splitl [hEr]; · mt_exact hEr
      mt_exact hFsL
  · -- Unsignaled (`v = 0`): fall through `CBNZ`, run `FUTEX_WAIT_PRIVATE`, branch back to `IH`
    have hrb0' : rbL.writeReg .W32 .x8 0#64 = { rbL with x8 := 0#64 } := by
      simpa using writeReg_w32_x8 rbL 0#32
    rw [hrb0']
    mt_start as ⟨hLc1, ⟨hR1, ⟨hC1, ⟨hIH, ⟨#hM1, ⟨#hL1, ⟨#hE1, ⟨#hMt1, ⟨hShP1, ⟨hO1, ⟨hEr1, hFs1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    mt_norm; mt_step; mt_norm; mt_steps; mt_norm
    let rbWait : MachineRegs :=
      { rbP1 with x0 := flagAddr, x1 := 128#64, x2 := 0#64, x3 := 0#64, x8 := 98#64,
                  x19 := 0#64, x20 := flagAddr }
    mt_apply (compiledLatch_futex_wait_step (Extra := ConcExtra)
      (prog := Program.pureMem) (stop := termStop concExitPhi) (tid := mainTid)
      (N := nsRoot) (E := ⊤) (pc := 0x10cc#64) (flag := flagAddr) (γ := γl)
      (rb := rbWait) (R := concSharedHalf)
      (F := iprop(codeWords mainPc concMainWords ∗ erasedTrace ∗ multiThreaded ∗
        LatchConsumer γl ∗ Loop ∗ concSharedHalf ∗
        ownMtFrag (atTid mainTid (fragStdout [])) ∗
        ownMtFrag (atTid mainTid (fragStderr [])) ∗
        ownMtFrag (atTid mainTid (fragFsEntries (.own 1) (fun _ => none)))))
      rfl (by decide) rfl
      (show ((128#64 : BitVec 64).truncate 32 &&& 0xffffff7f#32) = FUTEX_WAIT by decide)
      rfl rfl nsRoot.sub_top .rfl fun ret _ => ?_)
    · mt_splitl []; · mt_exact hL1
      mt_splitl [hLc1]; · mt_exact hLc1
      mt_splitl []
      · mt_apply (codeWords_lookup (pc := mainPc) (ws := concMainWords) 19 rfl (by decide))
        mt_exact hM1
      · mt_splitl [hR1]; · mt_exact hR1
        mt_splitl []; · mt_exact hE1
        mt_splitl []; · mt_exact hM1
        mt_splitl []; · mt_exact hE1
        mt_splitl []; · mt_exact hMt1
        mt_splitl [hC1]; · mt_exact hC1
        mt_splitl [hIH]; · mt_exact hIH
        mt_splitl [hShP1]; · mt_exact hShP1
        mt_splitl [hO1]; · mt_exact hO1
        mt_splitl [hEr1]; · mt_exact hEr1
        mt_exact hFs1
    · mt_start as ⟨hLc2, ⟨hR2, ⟨#hM2, ⟨#hE2, ⟨#hMt2, ⟨hC2, ⟨hIH2, ⟨hShP2, ⟨hO2, ⟨hEr2, hFs2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      mt_norm; mt_step; mt_norm
      dsimp only [Loop]
      mt_specialize hIH2 with %ret %128#64 %0#64 %0#64 %98#64 hLc2 hR2 hC2 hShP2 hO2 hEr2 hFs2
      mt_exact hIH2
  · -- Signaled (`v ≠ 0`): received worker's `sharedBuf` half `concSharedHalf`!
    have hrbV' : rbL.writeReg .W32 .x8 (v.zeroExtend 64) = { rbL with x8 := v.zeroExtend 64 } := by
      simpa using writeReg_w32_x8 rbL v
    rw [hrbV']
    mt_start as ⟨_, ⟨hR1, ⟨hShFromW, ⟨_, ⟨_, ⟨#hM1, ⟨#hL1, ⟨#hE1, ⟨#hMt1, ⟨hShP1, ⟨hO1, ⟨hEr1, hFs1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    mt_norm
    -- Rejoin parent's half + worker's half back into full `.own 1` ownership of `sharedBuf`!
    mt_apply (entails_cut (mtPtsToBytes_rejoin_halves (Extra := ConcExtra) sharedBufAddr sharedBufBytes))
    mt_splitl [hShP1, hShFromW]; · mt_frame
    · mt_intro hSharedRejoined
      mt_apply (wpStop_cbnz_w8_p20_nz (rb := { rbL with x8 := v.zeroExtend 64 }) (by simpa using hv))
      mt_splitl []
      · mt_apply (codeWords_lookup (pc := mainPc) (ws := concMainWords) 13 rfl (by decide))
        mt_exact hM1
      · mt_splitl []; · mt_exact hE1
        mt_splitl [hR1]; · mt_exact hR1
        mt_intro hR2
        mt_norm; mt_steps; mt_norm
        mt_apply (wpStop_exit_group_multi (prog := Program.pureMem)
          (Φ_exit := concExitPhi) (tid := mainTid) (E := ⊤) (pc := 0x10dc#64)
          (rb := { rbP1 with x0 := 0#64, x1 := x1v, x2 := x2v, x3 := x3v, x8 := 94#64,
                             x19 := 0#64, x20 := flagAddr })
          (outBytes := []) (errBytes := []) (dq := .own 1) (entries := fun _ => none)
          rfl (by decide) rfl
          (fun _ _ _ => ⟨rfl, rfl, rfl, Or.inl (show (0#64 &&& 0xff#64) = 0#64 by decide)⟩))
        mt_splitl []
        · mt_apply (codeWords_lookup (pc := mainPc) (ws := concMainWords) 23 rfl (by decide))
          mt_exact hM1
        · mt_splitl [hR2]; · mt_exact hR2
          mt_splitl [hO1]; · mt_exact hO1
          mt_splitl [hEr1]; · mt_exact hEr1
          mt_splitl [hFs1]; · mt_exact hFs1
          mt_splitl []; · mt_exact hMt1
          mt_exact hE1

/-- Clean `SYS_exit_group(11)` handler when `SYS_clone` returns `-EAGAIN` or `-ENOMEM`. -/
private theorem conc_fail_spec (err : BitVec 64)
    (herr : err = -Arm64.EAGAIN ∨ err = -ENOMEM) :
    iprop(codeWords (Extra := ConcExtra) mainPc concMainWords ∗
          codeWords failPc concFailWords ∗
          erasedTrace ∗
          singleThread (.own 1) ∗
          regsOwnAt mainTid { concInitRegs with x0 := err, x1 := childSp, x8 := 220#64 } ∗
          ownMtFrag (atTid mainTid (fragStdout [])) ∗
          ownMtFrag (atTid mainTid (fragStderr [])) ∗
          ownMtFrag (atTid mainTid (fragFsEntries (.own 1) (fun _ => none)))) ⊢
      wpStop (Extra := ConcExtra) Program.pureMem (termStop concExitPhi) mainTid ⊤ 0x1094#64 := by
  mt_start as ⟨#hMain, ⟨#hFail, ⟨#hErased, ⟨hSingle', ⟨hPR, ⟨hOut, ⟨hErr, hFs⟩⟩⟩⟩⟩⟩⟩
  rcases herr with rfl | rfl <;> (
    mt_norm; mt_steps; mt_norm
    mt_apply (wpStop_exit_group_single (prog := Program.pureMem)
      (Φ_exit := concExitPhi) (tid := mainTid) (E := ⊤) (pc := 0x10e8#64)
      (rb := { concInitRegs with x0 := 11#64, x1 := childSp, x8 := 94#64 })
      (outBytes := []) (errBytes := []) (dq := .own 1) (sdq := .own 1)
      (entries := fun _ => none) rfl (by decide) rfl
      (fun _ _ _ => ⟨rfl, rfl, rfl, Or.inr (show (11#64 &&& 0xff#64) = 11#64 by decide)⟩))
    mt_splitl []
    · mt_apply (codeWords_lookup (pc := failPc) (ws := concFailWords) 2 rfl (by decide))
      mt_exact hFail
    · mt_splitl [hPR]; · mt_exact hPR
      mt_splitl [hOut]; · mt_exact hOut
      mt_splitl [hErr]; · mt_exact hErr
      mt_splitl [hFs]; · mt_exact hFs
      mt_splitl [hSingle']; · mt_exact hSingle'
      mt_exact hErased)

/-- Closed 2-thread fractional shared-read `ProcessPartialRunsTo` theorem:
    both threads concurrently call real ProofLib V5-verified musl `strcasecmp` (`stackNeed = 16`)
    on the SAME shared string buffer `"Hello\0"` via `DFrac.own (Iris.Qp.half 1)` with zero
    locking, synchronize via `CompiledLatchInv` (`STLR` + `FUTEX_WAKE_PRIVATE` / `LDAR` +
    `FUTEX_WAIT_PRIVATE`), rejoin both halves back into full `.own 1` ownership, and exit with `0`. -/
public theorem concurrent_strcasecmp_shared_ro_partialRunsTo :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle concStrcasecmpInitState)
      concStrcasecmpOutcomePost (fun _ => False) (fun _ _ => True) := by
  obtain ⟨hrun, hva, hsig, hrel, hdisc, hdit, hmon⟩ := concStrcasecmpInitState_valid
  have hhw : MtHwMonRel .conc (GhostMtState.ofSingle concStrcasecmpInitState) (atTid mainTid concInitFrag) := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [mtExclMonAddrUnknownOnly_atTid_iff]; trivial
    · intro t _ _; dsimp only [atTid, toThreadCpu]; split <;> trivial
    · intro t; dsimp only [atTid, toThreadCpu]; split <;> trivial
    · intro t ⟨_, hc⟩; dsimp only [atTid, toThreadCpu] at hc; split at hc <;> cases hc
    · intro ag hag; cases hag
    · intro ag hag; cases hag
    · intro ag hag; cases hag
  refine mt_wp_adequacy_processPartialRunsTo_erased_excl (Extra := ConcExtra)
    hrun hva hsig hrel hdisc hdit ?_ hmon (hhw := hhw)
  rw [wpGen_eq]
  simp only [_root_.and_true]
  mt_start as ⟨hSingle, ⟨hFrag, ⟨#hErased, hExcl⟩⟩⟩
  mt_apply (entails_cut conc_unpack_initFrag); mt_splitl [hFrag]; · mt_exact hFrag
  · mt_intro ⟨#hStrCode, ⟨#hMain, ⟨#hFail, ⟨#hWork, ⟨hFlagPt, ⟨hSharedFull, ⟨hQPar, ⟨hQCh,
      ⟨hParStack, ⟨hChStack, ⟨hRegs, ⟨hTp, ⟨hSas, ⟨hSm, ⟨hOut, ⟨hErr, hFs⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    -- Split `sharedBuf` (`"Hello\0"`) from `.own 1` into TWO concurrent read-only halves!
    mt_apply (entails_cut (by rw [mtPtsToBytes_split_halves (Extra := ConcExtra) sharedBufAddr sharedBufBytes] :
      mtPtsToBytes (Extra := ConcExtra) sharedBufAddr (.own 1) sharedBufBytes ⊢ _))
    mt_splitl [hSharedFull]; · mt_exact hSharedFull
    · mt_intro ⟨hShPar, hShCh⟩
      -- Allocate `CompiledLatchInv` transferring worker's `sharedBuf` half back to parent!
      mt_apply (entails_cut (compiledLatch_alloc (Extra := ConcExtra) nsRoot ⊤
        (flag := flagAddr) concSharedHalf (by decide) (by decide)))
      mt_splitl [hFlagPt]; · mt_exact hFlagPt
      · mt_intro hAF; mt_mod hAF as hLatch0
        mt_cases hLatch0 as ⟨%γl, ⟨#hLatch, ⟨hProd, hCons⟩⟩⟩
        mt_modintro
        rw [show concStrcasecmpInitState.pc = mainPc from rfl]
        mt_steps; mt_norm
        -- Spawn worker thread (`tid = 2`) via `SYS_clone(0x50f00, childSp)`
        mt_apply (wpStop_clone_first_sysvsem (prog := Program.pureMem) (tid := mainTid)
          (E := ⊤) (pc := 0x1090#64)
          (rb := { concInitRegs with x0 := 0x50f00#64, x1 := childSp, x8 := 220#64 })
          (dq := .discard) (tp := 0#64) (sas := {}) (sm := 0#64) rfl (by decide) rfl rfl)
        mt_splitl []
        · mt_apply (codeWords_lookup (pc := mainPc) (ws := concMainWords) 4 rfl (by decide))
          mt_exact hMain
        · mt_splitl [hRegs]; · mt_exact hRegs
          mt_splitl [hTp]; · mt_exact hTp
          mt_splitl [hSas]; · mt_exact hSas
          mt_splitl [hSm]; · mt_exact hSm
          mt_splitl [hSingle]; · mt_exact hSingle
          mt_splitl []; · mt_exact hErased
          mt_splitl [hShCh, hQCh, hChStack, hProd]
          · -- Worker thread (`2 ≤ childTid`)
            mt_intro %childTid %hChildLo ⟨#hMt, ⟨hWR, ⟨_, ⟨_, ⟨_, ⟨_, hWEx⟩⟩⟩⟩⟩⟩
            mt_norm; mt_step; mt_norm
            mt_apply (conc_worker_spec childTid hChildLo γl)
            mt_splitl []; · mt_exact hStrCode
            mt_splitl []; · mt_exact hWork
            mt_splitl []; · mt_exact hLatch
            mt_splitl []; · mt_exact hErased
            mt_splitl []; · mt_exact hMt
            mt_splitl [hWR]; · mt_exact hWR
            mt_splitl [hWEx]; · mt_exact hWEx
            mt_splitl [hShCh]; · mt_exact hShCh
            mt_splitl [hQCh]; · mt_exact hQCh
            mt_splitl [hChStack]; · mt_exact hChStack
            mt_exact hProd
          · -- Parent thread (`tid = 1`)
            mt_intro ⟨_, ⟨_, ⟨_, ⟨_, hBranch⟩⟩⟩⟩
            mt_cases hBranch as (⟨%retTid, ⟨%hret, ⟨#hMt, hPR⟩⟩⟩ | ⟨%err, ⟨%herr, ⟨hSingle', hPR⟩⟩⟩)
            · mt_norm
              have hRetNz : (BitVec.ofNat 64 retTid == 0#64) = false := by
                refine beq_eq_false_iff_ne.mpr fun h => ?_
                have hnat := congrArg BitVec.toNat h
                simp only [BitVec.toNat_ofNat] at hnat
                have ⟨hlo, hhi⟩ := hret
                dsimp only [Arm64.Process.Tid] at hlo hhi
                unfold Arm64.Process.PID_MAX_LIMIT at hhi
                rw [Nat.mod_eq_of_lt (by omega)] at hnat
                omega
              have hRetPos : (BitVec.ofNat 64 retTid).getLsbD 63 = false := by
                rw [BitVec.getLsbD_ofNat]
                have hhi := hret.2
                dsimp only [Arm64.Process.Tid] at hhi
                unfold Arm64.Process.PID_MAX_LIMIT at hhi
                have hlt : (retTid : Nat) < 2 ^ 63 := Nat.lt_trans hhi (by decide)
                simp [Nat.testBit_lt_two_pow hlt]
              have hevalCbz : evalPureWord? 0x1094#64 0xb40002c0#32
                  { concInitRegs with x0 := BitVec.ofNat 64 retTid, x1 := childSp, x8 := 220#64 } =
                  some (0x1098#64, { concInitRegs with x0 := BitVec.ofNat 64 retTid, x1 := childSp, x8 := 220#64 }) := by
                dsimp only [evalPureWord?]
                rw [show Arm64.decode 0xb40002c0#32 = some (.cbz .W64 false .x0 0x58#64) by decide]
                dsimp only [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg64,
                  MachineRegs.readGpr]
                change some (if (BitVec.ofNat 64 retTid == 0#64) = true then _ else _, _) = _
                rw [hRetNz]; rfl
              have hevalTbnz : evalPureWord? 0x1098#64 0xb7f80240#32
                  { concInitRegs with x0 := BitVec.ofNat 64 retTid, x1 := childSp, x8 := 220#64 } =
                  some (0x109c#64, { concInitRegs with x0 := BitVec.ofNat 64 retTid, x1 := childSp, x8 := 220#64 }) := by
                dsimp only [evalPureWord?]
                rw [show Arm64.decode 0xb7f80240#32 = some (.tbz .W64 true .x0 63 0x48#64) by decide]
                dsimp only [isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr]
                change some (if ((BitVec.ofNat 64 retTid).getLsbD 63 == true) = true then _ else _, _) = _
                rw [hRetPos]; rfl
              mt_step using hevalCbz; mt_step using hevalTbnz; mt_step; mt_step; mt_norm
              let rbPCall : MachineRegs :=
                { concInitRegs with x0 := sharedBufAddr, x1 := qParentAddr, x8 := 220#64 }
              have hPBl := mtWpU_bl_strcasecmp (Extra := ConcExtra) (m := .div)
                (stop := termStop concExitPhi) (tid := mainTid) (E := ⊤) (pc := 0x10a4#64)
                (blWord := wBlParent) (atom := strcasecmpCanonAtom) (pl := concPlacement)
                (slice := strcasecmpBytes) (rb := rbPCall)
                (p1 := sharedBufAddr) (p2 := qParentAddr)
                (dq1 := .own (Iris.Qp.half 1)) (dq2 := .own 1)
                (s1 := sHello) (s2 := sUpper) (r0 := none)
                matches_strcasecmpCanon conc_strcasecmp_realizes (by decide) (by decide)
                (by decide) (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide)
              rw [wpModeStop_div,
                  show rbPCall.sp - 16#64 = parentStackLo by decide,
                  show concPlacement.atomAddr strcasecmpCanonAtom.id = strcasecmpPc from rfl,
                  ← strcasecmpCodeRes_eq] at hPBl
              mt_apply hPBl
              mt_splitl []
              · mt_apply (codeWords_lookup (pc := mainPc) (ws := concMainWords) 9 rfl (by decide))
                mt_exact hMain
              · mt_splitl [hPR]; · mt_exact hPR
                mt_splitl [hParStack]; · mt_exact hParStack
                mt_splitl []; · mt_exact hStrCode
                mt_splitl [hShPar]; · mt_exact hShPar
                mt_splitl [hQPar]; · mt_exact hQPar
                mt_splitl []; · mt_exact hErased
                mt_splitl [hExcl]; · mt_exact hExcl
                mt_intro %rbP1 %hPPost hPR1 hParStack' hShPar' hQPar' _
                obtain ⟨_, hx0P⟩ := hPPost
                rw [cStrcasecmp_hello_upper] at hx0P
                mt_step; mt_step with hLcW; mt_norm
                rw [hx0P]
                mt_apply (entails_cut (conc_parent_wait_loop_spec γl rbP1))
                mt_splitl []; · mt_frame
                · mt_intro hLRun
                  mt_specialize hLRun with %0#64 %rbP1.x1 %rbP1.x2 %rbP1.x3 %rbP1.x8
                    hLcW hPR1 hCons hShPar' hOut hErr hFs
                  mt_exact hLRun
            · mt_apply (conc_fail_spec err herr)
              mt_splitl []; · mt_exact hMain
              mt_splitl []; · mt_exact hFail
              mt_splitl []; · mt_exact hErased
              mt_splitl [hSingle']; · mt_exact hSingle'
              mt_splitl [hPR]; · mt_exact hPR
              mt_splitl [hOut]; · mt_exact hOut
              mt_splitl [hErr]; · mt_exact hErr
              mt_exact hFs

end VerifiedLibraries.Musl
