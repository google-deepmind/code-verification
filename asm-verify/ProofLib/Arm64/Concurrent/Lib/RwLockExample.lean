/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process.MtSemantics
public import Arm64.Trusted.Process.Semantics
public import AsmCore.Process.Elf64
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.FutexSync
public import ProofLib.Arm64.Concurrent.Lib.RwLock
import ProofLib.Arm64.Concurrent.Lib.Ghost
import ProofLib.Arm64.Concurrent.Lib.SyscallSteps
import ProofLib.Arm64.Core.Model
import ProofLib.Arm64.Core.MtAdequacyUnified

/-!
# Closed End-to-End 2-Thread `RwLock` + `FutexLatch` Example

Self-contained 2-thread AArch64 machine-code example under `Program.pureMem` with real `SYS_clone`
exercising `RwLock` (`rwLock_newLock`, `rwLock_write_acquire`, `rwLock_write_release`,
`rwLock_read_acquire`, `rwLock_read_release`) and `FutexLatch` (`futexLatch_alloc`,
`futexLatch_signal`, `futexLatch_wait`):

- **Main (`tid = 1`)** initializes `RwLock` at `rwLockAddr` protecting `rwCellAddr` (initially `0`)
  and fractional `GhostVarUR (BitVec 32)`, then spawns Worker via `SYS_clone` (exiting with `11`
  (`EAGAIN`) at `rwFailAddr` if `SYS_clone` fails).
- **Worker (`tid = 2`)** acquires the write lock, stores `42` to `rwCellAddr`, updates the shared
  ghost variable `0 ↦ 42`, releases the write lock, performs a concurrent fractional read, signals
  `FutexLatch` transferring `ghostHalf γ 42#32`, and calls `SYS_exit(0)`.
- **Main (`tid = 1`)** concurrently performs a fractional read, joins Worker via `futexLatch_wait`,
  performs a post-join fractional read (guaranteed by `ghostVar_agree` to load `42` into `w22`),
  releases the read lock, and exits via `SYS_exit_group(42)`.

Closes into `rwLock_example_adequacy` and `rwLock_example_partialRunsTo`.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Concurrent.Lib

open _root_.Arm64 _root_.Arm64.Process AtomSep AtomSep.MtIris Iris Iris.BI

private local instance {Extra : Nat → Iris.GFunctor} :
    Std.Associative (BIBase.sep (PROP := MtIPropFor Extra)) where
  assoc P Q R := (BI.sep_assoc (P := P) (Q := Q) (R := R)).to_eq

private local instance {Extra : Nat → Iris.GFunctor} :
    Std.Commutative (BIBase.sep (PROP := MtIPropFor Extra)) where
  comm P Q := (BI.sep_comm (P := P) (Q := Q)).to_eq

public section

/-! ## Concrete Program Layout & Initial Machine State -/

@[expose] def rwMainAddr     : BitVec 64 := 0x1000#64
@[expose] def rwWorkerAddr   : BitVec 64 := 0x1100#64
@[expose] def rwFailAddr     : BitVec 64 := 0x1200#64
@[expose] def rwWriteAcqAddr : BitVec 64 := 0x1300#64
@[expose] def rwWriteRelAddr : BitVec 64 := 0x1400#64
@[expose] def rwReadAcqAddr  : BitVec 64 := 0x1500#64
@[expose] def rwReadRelAddr  : BitVec 64 := 0x1600#64
@[expose] def rwSigAddr      : BitVec 64 := 0x1700#64
@[expose] def rwWaitAddr     : BitVec 64 := 0x1800#64
@[expose] def rwLockAddr     : BitVec 64 := 0x2000#64
@[expose] def rwCellAddr     : BitVec 64 := 0x2004#64
@[expose] def rwDoneAddr     : BitVec 64 := 0x2008#64

/-- Main thread machine code (`rwMainAddr = 0x1000`):
    init RwLock -> `SYS_clone` -> concurrent read -> `futexLatch_wait` -> final read ->
    `SYS_exit_group(42)` (or `rwFailAddr` on clone error). -/
@[expose] def rwMainWords : List (BitVec 32) :=
  [ 0xd2840000#32  -- 0x1000: movz x0, #0x2000           (rwLockAddr)
  , 0x940000ff#32  -- 0x1004: bl   0x1400                (rwLock_newLock / rwWriteRelAddr)
  , 0xd281e000#32  -- 0x1008: movz x0, #0x0f00
  , 0xf2a00020#32  -- 0x100c: movk x0, #1, lsl #16       (x0 := CLONE_THREAD_REQUIRED)
  , 0xd2800001#32  -- 0x1010: movz x1, #0                (child_stack := 0)
  , 0xd2801b88#32  -- 0x1014: movz x8, #220              (SYS_CLONE)
  , 0xd4000001#32  -- 0x1018: svc  #0
  , 0xb4000720#32  -- 0x101c: cbz  x0, 0x1100            (child -> rwWorkerAddr)
  , 0xb7f80f00#32  -- 0x1020: tbnz x0, #63, 0x1200       (error -> rwFailAddr)
  , 0xd2840000#32  -- 0x1024: movz x0, #0x2000           (rwLockAddr)
  , 0x94000136#32  -- 0x1028: bl   0x1500                (rwLock_read_acquire #1)
  , 0xd2840082#32  -- 0x102c: movz x2, #0x2004           (rwCellAddr)
  , 0xb9400041#32  -- 0x1030: ldr  w1, [x2]              (concurrent fractional read)
  , 0x94000173#32  -- 0x1034: bl   0x1600                (rwLock_read_release #1)
  , 0xd2840100#32  -- 0x1038: movz x0, #0x2008           (rwDoneAddr)
  , 0x940001f1#32  -- 0x103c: bl   0x1800                (futexLatch_wait)
  , 0xd2840000#32  -- 0x1040: movz x0, #0x2000           (rwLockAddr)
  , 0x9400012f#32  -- 0x1044: bl   0x1500                (rwLock_read_acquire #2)
  , 0xd2840082#32  -- 0x1048: movz x2, #0x2004           (rwCellAddr)
  , 0xb9400056#32  -- 0x104c: ldr  w22, [x2]             (post-join fractional read -> 42)
  , 0x9400016c#32  -- 0x1050: bl   0x1600                (rwLock_read_release #2)
  , 0x910002c0#32  -- 0x1054: add  x0, x22, #0           (x0 := x22 = 42)
  , 0xd2800bc8#32  -- 0x1058: movz x8, #94               (SYS_EXIT_GROUP)
  , 0xd4000001#32  -- 0x105c: svc  #0
  ]

/-- Worker thread machine code (`rwWorkerAddr = 0x1100`):
    write-acquire -> store `42` -> write-release -> read-acquire -> fractional load ->
    read-release -> `futexLatch_signal` -> `SYS_exit(0)`. -/
@[expose] def rwWorkerWords : List (BitVec 32) :=
  [ 0xd2840000#32  -- 0x1100: movz x0, #0x2000           (rwLockAddr)
  , 0x9400007f#32  -- 0x1104: bl   0x1300                (rwLock_write_acquire)
  , 0xd2840082#32  -- 0x1108: movz x2, #0x2004           (rwCellAddr)
  , 0x52800541#32  -- 0x110c: movz w1, #42
  , 0xb9000041#32  -- 0x1110: str  w1, [x2]              (exclusive write 42)
  , 0x940000bb#32  -- 0x1114: bl   0x1400                (rwLock_write_release)
  , 0x940000fa#32  -- 0x1118: bl   0x1500                (rwLock_read_acquire)
  , 0xd2840082#32  -- 0x111c: movz x2, #0x2004           (rwCellAddr)
  , 0xb9400041#32  -- 0x1120: ldr  w1, [x2]              (concurrent fractional read)
  , 0x94000137#32  -- 0x1124: bl   0x1600                (rwLock_read_release)
  , 0xd2840100#32  -- 0x1128: movz x0, #0x2008           (rwDoneAddr)
  , 0x94000175#32  -- 0x112c: bl   0x1700                (futexLatch_signal)
  , 0xd2800000#32  -- 0x1130: movz x0, #0
  , 0xd2800ba8#32  -- 0x1134: movz x8, #93               (SYS_EXIT)
  , 0xd4000001#32  -- 0x1138: svc  #0
  ]

/-- Clone-failure exit stub (`rwFailAddr = 0x1200`): `SYS_exit_group(11)` (`EAGAIN`). -/
@[expose] def rwFailWords : List (BitVec 32) :=
  [ 0xd2800160#32  -- 0x1200: movz x0, #11               (EAGAIN)
  , 0xd2800bc8#32  -- 0x1204: movz x8, #94               (SYS_EXIT_GROUP)
  , 0xd4000001#32  -- 0x1208: svc  #0
  ]

@[expose] def rwCodeSegs : List (BitVec 64 × List (BitVec 8)) :=
  [ (rwMainAddr, wordsToBytes rwMainWords), (rwWorkerAddr, wordsToBytes rwWorkerWords)
  , (rwFailAddr, wordsToBytes rwFailWords), (rwWriteAcqAddr, wordsToBytes rwLockWriteAcquireWords)
  , (rwWriteRelAddr, wordsToBytes rwLockWriteReleaseWords), (rwReadAcqAddr, wordsToBytes rwLockReadAcquireWords)
  , (rwReadRelAddr, wordsToBytes rwLockReadReleaseWords), (rwSigAddr, wordsToBytes futexLatchSignalWords)
  , (rwWaitAddr, wordsToBytes futexLatchWaitWords) ]

@[expose] def rwLookupSeg : List (BitVec 64 × List (BitVec 8)) → BitVec 64 → Option (BitVec 8)
  | [], _ => none
  | (base, bs) :: rest, a =>
      if h : (a - base).toNat < bs.length then some (bs[(a - base).toNat]'h) else rwLookupSeg rest a

@[expose] def rwInitPerm (a : BitVec 64) : Option Perm :=
  if 0x1000 ≤ a.toNat ∧ a.toNat < 0x1900 then some .rx
  else if 0x2000 ≤ a.toNat ∧ a.toNat < 0x200c then some .rw else none

@[expose] def rwInitBytes (a : BitVec 64) : BitVec 8 := (rwLookupSeg rwCodeSegs a).getD 0#8

@[expose] def rwInitFds (fd : BitVec 64) : Option FdEntry :=
  if fd = 1#64 ∨ fd = 2#64 then some stdioOutFd else none

/-- Concrete initial single-thread state for the 2-thread `RwLock` + `FutexLatch` example. -/
@[expose] def rwLockInitState : Arm64.State :=
  { pc := rwMainAddr, mem := Mem.ofFn rwInitBytes rwInitPerm,
    os := { fs := AsmCore.Process.initFsState {} }, status := .Running, cpu := CpuProfile.armv8_1 }

/-- Postcondition for `rwLock_example_adequacy`: clean exit (`signal = none`, empty stdio),
    exit code `42` when `SYS_clone` spawned Worker, or `11` (`EAGAIN`) on failure. -/
@[expose] def rwLockExitSpec (_ms' : MtState) (term : TermOutcome) (_tr : List Arm64.Effect) : Prop :=
  ∃ out : ProcessOutcome,
    term = .exited out ∧ out.signal = none ∧ out.stdout = [] ∧ out.stderr = [] ∧
    (out.exitCode = 42#64 ∨ out.exitCode = 11#64)

/-- `ProcessPartialRunsTo` outcome postcondition for `rwLock_example_partialRunsTo`. -/
@[expose] def rwLockOutcomePost (out : ProcessOutcome) : Prop :=
  out.signal = none ∧ out.stdout = [] ∧ out.stderr = [] ∧ (out.exitCode = 42#64 ∨ out.exitCode = 11#64)

end -- public section (definitions)

/-! ## Private Ghost-State, Framing, & Step Combinators -/

private abbrev RwExExtra : Nat → Iris.GFunctor :=
  consExtra RwFracUR (consExtra (GhostVarUR (BitVec 32))
    (consExtra (OneShotUR Unit) (consExtra ExclTokUR emptyExtra)))

private abbrev RwProp := MtIPropFor RwExExtra

private theorem qp_half_add (q1 q2 : Iris.Qp) :
    Iris.Qp.half (q1 + q2) = Iris.Qp.half q1 + Iris.Qp.half q2 := by
  rw [Iris.Qp.ext_iff, Iris.Qp.val_half, Iris.Qp.val_add, Iris.Qp.val_add,
    Iris.Qp.val_half, Iris.Qp.val_half, Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]

/-- Resource protected by the `RwLock`: fractional `rwCellAddr` + proportional `GhostVarUR` share. -/
private def rwCellRes (γ : Iris.GName) (v : BitVec 32) (q : Iris.Qp) : RwProp :=
  iprop(ptsTo32 rwCellAddr (.own q) v ∗ ghostVar γ (.own (Iris.Qp.half q)) v)

private theorem rwCellRes_split (γ : Iris.GName) :
    ∀ (v : BitVec 32) (q1 q2 : Iris.Qp),
      rwCellRes γ v (q1 + q2) ⊣⊢ iprop(rwCellRes γ v q1 ∗ rwCellRes γ v q2) := by
  intro v q1 q2; unfold rwCellRes
  have hgv : ghostVar (Extra := RwExExtra) γ (.own (Iris.Qp.half (q1 + q2))) v =
      iprop(ghostVar γ (.own (Iris.Qp.half q1)) v ∗ ghostVar γ (.own (Iris.Qp.half q2)) v) := by
    rw [qp_half_add]; exact ghostVar_op γ (.own (Iris.Qp.half q1)) (.own (Iris.Qp.half q2)) v
  rw [hgv]
  exact ⟨BIBase.Entails.trans (BI.sep_mono_left (ptsTo32_frac_split rwCellAddr v q1 q2).1) (BIBase.Entails.of_eq (by ac_rfl)),
    BIBase.Entails.trans (BIBase.Entails.of_eq (by ac_rfl)) (BI.sep_mono_left (ptsTo32_frac_split rwCellAddr v q1 q2).2)⟩

private def rwCodeEnv : RwProp :=
  iprop(erasedTrace ∗
    codeWords rwMainAddr rwMainWords ∗ codeWords rwWorkerAddr rwWorkerWords ∗
    codeWords rwFailAddr rwFailWords ∗ codeWords rwWriteAcqAddr rwLockWriteAcquireWords ∗
    codeWords rwWriteRelAddr rwLockWriteReleaseWords ∗ codeWords rwReadAcqAddr rwLockReadAcquireWords ∗
    codeWords rwReadRelAddr rwLockReadReleaseWords ∗ codeWords rwSigAddr futexLatchSignalWords ∗
    codeWords rwWaitAddr futexLatchWaitWords)

private instance : Iris.BI.Persistent rwCodeEnv := by unfold rwCodeEnv; infer_instance

private def rwSharedEnv (γ : Iris.GName) (γrw : RwHandle) (γl : LatchHandle) : RwProp :=
  iprop(rwCodeEnv ∗ isRwLock (nsLeft nsRoot) γrw rwLockAddr (rwCellRes γ) ∗
    isFutexLatch (nsRight nsRoot) γl rwDoneAddr (ghostHalf γ 42#32))

private instance (γ : Iris.GName) (γrw : RwHandle) (γl : LatchHandle) :
    Iris.BI.Persistent (rwSharedEnv γ γrw γl) := by unfold rwSharedEnv; infer_instance

private def mainIo (entries : FsPath → Option FsEntry) : RwProp :=
  iprop(ownMtFrag (atTid mainTid (fragStdout [])) ∗ ownMtFrag (atTid mainTid (fragStderr [])) ∗
    ownMtFrag (atTid mainTid (fragFsEntries (.own 1) entries)))

private def mainCloneRes : RwProp :=
  iprop(tpidrOwnAt mainTid .discard 0#64 ∗ ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
    ownMtFrag (atTid mainTid (fragSigMask 0#64)))

private theorem pers_dup2 {C A B : RwProp} [Iris.BI.Persistent C] (hA : C ⊢ A) (hB : C ⊢ B) :
    C ⊢ iprop(A ∗ B ∗ C) :=
  BIBase.Entails.trans BI.persistent_sep_dup_mp
    (BI.sep_mono hA (BIBase.Entails.trans BI.persistent_sep_dup_mp (BI.sep_mono_left hB)))

private theorem pers_dup3 {C A B D : RwProp} [Iris.BI.Persistent C]
    (hA : C ⊢ A) (hB : C ⊢ B) (hD : C ⊢ D) : C ⊢ iprop(A ∗ B ∗ D ∗ C) :=
  BIBase.Entails.trans BI.persistent_sep_dup_mp (BI.sep_mono hA (pers_dup2 hB hD))

private theorem pure_extract_keep {φ : Prop} {P Q R : RwProp}
    (h : P ⊢ ⌜φ⌝) (hcont : φ → iprop(P ∗ R) ⊢ Q) : iprop(P ∗ R) ⊢ Q :=
  BIBase.Entails.trans (BI.sep_mono_left (BIBase.Entails.trans (BI.and_intro h BIBase.Entails.rfl) BI.persistent_and_sep_mp))
    (BIBase.Entails.trans (BIBase.Entails.of_eq (by ac_rfl)) (mtU_sep_pure_elim_l hcont))

private theorem acPerm {P Q R : RwProp} (h : P = Q) (hQ : Q ⊢ R) : P ⊢ R :=
  BIBase.Entails.trans (BIBase.Entails.of_eq h) hQ

private theorem sep_drop_l {P Q R : RwProp} (h : Q ⊢ R) : iprop(P ∗ Q) ⊢ R :=
  BIBase.Entails.trans BI.sep_elim_right h

private theorem sep_elim_ac {P Q : RwProp} (R : RwProp) (h : P = iprop(Q ∗ R)) : P ⊢ Q :=
  acPerm h BI.sep_elim_left

private theorem sep_r5 {A1 A2 A3 A4 A5 P Q : RwProp} (h : P ⊢ Q) :
    iprop(A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ P) ⊢ iprop(A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ Q) :=
  BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right h))))

private theorem sep_r7 {A1 A2 A3 A4 A5 A6 A7 P Q : RwProp} (h : P ⊢ Q) :
    iprop(A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ P) ⊢ iprop(A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ Q) :=
  BI.sep_mono_right (BI.sep_mono_right (sep_r5 h))

private theorem rwCodeEnv_erased : rwCodeEnv ⊢ erasedTrace := by unfold rwCodeEnv; exact BI.sep_elim_left
private theorem rwCodeEnv_main (i : Nat) {addr : BitVec 64} {w : BitVec 32}
    (hg : rwMainWords[i]? = some w) (ha : addr = rwMainAddr + BitVec.ofNat 64 (4 * i)) :
    rwCodeEnv ⊢ codeWord addr w :=
  BIBase.Entails.trans (by unfold rwCodeEnv; exact sep_drop_l BI.sep_elim_left) (codeWords_lookup i hg ha)
private theorem rwCodeEnv_worker (i : Nat) {addr : BitVec 64} {w : BitVec 32}
    (hg : rwWorkerWords[i]? = some w) (ha : addr = rwWorkerAddr + BitVec.ofNat 64 (4 * i)) :
    rwCodeEnv ⊢ codeWord addr w :=
  BIBase.Entails.trans (by unfold rwCodeEnv; exact sep_drop_l (sep_drop_l BI.sep_elim_left)) (codeWords_lookup i hg ha)
private theorem rwCodeEnv_fail (i : Nat) {addr : BitVec 64} {w : BitVec 32}
    (hg : rwFailWords[i]? = some w) (ha : addr = rwFailAddr + BitVec.ofNat 64 (4 * i)) :
    rwCodeEnv ⊢ codeWord addr w :=
  BIBase.Entails.trans (by unfold rwCodeEnv; exact sep_drop_l (sep_drop_l (sep_drop_l BI.sep_elim_left))) (codeWords_lookup i hg ha)
private theorem rwCodeEnv_writeAcq : rwCodeEnv ⊢ codeWords rwWriteAcqAddr rwLockWriteAcquireWords := by
  unfold rwCodeEnv; exact sep_drop_l (sep_drop_l (sep_drop_l (sep_drop_l BI.sep_elim_left)))
private theorem rwCodeEnv_writeRel : rwCodeEnv ⊢ codeWords rwWriteRelAddr rwLockWriteReleaseWords := by
  unfold rwCodeEnv; exact sep_drop_l (sep_drop_l (sep_drop_l (sep_drop_l (sep_drop_l BI.sep_elim_left))))
private theorem rwCodeEnv_readAcq : rwCodeEnv ⊢ codeWords rwReadAcqAddr rwLockReadAcquireWords := by
  unfold rwCodeEnv; exact sep_drop_l (sep_drop_l (sep_drop_l (sep_drop_l (sep_drop_l (sep_drop_l BI.sep_elim_left)))))
private theorem rwCodeEnv_readRel : rwCodeEnv ⊢ codeWords rwReadRelAddr rwLockReadReleaseWords := by
  unfold rwCodeEnv; exact sep_drop_l (sep_drop_l (sep_drop_l (sep_drop_l (sep_drop_l (sep_drop_l (sep_drop_l BI.sep_elim_left))))))
private theorem rwCodeEnv_sig : rwCodeEnv ⊢ codeWords rwSigAddr futexLatchSignalWords := by
  unfold rwCodeEnv; exact sep_drop_l (sep_drop_l (sep_drop_l (sep_drop_l (sep_drop_l (sep_drop_l (sep_drop_l (sep_drop_l BI.sep_elim_left)))))))
private theorem rwCodeEnv_wait : rwCodeEnv ⊢ codeWords rwWaitAddr futexLatchWaitWords := by
  unfold rwCodeEnv; exact sep_drop_l (sep_drop_l (sep_drop_l (sep_drop_l (sep_drop_l (sep_drop_l (sep_drop_l (sep_drop_l (sep_drop_l BIBase.Entails.rfl))))))))

private theorem rwSharedEnv_code {γ γrw γl} : rwSharedEnv γ γrw γl ⊢ rwCodeEnv := by unfold rwSharedEnv; exact BI.sep_elim_left
private theorem rwSharedEnv_lock {γ γrw γl} : rwSharedEnv γ γrw γl ⊢ isRwLock (nsLeft nsRoot) γrw rwLockAddr (rwCellRes γ) := by
  unfold rwSharedEnv; exact sep_drop_l BI.sep_elim_left
private theorem rwSharedEnv_latch {γ γrw γl} : rwSharedEnv γ γrw γl ⊢ isFutexLatch (nsRight nsRoot) γl rwDoneAddr (ghostHalf γ 42#32) := by
  unfold rwSharedEnv; exact sep_drop_l BI.sep_elim_right

private theorem stepOne {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {pc pc' : BitVec 64}
    {A B C F P Q : RwProp} [Iris.BI.Persistent C]
    (hstep : A ⊢ wpOneStepModeStop .tot Program.pureMem stop (wpModeStop .div Program.pureMem stop) tid ⊤ pc
      (fun tn => iprop(⌜tn = .runnable pc'⌝ ∗ B)))
    (hsplit : P ⊢ iprop(A ∗ (C ∗ F))) (hpost : iprop(B ∗ (C ∗ F)) ⊢ Q)
    (hcont : Q ⊢ wpStop Program.pureMem stop tid ⊤ pc') : P ⊢ wpStop Program.pureMem stop tid ⊤ pc := by
  rw [← wpModeStop_div]
  exact wpModeStop_step_run (m := .div) (R := iprop(C ∗ F)) hstep hsplit
    (by rw [wpModeStop_div]; exact BIBase.Entails.trans hpost hcont)

private theorem stepPureWord {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {pc : BitVec 64} (pc' : BitVec 64) {w : BitVec 32} {rb : MachineRegs} (rb' : MachineRegs)
    {C F : RwProp} [Iris.BI.Persistent C] (hcode : C ⊢ codeWord pc w) (her : C ⊢ erasedTrace)
    (halign : pc.toNat % 4 = 0) (heval : evalPureWord? pc w rb = some (pc', rb'))
    (hcont : iprop(C ∗ regsOwnAt tid rb' ∗ F) ⊢ wpStop Program.pureMem stop tid ⊤ pc') :
    iprop(C ∗ regsOwnAt tid rb ∗ F) ⊢ wpStop Program.pureMem stop tid ⊤ pc :=
  stepOne (wpOneStep_evalPureWord halign heval)
    (BIBase.Entails.trans (BI.sep_mono_left (pers_dup2 hcode her)) (BIBase.Entails.of_eq (by ac_rfl)))
    (BIBase.Entails.of_eq (by ac_rfl)) hcont

private theorem stepPureInstr {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {pc : BitVec 64} (pc' : BitVec 64) {w : BitVec 32} {inst : Instr}
    {rb : MachineRegs} (rb' : MachineRegs) {C F : RwProp} [Iris.BI.Persistent C]
    (hcode : C ⊢ codeWord pc w) (her : C ⊢ erasedTrace) (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode w = some inst) (hpure : isPureRegInstr inst = true)
    (heval : evalPureInstr? pc inst rb = some (pc', rb'))
    (hcont : iprop(C ∗ regsOwnAt tid rb' ∗ F) ⊢ wpStop Program.pureMem stop tid ⊤ pc') :
    iprop(C ∗ regsOwnAt tid rb ∗ F) ⊢ wpStop Program.pureMem stop tid ⊤ pc :=
  stepOne (wpOneStep_evalPure halign hdec hpure heval)
    (BIBase.Entails.trans (BI.sep_mono_left (pers_dup2 hcode her)) (BIBase.Entails.of_eq (by ac_rfl)))
    (BIBase.Entails.of_eq (by ac_rfl)) hcont

private theorem stepLdr32 {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {pc ea : BitVec 64} (rn rt : Reg) (off : BitVec 64) {w v : BitVec 32} {dq : DFrac}
    {rb : MachineRegs} {C F : RwProp} [Iris.BI.Persistent C]
    (hcode : C ⊢ codeWord pc w) (her : C ⊢ erasedTrace) (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode w = some (.ldr .W32 .W32 false rt (.Offset rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + off = ea)
    (hcont : iprop(C ∗ regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) ∗ ptsTo32 ea dq v ∗ F) ⊢
      wpStop Program.pureMem stop tid ⊤ (pc + 4#64)) :
    iprop(C ∗ regsOwnAt tid rb ∗ ptsTo32 ea dq v ∗ F) ⊢ wpStop Program.pureMem stop tid ⊤ pc :=
  stepOne (wpOneStep_ldr32 (v := v) (dq := dq) halign hdec hrn hea)
    (BIBase.Entails.trans (BI.sep_mono_left (pers_dup2 hcode her)) (BIBase.Entails.of_eq (by ac_rfl)))
    (BIBase.Entails.of_eq (by ac_rfl)) hcont

private theorem stepStr32 {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {pc ea : BitVec 64} (rn rt : Reg) (off : BitVec 64) {w old : BitVec 32}
    {rb : MachineRegs} {r : ExclRes} {C F : RwProp} [Iris.BI.Persistent C]
    (hcode : C ⊢ codeWord pc w) (her : C ⊢ erasedTrace) (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode w = some (.str .W32 rt (.Offset rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + off = ea)
    (hcont : iprop(C ∗ regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) (BitVec.truncate 32 (rb.readReg64 rt)) ∗
        exclMonAt tid none ∗ F) ⊢ wpStop Program.pureMem stop tid ⊤ (pc + 4#64)) :
    iprop(C ∗ regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) old ∗ exclMonAt tid r ∗ F) ⊢
      wpStop Program.pureMem stop tid ⊤ pc :=
  stepOne (wpOneStep_str32 (old := old) (r := r) halign hdec hrn hea)
    (BIBase.Entails.trans (BI.sep_mono_left (pers_dup2 hcode her)) (BIBase.Entails.of_eq (by ac_rfl)))
    (BIBase.Entails.of_eq (by ac_rfl)) hcont

private theorem callWriteAcq {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {γ : Iris.GName} {γrw : RwHandle} {γl : LatchHandle} {rb : MachineRegs} {F : RwProp}
    (retPc : BitVec 64) (hx0 : rb.x0 = rwLockAddr) (hx30 : rb.x30 = retPc)
    (hcont : ∀ (a : BitVec 32) (rb' : MachineRegs), PreservesCalleeRegs rb rb' → rb'.x0 = rb.x0 →
      iprop(rwSharedEnv γ γrw γl ∗ regsOwnAt tid rb' ∗ exclMonAt tid none ∗
        rwWriteGuard (α := BitVec 32) γrw ∗ rwCellRes γ a 1 ∗ F) ⊢ wpStop Program.pureMem stop tid ⊤ retPc) :
    iprop(rwSharedEnv γ γrw γl ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗ F) ⊢
      wpStop Program.pureMem stop tid ⊤ rwWriteAcqAddr := by
  refine BIBase.Entails.trans ?_ (rwLock_write_acquire (Extra := RwExExtra) (α := BitVec 32)
    (N := nsLeft nsRoot) (E := ⊤) (γ := γrw) (l := rwLockAddr) (acqPc := rwWriteAcqAddr)
    (R := rwCellRes γ) (rb := rb) (r := none) (by decide) (Namespace.sub_top _) hx0)
  refine BIBase.Entails.trans (BI.sep_mono_left (pers_dup3
    (BIBase.Entails.trans rwSharedEnv_code rwCodeEnv_writeAcq) rwSharedEnv_lock
    (BIBase.Entails.trans rwSharedEnv_code rwCodeEnv_erased))) ?_
  refine acPerm (show _ = iprop(codeWords rwWriteAcqAddr rwLockWriteAcquireWords ∗
    isRwLock (nsLeft nsRoot) γrw rwLockAddr (rwCellRes γ) ∗ erasedTrace ∗
    regsOwnAt tid rb ∗ exclMonAt tid none ∗ (rwSharedEnv γ γrw γl ∗ F)) by ac_rfl) ?_
  refine sep_r5 (BI.forall_intro fun a => BI.forall_intro fun rb' => BI.wand_intro ?_)
  refine BIBase.Entails.trans BI.sep_comm.mp (mtU_sep_pure_elim_l fun ⟨hpres, hx0'⟩ => ?_)
  refine BI.wand_intro (BI.wand_intro (BI.wand_intro (BI.wand_intro ?_)))
  rw [hx30]; exact acPerm (by ac_rfl) (hcont a rb' hpres hx0')

private theorem callWriteRel {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {γ : Iris.GName} {γrw : RwHandle} {γl : LatchHandle} {a' : BitVec 32} {rb : MachineRegs} {F : RwProp}
    (retPc : BitVec 64) (hx0 : rb.x0 = rwLockAddr) (hx30 : rb.x30 = retPc)
    (hcont : iprop(rwSharedEnv γ γrw γl ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗ F) ⊢
      wpStop Program.pureMem stop tid ⊤ retPc) :
    iprop(rwSharedEnv γ γrw γl ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗
        rwWriteGuard (α := BitVec 32) γrw ∗ rwCellRes γ a' 1 ∗ F) ⊢
      wpStop Program.pureMem stop tid ⊤ rwWriteRelAddr := by
  rw [← wpModeStop_div]
  refine BIBase.Entails.trans ?_ (rwLock_write_release (Extra := RwExExtra) (α := BitVec 32) (m := .div)
    (N := nsLeft nsRoot) (E := ⊤) (γ := γrw) (l := rwLockAddr) (relPc := rwWriteRelAddr)
    (R := rwCellRes γ) (a' := a') (rb := rb) (r := none) (by decide) (Namespace.sub_top _) hx0)
  refine BIBase.Entails.trans (BI.sep_mono_left (pers_dup3
    (BIBase.Entails.trans rwSharedEnv_code rwCodeEnv_writeRel) rwSharedEnv_lock
    (BIBase.Entails.trans rwSharedEnv_code rwCodeEnv_erased))) ?_
  refine acPerm (show _ = iprop(codeWords rwWriteRelAddr rwLockWriteReleaseWords ∗
    isRwLock (nsLeft nsRoot) γrw rwLockAddr (rwCellRes γ) ∗ erasedTrace ∗
    regsOwnAt tid rb ∗ exclMonAt tid none ∗ rwWriteGuard (α := BitVec 32) γrw ∗
    rwCellRes γ a' 1 ∗ (rwSharedEnv γ γrw γl ∗ F)) by ac_rfl) ?_
  refine sep_r7 (BI.wand_intro (BI.wand_intro ?_))
  rw [wpModeStop_div, hx30]; exact acPerm (by ac_rfl) hcont

/-- Reusable read-locked 32-bit load of `rwCellAddr`:
    `BL rwReadAcqAddr; MOVZ x2, #rwCellAddr; LDR wt, [x2]; BL rwReadRelAddr`. -/
private theorem stepReadLockedLoad {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {pc : BitVec 64} {γ : Iris.GName} {γrw : RwHandle} {γl : LatchHandle}
    {rb : MachineRegs} {F : RwProp} (rt : Reg) {wAcq wMov wLdr wRel : BitVec 32}
    (Pval : BitVec 32 → Prop) (hrt : rt = .gpr 1#5 ∨ rt = .gpr 22#5)
    (hAcq : rwSharedEnv γ γrw γl ⊢ codeWord pc wAcq)
    (hMov : rwSharedEnv γ γrw γl ⊢ codeWord (pc + 4#64) wMov)
    (hLdr : rwSharedEnv γ γrw γl ⊢ codeWord (pc + 8#64) wLdr)
    (hRel : rwSharedEnv γ γrw γl ⊢ codeWord (pc + 12#64) wRel)
    (halign : pc.toNat % 4 = 0) (hx0 : rb.x0 = rwLockAddr)
    (hblAcq : evalPureWord? pc wAcq rb = some (rwReadAcqAddr, { rb with x30 := pc + 4#64 }))
    (hmov : ∀ rb1, evalPureWord? (pc + 4#64) wMov rb1 = some (pc + 8#64, { rb1 with x2 := rwCellAddr }))
    (hldr : Arm64.decode wLdr = some (.ldr .W32 .W32 false rt (.Offset (.gpr 2#5) 0#64)))
    (hblRel : ∀ rb1, evalPureWord? (pc + 12#64) wRel rb1 = some (rwReadRelAddr, { rb1 with x30 := pc + 16#64 }))
    (hobs : ∀ a q, iprop(ghostVar γ (.own (Iris.Qp.half q)) a ∗ F) ⊢ ⌜Pval a⌝)
    (hcont : ∀ (a : BitVec 32) (rb' : MachineRegs), Pval a →
      (rt = .gpr 22#5 → rb'.x22 = a.zeroExtend 64) →
      iprop(rwSharedEnv γ γrw γl ∗ regsOwnAt tid rb' ∗ exclMonAt tid none ∗ F) ⊢
        wpStop Program.pureMem stop tid ⊤ (pc + 16#64)) :
    iprop(rwSharedEnv γ γrw γl ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗ F) ⊢
      wpStop Program.pureMem stop tid ⊤ pc := by
  have her : rwSharedEnv γ γrw γl ⊢ erasedTrace := BIBase.Entails.trans rwSharedEnv_code rwCodeEnv_erased
  have halign4 : (pc + 4#64).toNat % 4 = 0 := by rw [BitVec.toNat_add, show (4#64).toNat = 4 from rfl]; omega
  have halign8 : (pc + 8#64).toNat % 4 = 0 := by rw [BitVec.toNat_add, show (8#64).toNat = 8 from rfl]; omega
  have halign12 : (pc + 12#64).toNat % 4 = 0 := by rw [BitVec.toNat_add, show (12#64).toNat = 12 from rfl]; omega
  refine stepPureWord rwReadAcqAddr { rb with x30 := pc + 4#64 } hAcq her halign hblAcq ?_
  refine BIBase.Entails.trans ?_ (rwLock_read_acquire (Extra := RwExExtra) (α := BitVec 32)
    (N := nsLeft nsRoot) (E := ⊤) (γ := γrw) (l := rwLockAddr) (acqPc := rwReadAcqAddr)
    (R := rwCellRes γ) (rb := { rb with x30 := pc + 4#64 }) (r := none)
    (rwCellRes_split γ) (by decide) (Namespace.sub_top _) hx0)
  refine BIBase.Entails.trans (BI.sep_mono_left (pers_dup3
    (BIBase.Entails.trans rwSharedEnv_code rwCodeEnv_readAcq) rwSharedEnv_lock her)) ?_
  refine acPerm (show _ = iprop(codeWords rwReadAcqAddr rwLockReadAcquireWords ∗
    isRwLock (nsLeft nsRoot) γrw rwLockAddr (rwCellRes γ) ∗ erasedTrace ∗
    regsOwnAt tid { rb with x30 := pc + 4#64 } ∗ exclMonAt tid none ∗ (rwSharedEnv γ γrw γl ∗ F)) by ac_rfl) ?_
  refine sep_r5 (BI.forall_intro fun a => BI.forall_intro fun q => BI.forall_intro fun rb1 => BI.wand_intro ?_)
  refine BIBase.Entails.trans BI.sep_comm.mp (mtU_sep_pure_elim_l fun ⟨_, hx0_1⟩ => ?_)
  refine BI.wand_intro (BI.wand_intro (BI.wand_intro (BI.wand_intro ?_)))
  refine wpStop_congr_pc (pc2 := pc + 4#64) rfl ?_
  refine acPerm (show _ = iprop((ghostVar γ (.own (Iris.Qp.half q)) a ∗ F) ∗
    (rwSharedEnv γ γrw γl ∗ regsOwnAt tid rb1 ∗ exclMonAt tid none ∗ rwReadGuard γrw a q ∗
      ptsTo32 rwCellAddr (.own q) a)) by unfold rwCellRes; ac_rfl) ?_
  refine pure_extract_keep (hobs a q) fun ha => ?_
  refine acPerm (show _ = iprop(rwSharedEnv γ γrw γl ∗ regsOwnAt tid rb1 ∗
    (ptsTo32 rwCellAddr (.own q) a ∗ exclMonAt tid none ∗ rwReadGuard γrw a q ∗
      ghostVar γ (.own (Iris.Qp.half q)) a ∗ F)) by ac_rfl) ?_
  refine stepPureWord (pc + 8#64) { rb1 with x2 := rwCellAddr } hMov her halign4 (hmov rb1) ?_
  refine stepLdr32 (.gpr 2#5) rt 0#64 hLdr her halign8 hldr (by decide) rfl ?_
  refine wpStop_congr_pc (pc2 := pc + 12#64) (by bv_omega) ?_
  let rb1' := ({ rb1 with x2 := rwCellAddr }.writeReg .W32 rt (a.zeroExtend 64))
  refine stepPureWord rwReadRelAddr { rb1' with x30 := pc + 16#64 } hRel her halign12 (hblRel rb1') ?_
  have hx0_1' : ({ rb1' with x30 := pc + 16#64 }).x0 = rwLockAddr := by
    rcases hrt with rfl | rfl <;> exact hx0_1.trans hx0
  rw [← wpModeStop_div]
  refine BIBase.Entails.trans ?_ (rwLock_read_release (Extra := RwExExtra) (α := BitVec 32) (m := .div)
    (N := nsLeft nsRoot) (E := ⊤) (γ := γrw) (l := rwLockAddr) (relPc := rwReadRelAddr)
    (R := rwCellRes γ) (a := a) (q := q) (rb := { rb1' with x30 := pc + 16#64 }) (r := none)
    (rwCellRes_split γ) (by decide) (Namespace.sub_top _) hx0_1')
  refine BIBase.Entails.trans (BI.sep_mono_left (pers_dup3
    (BIBase.Entails.trans rwSharedEnv_code rwCodeEnv_readRel) rwSharedEnv_lock her)) ?_
  refine acPerm (show _ = iprop(codeWords rwReadRelAddr rwLockReadReleaseWords ∗
    isRwLock (nsLeft nsRoot) γrw rwLockAddr (rwCellRes γ) ∗ erasedTrace ∗
    regsOwnAt tid { rb1' with x30 := pc + 16#64 } ∗ exclMonAt tid none ∗ rwReadGuard γrw a q ∗
    rwCellRes γ a q ∗ (rwSharedEnv γ γrw γl ∗ F)) by unfold rwCellRes; ac_rfl) ?_
  refine sep_r7 (BI.forall_intro fun rb' => BI.wand_intro ?_)
  refine BIBase.Entails.trans BI.sep_comm.mp (mtU_sep_pure_elim_l fun ⟨hpres, _⟩ => ?_)
  refine BI.wand_intro (BI.wand_intro ?_)
  rw [wpModeStop_div]
  have hx22 : rt = .gpr 22#5 → rb'.x22 = a.zeroExtend 64 := by
    intro hrt22; subst hrt22; rw [hpres.x22_eq]
    dsimp only [rb1', MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]; bv_omega
  exact acPerm (by ac_rfl) (hcont a rb' ha hx22)

/-! ## Thread Proofs: Worker, Fail Stub, & Main -/

/-- Worker thread (`2 ≤ childTid`) verification starting at `rwWorkerAddr`. -/
private theorem rwWorker_wp {stop : MtState → List Arm64.Effect → Prop}
    {childTid : Tid} (hchild : 2 ≤ childTid)
    {γ : Iris.GName} {γrw : RwHandle} {γl : LatchHandle} {rb : MachineRegs} :
    iprop(rwSharedEnv γ γrw γl ∗ regsOwnAt childTid rb ∗ exclMonAt childTid none ∗
        ghostHalf γ 0#32 ∗ latchSignaler γl) ⊢
      wpStop Program.pureMem stop childTid ⊤ rwWorkerAddr := by
  have hcode := fun i {addr w} hg ha =>
    BIBase.Entails.trans (rwSharedEnv_code (γ := γ) (γrw := γrw) (γl := γl))
      (rwCodeEnv_worker i (addr := addr) (w := w) hg ha)
  have her : rwSharedEnv γ γrw γl ⊢ erasedTrace := BIBase.Entails.trans rwSharedEnv_code rwCodeEnv_erased
  refine stepPureWord 0x1104#64 { rb with x0 := rwLockAddr } (hcode 0 rfl rfl) her (by decide) rfl ?_
  refine stepPureWord rwWriteAcqAddr { rb with x0 := rwLockAddr, x30 := 0x1108#64 } (hcode 1 rfl rfl) her (by decide) rfl ?_
  refine callWriteAcq 0x1108#64 rfl rfl ?_; intro a rb1 _ hx0_1
  refine stepPureWord 0x110c#64 { rb1 with x2 := rwCellAddr } (hcode 2 rfl rfl) her (by decide) rfl ?_
  refine stepPureWord 0x1110#64 { rb1 with x2 := rwCellAddr, x1 := 42#64 } (hcode 3 rfl rfl) her (by decide) rfl ?_
  refine acPerm (show _ = iprop(rwSharedEnv γ γrw γl ∗ regsOwnAt childTid { rb1 with x2 := rwCellAddr, x1 := 42#64 } ∗
    ptsTo32 rwCellAddr (.own 1) a ∗ exclMonAt childTid none ∗
    (rwWriteGuard (α := BitVec 32) γrw ∗ ghostHalf γ a ∗ ghostHalf γ 0#32 ∗ latchSignaler γl))
    by unfold rwCellRes ghostHalf; ac_rfl) ?_
  refine stepStr32 (.gpr 2#5) (.gpr 1#5) 0#64 (hcode 4 rfl rfl) her (by decide) (by decide) (by decide) rfl ?_
  refine wpStop_bupd_step (ghostHalf_update (Extra := RwExExtra) γ 0#32 a 42#32)
    (BIBase.Entails.of_eq (show _ = iprop((ghostHalf γ 0#32 ∗ ghostHalf γ a) ∗
      (rwSharedEnv γ γrw γl ∗ regsOwnAt childTid { rb1 with x2 := rwCellAddr, x1 := 42#64 } ∗
        ptsTo32 rwCellAddr (.own 1) 42#32 ∗ exclMonAt childTid none ∗ rwWriteGuard (α := BitVec 32) γrw ∗ latchSignaler γl))
      by ac_rfl)) ?_
  refine acPerm (show _ = iprop(rwSharedEnv γ γrw γl ∗ regsOwnAt childTid { rb1 with x2 := rwCellAddr, x1 := 42#64 } ∗
    (ptsTo32 rwCellAddr (.own 1) 42#32 ∗ exclMonAt childTid none ∗ rwWriteGuard (α := BitVec 32) γrw ∗
      ghostHalf γ 42#32 ∗ ghostHalf γ 42#32 ∗ latchSignaler γl)) by ac_rfl) ?_
  refine stepPureWord rwWriteRelAddr { rb1 with x2 := rwCellAddr, x1 := 42#64, x30 := 0x1118#64 }
    (hcode 5 rfl rfl) her (by decide) rfl ?_
  refine acPerm (show _ = iprop(rwSharedEnv γ γrw γl ∗
    regsOwnAt childTid { rb1 with x2 := rwCellAddr, x1 := 42#64, x30 := 0x1118#64 } ∗ exclMonAt childTid none ∗
    rwWriteGuard (α := BitVec 32) γrw ∗ rwCellRes γ 42#32 1 ∗ (ghostHalf γ 42#32 ∗ latchSignaler γl))
    by unfold rwCellRes ghostHalf; ac_rfl) ?_
  refine callWriteRel (a' := 42#32) 0x1118#64 hx0_1 rfl ?_
  refine stepReadLockedLoad (.gpr 1#5) (fun _ => True) (Or.inl rfl)
    (hcode 6 rfl rfl) (hcode 7 rfl rfl) (hcode 8 rfl rfl) (hcode 9 rfl rfl)
    (by decide) hx0_1 rfl (fun _ => rfl) (by decide) (fun _ => rfl)
    (fun _ _ => BI.pure_intro trivial) fun _ rb3 _ _ => ?_
  refine stepPureWord 0x112c#64 { rb3 with x0 := rwDoneAddr } (hcode 10 rfl rfl) her (by decide) rfl ?_
  refine stepPureWord rwSigAddr { rb3 with x0 := rwDoneAddr, x30 := 0x1130#64 } (hcode 11 rfl rfl) her (by decide) rfl ?_
  refine futexLatch_signal_frame_div (Extra := RwExExtra) (N := nsRight nsRoot) (E := ⊤)
    (P := ghostHalf γ 42#32) (F := rwSharedEnv γ γrw γl) rfl (by decide) (Namespace.sub_top _) rfl
    (BIBase.Entails.trans (BI.sep_mono_left (pers_dup3
      (BIBase.Entails.trans rwSharedEnv_code rwCodeEnv_sig) rwSharedEnv_latch her)) (BIBase.Entails.of_eq (by ac_rfl))) ?_
  intro rb4 _
  refine wpStop_congr_pc (pc2 := 0x1130#64) rfl ?_
  refine acPerm (show _ = iprop(rwSharedEnv γ γrw γl ∗ regsOwnAt childTid rb4 ∗ exclMonAt childTid none) by ac_rfl) ?_
  refine stepPureWord 0x1134#64 { rb4 with x0 := 0#64 } (hcode 12 rfl rfl) her (by decide) rfl ?_
  refine stepPureWord 0x1138#64 { rb4 with x0 := 0#64, x8 := SYS_EXIT } (hcode 13 rfl rfl) her (by decide) rfl ?_
  refine BIBase.Entails.trans ?_ (wpStop_exit_thread (Extra := RwExExtra) (prog := Program.pureMem)
    (stop := stop) (tid := childTid) (E := ⊤) (pc := 0x1138#64) (rb := { rb4 with x0 := 0#64, x8 := SYS_EXIT })
    rfl (by decide) (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : mainTid < 2) hchild)) rfl)
  refine BIBase.Entails.trans (BI.sep_mono_left (pers_dup2 (hcode 14 rfl rfl) her)) ?_
  exact sep_elim_ac (iprop(rwSharedEnv γ γrw γl ∗ exclMonAt childTid none)) (by ac_rfl)

/-- Clone-failure stub (`rwFailAddr = 0x1200`): exits with `11` (`EAGAIN`) in single-threaded mode. -/
private theorem rwFail_wp {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {rb : MachineRegs} {entries : FsPath → Option FsEntry}
    (hfail : ∀ ms' tr', ms'.shared.fs.entries = entries →
      Φ_exit ms' (.exited { exitCode := 11#64, stdout := [], stderr := [], fs := ms'.shared.fs }) tr') :
    iprop(rwCodeEnv ∗ regsOwnAt mainTid rb ∗ mainIo entries ∗ singleThread (.own 1)) ⊢
      wpStop Program.pureMem (termStop Φ_exit) mainTid ⊤ rwFailAddr := by
  refine stepPureWord 0x1204#64 { rb with x0 := 11#64 } (rwCodeEnv_fail 0 rfl rfl) rwCodeEnv_erased (by decide) rfl ?_
  refine stepPureWord 0x1208#64 { rb with x0 := 11#64, x8 := SYS_EXIT_GROUP }
    (rwCodeEnv_fail 1 rfl rfl) rwCodeEnv_erased (by decide) rfl ?_
  refine BIBase.Entails.trans ?_ (wpStop_exit_group_single (Extra := RwExExtra) (prog := Program.pureMem)
    (Φ_exit := Φ_exit) (tid := mainTid) (E := ⊤) (pc := 0x1208#64)
    (rb := { rb with x0 := 11#64, x8 := SYS_EXIT_GROUP })
    (outBytes := []) (errBytes := []) (dq := .own 1) (sdq := .own 1) (entries := entries)
    rfl (by decide) rfl (fun ms' tr' hfs => by
      have hec : (11#64 &&& 0xff#64) = 11#64 := by decide
      dsimp only; rw [hec]; exact hfail ms' tr' hfs))
  refine BIBase.Entails.trans (BI.sep_mono_left (pers_dup2 (rwCodeEnv_fail 2 rfl rfl) rwCodeEnv_erased)) ?_
  exact sep_elim_ac rwCodeEnv (by unfold mainIo; ac_rfl)

/-- Main thread verification from `rwMainAddr = 0x1000`. -/
private theorem rwMain_wp {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {rb0 : MachineRegs} {entries : FsPath → Option FsEntry}
    (hmulti : ∀ ms' tr', ms'.shared.fs.entries = entries →
      Φ_exit ms' (.exited { exitCode := 42#64, stdout := [], stderr := [], fs := ms'.shared.fs }) tr')
    (hsingle : ∀ ms' tr', ms'.shared.fs.entries = entries →
      Φ_exit ms' (.exited { exitCode := 11#64, stdout := [], stderr := [], fs := ms'.shared.fs }) tr') :
    iprop(rwCodeEnv ∗ regsOwnAt mainTid rb0 ∗ mtCpuLse ∗ mainCloneRes ∗ mainIo entries ∗
        ptsTo32 rwLockAddr (.own 1) 0#32 ∗ ptsTo32 rwCellAddr (.own 1) 0#32 ∗
        ptsTo32 rwDoneAddr (.own 1) 0#32 ∗ singleThread (.own 1) ∗ exclMonAt mainTid none) ⊢
      wpStop Program.pureMem (termStop Φ_exit) mainTid ⊤ rwMainAddr := by
  refine wpStop_bupd_step (ghostHalf_alloc (Extra := RwExExtra) 0#32)
    (BIBase.Entails.of_eq (BI.emp_sep (P := _)).symm.to_eq) ?_
  refine BIBase.Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun γ => ?_)
  refine wpStop_fupd_step (futexLatch_alloc (Extra := RwExExtra) (nsRight nsRoot) ⊤ (ghostHalf γ 42#32)
      (by decide) (by decide))
    (BIBase.Entails.of_eq (show _ = iprop(ptsTo32 rwDoneAddr (.own 1) 0#32 ∗
      (rwCodeEnv ∗ regsOwnAt mainTid rb0 ∗ mtCpuLse ∗ mainCloneRes ∗ mainIo entries ∗
        ptsTo32 rwLockAddr (.own 1) 0#32 ∗ ptsTo32 rwCellAddr (.own 1) 0#32 ∗
        singleThread (.own 1) ∗ exclMonAt mainTid none ∗ ghostHalf γ 0#32 ∗ ghostHalf γ 0#32)) by ac_rfl)) ?_
  refine BIBase.Entails.trans BI.sep_exists_right.mp (BI.exists_elim fun γl => ?_)
  refine acPerm (show _ = iprop(rwCodeEnv ∗ regsOwnAt mainTid rb0 ∗
    (mtCpuLse ∗ isFutexLatch (nsRight nsRoot) γl rwDoneAddr (ghostHalf γ 42#32) ∗ latchSignaler γl ∗ latchWaiter γl ∗
      mainCloneRes ∗ mainIo entries ∗ ptsTo32 rwLockAddr (.own 1) 0#32 ∗ ptsTo32 rwCellAddr (.own 1) 0#32 ∗
      singleThread (.own 1) ∗ exclMonAt mainTid none ∗ ghostHalf γ 0#32 ∗ ghostHalf γ 0#32)) by ac_rfl) ?_
  refine stepPureWord 0x1004#64 { rb0 with x0 := rwLockAddr } (rwCodeEnv_main 0 rfl rfl) rwCodeEnv_erased (by decide) rfl ?_
  refine stepPureWord rwWriteRelAddr { rb0 with x0 := rwLockAddr, x30 := 0x1008#64 }
    (rwCodeEnv_main 1 rfl rfl) rwCodeEnv_erased (by decide) rfl ?_
  rw [← wpModeStop_div]
  refine BIBase.Entails.trans ?_ (rwLock_newLock (Extra := RwExExtra) (α := BitVec 32) (m := .div)
    (N := nsLeft nsRoot) (E := ⊤) (l := rwLockAddr) (newPc := rwWriteRelAddr) (old := 0#32)
    (R := rwCellRes γ) (a0 := 0#32) (rb := { rb0 with x0 := rwLockAddr, x30 := 0x1008#64 }) (r := none)
    (by decide) (by decide) rfl)
  refine BIBase.Entails.trans (BI.sep_mono_left (pers_dup2 rwCodeEnv_writeRel rwCodeEnv_erased)) ?_
  refine acPerm (show _ = iprop(mtCpuLse ∗ codeWords rwWriteRelAddr rwLockWriteReleaseWords ∗ erasedTrace ∗
    regsOwnAt mainTid { rb0 with x0 := rwLockAddr, x30 := 0x1008#64 } ∗ exclMonAt mainTid none ∗
    ptsTo32 rwLockAddr (.own 1) 0#32 ∗ rwCellRes γ 0#32 1 ∗
    (rwCodeEnv ∗ isFutexLatch (nsRight nsRoot) γl rwDoneAddr (ghostHalf γ 42#32) ∗
      latchSignaler γl ∗ latchWaiter γl ∗ mainCloneRes ∗ mainIo entries ∗
      singleThread (.own 1) ∗ ghostHalf γ 0#32)) by unfold rwCellRes ghostHalf; ac_rfl) ?_
  refine BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right
    (BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right ?_))))))
  refine BI.forall_intro fun γrw => BI.wand_intro (BI.wand_intro (BI.wand_intro ?_))
  rw [wpModeStop_div]
  refine wpStop_congr_pc (pc2 := 0x1008#64) rfl ?_
  let rbInit := { rb0 with x0 := rwLockAddr, x30 := 0x1008#64 }
  refine acPerm (show _ = iprop(rwSharedEnv γ γrw γl ∗ regsOwnAt mainTid rbInit ∗
    (latchSignaler γl ∗ latchWaiter γl ∗ mainCloneRes ∗ mainIo entries ∗
      singleThread (.own 1) ∗ exclMonAt mainTid none ∗ ghostHalf γ 0#32)) by unfold rwSharedEnv; ac_rfl) ?_
  have hcode := fun i {addr w} hg ha =>
    BIBase.Entails.trans (rwSharedEnv_code (γ := γ) (γrw := γrw) (γl := γl))
      (rwCodeEnv_main i (addr := addr) (w := w) hg ha)
  have her : rwSharedEnv γ γrw γl ⊢ erasedTrace := BIBase.Entails.trans rwSharedEnv_code rwCodeEnv_erased
  refine stepPureWord 0x100c#64 { rbInit with x0 := 0x0f00#64 } (hcode 2 rfl rfl) her (by decide) rfl ?_
  refine stepPureWord 0x1010#64 { rbInit with x0 := CLONE_THREAD_REQUIRED } (hcode 3 rfl rfl) her (by decide)
    (by
      have hx : ((0x0f00#64 &&& ~~~(0xffff#64 <<< 16)) ||| (BitVec.zeroExtend 64 (1#16) <<< 16)) =
          CLONE_THREAD_REQUIRED := by decide
      dsimp only [evalPureWord?]; exact congrArg (fun v => some (0x1010#64, { rbInit with x0 := v })) hx) ?_
  refine stepPureWord 0x1014#64 { rbInit with x0 := CLONE_THREAD_REQUIRED, x1 := 0#64 } (hcode 4 rfl rfl) her (by decide) rfl ?_
  refine stepPureWord 0x1018#64 { rbInit with x0 := CLONE_THREAD_REQUIRED, x1 := 0#64, x8 := SYS_CLONE }
    (hcode 5 rfl rfl) her (by decide) rfl ?_
  refine BIBase.Entails.trans ?_ (wpStop_clone_first (Extra := RwExExtra) (prog := Program.pureMem)
    (stop := termStop Φ_exit) (tid := mainTid) (E := ⊤) (pc := 0x1018#64)
    (rb := { rbInit with x0 := CLONE_THREAD_REQUIRED, x1 := 0#64, x8 := SYS_CLONE })
    (dq := .discard) (tp := 0#64) (sas := {}) (sm := 0#64)
    rfl (by decide) rfl (by dsimp only; decide) (by dsimp only; decide)
    (by dsimp only; decide) (by dsimp only; decide))
  refine BIBase.Entails.trans (BI.sep_mono_left (pers_dup3 (hcode 6 rfl rfl) her BIBase.Entails.rfl)) ?_
  refine acPerm (show _ = iprop(codeWord 0x1018#64 svc0WordU ∗
    regsOwnAt mainTid { rbInit with x0 := CLONE_THREAD_REQUIRED, x1 := 0#64, x8 := SYS_CLONE } ∗
    tpidrOwnAt mainTid .discard 0#64 ∗ ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
    ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗ singleThread (.own 1) ∗ erasedTrace ∗
    (rwSharedEnv γ γrw γl ∗ ghostHalf γ 0#32 ∗ latchSignaler γl) ∗
    (rwSharedEnv γ γrw γl ∗ latchWaiter γl ∗ exclMonAt mainTid none ∗ mainIo entries))
    by unfold mainCloneRes; ac_rfl) ?_
  refine BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right
    (BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono_right (BI.sep_mono ?_ ?_)))))))
  · -- Child continuation at 0x101c (x0 = 0): cbz x0, rwWorkerAddr -> rwWorker_wp
    refine BI.forall_intro fun childTid => BI.wand_intro (BI.sep_comm.mp.trans (mtU_sep_pure_elim_l fun hchild =>
      BI.wand_intro (wpStop_congr_pc (pc2 := 0x101c#64) rfl ?_)))
    dsimp only
    have htls : (CLONE_THREAD_REQUIRED &&& CLONE_SETTLS != 0#64) = false := by decide
    simp only [htls, Bool.false_eq_true, ite_false]
    refine acPerm (show _ = iprop(rwSharedEnv γ γrw γl ∗
      regsOwnAt childTid { rbInit with x0 := 0#64, x1 := 0#64, x8 := SYS_CLONE } ∗
      (exclMonAt childTid none ∗ ghostHalf γ 0#32 ∗ latchSignaler γl ∗ multiThreaded ∗
        tpidrOwnAt childTid .discard 0#64 ∗ ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
        ownMtFrag (atTid childTid (fragSigMask 0#64)) ∗ ownMtFrag (atTid childTid (fragSigPending 0#64)))) by ac_rfl) ?_
    refine stepPureWord rwWorkerAddr _ (hcode 7 rfl rfl) her (by decide) rfl ?_
    refine BIBase.Entails.trans ?_
      (rwWorker_wp hchild (γ := γ) (γrw := γrw) (γl := γl) (rb := { rbInit with x0 := 0#64, x1 := 0#64, x8 := SYS_CLONE }))
    exact sep_elim_ac (iprop(multiThreaded ∗ tpidrOwnAt childTid .discard 0#64 ∗ ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
      ownMtFrag (atTid childTid (fragSigMask 0#64)) ∗ ownMtFrag (atTid childTid (fragSigPending 0#64)))) (by ac_rfl)
  · -- Parent continuation at 0x101c
    refine BI.wand_intro (wpStop_congr_pc (pc2 := 0x101c#64) rfl ?_)
    dsimp only
    refine BIBase.Entails.trans BI.sep_assoc.mpr (BIBase.Entails.trans BI.sep_assoc.mpr
      (BIBase.Entails.trans BI.sep_assoc.mpr (BIBase.Entails.trans BI.sep_assoc.mpr
        (BIBase.Entails.trans BI.sep_or_left.mp (BI.or_elim ?_ ?_)))))
    · -- Branch A: SYS_clone succeeded (2 ≤ retTid < PID_MAX_LIMIT, multiThreaded)
      refine BIBase.Entails.trans BI.sep_exists_left.mp (BI.exists_elim fun retTid => ?_)
      let rbP := { rbInit with x0 := BitVec.ofNat 64 retTid, x1 := 0#64, x8 := SYS_CLONE }
      refine acPerm (show _ = iprop(⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
        (rwSharedEnv γ γrw γl ∗ regsOwnAt mainTid rbP ∗
          (exclMonAt mainTid none ∗ latchWaiter γl ∗ multiThreaded ∗ erasedTrace ∗
            mainCloneRes ∗ mainIo entries))) by unfold mainCloneRes; ac_rfl) ?_
      refine mtU_sep_pure_elim_l fun ⟨hlo, hhi⟩ => ?_
      have hcbz : evalPureWord? 0x101c#64 0xb4000720#32 rbP = some (0x1020#64, rbP) := by
        have hne : (BitVec.ofNat 64 retTid == 0#64) = false := by
          simp only [beq_eq_false_iff_ne]
          intro h; have hv := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hhi (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 64))] at hv
          change retTid = 0 at hv; exact absurd (hv ▸ (show (2 : Nat) ≤ retTid from hlo)) (by decide)
        have hdec : Arm64.decode 0xb4000720#32 = some (.cbz .W64 false (.gpr 0#5) 0xe4#64) := by decide
        simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, MachineRegs.readReg,
          MachineRegs.readReg64, MachineRegs.readGpr, rbP, hne]
      have hbit63 : (BitVec.ofNat 64 retTid)[63] = false := by
        rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans hhi (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 64))]
        exact Nat.testBit_lt_two_pow (Nat.lt_trans hhi (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 63))
      refine stepPureWord 0x1020#64 rbP (hcode 7 rfl rfl) her (by decide) hcbz ?_
      refine stepPureInstr (inst := .tbz .W64 true (.gpr 0#5) 63 0x1e0#64)
        0x1024#64 rbP (hcode 8 rfl rfl) her (by decide) (by decide) rfl
        (by simp [rbP, evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr, hbit63]) ?_
      refine stepPureWord 0x1028#64 { rbP with x0 := rwLockAddr } (hcode 9 rfl rfl) her (by decide) rfl ?_
      refine stepReadLockedLoad (.gpr 1#5) (fun _ => True) (Or.inl rfl)
        (hcode 10 rfl rfl) (hcode 11 rfl rfl) (hcode 12 rfl rfl) (hcode 13 rfl rfl)
        (by decide) rfl rfl (fun _ => rfl) (by decide) (fun _ => rfl)
        (fun _ _ => BI.pure_intro trivial) fun _ rb2 _ _ => ?_
      refine stepPureWord 0x103c#64 { rb2 with x0 := rwDoneAddr } (hcode 14 rfl rfl) her (by decide) rfl ?_
      refine stepPureWord rwWaitAddr { rb2 with x0 := rwDoneAddr, x30 := 0x1040#64 } (hcode 15 rfl rfl) her (by decide) rfl ?_
      refine futexLatch_wait_frame (Extra := RwExExtra) (N := nsRight nsRoot) (E := ⊤)
        (P := ghostHalf γ 42#32)
        (F := iprop(rwSharedEnv γ γrw γl ∗ exclMonAt mainTid none ∗ multiThreaded ∗ mainIo entries))
        rfl (by decide) (Namespace.sub_top _) rfl
        (BIBase.Entails.trans (BI.sep_mono_left (pers_dup3
          (BIBase.Entails.trans rwSharedEnv_code rwCodeEnv_wait) rwSharedEnv_latch her))
          (sep_elim_ac (iprop(erasedTrace ∗ mainCloneRes)) (by ac_rfl))) ?_
      intro rb3 _
      refine wpStop_congr_pc (pc2 := 0x1040#64) rfl ?_
      refine acPerm (show _ = iprop(rwSharedEnv γ γrw γl ∗ regsOwnAt mainTid rb3 ∗
        (exclMonAt mainTid none ∗ ghostHalf γ 42#32 ∗ multiThreaded ∗ mainIo entries)) by ac_rfl) ?_
      refine stepPureWord 0x1044#64 { rb3 with x0 := rwLockAddr } (hcode 16 rfl rfl) her (by decide) rfl ?_
      refine stepReadLockedLoad (.gpr 22#5) (fun a => 42#32 = a) (Or.inr rfl)
        (hcode 17 rfl rfl) (hcode 18 rfl rfl) (hcode 19 rfl rfl) (hcode 20 rfl rfl)
        (by decide) rfl rfl (fun _ => rfl) (by decide) (fun _ => rfl)
        (fun a q => BIBase.Entails.trans
          (sep_elim_ac (iprop(multiThreaded ∗ mainIo entries)) (by unfold ghostHalf; ac_rfl))
          (ghostVar_agree (Extra := RwExExtra) γ (.own (Iris.Qp.half 1)) (.own (Iris.Qp.half q)) 42#32 a))
        fun a2 rb5 ha2 hx22_fn => ?_
      subst ha2
      have hx22 : rb5.x22 = 42#64 := hx22_fn rfl
      have hrb5 : rb5 = { rb5 with x22 := 42#64 } := by cases rb5; dsimp only at hx22; rw [hx22]
      refine stepPureWord 0x1058#64 { rb5 with x0 := 42#64 } (hcode 21 rfl rfl) her (by decide) (by rw [hrb5]; rfl) ?_
      refine stepPureWord 0x105c#64 { rb5 with x0 := 42#64, x8 := SYS_EXIT_GROUP } (hcode 22 rfl rfl) her (by decide) rfl ?_
      refine BIBase.Entails.trans ?_ (wpStop_exit_group_multi (Extra := RwExExtra) (prog := Program.pureMem)
        (Φ_exit := Φ_exit) (tid := mainTid) (E := ⊤) (pc := 0x105c#64)
        (rb := { rb5 with x0 := 42#64, x8 := SYS_EXIT_GROUP })
        (outBytes := []) (errBytes := []) (dq := .own 1) (entries := entries)
        rfl (by decide) rfl (fun ms' tr' hfs => by
          have hec : (42#64 &&& 0xff#64) = 42#64 := by decide
          dsimp only; rw [hec]; exact hmulti ms' tr' hfs))
      refine BIBase.Entails.trans (BI.sep_mono_left (pers_dup2 (hcode 23 rfl rfl) her)) ?_
      exact sep_elim_ac (iprop(rwSharedEnv γ γrw γl ∗ exclMonAt mainTid none ∗ ghostHalf γ 42#32))
        (by unfold mainIo; ac_rfl)
    · -- Branch B: SYS_clone failed (err = -EAGAIN ∨ err = -ENOMEM, singleThread)
      refine BIBase.Entails.trans BI.sep_exists_left.mp (BI.exists_elim fun err => ?_)
      refine acPerm (show _ = iprop(⌜err = 0#64 - Arm64.EAGAIN ∨ err = 0#64 - ENOMEM⌝ ∗
        (rwSharedEnv γ γrw γl ∗ regsOwnAt mainTid { rbInit with x0 := err, x1 := 0#64, x8 := SYS_CLONE } ∗
          (latchWaiter γl ∗ exclMonAt mainTid none ∗ singleThread (.own 1) ∗ erasedTrace ∗
            mainCloneRes ∗ mainIo entries))) by unfold mainCloneRes; ac_rfl) ?_
      refine mtU_sep_pure_elim_l fun herr => ?_
      let rbE := { rbInit with x0 := err, x1 := 0#64, x8 := SYS_CLONE }
      have hcbz : evalPureWord? 0x101c#64 0xb4000720#32 rbE = some (0x1020#64, rbE) := by rcases herr with rfl | rfl <;> rfl
      have htbz : evalPureInstr? 0x1020#64 (.tbz .W64 true (.gpr 0#5) 63 0x1e0#64) rbE = some (rwFailAddr, rbE) := by
        rcases herr with rfl | rfl <;>
          simp [rbE, evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr, Arm64.EAGAIN, ENOMEM, rwFailAddr]
      refine stepPureWord 0x1020#64 rbE (hcode 7 rfl rfl) her (by decide) hcbz ?_
      refine stepPureInstr (inst := .tbz .W64 true (.gpr 0#5) 63 0x1e0#64)
        rwFailAddr rbE (hcode 8 rfl rfl) her (by decide) (by decide) rfl htbz ?_
      refine BIBase.Entails.trans ?_ (rwFail_wp (rb := rbE) hsingle)
      refine BIBase.Entails.trans (BI.sep_mono_left rwSharedEnv_code) ?_
      exact sep_elim_ac (iprop(latchWaiter γl ∗ exclMonAt mainTid none ∗ erasedTrace ∗ mainCloneRes)) (by ac_rfl)

/-! ## Initial-State Carving & Closed Adequacy Proofs -/

private theorem rwInitBytes_seg_eq (base : BitVec 64) (bs : List (BitVec 8))
    (hseg : (base, bs) ∈ rwCodeSegs)
    (hbase : 0x1000 ≤ base.toNat ∧ base.toNat % 0x100 = 0 ∧ base.toNat < 0x1900)
    (hlen : bs.length < 0x100) :
    ∀ (i : Nat) (hi : i < bs.length), rwInitBytes (base + BitVec.ofNat 64 i) = bs[i]'hi := by
  have haux : ∀ segs, (base, bs) ∈ segs →
      (∀ p ∈ segs, p.1.toNat % 0x100 = 0 ∧ p.1.toNat < 0x1900 ∧ p.2.length < 0x100 ∧
        (p.1 = base → p.2 = bs) ∧ (p.1 ≠ base → p.1.toNat / 0x100 ≠ base.toNat / 0x100)) →
      ∀ (i : Nat) (hi : i < bs.length), rwLookupSeg segs (base + BitVec.ofNat 64 i) = some (bs[i]'hi) := by
    intro segs; induction segs with
    | nil => intro h; simp at h
    | cons hd tl ih =>
      intro hmem hall i hi; rcases hd with ⟨b, bbs⟩
      have ⟨hb_mod, hb_lt, hbbs_len, huniq, hne_div⟩ := hall (b, bbs) (List.mem_cons_self ..)
      by_cases heq : b = base
      · subst heq; have hbbs := huniq rfl; subst hbbs
        have hsub : ((b + BitVec.ofNat 64 i) - b).toNat = i := by
          have h1 : (b + BitVec.ofNat 64 i) - b = BitVec.ofNat 64 i := by bv_omega
          rw [h1, BitVec.toNat_ofNat]; omega
        unfold rwLookupSeg; rw [dite_eq_left (by rw [hsub]; exact hi)]; simp [hsub]
      · have hdiv_ne := hne_div heq; dsimp only at hb_mod hb_lt hbbs_len hdiv_ne
        have hadd : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        unfold rwLookupSeg; rw [dite_eq_right (by rw [BitVec.toNat_sub, hadd]; omega)]
        exact ih (List.mem_cons.mp hmem |>.resolve_left fun h => heq (congrArg Prod.fst h).symm)
          (fun p hp => hall p (List.mem_cons_of_mem _ hp)) i hi
  intro i hi; unfold rwInitBytes
  rw [haux rwCodeSegs hseg (by
    intro p hp; simp only [rwCodeSegs, List.mem_cons, List.not_mem_nil, _root_.or_false] at hseg hp
    rcases hseg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by decide, by decide,
        fun h => by first | rfl | (exfalso; revert h; decide),
        fun h => by first | (exfalso; exact h rfl) | decide⟩) i hi]; rfl

private theorem rwInitBytes_data_zero (a : BitVec 64)
    (ha : 0x2000 ≤ a.toNat ∧ a.toNat < 0x200c) : rwInitBytes a = 0#8 := by
  have haux : ∀ segs, (∀ p ∈ segs, p.1.toNat < 0x1900 ∧ p.2.length < 0x100) → rwLookupSeg segs a = none := by
    intro segs hall; induction segs with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨b, bbs⟩; have ⟨hb, hlen⟩ := hall (b, bbs) (List.mem_cons_self ..)
      dsimp only at hb hlen; unfold rwLookupSeg
      rw [dite_eq_right (by rw [BitVec.toNat_sub]; omega)]
      exact ih (fun p hp => hall p (List.mem_cons_of_mem _ hp))
  unfold rwInitBytes
  rw [haux rwCodeSegs (by
    intro p hp; simp only [rwCodeSegs, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩)]; rfl

private def bucketDom (lo hi : Nat) : BitVec 64 → Bool :=
  fun a => decide (lo ≤ a.toNat ∧ a.toNat < hi)

private theorem carveCodeBucket (lo hi : Nat) (base : BitVec 64) (ws : List (BitVec 32))
    (hlo : base.toNat = lo) (hlo_ge : 0x1000 ≤ lo) (hlo_mod : lo % 0x100 = 0)
    (hstep : lo + 0x100 ≤ hi) (hhi : hi ≤ 0x1900) (hlen : 4 * ws.length < 0x100)
    (hseg : (base, wordsToBytes ws) ∈ rwCodeSegs) :
    ownMtFrag (Extra := RwExExtra) (atTid mainTid (memPoolFrag rwLockInitState.mem (bucketDom lo hi))) ⊢
      iprop(codeWords base ws ∗
        ownMtFrag (atTid mainTid (memPoolFrag rwLockInitState.mem (bucketDom (lo + 0x100) hi)))) := by
  let m := rwLockInitState.mem
  have hcarve1 : memPoolFrag m (bucketDom lo hi) =
      memPoolFrag m (bucketDom lo (lo + 0x100)) • memPoolFrag m (bucketDom (lo + 0x100) hi) := by
    rw [memPoolFrag_carve m (sub := bucketDom lo (lo + 0x100))
      (fun a ha => by simp only [bucketDom, decide_eq_true_eq] at ha ⊢; omega)]
    congr 2; funext a; apply Bool.eq_iff_iff.mpr
    simp only [bucketDom, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]; omega
  have hcarve2 := memPoolFrag_carve m (dom := bucketDom lo (lo + 0x100))
    (sub := rangeDom base (wordsToBytes ws).length) (by
      intro a ha; have ha_lt := a.isLt; simp only [rangeDom, wordsToBytes_length] at ha
      simp only [bucketDom, decide_eq_true_eq]
      have ha' := of_decide_eq_true ha; rw [BitVec.toNat_sub] at ha'; omega)
  have hrx : memPoolFrag m (rangeDom base (wordsToBytes ws).length) =
      fragCodeAt base (wordsToBytes ws) • fragPtsTo base .discard (wordsToBytes ws) := by
    refine memPoolFrag_range_rx m base (wordsToBytes ws) (by rw [wordsToBytes_length]; omega) fun i hi' => ?_
    have hi_len : i < 4 * ws.length := by simpa [wordsToBytes_length] using hi'
    have hadd : (base + BitVec.ofNat 64 i).toNat = lo + i := by rw [BitVec.toNat_add, BitVec.toNat_ofNat, hlo]; omega
    have hin : 0x1000 ≤ (base + BitVec.ofNat 64 i).toNat ∧ (base + BitVec.ofNat 64 i).toNat < 0x1900 := by omega
    refine ⟨by simp only [m, rwLockInitState, Mem.perm, Mem.ofFn, rwInitPerm]; rw [ite_eq_left hin]; rfl,
      by simp only [m, rwLockInitState, Mem.isLazyFree, Mem.ofFn, rwInitPerm]; rw [ite_eq_left hin]; rfl,
      by simp only [m, rwLockInitState, Mem.read8, Mem.ofFn]
         exact rwInitBytes_seg_eq base (wordsToBytes ws) hseg ⟨by omega, by omega, by omega⟩
           (by rw [wordsToBytes_length]; omega) i hi'⟩
  rw [hcarve1, hcarve2, hrx, atTid_op, atTid_op, atTid_op, ownMtFrag_op, ownMtFrag_op, ownMtFrag_op]
  exact BI.sep_mono_left (BIBase.Entails.trans BI.sep_elim_left
    (BIBase.Entails.trans BI.sep_elim_left (codeWords_of_frag base ws (by omega))))

private theorem stateBaseFragAtConc_eq (s : Arm64.State) :
    stateBaseFragAtConc .gib64 s =
      fragRegs (MachineRegs.ofState s) • (fragTpidr .discard s.tpidrEl0 •
      (fragBrk s.os.brkStart s.os.brk • (fragPhysMem s.os.physMemAvail •
      (fragFdCredit (freeDynamicFds s.os.fs) •
      (fragVaSlotsAt .gib64 (freeVaSlotsAtCore arm64LinuxCpuView.vaCfg .gib64 s.mem) •
      (fragSigActions s.os.sigActions • (fragSigAltStack s.os.sigAltStack •
      (fragSigMask s.os.sigMask • (fragSigPending s.os.sigPending •
      (fragStdout (ProcessOutcome.traceStreamBytes .stdout s.os.trace) •
      (fragStderr (ProcessOutcome.traceStreamBytes .stderr s.os.trace) •
      (fragFsEntries (.own 1) s.os.fs.entries • memPoolFrag s.mem (fun _ => true))))))))))))) := by
  apply MachineFragCore.ext <;> rfl

private theorem unpack_rwLockInitFrag :
    iprop(ownMtFrag (Extra := RwExExtra) (atTid mainTid (stateBaseFragAtConc .gib64 rwLockInitState)) ∗ erasedTrace) ⊢
      iprop(rwCodeEnv ∗ regsOwnAt mainTid (MachineRegs.ofState rwLockInitState) ∗
        mainCloneRes ∗ mainIo rwLockInitState.os.fs.entries ∗
        ptsTo32 rwLockAddr (.own 1) 0#32 ∗ ptsTo32 rwCellAddr (.own 1) 0#32 ∗ ptsTo32 rwDoneAddr (.own 1) 0#32) := by
  let s := rwLockInitState
  have h2000 : (0x2000#64).toNat = 0x2000 := rfl
  have hcarve_code_data : memPoolFrag s.mem (fun _ => true) =
      memPoolFrag s.mem (bucketDom 0x1000 0x1900) • (memPoolFrag s.mem (rangeDom 0x2000#64 12) •
        memPoolFrag s.mem (fun a => (true && !bucketDom 0x1000 0x1900 a) && !rangeDom 0x2000#64 12 a)) := by
    rw [memPoolFrag_carve s.mem (sub := bucketDom 0x1000 0x1900) (fun _ _ => rfl)]
    congr 1; exact memPoolFrag_carve s.mem (sub := rangeDom 0x2000#64 12) (by
      intro a ha; have ha_lt := a.isLt; have ha' := of_decide_eq_true ha
      rw [BitVec.toNat_sub, h2000] at ha'
      simp only [bucketDom, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not]; omega)
  have hdata_rw : memPoolFrag s.mem (rangeDom 0x2000#64 12) =
      fragPtsTo rwLockAddr (.own 1) (leBytes32 0#32) •
      (fragPtsTo rwCellAddr (.own 1) (leBytes32 0#32) • fragPtsTo rwDoneAddr (.own 1) (leBytes32 0#32)) := by
    have h12 : (leBytes32 0#32 ++ (leBytes32 0#32 ++ leBytes32 0#32)).length = 12 := by decide
    have hpool := memPoolFrag_range_rw s.mem 0x2000#64
      (leBytes32 0#32 ++ (leBytes32 0#32 ++ leBytes32 0#32)) (by rw [h12]; omega) fun i hi => by
        rw [h12] at hi
        have hadd : (0x2000#64 + BitVec.ofNat 64 i).toNat = 0x2000 + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        have hnot1 : ¬ (0x1000 ≤ (0x2000#64 + BitVec.ofNat 64 i).toNat ∧
            (0x2000#64 + BitVec.ofNat 64 i).toNat < 0x1900) := by omega
        have hin2 : 0x2000 ≤ (0x2000#64 + BitVec.ofNat 64 i).toNat ∧
            (0x2000#64 + BitVec.ofNat 64 i).toNat < 0x200c := by omega
        refine ⟨by simp only [s, rwLockInitState, Mem.perm, Mem.ofFn, rwInitPerm]; rw [ite_eq_right hnot1, ite_eq_left hin2]; rfl,
          by simp only [s, rwLockInitState, Mem.isLazyFree, Mem.ofFn, rwInitPerm]; rw [ite_eq_right hnot1, ite_eq_left hin2]; rfl,
          by simp only [s, rwLockInitState, Mem.read8, Mem.ofFn]; rw [rwInitBytes_data_zero _ hin2]
             have : ∀ j (hj : j < (leBytes32 0#32 ++ (leBytes32 0#32 ++ leBytes32 0#32)).length),
                 (leBytes32 0#32 ++ (leBytes32 0#32 ++ leBytes32 0#32))[j]'hj = 0#8 := by decide
             exact (this i _).symm⟩
    rw [h12] at hpool; rw [hpool, fragPtsTo_append (by decide), fragPtsTo_append (by decide)]; rfl
  have hstep := fun (lo : Nat) (base : BitVec 64) (ws : List (BitVec 32)) hlo h1 h2 h3 h4 h5 h6 =>
    carveCodeBucket lo 0x1900 base ws hlo h1 h2 h3 h4 h5 h6
  have hcode_unpack : ownMtFrag (Extra := RwExExtra) (atTid mainTid (memPoolFrag s.mem (bucketDom 0x1000 0x1900))) ⊢
      iprop(codeWords rwMainAddr rwMainWords ∗ codeWords rwWorkerAddr rwWorkerWords ∗
        codeWords rwFailAddr rwFailWords ∗ codeWords rwWriteAcqAddr rwLockWriteAcquireWords ∗
        codeWords rwWriteRelAddr rwLockWriteReleaseWords ∗ codeWords rwReadAcqAddr rwLockReadAcquireWords ∗
        codeWords rwReadRelAddr rwLockReadReleaseWords ∗ codeWords rwSigAddr futexLatchSignalWords ∗
        codeWords rwWaitAddr futexLatchWaitWords) := by
    refine BIBase.Entails.trans (hstep 0x1000 rwMainAddr rwMainWords rfl (by omega) (by omega) (by omega) (by omega) (by decide) (by simp [rwCodeSegs])) (BI.sep_mono_right ?_)
    refine BIBase.Entails.trans (hstep 0x1100 rwWorkerAddr rwWorkerWords rfl (by omega) (by omega) (by omega) (by omega) (by decide) (by simp [rwCodeSegs])) (BI.sep_mono_right ?_)
    refine BIBase.Entails.trans (hstep 0x1200 rwFailAddr rwFailWords rfl (by omega) (by omega) (by omega) (by omega) (by decide) (by simp [rwCodeSegs])) (BI.sep_mono_right ?_)
    refine BIBase.Entails.trans (hstep 0x1300 rwWriteAcqAddr rwLockWriteAcquireWords rfl (by omega) (by omega) (by omega) (by omega) (by decide) (by simp [rwCodeSegs])) (BI.sep_mono_right ?_)
    refine BIBase.Entails.trans (hstep 0x1400 rwWriteRelAddr rwLockWriteReleaseWords rfl (by omega) (by omega) (by omega) (by omega) (by decide) (by simp [rwCodeSegs])) (BI.sep_mono_right ?_)
    refine BIBase.Entails.trans (hstep 0x1500 rwReadAcqAddr rwLockReadAcquireWords rfl (by omega) (by omega) (by omega) (by omega) (by decide) (by simp [rwCodeSegs])) (BI.sep_mono_right ?_)
    refine BIBase.Entails.trans (hstep 0x1600 rwReadRelAddr rwLockReadReleaseWords rfl (by omega) (by omega) (by omega) (by omega) (by decide) (by simp [rwCodeSegs])) (BI.sep_mono_right ?_)
    refine BIBase.Entails.trans (hstep 0x1700 rwSigAddr futexLatchSignalWords rfl (by omega) (by omega) (by omega) (by omega) (by decide) (by simp [rwCodeSegs])) (BI.sep_mono_right ?_)
    exact BIBase.Entails.trans (hstep 0x1800 rwWaitAddr futexLatchWaitWords rfl (by omega) (by omega) (by omega) (by omega) (by decide) (by simp [rwCodeSegs])) BI.sep_elim_left
  let dropFrag : RwProp := iprop(
    ownMtFrag (atTid mainTid (fragBrk rwLockInitState.os.brkStart rwLockInitState.os.brk)) ∗
    ownMtFrag (atTid mainTid (fragPhysMem rwLockInitState.os.physMemAvail)) ∗
    ownMtFrag (atTid mainTid (fragFdCredit (freeDynamicFds rwLockInitState.os.fs))) ∗
    ownMtFrag (atTid mainTid (fragVaSlotsAt .gib64 (freeVaSlotsAtCore arm64LinuxCpuView.vaCfg .gib64 rwLockInitState.mem))) ∗
    ownMtFrag (atTid mainTid (fragSigActions rwLockInitState.os.sigActions)) ∗
    ownMtFrag (atTid mainTid (fragSigPending rwLockInitState.os.sigPending)) ∗
    ownMtFrag (atTid mainTid (memPoolFrag rwLockInitState.mem
      (fun a => (true && !bucketDom 0x1000 0x1900 a) && !rangeDom 0x2000#64 12 a))))
  rw [stateBaseFragAtConc_eq, hcarve_code_data, hdata_rw]
  simp only [s, ProcessOutcome.traceStreamBytes, atTid_op, ownMtFrag_op]
  have htr0 : rwLockInitState.os.trace = [] := rfl
  have htp0 : rwLockInitState.tpidrEl0 = 0#64 := rfl
  have hsa0 : rwLockInitState.os.sigAltStack = {} := rfl
  have hsm0 : rwLockInitState.os.sigMask = 0#64 := rfl
  rw [htr0, htp0, hsa0, hsm0, ← regsOwnAt_eq, ← tpidrOwnAt_eq, ← ptsTo32_eq, ← ptsTo32_eq, ← ptsTo32_eq]
  refine acPerm (show _ = iprop((erasedTrace ∗ ownMtFrag (atTid mainTid (memPoolFrag rwLockInitState.mem (bucketDom 0x1000 0x1900)))) ∗
    (regsOwnAt mainTid (MachineRegs.ofState rwLockInitState) ∗ mainCloneRes ∗ mainIo rwLockInitState.os.fs.entries ∗
      ptsTo32 rwLockAddr (.own 1) 0#32 ∗ ptsTo32 rwCellAddr (.own 1) 0#32 ∗ ptsTo32 rwDoneAddr (.own 1) 0#32 ∗ dropFrag))
    by unfold mainCloneRes mainIo; dsimp only [dropFrag, ProcessOutcome.traceStreamBytes]; ac_rfl) ?_
  refine BIBase.Entails.trans (BI.sep_mono_left (BI.sep_mono_right hcode_unpack)) ?_
  exact sep_elim_ac dropFrag (by unfold rwCodeEnv; ac_rfl)

private theorem rwLockInitState_userVaMapped : UserVaMapped rwLockInitState.mem := by
  intro a hne; simp only [rwLockInitState, Mem.perm, Mem.ofFn, rwInitPerm] at hne
  by_cases h1 : 0x1000 ≤ a.toNat ∧ a.toNat < 0x1900
  · simp only [USER_VA_LIMIT]; omega
  · by_cases h2 : 0x2000 ≤ a.toNat ∧ a.toNat < 0x200c
    · simp only [USER_VA_LIMIT]; omega
    · simp [h1, h2] at hne

private noncomputable def rwLockInitFrag : MachineFrag :=
  fragCpuProfile rwLockInitState.cpu • stateBaseFragAtConc .gib64 rwLockInitState

private theorem rwLockInitFrag_hwMon_eq :
    rwLockInitFrag.hwMon =
      { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none,
        cpuBits := some (Iris.toAgree ⟨cpuProfileToBits rwLockInitState.cpu⟩) } := by
  have hbase : (stateBaseFragAtConc .gib64 rwLockInitState).hwMon =
      { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none } := by
    dsimp only [stateBaseFragAtConc]; rw [stateBaseFragAtCore_eq_struct]; rfl
  change (fragCpuProfile rwLockInitState.cpu).hwMon • (stateBaseFragAtConc .gib64 rwLockInitState).hwMon = _
  rw [hbase]; rfl

private theorem rwLockInitFrag_tpidrDiscard :
    MtTpidrDiscardOnly (atTid mainTid rwLockInitFrag) := by
  rw [mtTpidrDiscardOnly_atTid_iff]
  change TpidrDiscardOnly (stateBaseFragAtConc .gib64 rwLockInitState).tpidr
  simp [stateBaseFragAtConc, TpidrDiscardOnly]

private theorem rwLockInitFrag_exclMonUnknown :
    MtExclMonUnknownOnly (atTid mainTid rwLockInitFrag) := by
  rw [mtExclMonUnknownOnly_atTid_iff]; trivial

private theorem machineRelProp_fragCpuProfile_op (s : Arm64.State) (c : CpuProfile) (f : MachineFrag)
    (hf : MachineRelProp s f) : MachineRelProp s (fragCpuProfile c • f) := by
  rw [machineRelProp_iff_linux] at hf ⊢
  refine ⟨hf.1, hf.2.1, hf.2.2.1, ⟨hf.2.2.2.1.1, hf.2.2.2.1.2⟩, ?_⟩
  have hl : toLinux (fragCpuProfile c • f) = toLinux f := by
    rw [toLinux_op]; exact Iris.ORA.unit_left_id_L (x := toLinux f)
  rw [hl]; exact hf.2.2.2.2

private theorem rwLockInitFrag_rel :
    MtMachineRelProp (GhostMtState.ofSingle rwLockInitState)
      (atTid mainTid rwLockInitFrag) := by
  rw [mtMachineRelProp_ofSingle_iff]
  refine ⟨machineRelProp_fragCpuProfile_op rwLockInitState rwLockInitState.cpu _
    (machineRelProp_stateBaseFragAtConc .gib64 rwLockInitState), trivial, ?_⟩
  rw [rwLockInitFrag_hwMon_eq]; exact ⟨trivial, trivial, trivial, Iris.Agree.toAgree_valid⟩

private theorem rwLockInitFrag_hwMonRel :
    MtHwMonRel .conc (GhostMtState.ofSingle rwLockInitState)
      (atTid mainTid rwLockInitFrag) := by
  have hhw0 := rwLockInitFrag_hwMon_eq
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [mtExclMonAddrUnknownOnly_atTid_iff, hhw0]; trivial
  · intro t _ _; dsimp only [atTid, toThreadCpu]; split <;> trivial
  · intro t; dsimp only [atTid, toThreadCpu]; split <;> trivial
  · intro t ⟨_, hc⟩; dsimp only [atTid, toThreadCpu] at hc; split at hc <;> cases hc
  · intro ag hag; simp [atTid, hhw0] at hag
  · intro ag hag; simp [atTid, hhw0] at hag
  · intro ag hag; simp only [atTid, hhw0, Option.some.injEq] at hag; exact hag.symm

private theorem rwMain_init_wp (Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop)
    (hmulti : ∀ ms' tr',
      ms'.shared.fs.entries = rwLockInitState.os.fs.entries →
      Φ_exit ms' (.exited { exitCode := 42#64, stdout := [], stderr := [], fs := ms'.shared.fs }) tr')
    (hsingle : ∀ ms' tr',
      ms'.shared.fs.entries = rwLockInitState.os.fs.entries →
      Φ_exit ms' (.exited { exitCode := 11#64, stdout := [], stderr := [], fs := ms'.shared.fs }) tr') :
    iprop(singleThread (DFrac.own 1) ∗
        ownMtFrag (Extra := RwExExtra) (atTid mainTid rwLockInitFrag) ∗
        erasedTrace ∗ exclMonAt mainTid none) ⊢
      |={⊤, ⊤}=> wpGen Program.pureMem Φ_exit mainTid ⊤ rwLockInitState.pc := by
  refine BIBase.Entails.trans ?_ Iris.fupd_intro
  have hcpu_split : ownMtFrag (Extra := RwExExtra) (atTid mainTid rwLockInitFrag) ⊢
      iprop(mtCpuLse ∗ ownMtFrag (atTid mainTid (stateBaseFragAtConc .gib64 rwLockInitState))) := by
    unfold rwLockInitFrag
    rw [atTid_op, ownMtFrag_op, ← mtCpuProfileOwn_eq]
    exact BI.sep_mono_left (mtCpuLse_of_profile (c := rwLockInitState.cpu) rfl)
  refine BIBase.Entails.trans (BI.sep_mono_right (BI.sep_mono_left hcpu_split)) ?_
  refine acPerm (show _ = iprop((ownMtFrag (Extra := RwExExtra)
    (atTid mainTid (stateBaseFragAtConc .gib64 rwLockInitState)) ∗ erasedTrace) ∗
    (mtCpuLse ∗ singleThread (DFrac.own 1) ∗ exclMonAt mainTid none)) by ac_rfl) ?_
  refine BIBase.Entails.trans (BI.sep_mono_left unpack_rwLockInitFrag) ?_
  refine acPerm (show _ = iprop(rwCodeEnv ∗ regsOwnAt mainTid (MachineRegs.ofState rwLockInitState) ∗
    mtCpuLse ∗ mainCloneRes ∗ mainIo rwLockInitState.os.fs.entries ∗ ptsTo32 rwLockAddr (.own 1) 0#32 ∗
    ptsTo32 rwCellAddr (.own 1) 0#32 ∗ ptsTo32 rwDoneAddr (.own 1) 0#32 ∗
    singleThread (.own 1) ∗ exclMonAt mainTid none) by ac_rfl) ?_
  rw [wpGen_eq]; exact rwMain_wp hmulti hsingle

/-! ## Closed End-to-End Adequacy Theorems -/

public section

/-- Closed multi-threaded adequacy theorem for the 2-thread `RwLock` + `FutexLatch` program under
    `Program.pureMem`: every reachable state either cleanly terminated satisfying `rwLockExitSpec`
    (exit code `42` when `SYS_clone` spawned Worker, or `11` (`EAGAIN`) when `SYS_clone` failed)
    or is still running with a valid next step. -/
theorem rwLock_example_adequacy :
    ∀ ms' tr,
      MtStepsTrace Program.pureMem (MtState.ofSingle rwLockInitState) ms' tr →
        (∃ o, ProcessTerminated ms' o ∧ rwLockExitSpec ms' o tr) ∨
        (ms'.procStatus = .Running ∧ ∃ ms'', MtStepU Program.pureMem ms' ms'') := by
  refine mt_wpGen_adequacy_outcome_erased_excl (Extra := RwExExtra)
    (prog := Program.pureMem) (Φ_exit := rwLockExitSpec) (s0 := rwLockInitState)
    (f0 := atTid mainTid rwLockInitFrag)
    rfl rwLockInitState_userVaMapped ⟨rfl, rfl, rfl⟩ rwLockInitFrag_rel rwLockInitFrag_tpidrDiscard
    (mtDitRel_atTid _ _ _) (rwMain_init_wp rwLockExitSpec ?_ ?_) rwLockInitFrag_exclMonUnknown
    (hhw := rwLockInitFrag_hwMonRel)
  · intro _ _ _; exact ⟨_, rfl, rfl, rfl, rfl, Or.inl rfl⟩
  · intro _ _ _; exact ⟨_, rfl, rfl, rfl, rfl, Or.inr rfl⟩

/-- Closed `ProcessPartialRunsTo` corollary for the 2-thread `RwLock` + `FutexLatch` program under
    `Program.pureMem`. -/
theorem rwLock_example_partialRunsTo :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle rwLockInitState)
      rwLockOutcomePost (fun _ => False) (fun _ _ => True) := by
  refine mt_wp_adequacy_processPartialRunsTo_erased_excl (Extra := RwExExtra)
    (prog := Program.pureMem) (post := rwLockOutcomePost)
    (oom := fun _ => False) (tracePost := fun _ _ => True) (s0 := rwLockInitState)
    (f0 := atTid mainTid rwLockInitFrag)
    rfl rwLockInitState_userVaMapped ⟨rfl, rfl, rfl⟩ rwLockInitFrag_rel rwLockInitFrag_tpidrDiscard
    (mtDitRel_atTid _ _ _) (rwMain_init_wp _ ?_ ?_) rwLockInitFrag_exclMonUnknown
    (hhw := rwLockInitFrag_hwMonRel)
  · intro _ _ _; exact ⟨⟨rfl, rfl, rfl, Or.inl rfl⟩, trivial⟩
  · intro _ _ _; exact ⟨⟨rfl, rfl, rfl, Or.inr rfl⟩, trivial⟩

end -- public section (theorems)

end ProofLib.Arm64.Concurrent.Lib
