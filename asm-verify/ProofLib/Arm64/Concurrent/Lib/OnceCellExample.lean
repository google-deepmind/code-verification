/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.FutexSync
public import ProofLib.Arm64.Concurrent.Lib.OnceCell

import ProofLib.Arm64.Concurrent.Lib.Ghost
import ProofLib.Arm64.Concurrent.Lib.SyscallSteps
import ProofLib.Arm64.Concurrent.Lib.SpinLock
import ProofLib.Arm64.Core.MtAdequacyUnified
import ProofLib.Arm64.Core.MtWorld
import ProofLib.Arm64.Core.MtWpUnified
import ProofLib.Arm64.Core.MtInvariants
import ProofLib.Arm64.Core.World
import ProofLib.Core.WorldBase

/-!
# Closed End-to-End Multi-Threaded `OnceCell` Example

Self-contained 2-thread AArch64 example exercising `ProofLib.Arm64.Concurrent.Lib.OnceCell`
under `Program.pureMem` with real `SYS_clone` multi-threading and `FutexLatch` join:
- `onceExStateAddr = 0x2000` holds the 3-state `OnceCell` word (`0 = uninit`, `1 = init`, `2 = done`).
- `onceExDataAddr = 0x2004` holds the one-time-initialized 32-bit payload cell: initially owned
  exclusively inside the invariant as `Pre := ptsTo32 onceExDataAddr (.own 1) 0#32`, and frozen to
  persistent read-only `P v := ptsTo32 onceExDataAddr .discard v ∗ ⌜v = 42#32⌝` once initialized.
- `onceExLatchAddr = 0x2008` holds a `FutexLatch` used to join the worker before process exit.
- Main initializes the `OnceCell` via `onceNewWords`, allocates the `FutexLatch`, and spawns
  Worker via `SYS_clone`.
- Both Main and Worker call the exact same shared `onceExGetOrInitWords` routine:
  - Call `onceTryBeginWords(onceExStateAddr)`.
  - Whichever thread wins (`x0 = 1`, holding exclusive `onceInitTok γ ∗ ptsTo32 onceExDataAddr (.own 1) 0#32`)
    writes `42#32` into `[onceExDataAddr]`, ghost-persists the cell to `.discard`, and publishes
    completion via `onceCompleteWords(onceExStateAddr)` (`STLR 2` + `FUTEX_WAKE_PRIVATE` broadcast).
  - Both winner and loser (which blocks on `FUTEX_WAIT_PRIVATE` or hits the zero-RMW fast path)
    obtain persistent `onceDone γ 42#32 ∗ ptsTo32 onceExDataAddr .discard 42#32` and read `w := [onceExDataAddr] = 42`.
- Worker signals `FutexLatch` and exits via `SYS_exit(0)`.
- Main waits on `FutexLatch`, calls `onceGetFastWords(onceExStateAddr)` (proving fast-path
  returns `1`), verifies it is nonzero, and exits via `SYS_exit_group(42)` (or `SYS_exit_group(11)`
  / `EAGAIN` if `SYS_clone` fails).
-/

open Arm64 Arm64.Process AtomSep AtomSep.MtIris
open Iris.BI Iris.BI.BIBase Iris.ORA

namespace ProofLib.Arm64.Concurrent.Lib

public section

/-! ### 1. Program Layout, Machine Code, Initial State, & Specifications -/

@[expose] def onceExMainAddr      : BitVec 64 := 0x10000#64
@[expose] def onceExWorkerAddr    : BitVec 64 := 0x10100#64
@[expose] def onceExFailAddr      : BitVec 64 := 0x10200#64
@[expose] def onceExNewAddr       : BitVec 64 := 0x10300#64
@[expose] def onceExTryBeginAddr  : BitVec 64 := 0x10400#64
@[expose] def onceExCompleteAddr  : BitVec 64 := 0x10500#64
@[expose] def onceExGetFastAddr   : BitVec 64 := 0x10600#64
@[expose] def onceExLatchSigAddr  : BitVec 64 := 0x10700#64
@[expose] def onceExLatchWaitAddr : BitVec 64 := 0x10800#64
@[expose] def onceExGetOrInitAddr : BitVec 64 := 0x10900#64

@[expose] def onceExStateAddr     : BitVec 64 := 0x2000#64
@[expose] def onceExDataAddr      : BitVec 64 := 0x2004#64
@[expose] def onceExLatchAddr     : BitVec 64 := 0x2008#64

/-- Main thread code (20 insns at `onceExMainAddr`). -/
@[expose] def onceExMainWords : List (BitVec 32) :=
  [ 0xd2840014#32  -- 0x10000 (0):  movz x20, #0x2000            (x20 := onceExStateAddr = 0x2000)
  , 0xaa1403e0#32  -- 0x10004 (1):  mov  x0, x20                 (x0 := 0x2000)
  , 0x940000be#32  -- 0x10008 (2):  bl   onceExNewAddr           (-> 0x10300)
  , 0xd281e000#32  -- 0x1000c (3):  movz x0, #0x0f00             (CLONE_THREAD_REQUIRED lo)
  , 0xf2a00020#32  -- 0x10010 (4):  movk x0, #1, lsl #16         (x0 := 0x10f00)
  , 0xd2800001#32  -- 0x10014 (5):  movz x1, #0                  (child_stack := 0)
  , 0xd2801b88#32  -- 0x10018 (6):  movz x8, #220                (SYS_clone)
  , 0xd4000001#32  -- 0x1001c (7):  svc  #0
  , 0xb4000700#32  -- 0x10020 (8):  cbz  x0, onceExWorkerAddr    (child -> 0x10100)
  , 0xb7f80ee0#32  -- 0x10024 (9):  tbnz x0, #63, onceExFailAddr (error -> 0x10200)
  , 0x94000236#32  -- 0x10028 (10): bl   onceExGetOrInitAddr     (-> 0x10900)
  , 0x2a0003f3#32  -- 0x1002c (11): mov  w19, w0                 (save w19 := 42)
  , 0x91002280#32  -- 0x10030 (12): add  x0, x20, #8             (x0 := 0x2008 = onceExLatchAddr)
  , 0x940001f3#32  -- 0x10034 (13): bl   onceExLatchWaitAddr     (-> 0x10800)
  , 0xaa1403e0#32  -- 0x10038 (14): mov  x0, x20                 (x0 := 0x2000)
  , 0x94000171#32  -- 0x1003c (15): bl   onceExGetFastAddr       (-> 0x10600)
  , 0xb4000e00#32  -- 0x10040 (16): cbz  x0, onceExFailAddr      (check fast path == 1)
  , 0x2a1303e0#32  -- 0x10044 (17): mov  w0, w19                 (x0 := 42)
  , 0xd2800bc8#32  -- 0x10048 (18): movz x8, #94                 (SYS_exit_group)
  , 0xd4000001#32  -- 0x1004c (19): svc  #0
  ]

/-- Worker thread code (6 insns at `onceExWorkerAddr`). -/
@[expose] def onceExWorkerWords : List (BitVec 32) :=
  [ 0x94000200#32  -- 0x10100 (0):  bl   onceExGetOrInitAddr     (-> 0x10900)
  , 0x91002280#32  -- 0x10104 (1):  add  x0, x20, #8             (x0 := 0x2008 = onceExLatchAddr)
  , 0x9400017e#32  -- 0x10108 (2):  bl   onceExLatchSigAddr      (-> 0x10700)
  , 0xd2800000#32  -- 0x1010c (3):  movz x0, #0                  (exit status := 0)
  , 0xd2800ba8#32  -- 0x10110 (4):  movz x8, #93                 (SYS_exit)
  , 0xd4000001#32  -- 0x10114 (5):  svc  #0
  ]

/-- Clone-failure exit stub (3 insns at `onceExFailAddr`): `SYS_exit_group(11)` (`EAGAIN`). -/
@[expose] def onceExFailWords : List (BitVec 32) :=
  [ 0xd2800160#32  -- 0x10200 (0):  movz x0, #11                 (EAGAIN)
  , 0xd2800bc8#32  -- 0x10204 (1):  movz x8, #94                 (SYS_exit_group)
  , 0xd4000001#32  -- 0x10208 (2):  svc  #0
  ]

/-- Shared symmetric `once_get_or_init` routine (11 insns at `onceExGetOrInitAddr`):
expects `x20 = onceExStateAddr`, saves `x30` in `x21`, races via `onceTryBeginWords`,
initializes `[x20 + 4] := 42` + `onceCompleteWords` if winner (`x0 = 1`), then loads
`w0 := [x20 + 4]` (`= 42`) and returns to the caller. -/
@[expose] def onceExGetOrInitWords : List (BitVec 32) :=
  [ 0xaa1e03f5#32  -- 0x10900 (0):  mov  x21, x30                (save caller LR)
  , 0xaa1403e0#32  -- 0x10904 (1):  mov  x0, x20                 (x0 := 0x2000)
  , 0x97fffebe#32  -- 0x10908 (2):  bl   onceExTryBeginAddr      (-> 0x10400)
  , 0xb40000a0#32  -- 0x1090c (3):  cbz  x0, +20                 (loser -> 0x10920)
  , 0x52800541#32  -- 0x10910 (4):  movz w1, #42                 (winner: w1 := 42)
  , 0xb9000681#32  -- 0x10914 (5):  str  w1, [x20, #4]           ([0x2004] := 42)
  , 0xaa1403e0#32  -- 0x10918 (6):  mov  x0, x20                 (x0 := 0x2000)
  , 0x97fffef9#32  -- 0x1091c (7):  bl   onceExCompleteAddr      (-> 0x10500)
  , 0xb9400680#32  -- 0x10920 (8):  ldr  w0, [x20, #4]           (w0 := [0x2004] = 42)
  , 0xaa1503fe#32  -- 0x10924 (9):  mov  x30, x21                (restore caller LR)
  , 0xd65f03c0#32  -- 0x10928 (10): ret
  ]

@[expose] def onceExCodeWordSegs : List (BitVec 64 × List (BitVec 32)) :=
  [ (onceExMainAddr, onceExMainWords), (onceExWorkerAddr, onceExWorkerWords)
  , (onceExFailAddr, onceExFailWords), (onceExNewAddr, onceNewWords)
  , (onceExTryBeginAddr, onceTryBeginWords), (onceExCompleteAddr, onceCompleteWords)
  , (onceExGetFastAddr, onceGetFastWords), (onceExLatchSigAddr, futexLatchSignalWords)
  , (onceExLatchWaitAddr, futexLatchWaitWords), (onceExGetOrInitAddr, onceExGetOrInitWords) ]

@[expose] def onceExCodeSegs : List (BitVec 64 × List (BitVec 8)) :=
  onceExCodeWordSegs.map fun (base, ws) => (base, wordsToBytes ws)

@[expose] def onceExLookupCodeSeg : List (BitVec 64 × List (BitVec 8)) → BitVec 64 → Option (BitVec 8)
  | [], _ => none
  | (base, bs) :: rest, a =>
      if h : (a - base).toNat < bs.length then some (bs[(a - base).toNat]'h) else onceExLookupCodeSeg rest a

@[expose] def onceExInitPerm (a : BitVec 64) : Option Perm :=
  if (onceExLookupCodeSeg onceExCodeSegs a).isSome then some Perm.rx
  else if onceExStateAddr.toNat ≤ a.toNat ∧ a.toNat < onceExStateAddr.toNat + 12 then some Perm.rw else none

@[expose] def onceExInitBytes (a : BitVec 64) : BitVec 8 := (onceExLookupCodeSeg onceExCodeSegs a).getD 0#8

@[expose] def onceExInitFds (fd : BitVec 64) : Option FdEntry :=
  if fd = 0#64 then some (stdioStdinFd 0) else if fd = 1#64 ∨ fd = 2#64 then some stdioOutFd else none

@[expose] def onceExInitState : Arm64.State :=
  { pc := onceExMainAddr, mem := Mem.ofFn onceExInitBytes onceExInitPerm,
    os := { fs := AsmCore.Process.initFsState {} }, cpu := CpuProfile.armv8_1 }

/-- Clean termination spec: `signal = none`, empty `stdout`/`stderr`, exit `42` when
`SYS_clone` spawned the worker or `11` (`EAGAIN`) when `SYS_clone` failed. -/
@[expose] def onceExExitSpec (_ms' : MtState) : TermOutcome → List Arm64.Effect → Prop
  | .exited out, _ =>
      out.signal = none ∧ out.stdout = [] ∧ out.stderr = [] ∧
        (out.exitCode = 42#64 ∨ out.exitCode = 11#64)
  | .oom _, _ => False

@[expose] def onceExOutcomePost (out : ProcessOutcome) : Prop :=
  out.signal = none ∧ out.stdout = [] ∧ out.stderr = [] ∧ (out.exitCode = 42#64 ∨ out.exitCode = 11#64)

end

/-! ### 2. Private Ghost Setup, Resource Bundles, & Iris Combinators -/

private theorem mtSep_eq_of_equiv {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra} (h : P ⊣⊢ Q) : P = Q := by
  cases P; cases Q; congr; funext n x; exact propext ⟨h.1 n x, h.2 n x⟩
private local instance {Extra : Nat → Iris.GFunctor} : Std.Associative (α := MtIPropFor Extra) (BIBase.sep (PROP := MtIPropFor Extra)) := ⟨fun _ _ _ => mtSep_eq_of_equiv sep_assoc⟩
private local instance {Extra : Nat → Iris.GFunctor} : Std.Commutative (α := MtIPropFor Extra) (BIBase.sep (PROP := MtIPropFor Extra)) := ⟨fun _ _ => mtSep_eq_of_equiv sep_comm⟩
private theorem entails_ac {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra} (h : P = Q) : P ⊢ Q := BIBase.Entails.of_eq h
private theorem monoL {Extra : Nat → Iris.GFunctor} {P P' Q : MtIPropFor Extra} (h : P ⊢ P') : iprop(P ∗ Q) ⊢ iprop(P' ∗ Q) := sep_mono h .rfl
private theorem monoR {Extra : Nat → Iris.GFunctor} {P Q Q' : MtIPropFor Extra} (h : Q ⊢ Q') : iprop(P ∗ Q) ⊢ iprop(P ∗ Q') := sep_mono .rfl h
private theorem dupPers {Extra : Nat → Iris.GFunctor} {P : MtIPropFor Extra} [Persistent P] : P ⊢ iprop(P ∗ P) := persistent_sep_dup_mp
private theorem pure_sep_elim_l {Extra : Nat → Iris.GFunctor} {φ : Prop} {P Q : MtIPropFor Extra} (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  (sep_mono (pure_elim' fun hφ => wand_intro (sep_elim_right.trans (h hφ))) .rfl).trans (sep_comm.mp.trans wand_elim_right)
private theorem pure_intro_sep_l {Extra : Nat → Iris.GFunctor} {φ : Prop} {P : MtIPropFor Extra} (hφ : φ) : P ⊢ iprop(⌜φ⌝ ∗ P) :=
  emp_sep.mpr.trans (sep_mono (pure_intro hφ) .rfl)
private theorem exists_elim_sep_l {Extra : Nat → Iris.GFunctor} {α : Sort _} {Φ : α → MtIPropFor Extra} {R Q : MtIPropFor Extra}
    (h : ∀ x : α, iprop(Φ x ∗ R) ⊢ Q) : iprop((∃ x : α, Φ x) ∗ R) ⊢ Q := sep_exists_right.mp.trans (exists_elim h)
private theorem sep_or_l_elim {Extra : Nat → Iris.GFunctor} {A B R Q : MtIPropFor Extra}
    (hA : iprop(A ∗ R) ⊢ Q) (hB : iprop(B ∗ R) ⊢ Q) : iprop((A ∨ B) ∗ R) ⊢ Q := sep_or_right.mp.trans (or_elim hA hB)

private abbrev OnceExExtra : Nat → Iris.GFunctor :=
  consExtra (OnceGhostUR (BitVec 32)) (consExtra (OneShotUR Unit) (consExtra ExclTokUR emptyExtra))
private abbrev onceExNs : AtomSep.MtIris.Namespace := nsLeft nsRoot
private abbrev onceExLatchNs : AtomSep.MtIris.Namespace := nsRight nsRoot
private def onceExPre : MtIPropFor OnceExExtra := ptsTo32 onceExDataAddr (.own 1) 0#32
private def onceExPost (v : BitVec 32) : MtIPropFor OnceExExtra := iprop(ptsTo32 onceExDataAddr .discard v ∗ ⌜v = 42#32⌝)
private instance instPersistentOnceExPost (v : BitVec 32) : Persistent (onceExPost v) := by unfold onceExPost; infer_instance

private def onceExCodeEnv {Extra : Nat → Iris.GFunctor} : List (BitVec 64 × List (BitVec 32)) → MtIPropFor Extra
  | [] => iprop(emp) | (base, ws) :: rest => iprop(codeWords base ws ∗ onceExCodeEnv rest)
private instance instPersistentOnceExCodeEnv {Extra : Nat → Iris.GFunctor} (segs : List (BitVec 64 × List (BitVec 32))) :
    Persistent (onceExCodeEnv (Extra := Extra) segs) := by induction segs with | nil => dsimp [onceExCodeEnv]; infer_instance | cons _ _ _ => dsimp [onceExCodeEnv]; infer_instance
private def onceExEnv {Extra : Nat → Iris.GFunctor} : MtIPropFor Extra := iprop(onceExCodeEnv onceExCodeWordSegs ∗ erasedTrace)
private instance instPersistentOnceExEnv {Extra : Nat → Iris.GFunctor} : Persistent (onceExEnv (Extra := Extra)) := by unfold onceExEnv; infer_instance
private def onceExCloneRes {Extra : Nat → Iris.GFunctor} : MtIPropFor Extra :=
  iprop(tpidrOwnAt mainTid .discard 0#64 ∗ ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗ ownMtFrag (atTid mainTid (fragSigMask 0#64)))
private def onceExExitRes {Extra : Nat → Iris.GFunctor} (entries : FsPath → Option FsEntry) : MtIPropFor Extra :=
  iprop(ownMtFrag (atTid mainTid (fragStdout [])) ∗ ownMtFrag (atTid mainTid (fragStderr [])) ∗ ownMtFrag (atTid mainTid (fragFsEntries (.own 1) entries)))
private theorem onceExEnv_erasedTrace {Extra : Nat → Iris.GFunctor} : onceExEnv (Extra := Extra) ⊢ erasedTrace := sep_elim_right
private theorem onceExEnv_seg {Extra : Nat → Iris.GFunctor} (base : BitVec 64) (ws : List (BitVec 32)) (hmem : (base, ws) ∈ onceExCodeWordSegs) :
    onceExEnv (Extra := Extra) ⊢ codeWords base ws := by
  suffices h : ∀ segs : List (BitVec 64 × List (BitVec 32)), (base, ws) ∈ segs → onceExCodeEnv (Extra := Extra) segs ⊢ codeWords base ws from
    sep_elim_left.trans (h onceExCodeWordSegs hmem)
  intro segs hm; induction segs with | nil => cases hm | cons _ _ ih => rcases List.mem_cons.mp hm with rfl | hrest; exact sep_elim_left; exact sep_elim_right.trans (ih hrest)
private theorem onceExEnv_word {Extra : Nat → Iris.GFunctor} {base pc : BitVec 64} {ws : List (BitVec 32)} {w : BitVec 32}
    (hmem : (base, ws) ∈ onceExCodeWordSegs) (i : Nat) (hget : ws[i]? = some w) (hpc : pc = base + BitVec.ofNat 64 (4 * i)) :
    onceExEnv (Extra := Extra) ⊢ codeWord pc w := (onceExEnv_seg base ws hmem).trans (codeWords_lookup i hget hpc)
private theorem onceExEnv_seg_trace {Extra : Nat → Iris.GFunctor} {base : BitVec 64} {ws : List (BitVec 32)}
    (hmem : (base, ws) ∈ onceExCodeWordSegs) :
    onceExEnv (Extra := Extra) ⊢ iprop((codeWords base ws ∗ erasedTrace) ∗ onceExEnv) :=
  dupPers.trans (monoL (dupPers.trans (sep_mono (onceExEnv_seg base ws hmem) onceExEnv_erasedTrace)))
private theorem onceExEnv_word_trace {Extra : Nat → Iris.GFunctor} {base pc : BitVec 64} {ws : List (BitVec 32)} {w : BitVec 32}
    (hmem : (base, ws) ∈ onceExCodeWordSegs) (i : Nat) (hget : ws[i]? = some w) (hpc : pc = base + BitVec.ofNat 64 (4 * i)) :
    onceExEnv (Extra := Extra) ⊢ iprop((codeWord pc w ∗ erasedTrace) ∗ onceExEnv) :=
  dupPers.trans (monoL (dupPers.trans (sep_mono (onceExEnv_word hmem i hget hpc) onceExEnv_erasedTrace)))

/-! ### 3. Frame-Preserving Persistence for `ptsTo32` (`(.own 1) ~~> .discard`) -/

private theorem atTid_fragPtsTo_threads (tid : Tid) (addr : BitVec 64) (dq : Iris.DFrac) (bs : List (BitVec 8)) :
    (atTid tid (fragPtsTo addr dq bs)).threads = fun _ => {} := by
  funext t; simp only [atTid, toThreadCpu, fragPtsTo]; split <;> rfl

private theorem mtMachine_discard_ptsTo32 (addr : BitVec 64) (dq : Iris.DFrac) (v : BitVec 32) :
    (◯V (atTid mainTid (fragPtsTo addr dq (leBytes32 v))) : MtMachineUR) ~~>
      (◯V (atTid mainTid (fragPtsTo addr .discard (leBytes32 v))) : MtMachineUR) := by
  let f1 : MtMachineFrag := atTid mainTid (fragPtsTo addr dq (leBytes32 v))
  let f2 : MtMachineFrag := atTid mainTid (fragPtsTo addr .discard (leBytes32 v))
  refine Iris.View.frag_update (R := MtMachineViewRel) fun a _ bf hvr => ?_
  rcases a with ⟨⟨mode, allowOom, ms⟩⟩
  rcases hvr with ⟨hva, hsig, ⟨hthreads, hshared, hlinux, hicache, hzva, hcache⟩, hconc, htot, hfpcr, hmov, hhw⟩
  have hth_eq : (f2 • bf).threads = (f1 • bf).threads := by
    funext t; change f2.threads t • bf.threads t = f1.threads t • bf.threads t
    rw [atTid_fragPtsTo_threads, atTid_fragPtsTo_threads]
  have hcode_eq : (f2 • bf).linux.codeMem = (f1 • bf).linux.codeMem := rfl
  have hos_eq : (f2 • bf).linux.os = (f1 • bf).linux.os := rfl
  dsimp only [f1, f2] at hth_eq hcode_eq hos_eq
  have hth_t : ∀ t, (atTid mainTid (fragPtsTo addr .discard (leBytes32 v)) • bf).threads t =
      (atTid mainTid (fragPtsTo addr dq (leBytes32 v)) • bf).threads t := fun t => congrFun hth_eq t
  refine ⟨hva, hsig, ⟨fun t ht => by rw [hth_eq] at ht ⊢; exact hthreads t ht, hshared, ?_, hicache, hzva, hcache⟩, ?_, ?_, hfpcr, hmov, ?_⟩
  · rcases hlinux with ⟨hdata, hrest⟩
    refine ⟨fun x c hc => ?_, hrest⟩
    change f2.linux.dataMem x • bf.linux.dataMem x = some c at hc
    have hlen : (leBytes32 v).length ≤ 2 ^ 64 := by simp
    by_cases hidx : (x - addr).toNat < (leBytes32 v).length
    · let b : DiscreteVal (BitVec 8) := ⟨(leBytes32 v)[(x - addr).toNat]'hidx⟩
      have hf2 : f2.linux.dataMem x = some (.inr (.discard, Iris.toAgree b)) := by
        change (fragPtsTo addr .discard (leBytes32 v)).dataMem x = _; simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte, b]
      have hf1 : f1.linux.dataMem x = some (.inr (dq, Iris.toAgree b)) := by
        change (fragPtsTo addr dq (leBytes32 v)).dataMem x = _; simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte, b]
      rw [hf2] at hc
      cases hbfx : bf.linux.dataMem x with
      | none =>
        rw [hbfx] at hc; injection hc with hc_eq; subst hc_eq
        have hold : (f1 • bf).linux.dataMem x = some (.inr (dq, Iris.toAgree b)) := by
          change f1.linux.dataMem x • bf.linux.dataMem x = _; rw [hf1, hbfx]; rfl
        obtain ⟨_, b', hb', hnlf, hr8, hperm⟩ := hdata x _ hold
        refine ⟨Iris.DFrac.valid_discard, b', hb', hnlf, hr8, ?_⟩
        cases dq with | discard => exact hperm | own _ | ownDiscard _ => rw [hperm]; rfl
      | some c2 =>
        rw [hbfx] at hc
        have hold : (f1 • bf).linux.dataMem x = Iris.ORA.op (some (.inr (dq, Iris.toAgree b) : DataCellUR)) (some c2) := by
          change f1.linux.dataMem x • bf.linux.dataMem x = _; rw [hf1, hbfx]
        cases c2 with
        | inl _ => exact False.elim (hdata x .invalid hold)
        | invalid => exact False.elim (hdata x .invalid hold)
        | inr p2 =>
          rcases p2 with ⟨dq2, ag2⟩; injection hc with hc_eq; subst hc_eq
          obtain ⟨hdq_op, b', hb', hnlf, hr8, hperm⟩ := hdata x _ hold
          refine ⟨Iris.ORA.Discrete.discrete_valid (Iris.DFrac.update_discard 0 (some dq2) hdq_op.validN), b', hb', hnlf, hr8, ?_⟩
          cases dq2 with
          | discard => cases dq with | discard => exact hperm | own _ | ownDiscard _ => change ms.shared.mem.perm x = some Perm.rw at hperm; change (ms.shared.mem.perm x).r = true; rw [hperm]; rfl
          | own _ | ownDiscard _ => cases dq <;> exact hperm
    · have hf2 : f2.linux.dataMem x = none := by change (fragPtsTo addr .discard (leBytes32 v)).dataMem x = none; simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte]
      have hf1 : f1.linux.dataMem x = none := by change (fragPtsTo addr dq (leBytes32 v)).dataMem x = none; simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte]
      rw [hf2] at hc; exact hdata x c (by change f1.linux.dataMem x • bf.linux.dataMem x = some c; rw [hf1]; exact hc)
  · intro hm; obtain ⟨htp, hdit, hexcl⟩ := hconc hm
    exact ⟨fun t => by have := htp t; rw [← hth_t t] at this; exact this,
           fun t hne => by rw [hth_t t] at hne ⊢; exact hdit t hne,
           fun t => by have := hexcl t; rw [← hth_t t] at this; exact this⟩
  · intro hm
    cases mode with
    | conc => exact False.elim hm
    | total => intro t ts hts; rw [hth_t t]; exact htot hm t ts hts
    | totalMon mons =>
      intro t; have ht := htot hm t
      cases hf : mons.find? (fun p => p.1 == t) with
      | none => simp only [hf] at ht ⊢; intro ts hts; rw [hth_t t]; exact ht ts hts
      | some p => simp only [hf] at ht ⊢; rw [hth_t t]; exact ht
  · refine ⟨?_, hhw.2.1, hhw.2.2⟩
    cases mode with
    | conc =>
      exact ⟨fun t => by rw [hth_t t]; exact hhw.1.1 t,
             fun t ts hts => by rw [hth_t t]; exact hhw.1.2.1 t ts hts,
             fun t => by rw [hth_t t]; exact hhw.1.2.2.1 t,
             fun t => by rw [hth_t t]; exact hhw.1.2.2.2 t⟩
    | total =>
      exact ⟨fun t ts hts => by rw [hth_t t]; exact hhw.1.1 t ts hts,
             fun t => by rw [hth_t t]; exact hhw.1.2 t⟩
    | totalMon _ =>
      exact ⟨fun t ts hts => by rw [hth_t t]; exact hhw.1.1 t ts hts,
             fun t => by rw [hth_t t]; exact hhw.1.2 t⟩

private theorem ptsTo32_persist {Extra : Nat → Iris.GFunctor} (addr : BitVec 64) (dq : Iris.DFrac) (v : BitVec 32) :
    ptsTo32 (Extra := Extra) addr dq v ⊢ |==> ptsTo32 addr .discard v := by
  rw [ptsTo32_eq, ptsTo32_eq]; exact ownUCMRA_update 2 MachineGName (mtMachine_discard_ptsTo32 addr dq v)

/-! ### 4. Pure-Instruction Stepping Helpers -/

private theorem onceEx_pure_step {Extra : Nat → Iris.GFunctor} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {base pc pc' : BitVec 64} (pcNext : BitVec 64) {ws : List (BitVec 32)} {w : BitVec 32}
    {rb rb' : MachineRegs} {R : MtIPropFor Extra}
    (hmem : (base, ws) ∈ onceExCodeWordSegs) (i : Nat) (hget : ws[i]? = some w)
    (hpc : pc = base + BitVec.ofNat 64 (4 * i)) (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc w rb = some (pc', rb')) (hpc' : pc' = pcNext)
    (hcont : iprop(onceExEnv ∗ regsOwnAt tid rb' ∗ R) ⊢ wpStop Program.pureMem stop tid ⊤ pcNext) :
    iprop(onceExEnv ∗ regsOwnAt tid rb ∗ R) ⊢ wpStop Program.pureMem stop tid ⊤ pc := by
  subst hpc'
  have hdup : iprop(onceExEnv (Extra := Extra) ∗ regsOwnAt tid rb ∗ R) ⊢
      iprop((codeWord pc w ∗ regsOwnAt tid rb ∗ erasedTrace) ∗ (onceExEnv ∗ R)) :=
    (monoL (onceExEnv_word_trace hmem i hget hpc)).trans (entails_ac (by ac_rfl))
  have hstep := wpOneStep_evalPureWord (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpModeStop .div Program.pureMem stop) (tid := tid) (E := ⊤) halign heval
  rw [← wpModeStop_div] at hcont ⊢
  exact wpModeStop_step_run (m := .div) (A := iprop(codeWord pc w ∗ regsOwnAt tid rb ∗ erasedTrace))
    (B := regsOwnAt tid rb') (R := iprop(onceExEnv ∗ R)) hstep hdup ((entails_ac (by ac_rfl)).trans hcont)

private theorem evalPure_movz {pc : BitVec 64} {word : BitVec 32} {sf : RegWidth} {rd : Reg} {imm : BitVec 16}
    (v : BitVec 64) (rb : MachineRegs) (hdec : Arm64.decode word = some (.moveWide sf .MOVZ rd imm 0))
    (hv : imm.zeroExtend 64 = v) :
    evalPureWord? pc word rb = some (pc + 4#64, rb.writeReg sf rd v) := by
  subst hv; simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalMoveWidePure]
private theorem evalPure_movk_x0_1_16 (pc : BitVec 64) (rb : MachineRegs) (hx0 : rb.x0 = 0x0f00#64) :
    evalPureWord? pc 0xf2a00020#32 rb = some (pc + 4#64, { rb with x0 := 0x10f00#64 }) := by
  have h : Arm64.decode 0xf2a00020#32 = some (.moveWide .W64 .MOVK (.gpr 0#5) 1#16 16) := by decide
  simp [evalPureWord?, h, isPureRegInstr, evalPureInstr?, evalMoveWidePure,
    MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, hx0]
private theorem evalPure_mov64 {pc : BitVec 64} {word : BitVec 32} {rd rm : Reg} (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.logicalShift .W64 .ORR rd .xzr rm .LSL 0)) :
    evalPureWord? pc word rb = some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rm)) := by
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalLogicalShiftPure, shiftVal, shift64,
    evalLogicalPure, applyOptPState, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg]
private theorem evalPure_mov32 {pc : BitVec 64} {word : BitVec 32} {rd rm : Reg} (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.logicalShift .W32 .ORR rd .xzr rm .LSL 0)) :
    evalPureWord? pc word rb = some (pc + 4#64, rb.writeReg64 rd (((rb.readReg64 rm).truncate 32).zeroExtend 64)) := by
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalLogicalShiftPure, shiftVal, shift32,
    evalLogicalPure, applyOptPState, MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64,
    MachineRegs.readGpr, MachineRegs.writeReg, BitVec.truncate_eq_setWidth]
private theorem evalPure_add_x0_x20_8 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x91002280#32 rb = some (pc + 4#64, { rb with x0 := rb.x20 + 8#64 }) := by
  have h : Arm64.decode 0x91002280#32 = some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 20#5) 8#12 false) := by decide
  simp [evalPureWord?, h, isPureRegInstr, evalPureInstr?, evalAddSubImmPure, evalAddSubNoCarry, applyOptPState,
    MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
private theorem evalPure_ret (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd65f03c0#32 rb = some (rb.x30, rb) := by
  have h : Arm64.decode 0xd65f03c0#32 = some (.ret (.gpr 30#5)) := by decide
  simp [evalPureWord?, h, isPureRegInstr, evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr]
private theorem evalPure_bl {pc : BitVec 64} (target retPc : BitVec 64) {word : BitVec 32} {imm : BitVec 64} (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.bl imm)) (htgt : pc + imm = target) (hret : pc + 4#64 = retPc) :
    evalPureWord? pc word rb = some (target, { rb with x30 := retPc }) := by
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, MachineRegs.writeReg64, MachineRegs.writeGpr, htgt, hret]
private theorem evalPure_cbz_x0 {pc : BitVec 64} {word : BitVec 32} {imm : BitVec 64} (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.cbz .W64 false (.gpr 0#5) imm)) :
    evalPureWord? pc word rb = some (if rb.x0 == 0#64 then pc + imm else pc + 4#64, rb) := by
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr]
private theorem evalPure_tbnz_x0_63 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xb7f80ee0#32 rb = some (if rb.x0.getLsbD 63 then pc + 0x1dc#64 else pc + 4#64, rb) := by
  have h : Arm64.decode 0xb7f80ee0#32 = some (.tbz .W64 true (.gpr 0#5) 63 0x1dc#64) := by decide
  simp [evalPureWord?, h, isPureRegInstr, evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr]

/-! ### 5. Shared Symmetric `once_get_or_init`, Worker, Fail, & Main Thread Proofs -/

private abbrev onceExCell (γ : GName) : MtIPropFor OnceExExtra :=
  isOnceCell onceExNs γ onceExStateAddr onceExPre onceExPost
private abbrev onceExLatch (γ : GName) (γL : LatchHandle) : MtIPropFor OnceExExtra :=
  isFutexLatch onceExLatchNs γL onceExLatchAddr (onceDone γ 42#32)

private theorem onceEx_getOrInit_tail_wp {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {γ : GName} {rb : MachineRegs} {r : ExclRes} {F : MtIPropFor OnceExExtra}
    {savedX19 retAddr : BitVec 64}
    (hx19 : rb.x19 = savedX19) (hx20 : rb.x20 = onceExStateAddr) (hx21 : rb.x21 = retAddr)
    (hcont : ∀ (rb' : MachineRegs) (r' : ExclRes),
      rb'.x0 = 42#64 → rb'.x19 = savedX19 → rb'.x20 = onceExStateAddr →
      iprop(onceExEnv ∗ regsOwnAt tid rb' ∗ exclMonAt tid r' ∗ onceDone γ 42#32 ∗
        ptsTo32 onceExDataAddr .discard 42#32 ∗ F) ⊢
        wpStop Program.pureMem (termStop Φ_exit) tid ⊤ retAddr) :
    iprop(onceExEnv ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ onceDone γ 42#32 ∗
      ptsTo32 onceExDataAddr .discard 42#32 ∗ F) ⊢
      wpStop Program.pureMem (termStop Φ_exit) tid ⊤ (onceExGetOrInitAddr + 32#64) := by
  have hmem : (onceExGetOrInitAddr, onceExGetOrInitWords) ∈ onceExCodeWordSegs := by decide
  -- 0x10920 (idx 8): ldr w0, [x20, #4]
  let rb1 : MachineRegs := rb.writeReg .W32 (.gpr 0#5) ((42#32).zeroExtend 64)
  have hstep_ldr := wpOneStep_ldr32 (Extra := OnceExExtra) (prog := Program.pureMem)
    (stop := termStop Φ_exit) (W := wpModeStop .div Program.pureMem (termStop Φ_exit))
    (tid := tid) (E := ⊤) (pc := onceExGetOrInitAddr + 32#64) (ea := onceExDataAddr)
    (off := 4#64) (word := 0xb9400680#32) (v := 42#32) (rn := .gpr 20#5) (rt := .gpr 0#5)
    (dq := .discard) (rb := rb) (by decide)
    (by decide : Arm64.decode 0xb9400680#32 = some (.ldr .W32 .W32 false (.gpr 0#5) (.Offset (.gpr 20#5) 4#64)))
    (by decide) (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx20, onceExStateAddr, onceExDataAddr])
  rw [← wpModeStop_div]
  refine wpModeStop_step_run (m := .div)
    (A := iprop(codeWord (onceExGetOrInitAddr + 32#64) 0xb9400680#32 ∗ regsOwnAt tid rb ∗
      ptsTo32 onceExDataAddr .discard 42#32 ∗ erasedTrace))
    (B := iprop(regsOwnAt tid rb1 ∗ ptsTo32 onceExDataAddr .discard 42#32))
    (R := iprop(onceExEnv ∗ exclMonAt tid r ∗ onceDone γ 42#32 ∗ F)) hstep_ldr
    ((monoL (onceExEnv_word_trace (pc := onceExGetOrInitAddr + 32#64) hmem 8 rfl (by decide))).trans (entails_ac (by ac_rfl))) ?_
  rw [wpModeStop_div]
  refine (entails_ac (Q := iprop(onceExEnv ∗ regsOwnAt tid rb1 ∗
    (exclMonAt tid r ∗ onceDone γ 42#32 ∗ ptsTo32 onceExDataAddr .discard 42#32 ∗ F))) (by ac_rfl)).trans ?_
  -- 0x10924..0x10928 (idx 9..10): mov x30, x21; ret
  refine wpStop_congr_pc (by decide : onceExGetOrInitAddr + 32#64 + 4#64 = onceExGetOrInitAddr + 36#64) ?_
  let rb2 := rb1.writeReg64 (.gpr 30#5) (rb1.readReg64 (.gpr 21#5))
  refine onceEx_pure_step (onceExGetOrInitAddr + 40#64) hmem 9 rfl (by decide) (by decide)
    (evalPure_mov64 rb1 (by decide : Arm64.decode 0xaa1503fe#32 = some (.logicalShift .W64 .ORR (.gpr 30#5) .xzr (.gpr 21#5) .LSL 0))) (by decide) ?_
  have hx30_2 : rb2.x30 = retAddr := by simp [rb2, rb1, MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, hx21]
  refine onceEx_pure_step retAddr hmem 10 rfl (by decide) (by decide) (evalPure_ret _ rb2) hx30_2 ?_
  exact (entails_ac (by ac_rfl)).trans (hcont rb2 r
    (by simp [rb2, rb1, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr])
    (by simp [rb2, rb1, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, hx19])
    (by simp [rb2, rb1, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, hx20]))

/-- Proof of the shared symmetric `onceExGetOrInitWords` routine, polymorphic in `tid : Tid`:
both Main (`tid = 1`) and Worker (`tid = 2`) invoke this single verified subroutine. -/
private theorem onceEx_getOrInit_wp {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {tid : Tid} {γ : GName} {rb : MachineRegs} {r : ExclRes} {F : MtIPropFor OnceExExtra}
    (hx20 : rb.x20 = onceExStateAddr)
    (hcont : ∀ (rb' : MachineRegs) (r' : ExclRes),
      rb'.x0 = 42#64 → rb'.x19 = rb.x19 → rb'.x20 = onceExStateAddr →
      iprop(onceExEnv ∗ regsOwnAt tid rb' ∗ exclMonAt tid r' ∗ onceDone γ 42#32 ∗
        ptsTo32 onceExDataAddr .discard 42#32 ∗ F) ⊢
        wpStop Program.pureMem (termStop Φ_exit) tid ⊤ rb.x30) :
    iprop(onceExEnv ∗ onceExCell γ ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ F) ⊢
      wpStop Program.pureMem (termStop Φ_exit) tid ⊤ onceExGetOrInitAddr := by
  have hmem : (onceExGetOrInitAddr, onceExGetOrInitWords) ∈ onceExCodeWordSegs := by decide
  have hmemTry : (onceExTryBeginAddr, onceTryBeginWords) ∈ onceExCodeWordSegs := by decide
  have hmemComp : (onceExCompleteAddr, onceCompleteWords) ∈ onceExCodeWordSegs := by decide
  refine (entails_ac (Q := iprop(onceExEnv ∗ regsOwnAt tid rb ∗ (onceExCell γ ∗ exclMonAt tid r ∗ F))) (by ac_rfl)).trans ?_
  -- 0x10900..0x10908 (idx 0..2): mov x21, x30; mov x0, x20; bl onceExTryBeginAddr
  let rb1 := rb.writeReg64 (.gpr 21#5) (rb.readReg64 (.gpr 30#5))
  refine onceEx_pure_step (onceExGetOrInitAddr + 4#64) hmem 0 rfl (by decide) (by decide)
    (evalPure_mov64 rb (by decide : Arm64.decode 0xaa1e03f5#32 = some (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 30#5) .LSL 0))) (by decide) ?_
  let rb2 := rb1.writeReg64 (.gpr 0#5) (rb1.readReg64 (.gpr 20#5))
  refine onceEx_pure_step (onceExGetOrInitAddr + 8#64) hmem 1 rfl (by decide) (by decide)
    (evalPure_mov64 rb1 (by decide : Arm64.decode 0xaa1403e0#32 = some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0))) (by decide) ?_
  let rb3 : MachineRegs := { rb2 with x30 := onceExGetOrInitAddr + 12#64 }
  refine onceEx_pure_step onceExTryBeginAddr hmem 2 rfl (by decide) (by decide)
    (evalPure_bl onceExTryBeginAddr (onceExGetOrInitAddr + 12#64) rb2 (by decide : Arm64.decode 0x97fffebe#32 = some (.bl (-0x508#64))) (by decide) (by decide)) rfl ?_
  -- Call onceCell_tryBegin_frame
  have hx0_3 : rb3.x0 = onceExStateAddr := by simp [rb3, rb2, rb1, MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg64, MachineRegs.writeGpr, hx20]
  refine onceCell_tryBegin_frame (N := onceExNs) (γ := γ) (stateAddr := onceExStateAddr)
    (Pre := onceExPre) (P := onceExPost) (rb := rb3) (r := r) (F := iprop(onceExEnv ∗ onceExCell γ ∗ F))
    rfl (by decide) (Namespace.sub_top _) hx0_3
    ((monoL (onceExEnv_seg_trace hmemTry)).trans ((monoR (monoR (monoL dupPers))).trans (entails_ac (by dsimp only [onceExCell]; ac_rfl)))) ?_ ?_
  · -- Winner branch (x0 = 1): store 42, persist to .discard, call onceCompleteWords
    intro rb4 hp4 hx0_4
    refine wpStop_congr_pc (show rb3.x30 = onceExGetOrInitAddr + 12#64 from rfl) ?_
    refine (entails_ac (Q := iprop(onceExEnv ∗ regsOwnAt tid rb4 ∗
      (onceInitTok (α := BitVec 32) γ ∗ onceExPre ∗ exclMonAt tid none ∗ onceExCell γ ∗ F))) (by ac_rfl)).trans ?_
    -- 0x1090c..0x10910 (idx 3..4): cbz x0, +20 (not taken); movz w1, #42
    refine onceEx_pure_step (onceExGetOrInitAddr + 16#64) hmem 3 rfl (by decide) (by decide)
      (evalPure_cbz_x0 rb4 (by decide : Arm64.decode 0xb40000a0#32 = some (.cbz .W64 false (.gpr 0#5) 20#64)))
      (by simp [hx0_4, onceExGetOrInitAddr]) ?_
    let rb5 := rb4.writeReg .W32 (.gpr 1#5) 42#64
    refine onceEx_pure_step (onceExGetOrInitAddr + 20#64) hmem 4 rfl (by decide) (by decide)
      (evalPure_movz 42#64 rb4 (by decide : Arm64.decode 0x52800541#32 = some (.moveWide .W32 .MOVZ (.gpr 1#5) 42#16 0)) (by decide)) (by decide) ?_
    -- 0x10914 (idx 5): str w1, [x20, #4]
    have hx20_5 : rb5.x20 = onceExStateAddr := by
      simpa [rb5, rb3, rb2, rb1, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, hx20] using hp4.x20_eq
    have hstep_str := wpOneStep_str32 (Extra := OnceExExtra) (prog := Program.pureMem)
      (stop := termStop Φ_exit) (W := wpModeStop .div Program.pureMem (termStop Φ_exit))
      (tid := tid) (E := ⊤) (pc := onceExGetOrInitAddr + 20#64) (ea := onceExDataAddr)
      (off := 4#64) (word := 0xb9000681#32) (old := 0#32) (rn := .gpr 20#5) (rt := .gpr 1#5)
      (rb := rb5) (r := none) (by decide)
      (by decide : Arm64.decode 0xb9000681#32 = some (.str .W32 (.gpr 1#5) (.Offset (.gpr 20#5) 4#64)))
      (by decide) (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx20_5, onceExStateAddr, onceExDataAddr])
    have htrunc5 : (rb5.readReg64 (.gpr 1#5)).truncate 32 = 42#32 := by
      simp [rb5, MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
    rw [htrunc5] at hstep_str
    rw [← wpModeStop_div]
    refine wpModeStop_step_run (m := .div)
      (A := iprop(codeWord (onceExGetOrInitAddr + 20#64) 0xb9000681#32 ∗ regsOwnAt tid rb5 ∗
        ptsTo32 onceExDataAddr (.own 1) 0#32 ∗ exclMonAt tid none ∗ erasedTrace))
      (B := iprop(regsOwnAt tid rb5 ∗ ptsTo32 onceExDataAddr (.own 1) 42#32 ∗ exclMonAt tid none))
      (R := iprop(onceExEnv ∗ onceInitTok (α := BitVec 32) γ ∗ onceExCell γ ∗ F)) hstep_str
      ((monoL (onceExEnv_word_trace (pc := onceExGetOrInitAddr + 20#64) hmem 5 rfl (by decide))).trans
        (by unfold onceExPre; exact entails_ac (by ac_rfl))) ?_
    rw [wpModeStop_div]
    -- Ghost-persist ptsTo32 onceExDataAddr (.own 1) 42#32 ==> ptsTo32 onceExDataAddr .discard 42#32
    refine wpStop_bupd_step (ptsTo32_persist onceExDataAddr (.own 1) 42#32)
      (R := iprop(onceExEnv ∗ regsOwnAt tid rb5 ∗ exclMonAt tid none ∗
        onceInitTok (α := BitVec 32) γ ∗ onceExCell γ ∗ F)) (entails_ac (by ac_rfl)) ?_
    refine (entails_ac (Q := iprop(onceExEnv ∗ regsOwnAt tid rb5 ∗
      (ptsTo32 onceExDataAddr .discard 42#32 ∗ exclMonAt tid none ∗ onceInitTok (α := BitVec 32) γ ∗ onceExCell γ ∗ F))) (by ac_rfl)).trans ?_
    -- 0x10918..0x1091c (idx 6..7): mov x0, x20; bl onceExCompleteAddr
    refine wpStop_congr_pc (by decide : onceExGetOrInitAddr + 20#64 + 4#64 = onceExGetOrInitAddr + 24#64) ?_
    let rb6 := rb5.writeReg64 (.gpr 0#5) (rb5.readReg64 (.gpr 20#5))
    refine onceEx_pure_step (onceExGetOrInitAddr + 28#64) hmem 6 rfl (by decide) (by decide)
      (evalPure_mov64 rb5 (by decide : Arm64.decode 0xaa1403e0#32 = some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0))) (by decide) ?_
    let rb7 : MachineRegs := { rb6 with x30 := onceExGetOrInitAddr + 32#64 }
    refine onceEx_pure_step onceExCompleteAddr hmem 7 rfl (by decide) (by decide)
      (evalPure_bl onceExCompleteAddr (onceExGetOrInitAddr + 32#64) rb6 (by decide : Arm64.decode 0x97fffef9#32 = some (.bl (-0x41c#64))) (by decide) (by decide)) rfl ?_
    -- Call onceCell_complete_frame
    have hpackPost : ptsTo32 (Extra := OnceExExtra) onceExDataAddr .discard 42#32 ⊢ onceExPost 42#32 := by
      unfold onceExPost; exact (pure_intro_sep_l rfl).trans sep_comm.mp
    rw [← wpModeStop_div]
    refine onceCell_complete_frame (m := .div) (prog := Program.pureMem)
      (stop := termStop Φ_exit) (tid := tid) (N := onceExNs) (E := ⊤) (γ := γ) (v := 42#32)
      (stateAddr := onceExStateAddr) (pc := onceExCompleteAddr) (Pre := onceExPre) (P := onceExPost)
      (F := iprop(onceExEnv ∗ F)) (rb := rb7) (r := none) rfl (by decide) (Namespace.sub_top _)
      (by simp [rb7, rb6, MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg64, MachineRegs.writeGpr, hx20_5])
      ((monoL (onceExEnv_seg_trace hmemComp)).trans ((monoR (monoR (monoL hpackPost))).trans (entails_ac (by dsimp only [onceExCell]; ac_rfl)))) ?_
    intro rb8 hp8
    simp only [wpModeStop_div]
    refine wpStop_congr_pc (show rb7.x30 = onceExGetOrInitAddr + 32#64 from rfl) ?_
    refine (entails_ac (Q := iprop(onceExPost 42#32 ∗ (onceExEnv ∗ regsOwnAt tid rb8 ∗ exclMonAt tid none ∗ onceDone γ 42#32 ∗ F))) (by ac_rfl)).trans ?_
    refine (monoL (by unfold onceExPost; exact sep_elim_left)).trans ((entails_ac (by ac_rfl)).trans (onceEx_getOrInit_tail_wp ?_ ?_ ?_ hcont))
    · simpa [rb7, rb6, rb5, rb3, rb2, rb1, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr] using hp8.x19_eq.trans hp4.x19_eq
    · simpa [rb7, rb6, MachineRegs.writeReg64, MachineRegs.writeGpr] using hp8.x20_eq.trans hx20_5
    · simpa [rb7, rb6, rb5, rb3, rb2, rb1, MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr] using hp8.x21_eq.trans hp4.x21_eq
  · -- Done / Loser branch (x0 = 0): extract persistent (onceDone γ 42#32 ∗ ptsTo32 onceExDataAddr .discard 42#32)
    intro rb4 r4 hp4 hx0_4
    refine wpStop_congr_pc (show rb3.x30 = onceExGetOrInitAddr + 12#64 from rfl) ?_
    refine (entails_ac (Q := iprop((∃ v : BitVec 32, onceDone γ v ∗ onceExPost v) ∗
      (onceExEnv ∗ regsOwnAt tid rb4 ∗ exclMonAt tid r4 ∗ onceExCell γ ∗ F))) (by ac_rfl)).trans ?_
    refine exists_elim_sep_l fun v => ?_
    refine (entails_ac (Q := iprop(⌜v = 42#32⌝ ∗ (onceExEnv ∗ regsOwnAt tid rb4 ∗
      (exclMonAt tid r4 ∗ onceDone γ v ∗ ptsTo32 onceExDataAddr .discard v ∗ F ∗ onceExCell γ)))) (by unfold onceExPost; ac_rfl)).trans ?_
    refine pure_sep_elim_l fun hv => ?_; subst hv
    -- 0x1090c (idx 3): cbz x0, +20 (taken -> 0x10920 since x0 = 0)
    refine onceEx_pure_step (onceExGetOrInitAddr + 32#64) hmem 3 rfl (by decide) (by decide)
      (evalPure_cbz_x0 rb4 (by decide : Arm64.decode 0xb40000a0#32 = some (.cbz .W64 false (.gpr 0#5) 20#64)))
      (by simp [hx0_4, onceExGetOrInitAddr]) ?_
    refine (entails_ac (Q := iprop((onceExEnv ∗ regsOwnAt tid rb4 ∗ exclMonAt tid r4 ∗
      onceDone γ 42#32 ∗ ptsTo32 onceExDataAddr .discard 42#32 ∗ F) ∗ onceExCell γ)) (by ac_rfl)).trans
      (sep_elim_left.trans (onceEx_getOrInit_tail_wp ?_ ?_ ?_ hcont))
    · simpa [rb3, rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr] using hp4.x19_eq
    · simpa [rb3, rb2, rb1, MachineRegs.writeReg64, MachineRegs.writeGpr, hx20] using hp4.x20_eq
    · simpa [rb3, rb2, rb1, MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg64, MachineRegs.writeGpr] using hp4.x21_eq

private theorem onceEx_worker_wp {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {childTid : Tid} (hchild : 2 ≤ childTid)
    {γ : GName} {γL : LatchHandle} {rb : MachineRegs} (hx20 : rb.x20 = onceExStateAddr) :
    iprop(onceExEnv ∗ onceExCell γ ∗ onceExLatch γ γL ∗ latchSignaler γL ∗ regsOwnAt childTid rb ∗ exclMonAt childTid none) ⊢
      wpStop Program.pureMem (termStop Φ_exit) childTid ⊤ onceExWorkerAddr := by
  have hmemW : (onceExWorkerAddr, onceExWorkerWords) ∈ onceExCodeWordSegs := by decide
  have hmemSig : (onceExLatchSigAddr, futexLatchSignalWords) ∈ onceExCodeWordSegs := by decide
  refine (entails_ac (Q := iprop(onceExEnv ∗ regsOwnAt childTid rb ∗ (onceExCell γ ∗ onceExLatch γ γL ∗ latchSignaler γL ∗ exclMonAt childTid none))) (by ac_rfl)).trans ?_
  -- 0x10100 (idx 0): bl onceExGetOrInitAddr
  let rb1 : MachineRegs := { rb with x30 := onceExWorkerAddr + 4#64 }
  refine onceEx_pure_step onceExGetOrInitAddr hmemW 0 rfl (by decide) (by decide)
    (evalPure_bl onceExGetOrInitAddr (onceExWorkerAddr + 4#64) rb (by decide : Arm64.decode 0x94000200#32 = some (.bl 0x800#64)) (by decide) (by decide)) rfl ?_
  refine (entails_ac (Q := iprop(onceExEnv ∗ onceExCell γ ∗ regsOwnAt childTid rb1 ∗ exclMonAt childTid none ∗
    (onceExLatch γ γL ∗ latchSignaler γL))) (by ac_rfl)).trans ?_
  refine onceEx_getOrInit_wp (by simpa [rb1] using hx20) fun rb2 r2 _ _ hx20_2 => ?_
  -- 0x10104..0x10108 (idx 1..2): add x0, x20, #8; bl onceExLatchSigAddr
  refine wpStop_congr_pc (show rb1.x30 = onceExWorkerAddr + 4#64 from rfl) ?_
  refine (entails_ac (Q := iprop(onceExEnv ∗ regsOwnAt childTid rb2 ∗
    (exclMonAt childTid r2 ∗ onceDone γ 42#32 ∗ ptsTo32 onceExDataAddr .discard 42#32 ∗ onceExLatch γ γL ∗ latchSignaler γL))) (by ac_rfl)).trans ?_
  let rb3 : MachineRegs := { rb2 with x0 := rb2.x20 + 8#64 }
  refine onceEx_pure_step (onceExWorkerAddr + 8#64) hmemW 1 rfl (by decide) (by decide) (evalPure_add_x0_x20_8 _ rb2) (by decide) ?_
  let rb4 : MachineRegs := { rb3 with x30 := onceExWorkerAddr + 12#64 }
  refine onceEx_pure_step onceExLatchSigAddr hmemW 2 rfl (by decide) (by decide)
    (evalPure_bl onceExLatchSigAddr (onceExWorkerAddr + 12#64) rb3 (by decide : Arm64.decode 0x9400017e#32 = some (.bl 0x5f8#64)) (by decide) (by decide)) rfl ?_
  -- Call futexLatch_signal_frame_div (depositing onceDone γ 42#32)
  refine futexLatch_signal_frame_div (N := onceExLatchNs) (γ := γL) (l := onceExLatchAddr)
    (P := onceDone γ 42#32) (rb := rb4) (r := r2) (F := iprop(onceExEnv ∗ ptsTo32 onceExDataAddr .discard 42#32))
    rfl (by decide) (Namespace.sub_top _) (by simp [rb4, rb3, hx20_2, onceExStateAddr, onceExLatchAddr])
    ((monoL (onceExEnv_seg_trace hmemSig)).trans (entails_ac (by dsimp only [onceExLatch]; ac_rfl))) fun rb5 _ => ?_
  -- 0x1010c..0x10114 (idx 3..5): movz x0, #0; movz x8, #93; svc #0 (SYS_exit)
  refine wpStop_congr_pc (show rb4.x30 = onceExWorkerAddr + 12#64 from rfl) ?_
  refine (entails_ac (Q := iprop(onceExEnv ∗ regsOwnAt childTid rb5 ∗ (exclMonAt childTid none ∗ ptsTo32 onceExDataAddr .discard 42#32))) (by ac_rfl)).trans ?_
  let rb6 := rb5.writeReg .W64 (.gpr 0#5) 0#64
  refine onceEx_pure_step (onceExWorkerAddr + 16#64) hmemW 3 rfl (by decide) (by decide)
    (evalPure_movz 0#64 rb5 (by decide : Arm64.decode 0xd2800000#32 = some (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0)) (by decide)) (by decide) ?_
  let rb7 := rb6.writeReg .W64 (.gpr 8#5) 93#64
  refine onceEx_pure_step (onceExWorkerAddr + 20#64) hmemW 4 rfl (by decide) (by decide)
    (evalPure_movz 93#64 rb6 (by decide : Arm64.decode 0xd2800ba8#32 = some (.moveWide .W64 .MOVZ (.gpr 8#5) 93#16 0)) (by decide)) (by decide) ?_
  have hexit := wpStop_exit_thread (Extra := OnceExExtra) (prog := Program.pureMem)
    (stop := termStop Φ_exit) (tid := childTid) (E := ⊤) (pc := onceExWorkerAddr + 20#64) (rb := rb7)
    rfl (by decide) (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : mainTid < 2) hchild))
    (by simp [rb7, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]; rfl)
  refine (monoL (dupPers.trans (sep_mono (onceExEnv_word (pc := onceExWorkerAddr + 20#64) hmemW 5 rfl (by decide)) onceExEnv_erasedTrace))).trans ?_
  exact (entails_ac (Q := iprop((codeWord (onceExWorkerAddr + 20#64) svc0WordU ∗ regsOwnAt childTid rb7 ∗ erasedTrace) ∗
    (exclMonAt childTid none ∗ ptsTo32 onceExDataAddr .discard 42#32))) (by ac_rfl)).trans (sep_elim_left.trans hexit)

private theorem onceEx_fail_wp {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {rb : MachineRegs} {entries : FsPath → Option FsEntry}
    (hpost : ∀ ms' tr', ms'.shared.fs.entries = entries →
      Φ_exit ms' (.exited { exitCode := 11#64, stdout := [], stderr := [], fs := ms'.shared.fs }) tr') :
    iprop(onceExEnv (Extra := OnceExExtra) ∗ regsOwnAt mainTid rb ∗ singleThread (.own 1) ∗ onceExExitRes entries) ⊢
      wpStop Program.pureMem (termStop Φ_exit) mainTid ⊤ onceExFailAddr := by
  have hmemF : (onceExFailAddr, onceExFailWords) ∈ onceExCodeWordSegs := by decide
  let rb1 := rb.writeReg .W64 (.gpr 0#5) 11#64
  refine onceEx_pure_step (onceExFailAddr + 4#64) hmemF 0 rfl (by decide) (by decide)
    (evalPure_movz 11#64 rb (by decide : Arm64.decode 0xd2800160#32 = some (.moveWide .W64 .MOVZ (.gpr 0#5) 11#16 0)) (by decide)) (by decide) ?_
  let rb2 := rb1.writeReg .W64 (.gpr 8#5) 94#64
  refine onceEx_pure_step (onceExFailAddr + 8#64) hmemF 1 rfl (by decide) (by decide)
    (evalPure_movz 94#64 rb1 (by decide : Arm64.decode 0xd2800bc8#32 = some (.moveWide .W64 .MOVZ (.gpr 8#5) 94#16 0)) (by decide)) (by decide) ?_
  have hx0_2 : rb2.x0 &&& 0xff#64 = 11#64 := by simp [rb2, rb1, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
  have hexit := wpStop_exit_group_single (Extra := OnceExExtra) (prog := Program.pureMem)
    (Φ_exit := Φ_exit) (tid := mainTid) (E := ⊤) (pc := onceExFailAddr + 8#64) (rb := rb2)
    (outBytes := []) (errBytes := []) (dq := .own 1) (sdq := .own 1) (entries := entries) rfl (by decide)
    (by simp [rb2, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]; rfl)
    (fun ms' tr' hfs => by simpa [hx0_2] using hpost ms' tr' hfs)
  refine (monoL (dupPers.trans (sep_mono (onceExEnv_word (pc := onceExFailAddr + 8#64) hmemF 2 rfl (by decide)) onceExEnv_erasedTrace))).trans ?_
  exact (entails_ac (by unfold onceExExitRes; ac_rfl)).trans hexit

private theorem onceEx_main_wp {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {rb0 : MachineRegs} {entries : FsPath → Option FsEntry}
    (hpost_multi : ∀ ms' tr', ms'.shared.fs.entries = entries →
      Φ_exit ms' (.exited { exitCode := 42#64, stdout := [], stderr := [], fs := ms'.shared.fs }) tr')
    (hpost_single : ∀ ms' tr', ms'.shared.fs.entries = entries →
      Φ_exit ms' (.exited { exitCode := 11#64, stdout := [], stderr := [], fs := ms'.shared.fs }) tr') :
    iprop(onceExEnv (Extra := OnceExExtra) ∗ regsOwnAt mainTid rb0 ∗ mtCpuLse ∗ singleThread (.own 1) ∗ exclMonAt mainTid none ∗
      onceExCloneRes ∗ onceExExitRes entries ∗
      ptsTo32 onceExStateAddr (.own 1) 0#32 ∗ ptsTo32 onceExDataAddr (.own 1) 0#32 ∗
      ptsTo32 onceExLatchAddr (.own 1) 0#32) ⊢
      wpStop Program.pureMem (termStop Φ_exit) mainTid ⊤ onceExMainAddr := by
  have hmemM : (onceExMainAddr, onceExMainWords) ∈ onceExCodeWordSegs := by decide
  have hmemNew : (onceExNewAddr, onceNewWords) ∈ onceExCodeWordSegs := by decide
  have hmemWait : (onceExLatchWaitAddr, futexLatchWaitWords) ∈ onceExCodeWordSegs := by decide
  have hmemFast : (onceExGetFastAddr, onceGetFastWords) ∈ onceExCodeWordSegs := by decide
  -- 0x10000..0x10008 (idx 0..2): movz x20, #0x2000; mov x0, x20; bl onceExNewAddr
  let rb1 := rb0.writeReg .W64 (.gpr 20#5) onceExStateAddr
  refine onceEx_pure_step (onceExMainAddr + 4#64) hmemM 0 rfl (by decide) (by decide)
    (evalPure_movz onceExStateAddr rb0 (by decide : Arm64.decode 0xd2840014#32 = some (.moveWide .W64 .MOVZ (.gpr 20#5) 0x2000#16 0)) (by decide)) (by decide) ?_
  let rb2 := rb1.writeReg64 (.gpr 0#5) (rb1.readReg64 (.gpr 20#5))
  refine onceEx_pure_step (onceExMainAddr + 8#64) hmemM 1 rfl (by decide) (by decide)
    (evalPure_mov64 rb1 (by decide : Arm64.decode 0xaa1403e0#32 = some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0))) (by decide) ?_
  let rb3 : MachineRegs := { rb2 with x30 := onceExMainAddr + 12#64 }
  refine onceEx_pure_step onceExNewAddr hmemM 2 rfl (by decide) (by decide)
    (evalPure_bl onceExNewAddr (onceExMainAddr + 12#64) rb2 (by decide : Arm64.decode 0x940000be#32 = some (.bl 0x2f8#64)) (by decide) (by decide)) rfl ?_
  -- Call onceCell_new (m := .div) on onceExStateAddr with Pre := ptsTo32 onceExDataAddr (.own 1) 0#32
  have hnew := onceCell_new (Extra := OnceExExtra) (m := .div) (prog := Program.pureMem)
    (stop := termStop Φ_exit) (tid := mainTid) (N := onceExNs) (E := ⊤)
    (stateAddr := onceExStateAddr) (newPc := onceExNewAddr) (old := 0#32)
    (Pre := onceExPre) (P := onceExPost) (rb := rb3) (r := none) (by decide) (by decide) (by decide)
    (by simp [rb3, rb2, rb1, MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr])
  simp only [wpModeStop_div] at hnew
  refine ((entails_ac (Q := iprop(onceExEnv ∗ mtCpuLse ∗ regsOwnAt mainTid rb3 ∗
      singleThread (.own 1) ∗ exclMonAt mainTid none ∗ onceExCloneRes ∗ onceExExitRes entries ∗
      ptsTo32 onceExStateAddr (.own 1) 0#32 ∗ ptsTo32 onceExDataAddr (.own 1) 0#32 ∗
      ptsTo32 onceExLatchAddr (.own 1) 0#32)) (by ac_rfl)).trans
    ((monoL (onceExEnv_seg_trace hmemNew)).trans
    (entails_ac (Q := iprop(mtCpuLse ∗ codeWords onceExNewAddr onceNewWords ∗ erasedTrace ∗ regsOwnAt mainTid rb3 ∗
      exclMonAt mainTid none ∗ ptsTo32 onceExStateAddr (.own 1) 0#32 ∗ onceExPre ∗
      (onceExEnv ∗ singleThread (.own 1) ∗ onceExCloneRes ∗ onceExExitRes entries ∗
        ptsTo32 onceExLatchAddr (.own 1) 0#32))) (by unfold onceExPre; ac_rfl)))).trans ?_
  refine (monoR (monoR (monoR (monoR (monoR (monoR (monoR ?_))))))).trans hnew
  refine forall_intro fun γ => wand_intro (wand_intro (wand_intro ?_))
  refine wpStop_congr_pc (show rb3.x30 = onceExMainAddr + 12#64 from rfl) ?_
  -- Ghost-allocate FutexLatch at onceExLatchAddr carrying (onceDone γ 42#32)
  refine wpStop_fupd_step
    (futexLatch_alloc (Extra := OnceExExtra) onceExLatchNs ⊤ (l := onceExLatchAddr) (onceDone γ 42#32) (by decide) (by decide))
    (R := iprop(onceExEnv ∗ regsOwnAt mainTid rb3 ∗ onceExCell γ ∗ singleThread (.own 1) ∗
      exclMonAt mainTid none ∗ onceExCloneRes ∗ onceExExitRes entries)) (entails_ac (by dsimp only [onceExCell]; ac_rfl)) ?_
  refine exists_elim_sep_l fun γL => ?_
  refine (entails_ac (Q := iprop(onceExEnv ∗ regsOwnAt mainTid rb3 ∗
    (onceExCell γ ∗ onceExLatch γ γL ∗ latchSignaler γL ∗ latchWaiter γL ∗
      singleThread (.own 1) ∗ exclMonAt mainTid none ∗ onceExCloneRes ∗ onceExExitRes entries))) (by dsimp only [onceExLatch]; ac_rfl)).trans ?_
  -- 0x1000c..0x1001c (idx 3..7): SYS_clone setup + svc #0
  let rb4 := rb3.writeReg .W64 (.gpr 0#5) 0x0f00#64
  refine onceEx_pure_step (onceExMainAddr + 16#64) hmemM 3 rfl (by decide) (by decide)
    (evalPure_movz 0x0f00#64 rb3 (by decide : Arm64.decode 0xd281e000#32 = some (.moveWide .W64 .MOVZ (.gpr 0#5) 0x0f00#16 0)) (by decide)) (by decide) ?_
  let rb5 : MachineRegs := { rb4 with x0 := 0x10f00#64 }
  refine onceEx_pure_step (onceExMainAddr + 20#64) hmemM 4 rfl (by decide) (by decide)
    (evalPure_movk_x0_1_16 _ rb4 (by simp [rb4, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr])) (by decide) ?_
  let rb6 := rb5.writeReg .W64 (.gpr 1#5) 0#64
  refine onceEx_pure_step (onceExMainAddr + 24#64) hmemM 5 rfl (by decide) (by decide)
    (evalPure_movz 0#64 rb5 (by decide : Arm64.decode 0xd2800001#32 = some (.moveWide .W64 .MOVZ (.gpr 1#5) 0#16 0)) (by decide)) (by decide) ?_
  let rb7 := rb6.writeReg .W64 (.gpr 8#5) 220#64
  refine onceEx_pure_step (onceExMainAddr + 28#64) hmemM 6 rfl (by decide) (by decide)
    (evalPure_movz 220#64 rb6 (by decide : Arm64.decode 0xd2801b88#32 = some (.moveWide .W64 .MOVZ (.gpr 8#5) 220#16 0)) (by decide)) (by decide) ?_
  have hx0_7 : rb7.x0 = 0x10f00#64 := by simp [rb7, rb6, rb5, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
  have hclone := wpStop_clone_first (Extra := OnceExExtra) (prog := Program.pureMem)
    (stop := termStop Φ_exit) (tid := mainTid) (E := ⊤) (pc := onceExMainAddr + 28#64) (rb := rb7)
    (dq := .discard) (tp := 0#64) (sas := {}) (sm := 0#64) rfl (by decide)
    (by simp [rb7, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]; rfl)
    (by rw [hx0_7]; decide) (by rw [hx0_7]; decide) (by rw [hx0_7]; decide) (by rw [hx0_7]; decide)
  -- Split persistent resources between child and parent
  have hprep :
      iprop(onceExEnv ∗ regsOwnAt mainTid rb7 ∗
        (onceExCell γ ∗ onceExLatch γ γL ∗ latchSignaler γL ∗ latchWaiter γL ∗
          singleThread (.own 1) ∗ exclMonAt mainTid none ∗ onceExCloneRes ∗ onceExExitRes entries)) ⊢
      iprop(codeWord (onceExMainAddr + 28#64) svc0WordU ∗ regsOwnAt mainTid rb7 ∗
        tpidrOwnAt mainTid .discard 0#64 ∗ ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
        ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗ singleThread (.own 1) ∗ erasedTrace ∗
        (onceExEnv ∗ onceExCell γ ∗ onceExLatch γ γL ∗ latchSignaler γL) ∗
        (onceExEnv ∗ onceExCell γ ∗ onceExLatch γ γL ∗ latchWaiter γL ∗ exclMonAt mainTid none ∗ onceExExitRes entries)) :=
    (monoL (dupPers.trans (monoL (onceExEnv_word_trace (pc := onceExMainAddr + 28#64) hmemM 7 rfl (by decide))))).trans
      ((monoR (monoR (sep_mono dupPers (monoL dupPers)))).trans (entails_ac (by unfold onceExCloneRes; ac_rfl)))
  refine hprep.trans ((monoR (monoR (monoR (monoR (monoR (monoR (monoR (sep_mono ?_ ?_)))))))).trans hclone)
  · -- Child thread continuation at 0x10020 (idx 8): cbz x0, onceExWorkerAddr (taken since x0 = 0)
    refine forall_intro fun childTid => wand_intro (sep_comm.mp.trans (pure_sep_elim_l fun hchild => wand_intro ?_))
    let rbC : MachineRegs := { rb7 with x0 := 0#64, sp := if rb7.x1 == 0#64 then rb7.sp else rb7.x1 }
    refine wpStop_congr_pc (by decide : onceExMainAddr + 28#64 + 4#64 = onceExMainAddr + 32#64) ?_
    refine (entails_ac (Q := iprop((onceExEnv ∗ regsOwnAt childTid rbC ∗ (onceExCell γ ∗ onceExLatch γ γL ∗ latchSignaler γL ∗ exclMonAt childTid none)) ∗
      (multiThreaded ∗ tpidrOwnAt childTid .discard (if (rb7.x0 &&& CLONE_SETTLS) != 0#64 then rb7.x3 else 0#64) ∗
        ownMtFrag (atTid childTid (fragSigAltStack {})) ∗ ownMtFrag (atTid childTid (fragSigMask 0#64)) ∗
        ownMtFrag (atTid childTid (fragSigPending 0#64))))) (by ac_rfl)).trans (sep_elim_left.trans ?_)
    refine onceEx_pure_step onceExWorkerAddr hmemM 8 rfl (by decide) (by decide)
      (evalPure_cbz_x0 rbC (by decide : Arm64.decode 0xb4000700#32 = some (.cbz .W64 false (.gpr 0#5) 0xe0#64)))
      (by simp [rbC, onceExMainAddr, onceExWorkerAddr]) ?_
    exact (entails_ac (by ac_rfl)).trans (onceEx_worker_wp hchild (rb := rbC)
      (by simp [rbC, rb7, rb6, rb5, rb4, rb3, rb2, rb1, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, onceExStateAddr]))
  · -- Parent thread continuation at 0x10020 (idx 8): split clone success vs failure
    refine wand_intro ?_
    refine wpStop_congr_pc (by decide : onceExMainAddr + 28#64 + 4#64 = onceExMainAddr + 32#64) ?_
    refine (entails_ac (Q := iprop((((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
          multiThreaded ∗ regsOwnAt mainTid { rb7 with x0 := BitVec.ofNat 64 retTid }) ∨
        (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
          singleThread (.own 1) ∗ regsOwnAt mainTid { rb7 with x0 := err })) ∗
      (onceExEnv ∗ onceExCell γ ∗ onceExLatch γ γL ∗ latchWaiter γL ∗ exclMonAt mainTid none ∗ onceExExitRes entries)) ∗
      (tpidrOwnAt mainTid .discard 0#64 ∗ ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
        ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗ erasedTrace))) (by ac_rfl)).trans ?_
    refine sep_elim_left.trans (sep_or_l_elim ?_ ?_)
    · -- Parent success branch (2 ≤ retTid < PID_MAX_LIMIT, multiThreaded)
      refine exists_elim_sep_l fun retTid => ?_
      let rbP : MachineRegs := { rb7 with x0 := BitVec.ofNat 64 retTid }
      refine (entails_ac (Q := iprop(⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
        (onceExEnv ∗ regsOwnAt mainTid rbP ∗
          (multiThreaded ∗ onceExCell γ ∗ onceExLatch γ γL ∗ latchWaiter γL ∗ exclMonAt mainTid none ∗ onceExExitRes entries)))) (by ac_rfl)).trans ?_
      refine pure_sep_elim_l fun ⟨hlo, hhi⟩ => ?_
      have hne0 : (BitVec.ofNat 64 retTid == 0#64) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h; have hv := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hhi (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 64))] at hv
        change retTid = 0 at hv; exact absurd (hv ▸ (show (2 : Nat) ≤ retTid from hlo)) (by decide)
      have hmsb : (BitVec.ofNat 64 retTid)[63] = false := by
        rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans hhi (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 64))]
        exact Nat.testBit_lt_two_pow (Nat.lt_trans hhi (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 63))
      -- 0x10020..0x10028 (idx 8..10): cbz x0 (not taken); tbnz x0,#63 (not taken); bl onceExGetOrInitAddr
      refine onceEx_pure_step (onceExMainAddr + 36#64) hmemM 8 rfl (by decide) (by decide)
        (evalPure_cbz_x0 rbP (by decide : Arm64.decode 0xb4000700#32 = some (.cbz .W64 false (.gpr 0#5) 0xe0#64)))
        (by simp [rbP, hne0, onceExMainAddr]) ?_
      refine onceEx_pure_step (onceExMainAddr + 40#64) hmemM 9 rfl (by decide) (by decide)
        (evalPure_tbnz_x0_63 _ rbP) (by simp [rbP, hmsb, onceExMainAddr]) ?_
      let rbP1 : MachineRegs := { rbP with x30 := onceExMainAddr + 44#64 }
      refine onceEx_pure_step onceExGetOrInitAddr hmemM 10 rfl (by decide) (by decide)
        (evalPure_bl onceExGetOrInitAddr (onceExMainAddr + 44#64) rbP (by decide : Arm64.decode 0x94000236#32 = some (.bl 0x8d8#64)) (by decide) (by decide)) rfl ?_
      -- Call shared onceEx_getOrInit_wp (symmetric race with Worker!)
      refine (entails_ac (Q := iprop(onceExCell γ ∗ (onceExEnv ∗ regsOwnAt mainTid rbP1 ∗ exclMonAt mainTid none ∗
        multiThreaded ∗ onceExLatch γ γL ∗ latchWaiter γL ∗ onceExExitRes entries))) (by ac_rfl)).trans
        ((monoL dupPers).trans ((entails_ac (Q := iprop(onceExEnv ∗ onceExCell γ ∗ regsOwnAt mainTid rbP1 ∗ exclMonAt mainTid none ∗
          (multiThreaded ∗ onceExCell γ ∗ onceExLatch γ γL ∗ latchWaiter γL ∗ onceExExitRes entries))) (by ac_rfl)).trans ?_))
      refine onceEx_getOrInit_wp (rb := rbP1)
        (by simp [rbP1, rbP, rb7, rb6, rb5, rb4, rb3, rb2, rb1, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr])
        fun rbP2 rP2 hx0_2 _ hx20_2 => ?_
      -- 0x1002c..0x10034 (idx 11..13): mov w19, w0; add x0, x20, #8; bl onceExLatchWaitAddr
      refine wpStop_congr_pc (show rbP1.x30 = onceExMainAddr + 44#64 from rfl) ?_
      refine (entails_ac (Q := iprop(onceExEnv ∗ regsOwnAt mainTid rbP2 ∗
        (exclMonAt mainTid rP2 ∗ onceDone γ 42#32 ∗ ptsTo32 onceExDataAddr .discard 42#32 ∗
          multiThreaded ∗ onceExCell γ ∗ onceExLatch γ γL ∗ latchWaiter γL ∗ onceExExitRes entries))) (by ac_rfl)).trans ?_
      let rbP3 := rbP2.writeReg64 (.gpr 19#5) (((rbP2.readReg64 (.gpr 0#5)).truncate 32).zeroExtend 64)
      have hx19_3 : rbP3.x19 = 42#64 := by simp [rbP3, MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg64, MachineRegs.writeGpr, hx0_2]
      refine onceEx_pure_step (onceExMainAddr + 48#64) hmemM 11 rfl (by decide) (by decide)
        (evalPure_mov32 rbP2 (by decide : Arm64.decode 0x2a0003f3#32 = some (.logicalShift .W32 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0))) (by decide) ?_
      let rbP4 : MachineRegs := { rbP3 with x0 := rbP3.x20 + 8#64 }
      refine onceEx_pure_step (onceExMainAddr + 52#64) hmemM 12 rfl (by decide) (by decide) (evalPure_add_x0_x20_8 _ rbP3) (by decide) ?_
      let rbP5 : MachineRegs := { rbP4 with x30 := onceExMainAddr + 56#64 }
      refine onceEx_pure_step onceExLatchWaitAddr hmemM 13 rfl (by decide) (by decide)
        (evalPure_bl onceExLatchWaitAddr (onceExMainAddr + 56#64) rbP4 (by decide : Arm64.decode 0x940001f3#32 = some (.bl 0x7cc#64)) (by decide) (by decide)) rfl ?_
      -- Call futexLatch_wait_frame (joining Worker!)
      refine futexLatch_wait_frame (N := onceExLatchNs) (γ := γL) (l := onceExLatchAddr)
        (P := onceDone γ 42#32) (rb := rbP5)
        (F := iprop(onceExEnv ∗ exclMonAt mainTid rP2 ∗ onceDone γ 42#32 ∗
          ptsTo32 onceExDataAddr .discard 42#32 ∗ multiThreaded ∗ onceExCell γ ∗ onceExExitRes entries))
        rfl (by decide) (Namespace.sub_top _)
        (by simp [rbP5, rbP4, rbP3, MachineRegs.writeReg64, MachineRegs.writeGpr, hx20_2, onceExStateAddr, onceExLatchAddr])
        ((monoL (onceExEnv_seg_trace hmemWait)).trans (entails_ac (by dsimp only [onceExLatch]; ac_rfl))) fun rbP6 hp6 => ?_
      -- 0x10038..0x1003c (idx 14..15): mov x0, x20; bl onceExGetFastAddr
      refine wpStop_congr_pc (show rbP5.x30 = onceExMainAddr + 56#64 from rfl) ?_
      have hx19_6 : rbP6.x19 = 42#64 := by simpa [rbP5, rbP4, hx19_3] using hp6.x19_eq
      have hx20_6 : rbP6.x20 = onceExStateAddr := by simpa [rbP5, rbP4, rbP3, MachineRegs.writeReg64, MachineRegs.writeGpr, hx20_2] using hp6.x20_eq
      refine (entails_ac (Q := iprop(onceExEnv ∗ regsOwnAt mainTid rbP6 ∗
        (onceDone γ 42#32 ∗ onceExCell γ ∗ multiThreaded ∗ onceExExitRes entries ∗
          (onceDone γ 42#32 ∗ exclMonAt mainTid rP2 ∗ ptsTo32 onceExDataAddr .discard 42#32)))) (by ac_rfl)).trans ?_
      let rbP7 := rbP6.writeReg64 (.gpr 0#5) (rbP6.readReg64 (.gpr 20#5))
      refine onceEx_pure_step (onceExMainAddr + 60#64) hmemM 14 rfl (by decide) (by decide)
        (evalPure_mov64 rbP6 (by decide : Arm64.decode 0xaa1403e0#32 = some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0))) (by decide) ?_
      let rbP8 : MachineRegs := { rbP7 with x30 := onceExMainAddr + 64#64 }
      refine onceEx_pure_step onceExGetFastAddr hmemM 15 rfl (by decide) (by decide)
        (evalPure_bl onceExGetFastAddr (onceExMainAddr + 64#64) rbP7 (by decide : Arm64.decode 0x94000171#32 = some (.bl 0x5c4#64)) (by decide) (by decide)) rfl ?_
      -- Call onceCell_isInitialized_done (m := .div): proves fast path returns x0 = 1#64!
      have hfast := onceCell_isInitialized_done (Extra := OnceExExtra) (m := .div)
        (prog := Program.pureMem) (stop := termStop Φ_exit) (tid := mainTid)
        (N := onceExNs) (E := ⊤) (γ := γ) (v := 42#32)
        (stateAddr := onceExStateAddr) (pc := onceExGetFastAddr)
        (Pre := onceExPre) (P := onceExPost) (rb := rbP8) (by decide) (Namespace.sub_top _)
        (by simp [rbP8, rbP7, MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg64, MachineRegs.writeGpr, hx20_6])
      simp only [wpModeStop_div] at hfast
      refine ((monoL (onceExEnv_seg_trace hmemFast)).trans
        (entails_ac (Q := iprop(codeWords onceExGetFastAddr onceGetFastWords ∗ onceExCell γ ∗
          erasedTrace ∗ regsOwnAt mainTid rbP8 ∗ onceDone γ 42#32 ∗
          (onceExEnv ∗ multiThreaded ∗ onceExExitRes entries ∗
            (onceDone γ 42#32 ∗ exclMonAt mainTid rP2 ∗ ptsTo32 onceExDataAddr .discard 42#32)))) (by ac_rfl))).trans ?_
      refine (monoR (monoR (monoR (monoR (monoR ?_))))).trans hfast
      refine forall_intro fun rbP9 => wand_intro (sep_comm.mp.trans (pure_sep_elim_l fun ⟨hp9, hx0_9⟩ => wand_intro ?_))
      -- 0x10040..0x1004c (idx 16..19): cbz x0 (not taken); mov w0, w19; movz x8, #94; svc #0 (exit_group 42)
      refine wpStop_congr_pc (show rbP8.x30 = onceExMainAddr + 64#64 from rfl) ?_
      have hx19_9 : rbP9.x19 = 42#64 := by simpa [rbP8, rbP7, MachineRegs.writeReg64, MachineRegs.writeGpr, hx19_6] using hp9.x19_eq
      refine (entails_ac (Q := iprop(onceExEnv ∗ regsOwnAt mainTid rbP9 ∗
        (multiThreaded ∗ onceExExitRes entries ∗
          (onceDone γ 42#32 ∗ exclMonAt mainTid rP2 ∗ ptsTo32 onceExDataAddr .discard 42#32)))) (by ac_rfl)).trans ?_
      refine onceEx_pure_step (onceExMainAddr + 68#64) hmemM 16 rfl (by decide) (by decide)
        (evalPure_cbz_x0 rbP9 (by decide : Arm64.decode 0xb4000e00#32 = some (.cbz .W64 false (.gpr 0#5) 0x1c0#64)))
        (by simp [hx0_9, onceExMainAddr]) ?_
      let rbP10 := rbP9.writeReg64 (.gpr 0#5) (((rbP9.readReg64 (.gpr 19#5)).truncate 32).zeroExtend 64)
      refine onceEx_pure_step (onceExMainAddr + 72#64) hmemM 17 rfl (by decide) (by decide)
        (evalPure_mov32 rbP9 (by decide : Arm64.decode 0x2a1303e0#32 = some (.logicalShift .W32 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0))) (by decide) ?_
      let rbP11 := rbP10.writeReg .W64 (.gpr 8#5) 94#64
      refine onceEx_pure_step (onceExMainAddr + 76#64) hmemM 18 rfl (by decide) (by decide)
        (evalPure_movz 94#64 rbP10 (by decide : Arm64.decode 0xd2800bc8#32 = some (.moveWide .W64 .MOVZ (.gpr 8#5) 94#16 0)) (by decide)) (by decide) ?_
      have hx0_11 : rbP11.x0 &&& 0xff#64 = 42#64 := by
        simp [rbP11, rbP10, MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, hx19_9]
      have hexit := wpStop_exit_group_multi (Extra := OnceExExtra) (prog := Program.pureMem)
        (Φ_exit := Φ_exit) (tid := mainTid) (E := ⊤) (pc := onceExMainAddr + 76#64) (rb := rbP11)
        (outBytes := []) (errBytes := []) (dq := .own 1) (entries := entries) rfl (by decide)
        (by simp [rbP11, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]; rfl)
        (fun ms' tr' hfs => by simpa [hx0_11] using hpost_multi ms' tr' hfs)
      refine (monoL (dupPers.trans (sep_mono (onceExEnv_word (pc := onceExMainAddr + 76#64) hmemM 19 rfl (by decide)) onceExEnv_erasedTrace))).trans ?_
      exact (entails_ac (Q := iprop((codeWord (onceExMainAddr + 76#64) svc0WordU ∗ regsOwnAt mainTid rbP11 ∗
          ownMtFrag (atTid mainTid (fragStdout [])) ∗ ownMtFrag (atTid mainTid (fragStderr [])) ∗
          ownMtFrag (atTid mainTid (fragFsEntries (.own 1) entries)) ∗ multiThreaded ∗ erasedTrace) ∗
          (onceDone γ 42#32 ∗ exclMonAt mainTid rP2 ∗ ptsTo32 onceExDataAddr .discard 42#32))) (by unfold onceExExitRes; ac_rfl)).trans
        (sep_elim_left.trans hexit)
    · -- Parent failure branch (err = -EAGAIN ∨ err = -ENOMEM, singleThread)
      refine exists_elim_sep_l fun err => ?_
      refine (entails_ac (Q := iprop(⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗
        (onceExEnv ∗ regsOwnAt mainTid { rb7 with x0 := err } ∗ singleThread (.own 1) ∗ onceExExitRes entries ∗
          (onceExCell γ ∗ onceExLatch γ γL ∗ latchWaiter γL ∗ exclMonAt mainTid none)))) (by ac_rfl)).trans ?_
      refine pure_sep_elim_l fun herr => ?_
      let rbE : MachineRegs := { rb7 with x0 := err }
      have hne0 : (err == 0#64) = false := by rcases herr with rfl | rfl <;> decide
      have hmsb : err.getLsbD 63 = true := by rcases herr with rfl | rfl <;> decide
      -- 0x10020..0x10024 (idx 8..9): cbz x0 (not taken); tbnz x0, #63, onceExFailAddr (taken -> 0x10200)
      refine onceEx_pure_step (onceExMainAddr + 36#64) hmemM 8 rfl (by decide) (by decide)
        (evalPure_cbz_x0 rbE (by decide : Arm64.decode 0xb4000700#32 = some (.cbz .W64 false (.gpr 0#5) 0xe0#64)))
        (by simp [rbE, hne0, onceExMainAddr]) ?_
      refine onceEx_pure_step onceExFailAddr hmemM 9 rfl (by decide) (by decide)
        (evalPure_tbnz_x0_63 _ rbE) (by simp [rbE, hmsb, onceExMainAddr, onceExFailAddr]) ?_
      exact (entails_ac (Q := iprop((onceExEnv ∗ regsOwnAt mainTid rbE ∗ singleThread (.own 1) ∗ onceExExitRes entries) ∗
        (onceExCell γ ∗ onceExLatch γ γL ∗ latchWaiter γL ∗ exclMonAt mainTid none))) (by ac_rfl)).trans
        (sep_elim_left.trans (onceEx_fail_wp hpost_single))

/-! ### 6. Initial State Invariants & Machine Fragment Unpacking -/

private def onceExZeroDataBytes : List (BitVec 8) := leBytes32 0#32 ++ leBytes32 0#32 ++ leBytes32 0#32
private def onceExCodeSegsFrag : List (BitVec 64 × List (BitVec 8)) → MachineFrag
  | [] => {} | (base, bs) :: rest => Iris.Op.op (fragCodeAt base bs) (onceExCodeSegsFrag rest)
private def onceExInitFrag : MachineFrag :=
  Iris.Op.op (fragCpuProfile onceExInitState.cpu)
    (Iris.Op.op (fragRegs (MachineRegs.ofState onceExInitState))
      (Iris.Op.op (fragTpidr .discard 0#64) (Iris.Op.op (fragSigAltStack {})
        (Iris.Op.op (fragSigMask 0#64) (Iris.Op.op (fragStdout []) (Iris.Op.op (fragStderr [])
          (Iris.Op.op (fragFsEntries (.own 1) onceExInitState.os.fs.entries)
            (Iris.Op.op (fragPtsTo onceExStateAddr (.own 1) onceExZeroDataBytes) (onceExCodeSegsFrag onceExCodeSegs)))))))))
private theorem onceExCodeSegs_slot {base : BitVec 64} {bs : List (BitVec 8)} (hmem : (base, bs) ∈ onceExCodeSegs) :
    base.toNat % 0x100 = 0 ∧ bs.length < 0x100 ∧ 0x10000 ≤ base.toNat ∧ base.toNat < 0x10a00 := by
  simp only [onceExCodeSegs, onceExCodeWordSegs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (simp only [wordsToBytes_length]; decide)
private theorem onceExLookupCodeSeg_mem {segs : List (BitVec 64 × List (BitVec 8))} {a : BitVec 64} {b : BitVec 8}
    (h : onceExLookupCodeSeg segs a = some b) : ∃ base bs, (base, bs) ∈ segs ∧ (a - base).toNat < bs.length := by
  induction segs with | nil => cases h | cons hd rest ih =>
    rcases hd with ⟨base, bs⟩; simp only [onceExLookupCodeSeg] at h; split at h
    · rename_i hi; exact ⟨base, bs, List.mem_cons_self .., hi⟩
    · obtain ⟨b0, bs0, hm, hi⟩ := ih h; exact ⟨b0, bs0, List.mem_cons_of_mem _ hm, hi⟩
private theorem onceExLookupCodeSeg_some_bounds {a : BitVec 64} {b : BitVec 8} (h : onceExLookupCodeSeg onceExCodeSegs a = some b) :
    0x10000 ≤ a.toNat ∧ a.toNat < 0x10b00 := by
  obtain ⟨base, bs, hm, hi⟩ := onceExLookupCodeSeg_mem h; obtain ⟨_, hlen, hlo, hhi⟩ := onceExCodeSegs_slot hm
  have hsub : (a - base).toNat < 0x100 := Nat.lt_trans hi hlen; exact ⟨by bv_omega, by bv_omega⟩
private theorem onceExInitState_userVaMapped : UserVaMapped onceExInitState.mem := by
  intro a hperm; simp only [onceExInitState, Mem.perm, Mem.ofFn, Option.mapped, onceExInitPerm] at hperm
  by_cases h1 : (onceExLookupCodeSeg onceExCodeSegs a).isSome
  · cases hopt : onceExLookupCodeSeg onceExCodeSegs a with
    | none => simp [hopt] at h1 | some _ => exact Nat.lt_trans (onceExLookupCodeSeg_some_bounds hopt).2 (by decide)
  · by_cases h2 : onceExStateAddr.toNat ≤ a.toNat ∧ a.toNat < onceExStateAddr.toNat + 12
    · have : onceExStateAddr.toNat = 0x2000 := by decide
      have : (USER_VA_LIMIT : Nat) = 0x0001000000000000 := rfl; omega
    · simp [h1, h2] at hperm
private theorem onceExInitState_sigInv : SigStateInvCore onceExInitState.os := ⟨by decide, by decide, rfl⟩
private theorem onceExSegs_disj {b1 b2 a : BitVec 64} {l1 l2 : List (BitVec 8)}
    (hm1 : (b1, l1) ∈ onceExCodeSegs) (hm2 : (b2, l2) ∈ onceExCodeSegs) (hne : b1 ≠ b2) (h1 : (a - b1).toNat < l1.length) :
    ¬ ((a - b2).toNat < l2.length) := by
  intro h2; obtain ⟨hm1_mod, hl1, _, h1_hi⟩ := onceExCodeSegs_slot hm1; obtain ⟨hm2_mod, hl2, _, h2_hi⟩ := onceExCodeSegs_slot hm2
  have h1' : (a - b1).toNat < 0x100 := Nat.lt_trans h1 hl1; have h2' : (a - b2).toNat < 0x100 := Nat.lt_trans h2 hl2
  exact hne (BitVec.eq_of_toNat_eq (by bv_omega))
private theorem onceExLookupCodeSeg_seg_aux (segs : List (BitVec 64 × List (BitVec 8)))
    (hsub : ∀ p ∈ segs, p ∈ onceExCodeSegs) (hnodup : (segs.map Prod.fst).Nodup)
    {base : BitVec 64} {bs : List (BitVec 8)} {a : BitVec 64} (hmem : (base, bs) ∈ segs) (hi : (a - base).toNat < bs.length) :
    onceExLookupCodeSeg segs a = some (bs[(a - base).toNat]'hi) := by
  induction segs with | nil => cases hmem | cons hd rest ih =>
    rcases hd with ⟨b0, bs0⟩; have hnd : b0 ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup := by simpa [List.nodup_cons] using hnodup
    rcases List.mem_cons.mp hmem with hEq | hRest
    · cases hEq; simp only [onceExLookupCodeSeg, hi, dite_true]
    · have hdisj := onceExSegs_disj (hsub _ (List.mem_cons_of_mem _ hRest)) (hsub _ (List.mem_cons_self ..)) (fun h => hnd.1 (h ▸ List.mem_map_of_mem hRest)) hi
      simp only [onceExLookupCodeSeg, hdisj, dite_false]; exact ih (fun p hp => hsub p (List.mem_cons_of_mem _ hp)) hnd.2 hRest
private theorem onceExCodeSegs_len_le {base : BitVec 64} {bs : List (BitVec 8)} (hmem : (base, bs) ∈ onceExCodeSegs) :
    bs.length ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_trans (onceExCodeSegs_slot hmem).2.1 (by decide))

private theorem onceExCodeSegsFrag_codeMem_rel (segs : List (BitVec 64 × List (BitVec 8)))
    (hsub : ∀ p ∈ segs, p ∈ onceExCodeSegs) (hnodup : (segs.map Prod.fst).Nodup) (a : BitVec 64) :
    (∀ ag, (onceExCodeSegsFrag segs).codeMem a = some ag →
      ∃ b, ag = Iris.toAgree ⟨b⟩ ∧ onceExInitState.mem.perm a = some Perm.rx ∧
        onceExInitState.mem.metaReadable a = true ∧ onceExInitState.mem.read8 a = b) ∧
    (∀ p ∈ onceExCodeSegs, p.1 ∉ segs.map Prod.fst → (fragCodeAt p.1 p.2).codeMem a ≠ none → (onceExCodeSegsFrag segs).codeMem a = none) := by
  induction segs with | nil => exact ⟨fun _ h => (by cases h), fun _ _ _ _ => rfl⟩ | cons hd rest ih =>
    rcases hd with ⟨base, bs⟩
    have hmem_hd : (base, bs) ∈ onceExCodeSegs := hsub _ (List.mem_cons_self ..)
    have hlen_hd : bs.length ≤ 2 ^ 64 := onceExCodeSegs_len_le hmem_hd
    have hnd : base ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup := by simpa [List.nodup_cons] using hnodup
    obtain ⟨ih_rel, ih_none⟩ := ih (fun p hp => hsub p (List.mem_cons_of_mem _ hp)) hnd.2
    have hop : (onceExCodeSegsFrag ((base, bs) :: rest)).codeMem a = (fragCodeAt base bs).codeMem a • (onceExCodeSegsFrag rest).codeMem a := rfl
    refine ⟨fun ag hag => ?_, fun p hp hnotin hne => ?_⟩
    · rw [hop] at hag
      by_cases h0 : (fragCodeAt base bs).codeMem a = none
      · rw [h0, Iris.Option.op_none_left_id] at hag; exact ih_rel ag hag
      · rw [ih_none (base, bs) hmem_hd hnd.1 h0, Iris.Option.op_none_right_id] at hag
        simp only [fragCodeAt, hlen_hd, ite_true] at hag; split at hag
        · rename_i hi; injection hag with heq
          have hlk := onceExLookupCodeSeg_seg_aux onceExCodeSegs (fun _ h => h) (by decide : (onceExCodeSegs.map Prod.fst).Nodup) hmem_hd hi
          exact ⟨bs[(a - base).toNat]'hi, heq.symm, by simp [onceExInitState, Mem.perm, Mem.ofFn, onceExInitPerm, hlk],
            by simp [onceExInitState, Mem.metaReadable, Mem.ofFn, onceExInitPerm, hlk, VmMeta.readable, VmMeta.defaultMeta],
            by simp [onceExInitState, Mem.read8, Mem.ofFn, onceExInitBytes, hlk]⟩
        · cases hag
    · simp only [List.map_cons, List.mem_cons, not_or] at hnotin
      have hhd_none : (fragCodeAt base bs).codeMem a = none := by
        simp only [fragCodeAt, onceExCodeSegs_len_le hp, hlen_hd, ite_true] at hne ⊢; split at hne
        · rename_i hltp; simp only [onceExSegs_disj hp hmem_hd hnotin.1 hltp, dite_false]
        · exact absurd rfl hne
      rw [hop, hhd_none, ih_none p hp hnotin.2 hne]; rfl

private theorem onceExCodeSegsFrag_nonCode (segs : List (BitVec 64 × List (BitVec 8))) :
    (onceExCodeSegsFrag segs).regs = none ∧ (onceExCodeSegsFrag segs).tpidr = none ∧
    (∀ a, (onceExCodeSegsFrag segs).dataMem a = none) ∧ (onceExCodeSegsFrag segs).exclMon = none ∧ (onceExCodeSegsFrag segs).os = {} := by
  induction segs with | nil => exact ⟨rfl, rfl, fun _ => rfl, rfl, rfl⟩ | cons hd rest ih =>
    rcases ih with ⟨hr, ht, hd', he, ho⟩
    exact ⟨by simp [onceExCodeSegsFrag, fragCodeAt, hr]; rfl, by simp [onceExCodeSegsFrag, fragCodeAt, ht]; rfl,
      fun a => by change (fragCodeAt hd.1 hd.2).dataMem a • (onceExCodeSegsFrag rest).dataMem a = none; rw [hd' a]; rfl,
      by simp [onceExCodeSegsFrag, fragCodeAt, he]; rfl, by simp only [onceExCodeSegsFrag, MachineFragCore.op_os, ho]; rfl⟩

private theorem onceExInitFrag_fields :
    onceExInitFrag.regs = some (.excl ⟨MachineRegs.ofState onceExInitState⟩) ∧
    onceExInitFrag.tpidr = some (.discard, Iris.toAgree ⟨0#64⟩) ∧ onceExInitFrag.exclMon = some (.excl ⟨none⟩) ∧
    (∀ a, onceExInitFrag.dataMem a = (fragPtsTo onceExStateAddr (.own 1) onceExZeroDataBytes).dataMem a) ∧
    (∀ a, onceExInitFrag.codeMem a = (onceExCodeSegsFrag onceExCodeSegs).codeMem a) ∧
    onceExInitFrag.os =
      { sigAltStack := some (.excl ⟨{}⟩), sigMask := some (.excl ⟨0#64⟩), stdout := some (.excl ⟨.batch []⟩),
        stderr := some (.excl ⟨.batch []⟩), fsEntries := some (.own 1, Iris.toAgree ⟨.plain onceExInitState.os.fs.entries⟩) } := by
  have ⟨hcr, hct, hcd, hce, hco⟩ := onceExCodeSegsFrag_nonCode onceExCodeSegs
  refine ⟨?_, ?_, ?_, fun a => ?_, fun a => ?_, ?_⟩
  · simp [onceExInitFrag, hcr, Iris.Option.op_none_left_id, Iris.Option.op_none_right_id, fragCpuProfile, fragCpuBitsCore, fragRegs, fragRegsCore, fragTpidr, fragSigAltStack, fragSigMask, fragStdout, fragStderr, fragFsEntries, fragPtsTo]
  · simp [onceExInitFrag, hct, Iris.Option.op_none_left_id, Iris.Option.op_none_right_id, fragCpuProfile, fragCpuBitsCore, fragRegs, fragRegsCore, fragTpidr, fragSigAltStack, fragSigMask, fragStdout, fragStderr, fragFsEntries, fragPtsTo]
  · simp [onceExInitFrag, hce, Iris.Option.op_none_left_id, Iris.Option.op_none_right_id, fragCpuProfile, fragCpuBitsCore, fragRegs, fragRegsCore, fragTpidr, fragSigAltStack, fragSigMask, fragStdout, fragStderr, fragFsEntries, fragPtsTo]
  · change (fragCpuProfile _).dataMem a • ((fragRegs _).dataMem a • ((fragTpidr _ _).dataMem a • ((fragSigAltStack _).dataMem a • ((fragSigMask _).dataMem a • ((fragStdout _).dataMem a • ((fragStderr _).dataMem a • ((fragFsEntries _ _).dataMem a • ((fragPtsTo _ _ _).dataMem a • (onceExCodeSegsFrag onceExCodeSegs).dataMem a)))))))) = _
    simp [hcd a, Iris.Option.op_none_left_id, Iris.Option.op_none_right_id, fragCpuProfile, fragCpuBitsCore, fragRegs, fragRegsCore, fragTpidr, fragSigAltStack, fragSigMask, fragStdout, fragStderr, fragFsEntries]
  · change (fragCpuProfile _).codeMem a • ((fragRegs _).codeMem a • ((fragTpidr _ _).codeMem a • ((fragSigAltStack _).codeMem a • ((fragSigMask _).codeMem a • ((fragStdout _).codeMem a • ((fragStderr _).codeMem a • ((fragFsEntries _ _).codeMem a • ((fragPtsTo _ _ _).codeMem a • (onceExCodeSegsFrag onceExCodeSegs).codeMem a)))))))) = _
    simp [Iris.Option.op_none_left_id, fragCpuProfile, fragCpuBitsCore, fragRegs, fragRegsCore, fragTpidr, fragSigAltStack, fragSigMask, fragStdout, fragStderr, fragFsEntries, fragPtsTo]
  · simp [onceExInitFrag, hco, fragCpuProfile, fragCpuBitsCore, fragRegs, fragRegsCore, fragTpidr, fragPtsTo, fragSigAltStack, fragSigMask, fragStdout, fragStderr, fragFsEntries]; rfl

private theorem onceExZeroDataBytes_get (i : Nat) (hi : i < onceExZeroDataBytes.length) : onceExZeroDataBytes[i]'hi = 0#8 :=
  (by decide : ∀ j : Fin onceExZeroDataBytes.length, onceExZeroDataBytes[j.val]'j.isLt = 0#8) ⟨i, hi⟩

private theorem onceExInitFrag_rel : MachineRelProp onceExInitState onceExInitFrag := by
  have ⟨hreg, htp, _, hdata, hcode, hos⟩ := onceExInitFrag_fields
  have hrx_segs : ∀ segs a, (onceExCodeSegsFrag segs).rxStage a = none := by
    intro segs
    induction segs with
    | nil => intro _; rfl
    | cons _ _ ih => intro a; change none • (onceExCodeSegsFrag _).rxStage a = none; rw [ih a]; rfl
  have hrx : ∀ a, onceExInitFrag.rxStage a = none := fun a => by
    change none • (none • (none • (none • (none • (none • (none • (none • (none • (onceExCodeSegsFrag onceExCodeSegs).rxStage a)))))))) = none
    rw [hrx_segs]; rfl
  dsimp only [MachineRelProp]; rw [machineRelPropCore_iff_cpu_linux]
  refine ⟨⟨by change ExclOptRel _ onceExInitFrag.regs; rw [hreg]; rfl,
    by change DfracAgreeOptRel _ onceExInitFrag.tpidr; rw [htp]; exact ⟨Iris.DFrac.valid_discard, rfl⟩,
    ?_, fun a ag hag => by change onceExInitFrag.codeMem a = some ag at hag; rw [hcode a] at hag; exact (onceExCodeSegsFrag_codeMem_rel onceExCodeSegs (fun _ h => h) (by decide : (onceExCodeSegs.map Prod.fst).Nodup) a).1 ag hag,
    fun k _ => Nat.zero_le k, fun _ _ _ => Nat.le_refl 5,
    fun a _ hr => by change onceExInitFrag.rxStage a = some _ at hr; rw [hrx a] at hr; cases hr⟩, ?_⟩
  · intro a cell hcell; change onceExInitFrag.dataMem a = some cell at hcell; rw [hdata a] at hcell
    simp only [fragPtsTo, (by decide : onceExZeroDataBytes.length ≤ 2 ^ 64), ite_true] at hcell; split at hcell
    · rename_i hi; injection hcell with hc; rw [← hc, cpuDataCellRel_linux_iff]
      have hlt : onceExStateAddr.toNat ≤ a.toNat ∧ a.toNat < onceExStateAddr.toNat + 12 := by
        have hlen : onceExZeroDataBytes.length = 12 := by decide
        rw [hlen] at hi; simp [onceExStateAddr] at hi ⊢; bv_omega
      have hno_code : onceExLookupCodeSeg onceExCodeSegs a = none := by
        cases hopt : onceExLookupCodeSeg onceExCodeSegs a with | none => rfl | some _ =>
          have hlo := (onceExLookupCodeSeg_some_bounds hopt).1
          have haddr : onceExStateAddr.toNat = 0x2000 := by decide
          omega
      exact ⟨Iris.DFrac.valid_own_one, 0#8, by rw [onceExZeroDataBytes_get _ hi],
        by simp [arm64LinuxCpuView, onceExInitState, Mem.isLazyFree, Mem.ofFn, onceExInitPerm, hno_code, hlt, VmMeta.defaultMeta],
        by simp [arm64LinuxCpuView, onceExInitState, Mem.read8, Mem.ofFn, onceExInitBytes, hno_code],
        by simp [arm64LinuxCpuView, onceExInitState, Mem.perm, Mem.ofFn, onceExInitPerm, hno_code, hlt]⟩
    · cases hcell
  · rw [hos]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, vaSlotsRelCore_unit _ _, ?_, ?_, ?_, ?_, ?_, (fun _ => trivial)⟩
    all_goals simp [arm64LinuxCpuView, onceExInitState, ExclOptRel, DfracAgreePredOptRel, StdoutViewRel, StderrViewRel, FsViewRel, Iris.DFrac.valid_own_one]
    · exact ⟨fun _ => fsOfdInv_initFsState {}, fun _ _ h => by cases h⟩
    · exact ⟨rfl, ⟨stdioOutFd, rfl, rfl, rfl⟩, rfl⟩
    · exact ⟨rfl, ⟨stdioOutFd, rfl, rfl, rfl⟩, rfl⟩
    · exact ⟨_, rfl, rfl, rfl, rfl⟩

private theorem onceExInitFrag_hwMon_eq :
    onceExInitFrag.hwMon =
      { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none,
        cpuBits := some (Iris.toAgree ⟨cpuProfileToBits onceExInitState.cpu⟩) } := by
  have hch : ∀ segs, (onceExCodeSegsFrag segs).hwMon = {} := by
    intro segs; induction segs with
    | nil => rfl
    | cons hd rest ih => simp [onceExCodeSegsFrag, fragCodeAt, ih]; rfl
  simp [onceExInitFrag, hch, fragCpuProfile, fragCpuBitsCore, fragRegs, fragRegsCore, fragTpidr,
    fragSigAltStack, fragSigMask, fragStdout, fragStderr, fragFsEntries, fragPtsTo]; rfl

private theorem onceExInitFrag_mtRel : MtMachineRelProp (GhostMtState.ofSingle onceExInitState) (atTid mainTid onceExInitFrag) := by
  rw [mtMachineRelProp_ofSingle_iff]
  refine ⟨onceExInitFrag_rel, by rw [onceExInitFrag_fields.2.2.1]; trivial, ?_⟩
  rw [onceExInitFrag_hwMon_eq]
  exact ⟨trivial, trivial, trivial, Iris.Agree.toAgree_valid⟩
private theorem onceExInitFrag_tpidrDiscard : MtTpidrDiscardOnly (atTid mainTid onceExInitFrag) := by
  simp [mtTpidrDiscardOnly_atTid_iff, TpidrDiscardOnly, onceExInitFrag_fields.2.1]
private theorem onceExInitFrag_ditRel : MtDitRel (GhostMtState.ofSingle onceExInitState) (atTid mainTid onceExInitFrag) :=
  mtDitRel_atTid (GhostMtState.ofSingle onceExInitState) mainTid onceExInitFrag
private theorem onceExInitFrag_exclMonUnknown : MtExclMonUnknownOnly (atTid mainTid onceExInitFrag) := by
  simp [mtExclMonUnknownOnly_atTid_iff, ExclMonUnknownOnly, onceExInitFrag_fields.2.2.1]
private theorem onceExInitFrag_hwMonRel :
    MtHwMonRel .conc (GhostMtState.ofSingle onceExInitState) (atTid mainTid onceExInitFrag) := by
  have hhw0 := onceExInitFrag_hwMon_eq
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [mtExclMonAddrUnknownOnly_atTid_iff, hhw0]; trivial
  · intro t _ _; dsimp only [atTid, toThreadCpu]; split <;> trivial
  · intro t; dsimp only [atTid, toThreadCpu]; split <;> trivial
  · intro t ⟨_, hc⟩; dsimp only [atTid, toThreadCpu] at hc; split at hc <;> cases hc
  · intro ag hag; simp [atTid, hhw0] at hag
  · intro ag hag; simp [atTid, hhw0] at hag
  · intro ag hag; simp only [atTid, hhw0, Option.some.injEq] at hag; exact hag.symm
private theorem onceExCodeSegsFrag_unpack {Extra : Nat → Iris.GFunctor}
    (segs : List (BitVec 64 × List (BitVec 32))) (hbd : ∀ p ∈ segs, 4 * p.2.length ≤ 2 ^ 64) :
    ownMtFrag (Extra := Extra) (atTid mainTid (onceExCodeSegsFrag (segs.map fun (a, ws) => (a, wordsToBytes ws)))) ⊢ onceExCodeEnv segs := by
  induction segs with | nil => exact Iris.BI.Affine.affine | cons hd rest ih =>
    rcases hd with ⟨base, ws⟩; simp only [List.map_cons, onceExCodeSegsFrag, onceExCodeEnv, atTid_op, ownMtFrag_op]
    exact sep_mono (codeWords_of_frag base ws (hbd _ (List.mem_cons_self ..))) (ih fun p hp => hbd p (List.mem_cons_of_mem _ hp))
private theorem onceExInitData_unpack {Extra : Nat → Iris.GFunctor} :
    ownMtFrag (Extra := Extra) (atTid mainTid (fragPtsTo onceExStateAddr (.own 1) onceExZeroDataBytes)) ⊢
      iprop(ptsTo32 onceExStateAddr (.own 1) 0#32 ∗ ptsTo32 onceExDataAddr (.own 1) 0#32 ∗ ptsTo32 onceExLatchAddr (.own 1) 0#32) := by
  have hstep : ∀ (base : BitVec 64) (bs : List (BitVec 8)), (leBytes32 0#32).length + bs.length ≤ 2 ^ 64 →
      fragPtsTo base (.own 1) (leBytes32 0#32 ++ bs) = Iris.Op.op (fragPtsTo base (.own 1) (leBytes32 0#32)) (fragPtsTo (base + 4#64) (.own 1) bs) :=
    fun base bs hle => by simpa [leBytes32_length] using fragPtsTo_append (addr := base) (dq := .own 1) (bs1 := leBytes32 0#32) (bs2 := bs) hle
  have hsplit : fragPtsTo onceExStateAddr (.own 1) onceExZeroDataBytes =
      Iris.Op.op (fragPtsTo onceExStateAddr (.own 1) (leBytes32 0#32))
        (Iris.Op.op (fragPtsTo onceExDataAddr (.own 1) (leBytes32 0#32)) (fragPtsTo onceExLatchAddr (.own 1) (leBytes32 0#32))) := by
    unfold onceExZeroDataBytes; simp only [List.append_assoc]; rw [hstep _ _ (by decide), hstep _ _ (by decide)]
    simp only [onceExStateAddr, onceExDataAddr, onceExLatchAddr]; rfl
  rw [hsplit]; simp only [atTid_op, ownMtFrag_op, ← ptsTo32_eq]; exact .rfl
private theorem onceExInitFrag_unpack {Extra : Nat → Iris.GFunctor} :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid onceExInitFrag) ∗ erasedTrace) ⊢
      iprop(mtCpuLse ∗ onceExEnv ∗ regsOwnAt mainTid (MachineRegs.ofState onceExInitState) ∗ onceExCloneRes ∗
        onceExExitRes onceExInitState.os.fs.entries ∗ ptsTo32 onceExStateAddr (.own 1) 0#32 ∗
        ptsTo32 onceExDataAddr (.own 1) 0#32 ∗ ptsTo32 onceExLatchAddr (.own 1) 0#32) := by
  have hcode_bd : ∀ p ∈ onceExCodeWordSegs, 4 * p.2.length ≤ 2 ^ 64 := fun p hp => by
    simpa [wordsToBytes_length] using onceExCodeSegs_len_le (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have h1 := sep_mono (mtCpuLse_of_profile (Extra := Extra) (c := onceExInitState.cpu) rfl)
    (monoR (P := regsOwnAt (Extra := Extra) mainTid (MachineRegs.ofState onceExInitState))
      (monoR (P := tpidrOwnAt mainTid .discard 0#64) (monoR (P := ownMtFrag (atTid mainTid (fragSigAltStack {})))
        (monoR (P := ownMtFrag (atTid mainTid (fragSigMask 0#64))) (monoR (P := ownMtFrag (atTid mainTid (fragStdout [])))
          (monoR (P := ownMtFrag (atTid mainTid (fragStderr []))) (monoR (P := ownMtFrag (atTid mainTid (fragFsEntries (.own 1) onceExInitState.os.fs.entries)))
            (sep_mono (onceExInitData_unpack (Extra := Extra)) (onceExCodeSegsFrag_unpack _ hcode_bd)))))))))
  exact (monoL (by unfold onceExInitFrag onceExCodeSegs; simp only [atTid_op, ownMtFrag_op, ← mtCpuProfileOwn_eq, ← regsOwnAt_eq, ← tpidrOwnAt_eq]; exact h1)).trans
    (entails_ac (by unfold onceExEnv onceExCloneRes onceExExitRes; ac_rfl))
private theorem onceEx_init_wp (Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop)
    (hpost_multi : ∀ ms' tr', ms'.shared.fs.entries = onceExInitState.os.fs.entries →
      Φ_exit ms' (.exited { exitCode := 42#64, stdout := [], stderr := [], fs := ms'.shared.fs }) tr')
    (hpost_single : ∀ ms' tr', ms'.shared.fs.entries = onceExInitState.os.fs.entries →
      Φ_exit ms' (.exited { exitCode := 11#64, stdout := [], stderr := [], fs := ms'.shared.fs }) tr') :
    iprop(singleThread (Extra := OnceExExtra) (.own 1) ∗ ownMtFrag (atTid mainTid onceExInitFrag) ∗ erasedTrace ∗ exclMonAt mainTid none) ⊢
      |={⊤}=> wpGen Program.pureMem Φ_exit mainTid ⊤ onceExInitState.pc := by
  rw [wpGen_eq]
  exact (((entails_ac (Q := iprop((ownMtFrag (atTid mainTid onceExInitFrag) ∗ erasedTrace) ∗
    singleThread (.own 1) ∗ exclMonAt mainTid none)) (by ac_rfl)).trans (monoL onceExInitFrag_unpack)).trans
    ((entails_ac (by ac_rfl)).trans (onceEx_main_wp (Φ_exit := Φ_exit) hpost_multi hpost_single))).trans Iris.fupd_intro

/-! ### 7. Closed End-to-End Multi-Threaded Adequacy Theorems -/

public section

/-- Closed multi-threaded adequacy for the 2-thread `OnceCell` example under `Program.pureMem`:
every reachable state either still has a valid `MtStepU` step or cleanly terminates (`signal = none`,
empty `stdout`/`stderr`) with exit code `42` (worker spawned) or `11` (`SYS_clone` failed). -/
theorem onceCell_example_adequacy :
    ∀ ms' tr, MtStepsTrace Program.pureMem (MtState.ofSingle onceExInitState) ms' tr →
      (∃ o, ProcessTerminated ms' o ∧ onceExExitSpec ms' o tr) ∨
      (ms'.procStatus = .Running ∧ ∃ ms'', MtStepU Program.pureMem ms' ms'') :=
  mt_wpGen_adequacy_outcome_erased_excl (Extra := OnceExExtra) (prog := Program.pureMem)
    (Φ_exit := onceExExitSpec) (s0 := onceExInitState) (f0 := atTid mainTid onceExInitFrag)
    rfl onceExInitState_userVaMapped onceExInitState_sigInv onceExInitFrag_mtRel
    onceExInitFrag_tpidrDiscard onceExInitFrag_ditRel
    (onceEx_init_wp onceExExitSpec
      (fun _ _ _ => ⟨rfl, rfl, rfl, Or.inl rfl⟩)
      (fun _ _ _ => ⟨rfl, rfl, rfl, Or.inr rfl⟩))
    onceExInitFrag_exclMonUnknown (hhw := onceExInitFrag_hwMonRel)

/-- Closed `ProcessPartialRunsTo` theorem for the 2-thread `OnceCell` example under
`Program.pureMem`, via `MtAdequacyUnified.mt_wp_adequacy_processPartialRunsTo_erased_excl`. -/
theorem onceCell_example_partialRunsTo :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle onceExInitState)
      onceExOutcomePost (fun _ => False) (fun _ _ => True) := by
  refine mt_wp_adequacy_processPartialRunsTo_erased_excl (Extra := OnceExExtra)
    (prog := Program.pureMem) (post := onceExOutcomePost) (oom := fun _ => False)
    (tracePost := fun _ _ => True) (s0 := onceExInitState) (f0 := atTid mainTid onceExInitFrag)
    rfl onceExInitState_userVaMapped onceExInitState_sigInv onceExInitFrag_mtRel
    onceExInitFrag_tpidrDiscard onceExInitFrag_ditRel ?_ onceExInitFrag_exclMonUnknown
    (hhw := onceExInitFrag_hwMonRel)
  exact onceEx_init_wp _ (fun _ _ _ => ⟨⟨rfl, rfl, rfl, Or.inl rfl⟩, trivial⟩)
    (fun _ _ _ => ⟨⟨rfl, rfl, rfl, Or.inr rfl⟩, trivial⟩)

end

end ProofLib.Arm64.Concurrent.Lib
