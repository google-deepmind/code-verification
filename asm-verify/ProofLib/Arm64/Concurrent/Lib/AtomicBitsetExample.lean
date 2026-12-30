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
public import ProofLib.Arm64.Concurrent.Lib.AtomicBitset

import ProofLib.Arm64.Concurrent.Lib.Ghost
import ProofLib.Arm64.Concurrent.Lib.SyscallSteps
import ProofLib.Arm64.Concurrent.Lib.SpinLock
import ProofLib.Arm64.Concurrent.Lib.FutexBarrier
import ProofLib.Arm64.Concurrent.Lib.SpscRing
import ProofLib.Arm64.Core.MtAdequacyUnified
import ProofLib.Arm64.Core.MtWorld
import ProofLib.Arm64.Core.MtWpUnified
import ProofLib.Arm64.Core.MtInvariants
import ProofLib.Arm64.Core.World
import ProofLib.Core.WorldBase

/-!
# Closed End-to-End Multi-Threaded `AtomicBitset` Example

Self-contained 2-thread AArch64 example exercising `ProofLib.Arm64.Concurrent.Lib.AtomicBitset`
under `Program.pureMem` with real `SYS_clone` multi-threading and `FutexLatch` synchronization:
- A 1-word (64-bit) monotonic bitset `MonoBitset` at `0x2000` with per-bit payload at `0x2010`
  initialized to `42#32` for bit 3. Both Main and Worker concurrently race via 8-bit LSE
  `LDSETALB` (`bitsetSetByteLseWords`); both obtain persistent `bitSet γm 3`, and whichever thread
  wins first-set (`x0 = 0`) exclusively reads `[0x2010] = 42` and zeroes `[0x2010] := 0`.
- A 1-word (64-bit) allocatable bitset `AllocBitset` at `0x2008` with per-bit slot resource at
  `0x2014` for bit 5. Worker acquires bit 5 via 64-bit LSE `LDSETAL` (`bitsetSetWordLseWords`),
  receives exclusive `bitClearTok γa 5` and slot `[0x2014]`, stores `20#32`, and clears bit 5 via
  64-bit LSE `LDCLRAL` (`bitsetClearWordLseWords`), then signals the `FutexLatch` at `0x2020` and
  exits via `SYS_exit(0)`.
- Main waits on the `FutexLatch`, tests `MonoBitset` bit 3 via 64-bit acquire `LDAR`
  (`bitsetTestWordWords`), acquires `AllocBitset` bit 5 via `LDSETAL`, reads `20#32` from
  `[0x2014]`, adds `22` to compute `42`, writes `42#32` back, clears bit 5 via 64-bit LL/SC
  `LDAXR`/`BIC`/`STLXR`/`CBNZ` (`bitsetClearWordLlscWords`), and exits via `SYS_exit_group(42)`
  (or `SYS_exit_group(11)` / `EAGAIN` if `SYS_clone` fails).
-/

open Arm64 Arm64.Process AtomSep AtomSep.MtIris
open Iris.BI Iris.BI.BIBase Iris.ORA

namespace ProofLib.Arm64.Concurrent.Lib

public section

/-! ### 1. Program Layout, Machine Code, Initial State, & Specifications -/

@[expose] def bitsetMainAddr          : BitVec 64 := 0x10000#64
@[expose] def bitsetWorkerAddr        : BitVec 64 := 0x10100#64
@[expose] def bitsetFailAddr          : BitVec 64 := 0x10200#64
@[expose] def bitsetSetByteLseAddr    : BitVec 64 := 0x10300#64
@[expose] def bitsetTestWordAddr      : BitVec 64 := 0x10400#64
@[expose] def bitsetSetWordLseAddr    : BitVec 64 := 0x10500#64
@[expose] def bitsetClearWordLseAddr  : BitVec 64 := 0x10600#64
@[expose] def bitsetClearWordLlscAddr : BitVec 64 := 0x10700#64
@[expose] def bitsetLatchSigAddr      : BitVec 64 := 0x10800#64
@[expose] def bitsetLatchWaitAddr     : BitVec 64 := 0x10900#64

@[expose] def bitsetMonoAddr          : BitVec 64 := 0x2000#64
@[expose] def bitsetAllocAddr         : BitVec 64 := 0x2008#64
@[expose] def bitsetMonoPayloadAddr   : BitVec 64 := 0x2010#64
@[expose] def bitsetAllocSlotAddr     : BitVec 64 := 0x2014#64
@[expose] def bitsetLatchAddr         : BitVec 64 := 0x2020#64

/-- Main thread code (34 insns at `bitsetMainAddr`). -/
@[expose] def bitsetMainWords : List (BitVec 32) :=
  [ 0xd2840014#32  -- 0x10000 (0):  movz x20, #0x2000            (x20 := bitsetMonoAddr = 0x2000)
  , 0x52800541#32  -- 0x10004 (1):  movz w1, #42                 (w1 := 42)
  , 0xb9001281#32  -- 0x10008 (2):  str  w1, [x20, #16]          ([0x2010] := 42)
  , 0xd281e000#32  -- 0x1000c (3):  movz x0, #0x0f00             (CLONE_THREAD_REQUIRED lo)
  , 0xf2a00020#32  -- 0x10010 (4):  movk x0, #1, lsl #16         (x0 := 0x10f00)
  , 0xd2800001#32  -- 0x10014 (5):  movz x1, #0                  (child_stack := 0)
  , 0xd2801b88#32  -- 0x10018 (6):  movz x8, #220                (SYS_clone)
  , 0xd4000001#32  -- 0x1001c (7):  svc  #0
  , 0xb4000700#32  -- 0x10020 (8):  cbz  x0, bitsetWorkerAddr    (child -> 0x10100)
  , 0xb7f80ee0#32  -- 0x10024 (9):  tbnz x0, #63, bitsetFailAddr (error -> 0x10200)
  , 0xaa1403e0#32  -- 0x10028 (10): mov  x0, x20                 (x0 := 0x2000)
  , 0xd2800061#32  -- 0x1002c (11): movz x1, #3                  (bit 3)
  , 0x940000b4#32  -- 0x10030 (12): bl   bitsetSetByteLseAddr    (-> 0x10300)
  , 0xb5000060#32  -- 0x10034 (13): cbnz x0, +12                 (skip if not first setter -> 0x10040)
  , 0xb9401293#32  -- 0x10038 (14): ldr  w19, [x20, #16]         (first setter reads [0x2010] = 42)
  , 0xb900129f#32  -- 0x1003c (15): str  wzr, [x20, #16]         (first setter clears [0x2010] := 0)
  , 0x91008280#32  -- 0x10040 (16): add  x0, x20, #32            (x0 := 0x2020 = bitsetLatchAddr)
  , 0x9400022f#32  -- 0x10044 (17): bl   bitsetLatchWaitAddr     (-> 0x10900)
  , 0xaa1403e0#32  -- 0x10048 (18): mov  x0, x20                 (x0 := 0x2000)
  , 0xd2800061#32  -- 0x1004c (19): movz x1, #3                  (bit 3)
  , 0x940000ec#32  -- 0x10050 (20): bl   bitsetTestWordAddr      (-> 0x10400)
  , 0x91002280#32  -- 0x10054 (21): add  x0, x20, #8             (retry_m: x0 := 0x2008)
  , 0xd28000a1#32  -- 0x10058 (22): movz x1, #5                  (bit 5)
  , 0x94000129#32  -- 0x1005c (23): bl   bitsetSetWordLseAddr    (-> 0x10500)
  , 0xb5ffffa0#32  -- 0x10060 (24): cbnz x0, -12                 (retry if busy -> 0x10054)
  , 0xb9401693#32  -- 0x10064 (25): ldr  w19, [x20, #20]         (w19 := [0x2014] = 20)
  , 0x11005a73#32  -- 0x10068 (26): add  w19, w19, #22           (w19 := 20 + 22 = 42)
  , 0xb9001693#32  -- 0x1006c (27): str  w19, [x20, #20]         ([0x2014] := 42)
  , 0x91002280#32  -- 0x10070 (28): add  x0, x20, #8             (x0 := 0x2008)
  , 0xd28000a1#32  -- 0x10074 (29): movz x1, #5                  (bit 5)
  , 0x940001a2#32  -- 0x10078 (30): bl   bitsetClearWordLlscAddr (-> 0x10700)
  , 0x2a1303e0#32  -- 0x1007c (31): mov  w0, w19                 (x0 := 42)
  , 0xd2800bc8#32  -- 0x10080 (32): movz x8, #94                 (SYS_exit_group)
  , 0xd4000001#32  -- 0x10084 (33): svc  #0
  ]

/-- Worker thread code (20 insns at `bitsetWorkerAddr`). -/
@[expose] def bitsetWorkerWords : List (BitVec 32) :=
  [ 0xaa1403e0#32  -- 0x10100 (0):  mov  x0, x20                (x0 := 0x2000)
  , 0xd2800061#32  -- 0x10104 (1):  movz x1, #3                 (bit 3)
  , 0x9400007e#32  -- 0x10108 (2):  bl   bitsetSetByteLseAddr   (-> 0x10300)
  , 0xb5000060#32  -- 0x1010c (3):  cbnz x0, +12                (skip if not first setter -> 0x10118)
  , 0xb9401293#32  -- 0x10110 (4):  ldr  w19, [x20, #16]        (first setter reads [0x2010] = 42)
  , 0xb900129f#32  -- 0x10114 (5):  str  wzr, [x20, #16]        (first setter clears [0x2010] := 0)
  , 0x91002280#32  -- 0x10118 (6):  add  x0, x20, #8            (retry_w: x0 := 0x2008)
  , 0xd28000a1#32  -- 0x1011c (7):  movz x1, #5                 (bit 5)
  , 0x940000f8#32  -- 0x10120 (8):  bl   bitsetSetWordLseAddr   (-> 0x10500)
  , 0xb5ffffa0#32  -- 0x10124 (9):  cbnz x0, -12                (retry if busy -> 0x10118)
  , 0x52800281#32  -- 0x10128 (10): movz w1, #20                (w1 := 20)
  , 0xb9001681#32  -- 0x1012c (11): str  w1, [x20, #20]         ([0x2014] := 20)
  , 0x91002280#32  -- 0x10130 (12): add  x0, x20, #8            (x0 := 0x2008)
  , 0xd28000a1#32  -- 0x10134 (13): movz x1, #5                 (bit 5)
  , 0x94000132#32  -- 0x10138 (14): bl   bitsetClearWordLseAddr (-> 0x10600)
  , 0x91008280#32  -- 0x1013c (15): add  x0, x20, #32           (x0 := 0x2020 = bitsetLatchAddr)
  , 0x940001b0#32  -- 0x10140 (16): bl   bitsetLatchSigAddr     (-> 0x10800)
  , 0xd2800000#32  -- 0x10144 (17): movz x0, #0                 (exit status := 0)
  , 0xd2800ba8#32  -- 0x10148 (18): movz x8, #93                (SYS_exit)
  , 0xd4000001#32  -- 0x1014c (19): svc  #0
  ]

/-- Clone-failure exit stub (3 insns at `bitsetFailAddr`): `SYS_exit_group(11)` (`EAGAIN`). -/
@[expose] def bitsetFailWords : List (BitVec 32) := [ 0xd2800160#32, 0xd2800bc8#32, 0xd4000001#32 ]

@[expose] def bitsetCodeWordSegs : List (BitVec 64 × List (BitVec 32)) :=
  [ (bitsetMainAddr, bitsetMainWords), (bitsetWorkerAddr, bitsetWorkerWords)
  , (bitsetFailAddr, bitsetFailWords), (bitsetSetByteLseAddr, bitsetSetByteLseWords)
  , (bitsetTestWordAddr, bitsetTestWordWords), (bitsetSetWordLseAddr, bitsetSetWordLseWords)
  , (bitsetClearWordLseAddr, bitsetClearWordLseWords), (bitsetClearWordLlscAddr, bitsetClearWordLlscWords)
  , (bitsetLatchSigAddr, futexLatchSignalWords), (bitsetLatchWaitAddr, futexLatchWaitWords) ]

@[expose] def bitsetCodeSegs : List (BitVec 64 × List (BitVec 8)) :=
  bitsetCodeWordSegs.map fun (base, ws) => (base, wordsToBytes ws)

@[expose] def bitsetLookupCodeSeg : List (BitVec 64 × List (BitVec 8)) → BitVec 64 → Option (BitVec 8)
  | [], _ => none
  | (base, bs) :: rest, a => if h : (a - base).toNat < bs.length then some (bs[(a - base).toNat]'h) else bitsetLookupCodeSeg rest a

@[expose] def bitsetInitPerm (a : BitVec 64) : Option Perm :=
  if (bitsetLookupCodeSeg bitsetCodeSegs a).isSome then some Perm.rx
  else if bitsetMonoAddr.toNat ≤ a.toNat ∧ a.toNat < bitsetMonoAddr.toNat + 36 then some Perm.rw else none

@[expose] def bitsetInitBytes (a : BitVec 64) : BitVec 8 := (bitsetLookupCodeSeg bitsetCodeSegs a).getD 0#8

@[expose] def bitsetInitFds (fd : BitVec 64) : Option FdEntry :=
  if fd = 0#64 then some (stdioStdinFd 0) else if fd = 1#64 ∨ fd = 2#64 then some stdioOutFd else none

@[expose] def bitsetInitState : Arm64.State :=
  { pc := bitsetMainAddr, mem := Mem.ofFn bitsetInitBytes bitsetInitPerm,
    os := { fs := AsmCore.Process.initFsState {} }, cpu := CpuProfile.armv8_1 }

/-- Clean termination spec: `signal = none`, empty `stdout`/`stderr`, exit `42` when
`SYS_clone` spawned the worker or `11` (`EAGAIN`) when `SYS_clone` failed. -/
@[expose] def bitsetExitSpec (_ms' : MtState) : TermOutcome → List Arm64.Effect → Prop
  | .exited out, _ =>
      out.signal = none ∧ out.stdout = [] ∧ out.stderr = [] ∧
        (out.exitCode = 42#64 ∨ out.exitCode = 11#64)
  | .oom _, _ => False

@[expose] def bitsetOutcomePost (out : ProcessOutcome) : Prop :=
  out.signal = none ∧ out.stdout = [] ∧ out.stderr = [] ∧ (out.exitCode = 42#64 ∨ out.exitCode = 11#64)

end

/-! ### 2. Private Ghost Setup, Resource Bundles, & Iris Combinators -/

private theorem mtSep_eq_of_equiv {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra} (h : P ⊣⊢ Q) : P = Q := by
  cases P; cases Q; congr; funext n x; exact propext ⟨fun hx => h.1 n x hx, fun hx => h.2 n x hx⟩
private theorem mtSep_assoc {Extra : Nat → Iris.GFunctor} (P Q R : MtIPropFor Extra) :
    iprop((P ∗ Q) ∗ R) = iprop(P ∗ Q ∗ R) := mtSep_eq_of_equiv Iris.BI.sep_assoc
private theorem mtSep_comm {Extra : Nat → Iris.GFunctor} (P Q : MtIPropFor Extra) :
    iprop(P ∗ Q) = iprop(Q ∗ P) := mtSep_eq_of_equiv Iris.BI.sep_comm
local instance {Extra : Nat → Iris.GFunctor} : Std.Associative (BIBase.sep (PROP := MtIPropFor Extra)) := ⟨mtSep_assoc⟩
local instance {Extra : Nat → Iris.GFunctor} : Std.Commutative (BIBase.sep (PROP := MtIPropFor Extra)) := ⟨mtSep_comm⟩

private theorem entails_ac {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra} (h : P = Q) : P ⊢ Q := h ▸ .rfl
private theorem monoL {Extra : Nat → Iris.GFunctor} {P P' Q : MtIPropFor Extra} (h : P ⊢ P') : iprop(P ∗ Q) ⊢ iprop(P' ∗ Q) := sep_mono h .rfl
private theorem monoR {Extra : Nat → Iris.GFunctor} {P Q Q' : MtIPropFor Extra} (h : Q ⊢ Q') : iprop(P ∗ Q) ⊢ iprop(P ∗ Q') := sep_mono .rfl h
private theorem dupPersL {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra} [Iris.BI.Persistent P] :
    iprop(P ∗ Q) ⊢ iprop(P ∗ P ∗ Q) := (monoL (Iris.BI.persistent_sep_dup (P := P)).mp).trans (entails_ac (mtSep_assoc P P Q))
private theorem pureElimL {Extra : Nat → Iris.GFunctor} {φ : Prop} {P Q : MtIPropFor Extra} (h : φ → (P ⊢ Q)) :
    iprop(⌜φ⌝ ∗ P) ⊢ Q := (and_intro sep_elim_left sep_elim_right).trans (Iris.BI.pure_elim_left h)
private theorem existsElimL {Extra : Nat → Iris.GFunctor} {α : Type} {Φ : α → MtIPropFor Extra}
    {P Q : MtIPropFor Extra} (h : ∀ x, iprop(Φ x ∗ P) ⊢ Q) : iprop((∃ x, Φ x) ∗ P) ⊢ Q := sep_exists_right.mp.trans (exists_elim h)

private theorem ghostHalf_agree_keep {Extra : Nat → Iris.GFunctor} [InConstG Extra (GhostVarUR (BitVec 32))]
    {γ : GName} {a1 a2 : BitVec 32} {R Q : MtIPropFor Extra}
    (h : a1 = a2 → iprop(ghostHalf (Extra := Extra) γ a1 ∗ ghostHalf γ a2 ∗ R) ⊢ Q) :
    iprop(ghostHalf (Extra := Extra) γ a1 ∗ ghostHalf γ a2 ∗ R) ⊢ Q :=
  ((and_intro ((entails_ac (Q := iprop((ghostHalf γ a1 ∗ ghostHalf γ a2) ∗ R)) (by ac_rfl)).trans
    (sep_elim_left.trans (ghostHalf_agree γ a1 a2))) .rfl).trans Iris.BI.persistent_and_sep_mp).trans (pureElimL h)

private abbrev BitsetExampleExtra : Nat → Iris.GFunctor :=
  consExtra (MonoSetUR Nat) (consExtra (AuthSetUR Nat)
    (consExtra (OneShotUR Unit) (consExtra ExclTokUR (consExtra (GhostVarUR (BitVec 32)) emptyExtra))))
private def nsMono  : AtomSep.MtIris.Namespace := nsChild nsRoot 0
private def nsAlloc : AtomSep.MtIris.Namespace := nsChild nsRoot 1
private def nsLatch : AtomSep.MtIris.Namespace := nsChild nsRoot 2

private def monoBitPayload {Extra : Nat → Iris.GFunctor} (i : Nat) : MtIPropFor Extra :=
  if i = 3 then ptsTo32 bitsetMonoPayloadAddr (.own 1) 42#32 else iprop(emp)
private def allocBitPayload {Extra : Nat → Iris.GFunctor} [InConstG Extra (GhostVarUR (BitVec 32))]
    (γslot : GName) (i : Nat) : MtIPropFor Extra :=
  if i = 5 then iprop(∃ v : BitVec 32, ptsTo32 bitsetAllocSlotAddr (.own 1) v ∗ ghostHalf γslot v) else iprop(emp)
private def latchPayload {Extra : Nat → Iris.GFunctor} [InConstG Extra (MonoSetUR Nat)] [InConstG Extra (GhostVarUR (BitVec 32))]
    (γm γslot : GName) : MtIPropFor Extra := iprop(bitSet γm 3 ∗ ghostHalf γslot 20#32)

private def bitsetCodeEnv {Extra : Nat → Iris.GFunctor} : List (BitVec 64 × List (BitVec 32)) → MtIPropFor Extra
  | [] => iprop(emp)
  | (base, ws) :: rest => iprop(codeWords base ws ∗ bitsetCodeEnv rest)
private instance {Extra : Nat → Iris.GFunctor} (segs : List (BitVec 64 × List (BitVec 32))) :
    Iris.BI.Persistent (bitsetCodeEnv (Extra := Extra) segs) := by
  induction segs with | nil => unfold bitsetCodeEnv; infer_instance | cons _ _ _ => unfold bitsetCodeEnv; exact inferInstance
private def bitsetEnv {Extra : Nat → Iris.GFunctor} : MtIPropFor Extra := iprop(bitsetCodeEnv bitsetCodeWordSegs ∗ erasedTrace)
private instance {Extra : Nat → Iris.GFunctor} : Iris.BI.Persistent (bitsetEnv (Extra := Extra)) := by unfold bitsetEnv; infer_instance

private def bitsetHandles {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (MonoSetUR Nat)] [InConstG Extra (AuthSetUR Nat)] [InConstG Extra (OneShotUR Unit)]
    [InConstG Extra ExclTokUR] [InConstG Extra (GhostVarUR (BitVec 32))] (γm γa γslot : GName) (γl : LatchHandle) : MtIPropFor Extra :=
  iprop(isMonoBitset nsMono γm bitsetMonoAddr 1 monoBitPayload ∗
    isAllocBitset nsAlloc γa bitsetAllocAddr 1 (allocBitPayload γslot) ∗ isFutexLatch nsLatch γl bitsetLatchAddr (latchPayload γm γslot))
private instance {Extra : Nat → Iris.GFunctor} [InConstG Extra (MonoSetUR Nat)] [InConstG Extra (AuthSetUR Nat)]
    [InConstG Extra (OneShotUR Unit)] [InConstG Extra ExclTokUR] [InConstG Extra (GhostVarUR (BitVec 32))]
    (γm γa γslot : GName) (γl : LatchHandle) : Iris.BI.Persistent (bitsetHandles (Extra := Extra) γm γa γslot γl) := by
  unfold bitsetHandles; infer_instance

private def bitsetCloneRes {Extra : Nat → Iris.GFunctor} : MtIPropFor Extra :=
  iprop(tpidrOwnAt mainTid .discard 0#64 ∗ ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗ ownMtFrag (atTid mainTid (fragSigMask 0#64)))
private def bitsetExitRes {Extra : Nat → Iris.GFunctor} (entries : FsPath → Option FsEntry) : MtIPropFor Extra :=
  iprop(ownMtFrag (atTid mainTid (fragStdout [])) ∗ ownMtFrag (atTid mainTid (fragStderr [])) ∗ ownMtFrag (atTid mainTid (fragFsEntries (.own 1) entries)))

private theorem bigSepFin_emp {Extra : Nat → Iris.GFunctor} (n : Nat) :
    (iprop(emp) : MtIPropFor Extra) ⊢ bigSepFin n (fun _ => iprop(emp)) := by
  induction n with | zero => simp only [bigSepFin_zero]; exact .rfl | succ k ih => simp only [bigSepFin_succ]; exact emp_sep.mpr.trans (sep_mono .rfl ih)
private theorem bigSepFin_singleton {Extra : Nat → Iris.GFunctor} {n k : Nat} (hk : k < n) (R : MtIPropFor Extra) :
    R ⊢ bigSepFin n (fun i => if i.val = k then R else iprop(emp)) := by
  induction n generalizing k with | zero => omega | succ m ih =>
    simp only [bigSepFin_succ]
    cases k with
    | zero => simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero]; exact sep_emp.mpr.trans (sep_mono .rfl (bigSepFin_emp m))
    | succ k' => simp only [Fin.val_zero, Nat.zero_ne_add_one, ↓reduceIte, Fin.val_succ, Nat.add_right_cancel_iff]; exact emp_sep.mpr.trans (sep_mono .rfl (ih (by omega)))

private theorem bitmapWords_one_of_ptsTo64 {Extra : Nat → Iris.GFunctor} (base w : BitVec 64) :
    ptsTo64 (Extra := Extra) base (.own 1) w ⊢ bitmapWords base 1 (fun _ => w) := by
  rw [bitmapWords_eq]
  simp only [bigSepFin_succ, bigSepFin_zero, Fin.val_zero, Nat.mul_zero, BitVec.add_zero]
  exact sep_emp.mpr

/-! ### 3. Code-Word Lookup, Instruction Stepping, & Pure-Step Lemmas -/

private theorem bitsetCodeEnv_mem {Extra : Nat → Iris.GFunctor}
    {segs : List (BitVec 64 × List (BitVec 32))} {base : BitVec 64} {ws : List (BitVec 32)}
    (hmem : (base, ws) ∈ segs) : bitsetCodeEnv (Extra := Extra) segs ⊢ codeWords base ws := by
  induction segs with | nil => cases hmem | cons hd rest ih =>
    rcases List.mem_cons.mp hmem with rfl | hr
    · exact sep_elim_left
    · exact sep_elim_right.trans (ih hr)

private theorem bitsetEnv_seg {Extra : Nat → Iris.GFunctor} (base : BitVec 64) (ws : List (BitVec 32))
    (hmem : (base, ws) ∈ bitsetCodeWordSegs := by decide) :
    bitsetEnv (Extra := Extra) ⊢ iprop(codeWords base ws ∗ erasedTrace) := sep_mono (bitsetCodeEnv_mem hmem) .rfl

private theorem env_call_dup {Extra : Nat → Iris.GFunctor} (fnPc : BitVec 64) (fnWords : List (BitVec 32))
    {P R Q : MtIPropFor Extra} (hcont : iprop(bitsetEnv ∗ R) ⊢ Q)
    (hfn : (fnPc, fnWords) ∈ bitsetCodeWordSegs := by decide) :
    iprop(bitsetEnv (Extra := Extra) ∗ P ∗ R) ⊢ iprop(codeWords fnPc fnWords ∗ erasedTrace ∗ P ∗ Q) :=
  ((monoL ((Iris.BI.persistent_sep_dup (P := bitsetEnv)).mp.trans (monoL (bitsetEnv_seg fnPc fnWords hfn)))).trans
    (entails_ac (Q := iprop((codeWords fnPc fnWords ∗ erasedTrace ∗ P) ∗ (bitsetEnv ∗ R))) (by ac_rfl))).trans
    ((monoR hcont).trans (entails_ac (by ac_rfl)))

private theorem allocBitPayload_open {Extra : Nat → Iris.GFunctor} [InConstG Extra (GhostVarUR (BitVec 32))]
    {γslot : GName} {v0 : BitVec 32} {R Q : MtIPropFor Extra}
    (h : iprop(ptsTo32 (Extra := Extra) bitsetAllocSlotAddr (.own 1) v0 ∗ ghostHalf γslot v0 ∗ ghostHalf γslot v0 ∗ R) ⊢ Q) :
    iprop(allocBitPayload (Extra := Extra) γslot 5 ∗ ghostHalf γslot v0 ∗ R) ⊢ Q := by
  dsimp only [allocBitPayload]; simp only [↓reduceIte]
  refine existsElimL fun v => (entails_ac (Q := iprop(ghostHalf γslot v ∗ ghostHalf γslot v0 ∗
    ptsTo32 bitsetAllocSlotAddr (.own 1) v ∗ R)) (by ac_rfl)).trans (ghostHalf_agree_keep fun hv => ?_)
  subst hv; exact (entails_ac (by ac_rfl)).trans h

private theorem bitsetEnv_main_word {Extra : Nat → Iris.GFunctor} {pc : BitVec 64} (i : Nat)
    (hi : i < bitsetMainWords.length := by decide) (haddr : pc = bitsetMainAddr + BitVec.ofNat 64 (4 * i) := by decide) :
    bitsetEnv (Extra := Extra) ⊢ iprop(codeWord pc (bitsetMainWords[i]'hi) ∗ erasedTrace) :=
  (bitsetEnv_seg bitsetMainAddr bitsetMainWords).trans (sep_mono (codeWords_lookup i (by simp [hi]) haddr) .rfl)
private theorem bitsetEnv_worker_word {Extra : Nat → Iris.GFunctor} {pc : BitVec 64} (i : Nat)
    (hi : i < bitsetWorkerWords.length := by decide) (haddr : pc = bitsetWorkerAddr + BitVec.ofNat 64 (4 * i) := by decide) :
    bitsetEnv (Extra := Extra) ⊢ iprop(codeWord pc (bitsetWorkerWords[i]'hi) ∗ erasedTrace) :=
  (bitsetEnv_seg bitsetWorkerAddr bitsetWorkerWords).trans (sep_mono (codeWords_lookup i (by simp [hi]) haddr) .rfl)
private theorem bitsetEnv_fail_word {Extra : Nat → Iris.GFunctor} {pc : BitVec 64} (i : Nat)
    (hi : i < bitsetFailWords.length := by decide) (haddr : pc = bitsetFailAddr + BitVec.ofNat 64 (4 * i) := by decide) :
    bitsetEnv (Extra := Extra) ⊢ iprop(codeWord pc (bitsetFailWords[i]'hi) ∗ erasedTrace) :=
  (bitsetEnv_seg bitsetFailAddr bitsetFailWords).trans (sep_mono (codeWords_lookup i (by simp [hi]) haddr) .rfl)

private theorem step_env_pure {Extra : Nat → Iris.GFunctor} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {pc pc' : BitVec 64} {w : BitVec 32} {rb rb' : MachineRegs} {R : MtIPropFor Extra}
    (hcode : bitsetEnv (Extra := Extra) ⊢ iprop(codeWord pc w ∗ erasedTrace))
    (heval : evalPureWord? pc w rb = some (pc', rb')) (halign : pc.toNat % 4 = 0 := by decide)
    (hcont : iprop(bitsetEnv ∗ regsOwnAt tid rb' ∗ R) ⊢ wpStop Program.pureMem stop tid ⊤ pc') :
    iprop(bitsetEnv (Extra := Extra) ∗ regsOwnAt tid rb ∗ R) ⊢ wpStop Program.pureMem stop tid ⊤ pc := by
  rw [← wpModeStop_div] at hcont ⊢
  exact wpModeStop_step_run (R := iprop(bitsetEnv ∗ R)) (wpOneStep_evalPureWord halign heval)
    (dupPersL.trans ((monoL hcode).trans (entails_ac (by ac_rfl)))) ((entails_ac (by ac_rfl)).trans hcont)

private theorem step_env_ldr32 {Extra : Nat → Iris.GFunctor} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {pc ea off : BitVec 64} {w v : BitVec 32} {rn rt : Reg} {dq : Iris.DFrac} {rb : MachineRegs} {R : MtIPropFor Extra}
    (hcode : bitsetEnv (Extra := Extra) ⊢ iprop(codeWord pc w ∗ erasedTrace))
    (hdec : Arm64.decode w = some (.ldr .W32 .W32 false rt (.Offset rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + off = ea) (halign : pc.toNat % 4 = 0 := by decide)
    (hcont : iprop(bitsetEnv ∗ regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) ∗ ptsTo32 ea dq v ∗ R) ⊢
      wpStop Program.pureMem stop tid ⊤ (pc + 4#64)) :
    iprop(bitsetEnv (Extra := Extra) ∗ regsOwnAt tid rb ∗ ptsTo32 ea dq v ∗ R) ⊢ wpStop Program.pureMem stop tid ⊤ pc := by
  rw [← wpModeStop_div] at hcont ⊢
  exact wpModeStop_step_run (R := iprop(bitsetEnv ∗ R)) (wpOneStep_ldr32 halign hdec hrn hea)
    (dupPersL.trans ((monoL hcode).trans (entails_ac (by ac_rfl)))) ((entails_ac (by ac_rfl)).trans hcont)

private theorem step_env_str32 {Extra : Nat → Iris.GFunctor} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {pc ea off : BitVec 64} {w old : BitVec 32} {rn rt : Reg} {rb : MachineRegs} {r : ExclRes} {R : MtIPropFor Extra}
    (hcode : bitsetEnv (Extra := Extra) ⊢ iprop(codeWord pc w ∗ erasedTrace))
    (hdec : Arm64.decode w = some (.str .W32 rt (.Offset rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + off = ea) (halign : pc.toNat % 4 = 0 := by decide)
    (hcont : iprop(bitsetEnv ∗ regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) ((rb.readReg64 rt).truncate 32) ∗ exclMonAt tid none ∗ R) ⊢
      wpStop Program.pureMem stop tid ⊤ (pc + 4#64)) :
    iprop(bitsetEnv (Extra := Extra) ∗ regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) old ∗ exclMonAt tid r ∗ R) ⊢
      wpStop Program.pureMem stop tid ⊤ pc := by
  rw [← wpModeStop_div] at hcont ⊢
  exact wpModeStop_step_run (R := iprop(bitsetEnv ∗ R)) (wpOneStep_str32 (old := old) (r := r) halign hdec hrn hea)
    (dupPersL.trans ((monoL hcode).trans (entails_ac (by ac_rfl)))) ((entails_ac (by ac_rfl)).trans hcont)

private theorem eval_movz_of_dec {pc : BitVec 64} {word : BitVec 32} {w : RegWidth} {rd : Reg} {imm16 : BitVec 16} (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.moveWide w .MOVZ rd imm16 0)) :
    evalPureWord? pc word rb = some (pc + 4#64, rb.writeReg w rd (imm16.zeroExtend 64)) := by
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure]
private theorem eval_movk_x0_1_16 (pc : BitVec 64) (rb : MachineRegs) (hx0 : rb.x0 = 0x0f00#64) :
    evalPureWord? pc 0xf2a00020#32 rb = some (pc + 4#64, rb.writeReg .W64 .x0 0x10f00#64) := by
  have hdec : Arm64.decode 0xf2a00020#32 = some (.moveWide .W64 .MOVK .x0 1#16 16) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr, hx0]
private theorem eval_mov_x0_x20 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1403e0#32 rb = some (pc + 4#64, rb.writeReg .W64 .x0 rb.x20) := by
  have hdec : Arm64.decode 0xaa1403e0#32 = some (.logicalShift .W64 .ORR .x0 .xzr .x20 .LSL 0) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure, applyOptPState, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr, shiftVal, shift64]
private theorem eval_mov_w0_w19 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x2a1303e0#32 rb = some (pc + 4#64, rb.writeReg .W32 .x0 ((rb.x19.truncate 32).zeroExtend 64)) := by
  have hdec : Arm64.decode 0x2a1303e0#32 = some (.logicalShift .W32 .ORR .x0 .xzr .x19 .LSL 0) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure, applyOptPState, MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64, MachineRegs.readGpr, shiftVal, shift32]
private theorem eval_add_x0_x20_of_dec {pc : BitVec 64} {word : BitVec 32} {imm12 : BitVec 12} (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.addSubImm .W64 .ADD .x0 .x20 imm12 false)) :
    evalPureWord? pc word rb = some (pc + 4#64, rb.writeReg .W64 .x0 (rb.x20 + imm12.zeroExtend 64)) := by
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, evalAddSubNoCarry, applyOptPState, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr]
private theorem eval_add_w19_22 (pc : BitVec 64) (rb : MachineRegs) (hx19 : rb.x19 = 20#64) :
    evalPureWord? pc 0x11005a73#32 rb = some (pc + 4#64, rb.writeReg .W32 .x19 42#64) := by
  have hdec : Arm64.decode 0x11005a73#32 = some (.addSubImm .W32 .ADD .x19 .x19 22#12 false) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, evalAddSubNoCarry, applyOptPState, MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64, MachineRegs.readGpr, hx19]
private theorem eval_cbz_x0_taken {pc off : BitVec 64} {word : BitVec 32} (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.cbz .W64 false .x0 off)) (hx0 : rb.x0 = 0#64) : evalPureWord? pc word rb = some (pc + off, rb) := by
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr, hx0]
private theorem eval_cbz_x0_notTaken {pc off : BitVec 64} {word : BitVec 32} (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.cbz .W64 false .x0 off)) (hx0 : rb.x0 ≠ 0#64) : evalPureWord? pc word rb = some (pc + 4#64, rb) := by
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr, hx0]
private theorem eval_cbnz_x0_notTaken {pc off : BitVec 64} {word : BitVec 32} (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.cbz .W64 true .x0 off)) (hx0 : rb.x0 = 0#64) : evalPureWord? pc word rb = some (pc + 4#64, rb) := by
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr, hx0]
private theorem eval_cbnz_x0_taken {pc off : BitVec 64} {word : BitVec 32} (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.cbz .W64 true .x0 off)) (hx0 : rb.x0 ≠ 0#64) : evalPureWord? pc word rb = some (pc + off, rb) := by
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr, hx0]
private theorem eval_tbnz_x0_63_notTaken (rb : MachineRegs) (hx0 : rb.x0[63] = false) :
    evalPureWord? (bitsetMainAddr + 36#64) 0xb7f80ee0#32 rb = some (bitsetMainAddr + 40#64, rb) := by
  have hdec : Arm64.decode 0xb7f80ee0#32 = some (.tbz .W64 true .x0 63 0x1dc#64) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr, hx0, bitsetMainAddr]
private theorem eval_tbnz_x0_63_taken (rb : MachineRegs) (herr : rb.x0 = -Arm64.EAGAIN ∨ rb.x0 = -ENOMEM) :
    evalPureWord? (bitsetMainAddr + 36#64) 0xb7f80ee0#32 rb = some (bitsetFailAddr, rb) := by
  have hdec : Arm64.decode 0xb7f80ee0#32 = some (.tbz .W64 true .x0 63 0x1dc#64) := by decide
  have hbit : rb.x0.getLsbD 63 = true := by rcases herr with h | h <;> rw [h] <;> decide
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr, hbit, bitsetMainAddr, bitsetFailAddr]
private theorem eval_bl_of_dec {pc target off : BitVec 64} {word : BitVec 32} (rb : MachineRegs)
    (hdec : Arm64.decode word = some (.bl off)) (htgt : pc + off = target) :
    evalPureWord? pc word rb = some (target, rb.writeReg .W64 .x30 (pc + 4#64)) := by
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?, htgt, MachineRegs.writeReg, Reg.lr]

/-! ### 4. Reusable Concurrent Block Proofs (`MonoBitset` Race, `AllocBitset` Acquire & Clear) -/

/-- Shared 6-instruction `MonoBitset` bit-3 race block (Main at `0x10028` and Worker at `0x10100`). -/
private theorem monoBitsetRace_wp {Extra : Nat → Iris.GFunctor} [InConstG Extra (MonoSetUR Nat)]
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {pc : BitVec 64} {blWord : BitVec 32} {off : BitVec 64}
    {γm : GName} {rb : MachineRegs} {r : ExclRes} {R : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0) (hx20 : rb.x20 = bitsetMonoAddr)
    (hw0 : bitsetEnv (Extra := Extra) ⊢ iprop(codeWord pc 0xaa1403e0#32 ∗ erasedTrace))
    (hw1 : bitsetEnv (Extra := Extra) ⊢ iprop(codeWord (pc + 4#64) 0xd2800061#32 ∗ erasedTrace))
    (hw2 : bitsetEnv (Extra := Extra) ⊢ iprop(codeWord (pc + 8#64) blWord ∗ erasedTrace))
    (hdec_bl : Arm64.decode blWord = some (.bl off)) (htgt_bl : (pc + 8#64) + off = bitsetSetByteLseAddr)
    (hw3 : bitsetEnv (Extra := Extra) ⊢ iprop(codeWord (pc + 12#64) 0xb5000060#32 ∗ erasedTrace))
    (hw4 : bitsetEnv (Extra := Extra) ⊢ iprop(codeWord (pc + 16#64) 0xb9401293#32 ∗ erasedTrace))
    (hw5 : bitsetEnv (Extra := Extra) ⊢ iprop(codeWord (pc + 20#64) 0xb900129f#32 ∗ erasedTrace))
    (hcont : ∀ rb' : MachineRegs, rb'.x20 = bitsetMonoAddr →
      iprop(bitsetEnv ∗ isMonoBitset nsMono γm bitsetMonoAddr 1 monoBitPayload ∗
        regsOwnAt tid rb' ∗ exclMonAt tid none ∗ bitSet γm 3 ∗ R) ⊢ wpStop Program.pureMem stop tid ⊤ (pc + 24#64)) :
    iprop(bitsetEnv (Extra := Extra) ∗ isMonoBitset nsMono γm bitsetMonoAddr 1 monoBitPayload ∗
      regsOwnAt tid rb ∗ exclMonAt tid r ∗ R) ⊢ wpStop Program.pureMem stop tid ⊤ pc := by
  let M := isMonoBitset (Extra := Extra) nsMono γm bitsetMonoAddr 1 monoBitPayload
  refine (entails_ac (Q := iprop(bitsetEnv ∗ regsOwnAt tid rb ∗ M ∗ exclMonAt tid r ∗ R)) (by dsimp only [M]; ac_rfl)).trans ?_
  refine step_env_pure hw0 (eval_mov_x0_x20 pc rb) halign ?_
  let rb1 := rb.writeReg .W64 .x0 rb.x20
  refine step_env_pure hw1 (eval_movz_of_dec (w := .W64) (rd := .x1) (imm16 := 3#16) rb1 (by decide)) (mod4_add halign (by decide)) ?_
  let rb2 := rb1.writeReg .W64 .x1 ((3#16).zeroExtend 64)
  refine wpStop_congr_pc (by bv_omega : (pc + 4#64) + 4#64 = pc + 8#64) ?_
  refine step_env_pure hw2 (eval_bl_of_dec rb2 hdec_bl htgt_bl) (mod4_add halign (by decide)) ?_
  let rb3 := rb2.writeReg .W64 .x30 ((pc + 8#64) + 4#64)
  have hrb3_x0 : rb3.x0 = bitsetMonoAddr := by simp [rb3, rb2, rb1, hx20, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
  have hrb3_x1 : rb3.x1 = 3#64 := by simp [rb3, rb2, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
  have hrb3_x20 : rb3.x20 = bitsetMonoAddr := by simp [rb3, rb2, rb1, hx20, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
  have hrb3_x30 : rb3.x30 = pc + 12#64 := by simp [rb3, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]; bv_omega
  have hcall' := monoBitset_set_byte_lse (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (tid := tid) (N := nsMono) (E := ⊤) (γ := γm) (base := bitsetMonoAddr) (fnPc := bitsetSetByteLseAddr)
    (idx := 3#64) (nWords := 1) (P := monoBitPayload) (rb := rb3) (r := r)
    (by decide) (Namespace.sub_top nsMono) hrb3_x0 hrb3_x1 (by decide)
  have hcont_call : iprop(bitsetEnv ∗ M ∗ R) ⊢
      iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb3 rb'⌝ -∗ ⌜rb'.x0 = 0#64 ∨ rb'.x0 = 1#64⌝ -∗
        regsOwnAt tid rb' -∗ exclMonAt tid none -∗ bitSet γm 3 -∗
        (if rb'.x0 = 0#64 then monoBitPayload 3 else emp) -∗ wpStop Program.pureMem stop tid ⊤ rb3.x30) := by
    refine forall_intro fun rb' => wand_intro_left (pureElimL fun hcal =>
      wand_intro_left (pureElimL fun h01 => wand_intro (wand_intro (wand_intro (wand_intro ?_)))))
    have hx20' : rb'.x20 = bitsetMonoAddr := by rw [hcal.x20_eq, hrb3_x20]
    refine wpStop_congr_pc hrb3_x30 ?_
    rcases h01 with hx0 | hx0
    · simp only [hx0, ↓reduceIte, monoBitPayload]
      refine (entails_ac (Q := iprop(bitsetEnv ∗ regsOwnAt tid rb' ∗ ptsTo32 bitsetMonoPayloadAddr (.own 1) 42#32 ∗
        exclMonAt tid none ∗ bitSet γm 3 ∗ M ∗ R)) (by ac_rfl)).trans ?_
      refine step_env_pure hw3 (eval_cbnz_x0_notTaken (word := 0xb5000060#32) (off := 12#64) rb' (by decide) hx0) (mod4_add halign (by decide)) ?_
      refine wpStop_congr_pc (by bv_omega : (pc + 12#64) + 4#64 = pc + 16#64) ?_
      refine step_env_ldr32 (rb := rb') (ea := bitsetMonoPayloadAddr) hw4 (by decide : Arm64.decode 0xb9401293#32 = some (.ldr .W32 .W32 false .x19 (.Offset .x20 16#64))) (by decide) (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx20', bitsetMonoAddr, bitsetMonoPayloadAddr]) (mod4_add halign (by decide)) ?_
      let rb4 := rb'.writeReg .W32 .x19 ((42#32).zeroExtend 64)
      refine wpStop_congr_pc (by bv_omega : (pc + 16#64) + 4#64 = pc + 20#64) ?_
      have hx20_4 : rb4.x20 = bitsetMonoAddr := by simp [rb4, hx20', MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
      refine step_env_str32 (rb := rb4) (ea := bitsetMonoPayloadAddr) hw5 (by decide : Arm64.decode 0xb900129f#32 = some (.str .W32 .xzr (.Offset .x20 16#64))) (by decide) (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx20_4, bitsetMonoAddr, bitsetMonoPayloadAddr]) (mod4_add halign (by decide)) ?_
      refine wpStop_congr_pc (by bv_omega : (pc + 20#64) + 4#64 = pc + 24#64) ?_
      exact ((entails_ac (Q := iprop((bitsetEnv ∗ M ∗ regsOwnAt tid rb4 ∗ exclMonAt tid none ∗ bitSet γm 3 ∗ R) ∗ ptsTo32 bitsetMonoPayloadAddr (.own 1) _)) (by ac_rfl)).trans sep_elim_left).trans (hcont rb4 hx20_4)
    · have hne0 : rb'.x0 ≠ 0#64 := by rw [hx0]; decide
      simp only [hne0, ↓reduceIte]
      refine (entails_ac (Q := iprop(bitsetEnv ∗ regsOwnAt tid rb' ∗ exclMonAt tid none ∗ bitSet γm 3 ∗ M ∗ R ∗ emp)) (by ac_rfl)).trans ?_
      refine step_env_pure hw3 (eval_cbnz_x0_taken (word := 0xb5000060#32) (off := 12#64) rb' (by decide) hne0) (mod4_add halign (by decide)) ?_
      refine wpStop_congr_pc (by bv_omega : (pc + 12#64) + 12#64 = pc + 24#64) ?_
      exact ((entails_ac (Q := iprop((bitsetEnv ∗ M ∗ regsOwnAt tid rb' ∗ exclMonAt tid none ∗ bitSet γm 3 ∗ R) ∗ emp)) (by ac_rfl)).trans sep_elim_left).trans (hcont rb' hx20')
  simp only [(by decide : (3#64).toNat = 3)] at hcall'
  refine ((entails_ac (Q := iprop(M ∗ bitsetEnv ∗ regsOwnAt tid rb3 ∗ exclMonAt tid r ∗ R)) (by dsimp only [M, rb3]; ac_rfl)).trans
    (monoL (Iris.BI.persistent_sep_dup (P := M)).mp)).trans ?_
  exact ((entails_ac (Q := iprop(bitsetEnv ∗ (M ∗ regsOwnAt tid rb3 ∗ exclMonAt tid r) ∗ (M ∗ R))) (by ac_rfl)).trans
    (env_call_dup bitsetSetByteLseAddr bitsetSetByteLseWords hcont_call)).trans ((entails_ac (by dsimp only [M]; ac_rfl)).trans hcall')

/-- Shared 4-instruction `AllocBitset` bit-5 acquire retry loop (Worker at `0x10118`, Main at `0x10054`). -/
private theorem allocBitsetAcquire_wp {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (AuthSetUR Nat)] [InConstG Extra (GhostVarUR (BitVec 32))]
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {pc : BitVec 64} {blWord : BitVec 32} {off : BitVec 64}
    {γa γslot : GName} {rb : MachineRegs} {r : ExclRes} {R : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0) (hx20 : rb.x20 = bitsetMonoAddr)
    (hw0 : bitsetEnv (Extra := Extra) ⊢ iprop(codeWord pc 0x91002280#32 ∗ erasedTrace))
    (hw1 : bitsetEnv (Extra := Extra) ⊢ iprop(codeWord (pc + 4#64) 0xd28000a1#32 ∗ erasedTrace))
    (hw2 : bitsetEnv (Extra := Extra) ⊢ iprop(codeWord (pc + 8#64) blWord ∗ erasedTrace))
    (hdec_bl : Arm64.decode blWord = some (.bl off)) (htgt_bl : (pc + 8#64) + off = bitsetSetWordLseAddr)
    (hw3 : bitsetEnv (Extra := Extra) ⊢ iprop(codeWord (pc + 12#64) 0xb5ffffa0#32 ∗ erasedTrace))
    (hcont : ∀ rb' : MachineRegs, rb'.x20 = bitsetMonoAddr →
      iprop(bitsetEnv ∗ isAllocBitset nsAlloc γa bitsetAllocAddr 1 (allocBitPayload γslot) ∗
        regsOwnAt tid rb' ∗ exclMonAt tid none ∗ bitClearTok γa 5 ∗ allocBitPayload γslot 5 ∗ R) ⊢
        wpStop Program.pureMem stop tid ⊤ (pc + 16#64)) :
    iprop(bitsetEnv (Extra := Extra) ∗ isAllocBitset nsAlloc γa bitsetAllocAddr 1 (allocBitPayload γslot) ∗
      regsOwnAt tid rb ∗ exclMonAt tid r ∗ R) ⊢ wpStop Program.pureMem stop tid ⊤ pc := by
  let A := isAllocBitset (Extra := Extra) nsAlloc γa bitsetAllocAddr 1 (allocBitPayload γslot)
  let Inv : MtIPropFor Extra :=
    iprop(∀ (rb0 : MachineRegs) (r0 : ExclRes), ⌜rb0.x20 = bitsetMonoAddr⌝ -∗
      (bitsetEnv ∗ A ∗ regsOwnAt tid rb0 ∗ exclMonAt tid r0 ∗ R) -∗ wpStop Program.pureMem stop tid ⊤ pc)
  have applyInv : ∀ (rb0 : MachineRegs) (r0 : ExclRes), rb0.x20 = bitsetMonoAddr →
      iprop(Inv ∗ bitsetEnv ∗ A ∗ regsOwnAt tid rb0 ∗ exclMonAt tid r0 ∗ R) ⊢ wpStop Program.pureMem stop tid ⊤ pc := fun rb0 r0 hx =>
    (monoL (((forall_elim (Ψ := fun rb0 => iprop(∀ r0 : ExclRes, ⌜rb0.x20 = bitsetMonoAddr⌝ -∗
      (bitsetEnv ∗ A ∗ regsOwnAt tid rb0 ∗ exclMonAt tid r0 ∗ R) -∗ wpStop Program.pureMem stop tid ⊤ pc)) rb0).trans
      (forall_elim (Ψ := fun r0 => iprop(⌜rb0.x20 = bitsetMonoAddr⌝ -∗
        (bitsetEnv ∗ A ∗ regsOwnAt tid rb0 ∗ exclMonAt tid r0 ∗ R) -∗ wpStop Program.pureMem stop tid ⊤ pc)) r0)).trans
      (emp_sep.mpr.trans ((sep_mono (pure_intro hx) .rfl).trans Iris.BI.wand_elim_right)))).trans
      ((entails_ac (by ac_rfl)).trans (Iris.BI.wand_elim_right (P := iprop(bitsetEnv ∗ A ∗ regsOwnAt tid rb0 ∗ exclMonAt tid r0 ∗ R))))
  have hloeb : (iprop(emp) : MtIPropFor Extra) ⊢ Inv := by
    refine mtU_loeb (forall_intro fun rb0 => forall_intro fun r0 => wand_intro_left (pureElimL fun hx20_0 => wand_intro ?_))
    refine wpStop_step_run_later (L := Inv)
      (wpOneStep_evalPureWord halign (eval_add_x0_x20_of_dec (word := 0x91002280#32) (imm12 := 8#12) rb0 (by decide)))
      (R := iprop(bitsetEnv ∗ A ∗ exclMonAt tid r0 ∗ R))
      (((entails_ac (Q := iprop(bitsetEnv ∗ regsOwnAt tid rb0 ∗ ▷ Inv ∗ A ∗ exclMonAt tid r0 ∗ R)) (by ac_rfl)).trans
        (monoL ((Iris.BI.persistent_sep_dup (P := bitsetEnv)).mp.trans (monoL hw0)))).trans (entails_ac (by ac_rfl))) ?_
    let rb1 := rb0.writeReg .W64 .x0 (rb0.x20 + (8#12).zeroExtend 64)
    refine ((entails_ac (Q := iprop((bitsetEnv ∗ regsOwnAt tid rb1 ∗ Inv ∗ A ∗ exclMonAt tid r0 ∗ R) ∗ (£ 1 : MtIPropFor Extra))) (by ac_rfl)).trans sep_elim_left).trans ?_
    refine step_env_pure hw1 (eval_movz_of_dec (w := .W64) (rd := .x1) (imm16 := 5#16) rb1 (by decide)) (mod4_add halign (by decide)) ?_
    let rb2 := rb1.writeReg .W64 .x1 ((5#16).zeroExtend 64)
    refine wpStop_congr_pc (by bv_omega : (pc + 4#64) + 4#64 = pc + 8#64) ?_
    refine step_env_pure hw2 (eval_bl_of_dec rb2 hdec_bl htgt_bl) (mod4_add halign (by decide)) ?_
    let rb3 := rb2.writeReg .W64 .x30 ((pc + 8#64) + 4#64)
    have hrb3_x0 : rb3.x0 = bitsetAllocAddr := by simp [rb3, rb2, rb1, hx20_0, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, bitsetMonoAddr, bitsetAllocAddr]
    have hrb3_x1 : rb3.x1 = 5#64 := by simp [rb3, rb2, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
    have hrb3_x20 : rb3.x20 = bitsetMonoAddr := by simp [rb3, rb2, rb1, hx20_0, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
    have hrb3_x30 : rb3.x30 = pc + 12#64 := by simp [rb3, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]; bv_omega
    have hcall' := allocBitset_trySet_lse (Extra := Extra) (prog := Program.pureMem) (stop := stop)
      (tid := tid) (N := nsAlloc) (E := ⊤) (γ := γa) (base := bitsetAllocAddr) (fnPc := bitsetSetWordLseAddr)
      (idx := 5#64) (nWords := 1) (P := allocBitPayload γslot) (rb := rb3) (r := r0)
      (by decide) (Namespace.sub_top nsAlloc) hrb3_x0 hrb3_x1 (by decide)
    have hcont_call : iprop(bitsetEnv ∗ A ∗ Inv ∗ R) ⊢
        iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb3 rb'⌝ -∗ ⌜rb'.x0 = 0#64 ∨ rb'.x0 = 1#64⌝ -∗
          regsOwnAt tid rb' -∗ exclMonAt tid none -∗
          (if rb'.x0 = 0#64 then iprop(bitClearTok γa 5 ∗ allocBitPayload γslot 5) else iprop(emp)) -∗
          wpStop Program.pureMem stop tid ⊤ rb3.x30) := by
      refine forall_intro fun rb' => wand_intro_left (pureElimL fun hcal =>
        wand_intro_left (pureElimL fun h01 => wand_intro (wand_intro (wand_intro ?_))))
      have hx20' : rb'.x20 = bitsetMonoAddr := by rw [hcal.x20_eq, hrb3_x20]
      refine wpStop_congr_pc hrb3_x30 ?_
      rcases h01 with hx0 | hx0
      · simp only [hx0, ↓reduceIte]
        refine (entails_ac (Q := iprop(bitsetEnv ∗ regsOwnAt tid rb' ∗ A ∗ exclMonAt tid none ∗ bitClearTok γa 5 ∗ allocBitPayload γslot 5 ∗ R ∗ Inv)) (by ac_rfl)).trans ?_
        refine step_env_pure hw3 (eval_cbnz_x0_notTaken (word := 0xb5ffffa0#32) (off := -12#64) rb' (by decide) hx0) (mod4_add halign (by decide)) ?_
        refine wpStop_congr_pc (by bv_omega : (pc + 12#64) + 4#64 = pc + 16#64) ?_
        exact ((entails_ac (Q := iprop((bitsetEnv ∗ A ∗ regsOwnAt tid rb' ∗ exclMonAt tid none ∗ bitClearTok γa 5 ∗ allocBitPayload γslot 5 ∗ R) ∗ Inv)) (by ac_rfl)).trans sep_elim_left).trans (hcont rb' hx20')
      · have hne0 : rb'.x0 ≠ 0#64 := by rw [hx0]; decide
        simp only [hne0, ↓reduceIte]
        refine (entails_ac (Q := iprop(bitsetEnv ∗ regsOwnAt tid rb' ∗ Inv ∗ A ∗ exclMonAt tid none ∗ R ∗ emp)) (by ac_rfl)).trans ?_
        refine step_env_pure hw3 (eval_cbnz_x0_taken (word := 0xb5ffffa0#32) (off := -12#64) rb' (by decide) hne0) (mod4_add halign (by decide)) ?_
        refine wpStop_congr_pc (by bv_omega : (pc + 12#64) + (-12#64) = pc) ?_
        exact ((entails_ac (Q := iprop((Inv ∗ bitsetEnv ∗ A ∗ regsOwnAt tid rb' ∗ exclMonAt tid none ∗ R) ∗ emp)) (by ac_rfl)).trans sep_elim_left).trans (applyInv rb' none hx20')
    simp only [(by decide : (5#64).toNat = 5)] at hcall'
    refine ((entails_ac (Q := iprop(A ∗ bitsetEnv ∗ regsOwnAt tid rb3 ∗ exclMonAt tid r0 ∗ Inv ∗ R)) (by dsimp only [A, rb3]; ac_rfl)).trans
      (monoL (Iris.BI.persistent_sep_dup (P := A)).mp)).trans ?_
    exact ((entails_ac (Q := iprop(bitsetEnv ∗ (A ∗ regsOwnAt tid rb3 ∗ exclMonAt tid r0) ∗ (A ∗ Inv ∗ R))) (by ac_rfl)).trans
      (env_call_dup bitsetSetWordLseAddr bitsetSetWordLseWords hcont_call)).trans ((entails_ac (by dsimp only [A]; ac_rfl)).trans hcall')
  exact (emp_sep.mpr.trans (monoL hloeb)).trans (applyInv rb r hx20)

/-- Shared 3-instruction `AllocBitset` bit-5 clear call block (LSE `LDCLRAL` in Worker, LL/SC in Main). -/
private theorem allocBitsetClear_wp {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (AuthSetUR Nat)] [InConstG Extra (GhostVarUR (BitVec 32))]
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {pc fnPc : BitVec 64} {fnWords : List (BitVec 32)} {blWord : BitVec 32} {off : BitVec 64}
    {γa γslot : GName} {v : BitVec 32} {rb : MachineRegs} {R : MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0) (hx20 : rb.x20 = bitsetMonoAddr)
    (hfn : (fnPc, fnWords) ∈ bitsetCodeWordSegs)
    (hw0 : bitsetEnv (Extra := Extra) ⊢ iprop(codeWord pc 0x91002280#32 ∗ erasedTrace))
    (hw1 : bitsetEnv (Extra := Extra) ⊢ iprop(codeWord (pc + 4#64) 0xd28000a1#32 ∗ erasedTrace))
    (hw2 : bitsetEnv (Extra := Extra) ⊢ iprop(codeWord (pc + 8#64) blWord ∗ erasedTrace))
    (hdec_bl : Arm64.decode blWord = some (.bl off)) (htgt_bl : (pc + 8#64) + off = fnPc)
    (hspec : ∀ rb' : MachineRegs, rb'.x0 = bitsetAllocAddr → rb'.x1 = 5#64 →
      iprop(codeWords (Extra := Extra) fnPc fnWords ∗
        isAllocBitset nsAlloc γa bitsetAllocAddr 1 (allocBitPayload γslot) ∗ erasedTrace ∗
        regsOwnAt tid rb' ∗ exclMonAt tid none ∗ bitClearTok γa 5 ∗ allocBitPayload γslot 5 ∗
        (∀ rb'' : MachineRegs, ⌜PreservesCalleeRegs rb' rb''⌝ -∗ ⌜rb''.x0 = 1#64⌝ -∗
          regsOwnAt tid rb'' -∗ exclMonAt tid none -∗ wpStop Program.pureMem stop tid ⊤ rb'.x30)) ⊢
        wpStop Program.pureMem stop tid ⊤ fnPc)
    (hcont : ∀ rb' : MachineRegs, rb'.x20 = bitsetMonoAddr → rb'.x19 = rb.x19 →
      iprop(bitsetEnv ∗ regsOwnAt tid rb' ∗ exclMonAt tid none ∗ R) ⊢ wpStop Program.pureMem stop tid ⊤ (pc + 12#64)) :
    iprop(bitsetEnv (Extra := Extra) ∗ isAllocBitset nsAlloc γa bitsetAllocAddr 1 (allocBitPayload γslot) ∗
      regsOwnAt tid rb ∗ exclMonAt tid none ∗ bitClearTok γa 5 ∗
      ptsTo32 bitsetAllocSlotAddr (.own 1) v ∗ ghostHalf γslot v ∗ R) ⊢ wpStop Program.pureMem stop tid ⊤ pc := by
  let A := isAllocBitset (Extra := Extra) nsAlloc γa bitsetAllocAddr 1 (allocBitPayload γslot)
  refine (entails_ac (Q := iprop(bitsetEnv ∗ regsOwnAt tid rb ∗ A ∗ exclMonAt tid none ∗ bitClearTok γa 5 ∗
    ptsTo32 bitsetAllocSlotAddr (.own 1) v ∗ ghostHalf γslot v ∗ R)) (by dsimp only [A]; ac_rfl)).trans ?_
  refine step_env_pure hw0 (eval_add_x0_x20_of_dec (word := 0x91002280#32) (imm12 := 8#12) rb (by decide)) halign ?_
  let rb1 := rb.writeReg .W64 .x0 (rb.x20 + (8#12).zeroExtend 64)
  refine step_env_pure hw1 (eval_movz_of_dec (w := .W64) (rd := .x1) (imm16 := 5#16) rb1 (by decide)) (mod4_add halign (by decide)) ?_
  let rb2 := rb1.writeReg .W64 .x1 ((5#16).zeroExtend 64)
  refine wpStop_congr_pc (by bv_omega : (pc + 4#64) + 4#64 = pc + 8#64) ?_
  refine step_env_pure hw2 (eval_bl_of_dec rb2 hdec_bl htgt_bl) (mod4_add halign (by decide)) ?_
  let rb3 := rb2.writeReg .W64 .x30 ((pc + 8#64) + 4#64)
  have hrb3_x0 : rb3.x0 = bitsetAllocAddr := by simp [rb3, rb2, rb1, hx20, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, bitsetMonoAddr, bitsetAllocAddr]
  have hrb3_x1 : rb3.x1 = 5#64 := by simp [rb3, rb2, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
  have hrb3_x19 : rb3.x19 = rb.x19 := by simp [rb3, rb2, rb1, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
  have hrb3_x20 : rb3.x20 = bitsetMonoAddr := by simp [rb3, rb2, rb1, hx20, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
  have hrb3_x30 : rb3.x30 = pc + 12#64 := by simp [rb3, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]; bv_omega
  have hpack : iprop(ptsTo32 (Extra := Extra) bitsetAllocSlotAddr (.own 1) v ∗ ghostHalf γslot v) ⊢ allocBitPayload γslot 5 := by
    dsimp only [allocBitPayload]; simp only [↓reduceIte]
    exact exists_intro (Ψ := fun x : BitVec 32 => iprop(ptsTo32 bitsetAllocSlotAddr (.own 1) x ∗ ghostHalf γslot x)) v
  have hcont_clr : iprop(bitsetEnv ∗ R) ⊢
      iprop(∀ rb'' : MachineRegs, ⌜PreservesCalleeRegs rb3 rb''⌝ -∗ ⌜rb''.x0 = 1#64⌝ -∗
        regsOwnAt tid rb'' -∗ exclMonAt tid none -∗ wpStop Program.pureMem stop tid ⊤ rb3.x30) :=
    forall_intro fun rb'' => wand_intro_left (pureElimL fun hcal => wand_intro_left (pureElimL fun _ => wand_intro (wand_intro (wpStop_congr_pc hrb3_x30
      ((entails_ac (by ac_rfl)).trans (hcont rb'' (by rw [hcal.x20_eq, hrb3_x20]) (by rw [hcal.x19_eq, hrb3_x19])))))))
  exact ((entails_ac (Q := iprop((ptsTo32 bitsetAllocSlotAddr (.own 1) v ∗ ghostHalf γslot v) ∗
    bitsetEnv ∗ A ∗ regsOwnAt tid rb3 ∗ exclMonAt tid none ∗ bitClearTok γa 5 ∗ R)) (by dsimp only [A, rb3]; ac_rfl)).trans
    ((monoL hpack).trans ((entails_ac (Q := iprop(bitsetEnv ∗ (A ∗ regsOwnAt tid rb3 ∗ exclMonAt tid none ∗
      bitClearTok γa 5 ∗ allocBitPayload γslot 5) ∗ R)) (by ac_rfl)).trans (env_call_dup fnPc fnWords hcont_clr hfn)))).trans
    ((entails_ac (by dsimp only [A]; ac_rfl)).trans (hspec rb3 hrb3_x0 hrb3_x1))

/-! ### 5. Fail-Stub, Worker, & Main Thread Weakest-Precondition Proofs -/

private theorem bitset_fail_wp {Extra : Nat → Iris.GFunctor}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop} {entries : FsPath → Option FsEntry} {rb : MachineRegs}
    (hpost_single : ∀ ms' tr', ms'.shared.fs.entries = entries →
      Φ_exit ms' (.exited { exitCode := 11#64, stdout := [], stderr := [], fs := ms'.shared.fs }) tr') :
    iprop(bitsetEnv (Extra := Extra) ∗ regsOwnAt mainTid rb ∗ singleThread (.own 1) ∗ bitsetExitRes entries) ⊢
      wpStop Program.pureMem (termStop Φ_exit) mainTid ⊤ bitsetFailAddr := by
  refine step_env_pure (bitsetEnv_fail_word 0) (eval_movz_of_dec (w := .W64) (rd := .x0) (imm16 := 11#16) rb (by decide)) (by decide) ?_
  let rb1 := rb.writeReg .W64 .x0 ((11#16).zeroExtend 64)
  refine step_env_pure (bitsetEnv_fail_word 1) (eval_movz_of_dec (w := .W64) (rd := .x8) (imm16 := 94#16) rb1 (by decide)) (by decide) ?_
  let rb2 := rb1.writeReg .W64 .x8 ((94#16).zeroExtend 64)
  refine wpStop_congr_pc (by decide : (bitsetFailAddr + 4#64) + 4#64 = bitsetFailAddr + 8#64) ?_
  have hx0 : rb2.x0 &&& 0xff#64 = 11#64 := by simp [rb2, rb1, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
  exact ((monoL (bitsetEnv_fail_word (pc := bitsetFailAddr + 8#64) 2)).trans (entails_ac (by unfold bitsetExitRes; ac_rfl))).trans
    (wpStop_exit_group_single (Extra := Extra) (prog := Program.pureMem) (Φ_exit := Φ_exit) (tid := mainTid) (E := ⊤)
      (pc := bitsetFailAddr + 8#64) (rb := rb2) (outBytes := []) (errBytes := []) (dq := .own 1) (sdq := .own 1) (entries := entries)
      rfl (by decide) (by simp [rb2, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, SYS_EXIT_GROUP])
      (fun ms' tr' hent => by simpa [hx0] using hpost_single ms' tr' hent))

/-- Worker thread (`2 ≤ childTid`) WP. -/
private theorem bitset_worker_wp {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (MonoSetUR Nat)] [InConstG Extra (AuthSetUR Nat)] [InConstG Extra (OneShotUR Unit)]
    [InConstG Extra ExclTokUR] [InConstG Extra (GhostVarUR (BitVec 32))]
    {stop : MtState → List Arm64.Effect → Prop}
    {childTid : Tid} (hchild : 2 ≤ childTid)
    {γm γa γslot : GName} {γl : LatchHandle} {rb : MachineRegs} (hx20 : rb.x20 = bitsetMonoAddr) :
    iprop(bitsetEnv (Extra := Extra) ∗ bitsetHandles γm γa γslot γl ∗
      regsOwnAt childTid rb ∗ exclMonAt childTid none ∗ latchSignaler γl ∗ ghostHalf γslot 0#32) ⊢
      wpStop Program.pureMem stop childTid ⊤ bitsetWorkerAddr := by
  let M := isMonoBitset (Extra := Extra) nsMono γm bitsetMonoAddr 1 monoBitPayload
  let A := isAllocBitset (Extra := Extra) nsAlloc γa bitsetAllocAddr 1 (allocBitPayload γslot)
  let L := isFutexLatch (Extra := Extra) nsLatch γl bitsetLatchAddr (latchPayload γm γslot)
  refine (entails_ac (Q := iprop(bitsetEnv ∗ M ∗ regsOwnAt childTid rb ∗ exclMonAt childTid none ∗
    A ∗ L ∗ latchSignaler γl ∗ ghostHalf γslot 0#32)) (by dsimp only [M, A, L]; unfold bitsetHandles; ac_rfl)).trans ?_
  refine monoBitsetRace_wp (Extra := Extra) (tid := childTid) (pc := bitsetWorkerAddr) (blWord := 0x9400007e#32)
    (off := 0x1f8#64) (γm := γm) (rb := rb) (r := none) (by decide) hx20
    (bitsetEnv_worker_word 0) (bitsetEnv_worker_word 1) (bitsetEnv_worker_word 2) (by decide) (by decide)
    (bitsetEnv_worker_word 3) (bitsetEnv_worker_word 4) (bitsetEnv_worker_word 5) ?_
  intro rb1 hx20_1
  refine (entails_ac (Q := iprop(bitsetEnv ∗ A ∗ regsOwnAt childTid rb1 ∗ exclMonAt childTid none ∗
    M ∗ bitSet γm 3 ∗ L ∗ latchSignaler γl ∗ ghostHalf γslot 0#32)) (by dsimp only [M, A, L]; ac_rfl)).trans ?_
  refine allocBitsetAcquire_wp (Extra := Extra) (tid := childTid) (pc := bitsetWorkerAddr + 24#64) (blWord := 0x940000f8#32)
    (off := 0x3e0#64) (γa := γa) (γslot := γslot) (rb := rb1) (r := none) (by decide) hx20_1
    (bitsetEnv_worker_word 6) (bitsetEnv_worker_word 7) (bitsetEnv_worker_word 8) (by decide) (by decide)
    (bitsetEnv_worker_word 9) ?_
  intro rb2 hx20_2
  refine wpStop_congr_pc (by decide : (bitsetWorkerAddr + 24#64) + 16#64 = bitsetWorkerAddr + 40#64) ?_
  refine (entails_ac (Q := iprop(allocBitPayload γslot 5 ∗ ghostHalf γslot 0#32 ∗
    bitsetEnv ∗ A ∗ regsOwnAt childTid rb2 ∗ exclMonAt childTid none ∗ bitClearTok γa 5 ∗ M ∗ bitSet γm 3 ∗ L ∗ latchSignaler γl))
    (by dsimp only [M, A, L]; ac_rfl)).trans (allocBitPayload_open ?_)
  refine (entails_ac (Q := iprop(bitsetEnv ∗ regsOwnAt childTid rb2 ∗ ptsTo32 bitsetAllocSlotAddr (.own 1) 0#32 ∗
    exclMonAt childTid none ∗ ghostHalf γslot 0#32 ∗ ghostHalf γslot 0#32 ∗ A ∗ bitClearTok γa 5 ∗ M ∗ bitSet γm 3 ∗ L ∗ latchSignaler γl)) (by ac_rfl)).trans ?_
  refine step_env_pure (bitsetEnv_worker_word 10) (eval_movz_of_dec (w := .W32) (rd := .x1) (imm16 := 20#16) rb2 (by decide)) (by decide) ?_
  let rb3 := rb2.writeReg .W32 .x1 ((20#16).zeroExtend 64)
  have hx20_3 : rb3.x20 = bitsetMonoAddr := by simp [rb3, hx20_2, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
  have hval20 : (rb3.readReg64 .x1).truncate 32 = 20#32 := by simp [rb3, MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
  refine step_env_str32 (rb := rb3) (ea := bitsetAllocSlotAddr) (bitsetEnv_worker_word 11) (by decide : Arm64.decode 0xb9001681#32 = some (.str .W32 .x1 (.Offset .x20 20#64))) (by decide)
    (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx20_3, bitsetMonoAddr, bitsetAllocSlotAddr]) (by decide) ?_
  rw [hval20]
  refine wpStop_bupd_step (ghostHalf_update γslot 0#32 0#32 20#32)
    (entails_ac (Q := iprop((ghostHalf γslot 0#32 ∗ ghostHalf γslot 0#32) ∗ bitsetEnv ∗ regsOwnAt childTid rb3 ∗
      ptsTo32 bitsetAllocSlotAddr (.own 1) 20#32 ∗ exclMonAt childTid none ∗ A ∗ bitClearTok γa 5 ∗ M ∗ bitSet γm 3 ∗ L ∗ latchSignaler γl)) (by ac_rfl)) ?_
  refine wpStop_congr_pc (by decide : (bitsetWorkerAddr + 44#64) + 4#64 = bitsetWorkerAddr + 48#64) ?_
  refine ((entails_ac (Q := iprop((bitsetEnv ∗ A ∗ regsOwnAt childTid rb3 ∗ exclMonAt childTid none ∗ bitClearTok γa 5 ∗
    ptsTo32 bitsetAllocSlotAddr (.own 1) 20#32 ∗ ghostHalf γslot 20#32 ∗ (L ∗ latchSignaler γl ∗ bitSet γm 3 ∗ ghostHalf γslot 20#32)) ∗ M)) (by dsimp only [A]; ac_rfl)).trans sep_elim_left).trans ?_
  refine allocBitsetClear_wp (Extra := Extra) (tid := childTid) (pc := bitsetWorkerAddr + 48#64)
    (fnPc := bitsetClearWordLseAddr) (fnWords := bitsetClearWordLseWords) (blWord := 0x94000132#32) (off := 0x4c8#64)
    (γa := γa) (γslot := γslot) (v := 20#32) (rb := rb3) (by decide) hx20_3 (by decide)
    (bitsetEnv_worker_word 12) (bitsetEnv_worker_word 13) (bitsetEnv_worker_word 14) (by decide) (by decide)
    (fun rb' hx0 hx1 => by
      have h := allocBitset_clear_lse (Extra := Extra) (m := .div) (prog := Program.pureMem) (stop := stop)
        (tid := childTid) (N := nsAlloc) (E := ⊤) (γ := γa) (base := bitsetAllocAddr) (fnPc := bitsetClearWordLseAddr)
        (idx := 5#64) (nWords := 1) (P := allocBitPayload γslot) (rb := rb') (r := none)
        (by decide) (Namespace.sub_top nsAlloc) hx0 hx1 (by decide)
      simpa only [wpModeStop_div, (by decide : (5#64).toNat = 5)] using h) ?_
  intro rb' hx20' _
  refine wpStop_congr_pc (by decide : (bitsetWorkerAddr + 48#64) + 12#64 = bitsetWorkerAddr + 60#64) ?_
  refine (entails_ac (Q := iprop(bitsetEnv ∗ regsOwnAt childTid rb' ∗ L ∗ latchSignaler γl ∗ bitSet γm 3 ∗ ghostHalf γslot 20#32 ∗ exclMonAt childTid none)) (by ac_rfl)).trans ?_
  refine step_env_pure (bitsetEnv_worker_word 15) (eval_add_x0_x20_of_dec (imm12 := 32#12) rb' (by decide)) (by decide) ?_
  let rb7 := rb'.writeReg .W64 .x0 (rb'.x20 + (32#12).zeroExtend 64)
  refine step_env_pure (bitsetEnv_worker_word 16) (eval_bl_of_dec rb7 (word := 0x940001b0#32) (off := 0x6c0#64) (target := bitsetLatchSigAddr) (by decide) (by decide)) (by decide) ?_
  let rb8 := rb7.writeReg .W64 .x30 ((bitsetWorkerAddr + 64#64) + 4#64)
  refine futexLatch_signal_frame_div (Extra := Extra) (prog := Program.pureMem) (stop := stop) (tid := childTid) (N := nsLatch) (E := ⊤) (γ := γl)
    (l := bitsetLatchAddr) (sigPc := bitsetLatchSigAddr) (P := latchPayload γm γslot) (F := bitsetEnv) (rb := rb8) (r := none)
    rfl (by decide) (Namespace.sub_top nsLatch) (by simp [rb8, rb7, hx20', MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, bitsetMonoAddr, bitsetLatchAddr])
    ((monoL ((Iris.BI.persistent_sep_dup (P := bitsetEnv)).mp.trans (monoL (bitsetEnv_seg bitsetLatchSigAddr futexLatchSignalWords)))).trans
      (entails_ac (by dsimp only [L, rb8]; unfold latchPayload; ac_rfl))) fun rb9 _ => ?_
  refine wpStop_congr_pc (by simp [rb8, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]; decide : rb8.x30 = bitsetWorkerAddr + 68#64) ?_
  refine (entails_ac (Q := iprop(bitsetEnv ∗ regsOwnAt childTid rb9 ∗ exclMonAt childTid none)) (by ac_rfl)).trans ?_
  refine step_env_pure (bitsetEnv_worker_word 17) (eval_movz_of_dec (w := .W64) (rd := .x0) (imm16 := 0#16) rb9 (by decide)) (by decide) ?_
  let rb10 := rb9.writeReg .W64 .x0 ((0#16).zeroExtend 64)
  refine step_env_pure (bitsetEnv_worker_word 18) (eval_movz_of_dec (w := .W64) (rd := .x8) (imm16 := 93#16) rb10 (by decide)) (by decide) ?_
  let rb11 := rb10.writeReg .W64 .x8 ((93#16).zeroExtend 64)
  refine wpStop_congr_pc (by decide : ((bitsetWorkerAddr + 68#64) + 4#64) + 4#64 = bitsetWorkerAddr + 76#64) ?_
  exact (((entails_ac (Q := iprop((bitsetEnv ∗ regsOwnAt childTid rb11) ∗ exclMonAt childTid none)) (by ac_rfl)).trans sep_elim_left).trans
    ((monoL (bitsetEnv_worker_word (pc := bitsetWorkerAddr + 76#64) 19)).trans (entails_ac (by ac_rfl)))).trans
    (wpStop_exit_thread (Extra := Extra) (prog := Program.pureMem) (stop := stop) (tid := childTid) (E := ⊤) (pc := bitsetWorkerAddr + 76#64) (rb := rb11)
      rfl (by decide) (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : mainTid < 2) hchild))
      (by simp [rb11, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, SYS_EXIT]))

/-- Main thread post-clone success branch (`0x10028 .. 0x10084`): `MonoBitset` byte-LSE race,
`FutexLatch` wait, `MonoBitset` word-LDAR test, `AllocBitset` LSE acquire + `+22` + LL/SC clear,
and `SYS_exit_group(42)`. -/
private theorem bitset_main_postClone_wp {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (MonoSetUR Nat)] [InConstG Extra (AuthSetUR Nat)] [InConstG Extra (OneShotUR Unit)]
    [InConstG Extra ExclTokUR] [InConstG Extra (GhostVarUR (BitVec 32))]
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop} {entries : FsPath → Option FsEntry}
    {γm γa γslot : GName} {γl : LatchHandle} {rbP : MachineRegs} (hx20_p : rbP.x20 = bitsetMonoAddr)
    (hpost_multi : ∀ ms' tr', ms'.shared.fs.entries = entries →
      Φ_exit ms' (.exited { exitCode := 42#64, stdout := [], stderr := [], fs := ms'.shared.fs }) tr') :
    iprop(bitsetEnv (Extra := Extra) ∗ bitsetHandles γm γa γslot γl ∗ regsOwnAt mainTid rbP ∗
      exclMonAt mainTid none ∗ latchWaiter γl ∗ multiThreaded ∗ bitsetExitRes entries) ⊢
      wpStop Program.pureMem (termStop Φ_exit) mainTid ⊤ (bitsetMainAddr + 40#64) := by
  let M := isMonoBitset (Extra := Extra) nsMono γm bitsetMonoAddr 1 monoBitPayload
  let A := isAllocBitset (Extra := Extra) nsAlloc γa bitsetAllocAddr 1 (allocBitPayload γslot)
  let L := isFutexLatch (Extra := Extra) nsLatch γl bitsetLatchAddr (latchPayload γm γslot)
  refine (entails_ac (Q := iprop(bitsetEnv ∗ M ∗ regsOwnAt mainTid rbP ∗ exclMonAt mainTid none ∗
    A ∗ L ∗ latchWaiter γl ∗ multiThreaded ∗ bitsetExitRes entries)) (by dsimp only [M, A, L]; unfold bitsetHandles; ac_rfl)).trans ?_
  refine monoBitsetRace_wp (Extra := Extra) (tid := mainTid) (pc := bitsetMainAddr + 40#64) (blWord := 0x940000b4#32)
    (off := 0x2d0#64) (γm := γm) (rb := rbP) (r := none) (by decide) hx20_p
    (bitsetEnv_main_word 10) (bitsetEnv_main_word 11) (bitsetEnv_main_word 12) (by decide) (by decide)
    (bitsetEnv_main_word 13) (bitsetEnv_main_word 14) (bitsetEnv_main_word 15) ?_
  intro rbM1 hx20_m1
  refine wpStop_congr_pc (by decide : (bitsetMainAddr + 40#64) + 24#64 = bitsetMainAddr + 64#64) ?_
  refine ((entails_ac (Q := iprop((bitsetEnv ∗ regsOwnAt mainTid rbM1 ∗ M ∗ A ∗ L ∗ exclMonAt mainTid none ∗ latchWaiter γl ∗ multiThreaded ∗ bitsetExitRes entries) ∗ bitSet γm 3)) (by dsimp only [M, A, L]; ac_rfl)).trans sep_elim_left).trans ?_
  refine step_env_pure (bitsetEnv_main_word 16) (eval_add_x0_x20_of_dec (imm12 := 32#12) rbM1 (by decide)) (by decide) ?_
  let rbM2 := rbM1.writeReg .W64 .x0 (rbM1.x20 + (32#12).zeroExtend 64)
  refine step_env_pure (bitsetEnv_main_word 17) (eval_bl_of_dec rbM2 (word := 0x9400022f#32) (off := 0x8bc#64) (target := bitsetLatchWaitAddr) (by decide) (by decide)) (by decide) ?_
  let rbM3 := rbM2.writeReg .W64 .x30 ((bitsetMainAddr + 68#64) + 4#64)
  have hrbM3_x20 : rbM3.x20 = bitsetMonoAddr := by simp [rbM3, rbM2, hx20_m1, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
  refine futexLatch_wait_frame (Extra := Extra) (prog := Program.pureMem) (stop := termStop Φ_exit)
    (tid := mainTid) (N := nsLatch) (E := ⊤) (γ := γl) (l := bitsetLatchAddr) (waitPc := bitsetLatchWaitAddr)
    (P := latchPayload γm γslot) (F := iprop(bitsetEnv ∗ M ∗ A ∗ exclMonAt mainTid none ∗ multiThreaded ∗ bitsetExitRes entries))
    (rb := rbM3) rfl (by decide) (Namespace.sub_top nsLatch)
    (by simp [rbM3, rbM2, hx20_m1, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, bitsetMonoAddr, bitsetLatchAddr])
    ((monoL ((Iris.BI.persistent_sep_dup (P := bitsetEnv)).mp.trans (monoL (bitsetEnv_seg bitsetLatchWaitAddr futexLatchWaitWords)))).trans
      (entails_ac (by dsimp only [L, rbM3]; ac_rfl))) fun rbM4 hcal_w => ?_
  have hx20_m4 : rbM4.x20 = bitsetMonoAddr := by rw [hcal_w.x20_eq, hrbM3_x20]
  refine wpStop_congr_pc (by simp [rbM3, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]; decide : rbM3.x30 = bitsetMainAddr + 72#64) ?_
  refine ((entails_ac (Q := iprop((bitsetEnv ∗ regsOwnAt mainTid rbM4 ∗ M ∗ A ∗ exclMonAt mainTid none ∗ ghostHalf γslot 20#32 ∗ multiThreaded ∗ bitsetExitRes entries) ∗ bitSet γm 3)) (by unfold latchPayload; ac_rfl)).trans sep_elim_left).trans ?_
  refine step_env_pure (bitsetEnv_main_word 18) (eval_mov_x0_x20 (bitsetMainAddr + 72#64) rbM4) (by decide) ?_
  let rbM5 := rbM4.writeReg .W64 .x0 rbM4.x20
  refine step_env_pure (bitsetEnv_main_word 19) (eval_movz_of_dec (w := .W64) (rd := .x1) (imm16 := 3#16) rbM5 (by decide)) (by decide) ?_
  let rbM6 := rbM5.writeReg .W64 .x1 ((3#16).zeroExtend 64)
  refine step_env_pure (bitsetEnv_main_word 20) (eval_bl_of_dec rbM6 (word := 0x940000ec#32) (off := 0x3b0#64) (target := bitsetTestWordAddr) (by decide) (by decide)) (by decide) ?_
  let rbM7 := rbM6.writeReg .W64 .x30 (((bitsetMainAddr + 72#64) + 4#64 + 4#64) + 4#64)
  have hrbM7_x20 : rbM7.x20 = bitsetMonoAddr := by simp [rbM7, rbM6, rbM5, hx20_m4, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
  have hrbM7_x30 : rbM7.x30 = bitsetMainAddr + 84#64 := by simp [rbM7, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]; decide
  have htest' := monoBitset_test_word (Extra := Extra) (m := .div) (prog := Program.pureMem) (stop := termStop Φ_exit)
    (tid := mainTid) (N := nsMono) (E := ⊤) (γ := γm) (base := bitsetMonoAddr) (fnPc := bitsetTestWordAddr)
    (idx := 3#64) (nWords := 1) (P := monoBitPayload) (rb := rbM7) (by decide) (Namespace.sub_top nsMono)
    (by simp [rbM7, rbM6, rbM5, hx20_m4, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr])
    (by simp [rbM7, rbM6, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]) (by decide)
  have hcont_test : iprop(bitsetEnv ∗ A ∗ exclMonAt mainTid none ∗ ghostHalf γslot 20#32 ∗ multiThreaded ∗ bitsetExitRes entries) ⊢
      iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rbM7 rb'⌝ -∗ ⌜rb'.x0 = 0#64 ∨ rb'.x0 = 1#64⌝ -∗
        regsOwnAt mainTid rb' -∗ (if rb'.x0 = 1#64 then bitSet γm 3 else emp) -∗
        wpStop Program.pureMem (termStop Φ_exit) mainTid ⊤ rbM7.x30) := by
    refine forall_intro fun rbM8 => wand_intro_left (pureElimL fun hcal_t =>
      wand_intro_left (pureElimL fun _ => wand_intro (wand_intro ?_)))
    have hx20_m8 : rbM8.x20 = bitsetMonoAddr := by rw [hcal_t.x20_eq, hrbM7_x20]
    refine wpStop_congr_pc hrbM7_x30 ?_
    refine ((entails_ac (Q := iprop((bitsetEnv ∗ A ∗ regsOwnAt mainTid rbM8 ∗ exclMonAt mainTid none ∗
      ghostHalf γslot 20#32 ∗ multiThreaded ∗ bitsetExitRes entries) ∗
      (if rbM8.x0 = 1#64 then bitSet γm 3 else emp))) (by ac_rfl)).trans sep_elim_left).trans ?_
    refine allocBitsetAcquire_wp (Extra := Extra) (tid := mainTid) (pc := bitsetMainAddr + 84#64) (blWord := 0x94000129#32)
      (off := 0x4a4#64) (γa := γa) (γslot := γslot) (rb := rbM8) (r := none) (by decide) hx20_m8
      (bitsetEnv_main_word 21) (bitsetEnv_main_word 22) (bitsetEnv_main_word 23) (by decide) (by decide)
      (bitsetEnv_main_word 24) ?_
    intro rbM9 hx20_m9
    refine wpStop_congr_pc (by decide : (bitsetMainAddr + 84#64) + 16#64 = bitsetMainAddr + 100#64) ?_
    refine (entails_ac (Q := iprop(allocBitPayload γslot 5 ∗ ghostHalf γslot 20#32 ∗
      bitsetEnv ∗ A ∗ regsOwnAt mainTid rbM9 ∗ exclMonAt mainTid none ∗ bitClearTok γa 5 ∗ multiThreaded ∗ bitsetExitRes entries))
      (by dsimp only [A]; ac_rfl)).trans (allocBitPayload_open ?_)
    refine (entails_ac (Q := iprop(bitsetEnv ∗ regsOwnAt mainTid rbM9 ∗ ptsTo32 bitsetAllocSlotAddr (.own 1) 20#32 ∗
      exclMonAt mainTid none ∗ ghostHalf γslot 20#32 ∗ ghostHalf γslot 20#32 ∗ A ∗ bitClearTok γa 5 ∗ multiThreaded ∗ bitsetExitRes entries)) (by ac_rfl)).trans ?_
    refine step_env_ldr32 (rb := rbM9) (ea := bitsetAllocSlotAddr) (bitsetEnv_main_word 25) (by decide : Arm64.decode 0xb9401693#32 = some (.ldr .W32 .W32 false .x19 (.Offset .x20 20#64))) (by decide)
      (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx20_m9, bitsetMonoAddr, bitsetAllocSlotAddr]) (by decide) ?_
    let rbM10 := rbM9.writeReg .W32 .x19 ((20#32).zeroExtend 64)
    refine step_env_pure (bitsetEnv_main_word 26)
      (eval_add_w19_22 (bitsetMainAddr + 104#64) rbM10 (by simp [rbM10, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr])) (by decide) ?_
    let rbM11 := rbM10.writeReg .W32 .x19 42#64
    have hx20_m11 : rbM11.x20 = bitsetMonoAddr := by simp [rbM11, rbM10, hx20_m9, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
    have hx19_m11 : rbM11.x19 = 42#64 := by simp [rbM11, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
    have hval42_m : (rbM11.readReg64 .x19).truncate 32 = 42#32 := by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx19_m11]
    refine step_env_str32 (rb := rbM11) (ea := bitsetAllocSlotAddr) (bitsetEnv_main_word 27) (by decide : Arm64.decode 0xb9001693#32 = some (.str .W32 .x19 (.Offset .x20 20#64))) (by decide)
      (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx20_m11, bitsetMonoAddr, bitsetAllocSlotAddr]) (by decide) ?_
    rw [hval42_m]
    refine wpStop_bupd_step (ghostHalf_update γslot 20#32 20#32 42#32)
      (entails_ac (Q := iprop((ghostHalf γslot 20#32 ∗ ghostHalf γslot 20#32) ∗ bitsetEnv ∗ regsOwnAt mainTid rbM11 ∗
        ptsTo32 bitsetAllocSlotAddr (.own 1) 42#32 ∗ exclMonAt mainTid none ∗ A ∗ bitClearTok γa 5 ∗ multiThreaded ∗ bitsetExitRes entries)) (by ac_rfl)) ?_
    refine wpStop_congr_pc (by decide : ((bitsetMainAddr + 104#64) + 4#64) + 4#64 = bitsetMainAddr + 112#64) ?_
    refine ((entails_ac (Q := iprop((bitsetEnv ∗ A ∗ regsOwnAt mainTid rbM11 ∗ exclMonAt mainTid none ∗ bitClearTok γa 5 ∗
      ptsTo32 bitsetAllocSlotAddr (.own 1) 42#32 ∗ ghostHalf γslot 42#32 ∗ (multiThreaded ∗ bitsetExitRes entries)) ∗ ghostHalf γslot 42#32)) (by dsimp only [A]; ac_rfl)).trans sep_elim_left).trans ?_
    refine allocBitsetClear_wp (Extra := Extra) (tid := mainTid) (pc := bitsetMainAddr + 112#64)
      (fnPc := bitsetClearWordLlscAddr) (fnWords := bitsetClearWordLlscWords) (blWord := 0x940001a2#32) (off := 0x688#64)
      (γa := γa) (γslot := γslot) (v := 42#32) (rb := rbM11) (by decide) hx20_m11 (by decide)
      (bitsetEnv_main_word 28) (bitsetEnv_main_word 29) (bitsetEnv_main_word 30) (by decide) (by decide)
      (fun rb' hx0 hx1 => allocBitset_clear_llsc (Extra := Extra) (prog := Program.pureMem) (stop := termStop Φ_exit)
        (tid := mainTid) (N := nsAlloc) (E := ⊤) (γ := γa) (base := bitsetAllocAddr) (fnPc := bitsetClearWordLlscAddr)
        (idx := 5#64) (nWords := 1) (P := allocBitPayload γslot) (rb := rb') (r := none)
        (by decide) (Namespace.sub_top nsAlloc) hx0 hx1 (by decide)) fun rbM15 _ hx19_eq => ?_
    have hx19_m15 : rbM15.x19 = 42#64 := hx19_eq.trans hx19_m11
    refine wpStop_congr_pc (by decide : (bitsetMainAddr + 112#64) + 12#64 = bitsetMainAddr + 124#64) ?_
    refine ((entails_ac (Q := iprop((bitsetEnv ∗ regsOwnAt mainTid rbM15 ∗ multiThreaded ∗ bitsetExitRes entries) ∗ exclMonAt mainTid none)) (by ac_rfl)).trans sep_elim_left).trans ?_
    refine step_env_pure (bitsetEnv_main_word 31) (eval_mov_w0_w19 (bitsetMainAddr + 124#64) rbM15) (by decide) ?_
    let rbM16 := rbM15.writeReg .W32 .x0 ((rbM15.x19.truncate 32).zeroExtend 64)
    refine step_env_pure (bitsetEnv_main_word 32) (eval_movz_of_dec (w := .W64) (rd := .x8) (imm16 := 94#16) rbM16 (by decide)) (by decide) ?_
    let rbM17 := rbM16.writeReg .W64 .x8 ((94#16).zeroExtend 64)
    refine wpStop_congr_pc (by decide : (bitsetMainAddr + 128#64) + 4#64 = bitsetMainAddr + 132#64) ?_
    have hx0 : rbM17.x0 &&& 0xff#64 = 42#64 := by simp [rbM17, rbM16, hx19_m15, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
    exact ((monoL (bitsetEnv_main_word (pc := bitsetMainAddr + 132#64) 33)).trans (entails_ac (by unfold bitsetExitRes; ac_rfl))).trans
      (wpStop_exit_group_multi (Extra := Extra) (prog := Program.pureMem) (Φ_exit := Φ_exit) (tid := mainTid) (E := ⊤)
        (pc := bitsetMainAddr + 132#64) (rb := rbM17) (outBytes := []) (errBytes := []) (dq := .own 1) (entries := entries)
        rfl (by decide) (by simp [rbM17, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, SYS_EXIT_GROUP])
        (fun ms' tr' hent => by simpa [hx0] using hpost_multi ms' tr' hent))
  simp only [wpModeStop_div, (by decide : (3#64).toNat = 3)] at htest'
  exact ((entails_ac (Q := iprop(bitsetEnv ∗ (M ∗ regsOwnAt mainTid rbM7) ∗
    (A ∗ exclMonAt mainTid none ∗ ghostHalf γslot 20#32 ∗ multiThreaded ∗ bitsetExitRes entries))) (by dsimp only [rbM7]; ac_rfl)).trans
    (env_call_dup bitsetTestWordAddr bitsetTestWordWords hcont_test)).trans ((entails_ac (by dsimp only [M]; ac_rfl)).trans htest')

/-- Main thread (`tid = 1`) WP from `bitsetMainAddr`. -/
private theorem bitset_main_wp {Extra : Nat → Iris.GFunctor}
    [InConstG Extra (MonoSetUR Nat)] [InConstG Extra (AuthSetUR Nat)] [InConstG Extra (OneShotUR Unit)]
    [InConstG Extra ExclTokUR] [InConstG Extra (GhostVarUR (BitVec 32))]
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop} {entries : FsPath → Option FsEntry} {rb0 : MachineRegs}
    (hpost_multi : ∀ ms' tr', ms'.shared.fs.entries = entries →
      Φ_exit ms' (.exited { exitCode := 42#64, stdout := [], stderr := [], fs := ms'.shared.fs }) tr')
    (hpost_single : ∀ ms' tr', ms'.shared.fs.entries = entries →
      Φ_exit ms' (.exited { exitCode := 11#64, stdout := [], stderr := [], fs := ms'.shared.fs }) tr') :
    iprop(bitsetEnv (Extra := Extra) ∗ regsOwnAt mainTid rb0 ∗ mtCpuLse ∗ singleThread (.own 1) ∗ bitsetCloneRes ∗
      bitsetExitRes entries ∗ exclMonAt mainTid none ∗ ptsTo64 bitsetMonoAddr (.own 1) 0#64 ∗
      ptsTo64 bitsetAllocAddr (.own 1) 0#64 ∗ ptsTo32 bitsetMonoPayloadAddr (.own 1) 0#32 ∗
      ptsTo32 bitsetAllocSlotAddr (.own 1) 0#32 ∗ ptsTo32 bitsetLatchAddr (.own 1) 0#32) ⊢
      wpStop Program.pureMem (termStop Φ_exit) mainTid ⊤ bitsetMainAddr := by
  refine step_env_pure (bitsetEnv_main_word 0) (eval_movz_of_dec (w := .W64) (rd := .x20) (imm16 := 0x2000#16) rb0 (by decide)) (by decide) ?_
  let rb1 := rb0.writeReg .W64 .x20 ((0x2000#16).zeroExtend 64)
  refine step_env_pure (bitsetEnv_main_word 1) (eval_movz_of_dec (w := .W32) (rd := .x1) (imm16 := 42#16) rb1 (by decide)) (by decide) ?_
  let rb2 := rb1.writeReg .W32 .x1 ((42#16).zeroExtend 64)
  have hx20_2 : rb2.x20 = bitsetMonoAddr := by simp [rb2, rb1, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, bitsetMonoAddr]
  have hval42 : (rb2.readReg64 .x1).truncate 32 = 42#32 := by simp [rb2, MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
  refine (entails_ac (Q := iprop(bitsetEnv ∗ regsOwnAt mainTid rb2 ∗ ptsTo32 bitsetMonoPayloadAddr (.own 1) 0#32 ∗
    exclMonAt mainTid none ∗ mtCpuLse ∗ singleThread (.own 1) ∗ bitsetCloneRes ∗ bitsetExitRes entries ∗
    ptsTo64 bitsetMonoAddr (.own 1) 0#64 ∗ ptsTo64 bitsetAllocAddr (.own 1) 0#64 ∗
    ptsTo32 bitsetAllocSlotAddr (.own 1) 0#32 ∗ ptsTo32 bitsetLatchAddr (.own 1) 0#32)) (by ac_rfl)).trans ?_
  refine step_env_str32 (ea := bitsetMonoPayloadAddr) (bitsetEnv_main_word 2) (by decide : Arm64.decode 0xb9001281#32 = some (.str .W32 .x1 (.Offset .x20 16#64))) (by decide) (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx20_2, bitsetMonoAddr, bitsetMonoPayloadAddr]) (by decide) ?_
  rw [hval42]
  refine (entails_ac (Q := iprop(mtCpuLse (Extra := Extra) ∗
    (ptsTo64 bitsetMonoAddr (.own 1) 0#64 ∗ ptsTo32 bitsetMonoPayloadAddr (.own 1) 42#32 ∗
     bitsetEnv ∗ regsOwnAt mainTid rb2 ∗ exclMonAt mainTid none ∗ singleThread (.own 1) ∗ bitsetCloneRes ∗
     bitsetExitRes entries ∗ ptsTo64 bitsetAllocAddr (.own 1) 0#64 ∗ ptsTo32 bitsetAllocSlotAddr (.own 1) 0#32 ∗
     ptsTo32 bitsetLatchAddr (.own 1) 0#32))) (by ac_rfl)).trans (dupPersL.trans ?_)
  refine wpStop_fupd_step
    ((sep_mono .rfl (sep_mono (bitmapWords_one_of_ptsTo64 bitsetMonoAddr 0#64)
      (bigSepFin_singleton (n := 64 * 1) (k := 3) (by decide) (ptsTo32 bitsetMonoPayloadAddr (.own 1) 42#32)))).trans
      (monoBitset_alloc (Extra := Extra) nsMono ⊤ bitsetMonoAddr 1 monoBitPayload (by decide) (by decide)))
    (entails_ac (Q := iprop((mtCpuLse ∗ ptsTo64 bitsetMonoAddr (.own 1) 0#64 ∗ ptsTo32 bitsetMonoPayloadAddr (.own 1) 42#32) ∗
      mtCpuLse ∗ bitsetEnv ∗ regsOwnAt mainTid rb2 ∗ exclMonAt mainTid none ∗ singleThread (.own 1) ∗ bitsetCloneRes ∗
      bitsetExitRes entries ∗ ptsTo64 bitsetAllocAddr (.own 1) 0#64 ∗ ptsTo32 bitsetAllocSlotAddr (.own 1) 0#32 ∗
      ptsTo32 bitsetLatchAddr (.own 1) 0#32)) (by ac_rfl)) (existsElimL fun γm => ?_)
  refine wpStop_fupd_step (ghostHalf_alloc_fupd (Extra := Extra) (α := BitVec 32) ⊤ 0#32) emp_sep.mpr (existsElimL fun γslot => ?_)
  refine wpStop_fupd_step
    ((sep_mono .rfl (sep_mono (bitmapWords_one_of_ptsTo64 bitsetAllocAddr 0#64)
      ((exists_intro (Ψ := fun v : BitVec 32 => iprop(ptsTo32 bitsetAllocSlotAddr (.own 1) v ∗ ghostHalf γslot v)) 0#32).trans
        (bigSepFin_singleton (n := 64 * 1) (k := 5) (by decide) _)))).trans
      (allocBitset_alloc (Extra := Extra) nsAlloc ⊤ bitsetAllocAddr 1 (allocBitPayload γslot) (by decide) (by decide)))
    (entails_ac (Q := iprop((mtCpuLse ∗ ptsTo64 bitsetAllocAddr (.own 1) 0#64 ∗ ptsTo32 bitsetAllocSlotAddr (.own 1) 0#32 ∗ ghostHalf γslot 0#32) ∗
      ghostHalf γslot 0#32 ∗ isMonoBitset nsMono γm bitsetMonoAddr 1 monoBitPayload ∗ bitsetEnv ∗ regsOwnAt mainTid rb2 ∗
      exclMonAt mainTid none ∗ singleThread (.own 1) ∗ bitsetCloneRes ∗ bitsetExitRes entries ∗ ptsTo32 bitsetLatchAddr (.own 1) 0#32)) (by ac_rfl)) (existsElimL fun γa => ?_)
  refine wpStop_fupd_step (futexLatch_alloc (Extra := Extra) nsLatch ⊤ (l := bitsetLatchAddr) (latchPayload γm γslot) (by decide) (by decide))
    (entails_ac (Q := iprop(ptsTo32 bitsetLatchAddr (.own 1) 0#32 ∗ isAllocBitset nsAlloc γa bitsetAllocAddr 1 (allocBitPayload γslot) ∗
      ghostHalf γslot 0#32 ∗ isMonoBitset nsMono γm bitsetMonoAddr 1 monoBitPayload ∗ bitsetEnv ∗ regsOwnAt mainTid rb2 ∗
      exclMonAt mainTid none ∗ singleThread (.own 1) ∗ bitsetCloneRes ∗ bitsetExitRes entries)) (by ac_rfl)) (existsElimL fun γl => ?_)
  let H := bitsetHandles (Extra := Extra) γm γa γslot γl
  refine (entails_ac (Q := iprop(bitsetEnv ∗ regsOwnAt mainTid rb2 ∗ H ∗ latchSignaler γl ∗ latchWaiter γl ∗
    ghostHalf γslot 0#32 ∗ exclMonAt mainTid none ∗ singleThread (.own 1) ∗ bitsetCloneRes ∗ bitsetExitRes entries))
    (by dsimp only [H]; unfold bitsetHandles; ac_rfl)).trans ?_
  refine step_env_pure (bitsetEnv_main_word 3) (eval_movz_of_dec (w := .W64) (rd := .x0) (imm16 := 0x0f00#16) rb2 (by decide)) (by decide) ?_
  let rb3 := rb2.writeReg .W64 .x0 ((0x0f00#16).zeroExtend 64)
  refine step_env_pure (bitsetEnv_main_word 4) (eval_movk_x0_1_16 _ rb3 (by simp [rb3, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr])) (by decide) ?_
  let rb4 := rb3.writeReg .W64 .x0 0x10f00#64
  refine step_env_pure (bitsetEnv_main_word 5) (eval_movz_of_dec (w := .W64) (rd := .x1) (imm16 := 0#16) rb4 (by decide)) (by decide) ?_
  let rb5 := rb4.writeReg .W64 .x1 ((0#16).zeroExtend 64)
  refine step_env_pure (bitsetEnv_main_word 6) (eval_movz_of_dec (w := .W64) (rd := .x8) (imm16 := 220#16) rb5 (by decide)) (by decide) ?_
  let rb6 := rb5.writeReg .W64 .x8 ((220#16).zeroExtend 64)
  refine wpStop_congr_pc (by decide : ((((((bitsetMainAddr + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64) + 4#64 = bitsetMainAddr + 28#64) ?_
  have hrb6_x0 : rb6.x0 = 0x10f00#64 := by simp [rb6, rb5, rb4, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
  have hrb6_x8 : rb6.x8 = SYS_CLONE := by simp [rb6, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, SYS_CLONE]
  have hrb6_x20 : rb6.x20 = bitsetMonoAddr := by simp [rb6, rb5, rb4, rb3, hx20_2, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
  have hclone := wpStop_clone_first (Extra := Extra) (prog := Program.pureMem) (stop := termStop Φ_exit)
    (tid := mainTid) (E := ⊤) (pc := bitsetMainAddr + 28#64) (rb := rb6) (dq := .discard) (tp := 0#64) (sas := {}) (sm := 0#64)
    rfl (by decide) hrb6_x8 (by rw [hrb6_x0]; decide) (by rw [hrb6_x0]; decide) (by rw [hrb6_x0]; decide) (by rw [hrb6_x0]; decide)
  let rbChild : MachineRegs := { rb6 with x0 := 0#64, sp := if rb6.x1 == 0#64 then rb6.sp else rb6.x1 }
  have hworker_wand : iprop(bitsetEnv ∗ H ∗ latchSignaler γl ∗ ghostHalf γslot 0#32) ⊢
      iprop(∀ childTid : Tid, ⌜2 ≤ childTid⌝ -∗
        (multiThreaded ∗ regsOwnAt childTid rbChild ∗
        tpidrOwnAt childTid .discard (if (rb6.x0 &&& CLONE_SETTLS) != 0#64 then rb6.x3 else 0#64) ∗
        ownMtFrag (atTid childTid (fragSigAltStack {})) ∗ ownMtFrag (atTid childTid (fragSigMask 0#64)) ∗
        ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗ exclMonAt childTid none) -∗
        wpStop Program.pureMem (termStop Φ_exit) childTid ⊤ ((bitsetMainAddr + 28#64) + 4#64)) := by
    refine forall_intro fun childTid => wand_intro_left (pureElimL fun hchild => wand_intro ?_)
    refine (entails_ac (Q := iprop(bitsetEnv ∗ regsOwnAt childTid rbChild ∗ (H ∗ exclMonAt childTid none ∗ latchSignaler γl ∗ ghostHalf γslot 0#32) ∗
      (multiThreaded ∗ tpidrOwnAt childTid .discard _ ∗ ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
        ownMtFrag (atTid childTid (fragSigMask 0#64)) ∗ ownMtFrag (atTid childTid (fragSigPending 0#64))))) (by ac_rfl)).trans ?_
    refine step_env_pure (bitsetEnv_main_word 8) (eval_cbz_x0_taken (off := 0xe0#64) rbChild (by decide) rfl) (by decide) ?_
    refine wpStop_congr_pc (by decide : ((bitsetMainAddr + 28#64) + 4#64) + 0xe0#64 = bitsetWorkerAddr) ?_
    exact ((entails_ac (Q := iprop((bitsetEnv ∗ H ∗ regsOwnAt childTid rbChild ∗ exclMonAt childTid none ∗ latchSignaler γl ∗ ghostHalf γslot 0#32) ∗
      (multiThreaded ∗ tpidrOwnAt childTid .discard _ ∗ ownMtFrag (atTid childTid (fragSigAltStack {})) ∗
        ownMtFrag (atTid childTid (fragSigMask 0#64)) ∗ ownMtFrag (atTid childTid (fragSigPending 0#64))))) (by ac_rfl)).trans sep_elim_left).trans
      (bitset_worker_wp hchild (by simp [rbChild, hrb6_x20]))
  have hparent_wand : iprop(bitsetEnv ∗ H ∗ exclMonAt mainTid none ∗ latchWaiter γl ∗ bitsetExitRes entries) ⊢
      iprop((bitsetCloneRes ∗ erasedTrace ∗
        ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
            multiThreaded ∗ regsOwnAt mainTid { rb6 with x0 := BitVec.ofNat 64 retTid }) ∨
         (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗ singleThread (.own 1) ∗ regsOwnAt mainTid { rb6 with x0 := err }))) -∗
        wpStop Program.pureMem (termStop Φ_exit) mainTid ⊤ ((bitsetMainAddr + 28#64) + 4#64)) := by
    refine wand_intro (((entails_ac (Q := iprop((((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
        multiThreaded ∗ regsOwnAt mainTid { rb6 with x0 := BitVec.ofNat 64 retTid }) ∨
      (∃ err : BitVec 64, ⌜err = -Arm64.EAGAIN ∨ err = -ENOMEM⌝ ∗ singleThread (.own 1) ∗ regsOwnAt mainTid { rb6 with x0 := err })) ∗
      (bitsetEnv ∗ H ∗ exclMonAt mainTid none ∗ latchWaiter γl ∗ bitsetExitRes entries)) ∗ (bitsetCloneRes ∗ erasedTrace))) (by ac_rfl)).trans
      sep_elim_left).trans (Iris.BI.sep_or_right.mp.trans (or_elim ?_ ?_)))
    · refine existsElimL fun retTid => (entails_ac (mtSep_assoc _ _ _)).trans (pureElimL fun ⟨hlo, hhi⟩ => ?_)
      let rbP : MachineRegs := { rb6 with x0 := BitVec.ofNat 64 retTid }
      have hrbP_ne0 : rbP.x0 ≠ 0#64 := by
        intro h; have hv := congrArg BitVec.toNat h
        simp only [rbP] at hv
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hhi (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 64))] at hv
        change retTid = 0 at hv; exact absurd (hv ▸ (show (2 : Nat) ≤ retTid from hlo)) (by decide)
      have hrbP_bit63 : rbP.x0[63] = false := by
        simp only [rbP]
        rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans hhi (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 64))]
        exact Nat.testBit_lt_two_pow (Nat.lt_trans hhi (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 63))
      refine (entails_ac (Q := iprop(bitsetEnv ∗ regsOwnAt mainTid rbP ∗ H ∗ exclMonAt mainTid none ∗ latchWaiter γl ∗ multiThreaded ∗ bitsetExitRes entries)) (by ac_rfl)).trans ?_
      refine step_env_pure (bitsetEnv_main_word 8) (eval_cbz_x0_notTaken (off := 0xe0#64) rbP (by decide) hrbP_ne0) (by decide) ?_
      refine wpStop_congr_pc (by decide : ((bitsetMainAddr + 28#64) + 4#64) + 4#64 = bitsetMainAddr + 36#64) ?_
      refine step_env_pure (bitsetEnv_main_word 9) (eval_tbnz_x0_63_notTaken rbP hrbP_bit63) (by decide) ?_
      exact (entails_ac (by dsimp only [H]; ac_rfl)).trans (bitset_main_postClone_wp (by simp [rbP, hrb6_x20]) hpost_multi)
    · refine existsElimL fun err => (entails_ac (mtSep_assoc _ _ _)).trans (pureElimL fun herr => ?_)
      let rbE : MachineRegs := { rb6 with x0 := err }
      have hrbE_ne0 : rbE.x0 ≠ 0#64 := by simp only [rbE]; rcases herr with rfl | rfl <;> decide
      refine (entails_ac (Q := iprop(bitsetEnv ∗ regsOwnAt mainTid rbE ∗ singleThread (.own 1) ∗ bitsetExitRes entries ∗ H ∗ exclMonAt mainTid none ∗ latchWaiter γl)) (by ac_rfl)).trans ?_
      refine step_env_pure (bitsetEnv_main_word 8) (eval_cbz_x0_notTaken (off := 0xe0#64) rbE (by decide) hrbE_ne0) (by decide) ?_
      refine wpStop_congr_pc (by decide : ((bitsetMainAddr + 28#64) + 4#64) + 4#64 = bitsetMainAddr + 36#64) ?_
      refine step_env_pure (bitsetEnv_main_word 9) (eval_tbnz_x0_63_taken rbE herr) (by decide) ?_
      exact ((entails_ac (Q := iprop((bitsetEnv ∗ regsOwnAt mainTid rbE ∗ singleThread (.own 1) ∗ bitsetExitRes entries) ∗
        (H ∗ exclMonAt mainTid none ∗ latchWaiter γl))) (by ac_rfl)).trans sep_elim_left).trans (bitset_fail_wp hpost_single)
  exact (((entails_ac (Q := iprop(bitsetEnv ∗ (H ∗ regsOwnAt mainTid rb6 ∗ singleThread (.own 1) ∗ bitsetCloneRes ∗
    bitsetExitRes entries ∗ exclMonAt mainTid none ∗ latchSignaler γl ∗ latchWaiter γl ∗ ghostHalf γslot 0#32))) (by ac_rfl)).trans
    (sep_mono ((Iris.BI.persistent_sep_dup (P := bitsetEnv)).mp.trans (sep_mono (bitsetEnv_main_word (pc := bitsetMainAddr + 28#64) 7) (Iris.BI.persistent_sep_dup (P := bitsetEnv)).mp))
      (monoL (Iris.BI.persistent_sep_dup (P := H)).mp))).trans
    ((entails_ac (Q := iprop((codeWord (bitsetMainAddr + 28#64) svc0WordU ∗ regsOwnAt mainTid rb6 ∗
      bitsetCloneRes ∗ singleThread (.own 1) ∗ erasedTrace) ∗ (bitsetEnv ∗ H ∗ latchSignaler γl ∗ ghostHalf γslot 0#32) ∗
      (bitsetEnv ∗ H ∗ exclMonAt mainTid none ∗ latchWaiter γl ∗ bitsetExitRes entries))) (by ac_rfl)).trans
      (monoR (sep_mono hworker_wand hparent_wand)))).trans ((entails_ac (by unfold bitsetCloneRes; ac_rfl)).trans hclone)

/-! ### 6. Initial Fragment & Machine-Relation Proofs -/

private def bitsetZeroDataBytes : List (BitVec 8) :=
  leBytes32 0#32 ++ leBytes32 0#32 ++ leBytes32 0#32 ++ leBytes32 0#32 ++
  leBytes32 0#32 ++ leBytes32 0#32 ++ leBytes32 0#32 ++ leBytes32 0#32 ++ leBytes32 0#32

private def bitsetCodeSegsFrag : List (BitVec 64 × List (BitVec 8)) → MachineFrag
  | [] => {}
  | (base, bs) :: rest => Iris.Op.op (fragCodeAt base bs) (bitsetCodeSegsFrag rest)

private def bitsetInitFrag : MachineFrag :=
  Iris.Op.op (fragCpuProfile bitsetInitState.cpu)
    (Iris.Op.op (fragRegs (MachineRegs.ofState bitsetInitState))
      (Iris.Op.op (fragTpidr .discard 0#64) (Iris.Op.op (fragSigAltStack {})
        (Iris.Op.op (fragSigMask 0#64) (Iris.Op.op (fragStdout []) (Iris.Op.op (fragStderr [])
          (Iris.Op.op (fragFsEntries (.own 1) bitsetInitState.os.fs.entries)
            (Iris.Op.op (fragPtsTo bitsetMonoAddr (.own 1) bitsetZeroDataBytes) (bitsetCodeSegsFrag bitsetCodeSegs)))))))))

private theorem bitsetCodeSegs_slot {base : BitVec 64} {bs : List (BitVec 8)} (hmem : (base, bs) ∈ bitsetCodeSegs) :
    base.toNat % 0x100 = 0 ∧ bs.length < 0x100 ∧ 0x10000 ≤ base.toNat ∧ base.toNat < 0x10a00 := by
  simp only [bitsetCodeSegs, bitsetCodeWordSegs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (simp only [wordsToBytes_length]; decide)
private theorem bitsetLookupCodeSeg_mem {segs : List (BitVec 64 × List (BitVec 8))} {a : BitVec 64} {b : BitVec 8}
    (h : bitsetLookupCodeSeg segs a = some b) : ∃ base bs, (base, bs) ∈ segs ∧ (a - base).toNat < bs.length := by
  induction segs with | nil => cases h | cons hd rest ih =>
    rcases hd with ⟨base, bs⟩; simp only [bitsetLookupCodeSeg] at h; split at h
    · rename_i hi; exact ⟨base, bs, List.mem_cons_self .., hi⟩
    · obtain ⟨b0, bs0, hm, hi⟩ := ih h; exact ⟨b0, bs0, List.mem_cons_of_mem _ hm, hi⟩
private theorem bitsetLookupCodeSeg_some_bounds {a : BitVec 64} {b : BitVec 8} (h : bitsetLookupCodeSeg bitsetCodeSegs a = some b) :
    0x10000 ≤ a.toNat ∧ a.toNat < 0x10b00 := by
  obtain ⟨base, bs, hm, hi⟩ := bitsetLookupCodeSeg_mem h; obtain ⟨_, hlen, hlo, hhi⟩ := bitsetCodeSegs_slot hm
  have hsub : (a - base).toNat < 0x100 := Nat.lt_trans hi hlen; exact ⟨by bv_omega, by bv_omega⟩
private theorem bitsetInitState_userVaMapped : UserVaMapped bitsetInitState.mem := by
  intro a hperm; simp only [bitsetInitState, Mem.perm, Mem.ofFn, Option.mapped, bitsetInitPerm] at hperm
  by_cases h1 : (bitsetLookupCodeSeg bitsetCodeSegs a).isSome
  · cases hopt : bitsetLookupCodeSeg bitsetCodeSegs a with
    | none => simp [hopt] at h1 | some _ => exact Nat.lt_trans (bitsetLookupCodeSeg_some_bounds hopt).2 (by decide)
  · by_cases h2 : bitsetMonoAddr.toNat ≤ a.toNat ∧ a.toNat < bitsetMonoAddr.toNat + 36
    · have : bitsetMonoAddr.toNat = 0x2000 := by decide
      have : (USER_VA_LIMIT : Nat) = 0x0001000000000000 := rfl; omega
    · simp [h1, h2] at hperm
private theorem bitsetInitState_sigInv : SigStateInvCore bitsetInitState.os := ⟨by decide, by decide, rfl⟩
private theorem bitsetSegs_disj {b1 b2 : BitVec 64} {l1 l2 : List (BitVec 8)} {a : BitVec 64}
    (hm1 : (b1, l1) ∈ bitsetCodeSegs) (hm2 : (b2, l2) ∈ bitsetCodeSegs) (hne : b1 ≠ b2) (h1 : (a - b1).toNat < l1.length) :
    ¬ ((a - b2).toNat < l2.length) := by
  intro h2; obtain ⟨hm1_mod, hl1, _, h1_hi⟩ := bitsetCodeSegs_slot hm1; obtain ⟨hm2_mod, hl2, _, h2_hi⟩ := bitsetCodeSegs_slot hm2
  have h1' : (a - b1).toNat < 0x100 := Nat.lt_trans h1 hl1; have h2' : (a - b2).toNat < 0x100 := Nat.lt_trans h2 hl2
  exact hne (BitVec.eq_of_toNat_eq (by bv_omega))
private theorem bitsetLookupCodeSeg_seg_aux (segs : List (BitVec 64 × List (BitVec 8)))
    (hsub : ∀ p ∈ segs, p ∈ bitsetCodeSegs) (hnodup : (segs.map Prod.fst).Nodup)
    {base : BitVec 64} {bs : List (BitVec 8)} {a : BitVec 64} (hmem : (base, bs) ∈ segs) (hi : (a - base).toNat < bs.length) :
    bitsetLookupCodeSeg segs a = some (bs[(a - base).toNat]'hi) := by
  induction segs with | nil => cases hmem | cons hd rest ih =>
    rcases hd with ⟨b0, bs0⟩; have hnd : b0 ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup := by simpa [List.nodup_cons] using hnodup
    rcases List.mem_cons.mp hmem with hEq | hRest
    · cases hEq; simp only [bitsetLookupCodeSeg, hi, dite_true]
    · have hdisj := bitsetSegs_disj (hsub _ (List.mem_cons_of_mem _ hRest)) (hsub _ (List.mem_cons_self ..)) (fun h => hnd.1 (h ▸ List.mem_map_of_mem hRest)) hi
      simp only [bitsetLookupCodeSeg, hdisj, dite_false]; exact ih (fun p hp => hsub p (List.mem_cons_of_mem _ hp)) hnd.2 hRest
private theorem bitsetCodeSegs_len_le {base : BitVec 64} {bs : List (BitVec 8)} (hmem : (base, bs) ∈ bitsetCodeSegs) :
    bs.length ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_trans (bitsetCodeSegs_slot hmem).2.1 (by decide))

private theorem bitsetCodeSegsFrag_codeMem_rel (segs : List (BitVec 64 × List (BitVec 8)))
    (hsub : ∀ p ∈ segs, p ∈ bitsetCodeSegs) (hnodup : (segs.map Prod.fst).Nodup) (a : BitVec 64) :
    (∀ ag, (bitsetCodeSegsFrag segs).codeMem a = some ag →
      ∃ b, ag = Iris.toAgree ⟨b⟩ ∧ bitsetInitState.mem.perm a = some Perm.rx ∧
        bitsetInitState.mem.metaReadable a = true ∧ bitsetInitState.mem.read8 a = b) ∧
    (∀ p ∈ bitsetCodeSegs, p.1 ∉ segs.map Prod.fst → (fragCodeAt p.1 p.2).codeMem a ≠ none → (bitsetCodeSegsFrag segs).codeMem a = none) := by
  induction segs with | nil => exact ⟨fun _ h => (by cases h), fun _ _ _ _ => rfl⟩ | cons hd rest ih =>
    rcases hd with ⟨base, bs⟩
    have hmem_hd : (base, bs) ∈ bitsetCodeSegs := hsub _ (List.mem_cons_self ..)
    have hlen_hd : bs.length ≤ 2 ^ 64 := bitsetCodeSegs_len_le hmem_hd
    have hnd : base ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup := by simpa [List.nodup_cons] using hnodup
    obtain ⟨ih_rel, ih_none⟩ := ih (fun p hp => hsub p (List.mem_cons_of_mem _ hp)) hnd.2
    have hop : (bitsetCodeSegsFrag ((base, bs) :: rest)).codeMem a = (fragCodeAt base bs).codeMem a • (bitsetCodeSegsFrag rest).codeMem a := rfl
    refine ⟨fun ag hag => ?_, fun p hp hnotin hne => ?_⟩
    · rw [hop] at hag
      by_cases h0 : (fragCodeAt base bs).codeMem a = none
      · rw [h0, Iris.Option.op_none_left_id] at hag; exact ih_rel ag hag
      · rw [ih_none (base, bs) hmem_hd hnd.1 h0, Iris.Option.op_none_right_id] at hag
        simp only [fragCodeAt, hlen_hd, ite_true] at hag; split at hag
        · rename_i hi; injection hag with heq
          have hlk := bitsetLookupCodeSeg_seg_aux bitsetCodeSegs (fun _ h => h) (by decide : (bitsetCodeSegs.map Prod.fst).Nodup) hmem_hd hi
          exact ⟨bs[(a - base).toNat]'hi, heq.symm, by simp [bitsetInitState, Mem.perm, Mem.ofFn, bitsetInitPerm, hlk],
            by simp [bitsetInitState, Mem.metaReadable, Mem.ofFn, bitsetInitPerm, hlk, VmMeta.readable, VmMeta.defaultMeta],
            by simp [bitsetInitState, Mem.read8, Mem.ofFn, bitsetInitBytes, hlk]⟩
        · cases hag
    · simp only [List.map_cons, List.mem_cons, not_or] at hnotin
      have hhd_none : (fragCodeAt base bs).codeMem a = none := by
        simp only [fragCodeAt, bitsetCodeSegs_len_le hp, hlen_hd, ite_true] at hne ⊢
        split at hne
        · rename_i hltp; simp only [bitsetSegs_disj hp hmem_hd hnotin.1 hltp, dite_false]
        · exact absurd rfl hne
      rw [hop, hhd_none, ih_none p hp hnotin.2 hne]; rfl

private theorem bitsetCodeSegsFrag_nonCode (segs : List (BitVec 64 × List (BitVec 8))) :
    (bitsetCodeSegsFrag segs).regs = none ∧ (bitsetCodeSegsFrag segs).tpidr = none ∧
    (∀ a, (bitsetCodeSegsFrag segs).dataMem a = none) ∧ (bitsetCodeSegsFrag segs).exclMon = none ∧ (bitsetCodeSegsFrag segs).os = {} := by
  induction segs with | nil => exact ⟨rfl, rfl, fun _ => rfl, rfl, rfl⟩ | cons hd rest ih =>
    rcases ih with ⟨hr, ht, hd', he, ho⟩
    exact ⟨by simp [bitsetCodeSegsFrag, fragCodeAt, hr]; rfl, by simp [bitsetCodeSegsFrag, fragCodeAt, ht]; rfl,
      fun a => by change (fragCodeAt hd.1 hd.2).dataMem a • (bitsetCodeSegsFrag rest).dataMem a = none; rw [hd' a]; rfl,
      by simp [bitsetCodeSegsFrag, fragCodeAt, he]; rfl, by simp only [bitsetCodeSegsFrag, MachineFragCore.op_os, ho]; rfl⟩

private theorem bitsetInitFrag_fields :
    bitsetInitFrag.regs = some (.excl ⟨MachineRegs.ofState bitsetInitState⟩) ∧
    bitsetInitFrag.tpidr = some (.discard, Iris.toAgree ⟨0#64⟩) ∧ bitsetInitFrag.exclMon = some (.excl ⟨none⟩) ∧
    (∀ a, bitsetInitFrag.dataMem a = (fragPtsTo bitsetMonoAddr (.own 1) bitsetZeroDataBytes).dataMem a) ∧
    (∀ a, bitsetInitFrag.codeMem a = (bitsetCodeSegsFrag bitsetCodeSegs).codeMem a) ∧
    bitsetInitFrag.os =
      { sigAltStack := some (.excl ⟨{}⟩), sigMask := some (.excl ⟨0#64⟩), stdout := some (.excl ⟨.batch []⟩),
        stderr := some (.excl ⟨.batch []⟩), fsEntries := some (.own 1, Iris.toAgree ⟨.plain bitsetInitState.os.fs.entries⟩) } := by
  have ⟨hcr, hct, hcd, hce, hco⟩ := bitsetCodeSegsFrag_nonCode bitsetCodeSegs
  refine ⟨?_, ?_, ?_, fun a => ?_, fun a => ?_, ?_⟩
  · simp [bitsetInitFrag, hcr, Iris.Option.op_none_left_id, Iris.Option.op_none_right_id, fragCpuProfile, fragCpuBitsCore, fragRegs, fragRegsCore, fragTpidr, fragSigAltStack, fragSigMask, fragStdout, fragStderr, fragFsEntries, fragPtsTo]
  · simp [bitsetInitFrag, hct, Iris.Option.op_none_left_id, Iris.Option.op_none_right_id, fragCpuProfile, fragCpuBitsCore, fragRegs, fragRegsCore, fragTpidr, fragSigAltStack, fragSigMask, fragStdout, fragStderr, fragFsEntries, fragPtsTo]
  · simp [bitsetInitFrag, hce, Iris.Option.op_none_left_id, Iris.Option.op_none_right_id, fragCpuProfile, fragCpuBitsCore, fragRegs, fragRegsCore, fragTpidr, fragSigAltStack, fragSigMask, fragStdout, fragStderr, fragFsEntries, fragPtsTo]
  · change (fragCpuProfile _).dataMem a • ((fragRegs _).dataMem a • ((fragTpidr _ _).dataMem a • ((fragSigAltStack _).dataMem a • ((fragSigMask _).dataMem a • ((fragStdout _).dataMem a • ((fragStderr _).dataMem a • ((fragFsEntries _ _).dataMem a • ((fragPtsTo _ _ _).dataMem a • (bitsetCodeSegsFrag bitsetCodeSegs).dataMem a)))))))) = _
    simp [hcd a, Iris.Option.op_none_left_id, Iris.Option.op_none_right_id, fragCpuProfile, fragCpuBitsCore, fragRegs, fragRegsCore, fragTpidr, fragSigAltStack, fragSigMask, fragStdout, fragStderr, fragFsEntries]
  · change (fragCpuProfile _).codeMem a • ((fragRegs _).codeMem a • ((fragTpidr _ _).codeMem a • ((fragSigAltStack _).codeMem a • ((fragSigMask _).codeMem a • ((fragStdout _).codeMem a • ((fragStderr _).codeMem a • ((fragFsEntries _ _).codeMem a • ((fragPtsTo _ _ _).codeMem a • (bitsetCodeSegsFrag bitsetCodeSegs).codeMem a)))))))) = _
    simp [Iris.Option.op_none_left_id, fragCpuProfile, fragCpuBitsCore, fragRegs, fragRegsCore, fragTpidr, fragSigAltStack, fragSigMask, fragStdout, fragStderr, fragFsEntries, fragPtsTo]
  · simp [bitsetInitFrag, hco, fragCpuProfile, fragCpuBitsCore, fragRegs, fragRegsCore, fragTpidr, fragPtsTo, fragSigAltStack, fragSigMask, fragStdout, fragStderr, fragFsEntries]; rfl

private theorem bitsetZeroDataBytes_get (i : Nat) (hi : i < bitsetZeroDataBytes.length) : bitsetZeroDataBytes[i]'hi = 0#8 :=
  (by decide : ∀ j : Fin bitsetZeroDataBytes.length, bitsetZeroDataBytes[j.val]'j.isLt = 0#8) ⟨i, hi⟩

private theorem bitsetInitFrag_rel : MachineRelProp bitsetInitState bitsetInitFrag := by
  have ⟨hreg, htp, _, hdata, hcode, hos⟩ := bitsetInitFrag_fields
  have hrx_segs : ∀ segs a, (bitsetCodeSegsFrag segs).rxStage a = none := by
    intro segs
    induction segs with
    | nil => intro _; rfl
    | cons _ _ ih => intro a; change none • (bitsetCodeSegsFrag _).rxStage a = none; rw [ih a]; rfl
  have hrx : ∀ a, bitsetInitFrag.rxStage a = none := fun a => by
    change none • (none • (none • (none • (none • (none • (none • (none • (none • (bitsetCodeSegsFrag bitsetCodeSegs).rxStage a)))))))) = none
    rw [hrx_segs]; rfl
  dsimp only [MachineRelProp]; rw [machineRelPropCore_iff_cpu_linux]
  refine ⟨⟨by change ExclOptRel _ bitsetInitFrag.regs; rw [hreg]; rfl,
    by change DfracAgreeOptRel _ bitsetInitFrag.tpidr; rw [htp]; exact ⟨Iris.DFrac.valid_discard, rfl⟩,
    ?_, fun a ag hag => by change bitsetInitFrag.codeMem a = some ag at hag; rw [hcode a] at hag; exact (bitsetCodeSegsFrag_codeMem_rel bitsetCodeSegs (fun _ h => h) (by decide : (bitsetCodeSegs.map Prod.fst).Nodup) a).1 ag hag,
    fun k _ => Nat.zero_le k, fun _ _ _ => Nat.le_refl 5,
    fun a _ hr => by change bitsetInitFrag.rxStage a = some _ at hr; rw [hrx a] at hr; cases hr⟩, ?_⟩
  · intro a cell hcell; change bitsetInitFrag.dataMem a = some cell at hcell; rw [hdata a] at hcell
    simp only [fragPtsTo, (by decide : bitsetZeroDataBytes.length ≤ 2 ^ 64), ite_true] at hcell; split at hcell
    · rename_i hi; injection hcell with hc; rw [← hc, cpuDataCellRel_linux_iff]
      have hlt : bitsetMonoAddr.toNat ≤ a.toNat ∧ a.toNat < bitsetMonoAddr.toNat + 36 := by
        have hlen : bitsetZeroDataBytes.length = 36 := by decide
        rw [hlen] at hi; simp [bitsetMonoAddr] at hi ⊢; bv_omega
      have hno_code : bitsetLookupCodeSeg bitsetCodeSegs a = none := by
        cases hopt : bitsetLookupCodeSeg bitsetCodeSegs a with | none => rfl | some _ =>
          have hlo := (bitsetLookupCodeSeg_some_bounds hopt).1
          have haddr : bitsetMonoAddr.toNat = 0x2000 := by decide
          omega
      exact ⟨Iris.DFrac.valid_own_one, 0#8, by rw [bitsetZeroDataBytes_get _ hi],
        by simp [arm64LinuxCpuView, bitsetInitState, Mem.isLazyFree, Mem.ofFn, bitsetInitPerm, hno_code, hlt, VmMeta.defaultMeta],
        by simp [arm64LinuxCpuView, bitsetInitState, Mem.read8, Mem.ofFn, bitsetInitBytes, hno_code],
        by simp [arm64LinuxCpuView, bitsetInitState, Mem.perm, Mem.ofFn, bitsetInitPerm, hno_code, hlt]⟩
    · cases hcell
  · rw [hos]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, vaSlotsRelCore_unit _ _, ?_, ?_, ?_, ?_, ?_, (fun _ => trivial)⟩
    all_goals simp [arm64LinuxCpuView, bitsetInitState, ExclOptRel, DfracAgreePredOptRel, StdoutViewRel, StderrViewRel, FsViewRel, Iris.DFrac.valid_own_one]
    · exact ⟨fun _ => fsOfdInv_initFsState {}, fun _ _ h => by cases h⟩
    · exact ⟨rfl, ⟨stdioOutFd, rfl, rfl, rfl⟩, rfl⟩
    · exact ⟨rfl, ⟨stdioOutFd, rfl, rfl, rfl⟩, rfl⟩
    · exact ⟨_, rfl, rfl, rfl, rfl⟩

private theorem bitsetInitFrag_hwMon_eq :
    bitsetInitFrag.hwMon =
      { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none,
        cpuBits := some (Iris.toAgree ⟨cpuProfileToBits bitsetInitState.cpu⟩) } := by
  have hch : ∀ segs, (bitsetCodeSegsFrag segs).hwMon = {} := by
    intro segs; induction segs with
    | nil => rfl
    | cons hd rest ih => simp [bitsetCodeSegsFrag, fragCodeAt, ih]; rfl
  simp [bitsetInitFrag, hch, fragCpuProfile, fragCpuBitsCore, fragRegs, fragRegsCore, fragTpidr,
    fragSigAltStack, fragSigMask, fragStdout, fragStderr, fragFsEntries, fragPtsTo]; rfl

private theorem bitsetInitFrag_mtRel : MtMachineRelProp (GhostMtState.ofSingle bitsetInitState) (atTid mainTid bitsetInitFrag) := by
  rw [mtMachineRelProp_ofSingle_iff]
  refine ⟨bitsetInitFrag_rel, by rw [bitsetInitFrag_fields.2.2.1]; trivial, ?_⟩
  rw [bitsetInitFrag_hwMon_eq]; exact ⟨trivial, trivial, trivial, Iris.Agree.toAgree_valid⟩
private theorem bitsetInitFrag_tpidrDiscard : MtTpidrDiscardOnly (atTid mainTid bitsetInitFrag) := by
  simp [mtTpidrDiscardOnly_atTid_iff, TpidrDiscardOnly, bitsetInitFrag_fields.2.1]
private theorem bitsetInitFrag_ditRel : MtDitRel (GhostMtState.ofSingle bitsetInitState) (atTid mainTid bitsetInitFrag) :=
  mtDitRel_atTid (GhostMtState.ofSingle bitsetInitState) mainTid bitsetInitFrag
private theorem bitsetInitFrag_exclMonUnknown : MtExclMonUnknownOnly (atTid mainTid bitsetInitFrag) := by
  simp [mtExclMonUnknownOnly_atTid_iff, ExclMonUnknownOnly, bitsetInitFrag_fields.2.2.1]
private theorem bitsetInitFrag_hwMonRel :
    MtHwMonRel .conc (GhostMtState.ofSingle bitsetInitState) (atTid mainTid bitsetInitFrag) := by
  have hhw0 := bitsetInitFrag_hwMon_eq
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [mtExclMonAddrUnknownOnly_atTid_iff, hhw0]; trivial
  · intro t _ _; dsimp only [atTid, toThreadCpu]; split <;> trivial
  · intro t; dsimp only [atTid, toThreadCpu]; split <;> trivial
  · intro t ⟨_, hc⟩; dsimp only [atTid, toThreadCpu] at hc; split at hc <;> cases hc
  · intro ag hag; simp [atTid, hhw0] at hag
  · intro ag hag; simp [atTid, hhw0] at hag
  · intro ag hag; simp only [atTid, hhw0, Option.some.injEq] at hag; exact hag.symm
private theorem bitsetCodeSegsFrag_unpack {Extra : Nat → Iris.GFunctor}
    (segs : List (BitVec 64 × List (BitVec 32))) (hbd : ∀ p ∈ segs, 4 * p.2.length ≤ 2 ^ 64) :
    ownMtFrag (Extra := Extra) (atTid mainTid (bitsetCodeSegsFrag (segs.map fun (a, ws) => (a, wordsToBytes ws)))) ⊢ bitsetCodeEnv segs := by
  induction segs with | nil => exact Iris.BI.Affine.affine | cons hd rest ih =>
    rcases hd with ⟨base, ws⟩; simp only [List.map_cons, bitsetCodeSegsFrag, bitsetCodeEnv, atTid_op, ownMtFrag_op]
    exact sep_mono (codeWords_of_frag base ws (hbd _ (List.mem_cons_self ..))) (ih fun p hp => hbd p (List.mem_cons_of_mem _ hp))

private theorem bitsetInitData_unpack {Extra : Nat → Iris.GFunctor} :
    ownMtFrag (Extra := Extra) (atTid mainTid (fragPtsTo bitsetMonoAddr (.own 1) bitsetZeroDataBytes)) ⊢
      iprop(ptsTo64 bitsetMonoAddr (.own 1) 0#64 ∗ ptsTo64 bitsetAllocAddr (.own 1) 0#64 ∗
        ptsTo32 bitsetMonoPayloadAddr (.own 1) 0#32 ∗ ptsTo32 bitsetAllocSlotAddr (.own 1) 0#32 ∗
        ptsTo32 bitsetLatchAddr (.own 1) 0#32) := by
  have hstep : ∀ (base : BitVec 64) (bs : List (BitVec 8)), (leBytes32 0#32).length + bs.length ≤ 2 ^ 64 →
      fragPtsTo base (.own 1) (leBytes32 0#32 ++ bs) = Iris.Op.op (fragPtsTo base (.own 1) (leBytes32 0#32)) (fragPtsTo (base + 4#64) (.own 1) bs) :=
    fun base bs hle => by simpa [leBytes32_length] using fragPtsTo_append (addr := base) (dq := .own 1) (bs1 := leBytes32 0#32) (bs2 := bs) hle
  have hsplit : fragPtsTo bitsetMonoAddr (.own 1) bitsetZeroDataBytes =
      Iris.Op.op (fragPtsTo bitsetMonoAddr (.own 1) (leBytes32 0#32)) (Iris.Op.op (fragPtsTo (bitsetMonoAddr + 4#64) (.own 1) (leBytes32 0#32))
      (Iris.Op.op (fragPtsTo bitsetAllocAddr (.own 1) (leBytes32 0#32)) (Iris.Op.op (fragPtsTo (bitsetAllocAddr + 4#64) (.own 1) (leBytes32 0#32))
      (Iris.Op.op (fragPtsTo bitsetMonoPayloadAddr (.own 1) (leBytes32 0#32)) (Iris.Op.op (fragPtsTo bitsetAllocSlotAddr (.own 1) (leBytes32 0#32))
      (Iris.Op.op (fragPtsTo (bitsetMonoAddr + 24#64) (.own 1) (leBytes32 0#32)) (Iris.Op.op (fragPtsTo (bitsetMonoAddr + 28#64) (.own 1) (leBytes32 0#32))
      (fragPtsTo bitsetLatchAddr (.own 1) (leBytes32 0#32))))))))) := by
    unfold bitsetZeroDataBytes; simp only [List.append_assoc]
    rw [hstep _ _ (by decide), hstep _ _ (by decide), hstep _ _ (by decide), hstep _ _ (by decide),
        hstep _ _ (by decide), hstep _ _ (by decide), hstep _ _ (by decide), hstep _ _ (by decide)]
    simp only [bitsetMonoAddr, bitsetAllocAddr, bitsetMonoPayloadAddr, bitsetAllocSlotAddr, bitsetLatchAddr]; rfl
  rw [hsplit]; simp only [atTid_op, ownMtFrag_op, ← ptsTo32_eq]
  exact ((entails_ac (Q := iprop((ptsTo32 bitsetMonoAddr (.own 1) 0#32 ∗ ptsTo32 (bitsetMonoAddr + 4#64) (.own 1) 0#32) ∗
    (ptsTo32 bitsetAllocAddr (.own 1) 0#32 ∗ ptsTo32 (bitsetAllocAddr + 4#64) (.own 1) 0#32) ∗
    ((ptsTo32 bitsetMonoPayloadAddr (.own 1) 0#32 ∗ ptsTo32 bitsetAllocSlotAddr (.own 1) 0#32 ∗ ptsTo32 bitsetLatchAddr (.own 1) 0#32) ∗
      (ptsTo32 (bitsetMonoAddr + 24#64) (.own 1) 0#32 ∗ ptsTo32 (bitsetMonoAddr + 28#64) (.own 1) 0#32)))) (by ac_rfl)).trans
    (sep_mono (ptsTo64_of_ptsTo32 (Extra := Extra) bitsetMonoAddr (.own 1) 0#64)
      (sep_mono (ptsTo64_of_ptsTo32 (Extra := Extra) bitsetAllocAddr (.own 1) 0#64) sep_elim_left))).trans (entails_ac (by ac_rfl))

private theorem bitsetInitFrag_unpack {Extra : Nat → Iris.GFunctor} :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid bitsetInitFrag) ∗ erasedTrace) ⊢
      iprop(mtCpuLse ∗ bitsetEnv ∗ regsOwnAt mainTid (MachineRegs.ofState bitsetInitState) ∗ bitsetCloneRes ∗
        bitsetExitRes bitsetInitState.os.fs.entries ∗ ptsTo64 bitsetMonoAddr (.own 1) 0#64 ∗
        ptsTo64 bitsetAllocAddr (.own 1) 0#64 ∗ ptsTo32 bitsetMonoPayloadAddr (.own 1) 0#32 ∗
        ptsTo32 bitsetAllocSlotAddr (.own 1) 0#32 ∗ ptsTo32 bitsetLatchAddr (.own 1) 0#32) := by
  have hcode_bd : ∀ p ∈ bitsetCodeWordSegs, 4 * p.2.length ≤ 2 ^ 64 := fun p hp => by
    simpa [wordsToBytes_length] using bitsetCodeSegs_len_le (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have h1 := sep_mono (mtCpuLse_of_profile (Extra := Extra) (c := bitsetInitState.cpu) rfl)
    (monoR (P := regsOwnAt (Extra := Extra) mainTid (MachineRegs.ofState bitsetInitState))
      (monoR (P := tpidrOwnAt mainTid .discard 0#64) (monoR (P := ownMtFrag (atTid mainTid (fragSigAltStack {})))
        (monoR (P := ownMtFrag (atTid mainTid (fragSigMask 0#64))) (monoR (P := ownMtFrag (atTid mainTid (fragStdout [])))
          (monoR (P := ownMtFrag (atTid mainTid (fragStderr []))) (monoR (P := ownMtFrag (atTid mainTid (fragFsEntries (.own 1) bitsetInitState.os.fs.entries)))
            (sep_mono (bitsetInitData_unpack (Extra := Extra)) (bitsetCodeSegsFrag_unpack _ hcode_bd)))))))))
  exact (monoL (by unfold bitsetInitFrag bitsetCodeSegs; simp only [atTid_op, ownMtFrag_op, ← mtCpuProfileOwn_eq, ← regsOwnAt_eq, ← tpidrOwnAt_eq]; exact h1)).trans
    (entails_ac (by unfold bitsetEnv bitsetCloneRes bitsetExitRes; ac_rfl))

private theorem bitset_init_wp (Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop)
    (hpost_multi : ∀ ms' tr', ms'.shared.fs.entries = bitsetInitState.os.fs.entries →
      Φ_exit ms' (.exited { exitCode := 42#64, stdout := [], stderr := [], fs := ms'.shared.fs }) tr')
    (hpost_single : ∀ ms' tr', ms'.shared.fs.entries = bitsetInitState.os.fs.entries →
      Φ_exit ms' (.exited { exitCode := 11#64, stdout := [], stderr := [], fs := ms'.shared.fs }) tr') :
    iprop(singleThread (Extra := BitsetExampleExtra) (.own 1) ∗ ownMtFrag (atTid mainTid bitsetInitFrag) ∗
      erasedTrace ∗ exclMonAt mainTid none) ⊢
      |={⊤}=> wpGen Program.pureMem Φ_exit mainTid ⊤ bitsetInitState.pc := by
  rw [wpGen_eq]
  exact (((entails_ac (Q := iprop((ownMtFrag (atTid mainTid bitsetInitFrag) ∗ erasedTrace) ∗
    singleThread (.own 1) ∗ exclMonAt mainTid none)) (by ac_rfl)).trans (monoL bitsetInitFrag_unpack)).trans
    ((entails_ac (by ac_rfl)).trans (bitset_main_wp (Φ_exit := Φ_exit) hpost_multi hpost_single))).trans Iris.fupd_intro

/-! ### 7. Closed End-to-End Multi-Threaded Adequacy Theorems -/

public section

/-- Closed multi-threaded adequacy for the 2-thread `AtomicBitset` example under `Program.pureMem`:
every reachable state either still has a valid `MtStepU` step or cleanly terminates (`signal = none`,
empty `stdout`/`stderr`) with exit code `42` (worker spawned) or `11` (`SYS_clone` failed). -/
theorem atomicBitset_example_adequacy :
    ∀ ms' tr, MtStepsTrace Program.pureMem (MtState.ofSingle bitsetInitState) ms' tr →
      (∃ o, ProcessTerminated ms' o ∧ bitsetExitSpec ms' o tr) ∨
      (ms'.procStatus = .Running ∧ ∃ ms'', MtStepU Program.pureMem ms' ms'') :=
  mt_wpGen_adequacy_outcome_erased_excl (Extra := BitsetExampleExtra) (prog := Program.pureMem)
    (Φ_exit := bitsetExitSpec) (s0 := bitsetInitState) (f0 := atTid mainTid bitsetInitFrag)
    rfl bitsetInitState_userVaMapped bitsetInitState_sigInv bitsetInitFrag_mtRel
    bitsetInitFrag_tpidrDiscard bitsetInitFrag_ditRel
    (bitset_init_wp bitsetExitSpec
      (fun _ _ _ => ⟨rfl, rfl, rfl, Or.inl rfl⟩)
      (fun _ _ _ => ⟨rfl, rfl, rfl, Or.inr rfl⟩))
    bitsetInitFrag_exclMonUnknown (hhw := bitsetInitFrag_hwMonRel)

/-- Closed `ProcessPartialRunsTo` theorem for the 2-thread `AtomicBitset` example under
`Program.pureMem`, via `MtAdequacyUnified.mt_wp_adequacy_processPartialRunsTo_erased_excl`. -/
theorem atomicBitset_example_partialRunsTo :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle bitsetInitState)
      bitsetOutcomePost (fun _ => False) (fun _ _ => True) := by
  refine mt_wp_adequacy_processPartialRunsTo_erased_excl (Extra := BitsetExampleExtra)
    (prog := Program.pureMem) (post := bitsetOutcomePost) (oom := fun _ => False)
    (tracePost := fun _ _ => True) (s0 := bitsetInitState) (f0 := atTid mainTid bitsetInitFrag)
    rfl bitsetInitState_userVaMapped bitsetInitState_sigInv bitsetInitFrag_mtRel
    bitsetInitFrag_tpidrDiscard bitsetInitFrag_ditRel ?_ bitsetInitFrag_exclMonUnknown
    (hhw := bitsetInitFrag_hwMonRel)
  exact bitset_init_wp _ (fun _ _ _ => ⟨⟨rfl, rfl, rfl, Or.inl rfl⟩, trivial⟩)
    (fun _ _ _ => ⟨⟨rfl, rfl, rfl, Or.inr rfl⟩, trivial⟩)

end

end ProofLib.Arm64.Concurrent.Lib
