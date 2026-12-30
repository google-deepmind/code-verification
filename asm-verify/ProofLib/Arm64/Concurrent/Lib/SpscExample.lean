/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process.Semantics
public import AsmCore.Process.Elf64
public import ProofLib.Arm64.Concurrent.Lib.SpscRing
public import ProofLib.Arm64.Concurrent.Lib.FutexSync
public import ProofLib.Arm64.Concurrent.Lib.Steps
import ProofLib.Arm64.Concurrent.Lib.SyscallSteps
import ProofLib.Arm64.Concurrent.Lib.SpinLock
import ProofLib.Arm64.Concurrent.Lib.Ghost
import ProofLib.Arm64.Core.MtAdequacyUnified

/-!
# Closed End-to-End 2-Thread Lock-Free `SpscRing` Example (`SpscExample`)

A self-contained, closed end-to-end multi-threaded AArch64 machine-code example executing under
`Program.pureMem` with real `SYS_clone` thread creation, `SYS_exit`, `SYS_exit_group`, and ZERO
locks or RMW instructions (`CAS`/`LDADD`/`SWP`/`LDXR`/`STXR`):

- Main (tid 1) initializes a capacity-2 (`k = 1`) SPSC ring buffer via `spscRingNewWords`
  (`spscRing_new`), allocates a one-shot `FutexLatch` carrying `spscProducer γ [cell1, cell2]`,
  and spawns a Producer worker via `SYS_clone` (`wpStop_clone_first`).
- Producer (tid 2) writes `10` to `cell1`, pushes `cell1` via `spscPushWords 1` (`spsc_push`,
  transferring `ptsTo32 cell1 (.own 1) 10#32`), writes `22` to `cell2`, pushes `cell2`
  (transferring `ptsTo32 cell2 (.own 1) 22#32`), signals the join latch (`futexLatch_signal`,
  depositing `spscProducer γ [cell1, cell2]`), and exits via `SYS_exit` (`wpStop_exit_thread`).
- Consumer (tid 1) pops `a1` via `spscPopWords 1` (`spsc_pop`), reads `w1 := *a1` using the
  transferred `ptsTo32` ownership, pops `a2`, reads `w2 := *a2`, joins Producer via
  `futexLatch_wait`, applies `spsc_fifo_prefix` to prove strict FIFO order
  `[a1, a2] <+: [cell1, cell2]` (hence `w1 = 10` and `w2 = 22`), computes the non-commutative
  combination `2 * w1 + w2 = 42`, and exits cleanly via `SYS_exit_group(42)` (or `11` on
  `SYS_clone` failure).
-/

open Arm64 Arm64.Process AtomSep AtomSep.MtIris Iris Iris.BI

namespace ProofLib.Arm64.Concurrent.Lib

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Associative (BIBase.sep (PROP := MtIPropFor Extra)) :=
  ⟨fun P Q R => (BI.sep_assoc (P := P) (Q := Q) (R := R)).to_eq⟩

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Commutative (BIBase.sep (PROP := MtIPropFor Extra)) :=
  ⟨fun P Q => (BI.sep_comm (P := P) (Q := Q)).to_eq⟩

local macro "sep_ac" : tactic => `(tactic| exact BIBase.Entails.of_eq (by ac_rfl))
local macro "sep_ac" "[" ids:ident,* "]" : tactic =>
  `(tactic| exact BIBase.Entails.of_eq (by dsimp only [$[$ids:ident],*]; ac_rfl))

local infixr:70 " ⊙ " => Iris.ORA.op

/-! ## Section 1: Concrete 2-Thread Machine Program & Initial State -/

public section

@[expose] def spscMainAddr   : BitVec 64 := 0x10000#64
@[expose] def spscWorkerAddr : BitVec 64 := 0x10100#64
@[expose] def spscFailAddr   : BitVec 64 := 0x10180#64
@[expose] def spscNewAddr    : BitVec 64 := 0x10200#64
@[expose] def spscPushAddr   : BitVec 64 := 0x10240#64
@[expose] def spscPopAddr    : BitVec 64 := 0x10280#64
@[expose] def spscSigAddr    : BitVec 64 := 0x102c0#64
@[expose] def spscWaitAddr   : BitVec 64 := 0x10300#64

@[expose] def spscRingAddr   : BitVec 64 := 0x20000#64
@[expose] def spscCell1Addr  : BitVec 64 := 0x20018#64
@[expose] def spscCell2Addr  : BitVec 64 := 0x2001c#64
@[expose] def spscDoneAddr   : BitVec 64 := 0x20020#64

/-- Main thread (`0x10000`, 22 instructions): initialize ring via `spscRingNewWords`, spawn
producer via `SYS_clone`, pop two message pointers via `spscPopWords 1`, dereference both,
join producer via `futexLatchWaitWords`, compute `2 * w1 + w2`, and call `SYS_exit_group`. -/
@[expose] def spscMainWords : List (BitVec 32) :=
  [ 0xd2a00040#32, -- 0x10000: movz x0, #2, lsl #16        (spscRingAddr = 0x20000)
    0x9400007f#32, -- 0x10004: bl   +0x1fc                 (spscNewAddr  = 0x10200)
    0xd2a00020#32, -- 0x10008: movz x0, #1, lsl #16        (0x10000)
    0x913c0000#32, -- 0x1000c: add  x0, x0, #0xf00         (CLONE_THREAD_REQUIRED = 0x10f00)
    0xd2800001#32, -- 0x10010: movz x1, #0                 (child_stack = 0)
    0xd2801b88#32, -- 0x10014: movz x8, #220               (SYS_CLONE)
    0xd4000001#32, -- 0x10018: svc  #0
    0xb4000720#32, -- 0x1001c: cbz  x0, +0xe4              (child -> spscWorkerAddr = 0x10100)
    0xb7f80b00#32, -- 0x10020: tbnz x0, #63, +0x160        (err   -> spscFailAddr   = 0x10180)
    0xd2a00040#32, -- 0x10024: movz x0, #2, lsl #16        (spscRingAddr)
    0x94000096#32, -- 0x10028: bl   +0x258                 (spscPopAddr  = 0x10280)
    0xb9400033#32, -- 0x1002c: ldr  w19, [x1]              (w1 = *a1)
    0xd2a00040#32, -- 0x10030: movz x0, #2, lsl #16        (spscRingAddr)
    0x94000093#32, -- 0x10034: bl   +0x24c                 (spscPopAddr  = 0x10280)
    0xb9400034#32, -- 0x10038: ldr  w20, [x1]              (w2 = *a2)
    0xd2a00040#32, -- 0x1003c: movz x0, #2, lsl #16
    0x91008000#32, -- 0x10040: add  x0, x0, #0x20          (spscDoneAddr = 0x20020)
    0x940000af#32, -- 0x10044: bl   +0x2bc                 (spscWaitAddr = 0x10300)
    0x8b130260#32, -- 0x10048: add  x0, x19, x19           (2 * w1)
    0x8b140000#32, -- 0x1004c: add  x0, x0, x20            (2 * w1 + w2 = 42)
    0xd2800bc8#32, -- 0x10050: movz x8, #94                (SYS_EXIT_GROUP)
    0xd4000001#32  -- 0x10054: svc  #0
  ]

/-- Worker thread (`0x10100`, 16 instructions): initialize `cell1 := 10`, push `cell1`,
initialize `cell2 := 22`, push `cell2`, signal the join latch, and call `SYS_exit(0)`. -/
@[expose] def spscWorkerWords : List (BitVec 32) :=
  [ 0xd2a00040#32, -- 0x10100: movz x0, #2, lsl #16        (spscRingAddr = 0x20000)
    0x91006001#32, -- 0x10104: add  x1, x0, #0x18          (spscCell1Addr = 0x20018)
    0x52800143#32, -- 0x10108: movz w3, #10
    0xb9000023#32, -- 0x1010c: str  w3, [x1]               (*cell1 = 10)
    0x9400004c#32, -- 0x10110: bl   +0x130                 (spscPushAddr = 0x10240)
    0xd2a00040#32, -- 0x10114: movz x0, #2, lsl #16        (spscRingAddr = 0x20000)
    0x91007001#32, -- 0x10118: add  x1, x0, #0x1c          (spscCell2Addr = 0x2001c)
    0x528002c3#32, -- 0x1011c: movz w3, #22
    0xb9000023#32, -- 0x10120: str  w3, [x1]               (*cell2 = 22)
    0x94000047#32, -- 0x10124: bl   +0x11c                 (spscPushAddr = 0x10240)
    0xd2a00040#32, -- 0x10128: movz x0, #2, lsl #16
    0x91008000#32, -- 0x1012c: add  x0, x0, #0x20          (spscDoneAddr = 0x20020)
    0x94000064#32, -- 0x10130: bl   +0x190                 (spscSigAddr  = 0x102c0)
    0xd2800000#32, -- 0x10134: movz x0, #0
    0xd2800ba8#32, -- 0x10138: movz x8, #93                (SYS_EXIT)
    0xd4000001#32  -- 0x1013c: svc  #0
  ]

/-- Clone-failed exit stub (`0x10180`, 3 instructions): `SYS_exit_group(11)` (`EAGAIN`). -/
@[expose] def spscFailWords : List (BitVec 32) :=
  [ 0xd2800160#32, -- 0x10180: movz x0, #11
    0xd2800bc8#32, -- 0x10184: movz x8, #94                (SYS_EXIT_GROUP)
    0xd4000001#32  -- 0x10188: svc  #0
  ]

@[expose] def spscCodeSegs : List (BitVec 64 × List (BitVec 8)) :=
  [ (spscMainAddr,   wordsToBytes spscMainWords),
    (spscWorkerAddr, wordsToBytes spscWorkerWords),
    (spscFailAddr,   wordsToBytes spscFailWords),
    (spscNewAddr,    wordsToBytes spscRingNewWords),
    (spscPushAddr,   wordsToBytes (spscPushWords 1)),
    (spscPopAddr,    wordsToBytes (spscPopWords 1)),
    (spscSigAddr,    wordsToBytes futexLatchSignalWords),
    (spscWaitAddr,   wordsToBytes futexLatchWaitWords) ]

@[expose] def spscLookupCodeSeg : List (BitVec 64 × List (BitVec 8)) → BitVec 64 → Option (BitVec 8)
  | [], _ => none
  | (base, bs) :: rest, a =>
      if h : (a - base).toNat < bs.length then some (bs[(a - base).toNat]'h)
      else spscLookupCodeSeg rest a

@[expose] def spscInitPerm (a : BitVec 64) : Option Perm :=
  if 0x10000 ≤ a.toNat ∧ a.toNat < 0x10400 then some .rx
  else if 0x20000 ≤ a.toNat ∧ a.toNat < 0x20024 then some .rw
  else none

@[expose] def spscInitBytes (a : BitVec 64) : BitVec 8 :=
  (spscLookupCodeSeg spscCodeSegs a).getD 0#8

@[expose] def spscInitFds (fd : BitVec 64) : Option FdEntry :=
  if fd == 0#64 then some { accMode := .rdonly, kind := .stdio }
  else if fd == 1#64 || fd == 2#64 then some { accMode := .wronly, kind := .stdio }
  else none

/-- Initial single-threaded AArch64 machine state for the 2-thread SPSC ring example. -/
@[expose] def spscInitState : Arm64.State :=
  { sp := 0x40000#64,
    pc := spscMainAddr,
    mem := Mem.ofFn spscInitBytes spscInitPerm,
    os := { fs := AsmCore.Process.initFsState {} } }

/-- Termination specification for the 2-thread SPSC ring example:
- clean normal exit (`signal = none`, empty `stdout`/`stderr`, never OOM/fault/halt);
- exact exit code `42` (`2 * 10 + 22`, witnessing strict FIFO order) whenever `SYS_clone` spawned
  the producer;
- exit code `11` (`EAGAIN`) whenever `SYS_clone` failed. -/
@[expose] def spscExitSpec (_ms' : MtState) (term : TermOutcome) (_tr : List Arm64.Effect) : Prop :=
  ∃ out : ProcessOutcome,
    term = .exited out ∧
    out.signal = none ∧
    out.stdout = [] ∧
    out.stderr = [] ∧
    (out.exitCode = 42#64 ∨ out.exitCode = 11#64)

/-- State-independent outcome postcondition for `ProcessPartialRunsTo`. -/
@[expose] def spscOutcomePost (out : ProcessOutcome) : Prop :=
  out.signal = none ∧
  out.stdout = [] ∧
  out.stderr = [] ∧
  (out.exitCode = 42#64 ∨ out.exitCode = 11#64)

end

/-! ## Section 2: Ghost Camera, Persistent Environment, & Framing Helpers -/

private abbrev SpscExExtra : Nat → Iris.GFunctor :=
  consExtra SpscGhostUR (consExtra (OneShotUR Unit) (consExtra ExclTokUR emptyExtra))

private def spscRingNs : AtomSep.MtIris.Namespace := nsLeft nsRoot
private def spscDoneNs : AtomSep.MtIris.Namespace := nsRight nsRoot

/-- Ring message payload: transfers exclusive 32-bit cell ownership with its written value
(`10` for `cell1`, `22` for `cell2`). -/
private def spscMsgPhi {Extra : Nat → Iris.GFunctor} (v : BitVec 64) : MtIPropFor Extra :=
  iprop(∃ w : BitVec 32,
    ⌜(v = spscCell1Addr ∧ w = 10#32) ∨ (v = spscCell2Addr ∧ w = 22#32)⌝ ∗
    ptsTo32 v (.own 1) w)

private theorem spscMsgPhi_cell1 {Extra : Nat → Iris.GFunctor} :
    ptsTo32 (Extra := Extra) spscCell1Addr (.own 1) 10#32 ⊢ spscMsgPhi spscCell1Addr :=
  BI.exists_intro_trans 10#32 (BI.emp_sep.2.trans (BI.sep_mono (BI.pure_intro (Or.inl ⟨rfl, rfl⟩)) .rfl))

private theorem spscMsgPhi_cell2 {Extra : Nat → Iris.GFunctor} :
    ptsTo32 (Extra := Extra) spscCell2Addr (.own 1) 22#32 ⊢ spscMsgPhi spscCell2Addr :=
  BI.exists_intro_trans 22#32 (BI.emp_sep.2.trans (BI.sep_mono (BI.pure_intro (Or.inr ⟨rfl, rfl⟩)) .rfl))

private abbrev spscAllCode {Extra : Nat → Iris.GFunctor} : MtIPropFor Extra :=
  iprop(codeWords spscMainAddr spscMainWords ∗
        codeWords spscWorkerAddr spscWorkerWords ∗
        codeWords spscFailAddr spscFailWords ∗
        codeWords spscNewAddr spscRingNewWords ∗
        codeWords spscPushAddr (spscPushWords 1) ∗
        codeWords spscPopAddr (spscPopWords 1) ∗
        codeWords spscSigAddr futexLatchSignalWords ∗
        codeWords spscWaitAddr futexLatchWaitWords)

private abbrev spscPreEnv {Extra : Nat → Iris.GFunctor} : MtIPropFor Extra :=
  iprop(spscAllCode ∗ erasedTrace)

private abbrev spscEnv {Extra : Nat → Iris.GFunctor}
    [InConstG Extra SpscGhostUR] [InConstG Extra (OneShotUR Unit)] [InConstG Extra ExclTokUR]
    (γ : SpscHandle) (γd : LatchHandle) : MtIPropFor Extra :=
  iprop(spscAllCode ∗ isSpscRing spscRingNs spscRingAddr 1 γ spscMsgPhi ∗
        isFutexLatch spscDoneNs γd spscDoneAddr (spscProducer γ [spscCell1Addr, spscCell2Addr]) ∗
        erasedTrace)

private abbrev spscIo {Extra : Nat → Iris.GFunctor}
    (entries : AsmCore.FsPath → Option AsmCore.FsEntry) : MtIPropFor Extra :=
  iprop(ownMtFrag (atTid mainTid (fragStdout [])) ∗
        ownMtFrag (atTid mainTid (fragStderr [])) ∗
        ownMtFrag (atTid mainTid (fragFsEntries (.own 1) entries)))

private abbrev spscInitTls {Extra : Nat → Iris.GFunctor} : MtIPropFor Extra :=
  iprop(tpidrOwnAt mainTid .discard 0#64 ∗
        ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
        ownMtFrag (atTid mainTid (fragSigMask 0#64)))

private theorem spscAllCode_main {E} : spscAllCode (Extra := E) ⊢ codeWords spscMainAddr spscMainWords := BI.sep_elim_left
private theorem spscAllCode_worker {E} : spscAllCode (Extra := E) ⊢ codeWords spscWorkerAddr spscWorkerWords := BI.sep_elim_right.trans BI.sep_elim_left
private theorem spscAllCode_fail {E} : spscAllCode (Extra := E) ⊢ codeWords spscFailAddr spscFailWords := by
  exact BI.sep_elim_right.trans (BI.sep_elim_right.trans BI.sep_elim_left)
private theorem spscAllCode_new {E} : spscAllCode (Extra := E) ⊢ codeWords spscNewAddr spscRingNewWords := by
  exact BI.sep_elim_right.trans (BI.sep_elim_right.trans (BI.sep_elim_right.trans BI.sep_elim_left))
private theorem spscAllCode_push {E} : spscAllCode (Extra := E) ⊢ codeWords spscPushAddr (spscPushWords 1) := by
  exact BI.sep_elim_right.trans (BI.sep_elim_right.trans (BI.sep_elim_right.trans (BI.sep_elim_right.trans BI.sep_elim_left)))
private theorem spscAllCode_pop {E} : spscAllCode (Extra := E) ⊢ codeWords spscPopAddr (spscPopWords 1) := by
  exact BI.sep_elim_right.trans (BI.sep_elim_right.trans (BI.sep_elim_right.trans (BI.sep_elim_right.trans (BI.sep_elim_right.trans BI.sep_elim_left))))
private theorem spscAllCode_sig {E} : spscAllCode (Extra := E) ⊢ codeWords spscSigAddr futexLatchSignalWords := by
  exact BI.sep_elim_right.trans (BI.sep_elim_right.trans (BI.sep_elim_right.trans (BI.sep_elim_right.trans (BI.sep_elim_right.trans (BI.sep_elim_right.trans BI.sep_elim_left)))))
private theorem spscAllCode_wait {E} : spscAllCode (Extra := E) ⊢ codeWords spscWaitAddr futexLatchWaitWords := by
  exact BI.sep_elim_right.trans (BI.sep_elim_right.trans (BI.sep_elim_right.trans (BI.sep_elim_right.trans (BI.sep_elim_right.trans (BI.sep_elim_right.trans BI.sep_elim_right)))))

section EnvProjections
variable {E : Nat → Iris.GFunctor} [InConstG E SpscGhostUR] [InConstG E (OneShotUR Unit)] [InConstG E ExclTokUR] {γ : SpscHandle} {γd : LatchHandle}
private theorem spscEnv_word {base ws} (h : spscAllCode (Extra := E) ⊢ codeWords base ws) :
    spscEnv (Extra := E) γ γd ⊢ iprop(codeWords base ws ∗ erasedTrace) := BI.sep_mono h (BI.sep_elim_right.trans BI.sep_elim_right)
private theorem spscEnv_push : spscEnv (Extra := E) γ γd ⊢ iprop(codeWords spscPushAddr (spscPushWords 1) ∗ isSpscRing spscRingNs spscRingAddr 1 γ spscMsgPhi ∗ erasedTrace) :=
  BI.sep_mono spscAllCode_push (BI.sep_mono .rfl BI.sep_elim_right)
private theorem spscEnv_pop : spscEnv (Extra := E) γ γd ⊢ iprop(codeWords spscPopAddr (spscPopWords 1) ∗ isSpscRing spscRingNs spscRingAddr 1 γ spscMsgPhi ∗ erasedTrace) :=
  BI.sep_mono spscAllCode_pop (BI.sep_mono .rfl BI.sep_elim_right)
private theorem spscEnv_sig : spscEnv (Extra := E) γ γd ⊢ iprop(codeWords spscSigAddr futexLatchSignalWords ∗ isFutexLatch spscDoneNs γd spscDoneAddr (spscProducer γ [spscCell1Addr, spscCell2Addr]) ∗ erasedTrace) :=
  BI.sep_mono spscAllCode_sig BI.sep_elim_right
private theorem spscEnv_wait : spscEnv (Extra := E) γ γd ⊢ iprop(codeWords spscWaitAddr futexLatchWaitWords ∗ isFutexLatch spscDoneNs γd spscDoneAddr (spscProducer γ [spscCell1Addr, spscCell2Addr]) ∗ erasedTrace) :=
  BI.sep_mono spscAllCode_wait BI.sep_elim_right
private theorem spscEnv_ring : spscEnv (Extra := E) γ γd ⊢ isSpscRing spscRingNs spscRingAddr 1 γ spscMsgPhi :=
  BI.sep_elim_right.trans BI.sep_elim_left
end EnvProjections

private theorem spscFreeSlots_two {Extra : Nat → Iris.GFunctor} (ringAddr : BitVec 64)
    (v0 v1 : BitVec 64) :
    iprop(ptsTo64 (spscSlotAddr ringAddr 0) (.own 1) v0 ∗
          ptsTo64 (spscSlotAddr ringAddr 1) (.own 1) v1) ⊢
      spscFreeSlots (Extra := Extra) ringAddr (2 ^ 1) :=
  (BI.sep_mono (BI.emp_sep.2.trans ((BI.sep_mono (spscFreeSlots_zero ringAddr) .rfl).trans
    (spscFreeSlots_succ ringAddr 0 v0))) .rfl).trans (spscFreeSlots_succ ringAddr 1 v1)

private theorem sep_pure_elim {Extra : Nat → Iris.GFunctor} {φ : Prop}
    {P Q : MtIPropFor Extra} (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  (BI.sep_mono (BI.pure_elim' fun hp => BI.wand_intro_left (BI.sep_elim_left.trans (h hp))) .rfl).trans
    (BI.wand_elim_left (P := P) (Q := Q))

private theorem sep_exists_elim_l {Extra : Nat → Iris.GFunctor} {α : Type}
    {Φ : α → MtIPropFor Extra} {R Q : MtIPropFor Extra} (h : ∀ a, iprop(Φ a ∗ R) ⊢ Q) :
    iprop((∃ a, Φ a) ∗ R) ⊢ Q :=
  BI.sep_comm.1.trans (BI.sep_exists_left.1.trans (BI.exists_elim fun a => BI.sep_comm.1.trans (h a)))

private theorem sep_or_elim_l {Extra : Nat → Iris.GFunctor} {A B R Q : MtIPropFor Extra}
    (h1 : iprop(A ∗ R) ⊢ Q) (h2 : iprop(B ∗ R) ⊢ Q) : iprop((A ∨ B) ∗ R) ⊢ Q :=
  BI.sep_comm.1.trans (BI.sep_or_left.1.trans
    (BI.or_elim (BI.sep_comm.1.trans h1) (BI.sep_comm.1.trans h2)))

private theorem env_step_dup {Extra : Nat → Iris.GFunctor} {Env Q : MtIPropFor Extra}
    [Persistent Env] (h : Env ⊢ Q) : Env ⊢ iprop(Q ∗ Env) :=
  BI.persistent_sep_dup_mp.trans (BI.sep_mono h .rfl)

private theorem step_pure_env {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {base pc pc' : BitVec 64} {ws : List (BitVec 32)}
    {w : BitVec 32} {rb rb' : MachineRegs} {Env R : MtIPropFor Extra} [Persistent Env]
    (hEnv : Env ⊢ iprop(codeWords base ws ∗ erasedTrace))
    (i : Nat) (hget : ws[i]? = some w) (haddr : pc = base + BitVec.ofNat 64 (4 * i))
    (halign : pc.toNat % 4 = 0) (heval : evalPureWord? pc w rb = some (pc', rb'))
    (hcont : iprop(Env ∗ regsOwnAt tid rb' ∗ R) ⊢ wpStop prog stop tid E pc') :
    iprop(Env ∗ regsOwnAt tid rb ∗ R) ⊢ wpStop prog stop tid E pc := by
  rw [← wpModeStop_div]
  refine wpModeStop_step_run (m := .div) (wpOneStep_evalPureWord halign heval) (R := iprop(Env ∗ R))
    ((BI.sep_mono (env_step_dup (hEnv.trans (BI.sep_mono (codeWords_lookup i hget haddr) .rfl))) .rfl).trans (by sep_ac)) ?_
  rw [wpModeStop_div]; exact (by sep_ac : _ ⊢ _).trans hcont

private theorem step_ldr32_env {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {base pc ea off : BitVec 64} {ws : List (BitVec 32)}
    {w v : BitVec 32} {rn rt : Reg} {dq : DFrac} {rb : MachineRegs} {Env R : MtIPropFor Extra} [Persistent Env]
    (hEnv : Env ⊢ iprop(codeWords base ws ∗ erasedTrace))
    (i : Nat) (hget : ws[i]? = some w) (haddr : pc = base + BitVec.ofNat 64 (4 * i))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode w = some (.ldr .W32 .W32 false rt (.Offset rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + off = ea)
    (hcont : iprop(Env ∗ regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) ∗ ptsTo32 ea dq v ∗ R) ⊢
        wpStop prog stop tid E (pc + 4#64)) :
    iprop(Env ∗ regsOwnAt tid rb ∗ ptsTo32 ea dq v ∗ R) ⊢ wpStop prog stop tid E pc := by
  rw [← wpModeStop_div]
  refine wpModeStop_step_run (m := .div) (wpOneStep_ldr32 (dq := dq) (v := v) halign hdec hrn hea)
    (R := iprop(Env ∗ R))
    ((BI.sep_mono (env_step_dup (hEnv.trans (BI.sep_mono (codeWords_lookup i hget haddr) .rfl))) .rfl).trans (by sep_ac)) ?_
  rw [wpModeStop_div]; exact (by sep_ac : _ ⊢ _).trans hcont

private theorem step_str32_env {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {base pc ea off : BitVec 64} {ws : List (BitVec 32)}
    {w old : BitVec 32} {rn rt : Reg} {rb : MachineRegs} {r : ExclRes} {Env R : MtIPropFor Extra} [Persistent Env]
    (hEnv : Env ⊢ iprop(codeWords base ws ∗ erasedTrace))
    (i : Nat) (hget : ws[i]? = some w) (haddr : pc = base + BitVec.ofNat 64 (4 * i))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode w = some (.str .W32 rt (.Offset rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + off = ea)
    (hcont : iprop(Env ∗ regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) ((rb.readReg64 rt).truncate 32) ∗
        exclMonAt tid none ∗ R) ⊢ wpStop prog stop tid E (pc + 4#64)) :
    iprop(Env ∗ regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) old ∗ exclMonAt tid r ∗ R) ⊢
      wpStop prog stop tid E pc := by
  rw [← wpModeStop_div]
  refine wpModeStop_step_run (m := .div) (wpOneStep_str32 (old := old) (r := r) halign hdec hrn hea)
    (R := iprop(Env ∗ R))
    ((BI.sep_mono (env_step_dup (hEnv.trans (BI.sep_mono (codeWords_lookup i hget haddr) .rfl))) .rfl).trans (by sep_ac)) ?_
  rw [wpModeStop_div]; exact (by sep_ac : _ ⊢ _).trans hcont

private theorem spscRing_new_env {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {ringAddr newPc retPc : BitVec 64}
    {k : Nat} {oldHead oldTail : BitVec 32} {Φ : BitVec 64 → MtIPropFor Extra}
    {Env R : MtIPropFor Extra} [Persistent Env] {rb : MachineRegs} {r : ExclRes}
    (hEnv : Env ⊢ iprop(codeWords newPc spscRingNewWords ∗ erasedTrace))
    (halign : newPc.toNat % 4 = 0) (hk1 : 1 ≤ k) (hk16 : k ≤ 16)
    (hring : ringAddr.toNat % 8 = 0) (hva : ringAddr.toNat + 8 + 8 * 2 ^ k ≤ USER_VA_LIMIT)
    (hx0 : rb.x0 = ringAddr) (hret : rb.x30 = retPc)
    (hcont : ∀ (γ : SpscHandle) (rb' : MachineRegs), PreservesCalleeRegs rb rb' →
        iprop(Env ∗ isSpscRing N ringAddr k γ Φ ∗ regsOwnAt tid rb' ∗ exclMonAt tid none ∗
              spscProducer γ [] ∗ spscConsumer γ [] ∗ R) ⊢ wpStop prog stop tid E retPc) :
    iprop(Env ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsTo32 ringAddr (.own 1) oldHead ∗ ptsTo32 (ringAddr + 4#64) (.own 1) oldTail ∗
          spscFreeSlots ringAddr (2 ^ k) ∗ R) ⊢ wpStop prog stop tid E newPc := by
  rw [← wpModeStop_div]
  have hwand : iprop(Env ∗ R) ⊢ iprop(∀ γ rb', ⌜PreservesCalleeRegs rb rb'⌝ -∗
      isSpscRing N ringAddr k γ Φ -∗ spscProducer γ [] -∗ spscConsumer γ [] -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗ wpModeStop .div prog stop tid E rb.x30) := by
    refine BI.forall_intro fun γ => BI.forall_intro fun rb' => BI.wand_intro_left (sep_pure_elim fun hp => ?_)
    refine BI.wand_intro_left (BI.wand_intro_left (BI.wand_intro_left (BI.wand_intro_left (BI.wand_intro_left ?_))))
    rw [wpModeStop_div, hret]; exact (by sep_ac : _ ⊢ _).trans (hcont γ rb' hp)
  have hstep := spscRing_new (Extra := Extra) (m := .div) (prog := prog) (stop := stop)
    (tid := tid) (N := N) (E := E) (ringAddr := ringAddr) (newPc := newPc) (k := k)
    (oldHead := oldHead) (oldTail := oldTail) (Φ := Φ) (rb := rb) (r := r) halign hk1 hk16 hring hva hx0
  exact ((BI.sep_mono (env_step_dup hEnv) .rfl).trans (by sep_ac)).trans
    ((BI.sep_mono .rfl (BI.sep_mono .rfl (BI.sep_mono .rfl (BI.sep_mono .rfl
      (BI.sep_mono .rfl (BI.sep_mono .rfl (BI.sep_mono .rfl hwand))))))).trans hstep)

private theorem spsc_push_env {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {ringAddr pushPc retPc val : BitVec 64}
    {k : Nat} {γ : SpscHandle} {Φ : BitVec 64 → MtIPropFor Extra} {pushed : List (BitVec 64)}
    {Env R : MtIPropFor Extra} [Persistent Env] {rb : MachineRegs} {r : ExclRes}
    (hEnv : Env ⊢ iprop(codeWords pushPc (spscPushWords k) ∗ isSpscRing N ringAddr k γ Φ ∗ erasedTrace))
    (halign : pushPc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = ringAddr)
    (hx1 : rb.x1 = val) (hret : rb.x30 = retPc)
    (hcont : ∀ rb', PreservesCalleeRegs rb rb' →
        iprop(Env ∗ regsOwnAt tid rb' ∗ exclMonAt tid none ∗ spscProducer γ (pushed ++ [val]) ∗ R) ⊢
          wpStop prog stop tid E retPc) :
    iprop(Env ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ spscProducer γ pushed ∗ Φ val ∗ R) ⊢
      wpStop prog stop tid E pushPc := by
  have hwand : iprop(Env ∗ R) ⊢ iprop(∀ rb', ⌜PreservesCalleeRegs rb rb'⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗ spscProducer γ (pushed ++ [val]) -∗
      wpStop prog stop tid E rb.x30) := by
    refine BI.forall_intro fun rb' => BI.wand_intro_left (sep_pure_elim fun hp => ?_)
    refine BI.wand_intro_left (BI.wand_intro_left (BI.wand_intro_left ?_))
    rw [hret]; exact (by sep_ac : _ ⊢ _).trans (hcont rb' hp)
  have hstep := spsc_push (Extra := Extra) (prog := prog) (stop := stop) (tid := tid) (N := N) (E := E)
    (ringAddr := ringAddr) (pushPc := pushPc) (val := val) (k := k) (γ := γ) (Φ := Φ)
    (pushed := pushed) (rb := rb) (r := r) halign hsub hx0 hx1
  exact ((BI.sep_mono (env_step_dup hEnv) .rfl).trans (by sep_ac)).trans
    ((BI.sep_mono .rfl (BI.sep_mono .rfl (BI.sep_mono .rfl (BI.sep_mono .rfl
      (BI.sep_mono .rfl (BI.sep_mono .rfl (BI.sep_mono .rfl hwand))))))).trans hstep)

private theorem spsc_pop_env {Extra : Nat → Iris.GFunctor} [InConstG Extra SpscGhostUR]
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {ringAddr popPc retPc : BitVec 64}
    {k : Nat} {γ : SpscHandle} {Φ : BitVec 64 → MtIPropFor Extra} {popped : List (BitVec 64)}
    {Env R : MtIPropFor Extra} [Persistent Env] {rb : MachineRegs} {r : ExclRes}
    (hEnv : Env ⊢ iprop(codeWords popPc (spscPopWords k) ∗ isSpscRing N ringAddr k γ Φ ∗ erasedTrace))
    (halign : popPc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = ringAddr) (hret : rb.x30 = retPc)
    (hcont : ∀ rb', PreservesCalleeRegs rb rb' →
        iprop(Env ∗ regsOwnAt tid rb' ∗ exclMonAt tid none ∗
              spscConsumer γ (popped ++ [rb'.x1]) ∗ Φ rb'.x1 ∗ R) ⊢ wpStop prog stop tid E retPc) :
    iprop(Env ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ spscConsumer γ popped ∗ R) ⊢
      wpStop prog stop tid E popPc := by
  have hwand : iprop(Env ∗ R) ⊢ iprop(∀ rb', ⌜PreservesCalleeRegs rb rb'⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗ spscConsumer γ (popped ++ [rb'.x1]) -∗
      Φ rb'.x1 -∗ wpStop prog stop tid E rb.x30) := by
    refine BI.forall_intro fun rb' => BI.wand_intro_left (sep_pure_elim fun hp => ?_)
    refine BI.wand_intro_left (BI.wand_intro_left (BI.wand_intro_left (BI.wand_intro_left ?_)))
    rw [hret]; exact (by sep_ac : _ ⊢ _).trans (hcont rb' hp)
  have hstep := spsc_pop (Extra := Extra) (prog := prog) (stop := stop) (tid := tid) (N := N) (E := E)
    (ringAddr := ringAddr) (popPc := popPc) (k := k) (γ := γ) (Φ := Φ) (popped := popped)
    (rb := rb) (r := r) halign hsub hx0
  exact ((BI.sep_mono (env_step_dup hEnv) .rfl).trans (by sep_ac)).trans
    ((BI.sep_mono .rfl (BI.sep_mono .rfl (BI.sep_mono .rfl (BI.sep_mono .rfl
      (BI.sep_mono .rfl (BI.sep_mono .rfl hwand)))))).trans hstep)

/-! ## Section 3: Per-Thread Weakest Precondition Proofs -/

private theorem spsc_worker_wp {Extra : Nat → Iris.GFunctor}
    [InConstG Extra SpscGhostUR] [InConstG Extra (OneShotUR Unit)] [InConstG Extra ExclTokUR]
    {stop : MtState → List Arm64.Effect → Prop}
    {childTid : Tid} (hchild : 2 ≤ childTid)
    {γ : SpscHandle} {γd : LatchHandle} {rb0 : MachineRegs} {r0 : ExclRes} :
    iprop(spscEnv γ γd ∗ regsOwnAt childTid rb0 ∗ exclMonAt childTid r0 ∗
          spscProducer γ [] ∗ latchSignaler γd ∗
          ptsTo32 spscCell1Addr (.own 1) 0#32 ∗ ptsTo32 spscCell2Addr (.own 1) 0#32) ⊢
      wpStop (Extra := Extra) Program.pureMem stop childTid ⊤ spscWorkerAddr := by
  have hW := spscEnv_word (E := Extra) (γ := γ) (γd := γd) spscAllCode_worker
  have hP := spscEnv_push (E := Extra) (γ := γ) (γd := γd)
  have hS := spscEnv_sig (E := Extra) (γ := γ) (γd := γd)
  -- 0x10100..0x10110: write 10 to cell1 and push `spscCell1Addr`
  let rw0 := rb0.writeReg64 (.gpr 0#5) spscRingAddr
  let rw1 := rw0.writeReg64 (.gpr 1#5) spscCell1Addr
  let rw2 := rw1.writeReg64 (.gpr 3#5) 10#64
  refine step_pure_env hW 0 rfl (by decide) (by decide) (rb' := rw0) (pc' := 0x10104#64) (by rfl) ?_
  refine step_pure_env hW 1 rfl (by decide) (by decide) (rb' := rw1) (pc' := 0x10108#64) (by rfl) ?_
  refine step_pure_env hW 2 rfl (by decide) (by decide) (rb' := rw2) (pc' := 0x1010c#64) (by rfl) ?_
  refine .trans (by sep_ac : _ ⊢ iprop(spscEnv γ γd ∗ regsOwnAt childTid rw2 ∗
      ptsTo32 spscCell1Addr (.own 1) 0#32 ∗ exclMonAt childTid r0 ∗
      (spscProducer γ [] ∗ latchSignaler γd ∗ ptsTo32 spscCell2Addr (.own 1) 0#32))) ?_
  refine step_str32_env hW (rn := .gpr 1#5) (rt := .gpr 3#5) (off := 0#64)
    3 rfl (by decide) (by decide) (by decide) (by decide) (by rfl) ?_
  refine step_pure_env hW 4 rfl (by decide) (by decide)
    (rb' := rw2.writeReg64 (.gpr 30#5) 0x10114#64) (pc' := spscPushAddr) (by rfl) ?_
  refine .trans (by sep_ac : _ ⊢ iprop(ptsTo32 spscCell1Addr (.own 1) 10#32 ∗
      (spscEnv γ γd ∗ regsOwnAt childTid _ ∗ exclMonAt childTid none ∗ spscProducer γ [] ∗
       latchSignaler γd ∗ ptsTo32 spscCell2Addr (.own 1) 0#32))) ?_
  refine (BI.sep_mono spscMsgPhi_cell1 .rfl).trans ?_
  refine .trans (by sep_ac : _ ⊢ iprop(spscEnv γ γd ∗ regsOwnAt childTid _ ∗ exclMonAt childTid none ∗
      spscProducer γ [] ∗ spscMsgPhi spscCell1Addr ∗
      (latchSignaler γd ∗ ptsTo32 spscCell2Addr (.own 1) 0#32))) ?_
  refine spsc_push_env hP (by decide) (Namespace.sub_top _)
    (by rfl) (by rfl) (retPc := 0x10114#64) (by rfl) fun rb1 _ => ?_
  -- 0x10114..0x10124: write 22 to cell2 and push `spscCell2Addr`
  let rw3 := rb1.writeReg64 (.gpr 0#5) spscRingAddr
  let rw4 := rw3.writeReg64 (.gpr 1#5) spscCell2Addr
  let rw5 := rw4.writeReg64 (.gpr 3#5) 22#64
  refine step_pure_env hW 5 rfl (by decide) (by decide) (rb' := rw3) (pc' := 0x10118#64) (by rfl) ?_
  refine step_pure_env hW 6 rfl (by decide) (by decide) (rb' := rw4) (pc' := 0x1011c#64) (by rfl) ?_
  refine step_pure_env hW 7 rfl (by decide) (by decide) (rb' := rw5) (pc' := 0x10120#64) (by rfl) ?_
  refine .trans (by sep_ac : _ ⊢ iprop(spscEnv γ γd ∗ regsOwnAt childTid rw5 ∗
      ptsTo32 spscCell2Addr (.own 1) 0#32 ∗ exclMonAt childTid none ∗
      (spscProducer γ [spscCell1Addr] ∗ latchSignaler γd))) ?_
  refine step_str32_env hW (rn := .gpr 1#5) (rt := .gpr 3#5) (off := 0#64)
    8 rfl (by decide) (by decide) (by decide) (by decide) (by rfl) ?_
  refine step_pure_env hW 9 rfl (by decide) (by decide)
    (rb' := rw5.writeReg64 (.gpr 30#5) 0x10128#64) (pc' := spscPushAddr) (by rfl) ?_
  refine .trans (by sep_ac : _ ⊢ iprop(ptsTo32 spscCell2Addr (.own 1) 22#32 ∗
      (spscEnv γ γd ∗ regsOwnAt childTid _ ∗ exclMonAt childTid none ∗
       spscProducer γ [spscCell1Addr] ∗ latchSignaler γd))) ?_
  refine (BI.sep_mono spscMsgPhi_cell2 .rfl).trans ?_
  refine .trans (by sep_ac : _ ⊢ iprop(spscEnv γ γd ∗ regsOwnAt childTid _ ∗ exclMonAt childTid none ∗
      spscProducer γ [spscCell1Addr] ∗ spscMsgPhi spscCell2Addr ∗ latchSignaler γd)) ?_
  refine spsc_push_env hP (by decide) (Namespace.sub_top _)
    (by rfl) (by rfl) (retPc := 0x10128#64) (by rfl) fun rb2 _ => ?_
  -- 0x10128..0x10130: signal join latch depositing `spscProducer γ [cell1, cell2]`
  let rw6 := rb2.writeReg64 (.gpr 0#5) spscRingAddr
  let rw7 := rw6.writeReg64 (.gpr 0#5) spscDoneAddr
  let rw8 := rw7.writeReg64 (.gpr 30#5) 0x10134#64
  refine step_pure_env hW 10 rfl (by decide) (by decide) (rb' := rw6) (pc' := 0x1012c#64) (by rfl) ?_
  refine step_pure_env hW 11 rfl (by decide) (by decide) (rb' := rw7) (pc' := 0x10130#64) (by rfl) ?_
  refine step_pure_env hW 12 rfl (by decide) (by decide) (rb' := rw8) (pc' := spscSigAddr) (by rfl) ?_
  refine futexLatch_signal_frame_div (N := spscDoneNs) (γ := γd) (l := spscDoneAddr)
    (P := spscProducer γ [spscCell1Addr, spscCell2Addr]) (rb := rw8) (r := none)
    (by rfl) (by decide) (Namespace.sub_top _) (by rfl)
    (F := spscEnv γ γd) ((BI.sep_mono (env_step_dup hS) .rfl).trans (by sep_ac)) fun rb3 _ => ?_
  refine wpStop_congr_pc (pc2 := 0x10134#64) (by rfl) ?_
  -- 0x10134..0x1013c: `SYS_exit(0)`
  let rw9 := rb3.writeReg64 (.gpr 0#5) 0#64
  let rw10 := rw9.writeReg64 (.gpr 8#5) SYS_EXIT
  refine .trans (by sep_ac : _ ⊢ iprop(spscEnv γ γd ∗ regsOwnAt childTid rb3 ∗ exclMonAt childTid none)) ?_
  refine step_pure_env hW 13 rfl (by decide) (by decide) (rb' := rw9) (pc' := 0x10138#64) (by rfl) ?_
  refine step_pure_env hW 14 rfl (by decide) (by decide) (rb' := rw10) (pc' := 0x1013c#64) (by rfl) ?_
  refine .trans ?_ (wpStop_exit_thread (rb := rw10) (by rfl)
    (by decide) (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : mainTid < 2) hchild)) (by rfl))
  refine (BI.sep_mono (hW.trans (BI.sep_mono (codeWords_lookup 15 (addr := 0x1013c#64) rfl (by decide)) .rfl)) .rfl).trans ?_
  exact (by sep_ac : _ ⊢ iprop((codeWord 0x1013c#64 svc0WordU ∗ regsOwnAt childTid rw10 ∗ erasedTrace) ∗
      exclMonAt childTid none)).trans BI.sep_elim_left

private theorem spsc_fail_wp {Extra : Nat → Iris.GFunctor}
    {rb0 : MachineRegs} {entries : AsmCore.FsPath → Option AsmCore.FsEntry} :
    iprop(spscPreEnv ∗ regsOwnAt mainTid rb0 ∗ spscIo entries ∗ singleThread (.own 1)) ⊢
      wpStop (Extra := Extra) Program.pureMem (termStop spscExitSpec) mainTid ⊤ spscFailAddr := by
  have hF : spscPreEnv (Extra := Extra) ⊢ iprop(codeWords spscFailAddr spscFailWords ∗ erasedTrace) :=
    BI.sep_mono spscAllCode_fail .rfl
  let rf1 := rb0.writeReg64 (.gpr 0#5) 11#64
  let rf2 := rf1.writeReg64 (.gpr 8#5) SYS_EXIT_GROUP
  refine step_pure_env hF 0 rfl (by decide) (by decide) (rb' := rf1) (pc' := 0x10184#64) (by rfl) ?_
  refine step_pure_env hF 1 rfl (by decide) (by decide) (rb' := rf2) (pc' := 0x10188#64) (by rfl) ?_
  refine .trans ?_ (wpStop_exit_group_single (Φ_exit := spscExitSpec) (rb := rf2)
    (outBytes := []) (errBytes := []) (dq := .own 1) (sdq := .own 1) (entries := entries)
    (by rfl) (by decide) (by rfl) fun _ _ _ => ?_)
  · exact (BI.sep_mono (hF.trans (BI.sep_mono (codeWords_lookup 2 (addr := 0x10188#64) rfl (by decide)) .rfl)) .rfl).trans
      (by sep_ac [spscIo])
  · have hcode : (rf2.x0 &&& 255#64) = 11#64 := by simp [rf2, rf1, MachineRegs.writeReg64, MachineRegs.writeGpr]
    exact ⟨_, rfl, rfl, rfl, rfl, Or.inr hcode⟩

private theorem spsc_main_wp {Extra : Nat → Iris.GFunctor}
    [InConstG Extra SpscGhostUR] [InConstG Extra (OneShotUR Unit)] [InConstG Extra ExclTokUR]
    {rb0 : MachineRegs} {entries : AsmCore.FsPath → Option AsmCore.FsEntry} :
    iprop(spscPreEnv ∗ regsOwnAt mainTid rb0 ∗ spscInitTls ∗ spscIo entries ∗
          singleThread (.own 1) ∗ exclMonAt mainTid none ∗
          ptsTo32 spscRingAddr (.own 1) 0#32 ∗ ptsTo32 (spscRingAddr + 4#64) (.own 1) 0#32 ∗
          ptsTo64 (spscSlotAddr spscRingAddr 0) (.own 1) 0#64 ∗
          ptsTo64 (spscSlotAddr spscRingAddr 1) (.own 1) 0#64 ∗
          ptsTo32 spscCell1Addr (.own 1) 0#32 ∗ ptsTo32 spscCell2Addr (.own 1) 0#32 ∗
          ptsTo32 spscDoneAddr (.own 1) 0#32) ⊢
      wpStop (Extra := Extra) Program.pureMem (termStop spscExitSpec) mainTid ⊤ spscMainAddr := by
  have hPreM : spscPreEnv (Extra := Extra) ⊢ iprop(codeWords spscMainAddr spscMainWords ∗ erasedTrace) :=
    BI.sep_mono spscAllCode_main .rfl
  have hPreNew : spscPreEnv (Extra := Extra) ⊢ iprop(codeWords spscNewAddr spscRingNewWords ∗ erasedTrace) :=
    BI.sep_mono spscAllCode_new .rfl
  let rmRest : MtIPropFor Extra := iprop(spscInitTls ∗ spscIo entries ∗ singleThread (.own 1) ∗
    ptsTo32 spscCell1Addr (.own 1) 0#32 ∗ ptsTo32 spscCell2Addr (.own 1) 0#32 ∗
    ptsTo32 spscDoneAddr (.own 1) 0#32)
  refine .trans (by sep_ac [rmRest] : _ ⊢ iprop(
      (ptsTo64 (spscSlotAddr spscRingAddr 0) (.own 1) 0#64 ∗
       ptsTo64 (spscSlotAddr spscRingAddr 1) (.own 1) 0#64) ∗
      (spscPreEnv ∗ regsOwnAt mainTid rb0 ∗ exclMonAt mainTid none ∗
       ptsTo32 spscRingAddr (.own 1) 0#32 ∗ ptsTo32 (spscRingAddr + 4#64) (.own 1) 0#32 ∗ rmRest))) ?_
  refine (BI.sep_mono (spscFreeSlots_two spscRingAddr 0#64 0#64) .rfl).trans ?_
  -- 0x10000..0x10004: initialize SPSC ring via `spscRing_new`
  let rm0 := rb0.writeReg64 (.gpr 0#5) spscRingAddr
  let rm1 := rm0.writeReg64 (.gpr 30#5) 0x10008#64
  refine .trans (by sep_ac : _ ⊢ iprop(spscPreEnv ∗ regsOwnAt mainTid rb0 ∗
      (exclMonAt mainTid none ∗ ptsTo32 spscRingAddr (.own 1) 0#32 ∗
       ptsTo32 (spscRingAddr + 4#64) (.own 1) 0#32 ∗ spscFreeSlots spscRingAddr (2 ^ 1) ∗ rmRest))) ?_
  refine step_pure_env hPreM 0 rfl (by decide) (by decide) (rb' := rm0) (pc' := 0x10004#64) (by rfl) ?_
  refine step_pure_env hPreM 1 rfl (by decide) (by decide) (rb' := rm1) (pc' := spscNewAddr) (by rfl) ?_
  refine spscRing_new_env hPreNew (N := spscRingNs) (ringAddr := spscRingAddr)
    (k := 1) (Φ := spscMsgPhi) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rfl) (retPc := 0x10008#64) (by rfl) fun γ rb1 _ => ?_
  -- Allocate FutexLatch on `spscDoneAddr` carrying `spscProducer γ [cell1, cell2]`
  let rmLatch : MtIPropFor Extra := iprop(spscPreEnv ∗ isSpscRing spscRingNs spscRingAddr 1 γ spscMsgPhi ∗
    regsOwnAt mainTid rb1 ∗ spscInitTls ∗ spscIo entries ∗ singleThread (.own 1) ∗ exclMonAt mainTid none ∗
    spscProducer γ [] ∗ spscConsumer γ [] ∗ ptsTo32 spscCell1Addr (.own 1) 0#32 ∗ ptsTo32 spscCell2Addr (.own 1) 0#32)
  refine wpStop_fupd_step
    (futexLatch_alloc spscDoneNs ⊤ (l := spscDoneAddr)
      (spscProducer γ [spscCell1Addr, spscCell2Addr]) (by decide) (by decide))
    (R := rmLatch) (by sep_ac [rmRest, rmLatch]) ?_
  refine sep_exists_elim_l fun γd => ?_
  have hM := spscEnv_word (E := Extra) (γ := γ) (γd := γd) spscAllCode_main
  have hPop := spscEnv_pop (E := Extra) (γ := γ) (γd := γd)
  have hWait := spscEnv_wait (E := Extra) (γ := γ) (γd := γd)
  have hRing := spscEnv_ring (E := Extra) (γ := γ) (γd := γd)
  -- 0x10008..0x10018: prepare `SYS_clone` arguments and invoke `svc #0`
  let rm2 := rb1.writeReg64 (.gpr 0#5) 0x10000#64
  let rm3 := rm2.writeReg64 (.gpr 0#5) 0x10f00#64
  let rm4 := rm3.writeReg64 (.gpr 1#5) 0#64
  let rbClone := rm4.writeReg64 (.gpr 8#5) SYS_CLONE
  refine .trans (by sep_ac [rmLatch, spscPreEnv, spscEnv] : _ ⊢ iprop(spscEnv γ γd ∗ regsOwnAt mainTid rb1 ∗
      (spscInitTls ∗ spscIo entries ∗ singleThread (.own 1) ∗ exclMonAt mainTid none ∗
       spscProducer γ [] ∗ spscConsumer γ [] ∗ latchSignaler γd ∗ latchWaiter γd ∗
       ptsTo32 spscCell1Addr (.own 1) 0#32 ∗ ptsTo32 spscCell2Addr (.own 1) 0#32))) ?_
  refine step_pure_env hM 2 rfl (by decide) (by decide) (rb' := rm2) (pc' := 0x1000c#64) (by rfl) ?_
  refine step_pure_env hM 3 rfl (by decide) (by decide) (rb' := rm3) (pc' := 0x10010#64) (by rfl) ?_
  refine step_pure_env hM 4 rfl (by decide) (by decide) (rb' := rm4) (pc' := 0x10014#64) (by rfl) ?_
  refine step_pure_env hM 5 rfl (by decide) (by decide) (rb' := rbClone) (pc' := 0x10018#64) (by rfl) ?_
  let rbChild : MachineRegs :=
    { rbClone with x0 := 0#64, sp := if (rbClone.x1 == 0#64) = true then rbClone.sp else rbClone.x1 }
  have htbnz_dec : Arm64.decode 0xb7f80b00#32 = some (.tbz .W64 true (.gpr 0#5) 63 0x160#64) := by decide
  -- Child continuation (`2 ≤ childTid`): `0x1001c` -> `cbz x0` -> `spscWorkerAddr`
  have hchild : iprop(spscEnv (Extra := Extra) γ γd ∗ spscProducer γ [] ∗ latchSignaler γd ∗
      ptsTo32 spscCell1Addr (.own 1) 0#32 ∗ ptsTo32 spscCell2Addr (.own 1) 0#32) ⊢
      iprop(∀ childTid : Tid, ⌜2 ≤ childTid⌝ -∗
            (multiThreaded ∗ regsOwnAt childTid rbChild ∗
             tpidrOwnAt childTid .discard (if (rbClone.x0 &&& CLONE_SETTLS != 0#64) = true then rbClone.x3 else 0#64) ∗
             ownMtFrag (atTid childTid (fragSigAltStack {})) ∗ ownMtFrag (atTid childTid (fragSigMask 0#64)) ∗
             ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗ exclMonAt childTid none) -∗
            wpStop Program.pureMem (termStop spscExitSpec) childTid ⊤ (0x10018#64 + 4#64)) := by
    refine BI.forall_intro fun childTid => BI.wand_intro_left (sep_pure_elim fun hchild => BI.wand_intro_left ?_)
    refine .trans (by sep_ac : _ ⊢ iprop(
        (spscEnv γ γd ∗ regsOwnAt childTid rbChild ∗ exclMonAt childTid none ∗ spscProducer γ [] ∗
         latchSignaler γd ∗ ptsTo32 spscCell1Addr (.own 1) 0#32 ∗ ptsTo32 spscCell2Addr (.own 1) 0#32) ∗
        (multiThreaded ∗
         tpidrOwnAt childTid .discard (if (rbClone.x0 &&& CLONE_SETTLS != 0#64) = true then rbClone.x3 else 0#64) ∗
         ownMtFrag (atTid childTid (fragSigAltStack {})) ∗ ownMtFrag (atTid childTid (fragSigMask 0#64)) ∗
         ownMtFrag (atTid childTid (fragSigPending 0#64))))) ?_
    refine BI.sep_elim_left.trans ?_
    refine step_pure_env hM 7 rfl (by decide) (by decide) (pc' := spscWorkerAddr) (by rfl) ?_
    exact spsc_worker_wp hchild (γ := γ) (γd := γd) (rb0 := rbChild) (r0 := none)
  -- Parent continuation (tid = mainTid) at `0x1001c`
  have hparent : iprop(spscEnv (Extra := Extra) γ γd ∗ spscConsumer γ [] ∗ latchWaiter γd ∗
      exclMonAt mainTid none ∗ spscIo entries) ⊢
      iprop((spscInitTls ∗ erasedTrace ∗
             ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
                multiThreaded ∗ regsOwnAt mainTid { rbClone with x0 := BitVec.ofNat 64 retTid }) ∨
              ∃ err, ⌜err = -AsmCore.EAGAIN ∨ err = -AsmCore.ENOMEM⌝ ∗
                singleThread (.own 1) ∗ regsOwnAt mainTid { rbClone with x0 := err })) -∗
            wpStop Program.pureMem (termStop spscExitSpec) mainTid ⊤ (0x10018#64 + 4#64)) := by
    refine BI.wand_intro_left ?_
    refine .trans (by sep_ac : _ ⊢ iprop(
        (((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
            multiThreaded ∗ regsOwnAt mainTid { rbClone with x0 := BitVec.ofNat 64 retTid }) ∨
          ∃ err, ⌜err = -AsmCore.EAGAIN ∨ err = -AsmCore.ENOMEM⌝ ∗
            singleThread (.own 1) ∗ regsOwnAt mainTid { rbClone with x0 := err }) ∗
         (spscEnv γ γd ∗ spscConsumer γ [] ∗ latchWaiter γd ∗ exclMonAt mainTid none ∗ spscIo entries)) ∗
        (spscInitTls ∗ erasedTrace))) ?_
    refine BI.sep_elim_left.trans (sep_or_elim_l ?_ ?_)
    · -- Branch A: `SYS_clone` succeeded (`2 ≤ retTid < PID_MAX_LIMIT`, `multiThreaded`)
      refine sep_exists_elim_l fun retTid => BI.sep_assoc.1.trans (sep_pure_elim fun ⟨hlo, hhi⟩ => ?_)
      let rp0 : MachineRegs := { rbClone with x0 := BitVec.ofNat 64 retTid }
      let rp1 := rp0.writeReg64 (.gpr 0#5) spscRingAddr
      let rp2 := rp1.writeReg64 (.gpr 30#5) 0x1002c#64
      have hne0 : (BitVec.ofNat 64 retTid == 0#64) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h; have hv := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hhi (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 64))] at hv
        change retTid = 0 at hv; exact absurd (hv ▸ (show (2 : Nat) ≤ retTid from hlo)) (by decide)
      have hbit63 : (BitVec.ofNat 64 retTid)[63] = false := by
        rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans hhi (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 64))]
        exact Nat.testBit_lt_two_pow (Nat.lt_trans hhi (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 63))
      have hcbz_dec : Arm64.decode 0xb4000720#32 = some (.cbz .W64 false (.gpr 0#5) 0xe4#64) := by decide
      refine .trans (by sep_ac : _ ⊢ iprop(spscEnv γ γd ∗ regsOwnAt mainTid rp0 ∗
          (exclMonAt mainTid none ∗ spscConsumer γ [] ∗ latchWaiter γd ∗ multiThreaded ∗ spscIo entries))) ?_
      refine step_pure_env hM 7 rfl (by decide) (by decide) (rb' := rp0) (pc' := 0x10020#64)
        (by simp [rp0, evalPureWord?, hcbz_dec, isPureRegInstr, evalPureInstr?, MachineRegs.readReg,
          MachineRegs.readReg64, MachineRegs.readGpr, hne0]) ?_
      refine step_pure_env hM 8 rfl (by decide) (by decide) (rb' := rp0) (pc' := 0x10024#64)
        (by simp [rp0, evalPureWord?, htbnz_dec, isPureRegInstr, evalPureInstr?, MachineRegs.readReg64,
          MachineRegs.readGpr, hbit63]) ?_
      refine step_pure_env hM 9 rfl (by decide) (by decide) (rb' := rp1) (pc' := 0x10028#64) (by rfl) ?_
      refine step_pure_env hM 10 rfl (by decide) (by decide) (rb' := rp2) (pc' := spscPopAddr) (by rfl) ?_
      -- Pop 1 (`a1`, `w1`) -> `ldr w19, [x1]`
      refine spsc_pop_env hPop (by decide) (Namespace.sub_top _)
        (by rfl) (retPc := 0x1002c#64) (by rfl) fun rbPop1 _ => ?_
      refine .trans (by sep_ac : _ ⊢ iprop(spscMsgPhi (Extra := Extra) rbPop1.x1 ∗
          (spscEnv γ γd ∗ regsOwnAt mainTid rbPop1 ∗ exclMonAt mainTid none ∗
           spscConsumer γ [rbPop1.x1] ∗ latchWaiter γd ∗ multiThreaded ∗ spscIo entries))) ?_
      refine sep_exists_elim_l fun w1 => BI.sep_assoc.1.trans (sep_pure_elim fun hw1 => ?_)
      refine .trans (by sep_ac : _ ⊢ iprop(spscEnv γ γd ∗ regsOwnAt mainTid rbPop1 ∗
          ptsTo32 rbPop1.x1 (.own 1) w1 ∗
          (exclMonAt mainTid none ∗ spscConsumer γ [rbPop1.x1] ∗ latchWaiter γd ∗ multiThreaded ∗ spscIo entries))) ?_
      refine step_ldr32_env hM (rn := .gpr 1#5) (rt := .gpr 19#5) (off := 0#64)
        11 rfl (by decide) (by decide) (by decide) (by decide)
        (ea := rbPop1.x1) (by simp [MachineRegs.readReg64, MachineRegs.readGpr]) ?_
      let rbLdr1 := rbPop1.writeReg .W32 (.gpr 19#5) (w1.zeroExtend 64)
      let rp3 := rbLdr1.writeReg64 (.gpr 0#5) spscRingAddr
      let rp4 := rp3.writeReg64 (.gpr 30#5) 0x10038#64
      refine step_pure_env hM 12 rfl (by decide) (by decide) (rb' := rp3) (pc' := 0x10034#64) (by rfl) ?_
      refine step_pure_env hM 13 rfl (by decide) (by decide) (rb' := rp4) (pc' := spscPopAddr) (by rfl) ?_
      -- Pop 2 (`a2`, `w2`) -> `ldr w20, [x1]` (preserving `x19`)
      refine .trans (by sep_ac : _ ⊢ iprop(
          (spscEnv γ γd ∗ regsOwnAt mainTid rp4 ∗ exclMonAt mainTid none ∗
           spscConsumer γ [rbPop1.x1] ∗ latchWaiter γd ∗ multiThreaded ∗ spscIo entries) ∗
          ptsTo32 rbPop1.x1 (.own 1) w1)) ?_
      refine BI.sep_elim_left.trans (spsc_pop_env hPop (by decide) (Namespace.sub_top _)
        (by rfl) (retPc := 0x10038#64) (by rfl) fun rbPop2 hpres2 => ?_)
      refine .trans (by sep_ac : _ ⊢ iprop(spscMsgPhi (Extra := Extra) rbPop2.x1 ∗
          (spscEnv γ γd ∗ regsOwnAt mainTid rbPop2 ∗ exclMonAt mainTid none ∗
           spscConsumer γ [rbPop1.x1, rbPop2.x1] ∗ latchWaiter γd ∗ multiThreaded ∗ spscIo entries))) ?_
      refine sep_exists_elim_l fun w2 => BI.sep_assoc.1.trans (sep_pure_elim fun hw2 => ?_)
      refine .trans (by sep_ac : _ ⊢ iprop(
          (spscEnv γ γd ∗ regsOwnAt mainTid rbPop2 ∗ ptsTo32 rbPop2.x1 (.own 1) w2 ∗
           spscConsumer γ [rbPop1.x1, rbPop2.x1] ∗ latchWaiter γd ∗ multiThreaded ∗ spscIo entries) ∗
          exclMonAt mainTid none)) ?_
      refine BI.sep_elim_left.trans (step_ldr32_env hM (rn := .gpr 1#5) (rt := .gpr 20#5) (off := 0#64)
        14 rfl (by decide) (by decide) (by decide) (by decide)
        (ea := rbPop2.x1) (by simp [MachineRegs.readReg64, MachineRegs.readGpr]) ?_)
      let rbLdr2 := rbPop2.writeReg .W32 (.gpr 20#5) (w2.zeroExtend 64)
      let rp5 := rbLdr2.writeReg64 (.gpr 0#5) spscRingAddr
      let rp6 := rp5.writeReg64 (.gpr 0#5) spscDoneAddr
      let rp7 := rp6.writeReg64 (.gpr 30#5) 0x10048#64
      refine step_pure_env hM 15 rfl (by decide) (by decide) (rb' := rp5) (pc' := 0x10040#64) (by rfl) ?_
      refine step_pure_env hM 16 rfl (by decide) (by decide) (rb' := rp6) (pc' := 0x10044#64) (by rfl) ?_
      refine step_pure_env hM 17 rfl (by decide) (by decide) (rb' := rp7) (pc' := spscWaitAddr) (by rfl) ?_
      -- Join Producer via `FutexLatch` -> receive `spscProducer γ [cell1, cell2]`
      refine futexLatch_wait_frame (N := spscDoneNs) (γ := γd) (l := spscDoneAddr)
        (P := spscProducer γ [spscCell1Addr, spscCell2Addr]) (rb := rp7)
        (by rfl) (by decide) (Namespace.sub_top _) (by rfl)
        (F := iprop(spscEnv γ γd ∗ spscConsumer γ [rbPop1.x1, rbPop2.x1] ∗ multiThreaded ∗ spscIo entries))
        ((BI.sep_mono (env_step_dup hWait) .rfl).trans
          ((by sep_ac : _ ⊢ iprop(
            (codeWords spscWaitAddr futexLatchWaitWords ∗
             isFutexLatch spscDoneNs γd spscDoneAddr (spscProducer γ [spscCell1Addr, spscCell2Addr]) ∗
             erasedTrace ∗ regsOwnAt mainTid rp7 ∗ latchWaiter γd ∗
             (spscEnv γ γd ∗ spscConsumer γ [rbPop1.x1, rbPop2.x1] ∗ multiThreaded ∗ spscIo entries)) ∗
            ptsTo32 rbPop2.x1 (.own 1) w2)).trans BI.sep_elim_left))
        fun rbJoin hpresJoin => ?_
      refine wpStop_congr_pc (pc2 := 0x10048#64) (by rfl) ?_
      -- Apply `spsc_fifo_prefix`: `[a1, a2] <+: [cell1, cell2]` => `w1 = 10 ∧ w2 = 22`
      refine wpStop_fupd_step
        (spsc_fifo_prefix (N := spscRingNs) (Φ := spscMsgPhi) (Namespace.sub_top _))
        (R := iprop(spscEnv γ γd ∗ regsOwnAt mainTid rbJoin ∗ multiThreaded ∗ spscIo entries))
        ((by sep_ac : _ ⊢ iprop(spscEnv γ γd ∗ (regsOwnAt mainTid rbJoin ∗
          spscProducer γ [spscCell1Addr, spscCell2Addr] ∗ spscConsumer γ [rbPop1.x1, rbPop2.x1] ∗
          multiThreaded ∗ spscIo entries))).trans
          ((BI.sep_mono (env_step_dup hRing) .rfl).trans (by sep_ac))) ?_
      refine .trans (by sep_ac : _ ⊢ iprop(
          ⌜[rbPop1.x1, rbPop2.x1] <+: [spscCell1Addr, spscCell2Addr] ∧
           [spscCell1Addr, spscCell2Addr].length - [rbPop1.x1, rbPop2.x1].length ≤ 2 ^ 1⌝ ∗
          ((spscEnv γ γd ∗ regsOwnAt mainTid rbJoin ∗ multiThreaded ∗ spscIo entries) ∗
           spscProducer γ [spscCell1Addr, spscCell2Addr] ∗ spscConsumer γ [rbPop1.x1, rbPop2.x1]))) ?_
      refine sep_pure_elim fun ⟨hpref, _⟩ => BI.sep_elim_left.trans ?_
      have ⟨ha1, ha2⟩ : rbPop1.x1 = spscCell1Addr ∧ rbPop2.x1 = spscCell2Addr := by
        rcases hpref with ⟨_, ht⟩; injection ht with h1 hrest; injection hrest with h2 _; exact ⟨h1, h2⟩
      have hw1_eq : w1 = 10#32 :=
        hw1.elim And.right fun ⟨hbad, _⟩ => absurd (ha1.symm.trans hbad) (by decide)
      have hw2_eq : w2 = 22#32 :=
        hw2.elim (fun ⟨hbad, _⟩ => absurd (ha2.symm.trans hbad) (by decide)) And.right
      have hx19 : rbJoin.x19 = 10#64 := by
        have h1 : rbJoin.x19 = rbLdr2.x19 := hpresJoin.x19_eq
        have h3 : rbPop2.x19 = rbLdr1.x19 := hpres2.x19_eq
        rw [h1, show rbLdr2.x19 = rbPop2.x19 from rfl, h3]; dsimp only [rbLdr1]; rw [hw1_eq]; rfl
      have hx20 : rbJoin.x20 = 22#64 := by
        have h1 : rbJoin.x20 = rbLdr2.x20 := hpresJoin.x20_eq
        rw [h1]; dsimp only [rbLdr2]; rw [hw2_eq]; rfl
      -- 0x10048..0x10054: `x0 = 2 * x19 + x20 = 42`, `SYS_exit_group(42)`
      let rj1 := rbJoin.writeReg64 (.gpr 0#5) 20#64
      let rj2 := rj1.writeReg64 (.gpr 0#5) 42#64
      let rj3 := rj2.writeReg64 (.gpr 8#5) SYS_EXIT_GROUP
      refine step_pure_env hM 18 rfl (by decide) (by decide) (rb' := rj1) (pc' := 0x1004c#64)
        (by
          have hdec : Arm64.decode 0x8b130260#32 =
              some (.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 19#5) (.gpr 19#5) .LSL 0) := by decide
          simp [rj1, evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalAddSubShiftPure,
            MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr, hx19]; rfl) ?_
      refine step_pure_env hM 19 rfl (by decide) (by decide) (rb' := rj2) (pc' := 0x10050#64)
        (by
          have hdec : Arm64.decode 0x8b140000#32 =
              some (.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 20#5) .LSL 0) := by decide
          simp [rj2, rj1, evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalAddSubShiftPure,
            MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
            MachineRegs.writeReg64, MachineRegs.writeGpr, hx20]; rfl) ?_
      refine step_pure_env hM 20 rfl (by decide) (by decide) (rb' := rj3) (pc' := 0x10054#64) (by rfl) ?_
      refine .trans ?_ (wpStop_exit_group_multi (Φ_exit := spscExitSpec) (rb := rj3)
        (outBytes := []) (errBytes := []) (dq := .own 1) (entries := entries)
        (by rfl) (by decide) (by rfl) fun _ _ _ => ?_)
      · exact (BI.sep_mono (hM.trans (BI.sep_mono (codeWords_lookup 21 (addr := 0x10054#64) rfl (by decide)) .rfl)) .rfl).trans
          (by sep_ac [spscIo])
      · have hcode : (rj3.x0 &&& 255#64) = 42#64 := by simp [rj3, rj2, MachineRegs.writeReg64, MachineRegs.writeGpr]
        exact ⟨_, rfl, rfl, rfl, rfl, Or.inl hcode⟩
    · -- Branch B: `SYS_clone` failed (`-EAGAIN` / `-ENOMEM`) -> jump to `spscFailAddr`
      refine sep_exists_elim_l fun err => BI.sep_assoc.1.trans (sep_pure_elim fun herr => ?_)
      have hcbz : evalPureWord? 0x1001c#64 0xb4000720#32 { rbClone with x0 := err } =
          some (0x10020#64, { rbClone with x0 := err }) := by rcases herr with rfl | rfl <;> rfl
      have htbnz : evalPureWord? 0x10020#64 0xb7f80b00#32 { rbClone with x0 := err } =
          some (spscFailAddr, { rbClone with x0 := err }) := by
        rcases herr with rfl | rfl <;>
          (simp [evalPureWord?, htbnz_dec, isPureRegInstr, evalPureInstr?, MachineRegs.readReg64,
            MachineRegs.readGpr, spscFailAddr]; decide)
      refine .trans (by sep_ac : _ ⊢ iprop(
          (spscEnv γ γd ∗ regsOwnAt mainTid { rbClone with x0 := err } ∗ spscIo entries ∗
           singleThread (.own 1)) ∗
          (spscConsumer γ [] ∗ latchWaiter γd ∗ exclMonAt mainTid none))) ?_
      refine BI.sep_elim_left.trans ?_
      refine step_pure_env hM 7 rfl (by decide) (by decide) hcbz ?_
      refine step_pure_env hM 8 rfl (by decide) (by decide) htbnz ?_
      have hPre : spscEnv (Extra := Extra) γ γd ⊢ spscPreEnv :=
        BI.sep_mono .rfl (BI.sep_elim_right.trans BI.sep_elim_right)
      exact (BI.sep_mono hPre .rfl).trans (spsc_fail_wp (rb0 := { rbClone with x0 := err }) (entries := entries))
  -- Combine `hchild`, `hparent`, and `wpStop_clone_first`
  have hcl_nr : rbClone.x8 = SYS_CLONE := by simp [rbClone, rm4, rm3, rm2, MachineRegs.writeReg64, MachineRegs.writeGpr]
  have hcl_x0 : rbClone.x0 = 0x10f00#64 := by simp [rbClone, rm4, rm3, rm2, MachineRegs.writeReg64, MachineRegs.writeGpr]
  refine .trans ?_ (wpStop_clone_first (rb := rbClone) (dq := .discard) (tp := 0#64) (sas := {}) (sm := 0#64)
    (by rfl) (by decide) hcl_nr
    (by rw [hcl_x0]; decide) (by rw [hcl_x0]; decide)
    (by rw [hcl_x0]; decide) (by rw [hcl_x0]; decide))
  have hEnv3 : spscEnv (Extra := Extra) γ γd ⊢
      iprop((codeWord 0x10018#64 svc0WordU ∗ erasedTrace) ∗ spscEnv γ γd ∗ spscEnv γ γd) :=
    (env_step_dup (hM.trans (BI.sep_mono (codeWords_lookup 6 (addr := 0x10018#64) rfl (by decide)) .rfl))).trans
      (BI.sep_mono .rfl BI.persistent_sep_dup_mp)
  refine (BI.sep_mono hEnv3 .rfl).trans ?_
  refine .trans (by sep_ac : _ ⊢ iprop(
      (spscEnv γ γd ∗ spscProducer γ [] ∗ latchSignaler γd ∗
       ptsTo32 spscCell1Addr (.own 1) 0#32 ∗ ptsTo32 spscCell2Addr (.own 1) 0#32) ∗
      (spscEnv γ γd ∗ spscConsumer γ [] ∗ latchWaiter γd ∗ exclMonAt mainTid none ∗ spscIo entries) ∗
      (codeWord 0x10018#64 svc0WordU ∗ regsOwnAt mainTid rbClone ∗ spscInitTls ∗
       singleThread (.own 1) ∗ erasedTrace))) ?_
  exact (BI.sep_mono hchild (BI.sep_mono hparent .rfl)).trans (by sep_ac [spscInitTls])

/-! ## Section 4: Initial Machine Fragment & Adequacy Setup -/

private def segsCodeFrag : List (BitVec 64 × List (BitVec 8)) → MachineFrag
  | [] => {}
  | (base, bs) :: rest => fragCodeAt base bs ⊙ segsCodeFrag rest

private def spscInitFrag : MachineFrag :=
  fragRegs (MachineRegs.ofState spscInitState) ⊙ fragTpidr .discard 0#64 ⊙
  fragSigAltStack {} ⊙ fragSigMask 0#64 ⊙ fragStdout [] ⊙ fragStderr [] ⊙
  fragFsEntries (.own 1) spscInitState.os.fs.tree.entries ⊙
  segsCodeFrag spscCodeSegs ⊙ fragPtsTo spscRingAddr (.own 1) (List.replicate 36 0#8)

private def segInRx (seg : BitVec 64 × List (BitVec 8)) : Bool :=
  decide (0x10000 ≤ seg.1.toNat ∧ seg.1.toNat + seg.2.length ≤ 0x10400)
private def segDisj (s1 s2 : BitVec 64 × List (BitVec 8)) : Bool :=
  decide (s1.1.toNat + s1.2.length ≤ s2.1.toNat ∨ s2.1.toNat + s2.2.length ≤ s1.1.toNat)
private def segsWellFormed : List (BitVec 64 × List (BitVec 8)) → Bool
  | [] => true
  | s :: rest => segInRx s && rest.all (segDisj s) && segsWellFormed rest

private theorem codeMem_op_rel {m : Memory} {c1 c2 : BitVec 64 → Option CodeCellUR}
    (h1 : ∀ a ag, c1 a = some ag → ∃ b, ag = toAgree ⟨b⟩ ∧ m.perm a = some .rx ∧ m.isLazyFree a = false ∧ m.read8 a = b)
    (h2 : ∀ a ag, c2 a = some ag → ∃ b, ag = toAgree ⟨b⟩ ∧ m.perm a = some .rx ∧ m.isLazyFree a = false ∧ m.read8 a = b) :
    ∀ a ag, (c1 ⊙ c2) a = some ag → ∃ b, ag = toAgree ⟨b⟩ ∧ m.perm a = some .rx ∧ m.isLazyFree a = false ∧ m.read8 a = b := by
  intro a ag hag; change c1 a ⊙ c2 a = some ag at hag
  cases hc1 : c1 a with
  | none => rw [hc1] at hag; exact h2 a ag (by simpa [Iris.ORA.op] using hag)
  | some ag1 =>
      cases hc2 : c2 a with
      | none =>
          rw [hc1, hc2] at hag
          have h1' : ag1 = ag := Option.some.inj (by simpa [Iris.ORA.op] using hag)
          subst h1'; exact h1 a ag1 hc1
      | some ag2 =>
          rw [hc1, hc2] at hag
          have hsome : ag1 ⊙ ag2 = ag := Option.some.inj (by simpa [Iris.ORA.op] using hag)
          rcases h1 a ag1 hc1 with ⟨b1, rfl, hp, hlf, hr1⟩
          rcases h2 a ag2 hc2 with ⟨b2, rfl, _, _, hr2⟩
          obtain rfl : b1 = b2 := hr1.symm.trans hr2
          exact ⟨b1, by rw [← hsome]; exact Iris.Agree.idemp (x := (toAgree ⟨b1⟩ : CodeCellUR)), hp, hlf, hr1⟩

private theorem segInRx_of_mem_wf {segs : List (BitVec 64 × List (BitVec 8))}
    {s : BitVec 64 × List (BitVec 8)} (hmem : s ∈ segs) (hwf : segsWellFormed segs = true) : segInRx s = true := by
  induction segs with
  | nil => cases hmem
  | cons hd tl ih =>
      simp only [segsWellFormed, Bool.and_eq_true] at hwf
      rcases List.mem_cons.mp hmem with rfl | hm
      · exact hwf.1.1
      · exact ih hm hwf.2

private theorem lookupCodeSeg_of_rx {segs : List (BitVec 64 × List (BitVec 8))}
    {base : BitVec 64} {bs : List (BitVec 8)} {a : BitVec 64}
    (hmem : (base, bs) ∈ segs) (hwf : segsWellFormed segs = true) (hlt : (a - base).toNat < bs.length) :
    spscLookupCodeSeg segs a = some (bs[(a - base).toNat]'hlt) := by
  induction segs with
  | nil => cases hmem
  | cons hd tl ih =>
      simp only [segsWellFormed, Bool.and_eq_true, List.all_eq_true] at hwf
      rcases hwf with ⟨⟨hhd_rx, hdisj⟩, htl_wf⟩
      rcases List.mem_cons.mp hmem with rfl | hmem_tl
      · simp only [spscLookupCodeSeg, hlt, ↓reduceDIte]
      · have hseg_rx := segInRx_of_mem_wf hmem_tl htl_wf
        have hhd_disj := hdisj (base, bs) hmem_tl
        simp only [segInRx, segDisj, decide_eq_true_eq] at hhd_rx hseg_rx hhd_disj
        have hlt_cap : (a - base).toNat < 0x10400 - base.toNat := by omega
        have ha_sub : a.toNat = base.toNat + (a - base).toNat := by bv_omega
        have ha_out_hd : a.toNat < hd.1.toNat ∨ hd.1.toNat + hd.2.length ≤ a.toNat := by omega
        have ha_bounds : 0x10000 ≤ a.toNat ∧ a.toNat < 0x10400 := by omega
        have hhd_len : hd.2.length ≤ 0x10400 - hd.1.toNat := by omega
        have hnot : ¬ (a - hd.1).toNat < hd.2.length := by rcases ha_out_hd with _ | _ <;> bv_omega
        simp only [spscLookupCodeSeg, hnot, ↓reduceDIte]; exact ih hmem_tl htl_wf

private theorem segsCodeFrag_codeMem_rel (segs : List (BitVec 64 × List (BitVec 8)))
    (hsub : ∀ s, s ∈ segs → s ∈ spscCodeSegs) :
    ∀ a ag, (segsCodeFrag segs).codeMem a = some ag →
      ∃ b, ag = toAgree ⟨b⟩ ∧ spscInitState.mem.perm a = some .rx ∧
        spscInitState.mem.isLazyFree a = false ∧ spscInitState.mem.read8 a = b := by
  have hwf : segsWellFormed spscCodeSegs = true := by decide
  induction segs with
  | nil => intro _ _ h; cases h
  | cons hd tl ih =>
      rcases hd with ⟨base, bs⟩
      have hhd_mem : (base, bs) ∈ spscCodeSegs := hsub _ List.mem_cons_self
      have hhd_rx : segInRx (base, bs) = true := segInRx_of_mem_wf hhd_mem hwf
      simp only [segInRx, decide_eq_true_eq] at hhd_rx
      have hhd_rel : ∀ a ag, (fragCodeAt base bs).codeMem a = some ag →
          ∃ b, ag = toAgree ⟨b⟩ ∧ spscInitState.mem.perm a = some .rx ∧
            spscInitState.mem.isLazyFree a = false ∧ spscInitState.mem.read8 a = b := by
        intro a ag hag
        simp only [fragCodeAt, show bs.length ≤ 2 ^ 64 by omega, ↓reduceIte] at hag
        split at hag
        · rename_i hlt
          have hlt_cap : (a - base).toNat < 0x10400 - base.toNat := by omega
          have ha_range : 0x10000 ≤ a.toNat ∧ a.toNat < 0x10400 := by bv_omega
          refine ⟨bs[(a - base).toNat]'hlt, (Option.some.inj hag).symm,
            by simp [spscInitState, Mem.ofFn, Mem.perm, spscInitPerm, ha_range],
            by simp [spscInitState, Mem.isLazyFree, Mem.ofFn, spscInitPerm, ha_range]; rfl, ?_⟩
          simp only [spscInitState, Mem.ofFn, Mem.read8, spscInitBytes]
          rw [lookupCodeSeg_of_rx hhd_mem hwf hlt]; rfl
        · cases hag
      exact codeMem_op_rel hhd_rel (ih fun s hs => hsub s (List.mem_cons_of_mem _ hs))

private theorem segsCodeFrag_nonCode (segs : List (BitVec 64 × List (BitVec 8))) :
    (segsCodeFrag segs).regs = none ∧ (segsCodeFrag segs).tpidr = none ∧
    (segsCodeFrag segs).dataMem = (fun _ => none) ∧ (segsCodeFrag segs).exclBound = {} ∧
    (segsCodeFrag segs).exclMon = none ∧ (segsCodeFrag segs).os = {} := by
  induction segs with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons hd tl ih =>
      rcases hd with ⟨b, bs⟩; rcases ih with ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨by simp [segsCodeFrag, h1]; rfl, by simp [segsCodeFrag, h2]; rfl,
        by funext a; simp [segsCodeFrag, h3]; rfl, by simp [segsCodeFrag, h4]; rfl,
        by simp [segsCodeFrag, h5]; rfl, by simp [segsCodeFrag, h6]; rfl⟩

private theorem spscInitFrag_fields :
    spscInitFrag.regs = some (.excl ⟨MachineRegs.ofState spscInitState⟩) ∧
    spscInitFrag.tpidr = some (.discard, toAgree ⟨0#64⟩) ∧
    spscInitFrag.exclBound = {} ∧ spscInitFrag.exclMon = some (.excl ⟨none⟩) ∧
    (toLinux spscInitFrag).dataMem = (fragPtsTo spscRingAddr (.own 1) (List.replicate 36 0#8)).dataMem ∧
    (toLinux spscInitFrag).codeMem = (segsCodeFrag spscCodeSegs).codeMem ∧
    (toLinux spscInitFrag).os =
      (fragSigAltStack {} ⊙ fragSigMask 0#64 ⊙ fragStdout [] ⊙ fragStderr [] ⊙
       fragFsEntries (.own 1) spscInitState.os.fs.tree.entries).os := by
  rcases segsCodeFrag_nonCode spscCodeSegs with ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩
  refine ⟨by simp [spscInitFrag, hc1]; rfl, by simp [spscInitFrag, hc2]; rfl,
    by simp [spscInitFrag, hc4]; rfl, by simp [spscInitFrag, hc5]; rfl,
    by funext a; simp only [spscInitFrag, toLinux, toLinuxCore, MachineFrag.op_dataMem, hc3]; rfl, ?_, ?_⟩
  · funext a; simp only [spscInitFrag, toLinux, toLinuxCore, MachineFrag.op_codeMem]
    change (none ⊙ none ⊙ none ⊙ none ⊙ none ⊙ none ⊙ none ⊙
      (segsCodeFrag spscCodeSegs).codeMem a ⊙ none) = (segsCodeFrag spscCodeSegs).codeMem a
    cases (segsCodeFrag spscCodeSegs).codeMem a <;> rfl
  · simp only [spscInitFrag, toLinux, toLinuxCore, MachineFragCore.op_os, hc6]
    have hr : ∀ x : LinuxUR, x ⊙ ({} : LinuxUR) = x := fun x => Iris.ORA.unit_right_id_L (x := x)
    have hl : ∀ x : LinuxUR, ({} : LinuxUR) ⊙ x = x := fun x => Iris.ORA.unit_left_id_L (x := x)
    change ({} : LinuxUR) ⊙ ({} : LinuxUR) ⊙ (fragSigAltStack {}).os ⊙ (fragSigMask 0#64).os ⊙
      (fragStdout []).os ⊙ (fragStderr []).os ⊙
      (fragFsEntries (.own 1) spscInitState.os.fs.tree.entries).os ⊙ ({} : LinuxUR) ⊙ ({} : LinuxUR) = _
    simp only [hl, hr]

private theorem spscInitFrag_rel : MachineRelProp spscInitState spscInitFrag := by
  rw [machineRelProp_iff_linux]
  rcases spscInitFrag_fields with ⟨hregs, htpidr, hexclB, _, hdata_eq, hcode_eq, hos_eq⟩
  have hrx_segs : ∀ segs a, (segsCodeFrag segs).rxStage a = none := by
    intro segs
    induction segs with
    | nil => intro _; rfl
    | cons _ _ ih => intro a; change none ⊙ (segsCodeFrag _).rxStage a = none; rw [ih a]; rfl
  have hrx : ∀ a, spscInitFrag.rxStage a = none := fun a => by
    change (none ⊙ none ⊙ none ⊙ none ⊙ none ⊙ none ⊙ none ⊙ (segsCodeFrag spscCodeSegs).rxStage a ⊙ none) = none
    rw [hrx_segs]; rfl
  refine ⟨(by rw [hregs]; rfl), (by rw [htpidr]; exact ⟨trivial, rfl⟩),
    (fun _ hk => by rw [hexclB] at hk; cases hk),
    ⟨fun _ _ _ => Nat.le_refl 5, fun a _ hr => by rw [hrx a] at hr; cases hr⟩, ?_⟩
  unfold LinuxMemRel LinuxMemRelOom; rw [hdata_eq, hcode_eq, hos_eq]
  refine ⟨?_, segsCodeFrag_codeMem_rel spscCodeSegs (fun _ h => h),
    (fun _ _ h => by cases h), trivial, Nat.zero_le _,
    ⟨fun _ => fsOfdInv_initFsState {}, fun _ _ h => by cases h⟩, Nat.zero_le _, trivial,
    ⟨rfl, ⟨_, rfl, rfl, rfl⟩, rfl⟩, ⟨rfl, ⟨_, rfl, rfl, rfl⟩, rfl⟩,
    ⟨Iris.DFrac.valid_own_one, _, rfl, rfl, rfl, rfl⟩, vaSlotsRelCore_unit _ _,
    trivial, rfl, rfl, trivial, (fun _ h => by cases h), (fun _ => trivial)⟩
  intro a c hc
  simp only [fragPtsTo, List.length_replicate, show (36 : Nat) ≤ 2 ^ 64 by decide, ↓reduceIte] at hc
  split at hc
  · rename_i hlt
    have ha : 0x20000 ≤ a.toNat ∧ a.toNat < 0x20024 := by
      have : (a - spscRingAddr).toNat < 36 := hlt; simp only [spscRingAddr] at this; bv_omega
    have hnot_rx : ¬ (0x10000 ≤ a.toNat ∧ a.toNat < 0x10400) := by omega
    obtain rfl := Option.some.inj hc
    refine ⟨Iris.DFrac.valid_own_one, 0#8, by rw [List.getElem_replicate],
      by simp [spscInitState, Mem.isLazyFree, Mem.ofFn, spscInitPerm, ha, hnot_rx]; rfl, ?_,
      by simp [spscInitState, Mem.ofFn, Mem.perm, spscInitPerm, ha, hnot_rx]⟩
    simp only [spscInitState, Mem.ofFn, Mem.read8, spscInitBytes]
    have hnone : spscLookupCodeSeg spscCodeSegs a = none := by
      have hall : spscCodeSegs.all segInRx = true := by decide
      generalize spscCodeSegs = segs at hall
      induction segs with
      | nil => rfl
      | cons s rest ihr =>
          simp only [List.all_cons, Bool.and_eq_true] at hall
          have hrx := hall.1; simp only [segInRx, decide_eq_true_eq] at hrx
          have hlen : s.2.length ≤ 0x10400 - s.1.toNat := by omega
          have hnot : ¬ (a - s.1).toNat < s.2.length := by bv_omega
          simp only [spscLookupCodeSeg, hnot, ↓reduceDIte]; exact ihr hall.2
    rw [hnone]; rfl
  · cases hc

private theorem spscInitFrag_mtRel : MtMachineRelProp (GhostMtState.ofSingle spscInitState) (atTid mainTid spscInitFrag) := by
  rw [mtMachineRelProp_ofSingle_iff]; exact ⟨spscInitFrag_rel, by rw [spscInitFrag_fields.2.2.2.1]; trivial⟩
private theorem spscInitFrag_tpidr : MtTpidrDiscardOnly (atTid mainTid spscInitFrag) := by
  rw [mtTpidrDiscardOnly_atTid_iff, spscInitFrag_fields.2.1]; rfl
private theorem spscInitFrag_exclMon : MtExclMonUnknownOnly (atTid mainTid spscInitFrag) := by
  rw [mtExclMonUnknownOnly_atTid_iff, spscInitFrag_fields.2.2.2.1]; exact exclMonUnknownOnly_unknown
private theorem spscInitFrag_hwMonRel :
    MtHwMonRel .conc (GhostMtState.ofSingle spscInitState) (atTid mainTid spscInitFrag) := by
  have hch : ∀ segs, (segsCodeFrag segs).hwMon = {} := by
    intro segs; induction segs with
    | nil => rfl
    | cons hd tl ih => simp [segsCodeFrag, ih]; rfl
  have hhw0 : spscInitFrag.hwMon =
      { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none } := by
    simp [spscInitFrag, hch, fragRegs, fragRegsCore, fragTpidr, fragSigAltStack, fragSigMask,
      fragStdout, fragStderr, fragFsEntries, fragPtsTo]; rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [mtExclMonAddrUnknownOnly_atTid_iff, hhw0]; trivial
  · intro t _ _; dsimp only [atTid, toThreadCpu]; split <;> trivial
  · intro t; dsimp only [atTid, toThreadCpu]; split <;> trivial
  · intro t ⟨_, hc⟩; dsimp only [atTid, toThreadCpu] at hc; split at hc <;> cases hc
  · intro ag hag; simp [atTid, hhw0] at hag
  · intro ag hag; simp [atTid, hhw0] at hag
  · intro ag hag; simp [atTid, hhw0] at hag
private theorem spscInitState_va : UserVaMapped spscInitState.mem := by
  intro a hmap; simp only [spscInitState, Mem.ofFn, Mem.perm, spscInitPerm] at hmap
  by_cases h1 : 0x10000 ≤ a.toNat ∧ a.toNat < 0x10400
  · simp [USER_VA_LIMIT]; omega
  · by_cases h2 : 0x20000 ≤ a.toNat ∧ a.toNat < 0x20024
    · simp [USER_VA_LIMIT]; omega
    · simp [h1, h2] at hmap
private theorem spscInitState_sig : SigStateInvCore spscInitState.os := by
  simp [SigStateInvCore, spscInitState]

private theorem spsc_data_frag_split {Extra : Nat → Iris.GFunctor} :
    ownMtFrag (Extra := Extra) (atTid mainTid (fragPtsTo spscRingAddr (.own 1) (List.replicate 36 0#8))) ⊢
      iprop(ptsTo32 spscRingAddr (.own 1) 0#32 ∗ ptsTo32 (spscRingAddr + 4#64) (.own 1) 0#32 ∗
            ptsTo64 (spscSlotAddr spscRingAddr 0) (.own 1) 0#64 ∗
            ptsTo64 (spscSlotAddr spscRingAddr 1) (.own 1) 0#64 ∗
            ptsTo32 spscCell1Addr (.own 1) 0#32 ∗ ptsTo32 spscCell2Addr (.own 1) 0#32 ∗
            ptsTo32 spscDoneAddr (.own 1) 0#32) := by
  have hrep : List.replicate 36 0#8 =
      leBytes32 0#32 ++ (leBytes32 0#32 ++ (leBytes64 0#64 ++ (leBytes64 0#64 ++
        (leBytes32 0#32 ++ (leBytes32 0#32 ++ leBytes32 0#32))))) := rfl
  rw [hrep]; repeat rw [fragPtsTo_append (by decide)]
  repeat rw [atTid_op]; repeat rw [ownMtFrag_op]
  rw [← ptsTo32_eq_atTid mainTid, ← ptsTo32_eq_atTid mainTid, ← ptsTo64_eq_atTid mainTid,
      ← ptsTo64_eq_atTid mainTid, ← ptsTo32_eq_atTid mainTid, ← ptsTo32_eq_atTid mainTid,
      ← ptsTo32_eq_atTid mainTid]
  exact BIBase.Entails.of_eq (by
    simp only [spscRingAddr, spscSlotAddr, spscCell1Addr, spscCell2Addr, spscDoneAddr]; rfl)

private theorem spsc_code_frag_split {Extra : Nat → Iris.GFunctor} :
    ownMtFrag (Extra := Extra) (atTid mainTid (segsCodeFrag spscCodeSegs)) ⊢ spscAllCode := by
  change ownMtFrag (atTid mainTid (
    fragCodeAt spscMainAddr (wordsToBytes spscMainWords) ⊙
    fragCodeAt spscWorkerAddr (wordsToBytes spscWorkerWords) ⊙
    fragCodeAt spscFailAddr (wordsToBytes spscFailWords) ⊙
    fragCodeAt spscNewAddr (wordsToBytes spscRingNewWords) ⊙
    fragCodeAt spscPushAddr (wordsToBytes (spscPushWords 1)) ⊙
    fragCodeAt spscPopAddr (wordsToBytes (spscPopWords 1)) ⊙
    fragCodeAt spscSigAddr (wordsToBytes futexLatchSignalWords) ⊙
    fragCodeAt spscWaitAddr (wordsToBytes futexLatchWaitWords) ⊙ {})) ⊢ _
  repeat rw [atTid_op]; repeat rw [ownMtFrag_op]
  exact BI.sep_mono (codeWords_of_frag _ _ (by decide)) (BI.sep_mono (codeWords_of_frag _ _ (by decide))
    (BI.sep_mono (codeWords_of_frag _ _ (by decide)) (BI.sep_mono (codeWords_of_frag _ _ (by decide))
      (BI.sep_mono (codeWords_of_frag _ _ (by decide)) (BI.sep_mono (codeWords_of_frag _ _ (by decide))
        (BI.sep_mono (codeWords_of_frag _ _ (by decide))
          ((BI.sep_mono (codeWords_of_frag _ _ (by decide)) .rfl).trans BI.sep_elim_left)))))))

private theorem spsc_example_wp :
    iprop(singleThread (.own 1) ∗ ownMtFrag (atTid mainTid spscInitFrag) ∗
          erasedTrace ∗ exclMonAt mainTid none) ⊢
      |={⊤, ⊤}=> wpGen (Extra := SpscExExtra) Program.pureMem spscExitSpec mainTid ⊤ spscInitState.pc := by
  refine .trans ?_ AtomSep.MtIris.fupd_intro
  rw [wpGen_eq]
  change _ ⊢ wpStop (Extra := SpscExExtra) Program.pureMem (termStop spscExitSpec) mainTid ⊤ spscMainAddr
  refine .trans ?_ (spsc_main_wp (Extra := SpscExExtra) (rb0 := MachineRegs.ofState spscInitState)
    (entries := spscInitState.os.fs.tree.entries))
  unfold spscInitFrag
  repeat rw [atTid_op]
  repeat rw [ownMtFrag_op]
  rw [← regsOwnAt_eq, ← tpidrOwnAt_eq]
  have hcode := spsc_code_frag_split (Extra := SpscExExtra)
  have hdata := spsc_data_frag_split (Extra := SpscExExtra)
  refine (BI.sep_mono .rfl (BI.sep_mono
    (BI.sep_mono .rfl (BI.sep_mono .rfl (BI.sep_mono .rfl (BI.sep_mono .rfl
      (BI.sep_mono .rfl (BI.sep_mono .rfl (BI.sep_mono .rfl
        (BI.sep_mono hcode hdata)))))))) .rfl)).trans ?_
  sep_ac [spscPreEnv, spscInitTls, spscIo]

/-! ## Section 5: Closed End-to-End Adequacy & `ProcessPartialRunsTo` Theorems -/

public section

/-- Closed end-to-end multi-threaded adequacy for the 2-thread lock-free `SpscRing` example
under `Program.pureMem`: every reachable state is either still running with a valid next step,
or cleanly terminated (`signal = none`, empty `stdout`/`stderr`) with exact exit code `42`
(`2 * 10 + 22`, witnessing strict FIFO ordering) when `SYS_clone` spawned the producer
or `11` (`EAGAIN`) when `SYS_clone` failed. -/
theorem spsc_example_adequacy :
    ∀ ms' tr,
      MtStepsTrace Program.pureMem (MtState.ofSingle spscInitState) ms' tr →
        (∃ o, ProcessTerminated ms' o ∧ spscExitSpec ms' o tr) ∨
        (ms'.procStatus = .Running ∧ ∃ ms'', MtStepU Program.pureMem ms' ms'') :=
  mt_wpGen_adequacy_outcome_erased_excl
    rfl spscInitState_va spscInitState_sig
    spscInitFrag_mtRel spscInitFrag_tpidr (mtDitRel_atTid _ _ _)
    spsc_example_wp spscInitFrag_exclMon (hhw := spscInitFrag_hwMonRel)

/-- Closed `ProcessPartialRunsTo` corollary for the 2-thread lock-free `SpscRing` example
under `Program.pureMem`, via `MtAdequacyUnified.mt_wp_adequacy_processPartialRunsTo_erased_excl`. -/
theorem spsc_example_partialRunsTo :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle spscInitState)
      spscOutcomePost (fun _ => False) (fun _ _ => True) := by
  refine mt_wp_adequacy_processPartialRunsTo_erased_excl (Extra := SpscExExtra)
    rfl spscInitState_va spscInitState_sig
    spscInitFrag_mtRel spscInitFrag_tpidr (mtDitRel_atTid _ _ _) ?_ spscInitFrag_exclMon
    (hhw := spscInitFrag_hwMonRel)
  refine spsc_example_wp.trans (AtomSep.MtIris.fupd_mono ?_)
  refine wpGen_mono (fun ms term tr h => ?_) mainTid ⊤ spscInitState.pc
  rcases h with ⟨out, rfl, hsig, hout, herr, hcode⟩
  exact ⟨⟨hsig, hout, herr, hcode⟩, trivial⟩

/-- Direct ghost allocation + FIFO prefix demonstration for `spscRing_alloc` and
`spsc_fifo_prefix` over an arbitrary (possibly non-timeless) payload `Φ`. -/
theorem spsc_alloc_fifo_nonTimeless {Extra : Nat → Iris.GFunctor}
    [InConstG Extra SpscGhostUR]
    (N : AtomSep.MtIris.Namespace) (E : CoPset) (hsub : N.mask ⊆ E)
    {ringAddr : BitVec 64} {k : Nat} (Φ : BitVec 64 → MtIPropFor Extra)
    (hk1 : 1 ≤ k) (hk16 : k ≤ 16) (halign : ringAddr.toNat % 8 = 0)
    (hva : ringAddr.toNat + 8 + 8 * 2 ^ k ≤ USER_VA_LIMIT) :
    iprop(ptsTo32 ringAddr (.own 1) 0#32 ∗ ptsTo32 (ringAddr + 4#64) (.own 1) 0#32 ∗
          spscFreeSlots ringAddr (2 ^ k)) ⊢
      |={E, E}=> ∃ γ, isSpscRing N ringAddr k γ Φ ∗ spscProducer γ [] ∗ spscConsumer γ [] ∗
        ⌜([] : List (BitVec 64)) <+: [] ∧ 0 ≤ 2 ^ k⌝ := by
  refine (spscRing_alloc N E Φ hk1 hk16 halign hva).trans ?_
  refine AtomSep.MtIris.fupd_elim (BI.exists_elim fun γ => ?_)
  have hdup : isSpscRing (Extra := Extra) N ringAddr k γ Φ ⊢
      iprop(isSpscRing N ringAddr k γ Φ ∗ isSpscRing N ringAddr k γ Φ) := BI.persistent_sep_dup_mp
  refine (BI.sep_mono hdup .rfl).trans ?_
  refine .trans (by sep_ac : _ ⊢ iprop(
      (isSpscRing N ringAddr k γ Φ ∗ spscProducer γ [] ∗ spscConsumer γ []) ∗
      isSpscRing N ringAddr k γ Φ)) ?_
  refine (BI.sep_mono (spsc_fifo_prefix (N := N) (Φ := Φ) hsub) .rfl).trans ?_
  refine fupd_sep_frame_r.trans (AtomSep.MtIris.fupd_mono ?_)
  refine BI.exists_intro_trans γ ?_
  sep_ac

end

end ProofLib.Arm64.Concurrent.Lib
