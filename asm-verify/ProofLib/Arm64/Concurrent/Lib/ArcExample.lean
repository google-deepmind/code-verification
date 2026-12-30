/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import ProofLib.Core.WorldBase
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.Arc

import ProofLib.Arm64.Concurrent.Lib.Ghost
import ProofLib.Arm64.Concurrent.Lib.SyscallSteps
import ProofLib.Arm64.Concurrent.Lib.SpinLock
import ProofLib.Arm64.Core.MtAdequacyUnified
import ProofLib.Arm64.Core.MtWorld
import ProofLib.Arm64.Core.MtWpUnified
import ProofLib.Arm64.Core.MtInvariants
import ProofLib.Arm64.Core.World

/-!
# Closed End-to-End Multi-Threaded `Arc` Example

Self-contained 2-thread AArch64 example exercising `ProofLib.Arm64.Concurrent.Lib.Arc`
(`arc_new`, `arc_clone`, `arc_drop`) under `Program.pureMem` with real `SYS_clone`
multi-threading, zero locks, and zero futexes. Main writes `42#32` to `arcDataAddr`,
creates an `Arc` at `arcCntAddr`, clones into two half-shares, and spawns a worker
(exiting `11` on `SYS_clone` failure). Both threads concurrently read `[arcDataAddr]`
via `.own (1/2)`, drop via wait-free `LDADDAL` (`arc_drop`), and whichever thread drops
LAST obtains exclusive `.own 1` ownership to zero `[arcDataAddr] := 0`. Worker exits
with `SYS_exit(0)`; Main exits with `SYS_exit_group(42)`.
-/

open Arm64 Arm64.Process AtomSep AtomSep.MtIris
open Iris.BI Iris.BI.BIBase Iris.ORA

namespace ProofLib.Arm64.Concurrent.Lib

public section

/-! ### 1. Program Layout, Machine Code, Initial State, & Specifications -/

@[expose] def arcMainAddr   : BitVec 64 := 0x10000#64
@[expose] def arcWorkerAddr : BitVec 64 := 0x10100#64
@[expose] def arcFailAddr   : BitVec 64 := 0x10200#64
@[expose] def arcNewAddr    : BitVec 64 := 0x10300#64
@[expose] def arcCloneAddr  : BitVec 64 := 0x10400#64
@[expose] def arcDropAddr   : BitVec 64 := 0x10500#64
@[expose] def arcCntAddr    : BitVec 64 := 0x20000#64
@[expose] def arcDataAddr   : BitVec 64 := 0x20004#64

/-- Main thread code (22 insns at `arcMainAddr`): init data & `Arc`, clone, `SYS_clone`, concurrent read/drop/destroy, `SYS_exit_group(42)`. -/
@[expose] def arcMainWords : List (BitVec 32) :=
  [ 0xd2a00054#32  -- 0x10000: movz x20, #2, lsl #16      (x20 := arcCntAddr = 0x20000)
  , 0x52800541#32  -- 0x10004: movz w1, #42               (w1 := 42)
  , 0xb9000681#32  -- 0x10008: str  w1, [x20, #4]         ([arcDataAddr] := 42)
  , 0xaa1403e0#32  -- 0x1000c: mov  x0, x20               (x0 := arcCntAddr)
  , 0x940000bc#32  -- 0x10010: bl   arcNewAddr            (arc_new(&cnt))
  , 0x940000fb#32  -- 0x10014: bl   arcCloneAddr          (arc_clone(&cnt); x0 preserved)
  , 0xd281e000#32  -- 0x10018: movz x0, #0x0f00           (flags lo)
  , 0xf2a00020#32  -- 0x1001c: movk x0, #1, lsl #16       (x0 := CLONE_THREAD_REQUIRED = 0x10f00)
  , 0xd2800001#32  -- 0x10020: movz x1, #0                (child_stack := 0)
  , 0xd2801b88#32  -- 0x10024: movz x8, #220              (SYS_clone)
  , 0xd4000001#32  -- 0x10028: svc  #0
  , 0xb40006a0#32  -- 0x1002c: cbz  x0, arcWorkerAddr     (child -> 0x10100)
  , 0xb7f80e80#32  -- 0x10030: tbnz x0, #63, arcFailAddr  (error -> 0x10200)
  , 0xb9400693#32  -- 0x10034: ldr  w19, [x20, #4]        (fractional read: w19 := 42)
  , 0xaa1403e0#32  -- 0x10038: mov  x0, x20               (x0 := arcCntAddr)
  , 0x94000131#32  -- 0x1003c: bl   arcDropAddr           (w0 := arc_drop(&cnt))
  , 0x51000400#32  -- 0x10040: sub  w0, w0, #1            (w0 := prev - 1)
  , 0x35000040#32  -- 0x10044: cbnz w0, +8                (skip destructor if prev ≠ 1)
  , 0xb900069f#32  -- 0x10048: str  wzr, [x20, #4]        (exclusive destructor: [arcDataAddr] := 0)
  , 0x2a1303e0#32  -- 0x1004c: mov  w0, w19               (w0 := 42)
  , 0xd2800bc8#32  -- 0x10050: movz x8, #94               (SYS_exit_group)
  , 0xd4000001#32  -- 0x10054: svc  #0
  ]

/-- Worker thread code (9 insns at `arcWorkerAddr`): concurrent read/drop/destroy, `SYS_exit(0)`. -/
@[expose] def arcWorkerWords : List (BitVec 32) :=
  [ 0xb9400693#32  -- 0x10100: ldr  w19, [x20, #4]        (fractional read: w19 := 42)
  , 0xaa1403e0#32  -- 0x10104: mov  x0, x20               (x0 := arcCntAddr)
  , 0x940000fe#32  -- 0x10108: bl   arcDropAddr           (w0 := arc_drop(&cnt))
  , 0x51000400#32  -- 0x1010c: sub  w0, w0, #1            (w0 := prev - 1)
  , 0x35000040#32  -- 0x10110: cbnz w0, +8                (skip destructor if prev ≠ 1)
  , 0xb900069f#32  -- 0x10114: str  wzr, [x20, #4]        (exclusive destructor: [arcDataAddr] := 0)
  , 0xd2800000#32  -- 0x10118: movz x0, #0                (exit status := 0)
  , 0xd2800ba8#32  -- 0x1011c: movz x8, #93               (SYS_exit)
  , 0xd4000001#32  -- 0x10120: svc  #0
  ]

/-- Clone-failure exit stub (3 insns at `arcFailAddr`): `SYS_exit_group(11)` (`EAGAIN`). -/
@[expose] def arcFailWords : List (BitVec 32) :=
  [ 0xd2800160#32  -- 0x10200: movz x0, #11               (exit code := 11 / EAGAIN)
  , 0xd2800bc8#32  -- 0x10204: movz x8, #94               (SYS_exit_group)
  , 0xd4000001#32  -- 0x10208: svc  #0
  ]

@[expose] def arcCodeSegs : List (BitVec 64 × List (BitVec 8)) :=
  [ (arcMainAddr, wordsToBytes arcMainWords), (arcWorkerAddr, wordsToBytes arcWorkerWords),
    (arcFailAddr, wordsToBytes arcFailWords), (arcNewAddr, wordsToBytes arcNewWords),
    (arcCloneAddr, wordsToBytes arcCloneWords), (arcDropAddr, wordsToBytes arcDropWords) ]

@[expose] def arcLookupCodeSeg : List (BitVec 64 × List (BitVec 8)) → BitVec 64 → Option (BitVec 8)
  | [], _ => none
  | (base, bs) :: rest, a => if h : (a - base).toNat < bs.length then some (bs[(a - base).toNat]'h) else arcLookupCodeSeg rest a

@[expose] def arcInitPerm (a : BitVec 64) : Option Perm :=
  if (arcLookupCodeSeg arcCodeSegs a).isSome then some Perm.rx
  else if arcCntAddr.toNat ≤ a.toNat ∧ a.toNat < arcCntAddr.toNat + 8 then some Perm.rw else none

@[expose] def arcInitBytes (a : BitVec 64) : BitVec 8 := (arcLookupCodeSeg arcCodeSegs a).getD 0#8

@[expose] def arcInitFds (fd : BitVec 64) : Option FdEntry :=
  if fd = 0#64 then some (stdioStdinFd 0) else if fd = 1#64 ∨ fd = 2#64 then some stdioOutFd else none

@[expose] def arcInitState : Arm64.State :=
  { pc := arcMainAddr, mem := Mem.ofFn arcInitBytes arcInitPerm,
    os := { fs := AsmCore.Process.initFsState {} }, cpu := CpuProfile.armv8_1 }

/-- Clean termination spec: `signal = none`, empty `stdout`/`stderr`, exit `42` when
`SYS_clone` spawned the worker or `11` (`EAGAIN`) when `SYS_clone` failed. -/
@[expose] def arcExitSpec (_ms' : MtState) : TermOutcome → List Arm64.Effect → Prop
  | .exited out, _ =>
      out.signal = none ∧ out.stdout = [] ∧ out.stderr = [] ∧
        (out.exitCode = 42#64 ∨ out.exitCode = 11#64)
  | .oom _, _ => False

@[expose] def arcOutcomePost (out : ProcessOutcome) : Prop :=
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

private abbrev ArcExampleExtra : Nat → Iris.GFunctor := consExtra ArcGhostUR emptyExtra
private def arcPayloadRes {Extra : Nat → Iris.GFunctor} (q : Iris.Qp) : MtIPropFor Extra := ptsTo32 arcDataAddr (.own q) 42#32
private theorem arcPayloadRes_split {Extra : Nat → Iris.GFunctor} (q1 q2 : Iris.Qp) :
    arcPayloadRes (Extra := Extra) (q1 + q2) ⊢ iprop(arcPayloadRes q1 ∗ arcPayloadRes q2) := ptsTo32_split arcDataAddr (.own q1) (.own q2) 42#32
private theorem arcPayloadRes_combine {Extra : Nat → Iris.GFunctor} (q1 q2 : Iris.Qp) :
    iprop(arcPayloadRes (Extra := Extra) q1 ∗ arcPayloadRes q2) ⊢ arcPayloadRes (q1 + q2) := ptsTo32_combine arcDataAddr (.own q1) (.own q2) 42#32

private def arcEnv {Extra : Nat → Iris.GFunctor} : MtIPropFor Extra :=
  iprop(codeWords arcMainAddr arcMainWords ∗ codeWords arcWorkerAddr arcWorkerWords ∗
    codeWords arcFailAddr arcFailWords ∗ codeWords arcNewAddr arcNewWords ∗
    codeWords arcCloneAddr arcCloneWords ∗ codeWords arcDropAddr arcDropWords ∗ erasedTrace)
private instance {Extra : Nat → Iris.GFunctor} : Iris.BI.Persistent (arcEnv (Extra := Extra)) := by unfold arcEnv; infer_instance

private def arcExitRes {Extra : Nat → Iris.GFunctor} (entries : AsmCore.FsPath → Option AsmCore.FsEntry) : MtIPropFor Extra :=
  iprop(ownMtFrag (atTid mainTid (fragStdout [])) ∗ ownMtFrag (atTid mainTid (fragStderr [])) ∗
    ownMtFrag (atTid mainTid (fragFsEntries (.own 1) entries)))
private def arcCloneRes {Extra : Nat → Iris.GFunctor} : MtIPropFor Extra :=
  iprop(tpidrOwnAt mainTid .discard 0#64 ∗ ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
    ownMtFrag (atTid mainTid (fragSigMask 0#64)))

private theorem entails_ac {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra} (h : P = Q) : P ⊢ Q := by rw [h]
private theorem monoL {Extra : Nat → Iris.GFunctor} {P1 P2 Q : MtIPropFor Extra} (h : P1 ⊢ P2) : iprop(P1 ∗ Q) ⊢ iprop(P2 ∗ Q) := sep_mono h entails_refl
private theorem monoR {Extra : Nat → Iris.GFunctor} {P Q1 Q2 : MtIPropFor Extra} (h : Q1 ⊢ Q2) : iprop(P ∗ Q1) ⊢ iprop(P ∗ Q2) := sep_mono entails_refl h
private theorem dupPersL {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra} [Iris.BI.Persistent P] :
    iprop(P ∗ Q) ⊢ iprop(P ∗ P ∗ Q) := (monoL (Iris.BI.persistent_sep_dup (P := P)).mp).trans (entails_ac (by ac_rfl))
private theorem wandIntroR {Extra : Nat → Iris.GFunctor} {P Q R : MtIPropFor Extra} (h : iprop(P ∗ Q) ⊢ R) : P ⊢ iprop(Q -∗ R) :=
  wand_intro ((entails_ac (by ac_rfl)).trans h)
private theorem pureElimL {Extra : Nat → Iris.GFunctor} {φ : Prop} {P Q : MtIPropFor Extra} (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  (and_intro sep_elim_left sep_elim_right).trans (pure_elim_left h)
private theorem pureElimR {Extra : Nat → Iris.GFunctor} {φ : Prop} {P Q : MtIPropFor Extra} (h : φ → P ⊢ Q) : iprop(P ∗ ⌜φ⌝) ⊢ Q :=
  (entails_ac (by ac_rfl)).trans (pureElimL h)
private theorem orElimL {Extra : Nat → Iris.GFunctor} {P1 P2 R Q : MtIPropFor Extra}
    (h1 : iprop(P1 ∗ R) ⊢ Q) (h2 : iprop(P2 ∗ R) ⊢ Q) : iprop((P1 ∨ P2) ∗ R) ⊢ Q :=
  (monoL (or_elim (wandIntroR h1) (wandIntroR h2))).trans wand_elim_left
private theorem existsElimL {Extra : Nat → Iris.GFunctor} {α : Type} {P : α → MtIPropFor Extra} {R Q : MtIPropFor Extra}
    (h : ∀ x, iprop(P x ∗ R) ⊢ Q) : iprop((∃ x, P x) ∗ R) ⊢ Q :=
  (monoL (exists_elim fun x => wandIntroR (h x))).trans wand_elim_left

private theorem arcEnv_pair {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h1 : arcEnv (Extra := Extra) ⊢ P) (h2 : arcEnv (Extra := Extra) ⊢ Q) : arcEnv (Extra := Extra) ⊢ iprop(P ∗ Q) :=
  (Iris.BI.persistent_sep_dup (P := arcEnv)).mp.trans (sep_mono h1 h2)
private theorem arcEnv_trace {Extra : Nat → Iris.GFunctor} : arcEnv (Extra := Extra) ⊢ erasedTrace := by
  unfold arcEnv; exact sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans
    (sep_elim_right.trans (sep_elim_right.trans sep_elim_right))))
private theorem arcEnv_main_word {Extra : Nat → Iris.GFunctor} {pc : BitVec 64} {w : BitVec 32}
    (i : Nat) (hget : arcMainWords[i]? = some w := by rfl) (hpc : pc = arcMainAddr + BitVec.ofNat 64 (4 * i) := by decide) :
    arcEnv (Extra := Extra) ⊢ iprop(codeWord pc w ∗ erasedTrace) :=
  arcEnv_pair (by unfold arcEnv; exact sep_elim_left.trans (codeWords_lookup i hget hpc)) arcEnv_trace
private theorem arcEnv_worker_word {Extra : Nat → Iris.GFunctor} {pc : BitVec 64} {w : BitVec 32}
    (i : Nat) (hget : arcWorkerWords[i]? = some w := by rfl) (hpc : pc = arcWorkerAddr + BitVec.ofNat 64 (4 * i) := by decide) :
    arcEnv (Extra := Extra) ⊢ iprop(codeWord pc w ∗ erasedTrace) :=
  arcEnv_pair (by unfold arcEnv; exact (sep_elim_right.trans sep_elim_left).trans (codeWords_lookup i hget hpc)) arcEnv_trace
private theorem arcEnv_fail_word {Extra : Nat → Iris.GFunctor} {pc : BitVec 64} {w : BitVec 32}
    (i : Nat) (hget : arcFailWords[i]? = some w := by rfl) (hpc : pc = arcFailAddr + BitVec.ofNat 64 (4 * i) := by decide) :
    arcEnv (Extra := Extra) ⊢ iprop(codeWord pc w ∗ erasedTrace) :=
  arcEnv_pair (by unfold arcEnv; exact (sep_elim_right.trans (sep_elim_right.trans sep_elim_left)).trans (codeWords_lookup i hget hpc)) arcEnv_trace
private theorem arcEnv_new {Extra : Nat → Iris.GFunctor} :
    arcEnv (Extra := Extra) ⊢ iprop(codeWords arcNewAddr arcNewWords ∗ erasedTrace) :=
  arcEnv_pair (by unfold arcEnv; exact sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left))) arcEnv_trace
private theorem arcEnv_clone {Extra : Nat → Iris.GFunctor} :
    arcEnv (Extra := Extra) ⊢ iprop(codeWords arcCloneAddr arcCloneWords ∗ erasedTrace) :=
  arcEnv_pair (by unfold arcEnv; exact sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left)))) arcEnv_trace
private theorem arcEnv_drop {Extra : Nat → Iris.GFunctor} :
    arcEnv (Extra := Extra) ⊢ iprop(codeWords arcDropAddr arcDropWords ∗ erasedTrace) :=
  arcEnv_pair (by unfold arcEnv; exact sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left))))) arcEnv_trace

private theorem step_env_pure {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {pc pc' : BitVec 64} {word : BitVec 32}
    {rb rb' : MachineRegs} {R : MtIPropFor Extra}
    (hword : arcEnv (Extra := Extra) ⊢ iprop(codeWord pc word ∗ erasedTrace))
    (heval : evalPureWord? pc word rb = some (pc', rb'))
    (hcont : iprop(arcEnv ∗ regsOwnAt tid rb' ∗ R) ⊢ wpStop prog stop tid ⊤ pc')
    (halign : pc.toNat % 4 = 0 := by decide) :
    iprop(arcEnv ∗ regsOwnAt tid rb ∗ R) ⊢ wpStop prog stop tid ⊤ pc := by
  rw [← wpModeStop_div] at hcont ⊢
  exact wpModeStop_step_run (m := .div) (wpOneStep_evalPureWord halign heval)
    ((dupPersL.trans (monoL hword)).trans (entails_ac (Q := iprop((codeWord pc word ∗
      regsOwnAt tid rb ∗ erasedTrace) ∗ (arcEnv ∗ R))) (by ac_rfl))) ((entails_ac (by ac_rfl)).trans hcont)

private theorem step_env_ldr32 {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {pc ea off : BitVec 64} {word v : BitVec 32}
    {rn rt : Reg} {dq : Iris.DFrac} {rb : MachineRegs} {R : MtIPropFor Extra}
    (hword : arcEnv (Extra := Extra) ⊢ iprop(codeWord pc word ∗ erasedTrace)) (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W32 .W32 false rt (.Offset rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + off = ea)
    (hcont : iprop(arcEnv ∗ regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) ∗ ptsTo32 ea dq v ∗ R) ⊢
      wpStop prog stop tid ⊤ (pc + 4#64)) :
    iprop(arcEnv ∗ regsOwnAt tid rb ∗ ptsTo32 ea dq v ∗ R) ⊢ wpStop prog stop tid ⊤ pc := by
  rw [← wpModeStop_div] at hcont ⊢
  exact wpModeStop_step_run (m := .div) (wpOneStep_ldr32 halign hdec hrn hea)
    ((dupPersL.trans (monoL hword)).trans (entails_ac (Q := iprop((codeWord pc word ∗
      regsOwnAt tid rb ∗ ptsTo32 ea dq v ∗ erasedTrace) ∗ (arcEnv ∗ R))) (by ac_rfl))) ((entails_ac (by ac_rfl)).trans hcont)

private theorem step_env_str32 {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {pc ea off : BitVec 64} {word old : BitVec 32}
    {rn rt : Reg} {rb : MachineRegs} {r : ExclRes} {R : MtIPropFor Extra}
    (hword : arcEnv (Extra := Extra) ⊢ iprop(codeWord pc word ∗ erasedTrace)) (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W32 rt (.Offset rn off))) (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + off = ea)
    (hcont : iprop(arcEnv ∗ regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) ((rb.readReg64 rt).truncate 32) ∗
      exclMonAt tid none ∗ R) ⊢ wpStop prog stop tid ⊤ (pc + 4#64)) :
    iprop(arcEnv ∗ regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) old ∗ exclMonAt tid r ∗ R) ⊢ wpStop prog stop tid ⊤ pc := by
  rw [← wpModeStop_div] at hcont ⊢
  exact wpModeStop_step_run (m := .div) (wpOneStep_str32 halign hdec hrn hea)
    ((dupPersL.trans (monoL hword)).trans (entails_ac (Q := iprop((codeWord pc word ∗
      regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) old ∗ exclMonAt tid r ∗ erasedTrace) ∗ (arcEnv ∗ R))) (by ac_rfl)))
    ((entails_ac (by ac_rfl)).trans hcont)

/-! ### 3. Pure Instruction Evaluation Lemmas (Inline `by decide` Decodings) -/

private theorem eval_movz {pc : BitVec 64} {w : BitVec 32} {rw_ : RegWidth} {rd : BitVec 5}
    {imm : BitVec 16} {shift : Nat} (val : BitVec 64) (rb : MachineRegs)
    (hdec : Arm64.decode w = some (.moveWide rw_ .MOVZ (.gpr rd) imm shift))
    (hval : imm.zeroExtend 64 <<< shift = val := by decide) :
    evalPureWord? pc w rb = some (pc + 4#64, rb.writeReg rw_ (.gpr rd) val) := by
  cases rw_ <;> simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalMoveWidePure, hval]
private theorem eval_bl {pc off : BitVec 64} {w : BitVec 32} (target retPc : BitVec 64) (rb : MachineRegs)
    (hdec : Arm64.decode w = some (.bl off)) (htgt : pc + off = target := by decide) (hret : pc + 4#64 = retPc := by decide) :
    evalPureWord? pc w rb = some (target, rb.writeReg .W64 (.gpr 30#5) retPc) := by
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, MachineRegs.writeReg64, MachineRegs.writeReg, htgt, hret]
private theorem eval_mov_x0_x20 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xaa1403e0#32 rb = some (pc + 4#64, rb.writeReg .W64 (.gpr 0#5) rb.x20) := by
  simp [evalPureWord?, (by decide : Arm64.decode 0xaa1403e0#32 = some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0)),
    isPureRegInstr, evalPureInstr?, evalLogicalShiftPure, evalLogicalPure, shiftVal, shift64,
    applyOptPState, MachineRegs.readReg64, MachineRegs.readReg, MachineRegs.readGpr]
private theorem eval_movk_x0_1_16 (pc : BitVec 64) (rb : MachineRegs) (hx0 : rb.x0 = 0x0f00#64) :
    evalPureWord? pc 0xf2a00020#32 rb = some (pc + 4#64, rb.writeReg .W64 (.gpr 0#5) CLONE_THREAD_REQUIRED) := by
  rw [(by decide : CLONE_THREAD_REQUIRED = 69376#64)]
  simp [evalPureWord?, (by decide : Arm64.decode 0xf2a00020#32 = some (.moveWide .W64 .MOVK (.gpr 0#5) 1#16 16)),
    isPureRegInstr, evalPureInstr?, evalMoveWidePure, MachineRegs.readReg64, MachineRegs.readReg, MachineRegs.readGpr, hx0]
private theorem eval_cbz_x0_taken (rb : MachineRegs) (hx0 : rb.x0 = 0#64) :
    evalPureWord? (arcMainAddr + 44#64) 0xb40006a0#32 rb = some (arcWorkerAddr, rb) := by
  simp [evalPureWord?, (by decide : Arm64.decode 0xb40006a0#32 = some (.cbz .W64 false (.gpr 0#5) 0xd4#64)),
    isPureRegInstr, evalPureInstr?, MachineRegs.readReg64, MachineRegs.readReg, MachineRegs.readGpr, hx0, arcMainAddr, arcWorkerAddr]
private theorem eval_cbz_x0_notTaken (rb : MachineRegs) (hx0 : rb.x0 ≠ 0#64) :
    evalPureWord? (arcMainAddr + 44#64) 0xb40006a0#32 rb = some (arcMainAddr + 48#64, rb) := by
  simp [evalPureWord?, (by decide : Arm64.decode 0xb40006a0#32 = some (.cbz .W64 false (.gpr 0#5) 0xd4#64)),
    isPureRegInstr, evalPureInstr?, MachineRegs.readReg64, MachineRegs.readReg, MachineRegs.readGpr, hx0, arcMainAddr]
private theorem eval_tbnz_x0_63_notTaken (rb : MachineRegs) (hx0 : rb.x0[63] = false) :
    evalPureWord? (arcMainAddr + 48#64) 0xb7f80e80#32 rb = some (arcMainAddr + 52#64, rb) := by
  simp [evalPureWord?, (by decide : Arm64.decode 0xb7f80e80#32 = some (.tbz .W64 true (.gpr 0#5) 63 0x1d0#64)),
    isPureRegInstr, evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr, hx0, arcMainAddr]
private theorem eval_tbnz_x0_63_taken (rb : MachineRegs) (hx0 : rb.x0 = -Arm64.EAGAIN ∨ rb.x0 = -AsmCore.ENOMEM) :
    evalPureWord? (arcMainAddr + 48#64) 0xb7f80e80#32 rb = some (arcFailAddr, rb) := by
  rcases hx0 with h | h <;>
    simp [evalPureWord?, (by decide : Arm64.decode 0xb7f80e80#32 = some (.tbz .W64 true (.gpr 0#5) 63 0x1d0#64)),
      isPureRegInstr, evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr, h, Arm64.EAGAIN, AsmCore.ENOMEM, arcMainAddr, arcFailAddr]
private theorem eval_sub_w0_1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x51000400#32 rb = some (pc + 4#64, rb.writeReg .W32 (.gpr 0#5) (((rb.x0.truncate 32) - 1#32).zeroExtend 64)) := by
  simp [evalPureWord?, (by decide : Arm64.decode 0x51000400#32 = some (.addSubImm .W32 .SUB (.gpr 0#5) (.gpr 0#5) 1#12 false)),
    isPureRegInstr, evalPureInstr?, evalAddSubImmPure, evalAddSubNoCarry, applyOptPState,
    MachineRegs.readReg32, MachineRegs.readReg64, MachineRegs.readReg, MachineRegs.readGpr]
private theorem eval_cbnz_w0_notTaken (pc : BitVec 64) (rb : MachineRegs) (hw0 : rb.x0.truncate 32 = 0#32) :
    evalPureWord? pc 0x35000040#32 rb = some (pc + 4#64, rb) := by
  simp [evalPureWord?, (by decide : Arm64.decode 0x35000040#32 = some (.cbz .W32 true (.gpr 0#5) 8#64)),
    isPureRegInstr, evalPureInstr?, MachineRegs.readReg32, MachineRegs.readReg64, MachineRegs.readReg, MachineRegs.readGpr, hw0]
private theorem eval_cbnz_w0_taken (pc : BitVec 64) (rb : MachineRegs) (hw0 : rb.x0.truncate 32 ≠ 0#32) :
    evalPureWord? pc 0x35000040#32 rb = some (pc + 8#64, rb) := by
  have h64 : (rb.x0.truncate 32).zeroExtend 64 ≠ 0#64 := fun h => hw0 ((zeroExtend_32_64_eq_iff _ 0#32).mp h)
  simp [evalPureWord?, (by decide : Arm64.decode 0x35000040#32 = some (.cbz .W32 true (.gpr 0#5) 8#64)),
    isPureRegInstr, evalPureInstr?, MachineRegs.readReg32, MachineRegs.readReg64, MachineRegs.readReg, MachineRegs.readGpr, h64]
private theorem eval_mov_w0_w19 (pc : BitVec 64) (rb : MachineRegs) (hx19 : rb.x19 = 42#64) :
    evalPureWord? pc 0x2a1303e0#32 rb = some (pc + 4#64, rb.writeReg .W32 (.gpr 0#5) 42#64) := by
  simp [evalPureWord?, (by decide : Arm64.decode 0x2a1303e0#32 = some (.logicalShift .W32 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0)),
    isPureRegInstr, evalPureInstr?, evalLogicalShiftPure, evalLogicalPure, shiftVal, shift32,
    applyOptPState, MachineRegs.readReg32, MachineRegs.readReg64, MachineRegs.readReg, MachineRegs.readGpr, hx19]

/-! ### 4. Shared Concurrent Read + `arc_drop` + Conditional Exclusive Destructor WP -/

/-- Shared 6-insn read-drop-destructor block run concurrently by Main (`0x10034`) and Worker (`0x10100`):
reads `[arcDataAddr]` into `w19` via `.own q`, calls wait-free `arc_drop`, and if last dropper (`w0 = 1`)
zeroes `[arcDataAddr] := 0` using the reclaimed exclusive `.own 1` permission before jumping to `basePc + 24`. -/
private theorem arc_read_drop_cleanup_wp {Extra : Nat → Iris.GFunctor}
    [InConstG Extra ArcGhostUR] {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {γ : ArcHandle} {basePc : BitVec 64} {blWord : BitVec 32}
    {q : Iris.Qp} {rb : MachineRegs} {r : ExclRes}
    (halign : basePc.toNat % 4 = 0) (hx20 : rb.x20 = arcCntAddr)
    (hw0 : arcEnv (Extra := Extra) ⊢ iprop(codeWord basePc 0xb9400693#32 ∗ erasedTrace))
    (hw1 : arcEnv (Extra := Extra) ⊢ iprop(codeWord (basePc + 4#64) 0xaa1403e0#32 ∗ erasedTrace))
    (hw2 : arcEnv (Extra := Extra) ⊢ iprop(codeWord (basePc + 8#64) blWord ∗ erasedTrace))
    (hw3 : arcEnv (Extra := Extra) ⊢ iprop(codeWord (basePc + 12#64) 0x51000400#32 ∗ erasedTrace))
    (hw4 : arcEnv (Extra := Extra) ⊢ iprop(codeWord (basePc + 16#64) 0x35000040#32 ∗ erasedTrace))
    (hw5 : arcEnv (Extra := Extra) ⊢ iprop(codeWord (basePc + 20#64) 0xb900069f#32 ∗ erasedTrace))
    (hbl : ∀ rb_ : MachineRegs, evalPureWord? (basePc + 8#64) blWord rb_ =
      some (arcDropAddr, rb_.writeReg .W64 (.gpr 30#5) (basePc + 12#64))) :
    iprop(arcEnv (Extra := Extra) ∗ regsOwnAt tid rb ∗ arcPayloadRes q ∗
      isArc N γ arcCntAddr arcPayloadRes ∗ exclMonAt tid r ∗ arcRef γ q ∗
      (∀ rb' : MachineRegs, ⌜rb'.x19 = 42#64⌝ -∗ regsOwnAt tid rb' -∗
        wpStop prog stop tid ⊤ (basePc + 24#64))) ⊢ wpStop prog stop tid ⊤ basePc := by
  let K : MtIPropFor Extra := iprop(∀ rb' : MachineRegs, ⌜rb'.x19 = 42#64⌝ -∗ regsOwnAt tid rb' -∗ wpStop prog stop tid ⊤ (basePc + 24#64))
  change iprop(arcEnv (Extra := Extra) ∗ regsOwnAt tid rb ∗ ptsTo32 arcDataAddr (.own q) 42#32 ∗
    isArc N γ arcCntAddr arcPayloadRes ∗ exclMonAt tid r ∗ arcRef γ q ∗ K) ⊢ _
  refine step_env_ldr32 hw0 halign (by decide : Arm64.decode 0xb9400693#32 = some (.ldr .W32 .W32 false (.gpr 19#5) (.Offset (.gpr 20#5) 4#64)))
    (by decide) (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx20, arcCntAddr, arcDataAddr]) ?_
  let rb1 : MachineRegs := rb.writeReg .W32 (.gpr 19#5) ((42#32).zeroExtend 64)
  refine step_env_pure hw1 (eval_mov_x0_x20 (basePc + 4#64) rb1) ?_ (mod4_add halign (by decide))
  let rb2 : MachineRegs := rb1.writeReg .W64 (.gpr 0#5) rb1.x20
  rw [show (basePc + 4#64) + 4#64 = basePc + 8#64 by bv_omega]
  refine step_env_pure hw2 (hbl rb2) ?_ (mod4_add halign (by decide))
  let rb3 : MachineRegs := rb2.writeReg .W64 (.gpr 30#5) (basePc + 12#64)
  have hdrop := arc_drop (Extra := Extra) (prog := prog) (stop := stop) (tid := tid) (N := N) (E := ⊤)
    (γ := γ) (cntAddr := arcCntAddr) (dropPc := arcDropAddr) (R := arcPayloadRes) (q := q)
    (rb := rb3) (r := r) arcPayloadRes_combine (by decide) N.sub_top hx20
  have hprep : iprop(arcEnv (Extra := Extra) ∗ regsOwnAt tid rb3 ∗ ptsTo32 arcDataAddr (.own q) 42#32 ∗
      isArc N γ arcCntAddr arcPayloadRes ∗ exclMonAt tid r ∗ arcRef γ q ∗ K) ⊢
      iprop((codeWords arcDropAddr arcDropWords ∗ isArc N γ arcCntAddr arcPayloadRes ∗ erasedTrace ∗
        regsOwnAt tid rb3 ∗ exclMonAt tid r ∗ arcRef γ q ∗ arcPayloadRes q) ∗ (arcEnv ∗ K)) :=
    (dupPersL.trans (monoL arcEnv_drop)).trans (entails_ac (by unfold arcPayloadRes; ac_rfl))
  refine hprep.trans ((monoR ?_).trans ((entails_ac (by simp only [mtSep_assoc]; rfl)).trans hdrop))
  -- Continuation after `arc_drop`
  refine forall_intro fun rb4 => wandIntroR (pureElimR fun hcal4 =>
    wandIntroR (wandIntroR (wandIntroR (wandIntroR ?_))))
  change _ ⊢ wpStop prog stop tid ⊤ (basePc + 12#64)
  have hrb4_x19 : rb4.x19 = 42#64 := hcal4.x19_eq
  have hrb4_x20 : rb4.x20 = arcCntAddr := hcal4.x20_eq.trans hx20
  have invoke_cont : ∀ rb5 : MachineRegs, rb5.x19 = 42#64 →
      iprop(K ∗ regsOwnAt tid rb5) ⊢ wpStop prog stop tid ⊤ (basePc + 24#64) := fun rb5 hx19 =>
    ((monoL (Q := regsOwnAt tid rb5) (forall_elim rb5)).trans
      (monoL ((sep_emp.mpr.trans (monoR (pure_intro hx19))).trans wand_elim_left))).trans wand_elim_left
  refine (entails_ac (mtSep_comm _ _)).trans (orElimL ?_ ?_)
  · -- Case A: LAST dropper (`w0 = 1#32`) — owns exclusive `arcPayloadRes 1 ∗ ptsTo32 arcCntAddr (.own 1) 0#32`
    refine (entails_ac (mtSep_assoc _ _ _)).trans (pureElimL fun ⟨hw0_eq, _⟩ => ?_)
    refine (entails_ac (Q := iprop(arcEnv (Extra := Extra) ∗ regsOwnAt tid rb4 ∗
      ptsTo32 arcDataAddr (.own 1) 42#32 ∗ exclMonAt tid none ∗
      ptsTo32 arcCntAddr (.own 1) 0#32 ∗ arcPermit γ 1 ∗ K)) (by unfold arcPayloadRes; ac_rfl)).trans ?_
    refine step_env_pure hw3 (eval_sub_w0_1 (basePc + 12#64) rb4) ?_ (mod4_add halign (by decide))
    let rb5 : MachineRegs := rb4.writeReg .W32 (.gpr 0#5) (((rb4.x0.truncate 32) - 1#32).zeroExtend 64)
    have hrb5_w0 : rb5.x0.truncate 32 = 0#32 := by simp [rb5, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, hw0_eq]
    rw [show (basePc + 12#64) + 4#64 = basePc + 16#64 by bv_omega]
    refine step_env_pure hw4 (eval_cbnz_w0_notTaken (basePc + 16#64) rb5 hrb5_w0) ?_ (mod4_add halign (by decide))
    rw [show (basePc + 16#64) + 4#64 = basePc + 20#64 by bv_omega]
    -- Exclusive destructor: `STR wzr, [x20, #4]` (`[arcDataAddr] := 0#32`)
    refine step_env_str32 hw5 (mod4_add halign (by decide))
      (by decide : Arm64.decode 0xb900069f#32 = some (.str .W32 .xzr (.Offset (.gpr 20#5) 4#64)))
      (by decide) (by simp [rb5, MachineRegs.readReg64, MachineRegs.readGpr,
        MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, hrb4_x20, arcCntAddr, arcDataAddr]) ?_
    rw [show (basePc + 20#64) + 4#64 = basePc + 24#64 by bv_omega]
    exact ((entails_ac (by ac_rfl)).trans (sep_elim_left (Q := iprop(arcEnv (Extra := Extra) ∗
      ptsTo32 arcDataAddr (.own 1) ((rb5.readReg64 .xzr).truncate 32) ∗ exclMonAt tid none ∗
      ptsTo32 arcCntAddr (.own 1) 0#32 ∗ arcPermit γ 1)))).trans (invoke_cont rb5 hrb4_x19)
  · -- Case B: NOT last dropper (`w0 ≠ 1#32`) — skips destructor via `CBNZ w0, +8`
    refine pureElimL fun ⟨hw0_ne, _⟩ => ?_
    refine (entails_ac (Q := iprop(arcEnv (Extra := Extra) ∗ regsOwnAt tid rb4 ∗
      exclMonAt tid none ∗ arcPermit γ 1 ∗ K)) (by ac_rfl)).trans ?_
    refine step_env_pure hw3 (eval_sub_w0_1 (basePc + 12#64) rb4) ?_ (mod4_add halign (by decide))
    let rb5 : MachineRegs := rb4.writeReg .W32 (.gpr 0#5) (((rb4.x0.truncate 32) - 1#32).zeroExtend 64)
    have hrb5_w0_ne : rb5.x0.truncate 32 ≠ 0#32 := fun h0 => by
      have hsub0 : rb4.x0.truncate 32 - 1#32 = 0#32 := by
        simpa [rb5, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr] using h0
      apply hw0_ne; bv_omega
    rw [show (basePc + 12#64) + 4#64 = basePc + 16#64 by bv_omega]
    refine step_env_pure hw4 (eval_cbnz_w0_taken (basePc + 16#64) rb5 hrb5_w0_ne) ?_ (mod4_add halign (by decide))
    rw [show (basePc + 16#64) + 8#64 = basePc + 24#64 by bv_omega]
    exact ((entails_ac (by ac_rfl)).trans (sep_elim_left (Q := iprop(arcEnv (Extra := Extra) ∗
      exclMonAt tid none ∗ arcPermit γ 1)))).trans (invoke_cont rb5 hrb4_x19)

/-! ### 5. Worker Thread, Fail Stub, & Main Thread WP Proofs -/

private theorem arc_worker_wp {Extra : Nat → Iris.GFunctor} [InConstG Extra ArcGhostUR]
    {stop : MtState → List Arm64.Effect → Prop} {childTid : Tid} (hchild : 2 ≤ childTid)
    {N : AtomSep.MtIris.Namespace} {γ : ArcHandle} {q : Iris.Qp}
    {rb : MachineRegs} (hx0 : rb.x0 = 0#64) (hx20 : rb.x20 = arcCntAddr) :
    iprop(arcEnv (Extra := Extra) ∗ regsOwnAt childTid rb ∗ isArc N γ arcCntAddr arcPayloadRes ∗
      exclMonAt childTid none ∗ arcRef γ q ∗ arcPayloadRes q) ⊢
      wpStop Program.pureMem stop childTid ⊤ (arcMainAddr + 44#64) := by
  refine step_env_pure (arcEnv_main_word 11) (eval_cbz_x0_taken rb hx0) ?_
  have hblock := arc_read_drop_cleanup_wp (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (tid := childTid) (N := N) (γ := γ) (basePc := arcWorkerAddr) (blWord := 0x940000fe#32)
    (q := q) (rb := rb) (r := none) (by decide) hx20
    (arcEnv_worker_word 0) (arcEnv_worker_word 1) (arcEnv_worker_word 2)
    (arcEnv_worker_word 3) (arcEnv_worker_word 4) (arcEnv_worker_word 5)
    (fun r_ => eval_bl arcDropAddr (arcWorkerAddr + 12#64) r_ (by decide : Arm64.decode 0x940000fe#32 = some (.bl 0x3f8#64)))
  have hcont_wk : arcEnv (Extra := Extra) ⊢
      (∀ rb' : MachineRegs, ⌜rb'.x19 = 42#64⌝ -∗ regsOwnAt childTid rb' -∗
        wpStop Program.pureMem stop childTid ⊤ (arcWorkerAddr + 24#64)) := by
    refine forall_intro fun rb' => wandIntroR (pureElimR fun _ => wandIntroR ?_)
    refine (sep_emp.mpr.trans (entails_ac (Q := iprop(arcEnv (Extra := Extra) ∗ regsOwnAt childTid rb' ∗ emp)) (by ac_rfl))).trans ?_
    refine step_env_pure (arcEnv_worker_word 6)
      (eval_movz 0#64 rb' (by decide : Arm64.decode 0xd2800000#32 = some (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0))) ?_
    let rb1 : MachineRegs := rb'.writeReg .W64 (.gpr 0#5) 0#64
    refine step_env_pure (arcEnv_worker_word 7)
      (eval_movz SYS_EXIT rb1 (by decide : Arm64.decode 0xd2800ba8#32 = some (.moveWide .W64 .MOVZ (.gpr 8#5) 93#16 0))) ?_
    let rb2 : MachineRegs := rb1.writeReg .W64 (.gpr 8#5) SYS_EXIT
    exact ((monoL (arcEnv_worker_word (pc := ((arcWorkerAddr + 24#64) + 4#64) + 4#64) 8)).trans
      ((entails_ac (by ac_rfl)).trans (sep_elim_left (Q := iprop(emp))))).trans
      (wpStop_exit_thread (Extra := Extra) (prog := Program.pureMem) (stop := stop) (tid := childTid) (E := ⊤)
        (pc := ((arcWorkerAddr + 24#64) + 4#64) + 4#64) (rb := rb2) rfl (by decide)
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : mainTid < 2) hchild)) rfl)
  exact ((dupPersL.trans (entails_ac (Q := iprop((arcEnv (Extra := Extra) ∗ regsOwnAt childTid rb ∗
      isArc N γ arcCntAddr arcPayloadRes ∗ exclMonAt childTid none ∗ arcRef γ q ∗ arcPayloadRes q) ∗ arcEnv))
    (by ac_rfl))).trans ((monoR hcont_wk).trans (entails_ac (by ac_rfl)))).trans hblock

private theorem arc_fail_wp {Extra : Nat → Iris.GFunctor}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {rb : MachineRegs} {entries : AsmCore.FsPath → Option AsmCore.FsEntry}
    (hpost : ∀ ms' tr', ms'.shared.fs.entries = entries →
      Φ_exit ms' (.exited { exitCode := 11#64, stdout := [], stderr := [], fs := ms'.shared.fs }) tr') :
    iprop(arcEnv (Extra := Extra) ∗ regsOwnAt mainTid rb ∗ singleThread (.own 1) ∗ arcExitRes entries) ⊢
      wpStop Program.pureMem (termStop Φ_exit) mainTid ⊤ arcFailAddr := by
  refine step_env_pure (arcEnv_fail_word 0)
    (eval_movz 11#64 rb (by decide : Arm64.decode 0xd2800160#32 = some (.moveWide .W64 .MOVZ (.gpr 0#5) 11#16 0))) ?_
  let rb1 : MachineRegs := rb.writeReg .W64 (.gpr 0#5) 11#64
  refine step_env_pure (arcEnv_fail_word 1)
    (eval_movz SYS_EXIT_GROUP rb1 (by decide : Arm64.decode 0xd2800bc8#32 = some (.moveWide .W64 .MOVZ (.gpr 8#5) 94#16 0))) ?_
  let rb2 : MachineRegs := rb1.writeReg .W64 (.gpr 8#5) SYS_EXIT_GROUP
  exact ((monoL (arcEnv_fail_word (pc := (arcFailAddr + 4#64) + 4#64) 2)).trans
    (entails_ac (by unfold arcExitRes; ac_rfl))).trans
    (wpStop_exit_group_single (Extra := Extra) (prog := Program.pureMem) (Φ_exit := Φ_exit)
      (tid := mainTid) (E := ⊤) (pc := (arcFailAddr + 4#64) + 4#64) (rb := rb2)
      (outBytes := []) (errBytes := []) (dq := .own 1) (sdq := .own 1) (entries := entries)
      rfl (by decide) rfl (fun ms' tr' hent => by
        simpa [rb2, rb1, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
          using hpost ms' tr' hent))

private theorem arc_main_wp {Extra : Nat → Iris.GFunctor} [InConstG Extra ArcGhostUR]
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {rb0 : MachineRegs} {entries : AsmCore.FsPath → Option AsmCore.FsEntry}
    (hpost_multi : ∀ ms' tr', ms'.shared.fs.entries = entries →
      Φ_exit ms' (.exited { exitCode := 42#64, stdout := [], stderr := [], fs := ms'.shared.fs }) tr')
    (hpost_single : ∀ ms' tr', ms'.shared.fs.entries = entries →
      Φ_exit ms' (.exited { exitCode := 11#64, stdout := [], stderr := [], fs := ms'.shared.fs }) tr') :
    iprop(arcEnv (Extra := Extra) ∗ regsOwnAt mainTid rb0 ∗
      ptsTo32 arcDataAddr (.own 1) 0#32 ∗ exclMonAt mainTid none ∗
      ptsTo32 arcCntAddr (.own 1) 0#32 ∗ mtCpuLse ∗ singleThread (.own 1) ∗
      arcCloneRes ∗ arcExitRes entries) ⊢
      wpStop Program.pureMem (termStop Φ_exit) mainTid ⊤ arcMainAddr := by
  let S : MtIPropFor Extra := singleThread (.own 1)
  let E : MtIPropFor Extra := arcExitRes entries
  let C : MtIPropFor Extra := arcCloneRes
  change iprop(arcEnv ∗ regsOwnAt mainTid rb0 ∗ ptsTo32 arcDataAddr (.own 1) 0#32 ∗
    exclMonAt mainTid none ∗ ptsTo32 arcCntAddr (.own 1) 0#32 ∗ mtCpuLse ∗ S ∗ C ∗ E) ⊢ _
  -- 0x10000..0x10010: store `42` into `arcDataAddr`, set `x0 := arcCntAddr`, call `arc_new`
  refine step_env_pure (arcEnv_main_word 0)
    (eval_movz arcCntAddr rb0 (by decide : Arm64.decode 0xd2a00054#32 = some (.moveWide .W64 .MOVZ (.gpr 20#5) 2#16 16))) ?_
  let rb1 : MachineRegs := rb0.writeReg .W64 (.gpr 20#5) arcCntAddr
  refine step_env_pure (arcEnv_main_word 1)
    (eval_movz 42#64 rb1 (by decide : Arm64.decode 0x52800541#32 = some (.moveWide .W32 .MOVZ (.gpr 1#5) 42#16 0))) ?_
  let rb2 : MachineRegs := rb1.writeReg .W32 (.gpr 1#5) 42#64
  refine step_env_str32 (arcEnv_main_word 2) (by decide)
    (by decide : Arm64.decode 0xb9000681#32 = some (.str .W32 (.gpr 1#5) (.Offset (.gpr 20#5) 4#64)))
    (by decide) (by simp [rb1, MachineRegs.readReg64, MachineRegs.readGpr,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, arcCntAddr, arcDataAddr]) ?_
  change iprop(arcEnv ∗ regsOwnAt mainTid rb2 ∗ ptsTo32 arcDataAddr (.own 1) 42#32 ∗ _) ⊢ _
  refine step_env_pure (arcEnv_main_word 3) (eval_mov_x0_x20 (((arcMainAddr + 4#64) + 4#64) + 4#64) rb2) ?_
  let rb3 : MachineRegs := rb2.writeReg .W64 (.gpr 0#5) rb2.x20
  rw [show (((arcMainAddr + 4#64) + 4#64) + 4#64) + 4#64 = arcMainAddr + 16#64 by decide]
  refine step_env_pure (arcEnv_main_word 4)
    (eval_bl arcNewAddr (arcMainAddr + 20#64) rb3 (by decide : Arm64.decode 0x940000bc#32 = some (.bl 0x2f0#64))) ?_
  let rb4 : MachineRegs := rb3.writeReg .W64 (.gpr 30#5) (arcMainAddr + 20#64)
  have hnew := arc_new (Extra := Extra) (m := .div) (prog := Program.pureMem) (stop := termStop Φ_exit)
    (tid := mainTid) (N := nsRoot) (E := ⊤) (cntAddr := arcCntAddr) (newPc := arcNewAddr)
    (old := 0#32) (R := arcPayloadRes) (rb := rb4) (r := none) (by decide) (by decide) rfl
  rw [wpModeStop_div] at hnew
  refine ((dupPersL.trans (monoL arcEnv_new)).trans (entails_ac (Q := iprop((mtCpuLse ∗ codeWords arcNewAddr arcNewWords ∗
      erasedTrace ∗ regsOwnAt mainTid rb4 ∗ exclMonAt mainTid none ∗ ptsTo32 arcCntAddr (.own 1) 0#32) ∗
      (arcEnv ∗ ptsTo32 arcDataAddr (.own 1) 42#32 ∗ S ∗ C ∗ E))) (by ac_rfl))).trans
    ((monoR ?_).trans ((entails_ac (by simp only [mtSep_assoc]; rfl)).trans hnew))
  -- 0x10014: after `arc_new`, call `arc_clone` (x0 preserved = arcCntAddr)
  refine forall_intro fun γ => forall_intro fun rb5 =>
    wandIntroR (pureElimR fun ⟨hcal5, hrb5_x0⟩ => wandIntroR (wandIntroR (wandIntroR (wandIntroR (wandIntroR ?_)))))
  change _ ⊢ wpStop Program.pureMem (termStop Φ_exit) mainTid ⊤ (arcMainAddr + 20#64)
  let A : MtIPropFor Extra := isArc nsRoot γ arcCntAddr arcPayloadRes
  have hrb5_x20 : rb5.x20 = arcCntAddr := hcal5.x20_eq
  refine (entails_ac (Q := iprop(arcEnv ∗ regsOwnAt mainTid rb5 ∗ ptsTo32 arcDataAddr (.own 1) 42#32 ∗
    S ∗ C ∗ E ∗ A ∗ arcRef γ 1 ∗ arcPermit γ arcMaxClones ∗ exclMonAt mainTid none)) (by dsimp only [A]; ac_rfl)).trans ?_
  refine step_env_pure (arcEnv_main_word 5)
    (eval_bl arcCloneAddr (arcMainAddr + 24#64) rb5 (by decide : Arm64.decode 0x940000fb#32 = some (.bl 0x3ec#64))) ?_
  let rb6 : MachineRegs := rb5.writeReg .W64 (.gpr 30#5) (arcMainAddr + 24#64)
  have hperm1 : arcPermit (Extra := Extra) γ arcMaxClones ⊢ arcPermit γ 1 := by
    rw [(by decide : arcMaxClones = 1 + (arcMaxClones - 1))]
    exact (arcPermit_split γ 1 (arcMaxClones - 1)).trans sep_elim_left
  have hclone := arc_clone (Extra := Extra) (m := .div) (prog := Program.pureMem) (stop := termStop Φ_exit)
    (tid := mainTid) (N := nsRoot) (E := ⊤) (γ := γ) (cntAddr := arcCntAddr) (clonePc := arcCloneAddr)
    (R := arcPayloadRes) (q := 1) (rb := rb6) (r := none) arcPayloadRes_split (by decide) nsRoot.sub_top hrb5_x0
  rw [wpModeStop_div] at hclone
  have hdupA : A ⊢ iprop(A ∗ A) := (Iris.BI.persistent_sep_dup (P := A)).mp
  refine (((dupPersL.trans (monoL arcEnv_clone)).trans ((entails_ac (Q := iprop(arcPermit γ arcMaxClones ∗
      (codeWords arcCloneAddr arcCloneWords ∗ erasedTrace ∗ arcEnv ∗ regsOwnAt mainTid rb6 ∗
        ptsTo32 arcDataAddr (.own 1) 42#32 ∗ S ∗ C ∗ E ∗ A ∗ arcRef γ 1 ∗ exclMonAt mainTid none)))
      (by ac_rfl)).trans (monoL hperm1))).trans (((entails_ac (Q := iprop(A ∗ (arcPermit γ 1 ∗
      codeWords arcCloneAddr arcCloneWords ∗ erasedTrace ∗ arcEnv ∗ regsOwnAt mainTid rb6 ∗
      ptsTo32 arcDataAddr (.own 1) 42#32 ∗ S ∗ C ∗ E ∗ arcRef γ 1 ∗ exclMonAt mainTid none)))
      (by ac_rfl)).trans (monoL hdupA)).trans (entails_ac (Q := iprop((codeWords arcCloneAddr arcCloneWords ∗
        A ∗ erasedTrace ∗ regsOwnAt mainTid rb6 ∗ exclMonAt mainTid none ∗ arcPermit γ 1 ∗ arcRef γ 1 ∗
        arcPayloadRes 1) ∗ (arcEnv ∗ A ∗ S ∗ C ∗ E))) (by unfold arcPayloadRes; ac_rfl)))).trans
    ((monoR ?_).trans ((entails_ac (by simp only [mtSep_assoc]; rfl)).trans hclone))
  -- 0x10018..0x10028: after `arc_clone`, prepare `SYS_clone` and transfer one half-share to Worker
  refine forall_intro fun rb7 => wandIntroR (pureElimR fun ⟨hcal7, _, _⟩ =>
    wandIntroR (wandIntroR (wandIntroR (wandIntroR (wandIntroR (wandIntroR ?_))))))
  change _ ⊢ wpStop Program.pureMem (termStop Φ_exit) mainTid ⊤ (arcMainAddr + 24#64)
  have hrb7_x20 : rb7.x20 = arcCntAddr := hcal7.x20_eq.trans hrb5_x20
  let qh : Iris.Qp := (1 : Iris.Qp).half
  let Sh : MtIPropFor Extra := iprop(arcRef γ qh ∗ arcPayloadRes qh)
  refine (entails_ac (Q := iprop(arcEnv ∗ regsOwnAt mainTid rb7 ∗ A ∗ S ∗ C ∗ E ∗
    exclMonAt mainTid none ∗ Sh ∗ Sh)) (by dsimp only [Sh]; ac_rfl)).trans ?_
  refine step_env_pure (arcEnv_main_word 6) (eval_movz 0x0f00#64 rb7 (by decide : Arm64.decode 0xd281e000#32 = some (.moveWide .W64 .MOVZ (.gpr 0#5) 0x0f00#16 0))) ?_
  let rb8 : MachineRegs := rb7.writeReg .W64 (.gpr 0#5) 0x0f00#64
  refine step_env_pure (arcEnv_main_word 7) (eval_movk_x0_1_16 ((arcMainAddr + 24#64) + 4#64) rb8 rfl) ?_
  let rb9 : MachineRegs := rb8.writeReg .W64 (.gpr 0#5) CLONE_THREAD_REQUIRED
  refine step_env_pure (arcEnv_main_word 8) (eval_movz 0#64 rb9 (by decide : Arm64.decode 0xd2800001#32 = some (.moveWide .W64 .MOVZ (.gpr 1#5) 0#16 0))) ?_
  let rb10 : MachineRegs := rb9.writeReg .W64 (.gpr 1#5) 0#64
  refine step_env_pure (arcEnv_main_word 9) (eval_movz SYS_CLONE rb10 (by decide : Arm64.decode 0xd2801b88#32 = some (.moveWide .W64 .MOVZ (.gpr 8#5) 220#16 0))) ?_
  let rb11 : MachineRegs := rb10.writeReg .W64 (.gpr 8#5) SYS_CLONE
  have hrb11_x0 : rb11.x0 = CLONE_THREAD_REQUIRED := rfl
  rw [show ((((arcMainAddr + 24#64) + 4#64) + 4#64) + 4#64) + 4#64 = arcMainAddr + 40#64 by decide]
  have hclone_svc := wpStop_clone_first (Extra := Extra) (prog := Program.pureMem) (stop := termStop Φ_exit)
    (tid := mainTid) (E := ⊤) (pc := arcMainAddr + 40#64) (rb := rb11) (dq := .discard) (tp := 0#64)
    (sas := {}) (sm := 0#64) rfl (by decide) rfl
    (by rw [hrb11_x0]; decide) (by rw [hrb11_x0]; decide) (by rw [hrb11_x0]; decide) (by rw [hrb11_x0]; decide)
  let rbChild : MachineRegs := { rb11 with x0 := 0#64, sp := if (rb11.x1 == 0#64) = true then rb11.sp else rb11.x1 }
  have hworker_wand : iprop(arcEnv ∗ A ∗ Sh) ⊢
      iprop(∀ childTid : Tid, ⌜2 ≤ childTid⌝ -∗
        (multiThreaded ∗ regsOwnAt childTid rbChild ∗
        tpidrOwnAt childTid .discard (if (rb11.x0 &&& CLONE_SETTLS != 0#64) = true then rb11.x3 else 0#64) ∗
        ownMtFrag (atTid childTid (fragSigAltStack {})) ∗ ownMtFrag (atTid childTid (fragSigMask 0#64)) ∗
        ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗ exclMonAt childTid none) -∗
        wpStop Program.pureMem (termStop Φ_exit) childTid ⊤ ((arcMainAddr + 40#64) + 4#64)) := by
    refine forall_intro fun childTid => wandIntroR (pureElimR fun hchild => wandIntroR ?_)
    rw [show (arcMainAddr + 40#64) + 4#64 = arcMainAddr + 44#64 by decide]
    exact ((entails_ac (by dsimp only [A, Sh]; ac_rfl)).trans (sep_elim_left (Q := iprop(multiThreaded (Extra := Extra) ∗
      tpidrOwnAt childTid .discard (if (rb11.x0 &&& CLONE_SETTLS != 0#64) = true then rb11.x3 else 0#64) ∗
      ownMtFrag (atTid childTid (fragSigAltStack {})) ∗ ownMtFrag (atTid childTid (fragSigMask 0#64)) ∗
      ownMtFrag (atTid childTid (fragSigPending 0#64)))))).trans
      (arc_worker_wp (Extra := Extra) (stop := termStop Φ_exit) hchild (N := nsRoot) (γ := γ) (q := qh) (rb := rbChild) rfl hrb7_x20)
  have hparent_wand : iprop(arcEnv ∗ A ∗ exclMonAt mainTid none ∗ Sh ∗ E) ⊢
      iprop(C ∗ erasedTrace ∗ ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
          multiThreaded ∗ regsOwnAt mainTid { rb11 with x0 := BitVec.ofNat 64 retTid }) ∨
          ∃ err, ⌜err = -Arm64.EAGAIN ∨ err = -AsmCore.ENOMEM⌝ ∗ S ∗ regsOwnAt mainTid { rb11 with x0 := err }) -∗
        wpStop Program.pureMem (termStop Φ_exit) mainTid ⊤ ((arcMainAddr + 40#64) + 4#64)) := by
    refine wandIntroR ?_; rw [show (arcMainAddr + 40#64) + 4#64 = arcMainAddr + 44#64 by decide]
    refine (entails_ac (Q := iprop(((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
          multiThreaded ∗ regsOwnAt mainTid { rb11 with x0 := BitVec.ofNat 64 retTid }) ∨
        ∃ err, ⌜err = -Arm64.EAGAIN ∨ err = -AsmCore.ENOMEM⌝ ∗ S ∗ regsOwnAt mainTid { rb11 with x0 := err }) ∗
      (arcEnv ∗ A ∗ exclMonAt mainTid none ∗ Sh ∗ E ∗ C ∗ erasedTrace))) (by ac_rfl)).trans (orElimL ?_ ?_)
    · -- Branch 1: `SYS_clone` SUCCEEDED (`2 ≤ retTid < PID_MAX_LIMIT`, `multiThreaded`)
      refine existsElimL fun retTid => (entails_ac (mtSep_assoc _ _ _)).trans (pureElimL fun ⟨hlo, hhi⟩ => ?_)
      let rbP : MachineRegs := { rb11 with x0 := BitVec.ofNat 64 retTid }
      have hrbP_ne0 : rbP.x0 ≠ 0#64 := by
        intro h
        have hv := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hhi (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 64))] at hv
        change retTid = 0 at hv; exact absurd (hv ▸ (show (2 : Nat) ≤ retTid from hlo)) (by decide)
      have hrbP_bit63 : rbP.x0[63] = false := by
        simp only [rbP, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans hhi (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 64))]
        exact Nat.testBit_lt_two_pow (Nat.lt_trans hhi (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 63))
      refine (entails_ac (Q := iprop(arcEnv ∗ regsOwnAt mainTid rbP ∗ multiThreaded ∗ A ∗
        exclMonAt mainTid none ∗ Sh ∗ E ∗ C ∗ erasedTrace)) (by ac_rfl)).trans ?_
      refine step_env_pure (arcEnv_main_word 11) (eval_cbz_x0_notTaken rbP hrbP_ne0) ?_
      refine step_env_pure (arcEnv_main_word 12) (eval_tbnz_x0_63_notTaken rbP hrbP_bit63) ?_
      have hblock := arc_read_drop_cleanup_wp (Extra := Extra) (prog := Program.pureMem) (stop := termStop Φ_exit)
        (tid := mainTid) (N := nsRoot) (γ := γ) (basePc := arcMainAddr + 52#64) (blWord := 0x94000131#32)
        (q := qh) (rb := rbP) (r := none) (by decide) hrb7_x20 (arcEnv_main_word 13) (arcEnv_main_word 14)
        (arcEnv_main_word 15) (arcEnv_main_word 16) (arcEnv_main_word 17) (arcEnv_main_word 18)
        (fun r_ => eval_bl arcDropAddr ((arcMainAddr + 52#64) + 12#64) r_ (by decide : Arm64.decode 0x94000131#32 = some (.bl 0x4c4#64)))
      have hcont_m : iprop(arcEnv ∗ multiThreaded ∗ E) ⊢
          (∀ rb' : MachineRegs, ⌜rb'.x19 = 42#64⌝ -∗ regsOwnAt mainTid rb' -∗
            wpStop Program.pureMem (termStop Φ_exit) mainTid ⊤ ((arcMainAddr + 52#64) + 24#64)) := by
        refine forall_intro fun rb' => wandIntroR (pureElimR fun hrb'_x19 => wandIntroR ?_)
        refine (entails_ac (Q := iprop(arcEnv ∗ regsOwnAt mainTid rb' ∗ multiThreaded ∗ E)) (by ac_rfl)).trans ?_
        refine step_env_pure (arcEnv_main_word 19) (eval_mov_w0_w19 ((arcMainAddr + 52#64) + 24#64) rb' hrb'_x19) ?_
        let rbE1 : MachineRegs := rb'.writeReg .W32 (.gpr 0#5) 42#64
        refine step_env_pure (arcEnv_main_word 20) (eval_movz SYS_EXIT_GROUP rbE1 (by decide : Arm64.decode 0xd2800bc8#32 = some (.moveWide .W64 .MOVZ (.gpr 8#5) 94#16 0))) ?_
        let rbE2 : MachineRegs := rbE1.writeReg .W64 (.gpr 8#5) SYS_EXIT_GROUP
        exact ((monoL (arcEnv_main_word (pc := (((arcMainAddr + 52#64) + 24#64) + 4#64) + 4#64) 21)).trans
          (entails_ac (by unfold E arcExitRes; ac_rfl))).trans
          (wpStop_exit_group_multi (Extra := Extra) (prog := Program.pureMem) (Φ_exit := Φ_exit) (tid := mainTid)
            (E := ⊤) (pc := (((arcMainAddr + 52#64) + 24#64) + 4#64) + 4#64) (rb := rbE2) (outBytes := [])
            (errBytes := []) (dq := .own 1) (entries := entries) rfl (by decide) rfl
            (fun ms' tr' hent => by simpa [rbE2, rbE1, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr] using hpost_multi ms' tr' hent))
      exact ((dupPersL.trans ((entails_ac (Q := iprop(((arcEnv ∗ regsOwnAt mainTid rbP ∗ A ∗ exclMonAt mainTid none ∗ Sh) ∗
        (arcEnv ∗ multiThreaded ∗ E)) ∗ (C ∗ erasedTrace))) (by ac_rfl)).trans (sep_elim_left (Q := iprop(C ∗ erasedTrace))))).trans
        ((monoR hcont_m).trans (entails_ac (by dsimp only [A, Sh]; ac_rfl)))).trans hblock
    · -- Branch 2: `SYS_clone` FAILED (`err = -EAGAIN ∨ err = -ENOMEM`, `singleThread (.own 1)`)
      refine existsElimL fun err => (entails_ac (mtSep_assoc _ _ _)).trans (pureElimL fun herr => ?_)
      let rbE : MachineRegs := { rb11 with x0 := err }
      have hrbE_ne0 : rbE.x0 ≠ 0#64 := by simp only [rbE]; rcases herr with rfl | rfl <;> decide
      refine (entails_ac (Q := iprop(arcEnv ∗ regsOwnAt mainTid rbE ∗ S ∗ E ∗ A ∗ exclMonAt mainTid none ∗ Sh ∗ C ∗ erasedTrace)) (by ac_rfl)).trans ?_
      refine step_env_pure (arcEnv_main_word 11) (eval_cbz_x0_notTaken rbE hrbE_ne0) ?_
      refine step_env_pure (arcEnv_main_word 12) (eval_tbnz_x0_63_taken rbE herr) ?_
      exact ((entails_ac (by dsimp only [S, E]; ac_rfl)).trans (sep_elim_left (Q := iprop(A ∗ exclMonAt mainTid none ∗ Sh ∗ C ∗ erasedTrace)))).trans (arc_fail_wp hpost_single)
  have hdup_env3 : arcEnv (Extra := Extra) ⊢ iprop((codeWord (arcMainAddr + 40#64) svc0WordU ∗ erasedTrace) ∗ arcEnv ∗ arcEnv) :=
    (Iris.BI.persistent_sep_dup (P := arcEnv)).mp.trans (sep_mono (arcEnv_main_word 10) (Iris.BI.persistent_sep_dup (P := arcEnv)).mp)
  exact (((monoL hdup_env3).trans ((entails_ac (Q := iprop(A ∗ ((codeWord (arcMainAddr + 40#64) svc0WordU ∗ erasedTrace) ∗
      arcEnv ∗ arcEnv ∗ regsOwnAt mainTid rb11 ∗ S ∗ C ∗ E ∗ exclMonAt mainTid none ∗ Sh ∗ Sh))) (by ac_rfl)).trans
      (monoL hdupA))).trans (entails_ac (Q := iprop((codeWord (arcMainAddr + 40#64) svc0WordU ∗ regsOwnAt mainTid rb11 ∗
      C ∗ S ∗ erasedTrace) ∗ (arcEnv ∗ A ∗ Sh) ∗ (arcEnv ∗ A ∗ exclMonAt mainTid none ∗ Sh ∗ E))) (by ac_rfl))).trans
    ((monoR (sep_mono hworker_wand hparent_wand)).trans ((entails_ac (by dsimp only [S, C]; unfold arcCloneRes; ac_rfl)).trans hclone_svc))

/-! ### 6. Initial Fragment & Machine-Relation Proofs -/

private def arcCodeSegsFrag : List (BitVec 64 × List (BitVec 8)) → MachineFrag
  | [] => {}
  | (base, bs) :: rest => Iris.Op.op (fragCodeAt base bs) (arcCodeSegsFrag rest)

private def arcInitFrag : MachineFrag :=
  Iris.Op.op (fragCpuProfile arcInitState.cpu)
    (Iris.Op.op (fragRegs (MachineRegs.ofState arcInitState))
      (Iris.Op.op (fragTpidr .discard 0#64) (Iris.Op.op (fragSigAltStack {})
        (Iris.Op.op (fragSigMask 0#64) (Iris.Op.op (fragStdout []) (Iris.Op.op (fragStderr [])
          (Iris.Op.op (fragFsEntries (.own 1) arcInitState.os.fs.entries)
            (Iris.Op.op (fragPtsTo arcCntAddr (.own 1) (leBytes32 0#32 ++ leBytes32 0#32))
              (arcCodeSegsFrag arcCodeSegs)))))))))

private theorem arcLookupCodeSeg_some_bound {a : BitVec 64} {b : BitVec 8}
    (h : arcLookupCodeSeg arcCodeSegs a = some b) : a.toNat < 0x10600 := by
  simp only [arcCodeSegs, arcLookupCodeSeg, wordsToBytes_length, arcMainWords, arcWorkerWords,
    arcFailWords, arcNewWords, arcCloneWords, arcDropWords, List.length_cons, List.length_nil] at h
  repeat (split at h; · (rename_i hi; simp [arcMainAddr, arcWorkerAddr, arcFailAddr, arcNewAddr, arcCloneAddr, arcDropAddr] at hi; bv_omega))
  cases h

private theorem arcInitState_userVaMapped : UserVaMapped arcInitState.mem := by
  intro a hperm
  simp only [arcInitState, Mem.perm, Mem.ofFn, Option.mapped, arcInitPerm] at hperm
  by_cases h1 : (arcLookupCodeSeg arcCodeSegs a).isSome
  · cases hopt : arcLookupCodeSeg arcCodeSegs a with
    | none => simp [hopt] at h1
    | some _ => exact Nat.lt_trans (arcLookupCodeSeg_some_bound hopt) (by decide)
  · by_cases h2 : arcCntAddr.toNat ≤ a.toNat ∧ a.toNat < arcCntAddr.toNat + 8
    · have : arcCntAddr.toNat = 0x20000 := by decide
      have : (USER_VA_LIMIT : Nat) = 0x0001000000000000 := rfl; omega
    · simp [h1, h2] at hperm

private theorem arcInitState_sigInv : SigStateInvCore arcInitState.os := ⟨by decide, by decide, rfl⟩

private theorem arcSegs_disj {b1 b2 : BitVec 64} {l1 l2 : List (BitVec 8)} {a : BitVec 64}
    (hm1 : (b1, l1) ∈ arcCodeSegs) (hm2 : (b2, l2) ∈ arcCodeSegs)
    (hne : b1 ≠ b2) (h1 : (a - b1).toNat < l1.length) : ¬ ((a - b2).toNat < l2.length) := by
  intro h2
  simp only [arcCodeSegs, List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
  rcases hm1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases hm2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  first | exact hne rfl | (simp only [wordsToBytes_length, arcMainWords, arcWorkerWords, arcFailWords, arcNewWords, arcCloneWords, arcDropWords, List.length_cons, List.length_nil, arcMainAddr, arcWorkerAddr, arcFailAddr, arcNewAddr, arcCloneAddr, arcDropAddr] at h1 h2; bv_omega)

private theorem arcLookupCodeSeg_seg_aux (segs : List (BitVec 64 × List (BitVec 8)))
    (hsub : ∀ p ∈ segs, p ∈ arcCodeSegs) (hnodup : (segs.map Prod.fst).Nodup)
    {base : BitVec 64} {bs : List (BitVec 8)} {a : BitVec 64}
    (hmem : (base, bs) ∈ segs) (hi : (a - base).toNat < bs.length) :
    arcLookupCodeSeg segs a = some (bs[(a - base).toNat]'hi) := by
  induction segs with
  | nil => cases hmem
  | cons hd rest ih =>
      rcases hd with ⟨b0, bs0⟩
      have hnd : b0 ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup := by simpa [List.nodup_cons] using hnodup
      rcases List.mem_cons.mp hmem with hEq | hRest
      · cases hEq; simp only [arcLookupCodeSeg, hi, dite_true]
      · have hdisj := arcSegs_disj (hsub _ (List.mem_cons_of_mem _ hRest)) (hsub _ (List.mem_cons_self ..))
          (fun h => hnd.1 (h ▸ List.mem_map_of_mem hRest)) hi
        simp only [arcLookupCodeSeg, hdisj, dite_false]
        exact ih (fun p hp => hsub p (List.mem_cons_of_mem _ hp)) hnd.2 hRest

private theorem arcCodeSegs_len_le {base : BitVec 64} {bs : List (BitVec 8)}
    (hmem : (base, bs) ∈ arcCodeSegs) : bs.length ≤ 2 ^ 64 := by
  simp only [arcCodeSegs, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private theorem arcCodeSegsFrag_codeMem_rel (segs : List (BitVec 64 × List (BitVec 8)))
    (hsub : ∀ p ∈ segs, p ∈ arcCodeSegs) (hnodup : (segs.map Prod.fst).Nodup) (a : BitVec 64) :
    (∀ ag, (arcCodeSegsFrag segs).codeMem a = some ag →
      ∃ b, ag = Iris.toAgree ⟨b⟩ ∧ arcInitState.mem.perm a = some Perm.rx ∧
        arcInitState.mem.metaReadable a = true ∧ arcInitState.mem.read8 a = b) ∧
    (∀ p ∈ arcCodeSegs, p.1 ∉ segs.map Prod.fst →
      (fragCodeAt p.1 p.2).codeMem a ≠ none → (arcCodeSegsFrag segs).codeMem a = none) := by
  induction segs with
  | nil => exact ⟨fun _ h => (by cases h), fun _ _ _ _ => rfl⟩
  | cons hd rest ih =>
      rcases hd with ⟨base, bs⟩
      have hmem_hd : (base, bs) ∈ arcCodeSegs := hsub _ (List.mem_cons_self ..)
      have hlen_hd : bs.length ≤ 2 ^ 64 := arcCodeSegs_len_le hmem_hd
      have hnd : base ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup := by simpa [List.nodup_cons] using hnodup
      obtain ⟨ih_rel, ih_none⟩ := ih (fun p hp => hsub p (List.mem_cons_of_mem _ hp)) hnd.2
      have hop : (arcCodeSegsFrag ((base, bs) :: rest)).codeMem a =
          (fragCodeAt base bs).codeMem a • (arcCodeSegsFrag rest).codeMem a := rfl
      refine ⟨fun ag hag => ?_, fun p hp hnotin hne => ?_⟩
      · rw [hop] at hag
        by_cases h0 : (fragCodeAt base bs).codeMem a = none
        · rw [h0, Iris.Option.op_none_left_id] at hag; exact ih_rel ag hag
        · rw [ih_none (base, bs) hmem_hd hnd.1 h0, Iris.Option.op_none_right_id] at hag
          simp only [fragCodeAt, hlen_hd, ite_true] at hag; split at hag
          · rename_i hi; injection hag with heq
            have hlk := arcLookupCodeSeg_seg_aux arcCodeSegs (fun _ h => h) (by decide : (arcCodeSegs.map Prod.fst).Nodup) hmem_hd hi
            exact ⟨bs[(a - base).toNat]'hi, heq.symm,
              by simp [arcInitState, Mem.perm, Mem.ofFn, arcInitPerm, hlk],
              by simp [arcInitState, Mem.metaReadable, Mem.ofFn, arcInitPerm, hlk, VmMeta.readable, VmMeta.defaultMeta],
              by simp [arcInitState, Mem.read8, Mem.ofFn, arcInitBytes, hlk]⟩
          · cases hag
      · simp only [List.map_cons, List.mem_cons, not_or] at hnotin
        have hhd_none : (fragCodeAt base bs).codeMem a = none := by
          simp only [fragCodeAt, arcCodeSegs_len_le hp, hlen_hd, ite_true] at hne ⊢
          split at hne
          · rename_i hltp; simp only [arcSegs_disj hp hmem_hd hnotin.1 hltp, dite_false]
          · exact absurd rfl hne
        rw [hop, hhd_none, ih_none p hp hnotin.2 hne]; rfl

private theorem arcCodeSegsFrag_nonCode (segs : List (BitVec 64 × List (BitVec 8))) :
    (arcCodeSegsFrag segs).regs = none ∧ (arcCodeSegsFrag segs).tpidr = none ∧
    (∀ a, (arcCodeSegsFrag segs).dataMem a = none) ∧
    (arcCodeSegsFrag segs).exclMon = none ∧ (arcCodeSegsFrag segs).os = {} := by
  induction segs with
  | nil => exact ⟨rfl, rfl, fun _ => rfl, rfl, rfl⟩
  | cons hd rest ih =>
      rcases ih with ⟨hr, ht, hd', he, ho⟩
      refine ⟨by simp [arcCodeSegsFrag, fragCodeAt, hr]; rfl, by simp [arcCodeSegsFrag, fragCodeAt, ht]; rfl,
        fun a => ?_, by simp [arcCodeSegsFrag, fragCodeAt, he]; rfl, by simp only [arcCodeSegsFrag, MachineFragCore.op_os, ho]; rfl⟩
      change (fragCodeAt hd.1 hd.2).dataMem a • (arcCodeSegsFrag rest).dataMem a = none; rw [hd' a]; rfl

private theorem arcInitFrag_fields :
    arcInitFrag.regs = some (.excl ⟨MachineRegs.ofState arcInitState⟩) ∧
    arcInitFrag.tpidr = some (.discard, Iris.toAgree ⟨0#64⟩) ∧
    arcInitFrag.exclMon = some (.excl ⟨none⟩) ∧
    (∀ a, arcInitFrag.dataMem a = (fragPtsTo arcCntAddr (.own 1) (leBytes32 0#32 ++ leBytes32 0#32)).dataMem a) ∧
    (∀ a, arcInitFrag.codeMem a = (arcCodeSegsFrag arcCodeSegs).codeMem a) ∧
    arcInitFrag.os =
      { sigAltStack := some (.excl ⟨{}⟩), sigMask := some (.excl ⟨0#64⟩),
        stdout := some (.excl ⟨.batch []⟩), stderr := some (.excl ⟨.batch []⟩),
        fsEntries := some (.own 1, Iris.toAgree ⟨.plain arcInitState.os.fs.entries⟩) } := by
  have ⟨hcr, hct, hcd, hce, hco⟩ := arcCodeSegsFrag_nonCode arcCodeSegs
  refine ⟨?_, ?_, ?_, fun a => ?_, fun a => ?_, ?_⟩
  · simp [arcInitFrag, hcr, Iris.Option.op_none_left_id, Iris.Option.op_none_right_id, fragCpuProfile, fragCpuBitsCore, fragRegs, fragRegsCore, fragTpidr, fragSigAltStack, fragSigMask, fragStdout, fragStderr, fragFsEntries, fragPtsTo]
  · simp [arcInitFrag, hct, Iris.Option.op_none_left_id, Iris.Option.op_none_right_id, fragCpuProfile, fragCpuBitsCore, fragRegs, fragRegsCore, fragTpidr, fragSigAltStack, fragSigMask, fragStdout, fragStderr, fragFsEntries, fragPtsTo]
  · simp [arcInitFrag, hce, Iris.Option.op_none_left_id, Iris.Option.op_none_right_id, fragCpuProfile, fragCpuBitsCore, fragRegs, fragRegsCore, fragTpidr, fragSigAltStack, fragSigMask, fragStdout, fragStderr, fragFsEntries, fragPtsTo]
  · change (fragCpuProfile _).dataMem a • ((fragRegs _).dataMem a • ((fragTpidr _ _).dataMem a • ((fragSigAltStack _).dataMem a • ((fragSigMask _).dataMem a • ((fragStdout _).dataMem a • ((fragStderr _).dataMem a • ((fragFsEntries _ _).dataMem a • ((fragPtsTo _ _ _).dataMem a • (arcCodeSegsFrag arcCodeSegs).dataMem a)))))))) = _
    simp [hcd a, Iris.Option.op_none_left_id, Iris.Option.op_none_right_id, fragCpuProfile, fragCpuBitsCore, fragRegs, fragRegsCore, fragTpidr, fragSigAltStack, fragSigMask, fragStdout, fragStderr, fragFsEntries]
  · change (fragCpuProfile _).codeMem a • ((fragRegs _).codeMem a • ((fragTpidr _ _).codeMem a • ((fragSigAltStack _).codeMem a • ((fragSigMask _).codeMem a • ((fragStdout _).codeMem a • ((fragStderr _).codeMem a • ((fragFsEntries _ _).codeMem a • ((fragPtsTo _ _ _).codeMem a • (arcCodeSegsFrag arcCodeSegs).codeMem a)))))))) = _
    simp [Iris.Option.op_none_left_id, fragCpuProfile, fragCpuBitsCore, fragRegs, fragRegsCore, fragTpidr, fragSigAltStack, fragSigMask, fragStdout, fragStderr, fragFsEntries, fragPtsTo]
  · simp [arcInitFrag, hco, fragCpuProfile, fragCpuBitsCore, fragRegs, fragRegsCore, fragTpidr, fragPtsTo, fragSigAltStack, fragSigMask, fragStdout, fragStderr, fragFsEntries]; rfl

private theorem arcInitFrag_rel : MachineRelProp arcInitState arcInitFrag := by
  have ⟨hreg, htp, _, hdata, hcode, hos⟩ := arcInitFrag_fields
  have hrx_segs : ∀ segs a, (arcCodeSegsFrag segs).rxStage a = none := by
    intro segs
    induction segs with
    | nil => intro _; rfl
    | cons _ _ ih => intro a; change none • (arcCodeSegsFrag _).rxStage a = none; rw [ih a]; rfl
  have hrx : ∀ a, arcInitFrag.rxStage a = none := fun a => by
    change none • (none • (none • (none • (none • (none • (none • (none • (none • (arcCodeSegsFrag arcCodeSegs).rxStage a)))))))) = none
    rw [hrx_segs]; rfl
  dsimp only [MachineRelProp]; rw [machineRelPropCore_iff_cpu_linux]
  refine ⟨⟨?_, ?_, ?_, ?_, fun k _ => Nat.zero_le k, fun _ _ _ => Nat.le_refl 5,
    fun a _ hr => by change arcInitFrag.rxStage a = some _ at hr; rw [hrx a] at hr; cases hr⟩, ?_⟩
  · change ExclOptRel _ arcInitFrag.regs; rw [hreg]; rfl
  · change DfracAgreeOptRel _ arcInitFrag.tpidr; rw [htp]; exact ⟨Iris.DFrac.valid_discard, rfl⟩
  · intro a cell hcell
    change arcInitFrag.dataMem a = some cell at hcell; rw [hdata a] at hcell
    simp only [fragPtsTo, (by decide : (leBytes32 0#32 ++ leBytes32 0#32).length ≤ 2 ^ 64), ite_true] at hcell
    split at hcell
    · rename_i hi; injection hcell with hc; rw [← hc, cpuDataCellRel_linux_iff]
      have hlt : arcCntAddr.toNat ≤ a.toNat ∧ a.toNat < arcCntAddr.toNat + 8 := by simp [leBytes32, arcCntAddr] at hi ⊢; bv_omega
      have hno_code : arcLookupCodeSeg arcCodeSegs a = none := by
        cases hopt : arcLookupCodeSeg arcCodeSegs a with
        | none => rfl
        | some _ => have := arcLookupCodeSeg_some_bound hopt; have : arcCntAddr.toNat = 0x20000 := by decide
                    omega
      have hzero : (leBytes32 0#32 ++ leBytes32 0#32)[(a - arcCntAddr).toNat]'hi = 0#8 := by
        have hall : ∀ (i : Nat) (h : i < (leBytes32 0#32 ++ leBytes32 0#32).length), (leBytes32 0#32 ++ leBytes32 0#32)[i]'h = 0#8 := by
          intro i h; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => simp [leBytes32] at h; omega
        exact hall _ hi
      exact ⟨Iris.DFrac.valid_own_one, 0#8, by rw [hzero],
        by simp [arm64LinuxCpuView, arcInitState, Mem.isLazyFree, Mem.ofFn, arcInitPerm, hno_code, hlt, VmMeta.defaultMeta],
        by simp [arm64LinuxCpuView, arcInitState, Mem.read8, Mem.ofFn, arcInitBytes, hno_code],
        by simp [arm64LinuxCpuView, arcInitState, Mem.perm, Mem.ofFn, arcInitPerm, hno_code, hlt]⟩
    · cases hcell
  · intro a ag hag
    change arcInitFrag.codeMem a = some ag at hag; rw [hcode a] at hag
    exact (arcCodeSegsFrag_codeMem_rel arcCodeSegs (fun _ h => h) (by decide : (arcCodeSegs.map Prod.fst).Nodup) a).1 ag hag
  · rw [hos]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, vaSlotsRelCore_unit _ _, ?_, ?_, ?_, ?_, ?_, (fun _ => trivial)⟩
    all_goals simp [arm64LinuxCpuView, arcInitState, ExclOptRel, DfracAgreePredOptRel, StdoutViewRel, StderrViewRel, FsViewRel, Iris.DFrac.valid_own_one]
    · exact ⟨fun _ => fsOfdInv_initFsState {}, fun _ _ h => by cases h⟩
    · exact ⟨rfl, ⟨stdioOutFd, rfl, rfl, rfl⟩, rfl⟩
    · exact ⟨rfl, ⟨stdioOutFd, rfl, rfl, rfl⟩, rfl⟩
    · exact ⟨_, rfl, rfl, rfl, rfl⟩

private theorem arcInitFrag_hwMon_eq :
    arcInitFrag.hwMon =
      { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none,
        cpuBits := some (Iris.toAgree ⟨cpuProfileToBits arcInitState.cpu⟩) } := by
  have hch : ∀ segs, (arcCodeSegsFrag segs).hwMon = {} := by
    intro segs; induction segs with
    | nil => rfl
    | cons hd rest ih => simp [arcCodeSegsFrag, fragCodeAt, ih]; rfl
  simp [arcInitFrag, hch, fragCpuProfile, fragCpuBitsCore, fragRegs, fragRegsCore, fragTpidr,
    fragSigAltStack, fragSigMask, fragStdout, fragStderr, fragFsEntries, fragPtsTo]; rfl

private theorem arcInitFrag_mtRel : MtMachineRelProp (GhostMtState.ofSingle arcInitState) (atTid mainTid arcInitFrag) := by
  rw [mtMachineRelProp_ofSingle_iff]
  refine ⟨arcInitFrag_rel, by rw [arcInitFrag_fields.2.2.1]; trivial, ?_⟩
  rw [arcInitFrag_hwMon_eq]; exact ⟨trivial, trivial, trivial, Iris.Agree.toAgree_valid⟩
private theorem arcInitFrag_tpidrDiscard : MtTpidrDiscardOnly (atTid mainTid arcInitFrag) := by
  simp [mtTpidrDiscardOnly_atTid_iff, TpidrDiscardOnly, arcInitFrag_fields.2.1]
private theorem arcInitFrag_ditRel : MtDitRel (GhostMtState.ofSingle arcInitState) (atTid mainTid arcInitFrag) :=
  mtDitRel_atTid (GhostMtState.ofSingle arcInitState) mainTid arcInitFrag
private theorem arcInitFrag_exclMonUnknown : MtExclMonUnknownOnly (atTid mainTid arcInitFrag) := by
  simp [mtExclMonUnknownOnly_atTid_iff, ExclMonUnknownOnly, arcInitFrag_fields.2.2.1]
private theorem arcInitFrag_hwMonRel :
    MtHwMonRel .conc (GhostMtState.ofSingle arcInitState) (atTid mainTid arcInitFrag) := by
  have hhw0 := arcInitFrag_hwMon_eq
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [mtExclMonAddrUnknownOnly_atTid_iff, hhw0]; trivial
  · intro t _ _; dsimp only [atTid, toThreadCpu]; split <;> trivial
  · intro t; dsimp only [atTid, toThreadCpu]; split <;> trivial
  · intro t ⟨_, hc⟩; dsimp only [atTid, toThreadCpu] at hc; split at hc <;> cases hc
  · intro ag hag; simp [atTid, hhw0] at hag
  · intro ag hag; simp [atTid, hhw0] at hag
  · intro ag hag; simp only [atTid, hhw0, Option.some.injEq] at hag; exact hag.symm

private theorem arcInitFrag_unpack {Extra : Nat → Iris.GFunctor} :
    iprop(ownMtFrag (Extra := Extra) (atTid mainTid arcInitFrag) ∗ erasedTrace) ⊢
      iprop(mtCpuLse ∗ arcEnv ∗ regsOwnAt mainTid (MachineRegs.ofState arcInitState) ∗ arcCloneRes ∗
        arcExitRes arcInitState.os.fs.entries ∗ ptsTo32 arcCntAddr (.own 1) 0#32 ∗ ptsTo32 arcDataAddr (.own 1) 0#32) := by
  have hpts_split : fragPtsTo arcCntAddr (.own 1) (leBytes32 0#32 ++ leBytes32 0#32) =
      fragPtsTo arcCntAddr (.own 1) (leBytes32 0#32) • fragPtsTo arcDataAddr (.own 1) (leBytes32 0#32) := by
    simpa [leBytes32_length, arcCntAddr, arcDataAddr] using
      (fragPtsTo_append (addr := arcCntAddr) (dq := .own 1) (bs1 := leBytes32 0#32) (bs2 := leBytes32 0#32) (by decide))
  have h1 : ownMtFrag (Extra := Extra) (atTid mainTid arcInitFrag) ⊢
      iprop(mtCpuLse ∗ regsOwnAt mainTid (MachineRegs.ofState arcInitState) ∗ tpidrOwnAt mainTid .discard 0#64 ∗
        ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗ ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗
        ownMtFrag (atTid mainTid (fragStdout [])) ∗ ownMtFrag (atTid mainTid (fragStderr [])) ∗
        ownMtFrag (atTid mainTid (fragFsEntries (.own 1) arcInitState.os.fs.entries)) ∗
        (ptsTo32 arcCntAddr (.own 1) 0#32 ∗ ptsTo32 arcDataAddr (.own 1) 0#32) ∗
        codeWords arcMainAddr arcMainWords ∗ codeWords arcWorkerAddr arcWorkerWords ∗
        codeWords arcFailAddr arcFailWords ∗ codeWords arcNewAddr arcNewWords ∗
        codeWords arcCloneAddr arcCloneWords ∗ codeWords arcDropAddr arcDropWords) := by
    unfold arcInitFrag arcCodeSegs
    have hnil : ∀ f : MachineFrag, Iris.Op.op f {} = f := fun _ => Iris.ORA.unit_right_id_L
    rw [hpts_split]; simp only [arcCodeSegsFrag, hnil, atTid_op, ownMtFrag_op, ← mtCpuProfileOwn_eq, ← regsOwnAt_eq, ← tpidrOwnAt_eq, ← ptsTo32_eq]
    refine sep_mono (mtCpuLse_of_profile (Extra := Extra) (c := arcInitState.cpu) rfl) ?_
    refine monoR (monoR (monoR (monoR (monoR (monoR (monoR (monoR ?_)))))))
    exact sep_mono (codeWords_of_frag arcMainAddr arcMainWords (by decide))
      (sep_mono (codeWords_of_frag arcWorkerAddr arcWorkerWords (by decide))
        (sep_mono (codeWords_of_frag arcFailAddr arcFailWords (by decide))
          (sep_mono (codeWords_of_frag arcNewAddr arcNewWords (by decide))
            (sep_mono (codeWords_of_frag arcCloneAddr arcCloneWords (by decide))
              (codeWords_of_frag arcDropAddr arcDropWords (by decide))))))
  exact (monoL h1).trans (entails_ac (by unfold arcEnv arcCloneRes arcExitRes; ac_rfl))

private theorem arc_init_wp (Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop)
    (hpost_multi : ∀ ms' tr', ms'.shared.fs.entries = arcInitState.os.fs.entries →
      Φ_exit ms' (.exited { exitCode := 42#64, stdout := [], stderr := [], fs := ms'.shared.fs }) tr')
    (hpost_single : ∀ ms' tr', ms'.shared.fs.entries = arcInitState.os.fs.entries →
      Φ_exit ms' (.exited { exitCode := 11#64, stdout := [], stderr := [], fs := ms'.shared.fs }) tr') :
    iprop(singleThread (Extra := ArcExampleExtra) (.own 1) ∗ ownMtFrag (atTid mainTid arcInitFrag) ∗
      erasedTrace ∗ exclMonAt mainTid none) ⊢
      |={⊤}=> wpGen Program.pureMem Φ_exit mainTid ⊤ arcInitState.pc := by
  rw [wpGen_eq]
  exact (((entails_ac (by ac_rfl)).trans (monoL (Q := iprop(singleThread (Extra := ArcExampleExtra) (.own 1) ∗
    exclMonAt mainTid none)) arcInitFrag_unpack)).trans ((entails_ac (by ac_rfl)).trans
    (arc_main_wp (Φ_exit := Φ_exit) hpost_multi hpost_single))).trans Iris.fupd_intro

/-! ### 7. Closed End-to-End Multi-Threaded Adequacy Theorems -/

public section

/-- Closed multi-threaded adequacy for the 2-thread `Arc` example under `Program.pureMem`:
every reachable state either has a valid `MtStepU` step or cleanly terminates (`signal = none`,
empty `stdout`/`stderr`) with exit code `42` (worker spawned) or `11` (`SYS_clone` failed). -/
theorem arc_example_adequacy :
    ∀ ms' tr, MtStepsTrace Program.pureMem (MtState.ofSingle arcInitState) ms' tr →
      (∃ o, ProcessTerminated ms' o ∧ arcExitSpec ms' o tr) ∨
      (ms'.procStatus = .Running ∧ ∃ ms'', MtStepU Program.pureMem ms' ms'') :=
  mt_wpGen_adequacy_outcome_erased_excl (Extra := ArcExampleExtra) (prog := Program.pureMem)
    (Φ_exit := arcExitSpec) (s0 := arcInitState) (f0 := atTid mainTid arcInitFrag)
    rfl arcInitState_userVaMapped arcInitState_sigInv arcInitFrag_mtRel arcInitFrag_tpidrDiscard arcInitFrag_ditRel
    (arc_init_wp arcExitSpec
      (fun _ _ _ => ⟨rfl, rfl, rfl, Or.inl rfl⟩)
      (fun _ _ _ => ⟨rfl, rfl, rfl, Or.inr rfl⟩))
    arcInitFrag_exclMonUnknown (hhw := arcInitFrag_hwMonRel)

/-- Closed `ProcessPartialRunsTo` theorem for the 2-thread `Arc` example under `Program.pureMem`. -/
theorem arc_example_partialRunsTo :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle arcInitState) arcOutcomePost (fun _ => False) (fun _ _ => True) := by
  refine mt_wp_adequacy_processPartialRunsTo_erased_excl (Extra := ArcExampleExtra) (prog := Program.pureMem)
    (post := arcOutcomePost) (oom := fun _ => False) (tracePost := fun _ _ => True)
    (s0 := arcInitState) (f0 := atTid mainTid arcInitFrag) rfl arcInitState_userVaMapped arcInitState_sigInv
    arcInitFrag_mtRel arcInitFrag_tpidrDiscard arcInitFrag_ditRel ?_ arcInitFrag_exclMonUnknown
    (hhw := arcInitFrag_hwMonRel)
  exact arc_init_wp _ (fun _ _ _ => ⟨⟨rfl, rfl, rfl, Or.inl rfl⟩, trivial⟩)
    (fun _ _ _ => ⟨⟨rfl, rfl, rfl, Or.inr rfl⟩, trivial⟩)

end

end ProofLib.Arm64.Concurrent.Lib
