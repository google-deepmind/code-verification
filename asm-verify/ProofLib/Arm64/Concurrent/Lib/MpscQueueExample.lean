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
public import ProofLib.Arm64.Concurrent.Lib.MpscQueue
public import ProofLib.Arm64.Concurrent.Lib.Steps
import Iris.BI.DerivedLaws
import ProofLib.Arm64.Concurrent.Lib.Ghost
import ProofLib.Arm64.Concurrent.Lib.SyscallSteps
import ProofLib.Arm64.Core.Model
import ProofLib.Arm64.Core.MtAdequacyUnified

/-!
# End-to-End Multi-Threaded `MpscQueue` Verification Example

Closed 2-thread AArch64 machine-code program under `Program.pureMem` with real `SYS_clone`
multi-threading exercising `ProofLib.Arm64.Concurrent.Lib.MpscQueue` (`mpscQueue_alloc`,
`mpscQueue_push`, `mpscQueue_pop`, `mpscQueue_tryPop`):

- Shared intrusive Vyukov MPSC queue at `mpscQueueAddr` (`0x2000`, 16-byte `(head, tail)` header)
  with initial sentinel stub `mpscStubAddr` (`0x2010`) and two 8-byte-aligned producer nodes
  `mpscNodeAAddr` (`0x2020`) and `mpscNodeBAddr` (`0x2030`). Each node `n` stores its intrusive
  64-bit link word at `[n + 0]` and a 32-bit payload word at `[n + 8]`.
- Main (`tid = 1`) initializes `[qAddr + 0] := stub` and `[qAddr + 8] := stub`, allocates the
  queue invariant in ghost state, and spawns the worker (`tid = 2`) via `SYS_clone` (exiting `11`
  on `-EAGAIN`/`-ENOMEM`).
- Worker (`tid = 2`) writes `20` into `[nodeA + 8]`, concurrently pushes `nodeA` via wait-free
  `mpscPushWords`, and exits via `SYS_exit(0)`.
- Main (`tid = 1`) concurrently writes `22` into `[nodeB + 8]` and pushes `nodeB` via wait-free
  `mpscPushWords`, then calls spinning `mpscPopWords` twice. Exclusive ownership of `[n + 8]`
  proves the two popped nodes are `{nodeA, nodeB}` in either arrival order, so `[n1 + 8] + [n2 + 8]`
  equals `20 + 22 = 42`.
- Main then recycles the old sentinel stub returned in `x1` by the first pop (`mpscStubAddr`),
  stores `42` into `[stub + 8]`, re-pushes `stub` via `mpscPushWords`, exercises non-blocking
  `mpscTryPopWords` (reloading `42` from `[x0 + 8]` on hit), and terminates via
  `SYS_exit_group(42)`.
- Exported theorems: `mpscQueue_example_adequacy` and `mpscQueue_example_partialRunsTo`.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Concurrent.Lib

open _root_.Arm64 _root_.Arm64.Process AsmCore AsmCore.Process
open AtomSep AtomSep.MtIris Iris Iris.BI Iris.ORA

/-! ## 1. Address Layout, Machine Code, Initial State, and Exit Specification -/

public section

@[expose] def mpscMainAddr   : BitVec 64 := 0x1000#64
@[expose] def mpscWorkerAddr : BitVec 64 := 0x1100#64
@[expose] def mpscFailAddr   : BitVec 64 := 0x1200#64
@[expose] def mpscPushAddr   : BitVec 64 := 0x1300#64
@[expose] def mpscTryPopAddr : BitVec 64 := 0x1400#64
@[expose] def mpscPopAddr    : BitVec 64 := 0x1500#64
@[expose] def mpscQueueAddr  : BitVec 64 := 0x2000#64
@[expose] def mpscStubAddr   : BitVec 64 := 0x2010#64
@[expose] def mpscNodeAAddr  : BitVec 64 := 0x2020#64
@[expose] def mpscNodeBAddr  : BitVec 64 := 0x2030#64

/-- Main thread (`0x1000`): initialize `q.head := q.tail := stub`, `SYS_clone` worker
(`cbz -> mpscWorkerAddr`, error `tbnz #63 -> mpscFailAddr`), store `22` to `[nodeB + 8]` and push
`nodeB` via `mpscPushAddr`, call `mpscPopAddr` twice (saving recycled stub `x20 := x1` and summing
`w21 := [n1 + 8] + [n2 + 8] = 42`), store `w21` into `[x20 + 8]`, re-push recycled `x20` via
`mpscPushAddr`, call `mpscTryPopAddr` (reloading `w21` if non-null), and `SYS_exit_group(x21)`. -/
@[expose] def mpscMainWords : List (BitVec 32) :=
  [ 0xd2840000#32, 0xd2840201#32, 0xf9000001#32, 0xf9000401#32  -- +0x00..0x0c: init head/tail := stub
  , 0xd281e000#32, 0xf2a00020#32, 0xd2800001#32, 0xd2801b88#32  -- +0x10..0x1c: SYS_clone args
  , 0xd4000001#32, 0xb40006e0#32, 0xb7f80ec0#32, 0xd2840000#32  -- +0x20..0x2c: svc; cbz; tbnz; qAddr
  , 0xd2840601#32, 0xd28002c2#32, 0xb9000822#32, 0x940000b1#32  -- +0x30..0x3c: [nodeB+8]:=22; bl push
  , 0x94000130#32, 0xaa0103f4#32, 0xb9400815#32, 0xd2840000#32  -- +0x40..0x4c: bl pop; x20:=x1; w21:=[n1+8]
  , 0x9400012c#32, 0xb9400816#32, 0x0b1602b5#32, 0xb9000a95#32  -- +0x50..0x5c: bl pop; w22:=[n2+8]; add; str [stub+8]
  , 0xd2840000#32, 0xaa1403e1#32, 0x940000a6#32, 0x940000e5#32  -- +0x60..0x6c: bl push(stub); bl tryPop
  , 0xb4000040#32, 0xb9400815#32, 0xaa1503e0#32, 0xd2800bc8#32  -- +0x70..0x7c: cbz; ldr w21; mov x0,x21; x8:=94
  , 0xd4000001#32                                                -- +0x80: svc #0 (SYS_exit_group)
  ]

/-- Worker thread (`0x1100`): store `20` into `[nodeA + 8]`, push `nodeA` via `mpscPushAddr`,
and exit via `SYS_exit(0)`. -/
@[expose] def mpscWorkerWords : List (BitVec 32) :=
  [ 0xd2840000#32, 0xd2840401#32, 0xd2800282#32, 0xb9000822#32
  , 0x9400007c#32, 0xd2800000#32, 0xd2800ba8#32, 0xd4000001#32
  ]

/-- Clone-failure exit stub at `mpscFailAddr` (`0x1200`): `SYS_exit_group(11)`. -/
@[expose] def mpscFailWords : List (BitVec 32) :=
  [ 0xd2800160#32, 0xd2800bc8#32, 0xd4000001#32 ]

@[expose] def mpscCodeSegs : List (BitVec 64 × List (BitVec 8)) :=
  [ (mpscMainAddr, wordsToBytes mpscMainWords), (mpscWorkerAddr, wordsToBytes mpscWorkerWords)
  , (mpscFailAddr, wordsToBytes mpscFailWords), (mpscPushAddr, wordsToBytes mpscPushWords)
  , (mpscTryPopAddr, wordsToBytes mpscTryPopWords), (mpscPopAddr, wordsToBytes mpscPopWords)
  ]

@[expose] def mpscLookupCodeSeg :
    List (BitVec 64 × List (BitVec 8)) → BitVec 64 → Option (BitVec 8)
  | [], _ => none
  | (base, bs) :: rest, a =>
      if h : (a - base).toNat < bs.length then some (bs[(a - base).toNat]'h)
      else mpscLookupCodeSeg rest a

@[expose] def mpscInitPerm (a : BitVec 64) : Option Perm :=
  if 0x1000 ≤ a.toNat ∧ a.toNat < 0x1800 then some Perm.rx
  else if 0x2000 ≤ a.toNat ∧ a.toNat < 0x2040 then some Perm.rw
  else none

@[expose] def mpscInitBytes (a : BitVec 64) : BitVec 8 :=
  (mpscLookupCodeSeg mpscCodeSegs a).getD 0#8

@[expose] def mpscInitFds (fd : BitVec 64) : Option FdEntry :=
  if fd == 0#64 then some { accMode := .rdonly, kind := .stdio }
  else if fd == 1#64 || fd == 2#64 then some { accMode := .wronly, kind := .stdio }
  else none

@[expose] def mpscInitState : Arm64.State :=
  { sp := 0x4000#64, pc := mpscMainAddr, mem := Mem.ofFn mpscInitBytes mpscInitPerm
  , os := { fs := initFsState {} }
  , cpu := CpuProfile.armv8_1 }

/-- Process exit postcondition for the MpscQueue example:
clean exit (`signal = none`, empty `stdout`/`stderr`), exit code `42` when `SYS_clone` spawned the
worker or `11` (`EAGAIN`) when `SYS_clone` failed. -/
@[expose] def mpscExitSpec (_ms' : MtState) (term : TermOutcome) (_tr : List Arm64.Effect) : Prop :=
  ∃ out, term = .exited out ∧ out.signal = none ∧ out.stdout = [] ∧ out.stderr = [] ∧
    (out.exitCode = 42#64 ∨ out.exitCode = 11#64)

@[expose] def mpscOutcomePost (out : ProcessOutcome) : Prop :=
  out.signal = none ∧ out.stdout = [] ∧ out.stderr = [] ∧
  (out.exitCode = 42#64 ∨ out.exitCode = 11#64)

end

/-! ## 2. Ghost Camera, BI Helpers, Persistent Context, and Stepping Combinators -/

private abbrev MpscExExtra : Nat → Iris.GFunctor :=
  consExtra (GhostVarUR (BitVec 64)) (consExtra (AuthSetUR (BitVec 64 × BitVec 64)) emptyExtra)
private abbrev MpscProp := MtIPropFor MpscExExtra
private abbrev wpM (tid : Tid) (pc : BitVec 64) : MpscProp :=
  wpStop Program.pureMem (termStop mpscExitSpec) tid ⊤ pc

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Associative (BIBase.sep (PROP := MtIPropFor Extra)) := ⟨fun _ _ _ => Iris.BI.sep_assoc.to_eq⟩
local instance {Extra : Nat → Iris.GFunctor} :
    Std.Commutative (BIBase.sep (PROP := MtIPropFor Extra)) := ⟨fun _ _ => Iris.BI.sep_comm.to_eq⟩

private theorem ent_ac {P Q : MpscProp} (h : P = Q) : P ⊢ Q := h ▸ .rfl
private theorem ent_drop {P Q : MpscProp} (D : MpscProp) (h : P = iprop(Q ∗ D)) : P ⊢ Q :=
  h ▸ Iris.BI.sep_elim_left
private theorem drop_into {P Q R : MpscProp} (D : MpscProp) (h2 : Q ⊢ R)
    (h : P = iprop(Q ∗ D)) : P ⊢ R := (h ▸ Iris.BI.sep_elim_left).trans h2
private theorem dup_pers (P : MpscProp) [Persistent P] : P ⊢ iprop(P ∗ P) :=
  Iris.BI.persistent_sep_dup.mp
private theorem pers_sub {P A D : MpscProp} [Persistent P] (h : P = iprop(A ∗ D)) :
    P ⊢ iprop(A ∗ P) := (dup_pers P).trans (Iris.BI.sep_mono_left (ent_drop D h))
private theorem pure_sep_self {φ : Prop} (h : φ) (P : MpscProp) : P ⊢ iprop(⌜φ⌝ ∗ P) :=
  (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono_right (Iris.BI.pure_intro h))).trans (ent_ac (by ac_rfl))
private theorem pure_elim_sep_l {φ : Prop} {P Q : MpscProp} (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  (Iris.BI.and_intro Iris.BI.sep_elim_left Iris.BI.sep_elim_right).trans (Iris.BI.pure_elim_left h)
private theorem pure_elim_sep_r {φ : Prop} {P Q : MpscProp} (h : φ → P ⊢ Q) : iprop(P ∗ ⌜φ⌝) ⊢ Q :=
  Iris.BI.sep_comm.mp.trans (pure_elim_sep_l h)
private theorem sep_or_elim_l {A B R Q : MpscProp} (h1 : iprop(A ∗ R) ⊢ Q) (h2 : iprop(B ∗ R) ⊢ Q) :
    iprop((A ∨ B) ∗ R) ⊢ Q :=
  (Iris.BI.sep_mono_left (Iris.BI.or_elim (Iris.BI.wand_intro h1) (Iris.BI.wand_intro h2))).trans
    Iris.BI.wand_elim_left
private theorem sep_or_elim_r {A B R Q : MpscProp} (h1 : iprop(R ∗ A) ⊢ Q) (h2 : iprop(R ∗ B) ⊢ Q) :
    iprop(R ∗ (A ∨ B)) ⊢ Q :=
  Iris.BI.sep_comm.mp.trans (sep_or_elim_l (Iris.BI.sep_comm.mp.trans h1) (Iris.BI.sep_comm.mp.trans h2))
private theorem ptsTo32_excl_rest {Rest Q : MpscProp} (addr : BitVec 64) (v1 v2 : BitVec 32)
    (h : Rest ⊢ ptsTo32 addr (.own 1) v2 := by
      try simp only [Std.Associative.assoc]
      repeat' (first | exact .rfl | exact Iris.BI.sep_elim_left | refine Iris.BI.sep_elim_right.trans ?_)) :
    iprop(ptsTo32 addr (.own 1) v1 ∗ Rest) ⊢ Q :=
  (Iris.BI.sep_mono_right h).trans
    ((ptsTo32_exclusive addr (.own 1) v1 v2).trans (Iris.BI.sep_emp.mpr.trans (pure_elim_sep_l False.elim)))

private def mpscNs : AtomSep.MtIris.Namespace := nsRoot

/-- Payload ownership predicate for queued nodes:
- `mpscNodeAAddr` carries exclusive `[nodeA + 8] = 20#32` (produced by Worker),
- `mpscNodeBAddr` carries exclusive `[nodeB + 8] = 22#32` (produced by Main),
- `mpscStubAddr` carries exclusive `[stub + 8] = 42#32` (recycled sentinel stub). -/
private def mpscPayload (n : BitVec 64) : MpscProp :=
  iprop((⌜n = mpscNodeAAddr⌝ ∗ ptsTo32 (mpscNodeAAddr + 8#64) (.own 1) 20#32) ∨
        (⌜n = mpscNodeBAddr⌝ ∗ ptsTo32 (mpscNodeBAddr + 8#64) (.own 1) 22#32) ∨
        (⌜n = mpscStubAddr⌝  ∗ ptsTo32 (mpscStubAddr  + 8#64) (.own 1) 42#32))

private theorem mpscPayload_nodeA : ptsTo32 (mpscNodeAAddr + 8#64) (.own 1) 20#32 ⊢ mpscPayload mpscNodeAAddr :=
  (pure_sep_self rfl _).trans Iris.BI.or_intro_l
private theorem mpscPayload_nodeB : ptsTo32 (mpscNodeBAddr + 8#64) (.own 1) 22#32 ⊢ mpscPayload mpscNodeBAddr :=
  (pure_sep_self rfl _).trans (Iris.BI.or_intro_l.trans Iris.BI.or_intro_r)
private theorem mpscPayload_stub : ptsTo32 (mpscStubAddr + 8#64) (.own 1) 42#32 ⊢ mpscPayload mpscStubAddr :=
  (pure_sep_self rfl _).trans (Iris.BI.or_intro_r.trans Iris.BI.or_intro_r)

private theorem mpscPayload_elim {n : BitVec 64} {Rest Q : MpscProp}
    (hA : n = mpscNodeAAddr → iprop(ptsTo32 (mpscNodeAAddr + 8#64) (.own 1) 20#32 ∗ Rest) ⊢ Q)
    (hB : n = mpscNodeBAddr → iprop(ptsTo32 (mpscNodeBAddr + 8#64) (.own 1) 22#32 ∗ Rest) ⊢ Q)
    (hS : n = mpscStubAddr  → iprop(ptsTo32 (mpscStubAddr  + 8#64) (.own 1) 42#32 ∗ Rest) ⊢ Q) :
    iprop(mpscPayload n ∗ Rest) ⊢ Q :=
  sep_or_elim_l (Iris.BI.sep_assoc.mp.trans (pure_elim_sep_l hA))
    (sep_or_elim_l (Iris.BI.sep_assoc.mp.trans (pure_elim_sep_l hB))
      (Iris.BI.sep_assoc.mp.trans (pure_elim_sep_l hS)))

private def mpscCodeBundle : MpscProp :=
  iprop(codeWords mpscMainAddr mpscMainWords ∗ codeWords mpscWorkerAddr mpscWorkerWords ∗
        codeWords mpscFailAddr mpscFailWords ∗ codeWords mpscPushAddr mpscPushWords ∗
        codeWords mpscTryPopAddr mpscTryPopWords ∗ codeWords mpscPopAddr mpscPopWords)
private instance : Persistent mpscCodeBundle := by unfold mpscCodeBundle; infer_instance
private def mpscPreCtx : MpscProp := iprop(mpscCodeBundle ∗ erasedTrace)
private instance : Persistent mpscPreCtx := by unfold mpscPreCtx; infer_instance
private def mpscPersCtx (γ : MpscHandle) : MpscProp :=
  iprop(mpscPreCtx ∗ isMpscQueue mpscNs γ mpscQueueAddr mpscPayload)
private instance (γ : MpscHandle) : Persistent (mpscPersCtx γ) := by unfold mpscPersCtx; infer_instance

private def mpscInitNodeMem : MpscProp :=
  iprop(ptsTo32 (mpscStubAddr + 8#64) (.own 1) 0#32 ∗
        ptsTo64 mpscNodeAAddr (.own 1) 0#64 ∗ ptsTo32 (mpscNodeAAddr + 8#64) (.own 1) 0#32 ∗
        ptsTo64 mpscNodeBAddr (.own 1) 0#64 ∗ ptsTo32 (mpscNodeBAddr + 8#64) (.own 1) 0#32)
private def mainThreadMeta : MpscProp :=
  iprop(tpidrOwnAt mainTid .discard mpscInitState.tpidrEl0 ∗
        ownMtFrag (atTid mainTid (fragSigAltStack mpscInitState.sigAltStack)) ∗
        ownMtFrag (atTid mainTid (fragSigMask mpscInitState.sigMask)))
private def mainIoBundle : MpscProp :=
  iprop(ownMtFrag (atTid mainTid (fragStdout [])) ∗ ownMtFrag (atTid mainTid (fragStderr [])) ∗
        ownMtFrag (atTid mainTid (fragFsEntries (.own 1) mpscInitState.fs.entries)))
private def mainLive : MpscProp := iprop(multiThreaded ∗ mainIoBundle)
private def nodePayloads : MpscProp :=
  iprop(ptsTo32 (mpscNodeAAddr + 8#64) (.own 1) 20#32 ∗ ptsTo32 (mpscNodeBAddr + 8#64) (.own 1) 22#32)

private theorem pre_code_main {pc : BitVec 64} {w : BitVec 32} (i : Nat)
    (hget : mpscMainWords[i]? = some w) (haddr : pc = mpscMainAddr + BitVec.ofNat 64 (4 * i)) :
    mpscPreCtx ⊢ iprop((codeWord pc w ∗ erasedTrace) ∗ mpscPreCtx) :=
  (pers_sub (A := iprop(codeWords mpscMainAddr mpscMainWords ∗ erasedTrace))
    (D := iprop(codeWords mpscWorkerAddr mpscWorkerWords ∗ codeWords mpscFailAddr mpscFailWords ∗
      codeWords mpscPushAddr mpscPushWords ∗ codeWords mpscTryPopAddr mpscTryPopWords ∗
      codeWords mpscPopAddr mpscPopWords)) (by unfold mpscPreCtx mpscCodeBundle; ac_rfl)).trans
    (Iris.BI.sep_mono_left (Iris.BI.sep_mono_left (codeWords_lookup i hget haddr)))

private theorem ctx_code_lib (γ : MpscHandle) {addr : BitVec 64} {ws : List (BitVec 32)}
    (D : MpscProp) (h : mpscCodeBundle = iprop(codeWords addr ws ∗ D)) :
    mpscPersCtx γ ⊢ iprop((codeWords addr ws ∗
      isMpscQueue mpscNs γ mpscQueueAddr mpscPayload ∗ erasedTrace) ∗ mpscPersCtx γ) :=
  pers_sub (D := D) (by unfold mpscPersCtx mpscPreCtx; rw [h]; ac_rfl)

private theorem ctx_code_main (γ : MpscHandle) {pc : BitVec 64} {w : BitVec 32} (i : Nat)
    (hget : mpscMainWords[i]? = some w) (haddr : pc = mpscMainAddr + BitVec.ofNat 64 (4 * i)) :
    mpscPersCtx γ ⊢ iprop((codeWord pc w ∗ erasedTrace) ∗ mpscPersCtx γ) := by
  refine (Iris.BI.sep_mono_left (pre_code_main i hget haddr)).trans (ent_ac (by unfold mpscPersCtx; ac_rfl))

private theorem ctx_code_worker (γ : MpscHandle) {pc : BitVec 64} {w : BitVec 32} (i : Nat)
    (hget : mpscWorkerWords[i]? = some w) (haddr : pc = mpscWorkerAddr + BitVec.ofNat 64 (4 * i)) :
    mpscPersCtx γ ⊢ iprop((codeWord pc w ∗ erasedTrace) ∗ mpscPersCtx γ) :=
  (pers_sub (A := iprop(codeWords mpscWorkerAddr mpscWorkerWords ∗ erasedTrace))
    (D := iprop(codeWords mpscMainAddr mpscMainWords ∗ codeWords mpscFailAddr mpscFailWords ∗
      codeWords mpscPushAddr mpscPushWords ∗ codeWords mpscTryPopAddr mpscTryPopWords ∗
      codeWords mpscPopAddr mpscPopWords ∗ isMpscQueue mpscNs γ mpscQueueAddr mpscPayload))
    (by unfold mpscPersCtx mpscPreCtx mpscCodeBundle; ac_rfl)).trans
    (Iris.BI.sep_mono_left (Iris.BI.sep_mono_left (codeWords_lookup i hget haddr)))

private theorem ctx_code_fail (γ : MpscHandle) :
    mpscPersCtx γ ⊢ iprop(codeWords mpscFailAddr mpscFailWords ∗ erasedTrace) :=
  ent_drop iprop(codeWords mpscMainAddr mpscMainWords ∗ codeWords mpscWorkerAddr mpscWorkerWords ∗
    codeWords mpscPushAddr mpscPushWords ∗ codeWords mpscTryPopAddr mpscTryPopWords ∗
    codeWords mpscPopAddr mpscPopWords ∗ isMpscQueue mpscNs γ mpscQueueAddr mpscPayload)
    (by unfold mpscPersCtx mpscPreCtx mpscCodeBundle; ac_rfl)

private theorem writeReg32_zeroExtend (rb : MachineRegs) (rt : Reg) (v : BitVec 32) :
    rb.writeReg .W32 rt (v.zeroExtend 64) = rb.writeReg64 rt (v.zeroExtend 64) := by
  have h : (v.zeroExtend 64 |>.truncate 32).zeroExtend 64 = v.zeroExtend 64 := by congr 1; bv_omega
  simp only [MachineRegs.writeReg, MachineRegs.writeReg64, h]

private theorem evalPureWord?_mov {pc : BitVec 64} {w : BitVec 32} {rd rm : Reg} {rb : MachineRegs}
    {v : BitVec 64} (hdec : Arm64.decode w = some (.logicalShift .W64 .ORR rd .xzr rm .LSL 0))
    (hrm : rb.readReg64 rm = v) : evalPureWord? pc w rb = some (pc + 4#64, rb.writeReg64 rd v) := by
  simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, evalPureInstr?, evalLogicalShiftPure,
    evalLogicalPure, Arm64.shiftVal, Arm64.shift64, applyOptPState, MachineRegs.readReg,
    MachineRegs.readReg64, MachineRegs.readGpr, Nat.zero_mod, BitVec.shiftLeft_zero] at hrm ⊢
  rw [hrm, BitVec.zero_or]; rfl

private theorem evalPureWord?_movk16 {pc : BitVec 64} {w : BitVec 32} {rd : Reg} {imm16 : BitVec 16}
    {rb : MachineRegs} (old : BitVec 64) {newVal : BitVec 64}
    (hdec : Arm64.decode w = some (.moveWide .W64 .MOVK rd imm16 16)) (hold : rb.readReg64 rd = old)
    (hnew : (old &&& ~~~(0xffff#64 <<< 16)) ||| (imm16.zeroExtend 64 <<< 16) = newVal) :
    evalPureWord? pc w rb = some (pc + 4#64, rb.writeReg64 rd newVal) := by
  simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, evalPureInstr?, evalMoveWidePure,
    MachineRegs.readReg, MachineRegs.readReg64] at hold ⊢
  rw [hold, hnew]; rfl

private theorem evalPureWord?_add32 {pc : BitVec 64} {w : BitVec 32} {rd rn rm : Reg}
    {rb : MachineRegs} (v1 v2 res : BitVec 32)
    (hdec : Arm64.decode w = some (.addSubShift .W32 .ADD rd rn rm .LSL 0))
    (hrn : rb.readReg64 rn = v1.zeroExtend 64) (hrm : rb.readReg64 rm = v2.zeroExtend 64)
    (hres : evalAddSubNoCarry .W32 .ADD (v1.zeroExtend 64)
      (Arm64.shiftVal .W32 (v2.zeroExtend 64) .LSL 0) = (res.zeroExtend 64, none)) :
    evalPureWord? pc w rb = some (pc + 4#64, rb.writeReg64 rd (res.zeroExtend 64)) := by
  have h1 : rb.readReg32 rn = v1 := by
    simp only [MachineRegs.readReg32, MachineRegs.readReg64] at hrn ⊢; rw [hrn]; bv_omega
  have h2 : rb.readReg32 rm = v2 := by
    simp only [MachineRegs.readReg32, MachineRegs.readReg64] at hrm ⊢; rw [hrm]; bv_omega
  simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, evalPureInstr?, evalAddSubShiftPure,
    applyOptPState, MachineRegs.readReg, h1, h2, hres, writeReg32_zeroExtend]

private theorem evalPureWord?_cbz {pc off pc' : BitVec 64} {w : BitVec 32} {rt : Reg}
    {rb : MachineRegs} (v : BitVec 64) (hdec : Arm64.decode w = some (.cbz .W64 false rt off))
    (hrt : rb.readReg64 rt = v) (hpc' : (if v == 0#64 then pc + off else pc + 4#64) = pc') :
    evalPureWord? pc w rb = some (pc', rb) := by
  simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, Bool.false_eq_true, evalPureInstr?,
    MachineRegs.readReg, MachineRegs.readReg64] at hrt ⊢
  rw [hrt, hpc']

private theorem evalPureWord?_tbnz {pc off pc' : BitVec 64} {w : BitVec 32} {rt : Reg}
    {bitPos : Nat} {rb : MachineRegs} (v : BitVec 64)
    (hdec : Arm64.decode w = some (.tbz .W64 true rt bitPos off)) (hrt : rb.readReg64 rt = v)
    (hpc' : (if v.getLsbD bitPos == true then pc + off else pc + 4#64) = pc') :
    evalPureWord? pc w rb = some (pc', rb) := by
  simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, evalPureInstr?]; rw [hrt, hpc']

private theorem step_pure_ctx {tid : Tid} {pc : BitVec 64} (pc' : BitVec 64)
    {w : BitVec 32} {rb : MachineRegs} (rb' : MachineRegs) {Ctx R : MpscProp}
    (hfetch : Ctx ⊢ iprop((codeWord pc w ∗ erasedTrace) ∗ Ctx))
    (halign : pc.toNat % 4 = 0) (heval : evalPureWord? pc w rb = some (pc', rb'))
    (hcont : iprop(Ctx ∗ regsOwnAt tid rb' ∗ R) ⊢ wpM tid pc') :
    iprop(Ctx ∗ regsOwnAt tid rb ∗ R) ⊢ wpM tid pc := by
  rw [wpM, ← wpModeStop_div]
  exact wpModeStop_step_run (m := .div) (R := iprop(Ctx ∗ R))
    (wpOneStep_evalPureWord (prog := Program.pureMem) (stop := termStop mpscExitSpec)
      (W := wpModeStop .div Program.pureMem (termStop mpscExitSpec)) halign heval)
    ((Iris.BI.sep_mono_left hfetch).trans (ent_ac (by ac_rfl)))
    (by rw [wpModeStop_div]; exact (ent_ac (by ac_rfl)).trans hcont)

private theorem step_main {γ : MpscHandle} {tid : Tid} {pc : BitVec 64} (i : Nat) (pc' : BitVec 64)
    {rb : MachineRegs} (rb' : MachineRegs) {R : MpscProp}
    (heval : evalPureWord? pc (mpscMainWords[i]?.getD 0#32) rb = some (pc', rb'))
    (hcont : iprop(mpscPersCtx γ ∗ regsOwnAt tid rb' ∗ R) ⊢ wpM tid pc')
    (hhi : i < mpscMainWords.length := by decide)
    (haddr : pc = mpscMainAddr + BitVec.ofNat 64 (4 * i) := by decide)
    (halign : pc.toNat % 4 = 0 := by decide) :
    iprop(mpscPersCtx γ ∗ regsOwnAt tid rb ∗ R) ⊢ wpM tid pc :=
  step_pure_ctx pc' rb' (ctx_code_main γ i (by simp [List.getElem?_eq_getElem hhi]) haddr) halign heval hcont

private theorem step_worker {γ : MpscHandle} {tid : Tid} {pc : BitVec 64} (i : Nat) (pc' : BitVec 64)
    {rb : MachineRegs} (rb' : MachineRegs) {R : MpscProp}
    (heval : evalPureWord? pc (mpscWorkerWords[i]?.getD 0#32) rb = some (pc', rb'))
    (hcont : iprop(mpscPersCtx γ ∗ regsOwnAt tid rb' ∗ R) ⊢ wpM tid pc')
    (hhi : i < mpscWorkerWords.length := by decide)
    (haddr : pc = mpscWorkerAddr + BitVec.ofNat 64 (4 * i) := by decide)
    (halign : pc.toNat % 4 = 0 := by decide) :
    iprop(mpscPersCtx γ ∗ regsOwnAt tid rb ∗ R) ⊢ wpM tid pc :=
  step_pure_ctx pc' rb' (ctx_code_worker γ i (by simp [List.getElem?_eq_getElem hhi]) haddr) halign heval hcont

private theorem step_str64_ctx {tid : Tid} {pc off : BitVec 64} (ea : BitVec 64)
    {w : BitVec 32} {old : BitVec 64} (val : BitVec 64) {rn rt : Reg}
    {rb : MachineRegs} {r : ExclRes} {Ctx Rest : MpscProp} (R : MpscProp)
    (hfetch : Ctx ⊢ iprop((codeWord pc w ∗ erasedTrace) ∗ Ctx))
    (hdec : Arm64.decode w = some (.str .W64 rt (.Offset rn off)))
    (hea : rb.readReg64 rn + off = ea) (hval : rb.readReg64 rt = val)
    (hrest : Rest = iprop(exclMonAt tid r ∗ ptsTo64 ea (.own 1) old ∗ R))
    (hcont : iprop(Ctx ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗ ptsTo64 ea (.own 1) val ∗ R) ⊢
      wpM tid (pc + 4#64)) (halign : pc.toNat % 4 = 0 := by decide) (hrn : rn ≠ .sp := by decide) :
    iprop(Ctx ∗ regsOwnAt tid rb ∗ Rest) ⊢ wpM tid pc := by
  rw [hrest, wpM, ← wpModeStop_div]
  exact wpModeStop_step_run (m := .div) (R := iprop(Ctx ∗ R))
    (wpOneStep_str64 (prog := Program.pureMem) (stop := termStop mpscExitSpec)
      (W := wpModeStop .div Program.pureMem (termStop mpscExitSpec)) halign hdec hrn hea)
    ((Iris.BI.sep_mono_left hfetch).trans (ent_ac (by ac_rfl)))
    (by rw [wpModeStop_div, hval]; exact (ent_ac (by ac_rfl)).trans hcont)

private theorem step_str32_ctx {tid : Tid} {pc off : BitVec 64} (ea : BitVec 64)
    {w : BitVec 32} {old : BitVec 32} (val : BitVec 32) {rn rt : Reg}
    {rb : MachineRegs} {r : ExclRes} {Ctx Rest : MpscProp} (R : MpscProp)
    (hfetch : Ctx ⊢ iprop((codeWord pc w ∗ erasedTrace) ∗ Ctx))
    (hdec : Arm64.decode w = some (.str .W32 rt (.Offset rn off)))
    (hea : rb.readReg64 rn + off = ea) (hval : (rb.readReg64 rt).truncate 32 = val)
    (hrest : Rest = iprop(exclMonAt tid r ∗ ptsTo32 ea (.own 1) old ∗ R))
    (hcont : iprop(Ctx ∗ regsOwnAt tid rb ∗ exclMonAt tid none ∗ ptsTo32 ea (.own 1) val ∗ R) ⊢
      wpM tid (pc + 4#64)) (halign : pc.toNat % 4 = 0 := by decide) (hrn : rn ≠ .sp := by decide) :
    iprop(Ctx ∗ regsOwnAt tid rb ∗ Rest) ⊢ wpM tid pc := by
  rw [hrest, wpM, ← wpModeStop_div]
  exact wpModeStop_step_run (m := .div) (R := iprop(Ctx ∗ R))
    (wpOneStep_str32 (prog := Program.pureMem) (stop := termStop mpscExitSpec)
      (W := wpModeStop .div Program.pureMem (termStop mpscExitSpec)) halign hdec hrn hea)
    ((Iris.BI.sep_mono_left hfetch).trans (ent_ac (by ac_rfl)))
    (by rw [wpModeStop_div, hval]; exact (ent_ac (by ac_rfl)).trans hcont)

private theorem step_ldr32_ctx {tid : Tid} {pc off : BitVec 64} (ea : BitVec 64)
    {w : BitVec 32} {v : BitVec 32} {dq : DFrac} {rn rt : Reg} {rb : MachineRegs}
    {Ctx Rest : MpscProp} (R : MpscProp) (hfetch : Ctx ⊢ iprop((codeWord pc w ∗ erasedTrace) ∗ Ctx))
    (hdec : Arm64.decode w = some (.ldr .W32 .W32 false rt (.Offset rn off)))
    (hea : rb.readReg64 rn + off = ea) (hrest : Rest = iprop(ptsTo32 ea dq v ∗ R))
    (hcont : iprop(Ctx ∗ regsOwnAt tid (rb.writeReg64 rt (v.zeroExtend 64)) ∗
                   ptsTo32 ea dq v ∗ R) ⊢ wpM tid (pc + 4#64))
    (halign : pc.toNat % 4 = 0 := by decide) (hrn : rn ≠ .sp := by decide) :
    iprop(Ctx ∗ regsOwnAt tid rb ∗ Rest) ⊢ wpM tid pc := by
  rw [hrest, wpM, ← wpModeStop_div]
  exact wpModeStop_step_run (m := .div) (R := iprop(Ctx ∗ R))
    (wpOneStep_ldr32 (prog := Program.pureMem) (stop := termStop mpscExitSpec)
      (W := wpModeStop .div Program.pureMem (termStop mpscExitSpec)) halign hdec hrn hea)
    ((Iris.BI.sep_mono_left hfetch).trans (ent_ac (by ac_rfl)))
    (by rw [wpModeStop_div, writeReg32_zeroExtend]; exact (ent_ac (by ac_rfl)).trans hcont)

private theorem call_push_ctx {tid : Tid} {γ : MpscHandle} {nodeAddr initNext : BitVec 64}
    (retPc : BitVec 64) {rb : MachineRegs} {r : ExclRes} {Rest : MpscProp} (R : MpscProp)
    (hx0 : rb.x0 = mpscQueueAddr) (hx1 : rb.x1 = nodeAddr) (hret : rb.x30 = retPc)
    (hrest : Rest ⊢ iprop(exclMonAt tid r ∗ ptsTo64 nodeAddr (.own 1) initNext ∗ mpscPayload nodeAddr ∗ R))
    (hcont : ∀ rb' : MachineRegs, PreservesCalleeRegs rb rb' → rb'.x0 = mpscQueueAddr → rb'.x1 = nodeAddr →
      iprop(mpscPersCtx γ ∗ regsOwnAt tid rb' ∗ exclMonAt tid none ∗ R) ⊢ wpM tid retPc)
    (hnode_nz : nodeAddr ≠ 0#64 := by decide) (hnode_align : nodeAddr.toNat % 8 = 0 := by decide) :
    iprop(mpscPersCtx γ ∗ regsOwnAt tid rb ∗ Rest) ⊢ wpM tid mpscPushAddr := by
  rw [wpM, ← wpModeStop_div]
  refine ((Iris.BI.sep_mono (ctx_code_lib γ (addr := mpscPushAddr) (ws := mpscPushWords)
      iprop(codeWords mpscMainAddr mpscMainWords ∗ codeWords mpscWorkerAddr mpscWorkerWords ∗
        codeWords mpscFailAddr mpscFailWords ∗ codeWords mpscTryPopAddr mpscTryPopWords ∗
        codeWords mpscPopAddr mpscPopWords) (by unfold mpscCodeBundle; ac_rfl))
      (Iris.BI.sep_mono_right hrest)).trans
    (ent_ac (by ac_rfl : _ = iprop(codeWords mpscPushAddr mpscPushWords ∗
      isMpscQueue mpscNs γ mpscQueueAddr mpscPayload ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      exclMonAt tid r ∗ ptsTo64 nodeAddr (.own 1) initNext ∗ mpscPayload nodeAddr ∗ (mpscPersCtx γ ∗ R))))).trans ?_
  refine Entails.trans ?_
    (mpscQueue_push (Extra := MpscExExtra) (m := .div) (prog := Program.pureMem) (stop := termStop mpscExitSpec)
      (N := mpscNs) (E := ⊤) (γ := γ) (qAddr := mpscQueueAddr) (nodeAddr := nodeAddr) (initNext := initNext)
      (pushPc := mpscPushAddr) (P := mpscPayload) (rb := rb) (r := r)
      (by decide) (Namespace.sub_top mpscNs) hx0 hx1 hnode_nz hnode_align)
  iterate 7 refine Iris.BI.sep_mono .rfl ?_
  refine Iris.BI.forall_intro fun rb' => Iris.BI.wand_intro (pure_elim_sep_r fun ⟨hpres, hx0', hx1'⟩ =>
    Iris.BI.wand_intro (Iris.BI.wand_intro ?_))
  rw [wpModeStop_div, hret]; exact (ent_ac (by ac_rfl)).trans (hcont rb' hpres hx0' hx1')

private theorem call_pop_ctx {tid : Tid} {γ : MpscHandle} {headNode : BitVec 64}
    (retPc : BitVec 64) {rb : MachineRegs} {r : ExclRes} {Rest : MpscProp} (R : MpscProp)
    (hx0 : rb.x0 = mpscQueueAddr) (hret : rb.x30 = retPc)
    (hrest : Rest = iprop(exclMonAt tid r ∗ mpscConsumer γ mpscQueueAddr headNode ∗ R))
    (hcont : ∀ rb' : MachineRegs, PreservesCalleeRegs rb rb' → rb'.x0 ≠ 0#64 →
      rb'.x0.toNat % 8 = 0 → rb'.x1 = headNode →
      iprop(mpscPayload rb'.x0 ∗ mpscPersCtx γ ∗ regsOwnAt tid rb' ∗ exclMonAt tid none ∗
            mpscConsumer γ mpscQueueAddr rb'.x0 ∗ ptsTo64 headNode (.own 1) rb'.x0 ∗ R) ⊢ wpM tid retPc) :
    iprop(mpscPersCtx γ ∗ regsOwnAt tid rb ∗ Rest) ⊢ wpM tid mpscPopAddr := by
  rw [hrest]
  refine ((Iris.BI.sep_mono_left (ctx_code_lib γ (addr := mpscPopAddr) (ws := mpscPopWords)
      iprop(codeWords mpscMainAddr mpscMainWords ∗ codeWords mpscWorkerAddr mpscWorkerWords ∗
        codeWords mpscFailAddr mpscFailWords ∗ codeWords mpscPushAddr mpscPushWords ∗
        codeWords mpscTryPopAddr mpscTryPopWords) (by unfold mpscCodeBundle; ac_rfl))).trans
    (ent_ac (by ac_rfl : _ = iprop(codeWords mpscPopAddr mpscPopWords ∗
      isMpscQueue mpscNs γ mpscQueueAddr mpscPayload ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      exclMonAt tid r ∗ mpscConsumer γ mpscQueueAddr headNode ∗ (mpscPersCtx γ ∗ R))))).trans ?_
  refine Entails.trans ?_
    (mpscQueue_pop (Extra := MpscExExtra) (prog := Program.pureMem) (stop := termStop mpscExitSpec)
      (N := mpscNs) (E := ⊤) (γ := γ) (qAddr := mpscQueueAddr) (headNode := headNode)
      (popPc := mpscPopAddr) (P := mpscPayload) (rb := rb) (r := r) (by decide) (Namespace.sub_top mpscNs) hx0)
  iterate 6 refine Iris.BI.sep_mono .rfl ?_
  refine Iris.BI.forall_intro fun rb' => Iris.BI.wand_intro (pure_elim_sep_r fun ⟨hpres, hnz, hmod, hx1⟩ => ?_)
  iterate 5 refine Iris.BI.wand_intro ?_
  rw [hret]; exact (ent_ac (by ac_rfl)).trans (hcont rb' hpres hnz hmod hx1)

private theorem call_tryPop_ctx {tid : Tid} {γ : MpscHandle} {headNode : BitVec 64}
    (retPc : BitVec 64) {rb : MachineRegs} {r : ExclRes} {Rest : MpscProp} (R : MpscProp)
    (hx0 : rb.x0 = mpscQueueAddr) (hret : rb.x30 = retPc)
    (hrest : Rest = iprop(exclMonAt tid r ∗ mpscConsumer γ mpscQueueAddr headNode ∗ R))
    (hSome : ∀ (rb' : MachineRegs) (r' : ExclRes), PreservesCalleeRegs rb rb' →
      rb'.x0 ≠ 0#64 → rb'.x0.toNat % 8 = 0 → rb'.x1 = headNode →
      iprop(mpscPayload rb'.x0 ∗ mpscPersCtx γ ∗ regsOwnAt tid rb' ∗ exclMonAt tid r' ∗
            mpscConsumer γ mpscQueueAddr rb'.x0 ∗ ptsTo64 headNode (.own 1) rb'.x0 ∗ R) ⊢ wpM tid retPc)
    (hEmpty : ∀ (rb' : MachineRegs) (r' : ExclRes), PreservesCalleeRegs rb rb' → rb'.x0 = 0#64 →
      iprop(mpscPersCtx γ ∗ regsOwnAt tid rb' ∗ exclMonAt tid r' ∗
            mpscConsumer γ mpscQueueAddr headNode ∗ R) ⊢ wpM tid retPc) :
    iprop(mpscPersCtx γ ∗ regsOwnAt tid rb ∗ Rest) ⊢ wpM tid mpscTryPopAddr := by
  rw [hrest]
  refine ((Iris.BI.sep_mono_left (ctx_code_lib γ (addr := mpscTryPopAddr) (ws := mpscTryPopWords)
      iprop(codeWords mpscMainAddr mpscMainWords ∗ codeWords mpscWorkerAddr mpscWorkerWords ∗
        codeWords mpscFailAddr mpscFailWords ∗ codeWords mpscPushAddr mpscPushWords ∗
        codeWords mpscPopAddr mpscPopWords) (by unfold mpscCodeBundle; ac_rfl))).trans
    (ent_ac (by ac_rfl : _ = iprop(codeWords mpscTryPopAddr mpscTryPopWords ∗
      isMpscQueue mpscNs γ mpscQueueAddr mpscPayload ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      exclMonAt tid r ∗ mpscConsumer γ mpscQueueAddr headNode ∗ (mpscPersCtx γ ∗ R))))).trans ?_
  refine Entails.trans ?_
    (mpscQueue_tryPop (Extra := MpscExExtra) (prog := Program.pureMem) (stop := termStop mpscExitSpec)
      (N := mpscNs) (E := ⊤) (γ := γ) (qAddr := mpscQueueAddr) (headNode := headNode)
      (popPc := mpscTryPopAddr) (P := mpscPayload) (rb := rb) (r := r) (by decide) (Namespace.sub_top mpscNs) hx0)
  iterate 6 refine Iris.BI.sep_mono .rfl ?_
  refine Iris.BI.forall_intro fun rb' => Iris.BI.forall_intro fun r' =>
    Iris.BI.wand_intro (pure_elim_sep_r fun hpres => ?_)
  iterate 3 refine Iris.BI.wand_intro ?_
  rw [hret]
  refine sep_or_elim_r
    ((ent_ac (by ac_rfl : _ = iprop(⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 8 = 0 ∧ rb'.x1 = headNode⌝ ∗
      (mpscPayload rb'.x0 ∗ mpscPersCtx γ ∗ regsOwnAt tid rb' ∗ exclMonAt tid r' ∗
       mpscConsumer γ mpscQueueAddr rb'.x0 ∗ ptsTo64 headNode (.own 1) rb'.x0 ∗ R)))).trans
      (pure_elim_sep_l fun ⟨hnz, hmod, hx1⟩ => hSome rb' r' hpres hnz hmod hx1))
    ((ent_ac (by ac_rfl : _ = iprop(⌜rb'.x0 = 0#64⌝ ∗
      (mpscPersCtx γ ∗ regsOwnAt tid rb' ∗ exclMonAt tid r' ∗
       mpscConsumer γ mpscQueueAddr headNode ∗ R)))).trans
      (pure_elim_sep_l fun hz => hEmpty rb' r' hpres hz))

/-! ## 3. Clone-Failure Stub, Worker Thread, and Main Thread WP Proofs -/

private theorem mpsc_fail_wp {rb : MachineRegs} :
    iprop((codeWords mpscFailAddr mpscFailWords ∗ erasedTrace) ∗
          regsOwnAt mainTid rb ∗ singleThread (.own 1) ∗ mainIoBundle) ⊢
      wpM mainTid mpscFailAddr := by
  have hfetch : ∀ (i : Nat) {pc : BitVec 64} {w : BitVec 32},
      mpscFailWords[i]? = some w → pc = mpscFailAddr + BitVec.ofNat 64 (4 * i) →
      iprop(codeWords (Extra := MpscExExtra) mpscFailAddr mpscFailWords ∗ erasedTrace) ⊢
        iprop((codeWord pc w ∗ erasedTrace) ∗
              (codeWords mpscFailAddr mpscFailWords ∗ erasedTrace)) := fun i _ _ hget haddr =>
    (Iris.BI.sep_mono (dup_pers _) (dup_pers _)).trans
      ((Iris.BI.sep_mono_left (Iris.BI.sep_mono_left (codeWords_lookup i hget haddr))).trans
        (ent_ac (by ac_rfl)))
  refine step_pure_ctx (mpscFailAddr + 4#64) { rb with x0 := 11#64 }
    (hfetch 0 rfl (by decide)) (by decide) (by cases rb; rfl) ?_
  refine step_pure_ctx (mpscFailAddr + 8#64) { rb with x0 := 11#64, x8 := 94#64 }
    (hfetch 1 rfl (by decide)) (by decide) (by cases rb; rfl) ?_
  refine Entails.trans ?_
    (wpStop_exit_group_single (Extra := MpscExExtra) (prog := Program.pureMem)
      (Φ_exit := mpscExitSpec) (tid := mainTid) (E := ⊤) (pc := mpscFailAddr + 8#64)
      (rb := { rb with x0 := 11#64, x8 := 94#64 }) (outBytes := []) (errBytes := [])
      (dq := .own 1) (sdq := .own 1) (entries := mpscInitState.fs.entries) rfl (by decide) rfl ?_)
  · unfold mainIoBundle
    exact (Iris.BI.sep_mono_left (Iris.BI.sep_mono_left
      (codeWords_lookup (addr := mpscFailAddr + 8#64) 2 rfl (by decide)))).trans (ent_ac (by ac_rfl))
  · intro _ _ _
    have hcode : (({ rb with x0 := 11#64, x8 := 94#64 }).x0 &&& 0xff#64) = 11#64 := by
      change (11#64 &&& 0xff#64) = 11#64; decide
    exact ⟨_, rfl, rfl, rfl, rfl, Or.inr hcode⟩

private theorem mpsc_worker_wp {childTid : Tid} (hchild : 2 ≤ childTid)
    {γ : MpscHandle} {rb : MachineRegs} :
    iprop(mpscPersCtx γ ∗ regsOwnAt childTid rb ∗ exclMonAt childTid none ∗
          ptsTo64 mpscNodeAAddr (.own 1) 0#64 ∗ ptsTo32 (mpscNodeAAddr + 8#64) (.own 1) 0#32) ⊢
      wpM childTid mpscWorkerAddr := by
  refine step_worker 0 (mpscWorkerAddr + 4#64) { rb with x0 := mpscQueueAddr } (by cases rb; rfl) ?_
  refine step_worker 1 (mpscWorkerAddr + 8#64) { rb with x0 := mpscQueueAddr, x1 := mpscNodeAAddr } (by cases rb; rfl) ?_
  refine step_worker 2 (mpscWorkerAddr + 0xc#64) { rb with x0 := mpscQueueAddr, x1 := mpscNodeAAddr, x2 := 20#64 } (by cases rb; rfl) ?_
  refine step_str32_ctx (mpscNodeAAddr + 8#64) 20#32 (ptsTo64 mpscNodeAAddr (.own 1) 0#64)
    (ctx_code_worker γ 3 rfl (by decide))
    (by decide : Arm64.decode 0xb9000822#32 = some (.str .W32 .x2 (.Offset .x1 8#64))) rfl rfl (by ac_rfl) ?_
  refine step_worker 4 mpscPushAddr
    { rb with x0 := mpscQueueAddr, x1 := mpscNodeAAddr, x2 := 20#64, x30 := mpscWorkerAddr + 0x14#64 } (by cases rb; rfl) ?_
  refine call_push_ctx (γ := γ) (nodeAddr := mpscNodeAAddr) (initNext := 0#64)
    (mpscWorkerAddr + 0x14#64) iprop(emp) rfl rfl rfl
    ((ent_ac (by ac_rfl : _ = iprop(ptsTo32 (mpscNodeAAddr + 8#64) (.own 1) 20#32 ∗
        (exclMonAt childTid none ∗ ptsTo64 mpscNodeAAddr (.own 1) 0#64)))).trans
      ((Iris.BI.sep_mono_left mpscPayload_nodeA).trans ((Iris.BI.sep_emp.mpr).trans (ent_ac (by ac_rfl)))))
    fun rb1 _ _ _ => ?_
  refine step_worker 5 (mpscWorkerAddr + 0x18#64) { rb1 with x0 := 0#64 } (by cases rb1; rfl) ?_
  refine step_worker 6 (mpscWorkerAddr + 0x1c#64) { rb1 with x0 := 0#64, x8 := 93#64 } (by cases rb1; rfl) ?_
  refine (Iris.BI.sep_mono_left (ctx_code_worker γ (pc := mpscWorkerAddr + 0x1c#64) 7 rfl (by decide))).trans ?_
  exact drop_into iprop(mpscPersCtx γ ∗ exclMonAt childTid none ∗ emp)
    (wpStop_exit_thread (Extra := MpscExExtra) (prog := Program.pureMem)
      (stop := termStop mpscExitSpec) (tid := childTid) (E := ⊤)
      (pc := mpscWorkerAddr + 0x1c#64) rfl
      (by decide) (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : mainTid < 2) hchild)) rfl) (by ac_rfl)

private theorem mpsc_main_exit_wp {γ : MpscHandle} {rb : MachineRegs} (hx21 : rb.x21 = 42#64) :
    iprop(mpscPersCtx γ ∗ regsOwnAt mainTid rb ∗ mainLive) ⊢ wpM mainTid (mpscMainAddr + 0x78#64) := by
  refine step_main 30 (mpscMainAddr + 0x7c#64) { rb with x0 := 42#64 }
    (evalPureWord?_mov (by decide : Arm64.decode 0xaa1503e0#32 = some (.logicalShift .W64 .ORR .x0 .xzr .x21 .LSL 0))
      (by simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hx21)) ?_
  refine step_main 31 (mpscMainAddr + 0x80#64) { rb with x0 := 42#64, x8 := 94#64 } (by cases rb; rfl) ?_
  refine Entails.trans ?_
    (wpStop_exit_group_multi (Extra := MpscExExtra) (prog := Program.pureMem)
      (Φ_exit := mpscExitSpec) (tid := mainTid) (E := ⊤) (pc := mpscMainAddr + 0x80#64)
      (rb := { rb with x0 := 42#64, x8 := 94#64 }) (outBytes := []) (errBytes := [])
      (dq := .own 1) (entries := mpscInitState.fs.entries) rfl (by decide) rfl ?_)
  · unfold mainLive mainIoBundle
    exact (Iris.BI.sep_mono_left (ctx_code_main γ (pc := mpscMainAddr + 0x80#64) 32 rfl (by decide))).trans
      (ent_drop (mpscPersCtx γ) (by ac_rfl))
  · intro _ _ _
    have hcode : (({ rb with x0 := 42#64, x8 := 94#64 }).x0 &&& 0xff#64) = 42#64 := by
      change (42#64 &&& 0xff#64) = 42#64; decide
    exact ⟨_, rfl, rfl, rfl, rfl, Or.inl hcode⟩

private theorem mpsc_main_after_sum_wp {γ : MpscHandle} {n1 n2 : BitVec 64}
    {rb : MachineRegs} {r : ExclRes} (hx20 : rb.x20 = mpscStubAddr) (hx21 : rb.x21 = 42#64) :
    iprop(mpscPersCtx γ ∗ regsOwnAt mainTid rb ∗ exclMonAt mainTid r ∗
          mpscConsumer γ mpscQueueAddr n2 ∗ ptsTo64 mpscStubAddr (.own 1) n1 ∗
          ptsTo32 (mpscStubAddr + 8#64) (.own 1) 0#32 ∗ nodePayloads ∗ mainLive) ⊢
      wpM mainTid (mpscMainAddr + 0x5c#64) := by
  refine step_str32_ctx (mpscStubAddr + 8#64) 42#32
    iprop(mpscConsumer γ mpscQueueAddr n2 ∗ ptsTo64 mpscStubAddr (.own 1) n1 ∗ nodePayloads ∗ mainLive)
    (ctx_code_main γ 23 rfl (by decide))
    (by decide : Arm64.decode 0xb9000a95#32 = some (.str .W32 .x21 (.Offset .x20 8#64)))
    (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx20])
    (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx21]) (by ac_rfl) ?_
  refine step_main 24 (mpscMainAddr + 0x64#64) { rb with x0 := mpscQueueAddr } (by cases rb; rfl) ?_
  refine step_main 25 (mpscMainAddr + 0x68#64) { rb with x0 := mpscQueueAddr, x1 := mpscStubAddr }
    (evalPureWord?_mov (by decide : Arm64.decode 0xaa1403e1#32 = some (.logicalShift .W64 .ORR .x1 .xzr .x20 .LSL 0))
      (by simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hx20)) ?_
  refine step_main 26 mpscPushAddr
    { rb with x0 := mpscQueueAddr, x1 := mpscStubAddr, x30 := mpscMainAddr + 0x6c#64 } (by cases rb; rfl) ?_
  let framePush : MpscProp := iprop(mpscConsumer γ mpscQueueAddr n2 ∗ nodePayloads ∗ mainLive)
  refine call_push_ctx (γ := γ) (nodeAddr := mpscStubAddr) (initNext := n1)
    (mpscMainAddr + 0x6c#64) framePush rfl rfl rfl
    ((ent_ac (by dsimp only [framePush]; ac_rfl : _ =
        iprop(ptsTo32 (mpscStubAddr + 8#64) (.own 1) 42#32 ∗
              (exclMonAt mainTid none ∗ ptsTo64 mpscStubAddr (.own 1) n1 ∗ framePush)))).trans
      ((Iris.BI.sep_mono_left mpscPayload_stub).trans (ent_ac (by ac_rfl))))
    fun rb1 hpres1 hx0_1 _ => ?_
  have hx21_1 : rb1.x21 = 42#64 := by rw [hpres1.x21_eq]; exact hx21
  refine step_main 27 mpscTryPopAddr { rb1 with x30 := mpscMainAddr + 0x70#64 } (by cases rb1; rfl) ?_
  refine call_tryPop_ctx (γ := γ) (headNode := n2) (mpscMainAddr + 0x70#64)
    iprop(nodePayloads ∗ mainLive) hx0_1 rfl rfl
    (fun rb2 r2 _ _ _ _ => ?_) (fun rb2 r2 hpres2 hz2 => ?_)
  · refine mpscPayload_elim (fun _ => ?_) (fun _ => ?_) (fun hstub => ?_)
    · unfold nodePayloads; exact ptsTo32_excl_rest (mpscNodeAAddr + 8#64) 20#32 20#32
    · unfold nodePayloads; exact ptsTo32_excl_rest (mpscNodeBAddr + 8#64) 22#32 22#32
    · refine (ent_ac (by ac_rfl : _ = iprop(mpscPersCtx γ ∗ regsOwnAt mainTid rb2 ∗
        ptsTo32 (mpscStubAddr + 8#64) (.own 1) 42#32 ∗ exclMonAt mainTid r2 ∗
        mpscConsumer γ mpscQueueAddr rb2.x0 ∗ ptsTo64 n2 (.own 1) rb2.x0 ∗ nodePayloads ∗ mainLive))).trans ?_
      refine step_main 28 (mpscMainAddr + 0x74#64) rb2
        (evalPureWord?_cbz mpscStubAddr (by decide : Arm64.decode 0xb4000040#32 = some (.cbz .W64 false .x0 8#64))
          (by simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hstub) (by decide)) ?_
      refine step_ldr32_ctx (mpscStubAddr + 8#64)
        iprop(exclMonAt mainTid r2 ∗ mpscConsumer γ mpscQueueAddr rb2.x0 ∗
              ptsTo64 n2 (.own 1) rb2.x0 ∗ nodePayloads ∗ mainLive)
        (ctx_code_main γ 29 rfl (by decide))
        (by decide : Arm64.decode 0xb9400815#32 = some (.ldr .W32 .W32 false .x21 (.Offset .x0 8#64)))
        (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hstub]) (by ac_rfl) ?_
      exact drop_into iprop(ptsTo32 (mpscStubAddr + 8#64) (.own 1) 42#32 ∗ exclMonAt mainTid r2 ∗
        mpscConsumer γ mpscQueueAddr rb2.x0 ∗ ptsTo64 n2 (.own 1) rb2.x0 ∗ nodePayloads)
        (mpsc_main_exit_wp (γ := γ) rfl) (by ac_rfl)
  · have hx21_2 : rb2.x21 = 42#64 := by rw [hpres2.x21_eq]; exact hx21_1
    refine step_main 28 (mpscMainAddr + 0x78#64) rb2
      (evalPureWord?_cbz 0#64 (by decide : Arm64.decode 0xb4000040#32 = some (.cbz .W64 false .x0 8#64))
        (by simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hz2) (by decide)) ?_
    exact drop_into iprop(exclMonAt mainTid r2 ∗ mpscConsumer γ mpscQueueAddr n2 ∗ nodePayloads)
      (mpsc_main_exit_wp (γ := γ) hx21_2) (by ac_rfl)

private theorem mpsc_main_after_pop2_wp {γ : MpscHandle} {n1 n2 : BitVec 64} {v1 v2 : BitVec 32}
    {rb : MachineRegs} (hx0 : rb.x0 = n2) (hx20 : rb.x20 = mpscStubAddr)
    (hx21 : rb.x21 = v1.zeroExtend 64)
    (hcase : (n2 = mpscNodeAAddr ∧ v1 = 22#32 ∧ v2 = 20#32) ∨
             (n2 = mpscNodeBAddr ∧ v1 = 20#32 ∧ v2 = 22#32)) :
    iprop(mpscPersCtx γ ∗ regsOwnAt mainTid rb ∗ exclMonAt mainTid none ∗
          mpscConsumer γ mpscQueueAddr n2 ∗ ptsTo64 mpscStubAddr (.own 1) n1 ∗
          ptsTo32 (mpscStubAddr + 8#64) (.own 1) 0#32 ∗ nodePayloads ∗ mainLive) ⊢
      wpM mainTid (mpscMainAddr + 0x54#64) := by
  have htail : ∀ {Other : MpscProp},
      iprop(ptsTo32 (n2 + 8#64) (.own 1) v2 ∗ Other) =
      iprop(exclMonAt mainTid none ∗ mpscConsumer γ mpscQueueAddr n2 ∗
            ptsTo64 mpscStubAddr (.own 1) n1 ∗ ptsTo32 (mpscStubAddr + 8#64) (.own 1) 0#32 ∗
            nodePayloads ∗ mainLive) →
      iprop(mpscPersCtx γ ∗ regsOwnAt mainTid rb ∗ ptsTo32 (n2 + 8#64) (.own 1) v2 ∗ Other) ⊢
        wpM mainTid (mpscMainAddr + 0x54#64) := fun {Other} hOther => by
    refine step_ldr32_ctx (n2 + 8#64) Other (ctx_code_main γ 21 rfl (by decide))
      (by decide : Arm64.decode 0xb9400816#32 = some (.ldr .W32 .W32 false .x22 (.Offset .x0 8#64)))
      (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx0]) rfl ?_
    refine step_main 22 (mpscMainAddr + 0x5c#64) { rb with x21 := 42#64, x22 := v2.zeroExtend 64 }
      (evalPureWord?_add32 v1 v2 42#32
        (by decide : Arm64.decode 0x0b1602b5#32 = some (.addSubShift .W32 .ADD .x21 .x21 .x22 .LSL 0))
        (by simpa [MachineRegs.readReg64, MachineRegs.readGpr, MachineRegs.writeReg64, MachineRegs.writeGpr] using hx21)
        rfl (by rcases hcase with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> decide)) ?_
    exact (ent_ac (congrArg (fun X => iprop(mpscPersCtx γ ∗ regsOwnAt mainTid _ ∗ X)) hOther)).trans
      (mpsc_main_after_sum_wp (γ := γ) (n1 := n1) (n2 := n2) hx20 rfl)
  rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact (ent_ac (by unfold nodePayloads; ac_rfl)).trans (htail (Other := iprop(
      exclMonAt mainTid none ∗ mpscConsumer γ mpscQueueAddr mpscNodeAAddr ∗ ptsTo64 mpscStubAddr (.own 1) n1 ∗
      ptsTo32 (mpscStubAddr + 8#64) (.own 1) 0#32 ∗ ptsTo32 (mpscNodeBAddr + 8#64) (.own 1) 22#32 ∗ mainLive))
      (by unfold nodePayloads; ac_rfl))
  · exact (ent_ac (by unfold nodePayloads; ac_rfl)).trans (htail (Other := iprop(
      exclMonAt mainTid none ∗ mpscConsumer γ mpscQueueAddr mpscNodeBAddr ∗ ptsTo64 mpscStubAddr (.own 1) n1 ∗
      ptsTo32 (mpscStubAddr + 8#64) (.own 1) 0#32 ∗ ptsTo32 (mpscNodeAAddr + 8#64) (.own 1) 20#32 ∗ mainLive))
      (by unfold nodePayloads; ac_rfl))

private theorem mpsc_main_after_pop1_wp {γ : MpscHandle} {n1 : BitVec 64} {v1 : BitVec 32}
    {rb : MachineRegs} {r : ExclRes} (hx0 : rb.x0 = n1) (hx1 : rb.x1 = mpscStubAddr)
    (hcase : (n1 = mpscNodeAAddr ∧ v1 = 20#32) ∨ (n1 = mpscNodeBAddr ∧ v1 = 22#32)) :
    iprop(mpscPersCtx γ ∗ regsOwnAt mainTid rb ∗ exclMonAt mainTid r ∗
          mpscConsumer γ mpscQueueAddr n1 ∗ ptsTo64 mpscStubAddr (.own 1) n1 ∗
          ptsTo32 (mpscStubAddr + 8#64) (.own 1) 0#32 ∗
          ptsTo32 (n1 + 8#64) (.own 1) v1 ∗ mainLive) ⊢
      wpM mainTid (mpscMainAddr + 0x44#64) := by
  refine step_main 17 (mpscMainAddr + 0x48#64) { rb with x20 := mpscStubAddr }
    (evalPureWord?_mov (by decide : Arm64.decode 0xaa0103f4#32 = some (.logicalShift .W64 .ORR .x20 .xzr .x1 .LSL 0))
      (by simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hx1)) ?_
  refine step_ldr32_ctx (n1 + 8#64)
    iprop(exclMonAt mainTid r ∗ mpscConsumer γ mpscQueueAddr n1 ∗
          ptsTo64 mpscStubAddr (.own 1) n1 ∗ ptsTo32 (mpscStubAddr + 8#64) (.own 1) 0#32 ∗ mainLive)
    (ctx_code_main γ 18 rfl (by decide))
    (by decide : Arm64.decode 0xb9400815#32 = some (.ldr .W32 .W32 false .x21 (.Offset .x0 8#64)))
    (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx0]) (by ac_rfl) ?_
  refine step_main 19 (mpscMainAddr + 0x50#64)
    { rb with x0 := mpscQueueAddr, x20 := mpscStubAddr, x21 := v1.zeroExtend 64 } (by cases rb; rfl) ?_
  refine step_main 20 mpscPopAddr
    { rb with x0 := mpscQueueAddr, x20 := mpscStubAddr, x21 := v1.zeroExtend 64, x30 := mpscMainAddr + 0x54#64 } (by cases rb; rfl) ?_
  let framePop2 : MpscProp :=
    iprop(ptsTo64 mpscStubAddr (.own 1) n1 ∗ ptsTo32 (mpscStubAddr + 8#64) (.own 1) 0#32 ∗
          ptsTo32 (n1 + 8#64) (.own 1) v1 ∗ mainLive)
  refine call_pop_ctx (γ := γ) (headNode := n1) (mpscMainAddr + 0x54#64) framePop2 rfl rfl
    (by dsimp only [framePop2]; ac_rfl) fun rb2 hpres2 _ _ _ => ?_
  refine mpscPayload_elim (fun hn2 => ?_) (fun hn2 => ?_) (fun _ => ?_)
  · rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · dsimp only [framePop2]; exact ptsTo32_excl_rest (mpscNodeAAddr + 8#64) 20#32 20#32
    · rw [hn2]
      exact drop_into (ptsTo64 mpscNodeBAddr (.own 1) mpscNodeAAddr)
        (mpsc_main_after_pop2_wp (γ := γ) (n1 := mpscNodeBAddr) (n2 := mpscNodeAAddr)
          (v1 := 22#32) (v2 := 20#32) hn2 hpres2.x20_eq hpres2.x21_eq (Or.inl ⟨rfl, rfl, rfl⟩))
        (by dsimp only [framePop2]; unfold nodePayloads; ac_rfl)
  · rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hn2]
      exact drop_into (ptsTo64 mpscNodeAAddr (.own 1) mpscNodeBAddr)
        (mpsc_main_after_pop2_wp (γ := γ) (n1 := mpscNodeAAddr) (n2 := mpscNodeBAddr)
          (v1 := 20#32) (v2 := 22#32) hn2 hpres2.x20_eq hpres2.x21_eq (Or.inr ⟨rfl, rfl, rfl⟩))
        (by dsimp only [framePop2]; unfold nodePayloads; ac_rfl)
    · dsimp only [framePop2]; exact ptsTo32_excl_rest (mpscNodeBAddr + 8#64) 22#32 22#32
  · dsimp only [framePop2]; exact ptsTo32_excl_rest (mpscStubAddr + 8#64) 42#32 0#32

private theorem mpsc_main_wp {rb0 : MachineRegs} :
    iprop(mpscPreCtx ∗ regsOwnAt mainTid rb0 ∗ mtCpuLse ∗ ptsTo64 mpscQueueAddr (.own 1) 0#64 ∗
          ptsTo64 (mpscQueueAddr + 8#64) (.own 1) 0#64 ∗ ptsTo64 mpscStubAddr (.own 1) 0#64 ∗
          mpscInitNodeMem ∗ exclMonAt mainTid none ∗ mainThreadMeta ∗
          singleThread (.own 1) ∗ mainIoBundle) ⊢ wpM mainTid mpscMainAddr := by
  refine step_pure_ctx (mpscMainAddr + 4#64) { rb0 with x0 := mpscQueueAddr }
    (pre_code_main 0 rfl (by decide)) (by decide) (by cases rb0; rfl) ?_
  refine step_pure_ctx (mpscMainAddr + 8#64) { rb0 with x0 := mpscQueueAddr, x1 := mpscStubAddr }
    (pre_code_main 1 rfl (by decide)) (by decide) (by cases rb0; rfl) ?_
  refine step_str64_ctx mpscQueueAddr mpscStubAddr
    iprop(mtCpuLse ∗ ptsTo64 (mpscQueueAddr + 8#64) (.own 1) 0#64 ∗ ptsTo64 mpscStubAddr (.own 1) 0#64 ∗
          mpscInitNodeMem ∗ mainThreadMeta ∗ singleThread (.own 1) ∗ mainIoBundle)
    (pre_code_main 2 rfl (by decide))
    (by decide : Arm64.decode 0xf9000001#32 = some (.str .W64 .x1 (.Offset .x0 0#64)))
    (by change mpscQueueAddr + 0#64 = mpscQueueAddr; decide) rfl (by ac_rfl) ?_
  refine step_str64_ctx (mpscQueueAddr + 8#64) mpscStubAddr
    iprop(mtCpuLse ∗ ptsTo64 mpscQueueAddr (.own 1) mpscStubAddr ∗ ptsTo64 mpscStubAddr (.own 1) 0#64 ∗
          mpscInitNodeMem ∗ mainThreadMeta ∗ singleThread (.own 1) ∗ mainIoBundle)
    (pre_code_main 3 rfl (by decide))
    (by decide : Arm64.decode 0xf9000401#32 = some (.str .W64 .x1 (.Offset .x0 8#64))) rfl rfl (by ac_rfl) ?_
  let restAlloc : MpscProp :=
    iprop(mpscPreCtx ∗ regsOwnAt mainTid { rb0 with x0 := mpscQueueAddr, x1 := mpscStubAddr } ∗
          mpscInitNodeMem ∗ exclMonAt mainTid none ∗ mainThreadMeta ∗ singleThread (.own 1) ∗ mainIoBundle)
  refine wpStop_fupd_step (R := restAlloc)
    (mpscQueue_alloc (Extra := MpscExExtra) mpscNs ⊤ (qAddr := mpscQueueAddr) (stub := mpscStubAddr)
      mpscPayload (by decide) (by decide) (by decide)) (ent_ac (by dsimp only [restAlloc]; ac_rfl)) ?_
  refine Iris.BI.sep_exists_right.mp.trans (Iris.BI.exists_elim fun γ => ?_)
  refine (ent_ac (by dsimp only [restAlloc]; unfold mpscPersCtx; ac_rfl : _ =
    iprop(mpscPersCtx γ ∗ regsOwnAt mainTid { rb0 with x0 := mpscQueueAddr, x1 := mpscStubAddr } ∗
          mpscConsumer γ mpscQueueAddr mpscStubAddr ∗ mpscInitNodeMem ∗ exclMonAt mainTid none ∗
          mainThreadMeta ∗ singleThread (.own 1) ∗ mainIoBundle))).trans ?_
  refine step_main 4 (mpscMainAddr + 0x14#64) { rb0 with x0 := 0x0f00#64, x1 := mpscStubAddr } (by cases rb0; rfl) ?_
  refine step_main 5 (mpscMainAddr + 0x18#64) { rb0 with x0 := 0x10f00#64, x1 := mpscStubAddr }
    (evalPureWord?_movk16 0x0f00#64
      (by decide : Arm64.decode 0xf2a00020#32 = some (.moveWide .W64 .MOVK .x0 1#16 16)) rfl (by decide)) ?_
  refine step_main 6 (mpscMainAddr + 0x1c#64) { rb0 with x0 := 0x10f00#64, x1 := 0#64 } (by cases rb0; rfl) ?_
  refine step_main 7 (mpscMainAddr + 0x20#64) { rb0 with x0 := 0x10f00#64, x1 := 0#64, x8 := 220#64 } (by cases rb0; rfl) ?_
  let rbClone := { rb0 with x0 := 0x10f00#64, x1 := 0#64, x8 := 220#64 }
  let parentRes : MpscProp :=
    iprop(mpscPersCtx γ ∗ mpscConsumer γ mpscQueueAddr mpscStubAddr ∗
          ptsTo32 (mpscStubAddr + 8#64) (.own 1) 0#32 ∗ ptsTo64 mpscNodeBAddr (.own 1) 0#64 ∗
          ptsTo32 (mpscNodeBAddr + 8#64) (.own 1) 0#32 ∗ exclMonAt mainTid none ∗ mainIoBundle)
  refine Entails.trans ?_
    (wpStop_clone_first (Extra := MpscExExtra) (prog := Program.pureMem) (stop := termStop mpscExitSpec)
      (tid := mainTid) (E := ⊤) (pc := mpscMainAddr + 0x20#64) (rb := rbClone) (dq := .discard)
      (tp := mpscInitState.tpidrEl0) (sas := mpscInitState.sigAltStack) (sm := mpscInitState.sigMask)
      rfl (by decide) rfl (by dsimp only [rbClone]; decide) (by dsimp only [rbClone]; decide)
      (by dsimp only [rbClone]; decide) (by dsimp only [rbClone]; decide))
  refine ((Iris.BI.sep_mono_left ((ctx_code_main γ (pc := mpscMainAddr + 0x20#64) 8 rfl (by decide)).trans (Iris.BI.sep_mono_right (dup_pers _)))).trans
    (ent_ac (by unfold mainThreadMeta mpscInitNodeMem; dsimp only [rbClone, parentRes]; ac_rfl : _ =
      iprop(codeWord (mpscMainAddr + 0x20#64) svc0WordU ∗ regsOwnAt mainTid rbClone ∗
            tpidrOwnAt mainTid .discard mpscInitState.tpidrEl0 ∗
            ownMtFrag (atTid mainTid (fragSigAltStack mpscInitState.sigAltStack)) ∗
            ownMtFrag (atTid mainTid (fragSigMask mpscInitState.sigMask)) ∗ singleThread (.own 1) ∗ erasedTrace ∗
            (mpscPersCtx γ ∗ ptsTo64 mpscNodeAAddr (.own 1) 0#64 ∗ ptsTo32 (mpscNodeAAddr + 8#64) (.own 1) 0#32) ∗
            parentRes)))).trans ?_
  iterate 7 refine Iris.BI.sep_mono .rfl ?_
  refine Iris.BI.sep_mono
    (Iris.BI.forall_intro fun childTid => Iris.BI.wand_intro (Iris.BI.sep_comm.mp.trans (pure_elim_sep_l fun hchild => Iris.BI.wand_intro ?_)))
    (Iris.BI.wand_intro ?_)
  · rw [show (if rbClone.x1 == 0#64 then rbClone.sp else rbClone.x1) = rbClone.sp from rfl]
    refine drop_into
      (Q := iprop(mpscPersCtx γ ∗ regsOwnAt childTid { rbClone with x0 := 0#64, sp := rbClone.sp } ∗
                  exclMonAt childTid none ∗ ptsTo64 mpscNodeAAddr (.own 1) 0#64 ∗ ptsTo32 (mpscNodeAAddr + 8#64) (.own 1) 0#32))
      iprop(multiThreaded ∗ tpidrOwnAt childTid .discard (if (rbClone.x0 &&& CLONE_SETTLS) != 0#64 then rbClone.x3 else mpscInitState.tpidrEl0) ∗
            ownMtFrag (atTid childTid (fragSigAltStack {})) ∗ ownMtFrag (atTid childTid (fragSigMask mpscInitState.sigMask)) ∗
            ownMtFrag (atTid childTid (fragSigPending 0#64))) ?_ (by ac_rfl)
    refine step_main 9 mpscWorkerAddr { rbClone with x0 := 0#64, sp := rbClone.sp }
      (evalPureWord?_cbz 0#64 (by decide : Arm64.decode 0xb40006e0#32 = some (.cbz .W64 false .x0 0xdc#64))
        rfl (by decide)) (mpsc_worker_wp hchild)
  · refine (ent_drop iprop(mainThreadMeta ∗ erasedTrace)
      (by unfold mainThreadMeta; ac_rfl : _ = iprop(
        (parentRes ∗ ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
            multiThreaded ∗ regsOwnAt mainTid { rbClone with x0 := BitVec.ofNat 64 retTid }) ∨
          ∃ err, ⌜err = -EAGAIN ∨ err = -ENOMEM⌝ ∗
            singleThread (.own 1) ∗ regsOwnAt mainTid { rbClone with x0 := err })) ∗
        mainThreadMeta ∗ erasedTrace))).trans (sep_or_elim_r ?_ ?_)
    · refine Iris.BI.sep_exists_left.mp.trans (Iris.BI.exists_elim fun retTid => ?_)
      refine (ent_ac (by dsimp only [parentRes]; unfold mainLive; ac_rfl : _ =
        iprop(⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
              mpscPersCtx γ ∗ regsOwnAt mainTid { rbClone with x0 := BitVec.ofNat 64 retTid } ∗ exclMonAt mainTid none ∗
              mpscConsumer γ mpscQueueAddr mpscStubAddr ∗ ptsTo32 (mpscStubAddr + 8#64) (.own 1) 0#32 ∗
              ptsTo64 mpscNodeBAddr (.own 1) 0#64 ∗ ptsTo32 (mpscNodeBAddr + 8#64) (.own 1) 0#32 ∗ mainLive))).trans
        (pure_elim_sep_l fun ⟨hlo, hhi⟩ => ?_)
      have hne0 : (BitVec.ofNat 64 retTid == 0#64) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h; have hv := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hhi (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 64))] at hv
        change retTid = 0 at hv; exact absurd (hv ▸ (show (2 : Nat) ≤ retTid from hlo)) (by decide)
      have hbit63 : (BitVec.ofNat 64 retTid)[63] = false := by
        rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans hhi (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 64))]
        exact Nat.testBit_lt_two_pow (Nat.lt_trans hhi (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 63))
      refine step_main 9 (mpscMainAddr + 0x28#64) { rbClone with x0 := BitVec.ofNat 64 retTid }
        (evalPureWord?_cbz (BitVec.ofNat 64 retTid)
          (by decide : Arm64.decode 0xb40006e0#32 = some (.cbz .W64 false .x0 0xdc#64)) rfl
          (by simp [hne0]; decide)) ?_
      refine step_main 10 (mpscMainAddr + 0x2c#64) { rbClone with x0 := BitVec.ofNat 64 retTid }
        (evalPureWord?_tbnz (BitVec.ofNat 64 retTid)
          (by decide : Arm64.decode 0xb7f80ec0#32 = some (.tbz .W64 true .x0 63 0x1d8#64)) rfl
          (by simp [hbit63]; decide)) ?_
      refine step_main 11 (mpscMainAddr + 0x30#64) { rbClone with x0 := mpscQueueAddr } (by dsimp only [rbClone]; cases rb0; rfl) ?_
      refine step_main 12 (mpscMainAddr + 0x34#64) { rbClone with x0 := mpscQueueAddr, x1 := mpscNodeBAddr } (by dsimp only [rbClone]; cases rb0; rfl) ?_
      refine step_main 13 (mpscMainAddr + 0x38#64) { rbClone with x0 := mpscQueueAddr, x1 := mpscNodeBAddr, x2 := 22#64 } (by dsimp only [rbClone]; cases rb0; rfl) ?_
      refine step_str32_ctx (mpscNodeBAddr + 8#64) 22#32
        iprop(mpscConsumer γ mpscQueueAddr mpscStubAddr ∗ ptsTo32 (mpscStubAddr + 8#64) (.own 1) 0#32 ∗
              ptsTo64 mpscNodeBAddr (.own 1) 0#64 ∗ mainLive) (ctx_code_main γ 14 rfl (by decide))
        (by decide : Arm64.decode 0xb9000822#32 = some (.str .W32 .x2 (.Offset .x1 8#64))) rfl rfl (by ac_rfl) ?_
      refine step_main 15 mpscPushAddr
        { rbClone with x0 := mpscQueueAddr, x1 := mpscNodeBAddr, x2 := 22#64, x30 := mpscMainAddr + 0x40#64 }
        (by dsimp only [rbClone]; cases rb0; rfl) ?_
      let frameB : MpscProp := iprop(mpscConsumer γ mpscQueueAddr mpscStubAddr ∗ ptsTo32 (mpscStubAddr + 8#64) (.own 1) 0#32 ∗ mainLive)
      refine call_push_ctx (γ := γ) (nodeAddr := mpscNodeBAddr) (initNext := 0#64) (mpscMainAddr + 0x40#64) frameB rfl rfl rfl
        ((ent_ac (by dsimp only [frameB]; ac_rfl : _ = iprop(ptsTo32 (mpscNodeBAddr + 8#64) (.own 1) 22#32 ∗
            (exclMonAt mainTid none ∗ ptsTo64 mpscNodeBAddr (.own 1) 0#64 ∗ frameB)))).trans
          ((Iris.BI.sep_mono_left mpscPayload_nodeB).trans (ent_ac (by ac_rfl)))) fun rb1 _ hx0_1 _ => ?_
      refine step_main 16 mpscPopAddr { rb1 with x30 := mpscMainAddr + 0x44#64 } (by cases rb1; rfl) ?_
      refine call_pop_ctx (γ := γ) (headNode := mpscStubAddr) (mpscMainAddr + 0x44#64)
        iprop(ptsTo32 (mpscStubAddr + 8#64) (.own 1) 0#32 ∗ mainLive) hx0_1 rfl rfl fun rb2 _ _ _ hx1_2 => ?_
      refine mpscPayload_elim (fun hn1 => ?_) (fun hn1 => ?_) (fun _ => ptsTo32_excl_rest (mpscStubAddr + 8#64) 42#32 0#32)
      · rw [hn1]; exact (ent_ac (by ac_rfl)).trans (mpsc_main_after_pop1_wp (γ := γ) (n1 := mpscNodeAAddr) (v1 := 20#32) hn1 hx1_2 (Or.inl ⟨rfl, rfl⟩))
      · rw [hn1]; exact (ent_ac (by ac_rfl)).trans (mpsc_main_after_pop1_wp (γ := γ) (n1 := mpscNodeBAddr) (v1 := 22#32) hn1 hx1_2 (Or.inr ⟨rfl, rfl⟩))
    · refine Iris.BI.sep_exists_left.mp.trans (Iris.BI.exists_elim fun err => ?_)
      refine drop_into
        (Q := iprop(⌜err = -EAGAIN ∨ err = -ENOMEM⌝ ∗ mpscPersCtx γ ∗
                    regsOwnAt mainTid { rbClone with x0 := err } ∗ singleThread (.own 1) ∗ mainIoBundle))
        iprop(mpscConsumer γ mpscQueueAddr mpscStubAddr ∗ ptsTo32 (mpscStubAddr + 8#64) (.own 1) 0#32 ∗
              ptsTo64 mpscNodeBAddr (.own 1) 0#64 ∗ ptsTo32 (mpscNodeBAddr + 8#64) (.own 1) 0#32 ∗ exclMonAt mainTid none)
        (pure_elim_sep_l fun herr => ?_) (by dsimp only [parentRes]; ac_rfl)
      refine step_main 9 (mpscMainAddr + 0x28#64) { rbClone with x0 := err }
        (evalPureWord?_cbz err (by decide : Arm64.decode 0xb40006e0#32 = some (.cbz .W64 false .x0 0xdc#64)) rfl (by rcases herr with rfl | rfl <;> decide)) ?_
      refine step_main 10 mpscFailAddr { rbClone with x0 := err }
        (evalPureWord?_tbnz err (by decide : Arm64.decode 0xb7f80ec0#32 = some (.tbz .W64 true .x0 63 0x1d8#64)) rfl (by rcases herr with rfl | rfl <;> decide)) ?_
      exact (Iris.BI.sep_mono_left (ctx_code_fail γ)).trans mpsc_fail_wp

/-! ## 4. Initial Fragment, Memory Carving, and Closed Adequacy -/

private noncomputable def mpscInitTail : MachineFrag :=
  op (fragBrk mpscInitState.brkStart mpscInitState.brk) (op (fragPhysMem mpscInitState.physMemAvail)
   (op (fragFdCredit (freeDynamicFds mpscInitState.fs)) (op (fragVaSlotsAt .gib64 (freeVaSlotsAt .gib64 mpscInitState.mem))
    (op (fragSigActions mpscInitState.sigActions) (op (fragSigAltStack mpscInitState.sigAltStack)
     (op (fragSigMask mpscInitState.sigMask) (op (fragSigPending mpscInitState.sigPending)
      (op (fragStdout (ProcessOutcome.traceStreamBytes .stdout mpscInitState.trace))
       (op (fragStderr (ProcessOutcome.traceStreamBytes .stderr mpscInitState.trace))
        (op (fragFsEntries (.own 1) mpscInitState.fs.entries) (memPoolFrag mpscInitState.mem (fun _ => true))))))))))))

private noncomputable def mpscInitFrag : MachineFrag :=
  op (fragCpuProfile mpscInitState.cpu)
    (op (fragRegs (MachineRegs.ofState mpscInitState)) (op (fragTpidr .discard mpscInitState.tpidrEl0) mpscInitTail))

private theorem mpscInitState_userVaMapped : UserVaMapped mpscInitState.mem := fun a hperm => by
  simp only [mpscInitState, Mem.ofFn, Mem.perm, mpscInitPerm, USER_VA_LIMIT] at hperm ⊢
  by_cases h1 : 0x1000 ≤ a.toNat ∧ a.toNat < 0x1800
  · omega
  · by_cases h2 : 0x2000 ≤ a.toNat ∧ a.toNat < 0x2040 <;> first | omega | simp [h1, h2] at hperm

private theorem mpscInitFrag_fields :
    mpscInitFrag.exclMon = some (.excl ⟨none⟩) ∧
    mpscInitFrag.tpidr = some (.discard, Iris.toAgree ⟨mpscInitState.tpidrEl0⟩) := by
  simp only [mpscInitFrag, mpscInitTail, fragCpuProfile, fragCpuBitsCore, fragRegs, fragRegsCore,
    fragTpidr, fragBrk, fragPhysMem, fragFdCredit, fragVaSlotsAt, fragSigActions, fragSigAltStack,
    fragSigMask, fragSigPending, fragStdout, fragStderr, fragFsEntries, memPoolFrag]
  exact ⟨rfl, rfl⟩

private theorem mpscInitFrag_mtRel :
    MtMachineRelProp (GhostMtState.ofSingle mpscInitState) (atTid mainTid mpscInitFrag) := by
  rw [mtMachineRelProp_ofSingle_iff]
  have hbase := (machineRelProp_iff_linux mpscInitState (stateBaseFrag mpscInitState)).1
    (machineRelProp_stateBaseFrag mpscInitState)
  rw [show stateBaseFrag mpscInitState = op (fragRegs (MachineRegs.ofState mpscInitState))
      (op (fragTpidr (.own 1) mpscInitState.tpidrEl0) mpscInitTail) from rfl] at hbase
  have hrel : MachineRelProp mpscInitState mpscInitFrag := by
    rw [machineRelProp_iff_linux]
    refine ⟨hbase.1,
      by rw [mpscInitFrag_fields.2]; exact ⟨trivial, rfl⟩,
      hbase.2.2.1, hbase.2.2.2.1, ?_⟩
    have hl : toLinux mpscInitFrag =
        toLinux (op (fragRegs (MachineRegs.ofState mpscInitState))
          (op (fragTpidr (.own 1) mpscInitState.tpidrEl0) mpscInitTail)) := by
      have hcpu0 : toLinux (fragCpuProfile mpscInitState.cpu) = {} := rfl
      calc toLinux mpscInitFrag
        _ = toLinux (fragCpuProfile mpscInitState.cpu) •
              toLinux (op (fragRegs (MachineRegs.ofState mpscInitState))
                (op (fragTpidr .discard mpscInitState.tpidrEl0) mpscInitTail)) := rfl
        _ = toLinux (op (fragRegs (MachineRegs.ofState mpscInitState))
              (op (fragTpidr .discard mpscInitState.tpidrEl0) mpscInitTail)) := by
              rw [hcpu0]; exact Iris.UORA.unit_left_id
        _ = _ := by simp [toLinux_fragRegs, toLinux_fragTpidr]
    rw [hl]; exact hbase.2.2.2.2
  have hhw_valid : ✓ mpscInitFrag.hwMon := by
    have hhw0 : mpscInitFrag.hwMon =
        { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none,
          cpuBits := some (Iris.toAgree ⟨cpuProfileToBits mpscInitState.cpu⟩) } := rfl
    rw [hhw0]; exact ⟨trivial, trivial, trivial, Iris.Agree.toAgree_valid⟩
  exact ⟨hrel, by rw [mpscInitFrag_fields.1]; trivial, hhw_valid⟩

private def geDom (lo : Nat) : BitVec 64 → Bool := fun a => decide (lo ≤ a.toNat)

private theorem rangeDom_bounds {base a : BitVec 64} {len : Nat}
    (hwrap : base.toNat + len < 2 ^ 64) (h : rangeDom base len a = true) :
    base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len := by
  simp only [rangeDom, rangeDomCore, decide_eq_true_eq, BitVec.toNat_sub] at h
  have := a.isLt; have := base.isLt; omega

private theorem pool_tail_ge {lo : Nat} {addr : BitVec 64} {len : Nat}
    (hle : lo ≤ addr.toNat) (hwrap : addr.toNat + len < 2 ^ 64) :
    ownMtFrag (Extra := MpscExExtra) (atTid mainTid (memPoolFrag mpscInitState.mem
        (fun a => geDom lo a && !rangeDom addr len a))) ⊢
      ownMtFrag (atTid mainTid (memPoolFrag mpscInitState.mem (geDom (addr.toNat + len)))) := by
  rw [memPoolFrag_carve mpscInitState.mem (sub := geDom (addr.toNat + len)) (fun a h => by
    simp only [geDom, decide_eq_true_eq] at h
    have hf : rangeDom addr len a = false := by
      cases hr : rangeDom addr len a with
      | false => rfl
      | true => have := rangeDom_bounds hwrap hr; omega
    simp [geDom, hf]; omega), atTid_op, ownMtFrag_op]
  exact Iris.BI.sep_elim_left

private theorem lookup_skip_seg {b0 a : BitVec 64} {ws0 : List (BitVec 32)}
    {rest : List (BitVec 64 × List (BitVec 8))} (hlo : b0.toNat + 4 * ws0.length ≤ a.toNat) :
    mpscLookupCodeSeg ((b0, wordsToBytes ws0) :: rest) a = mpscLookupCodeSeg rest a := by
  rw [mpscLookupCodeSeg]; split
  · next hlt => have := wordsToBytes_length ws0; have := a.isLt; have := b0.isLt; simp only [BitVec.toNat_sub] at hlt; omega
  · rfl

private theorem lookup_skip_base {b0 base : BitVec 64} {ws0 : List (BitVec 32)}
    {rest : List (BitVec 64 × List (BitVec 8))} {i : Nat}
    (hlo : b0.toNat + 4 * ws0.length ≤ base.toNat) (hhi : base.toNat + i < 2 ^ 64) :
    mpscLookupCodeSeg ((b0, wordsToBytes ws0) :: rest) (base + BitVec.ofNat 64 i) =
      mpscLookupCodeSeg rest (base + BitVec.ofNat 64 i) :=
  lookup_skip_seg (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

private theorem lookup_hit_words {base : BitVec 64} {ws : List (BitVec 32)}
    {rest : List (BitVec 64 × List (BitVec 8))} {i : Nat}
    (hi : i < (wordsToBytes ws).length) (hwrap : 4 * ws.length < 2 ^ 64 := by decide) :
    mpscLookupCodeSeg ((base, wordsToBytes ws) :: rest) (base + BitVec.ofNat 64 i) =
      some ((wordsToBytes ws)[i]'hi) := by
  have hlen : (wordsToBytes ws).length < 2 ^ 64 := by rw [wordsToBytes_length]; exact hwrap
  have hsub : (base + BitVec.ofNat 64 i - base).toNat = i := by
    have := base.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold mpscLookupCodeSeg; split
  · simp [hsub]
  · next hlt => exact absurd (by omega) hlt

private theorem carve_seg {lo : Nat} (addr : BitVec 64) (ws : List (BitVec 32))
    (hlookup : ∀ (i : Nat) (hi : i < (wordsToBytes ws).length), addr.toNat + i < 2 ^ 64 →
      mpscLookupCodeSeg mpscCodeSegs (addr + BitVec.ofNat 64 i) = some ((wordsToBytes ws)[i]'hi))
    (hle : lo ≤ addr.toNat := by decide) (hlo : 0x1000 ≤ addr.toNat := by decide)
    (hhi : addr.toNat + 4 * ws.length ≤ 0x1800 := by decide) :
    ownMtFrag (Extra := MpscExExtra) (atTid mainTid (memPoolFrag mpscInitState.mem (geDom lo))) ⊢
      iprop(codeWords addr ws ∗
            ownMtFrag (atTid mainTid (memPoolFrag mpscInitState.mem (geDom (addr.toNat + 4 * ws.length))))) := by
  rw [memPoolFrag_carve mpscInitState.mem (sub := rangeDom addr (4 * ws.length)) (fun a ha => by
    have := rangeDom_bounds (by omega) ha; simp [geDom]; omega)]
  have hrxEq : memPoolFrag mpscInitState.mem (rangeDom addr (4 * ws.length)) =
      op (fragCodeAt addr (wordsToBytes ws)) (fragPtsTo addr .discard (wordsToBytes ws)) := by
    rw [← wordsToBytes_length ws]
    refine memPoolFrag_range_rx mpscInitState.mem addr (wordsToBytes ws)
      (by rw [wordsToBytes_length]; omega) fun i hi => ?_
    have hiLen : i < 4 * ws.length := by simpa [wordsToBytes_length] using hi
    have hadd : (addr + BitVec.ofNat 64 i).toNat = addr.toNat + i := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hrx : 0x1000 ≤ addr.toNat + i ∧ addr.toNat + i < 0x1800 := by omega
    exact ⟨by simp only [mpscInitState, Mem.ofFn, Mem.perm, mpscInitPerm, hadd, hrx]; rfl,
      by simp only [mpscInitState, Mem.ofFn, Mem.isLazyFree, mpscInitPerm, hadd, hrx]; rfl,
      by simp only [mpscInitState, Mem.ofFn, Mem.read8, mpscInitBytes, hlookup i hi (by omega)]; rfl⟩
  rw [hrxEq, atTid_op, atTid_op, ownMtFrag_op, ownMtFrag_op]
  exact Iris.BI.sep_mono
    (Iris.BI.entails_trans Iris.BI.sep_elim_left (codeWords_of_frag addr ws (by omega)))
    (pool_tail_ge hle (by omega))

private theorem carve_rw0 {lo : Nat} (addr : BitVec 64)
    (hle : lo ≤ addr.toNat := by decide) (hlo : 0x2000 ≤ addr.toNat := by decide)
    (hhi : addr.toNat + 4 ≤ 0x2040 := by decide) :
    ownMtFrag (Extra := MpscExExtra) (atTid mainTid (memPoolFrag mpscInitState.mem (geDom lo))) ⊢
      iprop(ptsTo32 addr (.own 1) 0#32 ∗
            ownMtFrag (atTid mainTid (memPoolFrag mpscInitState.mem (geDom (addr.toNat + 4))))) := by
  rw [memPoolFrag_carve mpscInitState.mem (sub := rangeDom addr 4) (fun a ha => by
    have := rangeDom_bounds (by omega) ha; simp [geDom]; omega)]
  have hrwEq : memPoolFrag mpscInitState.mem (rangeDom addr 4) = fragPtsTo addr (.own 1) (leBytes32 0#32) := by
    rw [← leBytes32_length 0#32]
    refine memPoolFrag_range_rw mpscInitState.mem addr (leBytes32 0#32) (by rw [leBytes32_length]; decide) fun i hi => ?_
    have hi4 : i < 4 := by rw [leBytes32_length] at hi; exact hi
    have hbyte : (leBytes32 0#32)[i]'hi = 0#8 := by rcases i with _ | _ | _ | _ | _ <;> first | rfl | omega
    have ha : (addr + BitVec.ofNat 64 i).toNat = addr.toNat + i := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hnot1 : ¬ (0x1000 ≤ addr.toNat + i ∧ addr.toNat + i < 0x1800) := by omega
    have h2 : 0x2000 ≤ addr.toNat + i ∧ addr.toNat + i < 0x2040 := by omega
    have hge : 0x2000 ≤ (addr + BitVec.ofNat 64 i).toNat := by omega
    have hnot : mpscLookupCodeSeg mpscCodeSegs (addr + BitVec.ofNat 64 i) = none := by
      simp only [mpscCodeSegs]
      repeat' rw [lookup_skip_seg (Nat.le_trans (by decide : _ ≤ 0x2000) hge)]
      rfl
    exact ⟨by simp only [mpscInitState, Mem.ofFn, Mem.perm, mpscInitPerm, ha, hnot1, h2, ↓reduceIte]; rfl,
      by simp only [mpscInitState, Mem.ofFn, Mem.isLazyFree, mpscInitPerm, ha, hnot1, h2, ↓reduceIte]; rfl,
      by rw [hbyte]; simp only [mpscInitState, Mem.ofFn, Mem.read8, mpscInitBytes, hnot]; rfl⟩
  rw [hrwEq, atTid_op, ownMtFrag_op, ← ptsTo32_eq_atTid mainTid]
  exact Iris.BI.sep_mono_right (pool_tail_ge hle (by omega))

private theorem carve_rw64_0 {lo : Nat} (addr : BitVec 64)
    (hle : lo ≤ addr.toNat := by decide) (hlo : 0x2000 ≤ addr.toNat := by decide)
    (hhi : addr.toNat + 8 ≤ 0x2040 := by decide) :
    ownMtFrag (Extra := MpscExExtra) (atTid mainTid (memPoolFrag mpscInitState.mem (geDom lo))) ⊢
      iprop(ptsTo64 addr (.own 1) 0#64 ∗
            ownMtFrag (atTid mainTid (memPoolFrag mpscInitState.mem (geDom (addr.toNat + 8))))) := by
  have hadd4 : (addr + 4#64).toNat = addr.toNat + 4 := by
    simp only [BitVec.toNat_add]; change (addr.toNat + 4) % 2 ^ 64 = addr.toNat + 4; omega
  refine Iris.BI.entails_trans (carve_rw0 addr hle hlo (by omega)) ?_
  refine Iris.BI.entails_trans (Iris.BI.sep_mono_right (carve_rw0 (addr + 4#64) (by omega) (by omega) (by omega))) ?_
  rw [show (addr + 4#64).toNat + 4 = addr.toNat + 8 by omega]
  exact Iris.BI.entails_trans (.of_eq (by ac_rfl)) (Iris.BI.sep_mono_left (ptsTo64_of_ptsTo32 addr (.own 1) 0#64))

private theorem carve_node {lo : Nat} (addr : BitVec 64)
    (hle : lo ≤ addr.toNat := by decide) (hlo : 0x2000 ≤ addr.toNat := by decide)
    (hhi : addr.toNat + 12 ≤ 0x2040 := by decide) :
    ownMtFrag (Extra := MpscExExtra) (atTid mainTid (memPoolFrag mpscInitState.mem (geDom lo))) ⊢
      iprop((ptsTo64 addr (.own 1) 0#64 ∗ ptsTo32 (addr + 8#64) (.own 1) 0#32) ∗
            ownMtFrag (atTid mainTid (memPoolFrag mpscInitState.mem (geDom (addr.toNat + 12))))) := by
  have hadd8 : (addr + 8#64).toNat = addr.toNat + 8 := by
    simp only [BitVec.toNat_add]; change (addr.toNat + 8) % 2 ^ 64 = addr.toNat + 8; omega
  refine Iris.BI.entails_trans (carve_rw64_0 addr hle hlo (by omega)) ?_
  refine Iris.BI.entails_trans (Iris.BI.sep_mono_right (carve_rw0 (addr + 8#64) (by omega) (by omega) (by omega))) ?_
  rw [show (addr + 8#64).toNat + 4 = addr.toNat + 12 by omega]; exact .of_eq (by ac_rfl)

private theorem mpsc_memPool_carve :
    ownMtFrag (Extra := MpscExExtra) (atTid mainTid (memPoolFrag mpscInitState.mem (fun _ => true))) ⊢
      iprop(mpscCodeBundle ∗ ptsTo64 mpscQueueAddr (.own 1) 0#64 ∗
            ptsTo64 (mpscQueueAddr + 8#64) (.own 1) 0#64 ∗
            ptsTo64 mpscStubAddr (.own 1) 0#64 ∗ mpscInitNodeMem) := by
  rw [show (fun _ : BitVec 64 => true) = geDom 0 by funext a; simp [geDom]]
  have hflat : ownMtFrag (Extra := MpscExExtra) (atTid mainTid (memPoolFrag mpscInitState.mem (geDom 0))) ⊢
      iprop(codeWords mpscMainAddr mpscMainWords ∗ codeWords mpscWorkerAddr mpscWorkerWords ∗
            codeWords mpscFailAddr mpscFailWords ∗ codeWords mpscPushAddr mpscPushWords ∗
            codeWords mpscTryPopAddr mpscTryPopWords ∗ codeWords mpscPopAddr mpscPopWords ∗
            ptsTo64 mpscQueueAddr (.own 1) 0#64 ∗ ptsTo64 (mpscQueueAddr + 8#64) (.own 1) 0#64 ∗
            (ptsTo64 mpscStubAddr (.own 1) 0#64 ∗ ptsTo32 (mpscStubAddr + 8#64) (.own 1) 0#32) ∗
            (ptsTo64 mpscNodeAAddr (.own 1) 0#64 ∗ ptsTo32 (mpscNodeAAddr + 8#64) (.own 1) 0#32) ∗
            (ptsTo64 mpscNodeBAddr (.own 1) 0#64 ∗ ptsTo32 (mpscNodeBAddr + 8#64) (.own 1) 0#32)) := by
    refine Iris.BI.entails_trans (carve_seg mpscMainAddr mpscMainWords fun _ hi _ => by simp only [mpscCodeSegs]; exact lookup_hit_words hi) (Iris.BI.sep_mono_right ?_)
    refine Iris.BI.entails_trans (carve_seg mpscWorkerAddr mpscWorkerWords fun _ hi hlt => by simp only [mpscCodeSegs]; rw [lookup_skip_base (by decide) hlt]; exact lookup_hit_words hi) (Iris.BI.sep_mono_right ?_)
    refine Iris.BI.entails_trans (carve_seg mpscFailAddr mpscFailWords fun _ hi hlt => by simp only [mpscCodeSegs]; rw [lookup_skip_base (by decide) hlt, lookup_skip_base (by decide) hlt]; exact lookup_hit_words hi) (Iris.BI.sep_mono_right ?_)
    refine Iris.BI.entails_trans (carve_seg mpscPushAddr mpscPushWords fun _ hi hlt => by simp only [mpscCodeSegs]; rw [lookup_skip_base (by decide) hlt, lookup_skip_base (by decide) hlt, lookup_skip_base (by decide) hlt]; exact lookup_hit_words hi) (Iris.BI.sep_mono_right ?_)
    refine Iris.BI.entails_trans (carve_seg mpscTryPopAddr mpscTryPopWords fun _ hi hlt => by simp only [mpscCodeSegs]; rw [lookup_skip_base (by decide) hlt, lookup_skip_base (by decide) hlt, lookup_skip_base (by decide) hlt, lookup_skip_base (by decide) hlt]; exact lookup_hit_words hi) (Iris.BI.sep_mono_right ?_)
    refine Iris.BI.entails_trans (carve_seg mpscPopAddr mpscPopWords fun _ hi hlt => by simp only [mpscCodeSegs]; rw [lookup_skip_base (by decide) hlt, lookup_skip_base (by decide) hlt, lookup_skip_base (by decide) hlt, lookup_skip_base (by decide) hlt, lookup_skip_base (by decide) hlt]; exact lookup_hit_words hi) (Iris.BI.sep_mono_right ?_)
    refine Iris.BI.entails_trans (carve_rw64_0 mpscQueueAddr) (Iris.BI.sep_mono_right ?_)
    refine Iris.BI.entails_trans (carve_rw64_0 (mpscQueueAddr + 8#64)) (Iris.BI.sep_mono_right ?_)
    refine Iris.BI.entails_trans (carve_node mpscStubAddr) (Iris.BI.sep_mono_right ?_)
    refine Iris.BI.entails_trans (carve_node mpscNodeAAddr) (Iris.BI.sep_mono_right ?_)
    exact Iris.BI.entails_trans (carve_node mpscNodeBAddr) Iris.BI.sep_elim_left
  exact hflat.trans (.of_eq (by unfold mpscCodeBundle mpscInitNodeMem; ac_rfl))

private theorem mpscInitFrag_split :
    ownMtFrag (Extra := MpscExExtra) (atTid mainTid mpscInitFrag) ⊢
      iprop(mtCpuLse ∗ regsOwnAt mainTid (MachineRegs.ofState mpscInitState) ∗ mainThreadMeta ∗ mainIoBundle ∗
            ownMtFrag (atTid mainTid (memPoolFrag mpscInitState.mem (fun _ => true)))) := by
  unfold mpscInitFrag mpscInitTail
  simp only [atTid_op, ownMtFrag_op, ← mtCpuProfileOwn_eq, ← regsOwnAt_eq, ← tpidrOwnAt_eq]
  refine Iris.BI.entails_trans (Iris.BI.sep_mono_left (mtCpuLse_of_profile (c := mpscInitState.cpu) rfl)) ?_
  unfold mainThreadMeta mainIoBundle
  exact ent_drop iprop(ownMtFrag (atTid mainTid (fragBrk mpscInitState.brkStart mpscInitState.brk)) ∗
    ownMtFrag (atTid mainTid (fragPhysMem mpscInitState.physMemAvail)) ∗
    ownMtFrag (atTid mainTid (fragFdCredit (freeDynamicFds mpscInitState.fs))) ∗
    ownMtFrag (atTid mainTid (fragVaSlotsAt .gib64 (freeVaSlotsAt .gib64 mpscInitState.mem))) ∗
    ownMtFrag (atTid mainTid (fragSigActions mpscInitState.sigActions)) ∗
    ownMtFrag (atTid mainTid (fragSigPending mpscInitState.sigPending))) (by ac_rfl)

private theorem mpsc_program_wp :
    iprop(singleThread (.own 1) ∗ ownMtFrag (atTid mainTid mpscInitFrag) ∗
          erasedTrace ∗ exclMonAt mainTid none) ⊢
      |={⊤, ⊤}=> wpGen (Extra := MpscExExtra) Program.pureMem mpscExitSpec mainTid ⊤ mpscInitState.pc := by
  refine Iris.BI.entails_trans ?_ Iris.fupd_intro
  rw [wpGen_eq]; change _ ⊢ wpM mainTid mpscMainAddr
  let rb0 := MachineRegs.ofState mpscInitState
  let rest := iprop(mtCpuLse (Extra := MpscExExtra) ∗ regsOwnAt mainTid rb0 ∗ exclMonAt mainTid none ∗
                    mainThreadMeta ∗ singleThread (.own 1) ∗ mainIoBundle ∗ erasedTrace)
  refine Iris.BI.entails_trans ?_ (mpsc_main_wp (rb0 := rb0))
  refine ((Iris.BI.sep_mono_right (Iris.BI.sep_mono_left mpscInitFrag_split)).trans
    (.of_eq (by dsimp only [rest, rb0]; ac_rfl : _ =
      iprop(ownMtFrag (atTid mainTid (memPoolFrag mpscInitState.mem (fun _ => true))) ∗ rest)))).trans ?_
  exact (Iris.BI.sep_mono_left mpsc_memPool_carve).trans
    (by unfold mpscPreCtx; dsimp only [rest]; exact .of_eq (by ac_rfl))

private theorem mpscInitFrag_hwMonRel :
    MtHwMonRel .conc (GhostMtState.ofSingle mpscInitState) (atTid mainTid mpscInitFrag) := by
  have hhw0 : mpscInitFrag.hwMon =
      { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none,
        cpuBits := some (Iris.toAgree ⟨cpuProfileToBits mpscInitState.cpu⟩) } := rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [mtExclMonAddrUnknownOnly_atTid_iff, hhw0]; trivial
  · intro t _ _; dsimp only [atTid, toThreadCpu]; split <;> trivial
  · intro t; dsimp only [atTid, toThreadCpu]; split <;> trivial
  · intro t ⟨_, hc⟩; dsimp only [atTid, toThreadCpu] at hc; split at hc <;> cases hc
  · intro ag hag; simp [atTid, hhw0] at hag
  · intro ag hag; simp [atTid, hhw0] at hag
  · intro ag hag; simp only [atTid, hhw0, Option.some.injEq] at hag; exact hag.symm

public section

/-- Closed end-to-end multi-threaded adequacy for the 2-thread lock-free Vyukov MPSC queue program
under `Program.pureMem`: every reachable state either still has a valid next step or cleanly
terminates (`signal = none`, empty `stdout`/`stderr`) with exit code `42` when `SYS_clone`
spawned the worker or `11` (`EAGAIN`) when `SYS_clone` failed. -/
theorem mpscQueue_example_adequacy :
    ∀ ms' tr, MtStepsTrace Program.pureMem (MtState.ofSingle mpscInitState) ms' tr →
      (∃ o, ProcessTerminated ms' o ∧ mpscExitSpec ms' o tr) ∨
      (ms'.procStatus = .Running ∧ ∃ ms'', MtStepU Program.pureMem ms' ms'') :=
  mt_wpGen_adequacy_outcome_erased_excl (Extra := MpscExExtra) (prog := Program.pureMem)
    (Φ_exit := mpscExitSpec) (s0 := mpscInitState) (f0 := atTid mainTid mpscInitFrag)
    rfl mpscInitState_userVaMapped ⟨by decide, by decide, rfl⟩ mpscInitFrag_mtRel
    (by rw [mtTpidrDiscardOnly_atTid_iff, mpscInitFrag_fields.2]; simp [TpidrDiscardOnly])
    (mtDitRel_atTid _ _ _) mpsc_program_wp
    (by rw [mtExclMonUnknownOnly_atTid_iff, mpscInitFrag_fields.1]; exact exclMonUnknownOnly_unknown)
    (hhw := mpscInitFrag_hwMonRel)

/-- Closed `ProcessPartialRunsTo` corollary for the 2-thread lock-free Vyukov MPSC queue program
under `Program.pureMem`, via `MtAdequacyUnified.mt_wp_adequacy_processPartialRunsTo_erased_excl`. -/
theorem mpscQueue_example_partialRunsTo :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle mpscInitState)
      mpscOutcomePost (fun _ => False) (fun _ _ => True) := by
  refine mt_wp_adequacy_processPartialRunsTo_erased_excl (Extra := MpscExExtra)
    (prog := Program.pureMem) (post := mpscOutcomePost) (oom := fun _ => False)
    (tracePost := fun _ _ => True) (s0 := mpscInitState) (f0 := atTid mainTid mpscInitFrag)
    rfl mpscInitState_userVaMapped ⟨by decide, by decide, rfl⟩ mpscInitFrag_mtRel
    (by rw [mtTpidrDiscardOnly_atTid_iff, mpscInitFrag_fields.2]; simp [TpidrDiscardOnly])
    (mtDitRel_atTid _ _ _) ?_
    (by rw [mtExclMonUnknownOnly_atTid_iff, mpscInitFrag_fields.1]; exact exclMonUnknownOnly_unknown)
    (hhw := mpscInitFrag_hwMonRel)
  refine Iris.BI.entails_trans mpsc_program_wp (Iris.fupd_mono ?_)
  rw [wpGen_eq, wpGen_eq]
  refine wpStop_mono (fun _ _ h => by
    rcases h with ⟨_, hterm, out, rfl, hsig, hout, herr, hcode⟩
    exact ⟨.exited out, hterm, ⟨hsig, hout, herr, hcode⟩, trivial⟩) _ _ _

end

end ProofLib.Arm64.Concurrent.Lib
