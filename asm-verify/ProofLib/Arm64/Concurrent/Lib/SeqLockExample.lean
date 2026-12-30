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
public import ProofLib.Arm64.Concurrent.Lib.SeqLock
public import ProofLib.Arm64.Concurrent.Lib.Steps
import ProofLib.Arm64.Concurrent.Lib.Ghost
import ProofLib.Arm64.Concurrent.Lib.SpinLock
import ProofLib.Arm64.Concurrent.Lib.SyscallSteps
import ProofLib.Arm64.Core.Model
import ProofLib.Arm64.Core.MtAdequacyUnified

/-!
# End-to-End Multi-Threaded `SeqLock` Verification Example

Closed 2-thread AArch64 machine-code program under `Program.pureMem` with real `SYS_clone`
multi-threading exercising `ProofLib.Arm64.Concurrent.Lib.SeqLock` (`seqLock_new`, `seqLock_write`,
`seqLock_read`) with zero locks or atomic RMWs on the reader path.

- Shared SeqLock at `seqLockAddr` (`0x2000`, 3 words: `seq`, `v0`, `v1`) with persistent invariant
  `P v0 v1 := ⌜v0 + v1 = 42#32⌝`.
- Main (`tid = 1`) initializes `(10, 32)` via `seqLock_new`, spawns writer (`tid = 2`) via
  `SYS_clone` (on `-EAGAIN`/`-ENOMEM`, exits `11`), concurrently calls lock-free `seqLock_read`,
  adds `w0 := w0 + w1`, and exits via `SYS_exit_group(42)`.
- Writer (`tid = 2`) concurrently publishes `(15, 27)` and `(20, 22)` via `seqLock_write`, then
  exits via `SYS_exit(0)`.
- Exported theorems: `seqLock_example_adequacy` and `seqLock_example_partialRunsTo`.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Concurrent.Lib

open _root_.Arm64 _root_.Arm64.Process AsmCore AsmCore.Process
open AtomSep AtomSep.MtIris Iris Iris.BI Iris.ORA

/-! ## 1. Address Layout, Machine Code, Initial State, and Exit Specification -/

public section

@[expose] def seqLockMainAddr   : BitVec 64 := 0x1000#64
@[expose] def seqLockWriterAddr : BitVec 64 := 0x1100#64
@[expose] def seqLockFailAddr   : BitVec 64 := 0x1200#64
@[expose] def seqLockNewAddr    : BitVec 64 := 0x1300#64
@[expose] def seqLockWriteAddr  : BitVec 64 := 0x1400#64
@[expose] def seqLockReadAddr   : BitVec 64 := 0x1500#64
@[expose] def seqLockAddr       : BitVec 64 := 0x2000#64

/-- Main thread (`0x1000`): init SeqLock `(10, 32)` via `seqLockNewAddr`, `SYS_clone` writer
(child `cbz -> seqLockWriterAddr`, error `tbnz #63 -> seqLockFailAddr`), optimistic lock-free
`seqLockReadAddr`, `add w0, w0, w1`, `SYS_exit_group(w0)`. -/
@[expose] def seqLockMainWords : List (BitVec 32) :=
  [ 0xd2840000#32, 0x52800141#32, 0x52800402#32, 0x940000bd#32
  , 0xd281e000#32, 0xf2a00020#32, 0xd2800001#32, 0xd2801b88#32
  , 0xd4000001#32, 0xb40006e0#32, 0xb7f80ec0#32, 0xd2840000#32
  , 0x94000134#32, 0x0b010000#32, 0xd2800bc8#32, 0xd4000001#32
  ]

/-- Writer thread (`0x1100`): two `seqLockWriteAddr` updates `(15, 27)` and `(20, 22)`, then
`SYS_exit(0)`. -/
@[expose] def seqLockWriterWords : List (BitVec 32) :=
  [ 0xd2840000#32, 0x528001e1#32, 0x52800362#32, 0x940000bd#32
  , 0x52800281#32, 0x528002c2#32, 0x940000ba#32, 0xd2800000#32
  , 0xd2800ba8#32, 0xd4000001#32
  ]

/-- Clone-failure exit stub at `seqLockFailAddr` (`0x1200`): `SYS_exit_group(11)`. -/
@[expose] def seqLockFailWords : List (BitVec 32) :=
  [ 0xd2800160#32, 0xd2800bc8#32, 0xd4000001#32 ]

@[expose] def seqLockCodeSegs : List (BitVec 64 × List (BitVec 8)) :=
  [ (seqLockMainAddr, wordsToBytes seqLockMainWords)
  , (seqLockWriterAddr, wordsToBytes seqLockWriterWords)
  , (seqLockFailAddr, wordsToBytes seqLockFailWords)
  , (seqLockNewAddr, wordsToBytes seqLockNewWords)
  , (seqLockWriteAddr, wordsToBytes seqLockWriteWords)
  , (seqLockReadAddr, wordsToBytes seqLockReadWords)
  ]

@[expose] def seqLockLookupCodeSeg :
    List (BitVec 64 × List (BitVec 8)) → BitVec 64 → Option (BitVec 8)
  | [], _ => none
  | (base, bs) :: rest, a =>
      if h : (a - base).toNat < bs.length then some (bs[(a - base).toNat]'h)
      else seqLockLookupCodeSeg rest a

@[expose] def seqLockInitPerm (a : BitVec 64) : Option Perm :=
  if 0x1000 ≤ a.toNat ∧ a.toNat < 0x1800 then some Perm.rx
  else if 0x2000 ≤ a.toNat ∧ a.toNat < 0x200c then some Perm.rw
  else none

@[expose] def seqLockInitBytes (a : BitVec 64) : BitVec 8 :=
  (seqLockLookupCodeSeg seqLockCodeSegs a).getD 0#8

@[expose] def seqLockInitFds (fd : BitVec 64) : Option FdEntry :=
  if fd == 0#64 then some { accMode := .rdonly, kind := .stdio }
  else if fd == 1#64 || fd == 2#64 then some { accMode := .wronly, kind := .stdio }
  else none

@[expose] def seqLockInitState : Arm64.State :=
  { sp := 0x4000#64
  , pc := seqLockMainAddr
  , mem := Mem.ofFn seqLockInitBytes seqLockInitPerm
  , os := { fs := AsmCore.Process.initFsState {} }
  }

/-- Process exit postcondition for the SeqLock example:
clean exit (`signal = none`, empty `stdout`/`stderr`), exit code `42` when `SYS_clone` spawned the
writer or `11` (`EAGAIN`) when `SYS_clone` failed. -/
@[expose] def seqLockExitSpec (_ms' : MtState) (term : TermOutcome) (_tr : List Arm64.Effect) : Prop :=
  ∃ out,
    term = .exited out ∧
    out.signal = none ∧
    out.stdout = [] ∧
    out.stderr = [] ∧
    (out.exitCode = 42#64 ∨ out.exitCode = 11#64)

@[expose] def seqLockOutcomePost (out : ProcessOutcome) : Prop :=
  out.signal = none ∧
  out.stdout = [] ∧
  out.stderr = [] ∧
  (out.exitCode = 42#64 ∨ out.exitCode = 11#64)

end

/-! ## 2. Ghost Camera, BI Helpers, Resource Bundles, and Stepping Combinators -/

private abbrev SeqLockExExtra : Nat → Iris.GFunctor :=
  consExtra SeqLockGhostUR emptyExtra

private abbrev SeqLockProp := MtIPropFor SeqLockExExtra

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Associative (BIBase.sep (PROP := MtIPropFor Extra)) where
  assoc _ _ _ := Iris.BI.sep_assoc.to_eq

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Commutative (BIBase.sep (PROP := MtIPropFor Extra)) where
  comm _ _ := Iris.BI.sep_comm.to_eq

private theorem ent_drop {P Q : SeqLockProp} (D : SeqLockProp) (h : P = iprop(Q ∗ D)) : P ⊢ Q :=
  h ▸ Iris.BI.sep_elim_left

private theorem ent_wand {P Q R : SeqLockProp} (h : iprop(P ∗ Q) ⊢ R) : P ⊢ iprop(Q -∗ R) :=
  Iris.BI.wand_intro_left (by rw [show iprop(Q ∗ P) = iprop(P ∗ Q) by ac_rfl]; exact h)

private theorem sep_dup_l {P Q : SeqLockProp} [Persistent P] : iprop(P ∗ Q) ⊢ iprop(P ∗ P ∗ Q) :=
  Iris.BI.entails_trans (Iris.BI.sep_mono_left Iris.BI.persistent_sep_dup.1) (.of_eq (by ac_rfl))

private theorem sep_dup_apply {P Q R : SeqLockProp} [Persistent P] (h : P ⊢ R) :
    iprop(P ∗ Q) ⊢ iprop(R ∗ P ∗ Q) :=
  Iris.BI.entails_trans sep_dup_l (Iris.BI.sep_mono_left h)

private theorem sep_dup2 {P Q R1 R2 : SeqLockProp} [Persistent P] (h1 : P ⊢ R1) (h2 : P ⊢ R2) :
    iprop(P ∗ Q) ⊢ iprop(R1 ∗ R2 ∗ P ∗ Q) :=
  Iris.BI.entails_trans (sep_dup_apply h1) (Iris.BI.sep_mono_right (sep_dup_apply h2))

private theorem sep_dup_drop2 {P Q R1 R2 : SeqLockProp} [Persistent P] (h1 : P ⊢ R1) (h2 : P ⊢ R2) :
    iprop(P ∗ Q) ⊢ iprop(R1 ∗ R2 ∗ Q) :=
  Iris.BI.entails_trans (sep_dup_apply h1) (Iris.BI.sep_mono_right (Iris.BI.sep_mono_left h2))

private theorem sep_pure_l {φ : Prop} {P Q : SeqLockProp} (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  Iris.BI.entails_trans (Iris.BI.and_intro Iris.BI.sep_elim_left Iris.BI.sep_elim_right)
    (Iris.BI.pure_elim_left h)

private theorem sep_pure_intro_l {φ : Prop} {P Q : SeqLockProp} (hφ : φ) (h : P ⊢ Q) :
    P ⊢ iprop(⌜φ⌝ ∗ Q) :=
  Iris.BI.entails_trans Iris.BI.emp_sep.2 (Iris.BI.sep_mono (Iris.BI.pure_intro hφ) h)

private def seqLockPred (v0 v1 : BitVec 32) : SeqLockProp := iprop(⌜v0 + v1 = 42#32⌝)

private instance (v0 v1 : BitVec 32) : Persistent (seqLockPred v0 v1) := by
  unfold seqLockPred; infer_instance

/-- Persistent bundle of all six code regions plus `erasedTrace`. -/
private def seqLockCodeBundle : SeqLockProp :=
  iprop(codeWords seqLockMainAddr seqLockMainWords ∗ codeWords seqLockWriterAddr seqLockWriterWords ∗
        codeWords seqLockFailAddr seqLockFailWords ∗ codeWords seqLockNewAddr seqLockNewWords ∗
        codeWords seqLockWriteAddr seqLockWriteWords ∗ codeWords seqLockReadAddr seqLockReadWords ∗
        erasedTrace)

private instance : Persistent seqLockCodeBundle := by unfold seqLockCodeBundle; infer_instance

private def mainIoBundle : SeqLockProp :=
  iprop(ownMtFrag (atTid mainTid (fragStdout [])) ∗ ownMtFrag (atTid mainTid (fragStderr [])) ∗
        ownMtFrag (atTid mainTid (fragFsEntries (.own 1) seqLockInitState.fs.entries)))

private def mainThreadMeta : SeqLockProp :=
  iprop(tpidrOwnAt mainTid .discard 0#64 ∗ ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
        ownMtFrag (atTid mainTid (fragSigMask 0#64)))

private theorem proj_r {A B C : SeqLockProp} (h : B ⊢ C) : iprop(A ∗ B) ⊢ C :=
  Iris.BI.entails_trans Iris.BI.sep_elim_right h

private theorem seqLockCodeBundle_main : seqLockCodeBundle ⊢ codeWords seqLockMainAddr seqLockMainWords := Iris.BI.sep_elim_left
private theorem seqLockCodeBundle_writer : seqLockCodeBundle ⊢ codeWords seqLockWriterAddr seqLockWriterWords := proj_r Iris.BI.sep_elim_left
private theorem seqLockCodeBundle_fail : seqLockCodeBundle ⊢ codeWords seqLockFailAddr seqLockFailWords := proj_r (proj_r Iris.BI.sep_elim_left)
private theorem seqLockCodeBundle_new : seqLockCodeBundle ⊢ codeWords seqLockNewAddr seqLockNewWords := proj_r (proj_r (proj_r Iris.BI.sep_elim_left))
private theorem seqLockCodeBundle_write : seqLockCodeBundle ⊢ codeWords seqLockWriteAddr seqLockWriteWords := proj_r (proj_r (proj_r (proj_r Iris.BI.sep_elim_left)))
private theorem seqLockCodeBundle_read : seqLockCodeBundle ⊢ codeWords seqLockReadAddr seqLockReadWords := proj_r (proj_r (proj_r (proj_r (proj_r Iris.BI.sep_elim_left))))
private theorem seqLockCodeBundle_trace : seqLockCodeBundle ⊢ erasedTrace := proj_r (proj_r (proj_r (proj_r (proj_r Iris.BI.sep_elim_right))))

/-- Step a single pure register/branch instruction fetched from `seqLockCodeBundle`. -/
private theorem step_pure
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {base pc pc' : BitVec 64} {ws : List (BitVec 32)} {w : BitVec 32}
    {rb rb' : MachineRegs} {R : SeqLockProp}
    (hseg : seqLockCodeBundle ⊢ codeWords base ws)
    (i : Nat) (hget : ws[i]? = some w) (haddr : pc = base + BitVec.ofNat 64 (4 * i))
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc w rb = some (pc', rb'))
    (hcont : iprop(seqLockCodeBundle ∗ regsOwnAt tid rb' ∗ R) ⊢
      wpStop Program.pureMem stop tid E pc') :
    iprop(seqLockCodeBundle ∗ regsOwnAt tid rb ∗ R) ⊢ wpStop Program.pureMem stop tid E pc := by
  have hcw : seqLockCodeBundle ⊢ codeWord pc w :=
    Iris.BI.entails_trans hseg (codeWords_lookup i hget haddr)
  rw [← wpModeStop_div]
  refine wpModeStop_step_run (m := .div) (prog := Program.pureMem) (stop := stop)
    (A := iprop(codeWord pc w ∗ regsOwnAt tid rb ∗ erasedTrace))
    (B := iprop(regsOwnAt tid rb')) (R := iprop(seqLockCodeBundle ∗ R))
    (wpOneStep_evalPureWord halign heval) ?_ ?_
  · exact Iris.BI.entails_trans (sep_dup2 hcw seqLockCodeBundle_trace) (.of_eq (by ac_rfl))
  · rw [wpModeStop_div, show iprop(regsOwnAt tid rb' ∗ seqLockCodeBundle ∗ R) =
      iprop(seqLockCodeBundle ∗ regsOwnAt tid rb' ∗ R) by ac_rfl]
    exact hcont

private theorem sep_mono_r4 {A1 A2 A3 A4 P Q : SeqLockProp} (h : P ⊢ Q) :
    iprop(A1 ∗ A2 ∗ A3 ∗ A4 ∗ P) ⊢ iprop(A1 ∗ A2 ∗ A3 ∗ A4 ∗ Q) :=
  Iris.BI.sep_mono_right (Iris.BI.sep_mono_right (Iris.BI.sep_mono_right (Iris.BI.sep_mono_right h)))

private theorem sep_mono_r7 {A1 A2 A3 A4 A5 A6 A7 P Q : SeqLockProp} (h : P ⊢ Q) :
    iprop(A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ P) ⊢ iprop(A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ Q) :=
  sep_mono_r4 (Iris.BI.sep_mono_right (Iris.BI.sep_mono_right (Iris.BI.sep_mono_right h)))

private theorem step_seqLock_write
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {γ : SeqLockHandle}
    {ver : Nat} {v0' v1' : BitVec 32} {rb : MachineRegs} {R : SeqLockProp}
    (hbound : ver + 1 < 2 ^ 31) (hx0 : rb.x0 = seqLockAddr)
    (hw1 : rb.x1.truncate 32 = v0') (hw2 : rb.x2.truncate 32 = v1') (hsum : v0' + v1' = 42#32)
    (hcont : ∀ rb', PreservesCalleeRegs rb rb' → rb'.x0 = seqLockAddr →
      iprop(seqLockCodeBundle ∗ regsOwnAt tid rb' ∗
            isSeqLock nsRoot γ seqLockAddr seqLockPred ∗
            seqLockWriter γ (ver + 1) ∗ exclMonAt tid none ∗ R) ⊢
        wpStop Program.pureMem stop tid ⊤ rb.x30) :
    iprop(seqLockCodeBundle ∗ regsOwnAt tid rb ∗
          isSeqLock nsRoot γ seqLockAddr seqLockPred ∗
          seqLockWriter γ ver ∗ exclMonAt tid none ∗ R) ⊢
      wpStop Program.pureMem stop tid ⊤ seqLockWriteAddr := by
  rw [← wpModeStop_div]
  refine Iris.BI.entails_trans ?_
    (seqLock_write (Extra := SeqLockExExtra) (m := .div) (prog := Program.pureMem) (stop := stop)
      (tid := tid) (N := nsRoot) (E := ⊤) (γ := γ) (addr := seqLockAddr) (writePc := seqLockWriteAddr)
      (ver := ver) (v0' := v0') (v1' := v1') (P := seqLockPred) (rb := rb) (r := none)
      (by decide) (Namespace.sub_top nsRoot) hbound hx0 hw1 hw2)
  refine Iris.BI.entails_trans ?_
    (sep_mono_r7 (P := iprop(seqLockCodeBundle ∗ isSeqLock nsRoot γ seqLockAddr seqLockPred ∗ R))
      (Iris.BI.forall_intro fun rb' => ent_wand (ent_wand (ent_wand (ent_wand ?_)))))
  · let I := isSeqLock (Extra := SeqLockExExtra) nsRoot γ seqLockAddr seqLockPred
    let Rest := iprop(codeWords (Extra := SeqLockExExtra) seqLockWriteAddr seqLockWriteWords ∗
                      erasedTrace ∗ seqLockCodeBundle ∗ regsOwnAt tid rb ∗
                      seqLockWriter γ ver ∗ exclMonAt tid none ∗ R)
    calc iprop(seqLockCodeBundle ∗ regsOwnAt tid rb ∗ I ∗ seqLockWriter γ ver ∗ exclMonAt tid none ∗ R)
      _ ⊢ iprop(I ∗ Rest) := Iris.BI.entails_trans (sep_dup2 seqLockCodeBundle_write seqLockCodeBundle_trace)
            (by dsimp only [Rest]; exact .of_eq (by ac_rfl))
      _ ⊢ iprop(I ∗ I ∗ Rest) := sep_dup_l
      _ ⊢ iprop(seqLockPred v0' v1' ∗ I ∗ I ∗ Rest) := sep_pure_intro_l hsum .rfl
      _ = _ := by dsimp only [I, Rest]; ac_rfl
  · rw [wpModeStop_div,
        show iprop(((((seqLockCodeBundle ∗ isSeqLock nsRoot γ seqLockAddr seqLockPred ∗ R) ∗
            ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = rb.x0⌝) ∗
            seqLockWriter γ (ver + 1)) ∗ regsOwnAt tid rb') ∗ exclMonAt tid none) =
          iprop(⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = rb.x0⌝ ∗
            (seqLockCodeBundle ∗ regsOwnAt tid rb' ∗ isSeqLock nsRoot γ seqLockAddr seqLockPred ∗
             seqLockWriter γ (ver + 1) ∗ exclMonAt tid none ∗ R)) by ac_rfl]
    exact sep_pure_l fun ⟨hp, hx⟩ => hcont rb' hp (hx.trans hx0)

private theorem step_seqLock_read
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {γ : SeqLockHandle}
    {rb : MachineRegs} {R : SeqLockProp} (hx0 : rb.x0 = seqLockAddr)
    (hcont : ∀ rb' v0 v1, PreservesCalleeRegs rb rb' →
      rb'.x0 = v0.zeroExtend 64 → rb'.x1 = v1.zeroExtend 64 → v0 + v1 = 42#32 →
      iprop(seqLockCodeBundle ∗ regsOwnAt tid rb' ∗ R) ⊢ wpStop Program.pureMem stop tid ⊤ rb.x30) :
    iprop(seqLockCodeBundle ∗ regsOwnAt tid rb ∗
          isSeqLock nsRoot γ seqLockAddr seqLockPred ∗ R) ⊢
      wpStop Program.pureMem stop tid ⊤ seqLockReadAddr := by
  refine Iris.BI.entails_trans ?_
    (seqLock_read (Extra := SeqLockExExtra) (prog := Program.pureMem) (stop := stop)
      (tid := tid) (N := nsRoot) (E := ⊤) (γ := γ) (addr := seqLockAddr) (readPc := seqLockReadAddr)
      (P := seqLockPred) (rb := rb) (by decide) (Namespace.sub_top nsRoot) hx0)
  refine Iris.BI.entails_trans
    (Iris.BI.entails_trans (sep_dup2 seqLockCodeBundle_read seqLockCodeBundle_trace) (.of_eq (by ac_rfl)))
    (sep_mono_r4 (P := iprop(seqLockCodeBundle ∗ R))
      (Iris.BI.forall_intro fun rb' => Iris.BI.forall_intro fun v0 =>
        Iris.BI.forall_intro fun v1 => ent_wand (ent_wand (ent_wand ?_))))
  unfold seqLockPred
  rw [show iprop((((seqLockCodeBundle ∗ R) ∗
        ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = v0.zeroExtend 64 ∧ rb'.x1 = v1.zeroExtend 64⌝) ∗
        ⌜v0 + v1 = 42#32⌝) ∗ regsOwnAt tid rb') =
    iprop(⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = v0.zeroExtend 64 ∧ rb'.x1 = v1.zeroExtend 64⌝ ∗
      ⌜v0 + v1 = 42#32⌝ ∗ (seqLockCodeBundle ∗ regsOwnAt tid rb' ∗ R)) by ac_rfl]
  exact sep_pure_l fun ⟨hp, hx0', hx1'⟩ => sep_pure_l fun hsum => hcont rb' v0 v1 hp hx0' hx1' hsum

/-! ## 3. Pure Instruction Evaluators & Thread WP Proofs -/

private theorem eval_add_w0_w1 {pc : BitVec 64} {rb' : MachineRegs} {v0 v1 : BitVec 32}
    (hx0 : rb'.x0 = v0.zeroExtend 64) (hx1 : rb'.x1 = v1.zeroExtend 64) (hsum : v0 + v1 = 42#32) :
    evalPureWord? pc 0x0b010000#32 rb' = some (pc + 4#64, { rb' with x0 := 42#64 }) := by
  have hdec : _root_.Arm64.decode 0x0b010000#32 =
      some (.addSubShift .W32 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0) := by decide
  have h42 : BitVec.setWidth 64 (BitVec.setWidth 32 rb'.x0 + BitVec.setWidth 32 rb'.x1) = 42#64 := by
    rw [hx0, hx1]
    have ht0 : BitVec.setWidth 32 (v0.zeroExtend 64) = v0 := by simp [BitVec.zeroExtend]
    have ht1 : BitVec.setWidth 32 (v1.zeroExtend 64) = v1 := by simp [BitVec.zeroExtend]
    rw [ht0, ht1, hsum]; decide
  unfold evalPureWord?; rw [hdec]
  simp [isPureRegInstr, evalPureInstr?, evalAddSubShiftPure, evalAddSubNoCarry, shiftVal, shift32,
    applyOptPState, MachineRegs.readReg, MachineRegs.writeReg, MachineRegs.readReg32,
    MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr, MachineRegs.writeGpr,
    BitVec.truncate, h42]

private theorem eval_movk_clone_flags {pc : BitVec 64} {rb : MachineRegs} :
    evalPureWord? pc 0xf2a00020#32 { rb with x0 := 0x0f00#64 } =
      some (pc + 4#64, { rb with x0 := 0x10f00#64 }) := by
  have hdec : _root_.Arm64.decode 0xf2a00020#32 = some (.moveWide .W64 .MOVK (.gpr 0#5) 0x0001#16 16) := by decide
  have hval : (3840#64 &&& 18446744069414649855#64 ||| 65536#64) = 69376#64 := by decide
  unfold evalPureWord?; rw [hdec]
  simp only [isPureRegInstr, evalPureInstr?, evalMoveWidePure, MachineRegs.readReg,
    MachineRegs.writeReg, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
    MachineRegs.writeGpr]
  exact congrArg (fun x => some (pc + 4#64, { rb with x0 := x })) hval

private theorem eval_tbnz63_taken {rb : MachineRegs} {x : BitVec 64} (hbit : x.getLsbD 63 = true) :
    evalPureWord? (seqLockMainAddr + 0x28#64) 0xb7f80ec0#32 { rb with x0 := x } =
      some (seqLockFailAddr, { rb with x0 := x }) := by
  have hdec : _root_.Arm64.decode 0xb7f80ec0#32 = some (.tbz .W64 true (.gpr 0#5) 63 0x1d8#64) := by decide
  have htarget : seqLockMainAddr + 0x28#64 + 0x1d8#64 = seqLockFailAddr := by decide
  unfold evalPureWord?; rw [hdec]
  simp [isPureRegInstr, evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr, hbit, htarget]

private theorem eval_tbnz63_not_taken {rb : MachineRegs} {x : BitVec 64} (hbit : x[63] = false) :
    evalPureWord? (seqLockMainAddr + 0x28#64) 0xb7f80ec0#32 { rb with x0 := x } =
      some (seqLockMainAddr + 0x2c#64, { rb with x0 := x }) := by
  have hdec : _root_.Arm64.decode 0xb7f80ec0#32 = some (.tbz .W64 true (.gpr 0#5) 63 0x1d8#64) := by decide
  have hnext : seqLockMainAddr + 0x28#64 + 4#64 = seqLockMainAddr + 0x2c#64 := by decide
  unfold evalPureWord?; rw [hdec]
  simp [isPureRegInstr, evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr, hbit, hnext]

private theorem eval_cbz_clone_not_taken {rb : MachineRegs} {x : BitVec 64} (hne : x ≠ 0#64) :
    evalPureWord? (seqLockMainAddr + 0x24#64) 0xb40006e0#32 { rb with x0 := x } =
      some (seqLockMainAddr + 0x28#64, { rb with x0 := x }) := by
  have hdec : _root_.Arm64.decode 0xb40006e0#32 = some (.cbz .W64 false (.gpr 0#5) 0xdc#64) := by decide
  have hnext : seqLockMainAddr + 0x24#64 + 4#64 = seqLockMainAddr + 0x28#64 := by decide
  have hbeq : (x == 0#64) = false := by simp [hne]
  unfold evalPureWord?; rw [hdec]
  simp [isPureRegInstr, evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr, hbeq, hnext]

private theorem seqLock_fail_wp {rb : MachineRegs} :
    iprop(seqLockCodeBundle ∗ regsOwnAt mainTid rb ∗ singleThread (.own 1) ∗ mainIoBundle) ⊢
      wpStop (Extra := SeqLockExExtra) Program.pureMem (termStop seqLockExitSpec)
        mainTid ⊤ seqLockFailAddr := by
  apply step_pure seqLockCodeBundle_fail 0 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (seqLockFailAddr + 4#64, { rb with x0 := 11#64 }) by rfl)
  apply step_pure seqLockCodeBundle_fail 1 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (seqLockFailAddr + 8#64, { rb with x0 := 11#64, x8 := 94#64 }) by rfl)
  have hcw : seqLockCodeBundle ⊢ codeWord (seqLockFailAddr + 8#64) svc0WordU :=
    Iris.BI.entails_trans seqLockCodeBundle_fail (codeWords_lookup 2 rfl (by decide))
  refine Iris.BI.entails_trans
    (Iris.BI.entails_trans (sep_dup_drop2 hcw seqLockCodeBundle_trace)
      (.of_eq (by unfold mainIoBundle; ac_rfl)))
    (wpStop_exit_group_single (Extra := SeqLockExExtra)
      (prog := Program.pureMem) (Φ_exit := seqLockExitSpec) (tid := mainTid) (E := ⊤)
      (pc := seqLockFailAddr + 8#64) (rb := { rb with x0 := 11#64, x8 := 94#64 })
      (outBytes := []) (errBytes := []) (dq := .own 1) (sdq := .own 1)
      (entries := seqLockInitState.fs.entries) rfl (by decide) rfl ?_)
  intro _ _ _
  have h11 : (11#64 &&& 255#64) = 11#64 := by decide
  exact ⟨_, rfl, rfl, rfl, rfl, Or.inr h11⟩

private theorem seqLock_writer_wp
    {stop : MtState → List Arm64.Effect → Prop} {childTid : Tid} (hchild : 2 ≤ childTid)
    {γ : SeqLockHandle} {rb : MachineRegs} :
    iprop(seqLockCodeBundle ∗ regsOwnAt childTid rb ∗
          isSeqLock nsRoot γ seqLockAddr seqLockPred ∗ seqLockWriter γ 0 ∗
          exclMonAt childTid none ∗ emp) ⊢
      wpStop (Extra := SeqLockExExtra) Program.pureMem stop childTid ⊤ seqLockWriterAddr := by
  apply step_pure seqLockCodeBundle_writer 0 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (seqLockWriterAddr + 4#64, { rb with x0 := seqLockAddr }) by rfl)
  apply step_pure seqLockCodeBundle_writer 1 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (seqLockWriterAddr + 8#64, { rb with x0 := seqLockAddr, x1 := 15#64 }) by rfl)
  apply step_pure seqLockCodeBundle_writer 2 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (seqLockWriterAddr + 0x0c#64, { rb with x0 := seqLockAddr, x1 := 15#64, x2 := 27#64 }) by rfl)
  apply step_pure seqLockCodeBundle_writer 3 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (seqLockWriteAddr, { rb with x0 := seqLockAddr, x1 := 15#64, x2 := 27#64, x30 := seqLockWriterAddr + 0x10#64 }) by rfl)
  refine step_seqLock_write (ver := 0) (v0' := 15#32) (v1' := 27#32)
    (by decide) rfl rfl rfl (by decide) fun rb1 _ hx0_1 => ?_
  dsimp only []
  apply step_pure seqLockCodeBundle_writer 4 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (seqLockWriterAddr + 0x14#64, { rb1 with x1 := 20#64 }) by rfl)
  apply step_pure seqLockCodeBundle_writer 5 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (seqLockWriterAddr + 0x18#64, { rb1 with x1 := 20#64, x2 := 22#64 }) by rfl)
  apply step_pure seqLockCodeBundle_writer 6 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (seqLockWriteAddr, { rb1 with x1 := 20#64, x2 := 22#64, x30 := seqLockWriterAddr + 0x1c#64 }) by rfl)
  refine step_seqLock_write (ver := 1) (v0' := 20#32) (v1' := 22#32)
    (by decide) hx0_1 rfl rfl (by decide) fun rb2 _ _ => ?_
  dsimp only []
  refine Iris.BI.entails_trans
    (ent_drop iprop(isSeqLock nsRoot γ seqLockAddr seqLockPred ∗ seqLockWriter γ 2 ∗ exclMonAt childTid none)
      (by ac_rfl) : _ ⊢ iprop(seqLockCodeBundle ∗ regsOwnAt childTid rb2 ∗ emp)) ?_
  apply step_pure seqLockCodeBundle_writer 7 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (seqLockWriterAddr + 0x20#64, { rb2 with x0 := 0#64 }) by rfl)
  apply step_pure seqLockCodeBundle_writer 8 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (seqLockWriterAddr + 0x24#64, { rb2 with x0 := 0#64, x8 := 93#64 }) by rfl)
  have hcw : seqLockCodeBundle ⊢ codeWord (seqLockWriterAddr + 0x24#64) svc0WordU :=
    Iris.BI.entails_trans seqLockCodeBundle_writer (codeWords_lookup 9 rfl (by decide))
  refine Iris.BI.entails_trans
    (Iris.BI.entails_trans (sep_dup_drop2 hcw seqLockCodeBundle_trace) (ent_drop iprop(emp) (by ac_rfl)))
    (wpStop_exit_thread (Extra := SeqLockExExtra) (prog := Program.pureMem) (stop := stop)
      (tid := childTid) (E := ⊤) (pc := seqLockWriterAddr + 0x24#64)
      (rb := { rb2 with x0 := 0#64, x8 := 93#64 }) rfl (by decide)
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : mainTid < 2) hchild)) rfl)

private theorem seqLock_reader_wp {γ : SeqLockHandle} {rb : MachineRegs} :
    iprop(seqLockCodeBundle ∗ regsOwnAt mainTid rb ∗
          isSeqLock nsRoot γ seqLockAddr seqLockPred ∗ multiThreaded ∗ mainIoBundle) ⊢
      wpStop (Extra := SeqLockExExtra) Program.pureMem (termStop seqLockExitSpec)
        mainTid ⊤ (seqLockMainAddr + 0x2c#64) := by
  apply step_pure seqLockCodeBundle_main 11 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (seqLockMainAddr + 0x30#64, { rb with x0 := seqLockAddr }) by rfl)
  apply step_pure seqLockCodeBundle_main 12 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (seqLockReadAddr, { rb with x0 := seqLockAddr, x30 := seqLockMainAddr + 0x34#64 }) by rfl)
  refine step_seqLock_read rfl fun rb' v0 v1 _ hx0' hx1' hsum => ?_
  dsimp only []
  apply step_pure seqLockCodeBundle_main 13 rfl (by decide) (by decide) (eval_add_w0_w1 hx0' hx1' hsum)
  apply step_pure seqLockCodeBundle_main 14 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (seqLockMainAddr + 0x3c#64, { rb' with x0 := 42#64, x8 := 94#64 }) by rfl)
  have hcw : seqLockCodeBundle ⊢ codeWord (seqLockMainAddr + 0x3c#64) svc0WordU :=
    Iris.BI.entails_trans seqLockCodeBundle_main (codeWords_lookup 15 rfl (by decide))
  refine Iris.BI.entails_trans
    (Iris.BI.entails_trans (sep_dup_drop2 hcw seqLockCodeBundle_trace)
      (.of_eq (by unfold mainIoBundle; ac_rfl)))
    (wpStop_exit_group_multi (Extra := SeqLockExExtra)
      (prog := Program.pureMem) (Φ_exit := seqLockExitSpec) (tid := mainTid) (E := ⊤)
      (pc := seqLockMainAddr + 0x3c#64) (rb := { rb' with x0 := 42#64, x8 := 94#64 })
      (outBytes := []) (errBytes := []) (dq := .own 1)
      (entries := seqLockInitState.fs.entries) rfl (by decide) rfl ?_)
  intro _ _ _
  have h42 : (42#64 &&& 255#64) = 42#64 := by decide
  exact ⟨_, rfl, rfl, rfl, rfl, Or.inl h42⟩

private theorem seqLock_main_wp {rb0 : MachineRegs} :
    iprop(seqLockCodeBundle ∗ regsOwnAt mainTid rb0 ∗ exclMonAt mainTid none ∗
          mainThreadMeta ∗ singleThread (.own 1) ∗ mainIoBundle ∗
          ptsTo32 seqLockAddr (.own 1) 0#32 ∗
          ptsTo32 (seqLockAddr + 4#64) (.own 1) 0#32 ∗
          ptsTo32 (seqLockAddr + 8#64) (.own 1) 0#32) ⊢
      wpStop (Extra := SeqLockExExtra) Program.pureMem (termStop seqLockExitSpec)
        mainTid ⊤ seqLockMainAddr := by
  apply step_pure seqLockCodeBundle_main 0 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (seqLockMainAddr + 4#64, { rb0 with x0 := seqLockAddr }) by rfl)
  apply step_pure seqLockCodeBundle_main 1 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (seqLockMainAddr + 8#64, { rb0 with x0 := seqLockAddr, x1 := 10#64 }) by rfl)
  apply step_pure seqLockCodeBundle_main 2 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (seqLockMainAddr + 0x0c#64, { rb0 with x0 := seqLockAddr, x1 := 10#64, x2 := 32#64 }) by rfl)
  apply step_pure seqLockCodeBundle_main 3 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (seqLockNewAddr, { rb0 with x0 := seqLockAddr, x1 := 10#64, x2 := 32#64, x30 := seqLockMainAddr + 0x10#64 }) by rfl)
  let rbNew := { rb0 with x0 := seqLockAddr, x1 := 10#64, x2 := 32#64, x30 := seqLockMainAddr + 0x10#64 }
  let F := iprop(mainThreadMeta ∗ singleThread (.own 1) ∗ mainIoBundle)
  rw [← wpModeStop_div]
  refine Iris.BI.entails_trans ?_
    (seqLock_new (Extra := SeqLockExExtra) (m := .div) (prog := Program.pureMem)
      (stop := termStop seqLockExitSpec) (tid := mainTid) (N := nsRoot) (E := ⊤)
      (addr := seqLockAddr) (newPc := seqLockNewAddr)
      (oldSeq := 0#32) (old0 := 0#32) (old1 := 0#32) (v0 := 10#32) (v1 := 32#32)
      (P := seqLockPred) (rb := rbNew) (r := none) (by decide) (by decide) rfl rfl rfl)
  refine Iris.BI.entails_trans ?_
    (sep_mono_r4 (sep_mono_r4 (P := iprop(seqLockCodeBundle ∗ F))
      (Iris.BI.forall_intro fun γ => ent_wand (ent_wand (ent_wand (ent_wand ?_))))))
  · refine Iris.BI.entails_trans (sep_dup2 seqLockCodeBundle_new seqLockCodeBundle_trace)
      (Iris.BI.entails_trans (sep_pure_intro_l (by decide : 10#32 + 32#32 = 42#32) .rfl) ?_)
    unfold seqLockPred; dsimp only [F, rbNew]; exact .of_eq (by ac_rfl)
  · rw [wpModeStop_div]
    dsimp only [rbNew]
    let I := isSeqLock (Extra := SeqLockExExtra) nsRoot γ seqLockAddr seqLockPred
    refine Iris.BI.entails_trans
      (ent_drop iprop(exclMonAt mainTid none) (by dsimp only [I, F]; ac_rfl) : _ ⊢
        iprop(seqLockCodeBundle ∗ regsOwnAt mainTid rbNew ∗ I ∗ seqLockWriter γ 0 ∗ F)) ?_
    apply step_pure seqLockCodeBundle_main 4 rfl (by decide) (by decide)
      (show evalPureWord? _ _ _ = some (seqLockMainAddr + 0x14#64, { rbNew with x0 := 0x0f00#64 }) by rfl)
    apply step_pure seqLockCodeBundle_main 5 rfl (by decide) (by decide) eval_movk_clone_flags
    apply step_pure seqLockCodeBundle_main 6 rfl (by decide) (by decide)
      (show evalPureWord? _ _ _ = some (seqLockMainAddr + 0x1c#64, { rbNew with x0 := 0x10f00#64, x1 := 0#64 }) by rfl)
    apply step_pure seqLockCodeBundle_main 7 rfl (by decide) (by decide)
      (show evalPureWord? _ _ _ = some (seqLockMainAddr + 0x20#64, { rbNew with x0 := 0x10f00#64, x1 := 0#64, x8 := 220#64 }) by rfl)
    let rbClone := { rbNew with x0 := 0x10f00#64, x1 := 0#64, x8 := 220#64 }
    let rbChild : MachineRegs :=
      { rbClone with x0 := 0#64, sp := if (rbClone.x1 == 0#64) = true then rbClone.sp else rbClone.x1 }
    have hcw_clone : seqLockCodeBundle ⊢ codeWord (seqLockMainAddr + 0x20#64) svc0WordU :=
      Iris.BI.entails_trans seqLockCodeBundle_main (codeWords_lookup 8 rfl (by decide))
    refine Iris.BI.entails_trans ?_
      (wpStop_clone_first (Extra := SeqLockExExtra) (prog := Program.pureMem)
        (stop := termStop seqLockExitSpec) (tid := mainTid) (E := ⊤)
        (pc := seqLockMainAddr + 0x20#64) (rb := rbClone)
        (dq := .discard) (tp := 0#64) (sas := {}) (sm := 0#64)
        rfl (by decide) rfl
        (by dsimp only [rbClone]; decide) (by dsimp only [rbClone]; decide)
        (by dsimp only [rbClone]; decide) (by dsimp only [rbClone]; decide))
    refine Iris.BI.entails_trans ?_
      (sep_mono_r7 (P := iprop((seqLockCodeBundle ∗ I ∗ seqLockWriter γ 0) ∗
                               (seqLockCodeBundle ∗ I ∗ mainIoBundle)))
        (Iris.BI.sep_mono (Iris.BI.forall_intro fun childTid => ent_wand (Iris.BI.sep_comm.1.trans (sep_pure_l fun hchild => ent_wand ?_))) (ent_wand ?_)))
    · let C := iprop(codeWord (Extra := SeqLockExExtra) (seqLockMainAddr + 0x20#64) svc0WordU ∗
                     erasedTrace ∗ regsOwnAt mainTid rbClone ∗ seqLockWriter γ 0 ∗ F)
      calc iprop(seqLockCodeBundle ∗ regsOwnAt mainTid rbClone ∗ I ∗ seqLockWriter γ 0 ∗ F)
        _ ⊢ iprop(seqLockCodeBundle ∗ (I ∗ C)) :=
              Iris.BI.entails_trans (sep_dup2 hcw_clone seqLockCodeBundle_trace)
                (by dsimp only [C]; exact .of_eq (by ac_rfl))
        _ ⊢ iprop(seqLockCodeBundle ∗ seqLockCodeBundle ∗ (I ∗ C)) := sep_dup_l
        _ = iprop(I ∗ (seqLockCodeBundle ∗ seqLockCodeBundle ∗ C)) := by ac_rfl
        _ ⊢ iprop(I ∗ I ∗ (seqLockCodeBundle ∗ seqLockCodeBundle ∗ C)) := sep_dup_l
        _ = iprop(codeWord (seqLockMainAddr + 0x20#64) svc0WordU ∗ regsOwnAt mainTid rbClone ∗
                  tpidrOwnAt mainTid .discard 0#64 ∗ ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
                  ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗ singleThread (.own 1) ∗ erasedTrace ∗
                  (seqLockCodeBundle ∗ I ∗ seqLockWriter γ 0) ∗
                  (seqLockCodeBundle ∗ I ∗ mainIoBundle)) := by
              dsimp only [C, F]; unfold mainThreadMeta; ac_rfl
    · refine Iris.BI.entails_trans
        (Iris.BI.entails_trans
          (ent_drop iprop(multiThreaded ∗
            tpidrOwnAt childTid .discard (if (rbClone.x0 &&& CLONE_SETTLS != 0#64) = true then rbClone.x3 else 0#64) ∗
            ownMtFrag (atTid childTid (fragSigAltStack {})) ∗ ownMtFrag (atTid childTid (fragSigMask 0#64)) ∗
            ownMtFrag (atTid childTid (fragSigPending 0#64))) (by ac_rfl) : _ ⊢
            iprop(seqLockCodeBundle ∗ regsOwnAt childTid rbChild ∗ I ∗ seqLockWriter γ 0 ∗ exclMonAt childTid none))
          (Iris.BI.entails_trans Iris.BI.sep_emp.2 (.of_eq (by ac_rfl)) : _ ⊢
            iprop(seqLockCodeBundle ∗ regsOwnAt childTid rbChild ∗ I ∗ seqLockWriter γ 0 ∗ exclMonAt childTid none ∗ emp))) ?_
      apply step_pure seqLockCodeBundle_main 9 rfl (by decide) (by decide)
        (show evalPureWord? _ _ _ = some (seqLockWriterAddr, rbChild) by rfl)
      exact seqLock_writer_wp hchild
    · refine Iris.BI.entails_trans
        (ent_drop iprop(mainThreadMeta ∗ erasedTrace) (by unfold mainThreadMeta; ac_rfl) : _ ⊢
          iprop(((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
                   multiThreaded ∗ regsOwnAt mainTid { rbClone with x0 := BitVec.ofNat 64 retTid }) ∨
                 ∃ err, ⌜err = -AsmCore.EAGAIN ∨ err = -AsmCore.ENOMEM⌝ ∗
                   singleThread (.own 1) ∗ regsOwnAt mainTid { rbClone with x0 := err }) ∗
                (seqLockCodeBundle ∗ I ∗ mainIoBundle))) ?_
      refine Iris.BI.entails_trans (Iris.BI.sep_mono_left (Iris.BI.or_elim ?_ ?_)) Iris.BI.wand_elim_left
      · refine Iris.BI.exists_elim fun retTid => ent_wand ?_
        refine Iris.BI.entails_trans
          (.of_eq (by ac_rfl) : _ ⊢
            iprop(⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
              (seqLockCodeBundle ∗ regsOwnAt mainTid { rbClone with x0 := BitVec.ofNat 64 retTid } ∗
               I ∗ multiThreaded ∗ mainIoBundle))) (sep_pure_l fun ⟨hlo, hhi⟩ => ?_)
        have hne0 : BitVec.ofNat 64 retTid ≠ 0#64 := by
          intro h; have hv := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hhi (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 64))] at hv
          change retTid = 0 at hv; exact absurd (hv ▸ (show (2 : Nat) ≤ retTid from hlo)) (by decide)
        have hbit63 : (BitVec.ofNat 64 retTid)[63] = false := by
          rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (Nat.lt_trans hhi (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 64))]
          exact Nat.testBit_lt_two_pow (Nat.lt_trans hhi (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 63))
        apply step_pure seqLockCodeBundle_main 9 rfl (by decide) (by decide)
          (eval_cbz_clone_not_taken hne0)
        apply step_pure seqLockCodeBundle_main 10 rfl (by decide) (by decide)
          (eval_tbnz63_not_taken hbit63)
        exact seqLock_reader_wp
      · refine Iris.BI.exists_elim fun err => ent_wand ?_
        refine Iris.BI.entails_trans
          (ent_drop iprop(I) (by ac_rfl) : _ ⊢
            iprop(⌜err = -AsmCore.EAGAIN ∨ err = -AsmCore.ENOMEM⌝ ∗
              (seqLockCodeBundle ∗ regsOwnAt mainTid { rbClone with x0 := err } ∗
               singleThread (.own 1) ∗ mainIoBundle))) ?_
        refine sep_pure_l fun herr => ?_
        rcases herr with rfl | rfl <;> (
          apply step_pure seqLockCodeBundle_main 9 rfl (by decide) (by decide)
            (show evalPureWord? _ _ _ = some (seqLockMainAddr + 0x28#64, _) by rfl)
          apply step_pure seqLockCodeBundle_main 10 rfl (by decide) (by decide)
            (eval_tbnz63_taken (by decide))
          exact seqLock_fail_wp)

/-! ## 4. Initial Fragment, Memory Carving, and Closed Adequacy -/

private noncomputable def seqLockInitTail : MachineFrag :=
  op (fragBrk seqLockInitState.brkStart seqLockInitState.brk)
   (op (fragPhysMem seqLockInitState.physMemAvail)
    (op (fragFdCredit (freeDynamicFds seqLockInitState.fs))
     (op (fragVaSlotsAt .gib64 (freeVaSlotsAt .gib64 seqLockInitState.mem))
      (op (fragSigActions seqLockInitState.sigActions)
       (op (fragSigAltStack seqLockInitState.sigAltStack) (op (fragSigMask seqLockInitState.sigMask)
        (op (fragSigPending seqLockInitState.sigPending)
         (op (fragStdout (ProcessOutcome.traceStreamBytes .stdout seqLockInitState.trace))
          (op (fragStderr (ProcessOutcome.traceStreamBytes .stderr seqLockInitState.trace))
           (op (fragFsEntries (.own 1) seqLockInitState.fs.entries)
            (memPoolFrag seqLockInitState.mem (fun _ => true))))))))))))

private noncomputable def seqLockInitFrag : MachineFrag :=
  op (fragRegs (MachineRegs.ofState seqLockInitState))
    (op (fragTpidr .discard seqLockInitState.tpidrEl0) seqLockInitTail)

private theorem seqLockInitState_userVaMapped : UserVaMapped seqLockInitState.mem := by
  intro a hperm
  simp only [seqLockInitState, Mem.ofFn, Mem.perm, seqLockInitPerm, USER_VA_LIMIT] at hperm ⊢
  by_cases h1 : 0x1000 ≤ a.toNat ∧ a.toNat < 0x1800
  · omega
  · by_cases h2 : 0x2000 ≤ a.toNat ∧ a.toNat < 0x200c
    · omega
    · simp [h1, h2] at hperm

private theorem seqLockInitFrag_fields :
    seqLockInitFrag.exclMon = some (.excl ⟨none⟩) ∧
    seqLockInitFrag.tpidr = some (.discard, Iris.toAgree ⟨seqLockInitState.tpidrEl0⟩) := by
  simp only [seqLockInitFrag, seqLockInitTail, fragRegs, fragRegsCore, fragTpidr, fragBrk,
    fragPhysMem, fragFdCredit, fragVaSlotsAt, fragSigActions, fragSigAltStack, fragSigMask,
    fragSigPending, fragStdout, fragStderr, fragFsEntries, memPoolFrag]
  exact ⟨rfl, rfl⟩

private theorem seqLockInitFrag_mtRel :
    MtMachineRelProp (GhostMtState.ofSingle seqLockInitState) (atTid mainTid seqLockInitFrag) := by
  rw [mtMachineRelProp_ofSingle_iff]
  have hbase := (machineRelProp_iff_linux seqLockInitState (stateBaseFrag seqLockInitState)).1
    (machineRelProp_stateBaseFrag seqLockInitState)
  have hsb : stateBaseFrag seqLockInitState =
      op (fragRegs (MachineRegs.ofState seqLockInitState))
        (op (fragTpidr (.own 1) seqLockInitState.tpidrEl0) seqLockInitTail) := rfl
  rw [hsb] at hbase
  have hrel : MachineRelProp seqLockInitState seqLockInitFrag := by
    rw [machineRelProp_iff_linux]
    refine ⟨by simpa [seqLockInitFrag, fragTpidr] using hbase.1,
      by rw [seqLockInitFrag_fields.2]; exact ⟨trivial, rfl⟩,
      by simpa [seqLockInitFrag, fragTpidr] using hbase.2.2.1, ?_⟩
    have hl : toLinux seqLockInitFrag =
        toLinux (op (fragRegs (MachineRegs.ofState seqLockInitState))
          (op (fragTpidr (.own 1) seqLockInitState.tpidrEl0) seqLockInitTail)) := by
      simp [seqLockInitFrag, toLinux_fragRegs, toLinux_fragTpidr]
    rw [hl]; exact hbase.2.2.2
  exact ⟨hrel, by rw [seqLockInitFrag_fields.1]; trivial⟩

private theorem rangeDom_bounds {base a : BitVec 64} {len : Nat}
    (hwrap : base.toNat + len < 2 ^ 64) (h : rangeDom base len a = true) :
    base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len := by
  simp only [rangeDom, rangeDomCore, decide_eq_true_eq, BitVec.toNat_sub] at h
  have := a.isLt; have := base.isLt; omega

private theorem and_true_of_disj {p : Bool} {b1 b2 a : BitVec 64} {n1 n2 : Nat}
    (hp : p = true) (hw1 : b1.toNat + n1 < 2 ^ 64) (hw2 : b2.toNat + n2 < 2 ^ 64)
    (hdisj : b2.toNat + n2 ≤ b1.toNat) (h1 : rangeDom b1 n1 a = true) :
    (p && !rangeDom b2 n2 a) = true := by
  have ⟨hlo1, hhi1⟩ := rangeDom_bounds hw1 h1
  have hf : rangeDom b2 n2 a = false := by
    cases h2 : rangeDom b2 n2 a with
    | false => rfl
    | true => have ⟨hlo2, hhi2⟩ := rangeDom_bounds hw2 h2; omega
  simp [hp, hf]

private theorem lookup_skip_seg {b0 a : BitVec 64} {ws0 : List (BitVec 32)}
    {rest : List (BitVec 64 × List (BitVec 8))} (hlo : b0.toNat + 4 * ws0.length ≤ a.toNat) :
    seqLockLookupCodeSeg ((b0, wordsToBytes ws0) :: rest) a = seqLockLookupCodeSeg rest a := by
  rw [seqLockLookupCodeSeg]; split
  · next hlt =>
    have := wordsToBytes_length ws0; have := a.isLt; have := b0.isLt
    simp only [BitVec.toNat_sub] at hlt; omega
  · rfl

private theorem lookup_skip_base {b0 base : BitVec 64} {ws0 : List (BitVec 32)}
    {rest : List (BitVec 64 × List (BitVec 8))} {i : Nat}
    (hlo : b0.toNat + 4 * ws0.length ≤ base.toNat) (hhi : base.toNat + i < 2 ^ 64) :
    seqLockLookupCodeSeg ((b0, wordsToBytes ws0) :: rest) (base + BitVec.ofNat 64 i) =
      seqLockLookupCodeSeg rest (base + BitVec.ofNat 64 i) :=
  lookup_skip_seg (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

private theorem lookup_hit {base : BitVec 64} {bs : List (BitVec 8)}
    {rest : List (BitVec 64 × List (BitVec 8))} {i : Nat} (hi : i < bs.length)
    (hwrap : bs.length < 2 ^ 64) :
    seqLockLookupCodeSeg ((base, bs) :: rest) (base + BitVec.ofNat 64 i) = some (bs[i]'hi) := by
  have hsub : (base + BitVec.ofNat 64 i - base).toNat = i := by
    have := base.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold seqLockLookupCodeSeg; split
  · simp [hsub]
  · next hlt => exact absurd (by omega) hlt

private theorem carve_seg {dom : BitVec 64 → Bool} (addr : BitVec 64) (ws : List (BitVec 32))
    (hsub : ∀ a, rangeDom addr (4 * ws.length) a = true → dom a = true)
    (hlo : 0x1000 ≤ addr.toNat) (hhi : addr.toNat + 4 * ws.length ≤ 0x1800)
    (hlookup : ∀ (i : Nat) (hi : i < (wordsToBytes ws).length), addr.toNat + i < 2 ^ 64 →
      seqLockLookupCodeSeg seqLockCodeSegs (addr + BitVec.ofNat 64 i) =
        some ((wordsToBytes ws)[i]'hi)) :
    ownMtFrag (Extra := SeqLockExExtra) (atTid mainTid (memPoolFrag seqLockInitState.mem dom)) ⊢
      iprop(codeWords addr ws ∗
            ownMtFrag (atTid mainTid (memPoolFrag seqLockInitState.mem
              (fun a => dom a && !rangeDom addr (4 * ws.length) a)))) := by
  rw [memPoolFrag_carve seqLockInitState.mem hsub]
  have hrxEq : memPoolFrag seqLockInitState.mem (rangeDom addr (4 * ws.length)) =
      op (fragCodeAt addr (wordsToBytes ws)) (fragPtsTo addr .discard (wordsToBytes ws)) := by
    rw [← wordsToBytes_length ws]
    refine memPoolFrag_range_rx seqLockInitState.mem addr (wordsToBytes ws)
      (by rw [wordsToBytes_length]; omega) fun i hi => ?_
    have hiLen : i < 4 * ws.length := by simpa [wordsToBytes_length] using hi
    have hadd : (addr + BitVec.ofNat 64 i).toNat = addr.toNat + i := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hrx : 0x1000 ≤ addr.toNat + i ∧ addr.toNat + i < 0x1800 := by omega
    exact ⟨by simp only [seqLockInitState, Mem.ofFn, Mem.perm, seqLockInitPerm, hadd, hrx]; rfl,
      by simp only [seqLockInitState, Mem.ofFn, Mem.isLazyFree, seqLockInitPerm, hadd, hrx]; rfl,
      by simp only [seqLockInitState, Mem.ofFn, Mem.read8, seqLockInitBytes,
           hlookup i hi (by omega)]; rfl⟩
  rw [hrxEq, atTid_op, atTid_op, ownMtFrag_op, ownMtFrag_op]
  exact Iris.BI.sep_mono_left
    (Iris.BI.entails_trans Iris.BI.sep_elim_left (codeWords_of_frag addr ws (by omega)))

private theorem carve_rw0 {dom : BitVec 64 → Bool} (addr : BitVec 64)
    (hlo : 0x2000 ≤ addr.toNat) (hhi : addr.toNat + 4 ≤ 0x200c)
    (hsub : ∀ a, rangeDom addr 4 a = true → dom a = true) :
    ownMtFrag (Extra := SeqLockExExtra) (atTid mainTid (memPoolFrag seqLockInitState.mem dom)) ⊢
      iprop(ptsTo32 addr (.own 1) 0#32 ∗
            ownMtFrag (atTid mainTid (memPoolFrag seqLockInitState.mem
              (fun a => dom a && !rangeDom addr 4 a)))) := by
  rw [memPoolFrag_carve seqLockInitState.mem hsub]
  have hrwEq : memPoolFrag seqLockInitState.mem (rangeDom addr 4) =
      fragPtsTo addr (.own 1) (leBytes32 0#32) := by
    rw [← leBytes32_length 0#32]
    refine memPoolFrag_range_rw seqLockInitState.mem addr (leBytes32 0#32)
      (by rw [leBytes32_length]; decide) fun i hi => ?_
    have hi4 : i < 4 := by rw [leBytes32_length] at hi; exact hi
    have hbyte : (leBytes32 0#32)[i]'hi = 0#8 := by rcases i with _ | _ | _ | _ | _ <;> first | rfl | omega
    have ha : (addr + BitVec.ofNat 64 i).toNat = addr.toNat + i := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hnot1 : ¬ (0x1000 ≤ addr.toNat + i ∧ addr.toNat + i < 0x1800) := by omega
    have h2 : 0x2000 ≤ addr.toNat + i ∧ addr.toNat + i < 0x200c := by omega
    have hge : 0x2000 ≤ (addr + BitVec.ofNat 64 i).toNat := by omega
    have hnot : seqLockLookupCodeSeg seqLockCodeSegs (addr + BitVec.ofNat 64 i) = none := by
      simp only [seqLockCodeSegs]
      repeat' rw [lookup_skip_seg (Nat.le_trans (by decide : _ ≤ 0x2000) hge)]
      rfl
    exact ⟨by simp only [seqLockInitState, Mem.ofFn, Mem.perm, seqLockInitPerm, ha, hnot1, h2, ↓reduceIte]; rfl,
      by simp only [seqLockInitState, Mem.ofFn, Mem.isLazyFree, seqLockInitPerm, ha, hnot1, h2, ↓reduceIte]; rfl,
      by rw [hbyte]; simp only [seqLockInitState, Mem.ofFn, Mem.read8, seqLockInitBytes, hnot]; rfl⟩
  rw [hrwEq, atTid_op, ownMtFrag_op, ← ptsTo32_eq_atTid mainTid]

private theorem seqLock_memPool_carve :
    ownMtFrag (Extra := SeqLockExExtra)
      (atTid mainTid (memPoolFrag seqLockInitState.mem (fun _ => true))) ⊢
      iprop(codeWords seqLockMainAddr seqLockMainWords ∗
            codeWords seqLockWriterAddr seqLockWriterWords ∗
            codeWords seqLockFailAddr seqLockFailWords ∗
            codeWords seqLockNewAddr seqLockNewWords ∗
            codeWords seqLockWriteAddr seqLockWriteWords ∗
            codeWords seqLockReadAddr seqLockReadWords ∗
            ptsTo32 seqLockAddr (.own 1) 0#32 ∗
            ptsTo32 (seqLockAddr + 4#64) (.own 1) 0#32 ∗
            ptsTo32 (seqLockAddr + 8#64) (.own 1) 0#32) := by
  refine Iris.BI.entails_trans (carve_seg seqLockMainAddr seqLockMainWords (fun _ _ => rfl)
    (by decide) (by decide) fun _ hi _ => by simpa [seqLockCodeSegs] using lookup_hit hi (by decide)) (Iris.BI.sep_mono_right ?_)
  refine Iris.BI.entails_trans (carve_seg seqLockWriterAddr seqLockWriterWords
    (fun _ ha => by repeat' (first | rfl | refine and_true_of_disj ?_ (by decide) (by decide) (by decide) ha)) (by decide) (by decide)
    fun _ hi hlt => by simp only [seqLockCodeSegs]; rw [lookup_skip_base (by decide) hlt]; exact lookup_hit hi (by decide)) (Iris.BI.sep_mono_right ?_)
  refine Iris.BI.entails_trans (carve_seg seqLockFailAddr seqLockFailWords
    (fun _ ha => by repeat' (first | rfl | refine and_true_of_disj ?_ (by decide) (by decide) (by decide) ha)) (by decide) (by decide)
    fun _ hi hlt => by simp only [seqLockCodeSegs]; rw [lookup_skip_base (by decide) hlt, lookup_skip_base (by decide) hlt]; exact lookup_hit hi (by decide)) (Iris.BI.sep_mono_right ?_)
  refine Iris.BI.entails_trans (carve_seg seqLockNewAddr seqLockNewWords
    (fun _ ha => by repeat' (first | rfl | refine and_true_of_disj ?_ (by decide) (by decide) (by decide) ha)) (by decide) (by decide)
    fun _ hi hlt => by simp only [seqLockCodeSegs]; rw [lookup_skip_base (by decide) hlt, lookup_skip_base (by decide) hlt, lookup_skip_base (by decide) hlt]; exact lookup_hit hi (by decide)) (Iris.BI.sep_mono_right ?_)
  refine Iris.BI.entails_trans (carve_seg seqLockWriteAddr seqLockWriteWords
    (fun _ ha => by repeat' (first | rfl | refine and_true_of_disj ?_ (by decide) (by decide) (by decide) ha)) (by decide) (by decide)
    fun _ hi hlt => by simp only [seqLockCodeSegs]; rw [lookup_skip_base (by decide) hlt, lookup_skip_base (by decide) hlt, lookup_skip_base (by decide) hlt, lookup_skip_base (by decide) hlt]; exact lookup_hit hi (by decide)) (Iris.BI.sep_mono_right ?_)
  refine Iris.BI.entails_trans (carve_seg seqLockReadAddr seqLockReadWords
    (fun _ ha => by repeat' (first | rfl | refine and_true_of_disj ?_ (by decide) (by decide) (by decide) ha)) (by decide) (by decide)
    fun _ hi hlt => by simp only [seqLockCodeSegs]; rw [lookup_skip_base (by decide) hlt, lookup_skip_base (by decide) hlt, lookup_skip_base (by decide) hlt, lookup_skip_base (by decide) hlt, lookup_skip_base (by decide) hlt]; exact lookup_hit hi (by decide)) (Iris.BI.sep_mono_right ?_)
  refine Iris.BI.entails_trans (carve_rw0 seqLockAddr (by decide) (by decide) fun _ ha => by
    repeat' (first | rfl | refine and_true_of_disj ?_ (by decide) (by decide) (by decide) ha)) (Iris.BI.sep_mono_right ?_)
  refine Iris.BI.entails_trans (carve_rw0 (seqLockAddr + 4#64) (by decide) (by decide) fun _ ha => by
    repeat' (first | rfl | refine and_true_of_disj ?_ (by decide) (by decide) (by decide) ha)) (Iris.BI.sep_mono_right ?_)
  exact Iris.BI.entails_trans (carve_rw0 (seqLockAddr + 8#64) (by decide) (by decide) fun _ ha => by
    repeat' (first | rfl | refine and_true_of_disj ?_ (by decide) (by decide) (by decide) ha)) Iris.BI.sep_elim_left

private theorem seqLockInitFrag_split :
    ownMtFrag (Extra := SeqLockExExtra) (atTid mainTid seqLockInitFrag) ⊢
      iprop(regsOwnAt mainTid (MachineRegs.ofState seqLockInitState) ∗
            mainThreadMeta ∗ mainIoBundle ∗
            ownMtFrag (atTid mainTid (memPoolFrag seqLockInitState.mem (fun _ => true)))) := by
  unfold seqLockInitFrag seqLockInitTail
  simp only [atTid_op, ownMtFrag_op, ← regsOwnAt_eq, ← tpidrOwnAt_eq]
  unfold mainThreadMeta mainIoBundle
  exact ent_drop
    iprop(ownMtFrag (atTid mainTid (fragBrk seqLockInitState.brkStart seqLockInitState.brk)) ∗
          ownMtFrag (atTid mainTid (fragPhysMem seqLockInitState.physMemAvail)) ∗
          ownMtFrag (atTid mainTid (fragFdCredit (freeDynamicFds seqLockInitState.fs))) ∗
          ownMtFrag (atTid mainTid (fragVaSlotsAt .gib64 (freeVaSlotsAt .gib64 seqLockInitState.mem))) ∗
          ownMtFrag (atTid mainTid (fragSigActions seqLockInitState.sigActions)) ∗
          ownMtFrag (atTid mainTid (fragSigPending seqLockInitState.sigPending))) (by ac_rfl)

private theorem seqLock_program_wp :
    iprop(singleThread (.own 1) ∗ ownMtFrag (atTid mainTid seqLockInitFrag) ∗
          erasedTrace ∗ exclMonAt mainTid none) ⊢
      |={⊤, ⊤}=> wpGen (Extra := SeqLockExExtra) Program.pureMem seqLockExitSpec
        mainTid ⊤ seqLockInitState.pc := by
  refine Iris.BI.entails_trans ?_ Iris.fupd_intro
  rw [wpGen_eq]
  change _ ⊢ wpStop (Extra := SeqLockExExtra) Program.pureMem (termStop seqLockExitSpec)
    mainTid ⊤ seqLockMainAddr
  let rb0 := MachineRegs.ofState seqLockInitState
  let pool := ownMtFrag (Extra := SeqLockExExtra)
    (atTid mainTid (memPoolFrag seqLockInitState.mem (fun _ => true)))
  let rest := iprop(regsOwnAt (Extra := SeqLockExExtra) mainTid rb0 ∗ exclMonAt mainTid none ∗
                    mainThreadMeta ∗ singleThread (.own 1) ∗ mainIoBundle ∗ erasedTrace)
  refine Iris.BI.entails_trans ?_ (seqLock_main_wp (rb0 := rb0))
  calc iprop(singleThread (.own 1) ∗ ownMtFrag (atTid mainTid seqLockInitFrag) ∗
            erasedTrace ∗ exclMonAt mainTid none)
    _ ⊢ iprop(pool ∗ rest) := Iris.BI.entails_trans
          (Iris.BI.sep_mono_right (Iris.BI.sep_mono_left seqLockInitFrag_split))
          (.of_eq (by dsimp only [pool, rest, rb0]; ac_rfl))
    _ ⊢ _ := Iris.BI.entails_trans (Iris.BI.sep_mono_left seqLock_memPool_carve)
          (by unfold seqLockCodeBundle; dsimp only [rest]; exact .of_eq (by ac_rfl))

public section

private theorem seqLockInitFrag_hwMonRel :
    MtHwMonRel .conc (GhostMtState.ofSingle seqLockInitState) (atTid mainTid seqLockInitFrag) := by
  have hhw0 : seqLockInitFrag.hwMon =
      { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none } := rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [mtExclMonAddrUnknownOnly_atTid_iff, hhw0]; trivial
  · intro t _ _; dsimp only [atTid, toThreadCpu]; split <;> trivial
  · intro t; dsimp only [atTid, toThreadCpu]; split <;> trivial
  · intro t ⟨_, hc⟩; dsimp only [atTid, toThreadCpu] at hc; split at hc <;> cases hc
  · intro ag hag; simp [atTid, hhw0] at hag
  · intro ag hag; simp [atTid, hhw0] at hag
  · intro ag hag; simp [atTid, hhw0] at hag

/-- Closed end-to-end multi-threaded adequacy for the 2-thread optimistic SeqLock snapshot
program under `Program.pureMem`: every reachable state either still has a valid next step or
cleanly terminates (`signal = none`, empty `stdout`/`stderr`) with exit code `42` when
`SYS_clone` spawned the writer or `11` (`EAGAIN`) when `SYS_clone` failed. -/
theorem seqLock_example_adequacy :
    ∀ ms' tr,
      MtStepsTrace Program.pureMem (MtState.ofSingle seqLockInitState) ms' tr →
      (∃ o, ProcessTerminated ms' o ∧ seqLockExitSpec ms' o tr) ∨
      (ms'.procStatus = .Running ∧ ∃ ms'', MtStepU Program.pureMem ms' ms'') := by
  exact mt_wpGen_adequacy_outcome_erased_excl (Extra := SeqLockExExtra)
    (prog := Program.pureMem) (Φ_exit := seqLockExitSpec)
    (s0 := seqLockInitState) (f0 := atTid mainTid seqLockInitFrag)
    rfl seqLockInitState_userVaMapped ⟨by decide, by decide, rfl⟩
    seqLockInitFrag_mtRel
    (by rw [mtTpidrDiscardOnly_atTid_iff, seqLockInitFrag_fields.2]; simp [TpidrDiscardOnly])
    (mtDitRel_atTid _ _ _) seqLock_program_wp
    (by rw [mtExclMonUnknownOnly_atTid_iff, seqLockInitFrag_fields.1]; exact exclMonUnknownOnly_unknown)
    (hhw := seqLockInitFrag_hwMonRel)

/-- Closed `ProcessPartialRunsTo` corollary for the 2-thread optimistic SeqLock snapshot program
under `Program.pureMem`, via `MtAdequacyUnified.mt_wp_adequacy_processPartialRunsTo_erased_excl`. -/
theorem seqLock_example_partialRunsTo :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle seqLockInitState)
      seqLockOutcomePost (fun _ => False) (fun _ _ => True) := by
  refine mt_wp_adequacy_processPartialRunsTo_erased_excl (Extra := SeqLockExExtra)
    (prog := Program.pureMem) (post := seqLockOutcomePost)
    (oom := fun _ => False) (tracePost := fun _ _ => True)
    (s0 := seqLockInitState) (f0 := atTid mainTid seqLockInitFrag)
    rfl seqLockInitState_userVaMapped ⟨by decide, by decide, rfl⟩
    seqLockInitFrag_mtRel
    (by rw [mtTpidrDiscardOnly_atTid_iff, seqLockInitFrag_fields.2]; simp [TpidrDiscardOnly])
    (mtDitRel_atTid _ _ _) ?_
    (by rw [mtExclMonUnknownOnly_atTid_iff, seqLockInitFrag_fields.1]; exact exclMonUnknownOnly_unknown)
    (hhw := seqLockInitFrag_hwMonRel)
  refine Iris.BI.entails_trans seqLock_program_wp (Iris.fupd_mono ?_)
  rw [wpGen_eq, wpGen_eq]
  refine wpStop_mono (fun _ _ h => by
    rcases h with ⟨_, hterm, out, rfl, hsig, hout, herr, hcode⟩
    exact ⟨.exited out, hterm, ⟨hsig, hout, herr, hcode⟩, trivial⟩) _ _ _

end

end ProofLib.Arm64.Concurrent.Lib
