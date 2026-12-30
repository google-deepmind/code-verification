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
public import ProofLib.Arm64.Concurrent.Lib.TreiberStack
public import ProofLib.Arm64.Concurrent.Lib.Steps
import ProofLib.Arm64.Concurrent.Lib.Ghost
import ProofLib.Arm64.Concurrent.Lib.SyscallSteps
import ProofLib.Arm64.Core.Model
import ProofLib.Arm64.Core.MtAdequacyUnified

/-!
# End-to-End Multi-Threaded `TreiberStack` Verification Example

Closed 2-thread AArch64 machine-code program under `Program.pureMem` with real `SYS_clone`
multi-threading exercising `ProofLib.Arm64.Concurrent.Lib.TreiberStack` (`treiberStack_alloc`,
`treiberStack_registerNode`, `treiberStack_push`, `treiberStack_pop`, `treiberStack_isEmpty`)
with lock-free tagged-pointer CAS, cross-thread payload ownership transfer, node reuse, and
a `treiberStack_isEmpty` check.

- Shared lock-free Treiber stack at `treiberHeadAddr` (`0x2000`, 8-byte packed head word) with
  two pre-registered 8-byte-aligned nodes `treiberNodeAAddr` (`0x2010`) and `treiberNodeBAddr`
  (`0x2020`), where each pushed node `n` carries exclusive ownership of its 32-bit payload word
  at `n + 8`: `∃ v : BitVec 32, ptsTo32 (n + 8#64) (.own 1) v ∗ ⌜v = 42#32⌝`.
- Main (`tid = 1`) allocates the stack invariant and registers both nodes in ghost state, spawns
  the worker (`tid = 2`) via `SYS_clone` (on `-EAGAIN`/`-ENOMEM`, exits `11`), spins calling
  lock-free `treiberPopWords` until a non-null node is popped, loads `42` from `[node + 8]`,
  re-pushes the popped node (demonstrating ABA-safe node reuse), stores `42` into
  `[nodeB + 8]` and pushes `nodeB`, checks `treiberIsEmptyWords`, and exits via
  `SYS_exit_group(42)`.
- Worker (`tid = 2`) writes `42` into `[nodeA + 8]`, concurrently pushes `nodeA` via
  `treiberPushWords` (transferring `treiberNodeTok` and payload ownership), and exits via
  `SYS_exit(0)`.
- Exported theorems: `treiberStack_example_adequacy` and `treiberStack_example_partialRunsTo`.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Concurrent.Lib

open _root_.Arm64 _root_.Arm64.Process AsmCore AsmCore.Process
open AtomSep AtomSep.MtIris Iris Iris.BI Iris.ORA

/-! ## 1. Address Layout, Machine Code, Initial State, and Exit Specification -/

public section

@[expose] def treiberMainAddr    : BitVec 64 := 0x1000#64
@[expose] def treiberWorkerAddr  : BitVec 64 := 0x1100#64
@[expose] def treiberFailAddr    : BitVec 64 := 0x1200#64
@[expose] def treiberIsEmptyAddr : BitVec 64 := 0x1300#64
@[expose] def treiberPushAddr    : BitVec 64 := 0x1400#64
@[expose] def treiberPopAddr     : BitVec 64 := 0x1500#64
@[expose] def treiberHeadAddr    : BitVec 64 := 0x2000#64
@[expose] def treiberNodeAAddr   : BitVec 64 := 0x2010#64
@[expose] def treiberNodeBAddr   : BitVec 64 := 0x2020#64

/-- Main thread (`0x1000`): `SYS_clone` worker (`cbz -> treiberWorkerAddr`, error
`tbnz #63 -> treiberFailAddr`), pop-retry loop (`treiberPopAddr`, `cbz -8`), save `x19 := x0`,
`ldr w20, [x19, #8]`, re-push `x19` (`treiberPushAddr`), `str w20, [nodeB + 8]` & push `nodeB`,
`treiberIsEmptyAddr`, `SYS_exit_group(x20)`. -/
@[expose] def treiberMainWords : List (BitVec 32) :=
  [ 0xd281e000#32, 0xf2a00020#32, 0xd2800001#32, 0xd2801b88#32
  , 0xd4000001#32, 0xb4000760#32, 0xb7f80f40#32, 0xd2840000#32
  , 0x94000138#32, 0xb4ffffc0#32, 0xaa0003f3#32, 0xb9400a74#32
  , 0xd2840000#32, 0xaa1303e1#32, 0x940000f2#32, 0xd2840401#32
  , 0xb9000834#32, 0x940000ef#32, 0x940000ae#32, 0xaa1403e0#32
  , 0xd2800bc8#32, 0xd4000001#32
  ]

/-- Worker thread (`0x1100`): store `42` into `[nodeA + 8]`, push `nodeA`, `SYS_exit(0)`. -/
@[expose] def treiberWorkerWords : List (BitVec 32) :=
  [ 0xd2840000#32, 0xd2840201#32, 0xd2800542#32, 0xb9000822#32
  , 0x940000bc#32, 0xd2800000#32, 0xd2800ba8#32, 0xd4000001#32
  ]

/-- Clone-failure exit stub at `treiberFailAddr` (`0x1200`): `SYS_exit_group(11)`. -/
@[expose] def treiberFailWords : List (BitVec 32) :=
  [ 0xd2800160#32, 0xd2800bc8#32, 0xd4000001#32 ]

@[expose] def treiberCodeSegs : List (BitVec 64 × List (BitVec 8)) :=
  [ (treiberMainAddr, wordsToBytes treiberMainWords), (treiberWorkerAddr, wordsToBytes treiberWorkerWords)
  , (treiberFailAddr, wordsToBytes treiberFailWords), (treiberIsEmptyAddr, wordsToBytes treiberIsEmptyWords)
  , (treiberPushAddr, wordsToBytes treiberPushWords), (treiberPopAddr, wordsToBytes treiberPopWords)
  ]

@[expose] def treiberLookupCodeSeg :
    List (BitVec 64 × List (BitVec 8)) → BitVec 64 → Option (BitVec 8)
  | [], _ => none
  | (base, bs) :: rest, a =>
      if h : (a - base).toNat < bs.length then some (bs[(a - base).toNat]'h)
      else treiberLookupCodeSeg rest a

@[expose] def treiberInitPerm (a : BitVec 64) : Option Perm :=
  if 0x1000 ≤ a.toNat ∧ a.toNat < 0x1800 then some Perm.rx
  else if 0x2000 ≤ a.toNat ∧ a.toNat < 0x2030 then some Perm.rw
  else none

@[expose] def treiberInitBytes (a : BitVec 64) : BitVec 8 :=
  (treiberLookupCodeSeg treiberCodeSegs a).getD 0#8

@[expose] def treiberInitFds (fd : BitVec 64) : Option FdEntry :=
  if fd == 0#64 then some { accMode := .rdonly, kind := .stdio }
  else if fd == 1#64 || fd == 2#64 then some { accMode := .wronly, kind := .stdio }
  else none

@[expose] def treiberInitState : Arm64.State :=
  { sp := 0x4000#64
  , pc := treiberMainAddr
  , mem := Mem.ofFn treiberInitBytes treiberInitPerm
  , os := { fs := AsmCore.Process.initFsState {} }
  , cpu := CpuProfile.armv8_1
  }

/-- Process exit postcondition for the TreiberStack example:
clean exit (`signal = none`, empty `stdout`/`stderr`), exit code `42` when `SYS_clone` spawned the
worker or `11` (`EAGAIN`) when `SYS_clone` failed. -/
@[expose] def treiberExitSpec (_ms' : MtState) (term : TermOutcome) (_tr : List Arm64.Effect) : Prop :=
  ∃ out,
    term = .exited out ∧
    out.signal = none ∧
    out.stdout = [] ∧
    out.stderr = [] ∧
    (out.exitCode = 42#64 ∨ out.exitCode = 11#64)

@[expose] def treiberOutcomePost (out : ProcessOutcome) : Prop :=
  out.signal = none ∧
  out.stdout = [] ∧
  out.stderr = [] ∧
  (out.exitCode = 42#64 ∨ out.exitCode = 11#64)

end

/-! ## 2. Ghost Camera, BI Helpers, Resource Bundles, and Stepping Combinators -/

private abbrev TreiberExExtra : Nat → Iris.GFunctor :=
  consExtra TreiberGhostUR emptyExtra

private abbrev TreiberProp := MtIPropFor TreiberExExtra

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Associative (BIBase.sep (PROP := MtIPropFor Extra)) where
  assoc _ _ _ := Iris.BI.sep_assoc.to_eq

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Commutative (BIBase.sep (PROP := MtIPropFor Extra)) where
  comm _ _ := Iris.BI.sep_comm.to_eq

private theorem ent_drop {P Q : TreiberProp} (D : TreiberProp) (h : P = iprop(Q ∗ D)) : P ⊢ Q :=
  h ▸ Iris.BI.sep_elim_left

private theorem ent_wand {P Q R : TreiberProp} (h : iprop(P ∗ Q) ⊢ R) : P ⊢ iprop(Q -∗ R) :=
  Iris.BI.wand_intro_left (by rw [show iprop(Q ∗ P) = iprop(P ∗ Q) by ac_rfl]; exact h)

private theorem sep_dup_l {P Q : TreiberProp} [Persistent P] : iprop(P ∗ Q) ⊢ iprop(P ∗ P ∗ Q) :=
  Iris.BI.entails_trans (Iris.BI.sep_mono_left Iris.BI.persistent_sep_dup.1) (.of_eq (by ac_rfl))

private theorem sep_dup_apply {P Q R : TreiberProp} [Persistent P] (h : P ⊢ R) :
    iprop(P ∗ Q) ⊢ iprop(R ∗ P ∗ Q) :=
  Iris.BI.entails_trans sep_dup_l (Iris.BI.sep_mono_left h)

private theorem sep_dup2 {P Q R1 R2 : TreiberProp} [Persistent P] (h1 : P ⊢ R1) (h2 : P ⊢ R2) :
    iprop(P ∗ Q) ⊢ iprop(R1 ∗ R2 ∗ P ∗ Q) :=
  Iris.BI.entails_trans (sep_dup_apply h1) (Iris.BI.sep_mono_right (sep_dup_apply h2))

private theorem sep_dup_drop2 {P Q R1 R2 : TreiberProp} [Persistent P] (h1 : P ⊢ R1) (h2 : P ⊢ R2) :
    iprop(P ∗ Q) ⊢ iprop(R1 ∗ R2 ∗ Q) :=
  Iris.BI.entails_trans (sep_dup_apply h1) (Iris.BI.sep_mono_right (Iris.BI.sep_mono_left h2))

private theorem sep_pure_l {φ : Prop} {P Q : TreiberProp} (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  Iris.BI.entails_trans (Iris.BI.and_intro Iris.BI.sep_elim_left Iris.BI.sep_elim_right)
    (Iris.BI.pure_elim_left h)

private theorem sep_pure_intro_l {φ : Prop} {P Q : TreiberProp} (hφ : φ) (h : P ⊢ Q) :
    P ⊢ iprop(⌜φ⌝ ∗ Q) :=
  Iris.BI.entails_trans Iris.BI.emp_sep.2 (Iris.BI.sep_mono (Iris.BI.pure_intro hφ) h)

private theorem sep_exists_l {α : Type} {Φ : α → TreiberProp} {P Q : TreiberProp}
    (h : ∀ x, iprop(Φ x ∗ P) ⊢ Q) : iprop((∃ x, Φ x) ∗ P) ⊢ Q :=
  Iris.BI.entails_trans Iris.BI.sep_exists_right.mp (Iris.BI.exists_elim h)

private theorem wpStop_loeb_at {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {P : TreiberProp}
    (h : iprop(▷ (P -∗ wpStop Program.pureMem stop tid E pc) ∗ P) ⊢
      wpStop Program.pureMem stop tid E pc) :
    P ⊢ wpStop Program.pureMem stop tid E pc := by
  have hall : (iprop(emp) : TreiberProp) ⊢ iprop(P -∗ wpStop Program.pureMem stop tid E pc) :=
    mtU_loeb (ent_wand h)
  exact Iris.BI.entails_trans Iris.BI.emp_sep.mpr
    (Iris.BI.entails_trans (Iris.BI.sep_mono hall .rfl) Iris.BI.wand_elim_left)

/-- Per-node payload transferred through the Treiber stack: exclusive ownership of the 32-bit
payload word at `n + 8` holding `42#32`. -/
private def treiberNodePayload (n : BitVec 64) : TreiberProp :=
  iprop(∃ v : BitVec 32, ptsTo32 (n + 8#64) (.own 1) v ∗ ⌜v = 42#32⌝)

local notation "treiberInv " γ:arg =>
  isTreiberStack (Extra := TreiberExExtra) nsRoot γ treiberHeadAddr treiberNodePayload

private theorem treiberNodePayload_intro (n : BitVec 64) :
    ptsTo32 (Extra := TreiberExExtra) (n + 8#64) (.own 1) 42#32 ⊢ treiberNodePayload n := by
  unfold treiberNodePayload
  exact Iris.BI.entails_trans (Iris.BI.entails_trans (sep_pure_intro_l rfl .rfl) (.of_eq (by ac_rfl)))
    (Iris.BI.exists_intro 42#32)

private theorem treiberNodePayload_elim {n : BitVec 64} {R Q : TreiberProp}
    (h : iprop(ptsTo32 (n + 8#64) (.own 1) 42#32 ∗ R) ⊢ Q) :
    iprop(treiberNodePayload n ∗ R) ⊢ Q := by
  unfold treiberNodePayload
  refine sep_exists_l fun v => Iris.BI.entails_trans (.of_eq (by ac_rfl :
    iprop((ptsTo32 (n + 8#64) (.own 1) v ∗ ⌜v = 42#32⌝) ∗ R) =
    iprop(⌜v = 42#32⌝ ∗ (ptsTo32 (n + 8#64) (.own 1) v ∗ R)))) (sep_pure_l fun hv => hv ▸ h)

/-- Persistent bundle of all six code regions plus `erasedTrace`. -/
private def treiberCodeBundle : TreiberProp :=
  iprop(codeWords treiberMainAddr treiberMainWords ∗
        codeWords treiberWorkerAddr treiberWorkerWords ∗
        codeWords treiberFailAddr treiberFailWords ∗
        codeWords treiberIsEmptyAddr treiberIsEmptyWords ∗
        codeWords treiberPushAddr treiberPushWords ∗
        codeWords treiberPopAddr treiberPopWords ∗
        erasedTrace)

private instance : Persistent treiberCodeBundle := by unfold treiberCodeBundle; infer_instance

private def mainIoBundle : TreiberProp :=
  iprop(ownMtFrag (atTid mainTid (fragStdout [])) ∗ ownMtFrag (atTid mainTid (fragStderr [])) ∗
        ownMtFrag (atTid mainTid (fragFsEntries (.own 1) treiberInitState.fs.entries)))

private def mainThreadMeta : TreiberProp :=
  iprop(tpidrOwnAt mainTid .discard 0#64 ∗ ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
        ownMtFrag (atTid mainTid (fragSigMask 0#64)))

private theorem proj_r {A B C : TreiberProp} (h : B ⊢ C) : iprop(A ∗ B) ⊢ C :=
  Iris.BI.entails_trans Iris.BI.sep_elim_right h

private theorem treiberCodeBundle_main : treiberCodeBundle ⊢ codeWords treiberMainAddr treiberMainWords := Iris.BI.sep_elim_left
private theorem treiberCodeBundle_worker : treiberCodeBundle ⊢ codeWords treiberWorkerAddr treiberWorkerWords := proj_r Iris.BI.sep_elim_left
private theorem treiberCodeBundle_fail : treiberCodeBundle ⊢ codeWords treiberFailAddr treiberFailWords := proj_r (proj_r Iris.BI.sep_elim_left)
private theorem treiberCodeBundle_isEmpty : treiberCodeBundle ⊢ codeWords treiberIsEmptyAddr treiberIsEmptyWords := proj_r (proj_r (proj_r Iris.BI.sep_elim_left))
private theorem treiberCodeBundle_push : treiberCodeBundle ⊢ codeWords treiberPushAddr treiberPushWords := proj_r (proj_r (proj_r (proj_r Iris.BI.sep_elim_left)))
private theorem treiberCodeBundle_pop : treiberCodeBundle ⊢ codeWords treiberPopAddr treiberPopWords := proj_r (proj_r (proj_r (proj_r (proj_r Iris.BI.sep_elim_left))))
private theorem treiberCodeBundle_trace : treiberCodeBundle ⊢ erasedTrace := proj_r (proj_r (proj_r (proj_r (proj_r Iris.BI.sep_elim_right))))

private theorem step_tot_run
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {base pc pc' : BitVec 64} {ws : List (BitVec 32)} {w : BitVec 32} {P Q R : TreiberProp}
    (hseg : treiberCodeBundle ⊢ codeWords base ws)
    (i : Nat) (hget : ws[i]? = some w) (haddr : pc = base + BitVec.ofNat 64 (4 * i))
    (hstep : iprop(codeWord pc w ∗ P ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot Program.pureMem stop (wpModeStop .div Program.pureMem stop) tid E pc
        (fun tn => iprop(⌜tn = .runnable pc'⌝ ∗ Q)))
    (hcont : iprop(treiberCodeBundle ∗ Q ∗ R) ⊢ wpStop Program.pureMem stop tid E pc') :
    iprop(treiberCodeBundle ∗ P ∗ R) ⊢ wpStop Program.pureMem stop tid E pc := by
  have hcw : treiberCodeBundle ⊢ codeWord pc w := Iris.BI.entails_trans hseg (codeWords_lookup i hget haddr)
  rw [← wpModeStop_div]
  refine wpModeStop_step_run (m := .div) (prog := Program.pureMem) (stop := stop)
    (A := iprop(codeWord pc w ∗ P ∗ erasedTrace)) (B := Q) (R := iprop(treiberCodeBundle ∗ R)) hstep
    (Iris.BI.entails_trans (sep_dup2 hcw treiberCodeBundle_trace) (.of_eq (by ac_rfl))) ?_
  rw [wpModeStop_div, show iprop(Q ∗ treiberCodeBundle ∗ R) = iprop(treiberCodeBundle ∗ Q ∗ R) by ac_rfl]
  exact hcont

/-- Step a single pure register/branch instruction fetched from `treiberCodeBundle`. -/
private theorem step_pure
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {base pc pc' : BitVec 64} {ws : List (BitVec 32)} {w : BitVec 32}
    {rb rb' : MachineRegs} {R : TreiberProp}
    (hseg : treiberCodeBundle ⊢ codeWords base ws)
    (i : Nat) (hget : ws[i]? = some w) (haddr : pc = base + BitVec.ofNat 64 (4 * i))
    (halign : pc.toNat % 4 = 0) (heval : evalPureWord? pc w rb = some (pc', rb'))
    (hcont : iprop(treiberCodeBundle ∗ regsOwnAt tid rb' ∗ R) ⊢ wpStop Program.pureMem stop tid E pc') :
    iprop(treiberCodeBundle ∗ regsOwnAt tid rb ∗ R) ⊢ wpStop Program.pureMem stop tid E pc :=
  step_tot_run hseg i hget haddr (wpOneStep_evalPureWord halign heval) hcont

/-- Step a single pure register instruction while stripping one `▷ L` (for Löb retry loops). -/
private theorem step_pure_later
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {base pc pc' : BitVec 64} {ws : List (BitVec 32)} {w : BitVec 32}
    {rb rb' : MachineRegs} {L R : TreiberProp}
    (hseg : treiberCodeBundle ⊢ codeWords base ws)
    (i : Nat) (hget : ws[i]? = some w) (haddr : pc = base + BitVec.ofNat 64 (4 * i))
    (halign : pc.toNat % 4 = 0) (heval : evalPureWord? pc w rb = some (pc', rb'))
    (hcont : iprop(treiberCodeBundle ∗ regsOwnAt tid rb' ∗ L ∗ R) ⊢ wpStop Program.pureMem stop tid E pc') :
    iprop(treiberCodeBundle ∗ regsOwnAt tid rb ∗ ▷ L ∗ R) ⊢ wpStop Program.pureMem stop tid E pc :=
  wpStop_step_run_later (prog := Program.pureMem) (stop := stop)
    (A := iprop(codeWord pc w ∗ regsOwnAt tid rb ∗ erasedTrace))
    (B := iprop(regsOwnAt tid rb')) (L := L) (R := iprop(treiberCodeBundle ∗ R))
    (wpOneStep_evalPureWord halign heval)
    (Iris.BI.entails_trans (sep_dup2 (Iris.BI.entails_trans hseg (codeWords_lookup i hget haddr))
      treiberCodeBundle_trace) (.of_eq (by ac_rfl)))
    (Iris.BI.entails_trans (ent_drop iprop((£ 1 : TreiberProp)) (by ac_rfl)) hcont)

/-- Step a 32-bit unsigned-offset load (`LDR Wt, [Xn, #off]`). -/
private theorem step_ldr32
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {base pc pc' ea off : BitVec 64} {ws : List (BitVec 32)} {w v : BitVec 32}
    {rn rt : Reg} {dq : DFrac} {rb : MachineRegs} {R : TreiberProp}
    (hseg : treiberCodeBundle ⊢ codeWords base ws)
    (i : Nat) (hget : ws[i]? = some w) (haddr : pc = base + BitVec.ofNat 64 (4 * i))
    (halign : pc.toNat % 4 = 0) (hpc' : pc + 4#64 = pc')
    (hdec : _root_.Arm64.decode w = some (.ldr .W32 .W32 false rt (.Offset rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + off = ea)
    (hcont : iprop(treiberCodeBundle ∗ regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) ∗
                   ptsTo32 ea dq v ∗ R) ⊢ wpStop Program.pureMem stop tid E pc') :
    iprop(treiberCodeBundle ∗ regsOwnAt tid rb ∗ ptsTo32 ea dq v ∗ R) ⊢
      wpStop Program.pureMem stop tid E pc := by
  subst hpc'
  refine Iris.BI.entails_trans (.of_eq (by ac_rfl :
    iprop(treiberCodeBundle ∗ regsOwnAt tid rb ∗ ptsTo32 ea dq v ∗ R) =
    iprop(treiberCodeBundle ∗ (regsOwnAt tid rb ∗ ptsTo32 ea dq v) ∗ R)))
    (step_tot_run hseg i hget haddr
      (Iris.BI.entails_trans (.of_eq (by ac_rfl)) (wpOneStep_ldr32 halign hdec hrn hea))
      (Iris.BI.entails_trans (.of_eq (by ac_rfl)) hcont))

/-- Step a 32-bit unsigned-offset store (`STR Wt, [Xn, #off]`). -/
private theorem step_str32
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    {base pc pc' ea off : BitVec 64} {ws : List (BitVec 32)} {w old : BitVec 32}
    {rn rt : Reg} {rb : MachineRegs} {r : ExclRes} {R : TreiberProp}
    (hseg : treiberCodeBundle ⊢ codeWords base ws)
    (i : Nat) (hget : ws[i]? = some w) (haddr : pc = base + BitVec.ofNat 64 (4 * i))
    (halign : pc.toNat % 4 = 0) (hpc' : pc + 4#64 = pc')
    (hdec : _root_.Arm64.decode w = some (.str .W32 rt (.Offset rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + off = ea)
    (hcont : iprop(treiberCodeBundle ∗ regsOwnAt tid rb ∗
                   ptsTo32 ea (.own 1) ((rb.readReg64 rt).truncate 32) ∗ exclMonAt tid none ∗ R) ⊢
      wpStop Program.pureMem stop tid E pc') :
    iprop(treiberCodeBundle ∗ regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) old ∗ exclMonAt tid r ∗ R) ⊢
      wpStop Program.pureMem stop tid E pc := by
  subst hpc'
  refine Iris.BI.entails_trans (.of_eq (by ac_rfl :
    iprop(treiberCodeBundle ∗ regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) old ∗ exclMonAt tid r ∗ R) =
    iprop(treiberCodeBundle ∗ (regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) old ∗ exclMonAt tid r) ∗ R)))
    (step_tot_run hseg i hget haddr
      (Iris.BI.entails_trans (.of_eq (by ac_rfl)) (wpOneStep_str32 halign hdec hrn hea))
      (Iris.BI.entails_trans (.of_eq (by ac_rfl)) hcont))

private theorem sep_mono_r4 {A1 A2 A3 A4 P Q : TreiberProp} (h : P ⊢ Q) :
    iprop(A1 ∗ A2 ∗ A3 ∗ A4 ∗ P) ⊢ iprop(A1 ∗ A2 ∗ A3 ∗ A4 ∗ Q) :=
  Iris.BI.sep_mono_right (Iris.BI.sep_mono_right (Iris.BI.sep_mono_right (Iris.BI.sep_mono_right h)))
private theorem sep_mono_r6 {A1 A2 A3 A4 A5 A6 P Q : TreiberProp} (h : P ⊢ Q) :
    iprop(A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ P) ⊢ iprop(A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ Q) :=
  sep_mono_r4 (Iris.BI.sep_mono_right (Iris.BI.sep_mono_right h))
private theorem sep_mono_r7 {A1 A2 A3 A4 A5 A6 A7 P Q : TreiberProp} (h : P ⊢ Q) :
    iprop(A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ P) ⊢ iprop(A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ Q) :=
  sep_mono_r6 (Iris.BI.sep_mono_right h)
private theorem sep_mono_r8 {A1 A2 A3 A4 A5 A6 A7 A8 P Q : TreiberProp} (h : P ⊢ Q) :
    iprop(A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ P) ⊢ iprop(A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ Q) :=
  sep_mono_r7 (Iris.BI.sep_mono_right h)

private theorem step_treiber_push
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {γ : Iris.GName}
    {nodeAddr : BitVec 64} {rb : MachineRegs} {r : ExclRes} {R : TreiberProp}
    (hx0 : rb.x0 = treiberHeadAddr) (hx1 : rb.x1 = nodeAddr)
    (hcont : ∀ rb', PreservesCalleeRegs rb rb' → rb'.x0 = treiberHeadAddr → rb'.x1 = nodeAddr →
      iprop(treiberCodeBundle ∗ regsOwnAt tid rb' ∗ exclMonAt tid none ∗ treiberInv γ ∗ R) ⊢
        wpStop Program.pureMem stop tid ⊤ rb.x30) :
    iprop(treiberCodeBundle ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ treiberInv γ ∗
          treiberPermit γ 1 ∗ treiberNodeTok γ nodeAddr ∗ ptsTo32 (nodeAddr + 8#64) (.own 1) 42#32 ∗ R) ⊢
      wpStop Program.pureMem stop tid ⊤ treiberPushAddr := by
  refine Iris.BI.entails_trans ?_
    (treiberStack_push (Extra := TreiberExExtra) (prog := Program.pureMem) (stop := stop)
      (tid := tid) (N := nsRoot) (E := ⊤) (γ := γ) (headAddr := treiberHeadAddr)
      (nodeAddr := nodeAddr) (pushPc := treiberPushAddr) (P := treiberNodePayload)
      (rb := rb) (r := r) (by decide) (Namespace.sub_top nsRoot) hx0 hx1)
  refine Iris.BI.entails_trans ?_
    (sep_mono_r8 (P := iprop(treiberCodeBundle ∗ treiberInv γ ∗ R))
      (Iris.BI.forall_intro fun rb' => ent_wand (ent_wand (ent_wand ?_))))
  · refine Iris.BI.entails_trans (sep_dup2 treiberCodeBundle_push treiberCodeBundle_trace) ?_
    refine Iris.BI.entails_trans (.of_eq (by ac_rfl : _ =
      iprop(treiberInv γ ∗ ptsTo32 (nodeAddr + 8#64) (.own 1) 42#32 ∗
        (codeWords treiberPushAddr treiberPushWords ∗ erasedTrace ∗ treiberCodeBundle ∗
         regsOwnAt tid rb ∗ exclMonAt tid r ∗ treiberPermit γ 1 ∗ treiberNodeTok γ nodeAddr ∗ R)))) ?_
    refine Iris.BI.entails_trans sep_dup_l ?_
    exact Iris.BI.entails_trans (Iris.BI.sep_mono_right (Iris.BI.sep_mono_right
      (Iris.BI.sep_mono_left (treiberNodePayload_intro nodeAddr)))) (.of_eq (by ac_rfl))
  · rw [show iprop((((treiberCodeBundle ∗ treiberInv γ ∗ R) ∗
            ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = treiberHeadAddr ∧ rb'.x1 = nodeAddr⌝) ∗
            regsOwnAt tid rb') ∗ exclMonAt tid none) =
          iprop(⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = treiberHeadAddr ∧ rb'.x1 = nodeAddr⌝ ∗
            (treiberCodeBundle ∗ regsOwnAt tid rb' ∗ exclMonAt tid none ∗ treiberInv γ ∗ R)) by ac_rfl]
    exact sep_pure_l fun ⟨hp, hx0', hx1'⟩ => hcont rb' hp hx0' hx1'

private theorem step_treiber_pop
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {γ : Iris.GName}
    {rb : MachineRegs} {r : ExclRes} {R : TreiberProp} (hx0 : rb.x0 = treiberHeadAddr)
    (hEmpty : ∀ rb' r', PreservesCalleeRegs rb rb' → rb'.x0 = 0#64 →
      iprop(treiberCodeBundle ∗ regsOwnAt tid rb' ∗ exclMonAt tid r' ∗
            treiberInv γ ∗ treiberPermit γ 1 ∗ R) ⊢ wpStop Program.pureMem stop tid ⊤ rb.x30)
    (hSome : ∀ rb' r', PreservesCalleeRegs rb rb' → rb'.x0 ≠ 0#64 → lfValidNode rb'.x0 →
      iprop(treiberCodeBundle ∗ regsOwnAt tid rb' ∗ exclMonAt tid r' ∗ treiberInv γ ∗
            treiberNodeTok γ rb'.x0 ∗ treiberNodePayload rb'.x0 ∗ R) ⊢
        wpStop Program.pureMem stop tid ⊤ rb.x30) :
    iprop(treiberCodeBundle ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          treiberInv γ ∗ treiberPermit γ 1 ∗ R) ⊢
      wpStop Program.pureMem stop tid ⊤ treiberPopAddr := by
  refine Iris.BI.entails_trans ?_
    (treiberStack_pop (Extra := TreiberExExtra) (prog := Program.pureMem) (stop := stop)
      (tid := tid) (N := nsRoot) (E := ⊤) (γ := γ) (headAddr := treiberHeadAddr)
      (popPc := treiberPopAddr) (P := treiberNodePayload) (rb := rb) (r := r)
      (by decide) (Namespace.sub_top nsRoot) hx0)
  refine Iris.BI.entails_trans ?_
    (sep_mono_r6 (P := iprop(treiberCodeBundle ∗ treiberInv γ ∗ R))
      (Iris.BI.forall_intro fun rb' => Iris.BI.forall_intro fun r' =>
        ent_wand (ent_wand (ent_wand (ent_wand ?_)))))
  · refine Iris.BI.entails_trans (sep_dup2 treiberCodeBundle_pop treiberCodeBundle_trace) ?_
    refine Iris.BI.entails_trans (.of_eq (by ac_rfl : _ =
      iprop(treiberInv γ ∗ (codeWords treiberPopAddr treiberPopWords ∗ erasedTrace ∗ treiberCodeBundle ∗
        regsOwnAt tid rb ∗ exclMonAt tid r ∗ treiberPermit γ 1 ∗ R)))) ?_
    exact Iris.BI.entails_trans sep_dup_l (.of_eq (by ac_rfl))
  · rw [show iprop(((((treiberCodeBundle ∗ treiberInv γ ∗ R) ∗ ⌜PreservesCalleeRegs rb rb'⌝) ∗
            regsOwnAt tid rb') ∗ exclMonAt tid r') ∗
            ((⌜rb'.x0 = 0#64⌝ ∗ treiberPermit γ 1) ∨
             (⌜rb'.x0 ≠ 0#64 ∧ lfValidNode rb'.x0⌝ ∗
              treiberNodeTok γ rb'.x0 ∗ treiberNodePayload rb'.x0))) =
          iprop(⌜PreservesCalleeRegs rb rb'⌝ ∗
            (((⌜rb'.x0 = 0#64⌝ ∗ treiberPermit γ 1) ∨
              (⌜rb'.x0 ≠ 0#64 ∧ lfValidNode rb'.x0⌝ ∗
               treiberNodeTok γ rb'.x0 ∗ treiberNodePayload rb'.x0)) ∗
             (treiberCodeBundle ∗ regsOwnAt tid rb' ∗ exclMonAt tid r' ∗ treiberInv γ ∗ R))) by ac_rfl]
    refine sep_pure_l fun hcal => Iris.BI.entails_trans (Iris.BI.sep_mono_left (Iris.BI.or_elim ?_ ?_)) Iris.BI.wand_elim_left
    · refine ent_wand ?_
      rw [show iprop((⌜rb'.x0 = 0#64⌝ ∗ treiberPermit γ 1) ∗
                (treiberCodeBundle ∗ regsOwnAt tid rb' ∗ exclMonAt tid r' ∗ treiberInv γ ∗ R)) =
            iprop(⌜rb'.x0 = 0#64⌝ ∗ (treiberCodeBundle ∗ regsOwnAt tid rb' ∗ exclMonAt tid r' ∗
              treiberInv γ ∗ treiberPermit γ 1 ∗ R)) by ac_rfl]
      exact sep_pure_l fun hz => hEmpty rb' r' hcal hz
    · refine ent_wand ?_
      rw [show iprop((⌜rb'.x0 ≠ 0#64 ∧ lfValidNode rb'.x0⌝ ∗
                treiberNodeTok γ rb'.x0 ∗ treiberNodePayload rb'.x0) ∗
                (treiberCodeBundle ∗ regsOwnAt tid rb' ∗ exclMonAt tid r' ∗ treiberInv γ ∗ R)) =
            iprop(⌜rb'.x0 ≠ 0#64 ∧ lfValidNode rb'.x0⌝ ∗ (treiberCodeBundle ∗ regsOwnAt tid rb' ∗
              exclMonAt tid r' ∗ treiberInv γ ∗ treiberNodeTok γ rb'.x0 ∗
              treiberNodePayload rb'.x0 ∗ R)) by ac_rfl]
      exact sep_pure_l fun ⟨hne, hval⟩ => hSome rb' r' hcal hne hval

private theorem step_treiber_isEmpty
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {γ : Iris.GName}
    {rb : MachineRegs} {R : TreiberProp} (hx0 : rb.x0 = treiberHeadAddr)
    (hcont : ∀ rb', PreservesCalleeRegs rb rb' → (rb'.x0 = 0#64 ∨ rb'.x0 = 1#64) →
      iprop(treiberCodeBundle ∗ regsOwnAt tid rb' ∗ R) ⊢ wpStop Program.pureMem stop tid ⊤ rb.x30) :
    iprop(treiberCodeBundle ∗ regsOwnAt tid rb ∗ treiberInv γ ∗ R) ⊢
      wpStop Program.pureMem stop tid ⊤ treiberIsEmptyAddr := by
  rw [← wpModeStop_div]
  refine Iris.BI.entails_trans ?_
    (treiberStack_isEmpty (Extra := TreiberExExtra) (m := .div) (prog := Program.pureMem)
      (stop := stop) (tid := tid) (N := nsRoot) (E := ⊤) (γ := γ) (headAddr := treiberHeadAddr)
      (isEmptyPc := treiberIsEmptyAddr) (P := treiberNodePayload) (rb := rb)
      (by decide) (Namespace.sub_top nsRoot) hx0)
  refine Iris.BI.entails_trans
    (Iris.BI.entails_trans (sep_dup2 treiberCodeBundle_isEmpty treiberCodeBundle_trace) (.of_eq (by ac_rfl)))
    (sep_mono_r4 (P := iprop(treiberCodeBundle ∗ R)) (Iris.BI.forall_intro fun rb' => ent_wand (ent_wand ?_)))
  rw [wpModeStop_div, show iprop(((treiberCodeBundle ∗ R) ∗
        ⌜PreservesCalleeRegs rb rb' ∧ (rb'.x0 = 0#64 ∨ rb'.x0 = 1#64)⌝) ∗ regsOwnAt tid rb') =
      iprop(⌜PreservesCalleeRegs rb rb' ∧ (rb'.x0 = 0#64 ∨ rb'.x0 = 1#64)⌝ ∗
        (treiberCodeBundle ∗ regsOwnAt tid rb' ∗ R)) by ac_rfl]
  exact sep_pure_l fun ⟨hp, hret⟩ => hcont rb' hp hret

/-! ## 3. Ghost Setup, Pure Instruction Evaluators, and Thread WP Proofs -/

private theorem registerNode_fupd {γ : Iris.GName} {nodeAddr : BitVec 64} {R : TreiberProp}
    (hvalid : lfValidNode nodeAddr) :
    iprop(treiberInv γ ∗ ptsTo64 nodeAddr (.own 1) 0#64 ∗ R) ⊢
      |={⊤, ⊤}=> iprop(treiberInv γ ∗ treiberNodeTok γ nodeAddr ∗ R) := by
  have hreg := treiberStack_registerNode (Extra := TreiberExExtra) nsRoot ⊤
    (γ := γ) (headAddr := treiberHeadAddr) (nodeAddr := nodeAddr) (initLink := 0#64)
    (P := treiberNodePayload) (Namespace.sub_top nsRoot) hvalid
  refine Iris.BI.entails_trans ?_ (Iris.fupd_mono (.of_eq (by ac_rfl :
    iprop(treiberNodeTok γ nodeAddr ∗ (treiberInv γ ∗ R)) = iprop(treiberInv γ ∗ treiberNodeTok γ nodeAddr ∗ R))))
  refine Iris.BI.entails_trans ?_ fupd_frame_r
  refine Iris.BI.entails_trans ?_ (Iris.BI.sep_mono_left hreg)
  exact Iris.BI.entails_trans sep_dup_l (.of_eq (by ac_rfl))

/-- Allocate the Treiber stack invariant on `treiberHeadAddr`, register both `nodeA` and `nodeB`,
and split four single-operation permits for the two threads. -/
private theorem treiber_setup_fupd :
    iprop(mtCpuLse (Extra := TreiberExExtra) ∗
          ptsTo64 treiberHeadAddr (.own 1) 0#64 ∗
          ptsTo64 treiberNodeAAddr (.own 1) 0#64 ∗
          ptsTo64 treiberNodeBAddr (.own 1) 0#64) ⊢
      |={⊤, ⊤}=> iprop(∃ γ : Iris.GName,
        treiberInv γ ∗ treiberPermit γ 1 ∗ treiberPermit γ 1 ∗ treiberPermit γ 1 ∗
        treiberPermit γ 1 ∗ treiberNodeTok γ treiberNodeAAddr ∗ treiberNodeTok γ treiberNodeBAddr) := by
  refine Iris.BI.entails_trans (.of_eq (by ac_rfl :
      iprop(mtCpuLse (Extra := TreiberExExtra) ∗
            ptsTo64 treiberHeadAddr (.own 1) 0#64 ∗
            ptsTo64 treiberNodeAAddr (.own 1) 0#64 ∗
            ptsTo64 treiberNodeBAddr (.own 1) 0#64) =
      iprop((mtCpuLse ∗ ptsTo64 treiberHeadAddr (.own 1) 0#64) ∗
            (ptsTo64 treiberNodeAAddr (.own 1) 0#64 ∗ ptsTo64 treiberNodeBAddr (.own 1) 0#64)))) ?_
  refine Iris.BI.entails_trans (Iris.BI.sep_mono_left (treiberStack_alloc nsRoot ⊤ treiberNodePayload (by decide))) ?_
  refine Iris.BI.entails_trans fupd_frame_r (Iris.fupd_elim (sep_exists_l fun γ => ?_))
  refine Iris.BI.entails_trans (.of_eq (by ac_rfl))
    (Iris.BI.entails_trans (registerNode_fupd (nodeAddr := treiberNodeAAddr)
      (R := iprop(treiberPermit γ treiberMaxOps ∗ ptsTo64 treiberNodeBAddr (.own 1) 0#64))
      ⟨by decide, by decide, by decide⟩) (Iris.fupd_elim ?_))
  refine Iris.BI.entails_trans (.of_eq (by ac_rfl))
    (Iris.BI.entails_trans (registerNode_fupd (nodeAddr := treiberNodeBAddr)
      (R := iprop(treiberNodeTok γ treiberNodeAAddr ∗ treiberPermit γ treiberMaxOps))
      ⟨by decide, by decide, by decide⟩) (Iris.fupd_mono ?_))
  have hperm4 : treiberPermit (Extra := TreiberExExtra) γ treiberMaxOps ⊢
      iprop(treiberPermit γ 1 ∗ treiberPermit γ 1 ∗ treiberPermit γ 1 ∗ treiberPermit γ 1) := by
    rw [show treiberMaxOps = 1 + (1 + (1 + (1 + (treiberMaxOps - 4)))) by decide]
    refine Iris.BI.entails_trans (treiberPermit_split γ 1 _) (Iris.BI.sep_mono_right ?_)
    refine Iris.BI.entails_trans (treiberPermit_split γ 1 _) (Iris.BI.sep_mono_right ?_)
    refine Iris.BI.entails_trans (treiberPermit_split γ 1 _) (Iris.BI.sep_mono_right ?_)
    exact Iris.BI.entails_trans (treiberPermit_split γ 1 _) Iris.BI.sep_elim_left
  refine Iris.BI.entails_trans (.of_eq (by ac_rfl :
      iprop(treiberInv γ ∗ treiberNodeTok γ treiberNodeBAddr ∗
            treiberNodeTok γ treiberNodeAAddr ∗ treiberPermit γ treiberMaxOps) =
      iprop(treiberPermit γ treiberMaxOps ∗
            (treiberInv γ ∗ treiberNodeTok γ treiberNodeAAddr ∗ treiberNodeTok γ treiberNodeBAddr)))) ?_
  exact Iris.BI.entails_trans (Iris.BI.sep_mono_left hperm4)
    (Iris.BI.entails_trans (.of_eq (by ac_rfl)) (Iris.BI.exists_intro γ))

private theorem eval_movk_clone_flags {pc : BitVec 64} {rb : MachineRegs} :
    evalPureWord? pc 0xf2a00020#32 { rb with x0 := 0x0f00#64 } =
      some (pc + 4#64, { rb with x0 := 0x10f00#64 }) := by
  have hdec : _root_.Arm64.decode 0xf2a00020#32 =
      some (.moveWide .W64 .MOVK (.gpr 0#5) 0x0001#16 16) := by decide
  have hval : (0x0f00#64 &&& ~~~(0xffff#64 <<< 16) ||| 0x10000#64) = 0x10f00#64 := by decide
  unfold evalPureWord?; rw [hdec]
  simp only [isPureRegInstr, evalPureInstr?, evalMoveWidePure, MachineRegs.readReg,
    MachineRegs.writeReg, MachineRegs.readReg64, MachineRegs.writeReg64, MachineRegs.readGpr,
    MachineRegs.writeGpr]
  exact congrArg (fun x => some (pc + 4#64, { rb with x0 := x })) hval

private theorem eval_tbnz63_taken {rb : MachineRegs} {x : BitVec 64} (hbit : x.getLsbD 63 = true) :
    evalPureWord? (treiberMainAddr + 0x18#64) 0xb7f80f40#32 { rb with x0 := x } =
      some (treiberFailAddr, { rb with x0 := x }) := by
  have hdec : _root_.Arm64.decode 0xb7f80f40#32 = some (.tbz .W64 true (.gpr 0#5) 63 0x1e8#64) := by decide
  have htarget : treiberMainAddr + 0x18#64 + 0x1e8#64 = treiberFailAddr := by decide
  unfold evalPureWord?; rw [hdec]
  simp [isPureRegInstr, evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr, hbit, htarget]

private theorem eval_tbnz63_not_taken {rb : MachineRegs} {x : BitVec 64} (hbit : x[63] = false) :
    evalPureWord? (treiberMainAddr + 0x18#64) 0xb7f80f40#32 { rb with x0 := x } =
      some (treiberMainAddr + 0x1c#64, { rb with x0 := x }) := by
  have hdec : _root_.Arm64.decode 0xb7f80f40#32 = some (.tbz .W64 true (.gpr 0#5) 63 0x1e8#64) := by decide
  have hnext : treiberMainAddr + 0x18#64 + 4#64 = treiberMainAddr + 0x1c#64 := by decide
  unfold evalPureWord?; rw [hdec]
  simp [isPureRegInstr, evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr, hbit, hnext]

private theorem eval_cbz_pop_zero {rb : MachineRegs} (hx0 : rb.x0 = 0#64) :
    evalPureWord? (treiberMainAddr + 0x24#64) 0xb4ffffc0#32 rb = some (treiberMainAddr + 0x1c#64, rb) := by
  have hdec : _root_.Arm64.decode 0xb4ffffc0#32 = some (.cbz .W64 false (.gpr 0#5) (-8#64)) := by decide
  unfold evalPureWord?; rw [hdec]
  simp only [isPureRegInstr, evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr, hx0]
  simpa using congrArg (fun a => some (a, rb))
    (by decide : treiberMainAddr + 0x24#64 + (-8#64) = treiberMainAddr + 0x1c#64)

private theorem eval_cbz_pop_nonzero {rb : MachineRegs} (hx0 : rb.x0 ≠ 0#64) :
    evalPureWord? (treiberMainAddr + 0x24#64) 0xb4ffffc0#32 rb = some (treiberMainAddr + 0x28#64, rb) := by
  have hdec : _root_.Arm64.decode 0xb4ffffc0#32 = some (.cbz .W64 false (.gpr 0#5) (-8#64)) := by decide
  have hnext : treiberMainAddr + 0x24#64 + 4#64 = treiberMainAddr + 0x28#64 := by decide
  have hne : (rb.x0 == 0#64) = false := by simp [hx0]
  unfold evalPureWord?; rw [hdec]
  simp [isPureRegInstr, evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr, hne, hnext]

private theorem eval_mov_gpr {pc pc' : BitVec 64} {w : BitVec 32} {rd rm : BitVec 5} {rb : MachineRegs}
    (hpc' : pc + 4#64 = pc')
    (hdec : _root_.Arm64.decode w = some (.logicalShift .W64 .ORR (.gpr rd) .xzr (.gpr rm) .LSL 0)) :
    evalPureWord? pc w rb = some (pc', rb.writeGpr rd (rb.readGpr rm)) := by
  subst hpc'; unfold evalPureWord?; rw [hdec]
  simp [isPureRegInstr, evalPureInstr?, evalLogicalShiftPure, evalLogicalPure, shiftVal, shift64,
    applyOptPState, MachineRegs.readReg, MachineRegs.writeReg, MachineRegs.readReg64, MachineRegs.writeReg64]

private theorem eval_mov_x19_x0 {pc pc' : BitVec 64} {rb : MachineRegs} (hpc' : pc + 4#64 = pc') :
    evalPureWord? pc 0xaa0003f3#32 rb = some (pc', { rb with x19 := rb.x0 }) := by
  simpa [MachineRegs.writeGpr, MachineRegs.readGpr] using
    eval_mov_gpr (pc := pc) (w := 0xaa0003f3#32) (rd := 19#5) (rm := 0#5) (rb := rb) hpc' (by decide)

private theorem eval_mov_x1_x19 {pc pc' : BitVec 64} {rb : MachineRegs} (hpc' : pc + 4#64 = pc') :
    evalPureWord? pc 0xaa1303e1#32 rb = some (pc', { rb with x1 := rb.x19 }) := by
  simpa [MachineRegs.writeGpr, MachineRegs.readGpr] using
    eval_mov_gpr (pc := pc) (w := 0xaa1303e1#32) (rd := 1#5) (rm := 19#5) (rb := rb) hpc' (by decide)

private theorem eval_mov_x0_x20 {pc pc' : BitVec 64} {rb : MachineRegs} (hpc' : pc + 4#64 = pc') :
    evalPureWord? pc 0xaa1403e0#32 rb = some (pc', { rb with x0 := rb.x20 }) := by
  simpa [MachineRegs.writeGpr, MachineRegs.readGpr] using
    eval_mov_gpr (pc := pc) (w := 0xaa1403e0#32) (rd := 0#5) (rm := 20#5) (rb := rb) hpc' (by decide)

private theorem eval_cbz_clone_not_taken {rb : MachineRegs} {x : BitVec 64} (hne : x ≠ 0#64) :
    evalPureWord? (treiberMainAddr + 0x14#64) 0xb4000760#32 { rb with x0 := x } =
      some (treiberMainAddr + 0x18#64, { rb with x0 := x }) := by
  have hdec : _root_.Arm64.decode 0xb4000760#32 = some (.cbz .W64 false (.gpr 0#5) 0xec#64) := by decide
  have hnext : treiberMainAddr + 0x14#64 + 4#64 = treiberMainAddr + 0x18#64 := by decide
  have hbeq : (x == 0#64) = false := by simp [hne]
  unfold evalPureWord?; rw [hdec]
  simp [isPureRegInstr, evalPureInstr?, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr, hbeq, hnext]

private theorem treiber_fail_wp {rb : MachineRegs} :
    iprop(treiberCodeBundle ∗ regsOwnAt mainTid rb ∗ singleThread (.own 1) ∗ mainIoBundle) ⊢
      wpStop (Extra := TreiberExExtra) Program.pureMem (termStop treiberExitSpec)
        mainTid ⊤ treiberFailAddr := by
  apply step_pure treiberCodeBundle_fail 0 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (treiberFailAddr + 4#64, { rb with x0 := 11#64 }) by rfl)
  apply step_pure treiberCodeBundle_fail 1 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (treiberFailAddr + 8#64, { rb with x0 := 11#64, x8 := 94#64 }) by rfl)
  have hcw : treiberCodeBundle ⊢ codeWord (treiberFailAddr + 8#64) svc0WordU :=
    Iris.BI.entails_trans treiberCodeBundle_fail (codeWords_lookup 2 rfl (by decide))
  refine Iris.BI.entails_trans
    (Iris.BI.entails_trans (sep_dup_drop2 hcw treiberCodeBundle_trace)
      (.of_eq (by unfold mainIoBundle; ac_rfl)))
    (wpStop_exit_group_single (Extra := TreiberExExtra)
      (prog := Program.pureMem) (Φ_exit := treiberExitSpec) (tid := mainTid) (E := ⊤)
      (pc := treiberFailAddr + 8#64) (rb := { rb with x0 := 11#64, x8 := 94#64 })
      (outBytes := []) (errBytes := []) (dq := .own 1) (sdq := .own 1)
      (entries := treiberInitState.fs.entries) rfl (by decide) rfl ?_)
  intro _ _ _
  have h11 : (11#64 &&& 255#64) = 11#64 := by decide
  exact ⟨_, rfl, rfl, rfl, rfl, Or.inr h11⟩

private theorem treiber_worker_wp
    {stop : MtState → List Arm64.Effect → Prop} {childTid : Tid} (hchild : 2 ≤ childTid)
    {γ : Iris.GName} {rb : MachineRegs} :
    iprop(treiberCodeBundle ∗ regsOwnAt childTid rb ∗ exclMonAt childTid none ∗ treiberInv γ ∗
          treiberPermit γ 1 ∗ treiberNodeTok γ treiberNodeAAddr ∗
          ptsTo32 (treiberNodeAAddr + 8#64) (.own 1) 0#32) ⊢
      wpStop (Extra := TreiberExExtra) Program.pureMem stop childTid ⊤ treiberWorkerAddr := by
  apply step_pure treiberCodeBundle_worker 0 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (treiberWorkerAddr + 4#64, { rb with x0 := treiberHeadAddr }) by rfl)
  apply step_pure treiberCodeBundle_worker 1 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (treiberWorkerAddr + 8#64, { rb with x0 := treiberHeadAddr, x1 := treiberNodeAAddr }) by rfl)
  apply step_pure treiberCodeBundle_worker 2 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (treiberWorkerAddr + 0x0c#64, { rb with x0 := treiberHeadAddr, x1 := treiberNodeAAddr, x2 := 42#64 }) by rfl)
  let rbS := { rb with x0 := treiberHeadAddr, x1 := treiberNodeAAddr, x2 := 42#64 }
  rw [show iprop(treiberCodeBundle ∗ regsOwnAt childTid rbS ∗ exclMonAt childTid none ∗ treiberInv γ ∗
                 treiberPermit γ 1 ∗ treiberNodeTok γ treiberNodeAAddr ∗ ptsTo32 (treiberNodeAAddr + 8#64) (.own 1) 0#32) =
        iprop(treiberCodeBundle ∗ regsOwnAt childTid rbS ∗ ptsTo32 (treiberNodeAAddr + 8#64) (.own 1) 0#32 ∗
              exclMonAt childTid none ∗ (treiberInv γ ∗ treiberPermit γ 1 ∗ treiberNodeTok γ treiberNodeAAddr)) by ac_rfl]
  refine step_str32 (pc' := treiberWorkerAddr + 0x10#64) (rn := .gpr 1#5) (rt := .gpr 2#5) (off := 8#64)
    treiberCodeBundle_worker 3 rfl (by decide) (by decide) (by decide) (by decide) (by decide) rfl ?_
  rw [show (rbS.readReg64 (.gpr 2#5)).truncate 32 = 42#32 by simp [rbS, MachineRegs.readReg64, MachineRegs.readGpr]]
  apply step_pure treiberCodeBundle_worker 4 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (treiberPushAddr, { rbS with x30 := treiberWorkerAddr + 0x14#64 }) by rfl)
  let rbPush := { rbS with x30 := treiberWorkerAddr + 0x14#64 }
  refine Iris.BI.entails_trans (Iris.BI.entails_trans Iris.BI.sep_emp.2 (.of_eq (by ac_rfl)) :
      _ ⊢ iprop(treiberCodeBundle ∗ regsOwnAt childTid rbPush ∗ exclMonAt childTid none ∗ treiberInv γ ∗
                treiberPermit γ 1 ∗ treiberNodeTok γ treiberNodeAAddr ∗
                ptsTo32 (treiberNodeAAddr + 8#64) (.own 1) 42#32 ∗ emp)) ?_
  refine step_treiber_push rfl rfl fun rb1 _ _ _ => ?_
  dsimp only [rbPush]
  refine Iris.BI.entails_trans
    (ent_drop iprop(exclMonAt childTid none ∗ treiberInv γ) (by ac_rfl) : _ ⊢ iprop(treiberCodeBundle ∗ regsOwnAt childTid rb1 ∗ emp)) ?_
  apply step_pure treiberCodeBundle_worker 5 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (treiberWorkerAddr + 0x18#64, { rb1 with x0 := 0#64 }) by rfl)
  apply step_pure treiberCodeBundle_worker 6 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (treiberWorkerAddr + 0x1c#64, { rb1 with x0 := 0#64, x8 := 93#64 }) by rfl)
  have hcw : treiberCodeBundle ⊢ codeWord (treiberWorkerAddr + 0x1c#64) svc0WordU :=
    Iris.BI.entails_trans treiberCodeBundle_worker (codeWords_lookup 7 rfl (by decide))
  exact Iris.BI.entails_trans
    (Iris.BI.entails_trans (sep_dup_drop2 hcw treiberCodeBundle_trace) (ent_drop iprop(emp) (by ac_rfl)))
    (wpStop_exit_thread (Extra := TreiberExExtra) (prog := Program.pureMem) (stop := stop)
      (tid := childTid) (E := ⊤) (pc := treiberWorkerAddr + 0x1c#64)
      (rb := { rb1 with x0 := 0#64, x8 := 93#64 }) rfl
      (by decide) (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : mainTid < 2) hchild)) rfl)

/-- Main thread pop-retry loop at `treiberMainAddr + 0x1c`: loops calling `treiberPopAddr`
until a non-null node is returned, transferring its exclusive `treiberNodeTok` and
`treiberNodePayload` to `hcont` using a single reusable `treiberPermit γ 1`. -/
private theorem treiber_popLoop_wp {stop : MtState → List Arm64.Effect → Prop}
    {γ : Iris.GName} {rb0 : MachineRegs} {r0 : ExclRes} {R : TreiberProp}
    (hcont : ∀ (rb' : MachineRegs) (r' : ExclRes), rb'.x0 ≠ 0#64 → lfValidNode rb'.x0 →
      iprop(treiberCodeBundle ∗ regsOwnAt mainTid rb' ∗ exclMonAt mainTid r' ∗ treiberInv γ ∗
            treiberNodeTok γ rb'.x0 ∗ treiberNodePayload rb'.x0 ∗ R) ⊢
        wpStop Program.pureMem stop mainTid ⊤ (treiberMainAddr + 0x28#64)) :
    iprop(treiberCodeBundle ∗ regsOwnAt mainTid rb0 ∗ exclMonAt mainTid r0 ∗
          treiberInv γ ∗ treiberPermit γ 1 ∗ R) ⊢
      wpStop Program.pureMem stop mainTid ⊤ (treiberMainAddr + 0x1c#64) := by
  let LoopP : TreiberProp :=
    iprop(∃ (rb : MachineRegs) (r : ExclRes),
      treiberCodeBundle ∗ regsOwnAt mainTid rb ∗ exclMonAt mainTid r ∗ treiberInv γ ∗ treiberPermit γ 1 ∗ R)
  refine Iris.BI.entails_trans
    (Iris.BI.exists_intro_trans (PROP := TreiberProp) rb0
      (Iris.BI.exists_intro_trans (PROP := TreiberProp) r0 .rfl) : _ ⊢ LoopP) (wpStop_loeb_at ?_)
  let IH : TreiberProp := iprop(LoopP -∗ wpStop Program.pureMem stop mainTid ⊤ (treiberMainAddr + 0x1c#64))
  change iprop(▷ IH ∗ LoopP) ⊢ _
  rw [show iprop(▷ IH ∗ LoopP) = iprop(LoopP ∗ ▷ IH) by ac_rfl]
  refine sep_exists_l fun rb => sep_exists_l fun r => ?_
  rw [show iprop((treiberCodeBundle ∗ regsOwnAt mainTid rb ∗ exclMonAt mainTid r ∗ treiberInv γ ∗
                  treiberPermit γ 1 ∗ R) ∗ ▷ IH) =
        iprop(treiberCodeBundle ∗ regsOwnAt mainTid rb ∗ ▷ IH ∗
              (exclMonAt mainTid r ∗ treiberInv γ ∗ treiberPermit γ 1 ∗ R)) by ac_rfl]
  apply step_pure_later treiberCodeBundle_main 7 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (treiberMainAddr + 0x20#64, { rb with x0 := treiberHeadAddr }) by rfl)
  apply step_pure treiberCodeBundle_main 8 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (treiberPopAddr, { rb with x0 := treiberHeadAddr, x30 := treiberMainAddr + 0x24#64 }) by rfl)
  let rbPop := { rb with x0 := treiberHeadAddr, x30 := treiberMainAddr + 0x24#64 }
  rw [show iprop(treiberCodeBundle ∗ regsOwnAt mainTid rbPop ∗ IH ∗
                 (exclMonAt mainTid r ∗ treiberInv γ ∗ treiberPermit γ 1 ∗ R)) =
        iprop(treiberCodeBundle ∗ regsOwnAt mainTid rbPop ∗ exclMonAt mainTid r ∗
              treiberInv γ ∗ treiberPermit γ 1 ∗ (IH ∗ R)) by ac_rfl]
  refine step_treiber_pop rfl ?_ ?_
  · intro rb' r' _ hz
    dsimp only [rbPop]
    apply step_pure treiberCodeBundle_main 9 rfl (by decide) (by decide) (eval_cbz_pop_zero hz)
    refine Iris.BI.entails_trans (.of_eq (by ac_rfl : _ =
        iprop(IH ∗ (treiberCodeBundle ∗ regsOwnAt mainTid rb' ∗ exclMonAt mainTid r' ∗
                    treiberInv γ ∗ treiberPermit γ 1 ∗ R)))) ?_
    exact Iris.BI.entails_trans (Iris.BI.sep_mono_right
      (Iris.BI.exists_intro_trans (PROP := TreiberProp) rb'
        (Iris.BI.exists_intro_trans (PROP := TreiberProp) r' .rfl) : _ ⊢ LoopP)) Iris.BI.wand_elim_left
  · intro rb' r' _ hne hval
    dsimp only [rbPop]
    refine Iris.BI.entails_trans (ent_drop IH (by ac_rfl) : _ ⊢
        iprop(treiberCodeBundle ∗ regsOwnAt mainTid rb' ∗ exclMonAt mainTid r' ∗ treiberInv γ ∗
              treiberNodeTok γ rb'.x0 ∗ treiberNodePayload rb'.x0 ∗ R)) ?_
    apply step_pure treiberCodeBundle_main 9 rfl (by decide) (by decide) (eval_cbz_pop_nonzero hne)
    exact hcont rb' r' hne hval

/-- Main thread post-clone continuation at `treiberMainAddr + 0x1c`: pops a node, loads `42`
from `[node + 8]`, re-pushes the popped node (reuse), writes `42` into `[nodeB + 8]` and pushes
`nodeB`, checks `treiberIsEmpty`, and exits via `SYS_exit_group(42)`. -/
private theorem treiber_consumer_wp {γ : Iris.GName} {rb : MachineRegs} :
    iprop(treiberCodeBundle ∗ regsOwnAt mainTid rb ∗ exclMonAt mainTid none ∗ treiberInv γ ∗
          treiberPermit γ 1 ∗ treiberPermit γ 1 ∗ treiberPermit γ 1 ∗
          treiberNodeTok γ treiberNodeBAddr ∗ ptsTo32 (treiberNodeBAddr + 8#64) (.own 1) 0#32 ∗
          multiThreaded ∗ mainIoBundle) ⊢
      wpStop (Extra := TreiberExExtra) Program.pureMem (termStop treiberExitSpec)
        mainTid ⊤ (treiberMainAddr + 0x1c#64) := by
  let Rest0 := iprop(treiberPermit (Extra := TreiberExExtra) γ 1 ∗ treiberPermit γ 1 ∗
                     treiberNodeTok γ treiberNodeBAddr ∗ ptsTo32 (treiberNodeBAddr + 8#64) (.own 1) 0#32 ∗
                     multiThreaded ∗ mainIoBundle)
  change iprop(treiberCodeBundle ∗ regsOwnAt mainTid rb ∗ exclMonAt mainTid none ∗
               treiberInv γ ∗ treiberPermit γ 1 ∗ Rest0) ⊢ _
  refine treiber_popLoop_wp fun rb1 r1 _ _ => ?_
  let node := rb1.x0
  apply step_pure treiberCodeBundle_main 10 rfl (by decide) (by decide)
    (eval_mov_x19_x0 (pc' := treiberMainAddr + 0x2c#64) (by decide))
  let rb2 := { rb1 with x19 := node }
  refine Iris.BI.entails_trans (.of_eq (by ac_rfl : _ =
    iprop(treiberNodePayload node ∗ (treiberCodeBundle ∗ regsOwnAt mainTid rb2 ∗
          exclMonAt mainTid r1 ∗ treiberInv γ ∗ treiberNodeTok γ node ∗ Rest0)))) (treiberNodePayload_elim ?_)
  rw [show iprop(ptsTo32 (node + 8#64) (.own 1) 42#32 ∗ (treiberCodeBundle ∗ regsOwnAt mainTid rb2 ∗
                 exclMonAt mainTid r1 ∗ treiberInv γ ∗ treiberNodeTok γ node ∗ Rest0)) =
        iprop(treiberCodeBundle ∗ regsOwnAt mainTid rb2 ∗ ptsTo32 (node + 8#64) (.own 1) 42#32 ∗
              (exclMonAt mainTid r1 ∗ treiberInv γ ∗ treiberNodeTok γ node ∗ Rest0)) by ac_rfl]
  refine step_ldr32 (pc' := treiberMainAddr + 0x30#64) (rn := .gpr 19#5) (rt := .gpr 20#5) (off := 8#64)
    treiberCodeBundle_main 11 rfl (by decide) (by decide) (by decide) (by decide) (by decide) rfl ?_
  let rb3 := rb2.writeReg .W32 (.gpr 20#5) ((42#32).zeroExtend 64)
  have hrb3_x19 : rb3.x19 = node := by simp [rb3, rb2, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
  have hrb3_x20 : rb3.x20 = 42#64 := by simp [rb3, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
  apply step_pure treiberCodeBundle_main 12 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (treiberMainAddr + 0x34#64, { rb3 with x0 := treiberHeadAddr }) by rfl)
  apply step_pure treiberCodeBundle_main 13 rfl (by decide) (by decide)
    (eval_mov_x1_x19 (pc' := treiberMainAddr + 0x38#64) (by decide))
  apply step_pure treiberCodeBundle_main 14 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (treiberPushAddr, { rb3 with x0 := treiberHeadAddr, x1 := rb3.x19, x30 := treiberMainAddr + 0x3c#64 }) by rfl)
  let rbReuse := { rb3 with x0 := treiberHeadAddr, x1 := rb3.x19, x30 := treiberMainAddr + 0x3c#64 }
  let Rest1 := iprop(treiberPermit (Extra := TreiberExExtra) γ 1 ∗ treiberNodeTok γ treiberNodeBAddr ∗
                     ptsTo32 (treiberNodeBAddr + 8#64) (.own 1) 0#32 ∗ multiThreaded ∗ mainIoBundle)
  refine Iris.BI.entails_trans (.of_eq (by dsimp only [Rest0, Rest1]; ac_rfl) :
      _ ⊢ iprop(treiberCodeBundle ∗ regsOwnAt mainTid rbReuse ∗ exclMonAt mainTid r1 ∗ treiberInv γ ∗
                treiberPermit γ 1 ∗ treiberNodeTok γ node ∗ ptsTo32 (node + 8#64) (.own 1) 42#32 ∗ Rest1)) ?_
  refine step_treiber_push rfl hrb3_x19 fun rb4 hcal4 hx0_4 _ => ?_
  dsimp only [rbReuse]
  have hrb4_x20 : rb4.x20 = 42#64 := hcal4.x20_eq.trans hrb3_x20
  apply step_pure treiberCodeBundle_main 15 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (treiberMainAddr + 0x40#64, { rb4 with x1 := treiberNodeBAddr }) by rfl)
  let rb5 := { rb4 with x1 := treiberNodeBAddr }
  rw [show iprop(treiberCodeBundle ∗ regsOwnAt mainTid rb5 ∗ exclMonAt mainTid none ∗ treiberInv γ ∗ Rest1) =
        iprop(treiberCodeBundle ∗ regsOwnAt mainTid rb5 ∗ ptsTo32 (treiberNodeBAddr + 8#64) (.own 1) 0#32 ∗
              exclMonAt mainTid none ∗ (treiberInv γ ∗ treiberPermit γ 1 ∗ treiberNodeTok γ treiberNodeBAddr ∗
              multiThreaded ∗ mainIoBundle)) by dsimp only [Rest1]; ac_rfl]
  refine step_str32 (pc' := treiberMainAddr + 0x44#64) (rn := .gpr 1#5) (rt := .gpr 20#5) (off := 8#64)
    treiberCodeBundle_main 16 rfl (by decide) (by decide) (by decide) (by decide) (by decide) rfl ?_
  rw [show (rb5.readReg64 (.gpr 20#5)).truncate 32 = 42#32 by simp [rb5, MachineRegs.readReg64, MachineRegs.readGpr, hrb4_x20]]
  apply step_pure treiberCodeBundle_main 17 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (treiberPushAddr, { rb5 with x30 := treiberMainAddr + 0x48#64 }) by rfl)
  let rbPushB := { rb5 with x30 := treiberMainAddr + 0x48#64 }
  refine Iris.BI.entails_trans (.of_eq (by ac_rfl) :
      _ ⊢ iprop(treiberCodeBundle ∗ regsOwnAt mainTid rbPushB ∗ exclMonAt mainTid none ∗ treiberInv γ ∗
                treiberPermit γ 1 ∗ treiberNodeTok γ treiberNodeBAddr ∗
                ptsTo32 (treiberNodeBAddr + 8#64) (.own 1) 42#32 ∗ (multiThreaded ∗ mainIoBundle))) ?_
  refine step_treiber_push hx0_4 rfl fun rb6 hcal6 hx0_6 _ => ?_
  dsimp only [rbPushB]
  have hrb6_x20 : rb6.x20 = 42#64 := hcal6.x20_eq.trans hrb4_x20
  apply step_pure treiberCodeBundle_main 18 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (treiberIsEmptyAddr, { rb6 with x30 := treiberMainAddr + 0x4c#64 }) by rfl)
  let rbEmpty := { rb6 with x30 := treiberMainAddr + 0x4c#64 }
  refine Iris.BI.entails_trans (ent_drop iprop(exclMonAt mainTid none) (by ac_rfl) :
      _ ⊢ iprop(treiberCodeBundle ∗ regsOwnAt mainTid rbEmpty ∗ treiberInv γ ∗ (multiThreaded ∗ mainIoBundle))) ?_
  refine step_treiber_isEmpty hx0_6 fun rb7 hcal7 _ => ?_
  dsimp only [rbEmpty]
  have hrb7_x20 : rb7.x20 = 42#64 := hcal7.x20_eq.trans hrb6_x20
  apply step_pure treiberCodeBundle_main 19 rfl (by decide) (by decide)
    (eval_mov_x0_x20 (pc' := treiberMainAddr + 0x50#64) (by decide))
  let rb8 := { rb7 with x0 := rb7.x20 }
  apply step_pure treiberCodeBundle_main 20 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (treiberMainAddr + 0x54#64, { rb8 with x8 := 94#64 }) by rfl)
  have hcw : treiberCodeBundle ⊢ codeWord (treiberMainAddr + 0x54#64) svc0WordU :=
    Iris.BI.entails_trans treiberCodeBundle_main (codeWords_lookup 21 rfl (by decide))
  refine Iris.BI.entails_trans
    (Iris.BI.entails_trans (sep_dup_drop2 hcw treiberCodeBundle_trace) (.of_eq (by unfold mainIoBundle; ac_rfl)))
    (wpStop_exit_group_multi (Extra := TreiberExExtra) (prog := Program.pureMem) (Φ_exit := treiberExitSpec)
      (tid := mainTid) (E := ⊤) (pc := treiberMainAddr + 0x54#64) (rb := { rb8 with x8 := 94#64 })
      (outBytes := []) (errBytes := []) (dq := .own 1) (entries := treiberInitState.fs.entries) rfl (by decide) rfl ?_)
  intro _ _ _
  have h42 : (({ rb8 with x8 := 94#64 }).x0 &&& 255#64) = 42#64 := by simp only [rb8, hrb7_x20]; decide
  exact ⟨_, rfl, rfl, rfl, rfl, Or.inl h42⟩

private theorem treiber_main_wp {rb0 : MachineRegs} :
    iprop(mtCpuLse ∗ treiberCodeBundle ∗ regsOwnAt mainTid rb0 ∗ exclMonAt mainTid none ∗
          mainThreadMeta ∗ singleThread (.own 1) ∗ mainIoBundle ∗
          ptsTo64 treiberHeadAddr (.own 1) 0#64 ∗ ptsTo64 treiberNodeAAddr (.own 1) 0#64 ∗
          ptsTo32 (treiberNodeAAddr + 8#64) (.own 1) 0#32 ∗ ptsTo64 treiberNodeBAddr (.own 1) 0#64 ∗
          ptsTo32 (treiberNodeBAddr + 8#64) (.own 1) 0#32) ⊢
      wpStop (Extra := TreiberExExtra) Program.pureMem (termStop treiberExitSpec) mainTid ⊤ treiberMainAddr := by
  let F := iprop(treiberCodeBundle ∗ regsOwnAt mainTid rb0 ∗ exclMonAt mainTid none ∗ mainThreadMeta ∗
                 singleThread (.own 1) ∗ mainIoBundle ∗ ptsTo32 (treiberNodeAAddr + 8#64) (.own 1) 0#32 ∗
                 ptsTo32 (treiberNodeBAddr + 8#64) (.own 1) 0#32)
  refine wpStop_fupd_step treiber_setup_fupd (R := F) (.of_eq (by dsimp only [F]; ac_rfl)) (sep_exists_l fun γ => ?_)
  let ChildRes := iprop(treiberPermit (Extra := TreiberExExtra) γ 1 ∗ treiberNodeTok γ treiberNodeAAddr ∗
                        ptsTo32 (treiberNodeAAddr + 8#64) (.own 1) 0#32)
  let ParentRes := iprop(exclMonAt (Extra := TreiberExExtra) mainTid none ∗ treiberPermit γ 1 ∗
                         treiberPermit γ 1 ∗ treiberPermit γ 1 ∗ treiberNodeTok γ treiberNodeBAddr ∗
                         ptsTo32 (treiberNodeBAddr + 8#64) (.own 1) 0#32 ∗ mainIoBundle)
  rw [show iprop((treiberInv γ ∗ treiberPermit γ 1 ∗ treiberPermit γ 1 ∗ treiberPermit γ 1 ∗
                  treiberPermit γ 1 ∗ treiberNodeTok γ treiberNodeAAddr ∗ treiberNodeTok γ treiberNodeBAddr) ∗ F) =
        iprop(treiberCodeBundle ∗ regsOwnAt mainTid rb0 ∗
              (treiberInv γ ∗ mainThreadMeta ∗ singleThread (.own 1) ∗ ChildRes ∗ ParentRes)) by
        dsimp only [F, ChildRes, ParentRes]; ac_rfl]
  apply step_pure treiberCodeBundle_main 0 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (treiberMainAddr + 4#64, { rb0 with x0 := 0x0f00#64 }) by rfl)
  apply step_pure treiberCodeBundle_main 1 rfl (by decide) (by decide) eval_movk_clone_flags
  apply step_pure treiberCodeBundle_main 2 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (treiberMainAddr + 0x0c#64, { rb0 with x0 := 0x10f00#64, x1 := 0#64 }) by rfl)
  apply step_pure treiberCodeBundle_main 3 rfl (by decide) (by decide)
    (show evalPureWord? _ _ _ = some (treiberMainAddr + 0x10#64, { rb0 with x0 := 0x10f00#64, x1 := 0#64, x8 := 220#64 }) by rfl)
  let rbClone := { rb0 with x0 := 0x10f00#64, x1 := 0#64, x8 := 220#64 }
  let rbChild : MachineRegs :=
    { rbClone with x0 := 0#64, sp := if (rbClone.x1 == 0#64) = true then rbClone.sp else rbClone.x1 }
  have hcw_clone : treiberCodeBundle ⊢ codeWord (treiberMainAddr + 0x10#64) svc0WordU :=
    Iris.BI.entails_trans treiberCodeBundle_main (codeWords_lookup 4 rfl (by decide))
  refine Iris.BI.entails_trans ?_
    (wpStop_clone_first (Extra := TreiberExExtra) (prog := Program.pureMem)
      (stop := termStop treiberExitSpec) (tid := mainTid) (E := ⊤) (pc := treiberMainAddr + 0x10#64)
      (rb := rbClone) (dq := .discard) (tp := 0#64) (sas := {}) (sm := 0#64) rfl (by decide) rfl
      (by dsimp only [rbClone]; decide) (by dsimp only [rbClone]; decide)
      (by dsimp only [rbClone]; decide) (by dsimp only [rbClone]; decide))
  refine Iris.BI.entails_trans ?_
    (sep_mono_r7 (P := iprop((treiberCodeBundle ∗ treiberInv γ ∗ ChildRes) ∗
                             (treiberCodeBundle ∗ treiberInv γ ∗ ParentRes)))
      (Iris.BI.sep_mono (Iris.BI.forall_intro fun childTid => ent_wand (Iris.BI.sep_comm.1.trans (sep_pure_l fun hchild => ent_wand ?_))) (ent_wand ?_)))
  · let C := iprop(codeWord (Extra := TreiberExExtra) (treiberMainAddr + 0x10#64) svc0WordU ∗
                   erasedTrace ∗ regsOwnAt mainTid rbClone ∗ mainThreadMeta ∗ singleThread (.own 1) ∗
                   ChildRes ∗ ParentRes)
    calc iprop(treiberCodeBundle ∗ regsOwnAt mainTid rbClone ∗
               (treiberInv γ ∗ mainThreadMeta ∗ singleThread (.own 1) ∗ ChildRes ∗ ParentRes))
      _ ⊢ iprop(treiberCodeBundle ∗ (treiberInv γ ∗ C)) :=
            Iris.BI.entails_trans (sep_dup2 hcw_clone treiberCodeBundle_trace) (by dsimp only [C]; exact .of_eq (by ac_rfl))
      _ ⊢ iprop(treiberCodeBundle ∗ treiberCodeBundle ∗ (treiberInv γ ∗ C)) := sep_dup_l
      _ = iprop(treiberInv γ ∗ (treiberCodeBundle ∗ treiberCodeBundle ∗ C)) := by ac_rfl
      _ ⊢ iprop(treiberInv γ ∗ treiberInv γ ∗ (treiberCodeBundle ∗ treiberCodeBundle ∗ C)) := sep_dup_l
      _ = _ := by dsimp only [C]; unfold mainThreadMeta; ac_rfl
  · refine Iris.BI.entails_trans (ent_drop iprop(multiThreaded ∗
        tpidrOwnAt childTid .discard (if (rbClone.x0 &&& CLONE_SETTLS != 0#64) = true then rbClone.x3 else 0#64) ∗
        ownMtFrag (atTid childTid (fragSigAltStack {})) ∗ ownMtFrag (atTid childTid (fragSigMask 0#64)) ∗
        ownMtFrag (atTid childTid (fragSigPending 0#64))) (by dsimp only [ChildRes]; ac_rfl) : _ ⊢
        iprop(treiberCodeBundle ∗ regsOwnAt childTid rbChild ∗ exclMonAt childTid none ∗ treiberInv γ ∗
              treiberPermit γ 1 ∗ treiberNodeTok γ treiberNodeAAddr ∗
              ptsTo32 (treiberNodeAAddr + 8#64) (.own 1) 0#32)) ?_
    apply step_pure treiberCodeBundle_main 5 rfl (by decide) (by decide)
      (show evalPureWord? _ _ _ = some (treiberWorkerAddr, rbChild) by rfl)
    exact treiber_worker_wp hchild
  · refine Iris.BI.entails_trans (ent_drop iprop(mainThreadMeta ∗ erasedTrace) (by unfold mainThreadMeta; ac_rfl) : _ ⊢
        iprop(((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
                 multiThreaded ∗ regsOwnAt mainTid { rbClone with x0 := BitVec.ofNat 64 retTid }) ∨
               ∃ err, ⌜err = -AsmCore.EAGAIN ∨ err = -AsmCore.ENOMEM⌝ ∗
                 singleThread (.own 1) ∗ regsOwnAt mainTid { rbClone with x0 := err }) ∗
              (treiberCodeBundle ∗ treiberInv γ ∗ ParentRes))) ?_
    refine Iris.BI.entails_trans (Iris.BI.sep_mono_left (Iris.BI.or_elim ?_ ?_)) Iris.BI.wand_elim_left
    · refine Iris.BI.exists_elim fun retTid => ent_wand ?_
      refine Iris.BI.entails_trans (.of_eq (by dsimp only [ParentRes]; ac_rfl) : _ ⊢
          iprop(⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
            (treiberCodeBundle ∗ regsOwnAt mainTid { rbClone with x0 := BitVec.ofNat 64 retTid } ∗ exclMonAt mainTid none ∗
              treiberInv γ ∗ treiberPermit γ 1 ∗ treiberPermit γ 1 ∗ treiberPermit γ 1 ∗
              treiberNodeTok γ treiberNodeBAddr ∗ ptsTo32 (treiberNodeBAddr + 8#64) (.own 1) 0#32 ∗
              multiThreaded ∗ mainIoBundle))) (sep_pure_l fun ⟨hlo, hhi⟩ => ?_)
      have hne0 : BitVec.ofNat 64 retTid ≠ 0#64 := by
        intro h; have hv := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hhi (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 64))] at hv
        change retTid = 0 at hv; exact absurd (hv ▸ (show (2 : Nat) ≤ retTid from hlo)) (by decide)
      have hbit63 : (BitVec.ofNat 64 retTid)[63] = false := by
        rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans hhi (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 64))]
        exact Nat.testBit_lt_two_pow (Nat.lt_trans hhi (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 63))
      apply step_pure treiberCodeBundle_main 5 rfl (by decide) (by decide)
        (eval_cbz_clone_not_taken hne0)
      apply step_pure treiberCodeBundle_main 6 rfl (by decide) (by decide) (eval_tbnz63_not_taken hbit63)
      exact treiber_consumer_wp
    · refine Iris.BI.exists_elim fun err => ent_wand ?_
      refine Iris.BI.entails_trans (ent_drop iprop(treiberInv γ ∗ exclMonAt mainTid none ∗
          treiberPermit γ 1 ∗ treiberPermit γ 1 ∗ treiberPermit γ 1 ∗ treiberNodeTok γ treiberNodeBAddr ∗
          ptsTo32 (treiberNodeBAddr + 8#64) (.own 1) 0#32) (by dsimp only [ParentRes]; ac_rfl) : _ ⊢
          iprop(⌜err = -AsmCore.EAGAIN ∨ err = -AsmCore.ENOMEM⌝ ∗
            (treiberCodeBundle ∗ regsOwnAt mainTid { rbClone with x0 := err } ∗
             singleThread (.own 1) ∗ mainIoBundle))) (sep_pure_l fun herr => ?_)
      rcases herr with rfl | rfl <;> (
        apply step_pure treiberCodeBundle_main 5 rfl (by decide) (by decide)
          (show evalPureWord? _ _ _ = some (treiberMainAddr + 0x18#64, _) by rfl)
        apply step_pure treiberCodeBundle_main 6 rfl (by decide) (by decide) (eval_tbnz63_taken (by decide))
        exact treiber_fail_wp)

/-! ## 4. Initial Fragment, Memory Carving, and Closed Adequacy -/

private noncomputable def treiberInitTail : MachineFrag :=
  op (fragBrk treiberInitState.brkStart treiberInitState.brk)
   (op (fragPhysMem treiberInitState.physMemAvail)
    (op (fragFdCredit (freeDynamicFds treiberInitState.fs))
     (op (fragVaSlotsAt .gib64 (freeVaSlotsAt .gib64 treiberInitState.mem))
      (op (fragSigActions treiberInitState.sigActions)
       (op (fragSigAltStack treiberInitState.sigAltStack) (op (fragSigMask treiberInitState.sigMask)
        (op (fragSigPending treiberInitState.sigPending)
         (op (fragStdout (ProcessOutcome.traceStreamBytes .stdout treiberInitState.trace))
          (op (fragStderr (ProcessOutcome.traceStreamBytes .stderr treiberInitState.trace))
           (op (fragFsEntries (.own 1) treiberInitState.fs.entries)
            (memPoolFrag treiberInitState.mem (fun _ => true))))))))))))

private noncomputable def treiberInitFrag : MachineFrag :=
  op (fragCpuProfile treiberInitState.cpu)
    (op (fragRegs (MachineRegs.ofState treiberInitState))
      (op (fragTpidr .discard treiberInitState.tpidrEl0) treiberInitTail))

private theorem treiberInitState_userVaMapped : UserVaMapped treiberInitState.mem := by
  intro a hperm
  simp only [treiberInitState, Mem.ofFn, Mem.perm, treiberInitPerm, USER_VA_LIMIT] at hperm ⊢
  by_cases h1 : 0x1000 ≤ a.toNat ∧ a.toNat < 0x1800
  · omega
  · by_cases h2 : 0x2000 ≤ a.toNat ∧ a.toNat < 0x2030
    · omega
    · simp [h1, h2] at hperm

private theorem treiberInitFrag_fields :
    treiberInitFrag.exclMon = some (.excl ⟨none⟩) ∧
    treiberInitFrag.tpidr = some (.discard, Iris.toAgree ⟨treiberInitState.tpidrEl0⟩) := by
  simp only [treiberInitFrag, treiberInitTail, fragCpuProfile, fragCpuBitsCore, fragRegs, fragRegsCore,
    fragTpidr, fragBrk, fragPhysMem, fragFdCredit, fragVaSlotsAt, fragSigActions, fragSigAltStack,
    fragSigMask, fragSigPending, fragStdout, fragStderr, fragFsEntries, memPoolFrag]
  exact ⟨rfl, rfl⟩

private theorem treiberInitFrag_mtRel :
    MtMachineRelProp (GhostMtState.ofSingle treiberInitState) (atTid mainTid treiberInitFrag) := by
  rw [mtMachineRelProp_ofSingle_iff]
  have hbase := (machineRelProp_iff_linux treiberInitState (stateBaseFrag treiberInitState)).1
    (machineRelProp_stateBaseFrag treiberInitState)
  have hsb : stateBaseFrag treiberInitState =
      op (fragRegs (MachineRegs.ofState treiberInitState))
        (op (fragTpidr (.own 1) treiberInitState.tpidrEl0) treiberInitTail) := rfl
  rw [hsb] at hbase
  have hrel : MachineRelProp treiberInitState treiberInitFrag := by
    rw [machineRelProp_iff_linux]
    refine ⟨hbase.1,
      by rw [treiberInitFrag_fields.2]; exact ⟨trivial, rfl⟩,
      hbase.2.2.1, hbase.2.2.2.1, ?_⟩
    have hl : toLinux treiberInitFrag =
        toLinux (op (fragRegs (MachineRegs.ofState treiberInitState))
          (op (fragTpidr (.own 1) treiberInitState.tpidrEl0) treiberInitTail)) := by
      have hcpu0 : toLinux (fragCpuProfile treiberInitState.cpu) = {} := rfl
      calc toLinux treiberInitFrag
        _ = toLinux (fragCpuProfile treiberInitState.cpu) •
              toLinux (op (fragRegs (MachineRegs.ofState treiberInitState))
                (op (fragTpidr .discard treiberInitState.tpidrEl0) treiberInitTail)) := rfl
        _ = toLinux (op (fragRegs (MachineRegs.ofState treiberInitState))
              (op (fragTpidr .discard treiberInitState.tpidrEl0) treiberInitTail)) := by
              rw [hcpu0]; exact Iris.UORA.unit_left_id
        _ = _ := by simp [toLinux_fragRegs, toLinux_fragTpidr]
    rw [hl]; exact hbase.2.2.2.2
  have hhw_valid : ✓ treiberInitFrag.hwMon := by
    have hhw0 : treiberInitFrag.hwMon =
        { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none,
          cpuBits := some (Iris.toAgree ⟨cpuProfileToBits treiberInitState.cpu⟩) } := rfl
    rw [hhw0]; exact ⟨trivial, trivial, trivial, Iris.Agree.toAgree_valid⟩
  exact ⟨hrel, by rw [treiberInitFrag_fields.1]; trivial, hhw_valid⟩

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
    treiberLookupCodeSeg ((b0, wordsToBytes ws0) :: rest) a = treiberLookupCodeSeg rest a := by
  rw [treiberLookupCodeSeg]; split
  · next hlt =>
    have := wordsToBytes_length ws0; have := a.isLt; have := b0.isLt
    simp only [BitVec.toNat_sub] at hlt; omega
  · rfl

private theorem lookup_skip_base {b0 base : BitVec 64} {ws0 : List (BitVec 32)}
    {rest : List (BitVec 64 × List (BitVec 8))} {i : Nat}
    (hlo : b0.toNat + 4 * ws0.length ≤ base.toNat) (hhi : base.toNat + i < 2 ^ 64) :
    treiberLookupCodeSeg ((b0, wordsToBytes ws0) :: rest) (base + BitVec.ofNat 64 i) =
      treiberLookupCodeSeg rest (base + BitVec.ofNat 64 i) :=
  lookup_skip_seg (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

private theorem lookup_hit {base : BitVec 64} {bs : List (BitVec 8)}
    {rest : List (BitVec 64 × List (BitVec 8))} {i : Nat} (hi : i < bs.length)
    (hwrap : bs.length < 2 ^ 64) :
    treiberLookupCodeSeg ((base, bs) :: rest) (base + BitVec.ofNat 64 i) = some (bs[i]'hi) := by
  have hsub : (base + BitVec.ofNat 64 i - base).toNat = i := by
    have := base.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold treiberLookupCodeSeg; split
  · simp [hsub]
  · next hlt => exact absurd (by omega) hlt

private theorem carve_seg {dom : BitVec 64 → Bool} (addr : BitVec 64) (ws : List (BitVec 32))
    (hsub : ∀ a, rangeDom addr (4 * ws.length) a = true → dom a = true)
    (hlo : 0x1000 ≤ addr.toNat) (hhi : addr.toNat + 4 * ws.length ≤ 0x1800)
    (hlookup : ∀ (i : Nat) (hi : i < (wordsToBytes ws).length), addr.toNat + i < 2 ^ 64 →
      treiberLookupCodeSeg treiberCodeSegs (addr + BitVec.ofNat 64 i) =
        some ((wordsToBytes ws)[i]'hi)) :
    ownMtFrag (Extra := TreiberExExtra) (atTid mainTid (memPoolFrag treiberInitState.mem dom)) ⊢
      iprop(codeWords addr ws ∗
            ownMtFrag (atTid mainTid (memPoolFrag treiberInitState.mem
              (fun a => dom a && !rangeDom addr (4 * ws.length) a)))) := by
  rw [memPoolFrag_carve treiberInitState.mem hsub]
  have hrxEq : memPoolFrag treiberInitState.mem (rangeDom addr (4 * ws.length)) =
      op (fragCodeAt addr (wordsToBytes ws)) (fragPtsTo addr .discard (wordsToBytes ws)) := by
    rw [← wordsToBytes_length ws]
    refine memPoolFrag_range_rx treiberInitState.mem addr (wordsToBytes ws)
      (by rw [wordsToBytes_length]; omega) fun i hi => ?_
    have hiLen : i < 4 * ws.length := by simpa [wordsToBytes_length] using hi
    have hadd : (addr + BitVec.ofNat 64 i).toNat = addr.toNat + i := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hrx : 0x1000 ≤ addr.toNat + i ∧ addr.toNat + i < 0x1800 := by omega
    exact ⟨by simp only [treiberInitState, Mem.ofFn, Mem.perm, treiberInitPerm, hadd, hrx]; rfl,
      by simp only [treiberInitState, Mem.ofFn, Mem.isLazyFree, treiberInitPerm, hadd, hrx]; rfl,
      by simp only [treiberInitState, Mem.ofFn, Mem.read8, treiberInitBytes,
           hlookup i hi (by omega)]; rfl⟩
  rw [hrxEq, atTid_op, atTid_op, ownMtFrag_op, ownMtFrag_op]
  exact Iris.BI.sep_mono_left
    (Iris.BI.entails_trans Iris.BI.sep_elim_left (codeWords_of_frag addr ws (by omega)))

private theorem carve_rw0 {dom : BitVec 64 → Bool} (addr : BitVec 64)
    (hlo : 0x2000 ≤ addr.toNat) (hhi : addr.toNat + 4 ≤ 0x2030)
    (hsub : ∀ a, rangeDom addr 4 a = true → dom a = true) :
    ownMtFrag (Extra := TreiberExExtra) (atTid mainTid (memPoolFrag treiberInitState.mem dom)) ⊢
      iprop(ptsTo32 addr (.own 1) 0#32 ∗
            ownMtFrag (atTid mainTid (memPoolFrag treiberInitState.mem
              (fun a => dom a && !rangeDom addr 4 a)))) := by
  rw [memPoolFrag_carve treiberInitState.mem hsub]
  have hrwEq : memPoolFrag treiberInitState.mem (rangeDom addr 4) =
      fragPtsTo addr (.own 1) (leBytes32 0#32) := by
    rw [← leBytes32_length 0#32]
    refine memPoolFrag_range_rw treiberInitState.mem addr (leBytes32 0#32)
      (by rw [leBytes32_length]; decide) fun i hi => ?_
    have hi4 : i < 4 := by rw [leBytes32_length] at hi; exact hi
    have hbyte : (leBytes32 0#32)[i]'hi = 0#8 := by rcases i with _ | _ | _ | _ | _ <;> first | rfl | omega
    have ha : (addr + BitVec.ofNat 64 i).toNat = addr.toNat + i := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hnot1 : ¬ (0x1000 ≤ addr.toNat + i ∧ addr.toNat + i < 0x1800) := by omega
    have h2 : 0x2000 ≤ addr.toNat + i ∧ addr.toNat + i < 0x2030 := by omega
    have hge : 0x2000 ≤ (addr + BitVec.ofNat 64 i).toNat := by omega
    have hnot : treiberLookupCodeSeg treiberCodeSegs (addr + BitVec.ofNat 64 i) = none := by
      simp only [treiberCodeSegs]
      repeat' rw [lookup_skip_seg (Nat.le_trans (by decide : _ ≤ 0x2000) hge)]
      rfl
    exact ⟨by simp only [treiberInitState, Mem.ofFn, Mem.perm, treiberInitPerm, ha, hnot1, h2, ↓reduceIte]; rfl,
      by simp only [treiberInitState, Mem.ofFn, Mem.isLazyFree, treiberInitPerm, ha, hnot1, h2, ↓reduceIte]; rfl,
      by rw [hbyte]; simp only [treiberInitState, Mem.ofFn, Mem.read8, treiberInitBytes, hnot]; rfl⟩
  rw [hrwEq, atTid_op, ownMtFrag_op, ← ptsTo32_eq_atTid mainTid]

private theorem carve_rw64_0 {dom : BitVec 64 → Bool} (addr : BitVec 64)
    (hlo : 0x2000 ≤ addr.toNat) (hhi : addr.toNat + 8 ≤ 0x2030)
    (hsub0 : ∀ a, rangeDom addr 4 a = true → dom a = true)
    (hsub4 : ∀ a, rangeDom (addr + 4#64) 4 a = true → dom a = true) :
    ownMtFrag (Extra := TreiberExExtra) (atTid mainTid (memPoolFrag treiberInitState.mem dom)) ⊢
      iprop(ptsTo64 addr (.own 1) 0#64 ∗
            ownMtFrag (atTid mainTid (memPoolFrag treiberInitState.mem
              (fun a => (dom a && !rangeDom addr 4 a) && !rangeDom (addr + 4#64) 4 a)))) := by
  have hadd4 : (addr + 4#64).toNat = addr.toNat + 4 := by
    simp only [BitVec.toNat_add]; change (addr.toNat + 4) % 2 ^ 64 = addr.toNat + 4; omega
  refine Iris.BI.entails_trans (carve_rw0 addr hlo (by omega) hsub0) ?_
  refine Iris.BI.entails_trans (Iris.BI.sep_mono_right (carve_rw0 (addr + 4#64) (by omega) (by omega)
    fun a ha => and_true_of_disj (hsub4 a ha) (by omega) (by omega) (by omega) ha)) ?_
  exact Iris.BI.entails_trans (.of_eq (by ac_rfl)) (Iris.BI.sep_mono_left (ptsTo64_of_ptsTo32 addr (.own 1) 0#64))

private theorem treiber_memPool_carve :
    ownMtFrag (Extra := TreiberExExtra)
      (atTid mainTid (memPoolFrag treiberInitState.mem (fun _ => true))) ⊢
      iprop(codeWords treiberMainAddr treiberMainWords ∗
            codeWords treiberWorkerAddr treiberWorkerWords ∗
            codeWords treiberFailAddr treiberFailWords ∗
            codeWords treiberIsEmptyAddr treiberIsEmptyWords ∗
            codeWords treiberPushAddr treiberPushWords ∗
            codeWords treiberPopAddr treiberPopWords ∗
            ptsTo64 treiberHeadAddr (.own 1) 0#64 ∗
            ptsTo64 treiberNodeAAddr (.own 1) 0#64 ∗
            ptsTo32 (treiberNodeAAddr + 8#64) (.own 1) 0#32 ∗
            ptsTo64 treiberNodeBAddr (.own 1) 0#64 ∗
            ptsTo32 (treiberNodeBAddr + 8#64) (.own 1) 0#32) := by
  refine Iris.BI.entails_trans (carve_seg treiberMainAddr treiberMainWords (fun _ _ => rfl)
    (by decide) (by decide) fun _ hi _ => by simpa [treiberCodeSegs] using lookup_hit hi (by decide)) (Iris.BI.sep_mono_right ?_)
  refine Iris.BI.entails_trans (carve_seg treiberWorkerAddr treiberWorkerWords
    (fun _ ha => by repeat' (first | rfl | refine and_true_of_disj ?_ (by decide) (by decide) (by decide) ha)) (by decide) (by decide)
    fun _ hi hlt => by simp only [treiberCodeSegs]; rw [lookup_skip_base (by decide) hlt]; exact lookup_hit hi (by decide)) (Iris.BI.sep_mono_right ?_)
  refine Iris.BI.entails_trans (carve_seg treiberFailAddr treiberFailWords
    (fun _ ha => by repeat' (first | rfl | refine and_true_of_disj ?_ (by decide) (by decide) (by decide) ha)) (by decide) (by decide)
    fun _ hi hlt => by simp only [treiberCodeSegs]; rw [lookup_skip_base (by decide) hlt, lookup_skip_base (by decide) hlt]; exact lookup_hit hi (by decide)) (Iris.BI.sep_mono_right ?_)
  refine Iris.BI.entails_trans (carve_seg treiberIsEmptyAddr treiberIsEmptyWords
    (fun _ ha => by repeat' (first | rfl | refine and_true_of_disj ?_ (by decide) (by decide) (by decide) ha)) (by decide) (by decide)
    fun _ hi hlt => by simp only [treiberCodeSegs]; rw [lookup_skip_base (by decide) hlt, lookup_skip_base (by decide) hlt, lookup_skip_base (by decide) hlt]; exact lookup_hit hi (by decide)) (Iris.BI.sep_mono_right ?_)
  refine Iris.BI.entails_trans (carve_seg treiberPushAddr treiberPushWords
    (fun _ ha => by repeat' (first | rfl | refine and_true_of_disj ?_ (by decide) (by decide) (by decide) ha)) (by decide) (by decide)
    fun _ hi hlt => by simp only [treiberCodeSegs]; rw [lookup_skip_base (by decide) hlt, lookup_skip_base (by decide) hlt, lookup_skip_base (by decide) hlt, lookup_skip_base (by decide) hlt]; exact lookup_hit hi (by decide)) (Iris.BI.sep_mono_right ?_)
  refine Iris.BI.entails_trans (carve_seg treiberPopAddr treiberPopWords
    (fun _ ha => by repeat' (first | rfl | refine and_true_of_disj ?_ (by decide) (by decide) (by decide) ha)) (by decide) (by decide)
    fun _ hi hlt => by simp only [treiberCodeSegs]; rw [lookup_skip_base (by decide) hlt, lookup_skip_base (by decide) hlt, lookup_skip_base (by decide) hlt, lookup_skip_base (by decide) hlt, lookup_skip_base (by decide) hlt]; exact lookup_hit hi (by decide)) (Iris.BI.sep_mono_right ?_)
  refine Iris.BI.entails_trans (carve_rw64_0 treiberHeadAddr (by decide) (by decide)
    (fun _ ha => by repeat' (first | rfl | refine and_true_of_disj ?_ (by decide) (by decide) (by decide) ha))
    (fun _ ha => by repeat' (first | rfl | refine and_true_of_disj ?_ (by decide) (by decide) (by decide) ha))) (Iris.BI.sep_mono_right ?_)
  refine Iris.BI.entails_trans (carve_rw64_0 treiberNodeAAddr (by decide) (by decide)
    (fun _ ha => by repeat' (first | rfl | refine and_true_of_disj ?_ (by decide) (by decide) (by decide) ha))
    (fun _ ha => by repeat' (first | rfl | refine and_true_of_disj ?_ (by decide) (by decide) (by decide) ha))) (Iris.BI.sep_mono_right ?_)
  refine Iris.BI.entails_trans (carve_rw0 (treiberNodeAAddr + 8#64) (by decide) (by decide) fun _ ha => by
    repeat' (first | rfl | refine and_true_of_disj ?_ (by decide) (by decide) (by decide) ha)) (Iris.BI.sep_mono_right ?_)
  refine Iris.BI.entails_trans (carve_rw64_0 treiberNodeBAddr (by decide) (by decide)
    (fun _ ha => by repeat' (first | rfl | refine and_true_of_disj ?_ (by decide) (by decide) (by decide) ha))
    (fun _ ha => by repeat' (first | rfl | refine and_true_of_disj ?_ (by decide) (by decide) (by decide) ha))) (Iris.BI.sep_mono_right ?_)
  exact Iris.BI.entails_trans (carve_rw0 (treiberNodeBAddr + 8#64) (by decide) (by decide) fun _ ha => by
    repeat' (first | rfl | refine and_true_of_disj ?_ (by decide) (by decide) (by decide) ha)) Iris.BI.sep_elim_left

private theorem treiberInitFrag_split :
    ownMtFrag (Extra := TreiberExExtra) (atTid mainTid treiberInitFrag) ⊢
      iprop(mtCpuLse ∗ regsOwnAt mainTid (MachineRegs.ofState treiberInitState) ∗
            mainThreadMeta ∗ mainIoBundle ∗
            ownMtFrag (atTid mainTid (memPoolFrag treiberInitState.mem (fun _ => true)))) := by
  unfold treiberInitFrag treiberInitTail
  simp only [atTid_op, ownMtFrag_op, ← mtCpuProfileOwn_eq, ← regsOwnAt_eq, ← tpidrOwnAt_eq]
  refine Iris.BI.entails_trans (Iris.BI.sep_mono_left (mtCpuLse_of_profile (c := treiberInitState.cpu) rfl)) ?_
  unfold mainThreadMeta mainIoBundle
  exact ent_drop
    iprop(ownMtFrag (atTid mainTid (fragBrk treiberInitState.brkStart treiberInitState.brk)) ∗
          ownMtFrag (atTid mainTid (fragPhysMem treiberInitState.physMemAvail)) ∗
          ownMtFrag (atTid mainTid (fragFdCredit (freeDynamicFds treiberInitState.fs))) ∗
          ownMtFrag (atTid mainTid (fragVaSlotsAt .gib64 (freeVaSlotsAt .gib64 treiberInitState.mem))) ∗
          ownMtFrag (atTid mainTid (fragSigActions treiberInitState.sigActions)) ∗
          ownMtFrag (atTid mainTid (fragSigPending treiberInitState.sigPending))) (by ac_rfl)

private theorem treiber_program_wp :
    iprop(singleThread (.own 1) ∗ ownMtFrag (atTid mainTid treiberInitFrag) ∗
          erasedTrace ∗ exclMonAt mainTid none) ⊢
      |={⊤, ⊤}=> wpGen (Extra := TreiberExExtra) Program.pureMem treiberExitSpec
        mainTid ⊤ treiberInitState.pc := by
  refine Iris.BI.entails_trans ?_ Iris.fupd_intro
  rw [wpGen_eq]
  change _ ⊢ wpStop (Extra := TreiberExExtra) Program.pureMem (termStop treiberExitSpec)
    mainTid ⊤ treiberMainAddr
  let rb0 := MachineRegs.ofState treiberInitState
  let pool := ownMtFrag (Extra := TreiberExExtra)
    (atTid mainTid (memPoolFrag treiberInitState.mem (fun _ => true)))
  let rest := iprop(mtCpuLse (Extra := TreiberExExtra) ∗ regsOwnAt mainTid rb0 ∗ exclMonAt mainTid none ∗
                    mainThreadMeta ∗ singleThread (.own 1) ∗ mainIoBundle ∗ erasedTrace)
  refine Iris.BI.entails_trans ?_ (treiber_main_wp (rb0 := rb0))
  calc iprop(singleThread (.own 1) ∗ ownMtFrag (atTid mainTid treiberInitFrag) ∗
            erasedTrace ∗ exclMonAt mainTid none)
    _ ⊢ iprop(pool ∗ rest) := Iris.BI.entails_trans
          (Iris.BI.sep_mono_right (Iris.BI.sep_mono_left treiberInitFrag_split))
          (.of_eq (by dsimp only [pool, rest, rb0]; ac_rfl))
    _ ⊢ _ := Iris.BI.entails_trans (Iris.BI.sep_mono_left treiber_memPool_carve)
          (by unfold treiberCodeBundle; dsimp only [rest]; exact .of_eq (by ac_rfl))

private theorem treiberInitFrag_hwMonRel :
    MtHwMonRel .conc (GhostMtState.ofSingle treiberInitState) (atTid mainTid treiberInitFrag) := by
  have hhw0 : treiberInitFrag.hwMon =
      { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none,
        cpuBits := some (Iris.toAgree ⟨cpuProfileToBits treiberInitState.cpu⟩) } := rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [mtExclMonAddrUnknownOnly_atTid_iff, hhw0]; trivial
  · intro t _ _; dsimp only [atTid, toThreadCpu]; split <;> trivial
  · intro t; dsimp only [atTid, toThreadCpu]; split <;> trivial
  · intro t ⟨_, hc⟩; dsimp only [atTid, toThreadCpu] at hc; split at hc <;> cases hc
  · intro ag hag; simp [atTid, hhw0] at hag
  · intro ag hag; simp [atTid, hhw0] at hag
  · intro ag hag; simp only [atTid, hhw0, Option.some.injEq] at hag; exact hag.symm

public section

/-- Closed end-to-end multi-threaded adequacy for the 2-thread lock-free Treiber stack program
under `Program.pureMem`: every reachable state either still has a valid next step or cleanly
terminates (`signal = none`, empty `stdout`/`stderr`) with exit code `42` when `SYS_clone`
spawned the worker or `11` (`EAGAIN`) when `SYS_clone` failed. -/
theorem treiberStack_example_adequacy :
    ∀ ms' tr,
      MtStepsTrace Program.pureMem (MtState.ofSingle treiberInitState) ms' tr →
      (∃ o, ProcessTerminated ms' o ∧ treiberExitSpec ms' o tr) ∨
      (ms'.procStatus = .Running ∧ ∃ ms'', MtStepU Program.pureMem ms' ms'') := by
  exact mt_wpGen_adequacy_outcome_erased_excl (Extra := TreiberExExtra)
    (prog := Program.pureMem) (Φ_exit := treiberExitSpec)
    (s0 := treiberInitState) (f0 := atTid mainTid treiberInitFrag)
    rfl treiberInitState_userVaMapped ⟨by decide, by decide, rfl⟩
    treiberInitFrag_mtRel
    (by rw [mtTpidrDiscardOnly_atTid_iff, treiberInitFrag_fields.2]; simp [TpidrDiscardOnly])
    (mtDitRel_atTid _ _ _) treiber_program_wp
    (by rw [mtExclMonUnknownOnly_atTid_iff, treiberInitFrag_fields.1]; exact exclMonUnknownOnly_unknown)
    (hhw := treiberInitFrag_hwMonRel)

/-- Closed `ProcessPartialRunsTo` corollary for the 2-thread lock-free Treiber stack program
under `Program.pureMem`, via `MtAdequacyUnified.mt_wp_adequacy_processPartialRunsTo_erased_excl`. -/
theorem treiberStack_example_partialRunsTo :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle treiberInitState)
      treiberOutcomePost (fun _ => False) (fun _ _ => True) := by
  refine mt_wp_adequacy_processPartialRunsTo_erased_excl (Extra := TreiberExExtra)
    (prog := Program.pureMem) (post := treiberOutcomePost)
    (oom := fun _ => False) (tracePost := fun _ _ => True)
    (s0 := treiberInitState) (f0 := atTid mainTid treiberInitFrag)
    rfl treiberInitState_userVaMapped ⟨by decide, by decide, rfl⟩
    treiberInitFrag_mtRel
    (by rw [mtTpidrDiscardOnly_atTid_iff, treiberInitFrag_fields.2]; simp [TpidrDiscardOnly])
    (mtDitRel_atTid _ _ _) ?_
    (by rw [mtExclMonUnknownOnly_atTid_iff, treiberInitFrag_fields.1]; exact exclMonUnknownOnly_unknown)
    (hhw := treiberInitFrag_hwMonRel)
  refine Iris.BI.entails_trans treiber_program_wp (Iris.fupd_mono ?_)
  rw [wpGen_eq, wpGen_eq]
  refine wpStop_mono (fun _ _ h => by
    rcases h with ⟨_, hterm, out, rfl, hsig, hout, herr, hcode⟩
    exact ⟨.exited out, hterm, ⟨hsig, hout, herr, hcode⟩, trivial⟩) _ _ _

end

end ProofLib.Arm64.Concurrent.Lib
