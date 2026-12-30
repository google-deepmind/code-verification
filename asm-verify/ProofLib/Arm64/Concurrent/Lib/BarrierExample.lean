/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import ProofLib.Arm64.Concurrent.Lib.FutexBarrier
import ProofLib.Arm64.Core.MtAdequacyUnified

/-!
# End-to-End Multi-Threaded `FutexBarrier` Ownership-Exchange Example

Closed 2-thread AArch64 machine-code example under `Program.pureMem` exercising
`SYS_clone` and `FutexBarrier` (`futexBarrier_alloc_wpMode`, `futexBarrier_wait_frame`):

- **Main** (`tid = 1`) allocates a 2-thread barrier at `0x2000`, spawns **Worker** (`tid = 2`)
  transferring `cellB` (`0x200c`) and ticket `1`, writes `17` to `cellA` (`0x2008`), waits on
  the barrier trading `cellA = 17` for `cellB = 25`, adds `17`, and exits `42` via
  `SYS_exit_group` (or `11` via the failure stub if `SYS_clone` returns `-EAGAIN`/`-ENOMEM`).
- **Worker** writes `25` to `cellB`, waits trading `cellB = 25` for `cellA = 17`, reads `cellA`,
  and exits via `SYS_exit`.

Closes with `barrier_example_adequacy` and `barrier_example_partialRunsTo`.
-/

set_option autoImplicit false

open _root_.Arm64 _root_.Arm64.Process AtomSep AtomSep.MtIris Iris Iris.BI Iris.ORA

namespace ProofLib.Arm64.Concurrent.Lib

public section

/-! ## Section 1: Memory Layout, Machine Code, Initial State, and Exit Spec -/

@[expose] def barrierMainAddr   : BitVec 64 := 0x1000#64
@[expose] def barrierWorkerAddr : BitVec 64 := 0x1100#64
@[expose] def barrierFailAddr   : BitVec 64 := 0x1200#64
@[expose] def barrierWaitAddr   : BitVec 64 := 0x1300#64
@[expose] def barrierObjAddr    : BitVec 64 := 0x2000#64
@[expose] def barrierCellAAddr  : BitVec 64 := 0x2008#64
@[expose] def barrierCellBAddr  : BitVec 64 := 0x200c#64

/-- Main thread code (17 instructions, `0x1000..0x1044`): clones worker, writes `17` to `cellA`,
    synchronizes on `futexBarrierWaitWords`, reads `cellB` (`25`), adds `17`, exits `42`. -/
@[expose] def barrierMainWords : List (BitVec 32) := [
  0xd281e000#32, -- +0x00: MOVZ X0, #0x0f00
  0xf2a00020#32, -- +0x04: MOVK X0, #1, LSL #16        (x0 = 0x10f00 = CLONE_THREAD_REQUIRED)
  0xd2800001#32, -- +0x08: MOVZ X1, #0                 (child inherits sp)
  0xd2801b88#32, -- +0x0c: MOVZ X8, #220               (SYS_clone)
  0xd4000001#32, -- +0x10: SVC #0
  0xb4000760#32, -- +0x14: CBZ X0, +0xec               (child -> 0x1100 = barrierWorkerAddr)
  0xb7f80f40#32, -- +0x18: TBNZ X0, #63, +0x1e8        (err < 0 -> 0x1200 = barrierFailAddr)
  0xd2840013#32, -- +0x1c: MOVZ X19, #0x2000           (callee-saved data base)
  0x52800222#32, -- +0x20: MOVZ W2, #17
  0xb9000a62#32, -- +0x24: STR W2, [X19, #8]           (cellA := 17)
  0xd2840000#32, -- +0x28: MOVZ X0, #0x2000            (barrierAddr)
  0xd2800041#32, -- +0x2c: MOVZ X1, #2                 (N = 2)
  0x940000b4#32, -- +0x30: BL +0x2d0                   (-> 0x1300 = barrierWaitAddr)
  0xb9400e60#32, -- +0x34: LDR W0, [X19, #12]          (w0 := cellB = 25)
  0x91004400#32, -- +0x38: ADD X0, X0, #17             (x0 := 25 + 17 = 42)
  0xd2800bc8#32, -- +0x3c: MOVZ X8, #94                (SYS_exit_group)
  0xd4000001#32  -- +0x40: SVC #0
]

/-- Worker thread code (9 instructions, `0x1100..0x1124`): writes `25` to `cellB`,
    synchronizes on `futexBarrierWaitWords`, reads `cellA` (`17`), exits via `SYS_exit`. -/
@[expose] def barrierWorkerWords : List (BitVec 32) := [
  0xd2840013#32, -- +0x00: MOVZ X19, #0x2000           (callee-saved data base)
  0x52800322#32, -- +0x04: MOVZ W2, #25
  0xb9000e62#32, -- +0x08: STR W2, [X19, #12]          (cellB := 25)
  0xd2840000#32, -- +0x0c: MOVZ X0, #0x2000            (barrierAddr)
  0xd2800041#32, -- +0x10: MOVZ X1, #2                 (N = 2)
  0x9400007b#32, -- +0x14: BL +0x1ec                   (-> 0x1300 = barrierWaitAddr)
  0xb9400a60#32, -- +0x18: LDR W0, [X19, #8]           (w0 := cellA = 17)
  0xd2800ba8#32, -- +0x1c: MOVZ X8, #93                (SYS_exit)
  0xd4000001#32  -- +0x20: SVC #0
]

/-- `SYS_clone` failure stub (3 instructions, `0x1200..0x120c`): exits with `11` (`EAGAIN`). -/
@[expose] def barrierFailWords : List (BitVec 32) := [
  0xd2800160#32, -- +0x00: MOVZ X0, #11                (EAGAIN)
  0xd2800bc8#32, -- +0x04: MOVZ X8, #94                (SYS_exit_group)
  0xd4000001#32  -- +0x08: SVC #0
]

@[expose] def barrierCodeSegs : List (BitVec 64 × List (BitVec 8)) := [
  (barrierMainAddr,   wordsToBytes barrierMainWords),
  (barrierWorkerAddr, wordsToBytes barrierWorkerWords),
  (barrierFailAddr,   wordsToBytes barrierFailWords),
  (barrierWaitAddr,   wordsToBytes futexBarrierWaitWords)
]

@[expose] def barrierLookupCodeSeg :
    List (BitVec 64 × List (BitVec 8)) → BitVec 64 → Option (BitVec 8)
  | [], _ => none
  | (base, bs) :: rest, a =>
      if h : (a - base).toNat < bs.length then some (bs[(a - base).toNat]'h)
      else barrierLookupCodeSeg rest a

@[expose] def barrierInitPerm (a : BitVec 64) : Option Perm :=
  if 0x1000 ≤ a.toNat ∧ a.toNat < 0x1800 then some .rx
  else if 0x2000 ≤ a.toNat ∧ a.toNat < 0x2010 then some .rw
  else none

@[expose] def barrierInitBytes (a : BitVec 64) : BitVec 8 :=
  (barrierLookupCodeSeg barrierCodeSegs a).getD 0#8

@[expose] def barrierInitFds (fd : BitVec 64) : Option FdEntry :=
  if fd == 0#64 then some { accMode := .rdonly, kind := .stdio }
  else if fd == 1#64 || fd == 2#64 then some { accMode := .wronly, kind := .stdio }
  else none

/-- Initial single-thread state for the 2-thread `FutexBarrier` ownership-exchange example. -/
@[expose] def barrierInitState : Arm64.State :=
  { sp := 0x4000#64, pc := barrierMainAddr, mem := Mem.ofFn barrierInitBytes barrierInitPerm
    os := { fs := AsmCore.Process.initFsState {} }, cpu := CpuProfile.armv8_1 }

/-- Termination postcondition for `barrier_example_adequacy`:
    clean exit (`signal = none`, empty `stdout`/`stderr`), exit code `42` when
    `SYS_clone` spawned the worker or `11` (`EAGAIN`) when `SYS_clone` failed. -/
@[expose] def barrierExitSpec (_ms' : MtState) (term : TermOutcome) (_tr : List Arm64.Effect) : Prop :=
  ∃ out,
    term = .exited out ∧ out.signal = none ∧ out.stdout = [] ∧ out.stderr = [] ∧
      (out.exitCode = 42#64 ∨ out.exitCode = 11#64)

/-- Process-level outcome postcondition for `barrier_example_partialRunsTo`. -/
@[expose] def barrierOutcomePost (out : ProcessOutcome) : Prop :=
  out.signal = none ∧ out.stdout = [] ∧ out.stderr = [] ∧
    (out.exitCode = 42#64 ∨ out.exitCode = 11#64)

end

/-! ## Section 2: Initial Machine Fragment & Relational Soundness -/

private abbrev BarrierExtra : Nat → Iris.GFunctor :=
  consExtra (AuthSetUR (Fin 2)) (consExtra (OneShotUR Unit) emptyExtra)

private abbrev zero16 : List (BitVec 8) := List.replicate 16 (0#8 : BitVec 8)

private def codeSegsFrag : List (BitVec 64 × List (BitVec 8)) → LinuxMemFrag
  | [] => {}
  | (base, bs) :: rest => (LinuxMemFrag.fragCodeAt base bs : LinuxMemFrag) • codeSegsFrag rest

private def barrierLinuxFrag : LinuxMemFrag :=
  (LinuxMemFrag.fragSigAltStack {} : LinuxMemFrag) • ((LinuxMemFrag.fragSigMask 0#64 : LinuxMemFrag) •
  ((LinuxMemFrag.fragStdout [] : LinuxMemFrag) • ((LinuxMemFrag.fragStderr [] : LinuxMemFrag) •
  ((LinuxMemFrag.fragFsEntries (.own 1) barrierInitState.os.fs.entries : LinuxMemFrag) •
  (codeSegsFrag barrierCodeSegs • (LinuxMemFrag.fragPtsTo barrierObjAddr (.own 1) zero16 : LinuxMemFrag))))))

private def barrierBaseFrag : MachineFrag :=
  (fragCpuProfile barrierInitState.cpu : MachineFrag) •
    ((fragRegs (MachineRegs.ofState barrierInitState) : MachineFrag) •
      ((fragTpidr .discard 0#64 : MachineFrag) • ofLinux barrierLinuxFrag))

private theorem initMem_perm (a : BitVec 64) : Mem.perm barrierInitState.mem a = barrierInitPerm a := by
  dsimp [barrierInitState, Mem.ofFn, Mem.perm]; cases barrierInitPerm a <;> rfl
private theorem initMem_notLazy (a : BitVec 64) : Mem.isLazyFree barrierInitState.mem a = false := by
  dsimp [barrierInitState, Mem.ofFn, Mem.isLazyFree]; cases barrierInitPerm a <;> rfl
private theorem initMem_read8 (a : BitVec 64) : Mem.read8 barrierInitState.mem a = barrierInitBytes a := rfl

private theorem barrierInitState_userVaMapped : UserVaMapped barrierInitState.mem := by
  intro a hperm; rw [initMem_perm] at hperm; dsimp [barrierInitPerm, USER_VA_LIMIT] at hperm ⊢
  split at hperm
  · omega
  · split at hperm <;> simp_all <;> omega

private theorem sub_toNat_lt_iff_range (a base : BitVec 64) (n : Nat) (hfit : base.toNat + n < 2 ^ 64) :
    (a - base).toNat < n ↔ base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + n := by
  have ha := a.isLt; have hb := base.isLt; rw [BitVec.toNat_sub]; omega

private theorem barrierCodeSegs_in_rx :
    ∀ p ∈ barrierCodeSegs, 0x1000 ≤ p.1.toNat ∧ p.1.toNat + p.2.length ≤ 0x1800 := by
  intro p hp; simp only [barrierCodeSegs, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> decide

private theorem lookup_cons (base : BitVec 64) (bs : List (BitVec 8))
    (tl : List (BitVec 64 × List (BitVec 8))) (a : BitVec 64) :
    barrierLookupCodeSeg ((base, bs) :: tl) a =
      if h : (a - base).toNat < bs.length then some (bs[(a - base).toNat]'h)
      else barrierLookupCodeSeg tl a := rfl

private theorem lookup_none_of_lt (a : BitVec 64) (hi : Nat) (segs : List (BitVec 64 × List (BitVec 8)))
    (hin : ∀ p ∈ segs, 0x1000 ≤ p.1.toNat ∧ p.1.toNat + p.2.length ≤ 0x1800)
    (hle : ∀ p ∈ segs, hi ≤ p.1.toNat) (ha : a.toNat < hi) : barrierLookupCodeSeg segs a = none := by
  induction segs with
  | nil => rfl
  | cons q qs ih =>
    rcases q with ⟨qb, qbs⟩
    have hq := hin _ (List.mem_cons_self ..); have hge := hle _ (List.mem_cons_self ..); dsimp only at hq hge
    have hnot : ¬ (a - qb).toNat < qbs.length := by rw [sub_toNat_lt_iff_range a qb qbs.length (by omega)]; omega
    rw [lookup_cons, dite_eq_right hnot]
    exact ih (fun p hp => hin p (List.mem_cons_of_mem _ hp)) (fun p hp => hle p (List.mem_cons_of_mem _ hp))

private theorem codeSegs_codeMem_eq (segs : List (BitVec 64 × List (BitVec 8)))
    (hin : ∀ p ∈ segs, 0x1000 ≤ p.1.toNat ∧ p.1.toNat + p.2.length ≤ 0x1800)
    (hpw : segs.Pairwise (fun p q => p.1.toNat + p.2.length ≤ q.1.toNat)) (a : BitVec 64) :
    (codeSegsFrag segs).codeMem a = (barrierLookupCodeSeg segs a).map (fun b => toAgree ⟨b⟩) := by
  induction segs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨base, bs⟩; rcases List.pairwise_cons.mp hpw with ⟨hhead, htl_pw⟩
    have hhd := hin _ (List.mem_cons_self ..); dsimp only at hhd
    have htl_in : ∀ p ∈ tl, 0x1000 ≤ p.1.toNat ∧ p.1.toNat + p.2.length ≤ 0x1800 :=
      fun p hp => hin p (List.mem_cons_of_mem _ hp)
    change Iris.ORA.op (α := Option CodeCellUR) ((LinuxMemFrag.fragCodeAt base bs).codeMem a)
      ((codeSegsFrag tl).codeMem a) = _
    rw [ih htl_in htl_pw, lookup_cons]
    have hfc : (LinuxMemFrag.fragCodeAt base bs).codeMem a =
        if hIdx : (a - base).toNat < bs.length then some (toAgree ⟨bs[(a - base).toNat]'hIdx⟩) else none := by
      change (if bs.length ≤ 2 ^ 64 then _ else _) = _; rw [ite_eq_left (by omega)]
    rw [hfc]
    by_cases hlt : (a - base).toNat < bs.length
    · rw [dite_eq_left hlt, dite_eq_left hlt]
      have ha_r := (sub_toNat_lt_iff_range a base bs.length (by omega)).mp hlt
      rw [lookup_none_of_lt a (base.toNat + bs.length) tl htl_in hhead ha_r.2]; rfl
    · rw [dite_eq_right hlt, dite_eq_right hlt]; rfl

private theorem codeSegs_lookup_rx (a : BitVec 64) (b : BitVec 8) (segs : List (BitVec 64 × List (BitVec 8)))
    (hin : ∀ p ∈ segs, 0x1000 ≤ p.1.toNat ∧ p.1.toNat + p.2.length ≤ 0x1800)
    (hl : barrierLookupCodeSeg segs a = some b) : 0x1000 ≤ a.toNat ∧ a.toNat < 0x1800 := by
  induction segs with
  | nil => cases hl
  | cons hd tl ih =>
    rcases hd with ⟨base, bs⟩; rw [lookup_cons] at hl
    by_cases hlt : (a - base).toNat < bs.length
    · have hhd := hin _ (List.mem_cons_self ..); dsimp only at hhd
      have hr := (sub_toNat_lt_iff_range a base bs.length (by omega)).mp hlt; omega
    · rw [dite_eq_right hlt] at hl; exact ih (fun p hp => hin p (List.mem_cons_of_mem _ hp)) hl

private theorem barrierBaseFrag_rel :
    MtMachineRelProp (GhostMtState.ofSingle barrierInitState) (atTid mainTid barrierBaseFrag) := by
  have hown : ✓ (DFrac.own 1 : DFrac) := Iris.DFrac.valid_own.mpr (by decide)
  rw [mtMachineRelProp_ofSingle_iff]
  have htoLinux : toLinux barrierBaseFrag = barrierLinuxFrag := by
    have hcpu0 : toLinux (fragCpuProfile barrierInitState.cpu) = {} := rfl
    simp only [barrierBaseFrag, toLinux_op, hcpu0, toLinux_fragRegs, toLinux_fragTpidr, toLinux_ofLinux,
      show ∀ x : LinuxMemFrag, ({} : LinuxMemFrag) • x = x from fun x => Iris.ORA.unit_left_id_L (x := x)]
  refine ⟨?_, by dsimp [barrierBaseFrag]; trivial,
    by dsimp [barrierBaseFrag]; exact ⟨trivial, trivial, trivial, Iris.Agree.toAgree_valid⟩⟩; rw [machineRelProp_iff_linux]
  refine ⟨rfl, ⟨trivial, rfl⟩, (fun _ hk => by cases hk),
    ⟨fun _ _ _ => Nat.le_refl 5, fun _ _ h => nomatch h⟩, ?_⟩
  rw [htoLinux]; dsimp [LinuxMemRel, LinuxMemRelOom]
  refine ⟨?_, ?_, (fun _ _ h => by cases h), trivial, Nat.zero_le _,
    ⟨fun _ => fsOfdInv_initFsState {}, fun _ _ h => by cases h⟩,
    Nat.zero_le _, trivial,
    ⟨by decide, ⟨{ accMode := .wronly, kind := .stdio }, rfl, rfl, rfl⟩, rfl⟩,
    ⟨by decide, ⟨{ accMode := .wronly, kind := .stdio }, rfl, rfl, rfl⟩, rfl⟩,
    ⟨hown, FsView.plain barrierInitState.os.fs.entries, rfl, rfl, rfl, rfl⟩,
    (linuxMemRel_unit arm64VaSlotConfig barrierInitState.mem barrierInitState.os).2.2.2.2.2.2.2.2.2.2.2.1,
    trivial, rfl, rfl, trivial, (fun _ h => by cases h), (fun _ => trivial)⟩
  · intro a c hc
    change (if zero16.length ≤ 2 ^ 64 then
        if hIdx : (a - barrierObjAddr).toNat < zero16.length then
          some (Iris.Csum.inr (.own 1, toAgree { val := zero16[(a - barrierObjAddr).toNat] })) else none
      else if (a == 0#64) = true then some (Iris.Csum.inr (.discard, badAgreeByte)) else none) = some c at hc
    rw [ite_eq_left (by decide)] at hc
    by_cases hsub : (a - barrierObjAddr).toNat < zero16.length
    · rw [dite_eq_left hsub] at hc; injection hc with hc'; rw [← hc']; simp only [zero16, List.getElem_replicate]
      have ha_r : 0x2000 ≤ a.toNat ∧ a.toNat < 0x2010 := by
        simpa [barrierObjAddr] using (sub_toNat_lt_iff_range a barrierObjAddr 16 (by decide)).mp hsub
      have hnone : barrierLookupCodeSeg barrierCodeSegs a = none := by
        cases hlk : barrierLookupCodeSeg barrierCodeSegs a with
        | none => rfl
        | some b => have hrx := codeSegs_lookup_rx a b barrierCodeSegs barrierCodeSegs_in_rx hlk; omega
      refine ⟨hown, 0#8, rfl, initMem_notLazy a,
        by rw [initMem_read8 a]; simp [barrierInitBytes, hnone],
        by rw [initMem_perm a]; dsimp [barrierInitPerm]; rw [ite_eq_right (by omega), ite_eq_left ha_r]⟩
    · rw [dite_eq_right hsub] at hc; cases hc
  · intro a ag h
    have hcm : barrierLinuxFrag.codeMem a = (codeSegsFrag barrierCodeSegs).codeMem a := by
      change Iris.ORA.op (α := Option CodeCellUR) ((codeSegsFrag barrierCodeSegs).codeMem a) none = _
      cases (codeSegsFrag barrierCodeSegs).codeMem a <;> rfl
    rw [hcm, codeSegs_codeMem_eq barrierCodeSegs barrierCodeSegs_in_rx (by decide) a] at h
    cases hlk : barrierLookupCodeSeg barrierCodeSegs a with
    | none => rw [hlk] at h; cases h
    | some b =>
      rw [hlk] at h; injection h with hag
      have hrx := codeSegs_lookup_rx a b barrierCodeSegs barrierCodeSegs_in_rx hlk
      refine ⟨b, hag.symm,
        by rw [initMem_perm a]; dsimp [barrierInitPerm]; rw [ite_eq_left hrx],
        initMem_notLazy a, by rw [initMem_read8 a]; simp [barrierInitBytes, hlk]⟩

/-! ## Section 3: Step Combinators, Barrier Exchange, and Thread WP Proofs -/

private theorem mtIProp_eq_of_equiv {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P ⊣⊢ Q) : P = Q := by ext n x; exact ⟨h.1 n x, h.2 n x⟩

local instance {Extra : Nat → Iris.GFunctor} : Std.Associative (α := MtIPropFor Extra) BIBase.sep :=
  ⟨fun _ _ _ => mtIProp_eq_of_equiv Iris.BI.sep_assoc⟩
local instance {Extra : Nat → Iris.GFunctor} : Std.Commutative (α := MtIPropFor Extra) BIBase.sep :=
  ⟨fun _ _ => mtIProp_eq_of_equiv Iris.BI.sep_comm⟩

private theorem sep_eq {P Q : MtIPropFor BarrierExtra} (h : P = Q) : P ⊢ Q := h ▸ .rfl
private theorem ac_entails {P Q R : MtIPropFor BarrierExtra} (h : Q ⊢ R) (heq : P = Q := by ac_rfl) : P ⊢ R := heq ▸ h
private theorem drop_entails {P Q D R : MtIPropFor BarrierExtra} (h : Q ⊢ R) (heq : P = iprop(Q ∗ D) := by ac_rfl) :
    P ⊢ R := heq ▸ BIBase.Entails.trans Iris.BI.sep_elim_left h
private theorem sep_dup_pers {P R : MtIPropFor BarrierExtra} [Persistent P] : iprop(P ∗ R) ⊢ iprop(P ∗ P ∗ R) :=
  BIBase.Entails.trans (Iris.BI.sep_mono_left Iris.BI.persistent_sep_dup.1) (sep_eq (by ac_rfl))
private theorem sep_emp_r {P : MtIPropFor BarrierExtra} : iprop(P ∗ emp) = P := mtIProp_eq_of_equiv Iris.BI.sep_emp
private theorem sep_pure_elim {φ : Prop} {P Q : MtIPropFor BarrierExtra} (h : φ → (P ⊢ Q)) :
    iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  BIBase.Entails.trans (Iris.BI.sep_mono_left (Iris.BI.pure_elim' fun hφ =>
    Iris.BI.wand_intro_left (BIBase.Entails.trans Iris.BI.sep_elim_left (h hφ)))) Iris.BI.wand_elim_left

local notation "CMain" => codeWords (Extra := BarrierExtra) barrierMainAddr barrierMainWords
local notation "CWork" => codeWords (Extra := BarrierExtra) barrierWorkerAddr barrierWorkerWords
local notation "CFail" => codeWords (Extra := BarrierExtra) barrierFailAddr barrierFailWords
local notation "CWait" => codeWords (Extra := BarrierExtra) barrierWaitAddr futexBarrierWaitWords

private def barrierP (i : Fin 2) : MtIPropFor BarrierExtra :=
  if i.val = 0 then ptsTo32 barrierCellAAddr (.own 1) 17#32 else ptsTo32 barrierCellBAddr (.own 1) 25#32
private def barrierQ (i : Fin 2) : MtIPropFor BarrierExtra :=
  if i.val = 0 then ptsTo32 barrierCellBAddr (.own 1) 25#32 else ptsTo32 barrierCellAAddr (.own 1) 17#32
private def stdioFsRes (entries : FsPath → Option FsEntry) : MtIPropFor BarrierExtra :=
  iprop(ownMtFrag (atTid mainTid (fragStdout [])) ∗ ownMtFrag (atTid mainTid (fragStderr [])) ∗
        ownMtFrag (atTid mainTid (fragFsEntries (.own 1) entries)))
private def cloneSigRes : MtIPropFor BarrierExtra :=
  iprop(tpidrOwnAt mainTid .discard 0#64 ∗ ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
        ownMtFrag (atTid mainTid (fragSigMask 0#64)))
private def barrierShared (γ : BarrierHandle) : MtIPropFor BarrierExtra :=
  iprop(CWait ∗ isFutexBarrier nsRoot barrierObjAddr 2 γ barrierP barrierQ)
local instance (γ : BarrierHandle) : Persistent (barrierShared γ) := by dsimp only [barrierShared]; infer_instance

private theorem barrier_exchange_shift (E : CoPset) : bigSepFin 2 barrierP ⊢ |={E, E}=> bigSepFin 2 barrierQ := by
  refine BIBase.Entails.trans ?_ Iris.fupd_intro
  simp [bigSepFin_succ, bigSepFin_zero, barrierP, barrierQ]; exact sep_eq (by ac_rfl)

local notation "bWP" => wpStop (Extra := BarrierExtra) Program.pureMem (termStop barrierExitSpec)

private theorem stepCode {tid : Tid} {base pc pc' : BitVec 64} {ws : List (BitVec 32)} {w : BitVec 32}
    {A B R : MtIPropFor BarrierExtra} (i : Nat) (hget : ws[i]? = some w) (haddr : pc = base + BitVec.ofNat 64 (4 * i))
    (hstep : iprop(codeWord pc w ∗ A ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot Program.pureMem (termStop barrierExitSpec) bWP tid ⊤ pc
        (fun tn => iprop(⌜tn = .runnable pc'⌝ ∗ B)))
    (hcont : iprop(codeWords (Extra := BarrierExtra) base ws ∗ erasedTrace ∗ B ∗ R) ⊢ bWP tid ⊤ pc') :
    iprop(codeWords (Extra := BarrierExtra) base ws ∗ erasedTrace ∗ A ∗ R) ⊢ bWP tid ⊤ pc := by
  refine wpStop_step_run_lc hstep (R := iprop(codeWords (Extra := BarrierExtra) base ws ∗ erasedTrace ∗ R)) ?_ ?_
  · exact BIBase.Entails.trans sep_dup_pers (BIBase.Entails.trans (Iris.BI.sep_mono_left (codeWords_lookup i hget haddr))
      (BIBase.Entails.trans (Iris.BI.sep_mono_right (Iris.BI.sep_mono_right sep_dup_pers)) (sep_eq (by ac_rfl))))
  · exact BIBase.Entails.trans Iris.BI.sep_elim_right (ac_entails hcont)

private theorem stepPure {tid : Tid} {base pc pc' : BitVec 64} {ws : List (BitVec 32)} {w : BitVec 32}
    {rb rb' : MachineRegs} {R : MtIPropFor BarrierExtra} (i : Nat) (hget : ws[i]? = some w)
    (haddr : pc = base + BitVec.ofNat 64 (4 * i)) (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc w rb = some (pc', rb'))
    (hcont : iprop(codeWords (Extra := BarrierExtra) base ws ∗ erasedTrace ∗ regsOwnAt tid rb' ∗ R) ⊢ bWP tid ⊤ pc') :
    iprop(codeWords (Extra := BarrierExtra) base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗ R) ⊢ bWP tid ⊤ pc :=
  stepCode i hget haddr (wpOneStep_evalPureWord halign heval) hcont

private theorem stepStr32 {tid : Tid} {base pc ea off : BitVec 64} {ws : List (BitVec 32)} {w old : BitVec 32}
    {rn rt : Reg} {rb : MachineRegs} {r : ExclRes} {R : MtIPropFor BarrierExtra}
    (i : Nat) (hget : ws[i]? = some w) (haddr : pc = base + BitVec.ofNat 64 (4 * i))
    (halign : pc.toNat % 4 = 0) (hdec : Arm64.decode w = some (.str .W32 rt (.Offset rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + off = ea)
    (hcont : iprop(codeWords (Extra := BarrierExtra) base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
                   exclMonAt tid none ∗ ptsTo32 ea (.own 1) (BitVec.truncate 32 (rb.readReg64 rt)) ∗ R) ⊢ bWP tid ⊤ (pc + 4#64)) :
    iprop(codeWords (Extra := BarrierExtra) base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗
          exclMonAt tid r ∗ ptsTo32 ea (.own 1) old ∗ R) ⊢ bWP tid ⊤ pc :=
  ac_entails (stepCode (A := iprop(regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) old ∗ exclMonAt tid r))
    i hget haddr (ac_entails (wpOneStep_str32 (old := old) (r := r) halign hdec hrn hea)) (ac_entails hcont))

private theorem stepLdr32 {tid : Tid} {base pc ea off : BitVec 64} {ws : List (BitVec 32)} {w v : BitVec 32}
    {rn rt : Reg} {dq : DFrac} {rb : MachineRegs} {R : MtIPropFor BarrierExtra}
    (i : Nat) (hget : ws[i]? = some w) (haddr : pc = base + BitVec.ofNat 64 (4 * i))
    (halign : pc.toNat % 4 = 0) (hdec : Arm64.decode w = some (.ldr .W32 .W32 false rt (.Offset rn off)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + off = ea)
    (hcont : iprop(codeWords (Extra := BarrierExtra) base ws ∗ erasedTrace ∗
                   regsOwnAt tid (rb.writeReg .W32 rt (BitVec.zeroExtend 64 v)) ∗ ptsTo32 ea dq v ∗ R) ⊢ bWP tid ⊤ (pc + 4#64)) :
    iprop(codeWords (Extra := BarrierExtra) base ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ptsTo32 ea dq v ∗ R) ⊢ bWP tid ⊤ pc :=
  ac_entails (stepCode (A := iprop(regsOwnAt tid rb ∗ ptsTo32 ea dq v))
    i hget haddr (ac_entails (wpOneStep_ldr32 (v := v) (dq := dq) halign hdec hrn hea)) (ac_entails hcont))

private theorem fail_stub_wp (rb : MachineRegs) (entries : FsPath → Option FsEntry) :
    iprop(CFail ∗ erasedTrace ∗ regsOwnAt mainTid rb ∗ stdioFsRes entries ∗ singleThread (.own 1))
      ⊢ wpStop Program.pureMem (termStop barrierExitSpec) mainTid ⊤ barrierFailAddr := by
  refine stepPure 0 rfl (by decide) (by decide) (rb' := { rb with x0 := 11#64 }) rfl ?_
  refine stepPure 1 rfl (by decide) (by decide) (rb' := { rb with x0 := 11#64, x8 := 94#64 }) rfl ?_
  refine BIBase.Entails.trans (Iris.BI.sep_mono_left (codeWords_lookup 2 (addr := 0x1208#64) (w := svc0WordU) rfl (by decide))) ?_
  dsimp only [stdioFsRes]
  refine ac_entails (wpStop_exit_group_single (Φ_exit := barrierExitSpec) (pc := 0x1208#64)
    (rb := { rb with x0 := 11#64, x8 := 94#64 }) (outBytes := []) (errBytes := [])
    (dq := .own 1) (sdq := .own 1) (entries := entries) rfl (by decide) rfl ?_)
  intro _ _ _
  have hmask : (11#64 &&& 255#64) = 11#64 := by decide
  exact ⟨_, rfl, rfl, rfl, rfl, Or.inr hmask⟩

private theorem writeW32_x0 (rb : MachineRegs) (v : BitVec 32) :
    rb.writeReg .W32 (.gpr 0#5) (BitVec.zeroExtend 64 v) = { rb with x0 := BitVec.zeroExtend 64 v } := by
  simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem worker_wp {childTid : Tid} (hchild : 2 ≤ childTid) (γ : BarrierHandle) (rb : MachineRegs) :
    iprop(CWork ∗ erasedTrace ∗ regsOwnAt childTid rb ∗ exclMonAt childTid none ∗
          ptsTo32 barrierCellBAddr (.own 1) 0#32 ∗ barrierShared γ ∗ barrierTicket (N := 2) γ 1)
      ⊢ wpStop Program.pureMem (termStop barrierExitSpec) childTid ⊤ barrierWorkerAddr := by
  refine stepPure 0 rfl (by decide) (by decide) (rb' := { rb with x19 := 0x2000#64 }) rfl ?_
  refine stepPure 1 rfl (by decide) (by decide) (rb' := { rb with x19 := 0x2000#64, x2 := 25#64 }) rfl ?_
  refine stepStr32 2 rfl (by decide) (by decide) (rn := .gpr 19#5) (rt := .gpr 2#5) (off := 12#64) (by decide) (by decide) rfl ?_
  refine stepPure 3 rfl (by decide) (by decide) (rb' := { rb with x19 := 0x2000#64, x2 := 25#64, x0 := 0x2000#64 }) rfl ?_
  refine stepPure 4 rfl (by decide) (by decide) (rb' := { rb with x19 := 0x2000#64, x2 := 25#64, x0 := 0x2000#64, x1 := 2#64 }) rfl ?_
  let rbCall : MachineRegs := { rb with x19 := 0x2000#64, x2 := 25#64, x0 := 0x2000#64, x1 := 2#64, x30 := 0x1118#64 }
  refine stepPure 5 rfl (by decide) (by decide) (pc' := barrierWaitAddr) (rb' := rbCall) rfl ?_
  refine futexBarrier_wait_frame (N := 2) (ns := nsRoot) (E := ⊤) (γ := γ)
    (barrierAddr := barrierObjAddr) (waitPc := barrierWaitAddr) (P := barrierP) (Q := barrierQ) (i := 1)
    (rb := rbCall) (r := none) (F := iprop(CWork ∗ erasedTrace))
    rfl (by decide) (Namespace.sub_top nsRoot) rfl rfl (barrier_exchange_shift _) ?_ ?_
  · rw [show barrierP 1 = ptsTo32 barrierCellBAddr (.own 1) 25#32 by simp [barrierP]]; dsimp only [barrierShared]
    exact BIBase.Entails.trans (Iris.BI.sep_mono_right sep_dup_pers) (sep_eq (by ac_rfl))
  · intro rb' hpres
    rw [show barrierQ 1 = ptsTo32 barrierCellAAddr (.own 1) 17#32 by simp [barrierQ]]
    change _ ⊢ wpStop Program.pureMem (termStop barrierExitSpec) childTid ⊤ 0x1118#64
    refine ac_entails (stepLdr32 (base := barrierWorkerAddr) (ws := barrierWorkerWords)
      (R := exclMonAt childTid none) 6 rfl (by decide) (by decide) (rn := .gpr 19#5) (rt := .gpr 0#5) (off := 8#64)
      (by decide) (by decide) (by change rb'.x19 + 8#64 = barrierCellAAddr; rw [show rb'.x19 = 0x2000#64 from hpres.x19_eq]; decide) ?_)
    rw [writeW32_x0]
    refine stepPure 7 rfl (by decide) (by decide) (rb' := { rb' with x0 := 17#64, x8 := 93#64 }) rfl ?_
    refine BIBase.Entails.trans (Iris.BI.sep_mono_left (codeWords_lookup 8 (addr := 0x1120#64) (w := svc0WordU) rfl (by decide))) ?_
    exact drop_entails (D := iprop(ptsTo32 barrierCellAAddr (.own 1) 17#32 ∗ exclMonAt childTid none))
      (wpStop_exit_thread (tid := childTid) (pc := 0x1120#64) (rb := { rb' with x0 := 17#64, x8 := 93#64 }) rfl
        (by decide) (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : mainTid < 2) hchild)) rfl)

private theorem main_after_clone_wp (γ : BarrierHandle) (rb : MachineRegs) (entries : FsPath → Option FsEntry) :
    iprop(CMain ∗ erasedTrace ∗ regsOwnAt mainTid rb ∗ exclMonAt mainTid none ∗
          ptsTo32 barrierCellAAddr (.own 1) 0#32 ∗ barrierShared γ ∗
          barrierTicket (N := 2) γ 0 ∗ multiThreaded ∗ stdioFsRes entries)
      ⊢ wpStop Program.pureMem (termStop barrierExitSpec) mainTid ⊤ 0x101c#64 := by
  refine stepPure 7 rfl (by decide) (by decide) (rb' := { rb with x19 := 0x2000#64 }) rfl ?_
  refine stepPure 8 rfl (by decide) (by decide) (rb' := { rb with x19 := 0x2000#64, x2 := 17#64 }) rfl ?_
  refine stepStr32 9 rfl (by decide) (by decide) (rn := .gpr 19#5) (rt := .gpr 2#5) (off := 8#64) (by decide) (by decide) rfl ?_
  refine stepPure 10 rfl (by decide) (by decide) (rb' := { rb with x19 := 0x2000#64, x2 := 17#64, x0 := 0x2000#64 }) rfl ?_
  refine stepPure 11 rfl (by decide) (by decide) (rb' := { rb with x19 := 0x2000#64, x2 := 17#64, x0 := 0x2000#64, x1 := 2#64 }) rfl ?_
  let rbCall : MachineRegs := { rb with x19 := 0x2000#64, x2 := 17#64, x0 := 0x2000#64, x1 := 2#64, x30 := 0x1034#64 }
  refine stepPure 12 rfl (by decide) (by decide) (pc' := barrierWaitAddr) (rb' := rbCall) rfl ?_
  refine futexBarrier_wait_frame (N := 2) (ns := nsRoot) (E := ⊤) (γ := γ)
    (barrierAddr := barrierObjAddr) (waitPc := barrierWaitAddr) (P := barrierP) (Q := barrierQ) (i := 0)
    (rb := rbCall) (r := none) (F := iprop(CMain ∗ erasedTrace ∗ multiThreaded ∗ stdioFsRes entries))
    rfl (by decide) (Namespace.sub_top nsRoot) rfl rfl (barrier_exchange_shift _) ?_ ?_
  · rw [show barrierP 0 = ptsTo32 barrierCellAAddr (.own 1) 17#32 by simp [barrierP]]; dsimp only [barrierShared]
    exact BIBase.Entails.trans (Iris.BI.sep_mono_right sep_dup_pers) (sep_eq (by ac_rfl))
  · intro rb' hpres
    rw [show barrierQ 0 = ptsTo32 barrierCellBAddr (.own 1) 25#32 by simp [barrierQ]]
    change _ ⊢ wpStop Program.pureMem (termStop barrierExitSpec) mainTid ⊤ 0x1034#64
    refine ac_entails (stepLdr32 (base := barrierMainAddr) (ws := barrierMainWords)
      (R := iprop(exclMonAt mainTid none ∗ multiThreaded ∗ stdioFsRes entries))
      13 rfl (by decide) (by decide) (rn := .gpr 19#5) (rt := .gpr 0#5) (off := 12#64) (by decide) (by decide)
      (by change rb'.x19 + 12#64 = barrierCellBAddr; rw [show rb'.x19 = 0x2000#64 from hpres.x19_eq]; decide) ?_)
    rw [writeW32_x0]
    refine stepPure 14 rfl (by decide) (by decide) (rb' := { rb' with x0 := 42#64 }) rfl ?_
    refine stepPure 15 rfl (by decide) (by decide) (rb' := { rb' with x0 := 42#64, x8 := 94#64 }) rfl ?_
    refine BIBase.Entails.trans (Iris.BI.sep_mono_left (codeWords_lookup 16 (addr := 0x1040#64) (w := svc0WordU) rfl (by decide))) ?_
    dsimp only [stdioFsRes]
    refine drop_entails (D := iprop(ptsTo32 barrierCellBAddr (.own 1) 25#32 ∗ exclMonAt mainTid none))
      (wpStop_exit_group_multi (Φ_exit := barrierExitSpec) (pc := 0x1040#64)
        (rb := { rb' with x0 := 42#64, x8 := 94#64 }) (outBytes := []) (errBytes := [])
        (dq := .own 1) (entries := entries) rfl (by decide) rfl ?_)
    intro _ _ _
    have hmask : (42#64 &&& 255#64) = 42#64 := by decide
    exact ⟨_, rfl, rfl, rfl, rfl, Or.inl hmask⟩

private theorem eval_cbz_0x1014 (rb : MachineRegs) {v : BitVec 64} (hx0 : rb.x0 = v) :
    evalPureWord? 0x1014#64 0xb4000760#32 rb =
      some (if (v == 0#64) then barrierWorkerAddr else 0x1018#64, rb) := by
  have hdec : Arm64.decode 0xb4000760#32 = some (.cbz .W64 false (.gpr 0#5) 0xec#64) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg,
    MachineRegs.readReg64, MachineRegs.readGpr, hx0, barrierWorkerAddr]

private theorem eval_tbnz_0x1018 (rb : MachineRegs) {v : BitVec 64} (hx0 : rb.x0 = v) :
    evalPureWord? 0x1018#64 0xb7f80f40#32 rb =
      some (if v[63] then barrierFailAddr else 0x101c#64, rb) := by
  have hdec : Arm64.decode 0xb7f80f40#32 = some (.tbz .W64 true (.gpr 0#5) 63 0x1e8#64) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, AtomSep.evalPureInstr?, MachineRegs.readReg64,
    MachineRegs.readGpr, hx0, barrierFailAddr]

private theorem child_from_clone_wp (γ : BarrierHandle) (rbClone : MachineRegs) (tp sm : BitVec 64) :
    iprop(CMain ∗ erasedTrace ∗ CWork ∗ barrierShared γ ∗
          barrierTicket (N := 2) γ 1 ∗ ptsTo32 barrierCellBAddr (.own 1) 0#32)
      ⊢ iprop(∀ childTid : Tid, ⌜2 ≤ childTid⌝ -∗
              (multiThreaded ∗
               regsOwnAt childTid { rbClone with x0 := 0#64, sp := if (rbClone.x1 == 0#64) = true then rbClone.sp else rbClone.x1 } ∗
               tpidrOwnAt childTid .discard (if (rbClone.x0 &&& CLONE_SETTLS != 0#64) = true then rbClone.x3 else tp) ∗
               ownMtFrag (atTid childTid (fragSigAltStack {})) ∗ ownMtFrag (atTid childTid (fragSigMask sm)) ∗
               ownMtFrag (atTid childTid (fragSigPending 0#64)) ∗ exclMonAt childTid none) -∗
              wpStop Program.pureMem (termStop barrierExitSpec) childTid ⊤ (0x1010#64 + 4#64)) := by
  refine Iris.BI.forall_intro fun childTid => Iris.BI.wand_intro_left (sep_pure_elim fun hchild => Iris.BI.wand_intro_left ?_)
  change _ ⊢ wpStop Program.pureMem (termStop barrierExitSpec) childTid ⊤ 0x1014#64
  let childRb : MachineRegs := { rbClone with x0 := 0#64, sp := if (rbClone.x1 == 0#64) = true then rbClone.sp else rbClone.x1 }
  refine drop_entails (D := iprop(multiThreaded ∗
    tpidrOwnAt childTid .discard (if (rbClone.x0 &&& CLONE_SETTLS != 0#64) = true then rbClone.x3 else tp) ∗
    ownMtFrag (atTid childTid (fragSigAltStack {})) ∗ ownMtFrag (atTid childTid (fragSigMask sm)) ∗ ownMtFrag (atTid childTid (fragSigPending 0#64))))
    (stepPure (base := barrierMainAddr) (ws := barrierMainWords)
      (R := iprop(exclMonAt childTid none ∗ ptsTo32 barrierCellBAddr (.own 1) 0#32 ∗ CWork ∗ barrierShared γ ∗ barrierTicket (N := 2) γ 1))
      5 rfl (by decide) (by decide) (eval_cbz_0x1014 childRb (v := 0#64) rfl) ?_)
  exact drop_entails (D := CMain) (worker_wp hchild γ childRb)

private theorem parent_from_clone_wp (γ : BarrierHandle) (rbClone : MachineRegs) (entries : FsPath → Option FsEntry) :
    iprop(CMain ∗ CFail ∗ barrierShared γ ∗ barrierTicket (N := 2) γ 0 ∗
          exclMonAt mainTid none ∗ ptsTo32 barrierCellAAddr (.own 1) 0#32 ∗ stdioFsRes entries)
      ⊢ iprop((tpidrOwnAt mainTid .discard 0#64 ∗ ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
               ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗ erasedTrace ∗
               ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
                 multiThreaded ∗ regsOwnAt mainTid { rbClone with x0 := BitVec.ofNat 64 retTid }) ∨
                (∃ err, ⌜err = -Arm64.EAGAIN ∨ err = -AsmCore.ENOMEM⌝ ∗
                        singleThread (.own 1) ∗ regsOwnAt mainTid { rbClone with x0 := err }))) -∗
              wpStop Program.pureMem (termStop barrierExitSpec) mainTid ⊤ (0x1010#64 + 4#64)) := by
  refine Iris.BI.wand_intro_left ?_; change _ ⊢ wpStop Program.pureMem (termStop barrierExitSpec) mainTid ⊤ 0x1014#64
  refine drop_entails (D := cloneSigRes) (Q := iprop(
    ((∃ retTid : Tid, ⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
      multiThreaded ∗ regsOwnAt mainTid { rbClone with x0 := BitVec.ofNat 64 retTid }) ∨
     (∃ err, ⌜err = -Arm64.EAGAIN ∨ err = -AsmCore.ENOMEM⌝ ∗ singleThread (.own 1) ∗ regsOwnAt mainTid { rbClone with x0 := err })) ∗
    (CMain ∗ erasedTrace ∗ CFail ∗ barrierShared γ ∗ barrierTicket (N := 2) γ 0 ∗
     exclMonAt mainTid none ∗ ptsTo32 barrierCellAAddr (.own 1) 0#32 ∗ stdioFsRes entries)))
    ?_ (by dsimp only [cloneSigRes]; ac_rfl)
  rw [mtIProp_eq_of_equiv Iris.BI.sep_or_right]
  refine Iris.BI.or_elim ?_ ?_
  · rw [mtIProp_eq_of_equiv Iris.BI.sep_exists_right]; refine Iris.BI.exists_elim fun retTid => ?_
    let rbOk : MachineRegs := { rbClone with x0 := BitVec.ofNat 64 retTid }
    refine ac_entails (sep_pure_elim fun ⟨hlo, hhi⟩ => ?_)
      (Q := iprop(⌜2 ≤ retTid ∧ retTid < Arm64.Process.PID_MAX_LIMIT⌝ ∗
        (CMain ∗ erasedTrace ∗ regsOwnAt mainTid rbOk ∗ exclMonAt mainTid none ∗
          ptsTo32 barrierCellAAddr (.own 1) 0#32 ∗ barrierShared γ ∗ barrierTicket (N := 2) γ 0 ∗
          multiThreaded ∗ stdioFsRes entries ∗ CFail)))
    have hcbz : evalPureWord? 0x1014#64 0xb4000760#32 rbOk = some (0x1018#64, rbOk) := by
      have hne : (BitVec.ofNat 64 retTid == 0#64) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h; have hv := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hhi (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 64))] at hv
        change retTid = 0 at hv; exact absurd (hv ▸ (show (2 : Nat) ≤ retTid from hlo)) (by decide)
      simpa [hne] using eval_cbz_0x1014 rbOk (v := BitVec.ofNat 64 retTid) rfl
    have htbnz : evalPureWord? 0x1018#64 0xb7f80f40#32 rbOk = some (0x101c#64, rbOk) := by
      have hbit : (BitVec.ofNat 64 retTid)[63] = false := by
        rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans hhi (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 64))]
        exact Nat.testBit_lt_two_pow (Nat.lt_trans hhi (by decide : Arm64.Process.PID_MAX_LIMIT < 2 ^ 63))
      simpa [hbit] using eval_tbnz_0x1018 rbOk (v := BitVec.ofNat 64 retTid) rfl
    refine drop_entails (D := CFail)
      (stepPure (base := barrierMainAddr) (ws := barrierMainWords)
        (R := iprop(exclMonAt mainTid none ∗ ptsTo32 barrierCellAAddr (.own 1) 0#32 ∗
          barrierShared γ ∗ barrierTicket (N := 2) γ 0 ∗ multiThreaded ∗ stdioFsRes entries))
        5 rfl (by decide) (by decide) hcbz ?_)
    refine stepPure 6 rfl (by decide) (by decide) htbnz ?_
    exact ac_entails (main_after_clone_wp γ rbOk entries)
  · rw [mtIProp_eq_of_equiv Iris.BI.sep_exists_right]; refine Iris.BI.exists_elim fun err => ?_
    let rbErr : MachineRegs := { rbClone with x0 := err }
    refine ac_entails (sep_pure_elim fun herr => BIBase.Entails.trans Iris.BI.sep_elim_left ?_)
      (Q := iprop(⌜err = -Arm64.EAGAIN ∨ err = -AsmCore.ENOMEM⌝ ∗
        (CMain ∗ erasedTrace ∗ regsOwnAt mainTid rbErr ∗ CFail ∗ stdioFsRes entries ∗ singleThread (.own 1)) ∗
        (barrierShared γ ∗ barrierTicket (N := 2) γ 0 ∗ exclMonAt mainTid none ∗ ptsTo32 barrierCellAAddr (.own 1) 0#32)))
    have hcbz : evalPureWord? 0x1014#64 0xb4000760#32 rbErr = some (0x1018#64, rbErr) := by
      have hne : (err == 0#64) = false := by rcases herr with rfl | rfl <;> decide
      simpa [hne] using eval_cbz_0x1014 rbErr (v := err) rfl
    have htbnz : evalPureWord? 0x1018#64 0xb7f80f40#32 rbErr = some (barrierFailAddr, rbErr) := by
      have hbit : err[63] = true := by rcases herr with rfl | rfl <;> decide
      simpa [hbit] using eval_tbnz_0x1018 rbErr (v := err) rfl
    refine stepPure 5 rfl (by decide) (by decide) hcbz (stepPure 6 rfl (by decide) (by decide) htbnz ?_)
    exact drop_entails (D := CMain) (fail_stub_wp rbErr entries)

private theorem fragPtsTo_16_split :
    ownMtFrag (Extra := BarrierExtra) (atTid mainTid (fragPtsTo barrierObjAddr (.own 1) zero16))
      = iprop(ptsTo32 (Extra := BarrierExtra) barrierObjAddr (.own 1) 0#32 ∗
              ptsTo32 (barrierObjAddr + 4#64) (.own 1) 0#32 ∗
              ptsTo32 barrierCellAAddr (.own 1) 0#32 ∗ ptsTo32 barrierCellBAddr (.own 1) 0#32) := by
  have hrep : zero16 = leBytes32 0#32 ++ (leBytes32 0#32 ++ (leBytes32 0#32 ++ leBytes32 0#32)) := by decide
  rw [hrep, fragPtsTo_append (by decide), fragPtsTo_append (by decide), fragPtsTo_append (by decide)]
  simp only [atTid_op, ownMtFrag_op, ← ptsTo32_eq_atTid mainTid]
  rw [show barrierObjAddr + BitVec.ofNat 64 (leBytes32 0#32).length = barrierObjAddr + 4#64 by decide,
      show barrierObjAddr + 4#64 + BitVec.ofNat 64 (leBytes32 0#32).length = barrierCellAAddr by decide,
      show barrierCellAAddr + BitVec.ofNat 64 (leBytes32 0#32).length = barrierCellBAddr by decide]

private theorem barrier_program_wp :
    iprop(singleThread (Extra := BarrierExtra) (.own 1) ∗
          ownMtFrag (atTid mainTid barrierBaseFrag) ∗ erasedTrace ∗ exclMonAt mainTid none)
      ⊢ |={⊤, ⊤}=> wpGen (Extra := BarrierExtra) Program.pureMem barrierExitSpec mainTid ⊤ barrierInitState.pc := by
  refine BIBase.Entails.trans ?_ Iris.fupd_intro; rw [wpGen_eq]
  change _ ⊢ wpStop (Extra := BarrierExtra) Program.pureMem (termStop barrierExitSpec) mainTid ⊤ barrierMainAddr
  let rb0 : MachineRegs := MachineRegs.ofState barrierInitState
  have hfrag : ownMtFrag (Extra := BarrierExtra) (atTid mainTid barrierBaseFrag) ⊢
      iprop(mtCpuLse ∗ regsOwnAt mainTid rb0 ∗ cloneSigRes ∗ stdioFsRes barrierInitState.os.fs.entries ∗
            CMain ∗ CWork ∗ CFail ∗ CWait ∗ ptsTo32 barrierObjAddr (.own 1) 0#32 ∗
            ptsTo32 (barrierObjAddr + 4#64) (.own 1) 0#32 ∗ ptsTo32 barrierCellAAddr (.own 1) 0#32 ∗
            ptsTo32 barrierCellBAddr (.own 1) 0#32) := by
    have hun : ownMtFrag (Extra := BarrierExtra) (atTid mainTid (ofLinux ({} : LinuxMemFrag))) = iprop(emp) := by
      simp [ofLinux, atTid_unit, ownMtFrag_unit]
    simp only [barrierBaseFrag, barrierLinuxFrag, barrierCodeSegs, codeSegsFrag,
      ofLinux_op, ofLinux_fragSigAltStack, ofLinux_fragSigMask, ofLinux_fragStdout, ofLinux_fragStderr,
      ofLinux_fragFsEntries, ofLinux_fragCodeAt, ofLinux_fragPtsTo, atTid_op, ownMtFrag_op,
      ← mtCpuProfileOwn_eq, ← regsOwnAt_eq, ← tpidrOwnAt_eq, fragPtsTo_16_split, hun, sep_emp_r, cloneSigRes, stdioFsRes]
    exact BIBase.Entails.trans
      (Iris.BI.sep_mono (mtCpuLse_of_profile (Extra := BarrierExtra) (c := barrierInitState.cpu) rfl)
      (Iris.BI.sep_mono_right (Iris.BI.sep_mono_right (Iris.BI.sep_mono_right (Iris.BI.sep_mono_right
      (Iris.BI.sep_mono_right (Iris.BI.sep_mono_right (Iris.BI.sep_mono_right (Iris.BI.sep_mono_left
        (Iris.BI.sep_mono (codeWords_of_frag barrierMainAddr barrierMainWords (by decide))
        (Iris.BI.sep_mono (codeWords_of_frag barrierWorkerAddr barrierWorkerWords (by decide))
        (Iris.BI.sep_mono (codeWords_of_frag barrierFailAddr barrierFailWords (by decide))
          (codeWords_of_frag barrierWaitAddr futexBarrierWaitWords (by decide)))))))))))))) (sep_eq (by ac_rfl))
  refine BIBase.Entails.trans (Iris.BI.sep_mono_right (Iris.BI.sep_mono_left hfrag)) ?_
  rw [← wpModeStop_div]
  refine ac_entails (futexBarrier_alloc_wpMode (m := .div) (N := 2) (ns := nsRoot) (E := ⊤)
    (barrierAddr := barrierObjAddr) (P := barrierP) (Q := barrierQ)
    (R := iprop(CMain ∗ erasedTrace ∗ regsOwnAt mainTid rb0 ∗ exclMonAt mainTid none ∗
      cloneSigRes ∗ stdioFsRes barrierInitState.os.fs.entries ∗ singleThread (.own 1) ∗
      CWork ∗ CFail ∗ CWait ∗ ptsTo32 barrierCellAAddr (.own 1) 0#32 ∗ ptsTo32 barrierCellBAddr (.own 1) 0#32))
    (by decide) (by decide) (by decide) (by decide) ?_)
  intro γ; rw [wpModeStop_div]; simp only [bigSepFin_succ, bigSepFin_zero, sep_emp_r]
  rw [show (Fin.succ (0 : Fin 1) : Fin 2) = 1 from rfl]
  refine ac_entails (Q := iprop(CMain ∗ erasedTrace ∗ regsOwnAt mainTid rb0 ∗
    (barrierShared γ ∗ barrierTicket (N := 2) γ 0 ∗ barrierTicket (N := 2) γ 1 ∗ exclMonAt mainTid none ∗
     cloneSigRes ∗ stdioFsRes barrierInitState.os.fs.entries ∗ singleThread (.own 1) ∗ CWork ∗ CFail ∗
     ptsTo32 barrierCellAAddr (.own 1) 0#32 ∗ ptsTo32 barrierCellBAddr (.own 1) 0#32)))
    ?_ (by dsimp only [barrierShared]; ac_rfl)
  refine stepPure 0 rfl (by decide) (by decide) (rb' := { rb0 with x0 := 0x0f00#64 }) rfl ?_
  refine stepPure 1 rfl (by decide) (by decide) (pc' := 0x1008#64) (rb' := { rb0 with x0 := 0x10f00#64 }) (by decide) ?_
  refine stepPure 2 rfl (by decide) (by decide) (rb' := { rb0 with x0 := 0x10f00#64, x1 := 0#64 }) rfl ?_
  let rbClone : MachineRegs := { rb0 with x0 := 0x10f00#64, x1 := 0#64, x8 := 220#64 }
  refine stepPure 3 rfl (by decide) (by decide) (rb' := rbClone) rfl ?_
  refine BIBase.Entails.trans sep_dup_pers
    (BIBase.Entails.trans (Iris.BI.sep_mono_left (BIBase.Entails.trans Iris.BI.persistent_sep_dup.1
      (Iris.BI.sep_mono_left (codeWords_lookup 4 (addr := 0x1010#64) (w := svc0WordU) rfl (by decide)))))
    (BIBase.Entails.trans (Iris.BI.sep_mono_right (Iris.BI.sep_mono_right
      (BIBase.Entails.trans sep_dup_pers
        (Iris.BI.sep_mono_right (Iris.BI.sep_mono_right (Iris.BI.sep_mono_right sep_dup_pers)))))) ?_))
  refine BIBase.Entails.trans ?_
    (wpStop_clone_first (pc := 0x1010#64) (rb := rbClone) (dq := .discard) (tp := 0#64) (sas := {}) (sm := 0#64)
      rfl (by decide) rfl (by decide) (by decide) (by decide) (by decide))
  refine ac_entails
    (Iris.BI.sep_mono_right (Iris.BI.sep_mono_right (Iris.BI.sep_mono_right (Iris.BI.sep_mono_right
    (Iris.BI.sep_mono_right (Iris.BI.sep_mono_right (Iris.BI.sep_mono_right
      (Iris.BI.sep_mono (child_from_clone_wp γ rbClone 0#64 0#64)
        (parent_from_clone_wp γ rbClone barrierInitState.os.fs.entries)))))))))
    (by dsimp only [cloneSigRes]; ac_rfl)

/-! ## Section 4: Closed End-to-End Multi-Threaded Adequacy Theorems -/

public section

private theorem barrierBaseFrag_hwMonRel :
    MtHwMonRel .conc (GhostMtState.ofSingle barrierInitState) (atTid mainTid barrierBaseFrag) := by
  have hhw0 : barrierBaseFrag.hwMon =
      { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none,
        cpuBits := some (Iris.toAgree ⟨cpuProfileToBits barrierInitState.cpu⟩) } := rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [mtExclMonAddrUnknownOnly_atTid_iff, hhw0]; trivial
  · intro t _ _; dsimp only [atTid, toThreadCpu]; split <;> trivial
  · intro t; dsimp only [atTid, toThreadCpu]; split <;> trivial
  · intro t ⟨_, hc⟩; dsimp only [atTid, toThreadCpu] at hc; split at hc <;> cases hc
  · intro ag hag; simp [atTid, hhw0] at hag
  · intro ag hag; simp [atTid, hhw0] at hag
  · intro ag hag; simp only [atTid, hhw0, Option.some.injEq] at hag; exact hag.symm

/-- Closed end-to-end adequacy theorem for the 2-thread `FutexBarrier` ownership-exchange
    program under `Program.pureMem`: every reachable state either still has a valid next
    step or cleanly terminates (`signal = none`, empty `stdout`/`stderr`) with exit code
    `42` when `SYS_clone` spawned the worker or `11` (`EAGAIN`) when `SYS_clone` failed. -/
theorem barrier_example_adequacy :
    ∀ ms' tr, MtStepsTrace Program.pureMem (MtState.ofSingle barrierInitState) ms' tr →
      (∃ o, ProcessTerminated ms' o ∧ barrierExitSpec ms' o tr) ∨
        (ms'.procStatus = .Running ∧ ∃ ms'', MtStepU Program.pureMem ms' ms'') :=
  mt_wpGen_adequacy_outcome_erased_excl (Extra := BarrierExtra) (f0 := atTid mainTid barrierBaseFrag)
    rfl barrierInitState_userVaMapped ⟨by decide, by decide, rfl⟩ barrierBaseFrag_rel
    ((mtTpidrDiscardOnly_atTid_iff mainTid barrierBaseFrag).mpr (by dsimp [TpidrDiscardOnly, barrierBaseFrag]; trivial))
    (mtDitRel_atTid (GhostMtState.ofSingle barrierInitState) mainTid barrierBaseFrag)
    barrier_program_wp ((mtExclMonUnknownOnly_atTid_iff mainTid barrierBaseFrag).mpr trivial)
    (hhw := barrierBaseFrag_hwMonRel)

/-- Closed `ProcessPartialRunsTo` theorem for the 2-thread `FutexBarrier` ownership-exchange
    program under `Program.pureMem`. -/
theorem barrier_example_partialRunsTo :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle barrierInitState)
      barrierOutcomePost (fun _ => False) (fun _ _ => True) := by
  refine mt_wp_adequacy_processPartialRunsTo_erased_excl (Extra := BarrierExtra) (f0 := atTid mainTid barrierBaseFrag)
    rfl barrierInitState_userVaMapped ⟨by decide, by decide, rfl⟩ barrierBaseFrag_rel
    ((mtTpidrDiscardOnly_atTid_iff mainTid barrierBaseFrag).mpr (by dsimp [TpidrDiscardOnly, barrierBaseFrag]; trivial))
    (mtDitRel_atTid (GhostMtState.ofSingle barrierInitState) mainTid barrierBaseFrag) ?_
    ((mtExclMonUnknownOnly_atTid_iff mainTid barrierBaseFrag).mpr trivial)
    (hhw := barrierBaseFrag_hwMonRel)
  exact BIBase.Entails.trans barrier_program_wp (Iris.fupd_mono
    (wpGen_mono (fun _ _ _ h => by
      rcases h with ⟨_, rfl, hsig, hout, herr, hcode⟩; exact ⟨⟨hsig, hout, herr, hcode⟩, trivial⟩)
      mainTid ⊤ barrierInitState.pc))

end

end ProofLib.Arm64.Concurrent.Lib
