/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.MtWpUnified
public import ProofLib.Arm64.BV.EvalPure
import ProofLib.Arm64.Core.MtWorldBridge
import ProofLib.Core.ModelCore
import ProofLib.Arm64.Core.Model
import Iris.Algebra.CMRA
import Iris.BI.DerivedLaws
import Iris.BI.DerivedLawsLater

/-!
# Unified AArch64 Instruction Step Rules (`ProofLib.Arm64.Concurrent.Lib.Steps`)

- **Layer / Role**: Untrusted AArch64 concurrency library (`Role::Proof`, 0 TCB).
- **Purpose**:
  1. **Thread-independent code & 32-bit word assertions**: `codeWord`, `codeWords` (persistent,
     timeless, with `codeWords_lookup` and `codeWords_of_frag`), and `ptsTo32` (timeless,
     persistent at `.discard`, fractional split/combine, agreement, and full-ownership exclusivity).
  2. **Reusable `MtMachineRelProp` / `MtState` helpers**: instruction fetch, register agreement,
     32-bit read/write-permission extraction, `UserVaMapped` / `MtSigStateInv` /
     `ExclMonPreservedOrCleared` preservation, and `ownMtStateAuth` update rules for
     `applyThreadSingle` (reused by `SyscallSteps` and client proofs).
  3. **Atomic single-step `wpOneStepModeStop .tot` rules** (over native Slot-13 `ExclMonUR` in
     `MtStateInterpStop` with `erasedTrace`, valid in both `.tot` and `.div`):
     - `wpOneStep_evalPure` / `wpOneStep_evalPureWord` (all pure register/branch instructions),
     - `wpOneStep_ldr32`, `wpOneStep_str32` (ordinary 32-bit base+offset load/store),
     - `wpOneStep_ldar32`, `wpOneStep_stlr32` (`LDAR` / `STLR`),
     - `wpOneStep_cas32` (`CAS*` 32-bit), `wpOneStep_atomicRmw32` (LSE `LDADD*` / `SWP*` / ...),
     - `wpOneStep_ldxr32`, `wpOneStep_stxr32` (LL/SC `LDXR*` / `STXR*` using native `exclMonAt`,
       proving `cur = expected` on commit and handling both lost-monitor and spurious failures).
  4. **CPS stepping, framing, & invariant-opening combinators**: `wpOneStepModeStop_frame_laterMode_r`,
     `wpModeStop_fold`, `wpStop_fold`, `wpModeStop_step_run`, `wpStop_step_run_lc`,
     `wpStop_step_run_later`, `wpModeStop_step_inv`, `wpStop_step_inv_lc`, and
     `wpOneStepModeStop_{mode,div}_run_of_tot`.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace ProofLib.Arm64.Concurrent.Lib

open _root_.Arm64 _root_.Arm64.Process AsmCore
open AtomSep.MtIris
open AtomSep (DiscreteVal MachineRegs MachineFrag MachineRelProp UserVaMapped
  fragRegs fragCodeAt fragPtsTo fragPtsToUninit fragRegsCore fragCodeAtCore
  fragPtsToCore fragPtsToUninitCore arm64LinuxCpuView evalPureInstr?
  LinuxMemFrag DataCellUR DataCellRel)
open Iris Iris.OFE Iris.ORA Iris.UORA Iris.BI Iris.View

/-! ## 1. Pure Byte / Alignment / Atomic-Op Helpers -/

@[simp] theorem leBytes32_length (v : BitVec 32) : (leBytes32 v).length = 4 := rfl

theorem read32_of_read8_leBytes32 {m : Memory} {addr : BitVec 64} {v : BitVec 32}
    (h : ∀ (i : Nat) (hi : i < 4), m.read8 (addr + BitVec.ofNat 64 i) = (leBytes32 v)[i]'hi) :
    m.read32 addr = v := by
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  simp only [leBytes32, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3
  change ((m.read8 (addr + 3#64) ++ m.read8 (addr + 2#64)) ++ m.read8 (addr + 1#64)) ++
      m.read8 (addr + 0#64) = v
  rw [h0, h1, h2, h3]
  exact AtomSep.concat_leBytes32_core v

theorem leBytes32_inj {v1 v2 : BitVec 32} (h : leBytes32 v1 = leBytes32 v2) : v1 = v2 := by
  simp only [leBytes32, List.cons.injEq, and_true] at h
  rcases h with ⟨h0, h1, h2, h3⟩
  rw [← AtomSep.concat_leBytes32_core v1, ← AtomSep.concat_leBytes32_core v2, h0, h1, h2, h3]

theorem isAligned_w32_of_mod4 {ea : BitVec 64} (h : ea.toNat % 4 = 0) :
    MemWidth.isAligned .W32 ea = true := by
  simp only [MemWidth.isAligned, beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.zero_mod]
  have h3 : (0b11 : Nat) % 2 ^ 64 = 3 := by decide
  rw [h3]
  have : ea.toNat &&& 3 = ea.toNat % 4 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod ea.toNat 2
  omega

theorem checkRegSPAligned_of_ne_sp {s : Arm64.State} {rn : Reg} (h : rn ≠ .sp) :
    checkRegSPAligned s rn = true := by
  cases rn with
  | sp => exact absurd rfl h
  | xzr => rfl
  | gpr _ => rfl

theorem zeroExtend_32_64_eq_iff (a b : BitVec 32) :
    a.zeroExtend 64 = b.zeroExtend 64 ↔ a = b := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth] at ht
    have ha := a.isLt; have hb := b.isLt
    omega
  · intro h; subst h; rfl

theorem evalAtomicOp_swp32 (old rs : BitVec 64) :
    (evalAtomicOp .SWP .W32 old rs).truncate 32 = rs.truncate 32 := by
  simp only [evalAtomicOp, MemWidth.bytes, show ¬ (4 * 8 ≥ 64) by decide, ↓reduceIte]
  have hm : (1#64 <<< 32 - 1#64 : BitVec 64) = 0xffffffff#64 := by decide
  rw [show (4 * 8 : Nat) = 32 from rfl, hm]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_ofNat]
  have h32 : (0xffffffff : Nat) % 2 ^ 64 = 2 ^ 32 - 1 := by decide
  rw [h32]
  simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

theorem evalAtomicOp_add32 (old : BitVec 32) (rs : BitVec 64) :
    (evalAtomicOp .ADD .W32 (old.zeroExtend 64) rs).truncate 32 = old + rs.truncate 32 := by
  simp only [evalAtomicOp, MemWidth.bytes, show ¬ (4 * 8 ≥ 64) by decide, ↓reduceIte]
  have hm : (1#64 <<< 32 - 1#64 : BitVec 64) = 0xffffffff#64 := by decide
  rw [show (4 * 8 : Nat) = 32 from rfl, hm]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  have h32 : (0xffffffff : Nat) % 2 ^ 64 = 2 ^ 32 - 1 := by decide
  rw [h32]
  simp only [Nat.and_two_pow_sub_one_eq_mod]
  have ho : old.toNat < 2 ^ 32 := old.isLt
  have hmod : ∀ x : Nat, x % 2 ^ 64 % 2 ^ 32 = x % 2 ^ 32 := fun x =>
    Nat.mod_mod_of_dvd x (by decide : 2 ^ 32 ∣ 2 ^ 64)
  rw [hmod, Nat.mod_mod, hmod, Nat.mod_eq_of_lt ho, Nat.add_mod_mod]

/-! ## 2. Thread-Independent Code & 32-Bit Points-To Assertions -/

private theorem upred_eq_of_equiv {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P ⊣⊢ Q) : P = Q := by
  cases P; cases Q
  congr
  funext n x
  exact propext ⟨fun hp => h.mp n x hp, fun hq => h.mpr n x hq⟩

private theorem dfrac_own_one_op_invalid_aux (dq : DFrac) : ¬ ✓ (DFrac.own 1 • dq : DFrac) := by
  cases dq with
  | own q =>
    intro hv
    have hle : ((1 : Qp) + q).val ≤ 1 := DFrac.valid_own.mp hv
    have hpos := q.2
    grind
  | discard =>
    intro hv
    have hlt : (1 : Qp).val < 1 := DFrac.valid_own_op_discard.mp hv
    grind
  | ownDiscard q =>
    intro hv
    have hlt : ((1 : Qp) + q).val < 1 := hv
    have hpos := q.2
    grind

theorem atTid_fragCodeAt_eq (t1 t2 : Tid) (addr : BitVec 64) (bs : List (BitVec 8)) :
    atTid t1 (fragCodeAt addr bs) = atTid t2 (fragCodeAt addr bs) := by
  apply MtMachineFrag.ext
  · funext t
    simp only [atTid]
    have hcpu : toThreadCpu (fragCodeAt addr bs) = {} := rfl
    simp [hcpu]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem atTid_fragPtsTo_eq (t1 t2 : Tid) (addr : BitVec 64) (dq : DFrac)
    (bs : List (BitVec 8)) :
    atTid t1 (fragPtsTo addr dq bs) = atTid t2 (fragPtsTo addr dq bs) := by
  apply MtMachineFrag.ext
  · funext t
    simp only [atTid]
    have hcpu : toThreadCpu (fragPtsTo addr dq bs) = {} := rfl
    simp [hcpu]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- Persistent, thread-independent ownership of the immutable hardware `CpuProfile` `c`. -/
def mtCpuProfileOwn {Extra : Nat → Iris.GFunctor} (c : CpuProfile) : MtIPropFor Extra :=
  ownMtFrag (atTid mainTid (AtomSep.fragCpuProfile c))

theorem mtCpuProfileOwn_eq {Extra : Nat → Iris.GFunctor} (c : CpuProfile) :
    mtCpuProfileOwn (Extra := Extra) c = ownMtFrag (atTid mainTid (AtomSep.fragCpuProfile c)) := by
  rfl

instance instTimelessMtCpuProfileOwn {Extra : Nat → Iris.GFunctor} (c : CpuProfile) :
    Timeless (mtCpuProfileOwn (Extra := Extra) c) :=
  instTimelessOwnUCMRA 2 MachineGName (◯V (atTid mainTid (AtomSep.fragCpuProfile c)))

instance instPersistentMtCpuProfileOwn {Extra : Nat → Iris.GFunctor} (c : CpuProfile) :
    Persistent (mtCpuProfileOwn (Extra := Extra) c) where
  persistent := by
    haveI : ORA.CoreId (atTid mainTid (AtomSep.fragCpuProfile c)) := by
      refine ⟨congrArg some (MtMachineFrag.ext ?_ rfl rfl rfl rfl ?_)⟩
      · funext t
        change ORA.core (if t == mainTid then toThreadCpu (AtomSep.fragCpuProfile c) else {}) =
          if t == mainTid then toThreadCpu (AtomSep.fragCpuProfile c) else {}
        split <;> exact ThreadCpuFrag.ext rfl rfl rfl rfl rfl rfl rfl rfl
      · rfl
    haveI : ORA.CoreId (◯V (atTid mainTid (AtomSep.fragCpuProfile c)) : MtMachineUR) :=
      Iris.View.instCoreIdFrag
    exact (ownUCMRA_coreId_pers 2 MachineGName _).trans affinely_elim

/-- Persistent assertion that the active hardware `CpuProfile` satisfies `P`. -/
def mtCpuProp {Extra : Nat → Iris.GFunctor} (P : CpuProfile → Prop) : MtIPropFor Extra :=
  iprop(∃ c : CpuProfile, ⌜P c⌝ ∗ mtCpuProfileOwn c)

theorem mtCpuProp_eq {Extra : Nat → Iris.GFunctor} (P : CpuProfile → Prop) :
    mtCpuProp (Extra := Extra) P = iprop(∃ c : CpuProfile, ⌜P c⌝ ∗ mtCpuProfileOwn c) := by
  rfl

instance instTimelessMtCpuProp {Extra : Nat → Iris.GFunctor} (P : CpuProfile → Prop) :
    Timeless (mtCpuProp (Extra := Extra) P) := by
  unfold mtCpuProp; infer_instance

instance instPersistentMtCpuProp {Extra : Nat → Iris.GFunctor} (P : CpuProfile → Prop) :
    Persistent (mtCpuProp (Extra := Extra) P) := by
  unfold mtCpuProp; infer_instance

/-- Persistent assertion that `FEAT_LSE` (`CAS*`, `LDADD*`, `SWP*`, ...) is enabled on this CPU. -/
def mtCpuLse {Extra : Nat → Iris.GFunctor} : MtIPropFor Extra :=
  mtCpuProp (fun c => c.lse = true)

theorem mtCpuLse_eq {Extra : Nat → Iris.GFunctor} :
    mtCpuLse (Extra := Extra) = iprop(∃ c : CpuProfile, ⌜c.lse = true⌝ ∗ mtCpuProfileOwn c) := by
  rfl

instance instTimelessMtCpuLse {Extra : Nat → Iris.GFunctor} :
    Timeless (mtCpuLse (Extra := Extra)) :=
  instTimelessMtCpuProp _

instance instPersistentMtCpuLse {Extra : Nat → Iris.GFunctor} :
    Persistent (mtCpuLse (Extra := Extra)) :=
  instPersistentMtCpuProp _

theorem mtCpuProp_of_profile {Extra : Nat → Iris.GFunctor} {P : CpuProfile → Prop}
    {c : CpuProfile} (hP : P c) :
    mtCpuProfileOwn (Extra := Extra) c ⊢ mtCpuProp P := by
  unfold mtCpuProp
  exact (emp_sep.mpr.trans (sep_mono (pure_intro hP) .rfl)).trans
    (exists_intro (Ψ := fun c => iprop(⌜P c⌝ ∗ mtCpuProfileOwn c)) c)

theorem mtCpuLse_of_profile {Extra : Nat → Iris.GFunctor} {c : CpuProfile} (hlse : c.lse = true) :
    mtCpuProfileOwn (Extra := Extra) c ⊢ mtCpuLse :=
  mtCpuProp_of_profile hlse

/-- Every non-`SVC #0` `execInstPure` step preserves the immutable `CpuProfile`. -/
theorem execInstPure_cpu (inst : Instr) (s : State) :
    (execInstPure inst s).cpu = s.cpu :=
  AtomSep.execInstPure_cpu inst s

/-- Persistent, thread-independent ownership of a single executable 32-bit instruction word `w`
    at address `pc`. -/
def codeWord {Extra : Nat → Iris.GFunctor} (pc : BitVec 64) (w : BitVec 32) : MtIPropFor Extra :=
  ownMtFrag (atTid mainTid (fragCodeAt pc (leBytes32 w)))

theorem codeWord_eq {Extra : Nat → Iris.GFunctor} (pc : BitVec 64) (w : BitVec 32) :
    codeWord (Extra := Extra) pc w = ownMtFrag (atTid mainTid (fragCodeAt pc (leBytes32 w))) := by
  rfl

theorem codeWord_eq_atTid {Extra : Nat → Iris.GFunctor} (tid : Tid) (pc : BitVec 64)
    (w : BitVec 32) :
    codeWord (Extra := Extra) pc w = ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 w))) := by
  rw [codeWord_eq, atTid_fragCodeAt_eq mainTid tid]

instance instTimelessCodeWord {Extra : Nat → Iris.GFunctor} (pc : BitVec 64) (w : BitVec 32) :
    Timeless (codeWord (Extra := Extra) pc w) :=
  instTimelessOwnUCMRA 2 MachineGName (◯V (atTid mainTid (fragCodeAt pc (leBytes32 w))))

instance instPersistentCodeWord {Extra : Nat → Iris.GFunctor} (pc : BitVec 64) (w : BitVec 32) :
    Persistent (codeWord (Extra := Extra) pc w) where
  persistent := by
    haveI : ORA.CoreId (atTid mainTid (fragCodeAt pc (leBytes32 w))) := by
      refine ⟨congrArg some (MtMachineFrag.ext ?_ ?_)⟩
      · funext t
        change ORA.core (if t == mainTid then toThreadCpu (fragCodeAt pc (leBytes32 w)) else {}) =
          if t == mainTid then toThreadCpu (fragCodeAt pc (leBytes32 w)) else {}
        split <;> exact ThreadCpuFrag.ext rfl rfl rfl rfl rfl rfl rfl rfl
      · refine LinuxMemFrag.ext rfl (funext fun a => ?_) rfl
        change ORA.core ((fragCodeAtCore (Regs := MachineRegs) pc (leBytes32 w)).codeMem a) =
          (fragCodeAtCore (Regs := MachineRegs) pc (leBytes32 w)).codeMem a
        cases (fragCodeAtCore (Regs := MachineRegs) pc (leBytes32 w)).codeMem a <;> rfl
    haveI : ORA.CoreId (◯V (atTid mainTid (fragCodeAt pc (leBytes32 w))) : MtMachineUR) :=
      Iris.View.instCoreIdFrag
    exact (ownUCMRA_coreId_pers 2 MachineGName _).trans affinely_elim

/-- Persistent, thread-independent ownership of a contiguous sequence of 32-bit instruction words
    starting at `pc`. -/
def codeWords {Extra : Nat → Iris.GFunctor} (pc : BitVec 64) :
    List (BitVec 32) → MtIPropFor Extra
  | [] => iprop(emp)
  | w :: ws => iprop(codeWord pc w ∗ codeWords (pc + 4#64) ws)

@[simp] theorem codeWords_nil {Extra : Nat → Iris.GFunctor} (pc : BitVec 64) :
    codeWords (Extra := Extra) pc [] = iprop(emp) := by rfl

@[simp] theorem codeWords_cons {Extra : Nat → Iris.GFunctor} (pc : BitVec 64)
    (w : BitVec 32) (ws : List (BitVec 32)) :
    codeWords (Extra := Extra) pc (w :: ws) = iprop(codeWord pc w ∗ codeWords (pc + 4#64) ws) := by
  rfl

instance instTimelessCodeWords {Extra : Nat → Iris.GFunctor} (pc : BitVec 64)
    (ws : List (BitVec 32)) : Timeless (codeWords (Extra := Extra) pc ws) := by
  induction ws generalizing pc with
  | nil => rw [codeWords_nil]; infer_instance
  | cons w ws ih => rw [codeWords_cons]; haveI := ih (pc + 4#64); infer_instance

instance instPersistentCodeWords {Extra : Nat → Iris.GFunctor} (pc : BitVec 64)
    (ws : List (BitVec 32)) : Persistent (codeWords (Extra := Extra) pc ws) := by
  induction ws generalizing pc with
  | nil => rw [codeWords_nil]; infer_instance
  | cons w ws ih => rw [codeWords_cons]; haveI := ih (pc + 4#64); infer_instance

theorem codeWords_append {Extra : Nat → Iris.GFunctor} (pc : BitVec 64)
    (ws1 ws2 : List (BitVec 32)) :
    codeWords (Extra := Extra) pc (ws1 ++ ws2) =
      iprop(codeWords pc ws1 ∗ codeWords (pc + BitVec.ofNat 64 (4 * ws1.length)) ws2) := by
  induction ws1 generalizing pc with
  | nil =>
    have hz : pc + BitVec.ofNat 64 0 = pc := by bv_omega
    simp only [List.nil_append, codeWords_nil, List.length_nil, Nat.mul_zero, hz]
    exact (upred_eq_of_equiv emp_sep).symm
  | cons w ws ih =>
    simp only [List.cons_append, codeWords_cons, List.length_cons, ih (pc + 4#64)]
    have haddr : pc + 4#64 + BitVec.ofNat 64 (4 * ws.length) =
        pc + BitVec.ofNat 64 (4 * (ws.length + 1)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [haddr]
    exact (upred_eq_of_equiv sep_assoc).symm

theorem codeWords_get {Extra : Nat → Iris.GFunctor} (pc : BitVec 64) (ws : List (BitVec 32))
    (i : Nat) (hi : i < ws.length) :
    codeWords (Extra := Extra) pc ws ⊢ codeWord (pc + BitVec.ofNat 64 (4 * i)) (ws[i]'hi) := by
  induction ws generalizing pc i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons w ws ih =>
    rw [codeWords_cons]
    cases i with
    | zero =>
      have hz : pc + BitVec.ofNat 64 (4 * 0) = pc := by bv_omega
      simp only [List.getElem_cons_zero, hz]
      exact sep_elim_left
    | succ j =>
      have hj : j < ws.length := Nat.lt_of_succ_lt_succ hi
      have haddr : pc + 4#64 + BitVec.ofNat 64 (4 * j) =
          pc + BitVec.ofNat 64 (4 * (j + 1)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      simp only [List.getElem_cons_succ, ← haddr]
      exact sep_elim_right.trans (ih (pc + 4#64) j hj)

theorem codeWords_lookup {Extra : Nat → Iris.GFunctor} {pc addr : BitVec 64}
    {ws : List (BitVec 32)} {w : BitVec 32} (i : Nat)
    (hget : ws[i]? = some w)
    (haddr : addr = pc + BitVec.ofNat 64 (4 * i)) :
    codeWords (Extra := Extra) pc ws ⊢ codeWord addr w := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
  rw [haddr]
  exact codeWords_get pc ws i hi

/-- Flatten a list of 32-bit instruction words into little-endian bytes. -/
@[expose] def wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap leBytes32

@[simp] theorem wordsToBytes_length (ws : List (BitVec 32)) :
    (wordsToBytes ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [wordsToBytes, List.flatMap_cons, List.length_append, leBytes32_length,
      List.length_cons] at ih ⊢
    omega

theorem codeWords_of_frag {Extra : Nat → Iris.GFunctor} (pc : BitVec 64)
    (ws : List (BitVec 32)) (hlen : 4 * ws.length ≤ 2 ^ 64) :
    ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt pc (wordsToBytes ws))) ⊢
      codeWords pc ws := by
  induction ws generalizing pc with
  | nil => rw [codeWords_nil]; exact affine
  | cons w ws ih =>
    simp only [List.length_cons] at hlen
    have hcons : wordsToBytes (w :: ws) = leBytes32 w ++ wordsToBytes ws := rfl
    rw [hcons, AtomSep.fragCodeAt_append (by simp [wordsToBytes_length]; omega),
      atTid_op, ownMtFrag_op, codeWords_cons, codeWord_eq]
    have h4 : pc + BitVec.ofNat 64 (leBytes32 w).length = pc + 4#64 := rfl
    rw [h4]
    exact sep_mono .rfl (ih (pc + 4#64) (by omega))

/-- Thread-independent fractional ownership of a 32-bit little-endian data word `v` at `addr`. -/
def ptsTo32 {Extra : Nat → Iris.GFunctor} (addr : BitVec 64) (dq : DFrac) (v : BitVec 32) :
    MtIPropFor Extra :=
  ownMtFrag (atTid mainTid (fragPtsTo addr dq (leBytes32 v)))

theorem ptsTo32_eq {Extra : Nat → Iris.GFunctor} (addr : BitVec 64) (dq : DFrac) (v : BitVec 32) :
    ptsTo32 (Extra := Extra) addr dq v =
      ownMtFrag (atTid mainTid (fragPtsTo addr dq (leBytes32 v))) := by rfl

theorem ptsTo32_eq_atTid {Extra : Nat → Iris.GFunctor} (tid : Tid) (addr : BitVec 64)
    (dq : DFrac) (v : BitVec 32) :
    ptsTo32 (Extra := Extra) addr dq v =
      ownMtFrag (atTid tid (fragPtsTo addr dq (leBytes32 v))) := by
  rw [ptsTo32_eq, atTid_fragPtsTo_eq mainTid tid]

instance instTimelessPtsTo32 {Extra : Nat → Iris.GFunctor} (addr : BitVec 64) (dq : DFrac)
    (v : BitVec 32) : Timeless (ptsTo32 (Extra := Extra) addr dq v) :=
  instTimelessOwnUCMRA 2 MachineGName (◯V (atTid mainTid (fragPtsTo addr dq (leBytes32 v))))

instance instPersistentPtsTo32Discard {Extra : Nat → Iris.GFunctor} (addr : BitVec 64)
    (v : BitVec 32) : Persistent (ptsTo32 (Extra := Extra) addr .discard v) where
  persistent := by
    haveI : ORA.CoreId (atTid mainTid (fragPtsTo addr .discard (leBytes32 v))) := by
      refine ⟨congrArg some (MtMachineFrag.ext ?_ ?_)⟩
      · funext t
        change ORA.core (if t == mainTid then toThreadCpu (fragPtsTo addr .discard (leBytes32 v)) else {}) =
          if t == mainTid then toThreadCpu (fragPtsTo addr .discard (leBytes32 v)) else {}
        split <;> exact ThreadCpuFrag.ext rfl rfl rfl rfl rfl rfl rfl rfl
      · refine LinuxMemFrag.ext (funext fun a => ?_) rfl rfl
        change ORA.core ((fragPtsToCore (Regs := MachineRegs) addr .discard (leBytes32 v)).dataMem a) =
          (fragPtsToCore (Regs := MachineRegs) addr .discard (leBytes32 v)).dataMem a
        simp only [fragPtsToCore]
        split <;> (split <;> rfl)
    haveI : ORA.CoreId (◯V (atTid mainTid (fragPtsTo addr .discard (leBytes32 v))) : MtMachineUR) :=
      Iris.View.instCoreIdFrag
    exact (ownUCMRA_coreId_pers 2 MachineGName _).trans affinely_elim

theorem ptsTo32_op {Extra : Nat → Iris.GFunctor} (addr : BitVec 64) (dq1 dq2 : DFrac)
    (v : BitVec 32) :
    ptsTo32 (Extra := Extra) addr (dq1 • dq2) v =
      iprop(ptsTo32 addr dq1 v ∗ ptsTo32 addr dq2 v) := by
  simp only [ptsTo32_eq, AtomSep.fragPtsTo_op_dfrac, atTid_op, ownMtFrag_op]

theorem ptsTo32_split {Extra : Nat → Iris.GFunctor} (addr : BitVec 64) (dq1 dq2 : DFrac)
    (v : BitVec 32) :
    ptsTo32 (Extra := Extra) addr (dq1 • dq2) v ⊢
      iprop(ptsTo32 addr dq1 v ∗ ptsTo32 addr dq2 v) := by
  rw [ptsTo32_op]

theorem ptsTo32_combine {Extra : Nat → Iris.GFunctor} (addr : BitVec 64) (dq1 dq2 : DFrac)
    (v : BitVec 32) :
    iprop(ptsTo32 (Extra := Extra) addr dq1 v ∗ ptsTo32 addr dq2 v) ⊢
      ptsTo32 addr (dq1 • dq2) v := by
  rw [ptsTo32_op]

private theorem fragPtsTo32_dataMem_at (addr : BitVec 64) (dq : DFrac) (v : BitVec 32)
    (i : Nat) (hi : i < 4) :
    (fragPtsToCore (Regs := MachineRegs) addr dq (leBytes32 v)).dataMem
        (addr + BitVec.ofNat 64 i) =
      some (.inr (dq, Iris.toAgree (DiscreteVal.mk ((leBytes32 v)[i]'hi)))) := by
  have hlen : (4 : Nat) ≤ 2 ^ 64 := by decide
  have hsub : (addr + BitVec.ofNat 64 i - addr).toNat = i := by
    have : addr + BitVec.ofNat 64 i - addr = BitVec.ofNat 64 i := by bv_omega
    rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [fragPtsToCore, leBytes32_length, hlen, ↓reduceIte, hsub, hi, ↓reduceDIte]
  rfl

private theorem ptsTo32_pair_cell_valid {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq1 dq2 : DFrac) (v1 v2 : BitVec 32) :
    iprop(ptsTo32 (Extra := Extra) addr dq1 v1 ∗ ptsTo32 addr dq2 v2) ⊢
      ⌜∀ (i : Nat) (hi : i < 4),
        ✓ (dq1 • dq2) ∧ (leBytes32 v1)[i]'hi = (leBytes32 v2)[i]'hi⌝ := by
  simp only [ptsTo32_eq, ← ownMtFrag_op, ← atTid_op]
  unfold ownMtFrag ownMachineRaw
  refine (ownUCMRA_valid 2 MachineGName _).trans (pure_mono fun hv i hi => ?_)
  obtain ⟨_, hvr⟩ := (Iris.View.frag_validN_iff (R := MtMachineViewRel) (n := 0)).mp
    (hv.validN (n := 0))
  have hmf : ✓ (atTid mainTid (fragPtsTo addr dq1 (leBytes32 v1) •
      fragPtsTo addr dq2 (leBytes32 v2))) := mtMachineRelPropOom_valid hvr.2.2.1
  have hcell : ✓ ((fragPtsToCore (Regs := MachineRegs) addr dq1 (leBytes32 v1)).dataMem
        (addr + BitVec.ofNat 64 i) •
      (fragPtsToCore (Regs := MachineRegs) addr dq2 (leBytes32 v2)).dataMem
        (addr + BitVec.ofNat 64 i)) := hmf.2.1.1 (addr + BitVec.ofNat 64 i)
  rw [fragPtsTo32_dataMem_at addr dq1 v1 i hi, fragPtsTo32_dataMem_at addr dq2 v2 i hi] at hcell
  have hpair : ✓ (dq1 • dq2) ∧
      ✓ (Iris.toAgree (DiscreteVal.mk ((leBytes32 v1)[i]'hi)) •
         Iris.toAgree (DiscreteVal.mk ((leBytes32 v2)[i]'hi))) := hcell
  refine ⟨hpair.1, ?_⟩
  have heq := (Iris.toAgree_op_valid_iff_eq).mp hpair.2
  exact congrArg DiscreteVal.val heq

theorem ptsTo32_agree {Extra : Nat → Iris.GFunctor} (addr : BitVec 64) (dq1 dq2 : DFrac)
    (v1 v2 : BitVec 32) :
    iprop(ptsTo32 (Extra := Extra) addr dq1 v1 ∗ ptsTo32 addr dq2 v2) ⊢ ⌜v1 = v2⌝ :=
  (ptsTo32_pair_cell_valid addr dq1 dq2 v1 v2).trans (pure_mono fun h =>
    leBytes32_inj (List.ext_getElem rfl fun i hi _ => (h i hi).2))

theorem ptsTo32_exclusive {Extra : Nat → Iris.GFunctor} (addr : BitVec 64) (dq : DFrac)
    (v1 v2 : BitVec 32) :
    iprop(ptsTo32 (Extra := Extra) addr (.own 1) v1 ∗ ptsTo32 addr dq v2) ⊢ ⌜False⌝ :=
  (ptsTo32_pair_cell_valid addr (.own 1) dq v1 v2).trans (pure_mono fun h =>
    dfrac_own_one_op_invalid_aux dq (h 0 (by omega)).1)

/-! ## 3. Reusable `MtMachineRelProp` & `MtState` Helpers -/

theorem mtMachineRelProp_mono_right {ms : GhostMtState} {a b : MtMachineFrag}
    (h : MtMachineRelProp ms (a • b)) : MtMachineRelProp ms b :=
  mtMachineRelProp_mono_left (ORA.comm (x := b) (y := a) ▸ h)

theorem fetchMem_of_mtRel {prog : Arm64.Program} {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {pc : BitVec 64} {word : BitVec 32} {inst : Instr}
    (hts : ms.threads tid = some ts) (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hrel : MtMachineRelProp ms (atTid tid (fragCodeAt pc (leBytes32 word)))) :
    prog.fetchMem ms.shared.mem pc = some inst := by
  have hs := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1
  rw [projectTid_atTid] at hs
  have hs' : MachineRelProp (ms.toThreadSingle ts) (fragCodeAt pc (leBytes32 word) • {}) := by
    rwa [show fragCodeAt pc (leBytes32 word) • ({} : MachineFrag) =
      fragCodeAt pc (leBytes32 word) from ORA.unit_right_id]
  obtain ⟨hcan, hread⟩ := AtomSep.canExec_and_read32_of_fragCodeAt_word_core arm64LinuxCpuView hs'
  change ms.shared.mem.canExec pc 4 = true at hcan
  change ms.shared.mem.read32 pc = word at hread
  unfold CpuProgram.fetchMem
  simp [halign, hcan, hread, hdec]

theorem fetchState_of_mtRel {prog : Arm64.Program} {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {pc : BitVec 64} {word : BitVec 32} {inst : Instr}
    (hts : ms.threads tid = some ts) (hpc : ts.pc = pc) (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hrel : MtMachineRelProp ms (atTid tid (fragCodeAt pc (leBytes32 word)))) :
    prog.fetchState (ms.toThreadSingle ts) = some inst := by
  have hfm := fetchMem_of_mtRel (prog := prog) hts halign hdec hrel
  have hs := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1
  rw [projectTid_atTid] at hs
  have hs' : MachineRelProp (ms.toThreadSingle ts) (fragCodeAt pc (leBytes32 word) • {}) := by
    rwa [show fragCodeAt pc (leBytes32 word) • ({} : MachineFrag) =
      fragCodeAt pc (leBytes32 word) from ORA.unit_right_id]
  have hrank := AtomSep.icacheRank_of_fragCodeAt_word_oom_core arm64LinuxCpuView hs'
  have hsync : (ms.toThreadSingle ts).allIcacheSynced pc 4 = true :=
    AtomSep.allIcacheSynced_4_of_rank_ge_five hrank
  unfold CpuProgram.fetchState
  simp [show (ms.toThreadSingle ts).pc = pc from hpc, hsync,
    show (ms.toThreadSingle ts).mem = ms.shared.mem from rfl, hfm]

theorem regs_eq_of_mtRel {ms : GhostMtState} {tid : Tid} {ts : ThreadState} {rb : MachineRegs}
    (hts : ms.threads tid = some ts)
    (hrel : MtMachineRelProp ms (atTid tid (fragRegs rb))) :
    MachineRegs.ofState (ms.toThreadSingle ts) = rb := by
  have hs := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1
  rw [projectTid_atTid] at hs
  exact hs.1

theorem ptsTo32_read_of_mtRel {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {dq : DFrac} {v : BitVec 32}
    (hts : ms.threads tid = some ts)
    (hrel : MtMachineRelProp ms (atTid tid (fragPtsTo addr dq (leBytes32 v)))) :
    ms.shared.mem.canRead addr 4 = true ∧
    ms.shared.mem.read32 addr = v ∧
    ∀ (i : Nat) (hi : i < 4),
      ms.shared.mem.read8 (addr + BitVec.ofNat 64 i) = (leBytes32 v)[i]'hi := by
  have hs := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1
  rw [projectTid_atTid] at hs
  have hs' : MachineRelProp (ms.toThreadSingle ts)
      (fragPtsTo addr dq (leBytes32 v) • {}) := by
    rwa [show fragPtsTo addr dq (leBytes32 v) • ({} : MachineFrag) =
      fragPtsTo addr dq (leBytes32 v) from ORA.unit_right_id]
  obtain ⟨_, hcan, _, hr8⟩ :=
    AtomSep.canRead_and_readBytes_of_fragPtsToCore arm64LinuxCpuView hs'
  exact ⟨hcan, read32_of_read8_leBytes32 hr8, hr8⟩

theorem ptsTo_to_uninit_rel {s : Arm64.State} {addr : BitVec 64} {bs : List (BitVec 8)}
    {bf : MachineFrag} (hlen : bs.length ≤ 2 ^ 64)
    (hrel : MachineRelProp s (fragPtsTo addr (.own 1) bs • bf)) :
    MachineRelProp s (fragPtsToUninit addr bs.length • bf) := by
  rcases hrel with ⟨hregs, htpidr, hdata, hcode, hanon, hbrk, hphys, hfds, hfdc, hstdin,
    hstdout, hstderr, hfs, hva, hsa, hsas, hexcl, hsm, hsp, hoom⟩
  refine ⟨hregs, htpidr, ?_, hcode, hanon, hbrk, hphys, hfds, hfdc, hstdin,
    hstdout, hstderr, hfs, hva, hsa, hsas, hexcl, hsm, hsp, hoom⟩
  intro a c hc
  change (fragPtsToUninitCore (Regs := MachineRegs) addr bs.length).dataMem a • bf.dataMem a =
    some c at hc
  by_cases hidx : (a - addr).toNat < bs.length
  · let b := bs[(a - addr).toNat]'hidx
    have hfrag_q : (fragPtsToCore (Regs := MachineRegs) addr (.own 1) bs).dataMem a =
        some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk b))) := by
      simp only [fragPtsToCore, hlen, hidx, ↓reduceIte, ↓reduceDIte, b]
    have hcell : ∀ c0,
        ORA.op (some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk b)) : DataCellUR))
          (bf.dataMem a) = some c0 → DataCellRel s.mem a c0 := fun c0 hc0 =>
      hdata a c0 (by
        change (fragPtsToCore (Regs := MachineRegs) addr (.own 1) bs).dataMem a • bf.dataMem a = _
        rw [hfrag_q]; exact hc0)
    obtain ⟨hbfa, hperm, hnlf, _⟩ := AtomSep.dataCellRel_op_own_one_frame_none hcell
    have hfrag_u : (fragPtsToUninitCore (Regs := MachineRegs) addr bs.length).dataMem a =
        some (.inl (.excl (DiscreteVal.mk .uninit))) := by
      simp only [fragPtsToUninitCore, hlen, hidx, ↓reduceIte]
    rw [hfrag_u, hbfa] at hc
    injection hc with hc_eq; subst hc_eq
    exact ⟨hperm, hnlf⟩
  · have hfrag_u : (fragPtsToUninitCore (Regs := MachineRegs) addr bs.length).dataMem a = none := by
      simp only [fragPtsToUninitCore, hlen, hidx, ↓reduceIte]
    have hfrag_q : (fragPtsToCore (Regs := MachineRegs) addr (.own 1) bs).dataMem a = none := by
      simp only [fragPtsToCore, hlen, hidx, ↓reduceIte, ↓reduceDIte]
    apply hdata a c
    change (fragPtsToCore (Regs := MachineRegs) addr (.own 1) bs).dataMem a • bf.dataMem a = some c
    rw [hfrag_q]; rw [hfrag_u] at hc; exact hc

theorem ptsTo32_canWrite_of_mtRel {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {v : BitVec 32}
    (hts : ms.threads tid = some ts)
    (hrel : MtMachineRelProp ms (atTid tid (fragPtsTo addr (.own 1) (leBytes32 v)))) :
    ms.shared.mem.canWrite addr 4 = true := by
  have hs := ((mtMachineRelProp_threadSingle_iff hts _).mp hrel).2.1
  rw [projectTid_atTid] at hs
  have hs' : MachineRelProp (ms.toThreadSingle ts)
      (fragPtsTo addr (.own 1) (leBytes32 v) • {}) := by
    rwa [show fragPtsTo addr (.own 1) (leBytes32 v) • ({} : MachineFrag) =
      fragPtsTo addr (.own 1) (leBytes32 v) from ORA.unit_right_id]
  have hu := ptsTo_to_uninit_rel (by show 4 ≤ 2 ^ 64; decide) hs'
  exact (AtomSep.canWrite_of_fragPtsToUninitCore arm64LinuxCpuView hu).2

theorem userVaMapped_write32 {m : Memory} {addr : BitVec 64} {v : BitVec 32}
    (hva : UserVaMapped m) : UserVaMapped (m.write32 addr v) := by
  intro a hmp
  rw [AtomSep.write32_eq_writeBytes_core, AtomSep.perm_writeBytes_core] at hmp
  exact hva a hmp

theorem machineRelProp_exclFails_le {s : Arm64.State} {ef' : List Bool} {f : MachineFrag}
    (hle : ef'.length ≤ s.exclFails.length) (hrel : MachineRelProp s f) :
    MachineRelProp { s with exclFails := ef' } f := by
  rcases hrel with ⟨hregs, htpidr, hdata, hcode, hanon, hbrk, hphys, hfds, hfdc, hstdin,
    hstdout, hstderr, hfs, hva, hsa, hsas, hexcl, hsm, hsp, hoom⟩
  refine ⟨hregs, htpidr, hdata, hcode, hanon, hbrk, hphys, hfds, hfdc, hstdin,
    hstdout, hstderr, hfs, hva, hsa, hsas, ?_, hsm, hsp, hoom⟩
  intro k hk
  exact Nat.le_trans hle (hexcl k hk)

theorem mtSigStateInv_applyThreadSingle {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {s' : Arm64.State} {newMon : Option ExclMonitor} {invOthers : Bool}
    (hts : ms.threads tid = some ts) (hsig : MtSigStateInv ms)
    (hos : s'.os = (ms.toThreadSingle ts).os) :
    MtSigStateInv (ms.applyThreadSingle tid ts s' newMon invOthers) := by
  refine ⟨?_, fun t ts' hts' => ?_⟩
  · change s'.os.rlimits = {}; rw [hos]; exact hsig.1
  · by_cases ht : t = tid
    · subst ht
      rw [GhostMtState.threads_applyThreadSingle_self] at hts'
      cases hts'
      simp only [hos]; exact hsig.2 t ts hts
    · rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ ht] at hts'
      cases invOthers with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hts'
        exact hsig.2 t ts' hts'
      | true =>
        simp only [↓reduceIte, Option.map_eq_some_iff] at hts'
        obtain ⟨ts0, hts0, rfl⟩ := hts'
        exact hsig.2 t ts0 hts0

theorem exclMonPreserved_applyThreadSingle {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {s' : Arm64.State} {newMon : Option ExclMonitor}
    (hts : ms.threads tid = some ts) (hmon : newMon = none ∨ newMon = ts.exclMon) :
    ExclMonPreservedOrCleared ms (ms.applyThreadSingle tid ts s' newMon false) := by
  intro t ts' hts'
  by_cases ht : t = tid
  · subst ht
    rw [GhostMtState.threads_applyThreadSingle_self] at hts'
    cases hts'
    rcases hmon with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨ts, hts, rfl⟩
  · rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ ht] at hts'
    simp only [Bool.false_eq_true, ↓reduceIte] at hts'
    exact Or.inr ⟨ts', hts', rfl⟩

theorem exclMonPreserved_setThread {ms : GhostMtState} {tid : Tid} {ts ts' : ThreadState}
    (hts : ms.threads tid = some ts) (hmon : ts'.exclMon = none ∨ ts'.exclMon = ts.exclMon) :
    ExclMonPreservedOrCleared ms (ms.setThread tid ts') := by
  intro t ts0 hts0
  rw [GhostMtState.threads_setThread] at hts0
  by_cases ht : t = tid
  · subst ht
    simp only [BEq.rfl, ↓reduceIte, Option.some.injEq] at hts0
    subst hts0
    rcases hmon with h | h
    · exact Or.inl h
    · exact Or.inr ⟨ts, hts, h⟩
  · simp only [beq_eq_false_iff_ne.mpr ht, Bool.false_eq_true, ↓reduceIte] at hts0
    exact Or.inr ⟨ts0, hts0, rfl⟩

theorem mtStep_exec_inv {prog : Arm64.Program} {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    {inst : Instr}
    (hts : ms.threads tid = some ts) (haw : ts.futexWait = none)
    (hfetch : prog.fetchState (ms.toThreadSingle ts) = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hmt : MtStep prog ms tid ms')
    (hmov : ts.sve.pendingMovprfx = none)
    (hdet : execInstCore inst (ms.toThreadSingle ts) = .det (execInstPure inst (ms.toThreadSingle ts)) := by rfl)
    (hno_sig : ∀ sig, isDeliverableSig ms ts sig = false := by intro _; rfl)
    (hdep : ts.sigTrampolineDepth = 0 := by rfl) :
    ms' = execThreadPure ms tid ts inst := by
  cases hmt with
  | exec _ ht _ _ hf _ hex =>
    rw [hts] at ht; cases ht; rw [hfetch] at hf; cases hf
    unfold execInst at hex
    have hmov' : (ms.toThreadSingle ts).sve.pendingMovprfx = none := hmov
    rw [hmov', hdet] at hex
    subst hex; rfl
  | exec_svc _ ht _ _ hf _ _ =>
    rw [hts] at ht; cases ht; rw [hfetch] at hf; cases hf; exact absurd rfl hnot_svc
  | exec_svc_movprfx _ ht _ _ _ hmp =>
    rw [hts] at ht; cases ht; rw [hmov] at hmp; cases hmp
  | halt_unmapped _ ht _ _ _ hf =>
    rw [hts] at ht; cases ht; rw [hfetch] at hf; cases hf
  | deliver_sig _ _ ht _ _ _ hsig _ =>
    rw [hts] at ht; cases ht; rw [hno_sig _] at hsig; cases hsig
  | exec_rt_sigreturn_trampoline _ _ ht _ _ hd _ _ =>
    rw [hts] at ht; cases ht; omega
  | futex_signal_wake _ _ ht _ hw _ _ =>
    rw [hts] at ht; cases ht; rw [haw] at hw; cases hw
  | futex_spurious_wake _ ht _ hw _ =>
    rw [hts] at ht; cases ht; rw [haw] at hw; cases hw
  | futex_deadlock_stutter _ ht _ hw _ _ =>
    rw [hts] at ht; cases ht; rw [haw] at hw; cases hw

theorem ms_applyThreadSingle_of_lthreads {ms : GhostMtState} {tid os : Tid} {ts : ThreadState}
    {s' : Arm64.State} {newMon : Option ExclMonitor} {invOthers : Bool}
    (hl : ms.lthreads tid = some (os, ts)) :
    (ms.applyThreadSingle tid ts s' newMon invOthers).ms =
      ms.ms.applyThreadSingle os ts s' newMon invOthers := by
  simp [GhostMtState.applyThreadSingle, GhostMtState.osTid, hl]

@[simp] theorem mtIsMultiThreaded_applyThreadSingle (ms : GhostMtState) (tid : Tid) (ts : ThreadState)
    (s' : Arm64.State) (newMon : Option ExclMonitor) (invOthers : Bool) :
    mtIsMultiThreaded (ms.applyThreadSingle tid ts s' newMon invOthers) =
      mtIsMultiThreaded ms := rfl

private theorem ite_applyThreadSingle_nextTid {α : Sort _} (ms : GhostMtState) (tid : Tid)
    (ts : ThreadState) (s' : Arm64.State) (newMon : Option ExclMonitor) (invOthers : Bool)
    (a b : α) :
    (if (ms.applyThreadSingle tid ts s' newMon invOthers).nextTid > ms.nextTid then a else b) = b :=
  ite_eq_right (Nat.lt_irrefl ms.nextTid)

theorem threadNextU_applyThreadSingle_running {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {s' : Arm64.State} {newMon : Option ExclMonitor} {invOthers : Bool}
    (hge : ms.shared.groupExit = none) (hrun' : s'.status = .Running) :
    threadNextU (ms.applyThreadSingle tid ts s' newMon invOthers) tid = .runnable s'.pc := by
  rw [threadNextU_eq, GhostMtState.threads_applyThreadSingle_self]
  have hge' : (ms.applyThreadSingle tid ts s' newMon invOthers).shared.groupExit = none := by
    simp [GhostMtState.applyThreadSingle, GhostMtState.shared, MtState.applyThreadSingle, hrun', hge]
  simp [hge', hrun']; rfl

section AuthHelpers

variable {Extra : Nat → Iris.GFunctor}

private theorem pure_elim_keep {P Q : MtIPropFor Extra} {φ : Prop}
    (h : P ⊢ ⌜φ⌝) (hk : φ → P ⊢ Q) : P ⊢ Q :=
  (and_intro h .rfl).trans (pure_elim_left hk)

private theorem pure_sep_elim_l {P Q : MtIPropFor Extra} {φ : Prop}
    (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  sep_and.trans (pure_elim_left h)

private theorem bupd_sep_combine {P1 P2 Q1 Q2 : MtIPropFor Extra}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    iprop(P1 ∗ P2) ⊢ |==> iprop(Q1 ∗ Q2) :=
  (sep_mono h1 h2).trans (bupd_frame_right.trans ((bupd_mono bupd_frame_left).trans bupd_trans))

private theorem sep_pure_intro_l {P Q : MtIPropFor Extra} {φ : Prop}
    (hφ : φ) (hQ : P ⊢ Q) : P ⊢ iprop(⌜φ⌝ ∗ Q) :=
  emp_sep.mpr.trans (sep_mono (pure_intro hφ) hQ)

private theorem sep_emp_intro_r {P Q : MtIPropFor Extra} (hQ : P ⊢ Q) :
    P ⊢ iprop(Q ∗ emp) :=
  sep_emp.mpr.trans (sep_mono hQ .rfl)

private theorem sep_swap_23 {A B C : MtIPropFor Extra} :
    iprop(A ∗ B ∗ C) ⊢ iprop(B ∗ A ∗ C) :=
  sep_assoc.mpr.trans ((sep_mono sep_comm.mp .rfl).trans sep_assoc.mp)

private theorem sep_swap_pair {A B C D : MtIPropFor Extra} :
    iprop((A ∗ B) ∗ (C ∗ D)) ⊢ iprop((A ∗ C) ∗ (B ∗ D)) :=
  sep_assoc.mp.trans ((sep_mono .rfl sep_swap_23).trans sep_assoc.mpr)

theorem ownMtStateAuth_codeWord_fetch {prog : Arm64.Program} {ms : GhostMtState} {tid : Tid}
    {ts : ThreadState} {pc : BitVec 64} {word : BitVec 32} {inst : Instr}
    (hts : ms.threads tid = some ts) (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ codeWord pc word) ⊢
      ⌜prog.fetchMem ms.shared.mem pc = some inst⌝ := by
  rw [codeWord_eq_atTid tid]
  exact (ownMtStateAuth_frag_agree ms _).trans
    (pure_mono fun ⟨_, _, hr⟩ => fetchMem_of_mtRel hts halign hdec hr)

theorem ownMtStateAuth_codeWord_fetchState {prog : Arm64.Program} {ms : GhostMtState} {tid : Tid}
    {ts : ThreadState} {pc : BitVec 64} {word : BitVec 32} {inst : Instr}
    (hts : ms.threads tid = some ts) (hpc : ts.pc = pc) (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ codeWord pc word) ⊢
      ⌜prog.fetchState (ms.toThreadSingle ts) = some inst⌝ := by
  rw [codeWord_eq_atTid tid]
  exact (ownMtStateAuth_frag_agree ms _).trans
    (pure_mono fun ⟨_, _, hr⟩ => fetchState_of_mtRel hts hpc halign hdec hr)

theorem ownMtStateAuth_regs_eq {ms : GhostMtState} {tid : Tid} {ts : ThreadState} {rb : MachineRegs}
    (hts : ms.threads tid = some ts) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ⊢
      ⌜MachineRegs.ofState (ms.toThreadSingle ts) = rb⌝ := by
  rw [regsOwnAt_eq]
  exact (ownMtStateAuth_frag_agree ms _).trans
    (pure_mono fun ⟨_, _, hr⟩ => regs_eq_of_mtRel hts hr)

theorem ownMtStateAuth_ptsTo32_read {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {dq : DFrac} {v : BitVec 32}
    (hts : ms.threads tid = some ts) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo32 addr dq v) ⊢
      ⌜ms.shared.mem.canRead addr 4 = true ∧
       ms.shared.mem.read32 addr = v ∧
       ∀ (i : Nat) (hi : i < 4),
         ms.shared.mem.read8 (addr + BitVec.ofNat 64 i) = (leBytes32 v)[i]'hi⌝ := by
  rw [ptsTo32_eq_atTid tid]
  exact (ownMtStateAuth_frag_agree ms _).trans
    (pure_mono fun ⟨_, _, hr⟩ => ptsTo32_read_of_mtRel hts hr)

theorem ownMtStateAuth_ptsTo32_canWrite {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {addr : BitVec 64} {v : BitVec 32}
    (hts : ms.threads tid = some ts) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo32 addr (.own 1) v) ⊢
      ⌜ms.shared.mem.canWrite addr 4 = true⌝ := by
  rw [ptsTo32_eq_atTid tid]
  exact (ownMtStateAuth_frag_agree ms _).trans
    (pure_mono fun ⟨_, _, hr⟩ => ptsTo32_canWrite_of_mtRel hts hr)

theorem traceChan_erased_bupd (tr delta : List Arm64.Effect) (rem : Nat) :
    iprop(ownTraceChanAuth (Extra := Extra) tr rem ∗ erasedTrace) ⊢
      |==> iprop((∃ rem' : Nat, ownTraceChanAuth (tr ++ delta) rem') ∗ erasedTrace) := by
  have h := traceChanStep_erased (Extra := Extra) delta
  rw [traceChanStep_eq] at h
  exact h tr rem

theorem ownMtStateAuth_cpuProfile_eq {Extra : Nat → Iris.GFunctor}
    (ms : GhostMtState) (c : CpuProfile) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ mtCpuProfileOwn c) ⊢
      (⌜ms.shared.cpu = c⌝ : MtIPropFor Extra) := by
  unfold ownMtStateAuth mtCpuProfileOwn ownMtFrag ownMachineRaw
  rw [← ownUCMRA_op 2 MachineGName _ _]
  refine (ownUCMRA_valid 2 MachineGName _).trans (Iris.BI.pure_mono fun hv => ?_)
  have h := (Iris.View.auth_one_op_frag_validN_iff (n := 0)
    (a := DiscreteVal.mk (ExecMode.conc, false, ms))
    (b := atTid mainTid (AtomSep.fragCpuProfile c))).mp (hv.validN (n := 0))
  have hag := h.2.2.2.2.2.2.2.2.2.2 (Iris.toAgree ⟨AtomSep.cpuProfileToBits c⟩) rfl
  exact AtomSep.cpuProfileToBits_injective (congrArg DiscreteVal.val
    (Iris.OFE.Discrete.discrete_0 (Iris.Agree.toAgree_injN (n := 0) (Iris.OFE.Dist.of_eq hag.symm))))

theorem ownMtStateAuth_cpuProp {Extra : Nat → Iris.GFunctor}
    (ms : GhostMtState) (P : CpuProfile → Prop) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ mtCpuProp P) ⊢
      (⌜P ms.shared.cpu⌝ : MtIPropFor Extra) := by
  unfold mtCpuProp
  refine sep_exists_left.mp.trans (exists_elim fun c => ?_)
  refine sep_comm.mp.trans (sep_assoc.mp.trans (mtU_sep_pure_elim_l fun hP => ?_))
  exact (sep_comm.mp.trans (ownMtStateAuth_cpuProfile_eq ms c)).trans
    (pure_mono fun heq => heq ▸ hP)

theorem ownMtStateAuth_cpuLse {Extra : Nat → Iris.GFunctor} (ms : GhostMtState) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ mtCpuLse) ⊢
      (⌜ms.shared.cpu.lse = true⌝ : MtIPropFor Extra) :=
  ownMtStateAuth_cpuProp ms (fun c => c.lse = true)

private theorem mtHwMonRel_conc_regs_applyThreadSingle
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {s' : Arm64.State} {newMon : Option ExclMonitor} {invOthers : Bool}
    {f f' : MachineFrag} {ff : MtMachineFrag}
    (hf_hw : f.hwMon = { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none })
    (hf'_hw : f'.hwMon = { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none })
    (hzva : s'.zvaGranule = ms.shared.zvaGranule)
    (hcache : s'.cacheLine = ms.shared.cacheLine)
    (hcpu : s'.cpu = ms.shared.cpu)
    (hhw : MtHwMonRel .conc ms (atTid tid f • ff)) :
    MtHwMonRel .conc (ms.applyThreadSingle tid ts s' newMon invOthers) (atTid tid f' • ff) := by
  have heq_excl : ∀ t, ((atTid tid f' • ff).threads t).exclMonAddr =
      ((atTid tid f • ff).threads t).exclMonAddr := fun t => by
    simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_exclMonAddr]
    split <;> simp [hf_hw, hf'_hw]
  have heq_conc : ∀ t, ((atTid tid f' • ff).threads t).concExclMonAddr =
      ((atTid tid f • ff).threads t).concExclMonAddr := fun t => by
    simp only [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_concExclMonAddr]
    split <;> rfl
  have hzf : (atTid tid f').zvaGranule = (atTid tid f).zvaGranule := by
    simp [atTid, hf_hw, hf'_hw]
  have hcf : (atTid tid f').cacheLine = (atTid tid f).cacheLine := by
    simp [atTid, hf_hw, hf'_hw]
  have hcpuf : (atTid tid f').cpuBits = (atTid tid f).cpuBits := by
    simp [atTid, hf_hw, hf'_hw]
  refine ⟨⟨fun t => by rw [heq_excl t]; exact hhw.1.1 t, fun t ts' hts' => ?_,
    fun t => by rw [heq_conc t]; exact hhw.1.2.2.1 t,
    fun t => by rw [heq_excl t, heq_conc t]; exact hhw.1.2.2.2 t⟩,
    fun ag hag => ?_, fun ag hag => ?_, fun ag hag => ?_⟩
  · rw [heq_conc t]
    by_cases ht : t = tid
    · subst t
      have hnone : ((atTid tid f • ff).threads tid).concExclMonAddr = none :=
        mtExclMonAddrConcDisjoint_conc_none_of_excl_some hhw.1.2.2.2 (by
          simp only [MtMachineFrag.op_threads, atTid, beq_self_eq_true, ↓reduceIte, toThreadCpu,
            ThreadCpuFrag.op_exclMonAddr, hf_hw]
          cases (ff.threads tid).exclMonAddr <;> rfl)
      rw [hnone]; trivial
    · rw [GhostMtState.threads_applyThreadSingle_ne _ _ _ _ _ _ ht] at hts'
      cases invOthers with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hts'
        exact hhw.1.2.1 t ts' hts'
      | true =>
        simp only [↓reduceIte] at hts'
        cases hprev : ms.threads t with
        | none => rw [hprev] at hts'; cases hts'
        | some ts0 =>
          rw [hprev] at hts'; simp only [Option.map_some, Option.some.injEq] at hts'; subst hts'
          have hrel0 := hhw.1.2.1 t ts0 hprev
          unfold ThreadState.invalidateExclMonIfChanged
          cases hm0 : ts0.exclMon with
          | none => exact exclMonAddrRelConc_none_mon (hhw.1.2.2.1 t)
          | some mon0 =>
            dsimp only
            split
            · exact exclMonAddrRelConc_none_mon (hhw.1.2.2.1 t)
            · rw [← hm0]; exact hrel0
  · have hag' : (atTid tid f • ff).zvaGranule = some ag := by
      simpa only [MtMachineFrag.op_zvaGranule, hzf] using hag
    have hsz : (ms.applyThreadSingle tid ts s' newMon invOthers).shared.zvaGranule =
        ms.shared.zvaGranule := hzva
    rw [hsz]; exact hhw.2.1 ag hag'
  · have hag' : (atTid tid f • ff).cacheLine = some ag := by
      simpa only [MtMachineFrag.op_cacheLine, hcf] using hag
    have hsc : (ms.applyThreadSingle tid ts s' newMon invOthers).shared.cacheLine =
        ms.shared.cacheLine := hcache
    rw [hsc]; exact hhw.2.2.1 ag hag'
  · have hag' : (atTid tid f • ff).cpuBits = some ag := by
      simpa only [MtMachineFrag.op_cpuBits, hcpuf] using hag
    have hscpu : (ms.applyThreadSingle tid ts s' newMon invOthers).shared.cpu =
        ms.shared.cpu := hcpu
    rw [hscpu]; exact hhw.2.2.2 ag hag'

theorem mtStateAuth_update_regs_apply {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {s' : Arm64.State} {newMon : Option ExclMonitor} {invOthers : Bool}
    {rb rb' : MachineRegs}
    (hts : ms.threads tid = some ts)
    (hva : UserVaMapped ms.shared.mem)
    (hsig : MtSigStateInv ms)
    (hrb' : MachineRegs.ofState s' = rb')
    (hmem : s'.mem = ms.shared.mem)
    (htpidr : s'.tpidrEl0 = ts.tpidrEl0)
    (hdit : s'.dit = ts.dit)
    (hos : s'.os = (ms.toThreadSingle ts).os)
    (hexcl : s'.exclFails.length ≤ ts.exclFails.length)
    (hicache : ∀ a, (ms.shared.icache a).rank ≤ (s'.icache a).rank := by
      intro _; exact Nat.le_refl _)
    (hfpcr : s'.fpcr = ts.fpcr := by rfl)
    (hmov : ts.sve.pendingMovprfx = none → s'.sve.pendingMovprfx = none := by intro h; exact h)
    (hzva : s'.zvaGranule = ms.shared.zvaGranule := by rfl)
    (hcache : s'.cacheLine = ms.shared.cacheLine := by rfl)
    (hcpu : s'.cpu = ms.shared.cpu := by rfl) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ⊢
      |==> iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' newMon invOthers) ∗
                 regsOwnAt tid rb') := by
  simp only [regsOwnAt_eq]
  refine ownMtStateAuth_frag_update
    (hva' := by change UserVaMapped s'.mem; rw [hmem]; exact hva)
    (hsig' := mtSigStateInv_applyThreadSingle hts hsig hos)
    (hrel := fun ff _ _ hmr => ?_)
    (hnoOwn := fun _ => (mtTpidrDiscardOnly_atTid_iff tid _).mpr trivial)
    (hdit := fun ff hd => mtDitRel_applyThreadSingle hts hdit (mtDitRel_mono_right hd))
    (hmon := fun _ => (mtExclMonUnknownOnly_atTid_iff tid _).mpr trivial)
    (hfpcr' := fun h => mtFpcrInv_applyThreadSingle hts h hfpcr)
    (hmov' := fun h => mtMovprfxInv_applyThreadSingle hts h (hmov (mtMovprfxInv_toThreadSingle h hts)))
    (hhw' := fun ff _ hhw =>
      mtHwMonRel_conc_regs_applyThreadSingle rfl rfl hzva hcache hcpu hhw)
  have hts_mr := (mtMachineRelProp_threadSingle_iff hts _).mp hmr
  refine mtMachineRelProp_applyThreadSingle hts (mtMachineRelProp_mono_right hmr) ?_ ?_ ?_
  · have hs := hts_mr.2.1
    rw [projectTid_op, projectTid_atTid] at hs
    have hs_ef := machineRelProp_exclFails_le (ef' := s'.exclFails) hexcl hs
    exact AtomSep.machineRelPropCore_update_regs arm64LinuxCpuView
      (s := { ms.toThreadSingle ts with exclFails := s'.exclFails }) (s' := s')
      hrb' hmem htpidr
      ⟨congrArg (·.brkStart) hos, congrArg (·.brk) hos⟩
      (congrArg (·.physMemAvail) hos) (congrArg (·.fs) hos) (congrArg (·.trace) hos)
      (congrArg (·.sigActions) hos) (congrArg (·.sigAltStack) hos) rfl hs_ef
      (congrArg (·.sigMask) hos) (congrArg (·.sigPending) hos) hicache
      (congrArg (·.isStackByte) hos)
  · have hmon := hts_mr.2.2.2.2.1
    simpa [atTid, projectTid, toThreadCpu, fragRegs, AtomSep.fragRegsCore] using hmon
  · have hhw := hts_mr.2.2.2.2.2.1
    rw [projectTid_op, projectTid_atTid] at hhw
    exact hhw

theorem mtStateAuth_update_regs_write32_apply {ms : GhostMtState} {tid : Tid} {ts : ThreadState}
    {s' : Arm64.State} {newMon : Option ExclMonitor} {invOthers : Bool}
    {rb rb' : MachineRegs} {ea : BitVec 64} {old new : BitVec 32}
    (hts : ms.threads tid = some ts)
    (hva : UserVaMapped ms.shared.mem)
    (hsig : MtSigStateInv ms)
    (hrb' : MachineRegs.ofState s' = rb')
    (hmem : s'.mem = ms.shared.mem.write32 ea new)
    (htpidr : s'.tpidrEl0 = ts.tpidrEl0)
    (hdit : s'.dit = ts.dit)
    (hos : s'.os = (ms.toThreadSingle ts).os)
    (hexcl : s'.exclFails.length ≤ ts.exclFails.length)
    (hicache : ∀ a, (ms.shared.icache a).rank ≤ (s'.icache a).rank := by
      intro _; exact Nat.le_refl _)
    (hfpcr : s'.fpcr = ts.fpcr := by rfl)
    (hmov : ts.sve.pendingMovprfx = none → s'.sve.pendingMovprfx = none := by intro h; exact h)
    (hzva : s'.zvaGranule = ms.shared.zvaGranule := by rfl)
    (hcache : s'.cacheLine = ms.shared.cacheLine := by rfl)
    (hcpu : s'.cpu = ms.shared.cpu := by rfl) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) old) ⊢
      |==> iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' newMon invOthers) ∗
                 regsOwnAt tid rb' ∗ ptsTo32 ea (.own 1) new) := by
  simp only [regsOwnAt_eq, ptsTo32_eq_atTid tid]
  rw [← ownMtFrag_op (atTid tid (fragRegs rb)), ← ownMtFrag_op (atTid tid (fragRegs rb')),
      ← atTid_op, ← atTid_op]
  refine ownMtStateAuth_frag_update
    (hva' := by change UserVaMapped s'.mem; rw [hmem]; exact userVaMapped_write32 hva)
    (hsig' := mtSigStateInv_applyThreadSingle hts hsig hos)
    (hrel := fun ff _ _ hmr => ?_)
    (hnoOwn := fun _ => (mtTpidrDiscardOnly_atTid_iff tid _).mpr trivial)
    (hdit := fun ff hd => mtDitRel_applyThreadSingle hts hdit (mtDitRel_mono_right hd))
    (hmon := fun _ => (mtExclMonUnknownOnly_atTid_iff tid _).mpr trivial)
    (hfpcr' := fun h => mtFpcrInv_applyThreadSingle hts h hfpcr)
    (hmov' := fun h => mtMovprfxInv_applyThreadSingle hts h (hmov (mtMovprfxInv_toThreadSingle h hts)))
    (hhw' := fun ff _ hhw =>
      mtHwMonRel_conc_regs_applyThreadSingle rfl rfl hzva hcache hcpu hhw)
  have hts_mr := (mtMachineRelProp_threadSingle_iff hts _).mp hmr
  refine mtMachineRelProp_applyThreadSingle hts (mtMachineRelProp_mono_right hmr) ?_ ?_ ?_
  · have hs := hts_mr.2.1
    rw [projectTid_op, projectTid_atTid] at hs
    have hswap1 : (fragRegs rb • fragPtsTo ea (.own 1) (leBytes32 old)) • projectTid tid ff =
        fragPtsTo ea (.own 1) (leBytes32 old) • (fragRegs rb • projectTid tid ff) := by
      rw [ORA.comm (x := fragRegs rb), ← ORA.assoc]
    have hswap2 : fragPtsToUninit ea (leBytes32 new).length • (fragRegs rb • projectTid tid ff) =
        (fragRegs rb • fragPtsToUninit ea (leBytes32 new).length) • projectTid tid ff := by
      rw [ORA.assoc, ORA.comm (x := fragPtsToUninit ea _)]
    rw [hswap1] at hs
    have hu := ptsTo_to_uninit_rel (by show 4 ≤ 2 ^ 64; decide) hs
    have hlen_eq : (leBytes32 old).length = (leBytes32 new).length := rfl
    rw [hlen_eq, hswap2] at hu
    have hu_ef := machineRelProp_exclFails_le (ef' := s'.exclFails) hexcl hu
    exact AtomSep.machineRelPropCore_update_regs_writeBytes_uninit arm64LinuxCpuView
      (s := { ms.toThreadSingle ts with exclFails := s'.exclFails }) (s' := s')
      hrb' (by change s'.mem = ms.shared.mem.writeBytes ea (leBytes32 new)
               rw [hmem, AtomSep.write32_eq_writeBytes_core])
      htpidr ⟨congrArg (·.brkStart) hos, congrArg (·.brk) hos⟩
      (congrArg (·.physMemAvail) hos) (congrArg (·.fs) hos) (congrArg (·.trace) hos)
      (congrArg (·.sigActions) hos) (congrArg (·.sigAltStack) hos) rfl hu_ef
      (congrArg (·.sigMask) hos) (congrArg (·.sigPending) hos) hicache
      (congrArg (·.isStackByte) hos)
  · have hmon := hts_mr.2.2.2.2.1
    simpa [atTid, projectTid, toThreadCpu, fragRegs, AtomSep.fragRegsCore, fragPtsTo,
      AtomSep.fragPtsToCore] using hmon
  · have hhw := hts_mr.2.2.2.2.2.1
    rw [projectTid_op, projectTid_atTid] at hhw
    exact hhw

theorem mtStateInterpStop_applyThreadSingle_running
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState} {s' : Arm64.State}
    {newMon : Option ExclMonitor} {invOthers : Bool} {tr' : List Arm64.Effect} {rem' : Nat}
    (hwf : MtStateWfU ms) (hge : ms.shared.groupExit = none)
    (hts : ms.threads tid = some ts) (hrun : ts.status = .Running) (haw : ts.futexWait = none)
    (hrun' : s'.status = .Running) :
    iprop(ownMtStateAuth (Extra := Extra) (ms.applyThreadSingle tid ts s' newMon invOthers) ∗
          ownSpawnAuth (mtIsMultiThreaded ms) ∗
          ownTraceChanAuth tr' rem' ∗
          blockedRegsPoolU ms (ms.nextTid - 1) ∗
          ownExclMonAuth (ms.applyThreadSingle tid ts s' newMon invOthers)) ⊢
      MtStateInterpStop prog stop (ms.applyThreadSingle tid ts s' newMon invOthers) tr' := by
  let ms' := ms.applyThreadSingle tid ts s' newMon invOthers
  have hwf' : MtStateWfU ms' :=
    mtStateWfU_applyThreadSingle hwf hts hrun (fun _ => Or.inl hrun') (fun _ _ _ => trivial)
      (fun _ _ => hrun')
  have hge' : ms'.shared.groupExit = none := by
    simp [ms', GhostMtState.applyThreadSingle, GhostMtState.shared, MtState.applyThreadSingle, hrun', hge]
  have hproc' : ms'.procStatus = .Running :=
    (mtStateWfU_procStatus_running_iff hwf').mpr hge'
  refine Entails.trans ?_ (mtStateInterpStop_intro hwf' (Or.inl hproc'))
  simp only [ms', mtIsMultiThreaded_applyThreadSingle, hge', Option.isNone_none, ↓reduceIte,
    blockedRegsPoolU_applyThreadSingle hts haw]
  refine sep_mono .rfl (sep_mono .rfl (sep_mono (exists_intro rem') (sep_mono .rfl .rfl)))

/-- Common state-interpretation + trace + woken-pool update for a running `applyThreadSingle`
    transition inside `wpOneStepModeStop_tot_intro_running`. -/
private theorem close_applyThreadSingle_si
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {ms : GhostMtState} {tid os : Tid} {ts : ThreadState} {s' : Arm64.State}
    (newMon : Option ExclMonitor) (invOthers : Bool) (tr : List Arm64.Effect)
    (hwf : MtStateWfU ms) (hge : ms.shared.groupExit = none)
    (hts : ms.threads tid = some ts) (hrun : ts.status = .Running) (haw : ts.futexWait = none)
    (hrun' : s'.status = .Running) :
    iprop(ownMtStateAuth (Extra := Extra) (ms.applyThreadSingle tid ts s' newMon invOthers) ∗
          ownSpawnAuth (mtIsMultiThreaded ms) ∗
          ((∃ rem : Nat, ownTraceChanAuth tr rem) ∗ erasedTrace) ∗
          blockedRegsPoolU ms (ms.nextTid - 1) ∗
          ownExclMonAuth (ms.applyThreadSingle tid ts s' newMon invOthers)) ⊢
      |==> iprop(MtStateInterpStop prog stop
                   (ms.applyThreadSingle tid ts s' newMon invOthers)
                   (tr ++ mtStepEffects prog ms.ms os
                     (ms.ms.applyThreadSingle os ts s' newMon invOthers)) ∗
                 wokenRegsPoolU ms (ms.applyThreadSingle tid ts s' newMon invOthers) tid
                   (ms.nextTid - 1)) := by
  let ms' := ms.applyThreadSingle tid ts s' newMon invOthers
  let delta := mtStepEffects prog ms.ms os (ms.ms.applyThreadSingle os ts s' newMon invOthers)
  have htr : iprop((∃ rem : Nat, ownTraceChanAuth (Extra := Extra) tr rem) ∗ erasedTrace) ⊢
      |==> iprop(∃ rem' : Nat, ownTraceChanAuth (tr ++ delta) rem') := by
    refine sep_exists_right.mp.trans (exists_elim fun rem => ?_)
    exact (traceChan_erased_bupd tr delta rem).trans
      (bupd_mono sep_elim_left)
  refine (sep_mono .rfl (sep_mono .rfl (sep_mono htr .rfl))).trans ?_
  refine (sep_mono .rfl (sep_mono .rfl bupd_frame_right)).trans ?_
  refine (sep_mono .rfl bupd_frame_left).trans ?_
  refine bupd_frame_left.trans (bupd_mono ?_)
  refine (sep_mono .rfl (sep_mono .rfl sep_exists_right.mp)).trans ?_
  refine (sep_mono .rfl sep_exists_left.mp).trans (sep_exists_left.mp.trans (exists_elim fun rem' => ?_))
  have hsi := mtStateInterpStop_applyThreadSingle_running (Extra := Extra) (prog := prog)
    (stop := stop) (newMon := newMon) (invOthers := invOthers)
    (tr' := tr ++ delta) (rem' := rem') hwf hge hts hrun haw hrun'
  have hwoken := wokenRegsPoolU_applyThreadSingle (Extra := Extra) (ms := ms) (tid := tid)
    (ts := ts) (s' := s') (newMon := newMon) (invOthers := invOthers)
  exact sep_emp.mpr.trans (sep_mono hsi hwoken)

/-- Assemble the standard `wpOneStepModeStop_tot_intro_running` postcondition from a single
    `applyThreadSingle` update producing `ownMtStateAuth ms' ∗ ownExclMonAuth ms' ∗ Res`. -/
private theorem finish_applyThreadSingle_step
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {ms : GhostMtState} {tid os : Tid} {ts : ThreadState} {s' : Arm64.State}
    {newMon : Option ExclMonitor} {invOthers : Bool} {tr : List Arm64.Effect} {pc' : BitVec 64}
    {P Res Q : MtIPropFor Extra}
    (hwf : MtStateWfU ms) (hge : ms.shared.groupExit = none)
    (hl : ms.lthreads tid = some (os, ts)) (hrun : ts.status = .Running) (haw : ts.futexWait = none)
    (hrun' : s'.status = .Running) (hpc' : s'.pc = pc')
    (hupd : P ⊢ |==> iprop(ownMtStateAuth (Extra := Extra) (ms.applyThreadSingle tid ts s' newMon invOthers) ∗
                           ownExclMonAuth (ms.applyThreadSingle tid ts s' newMon invOthers) ∗
                           Res))
    (hpost : Res ⊢ Q) :
    iprop(P ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
          ((∃ rem : Nat, ownTraceChanAuth tr rem) ∗ erasedTrace) ∗
          blockedRegsPoolU ms (ms.nextTid - 1)) ⊢
      |==> iprop(∃ ms' : GhostMtState,
                 ⌜ms'.ms = ms.ms.applyThreadSingle os ts s' newMon invOthers ∧
                  GhostMtStepRel ms ms' tid⌝ ∗
                 MtStateInterpStop prog stop ms'
                   (tr ++ mtStepEffects prog ms.ms os
                     (ms.ms.applyThreadSingle os ts s' newMon invOthers)) ∗
                 (⌜threadNextU ms' tid = .runnable pc'⌝ ∗ Q) ∗
                 wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
                 (if ms'.nextTid > ms.nextTid
                  then threadContU .tot W ms' ms.nextTid ⊤
                  else iprop(emp))) := by
  let ms' := ms.applyThreadSingle tid ts s' newMon invOthers
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hms_eq : ms'.ms = ms.ms.applyThreadSingle os ts s' newMon invOthers :=
    ms_applyThreadSingle_of_lthreads hl
  have hrel : GhostMtStepRel ms ms' tid :=
    ghostMtStepRel_applyThreadSingle ms tid ts s' newMon invOthers
  refine (sep_mono hupd .rfl).trans (bupd_frame_right.trans ((bupd_mono ?_).trans bupd_trans))
  have hrearr :
      iprop((ownMtStateAuth (Extra := Extra) ms' ∗ ownExclMonAuth ms' ∗ Res) ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗
            ((∃ rem : Nat, ownTraceChanAuth tr rem) ∗ erasedTrace) ∗
            blockedRegsPoolU ms (ms.nextTid - 1)) ⊢
      iprop((ownMtStateAuth ms' ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
             ((∃ rem : Nat, ownTraceChanAuth tr rem) ∗ erasedTrace) ∗
             blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms') ∗ Res) := by
    refine (sep_mono (sep_assoc.mpr.trans (sep_mono .rfl .rfl)) .rfl).trans ?_
    refine (sep_assoc.mp.trans ((sep_mono .rfl sep_comm.mp).trans sep_assoc.mpr)).trans ?_
    refine sep_mono ?_ .rfl
    refine sep_assoc.mp.trans (sep_mono .rfl ?_)
    refine sep_comm.mp.trans (sep_assoc.mp.trans (sep_mono .rfl ?_))
    exact sep_assoc.mp.trans (sep_mono .rfl .rfl)
  refine hrearr.trans ?_
  have hcl := close_applyThreadSingle_si (Extra := Extra) (prog := prog) (stop := stop)
    (os := os) newMon invOthers tr hwf hge hts hrun haw hrun'
  have htn : threadNextU ms' tid = .runnable pc' := by
    rw [threadNextU_applyThreadSingle_running hge hrun', hpc']
  refine (sep_mono hcl (sep_pure_intro_l htn hpost)).trans
    (bupd_frame_right.trans (bupd_mono ?_))
  refine Entails.trans ?_ (exists_intro ms')
  refine sep_pure_intro_l ⟨hms_eq, hrel⟩ ?_
  rw [ite_applyThreadSingle_nextTid]
  refine sep_assoc.mp.trans (sep_mono .rfl ?_)
  exact sep_comm.mp.trans (sep_mono .rfl (sep_emp_intro_r .rfl))

end AuthHelpers

/-! ## 4. Pure Register / Branch Instruction Classification & Step Rule -/

/-- Pure register/branch/barrier instructions that are not `SVC`, not exclusive load/store,
    do not write memory, and never modify `PSTATE.DIT`. -/
@[expose] def isPureRegInstr : Instr → Bool
  | .adr .. | .addSubImm .. | .logicalImm .. | .moveWide .. | .bitfield .. | .extr .. => true
  | .logicalShift .. | .addSubShift .. | .addSubExt .. | .addSubCarry .. => true
  | .condCompareReg .. | .condCompareImm .. | .condSelect .. => true
  | .dataProc1 .. | .dataProc2 .. | .dataProc3 .. => true
  | .b .. | .bl .. | .bCond .. | .cbz .. | .tbz .. | .br .. | .blr .. | .ret .. => true
  | .nop | .hint .. | .barrier .. => true
  | _ => false

theorem instrSupportedBy_of_isPureReg {inst : Instr} (h : isPureRegInstr inst = true) :
    AtomSep.instrSupportedBy .baseline inst = true := by
  cases inst <;> first | rfl | exact absurd h Bool.false_ne_true

private theorem writeReg_dit (s : Arm64.State) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).dit = s.dit := by
  cases w <;> cases r <;> rfl

private theorem writeReg64_dit (s : Arm64.State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).dit = s.dit := by
  cases r <;> rfl

theorem execInstPure_dit_of_isPureReg {inst : Instr} (h : isPureRegInstr inst = true)
    (s : Arm64.State) : (execInstPure inst s).dit = s.dit := by
  cases inst with
  | adr => dsimp only [execInstPure]; simp [CpuState.advancePC, writeReg64_dit]
  | addSubImm =>
    dsimp only [execInstPure, execAddSubImm]
    split <;> simp [CpuState.advancePC, CpuState.setPState, writeReg_dit]
  | logicalImm =>
    dsimp only [execInstPure, execLogicalImm]
    split <;> simp [CpuState.advancePC, CpuState.setPState, writeReg_dit]
  | moveWide =>
    dsimp only [execInstPure, execMoveWide]; simp [CpuState.advancePC, writeReg_dit]
  | bitfield =>
    dsimp only [execInstPure, execBitfield]; simp [CpuState.advancePC, writeReg_dit]
  | extr =>
    dsimp only [execInstPure]; simp [CpuState.advancePC, writeReg_dit]
  | logicalShift =>
    dsimp only [execInstPure, execLogicalShift]
    split <;> simp [CpuState.advancePC, CpuState.setPState, writeReg_dit]
  | addSubShift =>
    dsimp only [execInstPure, execAddSubShift]
    split <;> simp [CpuState.advancePC, CpuState.setPState, writeReg_dit]
  | addSubExt =>
    dsimp only [execInstPure, execAddSubExt]
    split <;> simp [CpuState.advancePC, CpuState.setPState, writeReg_dit]
  | addSubCarry =>
    dsimp only [execInstPure, execAddSubCarry]
    split <;> simp [CpuState.advancePC, CpuState.setPState, writeReg_dit]
  | condCompareReg =>
    dsimp only [execInstPure, execCondCompare]
    repeat' split
    all_goals simp [CpuState.advancePC, CpuState.setPState]
  | condCompareImm =>
    dsimp only [execInstPure, execCondCompare]
    repeat' split
    all_goals simp [CpuState.advancePC, CpuState.setPState]
  | condSelect =>
    dsimp only [execInstPure, execCondSelect]; simp [CpuState.advancePC, writeReg_dit]
  | dataProc1 =>
    dsimp only [execInstPure, execDataProc1]; simp [CpuState.advancePC, writeReg_dit]
  | dataProc2 =>
    dsimp only [execInstPure, execDataProc2]; simp [CpuState.advancePC, writeReg_dit]
  | dataProc3 =>
    dsimp only [execInstPure, execDataProc3]; simp [CpuState.advancePC, writeReg_dit]
  | b => rfl
  | bl => dsimp only [execInstPure]; simp [CpuState.setPC, writeReg64_dit]
  | bCond => dsimp only [execInstPure]; (repeat' split) <;> rfl
  | cbz => dsimp only [execInstPure]; (repeat' split) <;> rfl
  | tbz => dsimp only [execInstPure]; (repeat' split) <;> rfl
  | br => rfl
  | blr => dsimp only [execInstPure]; simp [CpuState.setPC, writeReg64_dit]
  | ret => rfl
  | nop => rfl
  | hint => dsimp only [execInstPure]; split <;> rfl
  | barrier => dsimp only [execInstPure]; (repeat' split) <;> rfl
  | _ => exact absurd h Bool.false_ne_true

private theorem execThreadPure_of_isPureReg {ms : MtState} {tid : Tid} {ts : ThreadState}
    {inst : Instr} (h : isPureRegInstr inst = true) :
    inst ≠ .system false 0#16 ∧
    inst.isDetPure = true ∧
    inst.isMovprfx = false ∧
    execThreadPure ms tid ts inst =
      ms.applyThreadSingle tid ts (execInstPure inst (ms.toThreadSingle ts))
        (execInstPure inst (ms.toThreadSingle ts)).exclMon false := by
  cases inst with
  | adr | addSubImm | logicalImm | moveWide | bitfield | extr
  | logicalShift | addSubShift | addSubExt | addSubCarry
  | condCompareReg | condCompareImm | condSelect
  | dataProc1 | dataProc2 | dataProc3
  | b | bl | bCond | cbz | tbz | br | blr | ret
  | nop | hint | barrier =>
    exact ⟨(fun he => by cases he), rfl, rfl, rfl⟩
  | _ => exact absurd h Bool.false_ne_true

private theorem ofState_setPC (s : Arm64.State) (p : BitVec 64) :
    MachineRegs.ofState (s.setPC p) = MachineRegs.ofState s := rfl

private theorem ofState_advancePC (s : Arm64.State) :
    MachineRegs.ofState s.advancePC = MachineRegs.ofState s := rfl

private theorem ofState_setMem (s : Arm64.State) (m : Memory) :
    MachineRegs.ofState (s.setMem m) = MachineRegs.ofState s := rfl

private theorem ofState_storeMem (s : Arm64.State) (m : Memory) :
    MachineRegs.ofState (s.storeMem m) = MachineRegs.ofState s := rfl

private theorem ofState_clearExclMon (s : Arm64.State) :
    MachineRegs.ofState s.clearExclMon = MachineRegs.ofState s := rfl

private theorem ofState_setExclMon (s : Arm64.State) (m : Option ExclMonitor) :
    MachineRegs.ofState (s.setExclMon m) = MachineRegs.ofState s := rfl

private theorem ofState_stepExclOracle (s : Arm64.State) :
    MachineRegs.ofState s.stepExclOracle = MachineRegs.ofState s := rfl

private theorem writeReg_fields (s : Arm64.State) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).status = s.status ∧
    (s.writeReg w r v).pc = s.pc ∧
    (s.writeReg w r v).mem = s.mem ∧
    (s.writeReg w r v).tpidrEl0 = s.tpidrEl0 ∧
    (s.writeReg w r v).dit = s.dit ∧
    (s.writeReg w r v).os = s.os ∧
    (s.writeReg w r v).exclFails = s.exclFails := by
  cases w <;> cases r <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem writeReg_extra (s : Arm64.State) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).fpcr = s.fpcr ∧
    (s.writeReg w r v).sve = s.sve ∧
    (s.writeReg w r v).zvaGranule = s.zvaGranule ∧
    (s.writeReg w r v).cacheLine = s.cacheLine ∧
    (s.writeReg w r v).exclMon = s.exclMon := by
  cases w <;> cases r <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem writeReg_fpcr (s : Arm64.State) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).fpcr = s.fpcr :=
  (writeReg_extra s w r v).1

private theorem writeReg_cpu (s : Arm64.State) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).cpu = s.cpu := by
  cases w <;> cases r <;> rfl

/-! ## 5. Single-Step `wpOneStepModeStop` Instruction Rules -/

section StepRules

variable {Extra : Nat → Iris.GFunctor}
variable {prog : Arm64.Program}
variable {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}

/-- Universal wrapper splitting `codeWord` + `erasedTrace` + state-interp conjuncts into a
    normalized working context `(PreCore ∗ ownMtStateAuth ms ∗ ownExclMonAuth ms) ∗ Rest`,
    extracting `UserVaMapped ∧ MtSigStateInv` and `prog.fetchMem = some inst`, and discharging
    `MtStep` existence + inversion. -/
private theorem wpOneStep_exec_setup {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {word : BitVec 32} {inst : Instr} {PreCore : MtIPropFor Extra}
    {Post : ThreadNextU → MtIPropFor Extra}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hbody : ∀ (ms : GhostMtState) (os : Tid) (ts : ThreadState) (tr : List Arm64.Effect),
      MtStateWfU ms → ms.shared.groupExit = none → ms.lthreads tid = some (os, ts) →
      ts.status = .Running → ts.pc = pc → ts.futexWait = none →
      UserVaMapped ms.shared.mem → MtSigStateInv ms →
      prog.fetchState (ms.toThreadSingle ts) = some inst →
      iprop((PreCore ∗ ownMtStateAuth (Extra := Extra) ms ∗ ownExclMonAuth ms) ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗
            ((∃ rem : Nat, ownTraceChanAuth tr rem) ∗ erasedTrace) ∗
            blockedRegsPoolU ms (ms.nextTid - 1)) ⊢
        |==> iprop(∃ ms' : GhostMtState,
                   ⌜ms'.ms = execThreadPure ms.ms os ts inst ∧ GhostMtStepRel ms ms' tid⌝ ∗
                   MtStateInterpStop prog stop ms'
                     (tr ++ mtStepEffects prog ms.ms os (execThreadPure ms.ms os ts inst)) ∗
                   Post (threadNextU ms' tid) ∗
                   wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
                   (if ms'.nextTid > ms.nextTid
                    then threadContU .tot W ms' ms.nextTid ⊤
                    else iprop(emp))))
    (hdet : inst.isDetPure = true := by rfl) :
    iprop(codeWord (Extra := Extra) pc word ∗ PreCore ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc Post := by
  refine wpOneStepModeStop_tot_intro_running fun ms os ts tr hwf hge hl hrun hpc haw => ?_
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl hrun).2.2
  -- Extract UserVaMapped ∧ MtSigStateInv from ownMtStateAuth ms
  refine pure_elim_keep (sep_elim_right.trans (sep_elim_left.trans (ownMtStateAuth_valid ms)))
    fun ⟨hva, hsig⟩ => ?_
  -- Extract MtMovprfxInv from ownMtStateAuth ms
  refine pure_elim_keep (sep_elim_right.trans (sep_elim_left.trans (ownMtStateAuth_movprfxInv ms)))
    fun hmov_ms => ?_
  have hmov : ts.sve.pendingMovprfx = none := mtMovprfxInv_toThreadSingle hmov_ms hts
  -- Extract prog.fetchState from ownMtStateAuth ms ∗ codeWord pc word
  have hfetch_ent :
      iprop((codeWord (Extra := Extra) pc word ∗ PreCore ∗ erasedTrace) ∗
            ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
            (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗
            ownExclMonAuth ms) ⊢
      ⌜prog.fetchState (ms.toThreadSingle ts) = some inst⌝ :=
    (sep_mono sep_elim_left sep_elim_left).trans
      (sep_comm.mp.trans (ownMtStateAuth_codeWord_fetchState (prog := prog) hts hpc halign hdec))
  refine pure_elim_keep hfetch_ent fun hfetch => ?_
  have hdet_core : execInstCore inst (ms.toThreadSingle ts) =
      .det (execInstPure inst (ms.toThreadSingle ts)) := AtomSep.execInstCore_eq_det hdet
  have hex_det : (execInst inst (ms.toThreadSingle ts)).Rel (execInstPure inst (ms.toThreadSingle ts)) := by
    rw [AtomSep.execInst_eq_det hmov hdet]; rfl
  refine sep_pure_intro_l ⟨_, MtStep.exec hge hos_ms hrun haw hfetch hnot_svc hex_det⟩ ?_
  refine forall_intro fun ms'_raw => wand_intro (sep_comm.mp.trans (pure_sep_elim_l fun hmt => ?_))
  rw [mtStep_exec_inv hos_ms haw hfetch hnot_svc hmt hmov hdet_core
    (fun _ => isDeliverableSig_eq_false_of_inv hsig hwf hts) (mtStateWfU_sigTrampolineDepth hwf hts)]
  have hrearr' :
      iprop((codeWord (Extra := Extra) pc word ∗ PreCore ∗ erasedTrace) ∗
            ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
            (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗
            ownExclMonAuth ms) ⊢
      iprop((PreCore ∗ ownMtStateAuth ms ∗ ownExclMonAuth ms) ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗
            ((∃ rem : Nat, ownTraceChanAuth tr rem) ∗ erasedTrace) ∗
            blockedRegsPoolU ms (ms.nextTid - 1)) := by
    have hstep1 :
        iprop((codeWord (Extra := Extra) pc word ∗ PreCore ∗ erasedTrace) ∗
              ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
              (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ blockedRegsPoolU ms (ms.nextTid - 1) ∗
              ownExclMonAuth ms) ⊢
        iprop(PreCore ∗ ownMtStateAuth ms ∗ ownExclMonAuth ms ∗
              ownSpawnAuth (mtIsMultiThreaded ms) ∗
              ((∃ rem : Nat, ownTraceChanAuth tr rem) ∗ erasedTrace) ∗
              blockedRegsPoolU ms (ms.nextTid - 1)) := by
      refine (sep_mono sep_elim_right .rfl).trans ?_
      refine sep_assoc.mp.trans (sep_mono .rfl ?_)
      refine sep_comm.mp.trans (sep_assoc.mp.trans (sep_mono .rfl ?_))
      refine sep_assoc.mp.trans ?_
      have hinner :
          iprop(((∃ rem : Nat, ownTraceChanAuth (Extra := Extra) tr rem) ∗
                 blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ∗ erasedTrace) ⊢
          iprop(ownExclMonAuth ms ∗
                ((∃ rem : Nat, ownTraceChanAuth tr rem) ∗ erasedTrace) ∗
                blockedRegsPoolU ms (ms.nextTid - 1)) := by
        refine (sep_mono ((sep_mono .rfl sep_comm.mp).trans sep_swap_23) .rfl).trans ?_
        refine sep_assoc.mp.trans (sep_mono .rfl ?_)
        exact sep_assoc.mp.trans ((sep_mono .rfl sep_comm.mp).trans sep_assoc.mpr)
      exact (sep_mono .rfl hinner).trans
        (sep_assoc.mpr.trans ((sep_mono sep_comm.mp .rfl).trans sep_assoc.mp))
    exact hstep1.trans ((sep_mono .rfl sep_assoc.mpr).trans sep_assoc.mpr)
  exact hrearr'.trans (hbody ms os ts tr hwf hge hl hrun hpc haw hva hsig hfetch)

/-- Universal single-step rule for any pure register, branch, hint, or barrier instruction
    evaluated by `AtomSep.evalPureInstr?`. Requires no `exclMonAt` token (preserves active LL/SC
    reservations, or clears on `CLREX`). -/
theorem wpOneStep_evalPure {tid : Tid} {E : CoPset} {pc pc' : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hpure : isPureRegInstr inst = true)
    (heval : evalPureInstr? pc inst rb = some (pc', rb')) :
    iprop(codeWord (Extra := Extra) pc word ∗ regsOwnAt tid rb ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable pc'⌝ ∗ regsOwnAt tid rb')) := by
  obtain ⟨hnot_svc, hdet, hnm, _⟩ := execThreadPure_of_isPureReg (ms := default) (tid := tid)
    (ts := default) hpure
  refine wpOneStep_exec_setup halign hdec hnot_svc
    (fun ms os ts tr hwf hge hl hrun hpc haw hva hsig _ => ?_) hdet
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  obtain ⟨_, _, _, hexec⟩ := execThreadPure_of_isPureReg (ms := ms.ms) (tid := os)
    (ts := ts) hpure
  rw [hexec]
  refine pure_elim_keep
    (sep_elim_left.trans ((sep_mono .rfl sep_elim_left).trans
      (sep_comm.mp.trans (ownMtStateAuth_regs_eq (rb := rb) hts)))) fun hrb => ?_
  refine pure_elim_keep
    (sep_elim_left.trans (sep_elim_right.trans (sep_elim_left.trans
      (ownMtStateAuth_fpcrInv ms)))) fun hfpcr_ms => ?_
  let s := ms.toThreadSingle ts
  have hs_fpcr : s.fpcr = 0#32 := mtFpcrInv_toThreadSingle hfpcr_ms hts
  have hsound := AtomSep.evalPureInstr?_sound (s := s) hpc hs_fpcr (by rw [hrb]; exact heval)
    (hcpu := AtomSep.instrSupportedBy_of_baseline (instrSupportedBy_of_isPureReg hpure) s.cpu)
  have hdit : (execInstPure inst s).dit = ts.dit := execInstPure_dit_of_isPureReg hpure s
  have hfpcr' : (execInstPure inst s).fpcr = ts.fpcr :=
    AtomSep.execInstPure_fpcr_eq inst (fun rt h => by subst h; cases hpure)
  have hrun' : (execInstPure inst s).status = .Running := by rw [hsound]; exact hrun
  have hpc' : (execInstPure inst s).pc = pc' := by rw [hsound]; rfl
  have hmem' : (execInstPure inst s).mem = ms.shared.mem := by rw [hsound]; rfl
  have htp' : (execInstPure inst s).tpidrEl0 = ts.tpidrEl0 := by rw [hsound]; rfl
  have hos' : (execInstPure inst s).os = s.os := by rw [hsound]; rfl
  have hmon : (execInstPure inst s).exclMon = none ∨ (execInstPure inst s).exclMon = ts.exclMon :=
    Or.inr (by rw [hsound]; rfl)
  have hef' : (execInstPure inst s).exclFails.length ≤ ts.exclFails.length := by
    rw [hsound]; exact Nat.le_refl _
  have hrb' : MachineRegs.ofState (execInstPure inst s) = rb' := by
    rw [hsound]; exact MachineRegs.ofState_applyToState rb' s
  have hupd_regs := mtStateAuth_update_regs_apply (Extra := Extra)
    (newMon := (execInstPure inst s).exclMon)
    (invOthers := false) (rb := rb) hts hva hsig hrb' hmem' htp' hdit hos' hef'
    (hicache := fun a => AtomSep.execInstPure_icache_rank_mono inst s a)
    (hfpcr := hfpcr')
    (hmov := fun h => AtomSep.execInstPure_pendingMovprfx_none inst h hnm)
    (hzva := AtomSep.execInstPure_zvaGranule inst s)
    (hcache := AtomSep.execInstPure_cacheLine inst s)
    (hcpu := AtomSep.execInstPure_cpu inst s)
  have hupd_mon := exclMon_step_ro (Extra := Extra) (ms := ms)
    (ms' := ms.applyThreadSingle tid ts (execInstPure inst s) (execInstPure inst s).exclMon false)
    hmem' (Nat.le_refl _) (exclMonPreserved_applyThreadSingle hts hmon)
  refine finish_applyThreadSingle_step hwf hge hl hrun haw hrun' hpc' ?_ .rfl
  refine sep_assoc.mpr.trans ((sep_mono (sep_comm.mp.trans hupd_regs) hupd_mon).trans ?_)
  refine (bupd_sep_combine .rfl .rfl).trans (bupd_mono ?_)
  exact sep_assoc.mp.trans (sep_mono .rfl sep_comm.mp)

/-- Decode and evaluate a pure register/branch instruction directly from its encoded 32-bit word. -/
@[expose] def evalPureWord? (pc : BitVec 64) (word : BitVec 32) (rb : MachineRegs) :
    Option (BitVec 64 × MachineRegs) :=
  match Arm64.decode word with
  | some inst => if isPureRegInstr inst then evalPureInstr? pc inst rb else none
  | none => none

/-- Single-step rule for any pure register, branch, hint, or barrier instruction given only its
    encoded 32-bit word (avoids writing literal `Instr` AST constructors in client proofs). -/
theorem wpOneStep_evalPureWord {tid : Tid} {E : CoPset} {pc pc' : BitVec 64}
    {word : BitVec 32} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc word rb = some (pc', rb')) :
    iprop(codeWord (Extra := Extra) pc word ∗ regsOwnAt tid rb ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable pc'⌝ ∗ regsOwnAt tid rb')) := by
  unfold evalPureWord? at heval
  cases hdec : Arm64.decode word with
  | none => simp [hdec] at heval
  | some inst =>
    simp only [hdec] at heval
    cases hpure : isPureRegInstr inst with
    | false => simp [hpure] at heval
    | true =>
      simp only [hpure, ↓reduceIte] at heval
      exact wpOneStep_evalPure halign hdec hpure heval

/-- Helper for 32-bit read-only load instructions (`LDR`, `LDAR`). -/
private theorem wpOneStep_load32_aux {tid : Tid} {E : CoPset} {pc ea : BitVec 64}
    {word v : BitVec 32} {inst : Instr} {rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hexec_eq : ∀ (ms : MtState) (os : Tid) (ts : ThreadState),
      execThreadPure ms os ts inst =
      ms.applyThreadSingle os ts (execInstPure inst (ms.toThreadSingle ts))
        (execInstPure inst (ms.toThreadSingle ts)).exclMon false)
    (heval : ∀ s : Arm64.State, MachineRegs.ofState s = rb →
      s.mem.canRead ea 4 = true → s.mem.read32 ea = v → s.untagDataAddr ea = ea →
      execInstPure inst s = (s.writeReg .W32 rt (v.zeroExtend 64)).advancePC)
    (hdet : inst.isDetPure = true := by rfl) :
    iprop(codeWord (Extra := Extra) pc word ∗ regsOwnAt tid rb ∗ ptsTo32 ea dq v ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) ∗ ptsTo32 ea dq v)) := by
  refine (sep_mono .rfl sep_assoc.mpr).trans ?_
  refine wpOneStep_exec_setup halign hdec hnot_svc
    (fun ms os ts tr hwf hge hl hrun hpc haw hva hsig _ => ?_) hdet
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  rw [hexec_eq]
  refine pure_elim_keep
    (sep_elim_left.trans ((sep_mono sep_elim_left sep_elim_left).trans
      (sep_comm.mp.trans (ownMtStateAuth_regs_eq (rb := rb) hts)))) fun hrb => ?_
  refine pure_elim_keep
    (sep_elim_left.trans ((sep_mono sep_elim_right sep_elim_left).trans
      (sep_comm.mp.trans (ownMtStateAuth_ptsTo32_read (addr := ea) (dq := dq) (v := v) hts))))
    fun hpt => ?_
  have huntag : (ms.toThreadSingle ts).untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead (ms.toThreadSingle ts) hva (by decide) (by decide) hpt.1
  have hs' := heval (ms.toThreadSingle ts) hrb hpt.1 hpt.2.1 huntag
  rw [hs']
  have hf := writeReg_fields (ms.toThreadSingle ts) .W32 rt (v.zeroExtend 64)
  have hfe := writeReg_extra (ms.toThreadSingle ts) .W32 rt (v.zeroExtend 64)
  have hrun' : ((ms.toThreadSingle ts).writeReg .W32 rt (v.zeroExtend 64)).advancePC.status =
      .Running := hf.1.trans hrun
  have hrb' : MachineRegs.ofState
      ((ms.toThreadSingle ts).writeReg .W32 rt (v.zeroExtend 64)).advancePC =
      rb.writeReg .W32 rt (v.zeroExtend 64) := by
    rw [ofState_advancePC, MachineRegs.ofState_writeReg, hrb]
  have hpc' : ((ms.toThreadSingle ts).writeReg .W32 rt (v.zeroExtend 64)).advancePC.pc =
      pc + 4#64 := congrArg (· + 4#64) (hf.2.1.trans hpc)
  have hmon_eq : ((ms.toThreadSingle ts).writeReg .W32 rt (v.zeroExtend 64)).advancePC.exclMon =
      ts.exclMon := hfe.2.2.2.2
  rw [hmon_eq]
  have hupd_regs := mtStateAuth_update_regs_apply (Extra := Extra) (newMon := ts.exclMon)
    (invOthers := false) (rb := rb) hts hva hsig hrb' hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2.1
    (Nat.le_of_eq (congrArg List.length hf.2.2.2.2.2.2))
    (hfpcr := hfe.1)
    (hmov := fun h => by
      change ((ms.toThreadSingle ts).writeReg .W32 rt (v.zeroExtend 64)).sve.pendingMovprfx = none
      rw [hfe.2.1]; exact h)
    (hzva := hfe.2.2.1) (hcache := hfe.2.2.2.1)
    (hcpu := writeReg_cpu (ms.toThreadSingle ts) .W32 rt (v.zeroExtend 64))
  have hupd_mon := exclMon_step_ro (Extra := Extra) (ms := ms)
    (ms' := ms.applyThreadSingle tid ts
      ((ms.toThreadSingle ts).writeReg .W32 rt (v.zeroExtend 64)).advancePC ts.exclMon false)
    hf.2.2.1 (Nat.le_refl _) (exclMonPreserved_applyThreadSingle hts (Or.inr rfl))
  refine finish_applyThreadSingle_step hwf hge hl hrun haw hrun' hpc' ?_ .rfl
  have hre : iprop((regsOwnAt (Extra := Extra) tid rb ∗ ptsTo32 ea dq v) ∗
      ownMtStateAuth ms ∗ ownExclMonAuth ms) ⊢
      iprop((ownMtStateAuth ms ∗ regsOwnAt tid rb) ∗ (ownExclMonAuth ms ∗ ptsTo32 ea dq v)) :=
    sep_swap_pair.trans (sep_mono sep_comm.mp sep_comm.mp)
  refine hre.trans (bupd_sep_combine hupd_regs (sep_mono hupd_mon .rfl |>.trans bupd_frame_right)
    |>.trans (bupd_mono ?_))
  refine sep_assoc.mp.trans (sep_mono .rfl ?_)
  exact sep_assoc.mpr.trans ((sep_mono sep_comm.mp .rfl).trans sep_assoc.mp)

/-- Helper for 32-bit memory-writing instructions (`STR`, `STLR`, `CAS`, `atomicRmw`),
    parameterized by a hardware `CpuProfile` predicate `Pcpu` witnessed by `mtCpuProp Pcpu`. -/
private theorem wpOneStep_write32_cpu_aux {tid : Tid} {E : CoPset} {pc ea : BitVec 64}
    {word old new : BitVec 32} {inst : Instr} {rb rb' : MachineRegs} {r : ExclRes}
    {Pcpu : CpuProfile → Prop}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hexec_eq : ∀ (ms : MtState) (os : Tid) (ts : ThreadState),
      execThreadPure ms os ts inst =
      ms.applyThreadSingle os ts (execInstPure inst (ms.toThreadSingle ts))
        (execInstPure inst (ms.toThreadSingle ts)).exclMon true)
    (heval : ∀ s : Arm64.State, Pcpu s.cpu → MachineRegs.ofState s = rb →
      s.mem.canRead ea 4 = true → s.mem.canWrite ea 4 = true → s.mem.read32 ea = old →
      s.untagDataAddr ea = ea →
      let s' := execInstPure inst s
      s'.status = s.status ∧ s'.pc = s.pc + 4#64 ∧
      (s'.mem = s.mem.write32 ea new ∨ (new = old ∧ s'.mem = s.mem)) ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧ s'.dit = s.dit ∧ s'.os = s.os ∧
      s'.exclFails = s.exclFails ∧ MachineRegs.ofState s' = rb')
    (hnot_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro _ h; cases h)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl) :
    iprop(mtCpuProp (Extra := Extra) Pcpu ∗ codeWord pc word ∗ regsOwnAt tid rb ∗
          ptsTo32 ea (.own 1) old ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid rb' ∗ ptsTo32 ea (.own 1) new ∗ exclMonAt tid none)) := by
  have hgroup :
      iprop(mtCpuProp (Extra := Extra) Pcpu ∗ codeWord pc word ∗ regsOwnAt tid rb ∗
            ptsTo32 ea (.own 1) old ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      iprop(codeWord pc word ∗
            (mtCpuProp Pcpu ∗ ((regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) old) ∗ exclMonAt tid r)) ∗
            erasedTrace) := by
    calc iprop(mtCpuProp Pcpu ∗ codeWord pc word ∗ regsOwnAt tid rb ∗
               ptsTo32 ea (.own 1) old ∗ exclMonAt tid r ∗ erasedTrace)
        ⊢ iprop(codeWord pc word ∗ mtCpuProp Pcpu ∗ regsOwnAt tid rb ∗
                ptsTo32 ea (.own 1) old ∗ exclMonAt tid r ∗ erasedTrace) :=
          sep_assoc.mpr.trans ((sep_mono sep_comm.mp .rfl).trans sep_assoc.mp)
      _ ⊢ iprop(codeWord pc word ∗
                (mtCpuProp Pcpu ∗ ((regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) old) ∗ exclMonAt tid r)) ∗
                erasedTrace) :=
          sep_mono .rfl (sep_mono .rfl (sep_assoc.mpr.trans sep_assoc.mpr) |>.trans sep_assoc.mpr)
  refine hgroup.trans (wpOneStep_exec_setup halign hdec hnot_svc
    (fun ms os ts tr hwf hge hl hrun hpc haw hva hsig _ => ?_) hdet)
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  rw [hexec_eq]
  refine pure_elim_keep
    (sep_elim_left.trans ((sep_mono sep_elim_left sep_elim_left).trans
      (sep_comm.mp.trans (ownMtStateAuth_cpuProp ms Pcpu)))) fun hcpu_p => ?_
  refine (sep_mono (sep_mono sep_elim_right .rfl) .rfl).trans ?_
  refine pure_elim_keep
    (sep_elim_left.trans ((sep_mono (sep_elim_left.trans sep_elim_left) sep_elim_left).trans
      (sep_comm.mp.trans (ownMtStateAuth_regs_eq (rb := rb) hts)))) fun hrb => ?_
  refine pure_elim_keep
    (sep_elim_left.trans ((sep_mono (sep_elim_left.trans sep_elim_right) sep_elim_left).trans
      (sep_comm.mp.trans (ownMtStateAuth_ptsTo32_read (addr := ea) (dq := .own 1) (v := old) hts))))
    fun hpt => ?_
  refine pure_elim_keep
    (sep_elim_left.trans ((sep_mono (sep_elim_left.trans sep_elim_right) sep_elim_left).trans
      (sep_comm.mp.trans (ownMtStateAuth_ptsTo32_canWrite (addr := ea) (v := old) hts))))
    fun hcw => ?_
  have huntag : (ms.toThreadSingle ts).untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead (ms.toThreadSingle ts) hva (by decide) (by decide) hpt.1
  obtain ⟨hst', hpc', hmem', htp', hdit', hos', hef', hrb'⟩ :=
    heval (ms.toThreadSingle ts) hcpu_p hrb hpt.1 hcw hpt.2.1 huntag
  have hrun' : (execInstPure inst (ms.toThreadSingle ts)).status = .Running := hst'.trans hrun
  have hef_le : (execInstPure inst (ms.toThreadSingle ts)).exclFails.length ≤ ts.exclFails.length := by
    rw [hef']; exact Nat.le_refl _
  have hpc_eq : (execInstPure inst (ms.toThreadSingle ts)).pc = pc + 4#64 :=
    hpc'.trans (congrArg (· + 4#64) hpc)
  have hupd_mon := exclMon_step_write (Extra := Extra) (ms := ms) (tid := tid) (ts := ts)
    (s' := execInstPure inst (ms.toThreadSingle ts))
    (newMon := (execInstPure inst (ms.toThreadSingle ts)).exclMon) (r := r)
  refine finish_applyThreadSingle_step hwf hge hl hrun haw hrun' hpc_eq ?_ .rfl
  have hsplit :
      iprop(((regsOwnAt (Extra := Extra) tid rb ∗ ptsTo32 ea (.own 1) old) ∗ exclMonAt tid r) ∗
            ownMtStateAuth ms ∗ ownExclMonAuth ms) ⊢
      iprop((ownMtStateAuth ms ∗ regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) old) ∗
            (ownExclMonAuth ms ∗ exclMonAt tid r)) :=
    sep_swap_pair.trans (sep_mono sep_comm.mp sep_comm.mp)
  refine hsplit.trans ?_
  have hupd_st :
      iprop(ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) old) ⊢
      |==> iprop(ownMtStateAuth (ms.applyThreadSingle tid ts (execInstPure inst (ms.toThreadSingle ts))
                   (execInstPure inst (ms.toThreadSingle ts)).exclMon true) ∗
                 regsOwnAt tid rb' ∗ ptsTo32 ea (.own 1) new) := by
    rcases hmem' with hw | ⟨rfl, hsame⟩
    · exact mtStateAuth_update_regs_write32_apply
        (newMon := (execInstPure inst (ms.toThreadSingle ts)).exclMon) (invOthers := true)
        hts hva hsig hrb' hw htp' hdit' hos' hef_le
        (hicache := fun a => AtomSep.execInstPure_icache_rank_mono inst (ms.toThreadSingle ts) a)
        (hfpcr := AtomSep.execInstPure_fpcr_eq inst hnot_fpcr)
        (hmov := fun h => AtomSep.execInstPure_pendingMovprfx_none inst h hnm)
        (hzva := AtomSep.execInstPure_zvaGranule inst (ms.toThreadSingle ts))
        (hcache := AtomSep.execInstPure_cacheLine inst (ms.toThreadSingle ts))
        (hcpu := AtomSep.execInstPure_cpu inst (ms.toThreadSingle ts))
    · refine sep_assoc.mpr.trans ((sep_mono (mtStateAuth_update_regs_apply
        (newMon := (execInstPure inst (ms.toThreadSingle ts)).exclMon)
        (invOthers := true) hts hva hsig hrb' hsame htp' hdit' hos' hef_le
        (hicache := fun a => AtomSep.execInstPure_icache_rank_mono inst (ms.toThreadSingle ts) a)
        (hfpcr := AtomSep.execInstPure_fpcr_eq inst hnot_fpcr)
        (hmov := fun h => AtomSep.execInstPure_pendingMovprfx_none inst h hnm)
        (hzva := AtomSep.execInstPure_zvaGranule inst (ms.toThreadSingle ts))
        (hcache := AtomSep.execInstPure_cacheLine inst (ms.toThreadSingle ts))
        (hcpu := AtomSep.execInstPure_cpu inst (ms.toThreadSingle ts))) .rfl).trans
        (bupd_frame_right.trans (bupd_mono sep_assoc.mp)))
  refine (bupd_sep_combine hupd_st hupd_mon).trans (bupd_mono ?_)
  refine sep_assoc.mp.trans (sep_mono .rfl ?_)
  refine sep_assoc.mp.trans ?_
  refine (sep_mono .rfl (sep_assoc.mpr.trans ((sep_mono sep_comm.mp .rfl).trans sep_assoc.mp))).trans ?_
  exact sep_assoc.mpr.trans ((sep_mono sep_comm.mp .rfl).trans sep_assoc.mp)

/-- Helper for 32-bit baseline memory-writing instructions (`STR`, `STLR`). -/
private theorem wpOneStep_write32_aux {tid : Tid} {E : CoPset} {pc ea : BitVec 64}
    {word old new : BitVec 32} {inst : Instr} {rb rb' : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hexec_eq : ∀ (ms : MtState) (os : Tid) (ts : ThreadState),
      execThreadPure ms os ts inst =
      ms.applyThreadSingle os ts (execInstPure inst (ms.toThreadSingle ts))
        (execInstPure inst (ms.toThreadSingle ts)).exclMon true)
    (heval : ∀ s : Arm64.State, MachineRegs.ofState s = rb →
      s.mem.canRead ea 4 = true → s.mem.canWrite ea 4 = true → s.mem.read32 ea = old →
      s.untagDataAddr ea = ea →
      let s' := execInstPure inst s
      s'.status = s.status ∧ s'.pc = s.pc + 4#64 ∧
      (s'.mem = s.mem.write32 ea new ∨ (new = old ∧ s'.mem = s.mem)) ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧ s'.dit = s.dit ∧ s'.os = s.os ∧
      s'.exclFails = s.exclFails ∧ MachineRegs.ofState s' = rb')
    (hnot_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro _ h; cases h)
    (hdet : inst.isDetPure = true := by rfl)
    (hnm : inst.isMovprfx = false := by rfl) :
    iprop(codeWord (Extra := Extra) pc word ∗ regsOwnAt tid rb ∗
          ptsTo32 ea (.own 1) old ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid rb' ∗ ptsTo32 ea (.own 1) new ∗ exclMonAt tid none)) := by
  have hgroup :
      iprop(codeWord (Extra := Extra) pc word ∗ regsOwnAt tid rb ∗
            ptsTo32 ea (.own 1) old ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      iprop(codeWord pc word ∗ ((regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) old) ∗ exclMonAt tid r) ∗
            erasedTrace) :=
    sep_mono .rfl (sep_assoc.mpr.trans sep_assoc.mpr)
  refine hgroup.trans (wpOneStep_exec_setup halign hdec hnot_svc
    (fun ms os ts tr hwf hge hl hrun hpc haw hva hsig _ => ?_) hdet)
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  rw [hexec_eq]
  refine pure_elim_keep
    (sep_elim_left.trans ((sep_mono (sep_elim_left.trans sep_elim_left) sep_elim_left).trans
      (sep_comm.mp.trans (ownMtStateAuth_regs_eq (rb := rb) hts)))) fun hrb => ?_
  refine pure_elim_keep
    (sep_elim_left.trans ((sep_mono (sep_elim_left.trans sep_elim_right) sep_elim_left).trans
      (sep_comm.mp.trans (ownMtStateAuth_ptsTo32_read (addr := ea) (dq := .own 1) (v := old) hts))))
    fun hpt => ?_
  refine pure_elim_keep
    (sep_elim_left.trans ((sep_mono (sep_elim_left.trans sep_elim_right) sep_elim_left).trans
      (sep_comm.mp.trans (ownMtStateAuth_ptsTo32_canWrite (addr := ea) (v := old) hts))))
    fun hcw => ?_
  have huntag : (ms.toThreadSingle ts).untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead (ms.toThreadSingle ts) hva (by decide) (by decide) hpt.1
  obtain ⟨hst', hpc', hmem', htp', hdit', hos', hef', hrb'⟩ :=
    heval (ms.toThreadSingle ts) hrb hpt.1 hcw hpt.2.1 huntag
  have hrun' : (execInstPure inst (ms.toThreadSingle ts)).status = .Running := hst'.trans hrun
  have hef_le : (execInstPure inst (ms.toThreadSingle ts)).exclFails.length ≤ ts.exclFails.length := by
    rw [hef']; exact Nat.le_refl _
  have hpc_eq : (execInstPure inst (ms.toThreadSingle ts)).pc = pc + 4#64 :=
    hpc'.trans (congrArg (· + 4#64) hpc)
  have hupd_mon := exclMon_step_write (Extra := Extra) (ms := ms) (tid := tid) (ts := ts)
    (s' := execInstPure inst (ms.toThreadSingle ts))
    (newMon := (execInstPure inst (ms.toThreadSingle ts)).exclMon) (r := r)
  refine finish_applyThreadSingle_step hwf hge hl hrun haw hrun' hpc_eq ?_ .rfl
  have hsplit :
      iprop(((regsOwnAt (Extra := Extra) tid rb ∗ ptsTo32 ea (.own 1) old) ∗ exclMonAt tid r) ∗
            ownMtStateAuth ms ∗ ownExclMonAuth ms) ⊢
      iprop((ownMtStateAuth ms ∗ regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) old) ∗
            (ownExclMonAuth ms ∗ exclMonAt tid r)) :=
    sep_swap_pair.trans (sep_mono sep_comm.mp sep_comm.mp)
  refine hsplit.trans ?_
  have hupd_st :
      iprop(ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) old) ⊢
      |==> iprop(ownMtStateAuth (ms.applyThreadSingle tid ts (execInstPure inst (ms.toThreadSingle ts))
                   (execInstPure inst (ms.toThreadSingle ts)).exclMon true) ∗
                 regsOwnAt tid rb' ∗ ptsTo32 ea (.own 1) new) := by
    rcases hmem' with hw | ⟨rfl, hsame⟩
    · exact mtStateAuth_update_regs_write32_apply
        (newMon := (execInstPure inst (ms.toThreadSingle ts)).exclMon) (invOthers := true)
        hts hva hsig hrb' hw htp' hdit' hos' hef_le
        (hicache := fun a => AtomSep.execInstPure_icache_rank_mono inst (ms.toThreadSingle ts) a)
        (hfpcr := AtomSep.execInstPure_fpcr_eq inst hnot_fpcr)
        (hmov := fun h => AtomSep.execInstPure_pendingMovprfx_none inst h hnm)
        (hzva := AtomSep.execInstPure_zvaGranule inst (ms.toThreadSingle ts))
        (hcache := AtomSep.execInstPure_cacheLine inst (ms.toThreadSingle ts))
        (hcpu := AtomSep.execInstPure_cpu inst (ms.toThreadSingle ts))
    · refine sep_assoc.mpr.trans ((sep_mono (mtStateAuth_update_regs_apply
        (newMon := (execInstPure inst (ms.toThreadSingle ts)).exclMon)
        (invOthers := true) hts hva hsig hrb' hsame htp' hdit' hos' hef_le
        (hicache := fun a => AtomSep.execInstPure_icache_rank_mono inst (ms.toThreadSingle ts) a)
        (hfpcr := AtomSep.execInstPure_fpcr_eq inst hnot_fpcr)
        (hmov := fun h => AtomSep.execInstPure_pendingMovprfx_none inst h hnm)
        (hzva := AtomSep.execInstPure_zvaGranule inst (ms.toThreadSingle ts))
        (hcache := AtomSep.execInstPure_cacheLine inst (ms.toThreadSingle ts))
        (hcpu := AtomSep.execInstPure_cpu inst (ms.toThreadSingle ts))) .rfl).trans ?_)
      exact bupd_frame_right.trans (bupd_mono sep_assoc.mp)
  refine (bupd_sep_combine hupd_st hupd_mon).trans (bupd_mono ?_)
  refine sep_assoc.mp.trans (sep_mono .rfl ?_)
  refine sep_assoc.mp.trans ?_
  refine (sep_mono .rfl (sep_assoc.mpr.trans ((sep_mono sep_comm.mp .rfl).trans sep_assoc.mp))).trans ?_
  exact sep_assoc.mpr.trans ((sep_mono sep_comm.mp .rfl).trans sep_assoc.mp)

/-- 32-bit unsigned-offset load (`LDR Wt, [Xn, #off]`). -/
theorem wpOneStep_ldr32 {tid : Tid} {E : CoPset} {pc ea off : BitVec 64}
    {word v : BitVec 32} {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W32 .W32 false rt (.Offset rn off)))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ regsOwnAt tid rb ∗ ptsTo32 ea dq v ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) ∗ ptsTo32 ea dq v)) := by
  refine wpOneStep_load32_aux halign hdec (by intro h; cases h) (fun _ _ _ => rfl) ?_
  intro s hrb hcr hr32 huntag
  have hsp : checkRegSPAligned s rn = true := checkRegSPAligned_of_ne_sp hrn
  have hbase : s.readReg64 rn + off = ea := by rw [← MachineRegs.readReg64_ofState, hrb, hea]
  simp [execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg, hsp, evalAddrMode,
    hbase, huntag, MemWidth.bytes, hcr, Mem.readSized, hr32]

/-- 32-bit unsigned-offset store (`STR Wt, [Xn, #off]`). -/
theorem wpOneStep_str32 {tid : Tid} {E : CoPset} {pc ea off : BitVec 64}
    {word old : BitVec 32} {rn rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.str .W32 rt (.Offset rn off)))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn + off = ea) :
    iprop(codeWord (Extra := Extra) pc word ∗ regsOwnAt tid rb ∗
          ptsTo32 ea (.own 1) old ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) ((rb.readReg64 rt).truncate 32) ∗
          exclMonAt tid none)) := by
  refine wpOneStep_write32_aux halign hdec (by intro h; cases h) (fun _ _ _ => rfl) ?_
  intro s hrb _ hcw _ huntag
  have hsp : checkRegSPAligned s rn = true := checkRegSPAligned_of_ne_sp hrn
  have hbase : s.readReg64 rn + off = ea := by rw [← MachineRegs.readReg64_ofState, hrb, hea]
  have hrt : s.readReg64 rt = rb.readReg64 rt := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hs' : execInstPure (.str .W32 rt (.Offset rn off)) s =
      (s.storeMem (s.mem.write32 ea ((rb.readReg64 rt).truncate 32))).advancePC := by
    simp [execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg, hsp, evalAddrMode,
      hbase, huntag, MemWidth.bytes, hcw, Mem.writeSized, hrt]
  simp only [hs']
  exact ⟨rfl, rfl, Or.inl rfl, rfl, rfl, rfl, rfl, hrb⟩

/-- 32-bit load-acquire (`LDAR Wt, [Xn]`). -/
theorem wpOneStep_ldar32 {tid : Tid} {E : CoPset} {pc ea : BitVec 64}
    {word v : BitVec 32} {rn rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldarStlr .W32 true rn rt))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn = ea)
    (hea_align : ea.toNat % 4 = 0) :
    iprop(codeWord (Extra := Extra) pc word ∗ regsOwnAt tid rb ∗ ptsTo32 ea dq v ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) ∗ ptsTo32 ea dq v)) := by
  refine wpOneStep_load32_aux halign hdec (by intro h; cases h) (fun _ _ _ => rfl) ?_
  intro s hrb hcr hr32 huntag
  have hsp : checkRegSPAligned s rn = true := checkRegSPAligned_of_ne_sp hrn
  have hbase : s.readReg64 rn = ea := by rw [← MachineRegs.readReg64_ofState, hrb, hea]
  have hal : MemWidth.isAligned .W32 ea = true := isAligned_w32_of_mod4 hea_align
  simp [execInstPure, hsp, hbase, huntag, hal, MemWidth.bytes, hcr, Mem.readSized, hr32]

/-- 32-bit store-release (`STLR Wt, [Xn]`). -/
theorem wpOneStep_stlr32 {tid : Tid} {E : CoPset} {pc ea : BitVec 64}
    {word old : BitVec 32} {rn rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldarStlr .W32 false rn rt))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn = ea)
    (hea_align : ea.toNat % 4 = 0) :
    iprop(codeWord (Extra := Extra) pc word ∗ regsOwnAt tid rb ∗
          ptsTo32 ea (.own 1) old ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) ((rb.readReg64 rt).truncate 32) ∗
          exclMonAt tid none)) := by
  refine wpOneStep_write32_aux halign hdec (by intro h; cases h) (fun _ _ _ => rfl) ?_
  intro s hrb _ hcw _ huntag
  have hsp : checkRegSPAligned s rn = true := checkRegSPAligned_of_ne_sp hrn
  have hbase : s.readReg64 rn = ea := by rw [← MachineRegs.readReg64_ofState, hrb, hea]
  have hrt : s.readReg64 rt = rb.readReg64 rt := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hal : MemWidth.isAligned .W32 ea = true := isAligned_w32_of_mod4 hea_align
  have hs' : execInstPure (.ldarStlr .W32 false rn rt) s =
      (s.storeMem (s.mem.write32 ea ((rb.readReg64 rt).truncate 32))).advancePC := by
    simp [execInstPure, hsp, hbase, huntag, hal, MemWidth.bytes, hcw, Mem.writeSized, hrt]
  simp only [hs']
  exact ⟨rfl, rfl, Or.inl rfl, rfl, rfl, rfl, rfl, hrb⟩

/-- 32-bit LSE compare-and-swap (`CAS`/`CASA`/`CASL`/`CASAL Ws, Wt, [Xn]`), requiring `mtCpuLse` (`FEAT_LSE`). -/
theorem wpOneStep_cas32 {tid : Tid} {E : CoPset} {pc ea : BitVec 64}
    {word old : BitVec 32} {acq rel : Bool} {rs rn rt : Reg} {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.cas .W32 acq rel rs rn rt))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn = ea)
    (hea_align : ea.toNat % 4 = 0) :
    iprop(mtCpuLse (Extra := Extra) ∗ codeWord pc word ∗ regsOwnAt tid rb ∗
          ptsTo32 ea (.own 1) old ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid (rb.writeReg .W32 rs (old.zeroExtend 64)) ∗
          ptsTo32 ea (.own 1)
            (if old == (rb.readReg64 rs).truncate 32
             then (rb.readReg64 rt).truncate 32 else old) ∗
          exclMonAt tid none)) := by
  refine wpOneStep_write32_cpu_aux (Pcpu := fun c => c.lse = true) halign hdec (by intro h; cases h) (fun _ _ _ => rfl) ?_
  intro s hlse hrb hcr hcw hr32 huntag
  have hsp : checkRegSPAligned s rn = true := checkRegSPAligned_of_ne_sp hrn
  have hbase : s.readReg64 rn = ea := by rw [← MachineRegs.readReg64_ofState, hrb, hea]
  have hrs : s.readReg64 rs = rb.readReg64 rs := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hrt : s.readReg64 rt = rb.readReg64 rt := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hal : MemWidth.isAligned .W32 ea = true := isAligned_w32_of_mod4 hea_align
  have hcmp : (old.zeroExtend 64 == ((rb.readReg64 rs).truncate 32).zeroExtend 64) =
      (old == (rb.readReg64 rs).truncate 32) := by
    cases h : old == (rb.readReg64 rs).truncate 32 with
    | true => simp [beq_iff_eq.mp h]
    | false =>
      simp only [beq_eq_false_iff_ne, ne_eq, zeroExtend_32_64_eq_iff]
      exact beq_eq_false_iff_ne.mp h
  by_cases heq : old = (rb.readReg64 rs).truncate 32
  · have hbe : (old == (rb.readReg64 rs).truncate 32) = true := beq_iff_eq.mpr heq
    have hs' : execInstPure (.cas .W32 acq rel rs rn rt) s =
        ((s.storeMem (s.mem.write32 ea ((rb.readReg64 rt).truncate 32))).writeReg
          .W32 rs (old.zeroExtend 64)).advancePC := by
      simp [execInstPure, hlse, hsp, hbase, huntag, hal, MemWidth.bytes, hcr, hcw, Mem.readSized, hr32,
        hrs, hrt, hcmp, hbe, Mem.writeSized]
    have hf := writeReg_fields (s.storeMem (s.mem.write32 ea ((rb.readReg64 rt).truncate 32)))
      .W32 rs (old.zeroExtend 64)
    simp only [hs', hbe, ↓reduceIte]
    exact ⟨hf.1, congrArg (· + 4#64) hf.2.1, Or.inl hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1,
      hf.2.2.2.2.2.1, hf.2.2.2.2.2.2,
      by rw [ofState_advancePC, MachineRegs.ofState_writeReg, ofState_storeMem, hrb]⟩
  · have hbe : (old == (rb.readReg64 rs).truncate 32) = false := beq_eq_false_iff_ne.mpr heq
    have hs' : execInstPure (.cas .W32 acq rel rs rn rt) s =
        ((s.clearExclMon).writeReg .W32 rs (old.zeroExtend 64)).advancePC := by
      simp [execInstPure, hlse, hsp, hbase, huntag, hal, MemWidth.bytes, hcr, hcw, Mem.readSized, hr32,
        hrs, hcmp, hbe]
    have hf := writeReg_fields s.clearExclMon .W32 rs (old.zeroExtend 64)
    simp only [hs', hbe, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hf.1, congrArg (· + 4#64) hf.2.1, Or.inr ⟨trivial, hf.2.2.1⟩, hf.2.2.2.1, hf.2.2.2.2.1,
      hf.2.2.2.2.2.1, hf.2.2.2.2.2.2,
      by rw [ofState_advancePC, MachineRegs.ofState_writeReg, ofState_clearExclMon, hrb]⟩

/-- 32-bit LSE atomic read-modify-write (`LDADD*`, `SWP*`, `LDCLR*`, ...), requiring `mtCpuLse` (`FEAT_LSE`). -/
theorem wpOneStep_atomicRmw32 {tid : Tid} {E : CoPset} {pc ea : BitVec 64}
    {word old : BitVec 32} {op : AtomicOp} {acq rel : Bool} {rs rn rt : Reg}
    {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.atomicRmw op .W32 acq rel rs rn rt))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn = ea)
    (hea_align : ea.toNat % 4 = 0) :
    iprop(mtCpuLse (Extra := Extra) ∗ codeWord pc word ∗ regsOwnAt tid rb ∗
          ptsTo32 ea (.own 1) old ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid (rb.writeReg .W32 rt (old.zeroExtend 64)) ∗
          ptsTo32 ea (.own 1)
            ((evalAtomicOp op .W32 (old.zeroExtend 64) (rb.readReg64 rs)).truncate 32) ∗
          exclMonAt tid none)) := by
  refine wpOneStep_write32_cpu_aux (Pcpu := fun c => c.lse = true) halign hdec (by intro h; cases h) (fun _ _ _ => rfl) ?_
  intro s hlse hrb hcr hcw hr32 huntag
  have hsp : checkRegSPAligned s rn = true := checkRegSPAligned_of_ne_sp hrn
  have hbase : s.readReg64 rn = ea := by rw [← MachineRegs.readReg64_ofState, hrb, hea]
  have hrs : s.readReg64 rs = rb.readReg64 rs := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hal : MemWidth.isAligned .W32 ea = true := isAligned_w32_of_mod4 hea_align
  let nv := (evalAtomicOp op .W32 (old.zeroExtend 64) (rb.readReg64 rs)).truncate 32
  have hs' : execInstPure (.atomicRmw op .W32 acq rel rs rn rt) s =
      ((s.storeMem (s.mem.write32 ea nv)).writeReg .W32 rt (old.zeroExtend 64)).advancePC := by
    simp [execInstPure, hlse, hsp, hbase, huntag, hal, MemWidth.bytes, hcr, hcw, Mem.readSized, hr32,
      hrs, Mem.writeSized, nv]
  have hf := writeReg_fields (s.storeMem (s.mem.write32 ea nv)) .W32 rt (old.zeroExtend 64)
  simp only [hs']
  exact ⟨hf.1, congrArg (· + 4#64) hf.2.1, Or.inl hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1,
    hf.2.2.2.2.2.1, hf.2.2.2.2.2.2,
    by rw [ofState_advancePC, MachineRegs.ofState_writeReg, ofState_storeMem, hrb]⟩

/-- 32-bit load-exclusive (`LDXR` / `LDAXR Wt, [Xn]`): records a native exclusive reservation
    token `exclMonAt tid (some (ea, leBytes32 v))` witnessing the observed 4-byte snapshot. -/
theorem wpOneStep_ldxr32
    {tid : Tid} {E : CoPset} {pc ea : BitVec 64}
    {word v : BitVec 32} {acq : Bool} {rn rt : Reg} {dq : DFrac}
    {rb : MachineRegs} {r : ExclRes}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldxr .W32 acq rn rt))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn = ea)
    (hea_align : ea.toNat % 4 = 0) :
    iprop(codeWord (Extra := Extra) pc word ∗ regsOwnAt tid rb ∗
          ptsTo32 ea dq v ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗
          regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) ∗
          ptsTo32 ea dq v ∗ exclMonAt tid (some (ea, leBytes32 v)))) := by
  have hgroup :
      iprop(codeWord (Extra := Extra) pc word ∗ regsOwnAt tid rb ∗
            ptsTo32 ea dq v ∗ exclMonAt tid r ∗ erasedTrace) ⊢
      iprop(codeWord pc word ∗ ((regsOwnAt tid rb ∗ ptsTo32 ea dq v) ∗ exclMonAt tid r) ∗
            erasedTrace) :=
    sep_mono .rfl (sep_assoc.mpr.trans sep_assoc.mpr)
  refine hgroup.trans (wpOneStep_exec_setup halign hdec (by intro h; cases h)
    fun ms os ts tr hwf hge hl hrun hpc haw hva hsig _ => ?_)
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  refine pure_elim_keep
    (sep_elim_left.trans ((sep_mono (sep_elim_left.trans sep_elim_left) sep_elim_left).trans
      (sep_comm.mp.trans (ownMtStateAuth_regs_eq (rb := rb) hts)))) fun hrb => ?_
  refine pure_elim_keep
    (sep_elim_left.trans ((sep_mono (sep_elim_left.trans sep_elim_right) sep_elim_left).trans
      (sep_comm.mp.trans (ownMtStateAuth_ptsTo32_read (addr := ea) (dq := dq) (v := v) hts))))
    fun hpt => ?_
  let s := ms.toThreadSingle ts
  have hsp : checkRegSPAligned s rn = true := checkRegSPAligned_of_ne_sp hrn
  have hbase : s.readReg64 rn = ea := by rw [← MachineRegs.readReg64_ofState, hrb, hea]
  have hal : MemWidth.isAligned .W32 ea = true := isAligned_w32_of_mod4 hea_align
  have hsmem : s.mem = ms.shared.mem := rfl
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canRead s hva (by decide) (by decide) hpt.1
  let s' := ((s.writeReg .W32 rt (v.zeroExtend 64)).setExclMon (some ⟨ea, 4⟩)).advancePC
  have hs' : execInstPure (.ldxr .W32 acq rn rt) s = s' := by
    simp [execInstPure, hsp, hbase, huntag, hal, MemWidth.bytes, hsmem, hpt.1, Mem.readSized,
      hpt.2.1, s']
  have hf := writeReg_fields s .W32 rt (v.zeroExtend 64)
  have hfe := writeReg_extra s .W32 rt (v.zeroExtend 64)
  have hrun' : s'.status = .Running := hf.1.trans hrun
  have hexec : execThreadPure ms.ms os ts (.ldxr .W32 acq rn rt) =
      ms.ms.applyThreadSingle os ts s' (some ⟨ea, (leBytes32 v).length⟩) false := by
    change applyThreadExec ms.ms os ts (.ldxr .W32 acq rn rt) (execInstPure (.ldxr .W32 acq rn rt) s) = _
    rw [hs']
    rfl
  rw [hexec]
  have hrb' : MachineRegs.ofState s' = rb.writeReg .W32 rt (v.zeroExtend 64) := by
    rw [ofState_advancePC, ofState_setExclMon, MachineRegs.ofState_writeReg, hrb]
  have hpc' : s'.pc = pc + 4#64 :=
    congrArg (· + 4#64) (hf.2.1.trans hpc)
  have hupd_regs := mtStateAuth_update_regs_apply (Extra := Extra)
    (newMon := some ⟨ea, (leBytes32 v).length⟩) (invOthers := false) (rb := rb)
    hts hva hsig hrb' hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2.1
    (Nat.le_of_eq (congrArg List.length hf.2.2.2.2.2.2))
    (hfpcr := hfe.1)
    (hmov := fun h => by
      change (s.writeReg .W32 rt (v.zeroExtend 64)).sve.pendingMovprfx = none
      rw [hfe.2.1]; exact h)
    (hzva := hfe.2.2.1) (hcache := hfe.2.2.2.1)
    (hcpu := writeReg_cpu s .W32 rt (v.zeroExtend 64))
  have hupd_mon := exclMon_step_ldxr (Extra := Extra) (tid := tid) (ts := ts)
    (s' := s') (addr := ea) (bs := leBytes32 v) (r := r) hf.2.2.1 hpt.2.2
  refine finish_applyThreadSingle_step hwf hge hl hrun haw hrun' hpc' ?_ .rfl
  have hsplit :
      iprop(((regsOwnAt (Extra := Extra) tid rb ∗ ptsTo32 ea dq v) ∗ exclMonAt tid r) ∗
            ownMtStateAuth ms ∗ ownExclMonAuth ms) ⊢
      iprop(((ownMtStateAuth ms ∗ regsOwnAt tid rb) ∗ ptsTo32 ea dq v) ∗
            (ownExclMonAuth ms ∗ exclMonAt tid r)) :=
    sep_swap_pair.trans (sep_mono (sep_comm.mp.trans sep_assoc.mpr) sep_comm.mp)
  refine hsplit.trans ?_
  have hupd_left :
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗ ptsTo32 ea dq v) ⊢
      |==> iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s'
                   (some ⟨ea, (leBytes32 v).length⟩) false) ∗
                 regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) ∗ ptsTo32 ea dq v) :=
    (sep_mono hupd_regs .rfl).trans (bupd_frame_right.trans (bupd_mono sep_assoc.mp))
  refine (bupd_sep_combine hupd_left hupd_mon).trans (bupd_mono ?_)
  refine sep_assoc.mp.trans (sep_mono .rfl ?_)
  refine sep_assoc.mp.trans ?_
  refine (sep_mono .rfl (sep_assoc.mpr.trans ((sep_mono sep_comm.mp .rfl).trans sep_assoc.mp))).trans ?_
  exact sep_assoc.mpr.trans ((sep_mono sep_comm.mp .rfl).trans sep_assoc.mp)

/-- 32-bit store-exclusive (`STXR` / `STLXR Ws, Wt, [Xn]`): on commit (`Ws := 0`), proves
    `cur = expected` from the tracked native `ExclMonUR` reservation and updates `ea` to `Wt`;
    on failure (`Ws := 1`, whether due to cross-thread invalidation or a spurious hardware
    failure), leaves `ea` at `cur`. Always clears the reservation token. -/
theorem wpOneStep_stxr32
    {tid : Tid} {E : CoPset} {pc ea : BitVec 64}
    {word expected cur : BitVec 32} {rel : Bool} {rs rn rt : Reg} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stxr .W32 rel rs rn rt))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn = ea)
    (hea_align : ea.toNat % 4 = 0) :
    iprop(codeWord (Extra := Extra) pc word ∗ regsOwnAt tid rb ∗
          ptsTo32 ea (.own 1) cur ∗ exclMonAt tid (some (ea, leBytes32 expected)) ∗
          erasedTrace) ⊢
      wpOneStepModeStop .tot prog stop W tid E pc
        (fun tn => iprop(⌜tn = .runnable (pc + 4#64)⌝ ∗ exclMonAt tid none ∗
          ((⌜cur = expected⌝ ∗ regsOwnAt tid (rb.writeReg .W32 rs 0#64) ∗
            ptsTo32 ea (.own 1) ((rb.readReg64 rt).truncate 32)) ∨
           (regsOwnAt tid (rb.writeReg .W32 rs 1#64) ∗ ptsTo32 ea (.own 1) cur)))) := by
  have hgroup :
      iprop(codeWord (Extra := Extra) pc word ∗ regsOwnAt tid rb ∗
            ptsTo32 ea (.own 1) cur ∗ exclMonAt tid (some (ea, leBytes32 expected)) ∗
            erasedTrace) ⊢
      iprop(codeWord pc word ∗
            ((regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) cur) ∗
              exclMonAt tid (some (ea, leBytes32 expected))) ∗
            erasedTrace) :=
    sep_mono .rfl (sep_assoc.mpr.trans sep_assoc.mpr)
  refine hgroup.trans (wpOneStep_exec_setup halign hdec (by intro h; cases h)
    fun ms os ts tr hwf hge hl hrun hpc haw hva hsig _ => ?_)
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  refine pure_elim_keep
    (sep_elim_left.trans ((sep_mono (sep_elim_left.trans sep_elim_left) sep_elim_left).trans
      (sep_comm.mp.trans (ownMtStateAuth_regs_eq (rb := rb) hts)))) fun hrb => ?_
  refine pure_elim_keep
    (sep_elim_left.trans ((sep_mono (sep_elim_left.trans sep_elim_right) sep_elim_left).trans
      (sep_comm.mp.trans (ownMtStateAuth_ptsTo32_read (addr := ea) (dq := .own 1) (v := cur) hts))))
    fun hpt => ?_
  refine pure_elim_keep
    (sep_elim_left.trans ((sep_mono (sep_elim_left.trans sep_elim_right) sep_elim_left).trans
      (sep_comm.mp.trans (ownMtStateAuth_ptsTo32_canWrite (addr := ea) (v := cur) hts))))
    fun hcw => ?_
  refine pure_elim_keep
    (sep_elim_left.trans ((sep_mono sep_elim_right sep_elim_right).trans
      (sep_comm.mp.trans (exclMon_agree (addr := ea) (bs := leBytes32 expected) hts))))
    fun hmatch => ?_
  let s := ms.toThreadSingle ts
  have hsp : checkRegSPAligned s rn = true := checkRegSPAligned_of_ne_sp hrn
  have hbase : s.readReg64 rn = ea := by rw [← MachineRegs.readReg64_ofState, hrb, hea]
  have hrt : s.readReg64 rt = rb.readReg64 rt := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hal : MemWidth.isAligned .W32 ea = true := isAligned_w32_of_mod4 hea_align
  have huntag : s.untagDataAddr ea = ea :=
    AtomSep.untagDataAddr_eq_of_canWrite s hva (by decide) (by decide) hcw
  -- Reusable rearrangement for the two failure branches (regs update + ro exclMon + drop tok)
  have hfail_branch : ∀ (s' : Arm64.State),
      execThreadPure ms.ms os ts (.stxr .W32 rel rs rn rt) =
        ms.ms.applyThreadSingle os ts s' none false →
      s'.status = .Running → s'.pc = pc + 4#64 →
      MachineRegs.ofState s' = rb.writeReg .W32 rs 1#64 →
      s'.mem = ms.shared.mem → s'.tpidrEl0 = ts.tpidrEl0 →
      s'.dit = ts.dit → s'.os = s.os →
      s'.exclFails.length ≤ ts.exclFails.length →
      (∀ a, (ms.shared.icache a).rank ≤ (s'.icache a).rank) →
      s'.fpcr = ts.fpcr →
      (ts.sve.pendingMovprfx = none → s'.sve.pendingMovprfx = none) →
      s'.zvaGranule = ms.shared.zvaGranule →
      s'.cacheLine = ms.shared.cacheLine →
      s'.cpu = ms.shared.cpu →
      iprop((((regsOwnAt (Extra := Extra) tid rb ∗ ptsTo32 ea (.own 1) cur) ∗
               exclMonAt tid (some (ea, leBytes32 expected))) ∗
              ownMtStateAuth ms ∗ ownExclMonAuth ms) ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗
            ((∃ rem : Nat, ownTraceChanAuth tr rem) ∗ erasedTrace) ∗
            blockedRegsPoolU ms (ms.nextTid - 1)) ⊢
      |==> iprop(∃ ms' : GhostMtState,
                 ⌜ms'.ms = execThreadPure ms.ms os ts (.stxr .W32 rel rs rn rt) ∧
                  GhostMtStepRel ms ms' tid⌝ ∗
                 MtStateInterpStop prog stop ms'
                   (tr ++ mtStepEffects prog ms.ms os
                     (execThreadPure ms.ms os ts (.stxr .W32 rel rs rn rt))) ∗
                 (⌜threadNextU ms' tid = .runnable (pc + 4#64)⌝ ∗
                  exclMonAt tid none ∗
                  ((⌜cur = expected⌝ ∗ regsOwnAt tid (rb.writeReg .W32 rs 0#64) ∗
                    ptsTo32 ea (.own 1) ((rb.readReg64 rt).truncate 32)) ∨
                   (regsOwnAt tid (rb.writeReg .W32 rs 1#64) ∗ ptsTo32 ea (.own 1) cur))) ∗
                 wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
                 (if ms'.nextTid > ms.nextTid
                  then threadContU .tot W ms' ms.nextTid ⊤
                  else iprop(emp))) := by
    intro s' hexec hrun' hpc' hrb' hmem' htp' hdit' hos' hef_le hicache hfpcr' hmov' hzva' hcache' hcpu'
    rw [hexec]
    have hupd_regs := mtStateAuth_update_regs_apply (Extra := Extra) (newMon := none)
      (invOthers := false) (rb := rb) hts hva hsig hrb' hmem' htp' hdit' hos' hef_le hicache
      hfpcr' hmov' hzva' hcache' hcpu'
    have hupd_mon := exclMon_step_ro (Extra := Extra) (ms := ms)
      (ms' := ms.applyThreadSingle tid ts s' none false)
      hmem' (Nat.le_refl _) (exclMonPreserved_applyThreadSingle hts (Or.inl rfl))
    have hdrop := exclMon_drop (Extra := Extra) tid (some (ea, leBytes32 expected))
    refine finish_applyThreadSingle_step hwf hge hl hrun haw hrun' hpc' ?_ (sep_mono .rfl or_intro_r)
    have hsplit :
        iprop(((regsOwnAt (Extra := Extra) tid rb ∗ ptsTo32 ea (.own 1) cur) ∗
               exclMonAt tid (some (ea, leBytes32 expected))) ∗
              ownMtStateAuth ms ∗ ownExclMonAuth ms) ⊢
        iprop(((ownMtStateAuth ms ∗ regsOwnAt tid rb) ∗ ptsTo32 ea (.own 1) cur) ∗
              (ownExclMonAuth ms ∗ exclMonAt tid (some (ea, leBytes32 expected)))) :=
      sep_swap_pair.trans (sep_mono (sep_comm.mp.trans sep_assoc.mpr) sep_comm.mp)
    refine hsplit.trans ?_
    have hleft :
        iprop((ownMtStateAuth (Extra := Extra) ms ∗ regsOwnAt tid rb) ∗ ptsTo32 ea (.own 1) cur) ⊢
        |==> iprop(ownMtStateAuth (ms.applyThreadSingle tid ts s' none false) ∗
                   (regsOwnAt tid (rb.writeReg .W32 rs 1#64) ∗ ptsTo32 ea (.own 1) cur)) :=
      (sep_mono hupd_regs .rfl).trans (bupd_frame_right.trans (bupd_mono sep_assoc.mp))
    have hright :
        iprop(ownExclMonAuth (Extra := Extra) ms ∗
              exclMonAt tid (some (ea, leBytes32 expected))) ⊢
        |==> iprop(ownExclMonAuth (ms.applyThreadSingle tid ts s' none false) ∗
                   exclMonAt tid none) :=
      bupd_sep_combine hupd_mon hdrop
    refine (bupd_sep_combine hleft hright).trans (bupd_mono ?_)
    exact sep_swap_pair.trans (sep_assoc.mp.trans (sep_mono .rfl (sep_mono .rfl sep_comm.mp)))
  cases hmon : ts.exclMon with
  | none =>
    have hsmem : s.mem = ms.shared.mem := rfl
    have hsmon : s.exclMon = none := hmon
    let s' := ((s.clearExclMon).writeReg .W32 rs 1#64).advancePC
    have hsFail : execInstPure (.stxr .W32 rel rs rn rt) s = s' := by
      simp [execInstPure, hsp, hbase, huntag, hal, MemWidth.bytes, hsmem, hcw, hsmon, s']
    have hf := writeReg_fields s.clearExclMon .W32 rs 1#64
    have hfe := writeReg_extra s.clearExclMon .W32 rs 1#64
    have hexec : execThreadPure ms.ms os ts (.stxr .W32 rel rs rn rt) =
        ms.ms.applyThreadSingle os ts s' none false := by
      unfold execThreadPure applyThreadExec
      rw [show ms.ms.toThreadSingle ts = s from rfl, hsFail, hmon]
      have hs'mon : s'.exclMon = none := hfe.2.2.2.2
      simp [hs'mon]
    exact hfail_branch s' hexec (hf.1.trans hrun) (congrArg (· + 4#64) (hf.2.1.trans hpc))
      (by rw [ofState_advancePC, MachineRegs.ofState_writeReg, ofState_clearExclMon, hrb])
      hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2.1 (Nat.le_refl _) (fun _ => Nat.le_refl _)
      hfe.1
      (fun h => by change (s.clearExclMon.writeReg .W32 rs 1#64).sve.pendingMovprfx = none; rw [hfe.2.1]; exact h)
      hfe.2.2.1 hfe.2.2.2.1 (writeReg_cpu s.clearExclMon .W32 rs 1#64)
  | some em =>
    have ⟨hem_eq, hcur_eq⟩ : em = ⟨ea, 4⟩ ∧ cur = expected := by
      rcases hmatch with hn | ⟨hm, hr8⟩
      · rw [hmon] at hn; cases hn
      · rw [hmon, Option.some.injEq] at hm
        exact ⟨hm, hpt.2.1.symm.trans (read32_of_read8_leBytes32 hr8)⟩
    subst hem_eq
    have hsmon : s.exclMon = some ⟨ea, 4⟩ := hmon
    cases hwf_ex : s.exclWillFail with
    | true =>
      have hsmem : s.mem = ms.shared.mem := rfl
      let s' := (((s.stepExclOracle).clearExclMon).writeReg .W32 rs 1#64).advancePC
      have hs' : execInstPure (.stxr .W32 rel rs rn rt) s = s' := by
        simp [execInstPure, hsp, hbase, huntag, hal, MemWidth.bytes, hsmem, hcw, hsmon, hwf_ex, s']
      have hf := writeReg_fields (s.stepExclOracle.clearExclMon) .W32 rs 1#64
      have hfe := writeReg_extra (s.stepExclOracle.clearExclMon) .W32 rs 1#64
      have hexec : execThreadPure ms.ms os ts (.stxr .W32 rel rs rn rt) =
          ms.ms.applyThreadSingle os ts s' none false := by
        unfold execThreadPure applyThreadExec
        rw [show ms.ms.toThreadSingle ts = s from rfl, hs', hmon]
        have hs'mon : s'.exclMon = none := hfe.2.2.2.2
        have hhd : ts.exclFails.headD false = true := hwf_ex
        rw [hs'mon, hhd]
        simp only [Option.isSome_some, Bool.not_true, Bool.and_false]
      have hef_le : s'.exclFails.length ≤ ts.exclFails.length := by
        change (s.stepExclOracle.clearExclMon.writeReg .W32 rs 1#64).exclFails.length ≤ ts.exclFails.length
        rw [hf.2.2.2.2.2.2]
        simp [CpuState.clearExclMon, CpuState.stepExclOracle, s, MtState.toThreadSingle]
      exact hfail_branch s' hexec (hf.1.trans hrun) (congrArg (· + 4#64) (hf.2.1.trans hpc))
        (by rw [ofState_advancePC, MachineRegs.ofState_writeReg, ofState_clearExclMon,
              ofState_stepExclOracle, hrb])
        hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2.1 hef_le (fun _ => Nat.le_refl _)
        hfe.1
        (fun h => by change (s.stepExclOracle.clearExclMon.writeReg .W32 rs 1#64).sve.pendingMovprfx = none; rw [hfe.2.1]; exact h)
        hfe.2.2.1 hfe.2.2.2.1 (writeReg_cpu s.stepExclOracle.clearExclMon .W32 rs 1#64)
    | false =>
      let nv := (rb.readReg64 rt).truncate 32
      have hsmem : s.mem = ms.shared.mem := rfl
      let s' := (((s.stepExclOracle).storeMem (s.mem.write32 ea nv)).writeReg .W32 rs 0#64).advancePC
      have hs' : execInstPure (.stxr .W32 rel rs rn rt) s = s' := by
        simp [execInstPure, hsp, hbase, huntag, hal, MemWidth.bytes, hsmem, hcw, hsmon, hwf_ex, hrt,
          Mem.writeSized, nv, s']
      have hf := writeReg_fields (s.stepExclOracle.storeMem (s.mem.write32 ea nv)) .W32 rs 0#64
      have hfe := writeReg_extra (s.stepExclOracle.storeMem (s.mem.write32 ea nv)) .W32 rs 0#64
      have hrun' : s'.status = .Running := hf.1.trans hrun
      have hexec : execThreadPure ms.ms os ts (.stxr .W32 rel rs rn rt) =
          ms.ms.applyThreadSingle os ts s' none true := by
        unfold execThreadPure applyThreadExec
        rw [show ms.ms.toThreadSingle ts = s from rfl, hs', hmon]
        have hs'mon : s'.exclMon = none := hfe.2.2.2.2
        have hhd : ts.exclFails.headD false = false := hwf_ex
        rw [hs'mon, hrun', hhd]
        rfl
      rw [hexec]
      have hrb' : MachineRegs.ofState s' = rb.writeReg .W32 rs 0#64 := by
        rw [ofState_advancePC, MachineRegs.ofState_writeReg, ofState_storeMem,
          ofState_stepExclOracle, hrb]
      have hpc' : s'.pc = pc + 4#64 := congrArg (· + 4#64) (hf.2.1.trans hpc)
      have hef_le : s'.exclFails.length ≤ ts.exclFails.length := by
        change ((s.stepExclOracle.storeMem (s.mem.write32 ea nv)).writeReg .W32 rs 0#64).exclFails.length ≤ _
        rw [hf.2.2.2.2.2.2]
        simp [CpuState.storeMem, CpuState.stepExclOracle, s, MtState.toThreadSingle]
      have hupd_st := mtStateAuth_update_regs_write32_apply (Extra := Extra) (newMon := none)
        (invOthers := true) (rb := rb) (old := cur) hts hva hsig hrb' hf.2.2.1 hf.2.2.2.1
        hf.2.2.2.2.1 hf.2.2.2.2.2.1 hef_le
        (hfpcr := hfe.1)
        (hmov := fun h => by
          change ((s.stepExclOracle.storeMem (s.mem.write32 ea nv)).writeReg .W32 rs 0#64).sve.pendingMovprfx = none
          rw [hfe.2.1]; exact h)
        (hzva := hfe.2.2.1) (hcache := hfe.2.2.2.1)
        (hcpu := writeReg_cpu (s.stepExclOracle.storeMem (s.mem.write32 ea nv)) .W32 rs 0#64)
      have hupd_mon := exclMon_step_write (Extra := Extra) (ms := ms) (tid := tid) (ts := ts)
        (s' := s') (newMon := none) (r := some (ea, leBytes32 expected))
      refine finish_applyThreadSingle_step hwf hge hl hrun haw hrun' hpc' ?_
        (sep_mono .rfl ((sep_pure_intro_l hcur_eq .rfl).trans or_intro_l))
      have hsplit :
          iprop(((regsOwnAt (Extra := Extra) tid rb ∗ ptsTo32 ea (.own 1) cur) ∗
                 exclMonAt tid (some (ea, leBytes32 expected))) ∗
                ownMtStateAuth ms ∗ ownExclMonAuth ms) ⊢
          iprop((ownMtStateAuth ms ∗ regsOwnAt tid rb ∗ ptsTo32 ea (.own 1) cur) ∗
                (ownExclMonAuth ms ∗ exclMonAt tid (some (ea, leBytes32 expected)))) :=
        sep_swap_pair.trans (sep_mono sep_comm.mp sep_comm.mp)
      refine hsplit.trans ((bupd_sep_combine hupd_st hupd_mon).trans (bupd_mono ?_))
      exact sep_swap_pair.trans (sep_assoc.mp.trans (sep_mono .rfl (sep_mono .rfl sep_comm.mp)))

end StepRules

/-! ## 6. High-Level CPS Stepping, Framing, & Invariant-Opening Combinators -/

section Combinators

variable {Extra : Nat → Iris.GFunctor}
variable {prog : Arm64.Program}
variable {stop : MtState → List Arm64.Effect → Prop}

/-- Frame a fancy update on the right. -/
theorem fupd_sep_frame_r {E1 E2 : CoPset} {P R : MtIPropFor Extra} :
    iprop((|={E1, E2}=> P) ∗ R) ⊢ |={E1, E2}=> (P ∗ R) :=
  fupd_frame_r

/-- Eliminate a timeless proposition under `▷` inside a fancy update. -/
theorem fupd_timeless_elim {E : CoPset} {P A R Q : MtIPropFor Extra} [Timeless A]
    (hsplit : P ⊢ iprop(▷ A ∗ R))
    (hcont : iprop(A ∗ R) ⊢ |={E, E}=> Q) :
    P ⊢ |={E, E}=> Q :=
  hsplit.trans ((sep_mono fupd_timeless .rfl).trans
    (fupd_frame_r.trans (AtomSep.MtIris.fupd_elim hcont)))

/-- Frame a fancy update `A ⊢ |={E, E}=> B` into a continuation `B ∗ R ⊢ |={E, E}=> Q`. -/
theorem fupd_step {E : CoPset} {P A B R Q : MtIPropFor Extra}
    (h : A ⊢ |={E, E}=> B)
    (hsplit : P ⊢ iprop(A ∗ R))
    (hcont : iprop(B ∗ R) ⊢ |={E, E}=> Q) :
    P ⊢ |={E, E}=> Q :=
  hsplit.trans ((sep_mono h .rfl).trans (fupd_frame_r.trans (AtomSep.MtIris.fupd_elim hcont)))

/-- Frame a basic update `A ⊢ |==> B` into a continuation `B ∗ R ⊢ |==> Q`. -/
theorem bupd_step {P A B R Q : MtIPropFor Extra}
    (h : A ⊢ |==> B)
    (hsplit : P ⊢ iprop(A ∗ R))
    (hcont : iprop(B ∗ R) ⊢ |==> Q) :
    P ⊢ |==> Q :=
  hsplit.trans ((sep_mono h .rfl).trans (bupd_frame_right.trans ((bupd_mono hcont).trans bupd_trans)))

/-- Frame a basic update `A ⊢ |==> B` into a fancy-update continuation `B ∗ R ⊢ |={E, E}=> Q`. -/
theorem fupd_bupd_step {E : CoPset} {P A B R Q : MtIPropFor Extra}
    (h : A ⊢ |==> B)
    (hsplit : P ⊢ iprop(A ∗ R))
    (hcont : iprop(B ∗ R) ⊢ |={E, E}=> Q) :
    P ⊢ |={E, E}=> Q :=
  fupd_step (h.trans bupd_fupd) hsplit hcont

/-- Frame a `laterMode m R` resource across `wpOneStepModeStop m`, stripping one `▷` in `.div`
    mode (and acting as plain framing in `.tot` mode). -/
theorem wpOneStepModeStop_frame_laterMode_r {m : WpMode} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Post : ThreadNextU → MtIPropFor Extra} {R : MtIPropFor Extra} :
    iprop(wpOneStepModeStop m prog stop W tid E pc Post ∗ laterMode m R) ⊢
      wpOneStepModeStop m prog stop W tid E pc (fun tn => iprop(Post tn ∗ R)) := by
  rw [wpOneStepModeStop_eq, wpOneStepModeStop_eq]
  refine forall_intro fun ms => forall_intro fun tr => wand_intro (wand_intro ?_)
  -- (((∀ ms tr, ...) ∗ laterMode m R) ∗ SI) ∗ hpc -> ((∀ ms tr, ...) ∗ SI ∗ hpc) ∗ laterMode m R
  refine (sep_mono (sep_assoc.mp.trans ((sep_mono .rfl sep_comm.mp).trans sep_assoc.mpr)) .rfl).trans ?_
  refine (sep_assoc.mp.trans ((sep_mono .rfl sep_comm.mp).trans sep_assoc.mpr)).trans ?_
  refine (sep_mono (sep_mono (sep_mono ((forall_elim ms).trans (forall_elim tr)) .rfl |>.trans
    wand_elim_left) .rfl |>.trans wand_elim_left) .rfl).trans ?_
  refine fupd_frame_r.trans (AtomSep.MtIris.fupd_mono ?_)
  refine sep_or_right.mp.trans (or_elim (sep_elim_left.trans or_intro_l) ?_)
  refine Entails.trans ?_ or_intro_r
  refine sep_assoc.mp.trans (sep_mono .rfl ?_)
  refine forall_intro fun os => forall_intro fun ms'_raw => wand_intro ?_
  refine (sep_assoc.mp.trans ((sep_mono .rfl sep_comm.mp).trans sep_assoc.mpr)).trans ?_
  refine (sep_mono ((sep_mono ((forall_elim (PROP := MtIPropFor Extra) os).trans
    (forall_elim ms'_raw)) .rfl).trans wand_elim_left) .rfl).trans ?_
  refine laterMode_sep.trans (laterMode_mono (wand_intro ?_))
  refine (sep_assoc.mp.trans ((sep_mono .rfl sep_comm.mp).trans sep_assoc.mpr)).trans ?_
  refine (sep_mono wand_elim_left .rfl).trans (fupd_frame_r.trans (AtomSep.MtIris.fupd_mono ?_))
  refine sep_exists_right.mp.trans (exists_elim fun ms' => Entails.trans ?_ (exists_intro ms'))
  refine sep_assoc.mp.trans (sep_mono .rfl ?_)
  refine sep_assoc.mp.trans (sep_mono .rfl ?_)
  refine sep_assoc.mp.trans ?_
  exact (sep_mono .rfl sep_comm.mp).trans sep_assoc.mpr

theorem wpModeStop_fold {m : WpMode} {tid : Tid} {E : CoPset} {pc : BitVec 64} :
    wpOneStepModeStop (Extra := Extra) m prog stop (wpModeStop m prog stop) tid E pc
      (threadContOf m (wpModeStop m prog stop) tid E) ⊢
      wpModeStop m prog stop tid E pc := by
  rw [← wpPreModeStop_eq, ← wpStepModeStop_eq]
  exact wpStepModeStop_to_wpModeStop

theorem wpStop_fold {tid : Tid} {E : CoPset} {pc : BitVec 64} :
    wpOneStepModeStop (Extra := Extra) .div prog stop (wpStop prog stop) tid E pc
      (threadContOf .div (wpStop prog stop) tid E) ⊢
      wpStop prog stop tid E pc := by
  have h := wpModeStop_fold (Extra := Extra) (m := .div) (prog := prog) (stop := stop)
    (tid := tid) (E := E) (pc := pc)
  rw [wpModeStop_div] at h
  exact h

theorem wpStop_fupd {tid : Tid} {E : CoPset} {pc : BitVec 64} :
    iprop(|={E, E}=> wpStop (Extra := Extra) prog stop tid E pc) ⊢
      wpStop prog stop tid E pc := by
  have h := wpModeStop_fupd (Extra := Extra) (m := .div) (prog := prog) (stop := stop)
    (tid := tid) (E := E) (pc := pc)
  rw [wpModeStop_div] at h
  exact h

theorem bupd_wpStop {tid : Tid} {E : CoPset} {pc : BitVec 64} :
    iprop(|==> wpStop (Extra := Extra) prog stop tid E pc) ⊢
      wpStop prog stop tid E pc := by
  have h := bupd_wpModeStop (Extra := Extra) (m := .div) (prog := prog) (stop := stop)
    (tid := tid) (E := E) (pc := pc)
  rw [wpModeStop_div] at h
  exact h

theorem wpOneStepModeStop_mode_run_of_tot {m : WpMode} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc pc' : BitVec 64}
    {P A B R : MtIPropFor Extra} {Q : ThreadNextU → MtIPropFor Extra}
    (hstep : A ⊢ wpOneStepModeStop .tot prog stop W tid E pc
      (fun tn => iprop(⌜tn = .runnable pc'⌝ ∗ B)))
    (hsplit : P ⊢ iprop(A ∗ R))
    (hcont : iprop(B ∗ R) ⊢ Q (.runnable pc')) :
    P ⊢ wpOneStepModeStop m prog stop W tid E pc Q := by
  refine hsplit.trans ((sep_mono (hstep.trans (wpOneStepModeStop_tot_to_mode (m := m))) .rfl).trans ?_)
  refine wpOneStepModeStop_frame_r.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn => ?_)
  refine sep_assoc.mp.trans (pure_sep_elim_l fun htn => ?_)
  subst htn
  exact hcont

theorem wpOneStepModeStop_div_of_tot {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {P A R : MtIPropFor Extra} {Post Q : ThreadNextU → MtIPropFor Extra}
    (hstep : A ⊢ wpOneStepModeStop .tot prog stop W tid E pc Post)
    (hsplit : P ⊢ iprop(A ∗ R))
    (hcont : ∀ tn, iprop((£ 1 : MtIPropFor Extra) ∗ Post tn ∗ R) ⊢ Q tn) :
    P ⊢ wpOneStepModeStop .div prog stop W tid E pc Q := by
  have hdiv : A ⊢ wpOneStepModeStop .div prog stop W tid E pc
      (fun tn => iprop((£ 1 : MtIPropFor Extra) ∗ Post tn)) :=
    (hstep.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn =>
      wand_intro sep_comm.mp)).trans wpOneStepModeStop_tot_to_div_lc
  refine hsplit.trans ((sep_mono hdiv .rfl).trans ?_)
  refine wpOneStepModeStop_frame_r.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn => ?_)
  exact sep_assoc.mp.trans (hcont tn)

theorem wpOneStepModeStop_div_run_of_tot {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc pc' : BitVec 64}
    {P A B R : MtIPropFor Extra} {Q : ThreadNextU → MtIPropFor Extra}
    (hstep : A ⊢ wpOneStepModeStop .tot prog stop W tid E pc
      (fun tn => iprop(⌜tn = .runnable pc'⌝ ∗ B)))
    (hsplit : P ⊢ iprop(A ∗ R))
    (hcont : iprop((£ 1 : MtIPropFor Extra) ∗ B ∗ R) ⊢ Q (.runnable pc')) :
    P ⊢ wpOneStepModeStop .div prog stop W tid E pc Q := by
  refine wpOneStepModeStop_div_of_tot hstep hsplit fun tn => ?_
  refine (sep_mono .rfl sep_assoc.mp).trans (sep_assoc.mpr.trans ?_)
  refine ((sep_mono sep_comm.mp .rfl).trans sep_assoc.mp).trans (pure_sep_elim_l fun htn => ?_)
  subst htn
  exact hcont

theorem wpOneStepModeStop_div_run_later_of_tot {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc pc' : BitVec 64}
    {P A B L R : MtIPropFor Extra} {Q : ThreadNextU → MtIPropFor Extra}
    (hstep : A ⊢ wpOneStepModeStop .tot prog stop W tid E pc
      (fun tn => iprop(⌜tn = .runnable pc'⌝ ∗ B)))
    (hsplit : P ⊢ iprop(A ∗ ▷ L ∗ R))
    (hcont : iprop((£ 1 : MtIPropFor Extra) ∗ B ∗ L ∗ R) ⊢ Q (.runnable pc')) :
    P ⊢ wpOneStepModeStop .div prog stop W tid E pc Q := by
  have hdiv : A ⊢ wpOneStepModeStop .div prog stop W tid E pc
      (fun tn => iprop((£ 1 : MtIPropFor Extra) ∗ (⌜tn = .runnable pc'⌝ ∗ B))) :=
    (hstep.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn =>
      wand_intro sep_comm.mp)).trans wpOneStepModeStop_tot_to_div_lc
  have h1 : P ⊢ iprop(wpOneStepModeStop .div prog stop W tid E pc
      (fun tn => iprop((£ 1 : MtIPropFor Extra) ∗ (⌜tn = .runnable pc'⌝ ∗ B))) ∗
      laterMode .div iprop(L ∗ R)) := by
    rw [laterMode_div]
    exact hsplit.trans (sep_mono hdiv ((sep_mono .rfl later_intro).trans later_sep.mpr))
  refine h1.trans (wpOneStepModeStop_frame_laterMode_r.trans
    (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn => ?_))
  refine sep_assoc.mp.trans ?_
  refine (sep_mono .rfl sep_assoc.mp).trans (sep_assoc.mpr.trans ?_)
  refine ((sep_mono sep_comm.mp .rfl).trans sep_assoc.mp).trans (pure_sep_elim_l fun htn => ?_)
  subst htn
  exact hcont

theorem wpModeStop_step_run {m : WpMode} {tid : Tid} {E : CoPset} {pc pc' : BitVec 64}
    {P A B R : MtIPropFor Extra}
    (hstep : A ⊢ wpOneStepModeStop .tot prog stop (wpModeStop m prog stop) tid E pc
      (fun tn => iprop(⌜tn = .runnable pc'⌝ ∗ B)))
    (hsplit : P ⊢ iprop(A ∗ R))
    (hcont : iprop(B ∗ R) ⊢ wpModeStop m prog stop tid E pc') :
    P ⊢ wpModeStop m prog stop tid E pc :=
  (wpOneStepModeStop_mode_run_of_tot hstep hsplit (by rw [threadContOf_runnable]; exact hcont)).trans
    wpModeStop_fold

theorem wpStop_step_run_lc {tid : Tid} {E : CoPset} {pc pc' : BitVec 64}
    {P A B R : MtIPropFor Extra}
    (hstep : A ⊢ wpOneStepModeStop .tot prog stop (wpStop prog stop) tid E pc
      (fun tn => iprop(⌜tn = .runnable pc'⌝ ∗ B)))
    (hsplit : P ⊢ iprop(A ∗ R))
    (hcont : iprop((£ 1 : MtIPropFor Extra) ∗ B ∗ R) ⊢ wpStop prog stop tid E pc') :
    P ⊢ wpStop prog stop tid E pc :=
  (wpOneStepModeStop_div_run_of_tot hstep hsplit
    (by rw [threadContOf_runnable]; exact hcont)).trans wpStop_fold

theorem wpStop_step_run_later {tid : Tid} {E : CoPset} {pc pc' : BitVec 64}
    {P A B L R : MtIPropFor Extra}
    (hstep : A ⊢ wpOneStepModeStop .tot prog stop (wpStop prog stop) tid E pc
      (fun tn => iprop(⌜tn = .runnable pc'⌝ ∗ B)))
    (hsplit : P ⊢ iprop(A ∗ ▷ L ∗ R))
    (hcont : iprop((£ 1 : MtIPropFor Extra) ∗ B ∗ L ∗ R) ⊢ wpStop prog stop tid E pc') :
    P ⊢ wpStop prog stop tid E pc :=
  (wpOneStepModeStop_div_run_later_of_tot hstep hsplit
    (by rw [threadContOf_runnable]; exact hcont)).trans wpStop_fold

theorem wpModeStop_step_inv {m : WpMode} {tid : Tid} {N E : CoPset} {pc : BitVec 64}
    {P I R : MtIPropFor Extra}
    (hsub : N ⊆ E)
    (hsplit : P ⊢ iprop(inv N I ∗ R))
    (hbody : iprop(▷ I ∗ R) ⊢
      wpOneStepModeStop m prog stop (wpModeStop m prog stop) tid (E \ N) pc
        (fun tn => iprop(|={E \ N, E \ N}=>
          (▷ I ∗ threadContOf m (wpModeStop m prog stop) tid E tn)))) :
    P ⊢ wpModeStop m prog stop tid E pc := by
  refine Entails.trans ?_ wpModeStop_fold
  refine Entails.trans ?_ (wpOneStepModeStop_inv (I := I) hsub)
  refine hsplit.trans (sep_mono .rfl (wand_intro ?_))
  refine (sep_comm.mp.trans hbody).trans ?_
  -- Close the inner |={E \ N, E \ N}=> inside Post via wpOneStepModeStop_fupd_open
  exact AtomSep.MtIris.fupd_intro.trans (wpOneStepModeStop_fupd_open (E1 := E \ N) (E2 := E \ N))

theorem wpStop_step_inv_lc {tid : Tid} {N E : CoPset} {pc : BitVec 64}
    {P I R : MtIPropFor Extra}
    (hsub : N ⊆ E)
    (hsplit : P ⊢ iprop(inv N I ∗ (£ 1 : MtIPropFor Extra) ∗ R))
    (hbody : iprop(I ∗ R) ⊢
      wpOneStepModeStop .div prog stop (wpStop prog stop) tid (E \ N) pc
        (fun tn => iprop(|={E \ N, E \ N}=>
          (I ∗ threadContOf .div (wpStop prog stop) tid E tn)))) :
    P ⊢ wpStop prog stop tid E pc := by
  refine Entails.trans ?_ wpStop_fold
  refine Entails.trans ?_ (wpOneStepModeStop_inv_lc (I := I) hsub)
  refine hsplit.trans (sep_mono .rfl (sep_mono .rfl (wand_intro ?_)))
  refine (sep_comm.mp.trans hbody).trans ?_
  exact AtomSep.MtIris.fupd_intro.trans (wpOneStepModeStop_fupd_open (E1 := E \ N) (E2 := E \ N))

theorem wpOneStepModeStop_timeless_step {m : WpMode} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {P A R : MtIPropFor Extra} {Post : ThreadNextU → MtIPropFor Extra} [Timeless A]
    (hsplit : P ⊢ iprop(▷ A ∗ R))
    (hcont : iprop(A ∗ R) ⊢ wpOneStepModeStop m prog stop W tid E pc Post) :
    P ⊢ wpOneStepModeStop m prog stop W tid E pc Post :=
  (fupd_timeless_elim hsplit (hcont.trans AtomSep.MtIris.fupd_intro)).trans fupd_wpOneStepModeStop

theorem wpModeStop_fupd_step {m : WpMode} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {P A B R : MtIPropFor Extra}
    (h : A ⊢ |={E, E}=> B)
    (hsplit : P ⊢ iprop(A ∗ R))
    (hcont : iprop(B ∗ R) ⊢ wpModeStop m prog stop tid E pc) :
    P ⊢ wpModeStop m prog stop tid E pc :=
  (fupd_step h hsplit (hcont.trans AtomSep.MtIris.fupd_intro)).trans wpModeStop_fupd

theorem wpStop_fupd_step {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {P A B R : MtIPropFor Extra}
    (h : A ⊢ |={E, E}=> B)
    (hsplit : P ⊢ iprop(A ∗ R))
    (hcont : iprop(B ∗ R) ⊢ wpStop prog stop tid E pc) :
    P ⊢ wpStop prog stop tid E pc :=
  (fupd_step h hsplit (hcont.trans AtomSep.MtIris.fupd_intro)).trans wpStop_fupd

theorem wpModeStop_bupd_step {m : WpMode} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {P A B R : MtIPropFor Extra}
    (h : A ⊢ |==> B)
    (hsplit : P ⊢ iprop(A ∗ R))
    (hcont : iprop(B ∗ R) ⊢ wpModeStop m prog stop tid E pc) :
    P ⊢ wpModeStop m prog stop tid E pc :=
  (bupd_step h hsplit (hcont.trans bupd_intro)).trans bupd_wpModeStop

theorem wpStop_bupd_step {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {P A B R : MtIPropFor Extra}
    (h : A ⊢ |==> B)
    (hsplit : P ⊢ iprop(A ∗ R))
    (hcont : iprop(B ∗ R) ⊢ wpStop prog stop tid E pc) :
    P ⊢ wpStop prog stop tid E pc :=
  (bupd_step h hsplit (hcont.trans bupd_intro)).trans bupd_wpStop

theorem wpModeStop_congr_pc {m : WpMode} {tid : Tid} {E : CoPset} {pc1 pc2 : BitVec 64}
    {P : MtIPropFor Extra} (h : pc1 = pc2)
    (hwp : P ⊢ wpModeStop m prog stop tid E pc2) :
    P ⊢ wpModeStop m prog stop tid E pc1 := h ▸ hwp

theorem wpStop_congr_pc {tid : Tid} {E : CoPset} {pc1 pc2 : BitVec 64}
    {P : MtIPropFor Extra} (h : pc1 = pc2)
    (hwp : P ⊢ wpStop prog stop tid E pc2) :
    P ⊢ wpStop prog stop tid E pc1 := h ▸ hwp

end Combinators

end ProofLib.Arm64.Concurrent.Lib
