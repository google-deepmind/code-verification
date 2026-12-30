/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Arm64.Trusted.ISA.Decode
import Arm64.Trusted.ISA.Eval
import Arm64.Trusted.ISA.Semantics
import Arm64.Trusted.Process.Semantics
import Arm64.Trusted.Syscalls.Mm.Mprotect
import ProofLib.Arm64.Logic.Core
import ProofLib.Arm64.Logic.Hoare
import ProofLib.Arm64.Logic.Syscalls
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.BV.EvalPure
import Specs.Dsl.Core
import Specs.Dsl.Ct

/-!
# AArch64 One-Way W^X Dynamic Code Generation & I-Cache Coherency Tests

Self-contained end-to-end verification tests for AArch64 one-way monotonic W^X
freezing (`Perm.rw → Perm.rx`) and fail-closed per-byte instruction-cache
coherency (`DC CVAU → DSB ISH → IC IVAU → DSB ISH → ISB`):

1. **Positive end-to-end W^X JIT test** (`arm64_wx_jit_end_to_end`): freezes a
   writable page containing an emitted 64-byte cache line (`add x0, x0, #1; ret`
   plus padding) via `mprotect(PROT_READ | PROT_EXEC)`, reads `CTR_EL0`, performs
   the complete AArch64 cache-maintenance sequence (`DC CVAU`, `DSB ISH`,
   `IC IVAU`, `DSB ISH`, `ISB`) to promote persistent `rxBytesAt .dirty` into
   persistent executable `codeAt`, and calls the newly generated code **twice**
   using Iris persistence (`pers_dup`).
2. **Idempotent `mprotect(RX → RX)`** (`arm64_wx_jit_idempotent_mprotect_rx`):
   verifies re-freezing an already-`RX` page returns `0` without modifying memory.
3. **Fail-closed pre-`ISB` fetch** (`arm64_icache_fail_closed_before_isb`):
   verifies `Program.pureMem.fetchState` returns `none` (halting execution) for
   every pre-`.synced` I-cache stage (`.dirty`, `.dcCleaned`, `.dsbAfterDc`,
   `.icInvalidated`, `.dsbAfterIc`), even on valid `Perm.rx` bytes.
4. **`MADV_FREE` (`lazyFree`) guard** (`arm64_wx_mprotect_rejects_lazyFree`):
   verifies `mprotect(RW → RX)` traps fail-closed on pages carrying `MADV_FREE` bytes.
-/

namespace AtomSep.Testing.WxJit

open Arm64 AtomSep AsmCore AsmCore.Process

private def addX0Imm1Word : BitVec 32 := 0x91000400#32
private def retWord : BitVec 32 := 0xd65f03c0#32
private def mrsCtrEl0X9Word : BitVec 32 := 0xd53b0029#32
private def dcCvauX10Word : BitVec 32 := 0xd50b7b2a#32
private def dsbIshWord : BitVec 32 := 0xd5033b9f#32
private def icIvauX10Word : BitVec 32 := 0xd50b752a#32
private def isbWord : BitVec 32 := 0xd5033fdf#32
private def blrX10Word : BitVec 32 := 0xd63f0140#32
private def movX0X11Word : BitVec 32 := 0x91000160#32

private def jitFnBytes : List (BitVec 8) :=
  leBytes32 addX0Imm1Word ++ leBytes32 retWord

private def jitLineBytes : List (BitVec 8) :=
  jitFnBytes ++ List.replicate 120 0#8

private theorem decode_addX0Imm1 :
    Arm64.decode addX0Imm1Word = some (.addSubImm .W64 .ADD .x0 .x0 1#12 false) := by decide
private theorem decode_ret :
    Arm64.decode retWord = some (.ret .x30) := by decide
private theorem decode_mrsCtrEl0X9 :
    Arm64.decode mrsCtrEl0X9Word = some (.sysReg true 0x5801#15 .x9) := by decide
private theorem decode_dcCvauX10 :
    Arm64.decode dcCvauX10Word = some (.dcCvau .x10) := by decide
private theorem decode_dsbIsh :
    Arm64.decode dsbIshWord = some (.barrier 0xb#4 4#3) := by decide
private theorem decode_icIvauX10 :
    Arm64.decode icIvauX10Word = some (.icIvau .x10) := by decide
private theorem decode_isb :
    Arm64.decode isbWord = some (.barrier 0xf#4 6#3) := by decide
private theorem decode_blrX10 :
    Arm64.decode blrX10Word = some (.blr .x10) := by decide
private theorem decode_movX0X11 :
    Arm64.decode movX0X11Word = some (.addSubImm .W64 .ADD .x0 .x11 0#12 false) := by decide

private theorem jitLineBytes_len : jitLineBytes.length = 128 := by
  simp [jitLineBytes, jitFnBytes, leBytes32]

private theorem dup_extract {ctx C R : SepProp} [SepPersistent ctx] (h : ctx ⊢ C) :
    ctx ∗ R ⊢ (C ∗ R) ∗ ctx := by
  refine Entails.trans (sepConj_mono (Entails.of_eq (pers_dup ctx)) Entails.rfl) ?_
  refine Entails.trans (sepConj_mono (sepConj_mono Entails.rfl h) Entails.rfl) ?_
  sep_perm

/-- Reusable persistent contract for the emitted JIT function `add x0, x0, #1; ret`. -/
private theorem jitFn_spec
    {onExit : ProcessOutcome → Prop} {jitBase : BitVec 64} {rb : MachineRegs}
    (halign : jitBase.toNat % 4 = 0) :
    Reaches onExit jitBase
      (codeAt jitBase jitFnBytes ∗ regsOwn rb)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ regsOwn { rb with x0 := rb.x0 + 1#64 }) := by
  have hsplit : codeAt jitBase jitFnBytes =
      (codeAt jitBase (leBytes32 addX0Imm1Word) ∗ codeAt (jitBase + 4#64) (leBytes32 retWord)) := by
    simpa [jitFnBytes, leBytes32] using
      (codeAt_append (addr := jitBase) (bs1 := leBytes32 addX0Imm1Word)
        (bs2 := leBytes32 retWord) (by decide))
  rw [hsplit]
  have h1 : Reaches onExit jitBase
      (codeAt jitBase (leBytes32 addX0Imm1Word) ∗ regsOwn rb)
      (fun pc' => ⌜pc' = jitBase + 4#64⌝ ∗ regsOwn { rb with x0 := rb.x0 + 1#64 }) :=
    Reaches.step_evalPureInstr halign decode_addX0Imm1 (by
      simp [evalPureInstr?, evalAddSubImmPure, evalAddSubNoCarry, applyOptPState,
        MachineRegs.readReg64, MachineRegs.readReg, MachineRegs.readGpr,
        MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr])
  have h1f := Reaches.frame (R := codeAt (jitBase + 4#64) (leBytes32 retWord)) h1
  have h1c : Reaches onExit jitBase
      ((codeAt jitBase (leBytes32 addX0Imm1Word) ∗ codeAt (jitBase + 4#64) (leBytes32 retWord)) ∗ regsOwn rb)
      (fun pc' => ⌜pc' = jitBase + 4#64⌝ ∗
        (codeAt (jitBase + 4#64) (leBytes32 retWord) ∗ regsOwn { rb with x0 := rb.x0 + 1#64 })) :=
    Reaches.conseq (by sep_perm) (fun _ => by sep_perm) h1f
  refine Reaches.bind h1c ?_
  intro pc1
  refine Reaches.pure_left fun hpc1 => ?_
  subst hpc1
  have halign4 : (jitBase + 4#64).toNat % 4 = 0 := by bv_omega
  have h2 : Reaches onExit (jitBase + 4#64)
      (codeAt (jitBase + 4#64) (leBytes32 retWord) ∗ regsOwn { rb with x0 := rb.x0 + 1#64 })
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ regsOwn { rb with x0 := rb.x0 + 1#64 }) :=
    Reaches.step_evalPureInstr halign4 decode_ret
      (by simp [evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr])
  exact Reaches.conseq (by sep_perm) (fun _ => Entails.rfl) h2

private def driverCode (pc : BitVec 64) : SepProp :=
  codeAt pc (leBytes32 svc0InstrWord) ∗
  codeAt (pc + 4#64) (leBytes32 mrsCtrEl0X9Word) ∗
  codeAt (pc + 8#64) (leBytes32 dcCvauX10Word) ∗
  codeAt (pc + 12#64) (leBytes32 dsbIshWord) ∗
  codeAt (pc + 16#64) (leBytes32 icIvauX10Word) ∗
  codeAt (pc + 20#64) (leBytes32 dsbIshWord) ∗
  codeAt (pc + 24#64) (leBytes32 isbWord) ∗
  codeAt (pc + 28#64) (leBytes32 movX0X11Word) ∗
  codeAt (pc + 32#64) (leBytes32 blrX10Word) ∗
  codeAt (pc + 36#64) (leBytes32 blrX10Word)

private instance sepPersistent_driverCode (pc : BitVec 64) : SepPersistent (driverCode pc) := by
  unfold driverCode; infer_instance

/-- End-to-end AArch64 W^X dynamic code generation proof:
    freezes writable `jitBase` page via `mprotect(RW → RX)` into `rxBytesAt .dirty`,
    reads `CTR_EL0`, executes `DC CVAU → DSB ISH → IC IVAU → DSB ISH → ISB` to promote to
    persistent `codeAt`, and calls the newly emitted function **twice** via `pers_dup`. -/
private theorem arm64_wx_jit_end_to_end
    {onExit : ProcessOutcome → Prop}
    {pc jitBase v : BitVec 64} {rb : MachineRegs}
    (hpcAlign : pc.toNat % 4 = 0)
    (hpg : jitBase.toNat % PAGE_SIZE = 0)
    (hlim : jitBase.toNat + PAGE_SIZE ≤ USER_VA_LIMIT)
    (hx0 : rb.x0 = jitBase)
    (hx1 : rb.x1 = BitVec.ofNat 64 PAGE_SIZE)
    (hx2 : rb.x2 = MMAP_PROT_RX)
    (hx8 : rb.x8 = SYS_MPROTECT)
    (hx10 : rb.x10 = jitBase)
    (hx11 : rb.x11 = v) :
    Reaches onExit pc
      (driverCode pc ∗ regsOwn rb ∗
        ptsTo jitBase .full jitLineBytes ∗
        ptsToUninit (jitBase + 128#64) (PAGE_SIZE - 128) ∗
        anonRange jitBase PAGE_SIZE)
      (fun pc' =>
        ⌜pc' = pc + 40#64⌝ ∗
        codeAt jitBase jitFnBytes ∗
        ∃ₛ c : CacheLineSize, cacheLineOwn c ∗
          regsOwn { rb with
            x0 := v + 1#64 + 1#64
            x9 := ctrEl0ValOf c
            x30 := pc + 40#64 }) := by
  have halign4 : (pc + 4#64).toNat % 4 = 0 := by bv_omega
  have halign8 : (pc + 8#64).toNat % 4 = 0 := by bv_omega
  have halign12 : (pc + 12#64).toNat % 4 = 0 := by bv_omega
  have halign16 : (pc + 16#64).toNat % 4 = 0 := by bv_omega
  have halign20 : (pc + 20#64).toNat % 4 = 0 := by bv_omega
  have halign24 : (pc + 24#64).toNat % 4 = 0 := by bv_omega
  have halign28 : (pc + 28#64).toNat % 4 = 0 := by bv_omega
  have halign32 : (pc + 32#64).toNat % 4 = 0 := by bv_omega
  have halign36 : (pc + 36#64).toNat % 4 = 0 := by bv_omega
  have h4096 : PAGE_SIZE = 4096 := rfl
  have hpg4096 : jitBase.toNat % 4096 = 0 := h4096 ▸ hpg
  have hjitAlign : jitBase.toNat % 4 = 0 := by omega
  have hjitMask : ∀ c : CacheLineSize, jitBase &&& c.alignMask = jitBase := by
    intro c
    have hpow : ∀ (k : Nat), k ≤ 12 → jitBase &&& BitVec.ofNat 64 (2 ^ 64 - 2 ^ k) = jitBase := by
      intro k hk
      have hmod : jitBase.toNat % 2 ^ k = 0 := by
        have hdvd : 2 ^ k ∣ 4096 := by
          have : 4096 = 2 ^ 12 := by decide
          rw [this]; exact Nat.pow_dvd_pow 2 hk
        exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans hdvd (Nat.dvd_iff_mod_eq_zero.mpr hpg4096))
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and]
      by_cases hlt : i < k
      · have hdiv : (jitBase.toNat / 2 ^ i) % 2 = 0 := by
          have h2 : 2 ^ (i + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
          have hmod' : jitBase.toNat % 2 ^ (i + 1) = 0 :=
            Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans h2 (Nat.dvd_iff_mod_eq_zero.mpr hmod))
          rw [Nat.pow_succ] at hmod'
          have h1 := Nat.div_add_mod jitBase.toNat (2 ^ i)
          have h2' : jitBase.toNat = 2 ^ i * (jitBase.toNat / 2 ^ i) + jitBase.toNat % 2 ^ i := h1.symm
          have hrem0 : jitBase.toNat % 2 ^ i = 0 :=
            Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : i ≤ k))
              (Nat.dvd_iff_mod_eq_zero.mpr hmod))
          rw [hrem0, Nat.add_zero] at h2'
          have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
          have hmul : (2 ^ i * (jitBase.toNat / 2 ^ i)) % (2 ^ i * 2) = 0 := by
            rw [← h2']; exact hmod'
          rw [Nat.mul_mod_mul_left] at hmul
          exact (Nat.mul_eq_zero.mp hmul).resolve_left (by omega)
        have hbit : jitBase.getLsbD i = false := by
          rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, hdiv]; decide
        rw [hbit]; rfl
      · have hmask : (BitVec.ofNat 64 (2 ^ 64 - 2 ^ k)).getLsbD i = true := by
          rw [BitVec.getLsbD_ofNat]; simp only [hi, decide_true, Bool.true_and]
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hsub : (2 ^ 64 - 2 ^ k) / 2 ^ i = 2 ^ (64 - i) - 1 := by
            have hle : i ≤ 64 := by omega
            have h2i : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
            have hmul : 2 ^ i * 2 ^ (64 - i) = 2 ^ 64 := by
              rw [← Nat.pow_add, Nat.add_sub_of_le hle]
            have hsplit : 2 ^ 64 - 2 ^ k = 2 ^ i * (2 ^ (64 - i) - 1) + (2 ^ i - 2 ^ k) := by
              have h1 : 1 ≤ 2 ^ (64 - i) := Nat.two_pow_pos _
              have hle2 : 2 ^ i ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
              rw [Nat.mul_sub, Nat.mul_one, hmul]; omega
            have hdiv_eq : (2 ^ i * (2 ^ (64 - i) - 1) + (2 ^ i - 2 ^ k)) / 2 ^ i =
                (2 ^ (64 - i) - 1) + (2 ^ i - 2 ^ k) / 2 ^ i :=
              Nat.mul_add_div (Nat.two_pow_pos i) _ _
            have hrem : (2 ^ i - 2 ^ k) / 2 ^ i = 0 :=
              Nat.div_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos i) (Nat.two_pow_pos k))
            rw [hsplit, hdiv_eq, hrem, Nat.add_zero]
          rw [hsub]
          have hmod1 : (2 ^ (64 - i) - 1) % 2 = 1 := by
            have hk' : 64 - i = (63 - i) + 1 := by omega
            rw [hk', Nat.pow_succ]
            have hpos : 0 < 2 ^ (63 - i) := Nat.two_pow_pos _
            omega
          rw [hmod1]; decide
        rw [hmask, Bool.and_true]
    cases c with
    | b64 =>
      have hmaskEq : CacheLineSize.b64.alignMask = BitVec.ofNat 64 (2 ^ 64 - 2 ^ 6) := by decide
      rw [hmaskEq]; exact hpow 6 (by decide)
    | b128 =>
      have hmaskEq : CacheLineSize.b128.alignMask = BitVec.ofNat 64 (2 ^ 64 - 2 ^ 7) := by decide
      rw [hmaskEq]; exact hpow 7 (by decide)
  have hpgAlignUp : Arm64.pageAlignUp rb.x1.toNat = PAGE_SIZE := by rw [hx1]; decide
  -- Step 1: `svc #0` (`SYS_mprotect(jitBase, 4096, PROT_READ | PROT_EXEC)`)
  have hctx0 : driverCode pc ⊢ codeAt pc (leBytes32 svc0InstrWord) :=
    sepConj_elim_left _ _
  have hlim' : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT := by
    rw [hx0, hpgAlignUp]; exact hlim
  have hlenLe : jitLineBytes.length ≤ Arm64.pageAlignUp rb.x1.toNat := by
    rw [hpgAlignUp, jitLineBytes_len]; decide
  have hpre1 :
      driverCode pc ∗ regsOwn rb ∗ ptsTo jitBase .full jitLineBytes ∗
        ptsToUninit (jitBase + 128#64) (PAGE_SIZE - 128) ∗ anonRange jitBase PAGE_SIZE ⊢
      driverCode pc ∗ regsOwn rb ∗
        ptsTo rb.x0 .full jitLineBytes ∗
        ptsToUninit (rb.x0 + BitVec.ofNat 64 jitLineBytes.length)
          (Arm64.pageAlignUp rb.x1.toNat - jitLineBytes.length) ∗
        anonRange rb.x0 (Arm64.pageAlignUp rb.x1.toNat) ∗ emp := by
    rw [hx0, hpgAlignUp, jitLineBytes_len]; sep_perm
  refine Reaches.conseq hpre1 (fun _ => Entails.rfl) ?_
  refine Reaches.step_sys_mprotect_rw_to_rx_uninit_tail_in_ctx
    hctx0 hpcAlign hx8 hx2 (by rw [hx0]; exact hpg) hlim' hlenLe ?_
  rw [hx0]
  refine Reaches.mono_pre (by
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (Entails.trans (sepConj_elim_right _ _) Entails.rfl)))) ?_
  -- Step 2: `mrs x9, ctr_el0`
  let rb1 : MachineRegs := { rb with x0 := 0#64 }
  have hctx2 : driverCode pc ⊢ codeAt (pc + 4#64) (leBytes32 mrsCtrEl0X9Word) :=
    Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)
  refine Reaches.conseq (by sep_perm) (fun _ => Entails.rfl)
    (Reaches.step_mrs_ctr_in_ctx (rb := rb1) (R := rxBytesAt .dirty jitBase jitLineBytes)
      hctx2 halign4 decode_mrsCtrEl0X9 ?_)
  intro c
  have hpc8 : pc + 4#64 + 4#64 = pc + 8#64 := BitVec.add_assoc pc 4#64 4#64
  rw [hpc8]
  let rb2 : MachineRegs := { rb1 with x9 := ctrEl0ValOf c }
  have hrb2Eq : rb1.writeReg64 .x9 (ctrEl0ValOf c) = rb2 := by
    simp [MachineRegs.writeReg64, MachineRegs.writeGpr, rb2]
  rw [hrb2Eq]
  let lineBs : List (BitVec 8) := jitLineBytes.take c.bytes
  have hlineLen : lineBs.length = c.bytes := by
    simp only [lineBs, List.length_take, jitLineBytes_len]
    cases c <;> decide
  have hrxShrink : rxBytesAt .dirty jitBase jitLineBytes ⊢ rxBytesAt .dirty jitBase lineBs := by
    have hsplit : jitLineBytes = lineBs ++ jitLineBytes.drop c.bytes :=
      (List.take_append_drop c.bytes jitLineBytes).symm
    have hlen : lineBs.length + (jitLineBytes.drop c.bytes).length ≤ 2 ^ 64 := by
      simp only [List.length_drop, hlineLen, jitLineBytes_len]
      cases c <;> decide
    have heq : rxBytesAt .dirty jitBase jitLineBytes =
        (rxBytesAt .dirty jitBase lineBs ∗
          rxBytesAt .dirty (jitBase + BitVec.ofNat 64 lineBs.length) (jitLineBytes.drop c.bytes)) := by
      rw [← rxBytesAt_append .dirty hlen, ← hsplit]
    rw [heq]
    exact sepConj_elim_left _ _
  refine Reaches.conseq
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl hrxShrink)))
    (fun _ => Entails.rfl) ?_
  -- Step 3: `dc cvau, x10` (`.dirty → .dcCleaned`)
  have hctx3 : driverCode pc ⊢ codeAt (pc + 8#64) (leBytes32 dcCvauX10Word) :=
    Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
  have hx10_rb2 : rb2.readReg64 .x10 &&& c.alignMask = jitBase := by
    simpa [rb2, rb1, MachineRegs.readReg64, MachineRegs.readGpr, hx10] using hjitMask c
  have hstep3 := Reaches.frame (R := driverCode pc)
    (Reaches.step_dc_cvau (onExit := onExit) (stage := .dirty)
      halign8 decode_dcCvauX10 hx10_rb2 hlineLen)
  have h3in : Reaches onExit (pc + 8#64)
      (driverCode pc ∗ cacheLineOwn c ∗ regsOwn rb2 ∗ rxBytesAt .dirty jitBase lineBs)
      (fun pc' => ⌜pc' = pc + 12#64⌝ ∗ driverCode pc ∗ cacheLineOwn c ∗ regsOwn rb2 ∗
        rxBytesAt .dcCleaned jitBase lineBs) :=
    Reaches.conseq
      (Entails.trans (dup_extract hctx3) (by sep_perm))
      (fun _ => by
        have h12 : pc + 8#64 + 4#64 = pc + 12#64 := BitVec.add_assoc pc 8#64 4#64
        rw [h12]; sep_perm) hstep3
  refine Reaches.bind h3in ?_
  intro pc3; refine Reaches.pure_left fun hpc3 => ?_; subst hpc3
  -- Step 4: `dsb ish` (`.dcCleaned → .dsbAfterDc`)
  have hctx4 : driverCode pc ⊢ codeAt (pc + 12#64) (leBytes32 dsbIshWord) :=
    Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)))
  have hstep4 := Reaches.frame (R := driverCode pc ∗ cacheLineOwn c)
    (Reaches.step_dsb_ish_dc (onExit := onExit) (rb := rb2) (bs := lineBs) (addr := jitBase)
      halign12 decode_dsbIsh (Or.inl rfl) (by rw [hlineLen]; cases c <;> decide))
  have h4in : Reaches onExit (pc + 12#64)
      (driverCode pc ∗ cacheLineOwn c ∗ regsOwn rb2 ∗ rxBytesAt .dcCleaned jitBase lineBs)
      (fun pc' => ⌜pc' = pc + 16#64⌝ ∗ driverCode pc ∗ cacheLineOwn c ∗ regsOwn rb2 ∗
        rxBytesAt .dsbAfterDc jitBase lineBs) :=
    Reaches.conseq
      (Entails.trans (dup_extract hctx4) (by sep_perm))
      (fun _ => by
        have h16 : pc + 12#64 + 4#64 = pc + 16#64 := BitVec.add_assoc pc 12#64 4#64
        rw [h16]; sep_perm) hstep4
  refine Reaches.bind h4in ?_
  intro pc4; refine Reaches.pure_left fun hpc4 => ?_; subst hpc4
  -- Step 5: `ic ivau, x10` (`.dsbAfterDc → .icInvalidated`)
  have hctx5 : driverCode pc ⊢ codeAt (pc + 16#64) (leBytes32 icIvauX10Word) :=
    Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
        (sepConj_elim_left _ _))))
  have hstep5 := Reaches.frame (R := driverCode pc)
    (Reaches.step_ic_ivau (onExit := onExit) halign16 decode_icIvauX10 hx10_rb2 hlineLen)
  have h5in : Reaches onExit (pc + 16#64)
      (driverCode pc ∗ cacheLineOwn c ∗ regsOwn rb2 ∗ rxBytesAt .dsbAfterDc jitBase lineBs)
      (fun pc' => ⌜pc' = pc + 20#64⌝ ∗ driverCode pc ∗ cacheLineOwn c ∗ regsOwn rb2 ∗
        rxBytesAt .icInvalidated jitBase lineBs) :=
    Reaches.conseq
      (Entails.trans (dup_extract hctx5) (by sep_perm))
      (fun _ => by
        have h20 : pc + 16#64 + 4#64 = pc + 20#64 := BitVec.add_assoc pc 16#64 4#64
        rw [h20]; sep_perm) hstep5
  refine Reaches.bind h5in ?_
  intro pc5; refine Reaches.pure_left fun hpc5 => ?_; subst hpc5
  -- Step 6: `dsb ish` (`.icInvalidated → .dsbAfterIc`)
  have hctx6 : driverCode pc ⊢ codeAt (pc + 20#64) (leBytes32 dsbIshWord) :=
    Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)))))
  have hstep6 := Reaches.frame (R := driverCode pc ∗ cacheLineOwn c)
    (Reaches.step_dsb_ish_ic (onExit := onExit) (rb := rb2) (bs := lineBs) (addr := jitBase)
      halign20 decode_dsbIsh (Or.inl rfl) (by rw [hlineLen]; cases c <;> decide))
  have h6in : Reaches onExit (pc + 20#64)
      (driverCode pc ∗ cacheLineOwn c ∗ regsOwn rb2 ∗ rxBytesAt .icInvalidated jitBase lineBs)
      (fun pc' => ⌜pc' = pc + 24#64⌝ ∗ driverCode pc ∗ cacheLineOwn c ∗ regsOwn rb2 ∗
        rxBytesAt .dsbAfterIc jitBase lineBs) :=
    Reaches.conseq
      (Entails.trans (dup_extract hctx6) (by sep_perm))
      (fun _ => by
        have h24 : pc + 20#64 + 4#64 = pc + 24#64 := BitVec.add_assoc pc 20#64 4#64
        rw [h24]; sep_perm) hstep6
  refine Reaches.bind h6in ?_
  intro pc6; refine Reaches.pure_left fun hpc6 => ?_; subst hpc6
  -- Step 7: `isb` (`.dsbAfterIc → persistent codeAt jitBase lineBs`)
  have hctx7 : driverCode pc ⊢ codeAt (pc + 24#64) (leBytes32 isbWord) :=
    Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
          (sepConj_elim_left _ _))))))
  have hstep7 := Reaches.frame (R := driverCode pc ∗ cacheLineOwn c)
    (Reaches.step_isb_to_codeAt (onExit := onExit) (rb := rb2) (bs := lineBs) (addr := jitBase)
      halign24 decode_isb (by rw [hlineLen]; cases c <;> decide))
  have hsplitCode : codeAt jitBase lineBs ⊢ codeAt jitBase jitFnBytes := by
    have hfnLen : jitFnBytes.length = 8 := by simp [jitFnBytes, leBytes32]
    have hlineEq : lineBs = jitFnBytes ++ List.replicate (c.bytes - 8) 0#8 := by
      simp only [lineBs, jitLineBytes, List.take_append, hfnLen, List.take_replicate]
      have hmin : min c.bytes 8 = 8 := by cases c <;> decide
      have htakeFn : List.take c.bytes jitFnBytes = jitFnBytes :=
        List.take_of_length_le (by rw [hfnLen]; cases c <;> decide)
      have hmin2 : min (c.bytes - 8) 120 = c.bytes - 8 := by cases c <;> decide
      rw [htakeFn, hmin2]
    have happ := codeAt_append (addr := jitBase) (bs1 := jitFnBytes)
      (bs2 := List.replicate (c.bytes - 8) 0#8) (by rw [hfnLen, List.length_replicate]; cases c <;> decide)
    rw [hlineEq, happ]; exact sepConj_elim_left _ _
  have h7in : Reaches onExit (pc + 24#64)
      (driverCode pc ∗ cacheLineOwn c ∗ regsOwn rb2 ∗ rxBytesAt .dsbAfterIc jitBase lineBs)
      (fun pc' => ⌜pc' = pc + 28#64⌝ ∗ driverCode pc ∗ cacheLineOwn c ∗ regsOwn rb2 ∗
        codeAt jitBase jitFnBytes) :=
    Reaches.conseq
      (Entails.trans (dup_extract hctx7) (by sep_perm))
      (fun _ => by
        have h28 : pc + 24#64 + 4#64 = pc + 28#64 := BitVec.add_assoc pc 24#64 4#64
        rw [h28]
        exact Entails.trans (by sep_perm)
          (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl hsplitCode)))))
      hstep7
  refine Reaches.bind h7in ?_
  intro pc7; refine Reaches.pure_left fun hpc7 => ?_; subst hpc7
  -- Step 8: `mov x0, x11`
  let rb3 : MachineRegs := { rb2 with x0 := v }
  have hctx8 : driverCode pc ⊢ codeAt (pc + 28#64) (leBytes32 movX0X11Word) :=
    Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
          (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)))))))
  have hstep8 : Reaches onExit (pc + 28#64)
      (codeAt (pc + 28#64) (leBytes32 movX0X11Word) ∗ regsOwn rb2)
      (fun pc' => ⌜pc' = pc + 32#64⌝ ∗ regsOwn rb3) :=
    Reaches.step_evalPureInstr halign28 decode_movX0X11 (by
      have h32 : pc + 28#64 + 4#64 = pc + 32#64 := BitVec.add_assoc pc 28#64 4#64
      simp [evalPureInstr?, evalAddSubImmPure, evalAddSubNoCarry, applyOptPState,
        MachineRegs.readReg64, MachineRegs.readReg, MachineRegs.readGpr,
        MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr,
        rb3, rb2, rb1, hx11, h32])
  have h8f := Reaches.frame (R := driverCode pc ∗ cacheLineOwn c ∗ codeAt jitBase jitFnBytes) hstep8
  have h8in : Reaches onExit (pc + 28#64)
      (driverCode pc ∗ cacheLineOwn c ∗ regsOwn rb2 ∗ codeAt jitBase jitFnBytes)
      (fun pc' => ⌜pc' = pc + 32#64⌝ ∗ driverCode pc ∗ cacheLineOwn c ∗ regsOwn rb3 ∗ codeAt jitBase jitFnBytes) :=
    Reaches.conseq (Entails.trans (dup_extract hctx8) (by sep_perm)) (fun _ => by sep_perm) h8f
  refine Reaches.bind h8in ?_
  intro pc8; refine Reaches.pure_left fun hpc8 => ?_; subst hpc8
  -- Step 9: First `blr x10` call into newly JITted persistent `codeAt jitBase jitFnBytes`
  let rb4 : MachineRegs := { rb3 with x30 := pc + 36#64 }
  let rb5 : MachineRegs := { rb4 with x0 := v + 1#64 }
  have hctx9 : driverCode pc ⊢ codeAt (pc + 32#64) (leBytes32 blrX10Word) :=
    Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
          (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
            (sepConj_elim_left _ _))))))))
  have hstep9 : Reaches onExit (pc + 32#64)
      (codeAt (pc + 32#64) (leBytes32 blrX10Word) ∗ regsOwn rb3)
      (fun pc' => ⌜pc' = jitBase⌝ ∗ regsOwn rb4) :=
    Reaches.step_evalPureInstr halign32 decode_blrX10 (by
      have h36 : pc + 32#64 + 4#64 = pc + 36#64 := BitVec.add_assoc pc 32#64 4#64
      simp [evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr,
        MachineRegs.writeReg64, MachineRegs.writeGpr, rb4, rb3, rb2, rb1, hx10, h36])
  have h9f := Reaches.frame (R := driverCode pc ∗ cacheLineOwn c ∗ codeAt jitBase jitFnBytes) hstep9
  have h9in : Reaches onExit (pc + 32#64)
      (driverCode pc ∗ cacheLineOwn c ∗ regsOwn rb3 ∗ codeAt jitBase jitFnBytes)
      (fun pc' => ⌜pc' = jitBase⌝ ∗ driverCode pc ∗ cacheLineOwn c ∗ regsOwn rb4 ∗ codeAt jitBase jitFnBytes) :=
    Reaches.conseq (Entails.trans (dup_extract hctx9) (by sep_perm)) (fun _ => by sep_perm) h9f
  refine Reaches.bind h9in ?_
  intro pc9; refine Reaches.pure_left fun hpc9 => ?_; rw [hpc9]
  -- Execute 1st call while duplicating persistent `codeAt jitBase jitFnBytes`
  have hcall1 := Reaches.frame (R := driverCode pc ∗ cacheLineOwn c ∗ codeAt jitBase jitFnBytes)
    (jitFn_spec (onExit := onExit) (rb := rb4) hjitAlign)
  have hcall1_in : Reaches onExit jitBase
      (driverCode pc ∗ cacheLineOwn c ∗ regsOwn rb4 ∗ codeAt jitBase jitFnBytes)
      (fun pc' => ⌜pc' = pc + 36#64⌝ ∗ driverCode pc ∗ cacheLineOwn c ∗ regsOwn rb5 ∗ codeAt jitBase jitFnBytes) :=
    Reaches.conseq
      (Entails.trans
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono Entails.rfl (Entails.of_eq (pers_dup _)))))
        (by sep_perm))
      (fun _ => by dsimp only [rb5, rb4, rb3]; sep_perm) hcall1
  refine Reaches.bind hcall1_in ?_
  intro pc10; refine Reaches.pure_left fun hpc10 => ?_; subst hpc10
  -- Step 10: Second `blr x10` call using the SAME persistent `codeAt jitBase jitFnBytes`
  let rb6 : MachineRegs := { rb5 with x30 := pc + 40#64 }
  have hctx10 : driverCode pc ⊢ codeAt (pc + 36#64) (leBytes32 blrX10Word) :=
    Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
          (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
            (sepConj_elim_right _ _))))))))
  have hstep10 : Reaches onExit (pc + 36#64)
      (codeAt (pc + 36#64) (leBytes32 blrX10Word) ∗ regsOwn rb5)
      (fun pc' => ⌜pc' = jitBase⌝ ∗ regsOwn rb6) :=
    Reaches.step_evalPureInstr halign36 decode_blrX10 (by
      have h40 : pc + 36#64 + 4#64 = pc + 40#64 := BitVec.add_assoc pc 36#64 4#64
      simp [evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr,
        MachineRegs.writeReg64, MachineRegs.writeGpr, rb6, rb5, rb4, rb3, rb2, rb1, hx10, h40])
  have h10f := Reaches.frame (R := cacheLineOwn c ∗ codeAt jitBase jitFnBytes) hstep10
  have h10in : Reaches onExit (pc + 36#64)
      (driverCode pc ∗ cacheLineOwn c ∗ regsOwn rb5 ∗ codeAt jitBase jitFnBytes)
      (fun pc' => ⌜pc' = jitBase⌝ ∗ cacheLineOwn c ∗ regsOwn rb6 ∗ codeAt jitBase jitFnBytes) :=
    Reaches.conseq
      (Entails.trans (sepConj_mono hctx10 Entails.rfl) (by sep_perm))
      (fun _ => by sep_perm) h10f
  refine Reaches.bind h10in ?_
  intro pc11; refine Reaches.pure_left fun hpc11 => ?_; rw [hpc11]
  have hcall2 := Reaches.frame (R := cacheLineOwn c ∗ codeAt jitBase jitFnBytes)
    (jitFn_spec (onExit := onExit) (rb := rb6) hjitAlign)
  refine Reaches.conseq
    (Entails.trans
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (Entails.of_eq (pers_dup _))))
      (by sep_perm))
    (fun pc' => by
      have hrbEq : { rb6 with x0 := rb6.x0 + 1#64 } =
          { rb with x0 := v + 1#64 + 1#64, x9 := ctrEl0ValOf c, x30 := pc + 40#64 } := rfl
      rw [hrbEq]; dsimp only [rb6]
      exact Entails.trans (by sep_perm)
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepExists_intro _ c))))
    hcall2

/-- Re-running `mprotect(PROT_READ | PROT_EXEC)` on an already-frozen `codeAt` page is an
    idempotent no-op returning `0` without consuming physical memory. -/
private theorem arm64_wx_jit_idempotent_mprotect_rx
    {onExit : ProcessOutcome → Prop}
    {pc jitBase : BitVec 64} {rb : MachineRegs} {bs : List (BitVec 8)}
    (hpcAlign : pc.toNat % 4 = 0)
    (hpg : jitBase.toNat % PAGE_SIZE = 0)
    (hlim : jitBase.toNat + PAGE_SIZE ≤ USER_VA_LIMIT)
    (hbsLen : bs.length = PAGE_SIZE)
    (hx0 : rb.x0 = jitBase)
    (hx1 : rb.x1 = BitVec.ofNat 64 PAGE_SIZE)
    (hx2 : rb.x2 = MMAP_PROT_RX)
    (hx8 : rb.x8 = SYS_MPROTECT) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ codeAt jitBase bs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwn { rb with x0 := 0#64 } ∗ codeAt jitBase bs)) := by
  have hpgAlignUp : Arm64.pageAlignUp rb.x1.toNat = PAGE_SIZE := by rw [hx1]; decide
  rw [← hx0]
  exact Reaches.step_sys_mprotect_rx hpcAlign hx8 hx2 (by rw [hx0]; exact hpg)
    (by rw [hx0, hpgAlignUp]; exact hlim) (by rw [hpgAlignUp]; exact hbsLen)

/-- Negative fail-closed I-cache soundness check: for every stage strictly below `.synced`
    (`.dirty`, `.dcCleaned`, `.dsbAfterDc`, `.icInvalidated`, `.dsbAfterIc`), instruction fetch
    via `Program.pureMem.fetchState` returns `none` even when `[s.pc, s.pc + 4)` holds valid
    `Perm.rx` instruction bytes. -/
private theorem arm64_icache_fail_closed_before_isb
    (s : Arm64.State) (stage : ICacheState) (hnotSynced : stage ≠ .synced)
    (hic : s.icache s.pc = stage) :
    Program.pureMem.fetchState s = none := by
  have hbeq : (s.icache s.pc == .synced) = false := by
    rw [hic]; cases stage <;> simp_all
  have hall : s.allIcacheSynced s.pc 4 = false := by
    simp [CpuState.allIcacheSynced, hbeq]
  simp [CpuProgram.fetchState, hall]

/-- Negative guard check: `mprotect(RW → RX)` fail-closes (traps) on any writable page
    containing an `MADV_FREE` (`lazyFree = true`) byte, leaving memory untouched. -/
private theorem arm64_wx_mprotect_rejects_lazyFree
    (m : Memory) (os : LinuxOsState) (base : BitVec 64)
    (hpg : base.toNat % PAGE_SIZE = 0)
    (hlim : base.toNat + PAGE_SIZE ≤ USER_VA_LIMIT)
    (hallRw : m.allPerm (· == some Perm.rw) base PAGE_SIZE = true)
    (hlazy : m.isLazyFree base = true)
    (hnoStack : os.touchesUnfaultedStack m base PAGE_SIZE = false) :
    let args : SyscallArgs :=
      { a0 := base, a1 := BitVec.ofNat 64 PAGE_SIZE, a2 := MMAP_PROT_RX }
    AsmCore.execMprotect Arm64.arm64Abi args m os =
      SyscallResult.trap m os "mprotect PROT_READ|PROT_EXEC on lazy-free memory" := by
  intro args
  have hpage : PAGE_SIZE = 4096 := rfl
  have hnotRead : m.allMetaReadable base PAGE_SIZE = false := by
    have hmr : m.metaReadable base = false := by
      unfold AsmCore.Mem.metaReadable
      unfold AsmCore.Mem.isLazyFree at hlazy
      cases hc : m.cells base with
      | none => simp [hc] at hlazy
      | some cell =>
        rcases cell with ⟨mp, b⟩
        cases mp with
        | none => simp [hc] at hlazy
        | some pv =>
          rcases pv with ⟨p, v⟩
          simp [hc] at hlazy
          simp [VmMeta.readable, hlazy]
    rw [hpage]
    unfold AsmCore.Mem.allMetaReadable
    rw [hmr]; rfl
  have hbaseRw : m.perm base = some Perm.rw := by
    rw [hpage] at hallRw
    unfold AsmCore.Mem.allPerm at hallRw
    exact beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hallRw).1
  have hnotRx : m.allPerm (· == some Perm.rx) base PAGE_SIZE = false := by
    rw [hpage]; unfold AsmCore.Mem.allPerm; rw [hbaseRw]; rfl
  have hnotCanMap : m.canMap base PAGE_SIZE = false := by
    rw [hpage]; unfold AsmCore.Mem.canMap AsmCore.Mem.allPerm; rw [hbaseRw]; rfl
  have hallMapped : m.allPerm (·.mapped) base PAGE_SIZE = true := by
    have haux : ∀ (a : BitVec 64) (n : Nat),
        m.allPerm (· == some Perm.rw) a n = true → m.allPerm (·.mapped) a n = true := by
      intro a n; induction n generalizing a with
      | zero => intro _; rfl
      | succ k ih =>
        simp only [AsmCore.Mem.allPerm, Bool.and_eq_true, beq_iff_eq]
        rintro ⟨h1, h2⟩
        exact ⟨by rw [h1]; rfl, ih _ h2⟩
    exact haux base PAGE_SIZE hallRw
  have huntag : Arm64.untaggedAddr base = base := by
    dsimp only [Arm64.untaggedAddr]
    have hlt48 : base.toNat < 2 ^ 48 := by
      have : USER_VA_LIMIT = 2 ^ 48 := rfl; omega
    have hbit55 : base.getLsbD 55 = false := by
      rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      have : base.toNat / 2 ^ 55 = 0 := Nat.div_eq_of_lt (by omega)
      simp [this]
    simp only [hbit55, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    have hmask : (0x00ffffffffffffff#64 : BitVec 64).toNat = 2 ^ 56 - 1 := by decide
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have hlenPos : (BitVec.ofNat 64 PAGE_SIZE).toNat = PAGE_SIZE := by decide
  have halignUp : AsmCore.pageAlignUp PAGE_SIZE = PAGE_SIZE := by decide
  have hvalim : (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT := by decide
  have hc1 : (MMAP_PROT_RX != MMAP_PROT_NONE && MMAP_PROT_RX != MMAP_PROT_READ &&
      MMAP_PROT_RX != MMAP_PROT_RW && MMAP_PROT_RX != MMAP_PROT_RX) = false := by decide
  have hc2 : (base.toNat % PAGE_SIZE != 0) = false := by simp [hpg]
  have hc3 : (PAGE_SIZE == 0) = false := by decide
  have hc4 : (!decide (PAGE_SIZE ≤ 2 ^ 64 - PAGE_SIZE) ||
      !decide (base.toNat + PAGE_SIZE < 2 ^ 64)) = false := by
    have : USER_VA_LIMIT = 2 ^ 48 := rfl
    have h1 : PAGE_SIZE ≤ 2 ^ 64 - PAGE_SIZE := by decide
    have h2 : base.toNat + PAGE_SIZE < 2 ^ 64 := by omega
    simp [h1, h2]
  have hc5 : (!decide (base.toNat + PAGE_SIZE ≤ USER_VA_LIMIT)) = false := by simp [hlim]
  have hc6 : (MMAP_PROT_RX == MMAP_PROT_RX) = true := by decide
  unfold AsmCore.execMprotect AsmCore.execMprotectMapped
  dsimp only [args]
  rw [huntag, hlenPos, halignUp, hvalim]
  simp only [hc1, hc2, hc3, hc4, hc5, hc6, hnotRx, hallMapped, hallRw, hnotRead, hnoStack,
    Bool.false_eq_true, Bool.not_false, ↓reduceIte]

/-! ## 5. Scoped `Specs.Dsl.CodeIcacheSynced` Permits Unrelated Dirty JIT Pages -/

/-- Scoping subroutine entry I-cache coherency via `Specs.Dsl.CodeIcacheSynced` allows calling a
    static subroutine loaded at `[staticBase, staticBase + code.length)` even immediately after
    `mprotect(RW → RX)` marks an unrelated JIT page `[jitBase, jitBase + PAGE_SIZE)` as `.dirty`
    (before `DC CVAU`/`IC IVAU`/`ISB`). -/
theorem codeIcacheSynced_allows_disjoint_dirty_jit_page
    (s : State) (staticBase jitBase : BitVec 64) (code : List (BitVec 8))
    (hcode_len : code.length ≤ 2 ^ 64)
    (hsync : ∀ a, (a - staticBase).toNat < code.length → s.icache a = .synced)
    (hdisj : ∀ a, (a - staticBase).toNat < code.length → PAGE_SIZE ≤ (a - jitBase).toNat) :
    Specs.Dsl.CodeIcacheSynced (Specs.Dsl.CodeBytesLoaded staticBase code)
      (s.dirtyIcacheRange jitBase PAGE_SIZE).icache := by
  intro a hall
  let mCode : Memory :=
    { cells := fun b =>
        if h : (b - staticBase).toNat < code.length then
          some (some (Perm.rx, {}), code[(b - staticBase).toNat]'h)
        else
          none }
  have hmCode : Specs.Dsl.CodeBytesLoaded staticBase code mCode := by
    intro i hi
    have hsub : (staticBase + BitVec.ofNat 64 i - staticBase).toNat = i := by
      have : staticBase + BitVec.ofNat 64 i - staticBase = BitVec.ofNat 64 i := by bv_omega
      rw [this, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi hcode_len)
    have hlt : (staticBase + BitVec.ofNat 64 i - staticBase).toNat < code.length := by
      rw [hsub]; exact hi
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [Mem.perm, mCode]; rw [dite_eq_left_of_eq_true (eq_true hlt)]
    · dsimp only [Mem.isLazyFree, mCode]; rw [dite_eq_left_of_eq_true (eq_true hlt)]
    · dsimp only [Mem.read8, mCode]; rw [dite_eq_left_of_eq_true (eq_true hlt)]; simp [hsub]
  have hfrz := hall mCode hmCode
  have hin : (a - staticBase).toNat < code.length := by
    cases Nat.lt_or_ge (a - staticBase).toNat code.length with
    | inl h => exact h
    | inr h =>
      have hnot : ¬ ((a - staticBase).toNat < code.length) := Nat.not_lt.mpr h
      dsimp only [Mem.perm, mCode] at hfrz
      rw [dite_eq_right_of_eq_false (eq_false hnot)] at hfrz
      cases hfrz
  have hout : ¬ ((a - jitBase).toNat < PAGE_SIZE) := Nat.not_lt.mpr (hdisj a hin)
  simp only [CpuState.dirtyIcacheRange, ite_eq_right_iff, hsync a hin]
  intro h; exact absurd h hout

end AtomSep.Testing.WxJit
