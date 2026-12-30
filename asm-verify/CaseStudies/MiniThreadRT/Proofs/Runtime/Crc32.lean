/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Proofs.Runtime.PureHelpers
public import CaseStudies.MiniThreadRT.Proofs.Pure.Models
public import ProofLib.Arm64.Concurrent.Lib.ElfBridge
public import ProofLib.Arm64.Concurrent.Lib.SpinLock
public import ProofLib.Arm64.Concurrent.Lib.Steps

import ProofLib.Arm64.Concurrent.Lib.Ipm
import Iris.BI.DerivedLaws

/-!
# Placement-Generic `MtWpUnified` Specification of `mt_crc32_update`

Proves `mt_crc32_update_spec_w32` (arbitrary upper 32 bits of `x0`) and `mt_crc32_update_spec`
(`rb.x0 = crc.zeroExtend 64`) over arbitrary `dq : DFrac` (`ptsToBytes buf dq bs`), zero stack
usage, zero memory writes, and zero `exclMonAt` tokens.
-/

set_option autoImplicit false
set_option maxRecDepth 200000
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Runtime

open Arm64 Arm64.Process AsmCore AsmCore.Process
open AtomSep (MachineRegs subPState)
open AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open CaseStudies.MiniThreadRT.Proofs.Pure
open Iris Iris.BI

/-! ## 1. Bitvector & Stepping Helpers -/

private theorem mod4_add {pc off : BitVec 64}
    (h1 : pc.toNat % 4 = 0) (h2 : off.toNat % 4 = 0) :
    (pc + off).toNat % 4 = 0 := by
  rw [BitVec.toNat_add]; omega

private theorem step_pure {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {fnPc pc pc' : BitVec 64}
    {i : Nat} {w : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hget : mtCrc32UpdateWords[i]? = some w)
    (haddr : pc = fnPc + BitVec.ofNat 64 (4 * i))
    (hdec : Arm64.decode w = some inst)
    (hpure : isPureRegInstr inst = true)
    (heval : AtomSep.evalPureInstr? pc inst rb = some (pc', rb')) :
    iprop(codeWords (Extra := Extra) fnPc mtCrc32UpdateWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      (regsOwnAt tid rb' -∗ wpStop prog stop tid E pc')) ⊢
      wpStop prog stop tid E pc := by
  have hev : evalPureWord? pc w rb = some (pc', rb') := by
    simp [evalPureWord?, hdec, hpure, heval]
  rw [← wpModeStop_div]
  refine wpModeStop_step_run (m := .div)
    (R := iprop(regsOwnAt tid rb' -∗ wpModeStop .div prog stop tid E pc'))
    (wpOneStep_evalPureWord halign hev) ?_ ?_
  · mt_start as ⟨#hCode, ⟨#hErased, ⟨hRegs, hK⟩⟩⟩
    mt_splitr [hK]
    · mt_splitl []
      · mt_apply (codeWords_lookup i hget haddr); mt_exact hCode
      · mt_frame
    · mt_exact hK
  · exact wand_elim_right

private theorem step_ldrb {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {fnPc pc ea : BitVec 64}
    {i : Nat} {w : BitVec 32} {b : BitVec 8} {rn rm rt : Reg} {dq : DFrac} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hget : mtCrc32UpdateWords[i]? = some w)
    (haddr : pc = fnPc + BitVec.ofNat 64 (4 * i))
    (hdec : Arm64.decode w = some (.ldr .W32 .W8 false rt (.RegOffset rn rm .UXTX 0)))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn + rb.readReg64 rm = ea) :
    iprop(codeWords (Extra := Extra) fnPc mtCrc32UpdateWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      ptsToBytes ea dq [b] ∗
      (regsOwnAt tid (rb.writeReg .W32 rt (b.zeroExtend 64)) -∗
       ptsToBytes ea dq [b] -∗ wpStop prog stop tid E (pc + 4#64))) ⊢
      wpStop prog stop tid E pc := by
  rw [← wpModeStop_div]
  refine wpModeStop_step_run (m := .div)
    (R := iprop(regsOwnAt tid (rb.writeReg .W32 rt (b.zeroExtend 64)) -∗
      ptsToBytes ea dq [b] -∗ wpModeStop .div prog stop tid E (pc + 4#64)))
    (wpOneStep_ldrb_regOff (b := b) (dq := dq) halign hdec hrn hea) ?_ ?_
  · mt_start as ⟨#hCode, ⟨#hErased, ⟨hRegs, ⟨hB, hK⟩⟩⟩⟩
    mt_splitr [hK]
    · mt_splitl []
      · mt_apply (codeWords_lookup i hget haddr); mt_exact hCode
      · mt_frame
    · mt_exact hK
  · mt_start as ⟨⟨hRegs, hB⟩, hK⟩
    mt_specialize hK with hRegs hB; mt_exact hK

private theorem apply_pure_k1 {Extra : Nat → Iris.GFunctor}
    {P : Prop} {A Q : MtIPropFor Extra} (hp : P) :
    iprop((⌜P⌝ -∗ A -∗ Q) ∗ A) ⊢ Q := by
  have h1 : iprop(⌜P⌝ -∗ A -∗ Q) ⊢ iprop(A -∗ Q) :=
    emp_sep.mpr.trans ((sep_mono (pure_intro hp) .rfl).trans wand_elim_right)
  exact (sep_mono h1 .rfl).trans wand_elim_left

private theorem apply_pure_k2 {Extra : Nat → Iris.GFunctor}
    {P : Prop} {A B Q : MtIPropFor Extra} (hp : P) :
    iprop((⌜P⌝ -∗ A -∗ B -∗ Q) ∗ A ∗ B) ⊢ Q := by
  have h1 : iprop(⌜P⌝ -∗ A -∗ B -∗ Q) ⊢ iprop(A -∗ B -∗ Q) :=
    emp_sep.mpr.trans ((sep_mono (pure_intro hp) .rfl).trans wand_elim_right)
  exact (sep_mono h1 .rfl).trans (sep_assoc.mpr.trans ((sep_mono wand_elim_left .rfl).trans wand_elim_left))

private theorem evalBitfield_sbfx_lsb (dst : BitVec 64) (c : BitVec 32) :
    Arm64.evalBitfield .W32 .SBFM dst (c.zeroExtend 64) 0 0 =
      (0#32 - (c &&& 1#32)).zeroExtend 64 := by
  have hsrc : ((c.zeroExtend 64).truncate 32).zeroExtend 64 = c.zeroExtend 64 := by bv_omega
  have hmod : (c &&& 1#32).toNat = c.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
  have hmod64 : ((c.zeroExtend 64) &&& 1#64).toNat = c.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth]
    have : c.toNat < 2 ^ 64 := Nat.lt_trans c.isLt (by decide)
    rw [Nat.mod_eq_of_lt this]
  have hbit : (c.zeroExtend 64).getLsbD 0 = (c.toNat % 2 == 1) := by
    rw [BitVec.getLsbD, BitVec.toNat_setWidth]
    have : c.toNat < 2 ^ 64 := Nat.lt_trans c.isLt (by decide)
    rw [Nat.mod_eq_of_lt this, Nat.testBit_zero]
    cases Nat.mod_two_eq_zero_or_one c.toNat with
    | inl h => simp [h]
    | inr h => simp [h]
  unfold Arm64.evalBitfield
  simp only [hsrc]
  rcases Nat.mod_two_eq_zero_or_one c.toNat with h0 | h1
  · have hc32 : c &&& 1#32 = 0#32 := BitVec.eq_of_toNat_eq (by simpa [hmod] using h0)
    have hc64 : (c.zeroExtend 64) &&& 1#64 = 0#64 := BitVec.eq_of_toNat_eq (by simpa [hmod64] using h0)
    have hb : (c.zeroExtend 64).getLsbD 0 = false := by rw [hbit, h0]; rfl
    have hsh : (c.zeroExtend 64) >>> 0 = c.zeroExtend 64 := by bv_omega
    have hmask1 : BitVec.ofNat 64 (Nat.shiftLeft 1 (0 % 32 - 0 % 32 + 1) - 1) = 1#64 := by decide
    rw [hc32, hb, hsh, hmask1, hc64]; rfl
  · have hc32 : c &&& 1#32 = 1#32 := BitVec.eq_of_toNat_eq (by simpa [hmod] using h1)
    have hc64 : (c.zeroExtend 64) &&& 1#64 = 1#64 := BitVec.eq_of_toNat_eq (by simpa [hmod64] using h1)
    have hb : (c.zeroExtend 64).getLsbD 0 = true := by rw [hbit, h1]; rfl
    have hsh : (c.zeroExtend 64) >>> 0 = c.zeroExtend 64 := by bv_omega
    have hmask1 : BitVec.ofNat 64 (Nat.shiftLeft 1 (0 % 32 - 0 % 32 + 1) - 1) = 1#64 := by decide
    rw [hc32, hb, hsh, hmask1, hc64]; rfl

private theorem repeat_succ_apply {α : Type} (f : α → α) (k : Nat) (x : α) :
    Nat.repeat f (k + 1) x = Nat.repeat f k (f x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    change f (Nat.repeat f (k + 1) x) = f (Nat.repeat f k (f x))
    rw [ih]

/-! ## 2. Inner 8-Bit Loop (`+0x20 .. +0x30`) -/

private theorem crc32_inner_loop {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {fnPc : BitVec 64}
    (halign : fnPc.toNat % 4 = 0) :
    ∀ (k : Nat) (c : BitVec 32) (rb : MachineRegs),
      1 ≤ k → k ≤ 8 →
      rb.x8 = c.zeroExtend 64 →
      rb.x10 = 0xedb88320#64 →
      rb.x11 = BitVec.ofNat 64 k →
      iprop(codeWords (Extra := Extra) fnPc mtCrc32UpdateWords ∗ erasedTrace ∗
            regsOwnAt tid rb ∗
            (∀ rb' : MachineRegs,
              ⌜rb'.x8 = (Nat.repeat crc32StepBit k c).zeroExtend 64 ∧
               rb'.x10 = 0xedb88320#64 ∧
               rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.x9 = rb.x9 ∧
               PreservesCalleeRegs rb rb'⌝ -∗
              regsOwnAt tid rb' -∗
              wpStop prog stop tid E (fnPc + 0x34#64))) ⊢
        wpStop prog stop tid E (fnPc + 0x20#64) := by
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ k ih =>
    intro c rb _ hk8 hx8 hx10 hx11
    mt_start as ⟨#hCode, ⟨#hErased, ⟨hRegs, hK⟩⟩⟩
    -- +20: sbfx w12, w8, #0, #1
    have hdec8 : Arm64.decode 0x1300010c#32 = some (.bitfield .W32 .SBFM (.gpr 12#5) (.gpr 8#5) 0 0) := by decide
    let mask : BitVec 32 := 0#32 - (c &&& 1#32)
    let r8 : MachineRegs := { rb with x12 := mask.zeroExtend 64 }
    have heval8 : AtomSep.evalPureInstr? (fnPc + 0x20#64)
        (.bitfield .W32 .SBFM (.gpr 12#5) (.gpr 8#5) 0 0) rb = some (fnPc + 0x24#64, r8) := by
      have hpc : fnPc + 0x20#64 + 4#64 = fnPc + 0x24#64 := by bv_omega
      have hread8 : rb.readReg .W32 (.gpr 8#5) = c.zeroExtend 64 := by
        change (rb.x8.truncate 32).zeroExtend 64 = c.zeroExtend 64; rw [hx8]; bv_omega
      have hbf := evalBitfield_sbfx_lsb (rb.readReg .W32 (.gpr 12#5)) c
      change some (fnPc + 0x20#64 + 4#64,
        rb.writeReg .W32 (.gpr 12#5) (Arm64.evalBitfield .W32 .SBFM
          (rb.readReg .W32 (.gpr 12#5)) (rb.readReg .W32 (.gpr 8#5)) 0 0)) =
        some (fnPc + 0x24#64, r8)
      rw [hpc, hread8, hbf]
      change some (_, { rb with x12 := ((mask.zeroExtend 64).truncate 32).zeroExtend 64 }) =
        some (_, { rb with x12 := mask.zeroExtend 64 })
      have : ((mask.zeroExtend 64).truncate 32).zeroExtend 64 = mask.zeroExtend 64 := by bv_omega
      rw [this]
    mt_apply (step_pure (fnPc := fnPc) (i := 8) (mod4_add halign (by decide)) rfl rfl hdec8 rfl heval8)
    mt_frame; mt_intro hRegs
    -- +24: subs w11, w11, #1
    have hdec9 : Arm64.decode 0x7100056b#32 = some (.addSubImm .W32 .SUBS (.gpr 11#5) (.gpr 11#5) 1#12 false) := by decide
    let ps9 : PState := subPState (BitVec.ofNat 32 (k + 1)) 1#32
    let r9 : MachineRegs := { r8 with x11 := BitVec.ofNat 64 k, pstate := ps9 }
    have heval9 : AtomSep.evalPureInstr? (fnPc + 0x24#64)
        (.addSubImm .W32 .SUBS (.gpr 11#5) (.gpr 11#5) 1#12 false) r8 = some (fnPc + 0x28#64, r9) := by
      have hpc : fnPc + 0x24#64 + 4#64 = fnPc + 0x28#64 := by bv_omega
      have h11 : ((r8.x11.truncate 32).zeroExtend 64).truncate 32 = BitVec.ofNat 32 (k + 1) := by
        change ((rb.x11.truncate 32).zeroExtend 64).truncate 32 = _; rw [hx11]; bv_omega
      have hsub : BitVec.ofNat 32 (k + 1) - 1#32 = BitVec.ofNat 32 k := by bv_omega
      have hze : (((BitVec.ofNat 32 k).zeroExtend 64).truncate 32).zeroExtend 64 = BitVec.ofNat 64 k := by bv_omega
      change some (fnPc + 0x24#64 + 4#64,
        { r8 with x11 := ((((r8.x11.truncate 32).zeroExtend 64).truncate 32 - 1#32).zeroExtend 64 |>.truncate 32).zeroExtend 64,
                  pstate := subPState (((r8.x11.truncate 32).zeroExtend 64).truncate 32) 1#32 }) =
        some (fnPc + 0x28#64, r9)
      rw [hpc, h11, hsub, hze]
    mt_apply (step_pure (fnPc := fnPc) (i := 9) (mod4_add halign (by decide)) rfl rfl hdec9 rfl heval9)
    mt_frame; mt_intro hRegs
    -- +28: and w12, w12, w10
    have hdec10 : Arm64.decode 0x0a0a018c#32 = some (.logicalShift .W32 .AND (.gpr 12#5) (.gpr 12#5) (.gpr 10#5) .LSL 0) := by decide
    let r10 : MachineRegs := { r9 with x12 := (mask &&& 0xedb88320#32).zeroExtend 64 }
    have heval10 : AtomSep.evalPureInstr? (fnPc + 0x28#64)
        (.logicalShift .W32 .AND (.gpr 12#5) (.gpr 12#5) (.gpr 10#5) .LSL 0) r9 =
        some (fnPc + 0x2c#64, r10) := by
      have hpc : fnPc + 0x28#64 + 4#64 = fnPc + 0x2c#64 := by bv_omega
      change some (fnPc + 0x28#64 + 4#64, { r9 with x12 := _ }) = some (fnPc + 0x2c#64, { r9 with x12 := _ })
      rw [hpc]; congr 3
      dsimp only [AtomSep.evalLogicalPure, Arm64.shiftVal, Arm64.shift32, MachineRegs.readReg,
        MachineRegs.readReg32, MachineRegs.readReg64, MachineRegs.readGpr, r9, r8]
      rw [hx10]
      apply BitVec.eq_of_getLsbD_eq; intro i
      simp [BitVec.zeroExtend, BitVec.truncate]
    mt_apply (step_pure (fnPc := fnPc) (i := 10) (mod4_add halign (by decide)) rfl rfl hdec10 rfl heval10)
    mt_frame; mt_intro hRegs
    -- +2c: eor w8, w12, w8, lsr #1
    have hdec11 : Arm64.decode 0x4a480588#32 = some (.logicalShift .W32 .EOR (.gpr 8#5) (.gpr 12#5) (.gpr 8#5) .LSR 1) := by decide
    let r11 : MachineRegs := { r10 with x8 := (crc32StepBit c).zeroExtend 64 }
    have heval11 : AtomSep.evalPureInstr? (fnPc + 0x2c#64)
        (.logicalShift .W32 .EOR (.gpr 8#5) (.gpr 12#5) (.gpr 8#5) .LSR 1) r10 =
        some (fnPc + 0x30#64, r11) := by
      have hpc : fnPc + 0x2c#64 + 4#64 = fnPc + 0x30#64 := by bv_omega
      change some (fnPc + 0x2c#64 + 4#64, { r10 with x8 := _ }) = some (fnPc + 0x30#64, { r10 with x8 := _ })
      rw [hpc]; congr 3
      dsimp only [AtomSep.evalLogicalPure, Arm64.shiftVal, Arm64.shift32, MachineRegs.readReg,
        MachineRegs.readReg32, MachineRegs.readReg64, MachineRegs.readGpr, r10, r9, r8]
      rw [hx8]
      have hstep : (mask &&& 0xedb88320#32) ^^^ (c >>> 1) = crc32StepBit c := by
        unfold crc32StepBit; dsimp only [mask]; rw [BitVec.and_comm, BitVec.xor_comm]
      rw [← hstep]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h32 : i < 32
      · by_cases h31 : i < 31
        · simp [BitVec.zeroExtend, BitVec.truncate, h32, hi,
            show 1 + i < 32 by omega, show 1 + i < 64 by omega]
        · have hi31 : i = 31 := by omega
          subst hi31
          simp [BitVec.zeroExtend, BitVec.truncate]
      · have hge : 32 ≤ 1 + i := by omega
        have hc0 : c.getLsbD (1 + i) = false := by
          rw [BitVec.getLsbD]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le c.isLt (Nat.pow_le_pow_right (by omega) hge))
        simp [BitVec.zeroExtend, BitVec.truncate, h32, hc0]
    mt_apply (step_pure (fnPc := fnPc) (i := 11) (mod4_add halign (by decide)) rfl rfl hdec11 rfl heval11)
    mt_frame; mt_intro hRegs
    -- +30: b.ne 0x20
    have hdec12 : Arm64.decode 0x54ffff81#32 = some (.bCond .NE 0xfffffffffffffff0#64) := by decide
    cases k with
    | zero =>
      have hcond : ConditionHolds .NE r11.pstate = false := by
        change ConditionHolds .NE (subPState 1#32 1#32) = false; simp
      have heval12 : AtomSep.evalPureInstr? (fnPc + 0x30#64) (.bCond .NE 0xfffffffffffffff0#64) r11 =
          some (fnPc + 0x34#64, r11) := by
        have hpc : fnPc + 0x30#64 + 4#64 = fnPc + 0x34#64 := by bv_omega
        simp [AtomSep.evalPureInstr?, hcond, hpc]
      mt_apply (step_pure (fnPc := fnPc) (i := 12) (mod4_add halign (by decide)) rfl rfl hdec12 rfl heval12)
      mt_frame; mt_intro hRegs
      mt_specialize hK with %r11
      have hPost : r11.x8 = (Nat.repeat crc32StepBit 1 c).zeroExtend 64 ∧
          r11.x10 = 0xedb88320#64 ∧ r11.x1 = rb.x1 ∧ r11.x2 = rb.x2 ∧ r11.x9 = rb.x9 ∧
          PreservesCalleeRegs rb r11 :=
        ⟨rfl, hx10, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      mt_apply (apply_pure_k1 hPost)
      mt_frame
    | succ k' =>
      have hcond : ConditionHolds .NE r11.pstate = true := by
        change ConditionHolds .NE (subPState (BitVec.ofNat 32 (k' + 2)) 1#32) = true
        simp only [AtomSep.conditionHolds_NE_subPState, bne_iff_ne, ne_eq]
        intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this; omega
      have heval12 : AtomSep.evalPureInstr? (fnPc + 0x30#64) (.bCond .NE 0xfffffffffffffff0#64) r11 =
          some (fnPc + 0x20#64, r11) := by
        have hpc : fnPc + 0x30#64 + 0xfffffffffffffff0#64 = fnPc + 0x20#64 := by bv_omega
        simp [AtomSep.evalPureInstr?, hcond, hpc]
      mt_apply (step_pure (fnPc := fnPc) (i := 12) (mod4_add halign (by decide)) rfl rfl hdec12 rfl heval12)
      mt_frame; mt_intro hRegs
      mt_apply (ih (crc32StepBit c) r11 (by omega) (by omega) rfl hx10 rfl)
      mt_frame; mt_intro %rb' %hpost hRegs'
      mt_specialize hK with %rb'
      have hPost : rb'.x8 = (Nat.repeat crc32StepBit (k' + 2) c).zeroExtend 64 ∧
          rb'.x10 = 0xedb88320#64 ∧ rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.x9 = rb.x9 ∧
          PreservesCalleeRegs rb rb' := by
        refine ⟨?_, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1, hpost.2.2.2.2.1,
          PreservesCalleeRegs.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            hpost.2.2.2.2.2⟩
        rw [repeat_succ_apply]; exact hpost.1
      mt_apply (apply_pure_k1 hPost)
      mt_frame

/-! ## 3. Outer Byte Loop (`+0x14 .. +0x3c`) -/

private theorem crc32_outer_loop {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {fnPc buf : BitVec 64} {dq : DFrac}
    (halign : fnPc.toNat % 4 = 0) :
    ∀ (rem : List (BitVec 8)) (prefLen : Nat) (acc : BitVec 32) (rb : MachineRegs),
      rem ≠ [] →
      prefLen + rem.length < 2 ^ 64 →
      rb.x1 = buf →
      rb.x2 = BitVec.ofNat 64 (prefLen + rem.length) →
      rb.x8 = acc.zeroExtend 64 →
      rb.x9 = BitVec.ofNat 64 prefLen →
      rb.x10 = 0xedb88320#64 →
      iprop(codeWords (Extra := Extra) fnPc mtCrc32UpdateWords ∗ erasedTrace ∗
            regsOwnAt tid rb ∗ ptsToBytes (buf + BitVec.ofNat 64 prefLen) dq rem ∗
            (∀ rb' : MachineRegs,
              ⌜rb'.x8 = (rem.foldl crc32StepByte acc).zeroExtend 64 ∧
               PreservesCalleeRegs rb rb'⌝ -∗
              regsOwnAt tid rb' -∗
              ptsToBytes (buf + BitVec.ofNat 64 prefLen) dq rem -∗
              wpStop prog stop tid E (fnPc + 0x40#64))) ⊢
        wpStop prog stop tid E (fnPc + 0x14#64) := by
  intro rem
  induction rem with
  | nil => intro _ _ _ hne; exact False.elim (hne rfl)
  | cons b rest ih =>
    intro prefLen acc rb _ hbound hx1 hx2 hx8 hx9 hx10
    have hsplit_buf : ptsToBytes (Extra := Extra) (buf + BitVec.ofNat 64 prefLen) dq (b :: rest) =
        iprop(ptsToBytes (buf + BitVec.ofNat 64 prefLen) dq [b] ∗
              ptsToBytes (buf + BitVec.ofNat 64 (prefLen + 1)) dq rest) := by
      have h := ptsToBytes_append (Extra := Extra) (buf + BitVec.ofNat 64 prefLen) dq [b] rest
        (by simp at hbound ⊢; omega)
      have haddr : buf + BitVec.ofNat 64 prefLen + 1#64 = buf + BitVec.ofNat 64 (prefLen + 1) := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      simpa [haddr] using h
    rw [hsplit_buf]
    mt_start as ⟨#hCode, ⟨#hErased, ⟨hRegs, ⟨⟨hB, hRest⟩, hK⟩⟩⟩⟩
    -- +14: ldrb w11, [x1, x9]
    have hdec5 : Arm64.decode 0x3869682b#32 =
        some (.ldr .W32 .W8 false (.gpr 11#5) (.RegOffset (.gpr 1#5) (.gpr 9#5) .UXTX 0)) := by decide
    mt_apply (step_ldrb (fnPc := fnPc) (i := 5) (ea := buf + BitVec.ofNat 64 prefLen)
      (dq := dq) (b := b) (rb := rb)
      (mod4_add halign (by decide)) rfl rfl hdec5 (by decide)
      (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx1, hx9]))
    mt_frame; mt_intro hRegs hB
    let r5 : MachineRegs := rb.writeReg .W32 (.gpr 11#5) (b.zeroExtend 64)
    have hr5_eq : r5 = { rb with x11 := b.zeroExtend 64 } := by
      change { rb with x11 := ((b.zeroExtend 64).truncate 32).zeroExtend 64 } =
        { rb with x11 := b.zeroExtend 64 }
      have : ((b.zeroExtend 64).truncate 32).zeroExtend 64 = b.zeroExtend 64 := by bv_omega
      rw [this]
    -- +18: eor w8, w8, w11
    have hdec6 : Arm64.decode 0x4a0b0108#32 =
        some (.logicalShift .W32 .EOR (.gpr 8#5) (.gpr 8#5) (.gpr 11#5) .LSL 0) := by decide
    let r6 : MachineRegs := { rb with x11 := b.zeroExtend 64, x8 := (acc ^^^ b.zeroExtend 32).zeroExtend 64 }
    have heval6 : AtomSep.evalPureInstr? (fnPc + 0x18#64)
        (.logicalShift .W32 .EOR (.gpr 8#5) (.gpr 8#5) (.gpr 11#5) .LSL 0) r5 =
        some (fnPc + 0x1c#64, r6) := by
      have hpc : fnPc + 0x18#64 + 4#64 = fnPc + 0x1c#64 := by bv_omega
      rw [hr5_eq]
      change some (fnPc + 0x18#64 + 4#64, { rb with x11 := b.zeroExtend 64, x8 := _ }) =
        some (fnPc + 0x1c#64, { rb with x11 := b.zeroExtend 64, x8 := _ })
      rw [hpc]; congr 3
      dsimp only [AtomSep.evalLogicalPure, Arm64.shiftVal, Arm64.shift32, MachineRegs.readReg,
        MachineRegs.readReg32, MachineRegs.readReg64, MachineRegs.readGpr]
      rw [hx8]
      apply BitVec.eq_of_getLsbD_eq; intro i
      simp [BitVec.zeroExtend, BitVec.truncate]
    rw [show fnPc + 0x14#64 + 4#64 = fnPc + 0x18#64 by bv_omega]
    mt_apply (step_pure (fnPc := fnPc) (i := 6) (mod4_add halign (by decide)) rfl rfl hdec6 rfl heval6)
    mt_frame; mt_intro hRegs
    -- +1c: mov w11, #8
    have hdec7 : Arm64.decode 0x5280010b#32 = some (.moveWide .W32 .MOVZ (.gpr 11#5) 8#16 0) := by decide
    let r7 : MachineRegs := { r6 with x11 := 8#64 }
    have heval7 : AtomSep.evalPureInstr? (fnPc + 0x1c#64)
        (.moveWide .W32 .MOVZ (.gpr 11#5) 8#16 0) r6 = some (fnPc + 0x20#64, r7) := by
      have hpc : fnPc + 0x1c#64 + 4#64 = fnPc + 0x20#64 := by bv_omega
      change some (fnPc + 0x1c#64 + 4#64, r7) = some (fnPc + 0x20#64, r7)
      rw [hpc]
    mt_apply (step_pure (fnPc := fnPc) (i := 7) (mod4_add halign (by decide)) rfl rfl hdec7 rfl heval7)
    mt_frame; mt_intro hRegs
    -- +20..+30: inner 8-bit loop
    mt_apply (crc32_inner_loop halign 8 (acc ^^^ b.zeroExtend 32) r7 (by omega) (by omega)
      rfl hx10 rfl)
    mt_frame; mt_intro %rb1 %h1 hRegs1
    -- +34: add x9, x9, #1
    have hdec13 : Arm64.decode 0x91000529#32 =
        some (.addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 1#12 false) := by decide
    have hx9' : rb1.x9 + 1#64 = BitVec.ofNat 64 (prefLen + 1) := by
      rw [h1.2.2.2.2.1]; change rb.x9 + 1#64 = _; rw [hx9]; bv_omega
    let r13 : MachineRegs := { rb1 with x9 := BitVec.ofNat 64 (prefLen + 1) }
    have heval13 : AtomSep.evalPureInstr? (fnPc + 0x34#64)
        (.addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 1#12 false) rb1 = some (fnPc + 0x38#64, r13) := by
      have hpc : fnPc + 0x34#64 + 4#64 = fnPc + 0x38#64 := by bv_omega
      change some (fnPc + 0x34#64 + 4#64, { rb1 with x9 := rb1.x9 + 1#64 }) = some (fnPc + 0x38#64, r13)
      rw [hpc, hx9']
    mt_apply (step_pure (fnPc := fnPc) (i := 13) (mod4_add halign (by decide)) rfl rfl hdec13 rfl heval13)
    mt_frame; mt_intro hRegs2
    -- +38: cmp x9, x2
    have hdec14 : Arm64.decode 0xeb02013f#32 =
        some (.addSubShift .W64 .SUBS .xzr (.gpr 9#5) (.gpr 2#5) .LSL 0) := by decide
    let r14 : MachineRegs := { r13 with pstate := subPState (BitVec.ofNat 64 (prefLen + 1)) rb1.x2 }
    have heval14 : AtomSep.evalPureInstr? (fnPc + 0x38#64)
        (.addSubShift .W64 .SUBS .xzr (.gpr 9#5) (.gpr 2#5) .LSL 0) r13 =
        some (fnPc + 0x3c#64, r14) := by
      have hpc : fnPc + 0x38#64 + 4#64 = fnPc + 0x3c#64 := by bv_omega
      have hsh : rb1.x2 <<< 0 = rb1.x2 := by bv_omega
      change some (fnPc + 0x38#64 + 4#64, { r13 with pstate := subPState (BitVec.ofNat 64 (prefLen + 1)) (rb1.x2 <<< 0) }) =
        some (fnPc + 0x3c#64, r14)
      rw [hpc, hsh]
    mt_apply (step_pure (fnPc := fnPc) (i := 14) (mod4_add halign (by decide)) rfl rfl hdec14 rfl heval14)
    mt_frame; mt_intro hRegs3
    -- +3c: b.ne 0x14
    have hdec15 : Arm64.decode 0x54fffec1#32 = some (.bCond .NE 0xffffffffffffffd8#64) := by decide
    have hrb1_x2 : rb1.x2 = BitVec.ofNat 64 (prefLen + (rest.length + 1)) := by
      rw [h1.2.2.2.1]; exact hx2
    cases rest with
    | nil =>
      have hcond : ConditionHolds .NE r14.pstate = false := by
        change ConditionHolds .NE (subPState (BitVec.ofNat 64 (prefLen + 1)) rb1.x2) = false
        simp [hrb1_x2]
      have heval15 : AtomSep.evalPureInstr? (fnPc + 0x3c#64) (.bCond .NE 0xffffffffffffffd8#64) r14 =
          some (fnPc + 0x40#64, r14) := by
        have hpc : fnPc + 0x3c#64 + 4#64 = fnPc + 0x40#64 := by bv_omega
        simp [AtomSep.evalPureInstr?, hcond, hpc]
      mt_apply (step_pure (fnPc := fnPc) (i := 15) (mod4_add halign (by decide)) rfl rfl hdec15 rfl heval15)
      mt_frame; mt_intro hRegs4
      mt_specialize hK with %r14
      have hPost : r14.x8 = ([b].foldl crc32StepByte acc).zeroExtend 64 ∧
          PreservesCalleeRegs rb r14 := by
        refine ⟨by simpa [r14, r13, crc32StepByte] using h1.1, ?_⟩
        exact PreservesCalleeRegs.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          (PreservesCalleeRegs.trans h1.2.2.2.2.2
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      mt_apply (apply_pure_k2 hPost)
      mt_frame
    | cons b2 rest2 =>
      have hcond : ConditionHolds .NE r14.pstate = true := by
        change ConditionHolds .NE (subPState (BitVec.ofNat 64 (prefLen + 1)) rb1.x2) = true
        simp only [hrb1_x2, List.length_cons, AtomSep.conditionHolds_NE_subPState, bne_iff_ne, ne_eq]
        intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        have hlt1 : prefLen + 1 < 2 ^ 64 := by simp at hbound; omega
        have hlt2 : prefLen + (rest2.length + 2) < 2 ^ 64 := by simp at hbound; omega
        rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at this; omega
      have heval15 : AtomSep.evalPureInstr? (fnPc + 0x3c#64) (.bCond .NE 0xffffffffffffffd8#64) r14 =
          some (fnPc + 0x14#64, r14) := by
        have hpc : fnPc + 0x3c#64 + 0xffffffffffffffd8#64 = fnPc + 0x14#64 := by bv_omega
        simp [AtomSep.evalPureInstr?, hcond, hpc]
      mt_apply (step_pure (fnPc := fnPc) (i := 15) (mod4_add halign (by decide)) rfl rfl hdec15 rfl heval15)
      mt_frame; mt_intro hRegs4
      mt_apply (ih (prefLen + 1) (crc32StepByte acc b) r14 (by simp)
        (by simp at hbound ⊢; omega)
        (by change rb1.x1 = buf; rw [h1.2.2.1]; exact hx1)
        (by change rb1.x2 = _; rw [hrb1_x2]
            simp [show prefLen + 1 + (rest2.length + 1) = prefLen + (rest2.length + 2) by omega])
        (by change rb1.x8 = _; simpa [crc32StepByte] using h1.1)
        rfl h1.2.1)
      mt_frame; mt_intro %rbF %hF hRegsF hRestF
      mt_specialize hK with %rbF
      have hPost : rbF.x8 = ((b :: b2 :: rest2).foldl crc32StepByte acc).zeroExtend 64 ∧
          PreservesCalleeRegs rb rbF := by
        refine ⟨by simpa [List.foldl_cons] using hF.1, ?_⟩
        exact PreservesCalleeRegs.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          (PreservesCalleeRegs.trans h1.2.2.2.2.2
            (PreservesCalleeRegs.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hF.2))
      mt_apply (apply_pure_k2 hPost)
      mt_frame

/-! ## 4. Public `mt_crc32_update` Specifications -/

/-- Placement-generic `MtWpUnified` specification of `mt_crc32_update` accepting arbitrary upper
    32 bits in `rb.x0` (`rb.x0.truncate 32 = crc`) and arbitrary `dq : DFrac` (`ptsToBytes buf dq bs`).
    Preserves `PreservesCalleeRegs rb rb'`, returns `ptsToBytes buf dq bs` unchanged, and requires
    zero stack space and zero `exclMonAt` tokens. -/
public theorem mt_crc32_update_spec_w32 {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {fnPc buf : BitVec 64} {dq : DFrac}
    {crc : BitVec 32} {bs : List (BitVec 8)} {rb : MachineRegs}
    (halign : fnPc.toNat % 4 = 0)
    (hlen : bs.length < 2 ^ 64)
    (hx0 : rb.x0.truncate 32 = crc)
    (hx1 : rb.x1 = buf)
    (hx2 : rb.x2 = BitVec.ofNat 64 bs.length) :
    iprop(codeWords (Extra := Extra) fnPc mtCrc32UpdateWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ ptsToBytes buf dq bs ∗
          (∀ rb' : MachineRegs,
            ⌜rb'.x0.truncate 32 = crc32Update crc bs ∧
             (bs = [] → rb' = rb) ∧
             (bs ≠ [] → rb'.x0 = (crc32Update crc bs).zeroExtend 64) ∧
             PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ ptsToBytes buf dq bs -∗
            wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E fnPc := by
  have hdec0 : Arm64.decode 0xb4000222#32 = some (.cbz .W64 false (.gpr 2#5) 0x44#64) := by decide
  have hdec17 : Arm64.decode 0xd65f03c0#32 = some (.ret (.gpr 30#5)) := by decide
  cases bs with
  | nil =>
    mt_start as ⟨#hCode, ⟨#hErased, ⟨hRegs, ⟨hBuf, hK⟩⟩⟩⟩
    have heval0 : AtomSep.evalPureInstr? fnPc (.cbz .W64 false (.gpr 2#5) 0x44#64) rb =
        some (fnPc + 0x44#64, rb) := by
      simp [AtomSep.evalPureInstr?, hx2, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr]
    mt_apply (step_pure (fnPc := fnPc) (i := 0) halign rfl (by bv_omega) hdec0 rfl heval0)
    mt_frame; mt_intro hRegs
    have heval17 : AtomSep.evalPureInstr? (fnPc + 0x44#64) (.ret (.gpr 30#5)) rb =
        some (rb.x30, rb) := by
      simp [AtomSep.evalPureInstr?, MachineRegs.readReg64, MachineRegs.readGpr]
    mt_apply (step_pure (fnPc := fnPc) (i := 17) (mod4_add halign (by decide)) rfl rfl hdec17 rfl heval17)
    mt_frame; mt_intro hRegs
    mt_specialize hK with %rb
    have hPost : rb.x0.truncate 32 = crc32Update crc [] ∧
        (([] : List (BitVec 8)) = [] → rb = rb) ∧
        (([] : List (BitVec 8)) ≠ [] → rb.x0 = (crc32Update crc []).zeroExtend 64) ∧
        PreservesCalleeRegs rb rb :=
      ⟨by simpa [crc32Update_nil] using hx0, fun _ => rfl, fun h => False.elim (h rfl),
       PreservesCalleeRegs.refl rb⟩
    mt_apply (apply_pure_k2 hPost)
    mt_frame
  | cons b rest =>
    have hbuf0 : buf = buf + BitVec.ofNat 64 0 := by bv_omega
    rw [hbuf0]
    mt_start as ⟨#hCode, ⟨#hErased, ⟨hRegs, ⟨hBuf, hK⟩⟩⟩⟩
    have hnz : (BitVec.ofNat 64 (rest.length + 1) == 0#64) = false := by
      simp only [beq_eq_false_iff_ne]
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by simpa using hlen)] at this; omega
    have heval0 : AtomSep.evalPureInstr? fnPc (.cbz .W64 false (.gpr 2#5) 0x44#64) rb =
        some (fnPc + 4#64, rb) := by
      simp [AtomSep.evalPureInstr?, hx2, hnz, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr]
    mt_apply (step_pure (fnPc := fnPc) (i := 0) halign rfl (by bv_omega) hdec0 rfl heval0)
    mt_frame; mt_intro hRegs
    -- +04: mov w10, #0x8320
    have hdec1 : Arm64.decode 0x5290640a#32 = some (.moveWide .W32 .MOVZ (.gpr 10#5) 0x8320#16 0) := by decide
    let r1 : MachineRegs := { rb with x10 := 0x8320#64 }
    have heval1 : AtomSep.evalPureInstr? (fnPc + 4#64) (.moveWide .W32 .MOVZ (.gpr 10#5) 0x8320#16 0) rb =
        some (fnPc + 8#64, r1) := by
      have hpc : fnPc + 4#64 + 4#64 = fnPc + 8#64 := by bv_omega
      change some (fnPc + 4#64 + 4#64, r1) = some (fnPc + 8#64, r1)
      rw [hpc]
    mt_apply (step_pure (fnPc := fnPc) (i := 1) (mod4_add halign (by decide)) rfl rfl hdec1 rfl heval1)
    mt_frame; mt_intro hRegs
    -- +08: mov x9, xzr
    have hdec2 : Arm64.decode 0xaa1f03e9#32 = some (.logicalShift .W64 .ORR (.gpr 9#5) .xzr .xzr .LSL 0) := by decide
    let r2 : MachineRegs := { r1 with x9 := 0#64 }
    have heval2 : AtomSep.evalPureInstr? (fnPc + 8#64) (.logicalShift .W64 .ORR (.gpr 9#5) .xzr .xzr .LSL 0) r1 =
        some (fnPc + 0xc#64, r2) := by
      have hpc : fnPc + 8#64 + 4#64 = fnPc + 0xc#64 := by bv_omega
      change some (fnPc + 8#64 + 4#64, { r1 with x9 := 0#64 ||| (0#64 <<< 0) }) = some (fnPc + 0xc#64, r2)
      rw [hpc]; rfl
    mt_apply (step_pure (fnPc := fnPc) (i := 2) (mod4_add halign (by decide)) rfl rfl hdec2 rfl heval2)
    mt_frame; mt_intro hRegs
    -- +0c: mvn w8, w0
    have hdec3 : Arm64.decode 0x2a2003e8#32 = some (.logicalShift .W32 .ORN (.gpr 8#5) .xzr (.gpr 0#5) .LSL 0) := by decide
    let r3 : MachineRegs := { r2 with x8 := (~~~ crc).zeroExtend 64 }
    have heval3 : AtomSep.evalPureInstr? (fnPc + 0xc#64) (.logicalShift .W32 .ORN (.gpr 8#5) .xzr (.gpr 0#5) .LSL 0) r2 =
        some (fnPc + 0x10#64, r3) := by
      have hpc : fnPc + 0xc#64 + 4#64 = fnPc + 0x10#64 := by bv_omega
      change some (fnPc + 0xc#64 + 4#64, { r2 with x8 := _ }) = some (fnPc + 0x10#64, { r2 with x8 := _ })
      rw [hpc]; congr 3
      dsimp only [AtomSep.evalLogicalPure, Arm64.shiftVal, Arm64.shift32, MachineRegs.readReg,
        MachineRegs.readReg32, MachineRegs.readReg64, MachineRegs.readGpr, r2, r1]
      rw [← hx0]
      apply BitVec.eq_of_getLsbD_eq; intro i
      simp [BitVec.zeroExtend, BitVec.truncate]
    mt_apply (step_pure (fnPc := fnPc) (i := 3) (mod4_add halign (by decide)) rfl rfl hdec3 rfl heval3)
    mt_frame; mt_intro hRegs
    -- +10: movk w10, #0xedb8, lsl #16
    have hdec4 : Arm64.decode 0x72bdb70a#32 = some (.moveWide .W32 .MOVK (.gpr 10#5) 0xedb8#16 16) := by decide
    let r4 : MachineRegs := { r3 with x10 := 0xedb88320#64 }
    have heval4 : AtomSep.evalPureInstr? (fnPc + 0x10#64) (.moveWide .W32 .MOVK (.gpr 10#5) 0xedb8#16 16) r3 =
        some (fnPc + 0x14#64, r4) := by
      have hpc : fnPc + 0x10#64 + 4#64 = fnPc + 0x14#64 := by bv_omega
      change some (fnPc + 0x10#64 + 4#64, { r3 with x10 := _ }) = some (fnPc + 0x14#64, { r3 with x10 := _ })
      rw [hpc]; congr 3
      change BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0x8320#64) &&& ~~~(0xffff#64 <<< 16) |||
         BitVec.zeroExtend 64 0xedb8#16 <<< 16)) = 0xedb88320#64
      decide
    mt_apply (step_pure (fnPc := fnPc) (i := 4) (mod4_add halign (by decide)) rfl rfl hdec4 rfl heval4)
    mt_frame; mt_intro hRegs
    -- +14..+3c: outer loop
    mt_apply (crc32_outer_loop (buf := buf) (dq := dq) halign (b :: rest) 0 (~~~ crc) r4
      (by simp) (by simpa using hlen) hx1 (by simpa using hx2) rfl rfl rfl)
    mt_frame; mt_intro %rb1 %h1 hRegs1 hBuf1
    -- +40: mvn w0, w8
    have hdec16 : Arm64.decode 0x2a2803e0#32 = some (.logicalShift .W32 .ORN (.gpr 0#5) .xzr (.gpr 8#5) .LSL 0) := by decide
    let r16 : MachineRegs := { rb1 with x0 := (crc32Update crc (b :: rest)).zeroExtend 64 }
    have heval16 : AtomSep.evalPureInstr? (fnPc + 0x40#64) (.logicalShift .W32 .ORN (.gpr 0#5) .xzr (.gpr 8#5) .LSL 0) rb1 =
        some (fnPc + 0x44#64, r16) := by
      have hpc : fnPc + 0x40#64 + 4#64 = fnPc + 0x44#64 := by bv_omega
      change some (fnPc + 0x40#64 + 4#64, { rb1 with x0 := _ }) = some (fnPc + 0x44#64, { rb1 with x0 := _ })
      rw [hpc]; congr 3
      dsimp only [AtomSep.evalLogicalPure, Arm64.shiftVal, Arm64.shift32, MachineRegs.readReg,
        MachineRegs.readReg32, MachineRegs.readReg64, MachineRegs.readGpr]
      rw [h1.1]; unfold crc32Update
      apply BitVec.eq_of_getLsbD_eq; intro i
      simp [BitVec.zeroExtend, BitVec.truncate]
    mt_apply (step_pure (fnPc := fnPc) (i := 16) (mod4_add halign (by decide)) rfl rfl hdec16 rfl heval16)
    mt_frame; mt_intro hRegs2
    -- +44: ret
    have hx30 : rb1.x30 = rb.x30 := h1.2.x30_eq
    have heval17 : AtomSep.evalPureInstr? (fnPc + 0x44#64) (.ret (.gpr 30#5)) r16 =
        some (rb.x30, r16) := by
      simp [AtomSep.evalPureInstr?, r16, hx30, MachineRegs.readReg64, MachineRegs.readGpr]
    mt_apply (step_pure (fnPc := fnPc) (i := 17) (mod4_add halign (by decide)) rfl rfl hdec17 rfl heval17)
    mt_frame; mt_intro hRegs3
    mt_specialize hK with %r16
    have hPost : r16.x0.truncate 32 = crc32Update crc (b :: rest) ∧
        (b :: rest = [] → r16 = rb) ∧
        (b :: rest ≠ [] → r16.x0 = (crc32Update crc (b :: rest)).zeroExtend 64) ∧
        PreservesCalleeRegs rb r16 := by
      refine ⟨by change ((crc32Update crc (b :: rest)).zeroExtend 64).truncate 32 = _; bv_omega,
        fun h => False.elim (List.cons_ne_nil _ _ h), fun _ => rfl, ?_⟩
      exact PreservesCalleeRegs.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (PreservesCalleeRegs.trans h1.2
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    mt_apply (apply_pure_k2 hPost)
    mt_frame

/-- Placement-generic `MtWpUnified` (`wpStop Program.pureMem`) specification of `mt_crc32_update`
    with zero-extended `rb.x0 = crc.zeroExtend 64` and arbitrary `dq : DFrac`. Returns with
    `rb'.x0 = (crc32Update crc bs).zeroExtend 64`, `PreservesCalleeRegs rb rb'`, and `ptsToBytes buf dq bs`
    intact across any framed resources in the continuation. -/
public theorem mt_crc32_update_spec {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {fnPc buf : BitVec 64} {dq : DFrac}
    {crc : BitVec 32} {bs : List (BitVec 8)} {rb : MachineRegs}
    (halign : fnPc.toNat % 4 = 0)
    (hlen : bs.length < 2 ^ 64)
    (hx0 : rb.x0 = crc.zeroExtend 64)
    (hx1 : rb.x1 = buf)
    (hx2 : rb.x2 = BitVec.ofNat 64 bs.length) :
    iprop(codeWords (Extra := Extra) fnPc mtCrc32UpdateWords ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ ptsToBytes buf dq bs ∗
          (∀ rb' : MachineRegs,
            ⌜rb'.x0 = (crc32Update crc bs).zeroExtend 64 ∧
             PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ ptsToBytes buf dq bs -∗
            wpStop Program.pureMem stop tid E rb.x30)) ⊢
      wpStop Program.pureMem stop tid E fnPc := by
  mt_start as ⟨#hCode, ⟨#hErased, ⟨hRegs, ⟨hBuf, hK⟩⟩⟩⟩
  have hx0_tr : rb.x0.truncate 32 = crc := by rw [hx0]; bv_omega
  mt_apply (mt_crc32_update_spec_w32 (prog := Program.pureMem) (dq := dq) halign hlen hx0_tr hx1 hx2)
  mt_frame; mt_intro %rb' %hpost hRegs' hBuf'
  have hx0' : rb'.x0 = (crc32Update crc bs).zeroExtend 64 := by
    cases bs with
    | nil => rw [hpost.2.1 rfl, hx0, crc32Update_nil]
    | cons b rest => exact hpost.2.2.1 (by simp)
  mt_specialize hK with %rb'
  have hPost : rb'.x0 = (crc32Update crc bs).zeroExtend 64 ∧ PreservesCalleeRegs rb rb' :=
    ⟨hx0', hpost.2.2.2⟩
  mt_apply (apply_pure_k2 hPost)
  mt_frame

end CaseStudies.MiniThreadRT.Proofs.Runtime
