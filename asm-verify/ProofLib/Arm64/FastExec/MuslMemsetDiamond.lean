/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.FastExec.State

/-!
# AArch64 `DCZID_EL0` / ZVA+STP `memset` Reconvergent Diamond (`ProofLib.Arm64.FastExec.MuslMemsetDiamond`)

- **Layer / Role**: AArch64 fast partial-execution hardware-granule diamond merge
  (`ProofLibFastExecArm64`, `Role::Proof`).
- **Purpose & Key Exports**:
  1. **27-Instruction Window Verifier (`checkMuslMemsetZvaWindow`)**:
     Verifies the standard 27-instruction (`0x6c`-byte) `memset` `DCZID_EL0` / `DC ZVA` / `STP`
     tail starting at `mrs x5, DCZID_EL0` against `decCache` and `FastMem`, using explicit
     transparent pattern-matching predicates with zero opaque `BEq` instances.
  2. **Granule-Independent Diamond Step (`muslMemsetDiamondPostState`,
     `tryStepMuslMemsetZvaDiamond`)**:
     When `ps.cpuExact = false`, single-step partial execution fails closed at `mrs x5, DCZID_EL0`
     because `s.cpu.zvaGranule` is universally quantified over `.b64` and `.b128`. Whenever `v0 = 0`
     (concrete), `x3` is 16-byte aligned, `x3` and `x4` share the same static or active `mmap` base
     with `x4 - x3 ≥ 0xa0`, `[x3 + 0x10, x4)` is writable (hence non-executable) and disjoint from
     `guardedStatic`, and `x30` is concrete, both the `.b64` (`dc zva`) branch and the `.b128`
     (`stp q0, q0`) branch are `.varTime`-free, zero the exact byte range `[x3 + 0x10, x4)` with
     concrete `0#8` tags, clear the local exclusive reservation state, preserve all other memory,
     registers, frozen bytes, and guarded static ranges, and return (`ret`) to `x30` with scratch
     registers `x2`, `x3`, `x5` set to `.unknown` and `pstatePoison := true`.
  3. **Turnkey Soundness Theorems (`tryStepMuslMemsetZvaDiamond_guarded_mon_sound_ct`,
     `tryStepMuslMemsetZvaDiamond_guarded_sound_ct`, `tryStepMuslMemsetZvaDiamond_sound_ct`,
     `tryStepMuslMemsetZvaDiamond_guarded_sound`, `tryStepMuslMemsetZvaDiamond_sound`)**:
     Prove multi-step demonic reachability under `Arm64.Program.pureMem` across all `zvaGranule`
     values (`cases s.cpu.zvaGranule`), preserving `mon`, `exclMon`, `Agrees`, `KeepsFrozen`,
     `guardedStatic`, `GuardedStaticMapped`, `GuardedPreserved`, and `(ctTrace? tr').isSome = true`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.FastExec

open ProofLib.Core.FastExec

/-! ## 1. Instruction-Window Fetch & Transparent Slot Matchers -/

/-- Fetch and decode the 32-bit instruction word at `addr` without mutating `ps`:
    consults `ps.fs.decCache` first, then falls back to concrete `memTags` plus
    `ps.fs.mem.fastRead32Exec?` (or `fastCanExec` + `read32`) and `Arm64.decode`. -/
@[expose] def fetchZvaDiamondInstr? (ps : Arm64PartialFastState) (addr : BitVec 64) :
    Option Arm64.Instr :=
  Option.casesOn (motive := fun _ => Option Arm64.Instr)
    (ps.fs.decCache.get? addr)
    (if ps.memTags.isRangeAllConc addr 4 then
      Option.casesOn (motive := fun _ => Option Arm64.Instr)
        (ps.fs.mem.fastRead32Exec? addr)
        (if ps.fs.mem.fastCanExec addr 4 then
          Arm64.decode (ps.fs.mem.read32 addr)
        else none)
        Arm64.decode
    else none)
    some

/-- Check that `addr` decodes to an instruction satisfying predicate `p`. -/
@[expose, inline] def checkZvaSlot (ps : Arm64PartialFastState) (addr : BitVec 64)
    (p : Arm64.Instr → Bool) : Bool :=
  Option.casesOn (motive := fun _ => Bool) (fetchZvaDiamondInstr? ps addr) false p

/-- Slot 0 (`+0x00`): `mrs x5, DCZID_EL0` (`0xd53b00e5`). -/
@[expose] def isMemsetMrsDczid : Arm64.Instr → Bool
  | .sysReg true sysreg (.gpr rt) => sysreg == 0x5807#15 && rt == 5#5
  | _ => false

/-- Slot 1 (`+0x04`): `and x5, x5, #0x1f` (`0x924010a5`). -/
@[expose] def isMemsetAndX5Mask : Arm64.Instr → Bool
  | .logicalImm .W64 .AND (.gpr rd) (.gpr rn) mask =>
    rd == 5#5 && rn == 5#5 && mask == 0x1f#64
  | _ => false

/-- Slot 2 (`+0x08`): `cmp x5, #4` (`0xf10010bf`). -/
@[expose] def isMemsetCmpX5Four : Arm64.Instr → Bool
  | .addSubImm .W64 .SUBS .xzr (.gpr rn) imm false =>
    rn == 5#5 && imm == 4#12
  | _ => false

/-- Slot 3 (`+0x0c`): `b.ne +0x38` (`0x540001c1`). -/
@[expose] def isMemsetBne38 : Arm64.Instr → Bool
  | .bCond .NE off => off == 0x38#64
  | _ => false

/-- Slot 4 (`+0x10`): `str q0, [x3, #0x10]` (`0x3d800460`). -/
@[expose] def isMemsetStrQ0X3_16 : Arm64.Instr → Bool
  | .strSimd .Q128 vt (.Offset (.gpr rn) off) =>
    vt == 0#5 && rn == 3#5 && off == 0x10#64
  | _ => false

/-- Slots 5 (`+0x14`) & 20 (`+0x50`): `stp q0, q0, [x3, #0x20]` (`0xad010060`). -/
@[expose] def isMemsetStpQ0X3_32 : Arm64.Instr → Bool
  | .stpSimd .Q128 vt1 vt2 (.Offset (.gpr rn) off) =>
    vt1 == 0#5 && vt2 == 0#5 && rn == 3#5 && off == 0x20#64
  | _ => false

/-- Slot 6 (`+0x18`): `and x3, x3, #~63` (`0x927ae463`). -/
@[expose] def isMemsetAndX3Align64 : Arm64.Instr → Bool
  | .logicalImm .W64 .AND (.gpr rd) (.gpr rn) mask =>
    rd == 3#5 && rn == 3#5 && mask == 0xffffffffffffffc0#64
  | _ => false

/-- Slots 7 (`+0x1c`) & 17 (`+0x44`): `sub x2, x4, x3` (`0xcb030082`). -/
@[expose] def isMemsetSubX2X4X3 : Arm64.Instr → Bool
  | .addSubShift .W64 .SUB (.gpr rd) (.gpr rn) (.gpr rm) .LSL amt =>
    rd == 2#5 && rn == 4#5 && rm == 3#5 && amt == 0
  | _ => false

/-- Slot 8 (`+0x20`): `sub x2, x2, #0x80` (`0xd1020042`). -/
@[expose] def isMemsetSubX2_128 : Arm64.Instr → Bool
  | .addSubImm .W64 .SUB (.gpr rd) (.gpr rn) imm false =>
    rd == 2#5 && rn == 2#5 && imm == 0x80#12
  | _ => false

/-- Slot 9 (`+0x24`): `nop` (`0xd503201f`). -/
@[expose] def isMemsetNop : Arm64.Instr → Bool
  | .nop => true
  | _ => false

/-- Slot 10 (`+0x28`): `add x3, x3, #0x40` (`0x91010063`). -/
@[expose] def isMemsetAddX3_64 : Arm64.Instr → Bool
  | .addSubImm .W64 .ADD (.gpr rd) (.gpr rn) imm false =>
    rd == 3#5 && rn == 3#5 && imm == 0x40#12
  | _ => false

/-- Slot 11 (`+0x2c`): `dc zva, x3` (`0xd50b7423`). -/
@[expose] def isMemsetDcZvaX3 : Arm64.Instr → Bool
  | .dcZva (.gpr rt) => rt == 3#5
  | _ => false

/-- Slots 12 (`+0x30`) & 22 (`+0x58`): `subs x2, x2, #0x40` (`0xf1010042`). -/
@[expose] def isMemsetSubsX2_64 : Arm64.Instr → Bool
  | .addSubImm .W64 .SUBS (.gpr rd) (.gpr rn) imm false =>
    rd == 2#5 && rn == 2#5 && imm == 0x40#12
  | _ => false

/-- Slots 13 (`+0x34`) & 23 (`+0x5c`): `b.hi -0xc` (`0x54ffffa8`). -/
@[expose] def isMemsetBhiLoop : Arm64.Instr → Bool
  | .bCond .HI off => off == 0xfffffffffffffff4#64
  | _ => false

/-- Slots 14 (`+0x38`) & 24 (`+0x60`): `stp q0, q0, [x4, #-0x40]` (`0xad3e0080`). -/
@[expose] def isMemsetStpQ0X4_m64 : Arm64.Instr → Bool
  | .stpSimd .Q128 vt1 vt2 (.Offset (.gpr rn) off) =>
    vt1 == 0#5 && vt2 == 0#5 && rn == 4#5 && off == 0xffffffffffffffc0#64
  | _ => false

/-- Slots 15 (`+0x3c`) & 25 (`+0x64`): `stp q0, q0, [x4, #-0x20]` (`0xad3f0080`). -/
@[expose] def isMemsetStpQ0X4_m32 : Arm64.Instr → Bool
  | .stpSimd .Q128 vt1 vt2 (.Offset (.gpr rn) off) =>
    vt1 == 0#5 && vt2 == 0#5 && rn == 4#5 && off == 0xffffffffffffffe0#64
  | _ => false

/-- Slots 16 (`+0x40`) & 26 (`+0x68`): `ret` (`0xd65f03c0`). -/
@[expose] def isMemsetRet : Arm64.Instr → Bool
  | .ret (.gpr rn) => rn == 30#5
  | _ => false

/-- Slot 18 (`+0x48`): `sub x3, x3, #0x10` (`0xd1004063`). -/
@[expose] def isMemsetSubX3_16 : Arm64.Instr → Bool
  | .addSubImm .W64 .SUB (.gpr rd) (.gpr rn) imm false =>
    rd == 3#5 && rn == 3#5 && imm == 0x10#12
  | _ => false

/-- Slot 19 (`+0x4c`): `sub x2, x2, #0x50` (`0xd1014042`). -/
@[expose] def isMemsetSubX2_80 : Arm64.Instr → Bool
  | .addSubImm .W64 .SUB (.gpr rd) (.gpr rn) imm false =>
    rd == 2#5 && rn == 2#5 && imm == 0x50#12
  | _ => false

/-- Slot 21 (`+0x54`): `stp q0, q0, [x3, #0x40]!` (`0xad820060`). -/
@[expose] def isMemsetStpQ0X3Pre64 : Arm64.Instr → Bool
  | .stpSimd .Q128 vt1 vt2 (.PreIndex (.gpr rn) off) =>
    vt1 == 0#5 && vt2 == 0#5 && rn == 3#5 && off == 0x40#64
  | _ => false

/-- Verify slots `1..26` of the 27-word (`0x6c`-byte) `memset` `DCZID_EL0` / ZVA+STP tail
    starting at `pc` (slot `0` is checked first as the fast-fail guard). -/
@[expose] def checkMuslMemsetZvaTail (ps : Arm64PartialFastState) (pc : BitVec 64) : Bool :=
  checkZvaSlot ps (pc + 0x04#64) isMemsetAndX5Mask &&
  checkZvaSlot ps (pc + 0x08#64) isMemsetCmpX5Four &&
  checkZvaSlot ps (pc + 0x0c#64) isMemsetBne38 &&
  checkZvaSlot ps (pc + 0x10#64) isMemsetStrQ0X3_16 &&
  checkZvaSlot ps (pc + 0x14#64) isMemsetStpQ0X3_32 &&
  checkZvaSlot ps (pc + 0x18#64) isMemsetAndX3Align64 &&
  checkZvaSlot ps (pc + 0x1c#64) isMemsetSubX2X4X3 &&
  checkZvaSlot ps (pc + 0x20#64) isMemsetSubX2_128 &&
  checkZvaSlot ps (pc + 0x24#64) isMemsetNop &&
  checkZvaSlot ps (pc + 0x28#64) isMemsetAddX3_64 &&
  checkZvaSlot ps (pc + 0x2c#64) isMemsetDcZvaX3 &&
  checkZvaSlot ps (pc + 0x30#64) isMemsetSubsX2_64 &&
  checkZvaSlot ps (pc + 0x34#64) isMemsetBhiLoop &&
  checkZvaSlot ps (pc + 0x38#64) isMemsetStpQ0X4_m64 &&
  checkZvaSlot ps (pc + 0x3c#64) isMemsetStpQ0X4_m32 &&
  checkZvaSlot ps (pc + 0x40#64) isMemsetRet &&
  checkZvaSlot ps (pc + 0x44#64) isMemsetSubX2X4X3 &&
  checkZvaSlot ps (pc + 0x48#64) isMemsetSubX3_16 &&
  checkZvaSlot ps (pc + 0x4c#64) isMemsetSubX2_80 &&
  checkZvaSlot ps (pc + 0x50#64) isMemsetStpQ0X3_32 &&
  checkZvaSlot ps (pc + 0x54#64) isMemsetStpQ0X3Pre64 &&
  checkZvaSlot ps (pc + 0x58#64) isMemsetSubsX2_64 &&
  checkZvaSlot ps (pc + 0x5c#64) isMemsetBhiLoop &&
  checkZvaSlot ps (pc + 0x60#64) isMemsetStpQ0X4_m64 &&
  checkZvaSlot ps (pc + 0x64#64) isMemsetStpQ0X4_m32 &&
  checkZvaSlot ps (pc + 0x68#64) isMemsetRet

/-- Verify all 27 instruction slots (`0..26`) of the `memset` ZVA/STP tail starting at `pc`. -/
@[expose] def checkMuslMemsetZvaWindow (ps : Arm64PartialFastState) (pc : BitVec 64) : Bool :=
  checkZvaSlot ps pc isMemsetMrsDczid && checkMuslMemsetZvaTail ps pc

/-! ## 2. Same-Base Range Matcher, Post-State, & Entrypoint -/

/-- Match `x3` and `x4` sharing either a static `.conc` base or the same `.relPtr id` base,
    with `x3` 16-byte aligned and non-wrapping `x4 - x3 ≥ 0xa0`, returning `(x3 + 0x10, tag, len)`
    where `len = (x4 - x3) - 0x10`. -/
@[expose] def matchMemsetSameBaseRange (x3Val x4Val : BitVec 64) :
    RegTag → RegTag → Option (BitVec 64 × RegTag × Nat)
  | .conc, .conc =>
    if (x3Val.toNat &&& 15) == 0 && decide (x3Val.toNat + 0xa0 ≤ x4Val.toNat) then
      some (x3Val + 0x10#64, .conc, x4Val.toNat - x3Val.toNat - 0x10)
    else none
  | .relPtr id3 off3, .relPtr id4 off4 =>
    if id3 == id4 && (off3.toNat &&& 15) == 0 && decide (off3.toNat + 0xa0 ≤ off4.toNat) then
      some (x3Val + 0x10#64, .relPtr id3 (off3 + 0x10#64), off4.toNat - off3.toNat - 0x10)
    else none
  | _, _ => none

/-- Joined post-state at `ret` (`pc := x30`) after the `memset` ZVA/STP diamond:
    zeroes `[ra.shadowEa, ra.shadowEa + len)` in $O(1)$ via `FastMem.zeroNonFrozen` with concrete
    `0#8` tags (`PartialMemTags.clearRange`), clears `exclMonState`, sets scratch registers `x2`,
    `x3`, `x5` to `.unknown`, poisons `pstate`, and returns to `x30`. -/
@[expose] def muslMemsetDiamondPostState (ps : Arm64PartialFastState)
    (ra : ResolvedAddr) (len : Nat) : Arm64PartialFastState :=
  let fm' := ps.fs.mem.zeroNonFrozen ra.shadowEa len
  let mt' := ps.memTags.clearRange ra.shadowEa len
  let psMem := mt'.force fun mt'' =>
    { ps with fs := ps.fs.withMem fm', memTags := mt'', exclMonState := .cleared }
  let retPc := ps.fs.readReg64 (.gpr 30#5)
  ((((psMem.setReg64 (.gpr 2#5) 0#64 .unknown).setReg64 (.gpr 3#5) 0#64 .unknown).setReg64
    (.gpr 5#5) 0#64 .unknown).poisonPState).setPc retPc

@[simp] theorem muslMemsetDiamondPostState_exclMon (ps : Arm64PartialFastState)
    (ra : ResolvedAddr) (len : Nat) :
    (muslMemsetDiamondPostState ps ra len).exclMon = ps.exclMon := by
  simp [muslMemsetDiamondPostState, PartialMemTags.force_eq]

@[simp] theorem muslMemsetDiamondPostState_guardedStatic (ps : Arm64PartialFastState)
    (ra : ResolvedAddr) (len : Nat) :
    (muslMemsetDiamondPostState ps ra len).guardedStatic = ps.guardedStatic := by
  simp [muslMemsetDiamondPostState, PartialMemTags.force_eq]

/-- Reconvergent diamond step for the 27-instruction `memset` `DCZID_EL0` / ZVA+STP tail.

    Under `ps.cpuExact = false`, single-step partial execution fails closed on `mrs x5, DCZID_EL0`
    because `s.cpu.zvaGranule` may be `.b64` or `.b128`. When the entry preconditions hold (`v0 = 0`
    concrete, `x3` 16-byte aligned, `x3` and `x4` sharing the same static or active `mmap` base
    with `x4 - x3 ≥ 0xa0`, `[x3 + 0x10, x4)` writable/non-exec and disjoint from `guardedStatic`,
    `x30` concrete, and all 27 instructions matching the template), both `.b64` and `.b128` paths
    are `.varTime`-free, zero `[x3 + 0x10, x4)`, and return cleanly to `x30`. -/
@[expose] def tryStepMuslMemsetZvaDiamond (ps : Arm64PartialFastState) :
    Option Arm64PartialFastState :=
  let pc := ps.fs.pc
  if !(checkZvaSlot ps pc isMemsetMrsDczid &&
       (pc.toNat &&& 3) == 0 &&
       decide (pc.toNat + 0x6c ≤ Arm64.USER_VA_LIMIT) &&
       (ps.getVRegTag 0#5).isConc &&
       ps.fs.readVReg 0#5 == 0#128 &&
       (ps.getGprTag (.gpr 30#5)).isConc) then
    none
  else
    let x3Val := ps.fs.readReg64 (.gpr 3#5)
    let x4Val := ps.fs.readReg64 (.gpr 4#5)
    Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      (matchMemsetSameBaseRange x3Val x4Val (ps.getGprTag (.gpr 3#5)) (ps.getGprTag (.gpr 4#5)))
      none
      fun rng =>
        let startVal := rng.1
        let startTag := rng.2.1
        let len := rng.2.2
        Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
          (ps.resolvePtr startVal startTag len)
          none
          fun ra =>
            if !(!ps.resolvedOverlapsGuarded ra len &&
                 ps.fs.mem.fastCanWrite ra.shadowEa len &&
                 checkMuslMemsetZvaTail ps pc) then
              none
            else
              some (muslMemsetDiamondPostState ps ra len)

/-! ## 3. Private Instruction-Fetch & BitVec Arithmetic Helpers -/

private theorem bv64_add_ofNat_toNat {a : BitVec 64} {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  have hk : k < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt h]

private theorem bv64_sub_toNat_of_le {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  have ha : a.toNat < 2 ^ 64 := a.isLt
  rw [BitVec.toNat_sub]; omega

private theorem bv64_add_sub_cancel_left (a b : BitVec 64) : (a + b) - a = b := by
  apply BitVec.eq_of_toNat_eq
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have hb : b.toNat < 2 ^ 64 := b.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_add]; omega

private theorem bv64_add_sub_cancel_right (a b : BitVec 64) : a + (b - a) = b := by
  apply BitVec.eq_of_toNat_eq
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have hb : b.toNat < 2 ^ 64 := b.isLt
  rw [BitVec.toNat_add, BitVec.toNat_sub]; omega

private theorem bv64_add_ofNat_add (a : BitVec 64) (m n : Nat) :
    (a + BitVec.ofNat 64 m) + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc]
  exact congrArg (a + ·) (by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    exact (Nat.add_mod m n (2 ^ 64)).symm)

private theorem bv64_and_not63_toNat (a : BitVec 64) :
    (a &&& 0xffffffffffffffc0#64).toNat = a.toNat - a.toNat % 64 := by
  have hshift : a &&& 0xffffffffffffffc0#64 = (a >>> 6) <<< 6 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h6 : i < 6
    · have hmask : (0xffffffffffffffc0#64 : BitVec 64).getLsbD i = false := by
        match i, h6 with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl
        | n + 6, h => exact absurd h (by omega)
      rw [hmask, decide_eq_true h6]; simp
    · have hmask : (0xffffffffffffffc0#64 : BitVec 64).getLsbD i = true := by
        have hge : 6 ≤ i := Nat.le_of_not_lt h6
        have hval : (0xffffffffffffffc0#64 : BitVec 64).toNat = 2 ^ 64 - 64 := by decide
        rw [BitVec.getLsbD, hval, Nat.testBit_eq_decide_div_mod_eq]
        have h1 : 2 ^ 64 = 2 ^ i * 2 ^ (64 - i) := by rw [← Nat.pow_add]; congr 1; omega
        have h2 : 64 ≤ 2 ^ i := by
          have : 2 ^ 6 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge; omega
        have hle2 : 2 ^ i ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
        have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
        have hd : (2 ^ 64 - 64) / 2 ^ i = 2 ^ (64 - i) - 1 := by
          have hmul : 2 ^ i * (2 ^ (64 - i) - 1) = 2 ^ 64 - 2 ^ i := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← h1]
          have heq : 2 ^ 64 - 64 = 2 ^ i * (2 ^ (64 - i) - 1) + (2 ^ i - 64) := by omega
          rw [heq, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega)]; omega
        rw [hd]
        have heven : 2 ∣ 2 ^ (64 - i) := by
          have : 64 - i = (63 - i) + 1 := by omega
          rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
        obtain ⟨q, hq⟩ := heven
        have hpow : 1 ≤ 2 ^ (64 - i) := Nat.one_le_two_pow
        rw [hq]; simp only [decide_eq_true_eq]; omega
      have hadd : 6 + (i - 6) = i := by omega
      rw [hmask, decide_eq_false h6, decide_eq_true hi, hadd]
      simp
  rw [hshift, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have h1 : a.toNat >>> 6 = a.toNat / 64 := Nat.shiftRight_eq_div_pow a.toNat 6
  have h2 : (a.toNat / 64) <<< 6 = (a.toNat / 64) * 64 := Nat.shiftLeft_eq (a.toNat / 64) 6
  rw [h1, h2, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem not_inActiveMmap_of_shadow_mapped {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s) {a : BitVec 64} (hmap : (ps.fs.mem.perm a).mapped = true) :
    ∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r a := by
  intro r hr ⟨hact, hlo, hhi⟩
  have hlim : (ρ r.id).toNat + r.len ≤ Arm64.USER_VA_LIMIT :=
    (h.placementOk.2.2.2.2.1 r hr hact).2.2.2.2.2
  have huv : Arm64.USER_VA_LIMIT < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT; omega
  let off := a.toNat - (ρ r.id).toNat
  have hoff : off < r.len := by omega
  have ha_eq : ρ r.id + BitVec.ofNat 64 off = a := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_add_ofNat_toNat (by omega)]; omega
  have hnone := h.relDisjointStatic r hr hact off hoff
  rw [ha_eq] at hnone
  rw [hnone] at hmap
  cases hmap

private theorem perm_mapped_of_x {p : Option AsmCore.Perm} (hx : p.x = true) :
    p.mapped = true := by
  cases p with | none => cases hx | some _ => rfl

private theorem fetchMem_of_static_exec {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} {addr : BitVec 64}
    (hag : ps.Agrees ρ s)
    (hlim : addr.toNat + 4 ≤ Arm64.USER_VA_LIMIT)
    (hconc : ps.memTags.isRangeAllConc addr 4 = true)
    (hex : ps.fs.mem.toMem.canExec addr 4 = true) :
    s.mem.canExec addr 4 = true ∧
    s.mem.read32 addr = ps.fs.mem.toMem.read32 addr := by
  have huv : Arm64.USER_VA_LIMIT < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT; omega
  have hex4 := DecCache.allPerm_four_iff.mp hex
  have hconc4 := PartialMemTags.isRangeAllConc_sound hconc
  have hbyte : ∀ j < 4,
      s.mem.perm (addr + BitVec.ofNat 64 j) =
        ps.fs.mem.toMem.perm (addr + BitVec.ofNat 64 j) ∧
      s.mem.read8 (addr + BitVec.ofNat 64 j) =
        ps.fs.mem.toMem.read8 (addr + BitVec.ofNat 64 j) := by
    intro j hj
    have hj_lt : (addr + BitVec.ofNat 64 j).toNat < Arm64.USER_VA_LIMIT := by
      rw [bv64_add_ofNat_toNat (by omega)]; omega
    have hxj : (ps.fs.mem.perm (addr + BitVec.ofNat 64 j)).x = true := by
      rw [FastMem.perm_eq]; exact hex4 j hj
    have hmapj : (ps.fs.mem.perm (addr + BitVec.ofNat 64 j)).mapped = true :=
      perm_mapped_of_x hxj
    have hno := not_inActiveMmap_of_shadow_mapped hag hmapj
    obtain ⟨hperm, _, hread⟩ := hag.staticMem (addr + BitVec.ofNat 64 j) hj_lt hno
    have htag := hconc4 j hj
    have hb := hread hmapj
    rw [htag] at hb
    exact ⟨hperm.trans (FastMem.perm_eq ps.fs.mem _), hb.trans (FastMem.read8_eq ps.fs.mem _)⟩
  refine ⟨DecCache.allPerm_four_iff.mpr (fun j hj => by rw [(hbyte j hj).1]; exact hex4 j hj), ?_⟩
  unfold AsmCore.Mem.read32
  rw [(hbyte 0 (by omega)).2, (hbyte 1 (by omega)).2,
      (hbyte 2 (by omega)).2, (hbyte 3 (by omega)).2]

private theorem fetchZvaDiamondInstr?_sound {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} {addr : BitVec 64} {inst : Arm64.Instr}
    (hag : ps.Agrees ρ s)
    (hmod : addr.toNat % 4 = 0)
    (hlim : addr.toNat + 4 ≤ Arm64.USER_VA_LIMIT)
    (hfetch : fetchZvaDiamondInstr? ps addr = some inst) :
    Arm64.Program.pureMem.fetchMem s.mem addr = some inst := by
  unfold fetchZvaDiamondInstr? at hfetch
  cases hget : ps.fs.decCache.get? addr with
  | some cached =>
    rw [hget] at hfetch
    injection hfetch with hinst; subst hinst
    exact DecCache.fetchMem_of_get? hag.decCacheInv hget Arm64.Program.pureMem
  | none =>
    rw [hget] at hfetch; dsimp only at hfetch
    by_cases hconc : ps.memTags.isRangeAllConc addr 4 = true
    · simp only [hconc, ↓reduceIte] at hfetch
      cases hfr : ps.fs.mem.fastRead32Exec? addr with
      | some w =>
        rw [hfr] at hfetch; dsimp only at hfetch
        obtain ⟨hex, _, hw_eq⟩ := FastMem.fastRead32Exec?_eq_some hag.permSound hfr
        obtain ⟨hcanExec_s, hread32_s⟩ := fetchMem_of_static_exec hag hlim hconc hex
        unfold Arm64.CpuProgram.fetchMem
        simp [hmod, hcanExec_s, hread32_s, ← hw_eq, hfetch]
      | none =>
        rw [hfr] at hfetch; dsimp only at hfetch
        by_cases hce : ps.fs.mem.fastCanExec addr 4 = true
        · simp only [hce, ↓reduceIte] at hfetch
          have hex : ps.fs.mem.toMem.canExec addr 4 = true := by
            rwa [FastMem.fastCanExec_eq hag.permSound] at hce
          obtain ⟨hcanExec_s, hread32_s⟩ := fetchMem_of_static_exec hag hlim hconc hex
          unfold Arm64.CpuProgram.fetchMem
          simp [hmod, hcanExec_s, hread32_s, ← FastMem.read32_eq, hfetch]
        · simp only [hce, Bool.false_eq_true, ↓reduceIte] at hfetch; cases hfetch
    · simp only [hconc, Bool.false_eq_true, ↓reduceIte] at hfetch; cases hfetch

private theorem checkZvaSlot_sound {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} {addr : BitVec 64}
    {p : Arm64.Instr → Bool} {want : Arm64.Instr}
    (hag : ps.Agrees ρ s)
    (hmod : addr.toNat % 4 = 0)
    (hlim : addr.toNat + 4 ≤ Arm64.USER_VA_LIMIT)
    (hchk : checkZvaSlot ps addr p = true)
    (hp : ∀ inst, p inst = true → inst = want) :
    Arm64.Program.pureMem.fetchMem s.mem addr = some want := by
  unfold checkZvaSlot at hchk
  cases hfd : fetchZvaDiamondInstr? ps addr with
  | none => rw [hfd] at hchk; cases hchk
  | some inst =>
    rw [hfd] at hchk
    have hinst := hp inst hchk; subst hinst
    exact fetchZvaDiamondInstr?_sound hag hmod hlim hfd

private theorem zva_window_addr_props {pc : BitVec 64} (hmod : pc.toNat % 4 = 0)
    (hlim : pc.toNat + 0x6c ≤ Arm64.USER_VA_LIMIT) {off : Nat}
    (hoff4 : off % 4 = 0) (hoff : off + 4 ≤ 0x6c) :
    (pc + BitVec.ofNat 64 off).toNat % 4 = 0 ∧
    (pc + BitVec.ofNat 64 off).toNat + 4 ≤ Arm64.USER_VA_LIMIT := by
  have huv : Arm64.USER_VA_LIMIT < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT; omega
  rw [bv64_add_ofNat_toNat (by omega)]; omega

private theorem isMemsetMrsDczid_eq {inst : Arm64.Instr} (h : isMemsetMrsDczid inst = true) :
    inst = .sysReg true 0x5807#15 (.gpr 5#5) := by
  unfold isMemsetMrsDczid at h; split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
  · cases h

private theorem isMemsetAndX5Mask_eq {inst : Arm64.Instr} (h : isMemsetAndX5Mask inst = true) :
    inst = .logicalImm .W64 .AND (.gpr 5#5) (.gpr 5#5) 0x1f#64 := by
  unfold isMemsetAndX5Mask at h; split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, h.2]
  · cases h

private theorem isMemsetCmpX5Four_eq {inst : Arm64.Instr} (h : isMemsetCmpX5Four inst = true) :
    inst = .addSubImm .W64 .SUBS .xzr (.gpr 5#5) 4#12 false := by
  unfold isMemsetCmpX5Four at h; split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
  · cases h

private theorem isMemsetBne38_eq {inst : Arm64.Instr} (h : isMemsetBne38 inst = true) :
    inst = .bCond .NE 0x38#64 := by
  unfold isMemsetBne38 at h; split at h
  · simp only [beq_iff_eq] at h; rw [h]
  · cases h

private theorem isMemsetStrQ0X3_16_eq {inst : Arm64.Instr} (h : isMemsetStrQ0X3_16 inst = true) :
    inst = .strSimd .Q128 0#5 (.Offset (.gpr 3#5) 0x10#64) := by
  unfold isMemsetStrQ0X3_16 at h; split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, h.2]
  · cases h

private theorem isMemsetStpQ0X3_32_eq {inst : Arm64.Instr} (h : isMemsetStpQ0X3_32 inst = true) :
    inst = .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 3#5) 0x20#64) := by
  unfold isMemsetStpQ0X3_32 at h; split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1.1, h.1.1.2, h.1.2, h.2]
  · cases h

private theorem isMemsetAndX3Align64_eq {inst : Arm64.Instr} (h : isMemsetAndX3Align64 inst = true) :
    inst = .logicalImm .W64 .AND (.gpr 3#5) (.gpr 3#5) 0xffffffffffffffc0#64 := by
  unfold isMemsetAndX3Align64 at h; split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, h.2]
  · cases h

private theorem isMemsetSubX2X4X3_eq {inst : Arm64.Instr} (h : isMemsetSubX2X4X3 inst = true) :
    inst = .addSubShift .W64 .SUB (.gpr 2#5) (.gpr 4#5) (.gpr 3#5) .LSL 0 := by
  unfold isMemsetSubX2X4X3 at h; split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1.1, h.1.1.2, h.1.2, h.2]
  · cases h

private theorem isMemsetSubX2_128_eq {inst : Arm64.Instr} (h : isMemsetSubX2_128 inst = true) :
    inst = .addSubImm .W64 .SUB (.gpr 2#5) (.gpr 2#5) 0x80#12 false := by
  unfold isMemsetSubX2_128 at h; split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, h.2]
  · cases h

private theorem isMemsetNop_eq {inst : Arm64.Instr} (h : isMemsetNop inst = true) :
    inst = .nop := by
  unfold isMemsetNop at h; split at h
  · rfl
  · cases h

private theorem isMemsetAddX3_64_eq {inst : Arm64.Instr} (h : isMemsetAddX3_64 inst = true) :
    inst = .addSubImm .W64 .ADD (.gpr 3#5) (.gpr 3#5) 0x40#12 false := by
  unfold isMemsetAddX3_64 at h; split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, h.2]
  · cases h

private theorem isMemsetDcZvaX3_eq {inst : Arm64.Instr} (h : isMemsetDcZvaX3 inst = true) :
    inst = .dcZva (.gpr 3#5) := by
  unfold isMemsetDcZvaX3 at h; split at h
  · simp only [beq_iff_eq] at h; rw [h]
  · cases h

private theorem isMemsetSubsX2_64_eq {inst : Arm64.Instr} (h : isMemsetSubsX2_64 inst = true) :
    inst = .addSubImm .W64 .SUBS (.gpr 2#5) (.gpr 2#5) 0x40#12 false := by
  unfold isMemsetSubsX2_64 at h; split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, h.2]
  · cases h

private theorem isMemsetBhiLoop_eq {inst : Arm64.Instr} (h : isMemsetBhiLoop inst = true) :
    inst = .bCond .HI 0xfffffffffffffff4#64 := by
  unfold isMemsetBhiLoop at h; split at h
  · simp only [beq_iff_eq] at h; rw [h]
  · cases h

private theorem isMemsetStpQ0X4_m64_eq {inst : Arm64.Instr} (h : isMemsetStpQ0X4_m64 inst = true) :
    inst = .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 4#5) 0xffffffffffffffc0#64) := by
  unfold isMemsetStpQ0X4_m64 at h; split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1.1, h.1.1.2, h.1.2, h.2]
  · cases h

private theorem isMemsetStpQ0X4_m32_eq {inst : Arm64.Instr} (h : isMemsetStpQ0X4_m32 inst = true) :
    inst = .stpSimd .Q128 0#5 0#5 (.Offset (.gpr 4#5) 0xffffffffffffffe0#64) := by
  unfold isMemsetStpQ0X4_m32 at h; split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1.1, h.1.1.2, h.1.2, h.2]
  · cases h

private theorem isMemsetRet_eq {inst : Arm64.Instr} (h : isMemsetRet inst = true) :
    inst = .ret (.gpr 30#5) := by
  unfold isMemsetRet at h; split at h
  · simp only [beq_iff_eq] at h; rw [h]
  · cases h

private theorem isMemsetSubX3_16_eq {inst : Arm64.Instr} (h : isMemsetSubX3_16 inst = true) :
    inst = .addSubImm .W64 .SUB (.gpr 3#5) (.gpr 3#5) 0x10#12 false := by
  unfold isMemsetSubX3_16 at h; split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, h.2]
  · cases h

private theorem isMemsetSubX2_80_eq {inst : Arm64.Instr} (h : isMemsetSubX2_80 inst = true) :
    inst = .addSubImm .W64 .SUB (.gpr 2#5) (.gpr 2#5) 0x50#12 false := by
  unfold isMemsetSubX2_80 at h; split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, h.2]
  · cases h

private theorem isMemsetStpQ0X3Pre64_eq {inst : Arm64.Instr} (h : isMemsetStpQ0X3Pre64 inst = true) :
    inst = .stpSimd .Q128 0#5 0#5 (.PreIndex (.gpr 3#5) 0x40#64) := by
  unfold isMemsetStpQ0X3Pre64 at h; split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1.1, h.1.1.2, h.1.2, h.2]
  · cases h

/-! ## 4. Private Memory-Zeroing Invariant (`MemZeroedIn`) & `zeroNonFrozen` Helpers -/

private theorem allPerm_iff_forall_local {m : AsmCore.Memory} {p : Option AsmCore.Perm → Bool}
    {a : BitVec 64} :
    ∀ {n : Nat}, m.allPerm p a n = true ↔ ∀ k < n, p (m.perm (a + BitVec.ofNat 64 k)) = true
  | 0 => ⟨fun _ _ hk => absurd hk (Nat.not_lt_zero _), fun _ => rfl⟩
  | n + 1 => by
    simp only [AsmCore.Mem.allPerm, Bool.and_eq_true, allPerm_iff_forall_local]
    constructor
    · rintro ⟨h0, hrest⟩ k hk
      cases k with
      | zero => simpa using h0
      | succ k' =>
        have hs : a + BitVec.ofNat 64 (k' + 1) = (a + 1#64) + BitVec.ofNat 64 k' := by
          rw [bv64_add_ofNat_add]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ofNat]; omega
        rw [hs]; exact hrest k' (Nat.lt_of_succ_lt_succ hk)
    · intro hall
      refine ⟨by simpa using hall 0 (Nat.zero_lt_succ n), fun k hk => ?_⟩
      have hs : (a + 1#64) + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 1) := by
        rw [bv64_add_ofNat_add]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]; omega
      rw [hs]; exact hall (k + 1) (Nat.succ_lt_succ hk)

private theorem canWrite_subrange {m : AsmCore.Memory} {base : BitVec 64} {len off w : Nat}
    (hcw : m.canWrite base len = true) (hsub : off + w ≤ len) :
    m.canWrite (base + BitVec.ofNat 64 off) w = true := by
  simp only [AsmCore.Mem.canWrite, allPerm_iff_forall_local] at hcw ⊢
  intro k hk
  rw [bv64_add_ofNat_add]
  exact hcw (off + k) (by omega)

private theorem canWrite_at_diff {m : AsmCore.Memory} {base a : BitVec 64} {len : Nat}
    (hcw : m.canWrite base len = true) (hlt : (a - base).toNat < len) :
    (m.perm a).w = true ∧ (m.perm a).x = false := by
  simp only [AsmCore.Mem.canWrite, allPerm_iff_forall_local] at hcw
  have h1 := hcw (a - base).toNat hlt
  have ha : base + BitVec.ofNat 64 (a - base).toNat = a := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact bv64_add_sub_cancel_right base a
  rw [ha] at h1
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  exact h1

private theorem perm_mapped_of_w {p : Option AsmCore.Perm} (hw : p.w = true) : p.mapped = true := by
  cases p with | none => cases hw | some _ => rfl

private theorem perm_not_frozen_of_w {p : Option AsmCore.Perm} (hw : p.w = true) :
    p.frozen = false := by
  cases p with
  | none => cases hw
  | some perm =>
    simp only [Option.w] at hw
    simp [Option.frozen, AsmCore.Perm.frozen, hw]

private theorem zeroNonFrozen_perm (m : AsmCore.Memory) (base : BitVec 64) (len : Nat)
    (a : BitVec 64) : (m.zeroNonFrozen base len).perm a = m.perm a := by
  unfold AsmCore.Mem.perm AsmCore.Mem.zeroNonFrozen
  dsimp only
  by_cases hc : (decide ((a - base).toNat < len) && (m.perm a).mapped && !(m.perm a).frozen) = true
  · simp only [hc, ↓reduceIte]
    cases hp : m.perm a with
    | none => simp [AsmCore.Mem.perm] at hp; rw [hp]; rfl
    | some p => simp [AsmCore.Mem.perm] at hp; rw [hp]; rfl
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]

private theorem zeroNonFrozen_vmMeta_of_noLazyFree {m : AsmCore.Memory}
    (hnl : ∀ a, m.isLazyFree a = false) (base : BitVec 64) (len : Nat) (a : BitVec 64) :
    (m.zeroNonFrozen base len).vmMeta a = m.vmMeta a := by
  have hnl_a := hnl a
  unfold AsmCore.Mem.vmMeta AsmCore.Mem.zeroNonFrozen
  dsimp only
  by_cases hc : (decide ((a - base).toNat < len) && (m.perm a).mapped && !(m.perm a).frozen) = true
  · simp only [hc, ↓reduceIte]
    cases hca : m.cells a with
    | none => simp [AsmCore.Mem.perm, hca]
    | some cell =>
      rcases cell with ⟨pv, b⟩
      cases pv with
      | none => simp [AsmCore.Mem.perm, hca]
      | some pvm =>
        rcases pvm with ⟨p, ⟨lf, an⟩⟩
        simp only [AsmCore.Mem.isLazyFree, hca] at hnl_a
        subst hnl_a
        simp [AsmCore.Mem.perm, AsmCore.Mem.isAnon, hca]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]

private theorem zeroNonFrozen_read8_in {m : AsmCore.Memory} {base a : BitVec 64} {len : Nat}
    (hcw : m.canWrite base len = true) (hlt : (a - base).toNat < len) :
    (m.zeroNonFrozen base len).read8 a = 0#8 := by
  have hw := (canWrite_at_diff hcw hlt).1
  unfold AsmCore.Mem.read8 AsmCore.Mem.zeroNonFrozen
  dsimp only
  rw [decide_eq_true hlt, perm_mapped_of_w hw, perm_not_frozen_of_w hw]
  rfl

private theorem zeroNonFrozen_cells_out (m : AsmCore.Memory) (base : BitVec 64) (len : Nat)
    {a : BitVec 64} (hge : len ≤ (a - base).toNat) :
    (m.zeroNonFrozen base len).cells a = m.cells a := by
  unfold AsmCore.Mem.zeroNonFrozen
  dsimp only
  rw [decide_eq_false (Nat.not_lt.mpr hge)]
  rfl

private theorem write8_perm_local (m : AsmCore.Memory) (a0 a : BitVec 64) (v : BitVec 8) :
    (m.write8 a0 v).perm a = m.perm a := by
  unfold AsmCore.Mem.perm AsmCore.Mem.write8
  dsimp only
  by_cases h : a = a0
  · subst h; simp only [↓reduceIte]
    cases hc : m.cells a with
    | none => rfl
    | some cell => rcases cell with ⟨pv, _⟩; cases pv with | none => rfl | some _ => rfl
  · simp only [h, ↓reduceIte]

private theorem write8_vmMeta_of_noLazyFree {m : AsmCore.Memory}
    (hnl : ∀ a, m.isLazyFree a = false) (a0 a : BitVec 64) (v : BitVec 8) :
    (m.write8 a0 v).vmMeta a = m.vmMeta a := by
  have hnl_a := hnl a
  unfold AsmCore.Mem.vmMeta AsmCore.Mem.write8
  dsimp only
  by_cases h : a = a0
  · subst h; simp only [↓reduceIte]
    cases hc : m.cells a with
    | none => rfl
    | some cell =>
      rcases cell with ⟨pv, _⟩
      cases pv with
      | none => rfl
      | some pvm =>
        rcases pvm with ⟨p, ⟨lf, an⟩⟩
        simp only [AsmCore.Mem.isLazyFree, hc] at hnl_a
        subst hnl_a; rfl
  · simp only [h, ↓reduceIte]

private theorem write8_zero_cell_eq_zeroNonFrozen {m0 m : AsmCore.Memory}
    {base a0 : BitVec 64} {len : Nat}
    (hcw : m0.canWrite base len = true)
    (hperm : m.perm a0 = m0.perm a0)
    (hvm : m.vmMeta a0 = m0.vmMeta a0)
    (hlt : (a0 - base).toNat < len) :
    (m.write8 a0 0#8).cells a0 = (m0.zeroNonFrozen base len).cells a0 := by
  have hw := (canWrite_at_diff hcw hlt).1
  have hmap := perm_mapped_of_w hw
  have hnf := perm_not_frozen_of_w hw
  unfold AsmCore.Mem.write8 AsmCore.Mem.zeroNonFrozen
  dsimp only
  rw [decide_eq_true hlt, hmap, hnf]
  simp only [↓reduceIte, Bool.not_false, Bool.and_self]
  cases hc0 : m0.cells a0 with
  | none => simp only [AsmCore.Mem.perm, hc0, Option.mapped] at hmap; cases hmap
  | some c0 =>
    rcases c0 with ⟨pv0, b0⟩
    cases pv0 with
    | none => simp only [AsmCore.Mem.perm, hc0, Option.mapped] at hmap; cases hmap
    | some pvm0 =>
      rcases pvm0 with ⟨p0, vm0⟩
      cases hc : m.cells a0 with
      | none => simp only [AsmCore.Mem.perm, hc, hc0] at hperm; cases hperm
      | some c =>
        rcases c with ⟨pv, b⟩
        cases pv with
        | none => simp only [AsmCore.Mem.perm, hc, hc0] at hperm; cases hperm
        | some pvm =>
          rcases pvm with ⟨p, vm⟩
          simp only [AsmCore.Mem.perm, hc, hc0, Option.some.injEq] at hperm
          simp only [AsmCore.Mem.vmMeta, hc, hc0, Option.some.injEq] at hvm
          subst hperm; subst hvm
          rcases vm with ⟨lf, an⟩
          simp [AsmCore.Mem.perm, AsmCore.Mem.isAnon, hc0, AsmCore.VmMeta.onWrite]

/-- Contiguous zeroed-prefix memory invariant during execution of the `memset` ZVA/STP tail. -/
private structure MemZeroedIn (m0 m : AsmCore.Memory) (base : BitVec 64) (len hi : Nat) : Prop where
  perm : ∀ a, m.perm a = m0.perm a
  vmMeta : ∀ a, m.vmMeta a = m0.vmMeta a
  zeroed : ∀ a, (a - base).toNat < hi → m.cells a = (m0.zeroNonFrozen base len).cells a
  outside : ∀ a, len ≤ (a - base).toNat → m.cells a = m0.cells a

private theorem memZeroedIn_init (m0 : AsmCore.Memory) (base : BitVec 64) (len : Nat) :
    MemZeroedIn m0 m0 base len 0 :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩

private theorem memZeroedIn_eq_final {m0 m : AsmCore.Memory} {base : BitVec 64} {len : Nat}
    (h : MemZeroedIn m0 m base len len) :
    m = m0.zeroNonFrozen base len := by
  cases m with
  | mk cells =>
    unfold AsmCore.Mem.zeroNonFrozen
    congr 1; funext a
    by_cases hlt : (a - base).toNat < len
    · exact h.zeroed a hlt
    · have hge : len ≤ (a - base).toNat := Nat.le_of_not_lt hlt
      exact (h.outside a hge).trans (zeroNonFrozen_cells_out m0 base len hge).symm

private theorem memZeroedIn_canWrite {m0 m : AsmCore.Memory} {base : BitVec 64}
    {len hi off w : Nat}
    (h : MemZeroedIn m0 m base len hi)
    (hcw : m0.canWrite base len = true) (hsub : off + w ≤ len) :
    m.canWrite (base + BitVec.ofNat 64 off) w = true := by
  have h0 := canWrite_subrange hcw hsub
  simp only [AsmCore.Mem.canWrite, allPerm_iff_forall_local] at h0 ⊢
  intro k hk; rw [h.perm]; exact h0 k hk

private theorem memZeroedIn_fetchMem {m0 m : AsmCore.Memory} {base ia : BitVec 64} {len hi : Nat}
    {inst : Arm64.Instr}
    (h : MemZeroedIn m0 m base len hi)
    (hcw : m0.canWrite base len = true)
    (hfetch : Arm64.Program.pureMem.fetchMem m0 ia = some inst) :
    Arm64.Program.pureMem.fetchMem m ia = some inst := by
  unfold Arm64.CpuProgram.fetchMem at hfetch ⊢
  by_cases hmod : ia.toNat % 4 = 0
  · simp only [hmod, ne_eq, not_true_eq_false, ↓reduceIte] at hfetch ⊢
    by_cases hex : m0.canExec ia 4 = true
    · simp only [hex, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfetch
      have hex4 := DecCache.allPerm_four_iff.mp hex
      have hbyte : ∀ j < 4,
          m.perm (ia + BitVec.ofNat 64 j) = m0.perm (ia + BitVec.ofNat 64 j) ∧
          m.read8 (ia + BitVec.ofNat 64 j) = m0.read8 (ia + BitVec.ofNat 64 j) := by
        intro j hj
        have hxj := hex4 j hj
        have hge : len ≤ ((ia + BitVec.ofNat 64 j) - base).toNat := by
          by_cases hlt : ((ia + BitVec.ofNat 64 j) - base).toNat < len
          · have hxf := (canWrite_at_diff hcw hlt).2; rw [hxf] at hxj; cases hxj
          · exact Nat.le_of_not_lt hlt
        refine ⟨h.perm _, ?_⟩
        unfold AsmCore.Mem.read8; rw [h.outside _ hge]
      have hex_m : m.canExec ia 4 = true :=
        DecCache.allPerm_four_iff.mpr (fun j hj => by rw [(hbyte j hj).1]; exact hex4 j hj)
      have hr32 : m.read32 ia = m0.read32 ia := by
        unfold AsmCore.Mem.read32
        rw [(hbyte 0 (by omega)).2, (hbyte 1 (by omega)).2,
            (hbyte 2 (by omega)).2, (hbyte 3 (by omega)).2]
      simp [hex_m, hr32, hfetch]
    · simp only [Bool.eq_false_iff.mpr hex, Bool.not_false, ↓reduceIte] at hfetch; cases hfetch
  · simp only [hmod, ne_eq, not_false_eq_true, ↓reduceIte] at hfetch; cases hfetch

private theorem memZeroedIn_write8_zero {m0 m : AsmCore.Memory} {base : BitVec 64}
    {len hi k : Nat}
    (h : MemZeroedIn m0 m base len hi)
    (hcw : m0.canWrite base len = true)
    (hnl : ∀ a, m0.isLazyFree a = false)
    (hulen : len < 2 ^ 64)
    (hk_hi : k ≤ hi) (hk_len : k < len) :
    MemZeroedIn m0 (m.write8 (base + BitVec.ofNat 64 k) 0#8) base len (max hi (k + 1)) := by
  have hnl_m : ∀ a, m.isLazyFree a = false := by
    intro a; have h1 := hnl a; have hvm := h.vmMeta a
    unfold AsmCore.Mem.isLazyFree at h1 ⊢; unfold AsmCore.Mem.vmMeta at hvm
    cases hc : m.cells a with
    | none => rfl
    | some c =>
      rcases c with ⟨pv, _⟩
      cases pv with
      | none => rfl
      | some pvm =>
        rcases pvm with ⟨p, vm⟩
        cases hc0 : m0.cells a with
        | none => simp [hc, hc0] at hvm
        | some c0 =>
          rcases c0 with ⟨pv0, _⟩
          cases pv0 with
          | none => simp [hc, hc0] at hvm
          | some pvm0 =>
            rcases pvm0 with ⟨p0, vm0⟩
            simp only [hc, hc0, Option.some.injEq] at hvm; subst hvm; simpa [hc0] using h1
  have hdiff : ((base + BitVec.ofNat 64 k) - base).toNat = k := by
    rw [bv64_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun a => (write8_perm_local m _ a 0#8).trans (h.perm a),
          fun a => (write8_vmMeta_of_noLazyFree hnl_m _ a 0#8).trans (h.vmMeta a), ?_, ?_⟩
  · intro a ha
    by_cases heq : a = base + BitVec.ofNat 64 k
    · subst heq
      exact write8_zero_cell_eq_zeroNonFrozen hcw (h.perm _) (h.vmMeta _) (by rw [hdiff]; exact hk_len)
    · have hlt_hi : (a - base).toNat < hi := by
        have hne_k : (a - base).toNat ≠ k := by
          intro heqk; apply heq
          have hsub : a - base = BitVec.ofNat 64 k := by
            apply BitVec.eq_of_toNat_eq; rw [heqk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [← hsub]; exact (bv64_add_sub_cancel_right base a).symm
        omega
      have hcell : (m.write8 (base + BitVec.ofNat 64 k) 0#8).cells a = m.cells a := by
        unfold AsmCore.Mem.write8; simp [heq]
      rw [hcell]; exact h.zeroed a hlt_hi
  · intro a hge
    have hne : a ≠ base + BitVec.ofNat 64 k := by intro heq; subst heq; omega
    have hcell : (m.write8 (base + BitVec.ofNat 64 k) 0#8).cells a = m.cells a := by
      unfold AsmCore.Mem.write8; simp [hne]
    rw [hcell]; exact h.outside a hge

private theorem memZeroedIn_write64_zero {m0 m : AsmCore.Memory} {base : BitVec 64}
    {len hi off : Nat}
    (h : MemZeroedIn m0 m base len hi)
    (hcw : m0.canWrite base len = true)
    (hnl : ∀ a, m0.isLazyFree a = false)
    (hulen : len < 2 ^ 64)
    (hoff_hi : off ≤ hi) (hoff_len : off + 8 ≤ len) :
    MemZeroedIn m0 (m.write64 (base + BitVec.ofNat 64 off) 0#64) base len (max hi (off + 8)) := by
  unfold AsmCore.Mem.write64
  simp only [show (0#64 : BitVec 64).extractLsb' 0 8 = 0#8 from rfl,
    show (0#64 : BitVec 64).extractLsb' 8 8 = 0#8 from rfl,
    show (0#64 : BitVec 64).extractLsb' 16 8 = 0#8 from rfl,
    show (0#64 : BitVec 64).extractLsb' 24 8 = 0#8 from rfl,
    show (0#64 : BitVec 64).extractLsb' 32 8 = 0#8 from rfl,
    show (0#64 : BitVec 64).extractLsb' 40 8 = 0#8 from rfl,
    show (0#64 : BitVec 64).extractLsb' 48 8 = 0#8 from rfl,
    show (0#64 : BitVec 64).extractLsb' 56 8 = 0#8 from rfl]
  rw [bv64_add_ofNat_add base off 0, bv64_add_ofNat_add base off 1,
      bv64_add_ofNat_add base off 2, bv64_add_ofNat_add base off 3,
      bv64_add_ofNat_add base off 4, bv64_add_ofNat_add base off 5,
      bv64_add_ofNat_add base off 6, bv64_add_ofNat_add base off 7]
  have h0 := memZeroedIn_write8_zero (k := off + 0) h hcw hnl hulen (by omega) (by omega)
  have h1 := memZeroedIn_write8_zero (k := off + 1) h0 hcw hnl hulen (by omega) (by omega)
  have h2 := memZeroedIn_write8_zero (k := off + 2) h1 hcw hnl hulen (by omega) (by omega)
  have h3 := memZeroedIn_write8_zero (k := off + 3) h2 hcw hnl hulen (by omega) (by omega)
  have h4 := memZeroedIn_write8_zero (k := off + 4) h3 hcw hnl hulen (by omega) (by omega)
  have h5 := memZeroedIn_write8_zero (k := off + 5) h4 hcw hnl hulen (by omega) (by omega)
  have h6 := memZeroedIn_write8_zero (k := off + 6) h5 hcw hnl hulen (by omega) (by omega)
  have h7 := memZeroedIn_write8_zero (k := off + 7) h6 hcw hnl hulen (by omega) (by omega)
  have hmax : max (max (max (max (max (max (max (max hi (off + 0 + 1)) (off + 1 + 1))
      (off + 2 + 1)) (off + 3 + 1)) (off + 4 + 1)) (off + 5 + 1)) (off + 6 + 1)) (off + 7 + 1) =
      max hi (off + 8) := by omega
  rwa [hmax] at h7

private theorem memZeroedIn_write128_zero {m0 m : AsmCore.Memory} {base : BitVec 64}
    {len hi off : Nat}
    (h : MemZeroedIn m0 m base len hi)
    (hcw : m0.canWrite base len = true)
    (hnl : ∀ a, m0.isLazyFree a = false)
    (hulen : len < 2 ^ 64)
    (hoff_hi : off ≤ hi) (hoff_len : off + 16 ≤ len) :
    MemZeroedIn m0 (m.write128 (base + BitVec.ofNat 64 off) 0#128) base len (max hi (off + 16)) := by
  unfold AsmCore.Mem.write128
  simp only [show (0#128 : BitVec 128).extractLsb' 0 64 = 0#64 from rfl,
    show (0#128 : BitVec 128).extractLsb' 64 64 = 0#64 from rfl]
  rw [bv64_add_ofNat_add base off 8]
  have h1 := memZeroedIn_write64_zero (off := off) h hcw hnl hulen hoff_hi (by omega)
  have h2 := memZeroedIn_write64_zero (off := off + 8) h1 hcw hnl hulen (by omega) (by omega)
  have hmax : max (max hi (off + 8)) (off + 8 + 8) = max hi (off + 16) := by omega
  rwa [hmax] at h2

private theorem memZeroedIn_zva64_zero {m0 m : AsmCore.Memory} {base : BitVec 64}
    {len hi off : Nat}
    (h : MemZeroedIn m0 m base len hi)
    (hcw : m0.canWrite base len = true)
    (hnl : ∀ a, m0.isLazyFree a = false)
    (hulen : len < 2 ^ 64)
    (hoff_hi : off ≤ hi) (hoff_len : off + 64 ≤ len) :
    MemZeroedIn m0
      (Arm64.simdStoreRegs .Q128 (fun _ => 0#128) 4 0#5 (base + BitVec.ofNat 64 off) m)
      base len (max hi (off + 64)) := by
  dsimp only [Arm64.simdStoreRegs, Arm64.SimdMemSize.bytes, AsmCore.Mem.writeSimdSized]
  rw [bv64_add_ofNat_add base off 16, bv64_add_ofNat_add base (off + 16) 16,
      bv64_add_ofNat_add base (off + 16 + 16) 16]
  have h1 := memZeroedIn_write128_zero (off := off) h hcw hnl hulen hoff_hi (by omega)
  have h2 := memZeroedIn_write128_zero (off := off + 16) h1 hcw hnl hulen (by omega) (by omega)
  have h3 := memZeroedIn_write128_zero (off := off + 16 + 16) h2 hcw hnl hulen (by omega) (by omega)
  have h4 := memZeroedIn_write128_zero (off := off + 16 + 16 + 16) h3 hcw hnl hulen (by omega) (by omega)
  have hmax : max (max (max (max hi (off + 16)) (off + 16 + 16)) (off + 16 + 16 + 16))
      (off + 16 + 16 + 16 + 16) = max hi (off + 64) := by omega
  rwa [hmax] at h4

/-! ## 5. Private Step, Reachability, & Instruction-Execution Lemmas -/

private theorem ctTrace?_append_isSome {tr1 tr2 : List Arm64.Effect}
    (h1 : (AsmCore.ctTrace? tr1).isSome = true)
    (h2 : (AsmCore.ctTrace? tr2).isSome = true) :
    (AsmCore.ctTrace? (tr1 ++ tr2)).isSome = true := by
  rw [← appendCtTrace?_eq]
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h1
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h2
  rw [ha, hb]; rfl

private def instrPreservesExclMon : Arm64.Instr → Bool
  | .ldxr .. | .ldxp .. | .stxr .. | .stxp .. | .barrier .. | .system .. => false
  | _ => true

private theorem arm64ExclMonReady_of_preserves {prog : Arm64.Program} {s : Arm64.State}
    {inst : Arm64.Instr} {mon : Bool}
    (hfetch : prog.fetchState s = some inst)
    (hpres : instrPreservesExclMon inst = true) :
    Arm64.Process.arm64ExclMonReady prog s mon := by
  unfold Arm64.Process.arm64ExclMonReady; rw [hfetch]
  cases inst <;> simp [instrPreservesExclMon] at hpres ⊢

private theorem arm64ExclMonNext_of_preserves {prog : Arm64.Program} {s s' : Arm64.State}
    {inst : Arm64.Instr} {mon : Bool}
    (hfetch : prog.fetchState s = some inst)
    (hpres : instrPreservesExclMon inst = true) :
    Arm64.Process.arm64ExclMonNext prog s s' mon = mon := by
  unfold Arm64.Process.arm64ExclMonNext; rw [hfetch]
  cases inst <;> simp [instrPreservesExclMon] at hpres ⊢

private theorem step_det_of_non_svc {prog : Arm64.Program} {s s' : Arm64.State} {inst : Arm64.Instr}
    (hfetch : prog.fetchState s = some inst)
    (hne : inst ≠ .system false 0#16)
    (hdet : Arm64.execInst inst s = .det (Arm64.execInstPure inst s))
    (hstep : Arm64.Step prog s s') :
    s' = Arm64.execInstPure inst s := by
  cases hstep with
  | exec _ hfetch' _ hexec =>
    rw [hfetch] at hfetch'; injection hfetch' with hi; subst hi
    rw [hdet] at hexec; exact hexec
  | exec_svc _ hfetch' _ _ =>
    rw [hfetch] at hfetch'; injection hfetch' with hi; exact absurd hi hne
  | exec_svc_movprfx _ hfetch' _ =>
    rw [hfetch] at hfetch'; injection hfetch' with hi; exact absurd hi hne
  | halt_unmapped _ hfetch' => rw [hfetch] at hfetch'; cases hfetch'

/-- Advance one deterministic `.varTime`-free instruction and pass the post-state `s'` as an
    opaque free variable (`hs' : s' = sNext`) so multi-step chains never nest `execInstPure`. -/
private theorem monStepReachesTrace_pure_step
    {Q : Bool → Arm64.State → List Arm64.Effect → Prop}
    {mon : Bool} {s sNext : Arm64.State} {tr : List Arm64.Effect} {inst : Arm64.Instr}
    (hrun : s.status = .Running)
    (hmp : s.sve.pendingMovprfx = none)
    (hfetchS : Arm64.Program.pureMem.fetchState s = some inst)
    (hnvt : instIsNoVarTime inst = true)
    (hcore : Arm64.execInstCore inst s = .det (Arm64.execInstPure inst s))
    (hpres : instrPreservesExclMon inst = true)
    (hnext : Arm64.execInstPure inst s = sNext)
    (hct_tr : (AsmCore.ctTrace? tr).isSome = true)
    (hcont : ∀ s', s' = sNext → ∀ tr', (AsmCore.ctTrace? tr').isSome = true →
      Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem Q mon s' tr') :
    Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem Q mon s tr := by
  have hdet : Arm64.execInst inst s = .det (Arm64.execInstPure inst s) := by
    unfold Arm64.execInst; rw [hmp]; exact hcore
  have hne : inst ≠ .system false 0#16 := ne_svc0_of_instIsNoVarTime hnvt
  refine Arm64.Process.MonStepReachesTrace.step hrun
    (arm64ExclMonReady_of_preserves hfetchS hpres)
    ⟨Arm64.execInstPure inst s, Arm64.Step.exec hrun hfetchS hne (by rw [hdet]; rfl)⟩
    fun s' hs' => ?_
  have hs'_eq : s' = sNext := (step_det_of_non_svc hfetchS hne hdet hs').trans hnext
  rw [arm64ExclMonNext_of_preserves hfetchS hpres]
  exact hcont s' hs'_eq _
    (ctTrace?_append_isSome hct_tr (ctTrace?_stepEffects_of_instIsNoVarTime (s' := s') hfetchS hnvt))

private theorem monStepReachesTrace_mono {prog : Arm64.Program}
    {Q₁ Q₂ : Bool → Arm64.State → List Arm64.Effect → Prop}
    (himp : ∀ mon' s' tr', Q₁ mon' s' tr' → Q₂ mon' s' tr')
    {mon : Bool} {s : Arm64.State} {tr : List Arm64.Effect}
    (h : Arm64.Process.MonStepReachesTrace prog Q₁ mon s tr) :
    Arm64.Process.MonStepReachesTrace prog Q₂ mon s tr := by
  induction h with
  | here hq => exact .here (himp _ _ _ hq)
  | step hrun hready hprog _ ih => exact .step hrun hready hprog ih

private theorem monStepReachesTrace_bind {prog : Arm64.Program}
    {Q₁ Q₂ : Bool → Arm64.State → List Arm64.Effect → Prop}
    {mon : Bool} {s : Arm64.State} {tr : List Arm64.Effect}
    (h1 : Arm64.Process.MonStepReachesTrace prog Q₁ mon s tr)
    (h2 : ∀ mon' s' tr', Q₁ mon' s' tr' → Arm64.Process.MonStepReachesTrace prog Q₂ mon' s' tr') :
    Arm64.Process.MonStepReachesTrace prog Q₂ mon s tr := by
  induction h1 with
  | here hq => exact h2 _ _ _ hq
  | step hrun hready hprog _ ih => exact .step hrun hready hprog ih

private theorem stepReachesTrace_mono {P : Arm64.Program}
    {Q₁ Q₂ : Arm64.State → List Arm64.Effect → Prop}
    (himp : ∀ s' tr', Q₁ s' tr' → Q₂ s' tr')
    {s : Arm64.State} {tr : List Arm64.Effect}
    (h : Arm64.StepReachesTrace P Q₁ s tr) :
    Arm64.StepReachesTrace P Q₂ s tr := by
  induction h with
  | here hp => exact .here (himp _ _ hp)
  | step hrun' hprog _ ih => exact .step hrun' hprog ih

private theorem stepReaches_of_stepReachesTrace {prog : Arm64.Program}
    {Q : Arm64.State → Prop} {Qtr : Arm64.State → List Arm64.Effect → Prop}
    {s : Arm64.State} {tr : List Arm64.Effect}
    (himp : ∀ sf trf, Qtr sf trf → Q sf)
    (hr : Arm64.StepReachesTrace prog Qtr s tr) :
    Arm64.StepReaches prog Q s := by
  induction hr with
  | here h => exact .here (himp _ _ h)
  | step hrun hprog _ ih => exact .step hrun hprog ih

/-! ## 6. Shared Concrete State Invariant, Step Helpers, Epilogue, & Loops -/

/-- State fields preserved throughout the entire 27-instruction `memset` tail relative to `s0`. -/
private structure MemsetFrameInv (s0 s : Arm64.State) : Prop where
  status : s.status = .Running
  vregs : s.vregs = s0.vregs
  sp : s.sp = s0.sp
  tpidrEl0 : s.tpidrEl0 = s0.tpidrEl0
  fpsr : s.fpsr = s0.fpsr
  fpcr : s.fpcr = s0.fpcr
  tbi0 : s.tbi0 = s0.tbi0
  dit : s.dit = s0.dit
  exclFails : s.exclFails = s0.exclFails
  cpu : s.cpu = s0.cpu
  os : s.os = s0.os
  sve : s.sve = s0.sve
  pendingMovprfx : s.sve.pendingMovprfx = none
  icache : s.icache = s0.icache
  regsOther : ∀ i : BitVec 5, i ≠ 2#5 → i ≠ 3#5 → i ≠ 5#5 → s.regs.read i = s0.regs.read i

private theorem memsetFrameInv_refl {s0 : Arm64.State} (hrun : s0.status = .Running)
    (hmp : s0.sve.pendingMovprfx = none) : MemsetFrameInv s0 s0 :=
  ⟨hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmp, rfl, fun _ _ _ _ => rfl⟩

private theorem memsetFrameInv_advancePC {s0 s : Arm64.State} (h : MemsetFrameInv s0 s) :
    MemsetFrameInv s0 s.advancePC :=
  ⟨h.status, h.vregs, h.sp, h.tpidrEl0, h.fpsr, h.fpcr, h.tbi0, h.dit, h.exclFails, h.cpu, h.os,
    h.sve, h.pendingMovprfx, h.icache, h.regsOther⟩

private theorem memsetFrameInv_setPC {s0 s : Arm64.State} (h : MemsetFrameInv s0 s)
    (pc' : BitVec 64) : MemsetFrameInv s0 (s.setPC pc') :=
  ⟨h.status, h.vregs, h.sp, h.tpidrEl0, h.fpsr, h.fpcr, h.tbi0, h.dit, h.exclFails, h.cpu, h.os,
    h.sve, h.pendingMovprfx, h.icache, h.regsOther⟩

private theorem memsetFrameInv_setPState {s0 s : Arm64.State} (h : MemsetFrameInv s0 s)
    (p' : Arm64.PState) : MemsetFrameInv s0 (s.setPState p') :=
  ⟨h.status, h.vregs, h.sp, h.tpidrEl0, h.fpsr, h.fpcr, h.tbi0, h.dit, h.exclFails, h.cpu, h.os,
    h.sve, h.pendingMovprfx, h.icache, h.regsOther⟩

private theorem memsetFrameInv_storeMem {s0 s : Arm64.State} (h : MemsetFrameInv s0 s)
    (m' : AsmCore.Memory) : MemsetFrameInv s0 (s.storeMem m') :=
  ⟨h.status, h.vregs, h.sp, h.tpidrEl0, h.fpsr, h.fpcr, h.tbi0, h.dit, h.exclFails, h.cpu, h.os,
    h.sve, h.pendingMovprfx, h.icache, h.regsOther⟩

private theorem memsetFrameInv_writeScratch {s0 s : Arm64.State} (h : MemsetFrameInv s0 s)
    {r : BitVec 5} (hr : r = 2#5 ∨ r = 3#5 ∨ r = 5#5) (v : BitVec 64) :
    MemsetFrameInv s0 (s.writeReg64 (.gpr r) v) := by
  refine ⟨h.status, h.vregs, h.sp, h.tpidrEl0, h.fpsr, h.fpcr, h.tbi0, h.dit, h.exclFails, h.cpu,
    h.os, h.sve, h.pendingMovprfx, h.icache, ?_⟩
  intro i hi2 hi3 hi5
  have hne : i ≠ r := by rcases hr with rfl | rfl | rfl <;> assumption
  have h31 : (r == 31#5) = false := by rcases hr with rfl | rfl | rfl <;> rfl
  unfold Arm64.CpuState.writeReg64 Arm64.RegFile.read Arm64.RegFile.write
  simp only [h31, hne, Bool.false_eq_true, ↓reduceIte]
  exact h.regsOther i hi2 hi3 hi5

private theorem fetchState_of_frame {s0 s : Arm64.State} {base : BitVec 64} {len hi : Nat}
    {inst : Arm64.Instr}
    (hic : ∀ a, s0.icache a = .synced)
    (hfr : MemsetFrameInv s0 s)
    (hmz : MemZeroedIn s0.mem s.mem base len hi)
    (hcw : s0.mem.canWrite base len = true)
    (hfetch0 : Arm64.Program.pureMem.fetchMem s0.mem s.pc = some inst) :
    Arm64.Program.pureMem.fetchState s = some inst := by
  unfold Arm64.CpuProgram.fetchState
  have hsync : s.allIcacheSynced s.pc 4 = true := by
    simp only [Arm64.CpuState.allIcacheSynced, hfr.icache, hic, beq_self_eq_true, Bool.and_self]
  rw [hsync]
  exact memZeroedIn_fetchMem hmz hcw hfetch0

private theorem untagDataAddr_of_lt_userVa {s : Arm64.State} {a : BitVec 64}
    (h : a.toNat < Arm64.USER_VA_LIMIT) : s.untagDataAddr a = a := by
  unfold Arm64.CpuState.untagDataAddr
  split
  · apply BitVec.eq_of_toNat_eq
    have huv : Arm64.USER_VA_LIMIT = 2 ^ 48 := rfl
    have hlt56 : a.toNat < 2 ^ 56 := by omega
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    have h1 := Nat.and_two_pow_sub_one_eq_mod a.toNat 56
    change a.toNat &&& (2 ^ 56 - 1) = a.toNat % 2 ^ 56 at h1
    have h2 : (0x00ffffffffffffff : Nat) % 2 ^ 64 = 2 ^ 56 - 1 := by decide
    rw [h2, h1, Nat.mod_eq_of_lt hlt56]
  · rfl

private theorem execInstPure_andImm64 (s : Arm64.State) (rd rn : BitVec 5) (mask : BitVec 64) :
    Arm64.execInstPure (.logicalImm .W64 .AND (.gpr rd) (.gpr rn) mask) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) &&& mask)).advancePC := rfl

private theorem addWithCarry64_add_eq (a b : BitVec 64) :
    (Arm64.AddWithCarry64 a b false).1 = a + b := by
  dsimp only [Arm64.AddWithCarry64, AsmCore.AddWithCarry64]
  apply BitVec.eq_of_toNat_eq
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have hb : b.toNat < 2 ^ 64 := b.isLt
  have h0 : (0#65 : BitVec 65).toNat = 0 := rfl
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add,
    Bool.false_eq_true, ↓reduceIte, h0]
  omega

private theorem addWithCarry64_sub_eq (a b : BitVec 64) :
    (Arm64.AddWithCarry64 a (~~~b) true).1 = a - b := by
  dsimp only [Arm64.AddWithCarry64, AsmCore.AddWithCarry64]
  apply BitVec.eq_of_toNat_eq
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have hb : b.toNat < 2 ^ 64 := b.isLt
  have h1 : (1#65 : BitVec 65).toNat = 1 := rfl
  have hnot : (~~~b).toNat = 2 ^ 64 - 1 - b.toNat := by have := @BitVec.toNat_not 64 b; omega
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add,
    ↓reduceIte, h1, hnot, BitVec.toNat_sub]
  omega

private theorem execInstPure_addImm64 (s : Arm64.State) (rd rn : BitVec 5) (imm : BitVec 12) :
    Arm64.execInstPure (.addSubImm .W64 .ADD (.gpr rd) (.gpr rn) imm false) s =
      (s.writeReg64 (.gpr rd) (Arm64.AddWithCarry64 (s.readReg64 (.gpr rn)) (imm.zeroExtend 64) false).1).advancePC :=
  rfl

private theorem execInstPure_subImm64 (s : Arm64.State) (rd rn : BitVec 5) (imm : BitVec 12) :
    Arm64.execInstPure (.addSubImm .W64 .SUB (.gpr rd) (.gpr rn) imm false) s =
      (s.writeReg64 (.gpr rd) (Arm64.AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(imm.zeroExtend 64)) true).1).advancePC :=
  rfl

private theorem execInstPure_subsImm64 (s : Arm64.State) (rd rn : BitVec 5) (imm : BitVec 12) :
    Arm64.execInstPure (.addSubImm .W64 .SUBS (.gpr rd) (.gpr rn) imm false) s =
      let res := Arm64.AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(imm.zeroExtend 64)) true
      ((s.writeReg64 (.gpr rd) res.1).setPState res.2).advancePC := rfl

private theorem execInstPure_cmpImm64 (s : Arm64.State) (rn : BitVec 5) (imm : BitVec 12) :
    Arm64.execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr rn) imm false) s =
      (s.setPState (Arm64.AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(imm.zeroExtend 64)) true).2).advancePC := by
  dsimp only [Arm64.execInstPure, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.CpuState.readReg, Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64,
    Arm64.Reg.xzr, Arm64.RegFile.write]
  rfl

private theorem execInstPure_subShift0 (s : Arm64.State) (rd rn rm : BitVec 5) :
    Arm64.execInstPure (.addSubShift .W64 .SUB (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) - s.readReg64 (.gpr rm))).advancePC := by
  dsimp only [Arm64.execInstPure, Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.shiftVal,
    Arm64.shift64, Arm64.CpuState.readReg, Arm64.CpuState.writeReg]
  have hsh : s.readReg64 (.gpr rm) <<< (0 % 64) = s.readReg64 (.gpr rm) := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [hsh]
  exact congrArg (fun v => (s.writeReg64 (.gpr rd) v).advancePC)
    (addWithCarry64_sub_eq (s.readReg64 (.gpr rn)) (s.readReg64 (.gpr rm)))

private theorem execInstPure_bCond (s : Arm64.State) (c : Arm64.CondCode) (off : BitVec 64) :
    Arm64.execInstPure (.bCond c off) s =
      if Arm64.ConditionHolds c s.pstate then s.setPC (s.pc + off) else s.advancePC := rfl

private theorem execInstPure_dcZva (s : Arm64.State) (rn : BitVec 5) :
    Arm64.execInstPure (.dcZva (.gpr rn)) s =
      let ea := s.untagDataAddr (s.readReg64 (.gpr rn)) &&& s.zvaGranule.alignMask
      let n := s.zvaGranule.bytes
      if !s.mem.canWrite ea n then
        s.setStatus (.Exception "permission fault")
      else
        (s.storeMem (Arm64.simdStoreRegs .Q128 (fun _ => 0#128) s.zvaGranule.quads 0#5 ea s.mem)).advancePC :=
  rfl

private theorem execInstPure_mrsDczid (s : Arm64.State) :
    Arm64.execInstPure (.sysReg true 0x5807#15 (.gpr 5#5)) s =
      (s.writeReg64 (.gpr 5#5) (Arm64.dczidVal s.zvaGranule)).advancePC := rfl

private theorem execInstPure_strSimdQ128_offset (s : Arm64.State) (rn : BitVec 5) (disp : BitVec 64) :
    Arm64.execInstPure (.strSimd .Q128 0#5 (.Offset (.gpr rn) disp)) s =
      let ea := s.untagDataAddr (s.readReg64 (.gpr rn) + disp)
      if !s.mem.canWrite ea 16 then
        s.setStatus (.Exception "permission fault")
      else
        (s.storeMem (s.mem.write128 ea (s.readVReg128 0#5))).advancePC := rfl

private theorem execInstPure_stpSimdQ128_offset (s : Arm64.State) (rn : BitVec 5) (disp : BitVec 64) :
    Arm64.execInstPure (.stpSimd .Q128 0#5 0#5 (.Offset (.gpr rn) disp)) s =
      let rawEa := s.readReg64 (.gpr rn) + disp
      let ea1 := s.untagDataAddr rawEa
      let ea2 := s.untagDataAddr (rawEa + 16#64)
      if !(s.mem.canWrite ea1 16 && s.mem.canWrite ea2 16) then
        s.setStatus (.Exception "permission fault")
      else
        let v := s.readVReg128 0#5
        (s.storeMem ((s.mem.write128 ea1 v).write128 ea2 v)).advancePC := rfl

private theorem execInstPure_stpSimdQ128_pre (s : Arm64.State) (rn : BitVec 5) (disp : BitVec 64) :
    Arm64.execInstPure (.stpSimd .Q128 0#5 0#5 (.PreIndex (.gpr rn) disp)) s =
      let rawEa := s.readReg64 (.gpr rn) + disp
      let ea1 := s.untagDataAddr rawEa
      let ea2 := s.untagDataAddr (rawEa + 16#64)
      if !(s.mem.canWrite ea1 16 && s.mem.canWrite ea2 16) then
        s.setStatus (.Exception "permission fault")
      else
        let v := s.readVReg128 0#5
        ((s.storeMem ((s.mem.write128 ea1 v).write128 ea2 v)).writeReg64 (.gpr rn) rawEa).advancePC :=
  rfl

private theorem evalCond_hi_sub64 {rem : Nat} (hlt : rem < 2 ^ 64) :
    Arm64.ConditionHolds .HI (Arm64.AddWithCarry64 (BitVec.ofNat 64 rem) (~~~0x40#64) true).2 =
      decide (64 < rem) := by
  dsimp only [Arm64.ConditionHolds, AsmCore.ConditionHolds, Arm64.AddWithCarry64,
    AsmCore.AddWithCarry64]
  let usum : BitVec 65 :=
    1#65 + ((~~~(0x40#64 : BitVec 64)).zeroExtend 65 + (BitVec.ofNat 64 rem).zeroExtend 65)
  have hnot : (~~~(0x40#64 : BitVec 64)).toNat = 2 ^ 64 - 1 - 64 := by decide
  have husum : usum.toNat = 2 ^ 64 + rem - 64 := by
    dsimp only [usum]
    simp only [BitVec.zeroExtend, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hnot]
    have hrem : rem % 2 ^ 64 = rem := Nat.mod_eq_of_lt hlt
    rw [hrem]; omega
  have hmsb : usum.msb = decide (64 ≤ rem) := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_eq_getElem (by omega)]
    change usum.toNat.testBit 64 = decide (64 ≤ rem)
    rw [Nat.testBit_eq_decide_div_mod_eq, husum]
    by_cases hge : 64 ≤ rem
    · have : (2 ^ 64 + rem - 64) / 2 ^ 64 % 2 = 1 := by omega
      simp [hge, this]
    · have : (2 ^ 64 + rem - 64) / 2 ^ 64 % 2 = 0 := by omega
      simp [hge, this]
  have hz : (usum.truncate 64 == 0#64) = decide (rem = 64) := by
    have htr : (usum.truncate 64).toNat = (2 ^ 64 + rem - 64) % 2 ^ 64 := by
      simp only [BitVec.truncate, BitVec.toNat_setWidth, husum]
    by_cases heq : rem = 64
    · subst heq
      have h0 : usum.truncate 64 = 0#64 := BitVec.eq_of_toNat_eq (by rw [htr]; decide)
      simp [h0]
    · have hne : usum.truncate 64 ≠ 0#64 := fun h => by
        have ht := congrArg BitVec.toNat h
        rw [htr] at ht; simp at ht; omega
      simp [beq_false_of_ne hne, heq]
  change (usum.msb && !(usum.truncate 64 == 0#64)) = decide (64 < rem)
  rw [hmsb, hz]
  by_cases hgt : 64 < rem
  · have hge : 64 ≤ rem := by omega
    have hne : rem ≠ 64 := by omega
    simp [hgt, hge, hne]
  · by_cases heq : rem = 64
    · subst heq; simp
    · have hlt' : ¬ 64 ≤ rem := by omega
      simp [hgt, hlt']

private theorem execInstPure_stpQ0_offset {s0 s : Arm64.State} {base : BitVec 64}
    {len hi off : Nat} {rn : BitVec 5} {disp : BitVec 64}
    (hfr : MemsetFrameInv s0 s)
    (hmz : MemZeroedIn s0.mem s.mem base len hi)
    (hcw : s0.mem.canWrite base len = true)
    (hnl : ∀ a, s0.mem.isLazyFree a = false)
    (hv0 : s0.readVReg128 0#5 = 0#128)
    (hlim : base.toNat + len ≤ Arm64.USER_VA_LIMIT)
    (haddr : s.readReg64 (.gpr rn) + disp = base + BitVec.ofNat 64 off)
    (hoff_hi : off ≤ hi) (hoff_len : off + 32 ≤ len) :
    Arm64.execInstPure (.stpSimd .Q128 0#5 0#5 (.Offset (.gpr rn) disp)) s =
      (s.storeMem ((s.mem.write128 (base + BitVec.ofNat 64 off) 0#128).write128
        (base + BitVec.ofNat 64 (off + 16)) 0#128)).advancePC ∧
    MemZeroedIn s0.mem
      ((s.mem.write128 (base + BitVec.ofNat 64 off) 0#128).write128
        (base + BitVec.ofNat 64 (off + 16)) 0#128)
      base len (max hi (off + 32)) := by
  have huv : Arm64.USER_VA_LIMIT < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT; omega
  have hulen : len < 2 ^ 64 := by omega
  have hadd16 : (base + BitVec.ofNat 64 off) + 16#64 = base + BitVec.ofNat 64 (off + 16) :=
    bv64_add_ofNat_add base off 16
  have hlt1 : (base + BitVec.ofNat 64 off).toNat < Arm64.USER_VA_LIMIT := by
    rw [bv64_add_ofNat_toNat (by omega)]; omega
  have hlt2 : (base + BitVec.ofNat 64 (off + 16)).toNat < Arm64.USER_VA_LIMIT := by
    rw [bv64_add_ofNat_toNat (by omega)]; omega
  have hu1 : s.untagDataAddr (base + BitVec.ofNat 64 off) = base + BitVec.ofNat 64 off :=
    untagDataAddr_of_lt_userVa hlt1
  have hu2 : s.untagDataAddr (base + BitVec.ofNat 64 (off + 16)) =
      base + BitVec.ofNat 64 (off + 16) := untagDataAddr_of_lt_userVa hlt2
  have hcw1 : s.mem.canWrite (base + BitVec.ofNat 64 off) 16 = true :=
    memZeroedIn_canWrite hmz hcw (by omega)
  have hcw2 : s.mem.canWrite (base + BitVec.ofNat 64 (off + 16)) 16 = true :=
    memZeroedIn_canWrite hmz hcw (by omega)
  have hv0s : s.readVReg128 0#5 = 0#128 := by
    simpa [Arm64.CpuState.readVReg128, hfr.vregs] using hv0
  have hstep_eq :
      Arm64.execInstPure (.stpSimd .Q128 0#5 0#5 (.Offset (.gpr rn) disp)) s =
        (s.storeMem ((s.mem.write128 (base + BitVec.ofNat 64 off) 0#128).write128
          (base + BitVec.ofNat 64 (off + 16)) 0#128)).advancePC := by
    rw [execInstPure_stpSimdQ128_offset]
    dsimp only
    rw [haddr, hadd16, hu1, hu2, hcw1, hcw2, hv0s]; rfl
  have hm1 := memZeroedIn_write128_zero (off := off) hmz hcw hnl hulen hoff_hi (by omega)
  have hm2 := memZeroedIn_write128_zero (off := off + 16) hm1 hcw hnl hulen (by omega) (by omega)
  have hmax : max (max hi (off + 16)) (off + 16 + 16) = max hi (off + 32) := by omega
  rw [hmax] at hm2
  exact ⟨hstep_eq, hm2⟩

/-- Shared 3-instruction epilogue (`stp q0, q0, [x4, #-0x40]`; `stp q0, q0, [x4, #-0x20]`; `ret`). -/
private theorem epilogue_reaches {s0 s : Arm64.State} {base epPc : BitVec 64}
    {len hi : Nat} {mon : Bool} {tr : List Arm64.Effect}
    (hic : ∀ a, s0.icache a = .synced)
    (hcw : s0.mem.canWrite base len = true)
    (hnl : ∀ a, s0.mem.isLazyFree a = false)
    (hv0 : s0.readVReg128 0#5 = 0#128)
    (hx4 : s0.readReg64 (.gpr 4#5) = base + BitVec.ofNat 64 len)
    (hlen64 : 64 ≤ len)
    (hlim : base.toNat + len ≤ Arm64.USER_VA_LIMIT)
    (hfr : MemsetFrameInv s0 s)
    (hmz : MemZeroedIn s0.mem s.mem base len hi)
    (hhi : len - 64 ≤ hi)
    (hpc : s.pc = epPc)
    (hf0 : Arm64.Program.pureMem.fetchMem s0.mem epPc =
      some (.stpSimd .Q128 0#5 0#5 (.Offset (.gpr 4#5) 0xffffffffffffffc0#64)))
    (hf1 : Arm64.Program.pureMem.fetchMem s0.mem (epPc + 4#64) =
      some (.stpSimd .Q128 0#5 0#5 (.Offset (.gpr 4#5) 0xffffffffffffffe0#64)))
    (hf2 : Arm64.Program.pureMem.fetchMem s0.mem (epPc + 8#64) =
      some (.ret (.gpr 30#5)))
    (hct_tr : (AsmCore.ctTrace? tr).isSome = true) :
    Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
      (fun mon' sf tr' => mon' = mon ∧
        sf.pc = s0.readReg64 (.gpr 30#5) ∧
        sf.mem = s0.mem.zeroNonFrozen base len ∧
        sf.exclMon = none ∧
        MemsetFrameInv s0 sf ∧
        (AsmCore.ctTrace? tr').isSome = true) mon s tr := by
  have huv : Arm64.USER_VA_LIMIT < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT; omega
  have hx4s : s.readReg64 (.gpr 4#5) = base + BitVec.ofNat 64 len := by
    have h4 := hfr.regsOther 4#5 (by decide) (by decide) (by decide)
    simpa [Arm64.CpuState.readReg64, h4] using hx4
  have haddr0 : s.readReg64 (.gpr 4#5) + 0xffffffffffffffc0#64 = base + BitVec.ofNat 64 (len - 64) := by
    rw [hx4s, BitVec.add_assoc]
    exact congrArg (base + ·) (by
      apply BitVec.eq_of_toNat_eq
      have hneg64 : (0xffffffffffffffc0#64 : BitVec 64).toNat = 2 ^ 64 - 64 := by decide
      have hm1 : len % 2 ^ 64 = len := Nat.mod_eq_of_lt (by omega)
      have hm2 : (len - 64) % 2 ^ 64 = len - 64 := Nat.mod_eq_of_lt (by omega)
      rw [BitVec.toNat_add, hneg64, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hm1, hm2]; omega)
  -- Step 1: `stp q0, q0, [x4, #-0x40]`
  obtain ⟨hstep0, hmz1_raw⟩ :=
    execInstPure_stpQ0_offset hfr hmz hcw hnl hv0 hlim haddr0 hhi (by omega)
  have hfs0 := fetchState_of_frame hic hfr hmz hcw (by rw [hpc]; exact hf0)
  refine monStepReachesTrace_pure_step hfr.status hfr.pendingMovprfx hfs0 rfl rfl rfl hstep0 hct_tr
    fun s1 hs1 tr1 hct1 => ?_
  have hfr1 : MemsetFrameInv s0 s1 := hs1 ▸ memsetFrameInv_advancePC (memsetFrameInv_storeMem hfr _)
  have hmz1 : MemZeroedIn s0.mem s1.mem base len (max hi (len - 64 + 32)) := hs1 ▸ hmz1_raw
  have hpc1 : s1.pc = epPc + 4#64 := by rw [hs1]; exact congrArg (· + 4#64) hpc
  have hx4_1 : s1.readReg64 (.gpr 4#5) = base + BitVec.ofNat 64 len := by rw [hs1]; exact hx4s
  have haddr1 : s1.readReg64 (.gpr 4#5) + 0xffffffffffffffe0#64 = base + BitVec.ofNat 64 (len - 32) := by
    rw [hx4_1, BitVec.add_assoc]
    exact congrArg (base + ·) (by
      apply BitVec.eq_of_toNat_eq
      have hneg32 : (0xffffffffffffffe0#64 : BitVec 64).toNat = 2 ^ 64 - 32 := by decide
      have hm1 : len % 2 ^ 64 = len := Nat.mod_eq_of_lt (by omega)
      have hm2 : (len - 32) % 2 ^ 64 = len - 32 := Nat.mod_eq_of_lt (by omega)
      rw [BitVec.toNat_add, hneg32, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hm1, hm2]; omega)
  -- Step 2: `stp q0, q0, [x4, #-0x20]`
  obtain ⟨hstep1, hmz2_raw⟩ :=
    execInstPure_stpQ0_offset hfr1 hmz1 hcw hnl hv0 hlim haddr1 (by omega) (by omega)
  have hfs1 := fetchState_of_frame hic hfr1 hmz1 hcw (by rw [hpc1]; exact hf1)
  refine monStepReachesTrace_pure_step hfr1.status hfr1.pendingMovprfx hfs1 rfl rfl rfl hstep1 hct1
    fun s2 hs2 tr2 hct2 => ?_
  have hfr2 : MemsetFrameInv s0 s2 := hs2 ▸ memsetFrameInv_advancePC (memsetFrameInv_storeMem hfr1 _)
  have hmz2 : MemZeroedIn s0.mem s2.mem base len len := by
    have hm : MemZeroedIn s0.mem s2.mem base len (max (max hi (len - 64 + 32)) (len - 32 + 32)) :=
      hs2 ▸ hmz2_raw
    exact ⟨hm.perm, hm.vmMeta, fun a ha => hm.zeroed a (by omega), hm.outside⟩
  have hpc2 : s2.pc = epPc + 8#64 := by rw [hs2, Arm64.CpuState.advancePC, Arm64.CpuState.storeMem, hpc1, BitVec.add_assoc]; rfl
  have hexcl2 : s2.exclMon = none := by rw [hs2]; rfl
  -- Step 3: `ret`
  have hfs2 := fetchState_of_frame hic hfr2 hmz2 hcw (by rw [hpc2]; exact hf2)
  refine monStepReachesTrace_pure_step hfr2.status hfr2.pendingMovprfx hfs2 rfl rfl rfl rfl hct2
    fun s3 hs3 tr3 hct3 => ?_
  refine Arm64.Process.MonStepReachesTrace.here ?_
  have hx30 : s2.readReg64 (.gpr 30#5) = s0.readReg64 (.gpr 30#5) := by
    have h30 := hfr2.regsOther 30#5 (by decide) (by decide) (by decide)
    simpa [Arm64.CpuState.readReg64] using h30
  refine ⟨rfl, ?_, ?_, ?_, ?_, hct3⟩
  · rw [hs3]; exact hx30
  · rw [hs3]; exact memZeroedIn_eq_final hmz2
  · rw [hs3]; exact hexcl2
  · rw [hs3]; exact memsetFrameInv_setPC hfr2 _

/-- `.b64` ZVA loop (`add x3, x3, #0x40`; `dc zva, x3`; `subs x2, x2, #0x40`; `b.hi -0xc`). -/
private theorem zva64_loop_reaches {s0 : Arm64.State} {base pc : BitVec 64} {len : Nat}
    (hic : ∀ a, s0.icache a = .synced)
    (hcw : s0.mem.canWrite base len = true)
    (hnl : ∀ a, s0.mem.isLazyFree a = false)
    (hzva : s0.cpu.zvaGranule = .b64)
    (hlim : base.toNat + len ≤ Arm64.USER_VA_LIMIT)
    (hf10 : Arm64.Program.pureMem.fetchMem s0.mem (pc + 0x28#64) =
      some (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 3#5) 0x40#12 false))
    (hf11 : Arm64.Program.pureMem.fetchMem s0.mem (pc + 0x2c#64) =
      some (.dcZva (.gpr 3#5)))
    (hf12 : Arm64.Program.pureMem.fetchMem s0.mem (pc + 0x30#64) =
      some (.addSubImm .W64 .SUBS (.gpr 2#5) (.gpr 2#5) 0x40#12 false))
    (hf13 : Arm64.Program.pureMem.fetchMem s0.mem (pc + 0x34#64) =
      some (.bCond .HI 0xfffffffffffffff4#64)) :
    ∀ (rem : Nat) (s : Arm64.State) (curOff hi : Nat) (mon : Bool) (tr : List Arm64.Effect),
      0 < rem →
      s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 rem →
      s.readReg64 (.gpr 3#5) + 0x40#64 = base + BitVec.ofNat 64 curOff →
      (base + BitVec.ofNat 64 curOff).toNat % 64 = 0 →
      curOff ≤ hi →
      curOff + 64 + rem = len →
      s.pc = pc + 0x28#64 →
      MemsetFrameInv s0 s →
      MemZeroedIn s0.mem s.mem base len hi →
      (AsmCore.ctTrace? tr).isSome = true →
      Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
        (fun mon' sf tr' => mon' = mon ∧
          sf.pc = pc + 0x38#64 ∧
          MemsetFrameInv s0 sf ∧
          (∃ hi', len - 64 ≤ hi' ∧ MemZeroedIn s0.mem sf.mem base len hi') ∧
          (AsmCore.ctTrace? tr').isSome = true) mon s tr := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro s curOff hi mon tr hrem_pos hx2 hx3 halign64 hcur_hi hsum hpc hfr hmz hct_tr
    have huv : Arm64.USER_VA_LIMIT < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT; omega
    have hulen : len < 2 ^ 64 := by omega
    -- Step 10: `add x3, x3, #0x40`
    have hstep10 : Arm64.execInstPure (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 3#5) 0x40#12 false) s =
        (s.writeReg64 (.gpr 3#5) (base + BitVec.ofNat 64 curOff)).advancePC := by
      rw [execInstPure_addImm64, addWithCarry64_add_eq]
      exact congrArg (fun v => (s.writeReg64 (.gpr 3#5) v).advancePC) hx3
    have hfs10 := fetchState_of_frame hic hfr hmz hcw (by rw [hpc]; exact hf10)
    refine monStepReachesTrace_pure_step hfr.status hfr.pendingMovprfx hfs10 rfl rfl rfl hstep10 hct_tr
      fun s1 hs1 tr1 hct1 => ?_
    have hfr1 : MemsetFrameInv s0 s1 := hs1 ▸ memsetFrameInv_advancePC (memsetFrameInv_writeScratch hfr (Or.inr (Or.inl rfl)) _)
    have hmz1 : MemZeroedIn s0.mem s1.mem base len hi := hs1 ▸ hmz
    have hpc1 : s1.pc = pc + 0x2c#64 := by rw [hs1, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg64, hpc, BitVec.add_assoc]; rfl
    have hx3_1 : s1.readReg64 (.gpr 3#5) = base + BitVec.ofNat 64 curOff := by
      rw [hs1]; rfl
    have hx2_1 : s1.readReg64 (.gpr 2#5) = BitVec.ofNat 64 rem := by
      rw [hs1]; exact hx2
    -- Step 11: `dc zva, x3`
    have hlt_ea : (base + BitVec.ofNat 64 curOff).toNat < Arm64.USER_VA_LIMIT := by
      rw [bv64_add_ofNat_toNat (by omega)]; omega
    have hzg1 : s1.zvaGranule = .b64 := by
      unfold Arm64.CpuState.zvaGranule; rw [hfr1.cpu]; exact hzva
    have hea_eq : s1.untagDataAddr (s1.readReg64 (.gpr 3#5)) &&& s1.zvaGranule.alignMask =
        base + BitVec.ofNat 64 curOff := by
      rw [hx3_1, untagDataAddr_of_lt_userVa hlt_ea, hzg1]
      dsimp only [AsmCore.CacheLineSize.alignMask]
      apply BitVec.eq_of_toNat_eq
      change ((base + BitVec.ofNat 64 curOff) &&& 0xffffffffffffffc0#64).toNat = _
      rw [bv64_and_not63_toNat, halign64, Nat.sub_zero]
    have hcw_zva : s1.mem.canWrite (base + BitVec.ofNat 64 curOff) 64 = true :=
      memZeroedIn_canWrite hmz1 hcw (by omega)
    have hstep11 : Arm64.execInstPure (.dcZva (.gpr 3#5)) s1 =
        (s1.storeMem (Arm64.simdStoreRegs .Q128 (fun _ => 0#128) 4 0#5
          (base + BitVec.ofNat 64 curOff) s1.mem)).advancePC := by
      rw [execInstPure_dcZva]
      dsimp only
      rw [hea_eq, hzg1]
      simp only [AsmCore.CacheLineSize.bytes, AsmCore.CacheLineSize.quads, hcw_zva,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hfs11 := fetchState_of_frame hic hfr1 hmz1 hcw (by rw [hpc1]; exact hf11)
    refine monStepReachesTrace_pure_step hfr1.status hfr1.pendingMovprfx hfs11 rfl rfl rfl hstep11 hct1
      fun s2 hs2 tr2 hct2 => ?_
    have hfr2 : MemsetFrameInv s0 s2 := hs2 ▸ memsetFrameInv_advancePC (memsetFrameInv_storeMem hfr1 _)
    have hmz2 : MemZeroedIn s0.mem s2.mem base len (max hi (curOff + 64)) :=
      hs2 ▸ memZeroedIn_zva64_zero hmz1 hcw hnl hulen hcur_hi (by omega)
    have hpc2 : s2.pc = pc + 0x30#64 := by rw [hs2, Arm64.CpuState.advancePC, Arm64.CpuState.storeMem, hpc1, BitVec.add_assoc]; rfl
    have hx3_2 : s2.readReg64 (.gpr 3#5) = base + BitVec.ofNat 64 curOff := by rw [hs2]; exact hx3_1
    have hx2_2 : s2.readReg64 (.gpr 2#5) = BitVec.ofNat 64 rem := by rw [hs2]; exact hx2_1
    -- Step 12: `subs x2, x2, #0x40`
    let subRes := Arm64.AddWithCarry64 (BitVec.ofNat 64 rem) (~~~0x40#64) true
    have hstep12 : Arm64.execInstPure (.addSubImm .W64 .SUBS (.gpr 2#5) (.gpr 2#5) 0x40#12 false) s2 =
        ((s2.writeReg64 (.gpr 2#5) subRes.1).setPState subRes.2).advancePC := by
      rw [execInstPure_subsImm64, hx2_2]; rfl
    have hfs12 := fetchState_of_frame hic hfr2 hmz2 hcw (by rw [hpc2]; exact hf12)
    refine monStepReachesTrace_pure_step hfr2.status hfr2.pendingMovprfx hfs12 rfl rfl rfl hstep12 hct2
      fun s3 hs3 tr3 hct3 => ?_
    have hfr3 : MemsetFrameInv s0 s3 :=
      hs3 ▸ memsetFrameInv_advancePC (memsetFrameInv_setPState (memsetFrameInv_writeScratch hfr2 (Or.inl rfl) _) _)
    have hmz3 : MemZeroedIn s0.mem s3.mem base len (max hi (curOff + 64)) := hs3 ▸ hmz2
    have hpc3 : s3.pc = pc + 0x34#64 := by
      rw [hs3, Arm64.CpuState.advancePC, Arm64.CpuState.setPState, Arm64.CpuState.writeReg64,
          hpc2, BitVec.add_assoc]; rfl
    have hpstate3 : s3.pstate = subRes.2 := by rw [hs3]; rfl
    have hcond_hi : Arm64.ConditionHolds .HI subRes.2 = decide (64 < rem) := evalCond_hi_sub64 (by omega)
    -- Step 13: `b.hi -0xc`
    have hfs13 := fetchState_of_frame hic hfr3 hmz3 hcw (by rw [hpc3]; exact hf13)
    by_cases hgt : 64 < rem
    · have hstep13 : Arm64.execInstPure (.bCond .HI 0xfffffffffffffff4#64) s3 =
          s3.setPC (pc + 0x28#64) := by
        rw [execInstPure_bCond, hpstate3, hcond_hi, decide_eq_true hgt]
        simp only [↓reduceIte, hpc3, BitVec.add_assoc]; rfl
      refine monStepReachesTrace_pure_step hfr3.status hfr3.pendingMovprfx hfs13 rfl rfl rfl hstep13 hct3
        fun s4 hs4 tr4 hct4 => ?_
      have hfr4 : MemsetFrameInv s0 s4 := hs4 ▸ memsetFrameInv_setPC hfr3 _
      have hmz4 : MemZeroedIn s0.mem s4.mem base len (max hi (curOff + 64)) := hs4 ▸ hmz3
      have hpc4 : s4.pc = pc + 0x28#64 := by rw [hs4]; rfl
      have hx2_4 : s4.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (rem - 64) := by
        rw [hs4, Arm64.CpuState.setPC, hs3]
        change subRes.1 = BitVec.ofNat 64 (rem - 64)
        dsimp only [subRes]
        rw [addWithCarry64_sub_eq]
        apply BitVec.eq_of_toNat_eq
        have hrem_tn : (BitVec.ofNat 64 rem).toNat = rem := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have h64_tn : (0x40#64 : BitVec 64).toNat = 64 := rfl
        have hsub_tn : (BitVec.ofNat 64 (rem - 64)).toNat = rem - 64 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [bv64_sub_toNat_of_le (by rw [hrem_tn, h64_tn]; omega), hrem_tn, h64_tn, hsub_tn]
      have hx3_4 : s4.readReg64 (.gpr 3#5) + 0x40#64 = base + BitVec.ofNat 64 (curOff + 64) := by
        have hx3_3 : s3.readReg64 (.gpr 3#5) = base + BitVec.ofNat 64 curOff := by rw [hs3]; exact hx3_2
        rw [hs4]; change s3.readReg64 (.gpr 3#5) + 0x40#64 = _; rw [hx3_3]
        exact bv64_add_ofNat_add base curOff 64
      have halign64' : (base + BitVec.ofNat 64 (curOff + 64)).toNat % 64 = 0 := by
        rw [bv64_add_ofNat_toNat (by omega)]
        have h0 := halign64; rw [bv64_add_ofNat_toNat (by omega)] at h0; omega
      exact ih (rem - 64) (by omega) s4 (curOff + 64) (max hi (curOff + 64)) mon tr4
        (by omega) hx2_4 hx3_4 halign64' (by omega) (by omega) hpc4 hfr4 hmz4 hct4
    · have hstep13 : Arm64.execInstPure (.bCond .HI 0xfffffffffffffff4#64) s3 = s3.advancePC := by
        rw [execInstPure_bCond, hpstate3, hcond_hi, decide_eq_false hgt]; rfl
      refine monStepReachesTrace_pure_step hfr3.status hfr3.pendingMovprfx hfs13 rfl rfl rfl hstep13 hct3
        fun s4 hs4 tr4 hct4 => ?_
      refine Arm64.Process.MonStepReachesTrace.here
        ⟨rfl, by rw [hs4, Arm64.CpuState.advancePC, hpc3, BitVec.add_assoc]; rfl,
         hs4 ▸ memsetFrameInv_advancePC hfr3,
         ⟨max hi (curOff + 64), by omega, hs4 ▸ hmz3⟩, hct4⟩

/-- `.b128` STP loop (`stp q0, q0, [x3, #0x20]`; `stp q0, q0, [x3, #0x40]!`;
    `subs x2, x2, #0x40`; `b.hi -0xc`). -/
private theorem stp128_loop_reaches {s0 : Arm64.State} {base pc : BitVec 64} {len : Nat}
    (hic : ∀ a, s0.icache a = .synced)
    (hcw : s0.mem.canWrite base len = true)
    (hnl : ∀ a, s0.mem.isLazyFree a = false)
    (hv0 : s0.readVReg128 0#5 = 0#128)
    (hlim : base.toNat + len ≤ Arm64.USER_VA_LIMIT)
    (hf20 : Arm64.Program.pureMem.fetchMem s0.mem (pc + 0x50#64) =
      some (.stpSimd .Q128 0#5 0#5 (.Offset (.gpr 3#5) 0x20#64)))
    (hf21 : Arm64.Program.pureMem.fetchMem s0.mem (pc + 0x54#64) =
      some (.stpSimd .Q128 0#5 0#5 (.PreIndex (.gpr 3#5) 0x40#64)))
    (hf22 : Arm64.Program.pureMem.fetchMem s0.mem (pc + 0x58#64) =
      some (.addSubImm .W64 .SUBS (.gpr 2#5) (.gpr 2#5) 0x40#12 false))
    (hf23 : Arm64.Program.pureMem.fetchMem s0.mem (pc + 0x5c#64) =
      some (.bCond .HI 0xfffffffffffffff4#64)) :
    ∀ (rem : Nat) (s : Arm64.State) (curOff hi : Nat) (mon : Bool) (tr : List Arm64.Effect),
      0 < rem →
      s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 rem →
      s.readReg64 (.gpr 3#5) + 0x20#64 = base + BitVec.ofNat 64 curOff →
      curOff ≤ hi →
      curOff + 64 + rem = len →
      s.pc = pc + 0x50#64 →
      MemsetFrameInv s0 s →
      MemZeroedIn s0.mem s.mem base len hi →
      (AsmCore.ctTrace? tr).isSome = true →
      Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
        (fun mon' sf tr' => mon' = mon ∧
          sf.pc = pc + 0x60#64 ∧
          MemsetFrameInv s0 sf ∧
          (∃ hi', len - 64 ≤ hi' ∧ MemZeroedIn s0.mem sf.mem base len hi') ∧
          (AsmCore.ctTrace? tr').isSome = true) mon s tr := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro s curOff hi mon tr hrem_pos hx2 hx3 hcur_hi hsum hpc hfr hmz hct_tr
    have huv : Arm64.USER_VA_LIMIT < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT; omega
    have hulen : len < 2 ^ 64 := by omega
    -- Step 20: `stp q0, q0, [x3, #0x20]`
    obtain ⟨hstep20, hmz1_raw⟩ :=
      execInstPure_stpQ0_offset hfr hmz hcw hnl hv0 hlim hx3 hcur_hi (by omega)
    have hfs20 := fetchState_of_frame hic hfr hmz hcw (by rw [hpc]; exact hf20)
    refine monStepReachesTrace_pure_step hfr.status hfr.pendingMovprfx hfs20 rfl rfl rfl hstep20 hct_tr
      fun s1 hs1 tr1 hct1 => ?_
    have hfr1 : MemsetFrameInv s0 s1 := hs1 ▸ memsetFrameInv_advancePC (memsetFrameInv_storeMem hfr _)
    have hmz1 : MemZeroedIn s0.mem s1.mem base len (max hi (curOff + 32)) := hs1 ▸ hmz1_raw
    have hpc1 : s1.pc = pc + 0x54#64 := by rw [hs1, Arm64.CpuState.advancePC, Arm64.CpuState.storeMem, hpc, BitVec.add_assoc]; rfl
    have hx3_1 : s1.readReg64 (.gpr 3#5) + 0x20#64 = base + BitVec.ofNat 64 curOff := by rw [hs1]; exact hx3
    have hx2_1 : s1.readReg64 (.gpr 2#5) = BitVec.ofNat 64 rem := by rw [hs1]; exact hx2
    -- Step 21: `stp q0, q0, [x3, #0x40]!`
    have haddr21 : s1.readReg64 (.gpr 3#5) + 0x40#64 = base + BitVec.ofNat 64 (curOff + 32) := by
      have h1 : s1.readReg64 (.gpr 3#5) + 0x40#64 = (s1.readReg64 (.gpr 3#5) + 0x20#64) + 0x20#64 := by
        rw [BitVec.add_assoc]; rfl
      rw [h1, hx3_1]; exact bv64_add_ofNat_add base curOff 32
    have hadd16 : (base + BitVec.ofNat 64 (curOff + 32)) + 16#64 =
        base + BitVec.ofNat 64 (curOff + 48) := bv64_add_ofNat_add base (curOff + 32) 16
    have hlt1 : (base + BitVec.ofNat 64 (curOff + 32)).toNat < Arm64.USER_VA_LIMIT := by
      rw [bv64_add_ofNat_toNat (by omega)]; omega
    have hlt2 : (base + BitVec.ofNat 64 (curOff + 48)).toNat < Arm64.USER_VA_LIMIT := by
      rw [bv64_add_ofNat_toNat (by omega)]; omega
    have hu1 := untagDataAddr_of_lt_userVa (s := s1) hlt1
    have hu2 := untagDataAddr_of_lt_userVa (s := s1) hlt2
    have hcw1 : s1.mem.canWrite (base + BitVec.ofNat 64 (curOff + 32)) 16 = true :=
      memZeroedIn_canWrite hmz1 hcw (by omega)
    have hcw2 : s1.mem.canWrite (base + BitVec.ofNat 64 (curOff + 48)) 16 = true :=
      memZeroedIn_canWrite hmz1 hcw (by omega)
    have hv0s1 : s1.readVReg128 0#5 = 0#128 := by
      simpa [Arm64.CpuState.readVReg128, hfr1.vregs] using hv0
    let m21 := (s1.mem.write128 (base + BitVec.ofNat 64 (curOff + 32)) 0#128).write128
      (base + BitVec.ofNat 64 (curOff + 48)) 0#128
    have hstep21 : Arm64.execInstPure (.stpSimd .Q128 0#5 0#5 (.PreIndex (.gpr 3#5) 0x40#64)) s1 =
        ((s1.storeMem m21).writeReg64 (.gpr 3#5) (base + BitVec.ofNat 64 (curOff + 32))).advancePC := by
      rw [execInstPure_stpSimdQ128_pre]
      dsimp only [m21]
      rw [haddr21, hadd16, hu1, hu2, hcw1, hcw2, hv0s1]; rfl
    have hfs21 := fetchState_of_frame hic hfr1 hmz1 hcw (by rw [hpc1]; exact hf21)
    refine monStepReachesTrace_pure_step hfr1.status hfr1.pendingMovprfx hfs21 rfl rfl rfl hstep21 hct1
      fun s2 hs2 tr2 hct2 => ?_
    have hfr2 : MemsetFrameInv s0 s2 :=
      hs2 ▸ memsetFrameInv_advancePC (memsetFrameInv_writeScratch (memsetFrameInv_storeMem hfr1 _) (Or.inr (Or.inl rfl)) _)
    have hmz2 : MemZeroedIn s0.mem s2.mem base len (max hi (curOff + 64)) := by
      rw [hs2]
      have hm_a := memZeroedIn_write128_zero (off := curOff + 32) hmz1 hcw hnl hulen (by omega) (by omega)
      have hm_b := memZeroedIn_write128_zero (off := curOff + 48) hm_a hcw hnl hulen (by omega) (by omega)
      have hmax : max (max (max hi (curOff + 32)) (curOff + 32 + 16)) (curOff + 48 + 16) =
          max hi (curOff + 64) := by omega
      rwa [hmax] at hm_b
    have hpc2 : s2.pc = pc + 0x58#64 := by
      rw [hs2, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg64, Arm64.CpuState.storeMem,
          hpc1, BitVec.add_assoc]; rfl
    have hx3_2 : s2.readReg64 (.gpr 3#5) = base + BitVec.ofNat 64 (curOff + 32) := by rw [hs2]; rfl
    have hx2_2 : s2.readReg64 (.gpr 2#5) = BitVec.ofNat 64 rem := by rw [hs2]; exact hx2_1
    -- Step 22: `subs x2, x2, #0x40`
    let subRes := Arm64.AddWithCarry64 (BitVec.ofNat 64 rem) (~~~0x40#64) true
    have hstep22 : Arm64.execInstPure (.addSubImm .W64 .SUBS (.gpr 2#5) (.gpr 2#5) 0x40#12 false) s2 =
        ((s2.writeReg64 (.gpr 2#5) subRes.1).setPState subRes.2).advancePC := by
      rw [execInstPure_subsImm64, hx2_2]; rfl
    have hfs22 := fetchState_of_frame hic hfr2 hmz2 hcw (by rw [hpc2]; exact hf22)
    refine monStepReachesTrace_pure_step hfr2.status hfr2.pendingMovprfx hfs22 rfl rfl rfl hstep22 hct2
      fun s3 hs3 tr3 hct3 => ?_
    have hfr3 : MemsetFrameInv s0 s3 :=
      hs3 ▸ memsetFrameInv_advancePC (memsetFrameInv_setPState (memsetFrameInv_writeScratch hfr2 (Or.inl rfl) _) _)
    have hmz3 : MemZeroedIn s0.mem s3.mem base len (max hi (curOff + 64)) := hs3 ▸ hmz2
    have hpc3 : s3.pc = pc + 0x5c#64 := by
      rw [hs3, Arm64.CpuState.advancePC, Arm64.CpuState.setPState, Arm64.CpuState.writeReg64,
          hpc2, BitVec.add_assoc]; rfl
    have hpstate3 : s3.pstate = subRes.2 := by rw [hs3]; rfl
    have hcond_hi : Arm64.ConditionHolds .HI subRes.2 = decide (64 < rem) := evalCond_hi_sub64 (by omega)
    -- Step 23: `b.hi -0xc`
    have hfs23 := fetchState_of_frame hic hfr3 hmz3 hcw (by rw [hpc3]; exact hf23)
    by_cases hgt : 64 < rem
    · have hstep23 : Arm64.execInstPure (.bCond .HI 0xfffffffffffffff4#64) s3 =
          s3.setPC (pc + 0x50#64) := by
        rw [execInstPure_bCond, hpstate3, hcond_hi, decide_eq_true hgt]
        simp only [↓reduceIte, hpc3, BitVec.add_assoc]; rfl
      refine monStepReachesTrace_pure_step hfr3.status hfr3.pendingMovprfx hfs23 rfl rfl rfl hstep23 hct3
        fun s4 hs4 tr4 hct4 => ?_
      have hfr4 : MemsetFrameInv s0 s4 := hs4 ▸ memsetFrameInv_setPC hfr3 _
      have hmz4 : MemZeroedIn s0.mem s4.mem base len (max hi (curOff + 64)) := hs4 ▸ hmz3
      have hpc4 : s4.pc = pc + 0x50#64 := by rw [hs4]; rfl
      have hx2_4 : s4.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (rem - 64) := by
        rw [hs4, Arm64.CpuState.setPC, hs3]
        change subRes.1 = BitVec.ofNat 64 (rem - 64)
        dsimp only [subRes]
        rw [addWithCarry64_sub_eq]
        apply BitVec.eq_of_toNat_eq
        have hrem_tn : (BitVec.ofNat 64 rem).toNat = rem := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have h64_tn : (0x40#64 : BitVec 64).toNat = 64 := rfl
        have hsub_tn : (BitVec.ofNat 64 (rem - 64)).toNat = rem - 64 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [bv64_sub_toNat_of_le (by rw [hrem_tn, h64_tn]; omega), hrem_tn, h64_tn, hsub_tn]
      have hx3_4 : s4.readReg64 (.gpr 3#5) + 0x20#64 = base + BitVec.ofNat 64 (curOff + 64) := by
        have hx3_3 : s3.readReg64 (.gpr 3#5) = base + BitVec.ofNat 64 (curOff + 32) := by rw [hs3]; exact hx3_2
        rw [hs4]; change s3.readReg64 (.gpr 3#5) + 0x20#64 = _; rw [hx3_3]
        exact bv64_add_ofNat_add base (curOff + 32) 32
      exact ih (rem - 64) (by omega) s4 (curOff + 64) (max hi (curOff + 64)) mon tr4
        (by omega) hx2_4 hx3_4 (by omega) (by omega) hpc4 hfr4 hmz4 hct4
    · have hstep23 : Arm64.execInstPure (.bCond .HI 0xfffffffffffffff4#64) s3 = s3.advancePC := by
        rw [execInstPure_bCond, hpstate3, hcond_hi, decide_eq_false hgt]; rfl
      refine monStepReachesTrace_pure_step hfr3.status hfr3.pendingMovprfx hfs23 rfl rfl rfl hstep23 hct3
        fun s4 hs4 tr4 hct4 => ?_
      refine Arm64.Process.MonStepReachesTrace.here
        ⟨rfl, by rw [hs4, Arm64.CpuState.advancePC, hpc3, BitVec.add_assoc]; rfl,
         hs4 ▸ memsetFrameInv_advancePC hfr3,
         ⟨max hi (curOff + 64), by omega, hs4 ▸ hmz3⟩, hct4⟩

/-- Path A (`.b64`): slots 0..16 (`mrs` -> `b.ne` not taken -> `str`/`stp` -> `zva64_loop` -> `epilogue`). -/
private theorem pathA_b64_reaches {s : Arm64.State} {base pc : BitVec 64} {len : Nat}
    {mon : Bool} {tr : List Arm64.Effect}
    (hrun : s.status = .Running)
    (hmp : s.sve.pendingMovprfx = none)
    (hic : ∀ a, s.icache a = .synced)
    (hzva : s.cpu.zvaGranule = .b64)
    (hcw : s.mem.canWrite base len = true)
    (hnl : ∀ a, s.mem.isLazyFree a = false)
    (hv0 : s.readVReg128 0#5 = 0#128)
    (hpc : s.pc = pc)
    (hbase : base = s.readReg64 (.gpr 3#5) + 0x10#64)
    (hx3_mod16 : (s.readReg64 (.gpr 3#5)).toNat % 16 = 0)
    (hlen_ge : 0x90 ≤ len)
    (hx3_lim : (s.readReg64 (.gpr 3#5)).toNat + (len + 0x10) ≤ Arm64.USER_VA_LIMIT)
    (hx4 : s.readReg64 (.gpr 4#5) = base + BitVec.ofNat 64 len)
    (hf0 : Arm64.Program.pureMem.fetchMem s.mem pc = some (.sysReg true 0x5807#15 (.gpr 5#5)))
    (hf1 : Arm64.Program.pureMem.fetchMem s.mem (pc + 0x04#64) = some (.logicalImm .W64 .AND (.gpr 5#5) (.gpr 5#5) 0x1f#64))
    (hf2 : Arm64.Program.pureMem.fetchMem s.mem (pc + 0x08#64) = some (.addSubImm .W64 .SUBS .xzr (.gpr 5#5) 4#12 false))
    (hf3 : Arm64.Program.pureMem.fetchMem s.mem (pc + 0x0c#64) = some (.bCond .NE 0x38#64))
    (hf4 : Arm64.Program.pureMem.fetchMem s.mem (pc + 0x10#64) = some (.strSimd .Q128 0#5 (.Offset (.gpr 3#5) 0x10#64)))
    (hf5 : Arm64.Program.pureMem.fetchMem s.mem (pc + 0x14#64) = some (.stpSimd .Q128 0#5 0#5 (.Offset (.gpr 3#5) 0x20#64)))
    (hf6 : Arm64.Program.pureMem.fetchMem s.mem (pc + 0x18#64) = some (.logicalImm .W64 .AND (.gpr 3#5) (.gpr 3#5) 0xffffffffffffffc0#64))
    (hf7 : Arm64.Program.pureMem.fetchMem s.mem (pc + 0x1c#64) = some (.addSubShift .W64 .SUB (.gpr 2#5) (.gpr 4#5) (.gpr 3#5) .LSL 0))
    (hf8 : Arm64.Program.pureMem.fetchMem s.mem (pc + 0x20#64) = some (.addSubImm .W64 .SUB (.gpr 2#5) (.gpr 2#5) 0x80#12 false))
    (hf9 : Arm64.Program.pureMem.fetchMem s.mem (pc + 0x24#64) = some .nop)
    (hf10 : Arm64.Program.pureMem.fetchMem s.mem (pc + 0x28#64) = some (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 3#5) 0x40#12 false))
    (hf11 : Arm64.Program.pureMem.fetchMem s.mem (pc + 0x2c#64) = some (.dcZva (.gpr 3#5)))
    (hf12 : Arm64.Program.pureMem.fetchMem s.mem (pc + 0x30#64) = some (.addSubImm .W64 .SUBS (.gpr 2#5) (.gpr 2#5) 0x40#12 false))
    (hf13 : Arm64.Program.pureMem.fetchMem s.mem (pc + 0x34#64) = some (.bCond .HI 0xfffffffffffffff4#64))
    (hf14 : Arm64.Program.pureMem.fetchMem s.mem (pc + 0x38#64) = some (.stpSimd .Q128 0#5 0#5 (.Offset (.gpr 4#5) 0xffffffffffffffc0#64)))
    (hf15 : Arm64.Program.pureMem.fetchMem s.mem (pc + 0x3c#64) = some (.stpSimd .Q128 0#5 0#5 (.Offset (.gpr 4#5) 0xffffffffffffffe0#64)))
    (hf16 : Arm64.Program.pureMem.fetchMem s.mem (pc + 0x40#64) = some (.ret (.gpr 30#5)))
    (hct_tr : (AsmCore.ctTrace? tr).isSome = true) :
    Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
      (fun mon' sf tr' => mon' = mon ∧
        sf.pc = s.readReg64 (.gpr 30#5) ∧
        sf.mem = s.mem.zeroNonFrozen base len ∧
        sf.exclMon = none ∧
        MemsetFrameInv s sf ∧
        (AsmCore.ctTrace? tr').isSome = true) mon s tr := by
  have huv : Arm64.USER_VA_LIMIT < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT; omega
  have hbase_toNat : base.toNat = (s.readReg64 (.gpr 3#5)).toNat + 0x10 := by
    rw [hbase, bv64_add_ofNat_toNat (by omega)]
  have hbase_lim : base.toNat + len ≤ Arm64.USER_VA_LIMIT := by omega
  have hfr0 := memsetFrameInv_refl hrun hmp
  have hmz0 := memZeroedIn_init s.mem base len
  -- Slot 0: `mrs x5, DCZID_EL0`
  have hstep0 : Arm64.execInstPure (.sysReg true 0x5807#15 (.gpr 5#5)) s =
      (s.writeReg64 (.gpr 5#5) 4#64).advancePC := by
    rw [execInstPure_mrsDczid]
    simp only [Arm64.CpuState.zvaGranule, hzva, Arm64.dczidVal, AsmCore.CacheLineSize.log2Words]
  have hfs0 := fetchState_of_frame hic hfr0 hmz0 hcw (by rw [hpc]; exact hf0)
  refine monStepReachesTrace_pure_step hfr0.status hfr0.pendingMovprfx hfs0 (by decide) rfl rfl hstep0 hct_tr
    fun s1 hs1 tr1 hct1 => ?_
  have hfr1 : MemsetFrameInv s s1 := hs1 ▸ memsetFrameInv_advancePC (memsetFrameInv_writeScratch hfr0 (Or.inr (Or.inr rfl)) _)
  have hmz1 : MemZeroedIn s.mem s1.mem base len 0 := hs1 ▸ hmz0
  have hpc1 : s1.pc = pc + 0x04#64 := by rw [hs1, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg64, hpc]
  have hx5_1 : s1.readReg64 (.gpr 5#5) = 4#64 := by rw [hs1]; rfl
  have hx3_1 : s1.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 3#5) := by rw [hs1]; rfl
  -- Slot 1: `and x5, x5, #0x1f`
  have hstep1 : Arm64.execInstPure (.logicalImm .W64 .AND (.gpr 5#5) (.gpr 5#5) 0x1f#64) s1 =
      (s1.writeReg64 (.gpr 5#5) 4#64).advancePC := by
    rw [execInstPure_andImm64, hx5_1]; rfl
  have hfs1 := fetchState_of_frame hic hfr1 hmz1 hcw (by rw [hpc1]; exact hf1)
  refine monStepReachesTrace_pure_step hfr1.status hfr1.pendingMovprfx hfs1 rfl rfl rfl hstep1 hct1
    fun s2 hs2 tr2 hct2 => ?_
  have hfr2 : MemsetFrameInv s s2 := hs2 ▸ memsetFrameInv_advancePC (memsetFrameInv_writeScratch hfr1 (Or.inr (Or.inr rfl)) _)
  have hmz2 : MemZeroedIn s.mem s2.mem base len 0 := hs2 ▸ hmz1
  have hpc2 : s2.pc = pc + 0x08#64 := by rw [hs2, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg64, hpc1, BitVec.add_assoc]; rfl
  have hx5_2 : s2.readReg64 (.gpr 5#5) = 4#64 := by rw [hs2]; rfl
  have hx3_2 : s2.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 3#5) := by rw [hs2]; exact hx3_1
  -- Slot 2: `cmp x5, #4`
  have hstep2 : Arm64.execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr 5#5) 4#12 false) s2 =
      (s2.setPState (Arm64.AddWithCarry64 4#64 (~~~4#64) true).2).advancePC := by
    rw [execInstPure_cmpImm64, hx5_2]; rfl
  have hfs2 := fetchState_of_frame hic hfr2 hmz2 hcw (by rw [hpc2]; exact hf2)
  refine monStepReachesTrace_pure_step hfr2.status hfr2.pendingMovprfx hfs2 rfl rfl rfl hstep2 hct2
    fun s3 hs3 tr3 hct3 => ?_
  have hfr3 : MemsetFrameInv s s3 := hs3 ▸ memsetFrameInv_advancePC (memsetFrameInv_setPState hfr2 _)
  have hmz3 : MemZeroedIn s.mem s3.mem base len 0 := hs3 ▸ hmz2
  have hpc3 : s3.pc = pc + 0x0c#64 := by rw [hs3, Arm64.CpuState.advancePC, Arm64.CpuState.setPState, hpc2, BitVec.add_assoc]; rfl
  have hx3_3 : s3.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 3#5) := by rw [hs3]; exact hx3_2
  -- Slot 3: `b.ne +0x38` (NOT taken)
  have hstep3 : Arm64.execInstPure (.bCond .NE 0x38#64) s3 = s3.advancePC := by
    rw [execInstPure_bCond]
    have hp3 : s3.pstate = (Arm64.AddWithCarry64 4#64 (~~~4#64) true).2 := by rw [hs3]; rfl
    have hne_f : Arm64.ConditionHolds .NE (Arm64.AddWithCarry64 4#64 (~~~4#64) true).2 = false := by decide
    rw [hp3, hne_f]; rfl
  have hfs3 := fetchState_of_frame hic hfr3 hmz3 hcw (by rw [hpc3]; exact hf3)
  refine monStepReachesTrace_pure_step hfr3.status hfr3.pendingMovprfx hfs3 rfl rfl rfl hstep3 hct3
    fun s4 hs4 tr4 hct4 => ?_
  have hfr4 : MemsetFrameInv s s4 := hs4 ▸ memsetFrameInv_advancePC hfr3
  have hmz4 : MemZeroedIn s.mem s4.mem base len 0 := hs4 ▸ hmz3
  have hpc4 : s4.pc = pc + 0x10#64 := by rw [hs4, Arm64.CpuState.advancePC, hpc3, BitVec.add_assoc]; rfl
  have hx3_4 : s4.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 3#5) := by rw [hs4]; exact hx3_3
  -- Slot 4: `str q0, [x3, #0x10]`
  have hu_b0 : s4.untagDataAddr base = base := untagDataAddr_of_lt_userVa (by omega)
  have hcw_b0 : s4.mem.canWrite base 16 = true := by
    simpa using memZeroedIn_canWrite hmz4 hcw (off := 0) (w := 16) (by omega)
  have hv0_4 : s4.readVReg128 0#5 = 0#128 := by
    simpa [Arm64.CpuState.readVReg128, hfr4.vregs] using hv0
  have hstep4 : Arm64.execInstPure (.strSimd .Q128 0#5 (.Offset (.gpr 3#5) 0x10#64)) s4 =
      (s4.storeMem (s4.mem.write128 base 0#128)).advancePC := by
    rw [execInstPure_strSimdQ128_offset]
    dsimp only
    rw [hx3_4, ← hbase, hu_b0, hcw_b0, hv0_4]; rfl
  have hfs4 := fetchState_of_frame hic hfr4 hmz4 hcw (by rw [hpc4]; exact hf4)
  refine monStepReachesTrace_pure_step hfr4.status hfr4.pendingMovprfx hfs4 rfl rfl rfl hstep4 hct4
    fun s5 hs5 tr5 hct5 => ?_
  have hfr5 : MemsetFrameInv s s5 := hs5 ▸ memsetFrameInv_advancePC (memsetFrameInv_storeMem hfr4 _)
  have hmz5 : MemZeroedIn s.mem s5.mem base len 16 := by
    rw [hs5]
    dsimp only [Arm64.CpuState.advancePC, Arm64.CpuState.storeMem]
    have h := memZeroedIn_write128_zero (off := 0) hmz4 hcw hnl (by omega) (by omega) (by omega)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      show max 0 (0 + 16) = 16 from rfl] using h
  have hpc5 : s5.pc = pc + 0x14#64 := by rw [hs5, Arm64.CpuState.advancePC, Arm64.CpuState.storeMem, hpc4, BitVec.add_assoc]; rfl
  have hx3_5 : s5.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 3#5) := by rw [hs5]; exact hx3_4
  -- Slot 5: `stp q0, q0, [x3, #0x20]`
  have haddr5 : s5.readReg64 (.gpr 3#5) + 0x20#64 = base + BitVec.ofNat 64 16 := by
    rw [hx3_5, hbase, BitVec.add_assoc]; rfl
  obtain ⟨hstep5, hmz6_raw⟩ :=
    execInstPure_stpQ0_offset hfr5 hmz5 hcw hnl hv0 hbase_lim haddr5 (by omega) (by omega)
  have hfs5 := fetchState_of_frame hic hfr5 hmz5 hcw (by rw [hpc5]; exact hf5)
  refine monStepReachesTrace_pure_step hfr5.status hfr5.pendingMovprfx hfs5 rfl rfl rfl hstep5 hct5
    fun s6 hs6 tr6 hct6 => ?_
  have hfr6 : MemsetFrameInv s s6 := hs6 ▸ memsetFrameInv_advancePC (memsetFrameInv_storeMem hfr5 _)
  have hmz6 : MemZeroedIn s.mem s6.mem base len 48 := hs6 ▸ hmz6_raw
  have hpc6 : s6.pc = pc + 0x18#64 := by rw [hs6, Arm64.CpuState.advancePC, Arm64.CpuState.storeMem, hpc5, BitVec.add_assoc]; rfl
  have hx3_6 : s6.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 3#5) := by rw [hs6]; exact hx3_5
  -- Slot 6: `and x3, x3, #~63`
  let x3Al := s.readReg64 (.gpr 3#5) &&& 0xffffffffffffffc0#64
  have hstep6 : Arm64.execInstPure (.logicalImm .W64 .AND (.gpr 3#5) (.gpr 3#5) 0xffffffffffffffc0#64) s6 =
      (s6.writeReg64 (.gpr 3#5) x3Al).advancePC := by
    rw [execInstPure_andImm64, hx3_6]
  have hfs6 := fetchState_of_frame hic hfr6 hmz6 hcw (by rw [hpc6]; exact hf6)
  refine monStepReachesTrace_pure_step hfr6.status hfr6.pendingMovprfx hfs6 rfl rfl rfl hstep6 hct6
    fun s7 hs7 tr7 hct7 => ?_
  have hfr7 : MemsetFrameInv s s7 := hs7 ▸ memsetFrameInv_advancePC (memsetFrameInv_writeScratch hfr6 (Or.inr (Or.inl rfl)) _)
  have hmz7 : MemZeroedIn s.mem s7.mem base len 48 := hs7 ▸ hmz6
  have hpc7 : s7.pc = pc + 0x1c#64 := by rw [hs7, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg64, hpc6, BitVec.add_assoc]; rfl
  have hx3_7 : s7.readReg64 (.gpr 3#5) = x3Al := by rw [hs7]; rfl
  have hx4_7 : s7.readReg64 (.gpr 4#5) = base + BitVec.ofNat 64 len := by
    have h4 := hfr7.regsOther 4#5 (by decide) (by decide) (by decide)
    simpa [Arm64.CpuState.readReg64, h4] using hx4
  -- Slot 7: `sub x2, x4, x3`
  let rMod := (s.readReg64 (.gpr 3#5)).toNat % 64
  have hrMod_le : rMod ≤ 48 := by omega
  have hx3Al_toNat : x3Al.toNat = (s.readReg64 (.gpr 3#5)).toNat - rMod := bv64_and_not63_toNat _
  have hdiff7 : (base + BitVec.ofNat 64 len) - x3Al = BitVec.ofNat 64 (len + 16 + rMod) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_sub_toNat_of_le (by rw [bv64_add_ofNat_toNat (by omega)]; omega),
        bv64_add_ofNat_toNat (by omega), hx3Al_toNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hstep7 : Arm64.execInstPure (.addSubShift .W64 .SUB (.gpr 2#5) (.gpr 4#5) (.gpr 3#5) .LSL 0) s7 =
      (s7.writeReg64 (.gpr 2#5) (BitVec.ofNat 64 (len + 16 + rMod))).advancePC := by
    rw [execInstPure_subShift0, hx4_7, hx3_7, hdiff7]
  have hfs7 := fetchState_of_frame hic hfr7 hmz7 hcw (by rw [hpc7]; exact hf7)
  refine monStepReachesTrace_pure_step hfr7.status hfr7.pendingMovprfx hfs7 rfl rfl rfl hstep7 hct7
    fun s8 hs8 tr8 hct8 => ?_
  have hfr8 : MemsetFrameInv s s8 := hs8 ▸ memsetFrameInv_advancePC (memsetFrameInv_writeScratch hfr7 (Or.inl rfl) _)
  have hmz8 : MemZeroedIn s.mem s8.mem base len 48 := hs8 ▸ hmz7
  have hpc8 : s8.pc = pc + 0x20#64 := by rw [hs8, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg64, hpc7, BitVec.add_assoc]; rfl
  have hx2_8 : s8.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (len + 16 + rMod) := by rw [hs8]; rfl
  have hx3_8 : s8.readReg64 (.gpr 3#5) = x3Al := by rw [hs8]; exact hx3_7
  -- Slot 8: `sub x2, x2, #0x80`
  have hstep8 : Arm64.execInstPure (.addSubImm .W64 .SUB (.gpr 2#5) (.gpr 2#5) 0x80#12 false) s8 =
      (s8.writeReg64 (.gpr 2#5) (BitVec.ofNat 64 (len + rMod - 112))).advancePC := by
    rw [execInstPure_subImm64, addWithCarry64_sub_eq, hx2_8]
    congr 2
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 64 (len + 16 + rMod) - 0x80#64).toNat = _
    have h1 : (BitVec.ofNat 64 (len + 16 + rMod)).toNat = len + 16 + rMod := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h2 : (0x80#64 : BitVec 64).toNat = 128 := rfl
    have h3 : (BitVec.ofNat 64 (len + rMod - 112)).toNat = len + rMod - 112 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [bv64_sub_toNat_of_le (by rw [h1, h2]; omega), h1, h2, h3]; omega
  have hfs8 := fetchState_of_frame hic hfr8 hmz8 hcw (by rw [hpc8]; exact hf8)
  refine monStepReachesTrace_pure_step hfr8.status hfr8.pendingMovprfx hfs8 rfl rfl rfl hstep8 hct8
    fun s9 hs9 tr9 hct9 => ?_
  have hfr9 : MemsetFrameInv s s9 := hs9 ▸ memsetFrameInv_advancePC (memsetFrameInv_writeScratch hfr8 (Or.inl rfl) _)
  have hmz9 : MemZeroedIn s.mem s9.mem base len 48 := hs9 ▸ hmz8
  have hpc9 : s9.pc = pc + 0x24#64 := by rw [hs9, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg64, hpc8, BitVec.add_assoc]; rfl
  have hx2_9 : s9.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (len + rMod - 112) := by rw [hs9]; rfl
  have hx3_9 : s9.readReg64 (.gpr 3#5) = x3Al := by rw [hs9]; exact hx3_8
  -- Slot 9: `nop`
  have hstep9 : Arm64.execInstPure .nop s9 = s9.advancePC := rfl
  have hfs9 := fetchState_of_frame hic hfr9 hmz9 hcw (by rw [hpc9]; exact hf9)
  refine monStepReachesTrace_pure_step hfr9.status hfr9.pendingMovprfx hfs9 rfl rfl rfl hstep9 hct9
    fun s10 hs10 tr10 hct10 => ?_
  have hfr10 : MemsetFrameInv s s10 := hs10 ▸ memsetFrameInv_advancePC hfr9
  have hmz10 : MemZeroedIn s.mem s10.mem base len 48 := hs10 ▸ hmz9
  have hpc10 : s10.pc = pc + 0x28#64 := by rw [hs10, Arm64.CpuState.advancePC, hpc9, BitVec.add_assoc]; rfl
  have hx2_10 : s10.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (len + rMod - 112) := by rw [hs10]; exact hx2_9
  have hx3_10 : s10.readReg64 (.gpr 3#5) + 0x40#64 = base + BitVec.ofNat 64 (48 - rMod) := by
    have h3 : s10.readReg64 (.gpr 3#5) = x3Al := by rw [hs10]; exact hx3_9
    rw [h3]; apply BitVec.eq_of_toNat_eq
    rw [bv64_add_ofNat_toNat (by omega), bv64_add_ofNat_toNat (by omega),
        hx3Al_toNat, hbase_toNat]; omega
  have halign64_init : (base + BitVec.ofNat 64 (48 - rMod)).toNat % 64 = 0 := by
    rw [bv64_add_ofNat_toNat (by omega), hbase_toNat]; omega
  -- ZVA loop + shared epilogue
  have hloop := zva64_loop_reaches hic hcw hnl hzva hbase_lim hf10 hf11 hf12 hf13
    (len + rMod - 112) s10 (48 - rMod) 48 mon tr10
    (by omega) hx2_10 hx3_10 halign64_init (by omega) (by omega) hpc10 hfr10 hmz10 hct10
  refine monStepReachesTrace_bind hloop ?_
  rintro mon' se tr_e ⟨rfl, hpc_e, hfr_e, ⟨hi_e, hhi_e, hmz_e⟩, hct_e⟩
  have hfe1 : Arm64.Program.pureMem.fetchMem s.mem ((pc + 0x38#64) + 4#64) =
      some (.stpSimd .Q128 0#5 0#5 (.Offset (.gpr 4#5) 0xffffffffffffffe0#64)) := by
    rw [BitVec.add_assoc]; exact hf15
  have hfe2 : Arm64.Program.pureMem.fetchMem s.mem ((pc + 0x38#64) + 8#64) =
      some (.ret (.gpr 30#5)) := by
    rw [BitVec.add_assoc]; exact hf16
  exact epilogue_reaches hic hcw hnl hv0 hx4 (by omega) hbase_lim hfr_e hmz_e hhi_e hpc_e
    hf14 hfe1 hfe2 hct_e

/-- Path B (`.b128`): slots 0..3 -> `b.ne +0x38` taken -> slots 17..26 (`stp128_loop` -> `epilogue`). -/
private theorem pathB_b128_reaches {s : Arm64.State} {base pc : BitVec 64} {len : Nat}
    {mon : Bool} {tr : List Arm64.Effect}
    (hrun : s.status = .Running)
    (hmp : s.sve.pendingMovprfx = none)
    (hic : ∀ a, s.icache a = .synced)
    (hzva : s.cpu.zvaGranule = .b128)
    (hcw : s.mem.canWrite base len = true)
    (hnl : ∀ a, s.mem.isLazyFree a = false)
    (hv0 : s.readVReg128 0#5 = 0#128)
    (hpc : s.pc = pc)
    (hbase : base = s.readReg64 (.gpr 3#5) + 0x10#64)
    (hlen_ge : 0x90 ≤ len)
    (hx3_lim : (s.readReg64 (.gpr 3#5)).toNat + (len + 0x10) ≤ Arm64.USER_VA_LIMIT)
    (hx4 : s.readReg64 (.gpr 4#5) = base + BitVec.ofNat 64 len)
    (hf0 : Arm64.Program.pureMem.fetchMem s.mem pc = some (.sysReg true 0x5807#15 (.gpr 5#5)))
    (hf1 : Arm64.Program.pureMem.fetchMem s.mem (pc + 0x04#64) = some (.logicalImm .W64 .AND (.gpr 5#5) (.gpr 5#5) 0x1f#64))
    (hf2 : Arm64.Program.pureMem.fetchMem s.mem (pc + 0x08#64) = some (.addSubImm .W64 .SUBS .xzr (.gpr 5#5) 4#12 false))
    (hf3 : Arm64.Program.pureMem.fetchMem s.mem (pc + 0x0c#64) = some (.bCond .NE 0x38#64))
    (hf17 : Arm64.Program.pureMem.fetchMem s.mem (pc + 0x44#64) = some (.addSubShift .W64 .SUB (.gpr 2#5) (.gpr 4#5) (.gpr 3#5) .LSL 0))
    (hf18 : Arm64.Program.pureMem.fetchMem s.mem (pc + 0x48#64) = some (.addSubImm .W64 .SUB (.gpr 3#5) (.gpr 3#5) 0x10#12 false))
    (hf19 : Arm64.Program.pureMem.fetchMem s.mem (pc + 0x4c#64) = some (.addSubImm .W64 .SUB (.gpr 2#5) (.gpr 2#5) 0x50#12 false))
    (hf20 : Arm64.Program.pureMem.fetchMem s.mem (pc + 0x50#64) = some (.stpSimd .Q128 0#5 0#5 (.Offset (.gpr 3#5) 0x20#64)))
    (hf21 : Arm64.Program.pureMem.fetchMem s.mem (pc + 0x54#64) = some (.stpSimd .Q128 0#5 0#5 (.PreIndex (.gpr 3#5) 0x40#64)))
    (hf22 : Arm64.Program.pureMem.fetchMem s.mem (pc + 0x58#64) = some (.addSubImm .W64 .SUBS (.gpr 2#5) (.gpr 2#5) 0x40#12 false))
    (hf23 : Arm64.Program.pureMem.fetchMem s.mem (pc + 0x5c#64) = some (.bCond .HI 0xfffffffffffffff4#64))
    (hf24 : Arm64.Program.pureMem.fetchMem s.mem (pc + 0x60#64) = some (.stpSimd .Q128 0#5 0#5 (.Offset (.gpr 4#5) 0xffffffffffffffc0#64)))
    (hf25 : Arm64.Program.pureMem.fetchMem s.mem (pc + 0x64#64) = some (.stpSimd .Q128 0#5 0#5 (.Offset (.gpr 4#5) 0xffffffffffffffe0#64)))
    (hf26 : Arm64.Program.pureMem.fetchMem s.mem (pc + 0x68#64) = some (.ret (.gpr 30#5)))
    (hct_tr : (AsmCore.ctTrace? tr).isSome = true) :
    Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
      (fun mon' sf tr' => mon' = mon ∧
        sf.pc = s.readReg64 (.gpr 30#5) ∧
        sf.mem = s.mem.zeroNonFrozen base len ∧
        sf.exclMon = none ∧
        MemsetFrameInv s sf ∧
        (AsmCore.ctTrace? tr').isSome = true) mon s tr := by
  have huv : Arm64.USER_VA_LIMIT < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT; omega
  have hbase_toNat : base.toNat = (s.readReg64 (.gpr 3#5)).toNat + 0x10 := by
    rw [hbase, bv64_add_ofNat_toNat (by omega)]
  have hbase_lim : base.toNat + len ≤ Arm64.USER_VA_LIMIT := by omega
  have hfr0 := memsetFrameInv_refl hrun hmp
  have hmz0 := memZeroedIn_init s.mem base len
  -- Slot 0: `mrs x5, DCZID_EL0`
  have hstep0 : Arm64.execInstPure (.sysReg true 0x5807#15 (.gpr 5#5)) s =
      (s.writeReg64 (.gpr 5#5) 5#64).advancePC := by
    rw [execInstPure_mrsDczid]
    simp only [Arm64.CpuState.zvaGranule, hzva, Arm64.dczidVal, AsmCore.CacheLineSize.log2Words]
  have hfs0 := fetchState_of_frame hic hfr0 hmz0 hcw (by rw [hpc]; exact hf0)
  refine monStepReachesTrace_pure_step hfr0.status hfr0.pendingMovprfx hfs0 (by decide) rfl rfl hstep0 hct_tr
    fun s1 hs1 tr1 hct1 => ?_
  have hfr1 : MemsetFrameInv s s1 := hs1 ▸ memsetFrameInv_advancePC (memsetFrameInv_writeScratch hfr0 (Or.inr (Or.inr rfl)) _)
  have hmz1 : MemZeroedIn s.mem s1.mem base len 0 := hs1 ▸ hmz0
  have hpc1 : s1.pc = pc + 0x04#64 := by rw [hs1, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg64, hpc]
  have hx5_1 : s1.readReg64 (.gpr 5#5) = 5#64 := by rw [hs1]; rfl
  have hx3_1 : s1.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 3#5) := by rw [hs1]; rfl
  -- Slot 1: `and x5, x5, #0x1f`
  have hstep1 : Arm64.execInstPure (.logicalImm .W64 .AND (.gpr 5#5) (.gpr 5#5) 0x1f#64) s1 =
      (s1.writeReg64 (.gpr 5#5) 5#64).advancePC := by
    rw [execInstPure_andImm64, hx5_1]; rfl
  have hfs1 := fetchState_of_frame hic hfr1 hmz1 hcw (by rw [hpc1]; exact hf1)
  refine monStepReachesTrace_pure_step hfr1.status hfr1.pendingMovprfx hfs1 rfl rfl rfl hstep1 hct1
    fun s2 hs2 tr2 hct2 => ?_
  have hfr2 : MemsetFrameInv s s2 := hs2 ▸ memsetFrameInv_advancePC (memsetFrameInv_writeScratch hfr1 (Or.inr (Or.inr rfl)) _)
  have hmz2 : MemZeroedIn s.mem s2.mem base len 0 := hs2 ▸ hmz1
  have hpc2 : s2.pc = pc + 0x08#64 := by rw [hs2, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg64, hpc1, BitVec.add_assoc]; rfl
  have hx5_2 : s2.readReg64 (.gpr 5#5) = 5#64 := by rw [hs2]; rfl
  have hx3_2 : s2.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 3#5) := by rw [hs2]; exact hx3_1
  -- Slot 2: `cmp x5, #4`
  have hstep2 : Arm64.execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr 5#5) 4#12 false) s2 =
      (s2.setPState (Arm64.AddWithCarry64 5#64 (~~~4#64) true).2).advancePC := by
    rw [execInstPure_cmpImm64, hx5_2]; rfl
  have hfs2 := fetchState_of_frame hic hfr2 hmz2 hcw (by rw [hpc2]; exact hf2)
  refine monStepReachesTrace_pure_step hfr2.status hfr2.pendingMovprfx hfs2 rfl rfl rfl hstep2 hct2
    fun s3 hs3 tr3 hct3 => ?_
  have hfr3 : MemsetFrameInv s s3 := hs3 ▸ memsetFrameInv_advancePC (memsetFrameInv_setPState hfr2 _)
  have hmz3 : MemZeroedIn s.mem s3.mem base len 0 := hs3 ▸ hmz2
  have hpc3 : s3.pc = pc + 0x0c#64 := by rw [hs3, Arm64.CpuState.advancePC, Arm64.CpuState.setPState, hpc2, BitVec.add_assoc]; rfl
  have hx3_3 : s3.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 3#5) := by rw [hs3]; exact hx3_2
  -- Slot 3: `b.ne +0x38` (TAKEN -> `pc + 0x44`)
  have hstep3 : Arm64.execInstPure (.bCond .NE 0x38#64) s3 = s3.setPC (pc + 0x44#64) := by
    rw [execInstPure_bCond]
    have hp3 : s3.pstate = (Arm64.AddWithCarry64 5#64 (~~~4#64) true).2 := by rw [hs3]; rfl
    have hne_t : Arm64.ConditionHolds .NE (Arm64.AddWithCarry64 5#64 (~~~4#64) true).2 = true := by decide
    rw [hp3, hne_t]; simp only [↓reduceIte, hpc3, BitVec.add_assoc]; rfl
  have hfs3 := fetchState_of_frame hic hfr3 hmz3 hcw (by rw [hpc3]; exact hf3)
  refine monStepReachesTrace_pure_step hfr3.status hfr3.pendingMovprfx hfs3 rfl rfl rfl hstep3 hct3
    fun s4 hs4 tr4 hct4 => ?_
  have hfr4 : MemsetFrameInv s s4 := hs4 ▸ memsetFrameInv_setPC hfr3 _
  have hmz4 : MemZeroedIn s.mem s4.mem base len 0 := hs4 ▸ hmz3
  have hpc4 : s4.pc = pc + 0x44#64 := by rw [hs4]; rfl
  have hx3_4 : s4.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 3#5) := by rw [hs4]; exact hx3_3
  have hx4_4 : s4.readReg64 (.gpr 4#5) = base + BitVec.ofNat 64 len := by
    have h4 := hfr4.regsOther 4#5 (by decide) (by decide) (by decide)
    simpa [Arm64.CpuState.readReg64, h4] using hx4
  -- Slot 17: `sub x2, x4, x3`
  have hdiff17 : (base + BitVec.ofNat 64 len) - s.readReg64 (.gpr 3#5) =
      BitVec.ofNat 64 (len + 16) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_sub_toNat_of_le (by rw [bv64_add_ofNat_toNat (by omega)]; omega),
        bv64_add_ofNat_toNat (by omega), hbase_toNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hstep17 : Arm64.execInstPure (.addSubShift .W64 .SUB (.gpr 2#5) (.gpr 4#5) (.gpr 3#5) .LSL 0) s4 =
      (s4.writeReg64 (.gpr 2#5) (BitVec.ofNat 64 (len + 16))).advancePC := by
    rw [execInstPure_subShift0, hx4_4, hx3_4, hdiff17]
  have hfs17 := fetchState_of_frame hic hfr4 hmz4 hcw (by rw [hpc4]; exact hf17)
  refine monStepReachesTrace_pure_step hfr4.status hfr4.pendingMovprfx hfs17 rfl rfl rfl hstep17 hct4
    fun s5 hs5 tr5 hct5 => ?_
  have hfr5 : MemsetFrameInv s s5 := hs5 ▸ memsetFrameInv_advancePC (memsetFrameInv_writeScratch hfr4 (Or.inl rfl) _)
  have hmz5 : MemZeroedIn s.mem s5.mem base len 0 := hs5 ▸ hmz4
  have hpc5 : s5.pc = pc + 0x48#64 := by rw [hs5, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg64, hpc4, BitVec.add_assoc]; rfl
  have hx2_5 : s5.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (len + 16) := by rw [hs5]; rfl
  have hx3_5 : s5.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 3#5) := by rw [hs5]; exact hx3_4
  -- Slot 18: `sub x3, x3, #0x10`
  have hstep18 : Arm64.execInstPure (.addSubImm .W64 .SUB (.gpr 3#5) (.gpr 3#5) 0x10#12 false) s5 =
      (s5.writeReg64 (.gpr 3#5) (s.readReg64 (.gpr 3#5) - 0x10#64)).advancePC := by
    rw [execInstPure_subImm64, addWithCarry64_sub_eq, hx3_5]; rfl
  have hfs18 := fetchState_of_frame hic hfr5 hmz5 hcw (by rw [hpc5]; exact hf18)
  refine monStepReachesTrace_pure_step hfr5.status hfr5.pendingMovprfx hfs18 rfl rfl rfl hstep18 hct5
    fun s6 hs6 tr6 hct6 => ?_
  have hfr6 : MemsetFrameInv s s6 := hs6 ▸ memsetFrameInv_advancePC (memsetFrameInv_writeScratch hfr5 (Or.inr (Or.inl rfl)) _)
  have hmz6 : MemZeroedIn s.mem s6.mem base len 0 := hs6 ▸ hmz5
  have hpc6 : s6.pc = pc + 0x4c#64 := by rw [hs6, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg64, hpc5, BitVec.add_assoc]; rfl
  have hx2_6 : s6.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (len + 16) := by rw [hs6]; exact hx2_5
  have hx3_6 : s6.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 3#5) - 0x10#64 := by rw [hs6]; rfl
  -- Slot 19: `sub x2, x2, #0x50`
  have hstep19 : Arm64.execInstPure (.addSubImm .W64 .SUB (.gpr 2#5) (.gpr 2#5) 0x50#12 false) s6 =
      (s6.writeReg64 (.gpr 2#5) (BitVec.ofNat 64 (len - 64))).advancePC := by
    rw [execInstPure_subImm64, addWithCarry64_sub_eq, hx2_6]
    congr 2
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 64 (len + 16) - 0x50#64).toNat = _
    have h1 : (BitVec.ofNat 64 (len + 16)).toNat = len + 16 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h2 : (0x50#64 : BitVec 64).toNat = 80 := rfl
    have h3 : (BitVec.ofNat 64 (len - 64)).toNat = len - 64 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [bv64_sub_toNat_of_le (by rw [h1, h2]; omega), h1, h2, h3]; omega
  have hfs19 := fetchState_of_frame hic hfr6 hmz6 hcw (by rw [hpc6]; exact hf19)
  refine monStepReachesTrace_pure_step hfr6.status hfr6.pendingMovprfx hfs19 rfl rfl rfl hstep19 hct6
    fun s7 hs7 tr7 hct7 => ?_
  have hfr7 : MemsetFrameInv s s7 := hs7 ▸ memsetFrameInv_advancePC (memsetFrameInv_writeScratch hfr6 (Or.inl rfl) _)
  have hmz7 : MemZeroedIn s.mem s7.mem base len 0 := hs7 ▸ hmz6
  have hpc7 : s7.pc = pc + 0x50#64 := by rw [hs7, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg64, hpc6, BitVec.add_assoc]; rfl
  have hx2_7 : s7.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (len - 64) := by rw [hs7]; rfl
  have hx3_7 : s7.readReg64 (.gpr 3#5) + 0x20#64 = base + BitVec.ofNat 64 0 := by
    have h3 : s7.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 3#5) - 0x10#64 := by rw [hs7]; exact hx3_6
    rw [h3, hbase]; apply BitVec.eq_of_toNat_eq
    have hlt3 : (s.readReg64 (.gpr 3#5)).toNat < 2 ^ 64 := (s.readReg64 (.gpr 3#5)).isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  -- STP loop + shared epilogue
  have hloop := stp128_loop_reaches hic hcw hnl hv0 hbase_lim hf20 hf21 hf22 hf23
    (len - 64) s7 0 0 mon tr7 (by omega) hx2_7 hx3_7 (by omega) (by omega) hpc7 hfr7 hmz7 hct7
  refine monStepReachesTrace_bind hloop ?_
  rintro mon' se tr_e ⟨rfl, hpc_e, hfr_e, ⟨hi_e, hhi_e, hmz_e⟩, hct_e⟩
  have hfe1 : Arm64.Program.pureMem.fetchMem s.mem ((pc + 0x60#64) + 4#64) =
      some (.stpSimd .Q128 0#5 0#5 (.Offset (.gpr 4#5) 0xffffffffffffffe0#64)) := by
    rw [BitVec.add_assoc]; exact hf25
  have hfe2 : Arm64.Program.pureMem.fetchMem s.mem ((pc + 0x60#64) + 8#64) =
      some (.ret (.gpr 30#5)) := by
    rw [BitVec.add_assoc]; exact hf26
  exact epilogue_reaches hic hcw hnl hv0 hx4 (by omega) hbase_lim hfr_e hmz_e hhi_e hpc_e
    hf24 hfe1 hfe2 hct_e

/-! ## 7. `Agrees` & Guarded-Preservation Bridge for `muslMemsetDiamondPostState` -/

private theorem shadowBaseOfId_toNat_eq (id : Nat) (hid : id < MAX_MMAP_REGIONS) :
    (shadowBaseOfId id).toNat = SHADOW_MMAP_BASE + id * SHADOW_MMAP_STRIDE := by
  have hlt : SHADOW_MMAP_BASE + id * SHADOW_MMAP_STRIDE < 2 ^ 64 := by
    unfold SHADOW_MMAP_BASE SHADOW_MMAP_STRIDE MAX_MMAP_REGIONS at *; omega
  unfold shadowBaseOfId
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem shadowAddr_bounds {id off : Nat} (hid : id < MAX_MMAP_REGIONS)
    (hoff : off ≤ MAX_MMAP_LEN) :
    SHADOW_MMAP_BASE ≤ (shadowBaseOfId id + BitVec.ofNat 64 off).toNat ∧
    (shadowBaseOfId id + BitVec.ofNat 64 off).toNat =
      SHADOW_MMAP_BASE + id * SHADOW_MMAP_STRIDE + off ∧
    (shadowBaseOfId id + BitVec.ofNat 64 off).toNat < 2 ^ 63 := by
  have hsb := shadowBaseOfId_toNat_eq id hid
  have hlt : SHADOW_MMAP_BASE + id * SHADOW_MMAP_STRIDE + off < 2 ^ 63 := by
    unfold SHADOW_MMAP_BASE SHADOW_MMAP_STRIDE MAX_MMAP_LEN MAX_MMAP_REGIONS at *; omega
  have hto : (shadowBaseOfId id + BitVec.ofNat 64 off).toNat =
      SHADOW_MMAP_BASE + id * SHADOW_MMAP_STRIDE + off := by
    rw [bv64_add_ofNat_toNat (by omega), hsb]
  exact ⟨by omega, hto, by omega⟩

private theorem resolvedOverlapsGuarded_false_not_in {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} {ra : ResolvedAddr} {len : Nat}
    (hag : ps.Agrees ρ s)
    (hval : ps.ResolvedAddrValid len ra)
    (hng : ps.resolvedOverlapsGuarded ra len = false)
    (hgm : GuardedStaticMapped ps) :
    ∀ p ∈ ps.guardedStatic, ∀ a : BitVec 64, inAddrRange p.1 p.2 a = true →
      len ≤ (a - ra.realEa ρ).toNat := by
  intro p hp a ha
  by_cases hlt' : (a - ra.realEa ρ).toNat < len
  · exfalso
    cases ra with
    | static base =>
      have hng' : overlapsGuarded ps.guardedStatic base len = false := by
        unfold Arm64PartialFastState.resolvedOverlapsGuarded at hng
        cases hgs : ps.guardedStatic with
        | nil => simp [hgs] at hp
        | cons hd tl =>
          rw [hgs] at hng
          simpa [ResolvedAddr.isStatic, ResolvedAddr.shadowEa, hgs] using hng
      have huv : Arm64.USER_VA_LIMIT < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT; omega
      have hnot := overlapsGuarded_false_not_inAddrRange hng' (by have := hval.2; omega)
        p hp (by have := (hgm p hp).1; omega) a ha
      have hin := (inAddrRange_iff base a len).mpr hlt'
      rw [hin] at hnot; cases hnot
    | rel id off sa =>
      dsimp only [ResolvedAddr.realEa] at hlt'
      rcases hval with ⟨_, r, hlu, hact, hbound⟩
      obtain ⟨hrmem, hrid⟩ := lookupMmapRegion_mem hlu; subst hrid
      have hmapped : (ps.fs.mem.perm a).mapped = true := (hgm p hp).2 a ha
      have hlim : (ρ r.id).toNat + r.len ≤ Arm64.USER_VA_LIMIT :=
        (hag.placementOk.2.2.2.2.1 r hrmem hact).2.2.2.2.2
      have huv : Arm64.USER_VA_LIMIT < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT; omega
      let k := (a - (ρ r.id + off)).toNat
      have hk_lt : k < len := hlt'
      have ha_eq : ρ r.id + BitVec.ofNat 64 (off.toNat + k) = a := by
        have h1 : (ρ r.id + off) + BitVec.ofNat 64 k = a := by
          dsimp only [k]; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
          exact bv64_add_sub_cancel_right (ρ r.id + off) a
        rw [← h1, BitVec.add_assoc]
        exact congrArg (ρ r.id + ·) (by
          apply BitVec.eq_of_toNat_eq
          have hm1 : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
          have hm2 : (off.toNat + k) % 2 ^ 64 = off.toNat + k := Nat.mod_eq_of_lt (by omega)
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hm1, hm2])
      have hnone := hag.relDisjointStatic r hrmem hact (off.toNat + k) (by omega)
      rw [ha_eq] at hnone; rw [hnone] at hmapped; cases hmapped
  · exact Nat.le_of_not_lt hlt'

private theorem rel_shadow_real_diff_eq {ρ : Nat → BitVec 64} {r0 : MmapRegion}
    {off : Nat} {off0 sa0 : BitVec 64}
    (hr0_id : r0.id < MAX_MMAP_REGIONS)
    (hoff : off ≤ MAX_MMAP_LEN)
    (hoff0 : off0.toNat ≤ MAX_MMAP_LEN)
    (hlim : (ρ r0.id).toNat + max off off0.toNat < 2 ^ 64)
    (hsa0 : sa0 = shadowBaseOfId r0.id + off0) :
    (shadowBaseOfId r0.id + BitVec.ofNat 64 off) - sa0 =
      (ρ r0.id + BitVec.ofNat 64 off) - (ρ r0.id + off0) := by
  rw [hsa0]; apply BitVec.eq_of_toNat_eq
  have h1 := (shadowAddr_bounds hr0_id hoff).2.1
  have h2_raw := (shadowAddr_bounds hr0_id hoff0).2.1
  have h2 : (shadowBaseOfId r0.id + off0).toNat =
      SHADOW_MMAP_BASE + r0.id * SHADOW_MMAP_STRIDE + off0.toNat := by
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h2_raw
  have h3 : (ρ r0.id + BitVec.ofNat 64 off).toNat = (ρ r0.id).toNat + off :=
    bv64_add_ofNat_toNat (by omega)
  have h4 : (ρ r0.id + off0).toNat = (ρ r0.id).toNat + off0.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_sub, BitVec.toNat_sub, h1, h2, h3, h4]
  have hlt1 : SHADOW_MMAP_BASE + r0.id * SHADOW_MMAP_STRIDE + off0.toNat < 2 ^ 64 := by
    have := (shadowAddr_bounds hr0_id hoff0).2.2; omega
  have hlt2 : (ρ r0.id).toNat + off0.toNat < 2 ^ 64 := by omega
  omega

private theorem zeroNonFrozen_staticMem_agrees {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} {ra : ResolvedAddr} {len : Nat}
    (hag : ps.Agrees ρ s)
    (hval : ps.ResolvedAddrValid len ra)
    (hsh_cw : ps.fs.mem.toMem.canWrite ra.shadowEa len = true)
    (hre_cw : s.mem.canWrite (ra.realEa ρ) len = true)
    {a : BitVec 64} (ha : a.toNat < Arm64.USER_VA_LIMIT)
    (hno : ∀ r ∈ ps.mmaps, ¬ (r.active = true ∧ (ρ r.id).toNat ≤ a.toNat ∧ a.toNat < (ρ r.id).toNat + r.len))
    (hread' : (ps.memTags.get a).agrees ρ (ps.fs.mem.toMem.read8 a) (s.mem.read8 a)) :
    ((ps.memTags.clearRange ra.shadowEa len).get a).agrees ρ
      ((ps.fs.mem.toMem.zeroNonFrozen ra.shadowEa len).read8 a)
      ((s.mem.zeroNonFrozen (ra.realEa ρ) len).read8 a) := by
  have huv : Arm64.USER_VA_LIMIT < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT; omega
  have hsh_lt_u : Arm64.USER_VA_LIMIT ≤ SHADOW_MMAP_BASE := by
    unfold Arm64.USER_VA_LIMIT SHADOW_MMAP_BASE; omega
  refine PartialMemTags.clearRange_agrees (shadowMem := ps.fs.mem.toMem) (actualMem := s.mem) ?_ ?_
  · intro hin
    have hlt : (a - ra.shadowEa).toNat < len := (inAddrRange_iff ra.shadowEa a len).mp hin
    cases ra with
    | static base =>
      dsimp only [ResolvedAddr.shadowEa, ResolvedAddr.realEa] at hlt hsh_cw hre_cw ⊢
      rw [zeroNonFrozen_read8_in hre_cw hlt, zeroNonFrozen_read8_in hsh_cw hlt]
    | rel id off sa =>
      dsimp only [ResolvedAddr.shadowEa] at hlt
      rcases hval with ⟨hsa, r0, hlu, _, hbound0⟩
      obtain ⟨hr0mem, hr0id⟩ := lookupMmapRegion_mem hlu; subst hr0id
      have hr0w := hag.mmapsWf.1 r0 hr0mem
      have hr0_len : r0.len ≤ MAX_MMAP_LEN := hr0w.2.2.2
      have hlen_lt : len ≤ MAX_MMAP_LEN := by omega
      have hb := shadowAddr_bounds hr0w.1 (off := off.toNat) (by omega)
      have hsa_eq : sa = shadowBaseOfId r0.id + BitVec.ofNat 64 off.toNat := by
        rw [hsa, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [← hsa_eq] at hb
      have hsub : (a - sa).toNat = 2 ^ 64 + a.toNat - sa.toNat := by
        rw [BitVec.toNat_sub]; omega
      have hml : MAX_MMAP_LEN < 2 ^ 63 := by unfold MAX_MMAP_LEN; omega
      omega
  · intro hout
    have hge_sh : len ≤ (a - ra.shadowEa).toNat := by
      have hne : ¬ (a - ra.shadowEa).toNat < len := fun h => by
        have := (inAddrRange_iff ra.shadowEa a len).mpr h; rw [this] at hout; cases hout
      exact Nat.le_of_not_lt hne
    have hge_re : len ≤ (a - ra.realEa ρ).toNat := by
      cases ra with
      | static base => exact hge_sh
      | rel id off sa =>
        dsimp only [ResolvedAddr.realEa]
        rcases hval with ⟨_, r0, hlu, hact0, hbound0⟩
        obtain ⟨hr0mem, hr0id⟩ := lookupMmapRegion_mem hlu; subst hr0id
        by_cases hlt' : (a - (ρ r0.id + off)).toNat < len
        · exfalso
          have hlim0 : (ρ r0.id).toNat + r0.len ≤ Arm64.USER_VA_LIMIT :=
            (hag.placementOk.2.2.2.2.1 r0 hr0mem hact0).2.2.2.2.2
          have h1 : (ρ r0.id + off).toNat = (ρ r0.id).toNat + off.toNat := by
            rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
          have h2 : (ρ r0.id + off) + BitVec.ofNat 64 (a - (ρ r0.id + off)).toNat = a := by
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
            exact bv64_add_sub_cancel_right (ρ r0.id + off) a
          have ha_eq : a.toNat = (ρ r0.id).toNat + off.toNat + (a - (ρ r0.id + off)).toNat := by
            have h3 := congrArg BitVec.toNat h2
            rw [bv64_add_ofNat_toNat (by rw [h1]; omega), h1] at h3
            exact h3.symm
          exact hno r0 hr0mem ⟨hact0, by omega, by omega⟩
        · exact Nat.le_of_not_lt hlt'
    refine ⟨by unfold AsmCore.Mem.read8; rw [zeroNonFrozen_cells_out _ _ _ hge_sh],
            by unfold AsmCore.Mem.read8; rw [zeroNonFrozen_cells_out _ _ _ hge_re], hread'⟩

private theorem shadow_diff_ge_of_ne_id {id1 id2 off1 off2 len : Nat}
    (h1 : id1 < MAX_MMAP_REGIONS) (h2 : id2 < MAX_MMAP_REGIONS)
    (ho1 : off1 < MAX_MMAP_LEN) (ho2 : off2 + len ≤ MAX_MMAP_LEN) (hne : id1 ≠ id2) :
    len ≤ ((shadowBaseOfId id1 + BitVec.ofNat 64 off1) -
           (shadowBaseOfId id2 + BitVec.ofNat 64 off2)).toNat := by
  have hb1 := shadowAddr_bounds h1 (Nat.le_of_lt ho1)
  have hb2 := shadowAddr_bounds h2 (Nat.le_trans (Nat.le_add_right _ _) ho2)
  have hstride : MAX_MMAP_LEN < SHADOW_MMAP_STRIDE := by decide
  have hml_lt : MAX_MMAP_LEN < 2 ^ 63 := by decide
  have htwo : (2 ^ 63 : Nat) + 2 ^ 63 = 2 ^ 64 := by decide
  let a := (shadowBaseOfId id1 + BitVec.ofNat 64 off1).toNat
  let b := (shadowBaseOfId id2 + BitVec.ofNat 64 off2).toNat
  change len ≤ ((shadowBaseOfId id1 + BitVec.ofNat 64 off1) -
                (shadowBaseOfId id2 + BitVec.ofNat 64 off2)).toNat
  rw [BitVec.toNat_sub]
  change len ≤ (2 ^ 64 - b + a) % 2 ^ 64
  have ha_eq : a = SHADOW_MMAP_BASE + id1 * SHADOW_MMAP_STRIDE + off1 := hb1.2.1
  have hb_eq : b = SHADOW_MMAP_BASE + id2 * SHADOW_MMAP_STRIDE + off2 := hb2.2.1
  have ha_lt : a < 2 ^ 63 := hb1.2.2
  have hb_lt : b < 2 ^ 63 := hb2.2.2
  by_cases hlt : id1 < id2
  · have hstep : id1 * SHADOW_MMAP_STRIDE + SHADOW_MMAP_STRIDE ≤ id2 * SHADOW_MMAP_STRIDE := by
      have := Nat.mul_le_mul_right SHADOW_MMAP_STRIDE hlt
      simpa [Nat.add_mul] using this
    have hab : a < b := by
      have : SHADOW_MMAP_BASE + id1 * SHADOW_MMAP_STRIDE + off1 <
             SHADOW_MMAP_BASE + id1 * SHADOW_MMAP_STRIDE + SHADOW_MMAP_STRIDE :=
        Nat.add_lt_add_left (Nat.lt_trans ho1 hstride) _
      have : SHADOW_MMAP_BASE + id1 * SHADOW_MMAP_STRIDE + off1 <
             SHADOW_MMAP_BASE + id2 * SHADOW_MMAP_STRIDE :=
        Nat.lt_of_lt_of_le this (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hstep _)
      exact Nat.lt_of_lt_of_le (by rwa [← ha_eq] at this) (by rw [hb_eq]; exact Nat.le_add_right _ _)
    have hlt64 : 2 ^ 64 - b + a < 2 ^ 64 := Nat.add_lt_of_lt_sub' (by
      rw [Nat.sub_sub_self (Nat.le_of_lt (Nat.lt_trans hb_lt (by omega)))]; exact hab)
    rw [Nat.mod_eq_of_lt hlt64]
    have hge63 : 2 ^ 63 ≤ 2 ^ 64 - b := by
      have : 2 ^ 63 + b ≤ 2 ^ 64 := by rw [← htwo]; exact Nat.add_le_add_left (Nat.le_of_lt hb_lt) _
      exact Nat.le_sub_of_add_le this
    exact Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_left len off2) ho2)
      (Nat.le_of_lt hml_lt)) (Nat.le_trans hge63 (Nat.le_add_right _ _))
  · have hgt : id2 < id1 := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne)
    have hstep : id2 * SHADOW_MMAP_STRIDE + SHADOW_MMAP_STRIDE ≤ id1 * SHADOW_MMAP_STRIDE := by
      have := Nat.mul_le_mul_right SHADOW_MMAP_STRIDE hgt
      simpa [Nat.add_mul] using this
    have hba : b + len ≤ a := by
      have h1' : b + len ≤ SHADOW_MMAP_BASE + id2 * SHADOW_MMAP_STRIDE + MAX_MMAP_LEN := by
        rw [hb_eq, Nat.add_assoc]; exact Nat.add_le_add_left ho2 _
      have h2' : SHADOW_MMAP_BASE + id2 * SHADOW_MMAP_STRIDE + MAX_MMAP_LEN ≤
          SHADOW_MMAP_BASE + id1 * SHADOW_MMAP_STRIDE := by
        have := Nat.add_le_add_left (Nat.le_of_lt hstride) (SHADOW_MMAP_BASE + id2 * SHADOW_MMAP_STRIDE)
        exact Nat.le_trans this (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hstep _)
      exact Nat.le_trans (Nat.le_trans h1' h2') (by rw [ha_eq]; exact Nat.le_add_right _ _)
    have hba_le : b ≤ a := Nat.le_trans (Nat.le_add_right b len) hba
    have hrew : 2 ^ 64 - b + a = 2 ^ 64 + (a - b) := by
      have hb64 : b ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_trans hb_lt (by rw [← htwo]; exact Nat.lt_add_of_pos_right (by decide)))
      rw [← Nat.sub_add_comm hb64, ← Nat.add_sub_assoc hba_le]
    rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le a b)
      (Nat.lt_trans ha_lt (by rw [← htwo]; exact Nat.lt_add_of_pos_right (by decide))))]
    exact Nat.le_sub_of_add_le' hba

private theorem real_diff_ge_of_disjoint {a b offA offB lenA lenB len : Nat}
    (ha : a + lenA ≤ Arm64.USER_VA_LIMIT) (hb : b + lenB ≤ Arm64.USER_VA_LIMIT)
    (hoA : offA < lenA) (hoB : offB + len ≤ lenB)
    (hdisj : a + lenA ≤ b ∨ b + lenB ≤ a) :
    len ≤ (2 ^ 64 - (b + offB) + (a + offA)) % 2 ^ 64 := by
  have huv : Arm64.USER_VA_LIMIT < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT; omega
  rcases hdisj with h1 | h2
  · have hlt : a + offA < b + offB := by omega
    have hlt64 : 2 ^ 64 - (b + offB) + (a + offA) < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt64]; omega
  · have hge : b + offB + len ≤ a + offA := by omega
    have hrew : 2 ^ 64 - (b + offB) + (a + offA) = 2 ^ 64 + (a + offA - (b + offB)) := by omega
    rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega

private theorem zeroNonFrozen_mmapMem_in {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} {ra : ResolvedAddr} {len : Nat}
    (hag : ps.Agrees ρ s)
    (hval : ps.ResolvedAddrValid len ra)
    (hsh_cw : ps.fs.mem.toMem.canWrite ra.shadowEa len = true)
    (hre_cw : s.mem.canWrite (ra.realEa ρ) len = true)
    {r : MmapRegion} (hr : r ∈ ps.mmaps) (hact : r.active = true) {off : Nat} (hoff : off < r.len)
    (hin : inAddrRange ra.shadowEa len (r.shadowBase + BitVec.ofNat 64 off) = true) :
    (ps.fs.mem.toMem.zeroNonFrozen ra.shadowEa len).read8 (r.shadowBase + BitVec.ofNat 64 off) =
      (s.mem.zeroNonFrozen (ra.realEa ρ) len).read8 (ρ r.id + BitVec.ofNat 64 off) := by
  have huv : Arm64.USER_VA_LIMIT < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT; omega
  have hsh_lt_u : Arm64.USER_VA_LIMIT ≤ SHADOW_MMAP_BASE := by
    unfold Arm64.USER_VA_LIMIT SHADOW_MMAP_BASE; omega
  have hrw := hag.mmapsWf.1 r hr
  have hr_len : r.len ≤ MAX_MMAP_LEN := hrw.2.2.2
  have hlim_r : (ρ r.id).toNat + r.len ≤ Arm64.USER_VA_LIMIT :=
    (hag.placementOk.2.2.2.2.1 r hr hact).2.2.2.2.2
  have hsa_b := shadowAddr_bounds hrw.1 (off := off) (by omega)
  have hlt_sh : ((r.shadowBase + BitVec.ofNat 64 off) - ra.shadowEa).toNat < len :=
    (inAddrRange_iff ra.shadowEa (r.shadowBase + BitVec.ofNat 64 off) len).mp hin
  cases ra with
  | static base =>
    dsimp only [ResolvedAddr.shadowEa] at hlt_sh
    have hbase_hi : base.toNat + len ≤ Arm64.USER_VA_LIMIT := hval.2
    have hsa_ge : SHADOW_MMAP_BASE ≤ (r.shadowBase + BitVec.ofNat 64 off).toNat := hsa_b.1
    have hsub : ((r.shadowBase + BitVec.ofNat 64 off) - base).toNat =
        (r.shadowBase + BitVec.ofNat 64 off).toNat - base.toNat := bv64_sub_toNat_of_le (by omega)
    omega
  | rel id off0 sa0 =>
    dsimp only [ResolvedAddr.shadowEa, ResolvedAddr.realEa] at hlt_sh hsh_cw hre_cw ⊢
    rcases hval with ⟨hsa0, r0, hlu, hact0, hbound0⟩
    obtain ⟨hr0mem, hr0id⟩ := lookupMmapRegion_mem hlu; subst hr0id
    have hr0w := hag.mmapsWf.1 r0 hr0mem
    have hr0_len : r0.len ≤ MAX_MMAP_LEN := hr0w.2.2.2
    have hlim_r0 : (ρ r0.id).toNat + r0.len ≤ Arm64.USER_VA_LIMIT :=
      (hag.placementOk.2.2.2.2.1 r0 hr0mem hact0).2.2.2.2.2
    by_cases hid_eq : r.id = r0.id
    · have hlim_r' : (ρ r0.id).toNat + r.len ≤ Arm64.USER_VA_LIMIT := by rw [← hid_eq]; exact hlim_r
      have hdiff_eq : (r.shadowBase + BitVec.ofNat 64 off) - sa0 =
          (ρ r.id + BitVec.ofNat 64 off) - (ρ r0.id + off0) := by
        dsimp only [MmapRegion.shadowBase]
        rw [hid_eq]
        exact rel_shadow_real_diff_eq hr0w.1 (by omega) (by omega) (by omega) hsa0
      have hlt_re : ((ρ r.id + BitVec.ofNat 64 off) - (ρ r0.id + off0)).toNat < len := by
        rw [← hdiff_eq]; exact hlt_sh
      rw [zeroNonFrozen_read8_in hre_cw hlt_re, zeroNonFrozen_read8_in hsh_cw hlt_sh]
    · exfalso
      have hge := shadow_diff_ge_of_ne_id hrw.1 hr0w.1
        (Nat.lt_of_lt_of_le hoff hr_len) (Nat.le_trans hbound0 hr0_len) hid_eq
      have hsa0_eq : sa0 = shadowBaseOfId r0.id + BitVec.ofNat 64 off0.toNat := by
        rw [hsa0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [← hsa0_eq] at hge
      exact Nat.not_lt_of_ge hge hlt_sh

private theorem zeroNonFrozen_mmapMem_out {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} {ra : ResolvedAddr} {len : Nat}
    (hag : ps.Agrees ρ s)
    (hval : ps.ResolvedAddrValid len ra)
    (hsh_cw : ps.fs.mem.toMem.canWrite ra.shadowEa len = true)
    {r : MmapRegion} (hr : r ∈ ps.mmaps) (hact : r.active = true) {off : Nat} (hoff : off < r.len)
    (hout : inAddrRange ra.shadowEa len (r.shadowBase + BitVec.ofNat 64 off) = false) :
    len ≤ ((r.shadowBase + BitVec.ofNat 64 off) - ra.shadowEa).toNat ∧
    len ≤ ((ρ r.id + BitVec.ofNat 64 off) - ra.realEa ρ).toNat := by
  have huv : Arm64.USER_VA_LIMIT < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT; omega
  have hrw := hag.mmapsWf.1 r hr
  have hr_len : r.len ≤ MAX_MMAP_LEN := hrw.2.2.2
  have hlim_r : (ρ r.id).toNat + r.len ≤ Arm64.USER_VA_LIMIT :=
    (hag.placementOk.2.2.2.2.1 r hr hact).2.2.2.2.2
  have hge_sh : len ≤ ((r.shadowBase + BitVec.ofNat 64 off) - ra.shadowEa).toNat := by
    have hne : ¬ ((r.shadowBase + BitVec.ofNat 64 off) - ra.shadowEa).toNat < len := fun h => by
      have := (inAddrRange_iff ra.shadowEa (r.shadowBase + BitVec.ofNat 64 off) len).mpr h
      rw [this] at hout; cases hout
    exact Nat.le_of_not_lt hne
  refine ⟨hge_sh, ?_⟩
  cases ra with
  | static base =>
    dsimp only [ResolvedAddr.realEa]
    by_cases hlt' : ((ρ r.id + BitVec.ofNat 64 off) - base).toNat < len
    · exfalso
      have hw := (canWrite_at_diff hsh_cw hlt').1
      have hnone := hag.relDisjointStatic r hr hact off hoff
      rw [FastMem.perm_eq] at hnone
      rw [hnone] at hw; cases hw
    · exact Nat.le_of_not_lt hlt'
  | rel id off0 sa0 =>
    dsimp only [ResolvedAddr.shadowEa, ResolvedAddr.realEa] at hge_sh ⊢
    rcases hval with ⟨hsa0, r0, hlu, hact0, hbound0⟩
    obtain ⟨hr0mem, hr0id⟩ := lookupMmapRegion_mem hlu; subst hr0id
    have hr0w := hag.mmapsWf.1 r0 hr0mem
    have hr0_len : r0.len ≤ MAX_MMAP_LEN := hr0w.2.2.2
    have hlim_r0 : (ρ r0.id).toNat + r0.len ≤ Arm64.USER_VA_LIMIT :=
      (hag.placementOk.2.2.2.2.1 r0 hr0mem hact0).2.2.2.2.2
    by_cases hid_eq : r.id = r0.id
    · have hlim_r' : (ρ r0.id).toNat + r.len ≤ Arm64.USER_VA_LIMIT := by rw [← hid_eq]; exact hlim_r
      have hdiff_eq : (r.shadowBase + BitVec.ofNat 64 off) - sa0 =
          (ρ r.id + BitVec.ofNat 64 off) - (ρ r0.id + off0) := by
        dsimp only [MmapRegion.shadowBase]
        rw [hid_eq]
        exact rel_shadow_real_diff_eq hr0w.1 (by omega) (by omega) (by omega) hsa0
      rw [← hdiff_eq]; exact hge_sh
    · have hdisj := hag.placementOk.2.2.2.2.2 r hr r0 hr0mem hact hact0 hid_eq
      have hre_toNat : (ρ r.id + BitVec.ofNat 64 off).toNat = (ρ r.id).toNat + off :=
        bv64_add_ofNat_toNat (by omega)
      have hre0_toNat : (ρ r0.id + off0).toNat = (ρ r0.id).toNat + off0.toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.toNat_sub, hre_toNat, hre0_toNat]
      exact real_diff_ge_of_disjoint hlim_r hlim_r0 hoff hbound0 hdisj

private theorem zeroNonFrozen_byte_agrees {ρ : Nat → BitVec 64}
    {mt : PartialMemTags} {mSh mAc : AsmCore.Memory} {baseSh baseAc sa re : BitVec 64} {len : Nat}
    (hread : (mt.get sa).agrees ρ (mSh.read8 sa) (mAc.read8 re))
    (hin : inAddrRange baseSh len sa = true →
      (mAc.zeroNonFrozen baseAc len).read8 re = (mSh.zeroNonFrozen baseSh len).read8 sa)
    (hout : inAddrRange baseSh len sa = false →
      len ≤ (sa - baseSh).toNat ∧ len ≤ (re - baseAc).toNat) :
    ((mt.clearRange baseSh len).get sa).agrees ρ
      ((mSh.zeroNonFrozen baseSh len).read8 sa)
      ((mAc.zeroNonFrozen baseAc len).read8 re) := by
  rw [PartialMemTags.get_clearRange]
  cases h : inAddrRange baseSh len sa with
  | true =>
    simp only [↓reduceIte]
    exact hin h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hge_sh, hge_re⟩ := hout h
    have h1 : (mSh.zeroNonFrozen baseSh len).read8 sa = mSh.read8 sa := by
      unfold AsmCore.Mem.read8; rw [zeroNonFrozen_cells_out _ _ _ hge_sh]
    have h2 : (mAc.zeroNonFrozen baseAc len).read8 re = mAc.read8 re := by
      unfold AsmCore.Mem.read8; rw [zeroNonFrozen_cells_out _ _ _ hge_re]
    rw [h1, h2]; exact hread

private theorem zeroNonFrozen_mmapMem_agrees {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} {ra : ResolvedAddr} {len : Nat}
    (hag : ps.Agrees ρ s)
    (hval : ps.ResolvedAddrValid len ra)
    (hsh_cw : ps.fs.mem.toMem.canWrite ra.shadowEa len = true)
    (hre_cw : s.mem.canWrite (ra.realEa ρ) len = true)
    {r : MmapRegion} (hr : r ∈ ps.mmaps) (hact : r.active = true) {off : Nat} (hoff : off < r.len)
    (hread' : (ps.memTags.get (r.shadowBase + BitVec.ofNat 64 off)).agrees ρ
      (ps.fs.mem.toMem.read8 (r.shadowBase + BitVec.ofNat 64 off))
      (s.mem.read8 (ρ r.id + BitVec.ofNat 64 off))) :
    ((ps.memTags.clearRange ra.shadowEa len).get (r.shadowBase + BitVec.ofNat 64 off)).agrees ρ
      ((ps.fs.mem.toMem.zeroNonFrozen ra.shadowEa len).read8 (r.shadowBase + BitVec.ofNat 64 off))
      ((s.mem.zeroNonFrozen (ra.realEa ρ) len).read8 (ρ r.id + BitVec.ofNat 64 off)) :=
  zeroNonFrozen_byte_agrees hread'
    (fun hin => (zeroNonFrozen_mmapMem_in hag hval hsh_cw hre_cw hr hact hoff hin).symm)
    (fun hout => zeroNonFrozen_mmapMem_out hag hval hsh_cw hr hact hoff hout)

private theorem zeroNonFrozen_agrees {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} {ra : ResolvedAddr} {len : Nat}
    (hag : ps.Agrees ρ s)
    (hval : ps.ResolvedAddrValid len ra)
    (hcw : ps.fs.mem.fastCanWrite ra.shadowEa len = true) :
    let fm' := ps.fs.mem.zeroNonFrozen ra.shadowEa len
    let mt' := ps.memTags.clearRange ra.shadowEa len
    let psMem := mt'.force fun mt'' =>
      { ps with fs := ps.fs.withMem fm', memTags := mt'', exclMonState := .cleared }
    psMem.Agrees ρ (s.storeMem (s.mem.zeroNonFrozen (ra.realEa ρ) len)) := by
  have hsh_cw : ps.fs.mem.toMem.canWrite ra.shadowEa len = true := by
    rwa [FastMem.fastCanWrite_eq hag.permSound] at hcw
  have hre_cw : s.mem.canWrite (ra.realEa ρ) len = true := hag.resolvedAddr_canWrite hval hcw
  have hfm_perm : ∀ a, (ps.fs.mem.zeroNonFrozen ra.shadowEa len).perm a = ps.fs.mem.perm a := fun a => by
    rw [FastMem.perm_eq, FastMem.toMem_zeroNonFrozen, zeroNonFrozen_perm, ← FastMem.perm_eq]
  have hfm_vm : ∀ a, (ps.fs.mem.zeroNonFrozen ra.shadowEa len).vmMeta a = ps.fs.mem.vmMeta a := fun a => by
    rw [FastMem.vmMeta_eq, FastMem.toMem_zeroNonFrozen,
      zeroNonFrozen_vmMeta_of_noLazyFree hag.noLazyFree, ← FastMem.vmMeta_eq]
  have hsm_perm : ∀ a, (s.mem.zeroNonFrozen (ra.realEa ρ) len).perm a = s.mem.perm a :=
    zeroNonFrozen_perm s.mem (ra.realEa ρ) len
  have hsm_vm : ∀ a, (s.mem.zeroNonFrozen (ra.realEa ρ) len).vmMeta a = s.mem.vmMeta a :=
    zeroNonFrozen_vmMeta_of_noLazyFree hag.actual_isLazyFree_false (ra.realEa ρ) len
  simp only [PartialMemTags.force_eq]
  refine
    { status := hag.status, pc := hag.pc, sp := hag.sp, tpidrEl0 := hag.tpidrEl0,
      dit := hag.dit, exclFails := hag.exclFails, pstate := hag.pstate,
      fpsr := hag.fpsr, fpcr := hag.fpcr, gprs := hag.gprs, vregs := hag.vregs,
      fs := hag.fs, brkStart := hag.brkStart, brk := hag.brk,
      physMemAvail := hag.physMemAvail, trace := hag.trace,
      sigActions := hag.sigActions, sigAltStack := hag.sigAltStack,
      sigMask := hag.sigMask, sigPending := hag.sigPending, sigInv := hag.sigInv,
      userVa := fun a hm => hag.userVa a (by
        dsimp only [Arm64.CpuState.storeMem] at hm; rwa [hsm_perm] at hm),
      mmapsWf := hag.mmapsWf, placementOk := hag.placementOk,
      mmapIdsLt := hag.mmapIdsLt, nextMmapIdLe := hag.nextMmapIdLe,
      gprTagsIdsLt := hag.gprTagsIdsLt, vregTagsIdsLt := hag.vregTagsIdsLt,
      memTagsIdsLt := PartialMemTags.idsLt_clearRange ra.shadowEa len hag.memTagsIdsLt,
      staticMem := fun a ha hno => by
        dsimp only [Arm64FastState.withMem, Arm64.CpuState.storeMem]
        obtain ⟨hperm, hvm, hread⟩ := hag.staticMem a ha hno
        refine ⟨by rw [hsm_perm, hfm_perm]; exact hperm,
                by rw [hsm_vm, hfm_vm]; exact hvm, fun hmap => ?_⟩
        rw [hfm_perm] at hmap
        rw [FastMem.read8_eq, FastMem.toMem_zeroNonFrozen]
        exact zeroNonFrozen_staticMem_agrees hag hval hsh_cw hre_cw ha hno
          (by simpa [FastMem.read8_eq] using hread hmap),
      mmapMem := fun r hr hact off hoff => by
        dsimp only [Arm64FastState.withMem, Arm64.CpuState.storeMem]
        obtain ⟨hperm, hvm, hread⟩ := hag.mmapMem r hr hact off hoff
        refine ⟨by rw [hsm_perm, hfm_perm]; exact hperm,
                by rw [hsm_vm, hfm_vm]; exact hvm, ?_⟩
        rw [FastMem.read8_eq, FastMem.toMem_zeroNonFrozen]
        exact zeroNonFrozen_mmapMem_agrees hag hval hsh_cw hre_cw hr hact hoff
          (by simpa [FastMem.read8_eq] using hread),
      relDisjointStatic := fun r hr hact off hoff => by
        dsimp only [Arm64FastState.withMem]; rw [hfm_perm]
        exact hag.relDisjointStatic r hr hact off hoff,
      shadowMapped := fun r hr hact off hoff => by
        dsimp only [Arm64FastState.withMem]; rw [hfm_perm]
        exact hag.shadowMapped r hr hact off hoff,
      gapUnmapped := fun a hlo hhi hno => by
        have hc := hag.gapUnmapped a hlo hhi hno
        dsimp only [Arm64.CpuState.storeMem]; unfold AsmCore.Mem.zeroNonFrozen
        simp [AsmCore.Mem.perm, hc],
      shadowGapUnmapped := fun a hlo hhi => by
        dsimp only [Arm64FastState.withMem]; rw [hfm_perm]
        exact hag.shadowGapUnmapped a hlo hhi,
      shadowFresh := fun a hge => by
        dsimp only [Arm64FastState.withMem]; rw [hfm_perm]
        exact hag.shadowFresh a hge,
      permSound := FastMem.permSound_zeroNonFrozen hag.permSound _ _,
      noLazyFree := FastMem.noLazyFree_zeroNonFrozen hag.noLazyFree _ _,
      decCacheInv := DecCache.inv_of_keepsFrozen (keepsFrozen_zeroNonFrozen s.mem _ _) hag.decCacheInv,
      brkBounds := hag.brkBounds, icacheSynced := hag.icacheSynced,
      exclMonArch := rfl, exclMonIdsLt := trivial,
      cpuFeat := hag.cpuFeat, cpuExact := hag.cpuExact,
      pendingMovprfx := hag.pendingMovprfx, noStackBelowHi := hag.noStackBelowHi }

private theorem muslMemsetDiamondPostState_agrees {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s0 sf : Arm64.State} {ra : ResolvedAddr} {len : Nat}
    (hag : ps.Agrees ρ s0)
    (hrun : s0.status = .Running)
    (hval : ps.ResolvedAddrValid len ra)
    (hcw : ps.fs.mem.fastCanWrite ra.shadowEa len = true)
    (hx30_conc : ps.getGprTag (.gpr 30#5) = .conc)
    (hfr : MemsetFrameInv s0 sf)
    (hmem : sf.mem = s0.mem.zeroNonFrozen (ra.realEa ρ) len)
    (hexcl : sf.exclMon = none)
    (hpc : sf.pc = s0.readReg64 (.gpr 30#5)) :
    (muslMemsetDiamondPostState ps ra len).Agrees ρ sf := by
  have hag_mem := zeroNonFrozen_agrees hag hval hcw
  have hx30_eq : s0.readReg64 (.gpr 30#5) = ps.fs.readReg64 (.gpr 30#5) :=
    hag.readReg64_eq_of_conc hx30_conc
  have hag_reg :
      (muslMemsetDiamondPostState ps ra len).Agrees ρ
        ((((((s0.storeMem (s0.mem.zeroNonFrozen (ra.realEa ρ) len)).writeReg64 (.gpr 2#5)
          (sf.readReg64 (.gpr 2#5))).writeReg64 (.gpr 3#5) (sf.readReg64 (.gpr 3#5))).writeReg64
          (.gpr 5#5) (sf.readReg64 (.gpr 5#5))).setPState sf.pstate).setPC
          (s0.readReg64 (.gpr 30#5))) := by
    unfold muslMemsetDiamondPostState
    rw [← hx30_eq]
    exact Arm64PartialFastState.setPc_agrees
      (Arm64PartialFastState.poisonPState_agrees
        (Arm64PartialFastState.setReg64_agrees (tag := .unknown)
          (Arm64PartialFastState.setReg64_agrees (tag := .unknown)
            (Arm64PartialFastState.setReg64_agrees (tag := .unknown) hag_mem (.gpr 2#5) trivial trivial (fun h => by cases h))
            (.gpr 3#5) trivial trivial (fun h => by cases h))
          (.gpr 5#5) trivial trivial (fun h => by cases h))
        sf.pstate)
      (s0.readReg64 (.gpr 30#5))
  have hsf_eq :
      (((((s0.storeMem (s0.mem.zeroNonFrozen (ra.realEa ρ) len)).writeReg64 (.gpr 2#5)
        (sf.readReg64 (.gpr 2#5))).writeReg64 (.gpr 3#5) (sf.readReg64 (.gpr 3#5))).writeReg64
        (.gpr 5#5) (sf.readReg64 (.gpr 5#5))).setPState sf.pstate).setPC
        (s0.readReg64 (.gpr 30#5)) = sf := by
    have hregs_eq :
        (((s0.regs.write 2#5 (sf.regs.read 2#5)).write 3#5 (sf.regs.read 3#5)).write 5#5
          (sf.regs.read 5#5)) = sf.regs := by
      cases hfr_r : sf.regs with | mk fn =>
      cases h0r : s0.regs with | mk fn0 =>
      apply congrArg Arm64.RegFile.mk
      funext i
      by_cases h5 : i = 5#5
      · subst h5; rfl
      · by_cases h3 : i = 3#5
        · subst h3; simp [Arm64.RegFile.read, Arm64.RegFile.write]
        · by_cases h2 : i = 2#5
          · subst h2; simp [Arm64.RegFile.read, Arm64.RegFile.write]
          · have hoth := hfr.regsOther i h2 h3 h5
            unfold Arm64.RegFile.write
            simp only [h5, h3, h2, ↓reduceIte]
            simpa [Arm64.RegFile.read, h0r, hfr_r] using hoth.symm
    apply Arm64.CpuState.ext
    · simpa [Arm64.CpuState.storeMem, Arm64.CpuState.writeReg64, Arm64.CpuState.setPState,
        Arm64.CpuState.setPC, Arm64.CpuState.readReg64] using hregs_eq
    · exact hfr.vregs.symm
    · exact hfr.sp.symm
    · exact hpc.symm
    · rfl
    · exact hmem.symm
    · exact hfr.tpidrEl0.symm
    · exact hfr.fpsr.symm
    · exact hfr.fpcr.symm
    · exact hfr.tbi0.symm
    · exact hfr.dit.symm
    · exact hfr.exclFails.symm
    · exact hexcl.symm
    · exact hfr.cpu.symm
    · exact hfr.sve.symm
    · exact hfr.icache.symm
    · exact hrun.trans hfr.status.symm
    · exact hfr.os.symm
  rwa [hsf_eq] at hag_reg

/-! ## 8. Master Soundness Theorems -/

/-- Monitored constant-time (`MonStepReachesTrace`) soundness of `tryStepMuslMemsetZvaDiamond`:
    case-splits `s.cpu.zvaGranule` (`.b64` vs `.b128`), proving both branches are `.varTime`-free,
    zero exact `[x3 + 0x10, x4)`, preserve `mon`, `exclMon`, `Agrees`, `KeepsFrozen`,
    `guardedStatic`, `GuardedStaticMapped`, and `GuardedPreserved`, and return cleanly to `x30`. -/
theorem tryStepMuslMemsetZvaDiamond_guarded_mon_sound_ct
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {mon : Bool} {s : Arm64.State}
    {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hrun : s.status = .Running)
    (hct_tr : (AsmCore.ctTrace? tr).isSome = true)
    (hstep : tryStepMuslMemsetZvaDiamond ps = some ps') :
    Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
      (fun mon' s' tr' => mon' = mon ∧ ps'.exclMon = ps.exclMon ∧
        ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
          ps'.guardedStatic = ps.guardedStatic ∧
          (GuardedStaticMapped ps →
            GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) ∧
          (AsmCore.ctTrace? tr').isSome = true) mon s tr := by
  unfold tryStepMuslMemsetZvaDiamond at hstep
  dsimp only at hstep
  by_cases hhdr :
      (checkZvaSlot ps ps.fs.pc isMemsetMrsDczid &&
       (ps.fs.pc.toNat &&& 3) == 0 &&
       decide (ps.fs.pc.toNat + 0x6c ≤ Arm64.USER_VA_LIMIT) &&
       (ps.getVRegTag 0#5).isConc &&
       ps.fs.readVReg 0#5 == 0#128 &&
       (ps.getGprTag (.gpr 30#5)).isConc) = true
  · simp only [hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
    cases hmr : matchMemsetSameBaseRange (ps.fs.readReg64 (.gpr 3#5)) (ps.fs.readReg64 (.gpr 4#5))
        (ps.getGprTag (.gpr 3#5)) (ps.getGprTag (.gpr 4#5)) with
    | none => rw [hmr] at hstep; cases hstep
    | some rng =>
      rw [hmr] at hstep; dsimp only at hstep
      rcases rng with ⟨startVal, startTag, len⟩
      cases hres : ps.resolvePtr startVal startTag len with
      | none => rw [hres] at hstep; cases hstep
      | some ra =>
        rw [hres] at hstep; dsimp only at hstep
        by_cases htail :
            (!ps.resolvedOverlapsGuarded ra len &&
             ps.fs.mem.fastCanWrite ra.shadowEa len &&
             checkMuslMemsetZvaTail ps ps.fs.pc) = true
        · simp only [htail, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq] at hstep
          subst hstep
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hhdr htail
          obtain ⟨⟨⟨⟨⟨hs0_chk, hmod_b⟩, hpc_lim⟩, hv0_tag_b⟩, hv0_val⟩, hx30_tag_b⟩ := hhdr
          obtain ⟨⟨hng, hcw_sh⟩, htail_chk⟩ := htail
          have huv : Arm64.USER_VA_LIMIT < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT; omega
          have hmod : ps.fs.pc.toNat % 4 = 0 := by
            rwa [Nat.and_two_pow_sub_one_eq_mod ps.fs.pc.toNat 2] at hmod_b
          have hv0_tag : ps.getVRegTag 0#5 = .conc := by
            cases hv : ps.getVRegTag 0#5 with
            | conc => rfl | _ => simp [hv, VRegTag.isConc] at hv0_tag_b
          have hv0_s : s.readVReg128 0#5 = 0#128 := by
            have hvr := hag.vregs 0#5
            simp only [Arm64PartialFastState.getVRegTag] at hv0_tag
            rw [hv0_tag] at hvr
            have hveq : s.vregs.read 0#5 = ps.fs.vregs.get 0#5 := hvr
            exact hveq.trans hv0_val
          have hx30_tag : ps.getGprTag (.gpr 30#5) = .conc := by
            cases ht : ps.getGprTag (.gpr 30#5) with
            | conc => rfl | _ => simp [ht, RegTag.isConc] at hx30_tag_b
          have hrange :
              startTag.agrees ρ startVal (s.readReg64 (.gpr 3#5) + 0x10#64) ∧
              (s.readReg64 (.gpr 3#5)).toNat % 16 = 0 ∧
              0x90 ≤ len ∧
              (s.readReg64 (.gpr 3#5)).toNat + (len + 0x10) ≤ Arm64.USER_VA_LIMIT ∧
              s.readReg64 (.gpr 4#5) = (s.readReg64 (.gpr 3#5) + 0x10#64) + BitVec.ofNat 64 len := by
            have hag3 := hag.readReg64_agrees (.gpr 3#5)
            have hag4 := hag.readReg64_agrees (.gpr 4#5)
            cases ht3 : ps.getGprTag (.gpr 3#5) <;> cases ht4 : ps.getGprTag (.gpr 4#5) <;>
              simp only [ht3, ht4, matchMemsetSameBaseRange] at hmr <;> try cases hmr
            · split at hmr
              · rename_i hc
                injection hmr with hmr'; rcases hmr' with ⟨rfl, rfl, rfl⟩
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
                rcases hc with ⟨hc_mod, hc_diff⟩
                rw [ht3] at hag3; rw [ht4] at hag4
                dsimp only [RegTag.agrees] at hag3 hag4
                have hmod16 : (ps.fs.readReg64 (.gpr 3#5)).toNat % 16 = 0 := by
                  rwa [Nat.and_two_pow_sub_one_eq_mod _ 4] at hc_mod
                have hst_ag : RegTag.conc.agrees ρ
                    (ps.fs.readReg64 (.gpr 3#5) + 0x10#64) (s.readReg64 (.gpr 3#5) + 0x10#64) := by
                  dsimp only [RegTag.agrees]; rw [hag3]
                obtain ⟨hsh_ra, _, hval⟩ := ps.resolvePtr_sound hres hst_ag
                have hx3_lt64 : (ps.fs.readReg64 (.gpr 3#5)).toNat < 2 ^ 64 := (ps.fs.readReg64 (.gpr 3#5)).isLt
                have hx4_lt64 : (ps.fs.readReg64 (.gpr 4#5)).toNat < 2 ^ 64 := (ps.fs.readReg64 (.gpr 4#5)).isLt
                have hto16 : (ps.fs.readReg64 (.gpr 3#5) + 0x10#64).toNat =
                    (ps.fs.readReg64 (.gpr 3#5)).toNat + 0x10 := bv64_add_ofNat_toNat (by omega)
                have hx4_le : (ps.fs.readReg64 (.gpr 4#5)).toNat ≤ Arm64.USER_VA_LIMIT := by
                  cases ra with
                  | static a =>
                    dsimp only [ResolvedAddr.shadowEa] at hsh_ra
                    dsimp only [Arm64PartialFastState.ResolvedAddrValid] at hval
                    rw [hsh_ra, hto16] at hval; omega
                  | rel _ _ _ =>
                    unfold Arm64PartialFastState.resolvePtr resolveTaggedPtr at hres
                    dsimp only at hres; split at hres <;> cases hres
                refine ⟨hst_ag, by rw [hag3]; exact hmod16, by omega, by rw [hag3]; omega, ?_⟩
                rw [hag3, hag4]; apply BitVec.eq_of_toNat_eq
                rw [bv64_add_ofNat_toNat (by omega), hto16]; omega
              · cases hmr
            · rename_i id3 off3 id4 off4
              split at hmr
              · rename_i hc
                injection hmr with hmr'; rcases hmr' with ⟨rfl, rfl, rfl⟩
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
                rcases hc with ⟨⟨hid_eq, hmod16_b⟩, hdiff_ge⟩; subst hid_eq
                rw [ht3] at hag3; rw [ht4] at hag4
                rcases hag3 with ⟨hsh3, hre3⟩; rcases hag4 with ⟨hsh4, hre4⟩
                have hoff3_lt64 : off3.toNat < 2 ^ 64 := off3.isLt
                have hoff4_lt64 : off4.toNat < 2 ^ 64 := off4.isLt
                have hmod16_off : off3.toNat % 16 = 0 := by
                  rwa [Nat.and_two_pow_sub_one_eq_mod _ 4] at hmod16_b
                have hst_ag : (RegTag.relPtr id3 (off3 + 0x10#64)).agrees ρ
                    (ps.fs.readReg64 (.gpr 3#5) + 0x10#64) (s.readReg64 (.gpr 3#5) + 0x10#64) :=
                  ⟨by rw [hsh3, BitVec.add_assoc], by rw [hre3, BitVec.add_assoc]⟩
                have hoff16 : (off3 + 0x10#64).toNat = off3.toNat + 0x10 := bv64_add_ofNat_toNat (by omega)
                obtain ⟨_, _, hval_r⟩ := ps.resolvePtr_sound hres hst_ag
                have hra_eq : ra = .rel id3 (off3 + 0x10#64) (ps.fs.readReg64 (.gpr 3#5) + 0x10#64) := by
                  unfold Arm64PartialFastState.resolvePtr resolveTaggedPtr at hres
                  dsimp only at hres
                  cases hlu : lookupMmapRegion ps.mmaps id3 with
                  | none => rw [hlu] at hres; cases hres
                  | some r =>
                    rw [hlu] at hres; unfold resolveTaggedRelOpt at hres
                    dsimp only at hres
                    split at hres
                    · exact (Option.some.inj hres).symm
                    · cases hres
                have hr_props : (ρ id3).toNat % 4096 = 0 ∧
                    (ρ id3).toNat + off4.toNat ≤ Arm64.USER_VA_LIMIT := by
                  rw [hra_eq] at hval_r
                  rcases hval_r with ⟨_, r, hlu, hact, hbound⟩
                  obtain ⟨hrmem, hrid⟩ := lookupMmapRegion_mem hlu; subst hrid
                  have hmod4096 := (hag.placementOk.2.2.2.2.1 r hrmem hact).2.2.2.1
                  have hlim_r := (hag.placementOk.2.2.2.2.1 r hrmem hact).2.2.2.2.2
                  exact ⟨hmod4096, by omega⟩
                have hx3_toNat : (s.readReg64 (.gpr 3#5)).toNat = (ρ id3).toNat + off3.toNat := by
                  rw [hre3, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                refine ⟨hst_ag, by rw [hx3_toNat]; omega, by omega, by rw [hx3_toNat]; omega, ?_⟩
                rw [hre3, hre4, BitVec.add_assoc, BitVec.add_assoc]
                exact congrArg (ρ id3 + ·) (by
                  rw [← BitVec.add_assoc]; apply BitVec.eq_of_toNat_eq
                  rw [bv64_add_ofNat_toNat (by rw [hoff16]; omega), hoff16]; omega)
              · cases hmr
          rcases hrange with ⟨hst_ag, hx3_mod16, hlen_ge, hx3_lim, hx4_eq⟩
          obtain ⟨_, hre_eq, hval⟩ := ps.resolvePtr_sound hres hst_ag
          let base : BitVec 64 := ra.realEa ρ
          have hcw_s : s.mem.canWrite base len = true := hag.resolvedAddr_canWrite hval hcw_sh
          let pc := ps.fs.pc
          have hslot : ∀ {off : Nat} {p : Arm64.Instr → Bool} {want : Arm64.Instr},
              off % 4 = 0 → off + 4 ≤ 0x6c →
              checkZvaSlot ps (pc + BitVec.ofNat 64 off) p = true →
              (∀ inst, p inst = true → inst = want) →
              Arm64.Program.pureMem.fetchMem s.mem (pc + BitVec.ofNat 64 off) = some want :=
            fun h4 hle hchk hp =>
              let ⟨hm, hl⟩ := zva_window_addr_props hmod hpc_lim h4 hle
              checkZvaSlot_sound hag hm hl hchk hp
          unfold checkMuslMemsetZvaTail at htail_chk
          simp only [Bool.and_eq_true] at htail_chk
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩, hc7⟩, hc8⟩,
            hc9⟩, hc10⟩, hc11⟩, hc12⟩, hc13⟩, hc14⟩, hc15⟩, hc16⟩, hc17⟩, hc18⟩, hc19⟩, hc20⟩,
            hc21⟩, hc22⟩, hc23⟩, hc24⟩, hc25⟩, hc26⟩ := htail_chk
          have hf0 : Arm64.Program.pureMem.fetchMem s.mem pc =
              some (.sysReg true 0x5807#15 (.gpr 5#5)) :=
            checkZvaSlot_sound hag hmod (by show ps.fs.pc.toNat + 4 ≤ Arm64.USER_VA_LIMIT; omega)
              hs0_chk (fun _ => isMemsetMrsDczid_eq)
          have hf1 := hslot (off := 0x04) (by decide) (by decide) hc1 (fun _ => isMemsetAndX5Mask_eq)
          have hf2 := hslot (off := 0x08) (by decide) (by decide) hc2 (fun _ => isMemsetCmpX5Four_eq)
          have hf3 := hslot (off := 0x0c) (by decide) (by decide) hc3 (fun _ => isMemsetBne38_eq)
          have hf4 := hslot (off := 0x10) (by decide) (by decide) hc4 (fun _ => isMemsetStrQ0X3_16_eq)
          have hf5 := hslot (off := 0x14) (by decide) (by decide) hc5 (fun _ => isMemsetStpQ0X3_32_eq)
          have hf6 := hslot (off := 0x18) (by decide) (by decide) hc6 (fun _ => isMemsetAndX3Align64_eq)
          have hf7 := hslot (off := 0x1c) (by decide) (by decide) hc7 (fun _ => isMemsetSubX2X4X3_eq)
          have hf8 := hslot (off := 0x20) (by decide) (by decide) hc8 (fun _ => isMemsetSubX2_128_eq)
          have hf9 := hslot (off := 0x24) (by decide) (by decide) hc9 (fun _ => isMemsetNop_eq)
          have hf10 := hslot (off := 0x28) (by decide) (by decide) hc10 (fun _ => isMemsetAddX3_64_eq)
          have hf11 := hslot (off := 0x2c) (by decide) (by decide) hc11 (fun _ => isMemsetDcZvaX3_eq)
          have hf12 := hslot (off := 0x30) (by decide) (by decide) hc12 (fun _ => isMemsetSubsX2_64_eq)
          have hf13 := hslot (off := 0x34) (by decide) (by decide) hc13 (fun _ => isMemsetBhiLoop_eq)
          have hf14 := hslot (off := 0x38) (by decide) (by decide) hc14 (fun _ => isMemsetStpQ0X4_m64_eq)
          have hf15 := hslot (off := 0x3c) (by decide) (by decide) hc15 (fun _ => isMemsetStpQ0X4_m32_eq)
          have hf16 := hslot (off := 0x40) (by decide) (by decide) hc16 (fun _ => isMemsetRet_eq)
          have hf17 := hslot (off := 0x44) (by decide) (by decide) hc17 (fun _ => isMemsetSubX2X4X3_eq)
          have hf18 := hslot (off := 0x48) (by decide) (by decide) hc18 (fun _ => isMemsetSubX3_16_eq)
          have hf19 := hslot (off := 0x4c) (by decide) (by decide) hc19 (fun _ => isMemsetSubX2_80_eq)
          have hf20 := hslot (off := 0x50) (by decide) (by decide) hc20 (fun _ => isMemsetStpQ0X3_32_eq)
          have hf21 := hslot (off := 0x54) (by decide) (by decide) hc21 (fun _ => isMemsetStpQ0X3Pre64_eq)
          have hf22 := hslot (off := 0x58) (by decide) (by decide) hc22 (fun _ => isMemsetSubsX2_64_eq)
          have hf23 := hslot (off := 0x5c) (by decide) (by decide) hc23 (fun _ => isMemsetBhiLoop_eq)
          have hf24 := hslot (off := 0x60) (by decide) (by decide) hc24 (fun _ => isMemsetStpQ0X4_m64_eq)
          have hf25 := hslot (off := 0x64) (by decide) (by decide) hc25 (fun _ => isMemsetStpQ0X4_m32_eq)
          have hf26 := hslot (off := 0x68) (by decide) (by decide) hc26 (fun _ => isMemsetRet_eq)
          have hcore :
              Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
                (fun mon' sf tr' => mon' = mon ∧
                  sf.pc = s.readReg64 (.gpr 30#5) ∧
                  sf.mem = s.mem.zeroNonFrozen base len ∧
                  sf.exclMon = none ∧
                  MemsetFrameInv s sf ∧
                  (AsmCore.ctTrace? tr').isSome = true) mon s tr := by
            cases hzva : s.cpu.zvaGranule with
            | b64 =>
              exact pathA_b64_reaches hrun hag.pendingMovprfx hag.icacheSynced hzva hcw_s
                hag.actual_isLazyFree_false hv0_s hag.pc hre_eq hx3_mod16 hlen_ge hx3_lim
                (by rw [← hre_eq] at hx4_eq; exact hx4_eq) hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10 hf11 hf12 hf13
                hf14 hf15 hf16 hct_tr
            | b128 =>
              exact pathB_b128_reaches hrun hag.pendingMovprfx hag.icacheSynced hzva hcw_s
                hag.actual_isLazyFree_false hv0_s hag.pc hre_eq hlen_ge hx3_lim
                (by rw [← hre_eq] at hx4_eq; exact hx4_eq) hf0 hf1 hf2 hf3 hf17 hf18 hf19 hf20 hf21 hf22 hf23 hf24 hf25
                hf26 hct_tr
          refine monStepReachesTrace_mono ?_ hcore
          rintro mon' sf tr' ⟨hmon', hpc', hmem', hexcl', hfr', hct'⟩
          refine ⟨hmon', muslMemsetDiamondPostState_exclMon ps ra len, ρ,
            muslMemsetDiamondPostState_agrees hag hrun hval hcw_sh hx30_tag hfr' hmem' hexcl' hpc',
            by rw [hmem']; exact keepsFrozen_zeroNonFrozen s.mem base len,
            muslMemsetDiamondPostState_guardedStatic ps ra len, fun hgm => ⟨?_, ?_⟩, hct'⟩
          · refine guardedStaticMapped_of_same_perm
              (muslMemsetDiamondPostState_guardedStatic ps ra len) (fun a _ hm => ?_) hgm
            simp only [muslMemsetDiamondPostState, PartialMemTags.force_eq,
              Arm64PartialFastState.setPc_fs_mem, Arm64PartialFastState.poisonPState_fs_mem,
              Arm64PartialFastState.setReg64_fs_mem, Arm64FastState.withMem]
            rw [FastMem.perm_eq, FastMem.toMem_zeroNonFrozen, zeroNonFrozen_perm,
              ← FastMem.perm_eq]
            exact hm
          · intro p hp a ha
            rw [hmem']
            exact zeroNonFrozen_cells_out s.mem base len
              (resolvedOverlapsGuarded_false_not_in hag hval hng hgm p hp a ha)
        · simp only [Bool.eq_false_iff.mpr htail, Bool.not_false, ↓reduceIte] at hstep; cases hstep
  · simp only [Bool.eq_false_iff.mpr hhdr, Bool.not_false, ↓reduceIte] at hstep; cases hstep

/-- Constant-time (`StepReachesTrace`) guarded soundness of `tryStepMuslMemsetZvaDiamond`. -/
theorem tryStepMuslMemsetZvaDiamond_guarded_sound_ct
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hrun : s.status = .Running)
    (hct_tr : (AsmCore.ctTrace? tr).isSome = true)
    (hstep : tryStepMuslMemsetZvaDiamond ps = some ps') :
    Arm64.StepReachesTrace Arm64.Program.pureMem
      (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) ∧
        (AsmCore.ctTrace? tr').isSome = true) s tr :=
  stepReachesTrace_mono
    (fun _ _ ⟨_, _, _, ρ', hag', hkf, hgs, hg, hct⟩ => ⟨ρ', hag', hkf, hgs, hg, hct⟩)
    (Arm64.Process.stepReachesTrace_of_monStepReachesTrace
      (tryStepMuslMemsetZvaDiamond_guarded_mon_sound_ct (mon := false) hag hrun hct_tr hstep))

/-- Constant-time (`StepReachesTrace`) soundness of `tryStepMuslMemsetZvaDiamond`. -/
theorem tryStepMuslMemsetZvaDiamond_sound_ct
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hrun : s.status = .Running)
    (hct_tr : (AsmCore.ctTrace? tr).isSome = true)
    (hstep : tryStepMuslMemsetZvaDiamond ps = some ps') :
    Arm64.StepReachesTrace Arm64.Program.pureMem
      (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        (AsmCore.ctTrace? tr').isSome = true) s tr :=
  stepReachesTrace_mono
    (fun _ _ ⟨ρ', hag', hkf, _, _, hct⟩ => ⟨ρ', hag', hkf, hct⟩)
    (tryStepMuslMemsetZvaDiamond_guarded_sound_ct hag hrun hct_tr hstep)

/-- Guarded relational soundness of `tryStepMuslMemsetZvaDiamond` under `Arm64.Program.pureMem`. -/
theorem tryStepMuslMemsetZvaDiamond_guarded_sound
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : s.status = .Running)
    (hstep : tryStepMuslMemsetZvaDiamond ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) s :=
  stepReaches_of_stepReachesTrace
    (fun _ _ ⟨ρ', hag', hkf, hgs, hg, _⟩ => ⟨ρ', hag', hkf, hgs, hg⟩)
    (tryStepMuslMemsetZvaDiamond_guarded_sound_ct (tr := []) hag hrun rfl hstep)

/-- Relational soundness of `tryStepMuslMemsetZvaDiamond` under `Arm64.Program.pureMem`. -/
theorem tryStepMuslMemsetZvaDiamond_sound
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : s.status = .Running)
    (hstep : tryStepMuslMemsetZvaDiamond ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s :=
  stepReaches_of_stepReachesTrace
    (fun _ _ ⟨ρ', hag', hkf, _⟩ => ⟨ρ', hag', hkf⟩)
    (tryStepMuslMemsetZvaDiamond_sound_ct (tr := []) hag hrun rfl hstep)

end ProofLib.Arm64.FastExec
