/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.FastExec.State
public import ProofLib.Arm64.FastExec.EvalHotAlu
public import ProofLib.Arm64.FastExec.EvalHotMem
public import ProofLib.Arm64.FastExec.EvalFallback

/-!
# AArch64 Read-Only Reconvergent Branch Diamond (`ProofLib.Arm64.FastExec.ReconvergentDiamond`)

- **Layer / Role**: AArch64 fast partial-execution diamond merge (`ProofLibFastExecArm64`,
  `Role::Proof`).
- **Purpose & Key Exports**:
  1. **Executable Instruction-Window Verifier (`fetchDiamondInstr?`, `checkDiamondSlot`,
     `checkZeroSlackDiamondWindow`)**:
     Verifies every reachable instruction word in the 22-word (`0x58`-byte) read-only allocator
     zero-slack branch diamond directly against `decCache` and `FastMem` (`fastRead32Exec?` or
     `fastCanExec` + `read32` + concrete `memTags`), using explicit pattern matching with zero
     opaque `BEq` instances.
  2. **Reconvergent Diamond Step (`zeroSlackDiamondPostState`, `tryStepZeroSlackDiamond`)**:
     Handles the read-only zero-slack reconvergent branch diamond entered at `cbz w4, +0x10` when
     a byte loaded from a reused allocator slot carries a relocatable pointer byte (`.relByte`),
     making the branch direction genuinely depend on the demonic `mmap` placement `ρ`. When the
     zero-slack preconditions hold (`x5 = 0`, `x3 < 32`, upper 32 bits of `x1 = 0`, and
     `mem[x0 - 4] = 0`), all dynamic paths through the diamond are pure, read-only,
     `.varTime`-free, and reconverge at `pc + 0x58` with `w1 = 0`, `w4 = 0`, unchanged memory,
     and only scratch registers `x3`, `x7`, `x8`, and `pstate` poisoned.
  3. **Turnkey Soundness Theorems (`tryStepZeroSlackDiamond_sound`,
     `tryStepZeroSlackDiamond_sound_ct`)**:
     Prove full multi-step demonic reachability under `Arm64.Program.pureMem` (`Arm64.StepReaches`
     and constant-time `Arm64.StepReachesTrace`), preserving `Agrees` and `KeepsFrozen`.
  4. **Generic Bounded Read-Only `cbz`/`cbnz` Reconvergent-Diamond & Fork Exports
     (`partialStateEqNoMem`, `evalReadOnlyPartial`, `stepReadOnlyPartial`, `stepReadOnlyPartialCt`,
     `forkCbzPartial`, `tryForkCbzPartial`, `tryJoinLoop`, `tryStepCbzDiamond`,
     `tryStepCbzDiamondCt`)**:
     When a `cbz`/`cbnz` instruction cannot be evaluated directly because its tested register
     carries a relocatable or unknown tag, `tryForkCbzPartial` exposes the single-step branch fork
     with guarded and unguarded demonic reachability theorems (`forkCbzPartial_sound`,
     `tryForkCbzPartial_guardedStatic`, `tryForkCbzPartial_fs_mem`,
     `tryForkCbzPartial_stepReaches`, `tryForkCbzPartial_guarded_sound`,
     `tryForkCbzPartial_sound`), while `tryStepCbzDiamond` / `tryStepCbzDiamondCt` fork both branch
     targets and step whichever branch has smaller PC using strictly read-only non-syscall
     instructions (up to `cbzDiamondFuel = 64` total steps) until both branches reconverge to
     identical light state (`partialStateEqNoMem`), with guarded `StepReaches` and
     `StepReachesTrace` soundness theorems (`tryStepCbzDiamond_guarded_sound`,
     `tryStepCbzDiamond_sound`, `tryStepCbzDiamondCt_guarded_sound`,
     `tryStepCbzDiamondCt_sound`).
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.FastExec

open ProofLib.Core.FastExec

/-! ## 1. Instruction-Window Fetch & Transparent Slot Matchers -/

/-- Fetch and decode the 32-bit instruction word at `addr` without mutating `ps`:
    consults `ps.fs.decCache` first, then falls back to concrete `memTags` plus
    `ps.fs.mem.fastRead32Exec?` (or `fastCanExec` + `read32`) and `Arm64.decode`. -/
@[expose] def fetchDiamondInstr? (ps : Arm64PartialFastState) (addr : BitVec 64) :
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
@[expose, inline] def checkDiamondSlot (ps : Arm64PartialFastState) (addr : BitVec 64)
    (p : Arm64.Instr → Bool) : Bool :=
  Option.casesOn (motive := fun _ => Bool) (fetchDiamondInstr? ps addr) false p

/-- Slot 0 & Slot 5: `cbz w4, +0x10`. -/
@[expose] def isDiamondCbzW4 : Arm64.Instr → Bool
  | .cbz .W32 false (.gpr r) off => r == 4#5 && off == 0x10#64
  | _ => false

/-- Slot 1: `ldurh w1, [x0, #-2]`. -/
@[expose] def isDiamondLdrhW1 : Arm64.Instr → Bool
  | .ldr .W32 .H16 false (.gpr rt) (.UnscaledOffset (.gpr rb) off) =>
    rt == 1#5 && rb == 0#5 && off == 0xfffffffffffffffe#64
  | _ => false

/-- Slot 2: `add w1, w1, #1`. -/
@[expose] def isDiamondAddW1 : Arm64.Instr → Bool
  | .addSubImm .W32 .ADD (.gpr rd) (.gpr rn) imm false =>
    rd == 1#5 && rn == 1#5 && imm == 1#12
  | _ => false

/-- Slot 3: `and w1, w1, #0xff`. -/
@[expose] def isDiamondAndW1 : Arm64.Instr → Bool
  | .logicalImm .W32 .AND (.gpr rd) (.gpr rn) mask =>
    rd == 1#5 && rn == 1#5 && mask == 0x000000ff000000ff#64
  | _ => false

/-- Slot 4: `ldurb w4, [x0, #-4]`. -/
@[expose] def isDiamondLdrbW4 : Arm64.Instr → Bool
  | .ldr .W32 .B8 false (.gpr rt) (.UnscaledOffset (.gpr rb) off) =>
    rt == 4#5 && rb == 0#5 && off == 0xfffffffffffffffc#64
  | _ => false

/-- Slot 9 & Slot 20: `cmp x5, w1, sxtw`. -/
@[expose] def isDiamondCmpX5W1 : Arm64.Instr → Bool
  | .addSubExt .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .SXTW amt =>
    rn == 5#5 && rm == 1#5 && amt == 0
  | _ => false

/-- Slot 10: `b.cs +0x30`. -/
@[expose] def isDiamondBcs : Arm64.Instr → Bool
  | .bCond .CS off => off == 0x30#64
  | _ => false

/-- Slot 11: `orr x3, x5, x3, lsr #5`. -/
@[expose] def isDiamondOrrX3Lsr5 : Arm64.Instr → Bool
  | .logicalShift .W64 .ORR (.gpr rd) (.gpr rn) (.gpr rm) .LSR amt =>
    rd == 3#5 && rn == 5#5 && rm == 3#5 && amt == 5
  | _ => false

/-- Slot 12: `orn w7, wzr, w5`. -/
@[expose] def isDiamondOrnW7 : Arm64.Instr → Bool
  | .logicalShift .W32 .ORN (.gpr rd) .xzr (.gpr rm) .LSL amt =>
    rd == 7#5 && rm == 5#5 && amt == 0
  | _ => false

/-- Slot 13: `orr x3, x3, x3, lsr #2`. -/
@[expose] def isDiamondOrrX3Lsr2 : Arm64.Instr → Bool
  | .logicalShift .W64 .ORR (.gpr rd) (.gpr rn) (.gpr rm) .LSR amt =>
    rd == 3#5 && rn == 3#5 && rm == 3#5 && amt == 2
  | _ => false

/-- Slot 14: `orr x3, x3, x3, lsr #4`. -/
@[expose] def isDiamondOrrX3Lsr4 : Arm64.Instr → Bool
  | .logicalShift .W64 .ORR (.gpr rd) (.gpr rn) (.gpr rm) .LSR amt =>
    rd == 3#5 && rn == 3#5 && rm == 3#5 && amt == 4
  | _ => false

/-- Slot 15: `and w8, w1, w3`. -/
@[expose] def isDiamondAndW8 : Arm64.Instr → Bool
  | .logicalShift .W32 .AND (.gpr rd) (.gpr rn) (.gpr rm) .LSL amt =>
    rd == 8#5 && rn == 1#5 && rm == 3#5 && amt == 0
  | _ => false

/-- Slot 16: `and w1, w1, w3`. -/
@[expose] def isDiamondAndW1W3 : Arm64.Instr → Bool
  | .logicalShift .W32 .AND (.gpr rd) (.gpr rn) (.gpr rm) .LSL amt =>
    rd == 1#5 && rn == 1#5 && rm == 3#5 && amt == 0
  | _ => false

/-- Slot 17: `cmp x5, x1`. -/
@[expose] def isDiamondCmpX5X1 : Arm64.Instr → Bool
  | .addSubShift .W64 .SUBS .xzr (.gpr rn) (.gpr rm) .LSL amt =>
    rn == 5#5 && rm == 1#5 && amt == 0
  | _ => false

/-- Slot 18: `add w1, w8, w7`. -/
@[expose] def isDiamondAddW1W8W7 : Arm64.Instr → Bool
  | .addSubShift .W32 .ADD (.gpr rd) (.gpr rn) (.gpr rm) .LSL amt =>
    rd == 1#5 && rn == 8#5 && rm == 7#5 && amt == 0
  | _ => false

/-- Slot 19: `csel w1, w1, w8, cc`. -/
@[expose] def isDiamondCselW1 : Arm64.Instr → Bool
  | .condSelect .W32 .CSEL (.gpr rd) (.gpr rn) (.gpr rm) .CC =>
    rd == 1#5 && rn == 1#5 && rm == 8#5
  | _ => false

/-- Slot 21: `b.cc -0x3c`. -/
@[expose] def isDiamondBcc : Arm64.Instr → Bool
  | .bCond .CC off => off == 0xffffffffffffffc4#64
  | _ => false

/-- Verify all 19 reachable instruction slots (`0..5` and `9..21`) of the zero-slack diamond
    window starting at `pc`. Words `6..8` are bypassed by `cbz w4, +0x10` at slot 5 whenever
    `mem[x0 - 4] = 0`. -/
@[expose] def checkZeroSlackDiamondWindow (ps : Arm64PartialFastState) (pc : BitVec 64) : Bool :=
  checkDiamondSlot ps pc               isDiamondCbzW4 &&
  checkDiamondSlot ps (pc + 0x04#64)   isDiamondLdrhW1 &&
  checkDiamondSlot ps (pc + 0x08#64)   isDiamondAddW1 &&
  checkDiamondSlot ps (pc + 0x0c#64)   isDiamondAndW1 &&
  checkDiamondSlot ps (pc + 0x10#64)   isDiamondLdrbW4 &&
  checkDiamondSlot ps (pc + 0x14#64)   isDiamondCbzW4 &&
  checkDiamondSlot ps (pc + 0x24#64)   isDiamondCmpX5W1 &&
  checkDiamondSlot ps (pc + 0x28#64)   isDiamondBcs &&
  checkDiamondSlot ps (pc + 0x2c#64)   isDiamondOrrX3Lsr5 &&
  checkDiamondSlot ps (pc + 0x30#64)   isDiamondOrnW7 &&
  checkDiamondSlot ps (pc + 0x34#64)   isDiamondOrrX3Lsr2 &&
  checkDiamondSlot ps (pc + 0x38#64)   isDiamondOrrX3Lsr4 &&
  checkDiamondSlot ps (pc + 0x3c#64)   isDiamondAndW8 &&
  checkDiamondSlot ps (pc + 0x40#64)   isDiamondAndW1W3 &&
  checkDiamondSlot ps (pc + 0x44#64)   isDiamondCmpX5X1 &&
  checkDiamondSlot ps (pc + 0x48#64)   isDiamondAddW1W8W7 &&
  checkDiamondSlot ps (pc + 0x4c#64)   isDiamondCselW1 &&
  checkDiamondSlot ps (pc + 0x50#64)   isDiamondCmpX5W1 &&
  checkDiamondSlot ps (pc + 0x54#64)   isDiamondBcc

/-! ## 2. Diamond Post-State & Entrypoint (`tryStepZeroSlackDiamond`) -/

/-- Joined post-state at the diamond reconvergence point `pc + 0x58`:
    sets `w1 := 0` and `w4 := 0` concretely, poisons scratch registers `x3`, `x7`, `x8`, and
    `pstate`, advances `pc` by `0x58`, and preserves all other registers, memory, tags, `mmaps`,
    and OS state identically. -/
@[expose] def zeroSlackDiamondPostState (ps : Arm64PartialFastState) : Arm64PartialFastState :=
  let pc' := ps.fs.pc + 0x58#64
  ((((((ps.setReg64Conc (.gpr 1#5) 0#64).setReg64 (.gpr 3#5) 0#64 .unknown).setReg64Conc
    (.gpr 4#5) 0#64).setReg64 (.gpr 7#5) 0#64 .unknown).setReg64 (.gpr 8#5) 0#64
    .unknown).poisonPState).setPc pc'

@[simp] theorem zeroSlackDiamondPostState_exclMon (ps : Arm64PartialFastState) :
    (zeroSlackDiamondPostState ps).exclMon = ps.exclMon := by
  simp [zeroSlackDiamondPostState]

/-- Diamond-merge step for a read-only zero-slack reconvergent branch diamond entered at
    `cbz w4, +0x10`.

    When `w4` carries a relocatable pointer byte whose zero/nonzero test depends on the placement
    map `ρ`, concrete branch evaluation cannot choose a single successor. Whenever the zero-slack
    preconditions hold (`x5 = 0`, `x3 < 32`, `x1[63:32] = 0`, and `mem[x0 - 4] = 0` with a readable
    4-byte header at `[x0 - 4, x0)`) and the 19 reachable instructions in `[pc, pc + 0x58)` match
    the diamond template, every dynamic path is pure, read-only, and reconverges at `pc + 0x58`
    matching `zeroSlackDiamondPostState ps`. -/
@[expose] def tryStepZeroSlackDiamond (ps : Arm64PartialFastState) :
    Option Arm64PartialFastState :=
  let t1 := ps.getGprTag (.gpr 1#5)
  let pc := ps.fs.pc
  if !((ps.getGprTag (.gpr 5#5)).isConc && ps.fs.readReg64 (.gpr 5#5) == 0#64 &&
       (ps.getGprTag (.gpr 3#5)).isConc && decide ((ps.fs.readReg64 (.gpr 3#5)).toNat < 32) &&
       (t1.byteTag 4).isConc && (t1.byteTag 5).isConc &&
       (t1.byteTag 6).isConc && (t1.byteTag 7).isConc &&
       (ps.fs.readReg64 (.gpr 1#5)).extractLsb' 32 32 == 0#32 &&
       (pc.toNat &&& 3) == 0 && decide (pc.toNat + 0x58 ≤ Arm64.USER_VA_LIMIT)) then
    none
  else
    Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      (ps.resolveAddr (ps.fs.readReg64 (.gpr 0#5)) (ps.getGprTag (.gpr 0#5))
        0xfffffffffffffffc#64 4)
      none
      fun ra =>
        let shEa := ra.shadowEa
        if !(ps.fs.mem.fastCanRead shEa 4 &&
             ps.fs.mem.read8 shEa == 0#8 &&
             (ps.memTags.get shEa).isConc &&
             checkZeroSlackDiamondWindow ps pc) then
          none
        else
          some (zeroSlackDiamondPostState ps)

/-! ## 3. Private Soundness Helpers -/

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
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hnone := h.relDisjointStatic r hr hact off hoff
  rw [ha_eq] at hnone
  rw [hnone] at hmap
  cases hmap

private theorem perm_mapped_of_x {p : Option AsmCore.Perm} (hx : p.x = true) :
    p.mapped = true := by
  cases p with
  | none => cases hx
  | some _ => rfl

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
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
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
  have hb0 := (hbyte 0 (by omega)).2
  have hb1 := (hbyte 1 (by omega)).2
  have hb2 := (hbyte 2 (by omega)).2
  have hb3 := (hbyte 3 (by omega)).2
  rw [hb0, hb1, hb2, hb3]

private theorem fetchDiamondInstr?_sound {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} {addr : BitVec 64} {inst : Arm64.Instr}
    (hag : ps.Agrees ρ s)
    (hmod : addr.toNat % 4 = 0)
    (hlim : addr.toNat + 4 ≤ Arm64.USER_VA_LIMIT)
    (hfetch : fetchDiamondInstr? ps addr = some inst) :
    Arm64.Program.pureMem.fetchMem s.mem addr = some inst := by
  unfold fetchDiamondInstr? at hfetch
  cases hget : ps.fs.decCache.get? addr with
  | some cached =>
    rw [hget] at hfetch
    injection hfetch with hinst; subst hinst
    exact DecCache.fetchMem_of_get? hag.decCacheInv hget Arm64.Program.pureMem
  | none =>
    rw [hget] at hfetch
    dsimp only at hfetch
    by_cases hconc : ps.memTags.isRangeAllConc addr 4 = true
    · simp only [hconc, ↓reduceIte] at hfetch
      cases hfr : ps.fs.mem.fastRead32Exec? addr with
      | some w =>
        rw [hfr] at hfetch
        dsimp only at hfetch
        obtain ⟨hex, _, hw_eq⟩ := FastMem.fastRead32Exec?_eq_some hag.permSound hfr
        obtain ⟨hcanExec_s, hread32_s⟩ := fetchMem_of_static_exec hag hlim hconc hex
        unfold Arm64.CpuProgram.fetchMem
        simp [hmod, hcanExec_s, hread32_s, ← hw_eq, hfetch]
      | none =>
        rw [hfr] at hfetch
        dsimp only at hfetch
        by_cases hce : ps.fs.mem.fastCanExec addr 4 = true
        · simp only [hce, ↓reduceIte] at hfetch
          have hex : ps.fs.mem.toMem.canExec addr 4 = true := by
            rwa [FastMem.fastCanExec_eq hag.permSound] at hce
          obtain ⟨hcanExec_s, hread32_s⟩ := fetchMem_of_static_exec hag hlim hconc hex
          unfold Arm64.CpuProgram.fetchMem
          simp [hmod, hcanExec_s, hread32_s, ← FastMem.read32_eq, hfetch]
        · simp only [hce, Bool.false_eq_true, ↓reduceIte] at hfetch
          cases hfetch
    · simp only [hconc, Bool.false_eq_true, ↓reduceIte] at hfetch
      cases hfetch

private theorem checkDiamondSlot_sound {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State} {addr : BitVec 64}
    {p : Arm64.Instr → Bool} {want : Arm64.Instr}
    (hag : ps.Agrees ρ s)
    (hmod : addr.toNat % 4 = 0)
    (hlim : addr.toNat + 4 ≤ Arm64.USER_VA_LIMIT)
    (hchk : checkDiamondSlot ps addr p = true)
    (hp : ∀ inst, p inst = true → inst = want) :
    Arm64.Program.pureMem.fetchMem s.mem addr = some want := by
  unfold checkDiamondSlot at hchk
  cases hfd : fetchDiamondInstr? ps addr with
  | none => rw [hfd] at hchk; cases hchk
  | some inst =>
    rw [hfd] at hchk
    have hinst := hp inst hchk
    subst hinst
    exact fetchDiamondInstr?_sound hag hmod hlim hfd

private theorem window_addr_props {pc : BitVec 64} (hmod : pc.toNat % 4 = 0)
    (hlim : pc.toNat + 0x58 ≤ Arm64.USER_VA_LIMIT) {off : Nat}
    (hoff4 : off % 4 = 0) (hoff : off + 4 ≤ 0x58) :
    (pc + BitVec.ofNat 64 off).toNat % 4 = 0 ∧
    (pc + BitVec.ofNat 64 off).toNat + 4 ≤ Arm64.USER_VA_LIMIT := by
  have huv : Arm64.USER_VA_LIMIT < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT; omega
  have hto : (pc + BitVec.ofNat 64 off).toNat = pc.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [hto]
  omega

private theorem isDiamondCbzW4_eq {inst : Arm64.Instr} (h : isDiamondCbzW4 inst = true) :
    inst = .cbz .W32 false (.gpr 4#5) 0x10#64 := by
  unfold isDiamondCbzW4 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
  · cases h

private theorem isDiamondLdrhW1_eq {inst : Arm64.Instr} (h : isDiamondLdrhW1 inst = true) :
    inst = .ldr .W32 .H16 false (.gpr 1#5) (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffe#64) := by
  unfold isDiamondLdrhW1 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, h.2]
  · cases h

private theorem isDiamondAddW1_eq {inst : Arm64.Instr} (h : isDiamondAddW1 inst = true) :
    inst = .addSubImm .W32 .ADD (.gpr 1#5) (.gpr 1#5) 1#12 false := by
  unfold isDiamondAddW1 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, h.2]
  · cases h

private theorem isDiamondAndW1_eq {inst : Arm64.Instr} (h : isDiamondAndW1 inst = true) :
    inst = .logicalImm .W32 .AND (.gpr 1#5) (.gpr 1#5) 0x000000ff000000ff#64 := by
  unfold isDiamondAndW1 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, h.2]
  · cases h

private theorem isDiamondLdrbW4_eq {inst : Arm64.Instr} (h : isDiamondLdrbW4 inst = true) :
    inst = .ldr .W32 .B8 false (.gpr 4#5) (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffc#64) := by
  unfold isDiamondLdrbW4 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, h.2]
  · cases h

private theorem isDiamondCmpX5W1_eq {inst : Arm64.Instr} (h : isDiamondCmpX5W1 inst = true) :
    inst = .addSubExt .W64 .SUBS .xzr (.gpr 5#5) (.gpr 1#5) .SXTW 0 := by
  unfold isDiamondCmpX5W1 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, h.2]
  · cases h

private theorem isDiamondBcs_eq {inst : Arm64.Instr} (h : isDiamondBcs inst = true) :
    inst = .bCond .CS 0x30#64 := by
  unfold isDiamondBcs at h
  split at h
  · simp only [beq_iff_eq] at h; rw [h]
  · cases h

private theorem isDiamondOrrX3Lsr5_eq {inst : Arm64.Instr} (h : isDiamondOrrX3Lsr5 inst = true) :
    inst = .logicalShift .W64 .ORR (.gpr 3#5) (.gpr 5#5) (.gpr 3#5) .LSR 5 := by
  unfold isDiamondOrrX3Lsr5 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1.1, h.1.1.2, h.1.2, h.2]
  · cases h

private theorem isDiamondOrnW7_eq {inst : Arm64.Instr} (h : isDiamondOrnW7 inst = true) :
    inst = .logicalShift .W32 .ORN (.gpr 7#5) .xzr (.gpr 5#5) .LSL 0 := by
  unfold isDiamondOrnW7 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, h.2]
  · cases h

private theorem isDiamondOrrX3Lsr2_eq {inst : Arm64.Instr} (h : isDiamondOrrX3Lsr2 inst = true) :
    inst = .logicalShift .W64 .ORR (.gpr 3#5) (.gpr 3#5) (.gpr 3#5) .LSR 2 := by
  unfold isDiamondOrrX3Lsr2 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1.1, h.1.1.2, h.1.2, h.2]
  · cases h

private theorem isDiamondOrrX3Lsr4_eq {inst : Arm64.Instr} (h : isDiamondOrrX3Lsr4 inst = true) :
    inst = .logicalShift .W64 .ORR (.gpr 3#5) (.gpr 3#5) (.gpr 3#5) .LSR 4 := by
  unfold isDiamondOrrX3Lsr4 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1.1, h.1.1.2, h.1.2, h.2]
  · cases h

private theorem isDiamondAndW8_eq {inst : Arm64.Instr} (h : isDiamondAndW8 inst = true) :
    inst = .logicalShift .W32 .AND (.gpr 8#5) (.gpr 1#5) (.gpr 3#5) .LSL 0 := by
  unfold isDiamondAndW8 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1.1, h.1.1.2, h.1.2, h.2]
  · cases h

private theorem isDiamondAndW1W3_eq {inst : Arm64.Instr} (h : isDiamondAndW1W3 inst = true) :
    inst = .logicalShift .W32 .AND (.gpr 1#5) (.gpr 1#5) (.gpr 3#5) .LSL 0 := by
  unfold isDiamondAndW1W3 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1.1, h.1.1.2, h.1.2, h.2]
  · cases h

private theorem isDiamondCmpX5X1_eq {inst : Arm64.Instr} (h : isDiamondCmpX5X1 inst = true) :
    inst = .addSubShift .W64 .SUBS .xzr (.gpr 5#5) (.gpr 1#5) .LSL 0 := by
  unfold isDiamondCmpX5X1 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, h.2]
  · cases h

private theorem isDiamondAddW1W8W7_eq {inst : Arm64.Instr} (h : isDiamondAddW1W8W7 inst = true) :
    inst = .addSubShift .W32 .ADD (.gpr 1#5) (.gpr 8#5) (.gpr 7#5) .LSL 0 := by
  unfold isDiamondAddW1W8W7 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1.1, h.1.1.2, h.1.2, h.2]
  · cases h

private theorem isDiamondCselW1_eq {inst : Arm64.Instr} (h : isDiamondCselW1 inst = true) :
    inst = .condSelect .W32 .CSEL (.gpr 1#5) (.gpr 1#5) (.gpr 8#5) .CC := by
  unfold isDiamondCselW1 at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, h.1.2, h.2]
  · cases h

private theorem isDiamondBcc_eq {inst : Arm64.Instr} (h : isDiamondBcc inst = true) :
    inst = .bCond .CC 0xffffffffffffffc4#64 := by
  unfold isDiamondBcc at h
  split at h
  · simp only [beq_iff_eq] at h; rw [h]
  · cases h

private theorem regTag_eq_conc_of_isConc {t : RegTag} (h : t.isConc = true) : t = .conc := by
  cases t <;> simp [RegTag.isConc] at h ⊢

private theorem mem_canRead_subrange4 {m : AsmCore.Memory} {a : BitVec 64}
    (h : m.canRead a 4 = true) :
    m.canRead a 1 = true ∧ m.canRead (a + 2#64) 2 = true := by
  simp only [AsmCore.Mem.canRead, AsmCore.Mem.allPerm, AsmCore.Mem.allMetaReadable,
    Bool.and_eq_true, Bool.and_true] at h ⊢
  have ha2 : a + 1#64 + 1#64 = a + 2#64 := by bv_omega
  rw [ha2] at h
  exact ⟨⟨h.1.1, h.2.1⟩, ⟨⟨h.1.2.2.1, h.1.2.2.2⟩, ⟨h.2.2.2.1, h.2.2.2.2⟩⟩⟩

private theorem bv64_hi32_eq_of_bytes {a b : BitVec 64}
    (h4 : a.extractLsb' (8 * 4) 8 = b.extractLsb' (8 * 4) 8)
    (h5 : a.extractLsb' (8 * 5) 8 = b.extractLsb' (8 * 5) 8)
    (h6 : a.extractLsb' (8 * 6) 8 = b.extractLsb' (8 * 6) 8)
    (h7 : a.extractLsb' (8 * 7) 8 = b.extractLsb' (8 * 7) 8) :
    a.extractLsb' 32 32 = b.extractLsb' 32 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]
  have hbyte : ∀ j, j < 4 → (a.extractLsb' (8 * (4 + j)) 8 = b.extractLsb' (8 * (4 + j)) 8) →
      ∀ r, r < 8 → a.getLsbD (8 * (4 + j) + r) = b.getLsbD (8 * (4 + j) + r) := by
    intro j _ heq r hr
    have h := congrArg (fun x : BitVec 8 => x.getLsbD r) heq
    simpa [BitVec.getLsbD_extractLsb', hr] using h
  by_cases h0 : k < 8
  · exact hbyte 0 (by omega) h4 k h0
  · by_cases h1 : k < 16
    · have := hbyte 1 (by omega) h5 (k - 8) (by omega)
      simpa [show 8 * (4 + 1) + (k - 8) = 32 + k by omega] using this
    · by_cases h2 : k < 24
      · have := hbyte 2 (by omega) h6 (k - 16) (by omega)
        simpa [show 8 * (4 + 2) + (k - 16) = 32 + k by omega] using this
      · have := hbyte 3 (by omega) h7 (k - 24) (by omega)
        simpa [show 8 * (4 + 3) + (k - 24) = 32 + k by omega] using this

private theorem bv64_eq_zero_of_trunc32_hi32 {v : BitVec 64}
    (hlo : v.truncate 32 = 0#32) (hhi : v.extractLsb' 32 32 = 0#32) : v = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_zero]
  by_cases hk32 : k < 32
  · have h := congrArg (fun x : BitVec 32 => x.getLsbD k) hlo
    simpa [BitVec.truncate, BitVec.getLsbD_setWidth, hk32] using h
  · have h := congrArg (fun x : BitVec 32 => x.getLsbD (k - 32)) hhi
    simpa [BitVec.getLsbD_extractLsb', show k - 32 < 32 by omega,
      show 32 + (k - 32) = k by omega] using h

private theorem bv64_addWithCarry_zero_sub_c (y : BitVec 64) :
    (Arm64.AddWithCarry64 0#64 (~~~y) true).2.c = (y == 0#64) := by
  unfold Arm64.AddWithCarry64
  dsimp only
  simp only [↓reduceIte, BitVec.msb_eq_decide]
  have hnot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by
    have := @BitVec.toNat_not 64 y
    omega
  have hlt := y.isLt
  have hsum :
      (1#65 + (BitVec.zeroExtend 65 (~~~y) + BitVec.zeroExtend 65 0#64)).toNat =
        2 ^ 64 - y.toNat := by
    simp only [BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have h0 : 0 % 2 ^ 64 % 2 ^ 65 = 0 := by decide
    have h1 : 1 % 2 ^ 65 = 1 := by decide
    have hny : (~~~y).toNat % 2 ^ 65 = 2 ^ 64 - 1 - y.toNat := by
      rw [hnot]; exact Nat.mod_eq_of_lt (by omega)
    rw [h0, h1, hny, Nat.add_zero, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hsum]
  by_cases hy : y = 0#64
  · subst hy; decide
  · have hpos : 0 < y.toNat := by
      have : y.toNat ≠ 0 := fun hz => hy (BitVec.eq_of_toNat_eq hz)
      omega
    have hmsb : ¬ (2 ^ 64 ≤ 2 ^ 64 - y.toNat) := by omega
    simp only [show 65 - 1 = 64 from rfl, hmsb, decide_false, beq_false_of_ne hy]

private theorem bv64_sxtw_eq_zero_iff (v : BitVec 64) :
    Arm64.extendVal .W64 v .SXTW 0 = 0#64 ↔ v.truncate 32 = 0#32 := by
  unfold Arm64.extendVal
  dsimp only
  simp only [BitVec.shiftLeft_zero]
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have h1 := congrArg (fun x : BitVec 64 => x.getLsbD k) h
    simp only [BitVec.getLsbD_signExtend, show k < 64 by omega, decide_true, Bool.true_and,
      hk, ↓reduceIte, BitVec.getLsbD_zero] at h1
    rw [BitVec.getLsbD_zero]; exact h1
  · intro h; rw [h]; decide

private theorem bv64_ushr5_eq_zero_of_lt32 {v : BitVec 64} (h : v.toNat < 32) :
    v >>> 5 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_zero, Nat.shiftRight_eq_div_pow]
  omega

/-- Architectural state fields invariant across every instruction in the read-only diamond. -/
private structure DiamondBaseEq (s s' : Arm64.State) : Prop where
  vregs     : s'.vregs = s.vregs
  sp        : s'.sp = s.sp
  mem       : s'.mem = s.mem
  tpidrEl0  : s'.tpidrEl0 = s.tpidrEl0
  fpsr      : s'.fpsr = s.fpsr
  fpcr      : s'.fpcr = s.fpcr
  tbi0      : s'.tbi0 = s.tbi0
  dit       : s'.dit = s.dit
  exclFails  : s'.exclFails = s.exclFails
  exclMon    : s'.exclMon = s.exclMon
  cpu        : s'.cpu = s.cpu
  sve        : s'.sve = s.sve
  icache     : s'.icache = s.icache
  status     : s'.status = s.status
  os         : s'.os = s.os

/-- Any concrete state `sf` agreeing with `s` on `DiamondBaseEq`, having `pc = s.pc + 0x58`,
    `x1 = 0`, `x4 = 0`, and unchanged registers outside `{x1, x3, x4, x7, x8}` satisfies
    `(zeroSlackDiamondPostState ps).Agrees ρ sf`. -/
private theorem zeroSlackDiamondPostState_agrees {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s sf : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hbase : DiamondBaseEq s sf)
    (hpc : sf.pc = s.pc + 0x58#64)
    (hx1 : sf.regs.read 1#5 = 0#64)
    (hx4 : sf.regs.read 4#5 = 0#64)
    (hother : ∀ i : BitVec 5,
      i ≠ 1#5 → i ≠ 3#5 → i ≠ 4#5 → i ≠ 7#5 → i ≠ 8#5 → sf.regs.read i = s.regs.read i) :
    (zeroSlackDiamondPostState ps).Agrees ρ sf := by
  have h1 := Arm64PartialFastState.setReg64Conc_agrees hag (.gpr 1#5) 0#64
  have h2 := Arm64PartialFastState.setReg64_agrees h1 (.gpr 3#5)
    (val := 0#64) (aval := sf.regs.read 3#5) (tag := .unknown) trivial trivial (fun h => by cases h)
  have h3 := Arm64PartialFastState.setReg64Conc_agrees h2 (.gpr 4#5) 0#64
  have h4 := Arm64PartialFastState.setReg64_agrees h3 (.gpr 7#5)
    (val := 0#64) (aval := sf.regs.read 7#5) (tag := .unknown) trivial trivial (fun h => by cases h)
  have h5 := Arm64PartialFastState.setReg64_agrees h4 (.gpr 8#5)
    (val := 0#64) (aval := sf.regs.read 8#5) (tag := .unknown) trivial trivial (fun h => by cases h)
  have h6 := Arm64PartialFastState.poisonPState_agrees h5 sf.pstate
  have h7 := Arm64PartialFastState.setPc_agrees h6 (ps.fs.pc + 0x58#64)
  have hsf_eq :
      (((((((s.writeReg64 (.gpr 1#5) 0#64).writeReg64 (.gpr 3#5) (sf.regs.read 3#5)).writeReg64
        (.gpr 4#5) 0#64).writeReg64 (.gpr 7#5) (sf.regs.read 7#5)).writeReg64
        (.gpr 8#5) (sf.regs.read 8#5)).setPState sf.pstate).setPC (ps.fs.pc + 0x58#64)) = sf := by
    apply Arm64.CpuState.ext
    · apply Arm64.RegFile.ext
      funext i
      dsimp only [Arm64.CpuState.setPC, Arm64.CpuState.setPState, Arm64.CpuState.writeReg64,
        Arm64.RegFile.write]
      simp only [show (1#5 == 31#5) = false from rfl, show (3#5 == 31#5) = false from rfl,
        show (4#5 == 31#5) = false from rfl, show (7#5 == 31#5) = false from rfl,
        show (8#5 == 31#5) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      by_cases hi8 : i = 8#5
      · subst hi8; rfl
      · simp only [hi8, ↓reduceIte]
        by_cases hi7 : i = 7#5
        · subst hi7; rfl
        · simp only [hi7, ↓reduceIte]
          by_cases hi4 : i = 4#5
          · subst hi4; exact hx4.symm
          · simp only [hi4, ↓reduceIte]
            by_cases hi3 : i = 3#5
            · subst hi3; rfl
            · simp only [hi3, ↓reduceIte]
              by_cases hi1 : i = 1#5
              · subst hi1; exact hx1.symm
              · simp only [hi1, ↓reduceIte]
                exact (hother i hi1 hi3 hi4 hi7 hi8).symm
    · exact hbase.vregs.symm
    · exact hbase.sp.symm
    · rw [Arm64.CpuState.setPC, hpc, hag.pc]
    · rfl
    · exact hbase.mem.symm
    · exact hbase.tpidrEl0.symm
    · exact hbase.fpsr.symm
    · exact hbase.fpcr.symm
    · exact hbase.tbi0.symm
    · exact hbase.dit.symm
    · exact hbase.exclFails.symm
    · exact hbase.exclMon.symm
    · exact hbase.cpu.symm
    · exact hbase.sve.symm
    · exact hbase.icache.symm
    · exact hbase.status.symm
    · exact hbase.os.symm
  simpa only [zeroSlackDiamondPostState, hsf_eq] using h7

private theorem ctTrace?_append_isSome {tr1 tr2 : List Arm64.Effect}
    (h1 : (AsmCore.ctTrace? tr1).isSome = true)
    (h2 : (AsmCore.ctTrace? tr2).isSome = true) :
    (AsmCore.ctTrace? (tr1 ++ tr2)).isSome = true := by
  rw [← appendCtTrace?_eq]
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h1
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h2
  rw [ha, hb]
  rfl

private theorem step_det_of_non_svc {prog : Arm64.Program} {s s' : Arm64.State}
    {inst : Arm64.Instr}
    (hfetch : prog.fetchState s = some inst)
    (hne : inst ≠ .system false 0#16)
    (hdet : Arm64.execInst inst s = .det (Arm64.execInstPure inst s))
    (hstep : Arm64.Step prog s s') :
    s' = Arm64.execInstPure inst s := by
  cases hstep with
  | exec _ hfetch' _ hexec =>
    rw [hfetch] at hfetch'
    injection hfetch' with hi
    subst hi
    rw [hdet] at hexec
    exact hexec
  | exec_svc _ hfetch' _ _ =>
    rw [hfetch] at hfetch'
    injection hfetch' with hi
    exact absurd hi hne
  | exec_svc_movprfx _ hfetch' _ =>
    rw [hfetch] at hfetch'
    injection hfetch' with hi
    exact absurd hi hne
  | halt_unmapped _ hfetch' =>
    rw [hfetch] at hfetch'
    cases hfetch'

/-- True iff `inst` is neither an exclusive load/store (`LDXR`/`LDXP`/`STXR`/`STXP`), a barrier
    (`CLREX`/`DMB`/`DSB`/`ISB`), nor a `.system` instruction (`SVC`/`HVC`), so executing `inst`
    is unconditionally ready under any exclusive-monitor state `mon` and leaves `mon` unchanged. -/
@[expose] def instPreservesExclMon : Arm64.Instr → Bool
  | .ldxr .. | .ldxp .. | .stxr .. | .stxp .. | .barrier .. | .system .. => false
  | _ => true

private theorem arm64ExclMonReady_of_preserves {prog : Arm64.Program} {s : Arm64.State}
    {inst : Arm64.Instr} {mon : Bool}
    (hfetch : prog.fetchState s = some inst)
    (hpres : instPreservesExclMon inst = true) :
    Arm64.Process.arm64ExclMonReady prog s mon := by
  unfold Arm64.Process.arm64ExclMonReady; rw [hfetch]
  cases inst <;> simp_all [instPreservesExclMon]

private theorem arm64ExclMonNext_of_preserves {prog : Arm64.Program} {s s' : Arm64.State}
    {inst : Arm64.Instr} {mon : Bool}
    (hfetch : prog.fetchState s = some inst)
    (hpres : instPreservesExclMon inst = true) :
    Arm64.Process.arm64ExclMonNext prog s s' mon = mon := by
  unfold Arm64.Process.arm64ExclMonNext; rw [hfetch]
  cases inst <;> simp_all [instPreservesExclMon]

private theorem execInst_eq_det_of_pendingMovprfx_none {inst : Arm64.Instr} {s : Arm64.State}
    (hmp : s.sve.pendingMovprfx = none)
    (hcore : Arm64.execInstCore inst s = .det (Arm64.execInstPure inst s) := by rfl) :
    Arm64.execInst inst s = .det (Arm64.execInstPure inst s) := by
  unfold Arm64.execInst; rw [hmp]; exact hcore

private theorem stepReachesTrace_pure_step
    {Q : Bool → Arm64.State → List Arm64.Effect → Prop}
    {mon : Bool} {s : Arm64.State} {tr : List Arm64.Effect} {inst : Arm64.Instr}
    (hrun : s.status = .Running)
    (hsync : ∀ a, s.icache a = .synced)
    (hfetch : Arm64.Program.pureMem.fetchMem s.mem s.pc = some inst)
    (hnvt : instIsNoVarTime inst = true)
    (hct_tr : (AsmCore.ctTrace? tr).isSome = true)
    (hcont : ∀ tr', (AsmCore.ctTrace? tr').isSome = true →
      Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem Q mon (Arm64.execInstPure inst s) tr')
    (hpres : instPreservesExclMon inst = true := by rfl)
    (hdet : Arm64.execInst inst s = .det (Arm64.execInstPure inst s) := by
      exact execInst_eq_det_of_pendingMovprfx_none (by assumption)) :
    Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem Q mon s tr := by
  have hne : inst ≠ .system false 0#16 := ne_svc0_of_instIsNoVarTime hnvt
  have hfetchS : Arm64.Program.pureMem.fetchState s = some inst :=
    (fetchState_eq_fetchMem_of_synced Arm64.Program.pureMem hsync).trans hfetch
  refine Arm64.Process.MonStepReachesTrace.step hrun
    (arm64ExclMonReady_of_preserves hfetchS hpres)
    ⟨Arm64.execInstPure inst s, Arm64.Step.exec hrun hfetchS hne (by rw [hdet]; rfl)⟩
    fun s' hs' => ?_
  rw [step_det_of_non_svc hfetchS hne hdet hs', arm64ExclMonNext_of_preserves hfetchS hpres]
  exact hcont _ (ctTrace?_append_isSome hct_tr (ctTrace?_stepEffects_of_exec hfetchS hnvt))

private theorem monStepReachesTrace_mono {prog : Arm64.Program}
    {Q₁ Q₂ : Bool → Arm64.State → List Arm64.Effect → Prop}
    {mon : Bool} {s : Arm64.State} {tr : List Arm64.Effect}
    (himp : ∀ mon' s' tr', Q₁ mon' s' tr' → Q₂ mon' s' tr')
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

private theorem stepReaches_of_monStepReachesTrace {prog : Arm64.Program}
    {Q : Arm64.State → Prop} {Qmon : Bool → Arm64.State → List Arm64.Effect → Prop}
    {mon : Bool} {s : Arm64.State} {tr : List Arm64.Effect}
    (himp : ∀ mon' sf trf, Qmon mon' sf trf → Q sf)
    (hr : Arm64.Process.MonStepReachesTrace prog Qmon mon s tr) :
    Arm64.StepReaches prog Q s := by
  induction hr with
  | here hq => exact .here (himp _ _ _ hq)
  | step hrun _ hprog _ ih => exact .step hrun hprog ih

private theorem stepReaches_bind_local {prog : Arm64.Program} {Q₁ Q₂ : Arm64.State → Prop}
    {s : Arm64.State}
    (h1 : Arm64.StepReaches prog Q₁ s)
    (h2 : ∀ s', Q₁ s' → Arm64.StepReaches prog Q₂ s') :
    Arm64.StepReaches prog Q₂ s := by
  induction h1 with
  | here hq => exact h2 _ hq
  | step hrun hprog _ ih => exact .step hrun hprog ih

private theorem stepReaches_of_stepReachesTrace {prog : Arm64.Program}
    {Q : Arm64.State → Prop} {Qtr : Arm64.State → List Arm64.Effect → Prop}
    {s : Arm64.State} {tr : List Arm64.Effect}
    (himp : ∀ sf trf, Qtr sf trf → Q sf)
    (hr : Arm64.StepReachesTrace prog Qtr s tr) :
    Arm64.StepReaches prog Q s := by
  induction hr with
  | here h => exact .here (himp _ _ h)
  | step hrun hprog _ ih => exact .step hrun hprog ih

/-! ## 4. Soundness Theorems -/

/-- Internal constant-time soundness of `tryStepZeroSlackDiamond` additionally preserving exact
    memory equality `s'.mem = s.mem`, `ps'.fs.mem = ps.fs.mem`, and `ps'.guardedStatic = ps.guardedStatic`. -/
private theorem tryStepZeroSlackDiamond_sound_ct_full
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {mon : Bool} {s : Arm64.State}
    {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hrun : s.status = .Running)
    (hct_tr : (AsmCore.ctTrace? tr).isSome = true)
    (hstep : tryStepZeroSlackDiamond ps = some ps') :
    Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
      (fun mon' s' tr' => mon' = mon ∧ ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        s'.mem = s.mem ∧ ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic ∧
        (AsmCore.ctTrace? tr').isSome = true) mon s tr := by
  unfold tryStepZeroSlackDiamond at hstep
  dsimp only at hstep
  by_cases hpre :
      ((ps.getGprTag (.gpr 5#5)).isConc && ps.fs.readReg64 (.gpr 5#5) == 0#64 &&
       (ps.getGprTag (.gpr 3#5)).isConc && decide ((ps.fs.readReg64 (.gpr 3#5)).toNat < 32) &&
       ((ps.getGprTag (.gpr 1#5)).byteTag 4).isConc &&
       ((ps.getGprTag (.gpr 1#5)).byteTag 5).isConc &&
       ((ps.getGprTag (.gpr 1#5)).byteTag 6).isConc &&
       ((ps.getGprTag (.gpr 1#5)).byteTag 7).isConc &&
       (ps.fs.readReg64 (.gpr 1#5)).extractLsb' 32 32 == 0#32 &&
       (ps.fs.pc.toNat &&& 3) == 0 &&
       decide (ps.fs.pc.toNat + 0x58 ≤ Arm64.USER_VA_LIMIT)) = true
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
    cases hres : ps.resolveAddr (ps.fs.readReg64 (.gpr 0#5)) (ps.getGprTag (.gpr 0#5))
        0xfffffffffffffffc#64 4 with
    | none => rw [hres] at hstep; cases hstep
    | some ra =>
      rw [hres] at hstep
      dsimp only at hstep
      by_cases hmemw :
          (ps.fs.mem.fastCanRead ra.shadowEa 4 &&
           ps.fs.mem.read8 ra.shadowEa == 0#8 &&
           (ps.memTags.get ra.shadowEa).isConc &&
           checkZeroSlackDiamondWindow ps ps.fs.pc) = true
      · simp only [hmemw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
        subst hstep
        -- Unpack register & PC preconditions
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpre
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ht5_b, hv5⟩, ht3_b⟩, hv3⟩, ht14_b⟩, ht15_b⟩, ht16_b⟩, ht17_b⟩, hv1hi⟩,
          hmod_b⟩, hlim⟩ := hpre
        have hmod : ps.fs.pc.toNat % 4 = 0 := by
          rwa [Nat.and_two_pow_sub_one_eq_mod ps.fs.pc.toNat 2] at hmod_b
        have ht5 : ps.getGprTag (.gpr 5#5) = .conc := regTag_eq_conc_of_isConc ht5_b
        have ht3 : ps.getGprTag (.gpr 3#5) = .conc := regTag_eq_conc_of_isConc ht3_b
        have hs_x5 : s.readReg64 (.gpr 5#5) = 0#64 := by
          rw [hag.readReg64_eq_of_conc ht5, hv5]
        have hs_x3 : (s.readReg64 (.gpr 3#5)).toNat < 32 := by
          rw [hag.readReg64_eq_of_conc ht3]; exact hv3
        have hs_x1hi : (s.readReg64 (.gpr 1#5)).extractLsb' 32 32 = 0#32 := by
          have hb := RegTag.agrees_toByteTag8 (hag.readReg64_agrees (.gpr 1#5))
          have hb4 := hb 4 (by omega)
          have hb5 := hb 5 (by omega)
          have hb6 := hb 6 (by omega)
          have hb7 := hb 7 (by omega)
          have ht14 : (ps.getGprTag (.gpr 1#5)).toByteTag8.get 4 = .conc :=
            (ByteTag.isConc_iff _).mp ht14_b
          have ht15 : (ps.getGprTag (.gpr 1#5)).toByteTag8.get 5 = .conc :=
            (ByteTag.isConc_iff _).mp ht15_b
          have ht16 : (ps.getGprTag (.gpr 1#5)).toByteTag8.get 6 = .conc :=
            (ByteTag.isConc_iff _).mp ht16_b
          have ht17 : (ps.getGprTag (.gpr 1#5)).toByteTag8.get 7 = .conc :=
            (ByteTag.isConc_iff _).mp ht17_b
          rw [ht14] at hb4; rw [ht15] at hb5; rw [ht16] at hb6; rw [ht17] at hb7
          rw [bv64_hi32_eq_of_bytes hb4 hb5 hb6 hb7, hv1hi]
        -- Unpack memory & instruction-window preconditions
        simp only [Bool.and_eq_true, beq_iff_eq] at hmemw
        obtain ⟨⟨⟨hcr4_sh, hr8_sh⟩, hmt0_b⟩, hwin⟩ := hmemw
        have hmt0 : ps.memTags.get ra.shadowEa = .conc := (ByteTag.isConc_iff _).mp hmt0_b
        obtain ⟨_, hrealEa, hval⟩ :=
          Arm64PartialFastState.resolveAddr_sound hres (hag.readReg64_agrees (.gpr 0#5))
        obtain ⟨hcr4_s', hbytes_s⟩ := hag.resolvedAddr_canRead hval hcr4_sh
        have hcr4_s : s.mem.canRead (s.readReg64 (.gpr 0#5) + 0xfffffffffffffffc#64) 4 = true := by
          rwa [hrealEa] at hcr4_s'
        obtain ⟨hcr1_s, hcr2_s'⟩ := mem_canRead_subrange4 hcr4_s
        have hcr2_s : s.mem.canRead (s.readReg64 (.gpr 0#5) + 0xfffffffffffffffe#64) 2 = true := by
          have hadd : s.readReg64 (.gpr 0#5) + 0xfffffffffffffffc#64 + 2#64 =
              s.readReg64 (.gpr 0#5) + 0xfffffffffffffffe#64 := by bv_omega
          rwa [← hadd]
        have hr8_s : s.mem.read8 (s.readReg64 (.gpr 0#5) + 0xfffffffffffffffc#64) = 0#8 := by
          have h0 := hbytes_s 0 (by omega)
          simp only [BitVec.add_zero] at h0
          rw [hmt0] at h0
          rw [← hrealEa, h0, ← FastMem.read8_eq, hr8_sh]
        -- Unpack all 19 verified instruction fetches from `checkZeroSlackDiamondWindow`
        unfold checkZeroSlackDiamondWindow at hwin
        simp only [Bool.and_eq_true] at hwin
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc9⟩, hc10⟩, hc11⟩, hc12⟩,
          hc13⟩, hc14⟩, hc15⟩, hc16⟩, hc17⟩, hc18⟩, hc19⟩, hc20⟩, hc21⟩ := hwin
        have hslot := fun {off : Nat} (hoff4 : off % 4 = 0) (hoff : off + 4 ≤ 0x58)
            {p : Arm64.Instr → Bool} {want : Arm64.Instr}
            (hchk : checkDiamondSlot ps (ps.fs.pc + BitVec.ofNat 64 off) p = true)
            (hp : ∀ inst, p inst = true → inst = want) =>
          let ⟨hm, hl⟩ := window_addr_props hmod hlim hoff4 hoff
          checkDiamondSlot_sound hag hm hl hchk hp
        have hf0 : Arm64.Program.pureMem.fetchMem s.mem s.pc =
            some (.cbz .W32 false (.gpr 4#5) 0x10#64) := by
          rw [hag.pc]
          exact checkDiamondSlot_sound hag hmod (by omega) hc0 (fun _ => isDiamondCbzW4_eq)
        have hf1 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x04#64) =
            some (.ldr .W32 .H16 false (.gpr 1#5) (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffe#64)) := by
          rw [hag.pc]; exact hslot (off := 0x04) (by omega) (by omega) hc1 (fun _ => isDiamondLdrhW1_eq)
        have hf2 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x08#64) =
            some (.addSubImm .W32 .ADD (.gpr 1#5) (.gpr 1#5) 1#12 false) := by
          rw [hag.pc]; exact hslot (off := 0x08) (by omega) (by omega) hc2 (fun _ => isDiamondAddW1_eq)
        have hf3 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x0c#64) =
            some (.logicalImm .W32 .AND (.gpr 1#5) (.gpr 1#5) 0x000000ff000000ff#64) := by
          rw [hag.pc]; exact hslot (off := 0x0c) (by omega) (by omega) hc3 (fun _ => isDiamondAndW1_eq)
        have hf4 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x10#64) =
            some (.ldr .W32 .B8 false (.gpr 4#5) (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffc#64)) := by
          rw [hag.pc]; exact hslot (off := 0x10) (by omega) (by omega) hc4 (fun _ => isDiamondLdrbW4_eq)
        have hf5 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x14#64) =
            some (.cbz .W32 false (.gpr 4#5) 0x10#64) := by
          rw [hag.pc]; exact hslot (off := 0x14) (by omega) (by omega) hc5 (fun _ => isDiamondCbzW4_eq)
        have hf9 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x24#64) =
            some (.addSubExt .W64 .SUBS .xzr (.gpr 5#5) (.gpr 1#5) .SXTW 0) := by
          rw [hag.pc]; exact hslot (off := 0x24) (by omega) (by omega) hc9 (fun _ => isDiamondCmpX5W1_eq)
        have hf10 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x28#64) =
            some (.bCond .CS 0x30#64) := by
          rw [hag.pc]; exact hslot (off := 0x28) (by omega) (by omega) hc10 (fun _ => isDiamondBcs_eq)
        have hf11 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x2c#64) =
            some (.logicalShift .W64 .ORR (.gpr 3#5) (.gpr 5#5) (.gpr 3#5) .LSR 5) := by
          rw [hag.pc]; exact hslot (off := 0x2c) (by omega) (by omega) hc11 (fun _ => isDiamondOrrX3Lsr5_eq)
        have hf12 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x30#64) =
            some (.logicalShift .W32 .ORN (.gpr 7#5) .xzr (.gpr 5#5) .LSL 0) := by
          rw [hag.pc]; exact hslot (off := 0x30) (by omega) (by omega) hc12 (fun _ => isDiamondOrnW7_eq)
        have hf13 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x34#64) =
            some (.logicalShift .W64 .ORR (.gpr 3#5) (.gpr 3#5) (.gpr 3#5) .LSR 2) := by
          rw [hag.pc]; exact hslot (off := 0x34) (by omega) (by omega) hc13 (fun _ => isDiamondOrrX3Lsr2_eq)
        have hf14 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x38#64) =
            some (.logicalShift .W64 .ORR (.gpr 3#5) (.gpr 3#5) (.gpr 3#5) .LSR 4) := by
          rw [hag.pc]; exact hslot (off := 0x38) (by omega) (by omega) hc14 (fun _ => isDiamondOrrX3Lsr4_eq)
        have hf15 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x3c#64) =
            some (.logicalShift .W32 .AND (.gpr 8#5) (.gpr 1#5) (.gpr 3#5) .LSL 0) := by
          rw [hag.pc]; exact hslot (off := 0x3c) (by omega) (by omega) hc15 (fun _ => isDiamondAndW8_eq)
        have hf16 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x40#64) =
            some (.logicalShift .W32 .AND (.gpr 1#5) (.gpr 1#5) (.gpr 3#5) .LSL 0) := by
          rw [hag.pc]; exact hslot (off := 0x40) (by omega) (by omega) hc16 (fun _ => isDiamondAndW1W3_eq)
        have hf17 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x44#64) =
            some (.addSubShift .W64 .SUBS .xzr (.gpr 5#5) (.gpr 1#5) .LSL 0) := by
          rw [hag.pc]; exact hslot (off := 0x44) (by omega) (by omega) hc17 (fun _ => isDiamondCmpX5X1_eq)
        have hf18 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x48#64) =
            some (.addSubShift .W32 .ADD (.gpr 1#5) (.gpr 8#5) (.gpr 7#5) .LSL 0) := by
          rw [hag.pc]; exact hslot (off := 0x48) (by omega) (by omega) hc18 (fun _ => isDiamondAddW1W8W7_eq)
        have hf19 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x4c#64) =
            some (.condSelect .W32 .CSEL (.gpr 1#5) (.gpr 1#5) (.gpr 8#5) .CC) := by
          rw [hag.pc]; exact hslot (off := 0x4c) (by omega) (by omega) hc19 (fun _ => isDiamondCselW1_eq)
        have hf20 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x50#64) =
            some (.addSubExt .W64 .SUBS .xzr (.gpr 5#5) (.gpr 1#5) .SXTW 0) := by
          rw [hag.pc]; exact hslot (off := 0x50) (by omega) (by omega) hc20 (fun _ => isDiamondCmpX5W1_eq)
        have hf21 : Arm64.Program.pureMem.fetchMem s.mem (s.pc + 0x54#64) =
            some (.bCond .CC 0xffffffffffffffc4#64) := by
          rw [hag.pc]; exact hslot (off := 0x54) (by omega) (by omega) hc21 (fun _ => isDiamondBcc_eq)
        -- Tail continuation from `s17` at `s.pc + 0x44` (slot 17)
        have htail : ∀ (s17 : Arm64.State) (tr17 : List Arm64.Effect),
            DiamondBaseEq s s17 →
            s17.pc = s.pc + 0x44#64 →
            s17.readReg64 (.gpr 5#5) = 0#64 →
            s17.readReg64 (.gpr 1#5) = 0#64 →
            s17.readReg64 (.gpr 4#5) = 0#64 →
            s17.readReg64 (.gpr 8#5) = 0#64 →
            (∀ i : BitVec 5, i ≠ 1#5 → i ≠ 3#5 → i ≠ 4#5 → i ≠ 7#5 → i ≠ 8#5 →
              s17.regs.read i = s.regs.read i) →
            (AsmCore.ctTrace? tr17).isSome = true →
            Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
              (fun mon' sf trf => mon' = mon ∧ ∃ ρ', (zeroSlackDiamondPostState ps).Agrees ρ' sf ∧
                s.mem.KeepsFrozen sf.mem ∧
                sf.mem = s.mem ∧
                (zeroSlackDiamondPostState ps).fs.mem = ps.fs.mem ∧
                (zeroSlackDiamondPostState ps).guardedStatic = ps.guardedStatic ∧
                (AsmCore.ctTrace? trf).isSome = true) mon s17 tr17 := by
          intro s17 tr17 h17base h17pc h17x5 h17x1 h17x4 h17x8 h17other h17ct
          have h17st : s17.status = .Running := h17base.status.trans hrun
          have h17mp : s17.sve.pendingMovprfx = none := by rw [h17base.sve]; exact hag.pendingMovprfx
          have h17ic : ∀ a, s17.icache a = .synced := fun a => by
            rw [h17base.icache]; exact hag.icacheSynced a
          -- Slot 17: cmp x5, x1 => pstate := pZero (c = true)
          refine stepReachesTrace_pure_step h17st h17ic (by rw [h17base.mem, h17pc]; exact hf17)
            rfl h17ct fun tr18 h18ct => ?_
          let pZero := (Arm64.AddWithCarry64 0#64 (~~~0#64) true).2
          have hs18_eq : Arm64.execInstPure (.addSubShift .W64 .SUBS .xzr (.gpr 5#5) (.gpr 1#5) .LSL 0) s17 =
              (s17.setPState pZero).advancePC := by
            dsimp only [Arm64.execInstPure, Arm64.execAddSubShift, Arm64.CpuState.readReg]
            rw [h17x5, h17x1]; rfl
          rw [hs18_eq]
          let s18 := (s17.setPState pZero).advancePC
          change Arm64.Process.MonStepReachesTrace _ _ mon s18 _
          have hs18_pc : s18.pc = s.pc + 0x48#64 := by
            dsimp only [s18, Arm64.CpuState.advancePC, Arm64.CpuState.setPState]
            rw [h17pc]; bv_omega
          -- Slot 18: add w1, w8, w7
          refine stepReachesTrace_pure_step h17st h17ic
            (by rw [show s18.mem = s.mem from h17base.mem, hs18_pc]; exact hf18)
            rfl h18ct fun tr19 h19ct => ?_
          let v18 := (Arm64.evalAddSub .W32 .ADD (s18.readReg .W32 (.gpr 8#5))
            (Arm64.shiftVal .W32 (s18.readReg .W32 (.gpr 7#5)) .LSL 0) none).1
          have hs19_eq : Arm64.execInstPure (.addSubShift .W32 .ADD (.gpr 1#5) (.gpr 8#5) (.gpr 7#5) .LSL 0) s18 =
              (s18.writeReg .W32 (.gpr 1#5) v18).advancePC := rfl
          rw [hs19_eq]
          let s19 := (s18.writeReg .W32 (.gpr 1#5) v18).advancePC
          change Arm64.Process.MonStepReachesTrace _ _ mon s19 _
          have hs19_pc : s19.pc = s.pc + 0x4c#64 := by
            dsimp only [s19, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg,
              Arm64.CpuState.writeReg64]
            rw [hs18_pc]; bv_omega
          have hs19_cc : Arm64.ConditionHolds .CC s19.pstate = false := by
            dsimp only [s19, s18, Arm64.CpuState.advancePC, Arm64.CpuState.setPState,
              Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64]
            decide
          have hs19_w8 : s19.readReg .W32 (.gpr 8#5) = 0#64 := by
            dsimp only [s19, s18, Arm64.CpuState.advancePC, Arm64.CpuState.setPState,
              Arm64.CpuState.readReg, Arm64.CpuState.readReg32, Arm64.CpuState.readReg64,
              Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64, Arm64.RegFile.read,
              Arm64.RegFile.write]
            simp only [show (8#5 == 31#5) = false from rfl, show (1#5 == 31#5) = false from rfl,
              show (8#5 : BitVec 5) ≠ 1#5 by decide, Bool.false_eq_true, ↓reduceIte]
            have h8 := h17x8
            dsimp only [Arm64.CpuState.readReg64, Arm64.RegFile.read] at h8
            simp only [show (8#5 == 31#5) = false from rfl, Bool.false_eq_true, ↓reduceIte] at h8
            rw [h8]; rfl
          -- Slot 19: csel w1, w1, w8, cc => w1 := w8 = 0
          refine stepReachesTrace_pure_step h17st h17ic
            (by rw [show s19.mem = s.mem from h17base.mem, hs19_pc]; exact hf19)
            rfl h19ct fun tr20 h20ct => ?_
          have hs20_eq : Arm64.execInstPure (.condSelect .W32 .CSEL (.gpr 1#5) (.gpr 1#5) (.gpr 8#5) .CC) s19 =
              (s19.writeReg .W32 (.gpr 1#5) 0#64).advancePC := by
            simp [Arm64.execInstPure, Arm64.execCondSelect, hs19_cc, hs19_w8]
          rw [hs20_eq]
          let s20 := (s19.writeReg .W32 (.gpr 1#5) 0#64).advancePC
          change Arm64.Process.MonStepReachesTrace _ _ mon s20 _
          have hs20_pc : s20.pc = s.pc + 0x50#64 := by
            dsimp only [s20, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg,
              Arm64.CpuState.writeReg64]
            rw [hs19_pc]; bv_omega
          have hs20_x5 : s20.readReg .W64 (.gpr 5#5) = 0#64 := by
            dsimp only [s20, s19, s18, Arm64.CpuState.advancePC, Arm64.CpuState.setPState,
              Arm64.CpuState.readReg, Arm64.CpuState.readReg64, Arm64.CpuState.writeReg,
              Arm64.CpuState.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
            simp only [show (5#5 == 31#5) = false from rfl, show (1#5 == 31#5) = false from rfl,
              show (5#5 : BitVec 5) ≠ 1#5 by decide, Bool.false_eq_true, ↓reduceIte]
            exact h17x5
          have hs20_x1 : s20.readReg64 (.gpr 1#5) = 0#64 := by
            dsimp only [s20, Arm64.CpuState.advancePC, Arm64.CpuState.readReg64,
              Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64, Arm64.RegFile.read,
              Arm64.RegFile.write]
            simp
          -- Slot 20: cmp x5, w1, sxtw => pstate := pZero (c = true)
          refine stepReachesTrace_pure_step h17st h17ic
            (by rw [show s20.mem = s.mem from h17base.mem, hs20_pc]; exact hf20)
            rfl h20ct fun tr21 h21ct => ?_
          have hs21_eq : Arm64.execInstPure (.addSubExt .W64 .SUBS .xzr (.gpr 5#5) (.gpr 1#5) .SXTW 0) s20 =
              (s20.setPState pZero).advancePC := by
            dsimp only [Arm64.execInstPure, Arm64.execAddSubExt]
            rw [hs20_x5, hs20_x1]; rfl
          rw [hs21_eq]
          let s21 := (s20.setPState pZero).advancePC
          change Arm64.Process.MonStepReachesTrace _ _ mon s21 _
          have hs21_pc : s21.pc = s.pc + 0x54#64 := by
            dsimp only [s21, Arm64.CpuState.advancePC, Arm64.CpuState.setPState]
            rw [hs20_pc]; bv_omega
          -- Slot 21: b.cc -0x3c => not taken, falls through to s.pc + 0x58
          refine stepReachesTrace_pure_step h17st h17ic
            (by rw [show s21.mem = s.mem from h17base.mem, hs21_pc]; exact hf21)
            rfl h21ct fun trf hfct => ?_
          have hsf_eq : Arm64.execInstPure (.bCond .CC 0xffffffffffffffc4#64) s21 = s21.advancePC := by
            have hcc : Arm64.ConditionHolds .CC pZero = false := by decide
            simp [Arm64.execInstPure, s21, Arm64.CpuState.advancePC, Arm64.CpuState.setPState, hcc]
          rw [hsf_eq]
          refine .here ⟨rfl, ρ, ?_,
            (by rw [show s21.advancePC.mem = s.mem from h17base.mem]; exact DecCache.keepsFrozen_of_cells fun _ _ => rfl),
            h17base.mem, (by simp [zeroSlackDiamondPostState]),
            (by simp [zeroSlackDiamondPostState]), hfct⟩
          refine zeroSlackDiamondPostState_agrees hag
            ⟨h17base.vregs, h17base.sp, h17base.mem, h17base.tpidrEl0, h17base.fpsr,
             h17base.fpcr, h17base.tbi0,
             h17base.dit, h17base.exclFails, h17base.exclMon, h17base.cpu,
             h17base.sve, h17base.icache, h17base.status, h17base.os⟩
            (by dsimp only [Arm64.CpuState.advancePC]; rw [hs21_pc]; bv_omega)
            (by
              dsimp only [s21, s20, Arm64.CpuState.advancePC, Arm64.CpuState.setPState,
                Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64, Arm64.RegFile.read,
                Arm64.RegFile.write]
              simp)
            (by
              dsimp only [s21, s20, s19, s18, Arm64.CpuState.advancePC, Arm64.CpuState.setPState,
                Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64, Arm64.RegFile.read,
                Arm64.RegFile.write]
              simp only [show (1#5 == 31#5) = false from rfl,
                show (4#5 : BitVec 5) ≠ 1#5 by decide, Bool.false_eq_true, ↓reduceIte]
              simpa [Arm64.CpuState.readReg64, Arm64.RegFile.read] using h17x4)
            (fun i hi1 hi3 hi4 hi7 hi8 => by
              dsimp only [s21, s20, s19, s18, Arm64.CpuState.advancePC, Arm64.CpuState.setPState,
                Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64, Arm64.RegFile.read,
                Arm64.RegFile.write]
              simp only [show (1#5 == 31#5) = false from rfl, hi1, Bool.false_eq_true, ↓reduceIte]
              exact h17other i hi1 hi3 hi4 hi7 hi8)
        -- Mid continuation from `s11` at `s.pc + 0x2c` (slot 11)
        have hmid : ∀ (s11 : Arm64.State) (tr11 : List Arm64.Effect),
            DiamondBaseEq s s11 →
            s11.pc = s.pc + 0x2c#64 →
            s11.readReg64 (.gpr 5#5) = 0#64 →
            (s11.readReg64 (.gpr 3#5)).toNat < 32 →
            s11.readReg64 (.gpr 4#5) = 0#64 →
            (∀ i : BitVec 5, i ≠ 1#5 → i ≠ 3#5 → i ≠ 4#5 → i ≠ 7#5 → i ≠ 8#5 →
              s11.regs.read i = s.regs.read i) →
            (AsmCore.ctTrace? tr11).isSome = true →
            Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
              (fun mon' sf trf => mon' = mon ∧ ∃ ρ', (zeroSlackDiamondPostState ps).Agrees ρ' sf ∧
                s.mem.KeepsFrozen sf.mem ∧
                sf.mem = s.mem ∧
                (zeroSlackDiamondPostState ps).fs.mem = ps.fs.mem ∧
                (zeroSlackDiamondPostState ps).guardedStatic = ps.guardedStatic ∧
                (AsmCore.ctTrace? trf).isSome = true) mon s11 tr11 := by
          intro s11 tr11 h11base h11pc h11x5 h11x3 h11x4 h11other h11ct
          have h11st : s11.status = .Running := h11base.status.trans hrun
          have h11mp : s11.sve.pendingMovprfx = none := by rw [h11base.sve]; exact hag.pendingMovprfx
          have h11ic : ∀ a, s11.icache a = .synced := fun a => by
            rw [h11base.icache]; exact hag.icacheSynced a
          -- Slot 11: orr x3, x5, x3, lsr #5 => x3 := 0
          refine stepReachesTrace_pure_step h11st h11ic (by rw [h11base.mem, h11pc]; exact hf11)
            rfl h11ct fun tr12 h12ct => ?_
          have hs12_eq : Arm64.execInstPure (.logicalShift .W64 .ORR (.gpr 3#5) (.gpr 5#5) (.gpr 3#5) .LSR 5) s11 =
              (s11.writeReg .W64 (.gpr 3#5) 0#64).advancePC := by
            dsimp only [Arm64.execInstPure, Arm64.execLogicalShift, Arm64.CpuState.readReg]
            rw [h11x5]
            unfold Arm64.shiftVal Arm64.shift64 Arm64.evalLogical
            simp [bv64_ushr5_eq_zero_of_lt32 h11x3]
          rw [hs12_eq]
          let s12 := (s11.writeReg .W64 (.gpr 3#5) 0#64).advancePC
          change Arm64.Process.MonStepReachesTrace _ _ mon s12 _
          have hs12_pc : s12.pc = s.pc + 0x30#64 := by
            dsimp only [s12, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg,
              Arm64.CpuState.writeReg64]
            rw [h11pc]; bv_omega
          -- Slot 12: orn w7, wzr, w5
          refine stepReachesTrace_pure_step h11st h11ic
            (by rw [show s12.mem = s.mem from h11base.mem, hs12_pc]; exact hf12)
            rfl h12ct fun tr13 h13ct => ?_
          let v12 := (Arm64.evalLogical .W32 .ORN 0#64
            (Arm64.shiftVal .W32 (s12.readReg .W32 (.gpr 5#5)) .LSL 0) s12.pstate).1
          have hs13_eq : Arm64.execInstPure (.logicalShift .W32 .ORN (.gpr 7#5) .xzr (.gpr 5#5) .LSL 0) s12 =
              (s12.writeReg .W32 (.gpr 7#5) v12).advancePC := rfl
          rw [hs13_eq]
          let s13 := (s12.writeReg .W32 (.gpr 7#5) v12).advancePC
          change Arm64.Process.MonStepReachesTrace _ _ mon s13 _
          have hs13_pc : s13.pc = s.pc + 0x34#64 := by
            dsimp only [s13, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg,
              Arm64.CpuState.writeReg64]
            rw [hs12_pc]; bv_omega
          have hs13_x3 : s13.readReg .W64 (.gpr 3#5) = 0#64 := by
            dsimp only [s13, s12, Arm64.CpuState.advancePC, Arm64.CpuState.readReg,
              Arm64.CpuState.readReg64, Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64,
              Arm64.RegFile.read, Arm64.RegFile.write]
            simp [show (3#5 : BitVec 5) ≠ 7#5 by decide]
          -- Slot 13: orr x3, x3, x3, lsr #2 => x3 := 0
          refine stepReachesTrace_pure_step h11st h11ic
            (by rw [show s13.mem = s.mem from h11base.mem, hs13_pc]; exact hf13)
            rfl h13ct fun tr14 h14ct => ?_
          have hs14_eq : Arm64.execInstPure (.logicalShift .W64 .ORR (.gpr 3#5) (.gpr 3#5) (.gpr 3#5) .LSR 2) s13 =
              (s13.writeReg .W64 (.gpr 3#5) 0#64).advancePC := by
            dsimp only [Arm64.execInstPure, Arm64.execLogicalShift]
            rw [hs13_x3]; rfl
          rw [hs14_eq]
          let s14 := (s13.writeReg .W64 (.gpr 3#5) 0#64).advancePC
          change Arm64.Process.MonStepReachesTrace _ _ mon s14 _
          have hs14_pc : s14.pc = s.pc + 0x38#64 := by
            dsimp only [s14, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg,
              Arm64.CpuState.writeReg64]
            rw [hs13_pc]; bv_omega
          have hs14_x3 : s14.readReg .W64 (.gpr 3#5) = 0#64 := by
            dsimp only [s14, Arm64.CpuState.advancePC, Arm64.CpuState.readReg,
              Arm64.CpuState.readReg64, Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64,
              Arm64.RegFile.read, Arm64.RegFile.write]
            simp
          -- Slot 14: orr x3, x3, x3, lsr #4 => x3 := 0
          refine stepReachesTrace_pure_step h11st h11ic
            (by rw [show s14.mem = s.mem from h11base.mem, hs14_pc]; exact hf14)
            rfl h14ct fun tr15 h15ct => ?_
          have hs15_eq : Arm64.execInstPure (.logicalShift .W64 .ORR (.gpr 3#5) (.gpr 3#5) (.gpr 3#5) .LSR 4) s14 =
              (s14.writeReg .W64 (.gpr 3#5) 0#64).advancePC := by
            dsimp only [Arm64.execInstPure, Arm64.execLogicalShift]
            rw [hs14_x3]; rfl
          rw [hs15_eq]
          let s15 := (s14.writeReg .W64 (.gpr 3#5) 0#64).advancePC
          change Arm64.Process.MonStepReachesTrace _ _ mon s15 _
          have hs15_pc : s15.pc = s.pc + 0x3c#64 := by
            dsimp only [s15, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg,
              Arm64.CpuState.writeReg64]
            rw [hs14_pc]; bv_omega
          have hs15_w3 : s15.readReg .W32 (.gpr 3#5) = 0#64 := by
            dsimp only [s15, Arm64.CpuState.advancePC, Arm64.CpuState.readReg,
              Arm64.CpuState.readReg32, Arm64.CpuState.readReg64, Arm64.CpuState.writeReg,
              Arm64.CpuState.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
            simp
          -- Slot 15: and w8, w1, w3 => w8 := 0
          refine stepReachesTrace_pure_step h11st h11ic
            (by rw [show s15.mem = s.mem from h11base.mem, hs15_pc]; exact hf15)
            rfl h15ct fun tr16 h16ct => ?_
          have hs16_eq : Arm64.execInstPure (.logicalShift .W32 .AND (.gpr 8#5) (.gpr 1#5) (.gpr 3#5) .LSL 0) s15 =
              (s15.writeReg .W32 (.gpr 8#5) 0#64).advancePC := by
            dsimp only [Arm64.execInstPure, Arm64.execLogicalShift]
            rw [hs15_w3]; unfold Arm64.shiftVal Arm64.shift32 Arm64.evalLogical; simp
          rw [hs16_eq]
          let s16 := (s15.writeReg .W32 (.gpr 8#5) 0#64).advancePC
          change Arm64.Process.MonStepReachesTrace _ _ mon s16 _
          have hs16_pc : s16.pc = s.pc + 0x40#64 := by
            dsimp only [s16, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg,
              Arm64.CpuState.writeReg64]
            rw [hs15_pc]; bv_omega
          have hs16_w3 : s16.readReg .W32 (.gpr 3#5) = 0#64 := by
            dsimp only [s16, s15, Arm64.CpuState.advancePC, Arm64.CpuState.readReg,
              Arm64.CpuState.readReg32, Arm64.CpuState.readReg64, Arm64.CpuState.writeReg,
              Arm64.CpuState.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
            simp [show (3#5 : BitVec 5) ≠ 8#5 by decide]
          -- Slot 16: and w1, w1, w3 => w1 := 0
          refine stepReachesTrace_pure_step h11st h11ic
            (by rw [show s16.mem = s.mem from h11base.mem, hs16_pc]; exact hf16)
            rfl h16ct fun tr17 h17ct => ?_
          have hs17_eq : Arm64.execInstPure (.logicalShift .W32 .AND (.gpr 1#5) (.gpr 1#5) (.gpr 3#5) .LSL 0) s16 =
              (s16.writeReg .W32 (.gpr 1#5) 0#64).advancePC := by
            dsimp only [Arm64.execInstPure, Arm64.execLogicalShift]
            rw [hs16_w3]; unfold Arm64.shiftVal Arm64.shift32 Arm64.evalLogical; simp
          rw [hs17_eq]
          refine htail ((s16.writeReg .W32 (.gpr 1#5) 0#64).advancePC) tr17
            ⟨h11base.vregs, h11base.sp, h11base.mem, h11base.tpidrEl0, h11base.fpsr,
             h11base.fpcr, h11base.tbi0,
             h11base.dit, h11base.exclFails, h11base.exclMon, h11base.cpu,
             h11base.sve, h11base.icache, h11base.status, h11base.os⟩
            (by dsimp only [Arm64.CpuState.advancePC, Arm64.CpuState.writeReg,
                  Arm64.CpuState.writeReg64]; rw [hs16_pc]; bv_omega)
            (by
              dsimp only [s16, s15, s14, s13, s12, Arm64.CpuState.advancePC,
                Arm64.CpuState.readReg64, Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64,
                Arm64.RegFile.read, Arm64.RegFile.write]
              simp only [show (5#5 == 31#5) = false from rfl, show (1#5 == 31#5) = false from rfl,
                show (8#5 == 31#5) = false from rfl, show (3#5 == 31#5) = false from rfl,
                show (7#5 == 31#5) = false from rfl,
                show (5#5 : BitVec 5) ≠ 1#5 by decide, show (5#5 : BitVec 5) ≠ 8#5 by decide,
                show (5#5 : BitVec 5) ≠ 3#5 by decide, show (5#5 : BitVec 5) ≠ 7#5 by decide,
                Bool.false_eq_true, ↓reduceIte]
              exact h11x5)
            (by
              dsimp only [Arm64.CpuState.advancePC, Arm64.CpuState.readReg64,
                Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64, Arm64.RegFile.read,
                Arm64.RegFile.write]
              simp)
            (by
              dsimp only [s16, s15, s14, s13, s12, Arm64.CpuState.advancePC,
                Arm64.CpuState.readReg64, Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64,
                Arm64.RegFile.read, Arm64.RegFile.write]
              simp only [show (4#5 == 31#5) = false from rfl, show (1#5 == 31#5) = false from rfl,
                show (8#5 == 31#5) = false from rfl, show (3#5 == 31#5) = false from rfl,
                show (7#5 == 31#5) = false from rfl,
                show (4#5 : BitVec 5) ≠ 1#5 by decide, show (4#5 : BitVec 5) ≠ 8#5 by decide,
                show (4#5 : BitVec 5) ≠ 3#5 by decide, show (4#5 : BitVec 5) ≠ 7#5 by decide,
                Bool.false_eq_true, ↓reduceIte]
              exact h11x4)
            (by
              dsimp only [s16, Arm64.CpuState.advancePC, Arm64.CpuState.readReg64,
                Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64, Arm64.RegFile.read,
                Arm64.RegFile.write]
              simp [show (8#5 : BitVec 5) ≠ 1#5 by decide])
            (fun i hi1 hi3 hi4 hi7 hi8 => by
              dsimp only [s16, s15, s14, s13, s12, Arm64.CpuState.advancePC,
                Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64, Arm64.RegFile.read,
                Arm64.RegFile.write]
              simp only [show (1#5 == 31#5) = false from rfl, show (8#5 == 31#5) = false from rfl,
                show (3#5 == 31#5) = false from rfl, show (7#5 == 31#5) = false from rfl,
                hi1, hi3, hi7, hi8, Bool.false_eq_true, ↓reduceIte]
              exact h11other i hi1 hi3 hi4 hi7 hi8)
            h17ct
        -- Unified continuation from `s4` at `s.pc + 0x10` (slot 4)
        have hcont : ∀ (s4 : Arm64.State) (tr4 : List Arm64.Effect),
            DiamondBaseEq s s4 →
            s4.pc = s.pc + 0x10#64 →
            (s4.readReg64 (.gpr 1#5)).extractLsb' 32 32 = 0#32 →
            (∀ i : BitVec 5, i ≠ 1#5 → s4.regs.read i = s.regs.read i) →
            (AsmCore.ctTrace? tr4).isSome = true →
            Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
              (fun mon' sf trf => mon' = mon ∧ ∃ ρ', (zeroSlackDiamondPostState ps).Agrees ρ' sf ∧
                s.mem.KeepsFrozen sf.mem ∧
                sf.mem = s.mem ∧
                (zeroSlackDiamondPostState ps).fs.mem = ps.fs.mem ∧
                (zeroSlackDiamondPostState ps).guardedStatic = ps.guardedStatic ∧
                (AsmCore.ctTrace? trf).isSome = true) mon s4 tr4 := by
          intro s4 tr4 h4base h4pc h4x1hi h4regs h4ct
          have h4st : s4.status = .Running := h4base.status.trans hrun
          have h4mp : s4.sve.pendingMovprfx = none := by rw [h4base.sve]; exact hag.pendingMovprfx
          have h4ic : ∀ a, s4.icache a = .synced := fun a => by
            rw [h4base.icache]; exact hag.icacheSynced a
          have h4x0 : s4.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) := by
            simpa [Arm64.CpuState.readReg64] using h4regs 0#5 (by decide)
          have h4x3 : (s4.readReg64 (.gpr 3#5)).toNat < 32 := by
            have h3 : s4.readReg64 (.gpr 3#5) = s.readReg64 (.gpr 3#5) := by
              simpa [Arm64.CpuState.readReg64] using h4regs 3#5 (by decide)
            rw [h3]; exact hs_x3
          have h4x5 : s4.readReg64 (.gpr 5#5) = 0#64 := by
            have h5 : s4.readReg64 (.gpr 5#5) = s.readReg64 (.gpr 5#5) := by
              simpa [Arm64.CpuState.readReg64] using h4regs 5#5 (by decide)
            rw [h5]; exact hs_x5
          -- Slot 4: ldurb w4, [x0, #-4] => w4 := 0
          refine stepReachesTrace_pure_step h4st h4ic (by rw [h4base.mem, h4pc]; exact hf4)
            rfl h4ct fun tr5 h5ct => ?_
          have hs5_eq : Arm64.execInstPure
              (.ldr .W32 .B8 false (.gpr 4#5) (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffc#64)) s4 =
              (s4.writeReg .W32 (.gpr 4#5) 0#64).advancePC := by
            have hu1 : s4.untagDataAddr (s.readReg64 (.gpr 0#5) + 0xfffffffffffffffc#64) =
                s.readReg64 (.gpr 0#5) + 0xfffffffffffffffc#64 :=
              untagDataAddr_eq_of_lt_userVa s4 (hag.userVa _ (mapped_of_canRead_pos (by decide) hcr1_s))
            simp only [Arm64.execInstPure, Arm64.execLdr, Arm64.checkAddrSPAligned,
              Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.evalAddrMode,
              Arm64.MemWidth.bytes, h4base.mem, h4x0, hu1, hcr1_s, AsmCore.Mem.readSized, hr8_s]
            rfl
          rw [hs5_eq]
          let s5 := (s4.writeReg .W32 (.gpr 4#5) 0#64).advancePC
          change Arm64.Process.MonStepReachesTrace _ _ mon s5 _
          have hs5_pc : s5.pc = s.pc + 0x14#64 := by
            dsimp only [s5, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg,
              Arm64.CpuState.writeReg64]
            rw [h4pc]; bv_omega
          -- Slot 5: cbz w4, +0x10 => taken, jumps to s.pc + 0x24 (slot 9)
          refine stepReachesTrace_pure_step h4st h4ic
            (by rw [show s5.mem = s.mem from h4base.mem, hs5_pc]; exact hf5)
            rfl h5ct fun tr9 h9ct => ?_
          have hs5_w4 : s5.readReg .W32 (.gpr 4#5) = 0#64 := by
            dsimp only [s5, Arm64.CpuState.advancePC, Arm64.CpuState.readReg,
              Arm64.CpuState.readReg32, Arm64.CpuState.readReg64, Arm64.CpuState.writeReg,
              Arm64.CpuState.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
            simp
          have hs9_eq : Arm64.execInstPure (.cbz .W32 false (.gpr 4#5) 0x10#64) s5 =
              s5.setPC (s5.pc + 0x10#64) := by
            simp [Arm64.execInstPure, hs5_w4]
          rw [hs9_eq]
          let s9 := s5.setPC (s5.pc + 0x10#64)
          change Arm64.Process.MonStepReachesTrace _ _ mon s9 _
          have hs9_pc : s9.pc = s.pc + 0x24#64 := by
            dsimp only [s9, Arm64.CpuState.setPC]; rw [hs5_pc]; bv_omega
          -- Slot 9: cmp x5, w1, sxtw
          refine stepReachesTrace_pure_step h4st h4ic
            (by rw [show s9.mem = s.mem from h4base.mem, hs9_pc]; exact hf9)
            rfl h9ct fun tr10 h10ct => ?_
          let v1 := s4.readReg64 (.gpr 1#5)
          have hs9_x5 : s9.readReg .W64 (.gpr 5#5) = 0#64 := by
            dsimp only [s9, s5, Arm64.CpuState.setPC, Arm64.CpuState.advancePC,
              Arm64.CpuState.readReg, Arm64.CpuState.readReg64, Arm64.CpuState.writeReg,
              Arm64.CpuState.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
            simp only [show (5#5 == 31#5) = false from rfl, show (4#5 == 31#5) = false from rfl,
              show (5#5 : BitVec 5) ≠ 4#5 by decide, Bool.false_eq_true, ↓reduceIte]
            exact h4x5
          have hs9_x1 : s9.readReg64 (.gpr 1#5) = v1 := by
            dsimp only [s9, s5, v1, Arm64.CpuState.setPC, Arm64.CpuState.advancePC,
              Arm64.CpuState.readReg64, Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64,
              Arm64.RegFile.read, Arm64.RegFile.write]
            simp [show (1#5 : BitVec 5) ≠ 4#5 by decide]
          let s10 := Arm64.execInstPure (.addSubExt .W64 .SUBS .xzr (.gpr 5#5) (.gpr 1#5) .SXTW 0) s9
          change Arm64.Process.MonStepReachesTrace _ _ mon s10 _
          have hs10_eq : s10 =
              (s9.setPState (Arm64.AddWithCarry64 0#64 (~~~(Arm64.extendVal .W64 v1 .SXTW 0)) true).2).advancePC := by
            dsimp only [s10, Arm64.execInstPure, Arm64.execAddSubExt]
            rw [hs9_x5, hs9_x1]
            unfold Arm64.evalAddSub; dsimp only; rfl
          have hs10_base : DiamondBaseEq s s10 := by
            rw [hs10_eq]
            exact ⟨h4base.vregs, h4base.sp, h4base.mem, h4base.tpidrEl0, h4base.fpsr,
              h4base.fpcr, h4base.tbi0,
              h4base.dit, h4base.exclFails, h4base.exclMon, h4base.cpu,
              h4base.sve, h4base.icache, h4base.status, h4base.os⟩
          have hs10_mp : s10.sve.pendingMovprfx = none := by rw [hs10_base.sve]; exact hag.pendingMovprfx
          have hs10_pc : s10.pc = s.pc + 0x28#64 := by
            rw [hs10_eq]; dsimp only [Arm64.CpuState.advancePC, Arm64.CpuState.setPState]
            rw [hs9_pc]; bv_omega
          have hs10_c : s10.pstate.c = (v1.truncate 32 == 0#32) := by
            rw [hs10_eq]; dsimp only [Arm64.CpuState.advancePC, Arm64.CpuState.setPState]
            rw [bv64_addWithCarry_zero_sub_c]
            by_cases h0 : v1.truncate 32 = 0#32
            · have hsx := (bv64_sxtw_eq_zero_iff v1).mpr h0; simp [h0, hsx]
            · have hsx : Arm64.extendVal .W64 v1 .SXTW 0 ≠ 0#64 :=
                fun h => h0 ((bv64_sxtw_eq_zero_iff v1).mp h)
              simp [beq_false_of_ne h0, beq_false_of_ne hsx]
          -- Slot 10: b.cs +0x30
          refine stepReachesTrace_pure_step (hs10_base.status.trans hrun)
            (fun a => by rw [hs10_base.icache]; exact hag.icacheSynced a)
            (by rw [hs10_base.mem, hs10_pc]; exact hf10) rfl h10ct fun tr11 h11ct => ?_
          by_cases hv1z : v1.truncate 32 = 0#32
          · -- Subcase A: v1 = 0, b.cs jumps directly to s.pc + 0x58
            have hv1_64 : v1 = 0#64 := bv64_eq_zero_of_trunc32_hi32 hv1z h4x1hi
            have hcond_cs : Arm64.ConditionHolds .CS s10.pstate = true := by
              simp [Arm64.ConditionHolds, hs10_c, hv1z]
            have hsf_eq : Arm64.execInstPure (.bCond .CS 0x30#64) s10 =
                s10.setPC (s10.pc + 0x30#64) := by
              simp [Arm64.execInstPure, hcond_cs]
            rw [hsf_eq]
            refine .here ⟨rfl, ρ, ?_,
              (by rw [show (s10.setPC (s10.pc + 0x30#64)).mem = s.mem from hs10_base.mem]; exact DecCache.keepsFrozen_of_cells fun _ _ => rfl),
              hs10_base.mem, (by simp [zeroSlackDiamondPostState]),
              (by simp [zeroSlackDiamondPostState]), h11ct⟩
            refine zeroSlackDiamondPostState_agrees hag
              ⟨hs10_base.vregs, hs10_base.sp, hs10_base.mem, hs10_base.tpidrEl0, hs10_base.fpsr,
               hs10_base.fpcr, hs10_base.tbi0,
               hs10_base.dit, hs10_base.exclFails, hs10_base.exclMon, hs10_base.cpu,
               hs10_base.sve, hs10_base.icache, hs10_base.status, hs10_base.os⟩
              (by dsimp only [Arm64.CpuState.setPC]; rw [hs10_pc]; bv_omega)
              (by
                rw [hs10_eq]
                dsimp only [Arm64.CpuState.setPC, Arm64.CpuState.advancePC,
                  Arm64.CpuState.setPState, s9, s5, Arm64.CpuState.writeReg,
                  Arm64.CpuState.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
                simp only [show (4#5 == 31#5) = false from rfl,
                  show (1#5 : BitVec 5) ≠ 4#5 by decide, Bool.false_eq_true, ↓reduceIte]
                simpa [v1, Arm64.CpuState.readReg64, Arm64.RegFile.read] using hv1_64)
              (by
                rw [hs10_eq]
                dsimp only [Arm64.CpuState.setPC, Arm64.CpuState.advancePC,
                  Arm64.CpuState.setPState, s9, s5, Arm64.CpuState.writeReg,
                  Arm64.CpuState.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
                simp)
              (fun i hi1 _ hi4 _ _ => by
                rw [hs10_eq]
                dsimp only [Arm64.CpuState.setPC, Arm64.CpuState.advancePC,
                  Arm64.CpuState.setPState, s9, s5, Arm64.CpuState.writeReg,
                  Arm64.CpuState.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
                simp only [show (4#5 == 31#5) = false from rfl, hi4, Bool.false_eq_true, ↓reduceIte]
                exact h4regs i hi1)
          · -- Subcase B: v1 ≠ 0, falls through slots 11..21 to s.pc + 0x58
            have hcond_cs : Arm64.ConditionHolds .CS s10.pstate = false := by
              simp [Arm64.ConditionHolds, hs10_c, beq_false_of_ne hv1z]
            have hs11_eq : Arm64.execInstPure (.bCond .CS 0x30#64) s10 = s10.advancePC := by
              simp [Arm64.execInstPure, hcond_cs]
            rw [hs11_eq]
            exact hmid s10.advancePC tr11
              ⟨hs10_base.vregs, hs10_base.sp, hs10_base.mem, hs10_base.tpidrEl0, hs10_base.fpsr,
               hs10_base.fpcr, hs10_base.tbi0,
               hs10_base.dit, hs10_base.exclFails, hs10_base.exclMon, hs10_base.cpu,
               hs10_base.sve, hs10_base.icache, hs10_base.status, hs10_base.os⟩
              (by dsimp only [Arm64.CpuState.advancePC]; rw [hs10_pc]; bv_omega)
              (by dsimp only [Arm64.CpuState.advancePC]; rw [hs10_eq]; exact hs9_x5)
              (by
                dsimp only [Arm64.CpuState.advancePC]; rw [hs10_eq]
                dsimp only [s9, s5, Arm64.CpuState.setPC, Arm64.CpuState.advancePC,
                  Arm64.CpuState.setPState, Arm64.CpuState.readReg64, Arm64.CpuState.writeReg,
                  Arm64.CpuState.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
                simp only [show (3#5 == 31#5) = false from rfl,
                  show (4#5 == 31#5) = false from rfl,
                  show (3#5 : BitVec 5) ≠ 4#5 by decide, Bool.false_eq_true, ↓reduceIte]
                exact h4x3)
              (by
                dsimp only [Arm64.CpuState.advancePC]; rw [hs10_eq]
                dsimp only [s9, s5, Arm64.CpuState.setPC, Arm64.CpuState.advancePC,
                  Arm64.CpuState.setPState, Arm64.CpuState.readReg64, Arm64.CpuState.writeReg,
                  Arm64.CpuState.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
                simp)
              (fun i hi1 _ hi4 _ _ => by
                dsimp only [Arm64.CpuState.advancePC]; rw [hs10_eq]
                dsimp only [s9, s5, Arm64.CpuState.setPC, Arm64.CpuState.advancePC,
                  Arm64.CpuState.setPState, Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64,
                  Arm64.RegFile.read, Arm64.RegFile.write]
                simp only [show (4#5 == 31#5) = false from rfl, hi4, Bool.false_eq_true, ↓reduceIte]
                exact h4regs i hi1)
              h11ct
        -- Entry slot 0: cbz w4, +0x10
        have hs_mp : s.sve.pendingMovprfx = none := hag.pendingMovprfx
        refine stepReachesTrace_pure_step hrun hag.icacheSynced hf0 rfl hct_tr fun tr1 h1ct => ?_
        by_cases hw4 : (s.readReg .W32 (.gpr 4#5) == 0#64) = true
        · -- Path A: w4 == 0, jumps directly to slot 4
          have hcbz : Arm64.execInstPure (.cbz .W32 false (.gpr 4#5) 0x10#64) s =
              s.setPC (s.pc + 0x10#64) := by
            simp [Arm64.execInstPure, hw4]
          rw [hcbz]
          exact hcont (s.setPC (s.pc + 0x10#64)) tr1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            rfl hs_x1hi (fun _ _ => rfl) h1ct
        · -- Path B: w4 ≠ 0, executes slots 1, 2, 3 to reach slot 4
          have hcbz : Arm64.execInstPure (.cbz .W32 false (.gpr 4#5) 0x10#64) s = s.advancePC := by
            simp [Arm64.execInstPure, Bool.eq_false_iff.mpr hw4]
          rw [hcbz]
          let s1 := s.advancePC
          change Arm64.Process.MonStepReachesTrace _ _ mon s1 _
          have hs1_pc : s1.pc = s.pc + 0x04#64 := rfl
          -- Slot 1: ldurh w1, [x0, #-2]
          refine stepReachesTrace_pure_step hrun hag.icacheSynced (by rw [hs1_pc]; exact hf1)
            rfl h1ct fun tr2 h2ct => ?_
          have hs2_eq : Arm64.execInstPure
              (.ldr .W32 .H16 false (.gpr 1#5) (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffe#64)) s1 =
              (s1.writeReg .W32 (.gpr 1#5)
                (s.mem.readSized .H16 false (s.readReg64 (.gpr 0#5) + 0xfffffffffffffffe#64))).advancePC := by
            have hs1_mem : s1.mem = s.mem := rfl
            have hs1_x0 : s1.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) := rfl
            have hu2 : s1.untagDataAddr (s.readReg64 (.gpr 0#5) + 0xfffffffffffffffe#64) =
                s.readReg64 (.gpr 0#5) + 0xfffffffffffffffe#64 :=
              untagDataAddr_eq_of_lt_userVa s1 (hag.userVa _ (mapped_of_canRead_pos (by decide) hcr2_s))
            simp only [Arm64.execInstPure, Arm64.execLdr, Arm64.checkAddrSPAligned,
              Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.evalAddrMode,
              Arm64.MemWidth.bytes, hs1_mem, hs1_x0, hu2, hcr2_s]
            rfl
          rw [hs2_eq]
          let v2 := s.mem.readSized .H16 false (s.readReg64 (.gpr 0#5) + 0xfffffffffffffffe#64)
          let s2 := (s1.writeReg .W32 (.gpr 1#5) v2).advancePC
          change Arm64.Process.MonStepReachesTrace _ _ mon s2 _
          have hs2_pc : s2.pc = s.pc + 0x08#64 := by
            dsimp only [s2, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg,
              Arm64.CpuState.writeReg64]
            rw [hs1_pc]; bv_omega
          -- Slot 2: add w1, w1, #1
          refine stepReachesTrace_pure_step hrun hag.icacheSynced (by rw [hs2_pc]; exact hf2)
            rfl h2ct fun tr3 h3ct => ?_
          let v3 := (Arm64.evalAddSub .W32 .ADD (s2.readReg .W32 (.gpr 1#5))
            (BitVec.zeroExtend 64 1#12) none).1
          have hs3_eq : Arm64.execInstPure (.addSubImm .W32 .ADD (.gpr 1#5) (.gpr 1#5) 1#12 false) s2 =
              (s2.writeReg .W32 (.gpr 1#5) v3).advancePC := rfl
          rw [hs3_eq]
          let s3 := (s2.writeReg .W32 (.gpr 1#5) v3).advancePC
          change Arm64.Process.MonStepReachesTrace _ _ mon s3 _
          have hs3_pc : s3.pc = s.pc + 0x0c#64 := by
            dsimp only [s3, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg,
              Arm64.CpuState.writeReg64]
            rw [hs2_pc]; bv_omega
          -- Slot 3: and w1, w1, #0xff
          refine stepReachesTrace_pure_step hrun hag.icacheSynced (by rw [hs3_pc]; exact hf3)
            rfl h3ct fun tr4 h4ct => ?_
          let v4' := (Arm64.evalLogical .W32 .AND (s3.readReg .W32 (.gpr 1#5))
            0x000000ff000000ff#64 s3.pstate).1
          have hs4'_eq : Arm64.execInstPure (.logicalImm .W32 .AND (.gpr 1#5) (.gpr 1#5) 0x000000ff000000ff#64) s3 =
              (s3.writeReg .W32 (.gpr 1#5) v4').advancePC := rfl
          rw [hs4'_eq]
          refine hcont ((s3.writeReg .W32 (.gpr 1#5) v4').advancePC) tr4
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            (by dsimp only [Arm64.CpuState.advancePC, Arm64.CpuState.writeReg,
                  Arm64.CpuState.writeReg64]; rw [hs3_pc]; bv_omega)
            (by
              dsimp only [Arm64.CpuState.advancePC, Arm64.CpuState.readReg64,
                Arm64.CpuState.writeReg, Arm64.CpuState.writeReg64, Arm64.RegFile.read,
                Arm64.RegFile.write]
              simp only [show (1#5 == 31#5) = false from rfl, Bool.false_eq_true, ↓reduceIte]
              apply BitVec.eq_of_getLsbD_eq; intro k hk
              simp only [BitVec.getLsbD_extractLsb', BitVec.zeroExtend, BitVec.truncate,
                BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and,
                show 32 + k < 64 by omega, show ¬ (32 + k < 32) by omega,
                decide_false, Bool.false_and, BitVec.getLsbD_zero])
            (fun i hi1 => by
              dsimp only [s3, s2, s1, Arm64.CpuState.advancePC, Arm64.CpuState.writeReg,
                Arm64.CpuState.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
              simp only [show (1#5 == 31#5) = false from rfl, hi1, Bool.false_eq_true, ↓reduceIte])
            h4ct
      · simp only [Bool.eq_false_iff.mpr hmemw, Bool.not_false, ↓reduceIte] at hstep
        cases hstep
  · simp only [Bool.eq_false_iff.mpr hpre, Bool.not_false, ↓reduceIte] at hstep
    cases hstep

private theorem stepReachesTrace_mono {P : Arm64.Program}
    {Q₁ Q₂ : Arm64.State → List Arm64.Effect → Prop}
    (himp : ∀ s' tr', Q₁ s' tr' → Q₂ s' tr')
    {s : Arm64.State} {tr : List Arm64.Effect}
    (h : Arm64.StepReachesTrace P Q₁ s tr) :
    Arm64.StepReachesTrace P Q₂ s tr := by
  induction h with
  | here hp => exact .here (himp _ _ hp)
  | step hrun' hprog _ ih => exact .step hrun' hprog ih

/-- Monitored constant-time (`MonStepReachesTrace`) soundness of `tryStepZeroSlackDiamond`:
    every dynamic path preserves the local exclusive monitor bit `mon`, `Agrees`, `KeepsFrozen`,
    `guardedStatic`, `GuardedStaticMapped`, `GuardedPreserved`, and `(ctTrace? tr').isSome = true`. -/
theorem tryStepZeroSlackDiamond_guarded_mon_sound_ct
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {mon : Bool} {s : Arm64.State}
    {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hrun : s.status = .Running)
    (hct_tr : (AsmCore.ctTrace? tr).isSome = true)
    (hstep : tryStepZeroSlackDiamond ps = some ps') :
    Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
      (fun mon' s' tr' => mon' = mon ∧ ps'.exclMon = ps.exclMon ∧
        ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
          ps'.guardedStatic = ps.guardedStatic ∧
          (GuardedStaticMapped ps →
            GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) ∧
          (AsmCore.ctTrace? tr').isSome = true) mon s tr := by
  have hexcl : ps'.exclMon = ps.exclMon := by
    unfold tryStepZeroSlackDiamond at hstep
    dsimp only at hstep
    split at hstep
    · cases hstep
    · cases hres : ps.resolveAddr (ps.fs.readReg64 (.gpr 0#5)) (ps.getGprTag (.gpr 0#5))
          0xfffffffffffffffc#64 4 with
      | none => rw [hres] at hstep; cases hstep
      | some ra =>
        rw [hres] at hstep; dsimp only at hstep
        split at hstep
        · cases hstep
        · injection hstep with hps'; subst hps'; exact zeroSlackDiamondPostState_exclMon ps
  exact monStepReachesTrace_mono
    (fun _ _ _ ⟨hmon, ρ', hag', hkf, hmem, hfm, hgs, hct⟩ =>
      ⟨hmon, hexcl, ρ', hag', hkf, hgs, fun hgm =>
        ⟨guardedStaticMapped_of_same_perm hgs (fun a _ hm => by rw [hfm]; exact hm) hgm,
         GuardedPreserved.of_eq hmem⟩, hct⟩)
    (tryStepZeroSlackDiamond_sound_ct_full (mon := mon) hag hrun hct_tr hstep)

/-- Constant-time (`StepReachesTrace`) soundness of `tryStepZeroSlackDiamond` under
    `Arm64.Program.pureMem`: every dynamic path through the zero-slack diamond executes only pure,
    read-only, `.varTime`-free instructions and reconverges at `ps'` while preserving `Agrees`,
    `KeepsFrozen`, and `(AsmCore.ctTrace? tr').isSome = true`. -/
theorem tryStepZeroSlackDiamond_sound_ct
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hrun : s.status = .Running)
    (hct_tr : (AsmCore.ctTrace? tr).isSome = true)
    (hstep : tryStepZeroSlackDiamond ps = some ps') :
    Arm64.StepReachesTrace Arm64.Program.pureMem
      (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        (AsmCore.ctTrace? tr').isSome = true) s tr :=
  stepReachesTrace_mono
    (fun _ _ ⟨_, _, ρ', hag', hkf, _, _, _, hct⟩ => ⟨ρ', hag', hkf, hct⟩)
    (Arm64.Process.stepReachesTrace_of_monStepReachesTrace
      (tryStepZeroSlackDiamond_sound_ct_full (mon := false) hag hrun hct_tr hstep))

/-- Guarded constant-time (`StepReachesTrace`) soundness of `tryStepZeroSlackDiamond`: preserves
    `Agrees`, `KeepsFrozen`, `s'.mem = s.mem`, `ps'.fs.mem = ps.fs.mem`,
    `ps'.guardedStatic = ps.guardedStatic`, and `(AsmCore.ctTrace? tr').isSome = true`. -/
theorem tryStepZeroSlackDiamond_guarded_sound_ct
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hrun : s.status = .Running)
    (hct_tr : (AsmCore.ctTrace? tr).isSome = true)
    (hstep : tryStepZeroSlackDiamond ps = some ps') :
    Arm64.StepReachesTrace Arm64.Program.pureMem
      (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) ∧
        (AsmCore.ctTrace? tr').isSome = true) s tr :=
  stepReachesTrace_mono
    (fun _ _ ⟨_, _, _, ρ', hag', hkf, hgs, hg, hct⟩ => ⟨ρ', hag', hkf, hgs, hg, hct⟩)
    (Arm64.Process.stepReachesTrace_of_monStepReachesTrace
      (tryStepZeroSlackDiamond_guarded_mon_sound_ct (mon := false) hag hrun hct_tr hstep))

/-- Guarded relational soundness of `tryStepZeroSlackDiamond` under `Arm64.Program.pureMem`:
    preserves `Agrees`, `KeepsFrozen`, `ps'.guardedStatic = ps.guardedStatic`,
    `GuardedStaticMapped`, and `GuardedPreserved`. -/
theorem tryStepZeroSlackDiamond_guarded_sound
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : s.status = .Running)
    (hstep : tryStepZeroSlackDiamond ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) s :=
  stepReaches_of_stepReachesTrace
    (fun _ _ ⟨ρ', hag', hkf, hgs, hg, _⟩ => ⟨ρ', hag', hkf, hgs, hg⟩)
    (tryStepZeroSlackDiamond_guarded_sound_ct (tr := []) hag hrun rfl hstep)

/-- Relational soundness of `tryStepZeroSlackDiamond` under `Arm64.Program.pureMem`:
    every dynamic path through the zero-slack diamond executes pure read-only instructions and
    reconverges at `ps'` while preserving `Agrees` and `s.mem.KeepsFrozen`. -/
theorem tryStepZeroSlackDiamond_sound
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : s.status = .Running)
    (hstep : tryStepZeroSlackDiamond ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s :=
  stepReaches_of_stepReachesTrace
    (fun _ _ ⟨ρ', hag', hkf, _⟩ => ⟨ρ', hag', hkf⟩)
    (tryStepZeroSlackDiamond_sound_ct (tr := []) hag hrun rfl hstep)

/-! ## 5. Generic Bounded Read-Only `cbz`/`cbnz` Reconvergent-Diamond Fallback -/

/-! ### 5.1 Transparent Memory-Free State Equality (`partialStateEqNoMem`) -/

/-- Transparent structural equality on `ByteTag`. -/
@[expose] def byteTagEq : ByteTag → ByteTag → Bool
  | .conc, .conc => true
  | .unknown, .unknown => true
  | .relByte id1 b1 off1, .relByte id2 b2 off2 => id1 == id2 && b1 == b2 && off1 == off2
  | _, _ => false

/-- Transparent structural equality on `ByteTag8`. -/
@[expose] def byteTag8Eq (a b : ByteTag8) : Bool :=
  byteTagEq a.b0 b.b0 && byteTagEq a.b1 b.b1 && byteTagEq a.b2 b.b2 && byteTagEq a.b3 b.b3 &&
  byteTagEq a.b4 b.b4 && byteTagEq a.b5 b.b5 && byteTagEq a.b6 b.b6 && byteTagEq a.b7 b.b7

/-- Transparent structural equality on `RegTag`. -/
@[expose] def regTagEq : RegTag → RegTag → Bool
  | .conc, .conc => true
  | .unknown, .unknown => true
  | .relPtr id1 off1, .relPtr id2 off2 => id1 == id2 && off1 == off2
  | .negRelPtr id1 off1, .negRelPtr id2 off2 => id1 == id2 && off1 == off2
  | .bytes bt1, .bytes bt2 => byteTag8Eq bt1 bt2
  | _, _ => false

/-- Transparent structural equality on `VRegTag`. -/
@[expose] def vregTagEq : VRegTag → VRegTag → Bool
  | .conc, .conc => true
  | .unknown, .unknown => true
  | .hiUnknown, .hiUnknown => true
  | .bytes lo1 hi1, .bytes lo2 hi2 => byteTag8Eq lo1 lo2 && byteTag8Eq hi1 hi2
  | _, _ => false

/-- Transparent structural equality on `Arm64.PState`. -/
@[expose, inline] def pstateEq (a b : Arm64.PState) : Bool :=
  a.n == b.n && a.z == b.z && a.c == b.c && a.v == b.v

/-- Transparent structural equality on `AsmCore.ExecStatus`. -/
@[expose] def execStatusEq : AsmCore.ExecStatus → AsmCore.ExecStatus → Bool
  | .Running, .Running => true
  | .Halted, .Halted => true
  | .Exited c1, .Exited c2 => c1 == c2
  | .Signaled s1, .Signaled s2 => s1 == s2
  | .Panicked, .Panicked => true
  | .OutOfMemory, .OutOfMemory => true
  | .Exception m1, .Exception m2 => m1 == m2
  | _, _ => false

/-- Transparent structural equality on `List Bool`. -/
@[expose] def boolListEq : List Bool → List Bool → Bool
  | [], [] => true
  | x :: xs, y :: ys => x == y && boolListEq xs ys
  | _, _ => false

/-- Semantic equality of two GPR `(value, tag)` slots (ignores dummy values when both tags are
    `.unknown`). -/
@[expose, inline] def gprSlotEq (v1 : BitVec 64) (t1 : RegTag) (v2 : BitVec 64) (t2 : RegTag) :
    Bool :=
  match t1, t2 with
  | .unknown, .unknown => true
  | _, _ => regTagEq t1 t2 && v1 == v2

/-- Semantic equality of two VReg `(value, tag)` slots (ignores dummy values when both tags are
    `.unknown`). -/
@[expose, inline] def vregSlotEq (v1 : BitVec 128) (t1 : VRegTag) (v2 : BitVec 128)
    (t2 : VRegTag) : Bool :=
  match t1, t2 with
  | .unknown, .unknown => true
  | _, _ => vregTagEq t1 t2 && v1 == v2

/-- Pointwise 4-way predicate over `R2` pairs. -/
@[expose, inline] def r2ZipAll4 {α β : Type} (p : α → β → α → β → Bool)
    (a1 a2 : R2 α) (b1 b2 : R2 β) : Bool :=
  p a1.b0 b1.b0 a2.b0 b2.b0 && p a1.b1 b1.b1 a2.b1 b2.b1

/-- Pointwise 4-way predicate over `R4` pairs. -/
@[expose, inline] def r4ZipAll4 {α β : Type} (p : α → β → α → β → Bool)
    (a1 a2 : R4 α) (b1 b2 : R4 β) : Bool :=
  r2ZipAll4 p a1.b0 a2.b0 b1.b0 b2.b0 && r2ZipAll4 p a1.b1 a2.b1 b1.b1 b2.b1

/-- Pointwise 4-way predicate over `R8` pairs. -/
@[expose, inline] def r8ZipAll4 {α β : Type} (p : α → β → α → β → Bool)
    (a1 a2 : R8 α) (b1 b2 : R8 β) : Bool :=
  r4ZipAll4 p a1.b0 a2.b0 b1.b0 b2.b0 && r4ZipAll4 p a1.b1 a2.b1 b1.b1 b2.b1

/-- Pointwise 4-way predicate over `R16` pairs. -/
@[expose, inline] def r16ZipAll4 {α β : Type} (p : α → β → α → β → Bool)
    (a1 a2 : R16 α) (b1 b2 : R16 β) : Bool :=
  r8ZipAll4 p a1.b0 a2.b0 b1.b0 b2.b0 && r8ZipAll4 p a1.b1 a2.b1 b1.b1 b2.b1

/-- Pointwise 4-way predicate over `R32` pairs. -/
@[expose, inline] def r32ZipAll4 {α β : Type} (p : α → β → α → β → Bool)
    (a1 a2 : R32 α) (b1 b2 : R32 β) : Bool :=
  r16ZipAll4 p a1.b0 a2.b0 b1.b0 b2.b0 && r16ZipAll4 p a1.b1 a2.b1 b1.b1 b2.b1

/-- Fast $O(1)$ structural equality on `Arm64PartialFastState` omitting all heavy memory, tag,
    cache, `mmap`, OS, and guarded-static fields. Sound whenever both states share identical heavy
    state (guaranteed across strictly read-only non-syscall steps). -/
@[expose] def partialStateEqNoMem (a b : Arm64PartialFastState) : Bool :=
  a.fs.pc == b.fs.pc &&
  a.fs.sp == b.fs.sp &&
  execStatusEq a.fs.status b.fs.status &&
  a.fs.tpidrEl0 == b.fs.tpidrEl0 &&
  boolListEq a.fs.exclFails b.fs.exclFails &&
  (a.pstatePoison == b.pstatePoison && (a.pstatePoison || pstateEq a.fs.pstate b.fs.pstate)) &&
  (a.fpsrPoison == b.fpsrPoison && (a.fpsrPoison || a.fs.fpsr == b.fs.fpsr)) &&
  (a.fpcrPoison == b.fpcrPoison && (a.fpcrPoison || a.fs.fpcr == b.fs.fpcr)) &&
  (a.ditPoison == b.ditPoison && (a.ditPoison || a.fs.dit == b.fs.dit)) &&
  r32ZipAll4 gprSlotEq a.fs.regs b.fs.regs a.gprTags b.gprTags &&
  r32ZipAll4 vregSlotEq a.fs.vregs b.fs.vregs a.vregTags b.vregTags

/-! ### 5.2 Read-Only Partial Stepper, `cbz`/`cbnz` Forker, & Bounded Reconvergence Loop -/

/-- True iff `inst` is a read-only load or prefetch handled by `evalHotMemPartial` (never a store). -/
@[expose] def isReadOnlyHotMemInst : Arm64.Instr → Bool
  | .ldr _ _ _ _ _
  | .ldrLit _ _ _ _
  | .ldp _ _ _ _ _
  | .ldnp _ _ _ _ _
  | .prfm _ _
  | .prfmLit _ _
  | .ldrSimd _ _ _
  | .ldrSimdLit _ _ _
  | .ldpSimd _ _ _ _
  | .ldnpSimd _ _ _ _ _ => true
  | _ => false

/-- Single read-only non-syscall partial instruction evaluator for bounded `cbz` reconvergence:
    requires `instPreservesExclMon inst = true` (excluding LL/SC, barriers including `CLREX`, and
    `.system`) and dispatches `evalHotAluPartial` → read-only `evalHotMemPartial` (loads/prefetches)
    → `evalPureFallbackPartial` (pure non-memory fallback instructions). Never mutates memory,
    memory tags, `decCache`, `mmaps`, OS state, `guardedStatic`, or `exclMon`. -/
@[expose] def evalReadOnlyPartial (ps : Arm64PartialFastState) (inst : Arm64.Instr) :
    Option Arm64PartialFastState :=
  if !instPreservesExclMon inst then none
  else
    optOrElse (evalHotAluPartial ps inst) fun _ =>
      optOrElse (if isReadOnlyHotMemInst inst then evalHotMemPartial ps inst else none) fun _ =>
        evalPureFallbackPartial ps inst

/-- Single read-only non-forking partial step without mutating `decCache`. -/
@[expose] def stepReadOnlyPartial (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  match ps.fs.status with
  | .Running =>
    let pc := ps.fs.pc
    if !((pc.toNat &&& 3) == 0 && decide (pc.toNat + 4 ≤ Arm64.USER_VA_LIMIT)) then none
    else
      optBind (fetchDiamondInstr? ps pc) fun inst =>
        evalReadOnlyPartial ps inst
  | _ => none

/-- Single `.varTime`-free read-only non-forking partial step without mutating `decCache`. -/
@[expose] def stepReadOnlyPartialCt (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  match ps.fs.status with
  | .Running =>
    let pc := ps.fs.pc
    if !((pc.toNat &&& 3) == 0 && decide (pc.toNat + 4 ≤ Arm64.USER_VA_LIMIT)) then none
    else
      optBind (fetchDiamondInstr? ps pc) fun inst =>
        if instIsNoVarTime inst then evalReadOnlyPartial ps inst else none
  | _ => none

/-- Fork a `cbz`/`cbnz` instruction into its two possible post-branch partial states
    `(taken, fallthrough)` without reading the tested register. -/
@[expose] def forkCbzPartial (inst : Arm64.Instr) (ps : Arm64PartialFastState) :
    Option (Arm64PartialFastState × Arm64PartialFastState) :=
  match inst with
  | .cbz _ _ _ offset =>
    some (ps.setPc (ps.fs.pc + offset), ps.advancePc)
  | _ => none

/-- Helper for `tryForkCbzPartial` dispatching on `ps.fs.status`. -/
@[expose] def tryForkCbzPartialStatus (ps : Arm64PartialFastState) :
    AsmCore.ExecStatus → Option (Arm64PartialFastState × Arm64PartialFastState)
  | .Running =>
    let pc := ps.fs.pc
    if !((pc.toNat &&& 3) == 0 && decide (pc.toNat + 4 ≤ Arm64.USER_VA_LIMIT)) then none
    else
      optBind (fetchDiamondInstr? ps pc) fun inst =>
        forkCbzPartial inst ps
  | _ => none

/-- Single-step `cbz`/`cbnz` branch fork: when `ps` is `.Running` at a 4-byte-aligned in-bounds
    PC whose fetched instruction is `cbz`/`cbnz`, returns its two post-branch partial states
    `(taken, fallthrough)` without reading the tested register. -/
@[expose] def tryForkCbzPartial (ps : Arm64PartialFastState) :
    Option (Arm64PartialFastState × Arm64PartialFastState) :=
  tryForkCbzPartialStatus ps ps.fs.status

/-- Bounded reconvergence loop stepping whichever branch has smaller PC (up to `fuel` total steps
    across both branches) until both branches reach identical light state
    (`ps0.fs.pc == ps1.fs.pc && partialStateEqNoMem ps0 ps1 = true`). -/
@[expose] def tryJoinLoop
    (stepRO : Arm64PartialFastState → Option Arm64PartialFastState) :
    Nat → Arm64PartialFastState → Arm64PartialFastState → Option Arm64PartialFastState
  | fuel, ps0, ps1 =>
    if ps0.fs.pc == ps1.fs.pc && partialStateEqNoMem ps0 ps1 then
      some ps0
    else
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        if ps0.fs.pc.toNat ≤ ps1.fs.pc.toNat then
          optBind (stepRO ps0) fun ps0' => tryJoinLoop stepRO fuel' ps0' ps1
        else
          optBind (stepRO ps1) fun ps1' => tryJoinLoop stepRO fuel' ps0 ps1'

/-- Default total step budget across both branches for generic bounded `cbz`/`cbnz` diamond
    reconvergence. -/
@[expose] def cbzDiamondFuel : Nat := 64

/-- Generic bounded read-only `cbz`/`cbnz` reconvergent-diamond fallback parameterized by a
    read-only single-step evaluator `stepRO` and total step budget `fuel`. -/
@[expose] def tryStepCbzDiamondBy
    (stepRO : Arm64PartialFastState → Option Arm64PartialFastState) (fuel : Nat)
    (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  match ps.fs.status with
  | .Running =>
    let pc := ps.fs.pc
    if !((pc.toNat &&& 3) == 0 && decide (pc.toNat + 4 ≤ Arm64.USER_VA_LIMIT)) then none
    else
      optBind (fetchDiamondInstr? ps pc) fun inst =>
        optBind (forkCbzPartial inst ps) fun pair =>
          tryJoinLoop stepRO fuel pair.1 pair.2
  | _ => none

/-- Generic bounded read-only `cbz`/`cbnz` reconvergent-diamond fallback (up to `cbzDiamondFuel`
    read-only non-syscall steps across both branches). -/
@[expose] def tryStepCbzDiamond (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  tryStepCbzDiamondBy stepReadOnlyPartial cbzDiamondFuel ps

/-- Generic bounded `.varTime`-free read-only `cbz`/`cbnz` reconvergent-diamond fallback for
    constant-time (`StepReachesTrace`) partial execution. -/
@[expose] def tryStepCbzDiamondCt (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  tryStepCbzDiamondBy stepReadOnlyPartialCt cbzDiamondFuel ps

/-! ### 5.3 Private Soundness Helpers for `partialStateEqNoMem` & Heavy-State Invariance -/

private theorem byteTagEq_eq {a b : ByteTag} (h : byteTagEq a b = true) : a = b := by
  cases a <;> cases b <;> simp only [byteTagEq, Bool.and_eq_true, beq_iff_eq,
    Bool.false_eq_true] at h <;> try rfl
  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl

private theorem byteTag8Eq_eq {a b : ByteTag8} (h : byteTag8Eq a b = true) : a = b := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  simp only [byteTag8Eq, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  rw [byteTagEq_eq h0, byteTagEq_eq h1, byteTagEq_eq h2, byteTagEq_eq h3,
      byteTagEq_eq h4, byteTagEq_eq h5, byteTagEq_eq h6, byteTagEq_eq h7]

private theorem regTagEq_eq {a b : RegTag} (h : regTagEq a b = true) : a = b := by
  cases a <;> cases b <;> simp only [regTagEq, Bool.and_eq_true, beq_iff_eq,
    Bool.false_eq_true] at h <;> try rfl
  · rcases h with ⟨rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl⟩; rfl
  · rw [byteTag8Eq_eq h]

private theorem vregTagEq_eq {a b : VRegTag} (h : vregTagEq a b = true) : a = b := by
  cases a <;> cases b <;> simp only [vregTagEq, Bool.and_eq_true,
    Bool.false_eq_true] at h <;> try rfl
  rw [byteTag8Eq_eq h.1, byteTag8Eq_eq h.2]

private theorem pstateEq_eq {a b : Arm64.PState} (h : pstateEq a b = true) : a = b := by
  rcases a with ⟨n1, z1, c1, v1⟩; rcases b with ⟨n2, z2, c2, v2⟩
  simp only [pstateEq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rfl

private theorem execStatusEq_eq {a b : AsmCore.ExecStatus} (h : execStatusEq a b = true) :
    a = b := by
  cases a <;> cases b <;> simp only [execStatusEq, beq_iff_eq,
    Bool.false_eq_true] at h <;> try rfl
  all_goals subst h; rfl

private theorem boolListEq_eq {a b : List Bool} (h : boolListEq a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => cases h
  | cons x xs ih =>
    cases b with
    | nil => cases h
    | cons y ys =>
      simp only [boolListEq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, ih h.2]

private theorem r2ZipAll4_get {α β : Type} {p : α → β → α → β → Bool}
    {a1 a2 : R2 α} {b1 b2 : R2 β} (h : r2ZipAll4 p a1 a2 b1 b2 = true) (k : Bool) :
    p (a1.get k) (b1.get k) (a2.get k) (b2.get k) = true := by
  simp only [r2ZipAll4, Bool.and_eq_true] at h
  cases k <;> simp only [R2.get, Bool.cond_false, Bool.cond_true]
  · exact h.1
  · exact h.2

private theorem r4ZipAll4_get {α β : Type} {p : α → β → α → β → Bool}
    {a1 a2 : R4 α} {b1 b2 : R4 β} (h : r4ZipAll4 p a1 a2 b1 b2 = true) (k1 k0 : Bool) :
    p (a1.get k1 k0) (b1.get k1 k0) (a2.get k1 k0) (b2.get k1 k0) = true := by
  simp only [r4ZipAll4, Bool.and_eq_true] at h
  cases k1 <;> simp only [R4.get, Bool.cond_false, Bool.cond_true]
  · exact r2ZipAll4_get h.1 k0
  · exact r2ZipAll4_get h.2 k0

private theorem r8ZipAll4_get {α β : Type} {p : α → β → α → β → Bool}
    {a1 a2 : R8 α} {b1 b2 : R8 β} (h : r8ZipAll4 p a1 a2 b1 b2 = true) (k2 k1 k0 : Bool) :
    p (a1.get k2 k1 k0) (b1.get k2 k1 k0) (a2.get k2 k1 k0) (b2.get k2 k1 k0) = true := by
  simp only [r8ZipAll4, Bool.and_eq_true] at h
  cases k2 <;> simp only [R8.get, Bool.cond_false, Bool.cond_true]
  · exact r4ZipAll4_get h.1 k1 k0
  · exact r4ZipAll4_get h.2 k1 k0

private theorem r16ZipAll4_get {α β : Type} {p : α → β → α → β → Bool}
    {a1 a2 : R16 α} {b1 b2 : R16 β} (h : r16ZipAll4 p a1 a2 b1 b2 = true)
    (k3 k2 k1 k0 : Bool) :
    p (a1.get k3 k2 k1 k0) (b1.get k3 k2 k1 k0)
      (a2.get k3 k2 k1 k0) (b2.get k3 k2 k1 k0) = true := by
  simp only [r16ZipAll4, Bool.and_eq_true] at h
  cases k3 <;> simp only [R16.get, Bool.cond_false, Bool.cond_true]
  · exact r8ZipAll4_get h.1 k2 k1 k0
  · exact r8ZipAll4_get h.2 k2 k1 k0

private theorem r32ZipAll4_get {α β : Type} {p : α → β → α → β → Bool}
    {a1 a2 : R32 α} {b1 b2 : R32 β} (h : r32ZipAll4 p a1 a2 b1 b2 = true) (i : BitVec 5) :
    p (a1.get i) (b1.get i) (a2.get i) (b2.get i) = true := by
  simp only [r32ZipAll4, Bool.and_eq_true] at h
  unfold R32.get
  cases i.getLsbD 4 <;> simp only [Bool.cond_false, Bool.cond_true]
  · exact r16ZipAll4_get h.1 _ _ _ _
  · exact r16ZipAll4_get h.2 _ _ _ _

/-- Projection of all heavy memory, tag, cache, `mmap`, OS, and guarded-static fields of
    `Arm64PartialFastState` omitted by `partialStateEqNoMem`. -/
private structure HeavyProjection where
  mem           : FastMem
  fs            : FastFs
  decCache      : DecCache
  brkStart      : BitVec 64
  brk           : BitVec 64
  physMemAvail  : Nat
  trace         : List AsmCore.TraceEvent
  sigActions    : List (BitVec 32 × AsmCore.SigAction)
  sigAltStack   : AsmCore.SigAltStack
  sigMask       : BitVec 64
  sigPending    : BitVec 64
  memTags       : PartialMemTags
  mmaps         : List MmapRegion
  nextMmapId    : Nat
  staticLoEnd   : Nat
  staticHiStart : Nat
  guardedStatic : List (BitVec 64 × Nat)
  exclMon       : Bool
  exclMonState  : PartialExclMon
  cpu           : Arm64.CpuProfile
  cpuExact      : Bool

private def heavyProj (ps : Arm64PartialFastState) : HeavyProjection :=
  { mem := ps.fs.mem, fs := ps.fs.fs, decCache := ps.fs.decCache,
    brkStart := ps.fs.brkStart, brk := ps.fs.brk, physMemAvail := ps.fs.physMemAvail,
    trace := ps.fs.trace, sigActions := ps.fs.sigActions, sigAltStack := ps.fs.sigAltStack,
    sigMask := ps.fs.sigMask, sigPending := ps.fs.sigPending,
    memTags := ps.memTags, mmaps := ps.mmaps, nextMmapId := ps.nextMmapId,
    staticLoEnd := ps.staticLoEnd, staticHiStart := ps.staticHiStart,
    guardedStatic := ps.guardedStatic, exclMon := ps.exclMon,
    exclMonState := ps.exclMonState, cpu := ps.fs.cpu, cpuExact := ps.cpuExact }

private theorem agrees_of_heavyProj_eqNoMem {ρ : Nat → BitVec 64}
    {a b : Arm64PartialFastState} {s : Arm64.State}
    (hh : heavyProj a = heavyProj b)
    (heq : partialStateEqNoMem a b = true)
    (hag : b.Agrees ρ s) : a.Agrees ρ s := by
  have hmem : a.fs.mem = b.fs.mem := congrArg HeavyProjection.mem hh
  have hfs : a.fs.fs = b.fs.fs := congrArg HeavyProjection.fs hh
  have hdc : a.fs.decCache = b.fs.decCache := congrArg HeavyProjection.decCache hh
  have hbs : a.fs.brkStart = b.fs.brkStart := congrArg HeavyProjection.brkStart hh
  have hbk : a.fs.brk = b.fs.brk := congrArg HeavyProjection.brk hh
  have hph : a.fs.physMemAvail = b.fs.physMemAvail := congrArg HeavyProjection.physMemAvail hh
  have htr : a.fs.trace = b.fs.trace := congrArg HeavyProjection.trace hh
  have hsa : a.fs.sigActions = b.fs.sigActions := congrArg HeavyProjection.sigActions hh
  have hsas : a.fs.sigAltStack = b.fs.sigAltStack := congrArg HeavyProjection.sigAltStack hh
  have hsm : a.fs.sigMask = b.fs.sigMask := congrArg HeavyProjection.sigMask hh
  have hsp : a.fs.sigPending = b.fs.sigPending := congrArg HeavyProjection.sigPending hh
  have hmt : a.memTags = b.memTags := congrArg HeavyProjection.memTags hh
  have hmm : a.mmaps = b.mmaps := congrArg HeavyProjection.mmaps hh
  have hnm : a.nextMmapId = b.nextMmapId := congrArg HeavyProjection.nextMmapId hh
  have hlo : a.staticLoEnd = b.staticLoEnd := congrArg HeavyProjection.staticLoEnd hh
  have hhi : a.staticHiStart = b.staticHiStart := congrArg HeavyProjection.staticHiStart hh
  have hems : a.exclMonState = b.exclMonState := congrArg HeavyProjection.exclMonState hh
  have hcpu : a.fs.cpu = b.fs.cpu := congrArg HeavyProjection.cpu hh
  have hce : a.cpuExact = b.cpuExact := congrArg HeavyProjection.cpuExact hh
  simp only [partialStateEqNoMem, Bool.and_eq_true, beq_iff_eq] at heq
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpc, hspv⟩, hst_b⟩, htp⟩, hex_b⟩, ⟨hps_p, hps_v⟩⟩, ⟨hfp_p, hfp_v⟩⟩,
    ⟨hfpc_p, hfpc_v⟩⟩, ⟨hdt_p, hdt_v⟩⟩, hgpr_b⟩, hvreg_b⟩ := heq
  have hst := execStatusEq_eq hst_b
  have hex := boolListEq_eq hex_b
  refine {
    status := hag.status.trans hst.symm
    pc := hag.pc.trans hpc.symm
    sp := hag.sp.trans hspv.symm
    tpidrEl0 := hag.tpidrEl0.trans htp.symm
    dit := fun h => by
      have h1 : b.ditPoison = false := hdt_p.symm.trans h
      simp only [h, Bool.false_or, beq_iff_eq] at hdt_v
      exact (hag.dit h1).trans hdt_v.symm
    exclFails := hag.exclFails.trans hex.symm
    pstate := fun h => by
      have h1 : b.pstatePoison = false := hps_p.symm.trans h
      simp only [h, Bool.false_or] at hps_v
      exact (hag.pstate h1).trans (pstateEq_eq hps_v).symm
    fpsr := fun h => by
      have h1 : b.fpsrPoison = false := hfp_p.symm.trans h
      simp only [h, Bool.false_or, beq_iff_eq] at hfp_v
      exact (hag.fpsr h1).trans hfp_v.symm
    fpcr := fun h => by
      have h1 : b.fpcrPoison = false := hfpc_p.symm.trans h
      simp only [h, Bool.false_or, beq_iff_eq] at hfpc_v
      exact (hag.fpcr h1).trans hfpc_v.symm
    gprs := fun i hi => by
      have hs := r32ZipAll4_get hgpr_b i
      unfold gprSlotEq at hs
      split at hs
      · rename_i hta htb
        rw [hta]; trivial
      · simp only [Bool.and_eq_true, beq_iff_eq] at hs
        rw [regTagEq_eq hs.1, hs.2]
        exact hag.gprs i hi
    vregs := fun i => by
      have hs := r32ZipAll4_get hvreg_b i
      unfold vregSlotEq at hs
      split at hs
      · rename_i hta htb
        rw [hta]; trivial
      · simp only [Bool.and_eq_true, beq_iff_eq] at hs
        rw [vregTagEq_eq hs.1, hs.2]
        exact hag.vregs i
    fs := hfs ▸ hag.fs
    brkStart := hag.brkStart.trans hbs.symm
    brk := hag.brk.trans hbk.symm
    physMemAvail := hag.physMemAvail.trans hph.symm
    trace := hag.trace.trans htr.symm
    sigActions := fun sig => by
      rw [hag.sigActions sig]; simp only [Arm64FastState.getSigAction, hsa]
    sigAltStack := hag.sigAltStack.trans hsas.symm
    sigMask := hag.sigMask.trans hsm.symm
    sigPending := hag.sigPending.trans hsp.symm
    sigInv := hag.sigInv
    userVa := hag.userVa
    mmapsWf := hmm ▸ hag.mmapsWf
    placementOk := hlo ▸ hhi ▸ hmm ▸ hag.placementOk
    mmapIdsLt := hmm ▸ hnm ▸ hag.mmapIdsLt
    nextMmapIdLe := hnm ▸ hag.nextMmapIdLe
    gprTagsIdsLt := fun i hi => by
      have hs := r32ZipAll4_get hgpr_b i
      unfold gprSlotEq at hs
      split at hs
      · rename_i hta _; rw [hta]; trivial
      · simp only [Bool.and_eq_true] at hs
        rw [regTagEq_eq hs.1, hnm]
        exact hag.gprTagsIdsLt i hi
    vregTagsIdsLt := fun i => by
      have hs := r32ZipAll4_get hvreg_b i
      unfold vregSlotEq at hs
      split at hs
      · rename_i hta _; rw [hta]
        exact ⟨fun _ _ => by simp [VRegTag.lo8, ByteTag.idsLt],
               fun _ _ => by simp [VRegTag.hi8, ByteTag.idsLt]⟩
      · simp only [Bool.and_eq_true] at hs
        rw [vregTagEq_eq hs.1, hnm]
        exact hag.vregTagsIdsLt i
    memTagsIdsLt := hmt ▸ hnm ▸ hag.memTagsIdsLt
    staticMem := hmem ▸ hmt ▸ hmm ▸ hag.staticMem
    mmapMem := hmem ▸ hmt ▸ hmm ▸ hag.mmapMem
    relDisjointStatic := hmem ▸ hmm ▸ hag.relDisjointStatic
    shadowMapped := hmem ▸ hmm ▸ hag.shadowMapped
    gapUnmapped := hlo ▸ hhi ▸ hmm ▸ hag.gapUnmapped
    shadowGapUnmapped := hmem ▸ hlo ▸ hhi ▸ hag.shadowGapUnmapped
    shadowFresh := hmem ▸ hnm ▸ hag.shadowFresh
    permSound := hmem ▸ hag.permSound
    noLazyFree := hmem ▸ hag.noLazyFree
    decCacheInv := hdc ▸ hag.decCacheInv
    brkBounds := hbs ▸ hbk ▸ hlo ▸ hag.brkBounds
    icacheSynced := hag.icacheSynced
    exclMonArch := hems ▸ hag.exclMonArch
    exclMonIdsLt := hems ▸ hnm ▸ hag.exclMonIdsLt
    cpuFeat := hcpu.symm ▸ hag.cpuFeat
    cpuExact := fun hex => (hag.cpuExact (hce.symm.trans hex)).trans hcpu.symm
    pendingMovprfx := hag.pendingMovprfx
    noStackBelowHi := hhi ▸ hmm ▸ hag.noStackBelowHi
  }

@[local simp] private theorem heavyProj_setReg64 (ps : Arm64PartialFastState) (r : Arm64.Reg)
    (v : BitVec 64) (t : RegTag) : heavyProj (ps.setReg64 r v t) = heavyProj ps := by
  cases r with
  | gpr idx =>
    cases h31 : (idx == 31#5) <;>
      simp [Arm64PartialFastState.setReg64, Arm64FastState.writeReg64, h31,
        heavyProj, RegTag.force_eq, forceR32_eq, forceBv64_eq]
  | sp => simp [Arm64PartialFastState.setReg64, Arm64FastState.withSp, heavyProj, forceBv64_eq]
  | xzr => rfl

@[local simp] private theorem heavyProj_setReg64Conc (ps : Arm64PartialFastState) (r : Arm64.Reg)
    (v : BitVec 64) : heavyProj (ps.setReg64Conc r v) = heavyProj ps := by
  simp [Arm64PartialFastState.setReg64Conc]

@[local simp] private theorem heavyProj_setReg32 (ps : Arm64PartialFastState) (r : Arm64.Reg)
    (v : BitVec 32) (t : RegTag) : heavyProj (ps.setReg32 r v t) = heavyProj ps := by
  simp [Arm64PartialFastState.setReg32]

@[local simp] private theorem heavyProj_setVReg (ps : Arm64PartialFastState) (v : BitVec 5)
    (x : BitVec 128) (t : VRegTag) : heavyProj (ps.setVReg v x t) = heavyProj ps := by
  simp [Arm64PartialFastState.setVReg, Arm64FastState.writeVReg, heavyProj,
    VRegTag.force_eq, forceR32_eq, forceBv128_eq]

@[local simp] private theorem heavyProj_setPState (ps : Arm64PartialFastState) (p : Arm64.PState) :
    heavyProj (ps.setPState p) = heavyProj ps := by
  simp [Arm64PartialFastState.setPState, Arm64FastState.withPState, heavyProj]

@[local simp] private theorem heavyProj_poisonPState (ps : Arm64PartialFastState) :
    heavyProj ps.poisonPState = heavyProj ps := rfl

@[local simp] private theorem heavyProj_setFpsr (ps : Arm64PartialFastState) (f : BitVec 32) :
    heavyProj (ps.setFpsr f) = heavyProj ps := by
  simp [Arm64PartialFastState.setFpsr, Arm64FastState.withFpsr, heavyProj]

@[local simp] private theorem heavyProj_poisonFpsr (ps : Arm64PartialFastState) :
    heavyProj ps.poisonFpsr = heavyProj ps := rfl

@[local simp] private theorem heavyProj_setFpcr (ps : Arm64PartialFastState) (f : BitVec 32) :
    heavyProj (ps.setFpcr f) = heavyProj ps := by
  simp [Arm64PartialFastState.setFpcr, Arm64FastState.withFpcr, heavyProj]

@[local simp] private theorem heavyProj_poisonFpcr (ps : Arm64PartialFastState) :
    heavyProj ps.poisonFpcr = heavyProj ps := rfl

@[local simp] private theorem heavyProj_setPc (ps : Arm64PartialFastState) (p : BitVec 64) :
    heavyProj (ps.setPc p) = heavyProj ps := by
  simp [Arm64PartialFastState.setPc, Arm64FastState.withPc, heavyProj, forceBv64_eq]

@[local simp] private theorem heavyProj_advancePc (ps : Arm64PartialFastState) :
    heavyProj ps.advancePc = heavyProj ps := by
  simp [Arm64PartialFastState.advancePc]

@[local simp] private theorem heavyProj_setSp (ps : Arm64PartialFastState) (s : BitVec 64) :
    heavyProj (ps.setSp s) = heavyProj ps := by
  simp [Arm64PartialFastState.setSp, Arm64FastState.withSp, heavyProj, forceBv64_eq]

@[local simp] private theorem heavyProj_setDit (ps : Arm64PartialFastState) (d : Bool) :
    heavyProj (ps.setDit d) = heavyProj ps := by
  simp [Arm64PartialFastState.setDit, Arm64FastState.withDit, heavyProj]

@[local simp] private theorem heavyProj_poisonDit (ps : Arm64PartialFastState) :
    heavyProj ps.poisonDit = heavyProj ps := rfl

@[local simp] private theorem heavyProj_setStatus (ps : Arm64PartialFastState)
    (st : AsmCore.ExecStatus) : heavyProj (ps.setStatus st) = heavyProj ps := by
  simp [Arm64PartialFastState.setStatus, Arm64FastState.withStatus, heavyProj]

@[local simp] private theorem heavyProj_setTpidrEl0 (ps : Arm64PartialFastState) (tp : BitVec 64) :
    heavyProj (setTpidrEl0 ps tp) = heavyProj ps := by
  simp [setTpidrEl0, heavyProj, forceBv64_eq]

@[local simp] private theorem heavyProj_ps_setTpidrEl0 (ps : Arm64PartialFastState)
    (tp : BitVec 64) : heavyProj (ps.setTpidrEl0 tp) = heavyProj ps := by
  simp [Arm64PartialFastState.setTpidrEl0, heavyProj, forceBv64_eq]

@[local simp] private theorem heavyProj_setRegByWidthConc (ps : Arm64PartialFastState)
    (w : Arm64.Width) (rd : Arm64.Reg) (val : BitVec 64) :
    heavyProj (setRegByWidthConc ps w rd val) = heavyProj ps := by
  cases w <;> simp [setRegByWidthConc]

@[local simp] private theorem heavyProj_applyOptPState (ps : Arm64PartialFastState)
    (opt : Option Arm64.PState) : heavyProj (applyOptPState ps opt) = heavyProj ps := by
  cases opt <;> simp [applyOptPState]

@[local simp] private theorem heavyProj_applyPartialWriteback (ps : Arm64PartialFastState)
    (wb : Option (Arm64.Reg × BitVec 64 × RegTag)) :
    heavyProj (applyPartialWriteback ps wb) = heavyProj ps := by
  cases wb with
  | none => rfl
  | some p =>
    rcases p with ⟨r, v, t⟩
    cases r <;> simp [applyPartialWriteback]

private theorem heavyProj_setRegByWidthChecked {ps ps' : Arm64PartialFastState} {w : Arm64.Width}
    {rd : Arm64.Reg} {val : BitVec 64} {tag : RegTag}
    (h : setRegByWidthChecked ps w rd val tag = some ps') :
    heavyProj ps' = heavyProj ps := by
  cases w <;> simp only [setRegByWidthChecked] at h <;> split at h
  · cases h
  · injection h with h'; subst h'; simp
  · cases h
  · injection h with h'; subst h'; simp

@[local simp] private theorem heavyProj_setRegByWidth (ps : Arm64PartialFastState)
    (r : Arm64.Reg) (val : BitVec 64) (tag : RegTag) (w : Arm64.Width) :
    heavyProj (setRegByWidth ps r val tag w) = heavyProj ps := by
  cases w <;> simp [setRegByWidth]

private theorem heavyProj_setRegChecked {ps ps' : Arm64PartialFastState} {w : Arm64.Width}
    {rd : Arm64.Reg} {val : BitVec 64} {tag : RegTag}
    (h : setRegChecked ps w rd val tag = some ps') :
    heavyProj ps' = heavyProj ps := by
  unfold setRegChecked at h
  split at h
  · cases h
  · injection h with h'; subst h'; simp

private theorem heavyProj_applyPureFootprint (ps : Arm64PartialFastState) (fp : PureFootprint)
    (s1' : Arm64.State) :
    heavyProj (applyPureFootprint ps fp s1') = heavyProj ps := by
  unfold applyPureFootprint
  let ps1 := applyPureFootprintGpr ps s1' fp.writeGpr
  have h1 : heavyProj ps1 = heavyProj ps := by
    dsimp only [ps1]; cases fp.writeGpr <;> simp [applyPureFootprintGpr]
  let ps2 := applyPureFootprintVreg ps1 s1' fp.writeVreg
  have h2 : heavyProj ps2 = heavyProj ps := by
    dsimp only [ps2]; cases fp.writeVreg <;> simp [applyPureFootprintVreg, h1]
  let ps3 := if fp.writeFlags then ps2.setPState (canonPState s1'.pstate) else ps2
  have h3 : heavyProj ps3 = heavyProj ps := by
    dsimp only [ps3]; cases fp.writeFlags <;> simp [h2]
  let ps4 := if fp.writeFpsr then
      if fp.orFpsrOnly && ps3.fpsrPoison then ps3.poisonFpsr else ps3.setFpsr s1'.fpsr
    else ps3
  have h4 : heavyProj ps4 = heavyProj ps := by
    dsimp only [ps4]
    cases fp.writeFpsr
    · exact h3
    · by_cases hb : (fp.orFpsrOnly && ps3.fpsrPoison) = true <;> simp [hb, h3]
  let ps4b := if fp.writeFpcr then ps4.setFpcr s1'.fpcr else ps4
  have h4b : heavyProj ps4b = heavyProj ps := by
    dsimp only [ps4b]; cases fp.writeFpcr <;> simp [h4]
  let ps5 := if fp.writeTpidr then ps4b.setTpidrEl0 s1'.tpidrEl0 else ps4b
  have h5 : heavyProj ps5 = heavyProj ps := by
    dsimp only [ps5]; cases fp.writeTpidr <;> simp [h4b]
  let ps6 := if fp.writeDit then ps5.setDit s1'.dit else ps5
  have h6 : heavyProj ps6 = heavyProj ps := by
    dsimp only [ps6]; cases fp.writeDit <;> simp [h5]
  change heavyProj ((ps6.setPc s1'.pc).setStatus s1'.status) = heavyProj ps
  simp [h6]

private theorem heavyProj_ite_opt {c : Prop} [Decidable c] {a b : Option Arm64PartialFastState}
    {ps ps' : Arm64PartialFastState}
    (ha : a = some ps' → heavyProj ps' = heavyProj ps)
    (hb : b = some ps' → heavyProj ps' = heavyProj ps)
    (h : (if c then a else b) = some ps') : heavyProj ps' = heavyProj ps := by
  split at h
  · exact ha h
  · exact hb h

private theorem heavyProj_regTagCases {t : RegTag}
    {fConc fUnk : Option Arm64PartialFastState}
    {fRel fNeg : Nat → BitVec 64 → Option Arm64PartialFastState}
    {fBytes : ByteTag8 → Option Arm64PartialFastState}
    {ps ps' : Arm64PartialFastState}
    (hc : fConc = some ps' → heavyProj ps' = heavyProj ps)
    (hu : fUnk = some ps' → heavyProj ps' = heavyProj ps)
    (hr : ∀ id off, fRel id off = some ps' → heavyProj ps' = heavyProj ps)
    (hn : ∀ id off, fNeg id off = some ps' → heavyProj ps' = heavyProj ps)
    (hb : ∀ bt, fBytes bt = some ps' → heavyProj ps' = heavyProj ps)
    (h : RegTag.casesOn (motive := fun _ => Option Arm64PartialFastState)
      t fConc fUnk fRel fNeg fBytes = some ps') :
    heavyProj ps' = heavyProj ps := by
  cases t with
  | conc => exact hc h
  | unknown => exact hu h
  | relPtr id off => exact hr id off h
  | negRelPtr id off => exact hn id off h
  | bytes bt => exact hb bt h

private theorem heavyProj_vregTagCases {t : VRegTag}
    {fConc fUnk fHi : Option Arm64PartialFastState}
    {fBytes : ByteTag8 → ByteTag8 → Option Arm64PartialFastState}
    {ps ps' : Arm64PartialFastState}
    (hc : fConc = some ps' → heavyProj ps' = heavyProj ps)
    (hu : fUnk = some ps' → heavyProj ps' = heavyProj ps)
    (hh : fHi = some ps' → heavyProj ps' = heavyProj ps)
    (hb : ∀ lo hi, fBytes lo hi = some ps' → heavyProj ps' = heavyProj ps)
    (h : VRegTag.casesOn (motive := fun _ => Option Arm64PartialFastState)
      t fConc fUnk fHi fBytes = some ps') :
    heavyProj ps' = heavyProj ps := by
  cases t with
  | conc => exact hc h
  | unknown => exact hu h
  | hiUnknown => exact hh h
  | bytes lo hi => exact hb lo hi h

private theorem heavyProj_optCases {α : Type} {o : Option α}
    {fNone : Option Arm64PartialFastState}
    {fSome : α → Option Arm64PartialFastState}
    {ps ps' : Arm64PartialFastState}
    (hn : fNone = some ps' → heavyProj ps' = heavyProj ps)
    (hs : ∀ x, fSome x = some ps' → heavyProj ps' = heavyProj ps)
    (h : Option.casesOn (motive := fun _ => Option Arm64PartialFastState) o fNone fSome = some ps') :
    heavyProj ps' = heavyProj ps := by
  cases o with
  | none => exact hn h
  | some x => exact hs x h

private theorem heavyProj_optCases_setRegByWidthChecked {ps ps' : Arm64PartialFastState}
    {w : Arm64.Width} {rd : Arm64.Reg} {val : BitVec 64} {tag : RegTag}
    {f : Arm64PartialFastState → Arm64PartialFastState}
    (hf : ∀ x, heavyProj (f x) = heavyProj x)
    (h : Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      (setRegByWidthChecked ps w rd val tag) none (fun ps1 => some (f ps1)) = some ps') :
    heavyProj ps' = heavyProj ps := by
  cases hchk : setRegByWidthChecked ps w rd val tag with
  | none => rw [hchk] at h; cases h
  | some ps1 =>
    rw [hchk] at h; injection h with h'; subst h'
    exact (hf ps1).trans (heavyProj_setRegByWidthChecked hchk)

private theorem heavyProj_ite_eq {c : Prop} [Decidable c] (a b : Arm64PartialFastState) :
    heavyProj (if c then a else b) = if c then heavyProj a else heavyProj b := by
  split <;> rfl

local macro "simp_heavy" : tactic =>
  `(tactic| simp only [heavyProj_ite_eq, heavyProj_setReg64, heavyProj_setReg64Conc,
    heavyProj_setReg32, heavyProj_setVReg, heavyProj_setPState, heavyProj_poisonPState,
    heavyProj_setFpsr, heavyProj_poisonFpsr, heavyProj_setFpcr, heavyProj_poisonFpcr,
    heavyProj_setPc, heavyProj_advancePc,
    heavyProj_setSp, heavyProj_setDit, heavyProj_poisonDit, heavyProj_setStatus,
    heavyProj_setTpidrEl0, heavyProj_ps_setTpidrEl0, heavyProj_setRegByWidthConc,
    heavyProj_setRegByWidth, heavyProj_applyOptPState, heavyProj_applyPartialWriteback,
    ite_self])

private theorem heavyProj_cond_opt {b : Bool} {a c : Option Arm64PartialFastState}
    {ps ps' : Arm64PartialFastState}
    (ha : a = some ps' → heavyProj ps' = heavyProj ps)
    (hc : c = some ps' → heavyProj ps' = heavyProj ps)
    (h : cond b a c = some ps') : heavyProj ps' = heavyProj ps := by
  cases b
  · exact hc h
  · exact ha h

private theorem heavyProj_optCases_setRegChecked {ps ps' : Arm64PartialFastState}
    {w : Arm64.Width} {rd : Arm64.Reg} {val : BitVec 64} {tag : RegTag}
    {f : Arm64PartialFastState → Option Arm64PartialFastState}
    (hf : ∀ x, f x = some ps' → heavyProj ps' = heavyProj x)
    (h : Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
      (setRegChecked ps w rd val tag) none f = some ps') :
    heavyProj ps' = heavyProj ps := by
  cases hchk : setRegChecked ps w rd val tag with
  | none => rw [hchk] at h; cases h
  | some ps1 =>
    rw [hchk] at h
    exact (hf ps1 h).trans (heavyProj_setRegChecked hchk)

private theorem heavyProj_widthCases {w : Arm64.Width}
    {f32 f64 : Option Arm64PartialFastState} {ps ps' : Arm64PartialFastState}
    (h32 : f32 = some ps' → heavyProj ps' = heavyProj ps)
    (h64 : f64 = some ps' → heavyProj ps' = heavyProj ps)
    (h : widthCases f32 f64 w = some ps') : heavyProj ps' = heavyProj ps := by
  cases w
  · exact h32 h
  · exact h64 h

private theorem heavyProj_optOrElse {a b : Option Arm64PartialFastState}
    {ps ps' : Arm64PartialFastState}
    (ha : a = some ps' → heavyProj ps' = heavyProj ps)
    (hb : b = some ps' → heavyProj ps' = heavyProj ps)
    (h : Option.casesOn (motive := fun _ => Option Arm64PartialFastState) a b some = some ps') :
    heavyProj ps' = heavyProj ps := by
  cases ha' : a with
  | none => rw [ha'] at h; exact hb h
  | some x =>
    rw [ha'] at h; injection h with h'; subst h'
    exact ha ha'

private theorem heavyProj_of_none {ps ps' : Arm64PartialFastState}
    (h : (none : Option Arm64PartialFastState) = some ps') :
    heavyProj ps' = heavyProj ps := by
  cases h

private theorem heavyProj_of_some {a ps ps' : Arm64PartialFastState}
    (ha : heavyProj a = heavyProj ps) (h : some a = some ps') :
    heavyProj ps' = heavyProj ps := by
  injection h with h'; subst h'; exact ha

local macro "solve_heavy " h:ident : tactic =>
  `(tactic|
    repeat (first
      | (exact heavyProj_of_none $h)
      | (exact heavyProj_of_some (by simp_heavy) $h)
      | (rw [forceBv64_eq] at $h:ident)
      | (rw [forceBv128_eq] at $h:ident)
      | (rw [forceBool_eq] at $h:ident)
      | (exact heavyProj_optCases_setRegByWidthChecked (fun _ => by simp_heavy) $h)
      | (refine heavyProj_optOrElse (fun $h => ?_) (fun $h => ?_) $h)
      | (refine heavyProj_optCases_setRegChecked (fun _ $h => ?_) $h)
      | (refine heavyProj_widthCases (fun $h => ?_) (fun $h => ?_) $h)
      | (refine heavyProj_ite_opt (fun $h => ?_) (fun $h => ?_) $h)
      | (refine heavyProj_regTagCases (fun $h => ?_) (fun $h => ?_) (fun _ _ $h => ?_) (fun _ _ $h => ?_) (fun _ $h => ?_) $h)
      | (refine heavyProj_vregTagCases (fun $h => ?_) (fun $h => ?_) (fun $h => ?_) (fun _ _ $h => ?_) $h)
      | (refine heavyProj_optCases (fun $h => ?_) (fun _ $h => ?_) $h)
      | (refine heavyProj_cond_opt (fun $h => ?_) (fun $h => ?_) $h)))

private theorem heavyProj_addSubCore {ps ps' : Arm64PartialFastState} {w : Arm64.Width}
    {op : Arm64.AddSubOp} {rd : Arm64.Reg} {v1 v2 : BitVec 64} {t1 t2 : RegTag} {sameSrc : Bool}
    (h : evalAddSubCore ps w op rd v1 t1 v2 t2 sameSrc = some ps') :
    heavyProj ps' = heavyProj ps := by
  unfold evalAddSubCore at h
  dsimp only [evalAddSubRelPtr64, evalAddSubRelPtr64Add, evalAddSubRelPtr64Sub] at h
  cases op <;> solve_heavy h

private theorem heavyProj_logicalCore {ps ps' : Arm64PartialFastState} {w : Arm64.Width}
    {op : Arm64.LogicalOp} {rd : Arm64.Reg} {v1 v2 : BitVec 64} {t1 t2 : RegTag} {sameSrc : Bool}
    (h : evalLogicalCore ps w op rd v1 t1 v2 t2 sameSrc = some ps') :
    heavyProj ps' = heavyProj ps := by
  unfold evalLogicalCore at h
  dsimp only [evalLogicalRelPtr64, evalLogicalRelPtrMask64, evalLogicalByteWise] at h
  solve_heavy h

private theorem evalHotAluPartial_heavyProj {ps ps' : Arm64PartialFastState} {inst : Arm64.Instr}
    (hpres : instPreservesExclMon inst = true)
    (h : evalHotAluPartial ps inst = some ps') : heavyProj ps' = heavyProj ps := by
  cases inst with
  | adr page rd offset =>
    dsimp only [evalHotAluPartial, evalAdrPartial] at h; solve_heavy h
  | moveWide w op rd imm16 hw =>
    dsimp only [evalHotAluPartial, evalMoveWidePartial] at h
    cases op <;> solve_heavy h
  | addSubImm => exact heavyProj_addSubCore h
  | addSubShift => exact heavyProj_addSubCore h
  | addSubExt => exact heavyProj_addSubCore h
  | logicalImm => exact heavyProj_logicalCore h
  | logicalShift w op rd rn rm shift amount =>
    dsimp only [evalHotAluPartial, evalLogicalShiftPartial] at h
    repeat (first
      | (exact heavyProj_logicalCore h)
      | (cases h; done)
      | (rw [forceBv64_eq] at h)
      | (injection h with h'; subst h'; simp_heavy; done)
      | (exact heavyProj_optCases_setRegByWidthChecked (fun _ => by simp_heavy) h)
      | (refine heavyProj_optOrElse (fun h => ?_) (fun h => ?_) h)
      | (refine heavyProj_widthCases (fun h => ?_) (fun h => ?_) h)
      | (refine heavyProj_ite_opt (fun h => ?_) (fun h => ?_) h)
      | (refine heavyProj_regTagCases (fun h => ?_) (fun h => ?_) (fun _ _ h => ?_) (fun _ _ h => ?_) (fun _ h => ?_) h)
      | (refine heavyProj_optCases (fun h => ?_) (fun _ h => ?_) h)
      | (refine heavyProj_cond_opt (fun h => ?_) (fun h => ?_) h))
  | bitfield w op rd rn immr imms =>
    dsimp only [evalHotAluPartial, evalBitfieldPartial] at h; solve_heavy h
  | condCompareReg w isSub rn rm nzcv cond =>
    dsimp only [evalHotAluPartial, evalCondCompareRegPartial] at h; solve_heavy h
  | condCompareImm w isSub rn imm5 nzcv cond =>
    dsimp only [evalHotAluPartial, evalCondCompareImmPartial] at h; solve_heavy h
  | condSelect w op rd rn rm cond =>
    dsimp only [evalHotAluPartial, evalCondSelectPartial] at h; solve_heavy h
  | dataProc3 w op rd rn rm ra =>
    dsimp only [evalHotAluPartial, evalDataProc3Partial, evalDataProc3MaddSub64] at h
    cases op <;> solve_heavy h
  | fmovGprVec sf ftype rmode opcode rn rd =>
    dsimp only [evalHotAluPartial, evalFmovGprVecPartial] at h; solve_heavy h
  | simdInsDup q op imm5 imm4 rn rd =>
    dsimp only [evalHotAluPartial, evalSimdInsDupPartial] at h; solve_heavy h
  | b offset | bl offset | bCond _ _ | br _ | blr _ | ret _ | nop | hint _ | msrDitImm _ =>
    dsimp only [evalHotAluPartial] at h; solve_heavy h
  | barrier _ _ => cases hpres
  | cbz w isNonZero rt offset =>
    dsimp only [evalHotAluPartial, evalCbzPartial] at h; solve_heavy h
  | tbz _ isNonZero rt bitPos offset =>
    dsimp only [evalHotAluPartial, evalTbzPartial] at h; solve_heavy h
  | sysReg isRead sysreg rt =>
    dsimp only [evalHotAluPartial, evalSysRegPartial] at h; solve_heavy h
  | _ => cases h

private theorem evalHotMemReadOnly_heavyProj {ps ps' : Arm64PartialFastState} {inst : Arm64.Instr}
    (hro : isReadOnlyHotMemInst inst = true)
    (h : evalHotMemPartial ps inst = some ps') : heavyProj ps' = heavyProj ps := by
  cases inst with
  | ldr w sz signed rt addr =>
    unfold evalHotMemPartial evalLdrPartial at h
    split at h
    · cases h
    · cases h1 : resolveAddrMode ps sz.bytes addr with
      | none => rw [h1] at h; cases h
      | some p =>
        rw [h1] at h; dsimp only at h
        cases h2 : readMemSizedPartial ps p.1 signed sz with
        | none => rw [h2] at h; cases h
        | some q =>
          rw [h2] at h; dsimp only at h
          cases h3 : setRegChecked (applyPartialWriteback ps p.2) w rt q.1 q.2 with
          | none => rw [h3] at h; cases h
          | some ps2 =>
            rw [h3] at h; injection h with h'; subst h'
            calc heavyProj ps2.advancePc = heavyProj ps2 := heavyProj_advancePc _
              _ = heavyProj (applyPartialWriteback ps p.2) := heavyProj_setRegChecked h3
              _ = heavyProj ps := heavyProj_applyPartialWriteback ps p.2
  | ldrLit w signed rt offset =>
    unfold evalHotMemPartial evalLdrLitPartial at h
    dsimp only at h
    cases h1 : ps.resolvePtr (ps.fs.pc + offset) .conc
        (if signed then Arm64.MemWidth.W32 else widthToMemWidth w).bytes with
    | none => rw [h1] at h; cases h
    | some ra =>
      rw [h1] at h; dsimp only at h
      cases h2 : readMemSizedPartial ps ra signed
          (if signed then Arm64.MemWidth.W32 else widthToMemWidth w) with
      | none => rw [h2] at h; cases h
      | some q =>
        rw [h2] at h; dsimp only at h
        cases h3 : setRegChecked ps w rt q.1 q.2 with
        | none => rw [h3] at h; cases h
        | some ps1 =>
          rw [h3] at h; injection h with h'; subst h'
          exact (heavyProj_advancePc ps1).trans (heavyProj_setRegChecked h3)
  | ldp w signed rt1 rt2 addr | ldnp sz rn rt1 rt2 offset =>
    all_goals
      dsimp only [evalHotMemPartial, evalLdpPartial] at h
      refine heavyProj_ite_opt (fun h => by cases h) (fun h => ?_) h
      refine heavyProj_optCases (fun h => by cases h) (fun p h => ?_) h
      refine heavyProj_optCases (fun h => by cases h) (fun q1 h => ?_) h
      refine heavyProj_optCases (fun h => by cases h) (fun q2 h => ?_) h
      refine (heavyProj_optCases_setRegChecked (fun ps2 h => ?_) h).trans
        (heavyProj_applyPartialWriteback ps p.2)
      refine heavyProj_optCases_setRegChecked (fun ps3 h => ?_) h
      injection h with h'; subst h'; simp_heavy
  | prfm _ _ | prfmLit _ _ =>
    unfold evalHotMemPartial at h; injection h with h'; subst h'; simp
  | ldrSimd sz vt addr =>
    unfold evalHotMemPartial evalLdrSimdPartial at h
    split at h
    · cases h
    · cases h1 : resolveAddrMode ps sz.bytes addr with
      | none => rw [h1] at h; cases h
      | some p =>
        rw [h1] at h; dsimp only at h
        cases h2 : readMemSimdPartial ps p.1 sz with
        | none => rw [h2] at h; cases h
        | some q =>
          rw [h2] at h; injection h with h'; subst h'; simp
  | ldrSimdLit sz vt offset =>
    unfold evalHotMemPartial evalLdrSimdLitPartial at h
    cases h1 : ps.resolvePtr (ps.fs.pc + offset) .conc sz.bytes with
    | none => rw [h1] at h; cases h
    | some ra =>
      rw [h1] at h; dsimp only at h
      cases h2 : readMemSimdPartial ps ra sz with
      | none => rw [h2] at h; cases h
      | some q =>
        rw [h2] at h; injection h with h'; subst h'; simp
  | ldpSimd sz vt1 vt2 addr | ldnpSimd sz vt1 vt2 rn offset =>
    all_goals
      unfold evalHotMemPartial evalLdpSimdPartial at h
      dsimp only at h
      split at h
      · cases h
      · cases h1 : resolveAddrMode ps (sz.bytes + sz.bytes) _ with
        | none => rw [h1] at h; cases h
        | some p =>
          rw [h1] at h; dsimp only at h
          cases h2 : readMemSimdPartial ps p.1 sz with
          | none => rw [h2] at h; cases h
          | some q1 =>
            rw [h2] at h; dsimp only at h
            cases h3 : readMemSimdPartial ps (shiftResolvedAddr sz.bytes p.1) sz with
            | none => rw [h3] at h; cases h
            | some q2 =>
              rw [h3] at h; injection h with h'; subst h'; simp_heavy
  | _ => cases hro

private theorem evalSimdBytePartial_heavyProj {ps ps' : Arm64PartialFastState} {inst : Arm64.Instr}
    (h : evalSimdBytePartial ps inst = some ps') : heavyProj ps' = heavyProj ps := by
  cases inst with
  | simdInsDup q op imm5 imm4 rn rd =>
    dsimp only [evalSimdBytePartial, evalSimdInsDupFallback] at h; solve_heavy h
  | simdExt q rm imm4 rn rd =>
    dsimp only [evalSimdBytePartial, evalSimdExtFallback] at h; solve_heavy h
  | simdThreeSame q u size rm opcode rn rd =>
    dsimp only [evalSimdBytePartial, evalSimdThreeSameFallback] at h; solve_heavy h
  | simdDupScalar imm5 rn rd =>
    dsimp only [evalSimdBytePartial, evalSimdDupScalarFallback] at h; solve_heavy h
  | fpDataProc1 ftype opcode rn rd =>
    dsimp only [evalSimdBytePartial, evalFpDataProc1MovFallback] at h; solve_heavy h
  | _ => cases h

private theorem evalPureFallbackPartial_heavyProj {ps ps' : Arm64PartialFastState}
    {inst : Arm64.Instr}
    (h : evalPureFallbackPartial ps inst = some ps') : heavyProj ps' = heavyProj ps := by
  unfold evalPureFallbackPartial at h
  cases h1 : evalSimdBytePartial ps inst with
  | some ps1 =>
    rw [h1] at h; injection h with h'; subst h'
    exact evalSimdBytePartial_heavyProj h1
  | none =>
    rw [h1] at h; dsimp only [optOrElse] at h
    unfold evalPureFallbackWithFootprint at h
    cases hfp : pureFootprint ps.fs.cpu inst with
    | none => rw [hfp] at h; cases h
    | some fp =>
      rw [hfp] at h; dsimp only at h
      split at h
      · injection h with h'; subst h'
        exact heavyProj_applyPureFootprint ps fp _
      · cases h

private theorem evalReadOnlyPartial_heavyProj {ps ps' : Arm64PartialFastState}
    {inst : Arm64.Instr}
    (h : evalReadOnlyPartial ps inst = some ps') : heavyProj ps' = heavyProj ps := by
  unfold evalReadOnlyPartial at h
  by_cases hpres : instPreservesExclMon inst = true
  · simp only [hpres, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases h1 : evalHotAluPartial ps inst with
    | some ps1 =>
      rw [h1] at h; injection h with h'; subst h'
      exact evalHotAluPartial_heavyProj hpres h1
    | none =>
      rw [h1] at h; dsimp only [optOrElse] at h
      by_cases hro : isReadOnlyHotMemInst inst = true
      · simp only [hro, ↓reduceIte] at h
        cases h2 : evalHotMemPartial ps inst with
        | some ps2 =>
          rw [h2] at h; injection h with h'; subst h'
          exact evalHotMemReadOnly_heavyProj hro h2
        | none =>
          rw [h2] at h; dsimp only [optOrElse] at h
          exact evalPureFallbackPartial_heavyProj h
      · have hro_f : isReadOnlyHotMemInst inst = false := Bool.eq_false_iff.mpr hro
        simp only [hro_f, Bool.false_eq_true, ↓reduceIte] at h
        exact evalPureFallbackPartial_heavyProj h
  · have hpres_f : instPreservesExclMon inst = false := Bool.eq_false_iff.mpr hpres
    simp only [hpres_f, Bool.not_false, ↓reduceIte] at h
    cases h

private theorem evalReadOnlyPartial_guarded_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State} {inst : Arm64.Instr}
    (hag : ps.Agrees ρ s)
    (hstep : evalReadOnlyPartial ps inst = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure inst s) ∧
    s.mem.KeepsFrozen (Arm64.execInstPure inst s).mem ∧
    inst ≠ .system false 0#16 ∧
    instPreservesExclMon inst = true ∧
    heavyProj ps' = heavyProj ps ∧
    Arm64.execInst inst s = .det (Arm64.execInstPure inst s) ∧
    (GuardedStaticMapped ps →
      GuardedStaticMapped ps' ∧
      GuardedPreserved ps.guardedStatic s.mem (Arm64.execInstPure inst s).mem) := by
  have hhp := evalReadOnlyPartial_heavyProj hstep
  unfold evalReadOnlyPartial at hstep
  by_cases hpres : instPreservesExclMon inst = true
  · simp only [hpres, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
    cases h1 : evalHotAluPartial ps inst with
    | some ps1 =>
      rw [h1] at hstep; injection hstep with h'; subst h'
      obtain ⟨ha, hk, hne, _, hg⟩ := evalHotAluPartial_guarded_sound hag h1
      exact ⟨ha, hk, hne, hpres, hhp, evalHotAluPartial_execInst_eq_det hag h1, hg⟩
    | none =>
      rw [h1] at hstep; dsimp only [optOrElse] at hstep
      by_cases hro : isReadOnlyHotMemInst inst = true
      · simp only [hro, ↓reduceIte] at hstep
        cases h2 : evalHotMemPartial ps inst with
        | some ps2 =>
          rw [h2] at hstep; injection hstep with h'; subst h'
          obtain ⟨ha, hk, hne, _, hg⟩ := evalHotMemPartial_guarded_sound hag h2
          exact ⟨ha, hk, hne, hpres, hhp, evalHotMemPartial_execInst_eq_det hag h2, hg⟩
        | none =>
          rw [h2] at hstep; dsimp only [optOrElse] at hstep
          obtain ⟨ha, hk, hne, _, hg⟩ := evalPureFallbackPartial_guarded_sound hag hstep
          have hdet := evalFallbackPartial_execInst_eq_det hag (by unfold evalFallbackPartial; rw [hstep]; rfl)
          exact ⟨ha, hk, hne, hpres, hhp, hdet, hg⟩
      · have hro_f : isReadOnlyHotMemInst inst = false := Bool.eq_false_iff.mpr hro
        simp only [hro_f, Bool.false_eq_true, ↓reduceIte] at hstep
        obtain ⟨ha, hk, hne, _, hg⟩ := evalPureFallbackPartial_guarded_sound hag hstep
        have hdet := evalFallbackPartial_execInst_eq_det hag (by unfold evalFallbackPartial; rw [hstep]; rfl)
        exact ⟨ha, hk, hne, hpres, hhp, hdet, hg⟩
  · have hpres_f : instPreservesExclMon inst = false := Bool.eq_false_iff.mpr hpres
    simp only [hpres_f, Bool.not_false, ↓reduceIte] at hstep
    cases hstep

private theorem stepReadOnlyPartial_heavyProj {ps ps' : Arm64PartialFastState}
    (h : stepReadOnlyPartial ps = some ps') : heavyProj ps' = heavyProj ps := by
  unfold stepReadOnlyPartial at h
  cases hst : ps.fs.status with
  | Running =>
    rw [hst] at h; dsimp only at h
    split at h
    · cases h
    · cases hfd : fetchDiamondInstr? ps ps.fs.pc with
      | none => rw [hfd] at h; cases h
      | some inst =>
        rw [hfd] at h; dsimp only [optBind] at h
        exact evalReadOnlyPartial_heavyProj h
  | _ => rw [hst] at h; cases h

private theorem stepReadOnlyPartialCt_heavyProj {ps ps' : Arm64PartialFastState}
    (h : stepReadOnlyPartialCt ps = some ps') : heavyProj ps' = heavyProj ps := by
  unfold stepReadOnlyPartialCt at h
  cases hst : ps.fs.status with
  | Running =>
    rw [hst] at h; dsimp only at h
    split at h
    · cases h
    · cases hfd : fetchDiamondInstr? ps ps.fs.pc with
      | none => rw [hfd] at h; cases h
      | some inst =>
        rw [hfd] at h; dsimp only [optBind] at h
        split at h
        · exact evalReadOnlyPartial_heavyProj h
        · cases h
  | _ => rw [hst] at h; cases h

private theorem stepReadOnlyPartial_guarded_mon_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {mon : Bool} {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hstep : stepReadOnlyPartial ps = some ps') :
    Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
      (fun mon' s' _ => mon' = mon ∧ ps'.Agrees ρ s' ∧ s.mem.KeepsFrozen s'.mem ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) mon s tr := by
  unfold stepReadOnlyPartial at hstep
  cases hst : ps.fs.status with
  | Running =>
    rw [hst] at hstep; dsimp only at hstep
    by_cases hpc : ((ps.fs.pc.toNat &&& 3) == 0 &&
        decide (ps.fs.pc.toNat + 4 ≤ Arm64.USER_VA_LIMIT)) = true
    · simp only [hpc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpc
      rcases hpc with ⟨hmod_b, hlim⟩
      have hmod : ps.fs.pc.toNat % 4 = 0 := by
        rwa [Nat.and_two_pow_sub_one_eq_mod ps.fs.pc.toNat 2] at hmod_b
      cases hfd : fetchDiamondInstr? ps ps.fs.pc with
      | none => rw [hfd] at hstep; cases hstep
      | some inst =>
        rw [hfd] at hstep; dsimp only [optBind] at hstep
        have hfetch : Arm64.Program.pureMem.fetchMem s.mem s.pc = some inst := by
          rw [hag.pc]; exact fetchDiamondInstr?_sound hag hmod hlim hfd
        obtain ⟨hag', hkf, hne, hpres, _, hdet, hg⟩ := evalReadOnlyPartial_guarded_sound hag hstep
        have hrun : s.status = .Running := hag.status.trans hst
        have hfetchS : Arm64.Program.pureMem.fetchState s = some inst :=
          (hag.fetchState_eq_fetchMem Arm64.Program.pureMem).trans hfetch
        refine Arm64.Process.MonStepReachesTrace.step hrun
          (arm64ExclMonReady_of_preserves hfetchS hpres)
          ⟨Arm64.execInstPure inst s, Arm64.Step.exec hrun hfetchS hne (by rw [hdet]; rfl)⟩
          fun s' hs' => ?_
        rw [step_det_of_non_svc hfetchS hne hdet hs', arm64ExclMonNext_of_preserves hfetchS hpres]
        exact Arm64.Process.MonStepReachesTrace.here ⟨rfl, hag', hkf, hg⟩
    · simp only [hpc, Bool.not_false, ↓reduceIte] at hstep; cases hstep
  | _ => rw [hst] at hstep; cases hstep

private theorem stepReadOnlyPartialCt_guarded_mon_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {mon : Bool} {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hct_tr : (AsmCore.ctTrace? tr).isSome = true)
    (hstep : stepReadOnlyPartialCt ps = some ps') :
    Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
      (fun mon' s' tr' => mon' = mon ∧ ps'.Agrees ρ s' ∧ s.mem.KeepsFrozen s'.mem ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) ∧
        (AsmCore.ctTrace? tr').isSome = true) mon s tr := by
  unfold stepReadOnlyPartialCt at hstep
  cases hst : ps.fs.status with
  | Running =>
    rw [hst] at hstep; dsimp only at hstep
    by_cases hpc : ((ps.fs.pc.toNat &&& 3) == 0 &&
        decide (ps.fs.pc.toNat + 4 ≤ Arm64.USER_VA_LIMIT)) = true
    · simp only [hpc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpc
      rcases hpc with ⟨hmod_b, hlim⟩
      have hmod : ps.fs.pc.toNat % 4 = 0 := by
        rwa [Nat.and_two_pow_sub_one_eq_mod ps.fs.pc.toNat 2] at hmod_b
      cases hfd : fetchDiamondInstr? ps ps.fs.pc with
      | none => rw [hfd] at hstep; cases hstep
      | some inst =>
        rw [hfd] at hstep; dsimp only [optBind] at hstep
        by_cases hnvt : instIsNoVarTime inst = true
        · simp only [hnvt, ↓reduceIte] at hstep
          have hfetch : Arm64.Program.pureMem.fetchMem s.mem s.pc = some inst := by
            rw [hag.pc]; exact fetchDiamondInstr?_sound hag hmod hlim hfd
          obtain ⟨hag', hkf, _, hpres, _, hdet, hg⟩ := evalReadOnlyPartial_guarded_sound hag hstep
          have hrun : s.status = .Running := hag.status.trans hst
          exact stepReachesTrace_pure_step hrun hag.icacheSynced hfetch hnvt hct_tr
            (fun tr' hct' => Arm64.Process.MonStepReachesTrace.here ⟨rfl, hag', hkf, hg, hct'⟩)
            hpres hdet
        · have hnvt_f : instIsNoVarTime inst = false := Bool.eq_false_iff.mpr hnvt
          simp only [hnvt_f, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
    · simp only [hpc, Bool.not_false, ↓reduceIte] at hstep; cases hstep
  | _ => rw [hst] at hstep; cases hstep

private theorem guardedStaticMapped_of_heavyProj {a b : Arm64PartialFastState}
    (hh : heavyProj a = heavyProj b) (hgm : GuardedStaticMapped b) :
    GuardedStaticMapped a :=
  guardedStaticMapped_of_same_perm
    (congrArg HeavyProjection.guardedStatic hh)
    (fun _ _ hm => by
      have hmem : a.fs.mem = b.fs.mem := congrArg HeavyProjection.mem hh
      rw [hmem]; exact hm)
    hgm

private theorem tryJoinLoop_guarded_mon_sound
    (stepRO : Arm64PartialFastState → Option Arm64PartialFastState)
    (hheavy : ∀ a a', stepRO a = some a' → heavyProj a' = heavyProj a)
    (hstep : ∀ ρ a a' mon s tr, a.Agrees ρ s → stepRO a = some a' →
      Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
        (fun mon' s' _ => mon' = mon ∧ a'.Agrees ρ s' ∧ s.mem.KeepsFrozen s'.mem ∧
          (GuardedStaticMapped a →
            GuardedStaticMapped a' ∧ GuardedPreserved a.guardedStatic s.mem s'.mem)) mon s tr) :
    ∀ fuel ps0 ps1 psOut,
      heavyProj ps0 = heavyProj ps1 →
      tryJoinLoop stepRO fuel ps0 ps1 = some psOut →
      heavyProj psOut = heavyProj ps0 ∧
      (∀ ρ mon s tr, (ps0.Agrees ρ s ∨ ps1.Agrees ρ s) →
        Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
          (fun mon' s' _ => mon' = mon ∧ psOut.Agrees ρ s' ∧ s.mem.KeepsFrozen s'.mem ∧
            (GuardedStaticMapped ps0 →
              GuardedStaticMapped psOut ∧ GuardedPreserved ps0.guardedStatic s.mem s'.mem))
          mon s tr)
  | fuel, ps0, ps1, psOut, hh, hjoin => by
    unfold tryJoinLoop at hjoin
    by_cases heq : (ps0.fs.pc == ps1.fs.pc && partialStateEqNoMem ps0 ps1) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at hjoin
      subst hjoin
      simp only [Bool.and_eq_true] at heq
      refine ⟨rfl, fun ρ mon s tr hor => Arm64.Process.MonStepReachesTrace.here ?_⟩
      rcases hor with h0 | h1
      · exact ⟨rfl, h0, keepsFrozen_refl s.mem, fun hgm => ⟨hgm, GuardedPreserved.refl _ _⟩⟩
      · exact ⟨rfl, agrees_of_heavyProj_eqNoMem hh heq.2 h1, keepsFrozen_refl s.mem,
          fun hgm => ⟨hgm, GuardedPreserved.refl _ _⟩⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hjoin
      cases fuel with
      | zero => cases hjoin
      | succ fuel' =>
        dsimp only at hjoin
        by_cases hle : ps0.fs.pc.toNat ≤ ps1.fs.pc.toNat
        · simp only [hle, ↓reduceIte] at hjoin
          cases hs0 : stepRO ps0 with
          | none => rw [hs0] at hjoin; cases hjoin
          | some ps0' =>
            rw [hs0] at hjoin; dsimp only [optBind] at hjoin
            have hh0 := hheavy ps0 ps0' hs0
            obtain ⟨hhOut, hreach⟩ :=
              tryJoinLoop_guarded_mon_sound stepRO hheavy hstep fuel' ps0' ps1 psOut
                (hh0.trans hh) hjoin
            refine ⟨hhOut.trans hh0, fun ρ mon s tr hor => ?_⟩
            have hgs0 : ps0'.guardedStatic = ps0.guardedStatic :=
              congrArg HeavyProjection.guardedStatic hh0
            rcases hor with h0 | h1
            · refine monStepReachesTrace_bind (hstep ρ ps0 ps0' mon s tr h0 hs0)
                fun mon1 s1 tr1 h1' => ?_
              obtain ⟨hmon1, hag1, hkf1, hg1⟩ := h1'
              refine monStepReachesTrace_bind (hreach ρ mon1 s1 tr1 (Or.inl hag1))
                fun mon2 s2 _ h2' => ?_
              obtain ⟨hmon2, hag2, hkf2, hg2⟩ := h2'
              exact Arm64.Process.MonStepReachesTrace.here
                ⟨hmon2.trans hmon1, hag2, keepsFrozen_trans hkf1 hkf2, fun hgm0 =>
                  let ⟨hgm1, hgp1⟩ := hg1 hgm0
                  let ⟨hgm2, hgp2⟩ := hg2 hgm1
                  ⟨hgm2, GuardedPreserved.trans hgp1 (by rw [← hgs0]; exact hgp2)⟩⟩
            · refine monStepReachesTrace_bind (hreach ρ mon s tr (Or.inr h1))
                fun mon2 s2 _ h2' => ?_
              obtain ⟨hmon2, hag2, hkf2, hg2⟩ := h2'
              exact Arm64.Process.MonStepReachesTrace.here ⟨hmon2, hag2, hkf2, fun hgm0 =>
                let ⟨hgm2, hgp2⟩ := hg2 (guardedStaticMapped_of_heavyProj hh0 hgm0)
                ⟨hgm2, by rw [← hgs0]; exact hgp2⟩⟩
        · simp only [hle, ↓reduceIte] at hjoin
          cases hs1 : stepRO ps1 with
          | none => rw [hs1] at hjoin; cases hjoin
          | some ps1' =>
            rw [hs1] at hjoin; dsimp only [optBind] at hjoin
            have hh1 := hheavy ps1 ps1' hs1
            obtain ⟨hhOut, hreach⟩ :=
              tryJoinLoop_guarded_mon_sound stepRO hheavy hstep fuel' ps0 ps1' psOut
                (hh.trans hh1.symm) hjoin
            refine ⟨hhOut, fun ρ mon s tr hor => ?_⟩
            have hgs01 : ps1.guardedStatic = ps0.guardedStatic :=
              congrArg HeavyProjection.guardedStatic hh.symm
            rcases hor with h0 | h1
            · exact hreach ρ mon s tr (Or.inl h0)
            · refine monStepReachesTrace_bind (hstep ρ ps1 ps1' mon s tr h1 hs1)
                fun mon1 s1 tr1 h1' => ?_
              obtain ⟨hmon1, hag1, hkf1, hg1⟩ := h1'
              refine monStepReachesTrace_bind (hreach ρ mon1 s1 tr1 (Or.inr hag1))
                fun mon2 s2 _ h2' => ?_
              obtain ⟨hmon2, hag2, hkf2, hg2⟩ := h2'
              exact Arm64.Process.MonStepReachesTrace.here
                ⟨hmon2.trans hmon1, hag2, keepsFrozen_trans hkf1 hkf2, fun hgm0 =>
                  let ⟨_, hgp1⟩ := hg1 (guardedStaticMapped_of_heavyProj hh.symm hgm0)
                  let ⟨hgm2, hgp2⟩ := hg2 hgm0
                  ⟨hgm2, GuardedPreserved.trans (by rw [← hgs01]; exact hgp1) hgp2⟩⟩

private theorem tryJoinLoop_guarded_mon_sound_ct
    (stepRO : Arm64PartialFastState → Option Arm64PartialFastState)
    (hheavy : ∀ a a', stepRO a = some a' → heavyProj a' = heavyProj a)
    (hstep : ∀ ρ a a' mon s tr, a.Agrees ρ s → (AsmCore.ctTrace? tr).isSome = true →
      stepRO a = some a' →
      Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
        (fun mon' s' tr' => mon' = mon ∧ a'.Agrees ρ s' ∧ s.mem.KeepsFrozen s'.mem ∧
          (GuardedStaticMapped a →
            GuardedStaticMapped a' ∧ GuardedPreserved a.guardedStatic s.mem s'.mem) ∧
          (AsmCore.ctTrace? tr').isSome = true) mon s tr) :
    ∀ fuel ps0 ps1 psOut,
      heavyProj ps0 = heavyProj ps1 →
      tryJoinLoop stepRO fuel ps0 ps1 = some psOut →
      heavyProj psOut = heavyProj ps0 ∧
      (∀ ρ mon s tr, (ps0.Agrees ρ s ∨ ps1.Agrees ρ s) →
        (AsmCore.ctTrace? tr).isSome = true →
        Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
          (fun mon' s' tr' => mon' = mon ∧ psOut.Agrees ρ s' ∧ s.mem.KeepsFrozen s'.mem ∧
            (GuardedStaticMapped ps0 →
              GuardedStaticMapped psOut ∧ GuardedPreserved ps0.guardedStatic s.mem s'.mem) ∧
            (AsmCore.ctTrace? tr').isSome = true) mon s tr)
  | fuel, ps0, ps1, psOut, hh, hjoin => by
    unfold tryJoinLoop at hjoin
    by_cases heq : (ps0.fs.pc == ps1.fs.pc && partialStateEqNoMem ps0 ps1) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at hjoin
      subst hjoin
      simp only [Bool.and_eq_true] at heq
      refine ⟨rfl, fun ρ mon s tr hor hct => Arm64.Process.MonStepReachesTrace.here ?_⟩
      rcases hor with h0 | h1
      · exact ⟨rfl, h0, keepsFrozen_refl s.mem, fun hgm => ⟨hgm, GuardedPreserved.refl _ _⟩, hct⟩
      · exact ⟨rfl, agrees_of_heavyProj_eqNoMem hh heq.2 h1, keepsFrozen_refl s.mem,
          fun hgm => ⟨hgm, GuardedPreserved.refl _ _⟩, hct⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hjoin
      cases fuel with
      | zero => cases hjoin
      | succ fuel' =>
        dsimp only at hjoin
        by_cases hle : ps0.fs.pc.toNat ≤ ps1.fs.pc.toNat
        · simp only [hle, ↓reduceIte] at hjoin
          cases hs0 : stepRO ps0 with
          | none => rw [hs0] at hjoin; cases hjoin
          | some ps0' =>
            rw [hs0] at hjoin; dsimp only [optBind] at hjoin
            have hh0 := hheavy ps0 ps0' hs0
            obtain ⟨hhOut, hreach⟩ :=
              tryJoinLoop_guarded_mon_sound_ct stepRO hheavy hstep fuel' ps0' ps1 psOut
                (hh0.trans hh) hjoin
            refine ⟨hhOut.trans hh0, fun ρ mon s tr hor hct => ?_⟩
            have hgs0 : ps0'.guardedStatic = ps0.guardedStatic :=
              congrArg HeavyProjection.guardedStatic hh0
            rcases hor with h0 | h1
            · refine monStepReachesTrace_bind (hstep ρ ps0 ps0' mon s tr h0 hct hs0)
                fun mon1 s1 tr1 h1' => ?_
              obtain ⟨hmon1, hag1, hkf1, hg1, hct1⟩ := h1'
              refine monStepReachesTrace_bind (hreach ρ mon1 s1 tr1 (Or.inl hag1) hct1)
                fun mon2 s2 tr2 h2' => ?_
              obtain ⟨hmon2, hag2, hkf2, hg2, hct2⟩ := h2'
              exact Arm64.Process.MonStepReachesTrace.here
                ⟨hmon2.trans hmon1, hag2, keepsFrozen_trans hkf1 hkf2, fun hgm0 =>
                  let ⟨hgm1, hgp1⟩ := hg1 hgm0
                  let ⟨hgm2, hgp2⟩ := hg2 hgm1
                  ⟨hgm2, GuardedPreserved.trans hgp1 (by rw [← hgs0]; exact hgp2)⟩, hct2⟩
            · refine monStepReachesTrace_bind (hreach ρ mon s tr (Or.inr h1) hct)
                fun mon2 s2 tr2 h2' => ?_
              obtain ⟨hmon2, hag2, hkf2, hg2, hct2⟩ := h2'
              exact Arm64.Process.MonStepReachesTrace.here ⟨hmon2, hag2, hkf2, fun hgm0 =>
                let ⟨hgm2, hgp2⟩ := hg2 (guardedStaticMapped_of_heavyProj hh0 hgm0)
                ⟨hgm2, by rw [← hgs0]; exact hgp2⟩, hct2⟩
        · simp only [hle, ↓reduceIte] at hjoin
          cases hs1 : stepRO ps1 with
          | none => rw [hs1] at hjoin; cases hjoin
          | some ps1' =>
            rw [hs1] at hjoin; dsimp only [optBind] at hjoin
            have hh1 := hheavy ps1 ps1' hs1
            obtain ⟨hhOut, hreach⟩ :=
              tryJoinLoop_guarded_mon_sound_ct stepRO hheavy hstep fuel' ps0 ps1' psOut
                (hh.trans hh1.symm) hjoin
            refine ⟨hhOut, fun ρ mon s tr hor hct => ?_⟩
            have hgs01 : ps1.guardedStatic = ps0.guardedStatic :=
              congrArg HeavyProjection.guardedStatic hh.symm
            rcases hor with h0 | h1
            · exact hreach ρ mon s tr (Or.inl h0) hct
            · refine monStepReachesTrace_bind (hstep ρ ps1 ps1' mon s tr h1 hct hs1)
                fun mon1 s1 tr1 h1' => ?_
              obtain ⟨hmon1, hag1, hkf1, hg1, hct1⟩ := h1'
              refine monStepReachesTrace_bind (hreach ρ mon1 s1 tr1 (Or.inr hag1) hct1)
                fun mon2 s2 tr2 h2' => ?_
              obtain ⟨hmon2, hag2, hkf2, hg2, hct2⟩ := h2'
              exact Arm64.Process.MonStepReachesTrace.here
                ⟨hmon2.trans hmon1, hag2, keepsFrozen_trans hkf1 hkf2, fun hgm0 =>
                  let ⟨_, hgp1⟩ := hg1 (guardedStaticMapped_of_heavyProj hh.symm hgm0)
                  let ⟨hgm2, hgp2⟩ := hg2 hgm0
                  ⟨hgm2, GuardedPreserved.trans (by rw [← hgs01]; exact hgp1) hgp2⟩, hct2⟩

private theorem forkCbzPartial_heavyProj {inst : Arm64.Instr}
    {ps ps0 ps1 : Arm64PartialFastState}
    (hfork : forkCbzPartial inst ps = some (ps0, ps1)) :
    heavyProj ps0 = heavyProj ps ∧ heavyProj ps1 = heavyProj ps := by
  unfold forkCbzPartial at hfork
  cases inst with
  | cbz _ _ _ offset =>
    injection hfork with hp
    have h0 : ps0 = ps.setPc (ps.fs.pc + offset) := (Prod.mk.inj hp).1.symm
    have h1 : ps1 = ps.advancePc := (Prod.mk.inj hp).2.symm
    subst h0 h1
    exact ⟨by simp, by simp⟩
  | _ => cases hfork

private theorem tryForkCbzPartial_heavyProj {ps ps0 ps1 : Arm64PartialFastState}
    (hfork : tryForkCbzPartial ps = some (ps0, ps1)) :
    heavyProj ps0 = heavyProj ps ∧ heavyProj ps1 = heavyProj ps := by
  unfold tryForkCbzPartial at hfork
  cases hst : ps.fs.status with
  | Running =>
    rw [hst] at hfork; dsimp only [tryForkCbzPartialStatus] at hfork
    split at hfork
    · cases hfork
    · cases hfd : fetchDiamondInstr? ps ps.fs.pc with
      | none => rw [hfd] at hfork; cases hfork
      | some inst =>
        rw [hfd] at hfork; dsimp only [optBind] at hfork
        exact forkCbzPartial_heavyProj hfork
  | _ => rw [hst] at hfork; cases hfork

private theorem forkCbzPartial_heavyProj_sound {ρ : Nat → BitVec 64}
    {inst : Arm64.Instr} {ps ps0 ps1 : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hfork : forkCbzPartial inst ps = some (ps0, ps1)) :
    instIsNoVarTime inst = true ∧
    instPreservesExclMon inst = true ∧
    (Arm64.execInstPure inst s).mem = s.mem ∧
    Arm64.execInst inst s = .det (Arm64.execInstPure inst s) ∧
    heavyProj ps0 = heavyProj ps ∧
    heavyProj ps1 = heavyProj ps ∧
    (ps0.Agrees ρ (Arm64.execInstPure inst s) ∨ ps1.Agrees ρ (Arm64.execInstPure inst s)) := by
  unfold forkCbzPartial at hfork
  cases inst with
  | cbz w isNonZero rt offset =>
    injection hfork with hp
    have h0 : ps0 = ps.setPc (ps.fs.pc + offset) := (Prod.mk.inj hp).1.symm
    have h1 : ps1 = ps.advancePc := (Prod.mk.inj hp).2.symm
    subst h0 h1
    refine ⟨rfl, rfl, ?_, by unfold Arm64.execInst; rw [hag.pendingMovprfx]; rfl, by simp, by simp, ?_⟩
    · change (if (if isNonZero then (s.readReg w rt == 0#64) != true else s.readReg w rt == 0#64)
        then s.setPC (s.pc + offset) else s.advancePC).mem = s.mem
      cases (if isNonZero then (s.readReg w rt == 0#64) != true else s.readReg w rt == 0#64) <;> rfl
    · change (ps.setPc (ps.fs.pc + offset)).Agrees ρ
          (if (if isNonZero then (s.readReg w rt == 0#64) != true else s.readReg w rt == 0#64)
            then s.setPC (s.pc + offset) else s.advancePC) ∨
        ps.advancePc.Agrees ρ
          (if (if isNonZero then (s.readReg w rt == 0#64) != true else s.readReg w rt == 0#64)
            then s.setPC (s.pc + offset) else s.advancePC)
      cases (if isNonZero then (s.readReg w rt == 0#64) != true else s.readReg w rt == 0#64)
      · exact Or.inr (Arm64PartialFastState.advancePc_agrees hag)
      · left
        have hpc := Arm64PartialFastState.setPc_agrees hag (ps.fs.pc + offset)
        rw [hag.pc]
        exact hpc
  | _ => cases hfork

/-! ### 5.4 Public Soundness Theorems for `forkCbzPartial` & `tryForkCbzPartial` -/

/-- Soundness of `forkCbzPartial`: a forked `cbz`/`cbnz` instruction is `.varTime`-free, preserves
    architectural memory, leaves `guardedStatic` and `fs.mem` unchanged on both branches, and
    agrees with the concrete post-state along at least one of the two forked branches. -/
theorem forkCbzPartial_sound {ρ : Nat → BitVec 64}
    {inst : Arm64.Instr} {ps ps0 ps1 : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hfork : forkCbzPartial inst ps = some (ps0, ps1)) :
    instIsNoVarTime inst = true ∧
    (Arm64.execInstPure inst s).mem = s.mem ∧
    ps0.guardedStatic = ps.guardedStatic ∧
    ps1.guardedStatic = ps.guardedStatic ∧
    ps0.fs.mem = ps.fs.mem ∧
    ps1.fs.mem = ps.fs.mem ∧
    (ps0.Agrees ρ (Arm64.execInstPure inst s) ∨ ps1.Agrees ρ (Arm64.execInstPure inst s)) := by
  obtain ⟨hnvt, _, hmem, _, hh0, hh1, hor⟩ := forkCbzPartial_heavyProj_sound hag hfork
  exact ⟨hnvt, hmem,
    congrArg HeavyProjection.guardedStatic hh0,
    congrArg HeavyProjection.guardedStatic hh1,
    congrArg HeavyProjection.mem hh0,
    congrArg HeavyProjection.mem hh1,
    hor⟩

/-- `tryForkCbzPartial` preserves `guardedStatic` on both forked branches. -/
theorem tryForkCbzPartial_guardedStatic {ps ps0 ps1 : Arm64PartialFastState}
    (hfork : tryForkCbzPartial ps = some (ps0, ps1)) :
    ps0.guardedStatic = ps.guardedStatic ∧ ps1.guardedStatic = ps.guardedStatic := by
  obtain ⟨hh0, hh1⟩ := tryForkCbzPartial_heavyProj hfork
  exact ⟨congrArg HeavyProjection.guardedStatic hh0, congrArg HeavyProjection.guardedStatic hh1⟩

/-- `tryForkCbzPartial` preserves `fs.mem` on both forked branches. -/
theorem tryForkCbzPartial_fs_mem {ps ps0 ps1 : Arm64PartialFastState}
    (hfork : tryForkCbzPartial ps = some (ps0, ps1)) :
    ps0.fs.mem = ps.fs.mem ∧ ps1.fs.mem = ps.fs.mem := by
  obtain ⟨hh0, hh1⟩ := tryForkCbzPartial_heavyProj hfork
  exact ⟨congrArg HeavyProjection.mem hh0, congrArg HeavyProjection.mem hh1⟩

/-- Single-step demonic reachability soundness for `tryForkCbzPartial` under
    `Arm64.Program.pureMem`: executing the forked `cbz`/`cbnz` reaches a concrete post-state `s'`
    with unchanged memory (`s'.mem = s.mem`) that agrees with either `ps0` or `ps1` under the same
    placement map `ρ`, with both branches preserving `guardedStatic` and `fs.mem`. -/
theorem tryForkCbzPartial_stepReaches {ρ : Nat → BitVec 64}
    {ps ps0 ps1 : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hfork : tryForkCbzPartial ps = some (ps0, ps1)) :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => (ps0.Agrees ρ s' ∨ ps1.Agrees ρ s') ∧
        s'.mem = s.mem ∧
        ps0.guardedStatic = ps.guardedStatic ∧
        ps1.guardedStatic = ps.guardedStatic ∧
        ps0.fs.mem = ps.fs.mem ∧
        ps1.fs.mem = ps.fs.mem) s := by
  unfold tryForkCbzPartial at hfork
  cases hst : ps.fs.status with
  | Running =>
    rw [hst] at hfork; dsimp only [tryForkCbzPartialStatus] at hfork
    by_cases hpc : ((ps.fs.pc.toNat &&& 3) == 0 &&
        decide (ps.fs.pc.toNat + 4 ≤ Arm64.USER_VA_LIMIT)) = true
    · simp only [hpc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfork
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpc
      rcases hpc with ⟨hmod_b, hlim⟩
      have hmod : ps.fs.pc.toNat % 4 = 0 := by
        rwa [Nat.and_two_pow_sub_one_eq_mod ps.fs.pc.toNat 2] at hmod_b
      cases hfd : fetchDiamondInstr? ps ps.fs.pc with
      | none => rw [hfd] at hfork; cases hfork
      | some inst =>
        rw [hfd] at hfork; dsimp only [optBind] at hfork
        have hfetch : Arm64.Program.pureMem.fetchMem s.mem s.pc = some inst := by
          rw [hag.pc]; exact fetchDiamondInstr?_sound hag hmod hlim hfd
        obtain ⟨hnvt, _, hmem_cbz, hdet, hh0, hh1, hor⟩ := forkCbzPartial_heavyProj_sound hag hfork
        have hgs0 : ps0.guardedStatic = ps.guardedStatic := congrArg HeavyProjection.guardedStatic hh0
        have hgs1 : ps1.guardedStatic = ps.guardedStatic := congrArg HeavyProjection.guardedStatic hh1
        have hfm0 : ps0.fs.mem = ps.fs.mem := congrArg HeavyProjection.mem hh0
        have hfm1 : ps1.fs.mem = ps.fs.mem := congrArg HeavyProjection.mem hh1
        have hne : inst ≠ .system false 0#16 := ne_svc0_of_instIsNoVarTime hnvt
        have hrun : s.status = .Running := hag.status.trans hst
        have hfetchS : Arm64.Program.pureMem.fetchState s = some inst :=
          (hag.fetchState_eq_fetchMem Arm64.Program.pureMem).trans hfetch
        refine Arm64.StepReaches.step hrun
          ⟨Arm64.execInstPure inst s, Arm64.Step.exec hrun hfetchS hne (by rw [hdet]; rfl)⟩
          fun s1 hs1 => ?_
        rw [step_det_of_non_svc hfetchS hne hdet hs1]
        exact Arm64.StepReaches.here ⟨hor, hmem_cbz, hgs0, hgs1, hfm0, hfm1⟩
    · simp only [hpc, Bool.not_false, ↓reduceIte] at hfork; cases hfork
  | _ => rw [hst] at hfork; cases hfork

/-- Guarded branch-splitting soundness for `tryForkCbzPartial` under `Arm64.Program.pureMem`:
    given `ps.Agrees ρ s`, `tryForkCbzPartial ps = some (ps0, ps1)`, and branch continuations
    `h0` / `h1` establishing `StepReaches Arm64.Program.pureMem Q s'` from any concrete post-branch
    state `s'` agreeing with `ps0` / `ps1` (with unchanged memory, `KeepsFrozen`, and guarded
    static preservation), concludes `StepReaches Arm64.Program.pureMem Q s`. -/
theorem tryForkCbzPartial_guarded_sound {ρ : Nat → BitVec 64}
    {ps ps0 ps1 : Arm64PartialFastState} {s : Arm64.State} {Q : Arm64.State → Prop}
    (hag : ps.Agrees ρ s)
    (hfork : tryForkCbzPartial ps = some (ps0, ps1))
    (h0 : ∀ s', ps0.Agrees ρ s' → s'.mem = s.mem →
      s.mem.KeepsFrozen s'.mem →
      (GuardedStaticMapped ps →
        GuardedStaticMapped ps0 ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) →
      Arm64.StepReaches Arm64.Program.pureMem Q s')
    (h1 : ∀ s', ps1.Agrees ρ s' → s'.mem = s.mem →
      s.mem.KeepsFrozen s'.mem →
      (GuardedStaticMapped ps →
        GuardedStaticMapped ps1 ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) →
      Arm64.StepReaches Arm64.Program.pureMem Q s') :
    Arm64.StepReaches Arm64.Program.pureMem Q s := by
  refine stepReaches_bind_local (tryForkCbzPartial_stepReaches hag hfork) fun s' hs' => ?_
  obtain ⟨hor, hmem, hgs0, hgs1, hfm0, hfm1⟩ := hs'
  have hkf : s.mem.KeepsFrozen s'.mem := by rw [hmem]; exact keepsFrozen_refl s.mem
  have hgp : GuardedPreserved ps.guardedStatic s.mem s'.mem := GuardedPreserved.of_eq hmem
  rcases hor with hag0 | hag1
  · exact h0 s' hag0 hmem hkf fun hgm =>
      ⟨guardedStaticMapped_of_same_perm hgs0 (fun _ _ hm => by rw [hfm0]; exact hm) hgm, hgp⟩
  · exact h1 s' hag1 hmem hkf fun hgm =>
      ⟨guardedStaticMapped_of_same_perm hgs1 (fun _ _ hm => by rw [hfm1]; exact hm) hgm, hgp⟩

/-- Unguarded branch-splitting soundness for `tryForkCbzPartial` under `Arm64.Program.pureMem`:
    given `ps.Agrees ρ s`, `tryForkCbzPartial ps = some (ps0, ps1)`, and branch continuations
    `h0` / `h1` from `ps0` / `ps1` with unchanged memory `s'.mem = s.mem`, concludes
    `StepReaches Arm64.Program.pureMem Q s`. -/
theorem tryForkCbzPartial_sound {ρ : Nat → BitVec 64}
    {ps ps0 ps1 : Arm64PartialFastState} {s : Arm64.State} {Q : Arm64.State → Prop}
    (hag : ps.Agrees ρ s)
    (hfork : tryForkCbzPartial ps = some (ps0, ps1))
    (h0 : ∀ s', ps0.Agrees ρ s' → s'.mem = s.mem →
      Arm64.StepReaches Arm64.Program.pureMem Q s')
    (h1 : ∀ s', ps1.Agrees ρ s' → s'.mem = s.mem →
      Arm64.StepReaches Arm64.Program.pureMem Q s') :
    Arm64.StepReaches Arm64.Program.pureMem Q s :=
  tryForkCbzPartial_guarded_sound hag hfork
    (fun s' hag0 hmem _ _ => h0 s' hag0 hmem)
    (fun s' hag1 hmem _ _ => h1 s' hag1 hmem)

/-! ### 5.5 Master Soundness Theorems for `tryStepCbzDiamond` & `tryStepCbzDiamondCt` -/

/-- Monitored guarded relational soundness of `tryStepCbzDiamond` under `Arm64.Program.pureMem`:
    every dynamic path through the bounded read-only `cbz`/`cbnz` diamond preserves the local
    exclusive monitor bit `mon`, `ps.exclMon`, `Agrees`, `KeepsFrozen`, `guardedStatic`,
    `GuardedStaticMapped`, and `GuardedPreserved`. -/
theorem tryStepCbzDiamond_guarded_mon_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {mon : Bool} {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hstep : tryStepCbzDiamond ps = some ps') :
    Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
      (fun mon' s' _ => mon' = mon ∧ ps'.exclMon = ps.exclMon ∧
        ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
          ps'.guardedStatic = ps.guardedStatic ∧
          (GuardedStaticMapped ps →
            GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem))
      mon s tr := by
  unfold tryStepCbzDiamond tryStepCbzDiamondBy at hstep
  cases hst : ps.fs.status with
  | Running =>
    rw [hst] at hstep; dsimp only at hstep
    by_cases hpc : ((ps.fs.pc.toNat &&& 3) == 0 &&
        decide (ps.fs.pc.toNat + 4 ≤ Arm64.USER_VA_LIMIT)) = true
    · simp only [hpc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpc
      rcases hpc with ⟨hmod_b, hlim⟩
      have hmod : ps.fs.pc.toNat % 4 = 0 := by
        rwa [Nat.and_two_pow_sub_one_eq_mod ps.fs.pc.toNat 2] at hmod_b
      cases hfd : fetchDiamondInstr? ps ps.fs.pc with
      | none => rw [hfd] at hstep; cases hstep
      | some inst =>
        rw [hfd] at hstep; dsimp only [optBind] at hstep
        cases hfk : forkCbzPartial inst ps with
        | none => rw [hfk] at hstep; cases hstep
        | some pair =>
          rcases pair with ⟨ps0, ps1⟩
          rw [hfk] at hstep; dsimp only [optBind] at hstep
          have hfetch : Arm64.Program.pureMem.fetchMem s.mem s.pc = some inst := by
            rw [hag.pc]; exact fetchDiamondInstr?_sound hag hmod hlim hfd
          obtain ⟨hnvt, hpres, hmem_cbz, hdet, hh0, hh1, hor⟩ := forkCbzPartial_heavyProj_sound hag hfk
          have hne : inst ≠ .system false 0#16 := ne_svc0_of_instIsNoVarTime hnvt
          have hrun : s.status = .Running := hag.status.trans hst
          obtain ⟨hhOut, hreach⟩ :=
            tryJoinLoop_guarded_mon_sound stepReadOnlyPartial
              (fun _ _ h => stepReadOnlyPartial_heavyProj h)
              (fun ρ' a a' _ u _ hu hs => stepReadOnlyPartial_guarded_mon_sound hu hs)
              cbzDiamondFuel ps0 ps1 ps' (hh0.trans hh1.symm) hstep
          have hexcl_out : ps'.exclMon = ps.exclMon :=
            congrArg HeavyProjection.exclMon (hhOut.trans hh0)
          have hgs_out : ps'.guardedStatic = ps.guardedStatic :=
            congrArg HeavyProjection.guardedStatic (hhOut.trans hh0)
          have hgs0 : ps0.guardedStatic = ps.guardedStatic :=
            congrArg HeavyProjection.guardedStatic hh0
          have hfetchS : Arm64.Program.pureMem.fetchState s = some inst :=
            (hag.fetchState_eq_fetchMem Arm64.Program.pureMem).trans hfetch
          refine Arm64.Process.MonStepReachesTrace.step hrun
            (arm64ExclMonReady_of_preserves hfetchS hpres)
            ⟨Arm64.execInstPure inst s, Arm64.Step.exec hrun hfetchS hne (by rw [hdet]; rfl)⟩
            fun s1 hs1 => ?_
          rw [step_det_of_non_svc hfetchS hne hdet hs1, arm64ExclMonNext_of_preserves hfetchS hpres]
          refine monStepReachesTrace_bind
            (hreach ρ mon (Arm64.execInstPure inst s) _ hor) fun monf sf _ hf => ?_
          obtain ⟨hmonf, hagf, hkff, hgf⟩ := hf
          exact Arm64.Process.MonStepReachesTrace.here
            ⟨hmonf, hexcl_out, ρ, hagf, by rwa [hmem_cbz] at hkff, hgs_out, fun hgm =>
              let ⟨hgmf, hgpf⟩ := hgf (guardedStaticMapped_of_heavyProj hh0 hgm)
              ⟨hgmf, by rw [← hgs0, ← hmem_cbz]; exact hgpf⟩⟩
    · simp only [hpc, Bool.not_false, ↓reduceIte] at hstep; cases hstep
  | _ => rw [hst] at hstep; cases hstep

/-- Guarded relational soundness of `tryStepCbzDiamond` under `Arm64.Program.pureMem`: every
    dynamic path through the bounded read-only `cbz`/`cbnz` diamond reconverges at `ps'` while
    preserving `Agrees`, `KeepsFrozen`, `guardedStatic`, `GuardedStaticMapped`, and
    `GuardedPreserved`. -/
theorem tryStepCbzDiamond_guarded_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hstep : tryStepCbzDiamond ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) s :=
  stepReaches_of_monStepReachesTrace (fun _ _ _ ⟨_, _, h⟩ => h)
    (tryStepCbzDiamond_guarded_mon_sound (mon := false) (tr := []) hag hstep)

/-- Relational soundness of `tryStepCbzDiamond` under `Arm64.Program.pureMem`. -/
theorem tryStepCbzDiamond_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hstep : tryStepCbzDiamond ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s :=
  stepReaches_of_monStepReachesTrace
    (fun _ _ _ ⟨_, _, ρ', hag', hkf, _, _⟩ => ⟨ρ', hag', hkf⟩)
    (tryStepCbzDiamond_guarded_mon_sound (mon := false) (tr := []) hag hstep)

/-- Monitored guarded constant-time (`MonStepReachesTrace`) soundness of `tryStepCbzDiamondCt`
    under `Arm64.Program.pureMem`: every dynamic path through the bounded `.varTime`-free
    read-only `cbz`/`cbnz` diamond preserves the local exclusive monitor bit `mon`, `ps.exclMon`,
    `Agrees`, `KeepsFrozen`, `guardedStatic`, `GuardedStaticMapped`, `GuardedPreserved`, and
    `(AsmCore.ctTrace? tr').isSome = true`. -/
theorem tryStepCbzDiamondCt_guarded_mon_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {mon : Bool} {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hct_tr : (AsmCore.ctTrace? tr).isSome = true)
    (hstep : tryStepCbzDiamondCt ps = some ps') :
    Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
      (fun mon' s' tr' => mon' = mon ∧ ps'.exclMon = ps.exclMon ∧
        ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
          ps'.guardedStatic = ps.guardedStatic ∧
          (GuardedStaticMapped ps →
            GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) ∧
          (AsmCore.ctTrace? tr').isSome = true) mon s tr := by
  unfold tryStepCbzDiamondCt tryStepCbzDiamondBy at hstep
  cases hst : ps.fs.status with
  | Running =>
    rw [hst] at hstep; dsimp only at hstep
    by_cases hpc : ((ps.fs.pc.toNat &&& 3) == 0 &&
        decide (ps.fs.pc.toNat + 4 ≤ Arm64.USER_VA_LIMIT)) = true
    · simp only [hpc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpc
      rcases hpc with ⟨hmod_b, hlim⟩
      have hmod : ps.fs.pc.toNat % 4 = 0 := by
        rwa [Nat.and_two_pow_sub_one_eq_mod ps.fs.pc.toNat 2] at hmod_b
      cases hfd : fetchDiamondInstr? ps ps.fs.pc with
      | none => rw [hfd] at hstep; cases hstep
      | some inst =>
        rw [hfd] at hstep; dsimp only [optBind] at hstep
        cases hfk : forkCbzPartial inst ps with
        | none => rw [hfk] at hstep; cases hstep
        | some pair =>
          rcases pair with ⟨ps0, ps1⟩
          rw [hfk] at hstep; dsimp only [optBind] at hstep
          have hfetch : Arm64.Program.pureMem.fetchMem s.mem s.pc = some inst := by
            rw [hag.pc]; exact fetchDiamondInstr?_sound hag hmod hlim hfd
          obtain ⟨hnvt, hpres, hmem_cbz, hdet, hh0, hh1, hor⟩ := forkCbzPartial_heavyProj_sound hag hfk
          have hrun : s.status = .Running := hag.status.trans hst
          obtain ⟨hhOut, hreach⟩ :=
            tryJoinLoop_guarded_mon_sound_ct stepReadOnlyPartialCt
              (fun _ _ h => stepReadOnlyPartialCt_heavyProj h)
              (fun ρ' a a' _ u _ hu hctu hs => stepReadOnlyPartialCt_guarded_mon_sound hu hctu hs)
              cbzDiamondFuel ps0 ps1 ps' (hh0.trans hh1.symm) hstep
          have hexcl_out : ps'.exclMon = ps.exclMon :=
            congrArg HeavyProjection.exclMon (hhOut.trans hh0)
          have hgs_out : ps'.guardedStatic = ps.guardedStatic :=
            congrArg HeavyProjection.guardedStatic (hhOut.trans hh0)
          have hgs0 : ps0.guardedStatic = ps.guardedStatic :=
            congrArg HeavyProjection.guardedStatic hh0
          refine stepReachesTrace_pure_step hrun hag.icacheSynced hfetch hnvt hct_tr (fun tr1 hct1 => ?_) hpres hdet
          refine monStepReachesTrace_bind
            (hreach ρ mon (Arm64.execInstPure inst s) tr1 hor hct1) fun monf sf trf hf => ?_
          obtain ⟨hmonf, hagf, hkff, hgf, hctf⟩ := hf
          exact Arm64.Process.MonStepReachesTrace.here
            ⟨hmonf, hexcl_out, ρ, hagf, by rwa [hmem_cbz] at hkff, hgs_out, fun hgm =>
              let ⟨hgmf, hgpf⟩ := hgf (guardedStaticMapped_of_heavyProj hh0 hgm)
              ⟨hgmf, by rw [← hgs0, ← hmem_cbz]; exact hgpf⟩, hctf⟩
    · simp only [hpc, Bool.not_false, ↓reduceIte] at hstep; cases hstep
  | _ => rw [hst] at hstep; cases hstep

/-- Guarded constant-time (`StepReachesTrace`) soundness of `tryStepCbzDiamondCt` under
    `Arm64.Program.pureMem`: every dynamic path through the bounded `.varTime`-free read-only
    `cbz`/`cbnz` diamond reconverges at `ps'` while preserving `Agrees`, `KeepsFrozen`,
    `guardedStatic`, `GuardedStaticMapped`, `GuardedPreserved`, and
    `(AsmCore.ctTrace? tr').isSome = true`. -/
theorem tryStepCbzDiamondCt_guarded_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hct_tr : (AsmCore.ctTrace? tr).isSome = true)
    (hstep : tryStepCbzDiamondCt ps = some ps') :
    Arm64.StepReachesTrace Arm64.Program.pureMem
      (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) ∧
        (AsmCore.ctTrace? tr').isSome = true) s tr :=
  stepReachesTrace_mono
    (fun _ _ ⟨_, _, _, h⟩ => h)
    (Arm64.Process.stepReachesTrace_of_monStepReachesTrace
      (tryStepCbzDiamondCt_guarded_mon_sound (mon := false) hag hct_tr hstep))

/-- Guarded relational (`StepReaches`) soundness of `tryStepCbzDiamondCt`. -/
theorem tryStepCbzDiamondCt_guarded_sound_reaches {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hstep : tryStepCbzDiamondCt ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) s :=
  stepReaches_of_stepReachesTrace
    (fun _ _ ⟨ρ', hag', hkf, hgs, hg, _⟩ => ⟨ρ', hag', hkf, hgs, hg⟩)
    (tryStepCbzDiamondCt_guarded_sound (tr := []) hag rfl hstep)

/-- Constant-time (`StepReachesTrace`) soundness of `tryStepCbzDiamondCt`. -/
theorem tryStepCbzDiamondCt_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hct_tr : (AsmCore.ctTrace? tr).isSome = true)
    (hstep : tryStepCbzDiamondCt ps = some ps') :
    Arm64.StepReachesTrace Arm64.Program.pureMem
      (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        (AsmCore.ctTrace? tr').isSome = true) s tr :=
  stepReachesTrace_mono
    (fun _ _ ⟨ρ', hag', hkf, _, _, hct⟩ => ⟨ρ', hag', hkf, hct⟩)
    (tryStepCbzDiamondCt_guarded_sound hag hct_tr hstep)

end ProofLib.Arm64.FastExec
