/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Origin.StepDefs

/-!
# Single-Instruction Base-Origin Soundness Helpers (`ProofLib.Arm64.Origin.StepSoundHelpers`)

- **Layer / Role**: Untrusted AArch64 ISA-level metatheory (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
  Imported **privately** by `ProofLib.Arm64.Origin.StepSound` and never re-exported.
- **Purpose**: Low-level register, arithmetic/cursor, write-policy, stack-spill, and store soundness
  lemmas supporting `checkInstr_sound`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.Origin

open _root_.Arm64

/-! ## 1. Post-Step Soundness Predicate (`StepPostRel`) -/

/-- Post-step control-flow and abstract-state relation guaranteed by `checkInstr_sound` whenever
    the stepped state `s'` remains `.Running`. -/
@[expose] def StepPostRel {OsExt VmExt : Type} [VmMeta VmExt]
    (s0 : CpuState OsExt VmExt) (codeBase : BitVec 64)
    (s s' : CpuState OsExt VmExt) : InstrEffect → Prop
  | .fallthrough abs' =>
      s'.pc = s.pc + 4#64 ∧ OriginStateRel s0 codeBase abs' s'
  | .jump off abs' =>
      s'.pc = s.pc + off ∧ OriginStateRel s0 codeBase abs' s'
  | .condBranch off takenAbs fallAbs =>
      (s'.pc = s.pc + off ∧ OriginStateRel s0 codeBase takenAbs s') ∨
      (s'.pc = s.pc + 4#64 ∧ OriginStateRel s0 codeBase fallAbs s')
  | .ret abs' =>
      s'.pc = s.readReg64 .lr ∧ OriginStateRel s0 codeBase abs' s'

/-! ## 2. Low-Level Register, BitVec, & Frame Lemmas -/

private theorem readReg64_writeReg64 {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (r r' : Reg) (val : BitVec 64) :
    (s.writeReg64 r val).readReg64 r' =
      if r' = r ∧ AbsState.isZeroReg r = false then val else s.readReg64 r' := by
  cases r with
  | xzr => simp [CpuState.writeReg64, AbsState.isZeroReg]
  | sp =>
    cases r' with
    | xzr => simp [CpuState.readReg64]
    | sp => simp [CpuState.writeReg64, CpuState.readReg64, AbsState.isZeroReg]
    | gpr j => simp [CpuState.writeReg64, CpuState.readReg64]
  | gpr i =>
    by_cases hi : i = 31#5
    · subst hi; simp [CpuState.writeReg64, AbsState.isZeroReg]
    · have hne31 : (i == 31#5) = false := beq_false_of_ne hi
      cases r' with
      | xzr => simp [CpuState.readReg64]
      | sp => simp [CpuState.writeReg64, CpuState.readReg64]
      | gpr j =>
        by_cases hji : j = i
        · subst hji
          simp [CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write, hne31,
            AbsState.isZeroReg]
        · have hneq : Reg.gpr j ≠ Reg.gpr i := fun h => by cases h; exact hji rfl
          simp [CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write, hne31, hji, hneq]

private theorem readReg64_writeReg64_same {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (r : Reg) (val : BitVec 64) (hz : AbsState.isZeroReg r = false) :
    (s.writeReg64 r val).readReg64 r = val := by
  rw [readReg64_writeReg64]; simp [hz]

private theorem readReg64_writeReg64_ne {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (r r' : Reg) (val : BitVec 64) (hne : r' ≠ r) :
    (s.writeReg64 r val).readReg64 r' = s.readReg64 r' := by
  rw [readReg64_writeReg64]; simp [hne]

private theorem valMatches_of_nonRem_write {OsExt VmExt : Type} {s0 s : CpuState OsExt VmExt}
    {codeBase val newVal : BitVec 64} {v : AbsVal} {r : Reg}
    (hnot : match v, r with | .cursor c, .gpr idx => c.remReg ≠ idx | _, _ => True)
    (hm : ValMatches s0 codeBase s val v) :
    ValMatches s0 codeBase (s.writeReg64 r newVal) val v := by
  cases v with
  | ptr _ _ _ | idx _ _ | constInt _ _ | top => exact hm
  | cursor c =>
    rcases hm with ⟨k, hval, h0, hm1, hp1, hd⟩
    have hrem : (s.writeReg64 r newVal).readReg64 (.gpr c.remReg) = s.readReg64 (.gpr c.remReg) := by
      rw [readReg64_writeReg64]
      split
      · rename_i hc
        cases r with
        | gpr idx =>
          have heq : c.remReg = idx := by cases hc.1; rfl
          exact False.elim (hnot heq)
        | sp | xzr => cases hc.1
      · rfl
    refine ⟨k, hval, ?_, ?_, ?_, hd⟩
    · simpa [hrem] using h0
    · simpa [hrem] using hm1
    · simpa [hrem] using hp1

theorem rel_clearFlags {OsExt VmExt : Type} [VmMeta VmExt] {s0 s : CpuState OsExt VmExt}
    {codeBase : BitVec 64} {abs : AbsState} (h : OriginStateRel s0 codeBase abs s) :
    OriginStateRel s0 codeBase abs.clearFlags s :=
  ⟨h.tbi0_eq, h.regs_ok, h.spills_ok, (fun _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩

theorem rel_setPState_clearFlags {OsExt VmExt : Type} [VmMeta VmExt]
    {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64} {abs : AbsState} (ps : PState)
    (h : OriginStateRel s0 codeBase abs s) :
    OriginStateRel s0 codeBase abs.clearFlags (s.setPState ps) :=
  ⟨h.tbi0_eq, h.regs_ok, h.spills_ok, (fun _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩

theorem rel_setRegAndDrop {OsExt VmExt : Type} [VmMeta VmExt]
    {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64} {abs : AbsState}
    (hrel : OriginStateRel s0 codeBase abs s) (rd : Reg) (val : BitVec 64) (v : AbsVal)
    (hv : ValMatches s0 codeBase s val v) :
    OriginStateRel s0 codeBase (setRegAndDrop abs rd v) (s.writeReg64 rd val) := by
  by_cases hz : AbsState.isZeroReg rd = true
  · have hEq : s.writeReg64 rd val = s := by
      cases rd with
      | xzr => rfl
      | sp => simp [AbsState.isZeroReg] at hz
      | gpr idx =>
        have h31 : idx = 31#5 := beq_iff_eq.mp hz
        subst h31; simp [CpuState.writeReg64]
    rw [hEq]
    unfold setRegAndDrop
    cases rd with
    | xzr => simpa [AbsState.setReg, AbsState.isZeroReg] using hrel
    | sp => simp [AbsState.isZeroReg] at hz
    | gpr idx =>
      simp only [AbsState.setReg, hz, ↓reduceIte]
      refine ⟨hrel.tbi0_eq, ?_, ?_, hrel.flagsZ_ok, hrel.flagsCmp_ok⟩
      · intro p hp
        simp only [AbsState.dropCursorsForRem, List.mem_filter] at hp
        exact hrel.regs_ok p hp.1
      · intro p hp
        simp only [AbsState.dropCursorsForRem, List.mem_filter] at hp
        exact hrel.spills_ok p hp.1
  · have hzf : AbsState.isZeroReg rd = false := by cases h' : AbsState.isZeroReg rd <;> simp_all
    have hnotDrop : ∀ (w : AbsVal) (r0 : Reg),
        (match r0 with
         | .gpr idx => match w with | .cursor c => c.remReg != idx | _ => true
         | _ => true) = true →
        (match w, r0 with | .cursor c, .gpr idx => c.remReg ≠ idx | _, _ => True) := by
      intro w r0 hcond
      cases r0 with
      | xzr | sp => cases w <;> trivial
      | gpr idx =>
        cases w with
        | cursor c => simpa [bne] using hcond
        | ptr _ _ _ | idx _ _ | constInt _ _ | top => trivial
    unfold setRegAndDrop
    cases rd with
    | xzr => simp [AbsState.isZeroReg] at hzf
    | sp =>
      simp only [AbsState.setReg, hzf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hrel.tbi0_eq, ?_, ?_, ?_, ?_⟩
      · intro p hp
        cases v with
        | top =>
          simp only [AbsState.eraseReg, List.mem_filter] at hp
          have hne : p.1 ≠ .sp := fun h => by
            have := hp.2; rw [h] at this; simp [bne, (reg_beq_eq_true_iff _ _).mpr rfl] at this
          rw [readReg64_writeReg64_ne _ _ _ _ hne]
          exact valMatches_of_nonRem_write (by cases p.2 <;> trivial) (hrel.regs_ok p hp.1)
        | ptr _ _ _ | cursor _ | idx _ _ | constInt _ _ =>
          simp only [List.mem_cons, AbsState.eraseReg, List.mem_filter] at hp
          rcases hp with rfl | ⟨hmem, hneB⟩
          · rw [readReg64_writeReg64_same _ _ _ hzf]
            exact valMatches_of_nonRem_write (by trivial) hv
          · have hne : p.1 ≠ .sp := fun h => by
              rw [h] at hneB; simp [bne, (reg_beq_eq_true_iff _ _).mpr rfl] at hneB
            rw [readReg64_writeReg64_ne _ _ _ _ hne]
            exact valMatches_of_nonRem_write (by cases p.2 <;> trivial) (hrel.regs_ok p hmem)
      · intro p hp
        obtain ⟨hb1, hb2, hunt, hval⟩ := hrel.spills_ok p hp
        exact ⟨hb1, hb2, hunt, fun hcr => valMatches_of_nonRem_write (by cases p.2 <;> trivial) (hval hcr)⟩
      · intro fr hfr
        have hfr' : abs.flagsZ = some fr := by cases h' : abs.flagsZ <;> simp [h'] at hfr ⊢; exact hfr
        rw [readReg64_writeReg64_ne _ _ _ _ (by intro h; cases h)]
        exact hrel.flagsZ_ok fr hfr'
      · intro fi fn hfc
        have hfc' : abs.flagsCmp = some (fi, fn) := by
          cases h' : abs.flagsCmp <;> simp [h'] at hfc ⊢; exact Prod.ext hfc.1 hfc.2
        rw [readReg64_writeReg64_ne _ _ _ _ (by intro h; cases h)]
        exact hrel.flagsCmp_ok fi fn hfc'
    | gpr idx =>
      simp only [AbsState.setReg, hzf, Bool.false_eq_true, ↓reduceIte]
      have hOld : ∀ q ∈ AbsState.eraseReg (abs.dropCursorsForRem idx).regs (.gpr idx),
          ValMatches s0 codeBase (s.writeReg64 (.gpr idx) val) ((s.writeReg64 (.gpr idx) val).readReg64 q.1) q.2 := by
        intro q hq
        simp only [AbsState.eraseReg, AbsState.dropCursorsForRem, List.mem_filter] at hq
        rcases hq with ⟨⟨hmem, hkeep⟩, hneB⟩
        have hne : q.1 ≠ .gpr idx := fun h => by
          rw [h] at hneB; simp [bne, (reg_beq_eq_true_iff _ _).mpr rfl] at hneB
        rw [readReg64_writeReg64_ne _ _ _ _ hne]
        exact valMatches_of_nonRem_write (hnotDrop q.2 (.gpr idx) hkeep) (hrel.regs_ok q hmem)
      refine ⟨hrel.tbi0_eq, ?_, ?_, ?_, ?_⟩
      · intro p hp
        dsimp only at hp
        cases v with
        | top => exact hOld p hp
        | ptr _ _ _ | idx _ _ | constInt _ _ =>
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hrest
          · rw [readReg64_writeReg64_same _ _ _ hzf]; exact hv
          · exact hOld p hrest
        | cursor c =>
          by_cases hrem : c.remReg == idx
          · simp only [hrem, ↓reduceIte] at hp
            exact hOld p hp
          · simp only [hrem, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hp
            rcases hp with rfl | hrest
            · rw [readReg64_writeReg64_same _ _ _ hzf]
              exact valMatches_of_nonRem_write (fun heq => hrem (beq_iff_eq.mpr heq)) hv
            · exact hOld p hrest
      · intro p hp
        simp only [AbsState.dropCursorsForRem, List.mem_filter] at hp
        obtain ⟨hb1, hb2, hunt, hval⟩ := hrel.spills_ok p hp.1
        exact ⟨hb1, hb2, hunt, fun hcr => valMatches_of_nonRem_write (hnotDrop p.2 (.gpr idx) hp.2) (hval hcr)⟩
      · intro fr hfr
        cases haccZ : abs.flagsZ with
        | none => simp [AbsState.dropCursorsForRem, haccZ] at hfr
        | some z =>
          simp only [AbsState.dropCursorsForRem, haccZ] at hfr
          split at hfr
          · cases hfr
          · rename_i hneZ
            have hzeq : z = fr := Option.some.inj hfr
            subst hzeq
            have hneR : Reg.gpr z ≠ .gpr idx := fun h => by cases h; exact hneZ (beq_self_eq_true _)
            rw [readReg64_writeReg64_ne _ _ _ _ hneR]
            exact hrel.flagsZ_ok z haccZ
      · intro fi fn hfc
        cases haccC : abs.flagsCmp with
        | none => simp [AbsState.dropCursorsForRem, haccC] at hfc
        | some cn =>
          simp only [AbsState.dropCursorsForRem, haccC] at hfc
          split at hfc
          · cases hfc
          · rename_i hneC
            have hceq : cn = (fi, fn) := Option.some.inj hfc
            subst hceq
            have hneR : Reg.gpr fi ≠ .gpr idx := fun h => by cases h; exact hneC (beq_self_eq_true _)
            rw [readReg64_writeReg64_ne _ _ _ _ hneR]
            exact hrel.flagsCmp_ok fi fn haccC

theorem rel_setRegAndDrop_top {OsExt VmExt : Type} [VmMeta VmExt]
    {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64} {abs : AbsState}
    (hrel : OriginStateRel s0 codeBase abs s) (rd : Reg) (val : BitVec 64) :
    OriginStateRel s0 codeBase (setRegAndDrop abs rd .top) (s.writeReg64 rd val) :=
  rel_setRegAndDrop hrel rd val .top trivial

theorem rel_writeReg_top {OsExt VmExt : Type} [VmMeta VmExt]
    {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64} {abs : AbsState}
    (hrel : OriginStateRel s0 codeBase abs s) (w : Width) (rd : Reg) (val : BitVec 64) :
    OriginStateRel s0 codeBase (setRegAndDrop abs rd .top) (s.writeReg w rd val) :=
  rel_setRegAndDrop_top hrel rd _

/-! ## 3. Arithmetic, Cursor, & Branch-Refinement Soundness -/

theorem shiftAbsVal_sound {OsExt VmExt : Type} {s0 s : CpuState OsExt VmExt}
    {codeBase val : BitVec 64} {v : AbsVal} {delta : Int}
    (hm : ValMatches s0 codeBase s val v) :
    ValMatches s0 codeBase s (val + BitVec.ofInt 64 delta) (shiftAbsVal v delta) := by
  cases v with
  | top => trivial
  | ptr orig lo hi =>
    rcases hm with ⟨d, h1, h2, heq⟩
    refine ⟨d + delta, by omega, by omega, ?_⟩
    rw [heq, BitVec.add_assoc, ← BitVec.ofInt_add]
  | constInt lo hi =>
    rcases hm with ⟨n, h1, h2, heq⟩
    refine ⟨n + delta, by omega, by omega, ?_⟩
    rw [heq, ← BitVec.ofInt_add]
  | idx lenReg ltBound =>
    cases ltBound with
    | false => trivial
    | true =>
      dsimp only [shiftAbsVal]
      by_cases h1 : delta == 1
      · have hd1 : delta = 1 := beq_iff_eq.mp h1
        subst hd1
        simp only [beq_self_eq_true, ↓reduceIte, ValMatches] at hm ⊢
        have hlt : val.toNat + 1 < 2 ^ 64 := by
          have := (s0.readReg64 (.gpr lenReg)).isLt; omega
        have hadd : (val + BitVec.ofInt 64 1).toNat = val.toNat + 1 := by
          rw [BitVec.toNat_add]
          have h1n : (BitVec.ofInt 64 1).toNat = 1 := rfl
          rw [h1n, Nat.mod_eq_of_lt hlt]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [hadd]; omega
      · simp [h1, ValMatches]
  | cursor c =>
    dsimp only [shiftAbsVal]
    by_cases hst : delta == (c.stride : Int)
    · have hdeq : delta = (c.stride : Int) := beq_iff_eq.mp hst
      subst hdeq
      simp only [beq_self_eq_true, ↓reduceIte]
      rcases hm with ⟨k, hval, h0, hm1, hp1, _⟩
      have hof : BitVec.ofInt 64 (c.stride : Int) = BitVec.ofNat 64 c.stride := by
        rw [← BitVec.ofInt_natCast]
      have hptr : val + BitVec.ofInt 64 (c.stride : Int) =
          originBase s0 codeBase c.orig + BitVec.ofNat 64 ((k + 1) * c.stride) := by
        rw [hval, hof, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_mul, Nat.one_mul]
      by_cases hm1c : c.shift == -1
      · have hsh : c.shift = -1 := beq_iff_eq.mp hm1c
        simp only [hm1c, ↓reduceIte]
        dsimp only [ValMatches, CursorHolds]
        have hsum := hm1 hsh
        exact ⟨k + 1, hptr, (fun _ => ⟨by omega, fun hf => by cases hf⟩),
          (fun hf => by cases hf), (fun hf => by cases hf), Or.inl rfl⟩
      · simp only [hm1c, Bool.false_eq_true, ↓reduceIte]
        by_cases h0nz : (c.shift == 0 && c.nz) = true
        · simp only [h0nz, ↓reduceIte]
          dsimp only [ValMatches, CursorHolds]
          simp only [Bool.and_eq_true, beq_iff_eq] at h0nz
          obtain ⟨hsum, hpos⟩ := h0 h0nz.1
          have hpos' := hpos h0nz.2
          exact ⟨k + 1, hptr, (fun hf => by cases hf), (fun hf => by cases hf),
            (fun _ => ⟨by omega, hpos', by omega⟩), Or.inr (Or.inr rfl)⟩
        · simp [h0nz, ValMatches]
    · simp only [hst, Bool.false_eq_true, ↓reduceIte]
      by_cases hz : delta == 0
      · have hdeq : delta = 0 := beq_iff_eq.mp hz
        subst hdeq
        simp only [beq_self_eq_true, ↓reduceIte]
        simpa [BitVec.add_zero] using hm
      · simp [hz, ValMatches]

theorem addWithCarry64_add (x y : BitVec 64) :
    (AddWithCarry64 x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp only [AddWithCarry64, Bool.false_eq_true, ↓reduceIte, BitVec.zero_add,
    BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add]
  have hx := x.isLt; have hy := y.isLt
  rw [Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : y.toNat + x.toNat < 2 ^ 65), Nat.add_comm]

theorem addWithCarry64_sub (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  apply BitVec.eq_of_toNat_eq
  simp only [AddWithCarry64, ↓reduceIte, BitVec.truncate, BitVec.zeroExtend,
    BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_ofNat]
  have hx := x.isLt; have hy := y.isLt
  rw [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 - y.toNat < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 - y.toNat + x.toNat < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 65),
    Nat.mod_eq_of_lt (by omega : 1 + (2 ^ 64 - 1 - y.toNat + x.toNat) < 2 ^ 65)]
  congr 1; omega

theorem addWithCarry64_sub_z (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.z = (x - y == 0#64) := by
  have h1 := addWithCarry64_sub x y
  simp only [AddWithCarry64] at h1 ⊢
  rw [h1]

theorem addWithCarry64_cmp_c (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  simp only [AddWithCarry64, ↓reduceIte, BitVec.msb_eq_decide]
  have hx := x.isLt; have hy := y.isLt
  have hsum : (1#65 + (BitVec.zeroExtend 65 (~~~y) + BitVec.zeroExtend 65 x)).toNat =
      1 + (2 ^ 64 - 1 - y.toNat + x.toNat) := by
    simp only [BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 - y.toNat < 2 ^ 65),
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 65),
      Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 - y.toNat + x.toNat < 2 ^ 65),
      Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 65),
      Nat.mod_eq_of_lt (by omega : 1 + (2 ^ 64 - 1 - y.toNat + x.toNat) < 2 ^ 65)]
  rw [hsum]
  by_cases hle : y.toNat ≤ x.toNat <;> simp [hle] <;> omega

theorem rel_stepCursorsDec {OsExt VmExt : Type} [VmMeta VmExt]
    {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64} {abs : AbsState}
    (hrel : OriginStateRel s0 codeBase abs s) {idx : BitVec 5} (hne31 : idx ≠ 31#5) :
    let (res, optPs) := evalAddSub .W64 .SUBS (s.readReg .W64 (.gpr idx)) 1#64 none
    let s1 := s.writeReg .W64 (.gpr idx) res
    let s2 := match optPs with | some ps => s1.setPState ps | none => s1
    OriginStateRel s0 codeBase (stepCursorsDec abs idx) s2 := by
  simp only [evalAddSub, CpuState.readReg, CpuState.writeReg, ↓reduceIte]
  have hres := addWithCarry64_sub (s.readReg64 (.gpr idx)) 1#64
  have hz := addWithCarry64_sub_z (s.readReg64 (.gpr idx)) 1#64
  let ps := (AddWithCarry64 (s.readReg64 (.gpr idx)) (~~~1#64) true).2
  let s1 := s.writeReg64 (.gpr idx) (s.readReg64 (.gpr idx) - 1#64)
  let s2 := s1.setPState ps
  rw [hres]
  change OriginStateRel s0 codeBase (stepCursorsDec abs idx) s2
  have hzf : AbsState.isZeroReg (.gpr idx) = false := by
    simp only [AbsState.isZeroReg, beq_eq_false_iff_ne]; exact hne31
  let updVal : AbsVal → AbsVal := fun v =>
    match v with
    | .cursor c =>
        if c.remReg == idx then
          if c.shift == 0 && c.nz then .cursor { c with shift := -1, nz := false }
          else if c.shift == 1 then .cursor { c with shift := 0, nz := false }
          else .top
        else .cursor c
    | v => v
  have hupd : ∀ (val : BitVec 64) (v : AbsVal),
      ValMatches s0 codeBase s val v →
      ValMatches s0 codeBase s2 val (updVal v) := by
    intro val v hm
    dsimp only [updVal]
    cases v with
    | ptr _ _ _ | idx _ _ | constInt _ _ | top => exact hm
    | cursor c =>
      by_cases hrem : c.remReg == idx
      · have hreq : c.remReg = idx := beq_iff_eq.mp hrem
        simp only [hrem, ↓reduceIte]
        have hremSub : 0 < (s.readReg64 (.gpr c.remReg)).toNat →
            (s2.readReg64 (.gpr c.remReg)).toNat = (s.readReg64 (.gpr c.remReg)).toNat - 1 := by
          intro hpos
          change (s1.readReg64 (.gpr c.remReg)).toNat = _
          rw [hreq, readReg64_writeReg64_same _ _ _ hzf]
          have hpos' : 0 < (s.readReg64 (.gpr idx)).toNat := by simpa [hreq] using hpos
          have hlt := (s.readReg64 (.gpr idx)).isLt
          rw [BitVec.toNat_sub]; simp; omega
        by_cases h0nz : (c.shift == 0 && c.nz) = true
        · simp only [h0nz, ↓reduceIte]
          simp only [Bool.and_eq_true, beq_iff_eq] at h0nz
          rcases hm with ⟨k, hval, h0, _, _, _⟩
          obtain ⟨hsum, hpos⟩ := h0 h0nz.1
          have hpos' := hpos h0nz.2
          have hrem' := hremSub hpos'
          refine ⟨k, hval, (fun hf => by cases hf), (fun _ => by dsimp only; rw [hrem']; omega),
            (fun hf => by cases hf), Or.inr (Or.inl rfl)⟩
        · simp only [h0nz, Bool.false_eq_true, ↓reduceIte]
          by_cases hsh1 : c.shift == 1
          · have hsh1' : c.shift = 1 := beq_iff_eq.mp hsh1
            simp only [hsh1, ↓reduceIte]
            rcases hm with ⟨k, hval, _, _, hp1, _⟩
            obtain ⟨hkpos, hpos, hsum⟩ := hp1 hsh1'
            have hrem' := hremSub hpos
            refine ⟨k, hval, (fun _ => ⟨by dsimp only; rw [hrem']; omega, fun hf => by cases hf⟩),
              (fun hf => by cases hf), (fun hf => by cases hf), Or.inl rfl⟩
          · simp [hsh1, ValMatches]
      · simp only [hrem, Bool.false_eq_true, ↓reduceIte]
        change ValMatches s0 codeBase s1 val (.cursor c)
        exact valMatches_of_nonRem_write (fun heq => hrem (beq_iff_eq.mpr heq)) hm
  refine ⟨hrel.tbi0_eq, ?_, ?_, ?_, (fun _ _ hc => nomatch hc)⟩
  · intro p hp
    simp only [stepCursorsDec, AbsState.setReg, hzf, Bool.false_eq_true, ↓reduceIte,
      AbsState.eraseReg, List.mem_filter, List.mem_filterMap] at hp
    rcases hp with ⟨⟨q, hqmem, hqmap⟩, hneB⟩
    change (match updVal q.2 with | .top => none | v' => some (q.1, v')) = some p at hqmap
    cases hv' : updVal q.2 with
    | top => rw [hv'] at hqmap; cases hqmap
    | ptr _ _ _ | cursor _ | idx _ _ | constInt _ _ =>
      rw [hv'] at hqmap
      have hpEq : (q.1, updVal q.2) = p := by rw [hv']; exact Option.some.inj hqmap
      have hp1 : p.1 = q.1 := (congrArg Prod.fst hpEq).symm
      have hp2 : p.2 = updVal q.2 := (congrArg Prod.snd hpEq).symm
      have hne : q.1 ≠ .gpr idx := fun heq => by
        rw [hp1, heq] at hneB
        simp [bne, (reg_beq_eq_true_iff _ _).mpr rfl] at hneB
      have hread : s2.readReg64 p.1 = s.readReg64 q.1 := by
        rw [hp1]; change s1.readReg64 q.1 = s.readReg64 q.1
        exact readReg64_writeReg64_ne _ _ _ _ hne
      rw [hread, hp2]
      exact hupd (s.readReg64 q.1) q.2 (hrel.regs_ok q hqmem)
  · intro p hp
    simp only [stepCursorsDec, AbsState.setReg, hzf, Bool.false_eq_true, ↓reduceIte,
      List.mem_filterMap] at hp
    rcases hp with ⟨q, hqmem, hqmap⟩
    change (match updVal q.2 with | .top => none | v' => some (q.1, v')) = some p at hqmap
    cases hv' : updVal q.2 with
    | top => rw [hv'] at hqmap; cases hqmap
    | ptr _ _ _ | cursor _ | idx _ _ | constInt _ _ =>
      rw [hv'] at hqmap
      have hpEq : (q.1, updVal q.2) = p := by rw [hv']; exact Option.some.inj hqmap
      have hp1 : p.1 = q.1 := (congrArg Prod.fst hpEq).symm
      have hp2 : p.2 = updVal q.2 := (congrArg Prod.snd hpEq).symm
      obtain ⟨hb1, hb2, hunt, hval⟩ := hrel.spills_ok q hqmem
      rw [hp1, hp2]
      exact ⟨hb1, hb2, hunt, fun hcr => hupd _ q.2 (hval hcr)⟩
  · intro r hr
    simp only [stepCursorsDec, Option.some.injEq] at hr
    rw [← hr]
    change ps.z = (s1.readReg64 (.gpr idx) == 0#64)
    rw [readReg64_writeReg64_same _ _ _ hzf]
    exact hz

theorem rel_markCursorsNz {OsExt VmExt : Type} [VmMeta VmExt]
    {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64} {abs : AbsState}
    (hrel : OriginStateRel s0 codeBase abs s) {remIdx : BitVec 5}
    (hnz : s.readReg64 (.gpr remIdx) ≠ 0#64) :
    OriginStateRel s0 codeBase (markCursorsNz abs remIdx) s := by
  have hpos : 0 < (s.readReg64 (.gpr remIdx)).toNat := by
    by_cases h0 : (s.readReg64 (.gpr remIdx)).toNat = 0
    · exfalso; exact hnz (BitVec.eq_of_toNat_eq h0)
    · omega
  have hupd : ∀ val v, ValMatches s0 codeBase s val v →
      ValMatches s0 codeBase s val
        (match v with
         | .cursor c => if c.remReg == remIdx && c.shift == 0 then .cursor { c with nz := true } else .cursor c
         | v => v) := by
    intro val v hm
    cases v with
    | ptr _ _ _ | idx _ _ | constInt _ _ | top => exact hm
    | cursor c =>
      by_cases hc : (c.remReg == remIdx && c.shift == 0) = true
      · simp only [hc, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rcases hm with ⟨k, hval, h0, hm1, hp1, hd⟩
        obtain ⟨hsum, _⟩ := h0 hc.2
        refine ⟨k, hval, (fun _ => ⟨hsum, fun _ => by simpa [hc.1] using hpos⟩),
          hm1, hp1, hd⟩
      · simp [hc, hm]
  refine ⟨hrel.tbi0_eq, ?_, ?_, hrel.flagsZ_ok, hrel.flagsCmp_ok⟩
  · intro p hp
    simp only [markCursorsNz, List.mem_map] at hp
    rcases hp with ⟨q, hqmem, rfl⟩
    exact hupd _ _ (hrel.regs_ok q hqmem)
  · intro p hp
    simp only [markCursorsNz, List.mem_map] at hp
    rcases hp with ⟨q, hqmem, rfl⟩
    obtain ⟨hb1, hb2, hunt, hval⟩ := hrel.spills_ok q hqmem
    exact ⟨hb1, hb2, hunt, fun hcr => hupd _ _ (hval hcr)⟩

theorem rel_markIdxLt {OsExt VmExt : Type} [VmMeta VmExt]
    {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64} {abs : AbsState}
    (hrel : OriginStateRel s0 codeBase abs s) {i n : BitVec 5}
    (hlt : (s.readReg64 (.gpr i)).toNat < (s0.readReg64 (.gpr n)).toNat) :
    OriginStateRel s0 codeBase (markIdxLt abs i n) s := by
  refine ⟨hrel.tbi0_eq, ?_, ?_, hrel.flagsZ_ok, hrel.flagsCmp_ok⟩
  · intro p hp
    simp only [markIdxLt, AbsState.setReg] at hp
    split at hp
    · exact hrel.regs_ok p hp
    · simp only [List.mem_cons, AbsState.eraseReg, List.mem_filter] at hp
      rcases hp with rfl | ⟨hmem, _⟩
      · change (s.readReg64 (.gpr i)).toNat + 1 ≤ (s0.readReg64 (.gpr n)).toNat
        omega
      · exact hrel.regs_ok p hmem
  · intro p hp
    simp only [markIdxLt, AbsState.setReg] at hp
    split at hp
    · exact hrel.spills_ok p hp
    · exact hrel.spills_ok p hp

/-! ## 4. Store Policy & Spill Soundness -/

theorem policyAllowsBaseOff_sound {OsExt VmExt : Type}
    {policy : WritePolicy} {s0 s : CpuState OsExt VmExt} {codeBase baseVal : BitVec 64}
    {v : AbsVal} {off : Int} {width : Nat}
    (hallow : policyAllowsBaseOff policy v off width = true)
    (hm : ValMatches s0 codeBase s baseVal v) :
    ∀ k : Nat, k < width →
      inWritePolicy policy s0 codeBase (baseVal + BitVec.ofInt 64 off + BitVec.ofNat 64 k) := by
  intro k hk
  cases v with
  | ptr orig lo hi =>
    simp only [policyAllowsBaseOff, List.any_eq_true] at hallow
    rcases hallow with ⟨r, hrMem, hrAllow⟩
    refine ⟨r, hrMem, ?_⟩
    cases r with
    | dyn _ _ _ => simp [WriteRegion.allowsPtr] at hrAllow
    | fixed rOrig rLo rHi =>
      simp only [WriteRegion.allowsPtr, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrAllow
      rcases hrAllow with ⟨⟨rfl, _⟩, h1, h2⟩
      rcases hm with ⟨d, hd1, hd2, hbv⟩
      refine ⟨d + off + (k : Int), by omega, by omega, ?_⟩
      have hkInt : BitVec.ofNat 64 k = BitVec.ofInt 64 (k : Int) := by rw [← BitVec.ofInt_natCast]
      rw [hbv, hkInt, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofInt_add, ← BitVec.ofInt_add]
      congr 2; omega
  | cursor c =>
    simp only [policyAllowsBaseOff, List.any_eq_true] at hallow
    rcases hallow with ⟨r, hrMem, hrAllow⟩
    refine ⟨r, hrMem, ?_⟩
    cases r with
    | fixed _ _ _ => simp [WriteRegion.allowsCursor] at hrAllow
    | dyn rOrig rLen rStride =>
      simp only [WriteRegion.allowsCursor, Bool.and_eq_true, Bool.or_eq_true,
        beq_iff_eq, decide_eq_true_eq] at hrAllow
      rcases hrAllow with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, _⟩, hoff0, hoffW⟩, hshCond⟩
      rcases hm with ⟨idx, hbv, h0, hm1, _, _⟩
      have hidxLt : idx < (s0.readReg64 (.gpr c.lenReg)).toNat := by
        rcases hshCond with hsm1 | ⟨hs0, hnz⟩
        · have := hm1 hsm1; omega
        · obtain ⟨hsum, hpos⟩ := h0 hs0
          have := hpos hnz; omega
      have hoffNat : off.toNat + k < c.stride := by omega
      have hbound : idx * c.stride + (off.toNat + k) < (s0.readReg64 (.gpr c.lenReg)).toNat * c.stride := by
        have h1 : (idx + 1) * c.stride ≤ (s0.readReg64 (.gpr c.lenReg)).toNat * c.stride :=
          Nat.mul_le_mul_right c.stride (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      refine ⟨idx * c.stride + (off.toNat + k), hbound, ?_⟩
      have hoffEq : BitVec.ofInt 64 off = BitVec.ofNat 64 off.toNat := by
        rw [← BitVec.ofInt_natCast]; congr 1; omega
      rw [hbv, hoffEq, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  | idx _ _ | constInt _ _ | top => simp [policyAllowsBaseOff] at hallow

theorem policyAllowsAddr_sound {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    {abs : AbsState} {addr : AddrMode} {width : Nat}
    (hallow : policyAllowsAddr policy abs addr width = true)
    (hrel : OriginStateRel s0 codeBase abs s) :
    ∀ k : Nat, k < width →
      inWritePolicy policy s0 codeBase ((evalAddrMode s addr).1 + BitVec.ofNat 64 k) := by
  cases addr with
  | Offset base off | UnscaledOffset base off | PreIndex base off =>
    have hof : off = BitVec.ofInt 64 off.toInt := (@BitVec.ofInt_toInt 64 off).symm
    intro k hk
    dsimp only [evalAddrMode]
    rw [hof]
    exact policyAllowsBaseOff_sound hallow (getReg_matches hrel base) k hk
  | PostIndex base _ =>
    intro k hk
    dsimp only [evalAddrMode]
    have h := policyAllowsBaseOff_sound hallow (getReg_matches hrel base) k hk
    simpa [BitVec.add_zero] using h
  | RegOffset base index ext amount =>
    dsimp only [policyAllowsAddr] at hallow
    cases hbase : abs.getReg base with
    | ptr orig lo hi =>
      rw [hbase] at hallow
      by_cases hext : (ext == .UXTX && amount ≤ 4) = true
      · simp only [hext, ↓reduceIte] at hallow
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hext
        have hextEq : ext = .UXTX := by cases ext <;> first | rfl | exact absurd hext.1 (by decide)
        have hamt : amount ≤ 4 := hext.2
        subst hextEq
        have hbMatch := getReg_matches hrel base
        rw [hbase] at hbMatch
        rcases hbMatch with ⟨db, hdb1, hdb2, hbEq⟩
        cases hidx : abs.getReg index with
        | idx lenReg ltBound =>
          cases ltBound with
          | false => rw [hidx] at hallow; cases hallow
          | true =>
            rw [hidx] at hallow
            simp only [List.any_eq_true] at hallow
            rcases hallow with ⟨r, hrMem, hrAllow⟩
            intro k hk
            refine ⟨r, hrMem, ?_⟩
            cases r with
            | fixed _ _ _ => simp [WriteRegion.allowsIndexed] at hrAllow
            | dyn rOrig rLen rStride =>
              simp only [WriteRegion.allowsIndexed, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrAllow
              rcases hrAllow with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, _⟩, hlo0, hhiW⟩
              have hiMatch := getReg_matches hrel index
              rw [hidx] at hiMatch
              simp only [ValMatches, ↓reduceIte] at hiMatch
              have hdbNat : db.toNat + k < 2 ^ amount := by omega
              have hidxLt : (s.readReg64 index).toNat < (s0.readReg64 (.gpr lenReg)).toNat := by omega
              have hbound : (s.readReg64 index).toNat * 2 ^ amount + (db.toNat + k) <
                  (s0.readReg64 (.gpr lenReg)).toNat * 2 ^ amount := by
                have h1 : ((s.readReg64 index).toNat + 1) * 2 ^ amount ≤
                    (s0.readReg64 (.gpr lenReg)).toNat * 2 ^ amount :=
                  Nat.mul_le_mul_right (2 ^ amount) (by omega)
                rw [Nat.add_mul, Nat.one_mul] at h1
                omega
              refine ⟨(s.readReg64 index).toNat * 2 ^ amount + (db.toNat + k), hbound, ?_⟩
              dsimp only [evalAddrMode, extendVal]
              have hsh : s.readReg64 index <<< amount = BitVec.ofNat 64 ((s.readReg64 index).toNat * 2 ^ amount) := by
                apply BitVec.eq_of_toNat_eq
                simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
              have hdbEq : BitVec.ofInt 64 db = BitVec.ofNat 64 db.toNat := by
                rw [← BitVec.ofInt_natCast]; congr 1; omega
              rw [hbEq, hsh, hdbEq, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
                ← BitVec.ofNat_add]
              congr 2; omega
        | constInt ilo ihi =>
          rw [hidx] at hallow
          simp only [List.any_eq_true] at hallow
          rcases hallow with ⟨r, hrMem, hrAllow⟩
          intro k hk
          refine ⟨r, hrMem, ?_⟩
          cases r with
          | dyn _ _ _ => simp [WriteRegion.allowsPtr] at hrAllow
          | fixed rOrig rLo rHi =>
            simp only [WriteRegion.allowsPtr, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrAllow
            rcases hrAllow with ⟨⟨rfl, _⟩, h1, h2⟩
            have hiMatch := getReg_matches hrel index
            rw [hidx] at hiMatch
            rcases hiMatch with ⟨ni, hni1, hni2, hiEq⟩
            have hsc : (0 : Int) ≤ ((2 ^ amount : Nat) : Int) := Int.natCast_nonneg _
            have hmul1 : ilo * ((2 ^ amount : Nat) : Int) ≤ ni * ((2 ^ amount : Nat) : Int) :=
              Int.mul_le_mul_of_nonneg_right hni1 hsc
            have hmul2 : ni * ((2 ^ amount : Nat) : Int) ≤ ihi * ((2 ^ amount : Nat) : Int) :=
              Int.mul_le_mul_of_nonneg_right hni2 hsc
            refine ⟨db + ni * ((2 ^ amount : Nat) : Int) + (k : Int), by omega, by omega, ?_⟩
            dsimp only [evalAddrMode, extendVal]
            have hsh : BitVec.ofInt 64 ni <<< amount = BitVec.ofInt 64 (ni * ((2 ^ amount : Nat) : Int)) := by
              have h2lt : 2 ^ amount < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
              have hpow : (BitVec.ofInt 64 ni) <<< amount = BitVec.ofInt 64 ni * BitVec.ofNat 64 (2 ^ amount) := by
                apply BitVec.eq_of_toNat_eq
                simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul, Nat.mod_eq_of_lt h2lt]
              rw [hpow, ← BitVec.ofInt_natCast, ← BitVec.ofInt_mul]
            have hkInt : BitVec.ofNat 64 k = BitVec.ofInt 64 (k : Int) := by rw [← BitVec.ofInt_natCast]
            rw [hbEq, hiEq, hsh, hkInt, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofInt_add,
              ← BitVec.ofInt_add]
            congr 2; omega
        | ptr _ _ _ | cursor _ | top => rw [hidx] at hallow; cases hallow
      · simp [hext] at hallow
    | cursor _ | idx _ _ | constInt _ _ | top => rw [hbase] at hallow; cases hallow

private theorem stackStoreRange?_sound {OsExt VmExt : Type} [VmMeta VmExt]
    {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64} {abs : AbsState}
    {addr : AddrMode} {lo hi : Int}
    (hr : stackStoreRange? abs addr = some (lo, hi))
    (hrel : OriginStateRel s0 codeBase abs s) :
    ∃ d : Int, lo ≤ d ∧ d ≤ hi ∧ (evalAddrMode s addr).1 = s0.sp + BitVec.ofInt 64 d := by
  cases addr with
  | Offset base off | UnscaledOffset base off | PreIndex base off =>
    dsimp only [stackStoreRange?] at hr
    cases hb : abs.getReg base with
    | ptr orig bLo bHi =>
      cases orig with
      | sp =>
        rw [hb] at hr; simp only [Option.some.injEq, Prod.mk.injEq] at hr
        rcases hr with ⟨rfl, rfl⟩
        have hm := getReg_matches hrel base; rw [hb] at hm
        rcases hm with ⟨d, hd1, hd2, heq⟩
        refine ⟨d + off.toInt, by omega, by omega, ?_⟩
        dsimp only [evalAddrMode]
        rw [heq, BitVec.add_assoc, BitVec.ofInt_add, BitVec.ofInt_toInt]; rfl
      | reg _ | pcRel => rw [hb] at hr; cases hr
    | cursor _ | idx _ _ | constInt _ _ | top => rw [hb] at hr; cases hr
  | PostIndex base _ =>
    dsimp only [stackStoreRange?] at hr
    cases hb : abs.getReg base with
    | ptr orig bLo bHi =>
      cases orig with
      | sp =>
        rw [hb] at hr; simp only [Option.some.injEq, Prod.mk.injEq] at hr
        rcases hr with ⟨rfl, rfl⟩
        have hm := getReg_matches hrel base; rw [hb] at hm
        rcases hm with ⟨d, hd1, hd2, heq⟩
        exact ⟨d, hd1, hd2, heq⟩
      | reg _ | pcRel => rw [hb] at hr; cases hr
    | cursor _ | idx _ _ | constInt _ _ | top => rw [hb] at hr; cases hr
  | RegOffset base index ext amount =>
    dsimp only [stackStoreRange?] at hr
    cases hb : abs.getReg base with
    | ptr orig bLo bHi =>
      cases orig with
      | sp =>
        cases hi' : abs.getReg index with
        | constInt ilo ihi =>
          rw [hb, hi'] at hr
          by_cases hext : (ext == .UXTX && amount ≤ 4) = true
          · simp only [hext, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hr
            rcases hr with ⟨rfl, rfl⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hext
            have hextEq : ext = .UXTX := by cases ext <;> first | rfl | exact absurd hext.1 (by decide)
            have hamt : amount ≤ 4 := hext.2
            subst hextEq
            have hmb := getReg_matches hrel base; rw [hb] at hmb
            have hmi := getReg_matches hrel index; rw [hi'] at hmi
            rcases hmb with ⟨db, hdb1, hdb2, hbEq⟩
            rcases hmi with ⟨ni, hni1, hni2, hiEq⟩
            have hsc : (0 : Int) ≤ ((2 ^ amount : Nat) : Int) := Int.natCast_nonneg _
            have hmul1 : ilo * ((2 ^ amount : Nat) : Int) ≤ ni * ((2 ^ amount : Nat) : Int) :=
              Int.mul_le_mul_of_nonneg_right hni1 hsc
            have hmul2 : ni * ((2 ^ amount : Nat) : Int) ≤ ihi * ((2 ^ amount : Nat) : Int) :=
              Int.mul_le_mul_of_nonneg_right hni2 hsc
            refine ⟨db + ni * ((2 ^ amount : Nat) : Int), by omega, by omega, ?_⟩
            dsimp only [evalAddrMode, extendVal]
            have hsh : BitVec.ofInt 64 ni <<< amount = BitVec.ofInt 64 (ni * ((2 ^ amount : Nat) : Int)) := by
              have h2lt : 2 ^ amount < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
              have hpow : (BitVec.ofInt 64 ni) <<< amount = BitVec.ofInt 64 ni * BitVec.ofNat 64 (2 ^ amount) := by
                apply BitVec.eq_of_toNat_eq
                simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul, Nat.mod_eq_of_lt h2lt]
              rw [hpow, ← BitVec.ofInt_natCast, ← BitVec.ofInt_mul]
            rw [hbEq, hiEq, hsh, BitVec.add_assoc, ← BitVec.ofInt_add]; rfl
          · simp [hext] at hr
        | ptr _ _ _ | cursor _ | idx _ _ | top => rw [hb, hi'] at hr; cases hr
      | reg _ | pcRel => rw [hb] at hr; cases hr
    | cursor _ | idx _ _ | constInt _ _ | top => rw [hb] at hr; cases hr

private theorem sp_off_ne_of_disjoint (sp : BitVec 64) {p d : Int} {j k : Nat}
    (hp1 : -AbsState.maxSpillOff ≤ p) (hp2 : p + 8 ≤ AbsState.maxSpillOff)
    (hd1 : -AbsState.maxSpillOff ≤ d) (hd2 : d + (k : Int) < AbsState.maxSpillOff)
    (hj : j < 8) (hdisj : p + 8 ≤ d ∨ d + (k : Int) < p) :
    sp + BitVec.ofInt 64 p + BitVec.ofNat 64 j ≠ sp + BitVec.ofInt 64 d + BitVec.ofNat 64 k := by
  intro heq
  have h1 : BitVec.ofInt 64 (p + (j : Int)) = BitVec.ofInt 64 (d + (k : Int)) := by
    have hsub := congrArg (fun x => x - sp) heq
    have hc : ∀ a : BitVec 64, (sp + a) - sp = a := fun a => by rw [BitVec.add_comm, BitVec.add_sub_cancel]
    have hjI : BitVec.ofNat 64 j = BitVec.ofInt 64 (j : Int) := by rw [← BitVec.ofInt_natCast]
    have hkI : BitVec.ofNat 64 k = BitVec.ofInt 64 (k : Int) := by rw [← BitVec.ofInt_natCast]
    rw [BitVec.add_assoc, BitVec.add_assoc, hjI, hkI, ← BitVec.ofInt_add, ← BitVec.ofInt_add, hc, hc] at hsub
    exact hsub
  have hmod := congrArg BitVec.toInt h1
  have hbd1 : -(2 ^ 63 : Int) ≤ p + (j : Int) ∧ p + (j : Int) < (2 ^ 63 : Int) := by
    unfold AbsState.maxSpillOff at *; omega
  have hbd2 : -(2 ^ 63 : Int) ≤ d + (k : Int) ∧ d + (k : Int) < (2 ^ 63 : Int) := by
    unfold AbsState.maxSpillOff at *; omega
  have hti1 : (BitVec.ofInt 64 (p + (j : Int))).toInt = p + (j : Int) := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hti2 : (BitVec.ofInt 64 (d + (k : Int))).toInt = d + (k : Int) := by
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [hti1, hti2] at hmod
  omega

private theorem mem_read64_eq_of_cells_eq {VmExt : Type} {m1 m2 : Mem VmExt} {a : BitVec 64}
    (h : ∀ k : Nat, k < 8 → m2.cells (a + BitVec.ofNat 64 k) = m1.cells (a + BitVec.ofNat 64 k)) :
    m2.read64 a = m1.read64 a := by
  have hr : ∀ k : Nat, k < 8 → m2.read8 (a + BitVec.ofNat 64 k) = m1.read8 (a + BitVec.ofNat 64 k) :=
    fun k hk => by simp only [Mem.read8, h k hk]
  have h0 := hr 0 (by omega); have h1 := hr 1 (by omega)
  have h2 := hr 2 (by omega); have h3 := hr 3 (by omega)
  have h4 := hr 4 (by omega); have h5 := hr 5 (by omega)
  have h6 := hr 6 (by omega); have h7 := hr 7 (by omega)
  simp only [Mem.read64, BitVec.add_zero] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

theorem mem_read64_write64_self {VmExt : Type} [VmMeta VmExt] (m : Mem VmExt)
    (a val : BitVec 64) :
    (m.write64 a val).read64 a = val := by
  have hne : ∀ (i j : Nat), i < 8 → j < 8 → i ≠ j → a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
    intro i j hi hj hne heq
    have hsub := congrArg (fun x => x - a) heq
    have hc : ∀ b : BitVec 64, (a + b) - a = b := fun b => by rw [BitVec.add_comm, BitVec.add_sub_cancel]
    rw [hc, hc] at hsub
    have htn := congrArg BitVec.toNat hsub
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at htn
    exact hne htn
  have hwr : ∀ (m' : Mem VmExt) (x : BitVec 64) (b : BitVec 8), (m'.write8 x b).read8 x = b := by
    intro m' x b; simp [Mem.read8, Mem.write8]
  have hwo : ∀ (m' : Mem VmExt) (x y : BitVec 64) (b : BitVec 8), y ≠ x → (m'.write8 x b).read8 y = m'.read8 y := by
    intro m' x y b h; simp [Mem.read8, Mem.write8, h]
  have hb : ∀ k : Nat, k < 8 → (m.write64 a val).read8 (a + BitVec.ofNat 64 k) = val.extractLsb' (8 * k) 8 := by
    intro k hk
    unfold Mem.write64
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      repeat (first | rw [hwr] | rw [hwo _ _ _ _ (hne _ _ (by omega) (by omega) (by omega))])
  simp only [Mem.read64]
  have h0 := hb 0 (by omega); have h1 := hb 1 (by omega); have h2 := hb 2 (by omega); have h3 := hb 3 (by omega)
  have h4 := hb 4 (by omega); have h5 := hb 5 (by omega); have h6 := hb 6 (by omega); have h7 := hb 7 (by omega)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h0 : i < 8
  · simp [h0]
  · by_cases h1 : i < 16
    · have : i - 8 < 8 := by omega
      simp [h0, this, show 8 + (i - 8) = i by omega]
    · by_cases h2 : i < 24
      · have : i - 8 - 8 < 8 := by omega
        simp [h0, show ¬(i - 8 < 8) by omega, this, show 16 + (i - 8 - 8) = i by omega]
      · by_cases h3 : i < 32
        · have : i - 8 - 8 - 8 < 8 := by omega
          simp [h0, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
            this, show 24 + (i - 8 - 8 - 8) = i by omega]
        · by_cases h4 : i < 40
          · have : i - 8 - 8 - 8 - 8 < 8 := by omega
            simp [h0, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
              show ¬(i - 8 - 8 - 8 < 8) by omega, this, show 32 + (i - 8 - 8 - 8 - 8) = i by omega]
          · by_cases h5 : i < 48
            · have : i - 8 - 8 - 8 - 8 - 8 < 8 := by omega
              simp [h0, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
                show ¬(i - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 < 8) by omega,
                this, show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega]
            · by_cases h6 : i < 56
              · have : i - 8 - 8 - 8 - 8 - 8 - 8 < 8 := by omega
                simp [h0, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 - 8 - 8 < 8) by omega, this, show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
              · have : i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 := by omega
                simp [h0, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 < 8) by omega,
                  show ¬(i - 8 - 8 - 8 - 8 - 8 < 8) by omega, show ¬(i - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega,
                  this, show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]

private theorem rel_invalidateSpills_mem {OsExt VmExt : Type} [VmMeta VmExt]
    {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64} {abs : AbsState} {m' : Mem VmExt}
    {lo hi : Int} {width : Nat}
    (hrel : OriginStateRel s0 codeBase abs s)
    (hmem : MemCellsAgreeOutside (fun a => ∃ d : Int, lo ≤ d ∧ d < hi + (width : Int) ∧ a = s0.sp + BitVec.ofInt 64 d) s.mem m')
    (_hperm : MemPermsAgree s.mem m') :
    OriginStateRel s0 codeBase (abs.invalidateSpills lo (hi + (width : Int))) (s.setMem m') := by
  unfold AbsState.invalidateSpills
  by_cases hbd : (-AbsState.maxSpillOff ≤ lo && hi + (width : Int) ≤ AbsState.maxSpillOff) = true
  · simp only [hbd, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
    refine ⟨hrel.tbi0_eq, hrel.regs_ok, ?_, hrel.flagsZ_ok, hrel.flagsCmp_ok⟩
    intro p hp
    simp only [List.mem_filter, Bool.or_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hb1, hb2, hunt, hval⟩ := hrel.spills_ok p hp.1
    refine ⟨hb1, hb2, hunt, fun hcr => ?_⟩
    have hcells : ∀ j : Nat, j < 8 →
        m'.cells (s0.sp + BitVec.ofInt 64 p.1 + BitVec.ofNat 64 j) =
          s.mem.cells (s0.sp + BitVec.ofInt 64 p.1 + BitVec.ofNat 64 j) := by
      intro j hj
      apply hmem
      rintro ⟨d, hd1, hd2, heq⟩
      have hdisj : p.1 + 8 ≤ d ∨ d < p.1 := by rcases hp.2 with h | h <;> omega
      have hbd1 : -AbsState.maxSpillOff ≤ lo := hbd.1
      have hbd2 : hi + (width : Int) ≤ AbsState.maxSpillOff := hbd.2
      exact sp_off_ne_of_disjoint s0.sp (d := d) (k := 0) hb1 hb2 (by omega) (by omega) hj
        (by rcases hdisj with h | h; exact Or.inl h; exact Or.inr (by omega))
        (by simpa [BitVec.add_zero] using heq)
    have hcr0 : s.mem.canRead (s0.sp + BitVec.ofInt 64 p.1) 8 = true := by
      have hsame : ∀ j : Nat, j < 8 →
          m'.perm (s0.sp + BitVec.ofInt 64 p.1 + BitVec.ofNat 64 j) =
            s.mem.perm (s0.sp + BitVec.ofInt 64 p.1 + BitVec.ofNat 64 j) ∧
          m'.metaReadable (s0.sp + BitVec.ofInt 64 p.1 + BitVec.ofNat 64 j) =
            s.mem.metaReadable (s0.sp + BitVec.ofInt 64 p.1 + BitVec.ofNat 64 j) := by
        intro j hj
        have hc := hcells j hj
        exact ⟨by simp [Mem.perm, hc], by simp [Mem.metaReadable, hc]⟩
      have hloopPerm : ∀ (k : Nat) (a : BitVec 64),
          (∀ j : Nat, j < k → m'.perm (a + BitVec.ofNat 64 j) = s.mem.perm (a + BitVec.ofNat 64 j)) →
          m'.allPerm (fun p => p.r) a k = s.mem.allPerm (fun p => p.r) a k := by
        intro k; induction k with
        | zero => intro _ _; rfl
        | succ k ih =>
          intro a hkj
          simp only [Mem.allPerm]
          have h0 : m'.perm a = s.mem.perm a := by simpa [BitVec.add_zero] using hkj 0 (by omega)
          rw [h0]
          congr 1
          exact ih (a + 1#64) (fun j hj => by
            rw [BitVec.add_assoc, show (1#64 : BitVec 64) + BitVec.ofNat 64 j = BitVec.ofNat 64 (j + 1) by
              rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm]]
            exact hkj (j + 1) (by omega))
      have hloopMeta : ∀ (k : Nat) (a : BitVec 64),
          (∀ j : Nat, j < k → m'.metaReadable (a + BitVec.ofNat 64 j) = s.mem.metaReadable (a + BitVec.ofNat 64 j)) →
          m'.allMetaReadable a k = s.mem.allMetaReadable a k := by
        intro k; induction k with
        | zero => intro _ _; rfl
        | succ k ih =>
          intro a hkj
          simp only [Mem.allMetaReadable]
          have h0 : m'.metaReadable a = s.mem.metaReadable a := by simpa [BitVec.add_zero] using hkj 0 (by omega)
          rw [h0]
          congr 1
          exact ih (a + 1#64) (fun j hj => by
            rw [BitVec.add_assoc, show (1#64 : BitVec 64) + BitVec.ofNat 64 j = BitVec.ofNat 64 (j + 1) by
              rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm]]
            exact hkj (j + 1) (by omega))
      have hcrEq : m'.canRead (s0.sp + BitVec.ofInt 64 p.1) 8 = s.mem.canRead (s0.sp + BitVec.ofInt 64 p.1) 8 := by
        simp only [Mem.canRead]
        rw [hloopPerm 8 _ (fun j hj => (hsame j hj).1), hloopMeta 8 _ (fun j hj => (hsame j hj).2)]
      rw [← hcrEq]; exact hcr
    change ValMatches s0 codeBase (s.setMem m') (m'.read64 (s0.sp + BitVec.ofInt 64 p.1)) p.2
    rw [mem_read64_eq_of_cells_eq hcells]
    exact hval hcr0
  · simp only [hbd, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hrel.tbi0_eq, hrel.regs_ok, (fun _ hc => nomatch hc), hrel.flagsZ_ok, hrel.flagsCmp_ok⟩

private theorem rel_setSpill_mem {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    {abs : AbsState} {off : Int} {v : AbsVal} {m' : Mem VmExt}
    (hrel : OriginStateRel s0 codeBase abs s)
    (huntag : PolicyUntagged policy s0 codeBase)
    (hpol : ∀ k : Nat, k < 8 → inWritePolicy policy s0 codeBase (s0.sp + BitVec.ofInt 64 off + BitVec.ofNat 64 k))
    (hcells : MemCellsAgreeOutside (fun a => ∃ d : Int, off ≤ d ∧ d < off + 8 ∧ a = s0.sp + BitVec.ofInt 64 d) s.mem m')
    (hperm : MemPermsAgree s.mem m')
    (hval : ValMatches s0 codeBase s (m'.read64 (s0.sp + BitVec.ofInt 64 off)) v) :
    OriginStateRel s0 codeBase (abs.setSpill off v) (s.setMem m') := by
  have hinv := rel_invalidateSpills_mem (width := 8) hrel hcells hperm
  unfold AbsState.setSpill
  by_cases hbd : (-AbsState.maxSpillOff ≤ off && off + 8 ≤ AbsState.maxSpillOff) = true
  · simp only [hbd, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
    cases v with
    | top => exact hinv
    | ptr _ _ _ | cursor _ | idx _ _ | constInt _ _ =>
      refine ⟨hinv.tbi0_eq, hinv.regs_ok, ?_, hinv.flagsZ_ok, hinv.flagsCmp_ok⟩
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hrest
      · refine ⟨hbd.1, hbd.2, (fun k hk => huntag _ (hpol k hk)), fun _ => hval⟩
      · exact hinv.spills_ok p hrest
  · simp only [hbd, Bool.false_eq_true, ↓reduceIte]
    exact hinv

theorem rel_updateSpillsAfterStore {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    {abs : AbsState} {addr : AddrMode} {width : Nat} {isExact64 : Bool}
    {v : AbsVal} {m' : Mem VmExt}
    (hrel : OriginStateRel s0 codeBase abs s)
    (huntag : PolicyUntagged policy s0 codeBase)
    (hallow : policyAllowsAddr policy abs addr width = true)
    (hcells : MemCellsAgreeOutside (fun a => ∃ k : Nat, k < width ∧ a = (evalAddrMode s addr).1 + BitVec.ofNat 64 k) s.mem m')
    (hperm : MemPermsAgree s.mem m')
    (hExactW : isExact64 = true → width = 8)
    (hval64 : isExact64 = true → ValMatches s0 codeBase s (m'.read64 (evalAddrMode s addr).1) v) :
    OriginStateRel s0 codeBase (updateSpillsAfterStore abs addr width isExact64 v) (s.setMem m') := by
  unfold updateSpillsAfterStore
  cases hsr : stackStoreRange? abs addr with
  | none =>
    exact ⟨hrel.tbi0_eq, hrel.regs_ok, (fun _ hc => nomatch hc), hrel.flagsZ_ok, hrel.flagsCmp_ok⟩
  | some rng =>
    rcases rng with ⟨lo, hi⟩
    obtain ⟨d, hd1, hd2, hea⟩ := stackStoreRange?_sound hsr hrel
    have hcellsSp : MemCellsAgreeOutside
        (fun a => ∃ d' : Int, lo ≤ d' ∧ d' < hi + (width : Int) ∧ a = s0.sp + BitVec.ofInt 64 d') s.mem m' := by
      intro a ha
      apply hcells
      rintro ⟨k, hk, heq⟩
      apply ha
      refine ⟨d + (k : Int), by omega, by omega, ?_⟩
      have hkI : BitVec.ofNat 64 k = BitVec.ofInt 64 (k : Int) := by rw [← BitVec.ofInt_natCast]
      rw [heq, hea, hkI, BitVec.add_assoc, ← BitVec.ofInt_add]
    by_cases hex : (isExact64 && (lo == hi)) = true
    · simp only [hex, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hex
      rcases hex with ⟨rfl, rfl⟩
      have hw8 : width = 8 := hExactW rfl
      subst hw8
      have hdeq : d = lo := by omega
      subst hdeq
      refine rel_setSpill_mem hrel huntag ?_ hcellsSp hperm (by rw [← hea]; exact hval64 rfl)
      intro k hk
      rw [← hea]
      exact policyAllowsAddr_sound hallow hrel k hk
    · simp only [hex, Bool.false_eq_true, ↓reduceIte]
      exact rel_invalidateSpills_mem hrel hcellsSp hperm

theorem rel_updateSpillsAfterPairStore {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    {abs : AbsState} {addr : AddrMode} {elemBytes : Nat} {isExact64 : Bool}
    {v1 v2 : AbsVal} {m1 m2 : Mem VmExt}
    (hrel : OriginStateRel s0 codeBase abs s)
    (huntag : PolicyUntagged policy s0 codeBase)
    (hallow : policyAllowsAddr policy abs addr (2 * elemBytes) = true)
    (hcells1 : MemCellsAgreeOutside (fun a => ∃ k : Nat, k < elemBytes ∧ a = (evalAddrMode s addr).1 + BitVec.ofNat 64 k) s.mem m1)
    (hperm1 : MemPermsAgree s.mem m1)
    (hcells2 : MemCellsAgreeOutside (fun a => ∃ k : Nat, k < elemBytes ∧ a = (evalAddrMode s addr).1 + BitVec.ofNat 64 elemBytes + BitVec.ofNat 64 k) m1 m2)
    (hperm2 : MemPermsAgree m1 m2)
    (hExactW : isExact64 = true → elemBytes = 8)
    (hval1 : isExact64 = true → ValMatches s0 codeBase s (m1.read64 (evalAddrMode s addr).1) v1)
    (hval2 : isExact64 = true → ValMatches s0 codeBase s (m2.read64 ((evalAddrMode s addr).1 + 8#64)) v2) :
    OriginStateRel s0 codeBase
      (updateSpillsAfterPairStore abs addr elemBytes isExact64 v1 v2) (s.setMem m2) := by
  unfold updateSpillsAfterPairStore
  cases hsr : stackStoreRange? abs addr with
  | none =>
    exact ⟨hrel.tbi0_eq, hrel.regs_ok, (fun _ hc => nomatch hc), hrel.flagsZ_ok, hrel.flagsCmp_ok⟩
  | some rng =>
    rcases rng with ⟨lo, hi⟩
    obtain ⟨d, hd1, hd2, hea⟩ := stackStoreRange?_sound hsr hrel
    by_cases hex : (isExact64 && (lo == hi)) = true
    · simp only [hex, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hex
      rcases hex with ⟨rfl, hLoHi⟩
      have he8 : elemBytes = 8 := hExactW rfl
      subst he8
      have hdeq : d = lo := by omega
      rw [hdeq] at hea
      have hcellsSp1 : MemCellsAgreeOutside
          (fun a => ∃ d' : Int, lo ≤ d' ∧ d' < lo + 8 ∧ a = s0.sp + BitVec.ofInt 64 d') s.mem m1 := by
        intro a ha; apply hcells1; rintro ⟨k, hk, heq⟩; apply ha
        refine ⟨lo + (k : Int), by omega, by omega, ?_⟩
        have hkI : BitVec.ofNat 64 k = BitVec.ofInt 64 (k : Int) := by rw [← BitVec.ofInt_natCast]
        rw [heq, hea, hkI, BitVec.add_assoc, ← BitVec.ofInt_add]
      have hrel1 : OriginStateRel s0 codeBase (abs.setSpill lo v1) (s.setMem m1) :=
        rel_setSpill_mem hrel huntag
          (fun k hk => by rw [← hea]; exact policyAllowsAddr_sound hallow hrel k (by omega))
          hcellsSp1 hperm1 (by rw [← hea]; exact hval1 rfl)
      have hea8 : (evalAddrMode s addr).1 + 8#64 = s0.sp + BitVec.ofInt 64 (lo + 8) := by
        rw [hea, BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofInt 64 8 from rfl, ← BitVec.ofInt_add]
      have hcellsSp2 : MemCellsAgreeOutside
          (fun a => ∃ d' : Int, lo + 8 ≤ d' ∧ d' < lo + 8 + 8 ∧ a = s0.sp + BitVec.ofInt 64 d') m1 m2 := by
        intro a ha; apply hcells2; rintro ⟨k, hk, heq⟩; apply ha
        refine ⟨lo + 8 + (k : Int), by omega, by omega, ?_⟩
        have hkI : BitVec.ofNat 64 k = BitVec.ofInt 64 (k : Int) := by rw [← BitVec.ofInt_natCast]
        rw [heq, show BitVec.ofNat 64 8 = 8#64 from rfl, hea8, hkI, BitVec.add_assoc, ← BitVec.ofInt_add]
      have hpol2 : ∀ k : Nat, k < 8 →
          inWritePolicy policy s0 codeBase (s0.sp + BitVec.ofInt 64 (lo + 8) + BitVec.ofNat 64 k) := by
        intro k hk
        rw [← hea8, BitVec.add_assoc,
          show (8#64 : BitVec 64) + BitVec.ofNat 64 k = BitVec.ofNat 64 (8 + k) by
            rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]]
        exact policyAllowsAddr_sound hallow hrel (8 + k) (by omega)
      have hrel2 := rel_setSpill_mem hrel1 huntag hpol2 hcellsSp2 hperm2
        (by rw [← hea8]; exact hval2 rfl)
      exact hrel2
    · simp only [hex, Bool.false_eq_true, ↓reduceIte]
      have hcellsAll : MemCellsAgreeOutside
          (fun a => ∃ d' : Int, lo ≤ d' ∧ d' < hi + ((2 * elemBytes : Nat) : Int) ∧ a = s0.sp + BitVec.ofInt 64 d')
          s.mem m2 := by
        refine memCellsAgreeOutside_trans (m1 := m1) ?_ ?_
        · intro a ha; apply hcells1; rintro ⟨k, hk, heq⟩; apply ha
          refine ⟨d + (k : Int), by omega, by omega, ?_⟩
          have hkI : BitVec.ofNat 64 k = BitVec.ofInt 64 (k : Int) := by rw [← BitVec.ofInt_natCast]
          rw [heq, hea, hkI, BitVec.add_assoc, ← BitVec.ofInt_add]
        · intro a ha; apply hcells2; rintro ⟨k, hk, heq⟩; apply ha
          refine ⟨d + (elemBytes : Int) + (k : Int), by omega, by omega, ?_⟩
          have heI : BitVec.ofNat 64 elemBytes = BitVec.ofInt 64 (elemBytes : Int) := by rw [← BitVec.ofInt_natCast]
          have hkI : BitVec.ofNat 64 k = BitVec.ofInt 64 (k : Int) := by rw [← BitVec.ofInt_natCast]
          rw [heq, hea, heI, hkI, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofInt_add, ← BitVec.ofInt_add]
          congr 2; omega
      exact rel_invalidateSpills_mem (width := 2 * elemBytes) hrel hcellsAll (memPermsAgree_trans hperm1 hperm2)

theorem rel_applyWriteback {OsExt VmExt : Type} [VmMeta VmExt]
    {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64} {abs : AbsState} {addr : AddrMode}
    (hrel : OriginStateRel s0 codeBase abs s) :
    let s1 := match (evalAddrMode s addr).2 with
      | some (base, newBase) => s.writeReg64 base newBase
      | none => s
    OriginStateRel s0 codeBase (applyWriteback abs addr) s1 := by
  cases addr with
  | Offset _ _ | UnscaledOffset _ _ | RegOffset _ _ _ _ => exact hrel
  | PreIndex base off | PostIndex base off =>
    dsimp only [evalAddrMode, applyWriteback]
    have hof : s.readReg64 base + off = s.readReg64 base + BitVec.ofInt 64 off.toInt := by
      rw [BitVec.ofInt_toInt]
    rw [hof]
    exact rel_setRegAndDrop hrel base _ _ (shiftAbsVal_sound (getReg_matches hrel base))

theorem stripCursor_matches {OsExt VmExt : Type} {s0 s s' : CpuState OsExt VmExt}
    {codeBase val : BitVec 64} {v : AbsVal} (hm : ValMatches s0 codeBase s val v) :
    ValMatches s0 codeBase s' val (stripCursor v) := by
  cases v with
  | cursor _ => trivial
  | ptr _ _ _ | idx _ _ | constInt _ _ | top => exact hm

theorem lookupStackLoad64_sound {OsExt VmExt : Type} [VmMeta VmExt]
    {s0 s s' : CpuState OsExt VmExt} {codeBase : BitVec 64} {abs : AbsState} {addr : AddrMode}
    (hrel : OriginStateRel s0 codeBase abs s)
    (hcr : s.mem.canRead (s.untagDataAddr (evalAddrMode s addr).1) 8 = true) :
    ValMatches s0 codeBase s' (s.mem.read64 (s.untagDataAddr (evalAddrMode s addr).1))
      (lookupStackLoad64 abs addr) := by
  unfold lookupStackLoad64
  cases hsr : stackStoreRange? abs addr with
  | none => trivial
  | some rng =>
    rcases rng with ⟨lo, hi⟩
    by_cases heq : lo == hi
    · simp only [heq, ↓reduceIte]
      have hlo : lo = hi := beq_iff_eq.mp heq
      obtain ⟨d, hd1, hd2, hea⟩ := stackStoreRange?_sound hsr hrel
      have hdeq : d = lo := by omega
      subst d
      rw [hea, untagDataAddr_eq_untagAddr, hrel.tbi0_eq] at hcr ⊢
      exact stripCursor_matches (getSpill_matches hrel lo hcr)
    · simp [heq, ValMatches]

theorem lookupStackPairLoad64_sound {OsExt VmExt : Type} [VmMeta VmExt]
    {s0 s s1 s2 : CpuState OsExt VmExt} {codeBase : BitVec 64} {abs : AbsState} {addr : AddrMode}
    (hrel : OriginStateRel s0 codeBase abs s)
    (hcr1 : s.mem.canRead (s.untagDataAddr (evalAddrMode s addr).1) 8 = true)
    (hcr2 : s.mem.canRead (s.untagDataAddr ((evalAddrMode s addr).1 + 8#64)) 8 = true) :
    ValMatches s0 codeBase s1 (s.mem.read64 (s.untagDataAddr (evalAddrMode s addr).1))
      (lookupStackPairLoad64 abs addr).1 ∧
    ValMatches s0 codeBase s2 (s.mem.read64 (s.untagDataAddr ((evalAddrMode s addr).1 + 8#64)))
      (lookupStackPairLoad64 abs addr).2 := by
  unfold lookupStackPairLoad64
  cases hsr : stackStoreRange? abs addr with
  | none => exact ⟨trivial, trivial⟩
  | some rng =>
    rcases rng with ⟨lo, hi⟩
    by_cases heq : lo == hi
    · simp only [heq, ↓reduceIte]
      have hlo : lo = hi := beq_iff_eq.mp heq
      obtain ⟨d, hd1, hd2, hea⟩ := stackStoreRange?_sound hsr hrel
      have hdeq : d = lo := by omega
      subst hdeq
      have hea8 : (evalAddrMode s addr).1 + 8#64 = s0.sp + BitVec.ofInt 64 (d + 8) := by
        rw [hea, BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofInt 64 8 from rfl, ← BitVec.ofInt_add]
      rw [hea, untagDataAddr_eq_untagAddr, hrel.tbi0_eq] at hcr1
      rw [hea8, untagDataAddr_eq_untagAddr, hrel.tbi0_eq] at hcr2
      refine ⟨?_, ?_⟩
      · rw [hea, untagDataAddr_eq_untagAddr, hrel.tbi0_eq]; exact stripCursor_matches (getSpill_matches hrel d hcr1)
      · rw [hea8, untagDataAddr_eq_untagAddr, hrel.tbi0_eq]; exact stripCursor_matches (getSpill_matches hrel (d + 8) hcr2)
    · simp [heq, ValMatches]

theorem rel_after_wb_valMatches {OsExt VmExt : Type} [VmMeta VmExt]
    {s0 s : CpuState OsExt VmExt} {codeBase val : BitVec 64} {addr : AddrMode}
    {v : AbsVal} (hm : ValMatches s0 codeBase s val v) :
    let s1 := match (evalAddrMode s addr).2 with | some (base, newBase) => s.writeReg64 base newBase | none => s
    ValMatches s0 codeBase s1 val
      (match addr with
       | .PreIndex (.gpr idx) _ | .PostIndex (.gpr idx) _ =>
           match v with | .cursor c => if c.remReg == idx then .top else v | _ => v
       | _ => v) := by
  cases addr with
  | Offset _ _ | UnscaledOffset _ _ | RegOffset _ _ _ _ => exact hm
  | PreIndex base off | PostIndex base off =>
    cases base with
    | xzr | sp => exact valMatches_of_nonRem_write (by cases v <;> trivial) hm
    | gpr idx =>
      cases v with
      | ptr _ _ _ | idx _ _ | constInt _ _ | top => exact hm
      | cursor c =>
        by_cases hrem : c.remReg == idx
        · simp [hrem, ValMatches]
        · simp only [hrem, Bool.false_eq_true, ↓reduceIte]
          exact valMatches_of_nonRem_write (fun heq => hrem (beq_iff_eq.mpr heq)) hm

/-! ## 5. Master Single-Instruction Soundness Theorem (`checkInstr_sound`) -/

theorem noMem_ok {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {s0 s s' : CpuState OsExt VmExt} {codeBase : BitVec 64}
    {eff : InstrEffect} (hmem : s'.mem = s.mem)
    (hpost : s'.status = .Running → StepPostRel s0 codeBase s s' eff) :
    MemCellsAgreeOutside (inWritePolicy policy s0 codeBase) s.mem s'.mem ∧
    MemPermsAgree s.mem s'.mem ∧
    (s'.status = .Running → StepPostRel s0 codeBase s s' eff) :=
  ⟨hmem ▸ memCellsAgreeOutside_refl _ _, hmem ▸ memPermsAgree_refl _, hpost⟩

theorem execNoMem_setStatus {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    {eff : InstrEffect} (msg : String) :
    MemCellsAgreeOutside (inWritePolicy policy s0 codeBase) s.mem (s.setStatus (.Exception msg)).mem ∧
    MemPermsAgree s.mem (s.setStatus (.Exception msg)).mem ∧
    ((s.setStatus (.Exception msg)).status = .Running → StepPostRel s0 codeBase s (s.setStatus (.Exception msg)) eff) :=
  noMem_ok rfl (fun h => by cases h)

theorem evalAddrMode_setMem {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (m : Mem VmExt) (addr : AddrMode) :
    evalAddrMode (s.setMem m) addr = evalAddrMode s addr := by
  cases addr <;> rfl

theorem evalAddrMode_storeMem {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (m : Mem VmExt) (addr : AddrMode) :
    evalAddrMode (s.storeMem m) addr = evalAddrMode s addr := by
  cases addr <;> rfl

theorem rel_of_core_eq {OsExt VmExt : Type} [VmMeta VmExt]
    {s0 s1 s2 : CpuState OsExt VmExt} {codeBase : BitVec 64} {abs : AbsState}
    (h : OriginStateRel s0 codeBase abs s1)
    (htbi : s2.tbi0 = s1.tbi0) (hregs : s2.regs = s1.regs) (hsp : s2.sp = s1.sp)
    (hmem : s2.mem = s1.mem) (hps : s2.pstate = s1.pstate) :
    OriginStateRel s0 codeBase abs s2 := by
  have hread : ∀ r, s2.readReg64 r = s1.readReg64 r := by
    intro r; cases r <;> simp [CpuState.readReg64, hregs, hsp]
  have hvm : ∀ v val, ValMatches s0 codeBase s1 val v → ValMatches s0 codeBase s2 val v := by
    intro v val hm
    cases v with
    | top | ptr _ _ _ | idx _ _ | constInt _ _ => exact hm
    | cursor c =>
      rcases hm with ⟨k, hval, h0, hm1, hp1, hd⟩
      exact ⟨k, hval,
        (fun h => by rw [hread]; exact h0 h),
        (fun h => by rw [hread]; exact hm1 h),
        (fun h => by rw [hread]; exact hp1 h), hd⟩
  refine ⟨htbi.trans h.tbi0_eq, ?_, ?_, ?_, ?_⟩
  · intro p hp; rw [hread]; exact hvm p.2 _ (h.regs_ok p hp)
  · intro p hp
    obtain ⟨hb1, hb2, hunt, hval⟩ := h.spills_ok p hp
    exact ⟨hb1, hb2, hunt, fun hcr => by rw [hmem] at hcr ⊢; exact hvm p.2 _ (hval hcr)⟩
  · intro r hr; rw [hps, hread]; exact h.flagsZ_ok r hr
  · intro i n hc; rw [hps, hread]; exact h.flagsCmp_ok i n hc

theorem rel_advancePC {OsExt VmExt : Type} [VmMeta VmExt]
    {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64} {abs : AbsState}
    (h : OriginStateRel s0 codeBase abs s) :
    OriginStateRel s0 codeBase abs s.advancePC :=
  rel_of_core_eq h rfl rfl rfl rfl rfl

theorem rel_setPC {OsExt VmExt : Type} [VmMeta VmExt]
    {s0 s : CpuState OsExt VmExt} {codeBase pc : BitVec 64} {abs : AbsState}
    (h : OriginStateRel s0 codeBase abs s) :
    OriginStateRel s0 codeBase abs (s.setPC pc) :=
  rel_of_core_eq h rfl rfl rfl rfl rfl

theorem rel_storeMem_of_setMem {OsExt VmExt : Type} [VmMeta VmExt]
    {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64} {abs : AbsState} {m : Mem VmExt}
    (h : OriginStateRel s0 codeBase abs (s.setMem m)) :
    OriginStateRel s0 codeBase abs (s.storeMem m) :=
  rel_of_core_eq h rfl rfl rfl rfl rfl

theorem execStr_sound {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    {abs : AbsState} {sz : MemWidth} {rt : Reg} {addr : AddrMode}
    (hallow : policyAllowsAddr policy abs addr sz.bytes = true)
    (hrel : OriginStateRel s0 codeBase abs s)
    (huntag : PolicyUntagged policy s0 codeBase) :
    let s' := execStr sz rt addr s
    let abs' := applyWriteback (updateSpillsAfterStore abs addr sz.bytes (sz == .X64) (abs.getReg rt)) addr
    MemCellsAgreeOutside (inWritePolicy policy s0 codeBase) s.mem s'.mem ∧
    MemPermsAgree s.mem s'.mem ∧
    (s'.status = .Running → StepPostRel s0 codeBase s s' (.fallthrough abs')) := by
  unfold execStr
  split
  · exact execNoMem_setStatus _
  · dsimp only
    split
    · exact execNoMem_setStatus _
    · have hpol := policyAllowsAddr_sound hallow hrel
      have hpos : 0 < sz.bytes := by cases sz <;> decide
      have hu0 : s.untagDataAddr (evalAddrMode s addr).1 = (evalAddrMode s addr).1 := by
        rw [untagDataAddr_eq_untagAddr, hrel.tbi0_eq]
        exact huntag _ (by simpa [BitVec.add_zero] using hpol 0 hpos)
      have hcellsRaw : MemCellsAgreeOutside
          (fun a => ∃ k : Nat, k < sz.bytes ∧ a = (evalAddrMode s addr).1 + BitVec.ofNat 64 k)
          s.mem (s.mem.writeSized sz (s.untagDataAddr (evalAddrMode s addr).1) (s.readReg64 rt)) := by
        rw [hu0]
        exact mem_writeSized_cells_outside s.mem sz _ (fun k hk => ⟨k, hk, rfl⟩)
      have hcellsPol : MemCellsAgreeOutside (inWritePolicy policy s0 codeBase) s.mem
          (s.mem.writeSized sz (s.untagDataAddr (evalAddrMode s addr).1) (s.readReg64 rt)) := by
        rw [hu0]
        exact mem_writeSized_cells_outside s.mem sz _ hpol
      have hperm := mem_writeSized_permsAgree s.mem sz (s.untagDataAddr (evalAddrMode s addr).1) (s.readReg64 rt)
      have hrel1 := rel_updateSpillsAfterStore (isExact64 := sz == .X64) hrel huntag hallow hcellsRaw hperm
        (fun h => by cases sz <;> first | rfl | exact absurd h (by decide))
        (fun h => by
          have hsz : sz = .X64 := by cases sz <;> first | rfl | exact absurd h (by decide)
          subst hsz; rw [hu0]
          simpa [Mem.writeSized, mem_read64_write64_self] using getReg_matches hrel rt)
      have hwb := rel_applyWriteback (addr := addr) (rel_storeMem_of_setMem hrel1)
      let m' := s.mem.writeSized sz (s.untagDataAddr (evalAddrMode s addr).1) (s.readReg64 rt)
      have hpcEq : (match (evalAddrMode s addr).2 with
          | some (base, newBase) => (s.storeMem m').writeReg64 base newBase
          | none => s.storeMem m').advancePC.pc = s.pc + 4#64 := by
        cases (evalAddrMode s addr).2 <;> rfl
      have hmemEq : (match (evalAddrMode s addr).2 with
          | some (base, newBase) => (s.storeMem m').writeReg64 base newBase
          | none => s.storeMem m').advancePC.mem = m' := by
        cases (evalAddrMode s addr).2 <;> rfl
      refine ⟨hmemEq ▸ hcellsPol, hmemEq ▸ hperm, fun _ => ⟨hpcEq, ?_⟩⟩
      rw [evalAddrMode_storeMem] at hwb
      exact rel_advancePC hwb

theorem execStp_sound {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    {abs : AbsState} {w : Width} {rt1 rt2 : Reg} {addr : AddrMode}
    (hallow : policyAllowsAddr policy abs addr (2 * (match w with | .W32 => 4 | .W64 => 8)) = true)
    (hrel : OriginStateRel s0 codeBase abs s)
    (huntag : PolicyUntagged policy s0 codeBase) :
    let elemBytes : Nat := match w with | .W32 => 4 | .W64 => 8
    let s' := execStp w rt1 rt2 addr s
    let abs' := applyWriteback (updateSpillsAfterPairStore abs addr elemBytes (w == .W64)
      (abs.getReg rt1) (abs.getReg rt2)) addr
    MemCellsAgreeOutside (inWritePolicy policy s0 codeBase) s.mem s'.mem ∧
    MemPermsAgree s.mem s'.mem ∧
    (s'.status = .Running → StepPostRel s0 codeBase s s' (.fallthrough abs')) := by
  cases w with
  | W32 =>
    dsimp only at hallow ⊢
    unfold execStp
    split
    · exact execNoMem_setStatus (eff := _) _
    · dsimp only
      split
      · exact execNoMem_setStatus (eff := _) _
      · have hpol := policyAllowsAddr_sound hallow hrel
        have hu1 : s.untagDataAddr (evalAddrMode s addr).1 = (evalAddrMode s addr).1 := by
          rw [untagDataAddr_eq_untagAddr, hrel.tbi0_eq]
          exact huntag _ (by simpa [BitVec.add_zero] using hpol 0 (by omega))
        have hu2 : s.untagDataAddr ((evalAddrMode s addr).1 + 4#64) = (evalAddrMode s addr).1 + 4#64 := by
          rw [untagDataAddr_eq_untagAddr, hrel.tbi0_eq]
          exact huntag _ (hpol 4 (by omega))
        let m1 := s.mem.writeSized .W32 (s.untagDataAddr (evalAddrMode s addr).1) (s.readReg64 rt1)
        let m2 := m1.writeSized .W32 (s.untagDataAddr ((evalAddrMode s addr).1 + 4#64)) (s.readReg64 rt2)
        have hcells1Pol : MemCellsAgreeOutside (inWritePolicy policy s0 codeBase) s.mem m1 := by
          dsimp only [m1]; rw [hu1]
          exact mem_writeSized_cells_outside s.mem .W32 _ (fun k hk => hpol k (by simp [MemWidth.bytes] at hk; omega))
        have hcells2Pol : MemCellsAgreeOutside (inWritePolicy policy s0 codeBase) m1 m2 := by
          dsimp only [m2]; rw [hu2]
          exact mem_writeSized_cells_outside m1 .W32 _ (fun k hk => by
            simp [MemWidth.bytes] at hk
            rw [BitVec.add_assoc, show (4#64 : BitVec 64) + BitVec.ofNat 64 k = BitVec.ofNat 64 (4 + k) by
              rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]]
            exact hpol (4 + k) (by omega))
        have hperm1 := mem_writeSized_permsAgree s.mem .W32 (s.untagDataAddr (evalAddrMode s addr).1) (s.readReg64 rt1)
        have hperm2 := mem_writeSized_permsAgree m1 .W32 (s.untagDataAddr ((evalAddrMode s addr).1 + 4#64)) (s.readReg64 rt2)
        have hcells1Raw : MemCellsAgreeOutside
            (fun a => ∃ k : Nat, k < 4 ∧ a = (evalAddrMode s addr).1 + BitVec.ofNat 64 k) s.mem m1 := by
          dsimp only [m1]; rw [hu1]; exact mem_writeSized_cells_outside s.mem .W32 _ (fun k hk => ⟨k, hk, rfl⟩)
        have hcells2Raw : MemCellsAgreeOutside
            (fun a => ∃ k : Nat, k < 4 ∧ a = (evalAddrMode s addr).1 + BitVec.ofNat 64 4 + BitVec.ofNat 64 k) m1 m2 := by
          dsimp only [m2]; rw [hu2]; exact mem_writeSized_cells_outside m1 .W32 _ (fun k hk => ⟨k, hk, rfl⟩)
        have hrel1 := rel_updateSpillsAfterPairStore (isExact64 := false) (v1 := abs.getReg rt1) (v2 := abs.getReg rt2)
          hrel huntag hallow hcells1Raw hperm1 hcells2Raw hperm2
          (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h)
        have hwb := rel_applyWriteback (addr := addr) (rel_storeMem_of_setMem hrel1)
        have hpcEq : (match (evalAddrMode s addr).2 with
            | some (base, newBase) => (s.storeMem m2).writeReg64 base newBase
            | none => s.storeMem m2).advancePC.pc = s.pc + 4#64 := by cases (evalAddrMode s addr).2 <;> rfl
        have hmemEq : (match (evalAddrMode s addr).2 with
            | some (base, newBase) => (s.storeMem m2).writeReg64 base newBase
            | none => s.storeMem m2).advancePC.mem = m2 := by cases (evalAddrMode s addr).2 <;> rfl
        refine ⟨hmemEq ▸ memCellsAgreeOutside_trans hcells1Pol hcells2Pol,
          hmemEq ▸ memPermsAgree_trans hperm1 hperm2, fun _ => ⟨hpcEq, ?_⟩⟩
        rw [evalAddrMode_storeMem] at hwb
        exact rel_advancePC hwb
  | W64 =>
    dsimp only at hallow ⊢
    unfold execStp
    split
    · exact execNoMem_setStatus (eff := _) _
    · dsimp only
      split
      · exact execNoMem_setStatus (eff := _) _
      · have hpol := policyAllowsAddr_sound hallow hrel
        have hu1 : s.untagDataAddr (evalAddrMode s addr).1 = (evalAddrMode s addr).1 := by
          rw [untagDataAddr_eq_untagAddr, hrel.tbi0_eq]
          exact huntag _ (by simpa [BitVec.add_zero] using hpol 0 (by omega))
        have hu2 : s.untagDataAddr ((evalAddrMode s addr).1 + 8#64) = (evalAddrMode s addr).1 + 8#64 := by
          rw [untagDataAddr_eq_untagAddr, hrel.tbi0_eq]
          exact huntag _ (hpol 8 (by omega))
        let m1 := s.mem.writeSized .X64 (s.untagDataAddr (evalAddrMode s addr).1) (s.readReg64 rt1)
        let m2 := m1.writeSized .X64 (s.untagDataAddr ((evalAddrMode s addr).1 + 8#64)) (s.readReg64 rt2)
        have hcells1Pol : MemCellsAgreeOutside (inWritePolicy policy s0 codeBase) s.mem m1 := by
          dsimp only [m1]; rw [hu1]
          exact mem_writeSized_cells_outside s.mem .X64 _ (fun k hk => hpol k (by simp [MemWidth.bytes] at hk; omega))
        have hcells2Pol : MemCellsAgreeOutside (inWritePolicy policy s0 codeBase) m1 m2 := by
          dsimp only [m2]; rw [hu2]
          exact mem_writeSized_cells_outside m1 .X64 _ (fun k hk => by
            simp [MemWidth.bytes] at hk
            rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 k = BitVec.ofNat 64 (8 + k) by
              rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]]
            exact hpol (8 + k) (by omega))
        have hperm1 := mem_writeSized_permsAgree s.mem .X64 (s.untagDataAddr (evalAddrMode s addr).1) (s.readReg64 rt1)
        have hperm2 := mem_writeSized_permsAgree m1 .X64 (s.untagDataAddr ((evalAddrMode s addr).1 + 8#64)) (s.readReg64 rt2)
        have hcells1Raw : MemCellsAgreeOutside
            (fun a => ∃ k : Nat, k < 8 ∧ a = (evalAddrMode s addr).1 + BitVec.ofNat 64 k) s.mem m1 := by
          dsimp only [m1]; rw [hu1]; exact mem_writeSized_cells_outside s.mem .X64 _ (fun k hk => ⟨k, hk, rfl⟩)
        have hcells2Raw : MemCellsAgreeOutside
            (fun a => ∃ k : Nat, k < 8 ∧ a = (evalAddrMode s addr).1 + BitVec.ofNat 64 8 + BitVec.ofNat 64 k) m1 m2 := by
          dsimp only [m2]; rw [hu2]; exact mem_writeSized_cells_outside m1 .X64 _ (fun k hk => ⟨k, hk, rfl⟩)
        have hrel1 := rel_updateSpillsAfterPairStore (isExact64 := true) (v1 := abs.getReg rt1) (v2 := abs.getReg rt2)
          hrel huntag hallow hcells1Raw hperm1 hcells2Raw hperm2
          (fun _ => rfl)
          (fun _ => by dsimp only [m1]; rw [hu1]; simpa [Mem.writeSized, mem_read64_write64_self] using getReg_matches hrel rt1)
          (fun _ => by dsimp only [m2]; rw [hu2]; simpa [Mem.writeSized, mem_read64_write64_self] using getReg_matches hrel rt2)
        have hwb := rel_applyWriteback (addr := addr) (rel_storeMem_of_setMem hrel1)
        have hpcEq : (match (evalAddrMode s addr).2 with
            | some (base, newBase) => (s.storeMem m2).writeReg64 base newBase
            | none => s.storeMem m2).advancePC.pc = s.pc + 4#64 := by cases (evalAddrMode s addr).2 <;> rfl
        have hmemEq : (match (evalAddrMode s addr).2 with
            | some (base, newBase) => (s.storeMem m2).writeReg64 base newBase
            | none => s.storeMem m2).advancePC.mem = m2 := by cases (evalAddrMode s addr).2 <;> rfl
        refine ⟨hmemEq ▸ memCellsAgreeOutside_trans hcells1Pol hcells2Pol,
          hmemEq ▸ memPermsAgree_trans hperm1 hperm2, fun _ => ⟨hpcEq, ?_⟩⟩
        rw [evalAddrMode_storeMem] at hwb
        exact rel_advancePC hwb


end ProofLib.Arm64.Origin
