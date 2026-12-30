/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Origin.StepDefs
public import ProofLib.Arm64.Origin.StepSoundHelpers
import ProofLib.Arm64.Origin.StepSoundSimd

/-!
# Single-Instruction Base-Origin Soundness (`ProofLib.Arm64.Origin.StepSound`)

- **Layer / Role**: Untrusted AArch64 ISA-level metatheory (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
  Imported **privately** by `ProofLib.Arm64.Origin.Lift` so downstream `.olean` cones stay minimal.
- **Purpose**: Proves the master single-instruction soundness theorem `checkInstr_sound`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.Origin

open _root_.Arm64

set_option maxHeartbeats 400000 in
/-- Master one-time single-instruction soundness theorem for `checkInstr`. -/
theorem checkInstr_sound {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {abs : AbsState} {inst : Instr} {eff : InstrEffect}
    {s0 s : CpuState OsExt VmExt} {codeBase : BitVec 64}
    (hchk : checkInstr policy abs inst = some eff)
    (hrel : OriginStateRel s0 codeBase abs s)
    (huntag : PolicyUntagged policy s0 codeBase) :
    let s' := execInstPure inst s
    MemCellsAgreeOutside (inWritePolicy policy s0 codeBase) s.mem s'.mem ∧
    MemPermsAgree s.mem s'.mem ∧
    (s'.status = .Running → StepPostRel s0 codeBase s s' eff) := by
  cases inst with
  | adr page rd off =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    exact noMem_ok rfl (fun _ => ⟨rfl, rel_advancePC (rel_setRegAndDrop_top hrel rd _)⟩)

  | addSubImm w op rd rn imm12 shift12 =>
    dsimp only [checkInstr] at hchk
    cases w with
    | W32 =>
      simp only [Option.some.injEq] at hchk; subst hchk
      refine noMem_ok (by cases op <;> rfl) (fun _ => ⟨by cases op <;> rfl, ?_⟩)
      dsimp only [execInstPure, execAddSubImm, evalAddSub]
      cases op
      · exact rel_advancePC (rel_writeReg_top hrel .W32 rd _)
      · exact rel_advancePC (rel_setPState_clearFlags _ (rel_writeReg_top hrel .W32 rd _))
      · exact rel_advancePC (rel_writeReg_top hrel .W32 rd _)
      · exact rel_advancePC (rel_setPState_clearFlags _ (rel_writeReg_top hrel .W32 rd _))
    | W64 =>
      generalize himm : (if shift12 then imm12.toNat * 4096 else imm12.toNat) = imm at hchk
      have himmEq : (if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64) =
          BitVec.ofNat 64 imm := by
        rw [← himm]
        cases shift12 with
        | false =>
          apply BitVec.eq_of_toNat_eq
          have h12 := imm12.isLt
          simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : imm12.toNat < 2 ^ 64)]
        | true =>
          apply BitVec.eq_of_toNat_eq
          have h12 := imm12.isLt
          simp [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq,
            Nat.mod_eq_of_lt (by omega : imm12.toNat * 4096 < 2 ^ 64)]
      by_cases hcur : (op == .SUBS && rd == rn && imm == 1) = true
      · simp only [hcur, ↓reduceIte] at hchk
        simp only [Bool.and_eq_true] at hcur
        have hop : op = .SUBS := by cases op <;> first | rfl | exact absurd hcur.1.1 (by decide)
        subst hop
        have hrd : rd = rn := (reg_beq_eq_true_iff _ _).mp hcur.1.2
        subst hrd
        have himm1 : imm = 1 := beq_iff_eq.mp hcur.2
        have himm1bv : (if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64) = 1#64 := by
          rw [himmEq, himm1]
        cases rd with
        | gpr idx =>
          by_cases hne31 : (idx != 31#5) = true
          · simp only [hne31, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
            have hne : idx ≠ 31#5 := by simpa [bne] using hne31
            refine noMem_ok rfl (fun _ => ⟨rfl, ?_⟩)
            dsimp only [execInstPure, execAddSubImm]
            rw [himm1bv]
            exact rel_advancePC (rel_stepCursorsDec hrel hne)
          · simp only [hne31, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
            have h31 : idx = 31#5 := by simpa [bne] using hne31
            subst h31
            refine noMem_ok rfl (fun _ => ⟨rfl, ?_⟩)
            dsimp only [execInstPure, execAddSubImm, evalAddSub, CpuState.writeReg, CpuState.writeReg64]
            exact rel_advancePC (rel_setPState_clearFlags _ hrel)
        | sp =>
          simp only [Option.some.injEq] at hchk; subst hchk
          refine noMem_ok rfl (fun _ => ⟨rfl, ?_⟩)
          simp only [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.writeReg, ↓reduceIte]
          rw [himm1bv, addWithCarry64_sub]
          have hsub1 : s.readReg64 .sp - 1#64 = s.readReg64 .sp + BitVec.ofInt 64 (-1) := by
            rw [BitVec.sub_eq_add_neg]; rfl
          rw [hsub1]
          exact rel_advancePC (rel_setPState_clearFlags _ (rel_setRegAndDrop hrel .sp _ _ (shiftAbsVal_sound (getReg_matches hrel .sp))))
        | xzr =>
          simp only [Option.some.injEq] at hchk; subst hchk
          refine noMem_ok rfl (fun _ => ⟨rfl, ?_⟩)
          simp only [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.writeReg, ↓reduceIte]
          rw [himm1bv, addWithCarry64_sub]
          have hsub1 : s.readReg64 .xzr - 1#64 = s.readReg64 .xzr + BitVec.ofInt 64 (-1) := by
            rw [BitVec.sub_eq_add_neg]; rfl
          rw [hsub1]
          exact rel_advancePC (rel_setPState_clearFlags _ (rel_setRegAndDrop hrel .xzr _ _ (shiftAbsVal_sound (getReg_matches hrel .xzr))))
      · simp only [hcur, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases hcmp0 : (op == .SUBS && rd == .xzr && imm == 0) = true
        · simp only [hcmp0, ↓reduceIte] at hchk
          simp only [Bool.and_eq_true] at hcmp0
          have hop : op = .SUBS := by cases op <;> first | rfl | exact absurd hcmp0.1.1 (by decide)
          subst hop
          have hrd : rd = .xzr := (reg_beq_eq_true_iff _ _).mp hcmp0.1.2
          subst hrd
          have himm0 : imm = 0 := beq_iff_eq.mp hcmp0.2
          have himm0bv : (if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64) = 0#64 := by
            rw [himmEq, himm0]
          cases rn with
          | gpr idx =>
            simp only [Option.some.injEq] at hchk; subst hchk
            refine noMem_ok rfl (fun _ => ⟨rfl, ?_⟩)
            dsimp only [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.writeReg,
              CpuState.writeReg64]
            rw [himm0bv]
            have hz0 : (AddWithCarry64 (s.readReg64 (.gpr idx)) (~~~0#64) true).2.z =
                (s.readReg64 (.gpr idx) == 0#64) := by
              rw [addWithCarry64_sub_z, BitVec.sub_zero]
            exact rel_advancePC ⟨hrel.tbi0_eq, hrel.regs_ok, hrel.spills_ok,
              (fun r hr => by simp only [Option.some.injEq] at hr; subst hr; exact hz0),
              (fun _ _ hc => nomatch hc)⟩
          | sp | xzr =>
            simp only [Option.some.injEq] at hchk; subst hchk
            refine noMem_ok rfl (fun _ => ⟨rfl, ?_⟩)
            dsimp only [execInstPure, execAddSubImm, evalAddSub, CpuState.writeReg, CpuState.writeReg64]
            exact rel_advancePC (rel_setPState_clearFlags _ hrel)
        · simp only [hcmp0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
          refine noMem_ok (by cases op <;> rfl) (fun _ => ⟨by cases op <;> rfl, ?_⟩)
          have haddEq : s.readReg64 rn + BitVec.ofNat 64 imm = s.readReg64 rn + BitVec.ofInt 64 (imm : Int) := by
            rw [← BitVec.ofInt_natCast]
          have hsubEq : s.readReg64 rn - BitVec.ofNat 64 imm = s.readReg64 rn + BitVec.ofInt 64 (-(imm : Int)) := by
            rw [BitVec.ofInt_neg, ← BitVec.ofInt_natCast, BitVec.sub_eq_add_neg]
          cases op with
          | ADD =>
            simp only [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.writeReg,
              Bool.false_eq_true, ↓reduceIte]
            rw [himmEq, addWithCarry64_add, haddEq]
            exact rel_advancePC (rel_setRegAndDrop hrel rd _ _ (shiftAbsVal_sound (getReg_matches hrel rn)))
          | ADDS =>
            simp only [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.writeReg,
              Bool.false_eq_true, ↓reduceIte]
            rw [himmEq, addWithCarry64_add, haddEq]
            exact rel_advancePC (rel_setPState_clearFlags _ (rel_setRegAndDrop hrel rd _ _ (shiftAbsVal_sound (getReg_matches hrel rn))))
          | SUB =>
            simp only [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.writeReg,
              Bool.false_eq_true, ↓reduceIte]
            rw [himmEq, addWithCarry64_sub, hsubEq]
            exact rel_advancePC (rel_setRegAndDrop hrel rd _ _ (shiftAbsVal_sound (getReg_matches hrel rn)))
          | SUBS =>
            simp only [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.writeReg,
              ↓reduceIte]
            rw [himmEq, addWithCarry64_sub, hsubEq]
            exact rel_advancePC (rel_setPState_clearFlags _ (rel_setRegAndDrop hrel rd _ _ (shiftAbsVal_sound (getReg_matches hrel rn))))

  | logicalImm w op rd rn mask =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    refine noMem_ok (by cases w <;> cases op <;> rfl) (fun _ => ⟨by cases w <;> cases op <;> rfl, ?_⟩)
    dsimp only [execInstPure, execLogicalImm, evalLogical]
    cases w <;> cases op <;> first
      | exact rel_advancePC (rel_writeReg_top hrel _ rd _)
      | exact rel_advancePC (rel_setPState_clearFlags _ (rel_writeReg_top hrel _ rd _))

  | moveWide w op rd imm16 hw =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    refine noMem_ok rfl (fun _ => ⟨rfl, ?_⟩)
    dsimp only [execInstPure, execMoveWide]
    by_cases hmz : (w == .W64 && op == .MOVZ && hw < 64) = true
    · simp only [hmz, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmz
      have hwEq : w = .W64 := by cases w <;> first | rfl | exact absurd hmz.1.1 (by decide)
      have hopEq : op = .MOVZ := by cases op <;> first | rfl | exact absurd hmz.1.2 (by decide)
      have hlt : hw < 64 := hmz.2
      subst hwEq; subst hopEq
      dsimp only [CpuState.writeReg]
      refine rel_advancePC (rel_setRegAndDrop hrel rd _ _ ⟨((imm16.toNat * 2 ^ hw) : Nat), Int.le_refl _, Int.le_refl _, ?_⟩)
      rw [BitVec.ofInt_natCast]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
    · simp only [hmz, Bool.false_eq_true, ↓reduceIte]
      exact rel_advancePC (rel_writeReg_top hrel w rd _)

  | bitfield w op rd rn immr imms =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    exact noMem_ok rfl (fun _ => ⟨rfl, rel_advancePC (rel_writeReg_top hrel w rd _)⟩)

  | extr w rd rn rm lsb =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    exact noMem_ok rfl (fun _ => ⟨rfl, rel_advancePC (rel_writeReg_top hrel w rd _)⟩)

  | logicalShift w op rd rn rm shift amount =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    refine noMem_ok (by cases w <;> cases op <;> rfl) (fun _ => ⟨by cases w <;> cases op <;> rfl, ?_⟩)
    by_cases hmov : (w == .W64 && op == .ORR && rn == .xzr && shift == .LSL && amount == 0) = true
    · simp only [hmov, ↓reduceIte]
      simp only [Bool.and_eq_true] at hmov
      have hwEq : w = .W64 := by cases w <;> first | rfl | exact absurd hmov.1.1.1.1 (by decide)
      have hopEq : op = .ORR := by cases op <;> first | rfl | exact absurd hmov.1.1.1.2 (by decide)
      have hrn : rn = .xzr := (reg_beq_eq_true_iff _ _).mp hmov.1.1.2
      have hshEq : shift = .LSL := by cases shift <;> first | rfl | exact absurd hmov.1.2 (by decide)
      have hamt : amount = 0 := beq_iff_eq.mp hmov.2
      subst hwEq; subst hopEq; subst hrn; subst hshEq; subst hamt
      have heval : execLogicalShift .W64 .ORR rd .xzr rm .LSL 0 s = (s.writeReg64 rd (s.readReg64 rm)).advancePC := by
        simp [execLogicalShift, evalLogical, shiftVal, shift64, CpuState.readReg, CpuState.readReg64, CpuState.writeReg]
      rw [execInstPure, heval]
      exact rel_advancePC (rel_setRegAndDrop hrel rd _ _ (getReg_matches hrel rm))
    · simp only [hmov, Bool.false_eq_true, ↓reduceIte]
      dsimp only [execInstPure, execLogicalShift, evalLogical]
      cases w <;> cases op <;> first
        | exact rel_advancePC (rel_writeReg_top hrel _ rd _)
        | exact rel_advancePC (rel_setPState_clearFlags _ (rel_writeReg_top hrel _ rd _))

  | addSubShift w op rd rn rm shift amount =>
    dsimp only [checkInstr] at hchk
    by_cases hcmp : (w == .W64 && op == .SUBS && rd == .xzr && shift == .LSL && amount == 0) = true
    · simp only [hcmp, ↓reduceIte] at hchk
      simp only [Bool.and_eq_true] at hcmp
      have hwEq : w = .W64 := by cases w <;> first | rfl | exact absurd hcmp.1.1.1.1 (by decide)
      have hopEq : op = .SUBS := by cases op <;> first | rfl | exact absurd hcmp.1.1.1.2 (by decide)
      have hrd : rd = .xzr := (reg_beq_eq_true_iff _ _).mp hcmp.1.1.2
      have hshEq : shift = .LSL := by cases shift <;> first | rfl | exact absurd hcmp.1.2 (by decide)
      have hamt : amount = 0 := beq_iff_eq.mp hcmp.2
      subst hwEq; subst hopEq; subst hrd; subst hshEq; subst hamt
      have heval : execInstPure (.addSubShift .W64 .SUBS .xzr rn rm .LSL 0) s =
          (s.setPState (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm)) true).2).advancePC := by
        simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, shift64, CpuState.readReg,
          CpuState.writeReg, CpuState.writeReg64]
      rw [heval]
      cases rn with
      | gpr i =>
        cases rm with
        | gpr n =>
          cases hgn : abs.getReg (.gpr n) with
          | ptr orig lo hi =>
            cases orig with
            | reg n' =>
              by_cases hptr : (n' == n && lo == 0 && hi == 0) = true
              · simp only [hgn, hptr, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
                simp only [Bool.and_eq_true, beq_iff_eq] at hptr
                rcases hptr with ⟨⟨rfl, rfl⟩, rfl⟩
                have hnEq : s.readReg64 (.gpr n') = s0.readReg64 (.gpr n') := by
                  have hm := getReg_matches hrel (.gpr n')
                  rw [hgn] at hm
                  rcases hm with ⟨d, h1, h2, heq⟩
                  have hd0 : d = 0 := by omega
                  subst hd0; simpa [originBase, BitVec.add_zero] using heq
                refine noMem_ok rfl (fun _ => ⟨rfl, rel_advancePC ⟨hrel.tbi0_eq, hrel.regs_ok, hrel.spills_ok,
                  (fun _ hc => nomatch hc), ?_⟩⟩)
                intro i' n'' hc
                simp only [Option.some.injEq, Prod.mk.injEq] at hc
                rcases hc with ⟨rfl, rfl⟩
                change (AddWithCarry64 (s.readReg64 (.gpr i)) (~~~(s.readReg64 (.gpr n'))) true).2.c = _
                rw [addWithCarry64_cmp_c, hnEq]; rfl
              · simp only [hgn, hptr, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
                exact noMem_ok rfl (fun _ => ⟨rfl, rel_advancePC (rel_setPState_clearFlags _ hrel)⟩)
            | sp | pcRel =>
              simp only [hgn, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
              exact noMem_ok rfl (fun _ => ⟨rfl, rel_advancePC (rel_setPState_clearFlags _ hrel)⟩)
          | cursor _ | idx _ _ | constInt _ _ | top =>
            simp only [hgn, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
            exact noMem_ok rfl (fun _ => ⟨rfl, rel_advancePC (rel_setPState_clearFlags _ hrel)⟩)
        | sp | xzr =>
          simp only [Option.some.injEq] at hchk; subst hchk
          exact noMem_ok rfl (fun _ => ⟨rfl, rel_advancePC (rel_setPState_clearFlags _ hrel)⟩)
      | sp | xzr =>
        simp only [Option.some.injEq] at hchk; subst hchk
        exact noMem_ok rfl (fun _ => ⟨rfl, rel_advancePC (rel_setPState_clearFlags _ hrel)⟩)
    · simp only [hcmp, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hadd : (w == .W64 && (op == .ADD || op == .ADDS) && shift == .LSL && amount ≤ 4) = true
      · simp only [hadd, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hadd
        have hwEq : w = .W64 := by cases w <;> first | rfl | exact absurd hadd.1.1.1 (by decide)
        have hshEq : shift = .LSL := by cases shift <;> first | rfl | exact absurd hadd.1.2 (by decide)
        have hop : op = .ADD ∨ op = .ADDS := by
          cases op <;> first | exact Or.inl rfl | exact Or.inr rfl |
            exact absurd hadd.1.1.2 (by rintro (h | h) <;> exact absurd h (by decide))
        have hamt : amount ≤ 4 := hadd.2
        subst hwEq; subst hshEq
        have hvalOk : ValMatches s0 codeBase s
            (s.readReg64 rn + shift64 (s.readReg64 rm) .LSL amount)
            (match abs.getReg rn, abs.getReg rm with
             | .ptr orig lo hi, .constInt ilo ihi =>
                 let sc : Int := ((2 ^ amount : Nat) : Int)
                 .ptr orig (lo + ilo * sc) (hi + ihi * sc)
             | _, _ => .top) := by
          cases hn : abs.getReg rn <;> cases hm : abs.getReg rm <;> try trivial
          rename_i orig lo hi ilo ihi
          have hmn := getReg_matches hrel rn; rw [hn] at hmn
          have hmm := getReg_matches hrel rm; rw [hm] at hmm
          rcases hmn with ⟨dn, hdn1, hdn2, hnEq⟩
          rcases hmm with ⟨ni, hni1, hni2, hmEq⟩
          have hsc : (0 : Int) ≤ ((2 ^ amount : Nat) : Int) := Int.natCast_nonneg _
          have hmul1 := Int.mul_le_mul_of_nonneg_right hni1 hsc
          have hmul2 := Int.mul_le_mul_of_nonneg_right hni2 hsc
          refine ⟨dn + ni * ((2 ^ amount : Nat) : Int), by omega, by omega, ?_⟩
          have hsh : shift64 (BitVec.ofInt 64 ni) .LSL amount = BitVec.ofInt 64 (ni * ((2 ^ amount : Nat) : Int)) := by
            simp only [shift64, Nat.mod_eq_of_lt (by omega : amount < 64)]
            have h2lt : 2 ^ amount < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
            have hpow : (BitVec.ofInt 64 ni) <<< amount = BitVec.ofInt 64 ni * BitVec.ofNat 64 (2 ^ amount) := by
              apply BitVec.eq_of_toNat_eq
              simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul, Nat.mod_eq_of_lt h2lt]
            rw [hpow, ← BitVec.ofInt_natCast, ← BitVec.ofInt_mul]
          rw [hnEq, hmEq, hsh, BitVec.add_assoc, ← BitVec.ofInt_add]
        rcases hop with rfl | rfl
        · refine noMem_ok rfl (fun _ => ⟨rfl, ?_⟩)
          dsimp only [execInstPure, execAddSubShift, evalAddSub, shiftVal, CpuState.readReg, CpuState.writeReg]
          rw [addWithCarry64_add]
          exact rel_advancePC (rel_setRegAndDrop hrel rd _ _ hvalOk)
        · refine noMem_ok rfl (fun _ => ⟨rfl, ?_⟩)
          dsimp only [execInstPure, execAddSubShift, evalAddSub, shiftVal, CpuState.readReg, CpuState.writeReg]
          rw [addWithCarry64_add]
          exact rel_advancePC (rel_setPState_clearFlags _ (rel_setRegAndDrop hrel rd _ _ hvalOk))
      · simp only [hadd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
        refine noMem_ok (by cases w <;> cases op <;> rfl) (fun _ => ⟨by cases w <;> cases op <;> rfl, ?_⟩)
        dsimp only [execInstPure, execAddSubShift, evalAddSub]
        cases w <;> cases op <;> first
          | exact rel_advancePC (rel_writeReg_top hrel _ rd _)
          | exact rel_advancePC (rel_setPState_clearFlags _ (rel_writeReg_top hrel _ rd _))

  | addSubExt w op rd rn rm ext amount =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    refine noMem_ok (by cases w <;> cases op <;> rfl) (fun _ => ⟨by cases w <;> cases op <;> rfl, ?_⟩)
    by_cases hadd : (w == .W64 && (op == .ADD || op == .ADDS) && ext == .UXTX && amount ≤ 4) = true
    · simp only [hadd, ↓reduceIte]
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hadd
      have hwEq : w = .W64 := by cases w <;> first | rfl | exact absurd hadd.1.1.1 (by decide)
      have hextEq : ext = .UXTX := by cases ext <;> first | rfl | exact absurd hadd.1.2 (by decide)
      have hop : op = .ADD ∨ op = .ADDS := by
        cases op <;> first | exact Or.inl rfl | exact Or.inr rfl |
          exact absurd hadd.1.1.2 (by rintro (h | h) <;> exact absurd h (by decide))
      have hamt : amount ≤ 4 := hadd.2
      subst hwEq; subst hextEq
      have hvalOk : ValMatches s0 codeBase s
          (s.readReg64 rn + extendVal .W64 (s.readReg64 rm) .UXTX amount)
          (match abs.getReg rn, abs.getReg rm with
           | .ptr orig lo hi, .constInt ilo ihi =>
               let sc : Int := ((2 ^ amount : Nat) : Int)
               .ptr orig (lo + ilo * sc) (hi + ihi * sc)
           | _, _ => .top) := by
        cases hn : abs.getReg rn <;> cases hm : abs.getReg rm <;> try trivial
        rename_i orig lo hi ilo ihi
        have hmn := getReg_matches hrel rn; rw [hn] at hmn
        have hmm := getReg_matches hrel rm; rw [hm] at hmm
        rcases hmn with ⟨dn, hdn1, hdn2, hnEq⟩
        rcases hmm with ⟨ni, hni1, hni2, hmEq⟩
        have hsc : (0 : Int) ≤ ((2 ^ amount : Nat) : Int) := Int.natCast_nonneg _
        have hmul1 := Int.mul_le_mul_of_nonneg_right hni1 hsc
        have hmul2 := Int.mul_le_mul_of_nonneg_right hni2 hsc
        refine ⟨dn + ni * ((2 ^ amount : Nat) : Int), by omega, by omega, ?_⟩
        dsimp only [extendVal]
        have hsh : (BitVec.ofInt 64 ni) <<< amount = BitVec.ofInt 64 (ni * ((2 ^ amount : Nat) : Int)) := by
          have h2lt : 2 ^ amount < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
          have hpow : (BitVec.ofInt 64 ni) <<< amount = BitVec.ofInt 64 ni * BitVec.ofNat 64 (2 ^ amount) := by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul, Nat.mod_eq_of_lt h2lt]
          rw [hpow, ← BitVec.ofInt_natCast, ← BitVec.ofInt_mul]
        rw [hnEq, hmEq, hsh, BitVec.add_assoc, ← BitVec.ofInt_add]
      rcases hop with rfl | rfl
      · dsimp only [execInstPure, execAddSubExt, evalAddSub, CpuState.readReg, CpuState.writeReg]
        rw [addWithCarry64_add]
        exact rel_advancePC (rel_setRegAndDrop hrel rd _ _ hvalOk)
      · dsimp only [execInstPure, execAddSubExt, evalAddSub, CpuState.readReg, CpuState.writeReg]
        rw [addWithCarry64_add]
        exact rel_advancePC (rel_setPState_clearFlags _ (rel_setRegAndDrop hrel rd _ _ hvalOk))
    · simp only [hadd, Bool.false_eq_true, ↓reduceIte]
      dsimp only [execInstPure, execAddSubExt, evalAddSub]
      cases w <;> cases op <;> first
        | exact rel_advancePC (rel_writeReg_top hrel _ rd _)
        | exact rel_advancePC (rel_setPState_clearFlags _ (rel_writeReg_top hrel _ rd _))

  | addSubCarry w op rd rn rm =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    refine noMem_ok (by cases w <;> cases op <;> rfl) (fun _ => ⟨by cases w <;> cases op <;> rfl, ?_⟩)
    dsimp only [execInstPure, execAddSubCarry, evalAddSub]
    cases w <;> cases op <;> first
      | exact rel_advancePC (rel_writeReg_top hrel _ rd _)
      | exact rel_advancePC (rel_setPState_clearFlags _ (rel_writeReg_top hrel _ rd _))

  | condCompareReg _ _ _ _ _ _ | condCompareImm _ _ _ _ _ _ =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    dsimp only [execInstPure, execCondCompare]
    split
    · split
      · exact noMem_ok rfl (fun _ => ⟨rfl, rel_advancePC (rel_setPState_clearFlags _ hrel)⟩)
      · exact noMem_ok rfl (fun _ => ⟨rfl, rel_advancePC (rel_clearFlags hrel)⟩)
    · exact noMem_ok rfl (fun _ => ⟨rfl, rel_advancePC (rel_setPState_clearFlags _ hrel)⟩)

  | condSelect w op rd rn rm cond =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    exact noMem_ok rfl (fun _ => ⟨rfl, rel_advancePC (rel_writeReg_top hrel w rd _)⟩)

  | dataProc1 w op rd rn =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    exact noMem_ok rfl (fun _ => ⟨rfl, rel_advancePC (rel_writeReg_top hrel w rd _)⟩)

  | dataProc2 w op rd rn rm =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    exact noMem_ok rfl (fun _ => ⟨rfl, rel_advancePC (rel_writeReg_top hrel w rd _)⟩)

  | dataProc3 w op rd rn rm ra =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    exact noMem_ok rfl (fun _ => ⟨rfl, rel_advancePC (rel_writeReg_top hrel w rd _)⟩)

  | crc32 c sz rd rn rm =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    dsimp only [execInstPure]
    split
    · exact execNoMem_setStatus _
    · exact noMem_ok rfl (fun _ => ⟨rfl, rel_advancePC (rel_setRegAndDrop_top hrel rd _)⟩)

  | ldr w sz signed rt addr =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    dsimp only [execInstPure, execLdr]
    split
    · exact execNoMem_setStatus _
    · split
      · exact execNoMem_setStatus _
      · rename_i hcr
        have hcrT : s.mem.canRead (s.untagDataAddr (evalAddrMode s addr).1) sz.bytes = true := by
          simpa [CpuState.untagDataAddr] using hcr
        let rv := s.mem.readSized sz signed (s.untagDataAddr (evalAddrMode s addr).1)
        have hmemEq : ((match (evalAddrMode s addr).2 with
            | some (base, newBase) => s.writeReg64 base newBase
            | none => s).writeReg w rt rv).advancePC.mem = s.mem := by
          cases (evalAddrMode s addr).2 <;> rfl
        have hpcEq : ((match (evalAddrMode s addr).2 with
            | some (base, newBase) => s.writeReg64 base newBase
            | none => s).writeReg w rt rv).advancePC.pc = s.pc + 4#64 := by
          cases (evalAddrMode s addr).2 <;> rfl
        refine noMem_ok hmemEq (fun _ => ⟨hpcEq, ?_⟩)
        have hwb := rel_applyWriteback (addr := addr) hrel
        by_cases h64 : (w == .W64 && sz == .X64 && !signed) = true
        · simp only [h64, ↓reduceIte]
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h64
          have hwEq : w = .W64 := by cases w <;> first | rfl | exact absurd h64.1.1 (by decide)
          have hszEq : sz = .X64 := by cases sz <;> first | rfl | exact absurd h64.1.2 (by decide)
          have hsF : signed = false := h64.2
          subst hwEq; subst hszEq; subst hsF
          dsimp only [Mem.readSized, CpuState.writeReg]
          exact rel_advancePC (rel_setRegAndDrop hwb rt _ _ (lookupStackLoad64_sound hrel hcrT))
        · simp only [h64, Bool.false_eq_true, ↓reduceIte]
          exact rel_advancePC (rel_writeReg_top hwb w rt _)

  | ldrLit w signed rt off =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    cases w <;> cases signed <;> (
      unfold execInstPure execLdrLit
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact execNoMem_setStatus (eff := _) _
      · exact noMem_ok rfl (fun _ => ⟨rfl, rel_advancePC (rel_writeReg_top hrel _ rt _)⟩))

  | ldp w signed rt1 rt2 addr =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    cases w <;> cases signed with
    | false =>
      unfold execInstPure execLdp
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact execNoMem_setStatus (eff := _) _
      · split
        · exact execNoMem_setStatus (eff := _) _
        · rename_i hcr
          have hmemEq : ∀ (w1 w2 : RegWidth) (v1 v2 : BitVec 64),
              (((match (evalAddrMode s addr).2 with
                | some (base, newBase) => s.writeReg64 base newBase | none => s).writeReg w1 rt1 v1).writeReg w2 rt2 v2).advancePC.mem = s.mem := by
            intro w1 w2 v1 v2; cases (evalAddrMode s addr).2 <;> rfl
          have hpcEq : ∀ (w1 w2 : RegWidth) (v1 v2 : BitVec 64),
              (((match (evalAddrMode s addr).2 with
                | some (base, newBase) => s.writeReg64 base newBase | none => s).writeReg w1 rt1 v1).writeReg w2 rt2 v2).advancePC.pc = s.pc + 4#64 := by
            intro w1 w2 v1 v2; cases (evalAddrMode s addr).2 <;> rfl
          refine noMem_ok (hmemEq _ _ _ _) (fun _ => ⟨hpcEq _ _ _ _, ?_⟩)
          have hwb := rel_applyWriteback (addr := addr) hrel
          first
          | (simp only [show (RegWidth.W32 == .W64) = false from rfl, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
             exact rel_advancePC (rel_writeReg_top (rel_writeReg_top hwb _ rt1 _) _ rt2 _))
          | (simp only [show (RegWidth.W64 == .W64) = true from rfl, Bool.not_false, Bool.and_self, ↓reduceIte]
             have hcr12 : s.mem.canRead (s.untagDataAddr (evalAddrMode s addr).1) 8 = true ∧
                 s.mem.canRead (s.untagDataAddr ((evalAddrMode s addr).1 + 8#64)) 8 = true := by
               cases h1 : s.mem.canRead (s.untagDataAddr (evalAddrMode s addr).1) 8 <;>
                 cases h2 : s.mem.canRead (s.untagDataAddr ((evalAddrMode s addr).1 + 8#64)) 8 <;>
                 simp_all [CpuState.untagDataAddr]
             dsimp only [Mem.readSized, CpuState.writeReg]
             obtain ⟨hv1, hv2⟩ := lookupStackPairLoad64_sound hrel hcr12.1 hcr12.2
             exact rel_advancePC (rel_setRegAndDrop (rel_setRegAndDrop hwb rt1 _ _ hv1) rt2 _ _ hv2))
    | true =>
      unfold execInstPure execLdp
      simp only [↓reduceIte]
      split
      · exact execNoMem_setStatus (eff := _) _
      · split
        · exact execNoMem_setStatus (eff := _) _
        · have hmemEq : ∀ (w1 w2 : RegWidth) (v1 v2 : BitVec 64),
              (((match (evalAddrMode s addr).2 with
                | some (base, newBase) => s.writeReg64 base newBase | none => s).writeReg w1 rt1 v1).writeReg w2 rt2 v2).advancePC.mem = s.mem := by
            intro w1 w2 v1 v2; cases (evalAddrMode s addr).2 <;> rfl
          have hpcEq : ∀ (w1 w2 : RegWidth) (v1 v2 : BitVec 64),
              (((match (evalAddrMode s addr).2 with
                | some (base, newBase) => s.writeReg64 base newBase | none => s).writeReg w1 rt1 v1).writeReg w2 rt2 v2).advancePC.pc = s.pc + 4#64 := by
            intro w1 w2 v1 v2; cases (evalAddrMode s addr).2 <;> rfl
          refine noMem_ok (hmemEq _ _ _ _) (fun _ => ⟨hpcEq _ _ _ _, ?_⟩)
          have hwb := rel_applyWriteback (addr := addr) hrel
          simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          exact rel_advancePC (rel_writeReg_top (rel_writeReg_top hwb _ rt1 _) _ rt2 _)

  | ldnp sz rn rt1 rt2 off =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    cases sz with
    | X64 =>
      unfold execInstPure execLdp
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact execNoMem_setStatus (eff := _) _
      · split
        · exact execNoMem_setStatus (eff := _) _
        · rename_i hcr
          have hcr12 : s.mem.canRead (s.untagDataAddr (s.readReg64 rn + off)) 8 = true ∧
              s.mem.canRead (s.untagDataAddr (s.readReg64 rn + off + 8#64)) 8 = true := by
            dsimp only [evalAddrMode] at hcr
            cases h1 : s.mem.canRead (s.untagDataAddr (s.readReg64 rn + off)) 8 <;>
              cases h2 : s.mem.canRead (s.untagDataAddr (s.readReg64 rn + off + 8#64)) 8 <;>
              simp_all [CpuState.untagDataAddr]
          refine noMem_ok rfl (fun _ => ⟨rfl, ?_⟩)
          simp only [show (MemWidth.X64 == .X64) = true from rfl, ↓reduceIte, Mem.readSized, CpuState.writeReg]
          obtain ⟨hv1, hv2⟩ := lookupStackPairLoad64_sound (addr := .Offset rn off) hrel hcr12.1 hcr12.2
          exact rel_advancePC (rel_setRegAndDrop (rel_setRegAndDrop hrel rt1 _ _ hv1) rt2 _ _ hv2)
    | B8 | H16 | W32 =>
      unfold execInstPure execLdp
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact execNoMem_setStatus (eff := _) _
      · split
        · exact execNoMem_setStatus (eff := _) _
        · refine noMem_ok rfl (fun _ => ⟨rfl, ?_⟩)
          simp only [show (MemWidth.B8 == .X64) = false from rfl,
            show (MemWidth.H16 == .X64) = false from rfl,
            show (MemWidth.W32 == .X64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
          exact rel_advancePC (rel_writeReg_top (rel_writeReg_top hrel .W32 rt1 _) .W32 rt2 _)

  | str sz rt addr =>
    dsimp only [checkInstr] at hchk
    by_cases hallow : policyAllowsAddr policy abs addr sz.bytes = true
    · simp only [hallow, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
      exact execStr_sound hallow hrel huntag
    · simp [hallow] at hchk

  | stp w rt1 rt2 addr =>
    dsimp only [checkInstr] at hchk
    cases w with
    | W32 =>
      by_cases hallow : policyAllowsAddr policy abs addr (2 * 4) = true
      · simp only [hallow, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
        exact execStp_sound (w := .W32) hallow hrel huntag
      · simp [hallow] at hchk
    | W64 =>
      by_cases hallow : policyAllowsAddr policy abs addr (2 * 8) = true
      · simp only [hallow, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
        exact execStp_sound (w := .W64) hallow hrel huntag
      · simp [hallow] at hchk

  | stnp sz rn rt1 rt2 off =>
    dsimp only [checkInstr] at hchk
    cases sz with
    | X64 =>
      by_cases hallow : policyAllowsAddr policy abs (.Offset rn off) (2 * 8) = true
      · simp only [hallow, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
        exact execStp_sound (w := .W64) hallow hrel huntag
      · simp [hallow] at hchk
    | B8 | H16 | W32 =>
      by_cases hallow : policyAllowsAddr policy abs (.Offset rn off) (2 * 4) = true
      · simp only [hallow, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
        exact execStp_sound (w := .W32) hallow hrel huntag
      · simp [hallow] at hchk

  | ldarStlr sz isLoad rn rt =>
    dsimp only [checkInstr] at hchk
    cases isLoad with
    | true =>
      simp only [↓reduceIte, Option.some.injEq] at hchk; subst hchk
      dsimp only [execInstPure]
      split
      · exact execNoMem_setStatus _
      · split
        · exact execNoMem_setStatus _
        · simp only [↓reduceIte]
          split
          · exact execNoMem_setStatus _
          · exact noMem_ok rfl (fun _ => ⟨rfl, rel_advancePC (rel_writeReg_top hrel _ rt _)⟩)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hallow : policyAllowsAddr policy abs (.Offset rn 0#64) sz.bytes = true
      · simp only [hallow, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
        dsimp only [execInstPure]
        split
        · exact execNoMem_setStatus _
        · split
          · exact execNoMem_setStatus _
          · simp only [Bool.false_eq_true, ↓reduceIte]
            split
            · exact execNoMem_setStatus _
            · have hpol := policyAllowsAddr_sound hallow hrel
              have hpos : 0 < sz.bytes := by cases sz <;> decide
              have hea0 : (evalAddrMode s (.Offset rn 0#64)).1 = s.readReg64 rn := BitVec.add_zero _
              have hu0 : s.untagDataAddr (s.readReg64 rn) = s.readReg64 rn := by
                rw [untagDataAddr_eq_untagAddr, hrel.tbi0_eq]
                exact huntag _ (by simpa [hea0, BitVec.add_zero] using hpol 0 hpos)
              have hcellsRaw : MemCellsAgreeOutside
                  (fun a => ∃ k : Nat, k < sz.bytes ∧ a = (evalAddrMode s (.Offset rn 0#64)).1 + BitVec.ofNat 64 k)
                  s.mem (s.mem.writeSized sz (s.untagDataAddr (s.readReg64 rn)) (s.readReg64 rt)) := by
                rw [hu0, hea0]; exact mem_writeSized_cells_outside s.mem sz _ (fun k hk => ⟨k, hk, rfl⟩)
              have hcellsPol : MemCellsAgreeOutside (inWritePolicy policy s0 codeBase) s.mem
                  (s.mem.writeSized sz (s.untagDataAddr (s.readReg64 rn)) (s.readReg64 rt)) := by
                rw [hu0]; exact mem_writeSized_cells_outside s.mem sz _ (fun k hk => by simpa [hea0] using hpol k hk)
              have hperm := mem_writeSized_permsAgree s.mem sz (s.untagDataAddr (s.readReg64 rn)) (s.readReg64 rt)
              have hrel1 := rel_updateSpillsAfterStore (isExact64 := sz == .X64) hrel huntag hallow hcellsRaw hperm
                (fun h => by cases sz <;> first | rfl | exact absurd h (by decide))
                (fun h => by
                  have hsz : sz = .X64 := by cases sz <;> first | rfl | exact absurd h (by decide)
                  subst hsz; rw [hu0, hea0]
                  simpa [Mem.writeSized, mem_read64_write64_self] using getReg_matches hrel rt)
              exact ⟨hcellsPol, hperm, fun _ => ⟨rfl, rel_advancePC (rel_storeMem_of_setMem hrel1)⟩⟩
      · simp [hallow] at hchk

  | ldxr sz _ rn rt =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    dsimp only [execInstPure]
    split
    · exact execNoMem_setStatus _
    · split
      · exact execNoMem_setStatus _
      · split
        · exact execNoMem_setStatus _
        · exact noMem_ok rfl (fun _ => ⟨rfl, rel_advancePC (rel_of_core_eq (rel_writeReg_top hrel _ rt _) rfl rfl rfl rfl rfl)⟩)

  | ldapr sz rn rt =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    dsimp only [execInstPure]
    split
    · exact execNoMem_setStatus _
    · split
      · exact execNoMem_setStatus _
      · split
        · exact execNoMem_setStatus _
        · split
          · exact execNoMem_setStatus _
          · exact noMem_ok rfl (fun _ => ⟨rfl, rel_advancePC (rel_writeReg_top hrel _ rt _)⟩)

  | ldxp sz _ rn rt1 rt2 =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    dsimp only [execInstPure]
    split
    · exact execNoMem_setStatus _
    · split
      · exact execNoMem_setStatus _
      · split
        · exact execNoMem_setStatus _
        · exact noMem_ok rfl (fun _ => ⟨rfl, rel_advancePC (rel_of_core_eq (rel_writeReg_top (rel_writeReg_top hrel _ rt1 _) _ rt2 _) rfl rfl rfl rfl rfl)⟩)

  | ldrSimd sz vt addr =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    dsimp only [execInstPure]
    split
    · exact execNoMem_setStatus _
    · split
      · exact execNoMem_setStatus _
      · have hmemEq : ∀ v : BitVec 128, ((match (evalAddrMode s addr).2 with
            | some (base, newBase) => s.writeReg64 base newBase | none => s).writeVReg128 vt v).advancePC.mem = s.mem := by
          intro v; cases (evalAddrMode s addr).2 <;> rfl
        have hpcEq : ∀ v : BitVec 128, ((match (evalAddrMode s addr).2 with
            | some (base, newBase) => s.writeReg64 base newBase | none => s).writeVReg128 vt v).advancePC.pc = s.pc + 4#64 := by
          intro v; cases (evalAddrMode s addr).2 <;> rfl
        exact noMem_ok (hmemEq _) (fun _ => ⟨hpcEq _, rel_of_core_eq (rel_applyWriteback (addr := addr) hrel) rfl rfl rfl rfl rfl⟩)

  | ldpSimd sz vt1 vt2 addr =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    cases sz <;> (
      unfold execInstPure
      dsimp only
      split
      · exact execNoMem_setStatus (eff := _) _
      · split
        · exact execNoMem_setStatus (eff := _) _
        · have hmemEq : ∀ v1 v2 : BitVec 128, (((match (evalAddrMode s addr).2 with
              | some (base, newBase) => s.writeReg64 base newBase | none => s).writeVReg128 vt1 v1).writeVReg128 vt2 v2).advancePC.mem = s.mem := by
            intro v1 v2; cases (evalAddrMode s addr).2 <;> rfl
          have hpcEq : ∀ v1 v2 : BitVec 128, (((match (evalAddrMode s addr).2 with
              | some (base, newBase) => s.writeReg64 base newBase | none => s).writeVReg128 vt1 v1).writeVReg128 vt2 v2).advancePC.pc = s.pc + 4#64 := by
            intro v1 v2; cases (evalAddrMode s addr).2 <;> rfl
          exact noMem_ok (hmemEq _ _) (fun _ => ⟨hpcEq _ _, rel_of_core_eq (rel_applyWriteback (addr := addr) hrel) rfl rfl rfl rfl rfl⟩))

  | ldrSimdLit sz vt off =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    dsimp only [execInstPure]
    split
    · exact execNoMem_setStatus _
    · exact noMem_ok rfl (fun _ => ⟨rfl, rel_of_core_eq hrel rfl rfl rfl rfl rfl⟩)

  | ldnpSimd sz vt1 vt2 rn off =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    dsimp only [execInstPure]
    split
    · exact execNoMem_setStatus _
    · split
      · exact execNoMem_setStatus _
      · exact noMem_ok rfl (fun _ => ⟨rfl, rel_of_core_eq hrel rfl rfl rfl rfl rfl⟩)

  | strSimd sz vt addr =>
    dsimp only [checkInstr] at hchk
    by_cases hallow : policyAllowsAddr policy abs addr sz.bytes = true
    · simp only [hallow, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
      dsimp only [execInstPure]
      split
      · exact execNoMem_setStatus _
      · split
        · exact execNoMem_setStatus _
        · have hpol := policyAllowsAddr_sound hallow hrel
          have hpos : 0 < sz.bytes := by cases sz <;> decide
          have hu0 : s.untagDataAddr (evalAddrMode s addr).1 = (evalAddrMode s addr).1 := by
            rw [untagDataAddr_eq_untagAddr, hrel.tbi0_eq]
            exact huntag _ (by simpa [BitVec.add_zero] using hpol 0 hpos)
          have hcellsRaw : MemCellsAgreeOutside
              (fun a => ∃ k : Nat, k < sz.bytes ∧ a = (evalAddrMode s addr).1 + BitVec.ofNat 64 k)
              s.mem (s.mem.writeSimdSized sz (s.untagDataAddr (evalAddrMode s addr).1) (s.readVReg128 vt)) := by
            rw [hu0]; exact mem_writeSimdSized_cells_outside s.mem sz _ (fun k hk => ⟨k, hk, rfl⟩)
          have hcellsPol : MemCellsAgreeOutside (inWritePolicy policy s0 codeBase) s.mem
              (s.mem.writeSimdSized sz (s.untagDataAddr (evalAddrMode s addr).1) (s.readVReg128 vt)) := by
            rw [hu0]; exact mem_writeSimdSized_cells_outside s.mem sz _ hpol
          have hperm := mem_writeSimdSized_permsAgree s.mem sz (s.untagDataAddr (evalAddrMode s addr).1) (s.readVReg128 vt)
          have hrel1 := rel_updateSpillsAfterStore (isExact64 := false) (v := .top)
            hrel huntag hallow hcellsRaw hperm (fun h => nomatch h) (fun h => nomatch h)
          have hwb := rel_applyWriteback (addr := addr) (rel_storeMem_of_setMem hrel1)
          let m' := s.mem.writeSimdSized sz (s.untagDataAddr (evalAddrMode s addr).1) (s.readVReg128 vt)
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
    · simp [hallow] at hchk

  | stpSimd sz vt1 vt2 addr =>
    dsimp only [checkInstr] at hchk
    by_cases hallow : policyAllowsAddr policy abs addr (2 * sz.bytes) = true
    · simp only [hallow, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
      have hpos : 0 < sz.bytes := by cases sz <;> decide
      have hstp_ok : ∀ (stepBytes : BitVec 64), stepBytes = BitVec.ofNat 64 sz.bytes →
          let ea1 := s.untagDataAddr (evalAddrMode s addr).1
          let ea2 := s.untagDataAddr ((evalAddrMode s addr).1 + stepBytes)
          let m1 := s.mem.writeSimdSized sz ea1 (s.readVReg128 vt1)
          let m2 := m1.writeSimdSized sz ea2 (s.readVReg128 vt2)
          let s1 := s.storeMem m2
          let s2 := match (evalAddrMode s addr).2 with
            | some (base, newBase) => s1.writeReg64 base newBase
            | none => s1
          let s' := (if !checkAddrSPAligned s addr then s.setStatus (.Exception "SP alignment fault")
            else if !(s.mem.canWrite ea1 sz.bytes && s.mem.canWrite ea2 sz.bytes) then s.setStatus (.Exception "permission fault")
            else s2.advancePC)
          MemCellsAgreeOutside (inWritePolicy policy s0 codeBase) s.mem s'.mem ∧
          MemPermsAgree s.mem s'.mem ∧
          (s'.status = .Running → StepPostRel s0 codeBase s s'
            (.fallthrough (applyWriteback (updateSpillsAfterPairStore abs addr sz.bytes false .top .top) addr))) := by
        intro stepBytes hstB
        subst hstB
        dsimp only
        split
        · exact execNoMem_setStatus (eff := _) _
        · split
          · exact execNoMem_setStatus (eff := _) _
          · have hpol := policyAllowsAddr_sound hallow hrel
            have hu1 : s.untagDataAddr (evalAddrMode s addr).1 = (evalAddrMode s addr).1 := by
              rw [untagDataAddr_eq_untagAddr, hrel.tbi0_eq]
              exact huntag _ (by simpa [BitVec.add_zero] using hpol 0 (by omega))
            have hu2 : s.untagDataAddr ((evalAddrMode s addr).1 + BitVec.ofNat 64 sz.bytes) =
                (evalAddrMode s addr).1 + BitVec.ofNat 64 sz.bytes := by
              rw [untagDataAddr_eq_untagAddr, hrel.tbi0_eq]
              exact huntag _ (hpol sz.bytes (by omega))
            let m1 := s.mem.writeSimdSized sz (s.untagDataAddr (evalAddrMode s addr).1) (s.readVReg128 vt1)
            let m2 := m1.writeSimdSized sz (s.untagDataAddr ((evalAddrMode s addr).1 + BitVec.ofNat 64 sz.bytes)) (s.readVReg128 vt2)
            have hcells1Pol : MemCellsAgreeOutside (inWritePolicy policy s0 codeBase) s.mem m1 := by
              dsimp only [m1]; rw [hu1]
              exact mem_writeSimdSized_cells_outside s.mem sz _ (fun k hk => hpol k (by omega))
            have hcells2Pol : MemCellsAgreeOutside (inWritePolicy policy s0 codeBase) m1 m2 := by
              dsimp only [m2]; rw [hu2]
              exact mem_writeSimdSized_cells_outside m1 sz _ (fun k hk => by
                rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hpol (sz.bytes + k) (by omega))
            have hperm1 := mem_writeSimdSized_permsAgree s.mem sz (s.untagDataAddr (evalAddrMode s addr).1) (s.readVReg128 vt1)
            have hperm2 := mem_writeSimdSized_permsAgree m1 sz (s.untagDataAddr ((evalAddrMode s addr).1 + BitVec.ofNat 64 sz.bytes)) (s.readVReg128 vt2)
            have hcells1Raw : MemCellsAgreeOutside
                (fun a => ∃ k : Nat, k < sz.bytes ∧ a = (evalAddrMode s addr).1 + BitVec.ofNat 64 k) s.mem m1 := by
              dsimp only [m1]; rw [hu1]; exact mem_writeSimdSized_cells_outside s.mem sz _ (fun k hk => ⟨k, hk, rfl⟩)
            have hcells2Raw : MemCellsAgreeOutside
                (fun a => ∃ k : Nat, k < sz.bytes ∧ a = (evalAddrMode s addr).1 + BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 k) m1 m2 := by
              dsimp only [m2]; rw [hu2]; exact mem_writeSimdSized_cells_outside m1 sz _ (fun k hk => ⟨k, hk, rfl⟩)
            have hrel1 := rel_updateSpillsAfterPairStore (isExact64 := false) (v1 := .top) (v2 := .top)
              hrel huntag hallow hcells1Raw hperm1 hcells2Raw hperm2
              (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h)
            have hwb := rel_applyWriteback (addr := addr) (rel_storeMem_of_setMem hrel1)
            have hpcEq : (match (evalAddrMode s addr).2 with
                | some (base, newBase) => (s.storeMem m2).writeReg64 base newBase
                | none => s.storeMem m2).advancePC.pc = s.pc + 4#64 := by
              cases (evalAddrMode s addr).2 <;> rfl
            have hmemEq : (match (evalAddrMode s addr).2 with
                | some (base, newBase) => (s.storeMem m2).writeReg64 base newBase
                | none => s.storeMem m2).advancePC.mem = m2 := by
              cases (evalAddrMode s addr).2 <;> rfl
            refine ⟨hmemEq ▸ memCellsAgreeOutside_trans hcells1Pol hcells2Pol,
              hmemEq ▸ memPermsAgree_trans hperm1 hperm2, fun _ => ⟨hpcEq, ?_⟩⟩
            rw [evalAddrMode_storeMem] at hwb
            exact rel_advancePC hwb
      exact hstp_ok _ (by cases sz <;> rfl)
    · simp [hallow] at hchk

  | stnpSimd sz vt1 vt2 rn off =>
    dsimp only [checkInstr] at hchk
    by_cases hallow : policyAllowsAddr policy abs (.Offset rn off) (2 * sz.bytes) = true
    · simp only [hallow, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
      dsimp only [execInstPure]
      split
      · exact execNoMem_setStatus _
      · split
        · exact execNoMem_setStatus _
        · have hpos : 0 < sz.bytes := by cases sz <;> decide
          have hpol := policyAllowsAddr_sound hallow hrel
          have hu1 : s.untagDataAddr (s.readReg64 rn + off) = s.readReg64 rn + off := by
            rw [untagDataAddr_eq_untagAddr, hrel.tbi0_eq]
            exact huntag _ (by simpa [evalAddrMode, BitVec.add_zero] using hpol 0 (by omega))
          have hu2 : s.untagDataAddr (s.readReg64 rn + off + BitVec.ofNat 64 sz.bytes) =
              s.readReg64 rn + off + BitVec.ofNat 64 sz.bytes := by
            rw [untagDataAddr_eq_untagAddr, hrel.tbi0_eq]
            exact huntag _ (by simpa [evalAddrMode] using hpol sz.bytes (by omega))
          let m1 := s.mem.writeSimdSized sz (s.untagDataAddr (s.readReg64 rn + off)) (s.readVReg128 vt1)
          let m2 := m1.writeSimdSized sz (s.untagDataAddr (s.readReg64 rn + off + BitVec.ofNat 64 sz.bytes)) (s.readVReg128 vt2)
          have hcells1Pol : MemCellsAgreeOutside (inWritePolicy policy s0 codeBase) s.mem m1 := by
            dsimp only [m1]; rw [hu1]
            exact mem_writeSimdSized_cells_outside s.mem sz _ (fun k hk => by simpa [evalAddrMode] using hpol k (by omega))
          have hcells2Pol : MemCellsAgreeOutside (inWritePolicy policy s0 codeBase) m1 m2 := by
            dsimp only [m2]; rw [hu2]
            exact mem_writeSimdSized_cells_outside m1 sz _ (fun k hk => by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]; simpa [evalAddrMode] using hpol (sz.bytes + k) (by omega))
          have hperm1 := mem_writeSimdSized_permsAgree s.mem sz (s.untagDataAddr (s.readReg64 rn + off)) (s.readVReg128 vt1)
          have hperm2 := mem_writeSimdSized_permsAgree m1 sz (s.untagDataAddr (s.readReg64 rn + off + BitVec.ofNat 64 sz.bytes)) (s.readVReg128 vt2)
          have hcells1Raw : MemCellsAgreeOutside
              (fun a => ∃ k : Nat, k < sz.bytes ∧ a = (evalAddrMode s (.Offset rn off)).1 + BitVec.ofNat 64 k) s.mem m1 := by
            dsimp only [m1]; rw [hu1]; exact mem_writeSimdSized_cells_outside s.mem sz _ (fun k hk => ⟨k, hk, rfl⟩)
          have hcells2Raw : MemCellsAgreeOutside
              (fun a => ∃ k : Nat, k < sz.bytes ∧ a = (evalAddrMode s (.Offset rn off)).1 + BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 k) m1 m2 := by
            dsimp only [m2]; rw [hu2]; exact mem_writeSimdSized_cells_outside m1 sz _ (fun k hk => ⟨k, hk, rfl⟩)
          have hrel1 := rel_updateSpillsAfterPairStore (isExact64 := false) (v1 := .top) (v2 := .top)
            hrel huntag hallow hcells1Raw hperm1 hcells2Raw hperm2
            (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h)
          exact ⟨memCellsAgreeOutside_trans hcells1Pol hcells2Pol, memPermsAgree_trans hperm1 hperm2,
            fun _ => ⟨rfl, rel_advancePC (rel_storeMem_of_setMem hrel1)⟩⟩
    · simp [hallow] at hchk

  | b off =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    exact noMem_ok rfl (fun _ => ⟨rfl, rel_setPC hrel⟩)

  | cbz w isNonZero rt off =>
    dsimp only [checkInstr] at hchk
    cases w with
    | W32 =>
      simp only [Option.some.injEq] at hchk; subst hchk
      cases isNonZero <;> (
        simp only [execInstPure, Bool.false_eq_true, ↓reduceIte]
        split
        · exact noMem_ok rfl (fun _ => Or.inl ⟨rfl, rel_setPC hrel⟩)
        · exact noMem_ok rfl (fun _ => Or.inr ⟨rfl, rel_advancePC hrel⟩))
    | W64 =>
      cases rt with
      | gpr idx =>
        cases isNonZero with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
          dsimp only [execInstPure, CpuState.readReg]
          simp only [Bool.false_eq_true, ↓reduceIte]
          split
          · exact noMem_ok rfl (fun _ => Or.inl ⟨rfl, rel_setPC hrel⟩)
          · rename_i hne
            have hne0 : s.readReg64 (.gpr idx) ≠ 0#64 := fun h => hne (beq_iff_eq.mpr h)
            exact noMem_ok rfl (fun _ => Or.inr ⟨rfl, rel_advancePC (rel_markCursorsNz hrel hne0)⟩)
        | true =>
          simp only [↓reduceIte, Option.some.injEq] at hchk; subst hchk
          dsimp only [execInstPure, CpuState.readReg]
          simp only [↓reduceIte]
          split
          · rename_i hne
            have hne0 : s.readReg64 (.gpr idx) ≠ 0#64 := fun h => by simp [h] at hne
            exact noMem_ok rfl (fun _ => Or.inl ⟨rfl, rel_setPC (rel_markCursorsNz hrel hne0)⟩)
          · exact noMem_ok rfl (fun _ => Or.inr ⟨rfl, rel_advancePC hrel⟩)
      | sp | xzr =>
        simp only [Option.some.injEq] at hchk; subst hchk
        cases isNonZero <;> (
          simp only [execInstPure, Bool.false_eq_true, ↓reduceIte]
          split
          · exact noMem_ok rfl (fun _ => Or.inl ⟨rfl, rel_setPC hrel⟩)
          · exact noMem_ok rfl (fun _ => Or.inr ⟨rfl, rel_advancePC hrel⟩))

  | tbz _ _ _ _ off =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    dsimp only [execInstPure]
    split
    · exact noMem_ok rfl (fun _ => Or.inl ⟨rfl, rel_setPC hrel⟩)
    · exact noMem_ok rfl (fun _ => Or.inr ⟨rfl, rel_advancePC hrel⟩)

  | bCond cond off =>
    dsimp only [checkInstr] at hchk
    cases cond with
    | NE =>
      cases hfz : abs.flagsZ with
      | some idx =>
        rw [hfz] at hchk; simp only [Option.some.injEq] at hchk; subst hchk
        dsimp only [execInstPure]
        by_cases hnz : ConditionHolds .NE s.pstate = true
        · simp only [hnz, ↓reduceIte]
          have hzF : s.pstate.z = false := by
            dsimp only [ConditionHolds] at hnz; cases hz : s.pstate.z <;> simp [hz] at hnz ⊢
          have hne0 : s.readReg64 (.gpr idx) ≠ 0#64 := fun h => by
            have := hrel.flagsZ_ok idx hfz; rw [hzF, h] at this; cases this
          exact noMem_ok rfl (fun _ => Or.inl ⟨rfl, rel_setPC (rel_markCursorsNz hrel hne0)⟩)
        · simp only [hnz]
          exact noMem_ok rfl (fun _ => Or.inr ⟨rfl, rel_advancePC hrel⟩)
      | none =>
        rw [hfz] at hchk; simp only [Option.some.injEq] at hchk; subst hchk
        dsimp only [execInstPure]
        split
        · exact noMem_ok rfl (fun _ => Or.inl ⟨rfl, rel_setPC hrel⟩)
        · exact noMem_ok rfl (fun _ => Or.inr ⟨rfl, rel_advancePC hrel⟩)
    | EQ =>
      cases hfz : abs.flagsZ with
      | some idx =>
        rw [hfz] at hchk; simp only [Option.some.injEq] at hchk; subst hchk
        dsimp only [execInstPure]
        by_cases hnz : ConditionHolds .EQ s.pstate = true
        · simp only [hnz, ↓reduceIte]
          exact noMem_ok rfl (fun _ => Or.inl ⟨rfl, rel_setPC hrel⟩)
        · simp only [hnz]
          have hzF : s.pstate.z = false := by
            dsimp only [ConditionHolds] at hnz; cases hz : s.pstate.z <;> simp [hz] at hnz ⊢
          have hne0 : s.readReg64 (.gpr idx) ≠ 0#64 := fun h => by
            have := hrel.flagsZ_ok idx hfz; rw [hzF, h] at this; cases this
          exact noMem_ok rfl (fun _ => Or.inr ⟨rfl, rel_advancePC (rel_markCursorsNz hrel hne0)⟩)
      | none =>
        rw [hfz] at hchk; simp only [Option.some.injEq] at hchk; subst hchk
        dsimp only [execInstPure]
        split
        · exact noMem_ok rfl (fun _ => Or.inl ⟨rfl, rel_setPC hrel⟩)
        · exact noMem_ok rfl (fun _ => Or.inr ⟨rfl, rel_advancePC hrel⟩)
    | CC =>
      cases hfc : abs.flagsCmp with
      | some p =>
        rcases p with ⟨i, n⟩
        rw [hfc] at hchk; simp only [Option.some.injEq] at hchk; subst hchk
        dsimp only [execInstPure]
        by_cases hnc : ConditionHolds .CC s.pstate = true
        · simp only [hnc, ↓reduceIte]
          have hcF : s.pstate.c = false := by
            dsimp only [ConditionHolds] at hnc; cases hc : s.pstate.c <;> simp [hc] at hnc ⊢
          have hlt : (s.readReg64 (.gpr i)).toNat < (s0.readReg64 (.gpr n)).toNat := by
            have h := hrel.flagsCmp_ok i n hfc; rw [hcF] at h
            have hnot : ¬ ((s0.readReg64 (.gpr n)).toNat ≤ (s.readReg64 (.gpr i)).toNat) := by
              intro hle; rw [decide_eq_true hle] at h; cases h
            omega
          exact noMem_ok rfl (fun _ => Or.inl ⟨rfl, rel_setPC (rel_markIdxLt hrel hlt)⟩)
        · simp only [hnc]
          exact noMem_ok rfl (fun _ => Or.inr ⟨rfl, rel_advancePC hrel⟩)
      | none =>
        rw [hfc] at hchk; simp only [Option.some.injEq] at hchk; subst hchk
        dsimp only [execInstPure]
        split
        · exact noMem_ok rfl (fun _ => Or.inl ⟨rfl, rel_setPC hrel⟩)
        · exact noMem_ok rfl (fun _ => Or.inr ⟨rfl, rel_advancePC hrel⟩)
    | CS =>
      cases hfc : abs.flagsCmp with
      | some p =>
        rcases p with ⟨i, n⟩
        rw [hfc] at hchk; simp only [Option.some.injEq] at hchk; subst hchk
        dsimp only [execInstPure]
        by_cases hnc : ConditionHolds .CS s.pstate = true
        · simp only [hnc, ↓reduceIte]
          exact noMem_ok rfl (fun _ => Or.inl ⟨rfl, rel_setPC hrel⟩)
        · simp only [hnc]
          have hcF : s.pstate.c = false := by
            dsimp only [ConditionHolds] at hnc; cases hc : s.pstate.c <;> simp [hc] at hnc ⊢
          have hlt : (s.readReg64 (.gpr i)).toNat < (s0.readReg64 (.gpr n)).toNat := by
            have h := hrel.flagsCmp_ok i n hfc; rw [hcF] at h
            have hnot : ¬ ((s0.readReg64 (.gpr n)).toNat ≤ (s.readReg64 (.gpr i)).toNat) := by
              intro hle; rw [decide_eq_true hle] at h; cases h
            omega
          exact noMem_ok rfl (fun _ => Or.inr ⟨rfl, rel_advancePC (rel_markIdxLt hrel hlt)⟩)
      | none =>
        rw [hfc] at hchk; simp only [Option.some.injEq] at hchk; subst hchk
        dsimp only [execInstPure]
        split
        · exact noMem_ok rfl (fun _ => Or.inl ⟨rfl, rel_setPC hrel⟩)
        · exact noMem_ok rfl (fun _ => Or.inr ⟨rfl, rel_advancePC hrel⟩)
    | MI | PL | VS | VC | HI | LS | GE | LT | GT | LE | AL | NV =>
      simp only [Option.some.injEq] at hchk; subst hchk
      dsimp only [execInstPure]
      split
      · exact noMem_ok rfl (fun _ => Or.inl ⟨rfl, rel_setPC hrel⟩)
      · exact noMem_ok rfl (fun _ => Or.inr ⟨rfl, rel_advancePC hrel⟩)

  | ret rn =>
    dsimp only [checkInstr] at hchk
    by_cases hlr : (rn == .lr) = true
    · simp only [hlr, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
      have hrn : rn = .lr := (reg_beq_eq_true_iff _ _).mp hlr
      subst hrn
      exact noMem_ok rfl (fun _ => ⟨rfl, rel_setPC hrel⟩)
    · simp [hlr] at hchk

  | nop | prfm _ _ | prfmLit _ _ =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    dsimp only [execInstPure]
    exact noMem_ok rfl (fun _ => ⟨rfl, rel_of_core_eq hrel rfl rfl rfl rfl rfl⟩)

  | msrDitImm _ =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    dsimp only [execInstPure, CpuState.setDit]
    split
    · exact execNoMem_setStatus _
    · exact noMem_ok rfl (fun _ => ⟨rfl, rel_of_core_eq hrel rfl rfl rfl rfl rfl⟩)

  | hint _ =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    dsimp only [execInstPure]
    split
    · exact noMem_ok rfl (fun _ => ⟨rfl, rel_advancePC hrel⟩)
    · exact execNoMem_setStatus _

  | barrier _ _ =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    dsimp only [execInstPure, CpuState.dsbIcache, CpuState.isbIcache]
    repeat (any_goals first
      | exact noMem_ok rfl (fun _ => ⟨rfl, rel_of_core_eq hrel rfl rfl rfl rfl rfl⟩)
      | split)

  | sysReg isRead sysreg rt =>
    dsimp only [checkInstr] at hchk
    cases isRead with
    | true =>
      simp only [↓reduceIte, Option.some.injEq] at hchk; subst hchk
      dsimp only [execInstPure]
      repeat (any_goals first
        | exact noMem_ok rfl (fun _ => ⟨rfl, rel_advancePC (rel_setRegAndDrop_top hrel rt _)⟩)
        | exact noMem_ok rfl (fun h => by cases h)
        | exact execNoMem_setStatus (eff := _) _
        | split)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
      dsimp only [execInstPure, CpuState.setFpcr, CpuState.setFpsr, CpuState.setDit]
      simp only [Bool.false_eq_true, ↓reduceIte]
      repeat (any_goals first
        | exact noMem_ok rfl (fun _ => ⟨rfl, rel_of_core_eq (rel_clearFlags hrel) rfl rfl rfl rfl rfl⟩)
        | exact noMem_ok rfl (fun _ => ⟨rfl, rel_of_core_eq (rel_setPState_clearFlags _ hrel) rfl rfl rfl rfl rfl⟩)
        | exact noMem_ok rfl (fun h => by cases h)
        | exact execNoMem_setStatus (eff := _) _
        | split)

  | fmovGprVec sf ftype rmode opcode rn rd =>
    exact sound_fmovGprVec sf ftype rmode opcode rn rd hchk hrel

  | fpFixedConv sf ftype rmode opcode scale rn rd =>
    exact sound_fpFixedConv sf ftype rmode opcode scale rn rd hchk hrel

  | fpCompare ftype rm op rn opcode2 =>
    exact sound_fpCompare ftype rm op rn opcode2 hchk hrel

  | fpCondCompare ftype rm cond rn op nzcv =>
    exact sound_fpCondCompare ftype rm cond rn op nzcv hchk hrel

  | simdInsDup q op imm5 imm4 rn rd =>
    exact sound_simdInsDup q op imm5 imm4 rn rd hchk hrel

  | fpDataProc1 a b c d =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    exact sound_simd_pure_vreg (.fpDataProc1 a b c d) hrel
  | fpDataProc2 a b c d e =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    exact sound_simd_pure_vreg (.fpDataProc2 a b c d e) hrel
  | fpImm a b c =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    exact sound_simd_pure_vreg (.fpImm a b c) hrel
  | fpCondSelect a b c d e =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    exact sound_simd_pure_vreg (.fpCondSelect a b c d e) hrel
  | fpDataProc3 a b c d e f g =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    exact sound_simd_pure_vreg (.fpDataProc3 a b c d e f g) hrel
  | simdImmShift a b c d e f g =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    exact sound_simd_pure_vreg (.simdImmShift a b c d e f g) hrel
  | simdThreeSame a b c d e f g =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    exact sound_simd_pure_vreg (.simdThreeSame a b c d e f g) hrel
  | simdTwoRegMisc a b c d e f =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    exact sound_simd_pure_vreg (.simdTwoRegMisc a b c d e f) hrel
  | simdAcrossLanes a b c d e f =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    exact sound_simd_pure_vreg (.simdAcrossLanes a b c d e f) hrel
  | simdPermute a b c d e f =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    exact sound_simd_pure_vreg (.simdPermute a b c d e f) hrel
  | simdExt a b c d e =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    exact sound_simd_pure_vreg (.simdExt a b c d e) hrel
  | simdTbl a b c d e f =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    exact sound_simd_pure_vreg (.simdTbl a b c d e f) hrel
  | simdAddpScalar a b =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    exact sound_simd_pure_vreg (.simdAddpScalar a b) hrel
  | simdDupScalar a b c =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    exact sound_simd_pure_vreg (.simdDupScalar a b c) hrel
  | simdShlScalar a b c =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    exact sound_simd_pure_vreg (.simdShlScalar a b c) hrel
  | simdPmull a b c d e =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    exact sound_simd_pure_vreg (.simdPmull a b c d e) hrel
  | simdThreeDiff a b c d e f g =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    exact sound_simd_pure_vreg (.simdThreeDiff a b c d e f g) hrel
  | aes a b c =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    exact sound_simd_pure_vreg (.aes a b c) hrel
  | cryptoSha2Reg a b c =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    exact sound_simd_pure_vreg (.cryptoSha2Reg a b c) hrel
  | cryptoSha3Reg a b c d =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    exact sound_simd_pure_vreg (.cryptoSha3Reg a b c d) hrel
  | cryptoSha512Reg2 a b =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    exact sound_simd_pure_vreg (.cryptoSha512Reg2 a b) hrel
  | cryptoSha512Reg3 a b c d =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    exact sound_simd_pure_vreg (.cryptoSha512Reg3 a b c d) hrel
  | cryptoSha3FourReg a b c d e =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    exact sound_simd_pure_vreg (.cryptoSha3FourReg a b c d e) hrel
  | cryptoXar a b c d =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    exact sound_simd_pure_vreg (.cryptoXar a b c d) hrel

  | _ => simp [checkInstr] at hchk

private theorem checkInstr_not_sve {policy : WritePolicy} {abs : AbsState}
    {inst : Instr} {eff : InstrEffect} (h : checkInstr policy abs inst = some eff) :
    ∀ op, inst ≠ .sve op := by
  rintro op rfl
  simp [checkInstr] at h

private theorem isValidMovprfxTarget_eq_false_of_not_sve (mp : PendingMovprfx) {inst : Instr}
    (h : ∀ op, inst ≠ .sve op) :
    Sve.isValidMovprfxTarget mp inst = false := by
  cases inst with
  | sve op => exact absurd rfl (h op)
  | _ => rfl

/-- Single-instruction soundness for the full mostly-functional evaluator `execInst`, covering
    deterministic instructions, nondeterministic `MSR FPCR` trap-enable writes, and fail-closed
    `CONSTRAINED UNPREDICTABLE MOVPRFX` traps (since `checkInstr` rejects all `.sve` instructions). -/
theorem checkInstr_sound_execInst {OsExt VmExt : Type} [VmMeta VmExt]
    {policy : WritePolicy} {abs : AbsState} {inst : Instr} {eff : InstrEffect}
    {s0 s s' : CpuState OsExt VmExt} {codeBase : BitVec 64}
    (hchk : checkInstr policy abs inst = some eff)
    (hrel : OriginStateRel s0 codeBase abs s)
    (huntag : PolicyUntagged policy s0 codeBase)
    (hexec : (execInst inst s).Rel s') :
    MemCellsAgreeOutside (inWritePolicy policy s0 codeBase) s.mem s'.mem ∧
    MemPermsAgree s.mem s'.mem ∧
    (s'.status = .Running → StepPostRel s0 codeBase s s' eff) := by
  unfold execInst at hexec
  cases hmp : s.sve.pendingMovprfx with
  | some mp =>
    rw [hmp] at hexec; dsimp only at hexec
    rw [isValidMovprfxTarget_eq_false_of_not_sve mp (checkInstr_not_sve hchk)] at hexec
    dsimp only [Bool.false_eq_true, ↓reduceIte, ExecResult.Rel] at hexec
    subst hexec
    exact execNoMem_setStatus _
  | none =>
    rw [hmp] at hexec; dsimp only at hexec
    have hdet : execInstCore inst s = .det (execInstPure inst s) := by
      unfold execInstCore
      split
      · exact absurd rfl (checkInstr_not_sve hchk _)
      · rfl
    rw [hdet] at hexec
    dsimp only [ExecResult.Rel] at hexec
    subst hexec
    exact checkInstr_sound hchk hrel huntag

end ProofLib.Arm64.Origin

