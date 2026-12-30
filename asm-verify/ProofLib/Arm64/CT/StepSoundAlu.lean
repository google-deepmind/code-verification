/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.CT.StepDefs

/-!
# Single-Step CT Soundness — ALU, Control Flow, System/DIT, & SIMD/Crypto (`ProofLib.Arm64.CT.StepSoundAlu`)

- **Layer / Role**: Untrusted AArch64 constant-time lifting metatheory (`prooflib-arm64`,
  `Role::Proof`, `0 TCB`).
- **Purpose**: Proves `StepCtOk` for all non-memory instruction classes accepted by `checkInstr`:
  integer immediate & register ALU (including `UDIV`/`SDIV` on public operands and `CRC32`),
  control flow (`B`, `B.cond`, `CBZ`/`CBNZ`, `TBZ`/`TBNZ`, `RET .lr`), `NOP`/`HINT`/`BARRIER`,
  `MSR DIT`, public `MRS`/`MSR`, bitwise `FMOV (general)`, and AdvSIMD/Crypto (`DUP`/`INS`/
  `UMOV`/`SMOV`, shifts, three-same, two-reg-misc, across-lanes, permute, ext, scalar, `PMULL`,
  three-diff, `AES`, `SHA*`, `XAR`).
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.CT

open _root_.Arm64 _root_.Arm64.Process Specs.Dsl

/-! ## 1. Reusable Soundness Helpers -/

/-- Helper for instructions whose `instEffectsBase` is `[]` on both states. -/
theorem pure_stepEffects_ok {model : LeakageModel} {prog : Program}
    {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State} {inst : Instr}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂)
    (hf₁ : prog.fetchState s₁ = some inst)
    (hf₂ : prog.fetchState s₂ = some inst)
    (hb₁ : instEffectsBase s₁ (execInstPure inst s₁) inst = [])
    (hb₂ : instEffectsBase s₂ (execInstPure inst s₂) inst = [])
    (hnd : lr₁ = lr₂ → ditCovers model abs inst = false →
      nonDitDataVals s₁ (execInstPure inst s₁) inst [] =
      nonDitDataVals s₂ (execInstPure inst s₂) inst []) :
    (ctTrace? (model.stepEffects prog s₁ (execInstPure inst s₁))).isSome = true ∧
    (lr₁ = lr₂ →
      model.stepEffects prog s₁ (execInstPure inst s₁) =
      model.stepEffects prog s₂ (execInstPure inst s₂)) := by
  refine stepEffects_ct_congr h hf₁ hf₂
    (by simp [hb₁]) (by simp [hb₁]) (by simp [hb₂])
    (fun _ => by rw [hb₁, hb₂]) (fun hlr hcov => by rw [hb₁, hb₂]; exact hnd hlr hcov)

/-- Helper for `LowEqv` preservation across `writeReg` + optional `setPState` + `advancePC`. -/
theorem lowEqv_alu_optPs {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) (w : RegWidth) (rd : Reg) (setsFlags : Bool) (p : Bool)
    (res₁ res₂ : BitVec 64) (optPs₁ optPs₂ : Option PState)
    (hOpt : (setsFlags = true → ∃ ps₁ ps₂, optPs₁ = some ps₁ ∧ optPs₂ = some ps₂ ∧ (p = true → ps₁ = ps₂)) ∧
            (setsFlags = false → optPs₁ = none ∧ optPs₂ = none))
    (hRes : p = true → res₁ = res₂) :
    let s₁' := (match optPs₁ with | some ps => (s₁.writeReg w rd res₁).setPState ps | none => s₁.writeReg w rd res₁).advancePC
    let s₂' := (match optPs₂ with | some ps => (s₂.writeReg w rd res₂).setPState ps | none => s₂.writeReg w rd res₂).advancePC
    s₁'.pc = s₁.pc + 4#64 ∧
    LowEqv lr₁ lr₂ (if setsFlags then (abs.setReg rd p).setNzcv p else abs.setReg rd p) s₁' s₂' := by
  have hw := h.writeReg_both w rd p res₁ res₂ hRes
  cases setsFlags with
  | false =>
    obtain ⟨h1, h2⟩ := hOpt.2 rfl
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, hw.advancePC_both⟩
  | true =>
    obtain ⟨ps₁, ps₂, h1, h2, hps⟩ := hOpt.1 rfl
    simp only [h1, h2, ↓reduceIte]
    exact ⟨rfl, (hw.setPState_both p ps₁ ps₂ hps).advancePC_both⟩

/-- Helper for `LowEqv` preservation across `applySimdResult` when both states stay `.Running`. -/
theorem lowEqv_applySimdResult {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) (rd : VReg) (p : Bool)
    (r₁ r₂ : Except String (BitVec 128))
    (hr₁ : (applySimdResult s₁ rd r₁).status = .Running)
    (hr₂ : (applySimdResult s₂ rd r₂).status = .Running)
    (heq : p = true → r₁ = r₂) :
    (applySimdResult s₁ rd r₁).pc = s₁.pc + 4#64 ∧
    LowEqv lr₁ lr₂ (abs.setVreg rd p) (applySimdResult s₁ rd r₁) (applySimdResult s₂ rd r₂) := by
  cases r₁ with
  | error msg => simp [applySimdResult] at hr₁
  | ok v₁ =>
    cases r₂ with
    | error msg => simp [applySimdResult] at hr₂
    | ok v₂ =>
      simp only [applySimdResult]
      exact ⟨rfl, (h.writeVReg128_both rd p v₁ v₂ (fun hp => by
        have h' := heq hp; cases h'; rfl)).advancePC_both⟩

/-- Helper for `LowEqv` preservation across `applySimdSatResult` when both states stay `.Running`
    and their optional `FPSR.QC` saturation flags agree. -/
theorem lowEqv_applySimdSatResult {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) (rd : VReg) (p : Bool)
    (r₁ r₂ : Except String (BitVec 128)) (f₁ f₂ : Option (BitVec 32))
    (hr₁ : (applySimdSatResult s₁ rd r₁ f₁).status = .Running)
    (hr₂ : (applySimdSatResult s₂ rd r₂ f₂).status = .Running)
    (heq : p = true → r₁ = r₂)
    (hfeq : f₁ = f₂) :
    (applySimdSatResult s₁ rd r₁ f₁).pc = s₁.pc + 4#64 ∧
    LowEqv lr₁ lr₂ (abs.setVreg rd p)
      (applySimdSatResult s₁ rd r₁ f₁) (applySimdSatResult s₂ rd r₂ f₂) := by
  subst hfeq
  cases r₁ with
  | error msg => simp [applySimdSatResult] at hr₁
  | ok v₁ =>
    cases r₂ with
    | error msg => simp [applySimdSatResult] at hr₂
    | ok v₂ =>
      have hv : p = true → v₁ = v₂ := fun hp => by have h' := heq hp; cases h'; rfl
      have hw := h.writeVReg128_both rd p v₁ v₂ hv
      cases f₁ with
      | none => exact ⟨rfl, hw.advancePC_both⟩
      | some fl =>
        simp only [applySimdSatResult]
        exact ⟨rfl, (hw.orFpsr_both fl fl rfl).advancePC_both⟩

/-- Helper for `vregWords` equality when `v` is public. -/
theorem vregWords_eq_of_pub {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) {v : VReg} (hv : abs.isVregPub v = true) :
    vregWords s₁ v = vregWords s₂ v := by
  have hv' : s₁.vregs.read v = s₂.vregs.read v := h.readVReg128_eq hv
  unfold vregWords
  dsimp only
  rw [hv']

private theorem evalAddSub_snd_spec (w : RegWidth) (op : AddSubOp) (x₁ x₂ y₁ y₂ : BitVec 64)
    (c₁ c₂ : Option Bool) (p : Bool) (hEq : p = true → x₁ = x₂ ∧ y₁ = y₂ ∧ c₁ = c₂) :
    (op.setsFlags = true → ∃ ps₁ ps₂,
      (evalAddSub w op x₁ y₁ c₁).2 = some ps₁ ∧
      (evalAddSub w op x₂ y₂ c₂).2 = some ps₂ ∧ (p = true → ps₁ = ps₂)) ∧
    (op.setsFlags = false →
      (evalAddSub w op x₁ y₁ c₁).2 = none ∧ (evalAddSub w op x₂ y₂ c₂).2 = none) := by
  cases op with
  | ADD | SUB =>
    refine ⟨(fun h => by cases h), (fun _ => ?_)⟩
    cases w <;> simp [evalAddSub]
  | ADDS | SUBS =>
    refine ⟨(fun _ => ?_), (fun h => by cases h)⟩
    cases w <;> refine ⟨_, _, rfl, rfl, fun hp => ?_⟩ <;>
      (obtain ⟨hx, hy, hc⟩ := hEq hp; subst hx; subst hy; subst hc; rfl)

private theorem evalLogical_snd_spec (w : RegWidth) (op : LogicalOp) (x₁ x₂ y₁ y₂ : BitVec 64)
    (ps₁ ps₂ : PState) (p : Bool) (hEq : p = true → x₁ = x₂ ∧ y₁ = y₂) :
    (logicalSetsFlags op = true → ∃ q₁ q₂,
      (evalLogical w op x₁ y₁ ps₁).2 = some q₁ ∧
      (evalLogical w op x₂ y₂ ps₂).2 = some q₂ ∧ (p = true → q₁ = q₂)) ∧
    (logicalSetsFlags op = false →
      (evalLogical w op x₁ y₁ ps₁).2 = none ∧ (evalLogical w op x₂ y₂ ps₂).2 = none) := by
  cases op with
  | AND | BIC | ORR | ORN | EOR | EON =>
    refine ⟨(fun h => by cases h), (fun _ => ?_)⟩
    cases w <;> simp [evalLogical]
  | ANDS | BICS =>
    refine ⟨(fun _ => ?_), (fun h => by cases h)⟩
    cases w <;> refine ⟨_, _, rfl, rfl, fun hp => ?_⟩ <;>
      (obtain ⟨hx, hy⟩ := hEq hp; subst hx; subst hy; rfl)

private theorem p_true_of_check {cov p : Bool} (h : (!cov && !p) = false) (hcov : cov = false) :
    p = true := by
  cases p <;> simp [hcov] at h ⊢

private theorem writeReg32_both_aux {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) (r : Reg) (isPub : Bool) (v₁ v₂ : BitVec 32)
    (hv : isPub = true → v₁ = v₂) :
    LowEqv lr₁ lr₂ (abs.setReg r isPub) (s₁.writeReg32 r v₁) (s₂.writeReg32 r v₂) :=
  h.writeReg64_both r isPub (v₁.zeroExtend 64) (v₂.zeroExtend 64) (fun hp => by rw [hv hp])

/-! ## 2. Soundness for Integer ALU, Branches, & System/DIT Instructions -/

private theorem reg_beq_eq {a b : Reg} (h : (a == b) = true) : a = b := by
  cases a with
  | xzr => cases b <;> first | rfl | cases h
  | sp => cases b <;> first | rfl | cases h
  | gpr i =>
    cases b with
    | xzr | sp => cases h
    | gpr j =>
      have hij : (i == j) = true := h
      exact congrArg Reg.gpr (beq_iff_eq.mp hij)

theorem checkInstr_sound_alu {model : LeakageModel} {prog : Program}
    {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    {inst : Instr} {eff : InstrEffect}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂)
    (hf₁ : prog.fetchState s₁ = some inst)
    (hf₂ : prog.fetchState s₂ = some inst)
    (hrun₁ : (execInstPure inst s₁).status = .Running)
    (hrun₂ : (execInstPure inst s₂).status = .Running)
    (hchk : checkInstr model abs inst = some eff) :
    match inst with
    | .adr .. | .addSubImm .. | .logicalImm .. | .moveWide .. | .bitfield .. | .extr ..
    | .logicalShift .. | .addSubShift .. | .addSubExt .. | .addSubCarry ..
    | .condCompareReg .. | .condCompareImm .. | .condSelect ..
    | .dataProc1 .. | .dataProc2 .. | .dataProc3 .. | .crc32 ..
    | .b .. | .bCond .. | .cbz .. | .tbz .. | .ret ..
    | .nop | .hint .. | .barrier .. | .msrDitImm .. | .sysReg .. =>
      StepCtOk model prog lr₁ lr₂ inst eff s₁ s₂
    | _ => True := by
  cases inst with
  | adr page rd off =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ rfl rfl (fun _ _ => rfl)
    refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
    exact ⟨rfl, (h.writeReg64_both rd true _ _ (fun _ => by rw [h.pc_eq])).advancePC_both⟩
  | addSubImm w op rd rn imm12 shift12 =>
    simp only [checkInstr] at hchk
    split at hchk
    · cases hchk
    · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
      obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ rfl rfl fun _ hcov => by
        have hp : abs.isRegPub rn = true := p_true_of_check (by simpa using hguard) hcov
        simp [nonDitDataVals, h.readReg_eq w hp]
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      dsimp only [execInstPure, execAddSubImm]
      exact lowEqv_alu_optPs h w rd op.setsFlags (abs.isRegPub rn) _ _ _ _
        (evalAddSub_snd_spec w op _ _ _ _ none none (abs.isRegPub rn)
          (fun hp => ⟨h.readReg_eq w hp, rfl, rfl⟩))
        (fun hp => by rw [h.readReg_eq w hp])
  | logicalImm w op rd rn mask =>
    simp only [checkInstr] at hchk
    split at hchk
    · cases hchk
    · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
      obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ rfl rfl fun _ hcov => by
        have hp : abs.isRegPub rn = true := p_true_of_check (by simpa using hguard) hcov
        simp [nonDitDataVals, h.readReg_eq w hp]
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      dsimp only [execInstPure, execLogicalImm]
      exact lowEqv_alu_optPs h w rd (logicalSetsFlags op) (abs.isRegPub rn) _ _ _ _
        (evalLogical_snd_spec w op _ _ _ _ s₁.pstate s₂.pstate (abs.isRegPub rn)
          (fun hp => ⟨h.readReg_eq w hp, rfl⟩))
        (fun hp => by
          have hr := h.readReg_eq w hp
          cases op <;> simp [evalLogical, hr])
  | moveWide w op rd imm16 hw =>
    cases op with
    | MOVN =>
      simp only [checkInstr, show (MoveWideOp.MOVN == .MOVK) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false, Option.some.injEq] at hchk
      subst hchk
      obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ rfl rfl (fun _ _ => rfl)
      exact ⟨(by intro hc; cases hc), rfl, hvt, heq,
        ⟨rfl, (h.writeReg_both w rd true _ _ (fun _ => rfl)).advancePC_both⟩⟩
    | MOVZ =>
      simp only [checkInstr, show (MoveWideOp.MOVZ == .MOVK) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false, Option.some.injEq] at hchk
      subst hchk
      obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ rfl rfl (fun _ _ => rfl)
      exact ⟨(by intro hc; cases hc), rfl, hvt, heq,
        ⟨rfl, (h.writeReg_both w rd true _ _ (fun _ => rfl)).advancePC_both⟩⟩
    | MOVK =>
      simp only [checkInstr, show (MoveWideOp.MOVK == .MOVK) = true from rfl, ↓reduceIte] at hchk
      split at hchk
      · cases hchk
      · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
        obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ rfl rfl fun _ hcov => by
          have hp : abs.isRegPub rd = true := p_true_of_check (by simpa using hguard) hcov
          simp [nonDitDataVals, h.readReg_eq w hp]
        refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
        exact ⟨rfl, (h.writeReg_both w rd _ _ _ (fun hp => by dsimp only; rw [h.readReg_eq w hp])).advancePC_both⟩
  | bitfield w op rd rn immr imms =>
    cases op with
    | SBFM =>
      simp only [checkInstr, show (BitfieldOp.SBFM == .BFM) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, Bool.and_true] at hchk
      split at hchk
      · cases hchk
      · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
        obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ rfl rfl fun _ hcov => by
          have hp : abs.isRegPub rn = true := p_true_of_check (by simpa using hguard) hcov
          simp [nonDitDataVals, show (BitfieldOp.SBFM == .BFM) = false from rfl, h.readReg_eq w hp]
        refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
        exact ⟨rfl, (h.writeReg_both w rd _ _ _ (fun hp => by simp [evalBitfield, h.readReg_eq w hp])).advancePC_both⟩
    | UBFM =>
      simp only [checkInstr, show (BitfieldOp.UBFM == .BFM) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, Bool.and_true] at hchk
      split at hchk
      · cases hchk
      · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
        obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ rfl rfl fun _ hcov => by
          have hp : abs.isRegPub rn = true := p_true_of_check (by simpa using hguard) hcov
          simp [nonDitDataVals, show (BitfieldOp.UBFM == .BFM) = false from rfl, h.readReg_eq w hp]
        refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
        exact ⟨rfl, (h.writeReg_both w rd _ _ _ (fun hp => by simp [evalBitfield, h.readReg_eq w hp])).advancePC_both⟩
    | BFM =>
      simp only [checkInstr, show (BitfieldOp.BFM == .BFM) = true from rfl, ↓reduceIte] at hchk
      split at hchk
      · cases hchk
      · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
        obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ rfl rfl fun _ hcov => by
          have hp : (abs.isRegPub rn && abs.isRegPub rd) = true := p_true_of_check (by simpa using hguard) hcov
          simp only [Bool.and_eq_true] at hp
          simp [nonDitDataVals, h.readReg_eq w hp.1, h.readReg_eq w hp.2]
        refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
        refine ⟨rfl, (h.writeReg_both w rd _ _ _ fun hp => ?_).advancePC_both⟩
        simp only [Bool.and_eq_true] at hp; rw [h.readReg_eq w hp.1, h.readReg_eq w hp.2]
  | extr w rd rn rm lsb =>
    simp only [checkInstr] at hchk
    split at hchk
    · cases hchk
    · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
      obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ rfl rfl fun _ hcov => by
        have hp : (abs.isRegPub rn && abs.isRegPub rm) = true := p_true_of_check (by simpa using hguard) hcov
        simp only [Bool.and_eq_true] at hp
        simp [nonDitDataVals, h.readReg_eq w hp.1, h.readReg_eq w hp.2]
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      refine ⟨rfl, (h.writeReg_both w rd _ _ _ fun hp => ?_).advancePC_both⟩
      simp only [Bool.and_eq_true] at hp
      cases w <;> simp [h.readReg32_eq hp.1, h.readReg32_eq hp.2, h.readReg64_eq hp.1, h.readReg64_eq hp.2]
  | logicalShift w op rd rn rm shift amount =>
    simp only [checkInstr] at hchk
    split at hchk
    · cases hchk
    · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
      obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ rfl rfl fun _ hcov => by
        have hp : (abs.isRegPub rn && abs.isRegPub rm) = true := p_true_of_check (by simpa using hguard) hcov
        simp only [Bool.and_eq_true] at hp
        simp [nonDitDataVals, h.readReg_eq w hp.1, h.readReg_eq w hp.2]
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      dsimp only [execInstPure, execLogicalShift]
      exact lowEqv_alu_optPs h w rd (logicalSetsFlags op) (abs.isRegPub rn && abs.isRegPub rm) _ _ _ _
        (evalLogical_snd_spec w op _ _ _ _ s₁.pstate s₂.pstate _ fun hp => by
          simp only [Bool.and_eq_true] at hp
          exact ⟨h.readReg_eq w hp.1, by rw [h.readReg_eq w hp.2]⟩)
        (fun hp => by
          simp only [Bool.and_eq_true] at hp
          have h1 := h.readReg_eq w hp.1; have h2 := h.readReg_eq w hp.2
          cases op <;> simp [evalLogical, h1, h2])
  | addSubShift w op rd rn rm shift amount =>
    simp only [checkInstr] at hchk
    split at hchk
    · cases hchk
    · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
      obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ rfl rfl fun _ hcov => by
        have hp : (abs.isRegPub rn && abs.isRegPub rm) = true := p_true_of_check (by simpa using hguard) hcov
        simp only [Bool.and_eq_true] at hp
        simp [nonDitDataVals, h.readReg_eq w hp.1, h.readReg_eq w hp.2]
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      dsimp only [execInstPure, execAddSubShift]
      exact lowEqv_alu_optPs h w rd op.setsFlags (abs.isRegPub rn && abs.isRegPub rm) _ _ _ _
        (evalAddSub_snd_spec w op _ _ _ _ none none _ fun hp => by
          simp only [Bool.and_eq_true] at hp
          exact ⟨h.readReg_eq w hp.1, by rw [h.readReg_eq w hp.2], rfl⟩)
        (fun hp => by
          simp only [Bool.and_eq_true] at hp
          have h1 := h.readReg_eq w hp.1; have h2 := h.readReg_eq w hp.2
          cases op <;> simp [h1, h2])
  | addSubExt w op rd rn rm ext amount =>
    simp only [checkInstr] at hchk
    split at hchk
    · cases hchk
    · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
      obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ rfl rfl fun _ hcov => by
        have hp : (abs.isRegPub rn && abs.isRegPub rm) = true := p_true_of_check (by simpa using hguard) hcov
        simp only [Bool.and_eq_true] at hp
        simp [nonDitDataVals, h.readReg_eq w hp.1, h.readReg_eq w hp.2]
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      dsimp only [execInstPure, execAddSubExt]
      exact lowEqv_alu_optPs h w rd op.setsFlags (abs.isRegPub rn && abs.isRegPub rm) _ _ _ _
        (evalAddSub_snd_spec w op _ _ _ _ none none _ fun hp => by
          simp only [Bool.and_eq_true] at hp
          exact ⟨h.readReg_eq w hp.1, by rw [h.readReg64_eq hp.2], rfl⟩)
        (fun hp => by
          simp only [Bool.and_eq_true] at hp
          rw [h.readReg_eq w hp.1, h.readReg64_eq hp.2])
  | addSubCarry w op rd rn rm =>
    simp only [checkInstr] at hchk
    split at hchk
    · cases hchk
    · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
      obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ rfl rfl fun _ hcov => by
        have hp : (abs.isRegPub rn && abs.isRegPub rm && abs.nzcvPub) = true :=
          p_true_of_check (by simpa using hguard) hcov
        simp only [Bool.and_eq_true] at hp
        simp [nonDitDataVals, h.readReg_eq w hp.1.1, h.readReg_eq w hp.1.2, h.nzcv_eq hp.2]
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      dsimp only [execInstPure, execAddSubCarry]
      exact lowEqv_alu_optPs h w rd op.setsFlags (abs.isRegPub rn && abs.isRegPub rm && abs.nzcvPub) _ _ _ _
        (evalAddSub_snd_spec w op _ _ _ _ (some s₁.pstate.c) (some s₂.pstate.c) _ fun hp => by
          simp only [Bool.and_eq_true] at hp
          exact ⟨h.readReg_eq w hp.1.1, h.readReg_eq w hp.1.2, by rw [h.nzcv_eq hp.2]⟩)
        (fun hp => by
          simp only [Bool.and_eq_true] at hp
          rw [h.readReg_eq w hp.1.1, h.readReg_eq w hp.1.2, h.nzcv_eq hp.2])
  | condCompareReg w isSub rn rm nzcv cond =>
    simp only [checkInstr] at hchk
    split at hchk
    · cases hchk
    · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
      obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ rfl rfl fun _ hcov => by
        have hp : (abs.isRegPub rn && abs.isRegPub rm && abs.nzcvPub) = true :=
          p_true_of_check (by simpa using hguard) hcov
        simp only [Bool.and_eq_true] at hp
        simp [nonDitDataVals, h.readReg_eq w hp.1.1, h.readReg_eq w hp.1.2, h.nzcv_eq hp.2]
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      have hcc : ∀ (s : State),
          execCondCompare w isSub false rn 0#64 rm nzcv cond s =
          (s.setPState (if ConditionHolds cond s.pstate then
            (evalAddSub w (if isSub then .SUBS else .ADDS) (s.readReg w rn) (s.readReg w rm) none).2.getD s.pstate
           else PState.ofBits4 nzcv)).advancePC := by
        intro s; unfold execCondCompare; cases w <;> cases isSub <;>
          by_cases hc : ConditionHolds cond s.pstate <;> simp [hc, evalAddSub]
      dsimp only [execInstPure]; rw [hcc s₁, hcc s₂]
      refine ⟨rfl, (h.setPState_both _ _ _ fun hp => ?_).advancePC_both⟩
      simp only [Bool.and_eq_true] at hp
      rw [h.nzcv_eq hp.2, h.readReg_eq w hp.1.1, h.readReg_eq w hp.1.2]
  | condCompareImm w isSub rn imm5 nzcv cond =>
    simp only [checkInstr] at hchk
    split at hchk
    · cases hchk
    · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
      obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ rfl rfl fun _ hcov => by
        have hp : (abs.isRegPub rn && abs.nzcvPub) = true :=
          p_true_of_check (by simpa using hguard) hcov
        simp only [Bool.and_eq_true] at hp
        simp [nonDitDataVals, h.readReg_eq w hp.1, h.nzcv_eq hp.2]
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      have hcc : ∀ (s : State),
          execCondCompare w isSub true rn (imm5.zeroExtend 64) .xzr nzcv cond s =
          (s.setPState (if ConditionHolds cond s.pstate then
            (evalAddSub w (if isSub then .SUBS else .ADDS) (s.readReg w rn) (imm5.zeroExtend 64) none).2.getD s.pstate
           else PState.ofBits4 nzcv)).advancePC := by
        intro s; unfold execCondCompare; cases w <;> cases isSub <;>
          by_cases hc : ConditionHolds cond s.pstate <;> simp [hc, evalAddSub]
      dsimp only [execInstPure]; rw [hcc s₁, hcc s₂]
      refine ⟨rfl, (h.setPState_both _ _ _ fun hp => ?_).advancePC_both⟩
      simp only [Bool.and_eq_true] at hp
      rw [h.nzcv_eq hp.2, h.readReg_eq w hp.1]
  | condSelect w op rd rn rm cond =>
    simp only [checkInstr] at hchk
    split at hchk
    · cases hchk
    · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
      obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ rfl rfl fun _ hcov => by
        have hp : (abs.isRegPub rn && abs.isRegPub rm && abs.nzcvPub) = true :=
          p_true_of_check (by simpa using hguard) hcov
        simp only [Bool.and_eq_true] at hp
        simp [nonDitDataVals, h.readReg_eq w hp.1.1, h.readReg_eq w hp.1.2, h.nzcv_eq hp.2]
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      refine ⟨rfl, (h.writeReg_both w rd _ _ _ fun hp => ?_).advancePC_both⟩
      simp only [Bool.and_eq_true] at hp
      rw [h.nzcv_eq hp.2, h.readReg_eq w hp.1.1, h.readReg_eq w hp.1.2]
  | dataProc1 w op rd rn =>
    simp only [checkInstr] at hchk
    split at hchk
    · cases hchk
    · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
      obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ rfl rfl fun _ hcov => by
        have hp : abs.isRegPub rn = true := p_true_of_check (by simpa using hguard) hcov
        simp [nonDitDataVals, h.readReg_eq w hp]
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      refine ⟨rfl, (h.writeReg_both w rd _ _ _ fun hp => ?_).advancePC_both⟩
      rw [h.readReg_eq w hp]
  | dataProc2 w op rd rn rm =>
    simp only [checkInstr] at hchk
    cases op with
    | UDIV | SDIV =>
      simp only [] at hchk
      split at hchk
      · rename_i hp; simp only [Option.some.injEq] at hchk; subst hchk
        simp only [Bool.and_eq_true] at hp
        obtain ⟨hvt, heq⟩ := stepEffects_ct_congr h hf₁ hf₂
          (by simp [instEffectsBase]) (by simp [instEffectsBase, isNotNonDit])
          (by simp [instEffectsBase, isNotNonDit])
          (fun _ => by simp [instEffectsBase, h.readReg_eq w hp.1, h.readReg_eq w hp.2])
          (fun _ _ => rfl)
        refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
        refine ⟨rfl, (h.writeReg_both w rd true _ _ fun _ => ?_).advancePC_both⟩
        rw [h.readReg_eq w hp.1, h.readReg_eq w hp.2]
      · cases hchk
    | LSLV | LSRV | ASRV | RORV =>
      simp only [] at hchk
      split at hchk
      · cases hchk
      · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
        obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ rfl rfl fun _ hcov => by
          have hp : (abs.isRegPub rn && abs.isRegPub rm) = true := p_true_of_check (by simpa using hguard) hcov
          simp only [Bool.and_eq_true] at hp
          simp [nonDitDataVals, h.readReg_eq w hp.1, h.readReg_eq w hp.2]
        refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
        refine ⟨rfl, (h.writeReg_both w rd _ _ _ fun hp => ?_).advancePC_both⟩
        simp only [Bool.and_eq_true] at hp
        rw [h.readReg_eq w hp.1, h.readReg_eq w hp.2]
  | dataProc3 w op rd rn rm ra =>
    cases op with
    | MADD | MSUB =>
      simp only [checkInstr] at hchk
      split at hchk
      · cases hchk
      · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
        obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ rfl rfl fun _ hcov => by
          have hp : (abs.isRegPub rn && abs.isRegPub rm && abs.isRegPub ra) = true :=
            p_true_of_check (by simpa using hguard) hcov
          simp only [Bool.and_eq_true] at hp
          simp [nonDitDataVals, h.readReg_eq w hp.1.1, h.readReg_eq w hp.1.2, h.readReg_eq w hp.2]
        refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
        refine ⟨rfl, (h.writeReg_both w rd _ _ _ fun hp => ?_).advancePC_both⟩
        simp only [Bool.and_eq_true] at hp
        cases w <;> simp [h.readReg32_eq hp.1.1, h.readReg32_eq hp.1.2, h.readReg32_eq hp.2,
          h.readReg64_eq hp.1.1, h.readReg64_eq hp.1.2, h.readReg64_eq hp.2]
    | SMADDL | SMSUBL | UMADDL | UMSUBL =>
      simp only [checkInstr] at hchk
      split at hchk
      · cases hchk
      · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
        obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ rfl rfl fun _ hcov => by
          have hp : (abs.isRegPub rn && abs.isRegPub rm && abs.isRegPub ra) = true :=
            p_true_of_check (by simpa using hguard) hcov
          simp only [Bool.and_eq_true] at hp
          simp [nonDitDataVals, h.readReg_eq .W32 hp.1.1, h.readReg_eq .W32 hp.1.2, h.readReg64_eq hp.2]
        refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
        refine ⟨rfl, (h.writeReg_both w rd _ _ _ fun hp => ?_).advancePC_both⟩
        simp only [Bool.and_eq_true] at hp
        simp [h.readReg32_eq hp.1.1, h.readReg32_eq hp.1.2, h.readReg64_eq hp.2]
    | SMULH | UMULH =>
      simp only [checkInstr, Bool.and_true] at hchk
      split at hchk
      · cases hchk
      · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
        obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ rfl rfl fun _ hcov => by
          have hp : (abs.isRegPub rn && abs.isRegPub rm) = true :=
            p_true_of_check (by simpa using hguard) hcov
          simp only [Bool.and_eq_true] at hp
          simp [nonDitDataVals, h.readReg64_eq hp.1, h.readReg64_eq hp.2]
        refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
        refine ⟨rfl, (h.writeReg_both w rd _ _ _ fun hp => ?_).advancePC_both⟩
        simp only [Bool.and_eq_true] at hp
        simp [h.readReg64_eq hp.1, h.readReg64_eq hp.2]
  | crc32 c sz rd rn rm =>
    have hcrc₁ : s₁.cpu.crc32 = true := by
      cases hc : s₁.cpu.crc32 with
      | false => simp [execInstPure, hc, CpuState.setStatus] at hrun₁
      | true => rfl
    have hcrc₂ : s₂.cpu.crc32 = true := h.cpu_eq ▸ hcrc₁
    simp only [checkInstr] at hchk
    split at hchk
    · cases hchk
    · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
      obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂
        (by simp [instEffectsBase, hcrc₁]) (by simp [instEffectsBase, hcrc₂]) fun _ hcov => by
        have hp : (abs.isRegPub rn && abs.isRegPub rm) = true := p_true_of_check (by simpa using hguard) hcov
        simp only [Bool.and_eq_true] at hp
        simp [nonDitDataVals, h.readReg_eq .W32 hp.1, h.readReg_eq _ hp.2]
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      simp only [execInstPure, hcrc₁, hcrc₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨rfl, (writeReg32_both_aux h rd _ _ _ fun hp => ?_).advancePC_both⟩
      · simp only [Bool.and_eq_true] at hp
        rw [h.readReg32_eq hp.1, h.readReg64_eq hp.2]
  | b off =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ rfl rfl (fun _ _ => rfl)
    refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
    exact ⟨rfl, by simpa [execInstPure, h.pc_eq] using h.setPC_both (s₂.pc + off)⟩
  | bCond cond off =>
    simp only [checkInstr] at hchk
    split at hchk
    · rename_i hp; simp only [Option.some.injEq] at hchk; subst hchk
      have hps := h.nzcv_eq hp
      obtain ⟨hvt, heq⟩ := stepEffects_ct_congr h hf₁ hf₂
        (by simp [instEffectsBase]) (by simp [instEffectsBase, isNotNonDit])
        (by simp [instEffectsBase, isNotNonDit])
        (fun _ => by simp [instEffectsBase, hps])
        (fun _ _ => by simp [nonDitDataVals, hps])
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      dsimp only [execInstPure]
      rw [hps]
      by_cases hc : ConditionHolds cond s₂.pstate
      · simp only [hc, ↓reduceIte]
        exact ⟨Or.inl rfl, by simpa [h.pc_eq] using h.setPC_both (s₂.pc + off)⟩
      · simp only [hc]
        exact ⟨Or.inr rfl, h.advancePC_both⟩
    · cases hchk
  | cbz w isNonZero rt off =>
    simp only [checkInstr] at hchk
    split at hchk
    · rename_i hp; simp only [Option.some.injEq] at hchk; subst hchk
      have hrt := h.readReg_eq w hp
      obtain ⟨hvt, heq⟩ := stepEffects_ct_congr h hf₁ hf₂
        (by simp [instEffectsBase]) (by simp [instEffectsBase, isNotNonDit])
        (by simp [instEffectsBase, isNotNonDit])
        (fun _ => by simp [instEffectsBase, hrt])
        (fun _ _ => by simp [nonDitDataVals, hrt])
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      dsimp only [execInstPure]
      rw [hrt]
      by_cases hc : (if isNonZero then (s₂.readReg w rt == 0#64) != true else s₂.readReg w rt == 0#64) = true
      · simp only [hc, ↓reduceIte]
        exact ⟨Or.inl rfl, by simpa [h.pc_eq] using h.setPC_both (s₂.pc + off)⟩
      · simp only [hc]
        exact ⟨Or.inr rfl, h.advancePC_both⟩
    · cases hchk
  | tbz w isNonZero rt bitPos off =>
    simp only [checkInstr] at hchk
    split at hchk
    · rename_i hp; simp only [Option.some.injEq] at hchk; subst hchk
      have hrt := h.readReg64_eq hp
      obtain ⟨hvt, heq⟩ := stepEffects_ct_congr h hf₁ hf₂
        (by simp [instEffectsBase]) (by simp [instEffectsBase, isNotNonDit])
        (by simp [instEffectsBase, isNotNonDit])
        (fun _ => by simp [instEffectsBase, hrt])
        (fun _ _ => by simp [nonDitDataVals, hrt])
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      dsimp only [execInstPure]
      rw [hrt]
      by_cases hc : ((s₂.readReg64 rt).getLsbD bitPos == isNonZero) = true
      · simp only [hc, ↓reduceIte]
        exact ⟨Or.inl rfl, by simpa [h.pc_eq] using h.setPC_both (s₂.pc + off)⟩
      · simp only [hc]
        exact ⟨Or.inr rfl, h.advancePC_both⟩
    · cases hchk
  | ret rn =>
    simp only [checkInstr] at hchk
    split at hchk
    · rename_i hp; simp only [Option.some.injEq] at hchk; subst hchk
      simp only [Bool.and_eq_true] at hp
      have hrn : rn = .lr := reg_beq_eq hp.1
      subst hrn
      obtain ⟨hlr₁, hlr₂⟩ := h.lr_orig hp.2
      obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ rfl rfl fun hlrEq _ => by
        simp [nonDitDataVals, hlr₁, hlr₂, hlrEq]
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      exact ⟨hlr₁, hlr₂, h.dit_eq, h.dit_known, h.tpidr_eq, h.excl_eq, h.fpcr_eq, h.fpsr_eq⟩
    · cases hchk
  | nop =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ rfl rfl (fun _ _ => rfl)
    exact ⟨(by intro hc; cases hc), rfl, hvt, heq, ⟨rfl, h.advancePC_both⟩⟩
  | hint imm =>
    simp only [checkInstr] at hchk
    split at hchk
    · rename_i hnop
      simp only [Option.some.injEq] at hchk; subst hchk
      obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂
        (by simp [instEffectsBase, hnop]) (by simp [instEffectsBase, hnop]) (fun _ _ => rfl)
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      simp only [execInstPure, hnop, ↓reduceIte]
      exact ⟨rfl, h.advancePC_both⟩
    · cases hchk
  | barrier crm op2 =>
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂ rfl rfl (fun _ _ => rfl)
    refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
    dsimp only [execInstPure]
    split
    · exact ⟨rfl, h.clearExclMon_both.advancePC_both⟩
    · split
      · refine ⟨rfl,
          { run₁ := h.run₁, run₂ := h.run₂,
            pc_eq := (by simp [CpuState.advancePC, CpuState.dsbIcache, h.pc_eq]),
            dit_eq := h.dit_eq, dit_known := h.dit_known, tpidr_eq := h.tpidr_eq,
            excl_eq := h.excl_eq, fpcr_eq := h.fpcr_eq, fpsr_eq := h.fpsr_eq,
            cpu_eq := h.cpu_eq,
            va₁ := h.va₁, va₂ := h.va₂, sp_eq := h.sp_eq, nzcv_eq := h.nzcv_eq,
            lr_orig := h.lr_orig, gpr_eq := h.gpr_eq, vreg_eq := h.vreg_eq }⟩
      · split
        · refine ⟨rfl,
            { run₁ := h.run₁, run₂ := h.run₂,
              pc_eq := (by simp [CpuState.advancePC, CpuState.isbIcache, h.pc_eq]),
              dit_eq := h.dit_eq, dit_known := h.dit_known, tpidr_eq := h.tpidr_eq,
              excl_eq := h.excl_eq, fpcr_eq := h.fpcr_eq, fpsr_eq := h.fpsr_eq,
              cpu_eq := h.cpu_eq,
              va₁ := h.va₁, va₂ := h.va₂, sp_eq := h.sp_eq, nzcv_eq := h.nzcv_eq,
              lr_orig := h.lr_orig, gpr_eq := h.gpr_eq, vreg_eq := h.vreg_eq }⟩
        · exact ⟨rfl, h.advancePC_both⟩
  | msrDitImm imm4 =>
    have hdit₁ : s₁.cpu.dit = true := by
      cases hd : s₁.cpu.dit with
      | false => simp [execInstPure, hd, CpuState.setStatus] at hrun₁
      | true => rfl
    have hdit₂ : s₂.cpu.dit = true := h.cpu_eq ▸ hdit₁
    simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
    obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂
      (by simp [instEffectsBase, hdit₁]) (by simp [instEffectsBase, hdit₂]) (fun _ _ => rfl)
    refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
    simp only [execInstPure, hdit₁, hdit₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, (h.setDit_both (imm4.getLsbD 0)).advancePC_both⟩
  | sysReg isRead sysreg rt =>
    simp only [checkInstr] at hchk
    cases isRead with
    | true =>
      simp only [↓reduceIte] at hchk
      by_cases hpub : (sysreg == 0x5807#15 || sysreg == 0x5801#15 || sysreg == 0x5e82#15 || sysreg == 0x5a15#15) = true
      · simp only [hpub, ↓reduceIte, Option.some.injEq] at hchk; subst hchk
        simp only [Bool.or_eq_true, beq_iff_eq] at hpub
        rcases hpub with ((rfl | rfl) | rfl) | rfl
        · obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂
            (by simp [instEffectsBase, sysRegReadVal?]) (by simp [instEffectsBase, sysRegReadVal?])
            (fun _ _ => by simp [nonDitDataVals, sysRegReadVal?, h.zvaGranule_eq])
          refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
          exact ⟨rfl, (h.writeReg64_both rt true (dczidVal s₁.zvaGranule) (dczidVal s₂.zvaGranule)
            (fun _ => by rw [h.zvaGranule_eq])).advancePC_both⟩
        · obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂
            (by simp [instEffectsBase, sysRegReadVal?]) (by simp [instEffectsBase, sysRegReadVal?])
            (fun _ _ => by simp [nonDitDataVals, sysRegReadVal?, h.cacheLine_eq])
          refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
          exact ⟨rfl, (h.writeReg64_both rt true (ctrEl0ValOf s₁.cacheLine) (ctrEl0ValOf s₂.cacheLine)
            (fun _ => by rw [h.cacheLine_eq])).advancePC_both⟩
        · obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂
            (by simp [instEffectsBase, sysRegReadVal?]) (by simp [instEffectsBase, sysRegReadVal?])
            (fun _ _ => by simp [nonDitDataVals, sysRegReadVal?, h.tpidr_eq])
          refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
          exact ⟨rfl, (h.writeReg64_both rt true s₁.tpidrEl0 s₂.tpidrEl0 (fun _ => h.tpidr_eq)).advancePC_both⟩
        · have hdit₁ : s₁.cpu.dit = true := by
            cases hd : s₁.cpu.dit with
            | false => simp [execInstPure, hd, CpuState.setStatus] at hrun₁
            | true => rfl
          have hdit₂ : s₂.cpu.dit = true := h.cpu_eq ▸ hdit₁
          obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂
            (by simp [instEffectsBase, sysRegReadVal?, hdit₁])
            (by simp [instEffectsBase, sysRegReadVal?, hdit₂])
            (fun _ _ => by simp [nonDitDataVals, sysRegReadVal?, hdit₁, hdit₂, h.dit_eq])
          refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
          simp only [execInstPure, hdit₁, hdit₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ⟨rfl, (h.writeReg64_both rt true _ _ (fun _ => by rw [h.dit_eq])).advancePC_both⟩
      · simp only [hpub, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases hnz : sysreg == 0x5a10#15
        · simp only [hnz, ↓reduceIte] at hchk
          have hsr : sysreg = 0x5a10#15 := beq_iff_eq.mp hnz
          subst hsr
          split at hchk
          · cases hchk
          · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
            obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂
              (by simp [instEffectsBase, sysRegReadVal?]) (by simp [instEffectsBase, sysRegReadVal?])
              fun _ hcov => by
                have hp : abs.nzcvPub = true := p_true_of_check (by simpa using hguard) hcov
                simp [nonDitDataVals, sysRegReadVal?, h.nzcv_eq hp]
            refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
            exact ⟨rfl, (h.writeReg64_both rt abs.nzcvPub _ _ (fun hp => by rw [h.nzcv_eq hp])).advancePC_both⟩
        · simp [hnz] at hchk
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hnz : sysreg == 0x5a10#15
      · simp only [hnz, ↓reduceIte] at hchk
        have hsr : sysreg = 0x5a10#15 := beq_iff_eq.mp hnz
        subst hsr
        split at hchk
        · cases hchk
        · rename_i hguard; simp only [Option.some.injEq] at hchk; subst hchk
          obtain ⟨hvt, heq⟩ := pure_stepEffects_ok h hf₁ hf₂
            rfl rfl fun _ hcov => by
              have hp : abs.isRegPub rt = true := p_true_of_check (by simpa using hguard) hcov
              simp [nonDitDataVals, sysRegWriteKnown, h.readReg64_eq hp]
          refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
          exact ⟨rfl, (h.setPState_both (abs.isRegPub rt) _ _ (fun hp => by rw [h.readReg64_eq hp])).advancePC_both⟩
      · simp [hnz] at hchk
  | _ => trivial

end ProofLib.Arm64.CT

end
