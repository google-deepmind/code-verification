/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.CT.StepDefs
import ProofLib.Arm64.CT.StepSoundAlu
import ProofLib.Arm64.CT.StepSoundSimd

/-!
# Single-Step CT Soundness — Memory Ops & Unified `checkInstr_sound` (`ProofLib.Arm64.CT.StepSound`)

- **Layer / Role**: Untrusted AArch64 constant-time lifting metatheory (`prooflib-arm64`,
  `Role::Proof`, `0 TCB`).
- **Purpose**:
  1. Proves `StepCtOk` for all memory loads/stores/prefetch/`DC ZVA` accepted by `checkInstr`.
  2. Combines `checkInstr_sound_alu`, `checkInstr_sound_simd`, and `checkInstr_sound_mem` into
     the unified single-step theorem `checkInstr_sound`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.CT

open _root_.Arm64 _root_.Arm64.Process Specs.Dsl

/-! ## 1. Memory Instruction Soundness Helpers -/

private theorem lowEqv_symm {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) : LowEqv lr₂ lr₁ abs s₂ s₁ :=
  { run₁ := h.run₂, run₂ := h.run₁, pc_eq := h.pc_eq.symm, dit_eq := h.dit_eq.symm,
    dit_known := fun b hb => h.dit_eq.symm.trans (h.dit_known b hb),
    tpidr_eq := h.tpidr_eq.symm, excl_eq := h.excl_eq.symm,
    fpcr_eq := h.fpcr_eq.symm, fpsr_eq := h.fpsr_eq.symm,
    cpu_eq := h.cpu_eq.symm,
    va₁ := h.va₂, va₂ := h.va₁,
    sp_eq := fun hp => (h.sp_eq hp).symm, nzcv_eq := fun hp => (h.nzcv_eq hp).symm,
    lr_orig := fun hp => ⟨(h.lr_orig hp).2, (h.lr_orig hp).1⟩,
    gpr_eq := fun idx hi hp => (h.gpr_eq idx hi hp).symm,
    vreg_eq := fun idx hp => (h.vreg_eq idx hp).symm }

private theorem mem_stepEffects_dit {model : LeakageModel} {prog : Program}
    {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State} {inst : Instr}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂)
    (hf₁ : prog.fetchState s₁ = some inst)
    (hf₂ : prog.fetchState s₂ = some inst)
    (hcov : ditCovers model abs inst = true)
    (hb : instEffectsBase s₁ (execInstPure inst s₁) inst =
          instEffectsBase s₂ (execInstPure inst s₂) inst)
    (hnoVt : ∀ e ∈ instEffectsBase s₁ (execInstPure inst s₁) inst,
               e ≠ .varTime ∧ isNotNonDit e = true) :
    (ctTrace? (model.stepEffects prog s₁ (execInstPure inst s₁))).isSome = true ∧
    (lr₁ = lr₂ →
      model.stepEffects prog s₁ (execInstPure inst s₁) =
      model.stepEffects prog s₂ (execInstPure inst s₂)) := by
  have hm₁ := model_stepEffects_of_ditCovers h hf₁ hcov (fun e he => (hnoVt e he).2)
  have hm₂ := model_stepEffects_of_ditCovers (lowEqv_symm h) hf₂ hcov (fun e he => by
    rw [← hb] at he; exact (hnoVt e he).2)
  refine ⟨?_, fun _ => by rw [hm₁, hm₂, h.pc_eq, hb]⟩
  rw [hm₁]
  refine ctTrace?_isSome_of_noVarTime fun e he => ?_
  rcases List.mem_cons.mp he with rfl | he'
  · intro hc; cases hc
  · exact (hnoVt e he').1

private theorem simdStepBytes_eq (sz : SimdMemSize) :
    (match sz with | .B8 => 1#64 | .H16 => 2#64 | .S32 => 4#64 | .D64 => 8#64 | .Q128 => 16#64) =
      BitVec.ofNat 64 sz.bytes := by
  cases sz <;> rfl

private theorem pairMemWidth_eq (w : RegWidth) (signed : Bool) :
    (if signed then MemWidth.W32 else match w with | .W32 => .W32 | .W64 => .X64) =
      pairMemWidth w signed := by
  cases w <;> cases signed <;> rfl

private theorem pairStepBytes_eq (w : RegWidth) (signed : Bool) :
    (if signed then 4#64 else match w with | .W32 => 4#64 | .W64 => 8#64) =
      BitVec.ofNat 64 (pairMemWidth w signed).bytes := by
  cases w <;> cases signed <;> rfl

private theorem pairStepBytes_false_eq (w : RegWidth) :
    (match w with | .W32 => 4#64 | .W64 => 8#64) =
      BitVec.ofNat 64 (pairMemWidth w false).bytes := by
  cases w <;> rfl

private theorem pairMemWidth_false_eq (w : RegWidth) :
    (match w with | .W32 => MemWidth.W32 | .W64 => .X64) = pairMemWidth w false := by
  cases w <;> rfl

private theorem bool_true_of_if_not_exc {b : Bool} {s t : State} {msg : String}
    (h : (if !b then s.setStatus (.Exception msg) else t).status = .Running) : b = true := by
  cases b with
  | false => simp [CpuState.setStatus] at h
  | true => rfl

private theorem wb_pc (s : State) (wb : Option (Reg × BitVec 64)) :
    (match wb with | some (base, newBase) => s.writeReg64 base newBase | none => s).pc = s.pc := by
  cases wb with
  | none => rfl
  | some p => cases p.1 <;> simp [CpuState.writeReg64] <;> split <;> rfl

private theorem writeReg_pc (s : State) (w : RegWidth) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).pc = s.pc := by
  cases w <;> cases r <;> simp [CpuState.writeReg, CpuState.writeReg64] <;> split <;> rfl

private theorem writeVReg128_pc (s : State) (v : VReg) (x : BitVec 128) :
    (s.writeVReg128 v x).pc = s.pc := rfl

private theorem storeMem_pc (s : State) (m : Memory) : (s.storeMem m).pc = s.pc := rfl

private theorem evalAddrMode_storeMem (s : State) (m : Memory) (addr : AddrMode) :
    evalAddrMode (s.storeMem m) addr = evalAddrMode s addr := by
  cases addr <;> rfl

private theorem applyAddrWb_storeMem {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂) {addr : AddrMode} (ha : abs.isAddrPub addr = true)
    {m₁ m₂ : Memory} (hva₁ : UserVaMapped m₁) (hva₂ : UserVaMapped m₂) :
    LowEqv lr₁ lr₂ (abs.applyAddrWb addr)
      (match (evalAddrMode s₁ addr).2 with
       | some (base, newBase) => (s₁.storeMem m₁).writeReg64 base newBase
       | none => s₁.storeMem m₁)
      (match (evalAddrMode s₂ addr).2 with
       | some (base, newBase) => (s₂.storeMem m₂).writeReg64 base newBase
       | none => s₂.storeMem m₂) := by
  have h' := (h.storeMem_both hva₁ hva₂).applyAddrWb_both ha
  dsimp only at h'
  rw [evalAddrMode_storeMem, evalAddrMode_storeMem] at h'
  exact h'

private theorem wb_writeReg_pc (s : State) (wb : Option (Reg × BitVec 64)) (w : RegWidth) (r : Reg) (v : BitVec 64) :
    ((match wb with | some (base, newBase) => s.writeReg64 base newBase | none => s).writeReg w r v).advancePC.pc =
      s.pc + 4#64 := by
  simp [CpuState.advancePC, writeReg_pc, wb_pc]

private theorem wb_storeMem_pc (s : State) (m : Memory) (wb : Option (Reg × BitVec 64)) :
    (match wb with | some (base, newBase) => (s.storeMem m).writeReg64 base newBase | none => s.storeMem m).advancePC.pc =
      s.pc + 4#64 := by
  simp [CpuState.advancePC, wb_pc, storeMem_pc]

private theorem wb_writeReg2_pc (s : State) (wb : Option (Reg × BitVec 64)) (w : RegWidth) (r1 r2 : Reg) (v1 v2 : BitVec 64) :
    (((match wb with | some (base, newBase) => s.writeReg64 base newBase | none => s).writeReg w r1 v1).writeReg w r2 v2).advancePC.pc =
      s.pc + 4#64 := by
  simp [CpuState.advancePC, writeReg_pc, wb_pc]

private theorem wb_writeVReg_pc (s : State) (wb : Option (Reg × BitVec 64)) (v : VReg) (x : BitVec 128) :
    ((match wb with | some (base, newBase) => s.writeReg64 base newBase | none => s).writeVReg128 v x).advancePC.pc =
      s.pc + 4#64 := by
  simp [CpuState.advancePC, writeVReg128_pc, wb_pc]

private theorem wb_writeVReg2_pc (s : State) (wb : Option (Reg × BitVec 64)) (v1 v2 : VReg) (x1 x2 : BitVec 128) :
    (((match wb with | some (base, newBase) => s.writeReg64 base newBase | none => s).writeVReg128 v1 x1).writeVReg128 v2 x2).advancePC.pc =
      s.pc + 4#64 := by
  simp [CpuState.advancePC, writeVReg128_pc, wb_pc]

/-! ## 2. Soundness for Loads, Stores, `DC ZVA`, & `PRFM` -/

theorem checkInstr_sound_mem {model : LeakageModel} {prog : Program}
    {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    {inst : Instr} {eff : InstrEffect}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂)
    (hf₁ : prog.fetchState s₁ = some inst)
    (hf₂ : prog.fetchState s₂ = some inst)
    (hrun₁ : (execInstPure inst s₁).status = .Running)
    (hrun₂ : (execInstPure inst s₂).status = .Running)
    (hchk : checkInstr model abs inst = some eff) :
    match inst with
    | .ldr .. | .str .. | .ldp .. | .stp .. | .ldnp .. | .stnp ..
    | .ldrSimd .. | .strSimd .. | .ldpSimd .. | .stpSimd .. | .ldnpSimd .. | .stnpSimd ..
    | .dcZva .. =>
      StepCtOk model prog lr₁ lr₂ inst eff s₁ s₂
    | _ => True := by
  cases inst with
  | ldr w sz signed rt addr =>
    simp only [checkInstr] at hchk
    split at hchk
    · rename_i hcond; simp only [Option.some.injEq] at hchk; subst hchk
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨hcov, ha⟩ := hcond
      simp only [execInstPure, execLdr] at hrun₁ hrun₂
      have hsp₁ := bool_true_of_if_not_exc hrun₁
      have hsp₂ := bool_true_of_if_not_exc hrun₂
      simp only [hsp₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun₁
      simp only [hsp₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun₂
      have hcr₁ := bool_true_of_if_not_exc hrun₁
      have hcr₂ := bool_true_of_if_not_exc hrun₂
      have hraw : (evalAddrMode s₁ addr).1 = (evalAddrMode s₂ addr).1 := congrArg Prod.fst (h.evalAddrMode_eq ha)
      have hea : s₁.untagDataAddr (evalAddrMode s₁ addr).1 = s₂.untagDataAddr (evalAddrMode s₂ addr).1 := by
        rw [hraw] at hcr₁ ⊢
        exact h.untagDataAddr_eq_of_canRead (by cases sz <;> decide) hcr₁ hcr₂
      have hb₁ : instEffectsBase s₁ (execInstPure (.ldr w sz signed rt addr) s₁) (.ldr w sz signed rt addr) =
          [.memRead (s₁.untagDataAddr (evalAddrMode s₁ addr).1) sz.bytes] := by
        simp [instEffectsBase, hsp₁, hcr₁]
      have hb₂ : instEffectsBase s₂ (execInstPure (.ldr w sz signed rt addr) s₂) (.ldr w sz signed rt addr) =
          [.memRead (s₂.untagDataAddr (evalAddrMode s₂ addr).1) sz.bytes] := by
        simp [instEffectsBase, hsp₂, hcr₂]
      obtain ⟨hvt, heq⟩ := mem_stepEffects_dit h hf₁ hf₂ hcov (by rw [hb₁, hb₂, hea]) (by
        intro e he; rw [hb₁] at he; simp only [List.mem_singleton] at he; subst he
        exact ⟨(by intro hc; cases hc), rfl⟩)
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      simp only [execInstPure, execLdr, hsp₁, hsp₂, hcr₁, hcr₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨wb_writeReg_pc _ _ _ _ _,
        ((h.applyAddrWb_both ha).writeReg_both w rt false _ _ (fun hc => by cases hc)).advancePC_both⟩
    · cases hchk
  | str sz rt addr =>
    simp only [checkInstr] at hchk
    split at hchk
    · rename_i hcond; simp only [Option.some.injEq] at hchk; subst hchk
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨hcov, ha⟩ := hcond
      simp only [execInstPure, execStr] at hrun₁ hrun₂
      have hsp₁ := bool_true_of_if_not_exc hrun₁
      have hsp₂ := bool_true_of_if_not_exc hrun₂
      simp only [hsp₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun₁
      simp only [hsp₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun₂
      have hcw₁ := bool_true_of_if_not_exc hrun₁
      have hcw₂ := bool_true_of_if_not_exc hrun₂
      have hraw : (evalAddrMode s₁ addr).1 = (evalAddrMode s₂ addr).1 := congrArg Prod.fst (h.evalAddrMode_eq ha)
      have hea : s₁.untagDataAddr (evalAddrMode s₁ addr).1 = s₂.untagDataAddr (evalAddrMode s₂ addr).1 := by
        rw [hraw] at hcw₁ ⊢
        exact h.untagDataAddr_eq_of_canWrite (by cases sz <;> decide) hcw₁ hcw₂
      have hb₁ : instEffectsBase s₁ (execInstPure (.str sz rt addr) s₁) (.str sz rt addr) =
          [.memWrite (s₁.untagDataAddr (evalAddrMode s₁ addr).1) sz.bytes] := by
        simp [instEffectsBase, hsp₁, hcw₁]
      have hb₂ : instEffectsBase s₂ (execInstPure (.str sz rt addr) s₂) (.str sz rt addr) =
          [.memWrite (s₂.untagDataAddr (evalAddrMode s₂ addr).1) sz.bytes] := by
        simp [instEffectsBase, hsp₂, hcw₂]
      obtain ⟨hvt, heq⟩ := mem_stepEffects_dit h hf₁ hf₂ hcov (by rw [hb₁, hb₂, hea]) (by
        intro e he; rw [hb₁] at he; simp only [List.mem_singleton] at he; subst he
        exact ⟨(by intro hc; cases hc), rfl⟩)
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      simp only [execInstPure, execStr, hsp₁, hsp₂, hcw₁, hcw₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨wb_storeMem_pc _ _ _,
        (applyAddrWb_storeMem h ha (LowEqv.userVaMapped_writeSized h.va₁ _ _ _)
          (LowEqv.userVaMapped_writeSized h.va₂ _ _ _)).advancePC_both⟩
    · cases hchk
  | ldp w signed rt1 rt2 addr =>
    simp only [checkInstr] at hchk
    split at hchk
    · rename_i hcond; simp only [Option.some.injEq] at hchk; subst hchk
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨hcov, ha⟩ := hcond
      simp only [execInstPure, execLdp] at hrun₁ hrun₂
      have hsp₁ := bool_true_of_if_not_exc hrun₁
      have hsp₂ := bool_true_of_if_not_exc hrun₂
      simp only [hsp₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun₁
      simp only [hsp₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun₂
      have hcr₁ := bool_true_of_if_not_exc hrun₁
      have hcr₂ := bool_true_of_if_not_exc hrun₂
      have hraw : (evalAddrMode s₁ addr).1 = (evalAddrMode s₂ addr).1 := congrArg Prod.fst (h.evalAddrMode_eq ha)
      have hb₁ : instEffectsBase s₁ (execInstPure (.ldp w signed rt1 rt2 addr) s₁) (.ldp w signed rt1 rt2 addr) =
          [.memRead (s₁.untagDataAddr (evalAddrMode s₁ addr).1) (pairMemWidth w signed).bytes,
           .memRead (s₁.untagDataAddr ((evalAddrMode s₁ addr).1 + BitVec.ofNat 64 (pairMemWidth w signed).bytes))
             (pairMemWidth w signed).bytes] := by
        cases w <;> cases signed <;> simp [instEffectsBase, pairMemWidth, hsp₁] at hcr₁ ⊢ <;> simp [hcr₁]
      have hb₂ : instEffectsBase s₂ (execInstPure (.ldp w signed rt1 rt2 addr) s₂) (.ldp w signed rt1 rt2 addr) =
          [.memRead (s₂.untagDataAddr (evalAddrMode s₂ addr).1) (pairMemWidth w signed).bytes,
           .memRead (s₂.untagDataAddr ((evalAddrMode s₂ addr).1 + BitVec.ofNat 64 (pairMemWidth w signed).bytes))
             (pairMemWidth w signed).bytes] := by
        cases w <;> cases signed <;> simp [instEffectsBase, pairMemWidth, hsp₂] at hcr₂ ⊢ <;> simp [hcr₂]
      have hcr₁' : s₁.mem.canRead (s₁.untagDataAddr (evalAddrMode s₂ addr).1) (pairMemWidth w signed).bytes = true ∧
          s₁.mem.canRead (s₁.untagDataAddr ((evalAddrMode s₂ addr).1 + BitVec.ofNat 64 (pairMemWidth w signed).bytes))
            (pairMemWidth w signed).bytes = true := by
        rw [← hraw]; cases w <;> cases signed <;> simpa [pairMemWidth, Bool.and_eq_true] using hcr₁
      have hcr₂' : s₂.mem.canRead (s₂.untagDataAddr (evalAddrMode s₂ addr).1) (pairMemWidth w signed).bytes = true ∧
          s₂.mem.canRead (s₂.untagDataAddr ((evalAddrMode s₂ addr).1 + BitVec.ofNat 64 (pairMemWidth w signed).bytes))
            (pairMemWidth w signed).bytes = true := by
        cases w <;> cases signed <;> simpa [pairMemWidth, Bool.and_eq_true] using hcr₂
      have hpos : 0 < (pairMemWidth w signed).bytes := by cases w <;> cases signed <;> decide
      have hea1 := h.untagDataAddr_eq_of_canRead hpos hcr₁'.1 hcr₂'.1
      have hea2 := h.untagDataAddr_eq_of_canRead hpos hcr₁'.2 hcr₂'.2
      obtain ⟨hvt, heq⟩ := mem_stepEffects_dit h hf₁ hf₂ hcov
        (by rw [hb₁, hb₂, hraw, hea1, hea2]) (by
          intro e he; rw [hb₁] at he
          rcases List.mem_cons.mp he with rfl | he'
          · exact ⟨(by intro hc; cases hc), rfl⟩
          · simp only [List.mem_singleton] at he'; subst he'; exact ⟨(by intro hc; cases hc), rfl⟩)
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      simp only [execInstPure, execLdp, hsp₁, hsp₂, hcr₁, hcr₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨wb_writeReg2_pc _ _ _ _ _ _ _,
        (((h.applyAddrWb_both ha).writeReg_both _ rt1 false _ _ (fun hc => by cases hc)).writeReg_both
          _ rt2 false _ _ (fun hc => by cases hc)).advancePC_both⟩
    · cases hchk
  | stp w rt1 rt2 addr =>
    simp only [checkInstr] at hchk
    split at hchk
    · rename_i hcond; simp only [Option.some.injEq] at hchk; subst hchk
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨hcov, ha⟩ := hcond
      simp only [execInstPure, execStp] at hrun₁ hrun₂
      have hsp₁ := bool_true_of_if_not_exc hrun₁
      have hsp₂ := bool_true_of_if_not_exc hrun₂
      simp only [hsp₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun₁
      simp only [hsp₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun₂
      have hcw₁ := bool_true_of_if_not_exc hrun₁
      have hcw₂ := bool_true_of_if_not_exc hrun₂
      have hraw : (evalAddrMode s₁ addr).1 = (evalAddrMode s₂ addr).1 := congrArg Prod.fst (h.evalAddrMode_eq ha)
      have hb₁ : instEffectsBase s₁ (execInstPure (.stp w rt1 rt2 addr) s₁) (.stp w rt1 rt2 addr) =
          [.memWrite (s₁.untagDataAddr (evalAddrMode s₁ addr).1) (pairMemWidth w false).bytes,
           .memWrite (s₁.untagDataAddr ((evalAddrMode s₁ addr).1 + BitVec.ofNat 64 (pairMemWidth w false).bytes))
             (pairMemWidth w false).bytes] := by
        cases w <;> simp [instEffectsBase, pairMemWidth, hsp₁] at hcw₁ ⊢ <;> simp [hcw₁]
      have hb₂ : instEffectsBase s₂ (execInstPure (.stp w rt1 rt2 addr) s₂) (.stp w rt1 rt2 addr) =
          [.memWrite (s₂.untagDataAddr (evalAddrMode s₂ addr).1) (pairMemWidth w false).bytes,
           .memWrite (s₂.untagDataAddr ((evalAddrMode s₂ addr).1 + BitVec.ofNat 64 (pairMemWidth w false).bytes))
             (pairMemWidth w false).bytes] := by
        cases w <;> simp [instEffectsBase, pairMemWidth, hsp₂] at hcw₂ ⊢ <;> simp [hcw₂]
      have hcw₁' : s₁.mem.canWrite (s₁.untagDataAddr (evalAddrMode s₂ addr).1) (pairMemWidth w false).bytes = true ∧
          s₁.mem.canWrite (s₁.untagDataAddr ((evalAddrMode s₂ addr).1 + BitVec.ofNat 64 (pairMemWidth w false).bytes))
            (pairMemWidth w false).bytes = true := by
        rw [← hraw]; cases w <;> simpa [pairMemWidth, Bool.and_eq_true] using hcw₁
      have hcw₂' : s₂.mem.canWrite (s₂.untagDataAddr (evalAddrMode s₂ addr).1) (pairMemWidth w false).bytes = true ∧
          s₂.mem.canWrite (s₂.untagDataAddr ((evalAddrMode s₂ addr).1 + BitVec.ofNat 64 (pairMemWidth w false).bytes))
            (pairMemWidth w false).bytes = true := by
        cases w <;> simpa [pairMemWidth, Bool.and_eq_true] using hcw₂
      have hpos : 0 < (pairMemWidth w false).bytes := by cases w <;> decide
      have hea1 := h.untagDataAddr_eq_of_canWrite hpos hcw₁'.1 hcw₂'.1
      have hea2 := h.untagDataAddr_eq_of_canWrite hpos hcw₁'.2 hcw₂'.2
      obtain ⟨hvt, heq⟩ := mem_stepEffects_dit h hf₁ hf₂ hcov
        (by rw [hb₁, hb₂, hraw, hea1, hea2]) (by
          intro e he; rw [hb₁] at he
          rcases List.mem_cons.mp he with rfl | he'
          · exact ⟨(by intro hc; cases hc), rfl⟩
          · simp only [List.mem_singleton] at he'; subst he'; exact ⟨(by intro hc; cases hc), rfl⟩)
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      simp only [execInstPure, execStp, hsp₁, hsp₂,
        hcw₁, hcw₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨wb_storeMem_pc _ _ _,
        (applyAddrWb_storeMem h ha
          (LowEqv.userVaMapped_writeSized (LowEqv.userVaMapped_writeSized h.va₁ _ _ _) _ _ _)
          (LowEqv.userVaMapped_writeSized (LowEqv.userVaMapped_writeSized h.va₂ _ _ _) _ _ _)).advancePC_both⟩
    · cases hchk
  | ldnp sz rn rt1 rt2 off =>
    simp only [checkInstr] at hchk
    split at hchk
    · rename_i hcond; simp only [Option.some.injEq] at hchk; subst hchk
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨hcov, hrn⟩ := hcond
      let w : RegWidth := match sz with | .X64 => .W64 | _ => .W32
      let addr := AddrMode.Offset rn off
      have ha : abs.isAddrPub addr = true := hrn
      simp only [execInstPure, execLdp] at hrun₁ hrun₂
      have hsp₁ := bool_true_of_if_not_exc hrun₁
      have hsp₂ := bool_true_of_if_not_exc hrun₂
      simp only [hsp₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun₁
      simp only [hsp₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun₂
      have hcr₁ := bool_true_of_if_not_exc hrun₁
      have hcr₂ := bool_true_of_if_not_exc hrun₂
      have hraw : (evalAddrMode s₁ addr).1 = (evalAddrMode s₂ addr).1 := congrArg Prod.fst (h.evalAddrMode_eq ha)
      have hb₁ : instEffectsBase s₁ (execInstPure (.ldnp sz rn rt1 rt2 off) s₁) (.ldnp sz rn rt1 rt2 off) =
          [.memRead (s₁.untagDataAddr (evalAddrMode s₁ addr).1) (pairMemWidth w false).bytes,
           .memRead (s₁.untagDataAddr ((evalAddrMode s₁ addr).1 + BitVec.ofNat 64 (pairMemWidth w false).bytes))
             (pairMemWidth w false).bytes] := by
        cases sz <;> simp [instEffectsBase, addr, w, pairMemWidth, hsp₁] at hcr₁ ⊢ <;> simp [hcr₁]
      have hb₂ : instEffectsBase s₂ (execInstPure (.ldnp sz rn rt1 rt2 off) s₂) (.ldnp sz rn rt1 rt2 off) =
          [.memRead (s₂.untagDataAddr (evalAddrMode s₂ addr).1) (pairMemWidth w false).bytes,
           .memRead (s₂.untagDataAddr ((evalAddrMode s₂ addr).1 + BitVec.ofNat 64 (pairMemWidth w false).bytes))
             (pairMemWidth w false).bytes] := by
        cases sz <;> simp [instEffectsBase, addr, w, pairMemWidth, hsp₂] at hcr₂ ⊢ <;> simp [hcr₂]
      have hcr₁' : s₁.mem.canRead (s₁.untagDataAddr (evalAddrMode s₂ addr).1) (pairMemWidth w false).bytes = true ∧
          s₁.mem.canRead (s₁.untagDataAddr ((evalAddrMode s₂ addr).1 + BitVec.ofNat 64 (pairMemWidth w false).bytes))
            (pairMemWidth w false).bytes = true := by
        rw [← hraw]; cases sz <;> simpa [addr, w, pairMemWidth, Bool.and_eq_true] using hcr₁
      have hcr₂' : s₂.mem.canRead (s₂.untagDataAddr (evalAddrMode s₂ addr).1) (pairMemWidth w false).bytes = true ∧
          s₂.mem.canRead (s₂.untagDataAddr ((evalAddrMode s₂ addr).1 + BitVec.ofNat 64 (pairMemWidth w false).bytes))
            (pairMemWidth w false).bytes = true := by
        cases sz <;> simpa [addr, w, pairMemWidth, Bool.and_eq_true] using hcr₂
      have hpos : 0 < (pairMemWidth w false).bytes := by cases w <;> decide
      have hea1 := h.untagDataAddr_eq_of_canRead hpos hcr₁'.1 hcr₂'.1
      have hea2 := h.untagDataAddr_eq_of_canRead hpos hcr₁'.2 hcr₂'.2
      obtain ⟨hvt, heq⟩ := mem_stepEffects_dit h hf₁ hf₂ hcov
        (by rw [hb₁, hb₂, hraw, hea1, hea2]) (by
          intro e he; rw [hb₁] at he
          rcases List.mem_cons.mp he with rfl | he'
          · exact ⟨(by intro hc; cases hc), rfl⟩
          · simp only [List.mem_singleton] at he'; subst he'; exact ⟨(by intro hc; cases hc), rfl⟩)
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      simp only [execInstPure, execLdp, hsp₁, hsp₂,
        hcr₁, hcr₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨rfl, ((h.writeReg_both _ rt1 false _ _ (fun hc => by cases hc)).writeReg_both
        _ rt2 false _ _ (fun hc => by cases hc)).advancePC_both⟩
    · cases hchk
  | stnp sz rn rt1 rt2 off =>
    simp only [checkInstr] at hchk
    split at hchk
    · rename_i hcond; simp only [Option.some.injEq] at hchk; subst hchk
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨hcov, hrn⟩ := hcond
      let w : RegWidth := match sz with | .X64 => .W64 | _ => .W32
      let addr := AddrMode.Offset rn off
      have ha : abs.isAddrPub addr = true := hrn
      simp only [execInstPure, execStp] at hrun₁ hrun₂
      have hsp₁ := bool_true_of_if_not_exc hrun₁
      have hsp₂ := bool_true_of_if_not_exc hrun₂
      simp only [hsp₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun₁
      simp only [hsp₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun₂
      have hcw₁ := bool_true_of_if_not_exc hrun₁
      have hcw₂ := bool_true_of_if_not_exc hrun₂
      have hraw : (evalAddrMode s₁ addr).1 = (evalAddrMode s₂ addr).1 := congrArg Prod.fst (h.evalAddrMode_eq ha)
      have hb₁ : instEffectsBase s₁ (execInstPure (.stnp sz rn rt1 rt2 off) s₁) (.stnp sz rn rt1 rt2 off) =
          [.memWrite (s₁.untagDataAddr (evalAddrMode s₁ addr).1) (pairMemWidth w false).bytes,
           .memWrite (s₁.untagDataAddr ((evalAddrMode s₁ addr).1 + BitVec.ofNat 64 (pairMemWidth w false).bytes))
             (pairMemWidth w false).bytes] := by
        cases sz <;> simp [instEffectsBase, addr, w, pairMemWidth, hsp₁] at hcw₁ ⊢ <;> simp [hcw₁]
      have hb₂ : instEffectsBase s₂ (execInstPure (.stnp sz rn rt1 rt2 off) s₂) (.stnp sz rn rt1 rt2 off) =
          [.memWrite (s₂.untagDataAddr (evalAddrMode s₂ addr).1) (pairMemWidth w false).bytes,
           .memWrite (s₂.untagDataAddr ((evalAddrMode s₂ addr).1 + BitVec.ofNat 64 (pairMemWidth w false).bytes))
             (pairMemWidth w false).bytes] := by
        cases sz <;> simp [instEffectsBase, addr, w, pairMemWidth, hsp₂] at hcw₂ ⊢ <;> simp [hcw₂]
      have hcw₁' : s₁.mem.canWrite (s₁.untagDataAddr (evalAddrMode s₂ addr).1) (pairMemWidth w false).bytes = true ∧
          s₁.mem.canWrite (s₁.untagDataAddr ((evalAddrMode s₂ addr).1 + BitVec.ofNat 64 (pairMemWidth w false).bytes))
            (pairMemWidth w false).bytes = true := by
        rw [← hraw]; cases sz <;> simpa [addr, w, pairMemWidth, Bool.and_eq_true] using hcw₁
      have hcw₂' : s₂.mem.canWrite (s₂.untagDataAddr (evalAddrMode s₂ addr).1) (pairMemWidth w false).bytes = true ∧
          s₂.mem.canWrite (s₂.untagDataAddr ((evalAddrMode s₂ addr).1 + BitVec.ofNat 64 (pairMemWidth w false).bytes))
            (pairMemWidth w false).bytes = true := by
        cases sz <;> simpa [addr, w, pairMemWidth, Bool.and_eq_true] using hcw₂
      have hpos : 0 < (pairMemWidth w false).bytes := by cases w <;> decide
      have hea1 := h.untagDataAddr_eq_of_canWrite hpos hcw₁'.1 hcw₂'.1
      have hea2 := h.untagDataAddr_eq_of_canWrite hpos hcw₁'.2 hcw₂'.2
      obtain ⟨hvt, heq⟩ := mem_stepEffects_dit h hf₁ hf₂ hcov
        (by rw [hb₁, hb₂, hraw, hea1, hea2]) (by
          intro e he; rw [hb₁] at he
          rcases List.mem_cons.mp he with rfl | he'
          · exact ⟨(by intro hc; cases hc), rfl⟩
          · simp only [List.mem_singleton] at he'; subst he'; exact ⟨(by intro hc; cases hc), rfl⟩)
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      simp only [execInstPure, execStp, hsp₁, hsp₂,
        hcw₁, hcw₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨rfl, (h.storeMem_both
        (LowEqv.userVaMapped_writeSized (LowEqv.userVaMapped_writeSized h.va₁ _ _ _) _ _ _)
        (LowEqv.userVaMapped_writeSized (LowEqv.userVaMapped_writeSized h.va₂ _ _ _) _ _ _)).advancePC_both⟩
    · cases hchk
  | ldrSimd sz vt addr =>
    simp only [checkInstr] at hchk
    split at hchk
    · rename_i hcond; simp only [Option.some.injEq] at hchk; subst hchk
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨hcov, ha⟩ := hcond
      simp only [execInstPure] at hrun₁ hrun₂
      have hsp₁ := bool_true_of_if_not_exc hrun₁
      have hsp₂ := bool_true_of_if_not_exc hrun₂
      simp only [hsp₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun₁
      simp only [hsp₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun₂
      have hcr₁ := bool_true_of_if_not_exc hrun₁
      have hcr₂ := bool_true_of_if_not_exc hrun₂
      have hraw : (evalAddrMode s₁ addr).1 = (evalAddrMode s₂ addr).1 := congrArg Prod.fst (h.evalAddrMode_eq ha)
      have hea : s₁.untagDataAddr (evalAddrMode s₁ addr).1 = s₂.untagDataAddr (evalAddrMode s₂ addr).1 := by
        rw [hraw] at hcr₁ ⊢
        exact h.untagDataAddr_eq_of_canRead (by cases sz <;> decide) hcr₁ hcr₂
      have hb₁ : instEffectsBase s₁ (execInstPure (.ldrSimd sz vt addr) s₁) (.ldrSimd sz vt addr) =
          [.memRead (s₁.untagDataAddr (evalAddrMode s₁ addr).1) sz.bytes] := by
        simp [instEffectsBase, hsp₁, hcr₁]
      have hb₂ : instEffectsBase s₂ (execInstPure (.ldrSimd sz vt addr) s₂) (.ldrSimd sz vt addr) =
          [.memRead (s₂.untagDataAddr (evalAddrMode s₂ addr).1) sz.bytes] := by
        simp [instEffectsBase, hsp₂, hcr₂]
      obtain ⟨hvt, heq⟩ := mem_stepEffects_dit h hf₁ hf₂ hcov (by rw [hb₁, hb₂, hea]) (by
        intro e he; rw [hb₁] at he; simp only [List.mem_singleton] at he; subst he
        exact ⟨(by intro hc; cases hc), rfl⟩)
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      simp only [execInstPure, hsp₁, hsp₂, hcr₁, hcr₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨wb_writeVReg_pc _ _ _ _,
        ((h.applyAddrWb_both ha).writeVReg128_both vt false _ _ (fun hc => by cases hc)).advancePC_both⟩
    · cases hchk
  | strSimd sz vt addr =>
    simp only [checkInstr] at hchk
    split at hchk
    · rename_i hcond; simp only [Option.some.injEq] at hchk; subst hchk
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨hcov, ha⟩ := hcond
      simp only [execInstPure] at hrun₁ hrun₂
      have hsp₁ := bool_true_of_if_not_exc hrun₁
      have hsp₂ := bool_true_of_if_not_exc hrun₂
      simp only [hsp₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun₁
      simp only [hsp₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun₂
      have hcw₁ := bool_true_of_if_not_exc hrun₁
      have hcw₂ := bool_true_of_if_not_exc hrun₂
      have hraw : (evalAddrMode s₁ addr).1 = (evalAddrMode s₂ addr).1 := congrArg Prod.fst (h.evalAddrMode_eq ha)
      have hea : s₁.untagDataAddr (evalAddrMode s₁ addr).1 = s₂.untagDataAddr (evalAddrMode s₂ addr).1 := by
        rw [hraw] at hcw₁ ⊢
        exact h.untagDataAddr_eq_of_canWrite (by cases sz <;> decide) hcw₁ hcw₂
      have hb₁ : instEffectsBase s₁ (execInstPure (.strSimd sz vt addr) s₁) (.strSimd sz vt addr) =
          [.memWrite (s₁.untagDataAddr (evalAddrMode s₁ addr).1) sz.bytes] := by
        simp [instEffectsBase, hsp₁, hcw₁]
      have hb₂ : instEffectsBase s₂ (execInstPure (.strSimd sz vt addr) s₂) (.strSimd sz vt addr) =
          [.memWrite (s₂.untagDataAddr (evalAddrMode s₂ addr).1) sz.bytes] := by
        simp [instEffectsBase, hsp₂, hcw₂]
      obtain ⟨hvt, heq⟩ := mem_stepEffects_dit h hf₁ hf₂ hcov (by rw [hb₁, hb₂, hea]) (by
        intro e he; rw [hb₁] at he; simp only [List.mem_singleton] at he; subst he
        exact ⟨(by intro hc; cases hc), rfl⟩)
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      simp only [execInstPure, hsp₁, hsp₂, hcw₁, hcw₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨wb_storeMem_pc _ _ _,
        (applyAddrWb_storeMem h ha (LowEqv.userVaMapped_writeSimdSized h.va₁ _ _ _)
          (LowEqv.userVaMapped_writeSimdSized h.va₂ _ _ _)).advancePC_both⟩
    · cases hchk
  | ldpSimd sz vt1 vt2 addr =>
    simp only [checkInstr] at hchk
    split at hchk
    · rename_i hcond; simp only [Option.some.injEq] at hchk; subst hchk
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨hcov, ha⟩ := hcond
      simp only [execInstPure] at hrun₁ hrun₂
      have hsp₁ := bool_true_of_if_not_exc hrun₁
      have hsp₂ := bool_true_of_if_not_exc hrun₂
      simp only [hsp₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun₁
      simp only [hsp₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun₂
      have hcr₁ := bool_true_of_if_not_exc hrun₁
      have hcr₂ := bool_true_of_if_not_exc hrun₂
      have hraw : (evalAddrMode s₁ addr).1 = (evalAddrMode s₂ addr).1 := congrArg Prod.fst (h.evalAddrMode_eq ha)
      have hb₁ : instEffectsBase s₁ (execInstPure (.ldpSimd sz vt1 vt2 addr) s₁) (.ldpSimd sz vt1 vt2 addr) =
          [.memRead (s₁.untagDataAddr (evalAddrMode s₁ addr).1) sz.bytes,
           .memRead (s₁.untagDataAddr ((evalAddrMode s₁ addr).1 + BitVec.ofNat 64 sz.bytes)) sz.bytes] := by
        cases sz <;> simp [instEffectsBase, SimdMemSize.bytes, hsp₁] at hcr₁ ⊢ <;> simp [hcr₁]
      have hb₂ : instEffectsBase s₂ (execInstPure (.ldpSimd sz vt1 vt2 addr) s₂) (.ldpSimd sz vt1 vt2 addr) =
          [.memRead (s₂.untagDataAddr (evalAddrMode s₂ addr).1) sz.bytes,
           .memRead (s₂.untagDataAddr ((evalAddrMode s₂ addr).1 + BitVec.ofNat 64 sz.bytes)) sz.bytes] := by
        cases sz <;> simp [instEffectsBase, SimdMemSize.bytes, hsp₂] at hcr₂ ⊢ <;> simp [hcr₂]
      have hcr₁' : s₁.mem.canRead (s₁.untagDataAddr (evalAddrMode s₂ addr).1) sz.bytes = true ∧
          s₁.mem.canRead (s₁.untagDataAddr ((evalAddrMode s₂ addr).1 + BitVec.ofNat 64 sz.bytes)) sz.bytes = true := by
        rw [← hraw]; cases sz <;> simpa [SimdMemSize.bytes, Bool.and_eq_true] using hcr₁
      have hcr₂' : s₂.mem.canRead (s₂.untagDataAddr (evalAddrMode s₂ addr).1) sz.bytes = true ∧
          s₂.mem.canRead (s₂.untagDataAddr ((evalAddrMode s₂ addr).1 + BitVec.ofNat 64 sz.bytes)) sz.bytes = true := by
        cases sz <;> simpa [SimdMemSize.bytes, Bool.and_eq_true] using hcr₂
      have hpos : 0 < sz.bytes := by cases sz <;> decide
      have hea1 := h.untagDataAddr_eq_of_canRead hpos hcr₁'.1 hcr₂'.1
      have hea2 := h.untagDataAddr_eq_of_canRead hpos hcr₁'.2 hcr₂'.2
      obtain ⟨hvt, heq⟩ := mem_stepEffects_dit h hf₁ hf₂ hcov
        (by rw [hb₁, hb₂, hraw, hea1, hea2]) (by
          intro e he; rw [hb₁] at he
          rcases List.mem_cons.mp he with rfl | he'
          · exact ⟨(by intro hc; cases hc), rfl⟩
          · simp only [List.mem_singleton] at he'; subst he'; exact ⟨(by intro hc; cases hc), rfl⟩)
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      simp only [execInstPure, hsp₁, hsp₂, hcr₁, hcr₂,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨wb_writeVReg2_pc _ _ _ _ _ _,
        (((h.applyAddrWb_both ha).writeVReg128_both vt1 false _ _ (fun hc => by cases hc)).writeVReg128_both
          vt2 false _ _ (fun hc => by cases hc)).advancePC_both⟩
    · cases hchk
  | stpSimd sz vt1 vt2 addr =>
    simp only [checkInstr] at hchk
    split at hchk
    · rename_i hcond; simp only [Option.some.injEq] at hchk; subst hchk
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨hcov, ha⟩ := hcond
      simp only [execInstPure] at hrun₁ hrun₂
      have hsp₁ := bool_true_of_if_not_exc hrun₁
      have hsp₂ := bool_true_of_if_not_exc hrun₂
      simp only [hsp₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun₁
      simp only [hsp₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun₂
      have hcw₁ := bool_true_of_if_not_exc hrun₁
      have hcw₂ := bool_true_of_if_not_exc hrun₂
      have hraw : (evalAddrMode s₁ addr).1 = (evalAddrMode s₂ addr).1 := congrArg Prod.fst (h.evalAddrMode_eq ha)
      have hb₁ : instEffectsBase s₁ (execInstPure (.stpSimd sz vt1 vt2 addr) s₁) (.stpSimd sz vt1 vt2 addr) =
          [.memWrite (s₁.untagDataAddr (evalAddrMode s₁ addr).1) sz.bytes,
           .memWrite (s₁.untagDataAddr ((evalAddrMode s₁ addr).1 + BitVec.ofNat 64 sz.bytes)) sz.bytes] := by
        cases sz <;> simp [instEffectsBase, SimdMemSize.bytes, hsp₁] at hcw₁ ⊢ <;> simp [hcw₁]
      have hb₂ : instEffectsBase s₂ (execInstPure (.stpSimd sz vt1 vt2 addr) s₂) (.stpSimd sz vt1 vt2 addr) =
          [.memWrite (s₂.untagDataAddr (evalAddrMode s₂ addr).1) sz.bytes,
           .memWrite (s₂.untagDataAddr ((evalAddrMode s₂ addr).1 + BitVec.ofNat 64 sz.bytes)) sz.bytes] := by
        cases sz <;> simp [instEffectsBase, SimdMemSize.bytes, hsp₂] at hcw₂ ⊢ <;> simp [hcw₂]
      have hcw₁' : s₁.mem.canWrite (s₁.untagDataAddr (evalAddrMode s₂ addr).1) sz.bytes = true ∧
          s₁.mem.canWrite (s₁.untagDataAddr ((evalAddrMode s₂ addr).1 + BitVec.ofNat 64 sz.bytes)) sz.bytes = true := by
        rw [← hraw]; cases sz <;> simpa [SimdMemSize.bytes, Bool.and_eq_true] using hcw₁
      have hcw₂' : s₂.mem.canWrite (s₂.untagDataAddr (evalAddrMode s₂ addr).1) sz.bytes = true ∧
          s₂.mem.canWrite (s₂.untagDataAddr ((evalAddrMode s₂ addr).1 + BitVec.ofNat 64 sz.bytes)) sz.bytes = true := by
        cases sz <;> simpa [SimdMemSize.bytes, Bool.and_eq_true] using hcw₂
      have hpos : 0 < sz.bytes := by cases sz <;> decide
      have hea1 := h.untagDataAddr_eq_of_canWrite hpos hcw₁'.1 hcw₂'.1
      have hea2 := h.untagDataAddr_eq_of_canWrite hpos hcw₁'.2 hcw₂'.2
      obtain ⟨hvt, heq⟩ := mem_stepEffects_dit h hf₁ hf₂ hcov
        (by rw [hb₁, hb₂, hraw, hea1, hea2]) (by
          intro e he; rw [hb₁] at he
          rcases List.mem_cons.mp he with rfl | he'
          · exact ⟨(by intro hc; cases hc), rfl⟩
          · simp only [List.mem_singleton] at he'; subst he'; exact ⟨(by intro hc; cases hc), rfl⟩)
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      simp only [execInstPure, hsp₁, hsp₂, hcw₁, hcw₂,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨wb_storeMem_pc _ _ _,
        (applyAddrWb_storeMem h ha
          (LowEqv.userVaMapped_writeSimdSized (LowEqv.userVaMapped_writeSimdSized h.va₁ _ _ _) _ _ _)
          (LowEqv.userVaMapped_writeSimdSized (LowEqv.userVaMapped_writeSimdSized h.va₂ _ _ _) _ _ _)).advancePC_both⟩
    · cases hchk
  | ldnpSimd sz vt1 vt2 rn off =>
    simp only [checkInstr] at hchk
    split at hchk
    · rename_i hcond; simp only [Option.some.injEq] at hchk; subst hchk
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨hcov, hrn⟩ := hcond
      simp only [execInstPure] at hrun₁ hrun₂
      have hsp₁ := bool_true_of_if_not_exc hrun₁
      have hsp₂ := bool_true_of_if_not_exc hrun₂
      simp only [hsp₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun₁
      simp only [hsp₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun₂
      have hcr₁ := bool_true_of_if_not_exc hrun₁
      have hcr₂ := bool_true_of_if_not_exc hrun₂
      have hb₁ : instEffectsBase s₁ (execInstPure (.ldnpSimd sz vt1 vt2 rn off) s₁) (.ldnpSimd sz vt1 vt2 rn off) =
          [.memRead (s₁.untagDataAddr (s₁.readReg64 rn + off)) sz.bytes,
           .memRead (s₁.untagDataAddr (s₁.readReg64 rn + off + BitVec.ofNat 64 sz.bytes)) sz.bytes] := by
        simp [instEffectsBase, hsp₁, hcr₁]
      have hb₂ : instEffectsBase s₂ (execInstPure (.ldnpSimd sz vt1 vt2 rn off) s₂) (.ldnpSimd sz vt1 vt2 rn off) =
          [.memRead (s₂.untagDataAddr (s₂.readReg64 rn + off)) sz.bytes,
           .memRead (s₂.untagDataAddr (s₂.readReg64 rn + off + BitVec.ofNat 64 sz.bytes)) sz.bytes] := by
        simp [instEffectsBase, hsp₂, hcr₂]
      have hcr₁' : s₁.mem.canRead (s₁.untagDataAddr (s₂.readReg64 rn + off)) sz.bytes = true ∧
          s₁.mem.canRead (s₁.untagDataAddr (s₂.readReg64 rn + off + BitVec.ofNat 64 sz.bytes)) sz.bytes = true := by
        rw [← h.readReg64_eq hrn]; simpa [Bool.and_eq_true] using hcr₁
      have hcr₂' : s₂.mem.canRead (s₂.untagDataAddr (s₂.readReg64 rn + off)) sz.bytes = true ∧
          s₂.mem.canRead (s₂.untagDataAddr (s₂.readReg64 rn + off + BitVec.ofNat 64 sz.bytes)) sz.bytes = true := by
        simpa [Bool.and_eq_true] using hcr₂
      have hpos : 0 < sz.bytes := by cases sz <;> decide
      have hea1 := h.untagDataAddr_eq_of_canRead hpos hcr₁'.1 hcr₂'.1
      have hea2 := h.untagDataAddr_eq_of_canRead hpos hcr₁'.2 hcr₂'.2
      obtain ⟨hvt, heq⟩ := mem_stepEffects_dit h hf₁ hf₂ hcov
        (by rw [hb₁, hb₂, h.readReg64_eq hrn, hea1, hea2]) (by
          intro e he; rw [hb₁] at he
          rcases List.mem_cons.mp he with rfl | he'
          · exact ⟨(by intro hc; cases hc), rfl⟩
          · simp only [List.mem_singleton] at he'; subst he'; exact ⟨(by intro hc; cases hc), rfl⟩)
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      simp only [execInstPure, hsp₁, hsp₂, hcr₁, hcr₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨rfl, ((h.writeVReg128_both vt1 false _ _ (fun hc => by cases hc)).writeVReg128_both
        vt2 false _ _ (fun hc => by cases hc)).advancePC_both⟩
    · cases hchk
  | stnpSimd sz vt1 vt2 rn off =>
    simp only [checkInstr] at hchk
    split at hchk
    · rename_i hcond; simp only [Option.some.injEq] at hchk; subst hchk
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨hcov, hrn⟩ := hcond
      simp only [execInstPure] at hrun₁ hrun₂
      have hsp₁ := bool_true_of_if_not_exc hrun₁
      have hsp₂ := bool_true_of_if_not_exc hrun₂
      simp only [hsp₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun₁
      simp only [hsp₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun₂
      have hcw₁ := bool_true_of_if_not_exc hrun₁
      have hcw₂ := bool_true_of_if_not_exc hrun₂
      have hb₁ : instEffectsBase s₁ (execInstPure (.stnpSimd sz vt1 vt2 rn off) s₁) (.stnpSimd sz vt1 vt2 rn off) =
          [.memWrite (s₁.untagDataAddr (s₁.readReg64 rn + off)) sz.bytes,
           .memWrite (s₁.untagDataAddr (s₁.readReg64 rn + off + BitVec.ofNat 64 sz.bytes)) sz.bytes] := by
        simp [instEffectsBase, hsp₁, hcw₁]
      have hb₂ : instEffectsBase s₂ (execInstPure (.stnpSimd sz vt1 vt2 rn off) s₂) (.stnpSimd sz vt1 vt2 rn off) =
          [.memWrite (s₂.untagDataAddr (s₂.readReg64 rn + off)) sz.bytes,
           .memWrite (s₂.untagDataAddr (s₂.readReg64 rn + off + BitVec.ofNat 64 sz.bytes)) sz.bytes] := by
        simp [instEffectsBase, hsp₂, hcw₂]
      have hcw₁' : s₁.mem.canWrite (s₁.untagDataAddr (s₂.readReg64 rn + off)) sz.bytes = true ∧
          s₁.mem.canWrite (s₁.untagDataAddr (s₂.readReg64 rn + off + BitVec.ofNat 64 sz.bytes)) sz.bytes = true := by
        rw [← h.readReg64_eq hrn]; simpa [Bool.and_eq_true] using hcw₁
      have hcw₂' : s₂.mem.canWrite (s₂.untagDataAddr (s₂.readReg64 rn + off)) sz.bytes = true ∧
          s₂.mem.canWrite (s₂.untagDataAddr (s₂.readReg64 rn + off + BitVec.ofNat 64 sz.bytes)) sz.bytes = true := by
        simpa [Bool.and_eq_true] using hcw₂
      have hpos : 0 < sz.bytes := by cases sz <;> decide
      have hea1 := h.untagDataAddr_eq_of_canWrite hpos hcw₁'.1 hcw₂'.1
      have hea2 := h.untagDataAddr_eq_of_canWrite hpos hcw₁'.2 hcw₂'.2
      obtain ⟨hvt, heq⟩ := mem_stepEffects_dit h hf₁ hf₂ hcov
        (by rw [hb₁, hb₂, h.readReg64_eq hrn, hea1, hea2]) (by
          intro e he; rw [hb₁] at he
          rcases List.mem_cons.mp he with rfl | he'
          · exact ⟨(by intro hc; cases hc), rfl⟩
          · simp only [List.mem_singleton] at he'; subst he'; exact ⟨(by intro hc; cases hc), rfl⟩)
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      simp only [execInstPure, hsp₁, hsp₂, hcw₁, hcw₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨rfl, (h.storeMem_both
        (LowEqv.userVaMapped_writeSimdSized (LowEqv.userVaMapped_writeSimdSized h.va₁ _ _ _) _ _ _)
        (LowEqv.userVaMapped_writeSimdSized (LowEqv.userVaMapped_writeSimdSized h.va₂ _ _ _) _ _ _)).advancePC_both⟩
    · cases hchk
  | dcZva rt =>
    simp only [checkInstr] at hchk
    split at hchk
    · rename_i hrt; simp only [Option.some.injEq] at hchk; subst hchk
      simp only [execInstPure] at hrun₁ hrun₂
      have hcw₁ := bool_true_of_if_not_exc hrun₁
      have hcw₂ := bool_true_of_if_not_exc hrun₂
      have hea : s₁.untagDataAddr (s₁.readReg64 rt) &&& s₁.zvaGranule.alignMask =
          s₂.untagDataAddr (s₂.readReg64 rt) &&& s₂.zvaGranule.alignMask := by
        rw [h.readReg64_eq hrt] at hcw₁ ⊢
        exact h.untagDataAddr_eq_of_dcZva hcw₁ hcw₂
      have hb₁ : instEffectsBase s₁ (execInstPure (.dcZva rt) s₁) (.dcZva rt) =
          [.memWrite (s₁.untagDataAddr (s₁.readReg64 rt) &&& s₁.zvaGranule.alignMask)
            s₁.zvaGranule.bytes] := by
        unfold instEffectsBase; dsimp only; rw [hcw₁]; rfl
      have hb₂ : instEffectsBase s₂ (execInstPure (.dcZva rt) s₂) (.dcZva rt) =
          [.memWrite (s₂.untagDataAddr (s₂.readReg64 rt) &&& s₂.zvaGranule.alignMask)
            s₂.zvaGranule.bytes] := by
        unfold instEffectsBase; dsimp only; rw [hcw₂]; rfl
      obtain ⟨hvt, heq⟩ := stepEffects_ct_congr h hf₁ hf₂
        (by intro e he; rw [hb₁] at he; simp only [List.mem_singleton] at he; subst he; intro hc; cases hc)
        (by intro e he; rw [hb₁] at he; simp only [List.mem_singleton] at he; subst he; rfl)
        (by intro e he; rw [hb₂] at he; simp only [List.mem_singleton] at he; subst he; rfl)
        (by intro _; rw [hb₁, hb₂, hea, h.zvaGranule_eq])
        (by intro _ _; simp [nonDitDataVals, h.readReg64_eq hrt])
      refine ⟨(by intro hc; cases hc), rfl, hvt, heq, ?_⟩
      simp only [execInstPure, hcw₁, hcw₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hvaZ : ∀ (k : Nat) (r : VReg) (ea : BitVec 64) (m : Memory), UserVaMapped m →
          UserVaMapped (simdStoreRegs SimdMemSize.Q128 (fun _ => 0#128) k r ea m) := by
        intro k
        induction k with
        | zero => intro _ _ m hm; exact hm
        | succ k ih =>
          intro r ea m hm
          exact ih _ _ _ (LowEqv.userVaMapped_writeSimdSized hm _ _ _)
      exact ⟨rfl, (h.storeMem_both (hvaZ _ _ _ _ h.va₁) (hvaZ _ _ _ _ h.va₂)).advancePC_both⟩
    · cases hchk
  | _ => trivial

/-! ## 3. Unified Single-Instruction Constant-Time Soundness (`checkInstr_sound`) -/

/-- Master single-instruction soundness theorem for `checkInstr`.
    For any instruction `inst` accepted by `checkInstr model abs inst = some eff`,
    two `LowEqv`-related running states `s₁, s₂` that both step without faulting (`status = .Running`)
    preserve `LowEqv`, stay non-`SVC`/non-`STXR`/non-`.varTime`, and emit identical `model.stepEffects`
    whenever `lr₁ = lr₂`. -/
theorem checkInstr_sound {model : LeakageModel} {prog : Program}
    {lr₁ lr₂ : BitVec 64} {abs : AbsState} {s₁ s₂ : State}
    {inst : Instr} {eff : InstrEffect}
    (h : LowEqv lr₁ lr₂ abs s₁ s₂)
    (hf₁ : prog.fetchState s₁ = some inst)
    (hf₂ : prog.fetchState s₂ = some inst)
    (hrun₁ : (execInstPure inst s₁).status = .Running)
    (hrun₂ : (execInstPure inst s₂).status = .Running)
    (hchk : checkInstr model abs inst = some eff) :
    StepCtOk model prog lr₁ lr₂ inst eff s₁ s₂ := by
  have halu := checkInstr_sound_alu h hf₁ hf₂ hrun₁ hrun₂ hchk
  have hsimd := checkInstr_sound_simd h hf₁ hf₂ hrun₁ hrun₂ hchk
  have hmem := checkInstr_sound_mem h hf₁ hf₂ hrun₁ hrun₂ hchk
  cases inst <;> first | exact halu | exact hsimd | exact hmem | simp [checkInstr] at hchk

end ProofLib.Arm64.CT

end
