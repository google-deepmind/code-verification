/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.CT.StepDefs

/-!
# Return-Address (`X30`/`LR`) Parametricity (`ProofLib.Arm64.CT.LrParam`)

- **Layer / Role**: Untrusted AArch64 constant-time lifting metatheory (`prooflib-arm64`,
  `Role::Proof`, `0 TCB`).
- **Purpose**: Proves that any non-`RET` instruction passing `noLrTouch` commutes with
  `State.writeReg64 .lr lr`:
  `execInstPure inst (s.writeReg64 .lr lr) = (execInstPure inst s).writeReg64 .lr lr`.
  This lets the CT lifter evaluate the functional proof at a fresh return address
  `freshLr ∉ codeRange` (ruling out early `Returned` stopping inside `codeRange`) and then
  transfer the exact step sequence and post-state to any caller return address `cenv.lr`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.CT

open _root_.Arm64 _root_.Arm64.Process Specs.Dsl

/-! ## 1. `writeReg64 .lr` Commutation Helpers -/

private theorem reg_ne_lr {r : Reg} (h : (r != .lr) = true) : r ≠ .lr := by
  intro heq; subst heq; cases h

theorem readReg64_writeReg64_lr {r : Reg} (h : (r != .lr) = true) (s : State) (lr : BitVec 64) :
    (s.writeReg64 .lr lr).readReg64 r = s.readReg64 r := by
  have hne := reg_ne_lr h
  cases r with
  | xzr | sp => rfl
  | gpr idx =>
    have hidx : idx ≠ 30#5 := fun hc => hne (by subst hc; rfl)
    simp [CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write, hidx]

theorem readReg32_writeReg64_lr {r : Reg} (h : (r != .lr) = true) (s : State) (lr : BitVec 64) :
    (s.writeReg64 .lr lr).readReg32 r = s.readReg32 r := by
  simp [CpuState.readReg32, readReg64_writeReg64_lr h]

theorem readReg_writeReg64_lr (w : RegWidth) {r : Reg} (h : (r != .lr) = true)
    (s : State) (lr : BitVec 64) :
    (s.writeReg64 .lr lr).readReg w r = s.readReg w r := by
  cases w
  · simp [CpuState.readReg, readReg32_writeReg64_lr h]
  · simp [CpuState.readReg, readReg64_writeReg64_lr h]

theorem writeReg64_writeReg64_lr {r : Reg} (h : (r != .lr) = true)
    (s : State) (v lr : BitVec 64) :
    (s.writeReg64 .lr lr).writeReg64 r v = (s.writeReg64 r v).writeReg64 .lr lr := by
  have hne := reg_ne_lr h
  cases r with
  | xzr | sp => rfl
  | gpr idx =>
    have hidx : idx ≠ 30#5 := fun hc => hne (by subst hc; rfl)
    by_cases h31 : idx == 31#5
    · simp [CpuState.writeReg64, h31]
    · simp only [CpuState.writeReg64, h31,
        CpuState.mk.injEq, and_true]
      cases s with
      | mk regs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        simp only [RegFile.write, show (30#5 == 31#5) = false by decide,
          Bool.false_eq_true, ↓reduceIte, RegFile.mk.injEq]
        funext j
        by_cases hj : j = 30#5
        · subst hj; simp [Ne.symm hidx]
        · by_cases hji : j = idx
          · subst hji; simp [hj]
          · simp [hj, hji]

theorem writeReg32_writeReg64_lr {r : Reg} (h : (r != .lr) = true)
    (s : State) (v : BitVec 32) (lr : BitVec 64) :
    (s.writeReg64 .lr lr).writeReg32 r v = (s.writeReg32 r v).writeReg64 .lr lr :=
  writeReg64_writeReg64_lr h s (v.zeroExtend 64) lr

theorem writeReg_writeReg64_lr (w : RegWidth) {r : Reg} (h : (r != .lr) = true)
    (s : State) (v lr : BitVec 64) :
    (s.writeReg64 .lr lr).writeReg w r v = (s.writeReg w r v).writeReg64 .lr lr := by
  cases w
  · exact writeReg32_writeReg64_lr h s (v.truncate 32) lr
  · exact writeReg64_writeReg64_lr h s v lr

theorem evalAddrMode_writeReg64_lr {addr : AddrMode} (ha : addrNoLr addr = true)
    (s : State) (lr : BitVec 64) :
    evalAddrMode (s.writeReg64 .lr lr) addr = evalAddrMode s addr := by
  cases addr with
  | Offset b _ | UnscaledOffset b _ | PreIndex b _ | PostIndex b _ =>
    simp [evalAddrMode, readReg64_writeReg64_lr ha]
  | RegOffset b i _ _ =>
    simp only [addrNoLr, Bool.and_eq_true] at ha
    simp [evalAddrMode, readReg64_writeReg64_lr ha.1, readReg64_writeReg64_lr ha.2]

theorem applyWb_writeReg64_lr {addr : AddrMode} (ha : addrNoLr addr = true)
    (s : State) (lr : BitVec 64) :
    (match (evalAddrMode s addr).2 with
     | some (base, newBase) => (s.writeReg64 .lr lr).writeReg64 base newBase
     | none => s.writeReg64 .lr lr) =
    (match (evalAddrMode s addr).2 with
     | some (base, newBase) => s.writeReg64 base newBase
     | none => s).writeReg64 .lr lr := by
  cases addr with
  | Offset _ _ | UnscaledOffset _ _ | RegOffset _ _ _ _ => rfl
  | PreIndex b _ | PostIndex b _ =>
    simp only [evalAddrMode]
    exact writeReg64_writeReg64_lr ha s _ lr

private theorem applyOptPs_writeReg64_lr (s : State) (optPs : Option PState) (lr : BitVec 64) :
    (match optPs with | some ps => (s.writeReg64 .lr lr).setPState ps | none => s.writeReg64 .lr lr) =
    (match optPs with | some ps => s.setPState ps | none => s).writeReg64 .lr lr := by
  cases optPs <;> rfl

private theorem applySimdResult_writeReg64_lr (s : State) (rd : VReg) (res : Except String (BitVec 128))
    (lr : BitVec 64) :
    applySimdResult (s.writeReg64 .lr lr) rd res = (applySimdResult s rd res).writeReg64 .lr lr := by
  cases res <;> rfl

private theorem applySimdSatResult_writeReg64_lr (s : State) (rd : VReg)
    (res : Except String (BitVec 128)) (fl : Option (BitVec 32)) (lr : BitVec 64) :
    applySimdSatResult (s.writeReg64 .lr lr) rd res fl =
      (applySimdSatResult s rd res fl).writeReg64 .lr lr := by
  cases res with
  | error _ => rfl
  | ok _ => cases fl <;> rfl

private theorem lr_pstate (s : State) (lr : BitVec 64) : (s.writeReg64 .lr lr).pstate = s.pstate := rfl
private theorem lr_pc (s : State) (lr : BitVec 64) : (s.writeReg64 .lr lr).pc = s.pc := rfl
private theorem lr_readVReg128 (s : State) (lr : BitVec 64) (v : VReg) :
    (s.writeReg64 .lr lr).readVReg128 v = s.readVReg128 v := rfl
private theorem lr_readVReg64 (s : State) (lr : BitVec 64) (v : VReg) :
    (s.writeReg64 .lr lr).readVReg64 v = s.readVReg64 v := rfl
private theorem lr_readVReg32 (s : State) (lr : BitVec 64) (v : VReg) :
    (s.writeReg64 .lr lr).readVReg32 v = s.readVReg32 v := rfl
private theorem lr_mem (s : State) (lr : BitVec 64) : (s.writeReg64 .lr lr).mem = s.mem := rfl
private theorem lr_untag (s : State) (lr : BitVec 64) (a : BitVec 64) :
    (s.writeReg64 .lr lr).untagDataAddr a = s.untagDataAddr a := rfl
private theorem lr_checkAddr (s : State) (lr : BitVec 64) (a : AddrMode) :
    checkAddrSPAligned (s.writeReg64 .lr lr) a = checkAddrSPAligned s a := rfl
private theorem lr_checkReg (s : State) (lr : BitVec 64) (r : Reg) :
    checkRegSPAligned (s.writeReg64 .lr lr) r = checkRegSPAligned s r := rfl
private theorem lr_sysRegRead (s : State) (lr : BitVec 64) (sr : BitVec 15) :
    sysRegReadVal? (s.writeReg64 .lr lr) sr = sysRegReadVal? s sr := rfl

private theorem ite_state_lr (c : Prop) [Decidable c] {a₁ a₂ b₁ b₂ : State} {lr : BitVec 64}
    (ha : a₁ = a₂.writeReg64 .lr lr) (hb : b₁ = b₂.writeReg64 .lr lr) :
    (if c then a₁ else b₁) = (if c then a₂ else b₂).writeReg64 .lr lr := by
  by_cases h : c <;> simp [h, ha, hb]

private theorem option_match_state_lr {α : Type} (o : Option α)
    {f₁ f₂ : α → State} {g₁ g₂ : State} {lr : BitVec 64}
    (hf : ∀ x, f₁ x = (f₂ x).writeReg64 .lr lr) (hg : g₁ = g₂.writeReg64 .lr lr) :
    (match o with | some x => f₁ x | none => g₁) =
      (match o with | some x => f₂ x | none => g₂).writeReg64 .lr lr := by
  cases o with
  | some x => exact hf x
  | none => exact hg

private theorem ite_writeReg64_lr (c : Prop) [Decidable c] (a b : State) (lr : BitVec 64) :
    (if c then a else b).writeReg64 .lr lr =
      if c then a.writeReg64 .lr lr else b.writeReg64 .lr lr := by
  by_cases h : c <;> simp [h]

private theorem setPC_writeReg64_lr (s : State) (pc lr : BitVec 64) :
    (s.setPC pc).writeReg64 .lr lr = (s.writeReg64 .lr lr).setPC pc := rfl

private theorem advancePC_writeReg64_lr (s : State) (lr : BitVec 64) :
    s.advancePC.writeReg64 .lr lr = (s.writeReg64 .lr lr).advancePC := rfl

private theorem setStatus_writeReg64_lr (s : State) (st : ExecStatus) (lr : BitVec 64) :
    (s.setStatus st).writeReg64 .lr lr = (s.writeReg64 .lr lr).setStatus st := rfl

private theorem setPState_writeReg64_lr (s : State) (ps : PState) (lr : BitVec 64) :
    (s.setPState ps).writeReg64 .lr lr = (s.writeReg64 .lr lr).setPState ps := rfl

private theorem storeMem_writeReg64_lr (s : State) (m : Memory) (lr : BitVec 64) :
    (s.storeMem m).writeReg64 .lr lr = (s.writeReg64 .lr lr).storeMem m := rfl

private theorem writeVReg128_writeReg64_lr (s : State) (v : VReg) (x : BitVec 128) (lr : BitVec 64) :
    (s.writeVReg128 v x).writeReg64 .lr lr = (s.writeReg64 .lr lr).writeVReg128 v x := rfl

private theorem writeVReg64_writeReg64_lr (s : State) (v : VReg) (x : BitVec 64) (lr : BitVec 64) :
    (s.writeVReg64 v x).writeReg64 .lr lr = (s.writeReg64 .lr lr).writeVReg64 v x := rfl

private theorem writeVReg32_writeReg64_lr (s : State) (v : VReg) (x : BitVec 32) (lr : BitVec 64) :
    (s.writeVReg32 v x).writeReg64 .lr lr = (s.writeReg64 .lr lr).writeVReg32 v x := rfl

private theorem orFpsr_writeReg64_lr (s : State) (f : BitVec 32) (lr : BitVec 64) :
    (s.orFpsr f).writeReg64 .lr lr = (s.writeReg64 .lr lr).orFpsr f := rfl

local macro "lr_close" : tactic =>
  `(tactic| repeat (any_goals first
    | rfl
    | apply ite_state_lr
    | (apply option_match_state_lr; intro _)
    | exact applySimdResult_writeReg64_lr _ _ _ _
    | exact applySimdSatResult_writeReg64_lr _ _ _ _ _))

/-! ## 3. Main Parametricity Theorems -/

/-- Any non-`RET` instruction passing `noLrTouch` commutes with overwriting `X30`/`LR`. -/
theorem execInstPure_writeReg64_lr {inst : Instr} (hno : noLrTouch inst = true)
    (s : State) (lr : BitVec 64) :
    execInstPure inst (s.writeReg64 .lr lr) = (execInstPure inst s).writeReg64 .lr lr := by
  cases inst with
  | adr page rd off =>
    simp only [noLrTouch] at hno
    change ((s.writeReg64 .lr lr).writeReg64 rd _).advancePC =
      ((s.writeReg64 rd _).advancePC).writeReg64 .lr lr
    rw [writeReg64_writeReg64_lr hno]; rfl
  | addSubImm w op rd rn imm12 shift12 =>
    simp only [noLrTouch, Bool.and_eq_true] at hno
    simp only [execInstPure, execAddSubImm, readReg_writeReg64_lr w hno.2]
    rw [writeReg_writeReg64_lr w hno.1]
    cases (evalAddSub w op (s.readReg w rn) _ none).2 <;> rfl
  | logicalImm w op rd rn mask =>
    simp only [noLrTouch, Bool.and_eq_true] at hno
    simp only [execInstPure, execLogicalImm, readReg_writeReg64_lr w hno.2, lr_pstate]
    rw [writeReg_writeReg64_lr w hno.1]
    cases (evalLogical w op (s.readReg w rn) mask s.pstate).2 <;> rfl
  | moveWide w op rd imm16 hw =>
    simp only [noLrTouch] at hno
    simp only [execInstPure, execMoveWide, readReg_writeReg64_lr w hno]
    rw [writeReg_writeReg64_lr w hno]; rfl
  | bitfield w op rd rn immr imms =>
    simp only [noLrTouch, Bool.and_eq_true] at hno
    simp only [execInstPure, execBitfield, readReg_writeReg64_lr w hno.1,
      readReg_writeReg64_lr w hno.2]
    rw [writeReg_writeReg64_lr w hno.1]; rfl
  | extr w rd rn rm lsb =>
    simp only [noLrTouch, Bool.and_eq_true] at hno
    cases w
    · simp only [execInstPure, readReg32_writeReg64_lr hno.1.2, readReg32_writeReg64_lr hno.2,
        ]
      rw [writeReg_writeReg64_lr .W32 hno.1.1]; rfl
    · simp only [execInstPure, readReg64_writeReg64_lr hno.1.2, readReg64_writeReg64_lr hno.2]
      rw [writeReg_writeReg64_lr .W64 hno.1.1]; rfl
  | logicalShift w op rd rn rm shift amount =>
    simp only [noLrTouch, Bool.and_eq_true] at hno
    simp only [execInstPure, execLogicalShift, readReg_writeReg64_lr w hno.1.2,
      readReg_writeReg64_lr w hno.2, lr_pstate]
    rw [writeReg_writeReg64_lr w hno.1.1]
    cases (evalLogical w op _ _ s.pstate).2 <;> rfl
  | addSubShift w op rd rn rm shift amount =>
    simp only [noLrTouch, Bool.and_eq_true] at hno
    simp only [execInstPure, execAddSubShift, readReg_writeReg64_lr w hno.1.2,
      readReg_writeReg64_lr w hno.2]
    rw [writeReg_writeReg64_lr w hno.1.1]
    cases (evalAddSub w op _ _ none).2 <;> rfl
  | addSubExt w op rd rn rm ext amount =>
    simp only [noLrTouch, Bool.and_eq_true] at hno
    simp only [execInstPure, execAddSubExt, readReg_writeReg64_lr w hno.1.2,
      readReg64_writeReg64_lr hno.2]
    rw [writeReg_writeReg64_lr w hno.1.1]
    cases (evalAddSub w op _ _ none).2 <;> rfl
  | addSubCarry w op rd rn rm =>
    simp only [noLrTouch, Bool.and_eq_true] at hno
    simp only [execInstPure, execAddSubCarry, readReg_writeReg64_lr w hno.1.2,
      readReg_writeReg64_lr w hno.2, lr_pstate]
    rw [writeReg_writeReg64_lr w hno.1.1]
    cases (evalAddSub w op _ _ (some s.pstate.c)).2 <;> rfl
  | condCompareReg w isSub rn rm nzcv cond =>
    simp only [noLrTouch, Bool.and_eq_true] at hno
    simp only [execInstPure, execCondCompare, readReg_writeReg64_lr w hno.1,
      readReg_writeReg64_lr w hno.2, lr_pstate]
    apply ite_state_lr
    · cases (evalAddSub w (if isSub then .SUBS else .ADDS) (s.readReg w rn)
        (if false then 0#64 else s.readReg w rm)).2 <;> rfl
    · rfl
  | condCompareImm w isSub rn imm5 nzcv cond =>
    simp only [noLrTouch] at hno
    simp only [execInstPure, execCondCompare, readReg_writeReg64_lr w hno, lr_pstate,
      ↓reduceIte]
    apply ite_state_lr
    · cases (evalAddSub w (if isSub then .SUBS else .ADDS) (s.readReg w rn)
        (imm5.zeroExtend 64)).2 <;> rfl
    · rfl
  | condSelect w op rd rn rm cond =>
    simp only [noLrTouch, Bool.and_eq_true] at hno
    simp only [execInstPure, execCondSelect, readReg_writeReg64_lr w hno.1.2,
      readReg_writeReg64_lr w hno.2, lr_pstate]
    rw [writeReg_writeReg64_lr w hno.1.1]; rfl
  | dataProc1 w op rd rn =>
    simp only [noLrTouch, Bool.and_eq_true] at hno
    simp only [execInstPure, execDataProc1, readReg_writeReg64_lr w hno.2]
    rw [writeReg_writeReg64_lr w hno.1]; rfl
  | dataProc2 w op rd rn rm =>
    simp only [noLrTouch, Bool.and_eq_true] at hno
    simp only [execInstPure, execDataProc2, readReg_writeReg64_lr w hno.1.2,
      readReg_writeReg64_lr w hno.2]
    rw [writeReg_writeReg64_lr w hno.1.1]; rfl
  | dataProc3 w op rd rn rm ra =>
    simp only [noLrTouch, Bool.and_eq_true] at hno
    simp only [execInstPure, execDataProc3, readReg32_writeReg64_lr hno.1.1.2,
      readReg32_writeReg64_lr hno.1.2, readReg32_writeReg64_lr hno.2,
      readReg64_writeReg64_lr hno.1.1.2, readReg64_writeReg64_lr hno.1.2,
      readReg64_writeReg64_lr hno.2]
    rw [writeReg_writeReg64_lr w hno.1.1.1]; rfl
  | crc32 c sz rd rn rm =>
    simp only [noLrTouch, Bool.and_eq_true] at hno
    simp only [execInstPure, readReg32_writeReg64_lr hno.1.2, readReg64_writeReg64_lr hno.2]
    lr_close; rw [writeReg32_writeReg64_lr hno.1.1]; rfl
  | b off => rfl
  | bCond cond off =>
    unfold execInstPure; lr_close
  | cbz w isNz rt off =>
    simp only [noLrTouch] at hno
    simp only [execInstPure, readReg_writeReg64_lr w hno, lr_pc]; lr_close
  | tbz w isNz rt bit off =>
    simp only [noLrTouch] at hno
    simp only [execInstPure, readReg64_writeReg64_lr hno, lr_pc]; lr_close
  | nop | prfm _ _ => rfl
  | msrDitImm _ => unfold execInstPure; lr_close
  | hint _ => unfold execInstPure; lr_close
  | barrier _ _ =>
    unfold execInstPure; lr_close
  | sysReg isRead sysreg rt =>
    simp only [noLrTouch] at hno
    cases isRead with
    | true =>
      simp only [execInstPure, ↓reduceIte]
      repeat (any_goals first | rfl | apply ite_state_lr | (rw [writeReg64_writeReg64_lr hno]; rfl))
    | false =>
      simp only [execInstPure, Bool.false_eq_true, ↓reduceIte, readReg64_writeReg64_lr hno]
      lr_close
  | dcZva rt =>
    simp only [noLrTouch] at hno
    simp only [execInstPure, readReg64_writeReg64_lr hno, lr_untag, lr_mem]; lr_close
  | ldr w sz signed rt addr =>
    simp only [noLrTouch, Bool.and_eq_true] at hno
    simp only [execInstPure, execLdr, evalAddrMode_writeReg64_lr hno.2, lr_checkAddr, lr_untag,
      lr_mem]
    cases addr with
    | Offset _ _ | UnscaledOffset _ _ | RegOffset _ _ _ _ =>
      simp only [evalAddrMode]; lr_close; rw [writeReg_writeReg64_lr w hno.1]; rfl
    | PreIndex b _ | PostIndex b _ =>
      simp only [addrNoLr] at hno; simp only [evalAddrMode]
      lr_close; rw [writeReg64_writeReg64_lr hno.2, writeReg_writeReg64_lr w hno.1]; rfl
  | str sz rt addr =>
    simp only [noLrTouch, Bool.and_eq_true] at hno
    simp only [execInstPure, execStr, evalAddrMode_writeReg64_lr hno.2,
      readReg64_writeReg64_lr hno.1, lr_checkAddr, lr_untag, lr_mem]
    cases addr with
    | Offset _ _ | UnscaledOffset _ _ | RegOffset _ _ _ _ =>
      simp only [evalAddrMode]; lr_close
    | PreIndex b _ | PostIndex b _ =>
      simp only [addrNoLr] at hno; simp only [evalAddrMode]
      lr_close; rw [← storeMem_writeReg64_lr, writeReg64_writeReg64_lr hno.2]; rfl
  | ldp w signed rt1 rt2 addr =>
    simp only [noLrTouch, Bool.and_eq_true] at hno
    simp only [execInstPure, execLdp, evalAddrMode_writeReg64_lr hno.2, lr_checkAddr, lr_untag,
      lr_mem]
    cases addr with
    | Offset _ _ | UnscaledOffset _ _ | RegOffset _ _ _ _ =>
      simp only [evalAddrMode]
      lr_close; rw [writeReg_writeReg64_lr _ hno.1.1, writeReg_writeReg64_lr _ hno.1.2]; rfl
    | PreIndex b _ | PostIndex b _ =>
      simp only [addrNoLr] at hno; simp only [evalAddrMode]
      lr_close
      rw [writeReg64_writeReg64_lr hno.2, writeReg_writeReg64_lr _ hno.1.1,
          writeReg_writeReg64_lr _ hno.1.2]; rfl
  | stp w rt1 rt2 addr =>
    simp only [noLrTouch, Bool.and_eq_true] at hno
    simp only [execInstPure, execStp, evalAddrMode_writeReg64_lr hno.2,
      readReg64_writeReg64_lr hno.1.1, readReg64_writeReg64_lr hno.1.2, lr_checkAddr,
      lr_untag, lr_mem]
    cases addr with
    | Offset _ _ | UnscaledOffset _ _ | RegOffset _ _ _ _ =>
      simp only [evalAddrMode]; lr_close
    | PreIndex b _ | PostIndex b _ =>
      simp only [addrNoLr] at hno; simp only [evalAddrMode]
      lr_close; rw [← storeMem_writeReg64_lr, writeReg64_writeReg64_lr hno.2]; rfl
  | ldnp sz rn rt1 rt2 off =>
    simp only [noLrTouch, Bool.and_eq_true] at hno
    have ha : addrNoLr (.Offset rn off) = true := hno.1.1
    simp only [execInstPure, execLdp, evalAddrMode_writeReg64_lr ha, lr_checkAddr,
      lr_untag, lr_mem]
    simp only [evalAddrMode]
    lr_close; rw [writeReg_writeReg64_lr _ hno.1.2, writeReg_writeReg64_lr _ hno.2]; rfl
  | stnp sz rn rt1 rt2 off =>
    simp only [noLrTouch, Bool.and_eq_true] at hno
    have ha : addrNoLr (.Offset rn off) = true := hno.1.1
    simp only [execInstPure, execStp, evalAddrMode_writeReg64_lr ha,
      readReg64_writeReg64_lr hno.1.2, readReg64_writeReg64_lr hno.2, lr_checkAddr, lr_untag,
      lr_mem]
    simp only [evalAddrMode]; lr_close
  | ldrSimd sz vt addr =>
    simp only [noLrTouch] at hno
    simp only [execInstPure, evalAddrMode_writeReg64_lr hno, lr_checkAddr, lr_untag, lr_mem]
    cases addr with
    | Offset _ _ | UnscaledOffset _ _ | RegOffset _ _ _ _ =>
      simp only [evalAddrMode]; lr_close
    | PreIndex b _ | PostIndex b _ =>
      simp only [addrNoLr] at hno; simp only [evalAddrMode]
      lr_close; rw [writeReg64_writeReg64_lr hno]; rfl
  | strSimd sz vt addr =>
    simp only [noLrTouch] at hno
    simp only [execInstPure, evalAddrMode_writeReg64_lr hno, lr_checkAddr, lr_untag, lr_mem,
      lr_readVReg128]
    cases addr with
    | Offset _ _ | UnscaledOffset _ _ | RegOffset _ _ _ _ =>
      simp only [evalAddrMode]; lr_close
    | PreIndex b _ | PostIndex b _ =>
      simp only [addrNoLr] at hno; simp only [evalAddrMode]
      lr_close; rw [← storeMem_writeReg64_lr, writeReg64_writeReg64_lr hno]; rfl
  | ldpSimd sz vt1 vt2 addr =>
    simp only [noLrTouch] at hno
    simp only [execInstPure, evalAddrMode_writeReg64_lr hno, lr_checkAddr, lr_untag, lr_mem]
    cases addr with
    | Offset _ _ | UnscaledOffset _ _ | RegOffset _ _ _ _ =>
      simp only [evalAddrMode]; lr_close
    | PreIndex b _ | PostIndex b _ =>
      simp only [addrNoLr] at hno; simp only [evalAddrMode]
      lr_close; rw [writeReg64_writeReg64_lr hno]; rfl
  | stpSimd sz vt1 vt2 addr =>
    simp only [noLrTouch] at hno
    simp only [execInstPure, evalAddrMode_writeReg64_lr hno, lr_checkAddr, lr_untag, lr_mem,
      lr_readVReg128]
    cases addr with
    | Offset _ _ | UnscaledOffset _ _ | RegOffset _ _ _ _ =>
      simp only [evalAddrMode]; lr_close
    | PreIndex b _ | PostIndex b _ =>
      simp only [addrNoLr] at hno; simp only [evalAddrMode]
      lr_close; rw [← storeMem_writeReg64_lr, writeReg64_writeReg64_lr hno]; rfl
  | ldnpSimd sz vt1 vt2 rn off =>
    simp only [noLrTouch] at hno
    simp only [execInstPure, readReg64_writeReg64_lr hno, lr_checkReg, lr_untag, lr_mem]
    lr_close
  | stnpSimd sz vt1 vt2 rn off =>
    simp only [noLrTouch] at hno
    simp only [execInstPure, readReg64_writeReg64_lr hno, lr_checkReg, lr_untag, lr_mem,
      lr_readVReg128]
    lr_close
  | fmovGprVec sf ftype rmode opcode rn rd =>
    simp only [noLrTouch, Bool.and_eq_true] at hno
    simp only [execInstPure, readReg32_writeReg64_lr hno.1, readReg64_writeReg64_lr hno.1,
      lr_readVReg32, lr_readVReg64, lr_readVReg128]
    repeat (any_goals first
      | rfl
      | apply ite_state_lr
      | (rw [writeReg32_writeReg64_lr hno.2]; rfl)
      | (rw [writeReg64_writeReg64_lr hno.2]; rfl))
  | simdInsDup q op imm5 imm4 rn rd =>
    simp only [noLrTouch, Bool.and_eq_true] at hno
    simp only [execInstPure, readReg64_writeReg64_lr hno.1]
    repeat (any_goals first
      | rfl
      | apply ite_state_lr
      | (rw [writeReg_writeReg64_lr _ hno.2]; rfl))
  | simdImmShift q op immh immb opc rn rd =>
    unfold execInstPure; lr_close
    all_goals (simp only [lr_readVReg128]; exact applySimdResult_writeReg64_lr s rd _ lr)
  | simdThreeSame q u size rm opc rn rd =>
    unfold execInstPure
    cases (opc == 0b00011#5) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]; lr_close
      all_goals (simp only [lr_readVReg128]; exact applySimdSatResult_writeReg64_lr s rd _ _ lr)
    | true =>
      simp only [↓reduceIte]
      have hsz := (by decide : ∀ x : BitVec 2, x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2) size
      cases u <;> rcases hsz with rfl | rfl | rfl | rfl <;>
        (first | rfl | (simp only [lr_readVReg128]; exact applySimdSatResult_writeReg64_lr s rd _ _ lr))
  | simdTwoRegMisc q u size opc rn rd =>
    unfold execInstPure; lr_close
    all_goals (dsimp only; simp only [lr_readVReg128]; exact applySimdSatResult_writeReg64_lr s rd _ _ lr)
  | simdAcrossLanes q u size opc rn rd =>
    unfold execInstPure; lr_close
  | simdPermute q size rm opc rn rd =>
    unfold execInstPure; lr_close
  | simdExt q rm imm4 rn rd =>
    unfold execInstPure; lr_close
  | simdAddpScalar _ _ | simdShlScalar _ _ _ => rfl
  | simdPmull _ _ _ _ _ | aes _ _ _
  | cryptoSha512Reg2 _ _ | cryptoSha512Reg3 _ _ _ _ | cryptoSha3FourReg _ _ _ _ _
  | cryptoXar _ _ _ _ => unfold execInstPure; lr_close
  | simdDupScalar _ _ _ | simdThreeDiff _ _ _ _ _ _ _ =>
    unfold execInstPure; lr_close
  | cryptoSha2Reg _ _ rd | cryptoSha3Reg _ _ _ rd =>
    unfold execInstPure; lr_close
    all_goals exact applySimdResult_writeReg64_lr s rd _ lr
  | _ => cases hno

/-- Executing `RET .lr` on `s.writeReg64 .lr lr` jumps to `lr` and preserves all other fields. -/
theorem execInstPure_ret_lr (s : State) (lr : BitVec 64) :
    execInstPure (.ret .lr) (s.writeReg64 .lr lr) = (s.setPC lr).writeReg64 .lr lr := by
  simp [execInstPure, CpuState.readReg64, CpuState.writeReg64, CpuState.setPC,
    RegFile.read, RegFile.write]

end ProofLib.Arm64.CT

end
