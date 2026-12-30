/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2.Unwind
public import ProofLib.Arm64.V4.Arm64Abi
public import ProofLib.Arm64.V4.Arm64AtomTypes
public import ProofLib.Arm64.V4.Arm64Rules
public import ProofLib.Arm64.V4.Arm64RulesMemExt
public import ProofLib.Arm64.V4.Arm64StackProbe
public import ProofLib.Arm64.Core.Lo12Reloc
public import ProofLib.Arm64.Core.ObjUnit
public import ProofLib.Arm64.V4.Arm64AtomBridge.Checkers
public import ProofLib.Arm64.V4.Arm64AtomBridge.StepBase

import ProofLib.Arm64.BV.Decode
import ProofLib.Core.V4.L1.Prologue
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Arm64.Effects.Hoare
import ProofLib.Core.IPM.Dsl
import ProofLib.Arm64.Logic.World
import ProofLib.Arm64.Sep.Tactics

/-!
# `Arm64AtomBridge.StepJumpTable`

Internal step soundness lemmas for fused jump tables.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V4

open _root_.Arm64
open ProofLib.V4
open ProofLib.V4.L1
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open AtomSep.Effects
open AtomSep.IPM

private theorem arm64GprLoc?_to_regOrSp {rn : Reg} {rnLoc : Arm64Loc}
    (hGpr : arm64GprLoc? rn = some rnLoc) :
    rn ≠ .xzr ∧ rn ≠ .sp ∧ arm64RegOrSpLoc? rn = some rnLoc := by
  cases rn with
  | sp | xzr => simp [arm64GprLoc?] at hGpr
  | gpr idx =>
      simp only [arm64GprLoc?] at hGpr
      split at hGpr
      · rename_i hlt; cases hGpr
        refine ⟨(fun h => by cases h), (fun h => by cases h), ?_⟩
        simp [arm64RegOrSpLoc?, hlt]
      · cases hGpr

private theorem reg_eq_of_beq {a b : Reg} (h : (a == b) = true) : a = b := by
  cases a with
  | gpr x =>
    cases b with
    | gpr y =>
      have hxy : (x == y) = true := h
      exact congrArg Reg.gpr (eq_of_beq hxy)
    | sp | xzr => cases h
  | sp => cases b <;> first | rfl | cases h
  | xzr => cases b <;> first | rfl | cases h

private theorem checkJumpTableArms_getElem? (mcfg0 : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (postLocMap : LocMap Arm64Loc) (st : Arm64StepState)
    (anchorOff : BitVec 64) (shiftAmt : Nat) (entrySigned : Bool) :
    ∀ (es : List (BitVec 16)) (bs : List BlockId) (arms : List (BlockId × List VarId)),
      checkJumpTableArms mcfg0 entryLocs blkSpOff blkSaved blkRetState postLocMap st
        anchorOff shiftAmt entrySigned es bs arms = true →
      ∀ (idx : Nat) (tgt : BlockId) (argVars : List VarId),
        arms[idx]? = some (tgt, argVars) →
        ∃ e : BitVec 16,
          es[idx]? = some e ∧
          bs[idx]? = some tgt ∧
          checkBranchTarget mcfg0 entryLocs blkSpOff blkSaved blkRetState
            postLocMap st (anchorOff + jtEntryDisp entrySigned e shiftAmt) tgt argVars = true
  | [], [], [], _, _, _, _, hArm => by simp at hArm
  | e :: es, b :: bs, (t, a) :: arms, hChk, 0, tgt, argVars, hArm => by
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hArm
      rcases hArm with ⟨rfl, rfl⟩
      simp only [checkJumpTableArms, Bool.and_eq_true, beq_iff_eq] at hChk
      rcases hChk with ⟨⟨hEqB, hBr⟩, _⟩
      exact ⟨e, rfl, by rw [← hEqB]; rfl, hBr⟩
  | _ :: es, _ :: bs, _ :: arms, hChk, idx + 1, tgt, argVars, hArm => by
      simp only [List.getElem?_cons_succ] at hArm
      simp only [checkJumpTableArms, Bool.and_eq_true] at hChk
      exact checkJumpTableArms_getElem? mcfg0 entryLocs blkSpOff blkSaved blkRetState
        postLocMap st anchorOff shiftAmt entrySigned es bs arms hChk.2 idx tgt argVars hArm
  | [], _ :: _, _, h, _, _, _, _ | [], _, _ :: _, h, _, _, _, _
  | _ :: _, [], _, h, _, _, _, _ | _ :: _, _ :: _, [], h, _, _, _, _ => by
      simp [checkJumpTableArms] at h

private theorem matchJumpTableLoad?_sound {insn : _root_.Arm64.Instr}
    {k : JumpTableLoadKind} {rtOff baseTbl idxReg : Reg} {extIdx : ExtendType}
    (h : matchJumpTableLoad? insn = some (k, rtOff, baseTbl, idxReg, extIdx)) :
    insn = k.instr rtOff baseTbl idxReg extIdx ∧
    (extIdx = .UXTW ∨ extIdx = .UXTX) := by
  unfold matchJumpTableLoad? at h
  split at h
  · split at h
    · rename_i hExt
      cases h
      exact ⟨rfl, by cases extIdx with | UXTW => exact Or.inl rfl | UXTX => exact Or.inr rfl | _ => cases hExt⟩
    · cases h
  · split at h
    · rename_i hExt
      cases h
      exact ⟨rfl, by cases extIdx with | UXTW => exact Or.inl rfl | UXTX => exact Or.inr rfl | _ => cases hExt⟩
    · cases h
  · split at h
    · rename_i hExt
      cases h
      exact ⟨rfl, by cases extIdx with | UXTW => exact Or.inl rfl | UXTX => exact Or.inr rfl | _ => cases hExt⟩
    · cases h
  · cases h

private theorem matchJumpTableMid?_sound {i2 i3 : _root_.Arm64.Instr}
    {adrFirst : Bool} {k : JumpTableLoadKind} {rtOff baseTbl idxReg : Reg}
    {extIdx : ExtendType} {xAnchor : Reg} {adrImm : BitVec 64}
    (h : matchJumpTableMid? i2 i3 =
      some (adrFirst, k, rtOff, baseTbl, idxReg, extIdx, xAnchor, adrImm)) :
    (extIdx = .UXTW ∨ extIdx = .UXTX) ∧
    ((adrFirst = false ∧ i2 = k.instr rtOff baseTbl idxReg extIdx ∧ i3 = .adr false xAnchor adrImm) ∨
     (adrFirst = true ∧ i2 = .adr false xAnchor adrImm ∧ i3 = k.instr rtOff baseTbl idxReg extIdx)) := by
  unfold matchJumpTableMid? at h
  split at h
  · split at h
    · rename_i hL3
      cases h
      rcases matchJumpTableLoad?_sound hL3 with ⟨hi3, hExt⟩
      exact ⟨hExt, Or.inr ⟨rfl, rfl, hi3⟩⟩
    · cases h
  · split at h
    · rename_i hL2
      cases h
      rcases matchJumpTableLoad?_sound hL2 with ⟨hi2, hExt⟩
      exact ⟨hExt, Or.inl ⟨rfl, hi2, rfl⟩⟩
    · cases h
  · cases h

private theorem bv16_signExtend64_truncate32 (e : BitVec 16) :
    (e.signExtend 64).truncate 32 = e.signExtend 32 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_eq_getElem (by omega : i < 64),
    BitVec.getElem_signExtend]

private theorem bv16_signExtend32_signExtend64 (e : BitVec 16) :
    (e.signExtend 32).signExtend 64 = e.signExtend 64 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have hMsb : (e.signExtend 32).msb = e.msb := by
    rw [BitVec.msb_eq_getLsbD_last]
    simp [BitVec.getElem_signExtend]
  simp only [BitVec.getElem_signExtend, hMsb]
  by_cases h16 : i < 16
  · have h32 : i < 32 := by omega
    simp [h16, h32]
  · by_cases h32 : i < 32 <;> simp [h16, h32]

private theorem jumpTableLoad_writeReg (k : JumpTableLoadKind) (rb : MachineRegs) (rt : Reg)
    (entry : BitVec 16) :
    rb.writeReg k.width rt (decodeMemSizedPure .H16 k.signed (AsmCore.leBytes16 entry) 0) =
      rb.writeReg64 rt (k.loadVal entry) := by
  have hW16 : AsmCore.word16OfBytesLE (AsmCore.leBytes16 entry) 0 = entry :=
    AtomSep.Pure.word16OfBytesLE_leBytes16 entry
  cases k with
  | ldrh32 =>
      simp only [JumpTableLoadKind.width, JumpTableLoadKind.signed, JumpTableLoadKind.loadVal,
        MachineRegs.writeReg, decodeMemSizedPure, hW16, Bool.false_eq_true, ↓reduceIte]
      apply congrArg (rb.writeReg64 rt)
      apply BitVec.eq_of_toNat_eq; simp
  | ldrsh64 =>
      simp only [JumpTableLoadKind.width, JumpTableLoadKind.signed, JumpTableLoadKind.loadVal,
        MachineRegs.writeReg, decodeMemSizedPure, hW16, ↓reduceIte]
  | ldrsh32 =>
      simp only [JumpTableLoadKind.width, JumpTableLoadKind.signed, JumpTableLoadKind.loadVal,
        MachineRegs.writeReg, decodeMemSizedPure, hW16, ↓reduceIte]
      rw [bv16_signExtend64_truncate32]

private theorem matchJumpTableAdd?_ne_svc {loadKind : JumpTableLoadKind} {insn : _root_.Arm64.Instr}
    {res : Reg × Reg × Reg × Nat × Bool}
    (h : matchJumpTableAdd? loadKind insn = some res) :
    insn ≠ .system false 0#16 := by
  intro hEq; subst hEq; cases loadKind <;> simp [matchJumpTableAdd?] at h

private theorem matchJumpTableAdd?_cpu
    {loadKind : JumpTableLoadKind} {insn : _root_.Arm64.Instr} {res}
    (h : matchJumpTableAdd? loadKind insn = some res) :
    AtomSep.instrSupportedBy .baseline insn = true := by
  cases loadKind <;> cases insn <;> simp [matchJumpTableAdd?] at h <;> rfl

private theorem matchJumpTableAdd?_eval
    {loadKind : JumpTableLoadKind} {insn : _root_.Arm64.Instr}
    {xTgt rnAdd rmAdd : Reg} {shiftAmt : Nat} {entrySigned : Bool}
    (hMatch : matchJumpTableAdd? loadKind insn = some (xTgt, rnAdd, rmAdd, shiftAmt, entrySigned))
    (pc : BitVec 64) (rb : MachineRegs) (ancVal : BitVec 64) (entry : BitVec 16)
    (hAnc : rb.readReg64 rnAdd = ancVal)
    (hOff : rb.readReg64 rmAdd = loadKind.loadVal entry) :
    evalPureInstr? pc insn rb =
      some (pc + 4#64, rb.writeReg64 xTgt (ancVal + jtEntryDisp entrySigned entry shiftAmt)) ∧
    AtomSep.Effects.isZeroMemNoSvc insn = true ∧
    (∀ st0 : _root_.Arm64.State, (execInstPure insn st0).dit = st0.dit) := by
  have hZE64_tr16 : (entry.zeroExtend 64).truncate 16 = entry := by
    apply BitVec.eq_of_toNat_eq; simp
  have hZE64_tr32_ze64 : ((entry.zeroExtend 64).truncate 32).zeroExtend 64 = entry.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq; simp
  have hSE64_tr16 : (entry.signExtend 64).truncate 16 = entry := by
    apply BitVec.eq_of_getElem_eq; intro i hi
    simp only [BitVec.getElem_setWidth, BitVec.getLsbD_eq_getElem (by omega : i < 64),
      BitVec.getElem_signExtend, hi, ↓reduceDIte]
  have hSE32_ze64_tr16 : ((entry.signExtend 32).zeroExtend 64).truncate 16 = entry := by
    apply BitVec.eq_of_getElem_eq; intro i hi
    simp [BitVec.getElem_signExtend, hi, (by omega : i < 32)]
  have hSE32_ze64_tr32 : ((entry.signExtend 32).zeroExtend 64).truncate 32 = entry.signExtend 32 := by
    apply BitVec.eq_of_toNat_eq; simp
  have hExtStep : ∀ (rd rn rm : Reg) (ext : ExtendType) (amt : Nat) (sgn : Bool),
      rb.readReg64 rn = ancVal →
      _root_.Arm64.extendVal .W64 (rb.readReg64 rm) ext amt = jtEntryDisp sgn entry amt →
      evalPureInstr? pc (.addSubExt .W64 .ADD rd rn rm ext amt) rb =
        some (pc + 4#64, rb.writeReg64 rd (ancVal + jtEntryDisp sgn entry amt)) ∧
      AtomSep.Effects.isZeroMemNoSvc (.addSubExt .W64 .ADD rd rn rm ext amt) = true ∧
      (∀ st0 : _root_.Arm64.State, (execInstPure (.addSubExt .W64 .ADD rd rn rm ext amt) st0).dit = st0.dit) := by
    intro rd rn rm ext amt sgn hR hE
    refine ⟨?_, rfl, fun _ => rfl⟩
    change some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rn + _root_.Arm64.extendVal .W64 (rb.readReg64 rm) ext amt)) = _
    rw [hR, hE]
  have hShiftStep : ∀ (rd rn rm : Reg) (amt : Nat) (sgn : Bool),
      amt < 64 →
      rb.readReg64 rn = ancVal →
      rb.readReg64 rm = (if sgn then entry.signExtend 64 else entry.zeroExtend 64) →
      evalPureInstr? pc (.addSubShift .W64 .ADD rd rn rm .LSL amt) rb =
        some (pc + 4#64, rb.writeReg64 rd (ancVal + jtEntryDisp sgn entry amt)) ∧
      AtomSep.Effects.isZeroMemNoSvc (.addSubShift .W64 .ADD rd rn rm .LSL amt) = true ∧
      (∀ st0 : _root_.Arm64.State, (execInstPure (.addSubShift .W64 .ADD rd rn rm .LSL amt) st0).dit = st0.dit) := by
    intro rd rn rm amt sgn hLt hR hM
    refine ⟨?_, rfl, fun _ => rfl⟩
    change some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rn + (rb.readReg64 rm <<< (amt % 64)))) = _
    rw [hR, hM, Nat.mod_eq_of_lt hLt]; rfl
  unfold matchJumpTableAdd? at hMatch
  split at hMatch
  · -- ldrh32, addSubExt .SXTH
    split at hMatch
    · cases hMatch
      exact hExtStep _ _ _ .SXTH _ true hAnc (by
        rw [hOff]; simp only [JumpTableLoadKind.loadVal, _root_.Arm64.extendVal, jtEntryDisp, ↓reduceIte, hZE64_tr16])
    · cases hMatch
  · -- ldrh32, addSubShift .LSL
    split at hMatch
    · rename_i hLt; cases hMatch
      exact hShiftStep _ _ _ _ false (of_decide_eq_true hLt) hAnc hOff
    · cases hMatch
  · -- ldrh32, addSubExt .UXTH
    split at hMatch
    · cases hMatch
      exact hExtStep _ _ _ .UXTH _ false hAnc (by
        rw [hOff]; simp only [JumpTableLoadKind.loadVal, _root_.Arm64.extendVal, jtEntryDisp, Bool.false_eq_true, ↓reduceIte, hZE64_tr16])
    · cases hMatch
  · -- ldrh32, addSubExt .UXTW
    split at hMatch
    · cases hMatch
      exact hExtStep _ _ _ .UXTW _ false hAnc (by
        rw [hOff]; simp only [JumpTableLoadKind.loadVal, _root_.Arm64.extendVal, jtEntryDisp, Bool.false_eq_true, ↓reduceIte, hZE64_tr32_ze64])
    · cases hMatch
  · -- ldrh32, addSubExt .UXTX
    split at hMatch
    · cases hMatch
      exact hExtStep _ _ _ .UXTX _ false hAnc (by rw [hOff]; rfl)
    · cases hMatch
  · -- ldrsh64, addSubShift .LSL
    split at hMatch
    · rename_i hLt; cases hMatch
      exact hShiftStep _ _ _ _ true (of_decide_eq_true hLt) hAnc hOff
    · cases hMatch
  · -- ldrsh64, addSubExt .SXTH
    split at hMatch
    · cases hMatch
      exact hExtStep _ _ _ .SXTH _ true hAnc (by
        rw [hOff]; simp only [JumpTableLoadKind.loadVal, _root_.Arm64.extendVal, jtEntryDisp, ↓reduceIte, hSE64_tr16])
    · cases hMatch
  · -- ldrsh64, addSubExt .SXTW
    split at hMatch
    · cases hMatch
      exact hExtStep _ _ _ .SXTW _ true hAnc (by
        rw [hOff]; simp only [JumpTableLoadKind.loadVal, _root_.Arm64.extendVal, jtEntryDisp, ↓reduceIte,
          bv16_signExtend64_truncate32, bv16_signExtend32_signExtend64])
    · cases hMatch
  · -- ldrsh64, addSubExt .SXTX
    split at hMatch
    · cases hMatch
      exact hExtStep _ _ _ .SXTX _ true hAnc (by rw [hOff]; rfl)
    · cases hMatch
  · -- ldrsh32, addSubExt .SXTH
    split at hMatch
    · cases hMatch
      exact hExtStep _ _ _ .SXTH _ true hAnc (by
        rw [hOff]; simp only [JumpTableLoadKind.loadVal, _root_.Arm64.extendVal, jtEntryDisp, ↓reduceIte, hSE32_ze64_tr16])
    · cases hMatch
  · -- ldrsh32, addSubExt .SXTW
    split at hMatch
    · cases hMatch
      exact hExtStep _ _ _ .SXTW _ true hAnc (by
        rw [hOff]; simp only [JumpTableLoadKind.loadVal, _root_.Arm64.extendVal, jtEntryDisp, ↓reduceIte,
          hSE32_ze64_tr32, bv16_signExtend32_signExtend64])
    · cases hMatch
  · cases hMatch

private theorem flatMap_leBytes16_length (es : List (BitVec 16)) :
    (es.flatMap AsmCore.leBytes16).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        AtomSep.Pure.leBytes16_length, ih]
      omega

private theorem ptsTo_jumpTable_entry {base : BitVec 64} {es : List (BitVec 16)} {idx : Nat}
    {e : BitVec 16} (hGet : es[idx]? = some e) (hBound : es.length < 2 ^ 30) :
    ptsTo base .discarded (es.flatMap AsmCore.leBytes16) ⊢
      ptsTo (base + BitVec.ofNat 64 (2 * idx)) .discarded (AsmCore.leBytes16 e) := by
  have hLt : idx < es.length :=
    Nat.lt_of_not_ge fun hGe => by
      rw [List.getElem?_eq_none hGe] at hGet; cases hGet
  have hSplitList : es = es.take idx ++ [e] ++ es.drop (idx + 1) := by
    have h1 := (List.take_append_drop idx es).symm
    have h2 : es.drop idx = e :: es.drop (idx + 1) := by
      rw [List.drop_eq_getElem_cons hLt]
      have hElem : es[idx]'hLt = e := by
        have := List.getElem?_eq_getElem hLt; rw [hGet] at this; exact Option.some.inj this.symm
      rw [hElem]
    rw [h2] at h1; simpa [List.append_assoc] using h1
  have hFlat : es.flatMap AsmCore.leBytes16 =
      (es.take idx).flatMap AsmCore.leBytes16 ++
      AsmCore.leBytes16 e ++
      (es.drop (idx + 1)).flatMap AsmCore.leBytes16 := by
    have hF := congrArg (List.flatMap AsmCore.leBytes16) hSplitList
    simpa [List.flatMap_append] using hF
  have hLen1 : ((es.take idx).flatMap AsmCore.leBytes16).length = 2 * idx := by
    rw [flatMap_leBytes16_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hLt)]
  have hLen2 : (AsmCore.leBytes16 e).length = 2 := AtomSep.Pure.leBytes16_length e
  have hLen3 : ((es.drop (idx + 1)).flatMap AsmCore.leBytes16).length = 2 * (es.length - (idx + 1)) := by
    rw [flatMap_leBytes16_length, List.length_drop]
  have hTot : ((es.take idx).flatMap AsmCore.leBytes16).length +
      (AsmCore.leBytes16 e).length +
      ((es.drop (idx + 1)).flatMap AsmCore.leBytes16).length ≤ 2 ^ 64 := by
    rw [hLen1, hLen2, hLen3]; omega
  rw [hFlat, ptsTo_split3 hTot, hLen1]
  exact Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)

private theorem jumpTableMidAliasOk_sound {adrFirst : Bool} {xTbl baseTbl idxReg rtOff xAnchor : Reg}
    (h : jumpTableMidAliasOk adrFirst xTbl baseTbl idxReg rtOff xAnchor = true) :
    baseTbl = xTbl ∧ idxReg ≠ xTbl ∧ xAnchor ≠ rtOff ∧
    (adrFirst = true → xAnchor ≠ xTbl ∧ xAnchor ≠ idxReg) := by
  have hRegBneSelf : ∀ r : Reg, (r != r) = false := fun r => by
    cases r with
    | sp => rfl
    | xzr => rfl
    | gpr idx => change (!(idx == idx)) = false; simp
  have hNeOfBne : ∀ {a b : Reg}, (a != b) = true → a ≠ b := fun hBne hEq => by
    rw [hEq, hRegBneSelf] at hBne; cases hBne
  cases adrFirst with
  | false =>
      simp only [jumpTableMidAliasOk, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      rcases h with ⟨⟨hBase, hIdxNe⟩, hAncNe⟩
      exact ⟨reg_eq_of_beq hBase, hNeOfBne hIdxNe, hNeOfBne hAncNe, fun hc => by cases hc⟩
  | true =>
      simp only [jumpTableMidAliasOk, ↓reduceIte, Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨⟨hAncNeTbl, hAncNeIdx⟩, hBase⟩, hIdxNe⟩, hOffNeAnc⟩
      exact ⟨reg_eq_of_beq hBase, hNeOfBne hIdxNe, Ne.symm (hNeOfBne hOffNeAnc),
        fun _ => ⟨hNeOfBne hAncNeTbl, hNeOfBne hAncNeIdx⟩⟩

public section

theorem checkArm64AtomJumpTable_step
    {useTpidr exactPres : Bool}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {hints : Arm64AtomHints} {fn : V4Fn}
    {off : Nat} {st : Arm64StepState} {scrut : VarId} {arms : List (BlockId × List VarId)}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {rb0 : MachineRegs} {cap : Nat}
    {ab : AllocaId → BitVec 64} {fs : FrameState Arm64Loc}
    {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp}
    {freeSlots : List Int} {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {cont : BitVec 64 → SepProp}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hCompat : FsCompatOpt exactPres rb0 ab fs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16))
    (hChk : checkArm64AtomJumpTable atom cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
      off st (.switch scrut arms none) = true)
    (hTermFs : checkTermFreeSlots hints.blocks
      (frameChunksInitSlots hints.frameBaseOff hints.chunks)
      freeSlots (.switch scrut arms none) = true)
    (hJump : ∀ (tgt : BlockId) (tgtArgs : List Val) (bh : Arm64AtomBlockHint)
        (tr' : List (AsmCore.Effect RegWidth)) (s' : _root_.Arm64.State),
      tgt ∈ termTargets (.switch scrut arms none) →
      hints.blocks[tgt]? = some bh →
      FsCompatOpt exactPres rb0 ab fs →
      (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset bh.spOff)
          bh.entryLocs bh.saved bh.retState tgtArgs.reverse tr' s' ∗
        (StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
          frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks) ∗
        freeSlotsRes rb0.sp bh.freeSlots ∗
        jump tgt tgtArgs) ⊢
      WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 bh.off) cont) :
    (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      (StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
        frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks) ∗
      freeSlotsRes rb0.sp freeSlots ∗
      wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.switch scrut arms none) env) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let base := pl.atomAddr atom.id
  let pc := base + BitVec.ofNat 64 off
  let entryLocs : BlockId → LocMap Arm64Loc := fun b =>
    (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD []
  let blkSpOff : BlockId → Int := fun b =>
    (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0
  let blkSaved : BlockId → PreservedMap Arm64Loc := fun b =>
    (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD []
  let blkRetState : BlockId → SavedLocState := fun b =>
    (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg
  simp only [wpTerm, arm64V4Arch_emitLeak_erased, v4_sepConj, v4_pure, emp_sepConj]
  let idx := (envGet env scrut).asNat
  cases hArm : arms[idx]? with
  | none =>
      simp only []
      exact Entails.trans (Q := ⌜False⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left False.elim)
  | some armPair =>
    rcases armPair with ⟨tgtBlk, armArgs⟩
    simp only []
    unfold checkArm64AtomJumpTable at hChk
    cases hJt : hints.jumpTablesExt.find? (fun jt => jt.off == off) with
    | none => simp only [hJt] at hChk; cases hChk
    | some d =>
      simp only [hJt] at hChk
      cases hPair : relaxableAdrpAddAt atom off with
      | none => simp only [hPair] at hChk; cases hChk
      | some p =>
        rcases p with ⟨tblRdBits, r1⟩
        simp only [hPair] at hChk
        cases hDr : hints.dataRefs.find? (fun dr =>
            (dr.sym == d.tblSym) && (dr.symAddend == d.tblAddend) &&
            (dr.target == r1.target) && (dr.addend == r1.addend)) with
        | none => simp only [hDr] at hChk; cases hChk
        | some dr =>
          simp only [hDr] at hChk
          by_cases hBounds : off % 4 = 0 ∧ off + 24 ≤ atom.bytes.length
          · have hBT : decide (off % 4 = 0 ∧ off + 24 ≤ atom.bytes.length) = true := decide_eq_true hBounds
            simp only [hBT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
            cases hR8 : relocSiteAt atom.relocs (off + 8) with
            | some _ => simp only [hR8, Option.isSome_some, Bool.true_or, ↓reduceIte] at hChk; cases hChk
            | none =>
              cases hR12 : relocSiteAt atom.relocs (off + 12) with
              | some _ => simp only [hR8, hR12, Option.isSome_none, Option.isSome_some, Bool.false_or, Bool.true_or, ↓reduceIte] at hChk; cases hChk
              | none =>
                cases hR16 : relocSiteAt atom.relocs (off + 16) with
                | some _ => simp only [hR8, hR12, hR16, Option.isSome_none, Option.isSome_some, Bool.false_or, Bool.true_or, ↓reduceIte] at hChk; cases hChk
                | none =>
                  cases hR20 : relocSiteAt atom.relocs (off + 20) with
                  | some _ => simp only [hR8, hR12, hR16, hR20, Option.isSome_none, Option.isSome_some, Bool.false_or, ↓reduceIte] at hChk; cases hChk
                  | none =>
                    simp only [hR8, hR12, hR16, hR20, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hChk
                    let xTbl := Reg.fromZRBits (tblRdBits.setWidth 5)
                    unfold checkArm64AtomJumpTableTail at hChk
                    cases hDec2 : _root_.Arm64.decode (word32OfBytesLE atom.bytes (off + 8)) with
                    | none => simp only [hDec2] at hChk; cases hChk
                    | some i2 =>
                    cases hDec3 : _root_.Arm64.decode (word32OfBytesLE atom.bytes (off + 12)) with
                    | none => simp only [hDec2, hDec3] at hChk; cases hChk
                    | some i3 =>
                    cases hDec4 : _root_.Arm64.decode (word32OfBytesLE atom.bytes (off + 16)) with
                    | none => simp only [hDec2, hDec3, hDec4] at hChk; cases hChk
                    | some i4 =>
                    cases hDec5 : _root_.Arm64.decode (word32OfBytesLE atom.bytes (off + 20)) with
                    | none => simp only [hDec2, hDec3, hDec4, hDec5] at hChk; cases hChk
                    | some i5 =>
                    have hBr5 : ∃ brRn, i5 = .br brRn := by
                      cases i5 with
                      | br brRn => exact ⟨brRn, rfl⟩
                      | _ => simp only [hDec2, hDec3, hDec4, hDec5] at hChk; cases hChk
                    rcases hBr5 with ⟨brRn, rfl⟩
                    simp only [hDec2, hDec3, hDec4, hDec5] at hChk
                    cases hMidMatch : matchJumpTableMid? i2 i3 with
                    | none => simp only [hMidMatch] at hChk; cases hChk
                    | some midRes =>
                    rcases midRes with ⟨adrFirst, loadKind, rtOff, baseTbl, idxReg, extIdx, xAnchor, adrImm⟩
                    simp only [hMidMatch] at hChk
                    cases hAddMatch : matchJumpTableAdd? loadKind i4 with
                    | none => simp only [hAddMatch] at hChk; cases hChk
                    | some addRes =>
                    rcases addRes with ⟨xTgt, rnAdd, rmAdd, shiftAmt, entrySigned⟩
                    simp only [hAddMatch] at hChk
                    cases hGprTbl : arm64GprLoc? xTbl with
                    | none => simp only [xTbl, hGprTbl] at hChk; cases hChk
                    | some tblLoc =>
                    cases hGprIdx : arm64GprLoc? idxReg with
                    | none => simp only [xTbl, hGprTbl, hGprIdx] at hChk; cases hChk
                    | some idxLoc =>
                    cases hGprOff : arm64GprLoc? rtOff with
                    | none => simp only [xTbl, hGprTbl, hGprIdx, hGprOff] at hChk; cases hChk
                    | some offLoc =>
                    cases hGprAnc : arm64GprLoc? xAnchor with
                    | none => simp only [xTbl, hGprTbl, hGprIdx, hGprOff, hGprAnc] at hChk; cases hChk
                    | some anchorLoc =>
                    cases hGprTgt : arm64GprLoc? xTgt with
                    | none => simp only [xTbl, hGprTbl, hGprIdx, hGprOff, hGprAnc, hGprTgt] at hChk; cases hChk
                    | some tgtLoc =>
                                                    simp only [xTbl, hGprTbl, hGprIdx, hGprOff, hGprAnc, hGprTgt,
                                                      Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hChk
                                                    rcases hChk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hAlias, hRnAddEq0⟩, hRmAddEq0⟩, hBrRnEq0⟩,
                                                      hLenLt⟩, hIdxLu⟩, hClobTbl⟩, hClobOff⟩, hClobAnc⟩, hClobTgt⟩, hArmsChk⟩
                                                    rcases matchJumpTableMid?_sound hMidMatch with ⟨hExtOk, hMidShape⟩
                                                    rcases jumpTableMidAliasOk_sound hAlias with
                                                      ⟨hBaseEq, hIdxNeTbl, hAncNeOff, hAdrFirstAlias⟩
                                                    have hRnAddEq : rnAdd = xAnchor := reg_eq_of_beq hRnAddEq0
                                                    have hRmAddEq : rmAdd = rtOff := reg_eq_of_beq hRmAddEq0
                                                    have hBrRnEq : brRn = xTgt := reg_eq_of_beq hBrRnEq0
                                                    subst baseTbl; subst rnAdd; subst rmAdd; subst brRn
                                                    let clobLocs := [tblLoc, offLoc, anchorLoc, tgtLoc]
                                                    let postLocMap := st.locMap.filter fun p =>
                                                      !(clobLocs.any fun cl => arm64LocEq p.1 cl)
                                                    let anchorOff := jumpTableAnchorOff off adrFirst adrImm
                                                    rcases checkJumpTableArms_getElem?
                                                      (mcfgOfBase 0#64 fn.entry hints.blocks) entryLocs blkSpOff
                                                      blkSaved blkRetState postLocMap st anchorOff shiftAmt entrySigned
                                                      d.entries d.arms arms hArmsChk idx tgtBlk armArgs hArm with
                                                      ⟨entry, hEntryGet, _hArmIdGet, hBrTgt0⟩
                                                    have hBrTgt := checkBranchTarget_shiftBase base fn.entry hints.blocks
                                                      entryLocs blkSpOff blkSaved blkRetState postLocMap st
                                                      (anchorOff + jtEntryDisp entrySigned entry shiftAmt) tgtBlk armArgs hBrTgt0
                                                    unfold checkBranchTarget at hBrTgt
                                                    rw [mcfgOfBase_getElem?] at hBrTgt
                                                    cases hBh : hints.blocks[tgtBlk]? with
                                                    | none => simp only [hBh, Option.map_none] at hBrTgt; cases hBrTgt
                                                    | some bh =>
                                                      simp only [hBh, Option.map_some, Bool.and_eq_true, beq_iff_eq,
                                                        decide_eq_true_eq] at hBrTgt
                                                      rcases hBrTgt with ⟨⟨⟨⟨hTgtPcEq, hSpOffEq⟩, hSavedEq⟩, hRetEq⟩, hTgtArgsChk⟩
                                                      have hSpOffBh : st.spOffset = bh.spOff := by simpa [blkSpOff, hBh] using hSpOffEq
                                                      have hSavedBh : st.savedMap = bh.saved :=
                                                        arm64SavedMapEq_sound' (by simpa [blkSaved, hBh] using hSavedEq)
                                                      have hRetBh : st.retState = bh.retState :=
                                                        savedLocState_beq_sound' (by simpa [blkRetState, hBh] using hRetEq)
                                                      have hTgtInTargets : tgtBlk ∈ termTargets (.switch scrut arms none) := by
                                                        simp only [termTargets, List.append_nil, List.mem_map]
                                                        refine ⟨(tgtBlk, armArgs), ?_, rfl⟩
                                                        exact List.mem_of_getElem? hArm
                                                      have hFsPerm : permSlots freeSlots bh.freeSlots = true :=
                                                        checkTermFreeSlots_jump hTermFs hTgtInTargets hBh
                                                      have hFsEq := permSlots_sound rb0.sp hFsPerm
                                                      have hDrMem : dr ∈ hints.dataRefs := List.mem_of_find?_eq_some hDr
                                                      have hDrPred := List.find?_some hDr
                                                      simp only [Bool.and_eq_true, beq_iff_eq] at hDrPred
                                                      rcases hDrPred with ⟨⟨⟨hDrSym, hDrAdd⟩, hDrTgt⟩, hDrA⟩
                                                      let tblAddr := pl.resolveTarget r1.target r1.addend
                                                      have hTblAddrEq : envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend = tblAddr := by
                                                        dsimp only [tblAddr]
                                                        rw [← hDrSym, ← hDrAdd, ← hDrTgt, ← hDrA]
                                                        exact hDataRefs dr hDrMem
                                                      have hJtMem : d ∈ hints.jumpTablesExt := List.mem_of_find?_eq_some hJt
                                                      have hPtsEntry : ctx ⊢ ptsTo (tblAddr + BitVec.ofNat 64 (2 * idx)) .discarded
                                                          (AsmCore.leBytes16 entry) := by
                                                        rw [← hTblAddrEq]
                                                        exact Entails.trans (hJumpTablesExt d hJtMem)
                                                          (ptsTo_jumpTable_entry hEntryGet hLenLt)
                                                      have hNotSvcLoad : loadKind.instr rtOff xTbl idxReg extIdx ≠ .system false 0#16 := by
                                                        intro hc; cases loadKind <;> cases hc
                                                      have hNotSvcAdr : _root_.Arm64.Instr.adr false xAnchor adrImm ≠ .system false 0#16 := by
                                                        intro hc; cases hc
                                                      have hNotSvc23 : i2 ≠ .system false 0#16 ∧ i3 ≠ .system false 0#16 := by
                                                        rcases hMidShape with ⟨_, h2, h3⟩ | ⟨_, h2, h3⟩ <;> rw [h2, h3]
                                                        · exact ⟨hNotSvcLoad, hNotSvcAdr⟩
                                                        · exact ⟨hNotSvcAdr, hNotSvcLoad⟩
                                                      have hNotSvc4 : i4 ≠ .system false 0#16 :=
                                                        matchJumpTableAdd?_ne_svc hAddMatch
                                                      have hDecAt8 : ctx ⊢ arm64DecodedAt (pc + 8#64) i2 := by
                                                        have hPc8 : pc + 8#64 = base + BitVec.ofNat 64 (off + 8) := by
                                                          dsimp only [pc]; rw [BitVec.add_assoc]; congr 1
                                                          apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]
                                                        rw [hPc8]
                                                        exact Entails.trans hCode
                                                          (codeAtomLoaded_decoded_noReloc (by omega) (by omega) hR8 hAlignAtom
                                                            hDec2 (fun h => absurd h hNotSvc23.1))
                                                      have hDecAt12 : ctx ⊢ arm64DecodedAt (pc + 12#64) i3 := by
                                                        have hPc12 : pc + 12#64 = base + BitVec.ofNat 64 (off + 12) := by
                                                          dsimp only [pc]; rw [BitVec.add_assoc]; congr 1
                                                          apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]
                                                        rw [hPc12]
                                                        exact Entails.trans hCode
                                                          (codeAtomLoaded_decoded_noReloc (by omega) (by omega) hR12 hAlignAtom
                                                            hDec3 (fun h => absurd h hNotSvc23.2))
                                                      have hDecAt16 : ctx ⊢ arm64DecodedAt (pc + 16#64) i4 := by
                                                        have hPc16 : pc + 16#64 = base + BitVec.ofNat 64 (off + 16) := by
                                                          dsimp only [pc]; rw [BitVec.add_assoc]; congr 1
                                                          apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]
                                                        rw [hPc16]
                                                        exact Entails.trans hCode
                                                          (codeAtomLoaded_decoded_noReloc (by omega) (by omega) hR16 hAlignAtom
                                                            hDec4 (fun h => absurd h hNotSvc4))
                                                      have hDecAt20 : ctx ⊢ arm64DecodedAt (pc + 20#64) (.br xTgt) := by
                                                        have hPc20 : pc + 20#64 = base + BitVec.ofNat 64 (off + 20) := by
                                                          dsimp only [pc]; rw [BitVec.add_assoc]; congr 1
                                                          apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]
                                                        rw [hPc20]
                                                        exact Entails.trans hCode
                                                          (codeAtomLoaded_decoded_noReloc (by omega) (by omega) hR20 hAlignAtom
                                                            hDec5 (fun h => by cases h))
                                                      have hCtxExt : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢
                                                          (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                                           effErased ∗ ctx ∗ arm64ModeCtx .erased ∗
                                                           arm64DecodedAt (pc + 8#64) i2 ∗
                                                           arm64DecodedAt (pc + 12#64) i3 ∗
                                                           arm64DecodedAt (pc + 16#64) i4 ∗
                                                           arm64DecodedAt (pc + 20#64) (.br xTgt) ∗
                                                           ptsTo (tblAddr + BitVec.ofNat 64 (2 * idx)) .discarded (AsmCore.leBytes16 entry)) := by
                                                        haveI : SepPersistent (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)) :=
                                                          l1Ctx_pers (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)
                                                        have hEC : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢ (effErased ∗ ctx) := by
                                                          simp only [l1Ctx, v4_sepConj, v4_pers]
                                                          exact Entails.trans (sepConj_elim_left _ _) (pers_elim _)
                                                        ipm enter as [hL]
                                                        ipm have [hL, hEC1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ hEC)
                                                        ipm have [hL, hM] consuming hL by l1Ctx_dup_mode_erased (useTpidr := useTpidr) (ctx := ctx)
                                                        ipm have [hL, hD8] consuming hL by l1Ctx_dup_extract_erased (useTpidr := useTpidr) (ctx := ctx) hDecAt8
                                                        ipm have [hL, hD12] consuming hL by l1Ctx_dup_extract_erased (useTpidr := useTpidr) (ctx := ctx) hDecAt12
                                                        ipm have [hL, hD16] consuming hL by l1Ctx_dup_extract_erased (useTpidr := useTpidr) (ctx := ctx) hDecAt16
                                                        ipm have [hL, hD20] consuming hL by l1Ctx_dup_extract_erased (useTpidr := useTpidr) (ctx := ctx) hDecAt20
                                                        ipm have [hL, hP] consuming hL by l1Ctx_dup_extract_erased (useTpidr := useTpidr) (ctx := ctx) hPtsEntry
                                                        ipm frame!
                                                      refine Entails.trans (sepConj_mono_left _ hCtxExt) ?_
                                                      simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls,
                                                        l0_stateOwn, v4_tlsBase, arm64L0MachineOpt_leakRes_erased,
                                                        v4_sepConj, v4_pure, arm64StateOwnOpt]
                                                      refine Entails.trans
                                                        (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                                                            s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
                                                          ((effErased ∗ ctx ∗ regsOwn (MachineRegs.ofState s)) ∗
                                                           (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                                            arm64ModeCtx .erased ∗
                                                            arm64DecodedAt (pc + 8#64) i2 ∗
                                                            arm64DecodedAt (pc + 12#64) i3 ∗
                                                            arm64DecodedAt (pc + 16#64) i4 ∗
                                                            arm64DecodedAt (pc + 20#64) (.br xTgt) ∗
                                                            ptsTo (tblAddr + BitVec.ofNat 64 (2 * idx)) .discarded (AsmCore.leBytes16 entry) ∗
                                                            arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
                                                            PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                                            retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                                                            (StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
                                                              frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks) ∗
                                                            freeSlotsRes rb0.sp freeSlots ∗
                                                            jump tgtBlk (envGetList env armArgs))))
                                                        (by sep_perm)
                                                        (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_)
                                                      have hGprShape : ∀ {r : Reg} {l : Arm64Loc}, arm64GprLoc? r = some l →
                                                          ∃ i : BitVec 5, ∃ hlt : i.toNat < 31, r = .gpr i ∧ l = .x ⟨i.toNat, hlt⟩ := by
                                                        intro r l hG; cases r with
                                                        | sp | xzr => simp [arm64GprLoc?] at hG
                                                        | gpr i =>
                                                            simp only [arm64GprLoc?] at hG; split at hG
                                                            · rename_i hlt; cases hG; exact ⟨i, hlt, rfl, rfl⟩
                                                            · cases hG
                                                      have hWriteEq : ∀ {r : Reg} {l : Arm64Loc} (st0 : _root_.Arm64.State) (v : BitVec 64),
                                                          arm64GprLoc? r = some l →
                                                          (MachineRegs.ofState st0).writeReg64 r v =
                                                            MachineRegs.ofState (Arm64Loc.writeLoc st0 l (.int .w64 v)) := by
                                                        intro r l st0 v hG
                                                        rcases hGprShape hG with ⟨i, hlt, rfl, rfl⟩
                                                        have hBit : BitVec.ofNat 5 i.toNat = i := by apply BitVec.eq_of_toNat_eq; simp
                                                        have hNe31 : (i == 31#5) = false := by
                                                          rw [beq_eq_false_iff_ne]; intro h; subst h; exact absurd hlt (by decide)
                                                        have hW : Arm64Loc.writeLoc st0 (.x ⟨i.toNat, hlt⟩) (.int .w64 v) =
                                                            st0.writeReg64 (.gpr i) v := by
                                                          simp [Arm64Loc.writeLoc, Val.as64, hBit, _root_.Arm64.CpuState.writeReg64, hNe31]
                                                        rw [hW, MachineRegs.ofState_writeReg64]
                                                      have hReadGpr : ∀ {r : Reg} {l : Arm64Loc} (rb : MachineRegs),
                                                          arm64GprLoc? r = some l →
                                                          Arm64Loc.readMachineRegs rb l = .int .w64 (rb.readReg64 r) := by
                                                        intro r l rb hG
                                                        rcases hGprShape hG with ⟨i, hlt, rfl, rfl⟩
                                                        have hBit : BitVec.ofNat 5 i.toNat = i := by apply BitVec.eq_of_toNat_eq; simp
                                                        simp only [Arm64Loc.readMachineRegs, MachineRegs.readReg64, hBit]
                                                      have hWriteReadSelf : ∀ {r : Reg} {l : Arm64Loc} (rb : MachineRegs) (v : BitVec 64),
                                                          arm64GprLoc? r = some l → (rb.writeReg64 r v).readReg64 r = v := by
                                                        intro r l rb v hG
                                                        rcases hGprShape hG with ⟨i, hlt, rfl, rfl⟩
                                                        let st0 := arm64ApplyRegs rb default
                                                        have hOf : MachineRegs.ofState st0 = rb := arm64ApplyRegs_ofState rb default
                                                        have hW := hWriteEq st0 v hG
                                                        rw [hOf] at hW
                                                        have hTy : (Arm64Loc.x ⟨i.toNat, hlt⟩).ty = .int .w64 := rfl
                                                        have hRead := Arm64Loc.readLoc_writeLoc_same st0
                                                          (.x ⟨i.toNat, hlt⟩) (.int .w64 v) hTy.symm
                                                        rw [← Arm64Loc.readMachineRegs_ofState, ← hW, hReadGpr _ hG] at hRead
                                                        simp only [Val.int.injEq, heq_eq_eq, true_and] at hRead
                                                        exact hRead
                                                      have hWriteReadOther : ∀ {r1 r2 : Reg} {l1 l2 : Arm64Loc} (rb : MachineRegs) (v : BitVec 64),
                                                          arm64GprLoc? r1 = some l1 → arm64GprLoc? r2 = some l2 → r1 ≠ r2 →
                                                          (rb.writeReg64 r1 v).readReg64 r2 = rb.readReg64 r2 := by
                                                        intro r1 r2 l1 l2 rb v hG1 hG2 hNe
                                                        rcases hGprShape hG1 with ⟨i1, hlt1, rfl, rfl⟩
                                                        rcases hGprShape hG2 with ⟨i2, hlt2, rfl, rfl⟩
                                                        have hNeL : Arm64Loc.x ⟨i1.toNat, hlt1⟩ ≠ Arm64Loc.x ⟨i2.toNat, hlt2⟩ := by
                                                          intro h; apply hNe; apply congrArg Reg.gpr
                                                          apply BitVec.eq_of_toNat_eq
                                                          have hF : (⟨i1.toNat, hlt1⟩ : Fin 31) = ⟨i2.toNat, hlt2⟩ :=
                                                            Arm64Loc.x.inj h
                                                          exact Fin.mk.inj hF
                                                        let st0 := arm64ApplyRegs rb default
                                                        have hOf : MachineRegs.ofState st0 = rb := arm64ApplyRegs_ofState rb default
                                                        have hW := hWriteEq st0 v hG1
                                                        rw [hOf] at hW
                                                        have hRead := Arm64Loc.readLoc_writeLoc_other st0 hNeL (.int .w64 v)
                                                        rw [← Arm64Loc.readMachineRegs_ofState, ← hW,
                                                          ← Arm64Loc.readMachineRegs_ofState st0, hOf,
                                                          hReadGpr _ hG2, hReadGpr _ hG2] at hRead
                                                        simp only [Val.int.injEq, heq_eq_eq, true_and] at hRead
                                                        exact hRead
                                                      have hReadStep : ∀ {r : Reg} {lClob l : Arm64Loc} (stA : _root_.Arm64.State) (v : BitVec 64),
                                                          arm64GprLoc? r = some lClob → l ≠ lClob →
                                                          Arm64Loc.readLoc (arm64ApplyRegs ((MachineRegs.ofState stA).writeReg64 r v) stA) l =
                                                            Arm64Loc.readLoc stA l := by
                                                        intro r lClob l stA v hG hNe
                                                        rw [arm64ApplyRegs_readLoc, hWriteEq stA v hG, Arm64Loc.readMachineRegs_ofState]
                                                        exact Arm64Loc.readLoc_writeLoc_other stA hNe.symm (.int .w64 v)
                                                      let rb0S := MachineRegs.ofState s
                                                      let rb1 := rb0S.writeReg64 xTbl tblAddr
                                                      let s1 := arm64ApplyRegs rb1 s
                                                      let ancVal := (if adrFirst then pc + 8#64 else pc + 12#64) + adrImm
                                                      let tgtVal := ancVal + jtEntryDisp entrySigned entry shiftAmt
                                                      have hStep1Reach : Reaches onExit pc (ctx ∗ regsOwn rb0S ∗ emp)
                                                          (fun pc' => ⌜pc' = pc + 8#64⌝ ∗ regsOwn rb1) :=
                                                        step_atom_adrpAdd hCode hPair hAlignAtom
                                                          (Reaches.mono_pre
                                                            (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
                                                            (Reaches.refl onExit (pc + 8#64) (regsOwn rb1)))
                                                      have hStep1Wp : (effErased ∗ ctx ∗ regsOwn rb0S) ⊢
                                                          WpAtEff (fun out _ => onExit out) pc
                                                            (fun pc' => ⌜pc' = pc + 8#64⌝ ∗ regsOwn rb1) := by
                                                        have h1 := wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp hStep1Reach)
                                                        exact Entails.trans (sepConj_mono_right _ (Entails.of_eq (by sep_perm))) h1
                                                      let Frame1 :=
                                                        l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                                        arm64ModeCtx .erased ∗
                                                        arm64DecodedAt (pc + 8#64) i2 ∗
                                                        arm64DecodedAt (pc + 12#64) i3 ∗
                                                        arm64DecodedAt (pc + 16#64) i4 ∗
                                                        arm64DecodedAt (pc + 20#64) (.br xTgt) ∗
                                                        ptsTo (tblAddr + BitVec.ofNat 64 (2 * idx)) .discarded (AsmCore.leBytes16 entry) ∗
                                                        arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
                                                        PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                                        retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                                                        (StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
                                                          frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks) ∗
                                                        freeSlotsRes rb0.sp freeSlots ∗
                                                        jump tgtBlk (envGetList env armArgs)
                                                      have hFramed1 := Entails.trans (sepConj_mono_left Frame1 hStep1Wp) (wpAtEff_frame Frame1)
                                                      refine Entails.trans (Entails.trans hFramed1 (Entails.of_eq (sepConj_emp _).symm)) ?_
                                                      refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_)) wpAtEff_bind
                                                      refine Entails.trans (sepConj_elim_right _ _) ?_
                                                      rw [sepConj_assoc]
                                                      refine pure_sepConj_elim_left fun hPc1 => ?_; subst hPc1
                                                      have hIdxLt : idx < d.entries.length :=
                                                        Nat.lt_of_not_ge fun hGe => by
                                                          rw [List.getElem?_eq_none hGe] at hEntryGet; cases hEntryGet
                                                      have hIdxVal : rb0S.readReg64 idxReg = BitVec.ofNat 64 idx := by
                                                        have hEqV := hMatch idxLoc scrut hIdxLu
                                                        have hR : Arm64Loc.readLoc s idxLoc = .int .w64 (rb0S.readReg64 idxReg) := by
                                                          rw [← Arm64Loc.readMachineRegs_ofState s]; exact hReadGpr rb0S hGprIdx
                                                        rw [hR] at hEqV
                                                        have hAsNat : idx = (rb0S.readReg64 idxReg).toNat := by
                                                          dsimp only [idx]; rw [← hEqV]; rfl
                                                        rw [hAsNat]; simp
                                                      have hIdxRb1 : rb1.readReg64 idxReg = BitVec.ofNat 64 idx := by
                                                        rw [hWriteReadOther rb0S tblAddr hGprTbl hGprIdx (Ne.symm hIdxNeTbl), hIdxVal]
                                                      have hTblRb1 : rb1.readReg64 xTbl = tblAddr := hWriteReadSelf rb0S tblAddr hGprTbl
                                                      have hRb1OfS1 : MachineRegs.ofState s1 = rb1 := arm64ApplyRegs_ofState rb1 s
                                                      have hState1 : (regsOwn rb1 ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) = arm64StateOwnOpt useTpidr s1 := by
                                                        simp [arm64StateOwnOpt, s1, arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
                                                      have hPc8_4 : (pc + 8#64) + 4#64 = pc + 12#64 := by bv_omega
                                                      have hPc12_4 : (pc + 12#64) + 4#64 = pc + 16#64 := by bv_omega
                                                      have hPc16_4 : (pc + 16#64) + 4#64 = pc + 20#64 := by bv_omega
                                                      have hModeDup : arm64ModeCtx .erased ⊢ arm64ModeCtx .erased ∗ arm64ModeCtx .erased :=
                                                        Entails.of_eq (pers_dup _)
                                                      have hExtIdx : ∀ (rbA : MachineRegs), rbA.readReg64 idxReg = BitVec.ofNat 64 idx →
                                                          _root_.Arm64.extendVal .W64 (rbA.readReg64 idxReg) extIdx 1 =
                                                            BitVec.ofNat 64 (2 * idx) := by
                                                        intro rbA hIdxA
                                                        rw [hIdxA]
                                                        rcases hExtOk with rfl | rfl
                                                        · simp only [_root_.Arm64.extendVal]
                                                          apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega
                                                        · simp only [_root_.Arm64.extendVal]
                                                          apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega
                                                      have hLoadStep : ∀ (loadPc : BitVec 64) (rbA : MachineRegs) (sA : _root_.Arm64.State),
                                                          MachineRegs.ofState sA = rbA →
                                                          rbA.readReg64 xTbl = tblAddr →
                                                          rbA.readReg64 idxReg = BitVec.ofNat 64 idx →
                                                          (arm64ModeCtx .erased ∗
                                                           arm64DecodedAt loadPc (loadKind.instr rtOff xTbl idxReg extIdx) ∗
                                                           arm64StateOwnOpt useTpidr sA ∗
                                                           ptsTo (tblAddr + BitVec.ofNat 64 (2 * idx)) .discarded (AsmCore.leBytes16 entry)) ⊢
                                                            (arm64L0MachineOpt useTpidr).wpAtEffAt (fun out _ => onExit out) loadPc (loadPc + 4#64)
                                                              (arm64StateOwnOpt useTpidr (arm64ApplyRegs (rbA.writeReg64 rtOff (loadKind.loadVal entry)) sA)) := by
                                                        intro loadPc rbA sA hOfA hTblA hIdxA
                                                        have hSpAl : checkMemSPAligned (loadKind.instr rtOff xTbl idxReg extIdx)
                                                            (MachineRegs.ofState sA) = true := by
                                                          rcases arm64GprLoc?_to_regOrSp hGprTbl with ⟨_, hNeSp, _⟩
                                                          cases hXT : xTbl with
                                                          | sp => exact absurd hXT hNeSp
                                                          | xzr | gpr _ => rfl
                                                        have hHad : evalMemReadAddr? loadPc (loadKind.instr rtOff xTbl idxReg extIdx)
                                                            (MachineRegs.ofState sA) =
                                                            some (tblAddr + BitVec.ofNat 64 (2 * idx), 2) := by
                                                          rw [hOfA]
                                                          change some (rbA.readReg64 xTbl +
                                                            _root_.Arm64.extendVal .W64 (rbA.readReg64 idxReg) extIdx 1, 2) = _
                                                          rw [hTblA, hExtIdx rbA hIdxA]
                                                        have hFin : evalMemReadFinish? loadPc (loadKind.instr rtOff xTbl idxReg extIdx)
                                                            (MachineRegs.ofState sA) (AsmCore.leBytes16 entry) =
                                                            some (loadPc + 4#64, rbA.writeReg64 rtOff (loadKind.loadVal entry)) := by
                                                          rw [hOfA]
                                                          change some (loadPc + 4#64, rbA.writeReg loadKind.width rtOff
                                                            (decodeMemSizedPure .H16 loadKind.signed (AsmCore.leBytes16 entry) 0)) = _
                                                          rw [jumpTableLoad_writeReg]
                                                        have hEff : AtomSep.Effects.evalMemReadEff? loadPc
                                                            (loadKind.instr rtOff xTbl idxReg extIdx) (MachineRegs.ofState sA) =
                                                            some [AsmCore.Effect.memRead (tblAddr + BitVec.ofNat 64 (2 * idx)) 2] := by
                                                          simp only [AtomSep.Effects.evalMemReadEff?, JumpTableLoadKind.instr, hOfA,
                                                            evalAddrModePure, hTblA, hExtIdx rbA hIdxA, MemWidth.bytes]
                                                        have hSt := arm64_step_mem_read_wp_opt useTpidr .erased
                                                          (onExit := fun out _ => onExit out) (pc := loadPc) (nextPc := loadPc + 4#64)
                                                          (ea := tblAddr + BitVec.ofNat 64 (2 * idx))
                                                          (insn := loadKind.instr rtOff xTbl idxReg extIdx)
                                                          (s := sA) (rb' := rbA.writeReg64 rtOff (loadKind.loadVal entry))
                                                          (dq := .discarded) (width := 2) (bs := AsmCore.leBytes16 entry) (tr := tr)
                                                          (effs := [.memRead (tblAddr + BitVec.ofNat 64 (2 * idx)) 2])
                                                          hSpAl hHad (AtomSep.Pure.leBytes16_length entry) hFin hEff
                                                          (by cases loadKind <;> rfl) (by cases loadKind <;> rfl)
                                                        simp only [arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased] at hSt
                                                        refine Entails.trans (by sep_perm) (Entails.trans hSt ?_)
                                                        exact wpAtEff_mono fun _ => sepConj_mono_right _ (sepConj_elim_left _ _)
                                                      have hAdrStep : ∀ (adrPc : BitVec 64) (rbA : MachineRegs) (sA : _root_.Arm64.State),
                                                          MachineRegs.ofState sA = rbA →
                                                          (arm64ModeCtx .erased ∗
                                                           arm64DecodedAt adrPc (.adr false xAnchor adrImm) ∗
                                                           arm64StateOwnOpt useTpidr sA) ⊢
                                                            (arm64L0MachineOpt useTpidr).wpAtEffAt (fun out _ => onExit out) adrPc (adrPc + 4#64)
                                                              (arm64StateOwnOpt useTpidr (arm64ApplyRegs (rbA.writeReg64 xAnchor (adrPc + adrImm)) sA)) := by
                                                        intro adrPc rbA sA hOfA
                                                        have hEval : evalPureInstr? adrPc (.adr false xAnchor adrImm)
                                                            (MachineRegs.ofState sA) =
                                                            some (adrPc + 4#64, rbA.writeReg64 xAnchor (adrPc + adrImm)) := by
                                                          rw [hOfA]; rfl
                                                        have hSt := arm64_step_pure_erased_wp_opt useTpidr (onExit := fun out _ => onExit out)
                                                          (pc := adrPc) (nextPc := adrPc + 4#64)
                                                          (insn := .adr false xAnchor adrImm)
                                                          (s := sA) (rb' := rbA.writeReg64 xAnchor (adrPc + adrImm)) (tr := tr)
                                                          hEval rfl (fun _ => rfl)
                                                        simp only [arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased] at hSt
                                                        refine Entails.trans (by sep_perm) (Entails.trans hSt ?_)
                                                        exact wpAtEff_mono fun _ => sepConj_mono_right _ (sepConj_elim_left _ _)
                                                      have hMid : ∃ (rb3 : MachineRegs) (s3 : _root_.Arm64.State),
                                                          MachineRegs.ofState s3 = rb3 ∧
                                                          rb3.readReg64 xAnchor = ancVal ∧
                                                          rb3.readReg64 rtOff = loadKind.loadVal entry ∧
                                                          (∀ l : Arm64Loc, l ≠ tblLoc → l ≠ offLoc → l ≠ anchorLoc →
                                                            Arm64Loc.readLoc s3 l = Arm64Loc.readLoc s l) ∧
                                                          s3.tpidrEl0 = s.tpidrEl0 ∧
                                                          ((arm64ModeCtx .erased ∗
                                                            arm64DecodedAt (pc + 8#64) i2 ∗
                                                            arm64DecodedAt (pc + 12#64) i3 ∗
                                                            arm64StateOwnOpt useTpidr s1 ∗
                                                            ptsTo (tblAddr + BitVec.ofNat 64 (2 * idx)) .discarded (AsmCore.leBytes16 entry)) ⊢
                                                            (arm64L0MachineOpt useTpidr).wpAtEffAt (fun out _ => onExit out)
                                                              (pc + 8#64) (pc + 16#64) (arm64StateOwnOpt useTpidr s3)) := by
                                                        rcases hMidShape with ⟨hAdrF, hI2, hI3⟩ | ⟨hAdrT, hI2, hI3⟩
                                                        · rw [hI2, hI3]
                                                          have hAncDef : ancVal = (pc + 12#64) + adrImm := by simp [ancVal, hAdrF]
                                                          let rb2 := rb1.writeReg64 rtOff (loadKind.loadVal entry)
                                                          let s2 := arm64ApplyRegs rb2 s1
                                                          let rb3 := rb2.writeReg64 xAnchor ((pc + 12#64) + adrImm)
                                                          let s3 := arm64ApplyRegs rb3 s2
                                                          have hRb2OfS2 : MachineRegs.ofState s2 = rb2 := arm64ApplyRegs_ofState rb2 s1
                                                          have hRb3OfS3 : MachineRegs.ofState s3 = rb3 := arm64ApplyRegs_ofState rb3 s2
                                                          refine ⟨rb3, s3, hRb3OfS3,
                                                            by rw [hAncDef]; exact hWriteReadSelf rb2 ((pc + 12#64) + adrImm) hGprAnc,
                                                            by rw [hWriteReadOther rb2 ((pc + 12#64) + adrImm) hGprAnc hGprOff hAncNeOff,
                                                                   hWriteReadSelf rb1 (loadKind.loadVal entry) hGprOff],
                                                            ?_, by simp [s3, s2, s1, arm64ApplyRegs_tpidr], ?_⟩
                                                          · intro l hNeTbl hNeOff hNeAnc
                                                            have h32 : Arm64Loc.readLoc s3 l = Arm64Loc.readLoc s2 l := by
                                                              dsimp only [s3, rb3]; rw [← hRb2OfS2]
                                                              exact hReadStep s2 ((pc + 12#64) + adrImm) hGprAnc hNeAnc
                                                            have h21 : Arm64Loc.readLoc s2 l = Arm64Loc.readLoc s1 l := by
                                                              dsimp only [s2, rb2]; rw [← hRb1OfS1]
                                                              exact hReadStep s1 (loadKind.loadVal entry) hGprOff hNeOff
                                                            have h10 : Arm64Loc.readLoc s1 l = Arm64Loc.readLoc s l :=
                                                              hReadStep s tblAddr hGprTbl hNeTbl
                                                            rw [h32, h21, h10]
                                                          · let MidF := arm64ModeCtx .erased ∗ arm64DecodedAt (pc + 12#64) (.adr false xAnchor adrImm)
                                                            refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt useTpidr) (pc1 := pc + 12#64)
                                                              (mid := arm64StateOwnOpt useTpidr s2 ∗ MidF) ?_ ?_
                                                            · have hS2 := hLoadStep (pc + 8#64) rb1 s1 hRb1OfS1 hTblRb1 hIdxRb1
                                                              rw [hPc8_4] at hS2
                                                              refine Entails.trans ?_ (L0Machine.wpAtEffAt_frame (arm64L0MachineOpt useTpidr) MidF hS2)
                                                              refine Entails.trans (sepConj_mono_left _ hModeDup) ?_
                                                              dsimp only [MidF, xTbl]; simp only [v4_sepConj]; sep_perm
                                                            · have hS3 := hAdrStep (pc + 12#64) rb2 s2 hRb2OfS2
                                                              rw [hPc12_4] at hS3
                                                              refine Entails.trans ?_ hS3
                                                              dsimp only [MidF]; sep_perm
                                                        · rw [hI2, hI3]
                                                          have hAncDef : ancVal = (pc + 8#64) + adrImm := by simp [ancVal, hAdrT]
                                                          rcases hAdrFirstAlias hAdrT with ⟨hAncNeTbl, hAncNeIdx⟩
                                                          let rb2 := rb1.writeReg64 xAnchor ((pc + 8#64) + adrImm)
                                                          let s2 := arm64ApplyRegs rb2 s1
                                                          let rb3 := rb2.writeReg64 rtOff (loadKind.loadVal entry)
                                                          let s3 := arm64ApplyRegs rb3 s2
                                                          have hRb2OfS2 : MachineRegs.ofState s2 = rb2 := arm64ApplyRegs_ofState rb2 s1
                                                          have hRb3OfS3 : MachineRegs.ofState s3 = rb3 := arm64ApplyRegs_ofState rb3 s2
                                                          have hTblRb2 : rb2.readReg64 xTbl = tblAddr := by
                                                            rw [hWriteReadOther rb1 ((pc + 8#64) + adrImm) hGprAnc hGprTbl hAncNeTbl, hTblRb1]
                                                          have hIdxRb2 : rb2.readReg64 idxReg = BitVec.ofNat 64 idx := by
                                                            rw [hWriteReadOther rb1 ((pc + 8#64) + adrImm) hGprAnc hGprIdx hAncNeIdx, hIdxRb1]
                                                          refine ⟨rb3, s3, hRb3OfS3,
                                                            by rw [hAncDef, hWriteReadOther rb2 (loadKind.loadVal entry) hGprOff hGprAnc (Ne.symm hAncNeOff),
                                                                   hWriteReadSelf rb1 ((pc + 8#64) + adrImm) hGprAnc],
                                                            hWriteReadSelf rb2 (loadKind.loadVal entry) hGprOff,
                                                            ?_, by simp [s3, s2, s1, arm64ApplyRegs_tpidr], ?_⟩
                                                          · intro l hNeTbl hNeOff hNeAnc
                                                            have h32 : Arm64Loc.readLoc s3 l = Arm64Loc.readLoc s2 l := by
                                                              dsimp only [s3, rb3]; rw [← hRb2OfS2]
                                                              exact hReadStep s2 (loadKind.loadVal entry) hGprOff hNeOff
                                                            have h21 : Arm64Loc.readLoc s2 l = Arm64Loc.readLoc s1 l := by
                                                              dsimp only [s2, rb2]; rw [← hRb1OfS1]
                                                              exact hReadStep s1 ((pc + 8#64) + adrImm) hGprAnc hNeAnc
                                                            have h10 : Arm64Loc.readLoc s1 l = Arm64Loc.readLoc s l :=
                                                              hReadStep s tblAddr hGprTbl hNeTbl
                                                            rw [h32, h21, h10]
                                                          · let MidF := arm64ModeCtx .erased ∗
                                                              arm64DecodedAt (pc + 12#64) (loadKind.instr rtOff xTbl idxReg extIdx) ∗
                                                              ptsTo (tblAddr + BitVec.ofNat 64 (2 * idx)) .discarded (AsmCore.leBytes16 entry)
                                                            refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt useTpidr) (pc1 := pc + 12#64)
                                                              (mid := arm64StateOwnOpt useTpidr s2 ∗ MidF) ?_ ?_
                                                            · have hS2 := hAdrStep (pc + 8#64) rb1 s1 hRb1OfS1
                                                              rw [hPc8_4] at hS2
                                                              refine Entails.trans ?_ (L0Machine.wpAtEffAt_frame (arm64L0MachineOpt useTpidr) MidF hS2)
                                                              refine Entails.trans (sepConj_mono_left _ hModeDup) ?_
                                                              dsimp only [MidF, xTbl]; simp only [v4_sepConj]; sep_perm
                                                            · have hS3 := hLoadStep (pc + 12#64) rb2 s2 hRb2OfS2 hTblRb2 hIdxRb2
                                                              rw [hPc12_4] at hS3
                                                              refine Entails.trans ?_ hS3
                                                              dsimp only [MidF, xTbl]; sep_perm
                                                      rcases hMid with ⟨rb3, s3, hRb3OfS3, hReadAnc3, hReadOff3, hS3ReadOther, hS3Tpidr, hStep23⟩
                                                      let rb4 := rb3.writeReg64 xTgt tgtVal
                                                      let s4 := arm64ApplyRegs rb4 s3
                                                      rcases matchJumpTableAdd?_eval hAddMatch (pc + 16#64) rb3 ancVal entry hReadAnc3 hReadOff3 with
                                                        ⟨hEval40, hZero4, hDit4⟩
                                                      have hEval4 : evalPureInstr? (pc + 16#64) i4 (MachineRegs.ofState s3) =
                                                          some ((pc + 16#64) + 4#64, rb4) := by
                                                        rw [hRb3OfS3]; exact hEval40
                                                      have hStep4 := arm64_step_pure_erased_wp_opt useTpidr (onExit := fun out _ => onExit out)
                                                        (pc := pc + 16#64) (nextPc := (pc + 16#64) + 4#64)
                                                        (insn := i4) (s := s3) (rb' := rb4) (tr := tr)
                                                        hEval4 hZero4 hDit4 (hcpu := matchJumpTableAdd?_cpu hAddMatch)
                                                      simp only [arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased] at hStep4
                                                      have hRb4OfS4 : MachineRegs.ofState s4 = rb4 := arm64ApplyRegs_ofState rb4 s3
                                                      have hReadTgt4 : rb4.readReg64 xTgt = tgtVal :=
                                                        hWriteReadSelf rb3 tgtVal hGprTgt
                                                      have hEval5 : evalPureInstr? (pc + 20#64) (.br xTgt)
                                                          (MachineRegs.ofState s4) = some (tgtVal, rb4) := by
                                                        rw [hRb4OfS4]
                                                        change some (rb4.readReg64 xTgt, rb4) = some (tgtVal, rb4)
                                                        rw [hReadTgt4]
                                                      have hStep5 := arm64_step_pure_erased_wp_opt useTpidr (onExit := fun out _ => onExit out)
                                                        (pc := pc + 20#64) (nextPc := tgtVal)
                                                        (insn := .br xTgt) (s := s4) (rb' := rb4) (tr := tr)
                                                        hEval5 rfl (fun st0 => AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl st0)
                                                      simp only [arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased] at hStep5
                                                      let FrameRest :=
                                                        l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                                        PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                                        retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                                                        (StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
                                                          frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks) ∗
                                                        freeSlotsRes rb0.sp freeSlots ∗
                                                        jump tgtBlk (envGetList env armArgs)
                                                      let Frame3 :=
                                                        arm64ModeCtx .erased ∗
                                                        arm64DecodedAt (pc + 16#64) i4 ∗
                                                        arm64DecodedAt (pc + 20#64) (.br xTgt) ∗
                                                        FrameRest
                                                      refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt useTpidr) (pc1 := pc + 16#64)
                                                        (mid := arm64StateOwnOpt useTpidr s3 ∗ Frame3) ?_ ?_
                                                      · refine Entails.trans ?_ (L0Machine.wpAtEffAt_frame (arm64L0MachineOpt useTpidr) Frame3 hStep23)
                                                        refine Entails.trans
                                                          (Q := arm64ModeCtx .erased ∗
                                                            ((regsOwn rb1 ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
                                                             arm64DecodedAt (pc + 8#64) i2 ∗
                                                             arm64DecodedAt (pc + 12#64) i3 ∗
                                                             ptsTo (tblAddr + BitVec.ofNat 64 (2 * idx)) .discarded (AsmCore.leBytes16 entry) ∗
                                                             arm64DecodedAt (pc + 16#64) i4 ∗
                                                             arm64DecodedAt (pc + 20#64) (.br xTgt) ∗ FrameRest))
                                                          (by dsimp only [Frame1, FrameRest]; sep_perm) ?_
                                                        refine Entails.trans (sepConj_mono_left _ hModeDup) ?_
                                                        rw [hState1]; dsimp only [Frame3]; simp only [v4_sepConj]; sep_perm
                                                      · let Frame4 :=
                                                          arm64ModeCtx .erased ∗
                                                          arm64DecodedAt (pc + 20#64) (.br xTgt) ∗
                                                          FrameRest
                                                        refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt useTpidr) (pc1 := pc + 20#64)
                                                          (mid := arm64StateOwnOpt useTpidr s4 ∗ Frame4) ?_ ?_
                                                        · rw [← hPc16_4]
                                                          have hS4 : (arm64ModeCtx .erased ∗
                                                              arm64DecodedAt (pc + 16#64) i4 ∗
                                                              arm64StateOwnOpt useTpidr s3) ⊢
                                                              (arm64L0MachineOpt useTpidr).wpAtEffAt (fun out _ => onExit out) (pc + 16#64) ((pc + 16#64) + 4#64)
                                                                (arm64StateOwnOpt useTpidr s4) := by
                                                            refine Entails.trans (by sep_perm) (Entails.trans hStep4 ?_)
                                                            exact wpAtEff_mono fun _ => sepConj_mono_right _ (sepConj_elim_left _ _)
                                                          refine Entails.trans ?_ (L0Machine.wpAtEffAt_frame (arm64L0MachineOpt useTpidr) Frame4 hS4)
                                                          refine Entails.trans
                                                            (Q := arm64ModeCtx .erased ∗
                                                              (arm64StateOwnOpt useTpidr s3 ∗
                                                               arm64DecodedAt (pc + 16#64) i4 ∗
                                                               arm64DecodedAt (pc + 20#64) (.br xTgt) ∗ FrameRest))
                                                            (by dsimp only [Frame3]; sep_perm) ?_
                                                          refine Entails.trans (sepConj_mono_left _ hModeDup) ?_
                                                          dsimp only [Frame4]; simp only [v4_sepConj]; sep_perm
                                                        · refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt useTpidr) (pc1 := tgtVal)
                                                            (mid := arm64StateOwnOpt useTpidr (arm64ApplyRegs rb4 s4) ∗ FrameRest) ?_ ?_
                                                          · have hS5 : (arm64ModeCtx .erased ∗
                                                                arm64DecodedAt (pc + 20#64) (.br xTgt) ∗
                                                                arm64StateOwnOpt useTpidr s4) ⊢
                                                                (arm64L0MachineOpt useTpidr).wpAtEffAt (fun out _ => onExit out) (pc + 20#64) tgtVal
                                                                  (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb4 s4)) := by
                                                              refine Entails.trans (by sep_perm) (Entails.trans hStep5 ?_)
                                                              exact wpAtEff_mono fun _ => sepConj_mono_right _ (sepConj_elim_left _ _)
                                                            refine Entails.trans ?_ (L0Machine.wpAtEffAt_frame (arm64L0MachineOpt useTpidr) FrameRest hS5)
                                                            dsimp only [Frame4]; simp only [v4_sepConj]; sep_perm
                                                          ·   let s5 := arm64ApplyRegs rb4 s4
                                                              have hTgtPcVal : tgtVal = base + BitVec.ofNat 64 bh.off := by
                                                                have hAncPc : ancVal = base + anchorOff := by
                                                                  cases adrFirst with
                                                                  | false =>
                                                                      dsimp only [ancVal, anchorOff, jumpTableAnchorOff, pc]
                                                                      simp only [Bool.false_eq_true, ↓reduceIte]
                                                                      have h1 : base + BitVec.ofNat 64 off + 12#64 = base + BitVec.ofNat 64 (off + 12) := by
                                                                        rw [BitVec.add_assoc]; congr 1
                                                                        apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]
                                                                      rw [h1, BitVec.add_assoc]
                                                                  | true =>
                                                                      dsimp only [ancVal, anchorOff, jumpTableAnchorOff, pc]
                                                                      simp only [↓reduceIte]
                                                                      have h1 : base + BitVec.ofNat 64 off + 8#64 = base + BitVec.ofNat 64 (off + 8) := by
                                                                        rw [BitVec.add_assoc]; congr 1
                                                                        apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]
                                                                      rw [h1, BitVec.add_assoc]
                                                                dsimp only [tgtVal]
                                                                rw [hAncPc, BitVec.add_assoc, ← hTgtPcEq]
                                                              have hS5ReadOther : ∀ l : Arm64Loc,
                                                                  (clobLocs.any fun cl => arm64LocEq l cl) = false →
                                                                  Arm64Loc.readLoc s5 l = Arm64Loc.readLoc s l := by
                                                                intro l hNotClob
                                                                have hNotMem : l ≠ tblLoc ∧ l ≠ offLoc ∧ l ≠ anchorLoc ∧ l ≠ tgtLoc := by
                                                                  simp only [clobLocs, List.any_cons, List.any_nil, Bool.or_false,
                                                                    Bool.or_eq_false_iff, arm64LocEq, beq_eq_false_iff_ne] at hNotClob
                                                                  refine ⟨fun h => hNotClob.1 (congrArg _ h),
                                                                    fun h => hNotClob.2.1 (congrArg _ h),
                                                                    fun h => hNotClob.2.2.1 (congrArg _ h),
                                                                    fun h => hNotClob.2.2.2 (congrArg _ h)⟩
                                                                have h54 : Arm64Loc.readLoc s5 l = Arm64Loc.readLoc s4 l := by
                                                                  dsimp only [s5]; rw [arm64ApplyRegs_readLoc, ← hRb4OfS4, Arm64Loc.readMachineRegs_ofState]
                                                                have h43 : Arm64Loc.readLoc s4 l = Arm64Loc.readLoc s3 l := by
                                                                  dsimp only [s4, rb4]; rw [← hRb3OfS3]
                                                                  exact hReadStep s3 tgtVal hGprTgt hNotMem.2.2.2
                                                                have h30 : Arm64Loc.readLoc s3 l = Arm64Loc.readLoc s l :=
                                                                  hS3ReadOther l hNotMem.1 hNotMem.2.1 hNotMem.2.2.1
                                                                rw [h54, h43, h30]
                                                              have hSpNotClob : (clobLocs.any fun cl => arm64LocEq .sp cl) = false := by
                                                                rcases hGprShape hGprTbl with ⟨_, hlt1, _, h1⟩
                                                                rcases hGprShape hGprOff with ⟨_, hlt2, _, h2⟩
                                                                rcases hGprShape hGprAnc with ⟨_, hlt3, _, h3⟩
                                                                rcases hGprShape hGprTgt with ⟨_, hlt4, _, h4⟩
                                                                simp only [clobLocs, List.any_cons, List.any_nil, Bool.or_false,
                                                                  Bool.or_eq_false_iff, h1, h2, h3, h4, arm64LocEq, arm64LocIdx,
                                                                  beq_eq_false_iff_ne]
                                                                refine ⟨by omega, by omega, by omega, by omega⟩
                                                              have hSp5 : s5.sp = (fs.withSpOffset bh.spOff).currentSp := by
                                                                have h1 := hS5ReadOther .sp hSpNotClob
                                                                simp only [Arm64Loc.readLoc, Val.int.injEq, heq_eq_eq, true_and] at h1
                                                                rw [h1, hSpEq, hSpOffBh]
                                                              have hTls5 : s5.tpidrEl0 = tp := by
                                                                simp [s5, s4, arm64ApplyRegs_tpidr, hS3Tpidr, hTlsEq]
                                                              have hPostMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                                                                  postLocMap env s5 := by
                                                                intro l v hlu
                                                                let pClob : Arm64Loc → Bool := fun x =>
                                                                  !(clobLocs.any fun cl => arm64LocEq x cl)
                                                                have hFilt : @LocMap.lookup Arm64Loc arm64LocDecEq
                                                                    (st.locMap.filter fun p => pClob p.1) l = some v := hlu
                                                                rw [locMap_lookup_filter_key'] at hFilt
                                                                cases hC : clobLocs.any (fun cl => arm64LocEq l cl) with
                                                                | true => simp [pClob, hC] at hFilt
                                                                | false =>
                                                                    simp only [pClob, hC, Bool.not_false, ↓reduceIte] at hFilt
                                                                    rw [hS5ReadOther l hC]; exact hMatch l v hFilt
                                                              have hEntryMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                                                                  bh.entryLocs (envGetList env armArgs).reverse s5 := by
                                                                have hTA : checkTargetArgs postLocMap bh.entryLocs armArgs = true := by
                                                                  simpa [entryLocs, hBh] using hTgtArgsChk
                                                                intro l pIdx hlu
                                                                have hMem : (l, pIdx) ∈ bh.entryLocs := by
                                                                  have hAux : ∀ (m : LocMap Arm64Loc),
                                                                      @LocMap.lookup Arm64Loc arm64LocDecEq m l = some pIdx →
                                                                      (l, pIdx) ∈ m := by
                                                                    intro m; induction m with
                                                                    | nil => intro h; cases h
                                                                    | cons p rest ih =>
                                                                        rcases p with ⟨l0, v0⟩
                                                                        intro h
                                                                        simp only [LocMap.lookup] at h
                                                                        split at h
                                                                        · rename_i hEq; cases h; subst hEq; exact List.mem_cons_self
                                                                        · exact List.mem_cons_of_mem _ (ih h)
                                                                  exact hAux bh.entryLocs hlu
                                                                simp only [checkTargetArgs, List.all_eq_true] at hTA
                                                                have hP := hTA (l, pIdx) hMem
                                                                dsimp only at hP
                                                                cases hArg : armArgs.reverse[pIdx]? with
                                                                | none => simp [hArg] at hP
                                                                | some v =>
                                                                    simp only [hArg, beq_iff_eq] at hP
                                                                    have hRead := hPostMatch l v hP
                                                                    rw [hRead]
                                                                    simp only [envGet, envGetList, ← List.map_reverse,
                                                                      List.getD_eq_getElem?_getD, List.getElem?_map,
                                                                      hArg, Option.map_some, Option.getD_some]
                                                              have hCanClobAll : ∀ cl ∈ clobLocs, canClobberLoc cc st cl = true := by
                                                                intro cl hMem
                                                                simp only [clobLocs, List.mem_cons, List.not_mem_nil, or_false] at hMem
                                                                rcases hMem with rfl | rfl | rfl | rfl <;> assumption
                                                              have hPresEq5 : PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s =
                                                                  PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset bh.spOff) bh.saved s5 := by
                                                                rw [← hSpOffBh, ← hSavedBh]
                                                                have h1 : ∀ pm : PreservedMap Arm64Loc,
                                                                    (∀ l, @PreservedMap.hasInReg Arm64Loc arm64LocDecEq pm l = true →
                                                                      Arm64Loc.readLoc s5 l = Arm64Loc.readLoc s l) →
                                                                    PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) pm s =
                                                                      PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) pm s5 := by
                                                                  intro pm; induction pm with
                                                                  | nil => intro _; rfl
                                                                  | cons p rest ih =>
                                                                      intro hAg; rcases p with ⟨l, st0⟩
                                                                      simp only [PreservedMap.interp]
                                                                      rw [ih (fun l0 hl0 => hAg l0 (by simp only [PreservedMap.hasInReg, List.any_cons, Bool.or_eq_true]; exact Or.inr hl0))]
                                                                      cases st0 with
                                                                      | spilled _ _ => rfl
                                                                      | inReg =>
                                                                          have hL := hAg l (by simp [PreservedMap.hasInReg])
                                                                          simp only [PreservedMap.entryRes, l0_readLoc, hL]
                                                                refine h1 st.savedMap fun l hl => hS5ReadOther l ?_
                                                                rw [List.any_eq_false]; intro cl hClMem
                                                                have hCC := hCanClobAll cl hClMem
                                                                simp only [canClobberLoc, Bool.and_eq_true, Bool.not_eq_true'] at hCC
                                                                simp only [arm64LocEq]
                                                                intro hEq; have hLEq : l = cl := arm64LocIdx_inj (eq_of_beq hEq)
                                                                subst hLEq; rw [hl] at hCC; cases hCC.1
                                                              have hRetEq5 : retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s =
                                                                  retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset bh.spOff) bh.retState s5 := by
                                                                rw [← hSpOffBh, ← hRetBh]
                                                                cases hRS : st.retState with
                                                                | spilled _ _ => simp [retAddrRes]
                                                                | inReg =>
                                                                    cases hSl : cc.callerReturnSlot with
                                                                    | true => simp [retAddrRes, hSl]
                                                                    | false =>
                                                                        have hX30NotClob : (clobLocs.any fun cl => arm64LocEq .x30 cl) = false := by
                                                                          rw [List.any_eq_false]; intro cl hClMem
                                                                          have hCC := hCanClobAll cl hClMem
                                                                          simp only [canClobberLoc, Bool.and_eq_true] at hCC
                                                                          simp only [arm64LocEq]
                                                                          intro hEq; have hLEq : Arm64Loc.x30 = cl := arm64LocIdx_inj (eq_of_beq hEq)
                                                                          subst hLEq; simp [retAddrDisjoint, hRS, hSl] at hCC
                                                                        have hX30 := hS5ReadOther .x30 hX30NotClob
                                                                        simp [retAddrRes, hSl, l0_readLoc, l0_lrLoc, hX30]
                                                              rw [hTgtPcVal, arm64L0MachineOpt_wpAtEff_eq]
                                                              refine Entails.trans ?_
                                                                (hJump tgtBlk (envGetList env armArgs) bh tr s5 hTgtInTargets hBh hCompat)
                                                              dsimp only [FrameRest]
                                                              rw [hPresEq5, hRetEq5, hFsEq]
                                                              simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn,
                                                                v4_tlsBase, arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
                                                              refine Entails.trans
                                                                (Q := l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                                                  (arm64StateOwnOpt useTpidr s5 ∗ emp ∗
                                                                    PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset bh.spOff) bh.saved s5 ∗
                                                                    retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset bh.spOff) bh.retState s5) ∗
                                                                  (StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
                                                                    frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks) ∗
                                                                  freeSlotsRes rb0.sp bh.freeSlots ∗
                                                                  jump tgtBlk (envGetList env armArgs))
                                                                (by sep_perm) ?_
                                                              exact sepConj_mono_right _ (sepConj_mono_left _
                                                                (pure_sepConj_intro_left ⟨hEntryMatch, hSp5, hTls5⟩ Entails.rfl))
          · have hBF : decide (off % 4 = 0 ∧ off + 24 ≤ atom.bytes.length) = false := decide_eq_false hBounds
            simp only [hBF, Bool.not_false, ↓reduceIte] at hChk; cases hChk

end -- public section

end ProofLib.Arm64.V4
