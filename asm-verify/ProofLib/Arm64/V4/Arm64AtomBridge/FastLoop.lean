/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64AtomBridge.Checkers

import ProofLib.Arm64.V4.Arm64FastRules
import ProofLib.Arm64.V4.Arm64FastRulesMem
import ProofLib.Arm64.V4.Arm64AtomBridge.StepStateEquiv

/-!
# `Arm64AtomBridge.FastLoop`

Soundness and cursor-independence bridge from the super-fast Cert 1 block checker
(`checkArm64AtomBlocksAuxSuperFast` over `FastStepState`, `IdxTree`, `RelocIndex`, `BytesCursor`,
and `decodeFastBytes4`) back to the reference `checkArm64AtomBlocksAuxNoTpidr`.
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
open AtomSep.FastDecode

/-! ## 1. `Bytes4` & `BytesCursor` Invariants -/

/-- Well-formedness invariant for an incremental `BytesCursor` over `bytes`. -/
@[expose] public def CursorValid (bytes : List (BitVec 8)) (cur : BytesCursor) : Prop :=
  cur.2.2 = bytes.drop cur.1 ∧
  (∀ b4, cur.2.1 = some b4 → 4 ≤ cur.1 ∧ word32Of4Bytes b4 = word32OfRem (bytes.drop (cur.1 - 4)))

public theorem cursorValid_init (bytes : List (BitVec 8)) : CursorValid bytes (0, none, bytes) :=
  ⟨by simp, fun _ h => (nomatch h)⟩

private theorem word32Of4Bytes_bytes4OfRem (l : List (BitVec 8)) :
    word32Of4Bytes (bytes4OfRem l) = word32OfRem l := by
  match l with
  | [] => rfl
  | [b0] =>
      unfold bytes4OfRem word32Of4Bytes word32OfRem word32OfBytesLE
      simp [BitVec.ofNat]
  | [b0, b1] =>
      unfold bytes4OfRem word32Of4Bytes word32OfRem word32OfBytesLE
      simp [BitVec.ofNat]
  | [b0, b1, b2] =>
      unfold bytes4OfRem word32Of4Bytes word32OfRem word32OfBytesLE
      simp [BitVec.ofNat]
  | b0 :: b1 :: b2 :: b3 :: rest => rfl

private theorem seekBytes_sound (bytes : List (BitVec 8)) (targetOff : Nat)
    {cur : BytesCursor} (hCur : CursorValid bytes cur) :
    (seekBytes bytes targetOff cur).2 = bytes.drop targetOff ∧
    (seekBytes bytes targetOff cur).1.map word32Of4Bytes =
      if 4 ≤ targetOff then some (word32OfRem (bytes.drop (targetOff - 4))) else none := by
  rcases hCur with ⟨hRem, hPrev⟩
  unfold seekBytes
  cases hEq : Nat.beq cur.1 targetOff with
  | true =>
      have hT : cur.1 = targetOff := Nat.eq_of_beq_eq_true hEq
      subst hT
      simp only [↓reduceIte]
      cases hP : cur.2.1 with
      | some b4 =>
          rcases hPrev b4 hP with ⟨h4, hW⟩
          rw [hP]
          simp only [h4, ↓reduceIte, Option.map_some, hW]
          exact ⟨hRem, trivial⟩
      | none =>
          cases hGe4 : Nat.ble 4 cur.1 with
          | true =>
              have h4 : 4 ≤ cur.1 := Nat.le_of_ble_eq_true hGe4
              simp only [↓reduceIte, h4, Option.map_some, word32Of4Bytes_bytes4OfRem, v4DropFast_eq_drop]
              exact ⟨hRem, trivial⟩
          | false =>
              have hLt4 : ¬ (4 ≤ cur.1) := by
                intro h4; have := Nat.ble_eq_true_of_le h4; rw [this] at hGe4; cases hGe4
              simp only [Bool.false_eq_true, ↓reduceIte, hLt4, hP, Option.map_none]
              exact ⟨hRem, trivial⟩
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hFwd : Nat.ble (cur.1 + 4) targetOff with
      | true =>
          have hLe : cur.1 + 4 ≤ targetOff := Nat.le_of_ble_eq_true hFwd
          have h4 : 4 ≤ targetOff := by omega
          simp only [↓reduceIte, v4DropFast_eq_drop, hRem, List.drop_drop, h4,
            Option.map_some, word32Of4Bytes_bytes4OfRem]
          have h1 : cur.1 + (targetOff - cur.1 - 4) + 4 = targetOff := by omega
          have h2 : cur.1 + (targetOff - cur.1 - 4) = targetOff - 4 := by omega
          exact ⟨by rw [h1], by rw [h2]⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hGe4 : Nat.ble 4 targetOff with
          | true =>
              have h4 : 4 ≤ targetOff := Nat.le_of_ble_eq_true hGe4
              simp only [↓reduceIte, v4DropFast_eq_drop, List.drop_drop, h4,
                Option.map_some, word32Of4Bytes_bytes4OfRem]
              have h1 : targetOff - 4 + 4 = targetOff := by omega
              exact ⟨by rw [h1], trivial⟩
          | false =>
              have hLt4 : ¬ (4 ≤ targetOff) := by
                intro h4; have := Nat.ble_eq_true_of_le h4; rw [this] at hGe4; cases hGe4
              simp only [Bool.false_eq_true, ↓reduceIte, v4DropFast_eq_drop, hLt4, Option.map_none]
              exact ⟨trivial, trivial⟩

/-! ## 2. Basic Fast-vs-Reference Lemmas -/

private theorem checkArm64AtomBadInsnFast_eq (forbidTpidr : Bool) (b : Bytes4) (insn : Instr) :
    checkArm64AtomBadInsnFast forbidTpidr b insn =
      checkArm64AtomBadInsn forbidTpidr (word32Of4Bytes b) insn := by
  cases insn <;> rfl

private theorem checkArm64AtomUndefLocsFast_rel (cc : CallConv Arm64Loc) :
    ∀ (ls : List Arm64Loc) {fst fst' : FastStepState} {st : Arm64StepState} {ops ops' : List Op},
      FastStepState.Rel fst st →
      checkArm64AtomUndefLocsFast cc ls fst ops = some (fst', ops') →
      ∃ st', FastStepState.Rel fst' st' ∧
        checkArm64AtomUndefLocs cc ls st ops = some (st', ops')
  | [], fst, fst', st, ops, ops', hRel, hChk => by
      simp only [checkArm64AtomUndefLocsFast, Option.some.injEq, Prod.mk.injEq] at hChk
      rcases hChk with ⟨rfl, rfl⟩
      exact ⟨st, hRel, rfl⟩
  | l :: ls, fst, fst', st, [], ops', _, hChk => by
      simp [checkArm64AtomUndefLocsFast] at hChk
  | l :: ls, fst, fst', st, op :: rest, ops', hRel, hChk => by
      cases op with
      | undef ty =>
          rcases hRel with ⟨hLoc, hSp, hSaved, hMask, hRet, hSpills⟩
          simp only [checkArm64AtomUndefLocsFast] at hChk
          have hClob : (!maskHasInReg fst.inRegMask l && retAddrDisjointLocFast cc fst.retState l) =
              canClobberLoc cc st l := by
            unfold canClobberLoc
            rw [hMask, maskHasInReg_savedInRegMask, hRet, retAddrDisjointLocFast_eq]
          rw [Bool.and_assoc, hClob] at hChk
          cases hCond : (arm64TyEq ty (Arm64Loc.ty l) && canClobberLoc cc st l) with
          | false => simp [hCond] at hChk
          | true =>
              simp only [hCond, ↓reduceIte] at hChk
              have hRel1 : FastStepState.Rel { fst with flm := (fst.flm.shift 1).set l 0 }
                  { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) l 0 } :=
                ⟨FastLocMap.rel_set (FastLocMap.rel_shift hLoc 1) l 0, hSp, hSaved, hMask, hRet, hSpills⟩
              rcases checkArm64AtomUndefLocsFast_rel cc ls hRel1 hChk with ⟨st', hRel', hRef⟩
              exact ⟨st', hRel', by simp [checkArm64AtomUndefLocs, hCond, hRef]⟩
      | _ => simp [checkArm64AtomUndefLocsFast] at hChk

private theorem checkTermFreeSlotsFast_eq (blocks : List Arm64AtomBlockHint)
    (initFreeSlots freeSlots : List Int) (term : Term) :
    checkTermFreeSlotsFast (IdxTree.ofList blocks) initFreeSlots freeSlots term =
      checkTermFreeSlots blocks initFreeSlots freeSlots term := by
  cases term with
  | ret _ | tailCall _ _ _ | tailCallInd _ _ _ | unreachable => rfl
  | br tgt _ =>
      simp only [checkTermFreeSlotsFast, checkTermFreeSlots, IdxTree.get?_ofList]
  | condBr _ tBlk _ eBlk _ =>
      simp only [checkTermFreeSlotsFast, checkTermFreeSlots, IdxTree.get?_ofList]
  | switch _ arms defTgt =>
      simp only [checkTermFreeSlotsFast, checkTermFreeSlots, IdxTree.get?_ofList]

private theorem checkTermD64SpillsFast_eq (blocks : List Arm64AtomBlockHint)
    (d64Spills : List (Arm64Loc × Int)) (term : Term) :
    checkTermD64SpillsFast (IdxTree.ofList blocks) d64Spills term =
      checkTermD64Spills blocks d64Spills term := by
  cases term with
  | ret _ | tailCall _ _ _ | tailCallInd _ _ _ | unreachable => rfl
  | br tgt _ =>
      simp only [checkTermD64SpillsFast, checkTermD64Spills, IdxTree.get?_ofList]
  | condBr _ tBlk _ eBlk _ =>
      simp only [checkTermD64SpillsFast, checkTermD64Spills, IdxTree.get?_ofList]
  | switch _ arms defTgt =>
      simp only [checkTermD64SpillsFast, checkTermD64Spills, IdxTree.get?_ofList]

private theorem mcfgOfBase_blocks_addr (entry : BlockId) (blocks : List Arm64AtomBlockHint) :
    ∀ b : Nat, (mcfgOfBase 0#64 entry blocks).blocks[b]?.map MachBlock.addr =
      blocks[b]?.map fun (h : Arm64AtomBlockHint) => BitVec.ofNat 64 h.off := by
  intro b
  unfold mcfgOfBase
  simp only [List.getElem?_map, Option.map_map]
  cases blocks[b]? with
  | none => rfl
  | some h => simp

private theorem intEqFast_eq_beq (a b : Int) : intEqFast a b = (a == b) := by
  unfold intEqFast
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          by_cases h : m = n
          · subst h; simp
          · have h1 : Nat.beq m n = false := by
              cases hb : Nat.beq m n with
              | false => rfl
              | true => exact (h (Nat.eq_of_beq_eq_true hb)).elim
            have h2 : (Int.ofNat m == Int.ofNat n) = false := by
              simp [BEq.beq, Int.ofNat_inj, h]
            dsimp only; rw [h1, h2]
      | negSucc n => rfl
  | negSucc m =>
      cases b with
      | ofNat n => rfl
      | negSucc n =>
          by_cases h : m = n
          · subst h; simp
          · have h1 : Nat.beq m n = false := by
              cases hb : Nat.beq m n with
              | false => rfl
              | true => exact (h (Nat.eq_of_beq_eq_true hb)).elim
            have h2 : (Int.negSucc m == Int.negSucc n) = false := by
              simp [BEq.beq, h]
            dsimp only; rw [h1, h2]

private theorem preservedMap_lookup_inReg_implies_hasInReg (m : PreservedMap Arm64Loc) (l : Arm64Loc)
    (h : @PreservedMap.lookup Arm64Loc arm64LocDecEq m l = some .inReg) :
    @PreservedMap.hasInReg Arm64Loc arm64LocDecEq m l = true := by
  induction m with
  | nil => simp [PreservedMap.lookup] at h
  | cons p rest ih =>
      rcases p with ⟨k, s⟩
      simp only [PreservedMap.lookup] at h
      simp only [PreservedMap.hasInReg, List.any_cons]
      split at h
      · rename_i hEq
        simp only [Option.some.injEq] at h
        subst hEq; subst h
        simp []
      · simp only [PreservedMap.hasInReg] at ih
        simp only [ih h, Bool.or_true]

private theorem preservedMap_lookup_spilled_mem (m : PreservedMap Arm64Loc) (l : Arm64Loc)
    (off : Int) (w : MemW)
    (h : @PreservedMap.lookup Arm64Loc arm64LocDecEq m l = some (.spilled off w)) :
    (l, .spilled off w) ∈ m := by
  induction m with
  | nil => simp [PreservedMap.lookup] at h
  | cons p rest ih =>
      rcases p with ⟨k, s⟩
      simp only [PreservedMap.lookup] at h
      split at h
      · rename_i hEq
        simp only [Option.some.injEq] at h
        subst hEq; subst h
        exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih h)

private theorem canBePrologueSpillReg_false {fst : FastStepState} {st : Arm64StepState}
    (hRel : FastStepState.Rel fst st) (cc : CallConv Arm64Loc) (rt : Reg) (off : Int)
    (hFalse : canBePrologueSpillReg fst rt = false) :
    spillSingleReg cc rt off st = none := by
  rcases hRel with ⟨_, _, hSaved, hMask, hRet, _⟩
  unfold spillSingleReg
  cases rt with
  | xzr | sp => rfl
  | gpr idx =>
      by_cases hLt : idx.toNat < 31
      · simp only [arm64GprLoc?, hLt, ↓reduceDIte]
        let g : Fin 31 := ⟨idx.toNat, hLt⟩
        simp only [canBePrologueSpillReg, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hFalse
        rcases hFalse with ⟨hNotMask, hNot30⟩
        have hNotInReg : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap (.x g) = false := by
          rw [← maskHasInReg_savedInRegMask, ← hMask]
          exact hNotMask
        have hNotRet : (!cc.callerReturnSlot &&
            @decide (Arm64Loc.x g = Arm64Loc.x30) (arm64LocDecEq (.x g) .x30) &&
            (st.retState == .inReg)) = false := by
          cases h30 : Nat.beq idx.toNat 30 with
          | false =>
              have hNe : Arm64Loc.x g ≠ Arm64Loc.x30 := by
                intro hEq
                have hVal : idx.toNat = 30 := congrArg (fun | .x f => f.val | _ => 0) hEq
                rw [hVal] at h30; cases h30
              rw [@decide_eq_false _ (arm64LocDecEq _ _) hNe]
              simp
          | true =>
              simp only [h30, Bool.true_eq_false, false_or] at hNot30
              rw [← hRet]
              cases hRs : fst.retState with
              | inReg => rw [hRs] at hNot30; cases hNot30
              | spilled _ _ => simp [BEq.beq, SavedLocState.beq]
        dsimp only [g] at hNotRet hNotInReg
        simp only [hNotRet, Bool.false_eq_true, ↓reduceIte]
        have hNotLu : (@PreservedMap.lookup Arm64Loc arm64LocDecEq st.savedMap (.x ⟨idx.toNat, hLt⟩) == some .inReg) = false := by
          cases hLu : @PreservedMap.lookup Arm64Loc arm64LocDecEq st.savedMap (.x ⟨idx.toNat, hLt⟩) with
          | none => rfl
          | some s =>
              cases s with
              | spilled _ _ => rfl
              | inReg =>
                  have := preservedMap_lookup_inReg_implies_hasInReg st.savedMap (.x ⟨idx.toNat, hLt⟩) hLu
                  rw [this] at hNotInReg; cases hNotInReg
        simp [hNotLu]
      · simp only [arm64GprLoc?, hLt, ↓reduceDIte]

private theorem spillSingleReg_preserves_other (cc : CallConv Arm64Loc)
    {rt1 rt2 : Reg} {off1 off2 : Int} {st st1 : Arm64StepState}
    (hNe : rt1 ≠ rt2)
    (hSp1 : spillSingleReg cc rt1 off1 st = some st1)
    (hNone2 : spillSingleReg cc rt2 off2 st = none) :
    spillSingleReg cc rt2 off2 st1 = none := by
  have hLocNe : ∀ l1 l2, arm64GprLoc? rt1 = some l1 → arm64GprLoc? rt2 = some l2 → l1 ≠ l2 := by
    intro l1 l2 h1 h2 hEq
    subst hEq
    cases rt1 <;> cases rt2 <;> simp [arm64GprLoc?] at h1 h2
    rcases h1 with ⟨hLt1, h1'⟩
    rcases h2 with ⟨hLt2, h2'⟩
    have hEqV : _ = _ := congrArg (fun | .x f => f.val | _ => 0) (h1'.trans h2'.symm)
    exact hNe (congrArg Reg.gpr (BitVec.eq_of_toNat_eq hEqV))
  unfold spillSingleReg at hSp1 hNone2 ⊢
  cases hG2 : arm64GprLoc? rt2 with
  | none => rfl
  | some l2 =>
      rw [hG2] at hNone2; dsimp only at hNone2 ⊢
      cases hG1 : arm64GprLoc? rt1 with
      | none => rw [hG1] at hSp1; cases hSp1
      | some l1 =>
          rw [hG1] at hSp1; dsimp only at hSp1
          have hLNe := hLocNe l1 l2 hG1 hG2
          split at hSp1
          · rename_i hC1
            simp only [Option.some.injEq] at hSp1; subst hSp1
            have hL1x30 : l1 = .x30 := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hC1; exact hC1.1.2
            have hL2Ne30 : l2 ≠ .x30 := fun h => hLNe (hL1x30.trans h.symm)
            rw [@decide_eq_false _ (arm64LocDecEq _ _) hL2Ne30] at hNone2 ⊢
            simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hNone2 ⊢
            split at hNone2
            · cases hNone2
            · rename_i hC2; simp only [hC2]
              rfl
          · split at hSp1
            · simp only [Option.some.injEq] at hSp1; subst hSp1
              have hLuEq : @PreservedMap.lookup Arm64Loc arm64LocDecEq
                  (@PreservedMap.setState Arm64Loc arm64LocDecEq st.savedMap l1 (.spilled off1 .w64)) l2 =
                  @PreservedMap.lookup Arm64Loc arm64LocDecEq st.savedMap l2 := by
                induction st.savedMap with
                | nil => rfl
                | cons p rest ih =>
                    rcases p with ⟨k, s⟩
                    simp only [PreservedMap.setState, PreservedMap.lookup]
                    by_cases hk1 : k = l1
                    · subst hk1
                      simp only [↓reduceIte, PreservedMap.lookup]
                      have hk2 : ¬ (k = l2) := hLNe
                      simp [hk2]
                    · simp only [hk1, ↓reduceIte, PreservedMap.lookup]
                      by_cases hk2 : k = l2
                      · subst hk2; simp
                      · simp [hk2, ih]
              dsimp only
              rw [hLuEq]
              split at hNone2
              · cases hNone2
              · rename_i hC1'; simp only [hC1']
                split at hNone2
                · cases hNone2
                · rename_i hC2'; simp only [hC2']
                  rfl
            · cases hSp1

private theorem checkArm64PrologueStrSpill_none_of_false {fst : FastStepState} {st : Arm64StepState}
    (hRel : FastStepState.Rel fst st) (cc : CallConv Arm64Loc) (rt : Reg) (addr : AddrMode)
    (hFalse : canBePrologueSpillReg fst rt = false) :
    checkArm64PrologueStrSpill cc (.str .X64 rt addr) st = none := by
  unfold checkArm64PrologueStrSpill
  dsimp only
  cases addr with
  | PreIndex base imm | Offset base imm | UnscaledOffset base imm =>
      cases base with
      | sp =>
          dsimp only
          split
          · rfl
          · rw [canBePrologueSpillReg_false hRel cc rt _ hFalse]
      | _ => rfl
  | _ => rfl

private theorem checkArm64PrologueStpSpill_none_of_false {fst : FastStepState} {st : Arm64StepState}
    (hRel : FastStepState.Rel fst st) (cc : CallConv Arm64Loc) (rt1 rt2 : Reg) (addr : AddrMode)
    (hFalse : (canBePrologueSpillReg fst rt1 && canBePrologueSpillReg fst rt2) = false) :
    checkArm64PrologueStpSpill cc (.stp .W64 rt1 rt2 addr) st = none := by
  unfold checkArm64PrologueStpSpill
  dsimp only
  by_cases hEq : rt1 = rt2
  · simp [hEq]
  · simp only [decide_eq_false hEq, Bool.false_eq_true, ↓reduceIte]
    cases addr with
    | PreIndex base imm | Offset base imm | UnscaledOffset base imm =>
        cases base with
        | sp =>
            dsimp only
            split
            · rfl
            · simp only [Bool.and_eq_false_iff] at hFalse
              rcases hFalse with hF1 | hF2
              · rw [canBePrologueSpillReg_false hRel cc rt1 _ hF1]
              · cases hSp1 : spillSingleReg cc rt1 _ st with
                | none => rfl
                | some st1 =>
                    dsimp only
                    rw [spillSingleReg_preserves_other cc hEq hSp1 (canBePrologueSpillReg_false hRel cc rt2 _ hF2)]
        | _ => rfl
    | _ => rfl

private theorem reloadSingleReg_or_hasInReg_of_false {fst : FastStepState} {st : Arm64StepState}
    (hRel : FastStepState.Rel fst st) (cc : CallConv Arm64Loc) (rt : Reg) (eaOff : Int)
    (hFalse : canBeEpilogueReloadReg fst eaOff rt = false) :
    (∀ l, arm64GprLoc? rt = some l → @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap l = true) ∨
      reloadSingleReg cc rt eaOff st = none := by
  rcases hRel with ⟨_, _, hSaved, hMask, hRet, _⟩
  cases rt with
  | xzr | sp => exact Or.inr rfl
  | gpr idx =>
      simp only [canBeEpilogueReloadReg, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hFalse
      rcases hFalse with ⟨hNot30, hNotSaved⟩
      cases hM : maskHasGprIdx fst.inRegMask idx.toNat with
      | true =>
          left
          intro l hG
          by_cases hLt : idx.toNat < 31
          · simp only [arm64GprLoc?, hLt, ↓reduceDIte, Option.some.injEq] at hG
            subst hG
            rw [← maskHasInReg_savedInRegMask, ← hMask]
            exact hM
          · simp only [arm64GprLoc?, hLt, ↓reduceDIte] at hG; cases hG
      | false =>
          right
          simp only [hM, Bool.not_false, Bool.true_eq_false, false_or] at hNotSaved
          unfold reloadSingleReg
          by_cases hLt : idx.toNat < 31
          · simp only [arm64GprLoc?, hLt, ↓reduceDIte]
            let g : Fin 31 := ⟨idx.toNat, hLt⟩
            have hNotRet : (!cc.callerReturnSlot &&
                @decide (Arm64Loc.x g = Arm64Loc.x30) (arm64LocDecEq (.x g) .x30) &&
                (st.retState == .spilled eaOff .w64)) = false := by
              cases h30 : Nat.beq idx.toNat 30 with
              | false =>
                  have hNe : Arm64Loc.x g ≠ Arm64Loc.x30 := by
                    intro hEq
                    have hVal : idx.toNat = 30 := congrArg (fun | .x f => f.val | _ => 0) hEq
                    rw [hVal] at h30; cases h30
                  rw [@decide_eq_false _ (arm64LocDecEq _ _) hNe]
                  simp
              | true =>
                  simp only [h30, Bool.true_eq_false, false_or] at hNot30
                  rw [← hRet]
                  cases hRs : fst.retState with
                  | inReg => simp [BEq.beq, SavedLocState.beq]
                  | spilled off w =>
                      rw [hRs] at hNot30
                      dsimp only at hNot30
                      rw [intEqFast_eq_beq] at hNot30
                      cases w with
                      | w64 =>
                          have hEqF : (SavedLocState.spilled off .w64 == SavedLocState.spilled eaOff .w64) = false := by
                            change ((off == eaOff) && memWEq .w64 .w64) = false
                            rw [hNot30]; rfl
                          rw [hEqF]; simp
                      | w8 | w16 | w32 | w128 =>
                          simp only [BEq.beq, SavedLocState.beq, memWEq, Bool.and_false]
            dsimp only [g] at hNotRet
            simp only [hNotRet, Bool.false_eq_true, ↓reduceIte]
            have hNotLu : (@PreservedMap.lookup Arm64Loc arm64LocDecEq st.savedMap (.x ⟨idx.toNat, hLt⟩) ==
                some (.spilled eaOff .w64)) = false := by
              cases hLu : @PreservedMap.lookup Arm64Loc arm64LocDecEq st.savedMap (.x ⟨idx.toNat, hLt⟩) with
              | none => rfl
              | some s =>
                  cases s with
                  | inReg => rfl
                  | spilled off w =>
                      cases w with
                      | w8 =>
                          change SavedLocState.beq (.spilled off .w8) (.spilled eaOff .w64) = false
                          simp only [SavedLocState.beq, memWEq, Bool.and_false]
                      | w16 =>
                          change SavedLocState.beq (.spilled off .w16) (.spilled eaOff .w64) = false
                          simp only [SavedLocState.beq, memWEq, Bool.and_false]
                      | w32 =>
                          change SavedLocState.beq (.spilled off .w32) (.spilled eaOff .w64) = false
                          simp only [SavedLocState.beq, memWEq, Bool.and_false]
                      | w128 =>
                          change SavedLocState.beq (.spilled off .w128) (.spilled eaOff .w64) = false
                          simp only [SavedLocState.beq, memWEq, Bool.and_false]
                      | w64 =>
                          by_cases hOff : off = eaOff
                          · subst hOff
                            have hMem := preservedMap_lookup_spilled_mem st.savedMap (.x ⟨idx.toNat, hLt⟩) off .w64 hLu
                            rw [← hSaved] at hMem
                            have hAny : (fst.savedMap.any fun x =>
                                match x.1, x.2 with
                                | .x g', .spilled off' _ => Nat.beq g'.val idx.toNat && intEqFast off' off
                                | _, _ => false) = true := by
                              rw [List.any_eq_true]
                              refine ⟨(.x ⟨idx.toNat, hLt⟩, .spilled off .w64), hMem, ?_⟩
                              simp [intEqFast_eq_beq]
                            have hContra : true = false := hAny.symm.trans hNotSaved
                            cases hContra
                          · have hBeq : (off == eaOff) = false := by simp [BEq.beq, hOff]
                            change ((off == eaOff) && memWEq .w64 .w64) = false
                            rw [hBeq]; rfl
            simp [hNotLu]
          · simp only [arm64GprLoc?, hLt, ↓reduceDIte]

private theorem reloadSingleReg_preserves_other (cc : CallConv Arm64Loc)
    {rt1 rt2 : Reg} {off1 off2 : Int} {st st1 : Arm64StepState}
    (hNe : rt1 ≠ rt2)
    (hR1 : reloadSingleReg cc rt1 off1 st = some st1)
    (hNone2 : reloadSingleReg cc rt2 off2 st = none) :
    reloadSingleReg cc rt2 off2 st1 = none := by
  have hLocNe : ∀ l1 l2, arm64GprLoc? rt1 = some l1 → arm64GprLoc? rt2 = some l2 → l1 ≠ l2 := by
    intro l1 l2 h1 h2 hEq
    subst hEq
    cases rt1 <;> cases rt2 <;> simp [arm64GprLoc?] at h1 h2
    rcases h1 with ⟨hLt1, h1'⟩
    rcases h2 with ⟨hLt2, h2'⟩
    have hEqV : _ = _ := congrArg (fun | .x f => f.val | _ => 0) (h1'.trans h2'.symm)
    exact hNe (congrArg Reg.gpr (BitVec.eq_of_toNat_eq hEqV))
  unfold reloadSingleReg at hR1 hNone2 ⊢
  cases hG2 : arm64GprLoc? rt2 with
  | none => rfl
  | some l2 =>
      rw [hG2] at hNone2; dsimp only at hNone2 ⊢
      cases hG1 : arm64GprLoc? rt1 with
      | none => rw [hG1] at hR1; cases hR1
      | some l1 =>
          rw [hG1] at hR1; dsimp only at hR1
          have hLNe := hLocNe l1 l2 hG1 hG2
          split at hR1
          · rename_i hC1
            simp only [Option.some.injEq] at hR1; subst hR1
            have hL1x30 : l1 = .x30 := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hC1; exact hC1.1.2
            have hL2Ne30 : l2 ≠ .x30 := fun h => hLNe (hL1x30.trans h.symm)
            rw [@decide_eq_false _ (arm64LocDecEq _ _) hL2Ne30] at hNone2 ⊢
            simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hNone2 ⊢
            split at hNone2
            · cases hNone2
            · rename_i hC2; simp only [hC2]
              rfl
          · split at hR1
            · simp only [Option.some.injEq] at hR1; subst hR1
              have hLuEq : @PreservedMap.lookup Arm64Loc arm64LocDecEq
                  (@PreservedMap.setState Arm64Loc arm64LocDecEq st.savedMap l1 .inReg) l2 =
                  @PreservedMap.lookup Arm64Loc arm64LocDecEq st.savedMap l2 := by
                induction st.savedMap with
                | nil => rfl
                | cons p rest ih =>
                    rcases p with ⟨k, s⟩
                    simp only [PreservedMap.setState, PreservedMap.lookup]
                    by_cases hk1 : k = l1
                    · subst hk1
                      simp only [↓reduceIte, PreservedMap.lookup]
                      have hk2 : ¬ (k = l2) := hLNe
                      simp [hk2]
                    · simp only [hk1, ↓reduceIte, PreservedMap.lookup]
                      by_cases hk2 : k = l2
                      · subst hk2; simp
                      · simp [hk2, ih]
              dsimp only
              rw [hLuEq]
              split at hNone2
              · cases hNone2
              · rename_i hC1'; simp only [hC1']
                split at hNone2
                · cases hNone2
                · rename_i hC2'; simp only [hC2']
                  rfl
            · cases hR1

private theorem checkArm64EpilogueLdrReload_none_of_false {fst : FastStepState} {st : Arm64StepState}
    (hRel : FastStepState.Rel fst st) (cc : CallConv Arm64Loc) (rt : Reg) (imm : BitVec 64)
    (addr : AddrMode)
    (hAddr : addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm)
    (hFalse : canBeEpilogueReloadReg fst (fst.spOffset + imm.toInt) rt = false) :
    checkArm64EpilogueLdrReload cc (.ldr .W64 .X64 false rt addr) st = none := by
  have hSp := hRel.2.1
  rw [hSp] at hFalse
  rcases hAddr with rfl | rfl <;> unfold checkArm64EpilogueLdrReload <;> dsimp only
  all_goals
    cases hG : arm64GprLoc? rt with
    | none => rfl
    | some l =>
        dsimp only
        rcases reloadSingleReg_or_hasInReg_of_false hRel cc rt (st.spOffset + imm.toInt) hFalse with hIn | hNone
        · simp [hIn l hG]
        · split
          · rfl
          · rw [hNone]

private theorem checkArm64EpilogueLdpReload_none_of_false {fst : FastStepState} {st : Arm64StepState}
    (hRel : FastStepState.Rel fst st) (cc : CallConv Arm64Loc) (rt1 rt2 : Reg) (imm : BitVec 64)
    (addr : AddrMode)
    (hAddr : addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm)
    (hFalse : (canBeEpilogueReloadReg fst (fst.spOffset + imm.toInt) rt1 &&
        canBeEpilogueReloadReg fst (fst.spOffset + imm.toInt + 8) rt2) = false) :
    checkArm64EpilogueLdpReload cc (.ldp .W64 false rt1 rt2 addr) st = none := by
  have hSp := hRel.2.1
  rw [hSp] at hFalse
  rcases hAddr with rfl | rfl <;> unfold checkArm64EpilogueLdpReload <;> dsimp only
  all_goals
    by_cases hEq : rt1 = rt2
    · simp [hEq]
    · simp only [decide_eq_false hEq, Bool.false_eq_true, ↓reduceIte]
      cases hG1 : arm64GprLoc? rt1 with
      | none => rfl
      | some l1 =>
          cases hG2 : arm64GprLoc? rt2 with
          | none => rfl
          | some l2 =>
              dsimp only
              simp only [Bool.and_eq_false_iff] at hFalse
              rcases hFalse with hF1 | hF2
              · rcases reloadSingleReg_or_hasInReg_of_false hRel cc rt1 (st.spOffset + imm.toInt) hF1 with hIn | hNone
                · simp [hIn l1 hG1]
                · split
                  · rfl
                  · rw [hNone]
              · rcases reloadSingleReg_or_hasInReg_of_false hRel cc rt2 (st.spOffset + imm.toInt + 8) hF2 with hIn | hNone
                · simp [hIn l2 hG2]
                · split
                  · rfl
                  · cases hR1 : reloadSingleReg cc rt1 (st.spOffset + imm.toInt) st with
                    | none => rfl
                    | some st1 =>
                        dsimp only
                        rw [reloadSingleReg_preserves_other cc hEq hR1 hNone]

/-! ## 3. Exact Split Recovery for `checkArm64MemExtInsnFast` -/

private theorem findArm64MemExtInsnSplitAux_of_minimal (cc : CallConv Arm64Loc)
    (localBaseOff? : Option Int) (insn : Instr) (st st' : Arm64StepState)
    (opsRest : List Op) :
    ∀ (rem revPref : List Op),
      checkArm64MemExtInsn cc localBaseOff? insn st (revPref.reverse ++ rem) = some st' →
      (∀ p q, revPref.reverse ++ rem ++ opsRest = p ++ q →
        p.length < (revPref.reverse ++ rem).length →
        checkArm64MemExtInsn cc localBaseOff? insn st p = none) →
      findArm64MemExtInsnSplitAux cc localBaseOff? insn st revPref (rem ++ opsRest) =
        some (st', revPref.reverse ++ rem, opsRest)
  | [], revPref, hSome, _ => by
      simp only [List.append_nil, List.nil_append] at hSome ⊢
      cases opsRest with
      | nil => simp [findArm64MemExtInsnSplitAux, hSome]
      | cons op more => simp [findArm64MemExtInsnSplitAux, hSome]
  | op :: rem, revPref, hSome, hMin => by
      simp only [List.cons_append, findArm64MemExtInsnSplitAux]
      have hNone : checkArm64MemExtInsn cc localBaseOff? insn st revPref.reverse = none :=
        hMin revPref.reverse (op :: (rem ++ opsRest))
          (by simp [List.append_assoc]) (by simp)
      rw [hNone]
      have hRec := findArm64MemExtInsnSplitAux_of_minimal cc localBaseOff? insn st st' opsRest
        rem (op :: revPref)
        (by simpa [List.reverse_cons, List.append_assoc] using hSome)
        (by
          intro p q hApp hLt
          exact hMin p q (by simpa [List.reverse_cons, List.append_assoc] using hApp)
            (by simpa [List.reverse_cons, List.append_assoc] using hLt))
      simpa [List.reverse_cons, List.append_assoc] using hRec

private theorem findArm64MemExtInsnSplit_of_fast (cc : CallConv Arm64Loc)
    (localBaseOff? : Option Int) (insn : Instr)
    {fst fst' : FastStepState} {st : Arm64StepState} {remOps opsRest : List Op}
    (hRel : FastStepState.Rel fst st)
    (hChk : checkArm64MemExtInsnFast cc localBaseOff? insn fst remOps = some (fst', opsRest)) :
    ∃ ops1 st', remOps = ops1 ++ opsRest ∧ FastStepState.Rel fst' st' ∧
      findArm64MemExtInsnSplit cc localBaseOff? insn st remOps = some (st', ops1, opsRest) := by
  rcases checkArm64MemExtInsnFast_sound cc localBaseOff? insn fst fst' st remOps opsRest hRel hChk with
    ⟨ops1, st', hApp, hRel', hSome, hMin⟩
  refine ⟨ops1, st', hApp, hRel', ?_⟩
  rw [hApp]
  unfold findArm64MemExtInsnSplit
  have h := findArm64MemExtInsnSplitAux_of_minimal cc localBaseOff? insn st st' opsRest ops1 []
    (by simpa using hSome) (by simpa [hApp] using hMin)
  simpa using h

private theorem checkSpillDemotePrefix_none_of_directAlloca
    (st : Arm64StepState) (spVar : VarId) (imm : BitVec 64) (mw : MemW) (ops : List Op)
    (hAll : isDirectAllocaMemHead ops = true) :
    checkSpillDemotePrefix st spVar imm mw ops = none := by
  unfold checkSpillDemotePrefix
  cases ops with
  | nil => simp [isDirectAllocaMemHead] at hAll
  | cons o1 r1 =>
      cases o1 with
      | pure p1 a1 =>
          cases p1 with
          | allocaAddr s o =>
              cases a1 with
              | nil =>
                  dsimp only
                  split
                  · cases r1 with
                    | nil => rfl
                    | cons o2 r2 =>
                        cases o2 with
                        | pure p2 a2 =>
                            cases p2 with
                            | const w2 v2 =>
                                cases w2 with
                                | w64 =>
                                    cases a2 with
                                    | nil =>
                                        cases r2 with
                                        | nil =>
                                            simp [stripPrefixOps?, arm64OpEq, arm64CorePureOpEq, arm64NatListEq]
                                            cases arm64BvEqFast v2 imm <;> rfl
                                        | cons o3 r3 =>
                                            have hStrip : stripPrefixOps? (o3 :: r3)
                                                (.pure (.bin .add .w64) [spVar + 2, 0] ::
                                                  .pure (.cmp .eq .w64) [2, 0] :: .assert 0 :: spAlignAssertOps (spVar + 4)) = none := by
                                              cases o3 with
                                              | pure p3 a3 =>
                                                  cases p3 with
                                                  | bin bo3 w3 =>
                                                      cases bo3 with
                                                      | add =>
                                                          cases w3 with
                                                          | w64 => simp [isDirectAllocaMemHead] at hAll
                                                          | w8 | w16 | w32 => rfl
                                                      | _ => rfl
                                                  | _ => rfl
                                              | _ => rfl
                                            simp only [List.cons_append]
                                            rw [stripPrefixOps?]
                                            simp only [arm64OpEq, arm64CorePureOpEq, arm64NatListEq, Bool.and_true]
                                            cases arm64BvEqFast v2 imm <;> simp [hStrip]
                                    | cons _ _ =>
                                        simp [stripPrefixOps?, arm64OpEq, arm64CorePureOpEq, arm64NatListEq]
                                | w8 | w16 | w32 =>
                                    simp [stripPrefixOps?, arm64OpEq, arm64CorePureOpEq]
                            | _ =>
                                simp [stripPrefixOps?, arm64OpEq, arm64CorePureOpEq]
                        | _ =>
                            simp [stripPrefixOps?, arm64OpEq]
                  · rfl
              | cons _ _ => simp [isDirectAllocaMemHead] at hAll
          | _ => simp [isDirectAllocaMemHead] at hAll
      | _ => simp [isDirectAllocaMemHead] at hAll

private theorem checkAddrOps_none_of_directAlloca
    (st : Arm64StepState) (imm : BitVec 64) (mw : MemW) (addr : AddrMode) (ops : List Op)
    (hAddr : addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm)
    (hAll : isDirectAllocaMemHead ops = true) :
    checkAddrOps st addr mw ops = none := by
  have hHead : ∃ s o rest, ops = .pure (.allocaAddr s o) [] :: rest := by
    cases ops with
    | nil => simp [isDirectAllocaMemHead] at hAll
    | cons o1 r1 =>
        cases o1 with
        | pure p1 a1 =>
            cases p1 with
            | allocaAddr s o =>
                cases a1 with
                | nil => exact ⟨s, o, r1, rfl⟩
                | cons _ _ => simp [isDirectAllocaMemHead] at hAll
            | _ => simp [isDirectAllocaMemHead] at hAll
        | _ => simp [isDirectAllocaMemHead] at hAll
  rcases hHead with ⟨s, o, rest, hOps⟩
  rcases hAddr with rfl | rfl <;> (
    simp only [checkAddrOps]
    cases hLu : lookupRegOps st.locMap .sp with
    | none => rfl
    | some v =>
        rcases v with ⟨bOps, kb, bVar⟩
        have hBops : bOps = [] := by
          unfold lookupRegOps at hLu
          cases hM : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap .sp with
          | none => simp [arm64RegOrSpLoc?, hM] at hLu
          | some _ => simp [arm64RegOrSpLoc?, hM] at hLu; exact hLu.1
        subst hBops
        dsimp only
        rw [checkSpillDemotePrefix_none_of_directAlloca st bVar imm mw ops hAll]
        dsimp only
        rw [hOps]
        split <;> simp [baseSpOps, spAlignAssertOps, matchOpsPrefix, stripPrefixOps?, arm64OpEq, arm64CorePureOpEq])

private theorem isDirectAllocaMemHead_take (ops : List Op) (n : Nat) (hn : 3 ≤ n)
    (hAll : isDirectAllocaMemHead ops = true) :
    isDirectAllocaMemHead (ops.take n) = true := by
  cases ops with
  | nil => simp [isDirectAllocaMemHead] at hAll
  | cons o1 r1 =>
      cases n with
      | zero => omega
      | succ n1 =>
          cases r1 with
          | nil => simpa using hAll
          | cons o2 r2 =>
              cases n1 with
              | zero => omega
              | succ n2 =>
                  cases r2 with
                  | nil => simpa using hAll
                  | cons o3 r3 =>
                      cases n2 with
                      | zero => omega
                      | succ n3 =>
                          cases o1 with
                          | pure p1 a1 =>
                              cases p1 with
                              | allocaAddr s o =>
                                  cases a1 with
                                  | nil =>
                                      cases o2 with
                                      | pure p2 a2 =>
                                          cases p2 with
                                          | const w2 v2 =>
                                              cases w2 with
                                              | w64 =>
                                                  cases a2 with
                                                  | nil =>
                                                      cases o3 with
                                                      | pure p3 a3 =>
                                                          cases p3 with
                                                          | bin bo3 w3 =>
                                                              cases bo3 with
                                                              | add =>
                                                                  cases w3 with
                                                                  | w64 => simp [isDirectAllocaMemHead] at hAll
                                                                  | w8 | w16 | w32 => rfl
                                                              | _ => rfl
                                                          | _ => rfl
                                                      | _ => rfl
                                                  | cons _ _ => rfl
                                              | _ => rfl
                                          | _ => rfl
                                      | _ => rfl
                                  | cons _ _ => simp [isDirectAllocaMemHead] at hAll
                              | _ => simp [isDirectAllocaMemHead] at hAll
                          | _ => simp [isDirectAllocaMemHead] at hAll

private theorem findArm64InsnSplitFast_none_of_directAlloca (cc : CallConv Arm64Loc)
    (st : Arm64StepState) (insn : Instr) (remOps : List Op)
    (hAll : isDirectAllocaMemHead remOps = true)
    (hMem : (∃ sz rt imm, insn = .str sz rt (.Offset .sp imm) ∨ insn = .str sz rt (.UnscaledOffset .sp imm)) ∨
            (∃ w sz s rt imm, insn = .ldr w sz s rt (.Offset .sp imm) ∨ insn = .ldr w sz s rt (.UnscaledOffset .sp imm)) ∨
            (∃ sz vt imm, insn = .ldrSimd sz vt (.Offset .sp imm) ∨ insn = .ldrSimd sz vt (.UnscaledOffset .sp imm)) ∨
            (∃ sz vt imm, insn = .strSimd sz vt (.Offset .sp imm) ∨ insn = .strSimd sz vt (.UnscaledOffset .sp imm)) ∨
            (∃ sz v1 v2 imm, insn = .ldpSimd sz v1 v2 (.Offset .sp imm) ∨ insn = .ldpSimd sz v1 v2 (.UnscaledOffset .sp imm)) ∨
            (∃ sz v1 v2 imm, insn = .stpSimd sz v1 v2 (.Offset .sp imm) ∨ insn = .stpSimd sz v1 v2 (.UnscaledOffset .sp imm))) :
    findArm64InsnSplitFast .erased cc 0#64 insn st remOps = none := by
  have hHead : ∃ s o rest, remOps = .pure (.allocaAddr s o) [] :: rest := by
    cases remOps with
    | nil => simp [isDirectAllocaMemHead] at hAll
    | cons o1 r1 =>
        cases o1 with
        | pure p1 a1 =>
            cases p1 with
            | allocaAddr s o =>
                cases a1 with
                | nil => exact ⟨s, o, r1, rfl⟩
                | cons _ _ => simp [isDirectAllocaMemHead] at hAll
            | _ => simp [isDirectAllocaMemHead] at hAll
        | _ => simp [isDirectAllocaMemHead] at hAll
  rcases hHead with ⟨s, o, rest, hOps⟩
  have hPref : ∀ addr imm, (addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm) →
      arm64SplitAddrPrefLen? st addr remOps = if st.spills.isEmpty then none else some 10 := by
    intro addr imm hA
    rcases hA with rfl | rfl <;> (rw [hOps]; simp [arm64SplitAddrPrefLen?])
  have hSplitTake : ∀ (k : Nat) (ops pref tail : List Op),
      arm64SplitAtNat k ops = some (pref, tail) → pref = ops.take k := by
    intro k
    induction k with
    | zero =>
        intro ops pref tail h
        simp [arm64SplitAtNat] at h
        exact h.1
    | succ k ih =>
        intro ops pref tail h
        cases ops with
        | nil => simp [arm64SplitAtNat] at h
        | cons o os =>
            simp only [arm64SplitAtNat] at h
            cases hRec : arm64SplitAtNat k os with
            | none => rw [hRec] at h; cases h
            | some p =>
                rcases p with ⟨p1, t1⟩
                rw [hRec] at h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                simp [ih os p1 t1 hRec]
  have hExactNone : ∀ (chk : List Op → Option Arm64StepState) (k : Nat),
      (∀ pref, isDirectAllocaMemHead pref = true → chk pref = none) →
      3 ≤ k → arm64SplitAtExact chk k remOps = none := by
    intro chk k hChk hk
    unfold arm64SplitAtExact
    cases hSp : arm64SplitAtNat k remOps with
    | none => rfl
    | some p =>
        rcases p with ⟨pref, more⟩
        have hP : pref = remOps.take k := hSplitTake k remOps pref more hSp
        subst hP
        simp [hChk _ (isDirectAllocaMemHead_take remOps k hk hAll)]
  rcases hMem with ⟨sz, rt, imm, hI⟩ | ⟨w, sz, signed, rt, imm, hI⟩ |
    ⟨sz, vt, imm, hI⟩ | ⟨sz, vt, imm, hI⟩ | ⟨sz, v1, v2, imm, hI⟩ | ⟨sz, v1, v2, imm, hI⟩
  · rcases hI with rfl | rfl <;> (
      simp only [findArm64InsnSplitFast, arm64SplitAddrExact]
      rw [hPref _ imm (by simp)]
      cases st.spills.isEmpty
      · exact hExactNone _ _ (fun pref hp => by
          unfold checkStrInsn
          rw [checkAddrOps_none_of_directAlloca st imm _ _ pref (by simp) hp]) (by omega)
      · rfl)
  · rcases hI with rfl | rfl <;> (
      simp only [findArm64InsnSplitFast, arm64SplitAddrExact]
      rw [hPref _ imm (by simp)]
      cases st.spills.isEmpty
      · exact hExactNone _ _ (fun pref hp => by
          unfold checkLdrInsn
          rw [checkAddrOps_none_of_directAlloca st imm _ _ pref (by simp) hp]) (by omega)
      · rfl)
  · rcases hI with rfl | rfl <;> (
      simp only [findArm64InsnSplitFast, arm64SplitAddrExact]
      rw [hPref _ imm (by simp)]
      cases st.spills.isEmpty
      · exact hExactNone _ _ (fun pref hp => by
          unfold checkLdrSimdInsn; dsimp only
          rw [checkAddrOps_none_of_directAlloca st imm _ _ pref (by simp) hp]) (by omega)
      · rfl)
  · rcases hI with rfl | rfl <;> (
      simp only [findArm64InsnSplitFast, arm64SplitAddrExact]
      rw [hPref _ imm (by simp)]
      cases st.spills.isEmpty
      · exact hExactNone _ _ (fun pref hp => by
          unfold checkStrSimdInsn; dsimp only
          rw [checkAddrOps_none_of_directAlloca st imm _ _ pref (by simp) hp]) (by omega)
      · rfl)
  · rcases hI with rfl | rfl <;> (
      simp only [findArm64InsnSplitFast, arm64SplitAddrExact]
      rw [hPref _ imm (by simp)]
      cases st.spills.isEmpty
      · exact hExactNone _ _ (fun pref hp => by
          unfold checkLdpSimdInsn; dsimp only
          rw [checkAddrOps_none_of_directAlloca st imm _ _ pref (by simp) hp]) (by omega)
      · rfl)
  · rcases hI with rfl | rfl <;> (
      simp only [findArm64InsnSplitFast, arm64SplitAddrExact]
      rw [hPref _ imm (by simp)]
      cases st.spills.isEmpty
      · exact hExactNone _ _ (fun pref hp => by
          unfold checkStpSimdInsn; dsimp only
          rw [checkAddrOps_none_of_directAlloca st imm _ _ pref (by simp) hp]) (by omega)
      · rfl)

private theorem findArm64InsnSplitFast_none_addSubImm_alloca (cc : CallConv Arm64Loc)
    (idx : BitVec 5) (imm12 : BitVec 12) (shift12 : Bool) (st : Arm64StepState) (remOps : List Op)
    (hNe31 : idx ≠ 31#5) (hAll : isAllocaOpHead remOps = true) :
    findArm64InsnSplitFast .erased cc 0#64 (.addSubImm .W64 .ADD (.gpr idx) .sp imm12 shift12) st remOps = none := by
  cases remOps with
  | nil => simp [isAllocaOpHead] at hAll
  | cons o os =>
      cases o with
      | pure pop args =>
          cases pop with
          | allocaAddr _ _ =>
              cases args with
              | nil =>
                  unfold findArm64InsnSplitFast arm64SplitAddSubImm
                  simp [arm64IsZr, hNe31]
              | cons _ _ => simp [isAllocaOpHead] at hAll
          | _ => simp [isAllocaOpHead] at hAll
      | _ => simp [isAllocaOpHead] at hAll

/-! ## 4. Soundness of `checkArm64AtomNonRelocStepSuperFast` -/

private theorem fastStepState_rel_toStepState_equiv {fst : FastStepState} {st : Arm64StepState}
    (hRel : FastStepState.Rel fst st) : StepStateEquiv fst.toStepState st := by
  rcases hRel with ⟨hLoc, hSp, hSaved, _, hRet, hSpills⟩
  exact ⟨fun l => (FastLocMap.rel_toList hLoc.1 |>.2 l).symm.trans (hLoc.2 l),
    hSp, hSaved, hRet, hSpills⟩

private theorem fallbackNonRelocStep_sound
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (localBaseOff : Option Int) (anyBlkD64 forbidTpidr : Bool)
    (n curOff : Nat) (b : Bytes4) (remRest : List (BitVec 8))
    (insn : Instr) {fst : FastStepState} {st : Arm64StepState}
    (freeSlots : List Int) (d64Spills : List (Arm64Loc × Int)) (remOps : List Op)
    (hRel : FastStepState.Rel fst st) :
    (∀ fst' fs' d64' opsRest,
      fallbackNonRelocStep atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
        n curOff b remRest insn fst freeSlots d64Spills remOps = .step1 fst' fs' d64' opsRest →
      ∃ st', FastStepState.Rel fst' st' ∧
        checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
          n curOff (word32Of4Bytes b) remRest insn st freeSlots d64Spills remOps =
          .step1 st' fs' d64' opsRest) ∧
    (∀ remRest20 fst' opsRest,
      fallbackNonRelocStep atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
        n curOff b remRest insn fst freeSlots d64Spills remOps = .probe5 remRest20 fst' opsRest →
      ∃ st', FastStepState.Rel fst' st' ∧
        checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
          n curOff (word32Of4Bytes b) remRest insn st freeSlots d64Spills remOps =
          .probe5 remRest20 st' opsRest) ∧
    (∀ extra remAfter fst' fs',
      fallbackNonRelocStep atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
        n curOff b remRest insn fst freeSlots d64Spills remOps = .goMulti extra remAfter fst' fs' →
      ∃ st', FastStepState.Rel fst' st' ∧
        checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
          n curOff (word32Of4Bytes b) remRest insn st freeSlots d64Spills remOps =
          .goMulti extra remAfter st' fs') := by
  have hEq := checkArm64AtomNonRelocStepFast_equiv (fastStepState_rel_toStepState_equiv hRel)
    atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr n curOff (word32Of4Bytes b)
    remRest insn freeSlots d64Spills remOps
  unfold fallbackNonRelocStep
  generalize hRes2 : checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
      n curOff (word32Of4Bytes b) remRest insn st freeSlots d64Spills remOps = r2 at hEq ⊢
  cases hRes1 : checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
      n curOff (word32Of4Bytes b) remRest insn fst.toStepState freeSlots d64Spills remOps <;>
    rw [hRes1] at hEq
  · cases hEq with
    | step1 hStEq =>
        refine ⟨?_, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
        intro fst' fs' d64' opsRest h
        injection h with h1 h2 h3 h4; subst h1 h2 h3 h4
        rename_i st1 _ _ _ st2
        refine ⟨st2, ?_, rfl⟩
        have hRel1 := FastStepState.rel_ofStepState st1
        have hLocEq : ∀ l, @LocMap.lookup Arm64Loc arm64LocDecEq st1.locMap l =
            @LocMap.lookup Arm64Loc arm64LocDecEq st2.locMap l := hStEq.locEq
        exact ⟨⟨hRel1.1.1, fun l => (hRel1.1.2 l).trans (hLocEq l)⟩,
          hRel1.2.1.trans hStEq.spEq, hRel1.2.2.1.trans hStEq.savedEq,
          hRel1.2.2.2.1.trans (congrArg savedInRegMask hStEq.savedEq),
          hRel1.2.2.2.2.1.trans hStEq.retEq, hRel1.2.2.2.2.2.trans hStEq.spillsEq⟩
  · cases hEq with
    | probe5 hStEq =>
        refine ⟨fun _ _ _ _ h => (nomatch h), ?_, fun _ _ _ _ h => (nomatch h)⟩
        intro remRest20 fst' opsRest h
        injection h with h1 h2 h3; subst h1 h2 h3
        rename_i _ st1 _ st2
        refine ⟨st2, ?_, rfl⟩
        have hRel1 := FastStepState.rel_ofStepState st1
        have hLocEq : ∀ l, @LocMap.lookup Arm64Loc arm64LocDecEq st1.locMap l =
            @LocMap.lookup Arm64Loc arm64LocDecEq st2.locMap l := hStEq.locEq
        exact ⟨⟨hRel1.1.1, fun l => (hRel1.1.2 l).trans (hLocEq l)⟩,
          hRel1.2.1.trans hStEq.spEq, hRel1.2.2.1.trans hStEq.savedEq,
          hRel1.2.2.2.1.trans (congrArg savedInRegMask hStEq.savedEq),
          hRel1.2.2.2.2.1.trans hStEq.retEq, hRel1.2.2.2.2.2.trans hStEq.spillsEq⟩
  · cases hEq with
    | goMulti hStEq =>
        refine ⟨fun _ _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), ?_⟩
        intro extra remAfter fst' fs' h
        injection h with h1 h2 h3 h4; subst h1 h2 h3 h4
        rename_i _ _ st1 _ st2
        refine ⟨st2, ?_, rfl⟩
        have hRel1 := FastStepState.rel_ofStepState st1
        have hLocEq : ∀ l, @LocMap.lookup Arm64Loc arm64LocDecEq st1.locMap l =
            @LocMap.lookup Arm64Loc arm64LocDecEq st2.locMap l := hStEq.locEq
        exact ⟨⟨hRel1.1.1, fun l => (hRel1.1.2 l).trans (hLocEq l)⟩,
          hRel1.2.1.trans hStEq.spEq, hRel1.2.2.1.trans hStEq.savedEq,
          hRel1.2.2.2.1.trans (congrArg savedInRegMask hStEq.savedEq),
          hRel1.2.2.2.2.1.trans hStEq.retEq, hRel1.2.2.2.2.2.trans hStEq.spillsEq⟩
  · cases hEq with
    | fail => exact ⟨fun _ _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩

private theorem fastStepState_rel_of_stepState_equiv {st1 st2 : Arm64StepState}
    (hEq : StepStateEquiv st1 st2) :
    FastStepState.Rel (FastStepState.ofStepState st1) st2 := by
  have hRel1 := FastStepState.rel_ofStepState st1
  have hLocEq : ∀ l, @LocMap.lookup Arm64Loc arm64LocDecEq st1.locMap l =
      @LocMap.lookup Arm64Loc arm64LocDecEq st2.locMap l := hEq.locEq
  exact ⟨⟨hRel1.1.1, fun l => (hRel1.1.2 l).trans (hLocEq l)⟩,
    hRel1.2.1.trans hEq.spEq, hRel1.2.2.1.trans hEq.savedEq,
    hRel1.2.2.2.1.trans (congrArg savedInRegMask hEq.savedEq),
    hRel1.2.2.2.2.1.trans hEq.retEq, hRel1.2.2.2.2.2.trans hEq.spillsEq⟩

private theorem checkArm64AtomNonRelocStepSuperFast_sound
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (localBaseOff : Option Int) (anyBlkD64 forbidTpidr : Bool)
    (n curOff : Nat) (b : Bytes4) (remRest : List (BitVec 8))
    (insn : Instr) {fst : FastStepState} {st : Arm64StepState}
    (freeSlots : List Int) (d64Spills : List (Arm64Loc × Int)) (remOps : List Op)
    (hRel : FastStepState.Rel fst st) :
    (∀ fst' fs' d64' opsRest,
      checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
        n curOff b remRest insn fst freeSlots d64Spills remOps = .step1 fst' fs' d64' opsRest →
      ∃ st', FastStepState.Rel fst' st' ∧
        checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
          n curOff (word32Of4Bytes b) remRest insn st freeSlots d64Spills remOps =
          .step1 st' fs' d64' opsRest) ∧
    (∀ remRest20 fst' opsRest,
      checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
        n curOff b remRest insn fst freeSlots d64Spills remOps = .probe5 remRest20 fst' opsRest →
      ∃ st', FastStepState.Rel fst' st' ∧
        checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
          n curOff (word32Of4Bytes b) remRest insn st freeSlots d64Spills remOps =
          .probe5 remRest20 st' opsRest) ∧
    (∀ extra remAfter fst' fs',
      checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
        n curOff b remRest insn fst freeSlots d64Spills remOps = .goMulti extra remAfter fst' fs' →
      ∃ st', FastStepState.Rel fst' st' ∧
        checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
          n curOff (word32Of4Bytes b) remRest insn st freeSlots d64Spills remOps =
          .goMulti extra remAfter st' fs') := by
  have hFb := fallbackNonRelocStep_sound atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
    n curOff b remRest insn freeSlots d64Spills remOps hRel
  have ofAlu : ∀ (hRef : checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
      n curOff (word32Of4Bytes b) remRest insn st freeSlots d64Spills remOps =
      match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
      | some (st', _, opsRest) => .step1 st' freeSlots d64Spills opsRest
      | none => .fail)
      (hSup : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
        n curOff b remRest insn fst freeSlots d64Spills remOps =
        match checkArm64AluInsnFast .erased cc insn fst remOps with
        | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
        | none => .fail),
      (∀ fst' fs' d64' opsRest,
        checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
          n curOff b remRest insn fst freeSlots d64Spills remOps = .step1 fst' fs' d64' opsRest →
        ∃ st', FastStepState.Rel fst' st' ∧
          checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
            n curOff (word32Of4Bytes b) remRest insn st freeSlots d64Spills remOps =
            .step1 st' fs' d64' opsRest) ∧
      (∀ remRest20 fst' opsRest,
        checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
          n curOff b remRest insn fst freeSlots d64Spills remOps = .probe5 remRest20 fst' opsRest →
        ∃ st', FastStepState.Rel fst' st' ∧
          checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
            n curOff (word32Of4Bytes b) remRest insn st freeSlots d64Spills remOps =
            .probe5 remRest20 st' opsRest) ∧
      (∀ extra remAfter fst' fs',
        checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
          n curOff b remRest insn fst freeSlots d64Spills remOps = .goMulti extra remAfter fst' fs' →
        ∃ st', FastStepState.Rel fst' st' ∧
          checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
            n curOff (word32Of4Bytes b) remRest insn st freeSlots d64Spills remOps =
            .goMulti extra remAfter st' fs') := by
    intro hRef hSup
    rw [hRef, hSup]
    cases hA : checkArm64AluInsnFast .erased cc insn fst remOps with
    | none => exact ⟨fun _ _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
    | some p =>
        rcases p with ⟨fst1, ops1⟩
        rcases checkArm64AluInsnFast_findSplit .erased cc insn hRel hA with ⟨_, st', _, hRel', hSp⟩
        refine ⟨?_, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
        intro fst' fs' d64' opsRest h
        injection h with h1 h2 h3 h4; subst h1 h2 h3 h4
        exact ⟨st', hRel', by rw [hSp]⟩
  have ofFlags : ∀ (hRef : checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
      n curOff (word32Of4Bytes b) remRest insn st freeSlots d64Spills remOps =
      match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
      | some (st', _, opsRest) => .step1 st' freeSlots d64Spills opsRest
      | none => .fail)
      (hSup : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
        n curOff b remRest insn fst freeSlots d64Spills remOps =
        match checkArm64FlagsInsnFast .erased cc insn fst remOps with
        | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
        | none => .fail),
      (∀ fst' fs' d64' opsRest,
        checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
          n curOff b remRest insn fst freeSlots d64Spills remOps = .step1 fst' fs' d64' opsRest →
        ∃ st', FastStepState.Rel fst' st' ∧
          checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
            n curOff (word32Of4Bytes b) remRest insn st freeSlots d64Spills remOps =
            .step1 st' fs' d64' opsRest) ∧
      (∀ remRest20 fst' opsRest,
        checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
          n curOff b remRest insn fst freeSlots d64Spills remOps = .probe5 remRest20 fst' opsRest →
        ∃ st', FastStepState.Rel fst' st' ∧
          checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
            n curOff (word32Of4Bytes b) remRest insn st freeSlots d64Spills remOps =
            .probe5 remRest20 st' opsRest) ∧
      (∀ extra remAfter fst' fs',
        checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
          n curOff b remRest insn fst freeSlots d64Spills remOps = .goMulti extra remAfter fst' fs' →
        ∃ st', FastStepState.Rel fst' st' ∧
          checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
            n curOff (word32Of4Bytes b) remRest insn st freeSlots d64Spills remOps =
            .goMulti extra remAfter st' fs') := by
    intro hRef hSup
    rw [hRef, hSup]
    cases hF : checkArm64FlagsInsnFast .erased cc insn fst remOps with
    | none => exact ⟨fun _ _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
    | some p =>
        rcases p with ⟨fst1, ops1⟩
        rcases checkArm64FlagsInsnFast_findSplit .erased cc insn hRel hF with ⟨_, st', _, hRel', hSp⟩
        refine ⟨?_, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
        intro fst' fs' d64' opsRest h
        injection h with h1 h2 h3 h4; subst h1 h2 h3 h4
        exact ⟨st', hRel', by rw [hSp]⟩
  have ofMem : ∀ (hRef : checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
      n curOff (word32Of4Bytes b) remRest insn st freeSlots d64Spills remOps =
      match findArm64InsnSplitFast .erased cc 0#64 insn st remOps with
      | some (st', _, opsRest) => .step1 st' freeSlots d64Spills opsRest
      | none => .fail)
      (hSup : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
        n curOff b remRest insn fst freeSlots d64Spills remOps =
        match checkArm64MemOrSimdFast cc insn fst remOps with
        | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
        | none => .fail),
      (∀ fst' fs' d64' opsRest,
        checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
          n curOff b remRest insn fst freeSlots d64Spills remOps = .step1 fst' fs' d64' opsRest →
        ∃ st', FastStepState.Rel fst' st' ∧
          checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
            n curOff (word32Of4Bytes b) remRest insn st freeSlots d64Spills remOps =
            .step1 st' fs' d64' opsRest) ∧
      (∀ remRest20 fst' opsRest,
        checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
          n curOff b remRest insn fst freeSlots d64Spills remOps = .probe5 remRest20 fst' opsRest →
        ∃ st', FastStepState.Rel fst' st' ∧
          checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
            n curOff (word32Of4Bytes b) remRest insn st freeSlots d64Spills remOps =
            .probe5 remRest20 st' opsRest) ∧
      (∀ extra remAfter fst' fs',
        checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
          n curOff b remRest insn fst freeSlots d64Spills remOps = .goMulti extra remAfter fst' fs' →
        ∃ st', FastStepState.Rel fst' st' ∧
          checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
            n curOff (word32Of4Bytes b) remRest insn st freeSlots d64Spills remOps =
            .goMulti extra remAfter st' fs') := by
    intro hRef hSup
    rw [hRef, hSup]
    cases hM : checkArm64MemOrSimdFast cc insn fst remOps with
    | none => exact ⟨fun _ _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
    | some p =>
        rcases p with ⟨fst1, ops1⟩
        rcases checkArm64MemOrSimdFast_findSplit cc insn fst fst1 st remOps ops1 hRel hM with
          ⟨_, st', _, hRel', hSp⟩
        refine ⟨?_, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
        intro fst' fs' d64' opsRest h
        injection h with h1 h2 h3 h4; subst h1 h2 h3 h4
        exact ⟨st', hRel', by rw [hSp]⟩
  cases insn with
  | nop | hint _ | prfm _ _ | prfmLit _ _ | barrier _ _
  | dataProc1 _ _ _ _ | dataProc2 _ _ _ _ _ | dataProc3 _ _ _ _ _ _
  | bitfield _ _ _ _ _ _ | extr _ _ _ _ _ | simdImmShift _ _ _ _ _ _ _
  | fmovGprVec _ _ _ _ _ | fpDataProc1 _ _ _ _ | fpDataProc2 _ _ _ _ _
  | fpDataProc3 _ _ _ _ _ _ | fpImm _ _ _ | fpCompare _ _ _ _
  | fpCondCompare _ _ _ _ _ _ | fpFixedConv _ _ _ _ _ _
  | simdFabdScalar _ _ _ _ | simdIntToFpScalar _ _ _ _ | simdFpToIntScalar _ _ _ _
  | simdThreeSame _ _ _ _ _ _ _ | simdTwoRegMisc _ _ _ _ _ _
  | simdAcrossLanes _ _ _ _ _ _ | simdPermute _ _ _ _ _ _
  | simdExt _ _ _ _ _ | simdAddpScalar _ _ | simdTbl _ _ _ _ _ _
  | simdDupScalar _ _ _ | simdThreeDiff _ _ _ _ _ _ _ =>
      exact ofAlu rfl rfl
  | addSubImm w op rd rn imm12 shift12 =>
      cases w with
      | W32 =>
          cases op with
          | ADD | SUB => exact ofAlu rfl rfl
          | ADDS | SUBS => exact ofFlags rfl rfl
      | W64 =>
          cases rn with
          | gpr _ | xzr =>
              cases op with
              | ADD | SUB => exact ofAlu rfl rfl
              | ADDS | SUBS => exact ofFlags rfl rfl
          | sp =>
              cases op with
              | SUB | ADDS | SUBS => exact hFb
              | ADD =>
                  cases rd with
                  | sp | xzr => exact hFb
                  | gpr idx =>
                      cases hCond : (!Nat.beq idx.toNat 31 && isAllocaOpHead remOps) with
                      | false =>
                          have hSup : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                              n curOff b remRest (.addSubImm .W64 .ADD (.gpr idx) .sp imm12 shift12) fst freeSlots d64Spills remOps =
                              fallbackNonRelocStep atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                                n curOff b remRest (.addSubImm .W64 .ADD (.gpr idx) .sp imm12 shift12) fst freeSlots d64Spills remOps := by
                            simp only [checkArm64AtomNonRelocStepSuperFast, hCond, Bool.false_eq_true, ↓reduceIte]
                          rw [hSup]; exact hFb
                      | true =>
                          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
                          rcases hCond with ⟨hNot31, hAll⟩
                          cases hExt : checkArm64MemExtInsnFast cc localBaseOff (.addSubImm .W64 .ADD (.gpr idx) .sp imm12 shift12) fst remOps with
                          | none =>
                              have hSup : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                                  n curOff b remRest (.addSubImm .W64 .ADD (.gpr idx) .sp imm12 shift12) fst freeSlots d64Spills remOps =
                                  fallbackNonRelocStep atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                                    n curOff b remRest (.addSubImm .W64 .ADD (.gpr idx) .sp imm12 shift12) fst freeSlots d64Spills remOps := by
                                simp only [checkArm64AtomNonRelocStepSuperFast, hNot31, Bool.not_false, hAll, Bool.and_self, ↓reduceIte, hExt]
                              rw [hSup]; exact hFb
                          | some p =>
                              rcases p with ⟨fst1, ops1⟩
                              have hSup : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                                  n curOff b remRest (.addSubImm .W64 .ADD (.gpr idx) .sp imm12 shift12) fst freeSlots d64Spills remOps =
                                  .step1 fst1 freeSlots d64Spills ops1 := by
                                simp only [checkArm64AtomNonRelocStepSuperFast, hNot31, Bool.not_false, hAll, Bool.and_self, ↓reduceIte, hExt]
                              rw [hSup]
                              rcases findArm64MemExtInsnSplit_of_fast cc localBaseOff _ hRel hExt with ⟨_, st', _, hRel', hSp⟩
                              have hNe31 : idx ≠ 31#5 := by
                                intro h31; subst h31; cases hNot31
                              have hNoFast := findArm64InsnSplitFast_none_addSubImm_alloca cc idx imm12 shift12 st remOps hNe31 hAll
                              refine ⟨?_, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
                              intro fst' fs' d64' opsRest h
                              injection h with h1 h2 h3 h4; subst h1 h2 h3 h4
                              exact ⟨st', hRel', by simp only [checkArm64AtomNonRelocStepFast, checkArm64AtomNoRelocStepFast, hNoFast, hSp]⟩
  | addSubExt w op rd rn rm ext amt =>
      cases w with
      | W32 =>
          cases op with
          | ADD | SUB => exact ofAlu rfl rfl
          | ADDS | SUBS => exact ofFlags rfl rfl
      | W64 =>
          cases rn with
          | sp => exact hFb
          | gpr _ | xzr =>
              cases op with
              | ADD | SUB => exact ofAlu rfl rfl
              | ADDS | SUBS => exact ofFlags rfl rfl
  | addSubShift w op rd rn rm sh amt =>
      cases op with
      | ADD | SUB => exact ofAlu rfl rfl
      | ADDS | SUBS => exact ofFlags rfl rfl
  | logicalImm w op rd rn mask =>
      cases op with
      | ANDS | BICS => exact ofFlags rfl rfl
      | AND | ORR | EOR | BIC | ORN | EON => exact ofAlu rfl rfl
  | logicalShift w op rd rn rm sh amt =>
      cases op with
      | ANDS | BICS => exact ofFlags rfl rfl
      | AND | ORR | EOR | BIC | ORN | EON => exact ofAlu rfl rfl
  | addSubCarry _ _ _ _ _ | condCompareReg _ _ _ _ _ _ | condCompareImm _ _ _ _ _ _
  | condSelect _ _ _ _ _ _ | fpCondSelect _ _ _ _ _ =>
      exact ofFlags rfl rfl
  | moveWide w op rd imm16 hw =>
      cases op with
      | MOVN => cases w <;> cases rd <;> exact ofAlu rfl rfl
      | MOVZ =>
          cases w with
          | W32 => exact ofAlu rfl rfl
          | W64 =>
              cases rd with
              | sp | xzr => exact ofAlu rfl rfl
              | gpr r =>
                  cases h27 : (r == 27#5) with
                  | true =>
                      have hSup : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                          n curOff b remRest (.moveWide .W64 .MOVZ (.gpr r) imm16 hw) fst freeSlots d64Spills remOps =
                          fallbackNonRelocStep atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                            n curOff b remRest (.moveWide .W64 .MOVZ (.gpr r) imm16 hw) fst freeSlots d64Spills remOps := by
                        simp only [checkArm64AtomNonRelocStepSuperFast, h27, ↓reduceIte]
                      rw [hSup]; exact hFb
                  | false =>
                      exact ofAlu
                        (by unfold checkArm64AtomNonRelocStepFast; dsimp only; rw [h27]; rfl)
                        (by unfold checkArm64AtomNonRelocStepSuperFast; dsimp only; rw [h27]; rfl)
      | MOVK =>
          cases hA : checkArm64AluInsnFast .erased cc (.moveWide w .MOVK rd imm16 hw) fst remOps with
          | none =>
              have hSup : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                  n curOff b remRest (.moveWide w .MOVK rd imm16 hw) fst freeSlots d64Spills remOps =
                  fallbackNonRelocStep atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                    n curOff b remRest (.moveWide w .MOVK rd imm16 hw) fst freeSlots d64Spills remOps := by
                simp only [checkArm64AtomNonRelocStepSuperFast, hA]
              rw [hSup]; exact hFb
          | some p =>
              rcases p with ⟨fst1, ops1⟩
              have hSup : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                  n curOff b remRest (.moveWide w .MOVK rd imm16 hw) fst freeSlots d64Spills remOps =
                  .step1 fst1 freeSlots d64Spills ops1 := by
                simp only [checkArm64AtomNonRelocStepSuperFast, hA]
              rw [hSup]
              rcases checkArm64AluInsnFast_findSplit .erased cc _ hRel hA with ⟨_, st', _, hRel', hSp⟩
              refine ⟨?_, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
              intro fst' fs' d64' opsRest h
              injection h with h1 h2 h3 h4; subst h1 h2 h3 h4
              exact ⟨st', hRel', by simp only [checkArm64AtomNonRelocStepFast, checkArm64AtomNoRelocStepFast, hSp]⟩
  | str sz rt addr =>
      by_cases hSpAddr : ∃ imm, addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm
      · rcases hSpAddr with ⟨imm, hAddr⟩
        have hSupEq : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
            n curOff b remRest (.str sz rt addr) fst freeSlots d64Spills remOps =
            let isX64 := match (generalizing := false) sz with | .X64 => true | _ => false
            if isX64 && canBePrologueSpillReg fst rt then
              fallbackNonRelocStep atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                n curOff b remRest (.str sz rt addr) fst freeSlots d64Spills remOps
            else if isDirectAllocaMemHead remOps then
              match checkArm64MemExtInsnFast cc localBaseOff (.str sz rt addr) fst remOps with
              | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
              | none => .fail
            else
              match checkArm64MemOrSimdFast cc (.str sz rt addr) fst remOps with
              | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
              | none => fallbackNonRelocStep atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                  n curOff b remRest (.str sz rt addr) fst freeSlots d64Spills remOps := by
          rcases hAddr with rfl | rfl <;> rfl
        have hRefEq : checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
            n curOff (word32Of4Bytes b) remRest (.str sz rt addr) st freeSlots d64Spills remOps =
            match checkArm64AtomNoRelocStepFast cc localBaseOff (.str sz rt addr) st freeSlots remOps with
            | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
            | none => .fail := by
          rcases hAddr with rfl | rfl <;> rfl
        cases hPr : ((match (generalizing := false) sz with | .X64 => true | _ => false) && canBePrologueSpillReg fst rt) with
        | true =>
            rw [hSupEq]; dsimp only; rw [hPr]; simp only [↓reduceIte]; exact hFb
        | false =>
            have hNoPr : sz = .X64 → checkArm64PrologueStrSpill cc (.str .X64 rt addr) st = none := by
              intro hSz; subst hSz
              simp only [Bool.true_and] at hPr
              exact checkArm64PrologueStrSpill_none_of_false hRel cc rt addr hPr
            cases hAl : isDirectAllocaMemHead remOps with
            | true =>
                have hNoFast := findArm64InsnSplitFast_none_of_directAlloca cc st (.str sz rt addr) remOps hAl
                  (Or.inl ⟨sz, rt, imm, by rcases hAddr with rfl | rfl <;> simp⟩)
                cases hExt : checkArm64MemExtInsnFast cc localBaseOff (.str sz rt addr) fst remOps with
                | none =>
                    rw [hSupEq]; dsimp only; rw [hPr, hAl, hExt]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    exact ⟨fun _ _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
                | some p =>
                    rcases p with ⟨fst1, ops1⟩
                    rw [hSupEq]; dsimp only; rw [hPr, hAl, hExt]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    rcases findArm64MemExtInsnSplit_of_fast cc localBaseOff (.str sz rt addr) hRel hExt with
                      ⟨_, st', _, hRel', hSp⟩
                    refine ⟨?_, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
                    intro fst' fs' d64' opsRest h
                    injection h with h1 h2 h3 h4; subst h1 h2 h3 h4
                    cases sz with
                    | X64 => exact ⟨st', hRel', by rw [hRefEq]; rcases hAddr with rfl | rfl <;> simp only [checkArm64AtomNoRelocStepFast, hNoPr rfl, hNoFast, hSp]⟩
                    | B8 | H16 | W32 => exact ⟨st', hRel', by rw [hRefEq]; rcases hAddr with rfl | rfl <;> simp only [checkArm64AtomNoRelocStepFast, hNoFast, hSp]⟩
            | false =>
                cases hM : checkArm64MemOrSimdFast cc (.str sz rt addr) fst remOps with
                | none =>
                    rw [hSupEq]; dsimp only; rw [hPr, hAl, hM]
                    simp only [Bool.false_eq_true, ↓reduceIte]; exact hFb
                | some p =>
                    rcases p with ⟨fst1, ops1⟩
                    rw [hSupEq]; dsimp only; rw [hPr, hAl, hM]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    rcases checkArm64MemOrSimdFast_findSplit cc (.str sz rt addr) fst fst1 st remOps ops1 hRel hM with
                      ⟨_, st', _, hRel', hSp⟩
                    refine ⟨?_, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
                    intro fst' fs' d64' opsRest h
                    injection h with h1 h2 h3 h4; subst h1 h2 h3 h4
                    cases sz with
                    | X64 => exact ⟨st', hRel', by rw [hRefEq]; rcases hAddr with rfl | rfl <;> simp only [checkArm64AtomNoRelocStepFast, hNoPr rfl, hSp]⟩
                    | B8 | H16 | W32 => exact ⟨st', hRel', by rw [hRefEq]; rcases hAddr with rfl | rfl <;> simp only [checkArm64AtomNoRelocStepFast, hSp]⟩
      · cases addr with
        | Offset base imm =>
            cases base with
            | sp => exact (hSpAddr ⟨imm, Or.inl rfl⟩).elim
            | gpr _ | xzr => exact ofMem rfl rfl
        | UnscaledOffset base imm =>
            cases base with
            | sp => exact (hSpAddr ⟨imm, Or.inr rfl⟩).elim
            | gpr _ | xzr => exact ofMem rfl rfl
        | PreIndex base _ | PostIndex base _ =>
            cases base with
            | sp => exact hFb
            | gpr _ | xzr => exact ofMem rfl rfl
        | RegOffset _ _ _ _ => exact ofMem rfl rfl
  | ldr w sz signed rt addr =>
      by_cases hSpAddr : ∃ imm, addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm
      · rcases hSpAddr with ⟨imm, hAddr⟩
        have hSupEq : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
            n curOff b remRest (.ldr w sz signed rt addr) fst freeSlots d64Spills remOps =
            let isW64X64 := match (generalizing := false) w, sz, signed with | .W64, .X64, false => true | _, _, _ => false
            if isW64X64 && canBeEpilogueReloadReg fst (fst.spOffset + imm.toInt) rt then
              fallbackNonRelocStep atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                n curOff b remRest (.ldr w sz signed rt addr) fst freeSlots d64Spills remOps
            else if isDirectAllocaMemHead remOps then
              match checkArm64MemExtInsnFast cc localBaseOff (.ldr w sz signed rt addr) fst remOps with
              | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
              | none => .fail
            else
              match checkArm64MemOrSimdFast cc (.ldr w sz signed rt addr) fst remOps with
              | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
              | none => fallbackNonRelocStep atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                  n curOff b remRest (.ldr w sz signed rt addr) fst freeSlots d64Spills remOps := by
          rcases hAddr with rfl | rfl <;> rfl
        have hRefEq : checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
            n curOff (word32Of4Bytes b) remRest (.ldr w sz signed rt addr) st freeSlots d64Spills remOps =
            match checkArm64AtomNoRelocStepFast cc localBaseOff (.ldr w sz signed rt addr) st freeSlots remOps with
            | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
            | none => .fail := by
          rcases hAddr with rfl | rfl <;> rfl
        cases hEp : ((match (generalizing := false) w, sz, signed with | .W64, .X64, false => true | _, _, _ => false) &&
            canBeEpilogueReloadReg fst (fst.spOffset + imm.toInt) rt) with
        | true =>
            rw [hSupEq]; dsimp only; rw [hEp]; simp only [↓reduceIte]; exact hFb
        | false =>
            have hNoEp : w = .W64 → sz = .X64 → signed = false →
                checkArm64EpilogueLdrReload cc (.ldr .W64 .X64 false rt addr) st = none := by
              rintro rfl rfl rfl
              simp only [Bool.true_and] at hEp
              exact checkArm64EpilogueLdrReload_none_of_false hRel cc rt imm addr hAddr hEp
            cases hAl : isDirectAllocaMemHead remOps with
            | true =>
                have hNoFast := findArm64InsnSplitFast_none_of_directAlloca cc st (.ldr w sz signed rt addr) remOps hAl
                  (Or.inr (Or.inl ⟨w, sz, signed, rt, imm, by rcases hAddr with rfl | rfl <;> simp⟩))
                cases hExt : checkArm64MemExtInsnFast cc localBaseOff (.ldr w sz signed rt addr) fst remOps with
                | none =>
                    rw [hSupEq]; dsimp only; rw [hEp, hAl, hExt]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    exact ⟨fun _ _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
                | some p =>
                    rcases p with ⟨fst1, ops1⟩
                    rw [hSupEq]; dsimp only; rw [hEp, hAl, hExt]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    rcases findArm64MemExtInsnSplit_of_fast cc localBaseOff (.ldr w sz signed rt addr) hRel hExt with
                      ⟨_, st', _, hRel', hSp⟩
                    refine ⟨?_, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
                    intro fst' fs' d64' opsRest h
                    injection h with h1 h2 h3 h4; subst h1 h2 h3 h4
                    refine ⟨st', hRel', ?_⟩
                    rw [hRefEq]
                    rcases hAddr with rfl | rfl <;>
                      (cases w with
                       | W32 => simp only [checkArm64AtomNoRelocStepFast, hNoFast, hSp]
                       | W64 =>
                           cases sz with
                           | X64 =>
                               cases signed with
                               | false => simp only [checkArm64AtomNoRelocStepFast, hNoEp rfl rfl rfl, hNoFast, hSp]
                               | true => simp only [checkArm64AtomNoRelocStepFast, hNoFast, hSp]
                           | B8 | H16 | W32 => simp only [checkArm64AtomNoRelocStepFast, hNoFast, hSp])
            | false =>
                cases hM : checkArm64MemOrSimdFast cc (.ldr w sz signed rt addr) fst remOps with
                | none =>
                    rw [hSupEq]; dsimp only; rw [hEp, hAl, hM]
                    simp only [Bool.false_eq_true, ↓reduceIte]; exact hFb
                | some p =>
                    rcases p with ⟨fst1, ops1⟩
                    rw [hSupEq]; dsimp only; rw [hEp, hAl, hM]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    rcases checkArm64MemOrSimdFast_findSplit cc (.ldr w sz signed rt addr) fst fst1 st remOps ops1 hRel hM with
                      ⟨_, st', _, hRel', hSp⟩
                    refine ⟨?_, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
                    intro fst' fs' d64' opsRest h
                    injection h with h1 h2 h3 h4; subst h1 h2 h3 h4
                    refine ⟨st', hRel', ?_⟩
                    rw [hRefEq]
                    rcases hAddr with rfl | rfl <;>
                      (cases w with
                       | W32 => simp only [checkArm64AtomNoRelocStepFast, hSp]
                       | W64 =>
                           cases sz with
                           | X64 =>
                               cases signed with
                               | false => simp only [checkArm64AtomNoRelocStepFast, hNoEp rfl rfl rfl, hSp]
                               | true => simp only [checkArm64AtomNoRelocStepFast, hSp]
                           | B8 | H16 | W32 => simp only [checkArm64AtomNoRelocStepFast, hSp])
      · cases addr with
        | Offset base imm =>
            cases base with
            | sp => exact (hSpAddr ⟨imm, Or.inl rfl⟩).elim
            | gpr _ | xzr => exact ofMem rfl rfl
        | UnscaledOffset base imm =>
            cases base with
            | sp => exact (hSpAddr ⟨imm, Or.inr rfl⟩).elim
            | gpr _ | xzr => exact ofMem rfl rfl
        | PostIndex base _ =>
            cases base with
            | sp => exact hFb
            | gpr _ | xzr => exact ofMem rfl rfl
        | PreIndex _ _ | RegOffset _ _ _ _ => exact ofMem rfl rfl
  | stp w rt1 rt2 addr =>
      cases w with
      | W64 =>
          let mayPr : Bool :=
            match addr with
            | .PreIndex .sp _ | .Offset .sp _ | .UnscaledOffset .sp _ =>
                canBePrologueSpillReg fst rt1 && canBePrologueSpillReg fst rt2
            | _ => false
          cases hPr : mayPr with
          | true =>
              have hSup : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                  n curOff b remRest (.stp .W64 rt1 rt2 addr) fst freeSlots d64Spills remOps =
                  fallbackNonRelocStep atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                    n curOff b remRest (.stp .W64 rt1 rt2 addr) fst freeSlots d64Spills remOps := by
                cases addr with
                | PreIndex base _ | Offset base _ | UnscaledOffset base _ =>
                    cases base <;> simp [checkArm64AtomNonRelocStepSuperFast, mayPr] at hPr ⊢ <;> try simp [hPr]
                | _ => simp [mayPr] at hPr
              rw [hSup]; exact hFb
          | false =>
              have hNoPr : checkArm64PrologueStpSpill cc (.stp .W64 rt1 rt2 addr) st = none := by
                cases addr with
                | PreIndex base imm | Offset base imm | UnscaledOffset base imm =>
                    cases base with
                    | sp => exact checkArm64PrologueStpSpill_none_of_false hRel cc rt1 rt2 _ hPr
                    | _ => unfold checkArm64PrologueStpSpill; split <;> rfl
                | _ => unfold checkArm64PrologueStpSpill; split <;> rfl
              cases hExt : checkArm64MemExtInsnFast cc localBaseOff (.stp .W64 rt1 rt2 addr) fst remOps with
              | none =>
                  have hSup : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                      n curOff b remRest (.stp .W64 rt1 rt2 addr) fst freeSlots d64Spills remOps =
                      fallbackNonRelocStep atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                        n curOff b remRest (.stp .W64 rt1 rt2 addr) fst freeSlots d64Spills remOps := by
                    cases addr with
                    | PreIndex base _ | Offset base _ | UnscaledOffset base _ =>
                        cases base with
                        | sp =>
                            have hPr' : (canBePrologueSpillReg fst rt1 && canBePrologueSpillReg fst rt2) = false := hPr
                            simp only [checkArm64AtomNonRelocStepSuperFast, hPr', Bool.false_eq_true, ↓reduceIte, hExt]
                        | gpr _ | xzr =>
                            simp only [checkArm64AtomNonRelocStepSuperFast, Bool.false_eq_true, ↓reduceIte, hExt]
                    | _ => simp only [checkArm64AtomNonRelocStepSuperFast, Bool.false_eq_true, ↓reduceIte, hExt]
                  rw [hSup]; exact hFb
              | some p =>
                  rcases p with ⟨fst1, ops1⟩
                  have hSup : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                      n curOff b remRest (.stp .W64 rt1 rt2 addr) fst freeSlots d64Spills remOps =
                      .step1 fst1 freeSlots d64Spills ops1 := by
                    cases addr with
                    | PreIndex base _ | Offset base _ | UnscaledOffset base _ =>
                        cases base with
                        | sp =>
                            have hPr' : (canBePrologueSpillReg fst rt1 && canBePrologueSpillReg fst rt2) = false := hPr
                            simp only [checkArm64AtomNonRelocStepSuperFast, hPr', Bool.false_eq_true, ↓reduceIte, hExt]
                        | gpr _ | xzr =>
                            simp only [checkArm64AtomNonRelocStepSuperFast, Bool.false_eq_true, ↓reduceIte, hExt]
                    | _ => simp only [checkArm64AtomNonRelocStepSuperFast, Bool.false_eq_true, ↓reduceIte, hExt]
                  rw [hSup]
                  rcases findArm64MemExtInsnSplit_of_fast cc localBaseOff _ hRel hExt with ⟨_, st', _, hRel', hSp⟩
                  refine ⟨?_, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
                  intro fst' fs' d64' opsRest h
                  injection h with h1 h2 h3 h4; subst h1 h2 h3 h4
                  exact ⟨st', hRel', by simp only [checkArm64AtomNonRelocStepFast, checkArm64AtomNoRelocStepFast, hNoPr, findArm64InsnSplitFast, hSp]⟩
      | W32 =>
          cases hM : checkArm64MemOrSimdFast cc (.stp .W32 rt1 rt2 addr) fst remOps with
          | none =>
              have hSup : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                  n curOff b remRest (.stp .W32 rt1 rt2 addr) fst freeSlots d64Spills remOps =
                  fallbackNonRelocStep atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                    n curOff b remRest (.stp .W32 rt1 rt2 addr) fst freeSlots d64Spills remOps := by
                simp only [checkArm64AtomNonRelocStepSuperFast, hM]
              rw [hSup]; exact hFb
          | some p =>
              rcases p with ⟨fst1, ops1⟩
              have hSup : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                  n curOff b remRest (.stp .W32 rt1 rt2 addr) fst freeSlots d64Spills remOps =
                  .step1 fst1 freeSlots d64Spills ops1 := by
                simp only [checkArm64AtomNonRelocStepSuperFast, hM]
              rw [hSup]
              rcases checkArm64MemOrSimdFast_findSplit cc _ fst fst1 st remOps ops1 hRel hM with
                ⟨_, st', _, hRel', hSp⟩
              refine ⟨?_, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
              intro fst' fs' d64' opsRest h
              injection h with h1 h2 h3 h4; subst h1 h2 h3 h4
              exact ⟨st', hRel', by simp only [checkArm64AtomNonRelocStepFast, checkArm64AtomNoRelocStepFast, hSp]⟩
  | ldp w signed rt1 rt2 addr =>
      cases w with
      | W64 =>
          cases signed with
          | true =>
              cases hM : checkArm64MemOrSimdFast cc (.ldp .W64 true rt1 rt2 addr) fst remOps with
              | none =>
                  have hSup : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                      n curOff b remRest (.ldp .W64 true rt1 rt2 addr) fst freeSlots d64Spills remOps = .fail := by
                    simp only [checkArm64AtomNonRelocStepSuperFast, hM]
                  rw [hSup]
                  exact ⟨fun _ _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
              | some p =>
                  rcases p with ⟨fst1, ops1⟩
                  have hSup : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                      n curOff b remRest (.ldp .W64 true rt1 rt2 addr) fst freeSlots d64Spills remOps =
                      .step1 fst1 freeSlots d64Spills ops1 := by
                    simp only [checkArm64AtomNonRelocStepSuperFast, hM]
                  rw [hSup]
                  rcases checkArm64MemOrSimdFast_findSplit cc _ fst fst1 st remOps ops1 hRel hM with
                    ⟨_, st', _, hRel', hSp⟩
                  refine ⟨?_, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
                  intro fst' fs' d64' opsRest h
                  injection h with h1 h2 h3 h4; subst h1 h2 h3 h4
                  exact ⟨st', hRel', by simp only [checkArm64AtomNonRelocStepFast, checkArm64AtomNoRelocStepFast, hSp]⟩
          | false =>
              let mayEp : Bool :=
                match addr with
                | .PostIndex .sp _ => true
                | .Offset .sp imm | .UnscaledOffset .sp imm =>
                    let ea := fst.spOffset + imm.toInt
                    canBeEpilogueReloadReg fst ea rt1 && canBeEpilogueReloadReg fst (ea + 8) rt2
                | _ => false
              cases hEp : mayEp with
              | true =>
                  have hSup : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                      n curOff b remRest (.ldp .W64 false rt1 rt2 addr) fst freeSlots d64Spills remOps =
                      fallbackNonRelocStep atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                        n curOff b remRest (.ldp .W64 false rt1 rt2 addr) fst freeSlots d64Spills remOps := by
                    cases addr with
                    | PostIndex base _ =>
                        cases base <;> simp [checkArm64AtomNonRelocStepSuperFast, mayEp] at hEp ⊢
                    | Offset base _ | UnscaledOffset base _ =>
                        cases base <;> simp [checkArm64AtomNonRelocStepSuperFast, mayEp] at hEp ⊢ <;> try simp [hEp]
                    | _ => simp [mayEp] at hEp
                  rw [hSup]; exact hFb
              | false =>
                  have hNoEp : checkArm64EpilogueLdpReload cc (.ldp .W64 false rt1 rt2 addr) st = none := by
                    cases addr with
                    | PostIndex base _ =>
                        cases base with
                        | sp => simp [mayEp] at hEp
                        | _ => unfold checkArm64EpilogueLdpReload; split <;> rfl
                    | Offset base imm | UnscaledOffset base imm =>
                        cases base with
                        | sp => exact checkArm64EpilogueLdpReload_none_of_false hRel cc rt1 rt2 imm _ (by simp) hEp
                        | _ => unfold checkArm64EpilogueLdpReload; split <;> rfl
                    | _ => unfold checkArm64EpilogueLdpReload; split <;> rfl
                  cases hExt : checkArm64MemExtInsnFast cc localBaseOff (.ldp .W64 false rt1 rt2 addr) fst remOps with
                  | none =>
                      have hSup : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                          n curOff b remRest (.ldp .W64 false rt1 rt2 addr) fst freeSlots d64Spills remOps =
                          fallbackNonRelocStep atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                            n curOff b remRest (.ldp .W64 false rt1 rt2 addr) fst freeSlots d64Spills remOps := by
                        cases addr with
                        | PostIndex base _ =>
                            cases base with
                            | sp => simp [mayEp] at hEp
                            | gpr _ | xzr =>
                                simp only [checkArm64AtomNonRelocStepSuperFast, Bool.false_eq_true, ↓reduceIte, hExt]
                        | Offset base imm | UnscaledOffset base imm =>
                            cases base with
                            | sp =>
                                have hEp' : (canBeEpilogueReloadReg fst (fst.spOffset + imm.toInt) rt1 &&
                                    canBeEpilogueReloadReg fst (fst.spOffset + imm.toInt + 8) rt2) = false := hEp
                                simp only [checkArm64AtomNonRelocStepSuperFast, hEp', Bool.false_eq_true, ↓reduceIte, hExt]
                            | gpr _ | xzr =>
                                simp only [checkArm64AtomNonRelocStepSuperFast, Bool.false_eq_true, ↓reduceIte, hExt]
                        | _ => simp only [checkArm64AtomNonRelocStepSuperFast, Bool.false_eq_true, ↓reduceIte, hExt]
                      rw [hSup]; exact hFb
                  | some p =>
                      rcases p with ⟨fst1, ops1⟩
                      have hSup : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                          n curOff b remRest (.ldp .W64 false rt1 rt2 addr) fst freeSlots d64Spills remOps =
                          .step1 fst1 freeSlots d64Spills ops1 := by
                        cases addr with
                        | PostIndex base _ =>
                            cases base with
                            | sp => simp [mayEp] at hEp
                            | gpr _ | xzr =>
                                simp only [checkArm64AtomNonRelocStepSuperFast, Bool.false_eq_true, ↓reduceIte, hExt]
                        | Offset base imm | UnscaledOffset base imm =>
                            cases base with
                            | sp =>
                                have hEp' : (canBeEpilogueReloadReg fst (fst.spOffset + imm.toInt) rt1 &&
                                    canBeEpilogueReloadReg fst (fst.spOffset + imm.toInt + 8) rt2) = false := hEp
                                simp only [checkArm64AtomNonRelocStepSuperFast, hEp', Bool.false_eq_true, ↓reduceIte, hExt]
                            | gpr _ | xzr =>
                                simp only [checkArm64AtomNonRelocStepSuperFast, Bool.false_eq_true, ↓reduceIte, hExt]
                        | _ => simp only [checkArm64AtomNonRelocStepSuperFast, Bool.false_eq_true, ↓reduceIte, hExt]
                      rw [hSup]
                      rcases findArm64MemExtInsnSplit_of_fast cc localBaseOff _ hRel hExt with ⟨_, st', _, hRel', hSp⟩
                      have hNoFast : findArm64InsnSplitFast .erased cc 0#64 (.ldp .W64 false rt1 rt2 addr) st remOps = none := rfl
                      refine ⟨?_, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
                      intro fst' fs' d64' opsRest h
                      injection h with h1 h2 h3 h4; subst h1 h2 h3 h4
                      exact ⟨st', hRel', by simp only [checkArm64AtomNonRelocStepFast, checkArm64AtomNoRelocStepFast, hNoEp, hNoFast, hSp]⟩
      | W32 =>
          cases hM : checkArm64MemOrSimdFast cc (.ldp .W32 signed rt1 rt2 addr) fst remOps with
          | none =>
              have hSup : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                  n curOff b remRest (.ldp .W32 signed rt1 rt2 addr) fst freeSlots d64Spills remOps =
                  fallbackNonRelocStep atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                    n curOff b remRest (.ldp .W32 signed rt1 rt2 addr) fst freeSlots d64Spills remOps := by
                simp only [checkArm64AtomNonRelocStepSuperFast, hM]
              rw [hSup]; exact hFb
          | some p =>
              rcases p with ⟨fst1, ops1⟩
              have hSup : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                  n curOff b remRest (.ldp .W32 signed rt1 rt2 addr) fst freeSlots d64Spills remOps =
                  .step1 fst1 freeSlots d64Spills ops1 := by
                simp only [checkArm64AtomNonRelocStepSuperFast, hM]
              rw [hSup]
              rcases checkArm64MemOrSimdFast_findSplit cc _ fst fst1 st remOps ops1 hRel hM with
                ⟨_, st', _, hRel', hSp⟩
              refine ⟨?_, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
              intro fst' fs' d64' opsRest h
              injection h with h1 h2 h3 h4; subst h1 h2 h3 h4
              exact ⟨st', hRel', by simp only [checkArm64AtomNonRelocStepFast, checkArm64AtomNoRelocStepFast, hSp]⟩
  | ldrSimd sz vt addr =>
      by_cases hD64 : sz = .D64
      · subst hD64; exact hFb
      · by_cases hSpAddr : ∃ imm, addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm
        · rcases hSpAddr with ⟨imm, hAddr⟩
          have hSupEq : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
              n curOff b remRest (.ldrSimd sz vt addr) fst freeSlots d64Spills remOps =
              if isDirectAllocaMemHead remOps then
                match checkArm64MemExtInsnFast cc localBaseOff (.ldrSimd sz vt addr) fst remOps with
                | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
                | none => .fail
              else
                match checkArm64MemOrSimdFast cc (.ldrSimd sz vt addr) fst remOps with
                | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
                | none => fallbackNonRelocStep atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                    n curOff b remRest (.ldrSimd sz vt addr) fst freeSlots d64Spills remOps := by
            cases sz with | D64 => exact (hD64 rfl).elim | _ => rcases hAddr with rfl | rfl <;> rfl
          have hRefEq : checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
              n curOff (word32Of4Bytes b) remRest (.ldrSimd sz vt addr) st freeSlots d64Spills remOps =
              match checkArm64AtomNoRelocStepFast cc localBaseOff (.ldrSimd sz vt addr) st freeSlots remOps with
              | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
              | none => .fail := by
            cases sz with | D64 => exact (hD64 rfl).elim | _ => rcases hAddr with rfl | rfl <;> rfl
          cases hAl : isDirectAllocaMemHead remOps with
          | true =>
              have hNoFast := findArm64InsnSplitFast_none_of_directAlloca cc st (.ldrSimd sz vt addr) remOps hAl
                (Or.inr (Or.inr (Or.inl ⟨sz, vt, imm, by rcases hAddr with rfl | rfl <;> simp⟩)))
              cases hExt : checkArm64MemExtInsnFast cc localBaseOff (.ldrSimd sz vt addr) fst remOps with
              | none =>
                  rw [hSupEq, hAl, hExt]; simp only [↓reduceIte]
                  exact ⟨fun _ _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
              | some p =>
                  rcases p with ⟨fst1, ops1⟩
                  rw [hSupEq, hAl, hExt]; simp only [↓reduceIte]
                  rcases findArm64MemExtInsnSplit_of_fast cc localBaseOff (.ldrSimd sz vt addr) hRel hExt with
                    ⟨_, st', _, hRel', hSp⟩
                  refine ⟨?_, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
                  intro fst' fs' d64' opsRest h
                  injection h with h1 h2 h3 h4; subst h1 h2 h3 h4
                  exact ⟨st', hRel', by rw [hRefEq]; rcases hAddr with rfl | rfl <;> simp only [checkArm64AtomNoRelocStepFast, hNoFast, hSp]⟩
          | false =>
              cases hM : checkArm64MemOrSimdFast cc (.ldrSimd sz vt addr) fst remOps with
              | none => rw [hSupEq, hAl, hM]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hFb
              | some p =>
                  rcases p with ⟨fst1, ops1⟩
                  rw [hSupEq, hAl, hM]; simp only [Bool.false_eq_true, ↓reduceIte]
                  rcases checkArm64MemOrSimdFast_findSplit cc (.ldrSimd sz vt addr) fst fst1 st remOps ops1 hRel hM with
                    ⟨_, st', _, hRel', hSp⟩
                  refine ⟨?_, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
                  intro fst' fs' d64' opsRest h
                  injection h with h1 h2 h3 h4; subst h1 h2 h3 h4
                  exact ⟨st', hRel', by rw [hRefEq]; rcases hAddr with rfl | rfl <;> simp only [checkArm64AtomNoRelocStepFast, hSp]⟩
        · cases sz with
          | D64 => exact (hD64 rfl).elim
          | _ =>
              cases addr with
              | Offset base imm => cases base with | sp => exact (hSpAddr ⟨imm, Or.inl rfl⟩).elim | _ => exact ofMem rfl rfl
              | UnscaledOffset base imm => cases base with | sp => exact (hSpAddr ⟨imm, Or.inr rfl⟩).elim | _ => exact ofMem rfl rfl
              | _ => exact ofMem rfl rfl
  | strSimd sz vt addr =>
      by_cases hD64 : sz = .D64
      · subst hD64; exact hFb
      · by_cases hSpAddr : ∃ imm, addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm
        · rcases hSpAddr with ⟨imm, hAddr⟩
          have hSupEq : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
              n curOff b remRest (.strSimd sz vt addr) fst freeSlots d64Spills remOps =
              if isDirectAllocaMemHead remOps then
                match checkArm64MemExtInsnFast cc localBaseOff (.strSimd sz vt addr) fst remOps with
                | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
                | none => .fail
              else
                match checkArm64MemOrSimdFast cc (.strSimd sz vt addr) fst remOps with
                | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
                | none => fallbackNonRelocStep atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                    n curOff b remRest (.strSimd sz vt addr) fst freeSlots d64Spills remOps := by
            cases sz with | D64 => exact (hD64 rfl).elim | _ => rcases hAddr with rfl | rfl <;> rfl
          have hRefEq : checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
              n curOff (word32Of4Bytes b) remRest (.strSimd sz vt addr) st freeSlots d64Spills remOps =
              match checkArm64AtomNoRelocStepFast cc localBaseOff (.strSimd sz vt addr) st freeSlots remOps with
              | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
              | none => .fail := by
            cases sz with | D64 => exact (hD64 rfl).elim | _ => rcases hAddr with rfl | rfl <;> rfl
          cases hAl : isDirectAllocaMemHead remOps with
          | true =>
              have hNoFast := findArm64InsnSplitFast_none_of_directAlloca cc st (.strSimd sz vt addr) remOps hAl
                (Or.inr (Or.inr (Or.inr (Or.inl ⟨sz, vt, imm, by rcases hAddr with rfl | rfl <;> simp⟩))))
              cases hExt : checkArm64MemExtInsnFast cc localBaseOff (.strSimd sz vt addr) fst remOps with
              | none =>
                  rw [hSupEq, hAl, hExt]; simp only [↓reduceIte]
                  exact ⟨fun _ _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
              | some p =>
                  rcases p with ⟨fst1, ops1⟩
                  rw [hSupEq, hAl, hExt]; simp only [↓reduceIte]
                  rcases findArm64MemExtInsnSplit_of_fast cc localBaseOff (.strSimd sz vt addr) hRel hExt with
                    ⟨_, st', _, hRel', hSp⟩
                  refine ⟨?_, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
                  intro fst' fs' d64' opsRest h
                  injection h with h1 h2 h3 h4; subst h1 h2 h3 h4
                  exact ⟨st', hRel', by rw [hRefEq]; rcases hAddr with rfl | rfl <;> simp only [checkArm64AtomNoRelocStepFast, hNoFast, hSp]⟩
          | false =>
              cases hM : checkArm64MemOrSimdFast cc (.strSimd sz vt addr) fst remOps with
              | none => rw [hSupEq, hAl, hM]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hFb
              | some p =>
                  rcases p with ⟨fst1, ops1⟩
                  rw [hSupEq, hAl, hM]; simp only [Bool.false_eq_true, ↓reduceIte]
                  rcases checkArm64MemOrSimdFast_findSplit cc (.strSimd sz vt addr) fst fst1 st remOps ops1 hRel hM with
                    ⟨_, st', _, hRel', hSp⟩
                  refine ⟨?_, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
                  intro fst' fs' d64' opsRest h
                  injection h with h1 h2 h3 h4; subst h1 h2 h3 h4
                  exact ⟨st', hRel', by rw [hRefEq]; rcases hAddr with rfl | rfl <;> simp only [checkArm64AtomNoRelocStepFast, hSp]⟩
        · cases sz with
          | D64 => exact (hD64 rfl).elim
          | _ =>
              cases addr with
              | Offset base imm => cases base with | sp => exact (hSpAddr ⟨imm, Or.inl rfl⟩).elim | _ => exact ofMem rfl rfl
              | UnscaledOffset base imm => cases base with | sp => exact (hSpAddr ⟨imm, Or.inr rfl⟩).elim | _ => exact ofMem rfl rfl
              | _ => exact ofMem rfl rfl
  | ldpSimd sz vt1 vt2 addr =>
      by_cases hD64 : sz = .D64
      · subst hD64; exact hFb
      · by_cases hSpAddr : ∃ imm, addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm
        · rcases hSpAddr with ⟨imm, hAddr⟩
          have hSupEq : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
              n curOff b remRest (.ldpSimd sz vt1 vt2 addr) fst freeSlots d64Spills remOps =
              if isDirectAllocaMemHead remOps then
                match checkArm64MemExtInsnFast cc localBaseOff (.ldpSimd sz vt1 vt2 addr) fst remOps with
                | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
                | none => .fail
              else
                match checkArm64MemOrSimdFast cc (.ldpSimd sz vt1 vt2 addr) fst remOps with
                | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
                | none => fallbackNonRelocStep atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                    n curOff b remRest (.ldpSimd sz vt1 vt2 addr) fst freeSlots d64Spills remOps := by
            cases sz with | D64 => exact (hD64 rfl).elim | _ => rcases hAddr with rfl | rfl <;> rfl
          have hRefEq : checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
              n curOff (word32Of4Bytes b) remRest (.ldpSimd sz vt1 vt2 addr) st freeSlots d64Spills remOps =
              match checkArm64AtomNoRelocStepFast cc localBaseOff (.ldpSimd sz vt1 vt2 addr) st freeSlots remOps with
              | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
              | none => .fail := by
            cases sz with | D64 => exact (hD64 rfl).elim | _ => rcases hAddr with rfl | rfl <;> rfl
          cases hAl : isDirectAllocaMemHead remOps with
          | true =>
              have hNoFast := findArm64InsnSplitFast_none_of_directAlloca cc st (.ldpSimd sz vt1 vt2 addr) remOps hAl
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sz, vt1, vt2, imm, by rcases hAddr with rfl | rfl <;> simp⟩)))))
              cases hExt : checkArm64MemExtInsnFast cc localBaseOff (.ldpSimd sz vt1 vt2 addr) fst remOps with
              | none =>
                  rw [hSupEq, hAl, hExt]; simp only [↓reduceIte]
                  exact ⟨fun _ _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
              | some p =>
                  rcases p with ⟨fst1, ops1⟩
                  rw [hSupEq, hAl, hExt]; simp only [↓reduceIte]
                  rcases findArm64MemExtInsnSplit_of_fast cc localBaseOff (.ldpSimd sz vt1 vt2 addr) hRel hExt with
                    ⟨_, st', _, hRel', hSp⟩
                  refine ⟨?_, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
                  intro fst' fs' d64' opsRest h
                  injection h with h1 h2 h3 h4; subst h1 h2 h3 h4
                  exact ⟨st', hRel', by rw [hRefEq]; rcases hAddr with rfl | rfl <;> simp only [checkArm64AtomNoRelocStepFast, hNoFast, hSp]⟩
          | false =>
              cases hM : checkArm64MemOrSimdFast cc (.ldpSimd sz vt1 vt2 addr) fst remOps with
              | none => rw [hSupEq, hAl, hM]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hFb
              | some p =>
                  rcases p with ⟨fst1, ops1⟩
                  rw [hSupEq, hAl, hM]; simp only [Bool.false_eq_true, ↓reduceIte]
                  rcases checkArm64MemOrSimdFast_findSplit cc (.ldpSimd sz vt1 vt2 addr) fst fst1 st remOps ops1 hRel hM with
                    ⟨_, st', _, hRel', hSp⟩
                  refine ⟨?_, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
                  intro fst' fs' d64' opsRest h
                  injection h with h1 h2 h3 h4; subst h1 h2 h3 h4
                  exact ⟨st', hRel', by rw [hRefEq]; rcases hAddr with rfl | rfl <;> simp only [checkArm64AtomNoRelocStepFast, hSp]⟩
        · cases sz with
          | D64 => exact (hD64 rfl).elim
          | _ =>
              cases addr with
              | Offset base imm => cases base with | sp => exact (hSpAddr ⟨imm, Or.inl rfl⟩).elim | _ => exact ofMem rfl rfl
              | UnscaledOffset base imm => cases base with | sp => exact (hSpAddr ⟨imm, Or.inr rfl⟩).elim | _ => exact ofMem rfl rfl
              | _ => exact ofMem rfl rfl
  | stpSimd sz vt1 vt2 addr =>
      by_cases hD64 : sz = .D64
      · subst hD64; exact hFb
      · by_cases hSpAddr : ∃ imm, addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm
        · rcases hSpAddr with ⟨imm, hAddr⟩
          have hSupEq : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
              n curOff b remRest (.stpSimd sz vt1 vt2 addr) fst freeSlots d64Spills remOps =
              if isDirectAllocaMemHead remOps then
                match checkArm64MemExtInsnFast cc localBaseOff (.stpSimd sz vt1 vt2 addr) fst remOps with
                | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
                | none => .fail
              else
                match checkArm64MemOrSimdFast cc (.stpSimd sz vt1 vt2 addr) fst remOps with
                | some (fst', opsRest) => .step1 fst' freeSlots d64Spills opsRest
                | none => fallbackNonRelocStep atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
                    n curOff b remRest (.stpSimd sz vt1 vt2 addr) fst freeSlots d64Spills remOps := by
            cases sz with | D64 => exact (hD64 rfl).elim | _ => rcases hAddr with rfl | rfl <;> rfl
          have hRefEq : checkArm64AtomNonRelocStepFast atom ccTable cc hints localBaseOff anyBlkD64 forbidTpidr
              n curOff (word32Of4Bytes b) remRest (.stpSimd sz vt1 vt2 addr) st freeSlots d64Spills remOps =
              match checkArm64AtomNoRelocStepFast cc localBaseOff (.stpSimd sz vt1 vt2 addr) st freeSlots remOps with
              | some (st', fs', opsRest) => .step1 st' fs' d64Spills opsRest
              | none => .fail := by
            cases sz with | D64 => exact (hD64 rfl).elim | _ => rcases hAddr with rfl | rfl <;> rfl
          cases hAl : isDirectAllocaMemHead remOps with
          | true =>
              have hNoFast := findArm64InsnSplitFast_none_of_directAlloca cc st (.stpSimd sz vt1 vt2 addr) remOps hAl
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨sz, vt1, vt2, imm, by rcases hAddr with rfl | rfl <;> simp⟩)))))
              cases hExt : checkArm64MemExtInsnFast cc localBaseOff (.stpSimd sz vt1 vt2 addr) fst remOps with
              | none =>
                  rw [hSupEq, hAl, hExt]; simp only [↓reduceIte]
                  exact ⟨fun _ _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
              | some p =>
                  rcases p with ⟨fst1, ops1⟩
                  rw [hSupEq, hAl, hExt]; simp only [↓reduceIte]
                  rcases findArm64MemExtInsnSplit_of_fast cc localBaseOff (.stpSimd sz vt1 vt2 addr) hRel hExt with
                    ⟨_, st', _, hRel', hSp⟩
                  refine ⟨?_, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
                  intro fst' fs' d64' opsRest h
                  injection h with h1 h2 h3 h4; subst h1 h2 h3 h4
                  exact ⟨st', hRel', by rw [hRefEq]; rcases hAddr with rfl | rfl <;> simp only [checkArm64AtomNoRelocStepFast, hNoFast, hSp]⟩
          | false =>
              cases hM : checkArm64MemOrSimdFast cc (.stpSimd sz vt1 vt2 addr) fst remOps with
              | none => rw [hSupEq, hAl, hM]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hFb
              | some p =>
                  rcases p with ⟨fst1, ops1⟩
                  rw [hSupEq, hAl, hM]; simp only [Bool.false_eq_true, ↓reduceIte]
                  rcases checkArm64MemOrSimdFast_findSplit cc (.stpSimd sz vt1 vt2 addr) fst fst1 st remOps ops1 hRel hM with
                    ⟨_, st', _, hRel', hSp⟩
                  refine ⟨?_, fun _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
                  intro fst' fs' d64' opsRest h
                  injection h with h1 h2 h3 h4; subst h1 h2 h3 h4
                  exact ⟨st', hRel', by rw [hRefEq]; rcases hAddr with rfl | rfl <;> simp only [checkArm64AtomNoRelocStepFast, hSp]⟩
        · cases sz with
          | D64 => exact (hD64 rfl).elim
          | _ =>
              cases addr with
              | Offset base imm => cases base with | sp => exact (hSpAddr ⟨imm, Or.inl rfl⟩).elim | _ => exact ofMem rfl rfl
              | UnscaledOffset base imm => cases base with | sp => exact (hSpAddr ⟨imm, Or.inr rfl⟩).elim | _ => exact ofMem rfl rfl
              | _ => exact ofMem rfl rfl
  | _ => exact hFb

/-! ## 5. Exact Equivalence of `checkArm64TermFast` on Non-`SVC` Instructions -/

private theorem arm64CtrlOpsEq_iff_arm64OpsEq : ∀ {ops exp : List Op},
    (∀ o ∈ exp, ∃ p a, o = .pure p a) →
    arm64CtrlOpsEq ops exp = arm64OpsEq ops exp
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | o :: _, [], _ => by cases o <;> rfl
  | o :: ops, e :: exp, hPure => by
      rcases hPure e (List.mem_cons_self ..) with ⟨p, a, rfl⟩
      have hRest := arm64CtrlOpsEq_iff_arm64OpsEq (ops := ops) (fun x hx => hPure x (List.mem_cons_of_mem _ hx))
      cases o with
      | pure p' a' =>
          simp only [arm64CtrlOpsEq, arm64OpsEq, hRest]
          congr 1
          have hVL : ∀ (x y : List VarId), arm64VarListEq x y = true ↔ x = y := by
            intro x
            induction x with
            | nil => intro y; cases y <;> simp [arm64VarListEq]
            | cons hx tx ih =>
                intro y; cases y with
                | nil => simp [arm64VarListEq]
                | cons hy ty => simp [arm64VarListEq, ih ty]
          apply Bool.eq_iff_iff.mpr
          rw [arm64OpEq_iff]
          simp only [Bool.and_eq_true, arm64CtrlPureOpEq, decide_eq_true_eq, hVL, Op.pure.injEq]
      | _ => rfl

private theorem arm64CondOps_pure_all {cond : AsmCore.CondCode} {lm : LocMap Arm64Loc}
    {ops : List Op} {v : VarId} (h : arm64CondOps cond lm = some (ops, v)) :
    ∀ o ∈ ops, ∃ p a, o = .pure p a := by
  cases cond <;> unfold arm64CondOps at h <;>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  all_goals
    first
    | (rcases h with ⟨rfl, _⟩)
    | (rcases h with ⟨_, _, rfl, _⟩)
    | (rcases h with ⟨_, _, _, _, rfl, _⟩)
    | (rcases h with ⟨_, _, _, _, _, _, rfl, _⟩)
    intro o ho; simp at ho
    try (rcases ho with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩)

private theorem arm64CbzOps_pure_all {w : RegWidth} {isNonZero : Bool} {rt : Reg}
    {lm : LocMap Arm64Loc} {ops : List Op} {v : VarId}
    (h : arm64CbzOps w isNonZero rt lm = some (ops, v)) :
    ∀ o ∈ ops, ∃ p a, o = .pure p a := by
  unfold arm64CbzOps at h
  cases rt with
  | xzr => cases h; intro o ho; simp at ho; subst ho; exact ⟨_, _, rfl⟩
  | sp => cases h
  | gpr idx =>
      cases hG : arm64GprLoc? (.gpr idx) with
      | none => rw [hG] at h; cases h
      | some l =>
          rw [hG] at h; dsimp only at h
          cases hLu : arm64Lookup lm l with
          | none => rw [hLu] at h; cases h
          | some rv =>
              rw [hLu] at h; dsimp only at h
              cases w <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;>
                rcases h with ⟨rfl, _⟩ <;>
                (intro o ho; simp at ho; rcases ho with rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩)

private theorem arm64TbzOps_pure_all {isNonZero : Bool} {rt : Reg} {bitPos : Nat}
    {lm : LocMap Arm64Loc} {ops : List Op} {v : VarId}
    (h : arm64TbzOps isNonZero rt bitPos lm = some (ops, v)) :
    ∀ o ∈ ops, ∃ p a, o = .pure p a := by
  unfold arm64TbzOps at h
  split at h
  · cases rt with
    | xzr => cases h; intro o ho; simp at ho; subst ho; exact ⟨_, _, rfl⟩
    | sp => cases h
    | gpr idx =>
        cases hG : arm64GprLoc? (.gpr idx) with
        | none => rw [hG] at h; cases h
        | some l =>
            rw [hG] at h; dsimp only at h
            cases hLu : arm64Lookup lm l with
            | none => rw [hLu] at h; cases h
            | some rv =>
                rw [hLu] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, _⟩
                intro o ho; simp at ho; rcases ho with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
  · cases h

private theorem checkArm64TermFast_eq_nonSystem (cc : CallConv Arm64Loc) (entry : BlockId)
    (blocks : List Arm64AtomBlockHint) (pc : BitVec 64) (insn : Instr)
    {fst : FastStepState} {st : Arm64StepState} (ops : List Op) (term : Term)
    (hRel : FastStepState.Rel fst st)
    (hNotSys : ∀ isBrk imm16, insn ≠ .system isBrk imm16) :
    checkArm64TermFast cc (IdxTree.ofList blocks)
      (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) pc insn fst ops term =
    checkArm64Term cc (mcfgOfBase 0#64 entry blocks)
      (fun b => (blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
      (fun b => (blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
      (fun b => (blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
      (fun b => (blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
      pc insn st ops term := by
  have hMcfg := mcfgOfBase_blocks_addr entry blocks
  have hLocRel := hRel.1
  cases insn with
  | system isBrk imm16 => exact (hNotSys isBrk imm16 rfl).elim
  | b offset =>
      cases ops with
      | nil =>
          cases term with
          | unreachable => rfl
          | br tgt argVars =>
              exact checkBranchTargetFast_eq (mcfgOfBase 0#64 entry blocks) blocks hMcfg hLocRel hRel _ _ _
          | _ => rfl
      | cons _ _ => cases term <;> rfl
  | bCond cond offset =>
      cases term with
      | unreachable => cases ops <;> rfl
      | condBr condVar thenBlk thenArgs elseBlk elseArgs =>
          simp only [checkArm64TermFast, checkArm64Term, arm64CondOpsFast_eq hLocRel]
          cases hC : arm64CondOps cond st.locMap with
          | none => rfl
          | some p =>
              rcases p with ⟨expOps, expCondVar⟩
              dsimp only
              have hSh := FastLocMap.rel_shift hLocRel ops.length
              rw [arm64CtrlOpsEq_iff_arm64OpsEq (arm64CondOps_pure_all hC),
                checkBranchTargetFast_eq (mcfgOfBase 0#64 entry blocks) blocks hMcfg hSh hRel,
                checkBranchTargetFast_eq (mcfgOfBase 0#64 entry blocks) blocks hMcfg hSh hRel]
              rfl
      | _ => cases ops <;> rfl
  | cbz w isNonZero rt offset =>
      cases term with
      | unreachable => cases ops <;> rfl
      | condBr condVar thenBlk thenArgs elseBlk elseArgs =>
          simp only [checkArm64TermFast, checkArm64Term, arm64CbzOpsFast_eq w isNonZero rt hLocRel]
          cases hC : arm64CbzOps w isNonZero rt st.locMap with
          | none => rfl
          | some p =>
              rcases p with ⟨expOps, expCondVar⟩
              dsimp only
              have hSh := FastLocMap.rel_shift hLocRel ops.length
              rw [arm64CtrlOpsEq_iff_arm64OpsEq (arm64CbzOps_pure_all hC),
                checkBranchTargetFast_eq (mcfgOfBase 0#64 entry blocks) blocks hMcfg hSh hRel,
                checkBranchTargetFast_eq (mcfgOfBase 0#64 entry blocks) blocks hMcfg hSh hRel]
              rfl
      | _ => cases ops <;> rfl
  | tbz _ isNonZero rt bitPos offset =>
      cases term with
      | unreachable => cases ops <;> rfl
      | condBr condVar thenBlk thenArgs elseBlk elseArgs =>
          simp only [checkArm64TermFast, checkArm64Term, arm64TbzOpsFast_eq isNonZero rt bitPos hLocRel]
          cases hC : arm64TbzOps isNonZero rt bitPos st.locMap with
          | none => rfl
          | some p =>
              rcases p with ⟨expOps, expCondVar⟩
              dsimp only
              have hSh := FastLocMap.rel_shift hLocRel ops.length
              rw [arm64CtrlOpsEq_iff_arm64OpsEq (arm64TbzOps_pure_all hC),
                checkBranchTargetFast_eq (mcfgOfBase 0#64 entry blocks) blocks hMcfg hSh hRel,
                checkBranchTargetFast_eq (mcfgOfBase 0#64 entry blocks) blocks hMcfg hSh hRel]
              rfl
      | _ => cases ops <;> rfl
  | ret r =>
      cases ops with
      | nil =>
          cases term with
          | unreachable => rfl
          | ret retVars =>
              cases r with
              | gpr idx =>
                  rcases hRel with ⟨hL, hSp, hSaved, _, hRet, _⟩
                  simp only [checkArm64TermFast, checkArm64Term, hSp, hSaved, hRet,
                    checkLocsVarsFast_eq hL]
                  have h30 : Nat.beq idx.toNat 30 = (idx == 30#5) := by
                    by_cases he : idx = 30#5
                    · subst he; rfl
                    · have hNe : idx.toNat ≠ 30 := fun hv => he (BitVec.eq_of_toNat_eq hv)
                      have hB : Nat.beq idx.toNat 30 = false := by
                        cases hb : Nat.beq idx.toNat 30 with
                        | false => rfl
                        | true => exact absurd (Nat.eq_of_beq_eq_true hb) hNe
                      have hBv : (idx == 30#5) = false := by simp [BEq.beq, he]
                      rw [hB, hBv]
                  have hSp0 : (st.spOffset == 0) = decide (st.spOffset = 0) := by
                    by_cases he : st.spOffset = 0 <;> simp [he]
                  rw [h30, hSp0]
              | _ => rfl
          | _ => rfl
      | cons _ _ => cases term <;> rfl
  | _ =>
      cases ops with
      | nil => cases term <;> rfl
      | cons _ _ => cases term <;> rfl

/-! ## 6. Soundness & Cursor Independence of `checkArm64AtomBlockInsnsSuperFast` -/

private theorem checkArm64AtomBlockInsnsSuperFast_cursor_valid
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (entry : BlockId) (initFreeSlots : List Int)
    (blkTree : IdxTree Arm64AtomBlockHint) (relocIdx : RelocIndex)
    (allInRegSaved : PreservedMap Arm64Loc)
    (localBaseOff : Option Int) (anyBlkD64 forbidTpidr : Bool) (term : Term) :
    ∀ (count curOff : Nat) (prevB? : Option Bytes4) (remBytes : List (BitVec 8))
      (fst : FastStepState) (freeSlots : List Int) (d64Spills : List (Arm64Loc × Int))
      (remOps : List Op) (curOut : BytesCursor),
      remBytes = atom.bytes.drop curOff →
      (∀ b4, prevB? = some b4 → 4 ≤ curOff ∧ word32Of4Bytes b4 = word32OfRem (atom.bytes.drop (curOff - 4))) →
      checkArm64AtomBlockInsnsSuperFast atom ccTable cc hints entry initFreeSlots
        blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr term
        count curOff prevB? remBytes fst freeSlots d64Spills remOps = some curOut →
      CursorValid atom.bytes curOut := by
  intro count
  induction count using Nat.strongRecOn with
  | ind count ih =>
  intro curOff prevB? remBytes fst freeSlots d64Spills remOps curOut hRem hPrev hChk
  cases count with
  | zero =>
      unfold checkArm64AtomBlockInsnsSuperFast at hChk
      split at hChk
      · simp only [Option.some.injEq] at hChk; subst hChk
        exact ⟨hRem, hPrev⟩
      · cases hChk
  | succ n =>
      unfold checkArm64AtomBlockInsnsSuperFast at hChk
      have hStep4 : ∀ (b0 b1 b2 b3 : BitVec 8) (remRest : List (BitVec 8)),
          remBytes = b0 :: b1 :: b2 :: b3 :: remRest →
          remRest = atom.bytes.drop (curOff + 4) ∧
          (∀ b4, some (b0, b1, b2, b3) = some b4 →
            4 ≤ curOff + 4 ∧ word32Of4Bytes b4 = word32OfRem (atom.bytes.drop (curOff + 4 - 4))) := by
        intro b0 b1 b2 b3 remRest hEq
        have hDrop : atom.bytes.drop curOff = b0 :: b1 :: b2 :: b3 :: remRest := hRem.symm.trans hEq
        have hRest : remRest = atom.bytes.drop (curOff + 4) := by
          have := congrArg (List.drop 4) hDrop
          simpa [List.drop_drop] using this.symm
        refine ⟨hRest, ?_⟩
        intro b4 hb4; injection hb4 with hb4; subst hb4
        refine ⟨by omega, ?_⟩
        simp only [Nat.add_sub_cancel, hDrop, word32OfRem, word32Of4Bytes]
      have hRem4 : v4DropFast 4 remBytes = atom.bytes.drop (curOff + 4) ∧
          (∀ b4, some (bytes4OfRem remBytes) = some b4 →
            4 ≤ curOff + 4 ∧ word32Of4Bytes b4 = word32OfRem (atom.bytes.drop (curOff + 4 - 4))) := by
        refine ⟨by rw [v4DropFast_eq_drop, hRem, List.drop_drop], ?_⟩
        intro b4 hb4; injection hb4 with hb4; subst hb4
        exact ⟨by omega, by simp [Nat.add_sub_cancel, word32Of4Bytes_bytes4OfRem, hRem]⟩
      have hRem8 : v4DropFast 4 (v4DropFast 4 remBytes) = atom.bytes.drop (curOff + 8) ∧
          (∀ b4, some (bytes4OfRem (v4DropFast 4 remBytes)) = some b4 →
            4 ≤ curOff + 8 ∧ word32Of4Bytes b4 = word32OfRem (atom.bytes.drop (curOff + 8 - 4))) := by
        refine ⟨by rw [v4DropFast_eq_drop, v4DropFast_eq_drop, hRem, List.drop_drop, List.drop_drop], ?_⟩
        intro b4 hb4; injection hb4 with hb4; subst hb4
        have hSub : curOff + 8 - 4 = curOff + 4 := by omega
        exact ⟨by omega, by simp [hSub, word32Of4Bytes_bytes4OfRem, v4DropFast_eq_drop, hRem, List.drop_drop]⟩
      cases hRel : relocIdx.lookup curOff with
      | some r =>
          simp only [hRel] at hChk
          split at hChk
          · split at hChk
            · simp only [Option.some.injEq] at hChk; subst hChk; exact hRem4
            · cases hChk
          · split at hChk
            · split at hChk
              · split at hChk
                · simp only [Option.some.injEq] at hChk; subst hChk; exact ⟨hRem, hPrev⟩
                · cases hChk
              · split at hChk
                · exact ih n (by omega) _ _ _ _ _ _ _ _ hRem4.1 hRem4.2 hChk
                · cases n with
                  | zero => cases hChk
                  | succ n' =>
                      cases remOps with
                      | nil => cases hChk
                      | cons _ _ =>
                          dsimp only at hChk
                          split at hChk
                          · exact ih n' (by omega) _ _ _ _ _ _ _ _ hRem8.1 hRem8.2 hChk
                          · cases hChk
            · split at hChk
              · split at hChk
                · exact ih n (by omega) _ _ _ _ _ _ _ _ hRem4.1 hRem4.2 hChk
                · split at hChk
                  · exact ih n (by omega) _ _ _ _ _ _ _ _ hRem4.1 hRem4.2 hChk
                  · cases hChk
              · split at hChk
                · split at hChk
                  · exact ih n (by omega) _ _ _ _ _ _ _ _ hRem4.1 hRem4.2 hChk
                  · split at hChk
                    · exact ih n (by omega) _ _ _ _ _ _ _ _ hRem4.1 hRem4.2 hChk
                    · split at hChk
                      · exact ih n (by omega) _ _ _ _ _ _ _ _ hRem4.1 hRem4.2 hChk
                      · cases hChk
                · split at hChk
                  · split at hChk
                    · exact ih n (by omega) _ _ _ _ _ _ _ _ hRem4.1 hRem4.2 hChk
                    · split at hChk
                      · exact ih n (by omega) _ _ _ _ _ _ _ _ hRem4.1 hRem4.2 hChk
                      · cases n with
                        | zero => cases hChk
                        | succ n' =>
                            dsimp only at hChk
                            split at hChk
                            · exact ih n' (by omega) _ _ _ _ _ _ _ _ hRem8.1 hRem8.2 hChk
                            · cases hChk
                  · split at hChk
                    · split at hChk
                      · exact ih n (by omega) _ _ _ _ _ _ _ _ hRem4.1 hRem4.2 hChk
                      · split at hChk
                        · exact ih n (by omega) _ _ _ _ _ _ _ _ hRem4.1 hRem4.2 hChk
                        · cases hChk
                    · split at hChk
                      · cases n with
                        | zero => cases hChk
                        | succ n1 =>
                          cases n1 with
                          | zero => cases hChk
                          | succ n2 =>
                            cases n2 with
                            | zero => cases hChk
                            | succ n' =>
                              cases remOps with
                              | nil => cases hChk
                              | cons _ _ =>
                                  dsimp only at hChk
                                  split at hChk
                                  · have hRem16 : v4DropFast 4 (v4DropFast 12 remBytes) = atom.bytes.drop (curOff + 16) ∧
                                        (∀ b4, some (bytes4OfRem (v4DropFast 12 remBytes)) = some b4 →
                                          4 ≤ curOff + 16 ∧ word32Of4Bytes b4 = word32OfRem (atom.bytes.drop (curOff + 16 - 4))) := by
                                      refine ⟨by rw [v4DropFast_eq_drop, v4DropFast_eq_drop, hRem, List.drop_drop, List.drop_drop], ?_⟩
                                      intro b4 hb4; injection hb4 with hb4; subst hb4
                                      have hSub : curOff + 16 - 4 = curOff + 12 := by omega
                                      exact ⟨by omega, by simp [hSub, word32Of4Bytes_bytes4OfRem, v4DropFast_eq_drop, hRem, List.drop_drop]⟩
                                    exact ih n' (by omega) _ _ _ _ _ _ _ _ hRem16.1 hRem16.2 hChk
                                  · cases hChk
                      · split at hChk
                        · exact ih n (by omega) _ _ _ _ _ _ _ _ hRem4.1 hRem4.2 hChk
                        · cases hChk
      | none =>
          simp only [hRel] at hChk
          cases hBs : remBytes with
          | nil => rw [hBs] at hChk; cases hChk
          | cons b0 r1 =>
          cases r1 with
          | nil => rw [hBs] at hChk; cases hChk
          | cons b1 r2 =>
          cases r2 with
          | nil => rw [hBs] at hChk; cases hChk
          | cons b2 r3 =>
          cases r3 with
          | nil => rw [hBs] at hChk; cases hChk
          | cons b3 remRest =>
              rw [hBs] at hChk; dsimp only at hChk
              have hS4 := hStep4 b0 b1 b2 b3 remRest hBs
              cases hDec : decodeFastBytes4 b0 b1 b2 b3 with
              | none => rw [hDec] at hChk; cases hChk
              | some insn =>
                  rw [hDec] at hChk; dsimp only at hChk
                  cases n with
                  | zero =>
                      dsimp only at hChk
                      cases hBad : checkArm64AtomBadInsnFast forbidTpidr (b0, b1, b2, b3) insn with
                      | true => rw [hBad] at hChk; simp only [↓reduceIte] at hChk; cases hChk
                      | false =>
                          rw [hBad] at hChk; simp only [Bool.false_eq_true, ↓reduceIte] at hChk
                          cases hTerm : checkArm64TermFast cc blkTree allInRegSaved
                              (BitVec.ofNat 64 curOff) insn fst remOps term with
                          | true =>
                              rw [hTerm] at hChk; simp only [↓reduceIte] at hChk
                              split at hChk
                              · simp only [Option.some.injEq] at hChk; subst hChk; exact hS4
                              · cases hChk
                          | false =>
                              rw [hTerm] at hChk; simp only [Bool.false_eq_true, ↓reduceIte] at hChk
                              have hIf : ∀ (fb : Bool) (x : Option BytesCursor),
                                  (if fb = true then some (curOff + 4, some (b0, b1, b2, b3), remRest) else x) = some curOut →
                                  curOut = (curOff + 4, some (b0, b1, b2, b3), remRest) ∨ x = some curOut := by
                                intro fb x hx; cases fb
                                · exact Or.inr hx
                                · simp only [↓reduceIte, Option.some.injEq] at hx; exact Or.inl hx.symm
                              rcases hIf _ _ hChk with rfl | hChk
                              · exact hS4
                              · cases hStep : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64
                                    forbidTpidr 0 curOff (b0, b1, b2, b3) remRest insn fst freeSlots d64Spills remOps with
                                | step1 fst' fs' d64' opsRest =>
                                    rw [hStep] at hChk
                                    exact ih 0 (by omega) _ _ _ _ _ _ _ _ hS4.1 hS4.2 hChk
                                | probe5 _ _ _ | goMulti _ _ _ _ | fail => rw [hStep] at hChk; cases hChk
                  | succ m =>
                      dsimp only at hChk
                      cases hStep : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64
                          forbidTpidr (m + 1) curOff (b0, b1, b2, b3) remRest insn fst freeSlots d64Spills remOps with
                      | step1 fst' fs' d64' opsRest =>
                          rw [hStep] at hChk
                          exact ih (m + 1) (by omega) _ _ _ _ _ _ _ _ hS4.1 hS4.2 hChk
                      | probe5 remRest20 fst' opsRest =>
                          rw [hStep] at hChk
                          cases m with
                          | zero => cases hChk
                          | succ m1 =>
                            cases m1 with
                            | zero => cases hChk
                            | succ m2 =>
                              cases m2 with
                              | zero => cases hChk
                              | succ n' =>
                                simp only [Option.map_eq_some_iff] at hChk
                                rcases hChk with ⟨_, _, rfl⟩
                                exact cursorValid_init atom.bytes
                      | goMulti extra remAfter fst' fs' =>
                          rw [hStep] at hChk
                          simp only [Option.map_eq_some_iff] at hChk
                          rcases hChk with ⟨_, _, rfl⟩
                          exact cursorValid_init atom.bytes
                      | fail => rw [hStep] at hChk; cases hChk

private theorem checkArm64AtomBlockInsnsSuperFast_prevB_isSome
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (entry : BlockId) (initFreeSlots : List Int)
    (blkTree : IdxTree Arm64AtomBlockHint) (relocIdx : RelocIndex)
    (allInRegSaved : PreservedMap Arm64Loc)
    (localBaseOff : Option Int) (anyBlkD64 forbidTpidr : Bool) (term : Term) :
    ∀ (count curOff : Nat) (p1 p2 : Option Bytes4) (remBytes : List (BitVec 8))
      (fst : FastStepState) (freeSlots : List Int) (d64Spills : List (Arm64Loc × Int))
      (remOps : List Op),
      p1.map word32Of4Bytes = p2.map word32Of4Bytes →
      (checkArm64AtomBlockInsnsSuperFast atom ccTable cc hints entry initFreeSlots
        blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr term
        count curOff p1 remBytes fst freeSlots d64Spills remOps).isSome =
      (checkArm64AtomBlockInsnsSuperFast atom ccTable cc hints entry initFreeSlots
        blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr term
        count curOff p2 remBytes fst freeSlots d64Spills remOps).isSome := by
  intro count curOff p1 p2 remBytes fst freeSlots d64Spills remOps hP
  cases count with
  | zero =>
      unfold checkArm64AtomBlockInsnsSuperFast
      split <;> rfl
  | succ n =>
      unfold checkArm64AtomBlockInsnsSuperFast
      cases relocIdx.lookup curOff with
      | some r =>
          dsimp only
          rw [hP]
          split
          · rfl
          · split
            · split
              · split <;> rfl
              · rfl
            · rfl
      | none =>
          cases remBytes with
          | nil => rfl
          | cons b0 r1 =>
          cases r1 with
          | nil => rfl
          | cons b1 r2 =>
          cases r2 with
          | nil => rfl
          | cons b2 r3 =>
          cases r3 with
          | nil => rfl
          | cons b3 remRest => rfl

private theorem checkArm64AtomBlockSuperFast_cursor_indep
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (entry : BlockId) (initFreeSlots : List Int)
    (blkTree : IdxTree Arm64AtomBlockHint) (relocIdx : RelocIndex)
    (allInRegSaved : PreservedMap Arm64Loc)
    (localBaseOff : Option Int) (anyBlkD64 forbidTpidr : Bool)
    (h : Arm64AtomBlockHint) (blk : V4Block) {c1 c2 : BytesCursor}
    (h1 : CursorValid atom.bytes c1) (h2 : CursorValid atom.bytes c2) :
    ((checkArm64AtomBlockSuperFast atom ccTable cc hints entry initFreeSlots
        blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr c1 h blk).isSome =
     (checkArm64AtomBlockSuperFast atom ccTable cc hints entry initFreeSlots
        blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr c2 h blk).isSome) ∧
    (∀ c', checkArm64AtomBlockSuperFast atom ccTable cc hints entry initFreeSlots
        blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr c1 h blk = some c' →
      CursorValid atom.bytes c') := by
  rcases blk with ⟨blkParams, blkOps, blkTerm⟩
  unfold checkArm64AtomBlockSuperFast
  cases hDead : h.dead with
  | true =>
      simp only [↓reduceIte]
      cases blkTerm with
      | unreachable =>
          dsimp only
          by_cases hC : (!h.stop && blkOps.isEmpty && true) = true
          · simp only [hC, ↓reduceIte]
            exact ⟨rfl, fun c' hc => by injection hc with hc; subst hc; exact h1⟩
          · simp only [hC]
            exact ⟨rfl, fun _ hc => (nomatch hc)⟩
      | _ =>
          simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨trivial, fun _ hc => (nomatch hc)⟩
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hStop : h.stop with
      | true =>
          simp only [↓reduceIte]
          exact ⟨trivial, fun _ hc => (nomatch hc)⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases checkArm64AtomUndefLocsFast cc h.undefLocs _ blkOps with
          | none => exact ⟨rfl, fun _ hc => (nomatch hc)⟩
          | some p =>
              rcases p with ⟨fst1, ops1⟩
              dsimp only
              cases hLen : Nat.beq h.insnsLen 0 with
              | true =>
                  simp only [↓reduceIte]
                  by_cases hF : (checkArm64FallthroughFast blkTree
                      (BitVec.ofNat 64 h.off) fst1 ops1 blkTerm &&
                      checkTermFreeSlotsFast blkTree initFreeSlots h.freeSlots blkTerm &&
                      checkTermD64SpillsFast blkTree h.d64Spills blkTerm) = true
                  · simp only [hF, ↓reduceIte]
                    exact ⟨rfl, fun c' hc => by injection hc with hc; subst hc; exact h1⟩
                  · simp only [hF]
                    exact ⟨rfl, fun _ hc => (nomatch hc)⟩
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  cases hMod : Nat.beq (h.off % 4) 0 with
                  | false =>
                      simp only [Bool.not_false, ↓reduceIte]
                      exact ⟨trivial, fun _ hc => (nomatch hc)⟩
                  | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      have hs1 := seekBytes_sound atom.bytes h.off h1
                      have hs2 := seekBytes_sound atom.bytes h.off h2
                      have hRemEq : (seekBytes atom.bytes h.off c1).2 = (seekBytes atom.bytes h.off c2).2 :=
                        hs1.1.trans hs2.1.symm
                      have hPrevEq : (seekBytes atom.bytes h.off c1).1.map word32Of4Bytes =
                          (seekBytes atom.bytes h.off c2).1.map word32Of4Bytes :=
                        hs1.2.trans hs2.2.symm
                      refine ⟨?_, ?_⟩
                      · rw [hRemEq]
                        exact checkArm64AtomBlockInsnsSuperFast_prevB_isSome atom ccTable cc hints entry
                          initFreeSlots blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr
                          blkTerm h.insnsLen h.off _ _ _ fst1 h.freeSlots h.d64Spills ops1 hPrevEq
                      · intro c' hc
                        have hPrev1 : ∀ b4, (seekBytes atom.bytes h.off c1).1 = some b4 →
                            4 ≤ h.off ∧ word32Of4Bytes b4 = word32OfRem (atom.bytes.drop (h.off - 4)) := by
                          intro b4 hb4
                          have hm := hs1.2
                          rw [hb4, Option.map_some] at hm
                          split at hm
                          · rename_i h4
                            simp only [Option.some.injEq] at hm
                            exact ⟨h4, hm⟩
                          · cases hm
                        exact checkArm64AtomBlockInsnsSuperFast_cursor_valid atom ccTable cc hints entry
                          initFreeSlots blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr
                          blkTerm h.insnsLen h.off _ _ fst1 h.freeSlots h.d64Spills ops1 c' hs1.1 hPrev1 hc

public theorem checkArm64AtomBlocksAuxSuperFast_cursor_indep
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (entry : BlockId) (initFreeSlots : List Int)
    (blkTree : IdxTree Arm64AtomBlockHint) (relocIdx : RelocIndex)
    (allInRegSaved : PreservedMap Arm64Loc)
    (localBaseOff : Option Int) (anyBlkD64 forbidTpidr : Bool) :
    ∀ (hs : List Arm64AtomBlockHint) (bs : List V4Block) {c1 c2 : BytesCursor},
      CursorValid atom.bytes c1 → CursorValid atom.bytes c2 →
      checkArm64AtomBlocksAuxSuperFast atom ccTable cc hints entry initFreeSlots
        blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr c1 hs bs =
      checkArm64AtomBlocksAuxSuperFast atom ccTable cc hints entry initFreeSlots
        blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr c2 hs bs
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _ => rfl
  | h :: hs, b :: bs, c1, c2, h1, h2 => by
      unfold checkArm64AtomBlocksAuxSuperFast
      have hB12 := checkArm64AtomBlockSuperFast_cursor_indep atom ccTable cc hints entry initFreeSlots
        blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr h b h1 h2
      have hB21 := checkArm64AtomBlockSuperFast_cursor_indep atom ccTable cc hints entry initFreeSlots
        blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr h b h2 h1
      cases hr1 : checkArm64AtomBlockSuperFast atom ccTable cc hints entry initFreeSlots
          blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr c1 h b with
      | none =>
          cases hr2 : checkArm64AtomBlockSuperFast atom ccTable cc hints entry initFreeSlots
              blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr c2 h b with
          | none => rfl
          | some c2' =>
              have := hB12.1; rw [hr1, hr2] at this; cases this
      | some c1' =>
          cases hr2 : checkArm64AtomBlockSuperFast atom ccTable cc hints entry initFreeSlots
              blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr c2 h b with
          | none =>
              have := hB12.1; rw [hr1, hr2] at this; cases this
          | some c2' =>
              exact checkArm64AtomBlocksAuxSuperFast_cursor_indep atom ccTable cc hints entry initFreeSlots
                blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr hs bs
                (hB12.2 c1' hr1) (hB21.2 c2' hr2)

public theorem checkArm64AtomBlocksAuxSuperFast_append
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (entry : BlockId) (initFreeSlots : List Int)
    (blkTree : IdxTree Arm64AtomBlockHint) (relocIdx : RelocIndex)
    (allInRegSaved : PreservedMap Arm64Loc)
    (localBaseOff : Option Int) (anyBlkD64 forbidTpidr : Bool) :
    ∀ (hs1 hs2 : List Arm64AtomBlockHint) (bs1 bs2 : List V4Block) {c : BytesCursor},
      CursorValid atom.bytes c →
      checkArm64AtomBlocksAuxSuperFast atom ccTable cc hints entry initFreeSlots
        blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr c hs1 bs1 = true →
      checkArm64AtomBlocksAuxSuperFast atom ccTable cc hints entry initFreeSlots
        blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr c hs2 bs2 = true →
      checkArm64AtomBlocksAuxSuperFast atom ccTable cc hints entry initFreeSlots
        blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr c (hs1 ++ hs2) (bs1 ++ bs2) = true
  | [], hs2, [], bs2, _, _, _, h2 => h2
  | [], _, _ :: _, _, _, _, h1, _ => by simp [checkArm64AtomBlocksAuxSuperFast] at h1
  | _ :: _, _, [], _, _, _, h1, _ => by simp [checkArm64AtomBlocksAuxSuperFast] at h1
  | h :: hs1, hs2, b :: bs1, bs2, c, hCur, h1, h2 => by
      simp only [List.cons_append, checkArm64AtomBlocksAuxSuperFast] at h1 ⊢
      cases hr : checkArm64AtomBlockSuperFast atom ccTable cc hints entry initFreeSlots
          blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr c h b with
      | none => rw [hr] at h1; cases h1
      | some c' =>
          rw [hr] at h1
          have hCur' := (checkArm64AtomBlockSuperFast_cursor_indep atom ccTable cc hints entry initFreeSlots
            blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr h b hCur hCur).2 c' hr
          have h2' : checkArm64AtomBlocksAuxSuperFast atom ccTable cc hints entry initFreeSlots
              blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr c' hs2 bs2 = true := by
            rw [checkArm64AtomBlocksAuxSuperFast_cursor_indep atom ccTable cc hints entry initFreeSlots
              blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr hs2 bs2 hCur' hCur]
            exact h2
          exact checkArm64AtomBlocksAuxSuperFast_append atom ccTable cc hints entry initFreeSlots
            blkTree relocIdx allInRegSaved localBaseOff anyBlkD64 forbidTpidr hs1 hs2 bs1 bs2 hCur' h1 h2'

/-! ## 7. Main Soundness Theorem: `SuperFast` → `FastLoop` → `BlocksAuxNoTpidr` -/

private theorem checkArm64AtomBlockInsnsSuperFast_sound
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (entry : BlockId) (initFreeSlots : List Int)
    (localBaseOff : Option Int) (anyBlkD64 forbidTpidr : Bool) (term : Term) :
    ∀ (count curOff : Nat) (prevB? : Option Bytes4) (remBytes : List (BitVec 8))
      (fst : FastStepState) (st : Arm64StepState) (freeSlots : List Int)
      (d64Spills : List (Arm64Loc × Int)) (remOps : List Op) (curOut : BytesCursor),
      FastStepState.Rel fst st →
      checkArm64AtomBlockInsnsSuperFast atom ccTable cc hints entry initFreeSlots
        (IdxTree.ofList hints.blocks) (RelocIndex.ofList atom.relocs)
        (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc)
        localBaseOff anyBlkD64 forbidTpidr term
        count curOff prevB? remBytes fst freeSlots d64Spills remOps = some curOut →
      checkArm64AtomBlockInsnsFastLoop atom ccTable cc hints
        (mcfgOfBase 0#64 entry hints.blocks) initFreeSlots
        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
        localBaseOff anyBlkD64 forbidTpidr term
        count curOff (prevB?.map word32Of4Bytes) remBytes st freeSlots d64Spills remOps = true := by
  intro count
  induction count using Nat.strongRecOn with
  | ind count ih =>
  intro curOff prevB? remBytes fst st freeSlots d64Spills remOps curOut hRel hChk
  have hMcfg := mcfgOfBase_blocks_addr entry hints.blocks
  cases count with
  | zero =>
      unfold checkArm64AtomBlockInsnsSuperFast at hChk
      unfold checkArm64AtomBlockInsnsFastLoop
      split at hChk
      · rename_i hCond
        simp only [Bool.and_eq_true] at hCond ⊢
        refine ⟨⟨checkArm64FallthroughFast_sound (mcfgOfBase 0#64 entry hints.blocks) hints.blocks hMcfg
          (BitVec.ofNat 64 curOff) remOps term hRel hCond.1.1, ?_⟩, ?_⟩
        · rw [← checkTermFreeSlotsFast_eq hints.blocks initFreeSlots freeSlots term]; exact hCond.1.2
        · rw [← checkTermD64SpillsFast_eq hints.blocks d64Spills term]; exact hCond.2
      · cases hChk
  | succ n =>
      unfold checkArm64AtomBlockInsnsSuperFast at hChk
      rw [RelocIndex.lookup_ofList] at hChk
      cases hReloc : relocSiteAt atom.relocs curOff with
      | some r =>
          rw [hReloc] at hChk
          dsimp only at hChk ⊢
          -- Rewrite target via `checkArm64AtomBlockInsnsFastLoop_equiv` from `st` to `fst.toStepState`!
          have hLoopEq := checkArm64AtomBlockInsnsFastLoop_equiv atom ccTable cc hints
            (mcfgOfBase 0#64 entry hints.blocks) initFreeSlots
            (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
            (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
            (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
            (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
            localBaseOff anyBlkD64 forbidTpidr term (n + 1) curOff
            (prevB?.map word32Of4Bytes) remBytes fst.toStepState st freeSlots d64Spills remOps
            (fastStepState_rel_toStepState_equiv hRel)
          rw [← hLoopEq]
          unfold checkArm64AtomBlockInsnsFastLoop
          rw [hReloc]; dsimp only at hChk ⊢
          simp only [v4DropFast_eq_drop, word32Of4Bytes_bytes4OfRem,
            checkTermFreeSlotsFast_eq, checkTermD64SpillsFast_eq] at hChk ⊢
          by_cases hK : (r.kind == .jump26) = true
          · simp only [hK, ↓reduceIte] at hChk ⊢
            split at hChk
            · rename_i hT; exact hT
            · cases hChk
          · simp only [hK, Bool.false_eq_true, ↓reduceIte] at hChk ⊢
            by_cases hK2 : (r.kind == .adrpHi21) = true
            · simp only [hK2, ↓reduceIte] at hChk ⊢
              by_cases hJT : ((n == 5) && remOps.isEmpty &&
                  checkArm64AtomJumpTableRem atom cc hints (mcfgOfBase 0#64 entry hints.blocks)
                    (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
                    (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
                    (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
                    (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
                    curOff remBytes (word32OfRem remBytes) (word32OfRem (remBytes.drop 4))
                    fst.toStepState term) = true
              · simp only [hJT, ↓reduceIte] at hChk ⊢
                split at hChk
                · rename_i hT; exact hT
                · cases hChk
              · simp only [hJT, Bool.false_eq_true, ↓reduceIte] at hChk ⊢
                split at hChk
                · rename_i st' opsRest _
                  simpa [Option.map_some, word32Of4Bytes_bytes4OfRem] using
                    ih n (by omega) _ _ _ _ st' _ _ _ _ (FastStepState.rel_ofStepState st') hChk
                · cases n with
                  | zero => cases hChk
                  | succ n' =>
                      cases remOps with
                      | nil => cases hChk
                      | cons op opsRest =>
                          dsimp only at hChk ⊢
                          split at hChk
                          · rename_i st' _
                            have h1 := ih n' (by omega) _ _ _ _ st' _ _ _ _ (FastStepState.rel_ofStepState st') hChk
                            simpa [Option.map_some, word32Of4Bytes_bytes4OfRem] using h1
                          · cases hChk
            · simp only [hK2, Bool.false_eq_true, ↓reduceIte] at hChk ⊢
              by_cases hK3 : (r.kind == .addLo12) = true
              · simp only [hK3, ↓reduceIte] at hChk ⊢
                split at hChk
                · rename_i st' opsRest _
                  simpa [Option.map_some, word32Of4Bytes_bytes4OfRem] using
                    ih n (by omega) _ _ _ _ st' _ _ _ _ (FastStepState.rel_ofStepState st') hChk
                · split at hChk
                  · rename_i st' opsRest _
                    simpa [Option.map_some, word32Of4Bytes_bytes4OfRem] using
                      ih n (by omega) _ _ _ _ st' _ _ _ _ (FastStepState.rel_ofStepState st') hChk
                  · cases hChk
              · simp only [hK3, Bool.false_eq_true, ↓reduceIte] at hChk ⊢
                by_cases hK4 : (lo12RelocScale? r.kind).isSome = true
                · simp only [hK4, ↓reduceIte] at hChk ⊢
                  split at hChk
                  · rename_i st' opsRest _
                    simpa [Option.map_some, word32Of4Bytes_bytes4OfRem] using
                      ih n (by omega) _ _ _ _ st' _ _ _ _ (FastStepState.rel_ofStepState st') hChk
                  · split at hChk
                    · rename_i st' opsRest _
                      simpa [Option.map_some, word32Of4Bytes_bytes4OfRem] using
                        ih n (by omega) _ _ _ _ st' _ _ _ _ (FastStepState.rel_ofStepState st') hChk
                    · split at hChk
                      · rename_i st' opsRest _
                        simpa [Option.map_some, word32Of4Bytes_bytes4OfRem] using
                          ih n (by omega) _ _ _ _ st' _ _ _ _ (FastStepState.rel_ofStepState st') hChk
                      · cases hChk
                · simp only [hK4, Bool.false_eq_true, ↓reduceIte] at hChk ⊢
                  by_cases hK5 : (r.kind == .adrGotPage) = true
                  · simp only [hK5, ↓reduceIte] at hChk ⊢
                    split at hChk
                    · rename_i st' opsRest _
                      simpa [Option.map_some, word32Of4Bytes_bytes4OfRem] using
                        ih n (by omega) _ _ _ _ st' _ _ _ _ (FastStepState.rel_ofStepState st') hChk
                    · split at hChk
                      · rename_i st' opsRest _
                        simpa [Option.map_some, word32Of4Bytes_bytes4OfRem] using
                          ih n (by omega) _ _ _ _ st' _ _ _ _ (FastStepState.rel_ofStepState st') hChk
                      · cases n with
                        | zero => cases hChk
                        | succ n' =>
                            dsimp only at hChk ⊢
                            split at hChk
                            · rename_i st' opsRest _
                              have h1 := ih n' (by omega) _ _ _ _ st' _ _ _ _ (FastStepState.rel_ofStepState st') hChk
                              simpa [Option.map_some, word32Of4Bytes_bytes4OfRem] using h1
                            · cases hChk
                  · simp only [hK5, Bool.false_eq_true, ↓reduceIte] at hChk ⊢
                    by_cases hK6 : (r.kind == .ld64GotLo12Nc) = true
                    · simp only [hK6, ↓reduceIte] at hChk ⊢
                      split at hChk
                      · rename_i st' opsRest _
                        simpa [Option.map_some, word32Of4Bytes_bytes4OfRem] using
                          ih n (by omega) _ _ _ _ st' _ _ _ _ (FastStepState.rel_ofStepState st') hChk
                      · split at hChk
                        · rename_i st' opsRest _
                          simpa [Option.map_some, word32Of4Bytes_bytes4OfRem] using
                            ih n (by omega) _ _ _ _ st' _ _ _ _ (FastStepState.rel_ofStepState st') hChk
                        · cases hChk
                    · simp only [hK6, Bool.false_eq_true, ↓reduceIte] at hChk ⊢
                      by_cases hK7 : (r.kind == .tlsdescAdrPage21) = true
                      · simp only [hK7, ↓reduceIte] at hChk ⊢
                        cases n with
                        | zero => cases hChk
                        | succ n1 =>
                          cases n1 with
                          | zero => cases hChk
                          | succ n2 =>
                            cases n2 with
                            | zero => cases hChk
                            | succ n' =>
                              cases remOps with
                              | nil => cases hChk
                              | cons op opsRest =>
                                  dsimp only at hChk ⊢
                                  split at hChk
                                  · rename_i st' _
                                    have hRec := ih n' (by omega) _ _ _ _ st' _ _ _ _ (FastStepState.rel_ofStepState st') hChk
                                    simpa [Option.map_some, word32Of4Bytes_bytes4OfRem] using hRec
                                  · cases hChk
                      · simp only [hK7, Bool.false_eq_true, ↓reduceIte] at hChk ⊢
                        split at hChk
                        · rename_i st' opsRest _
                          simpa [Option.map_some, word32Of4Bytes_bytes4OfRem] using
                            ih n (by omega) _ _ _ _ st' _ _ _ _ (FastStepState.rel_ofStepState st') hChk
                        · cases hChk
      | none =>
          unfold checkArm64AtomBlockInsnsFastLoop
          rw [hReloc] at hChk ⊢
          dsimp only at hChk ⊢
          cases remBytes with
          | nil => cases hChk
          | cons b0 r1 =>
          cases r1 with
          | nil => cases hChk
          | cons b1 r2 =>
          cases r2 with
          | nil => cases hChk
          | cons b2 r3 =>
          cases r3 with
          | nil => cases hChk
          | cons b3 remRest =>
              dsimp only at hChk ⊢
              cases hDecFast : AtomSep.FastDecode.decodeFastBytes4 b0 b1 b2 b3 with
              | none => rw [hDecFast] at hChk; cases hChk
              | some insn =>
                  rw [hDecFast] at hChk
                  rw [AtomSep.FastDecode.decodeFastBytes4_sound b0 b1 b2 b3 insn hDecFast]
                  dsimp only at hChk ⊢
                  cases n with
                  | zero =>
                      rw [checkArm64AtomBadInsnFast_eq] at hChk
                      cases hBad : checkArm64AtomBadInsn forbidTpidr (b3 ++ b2 ++ b1 ++ b0) insn with
                      | true =>
                          have hW : word32Of4Bytes (b0, b1, b2, b3) = b3 ++ b2 ++ b1 ++ b0 := rfl
                          rw [hW, hBad] at hChk; cases hChk
                      | false =>
                          have hW : word32Of4Bytes (b0, b1, b2, b3) = b3 ++ b2 ++ b1 ++ b0 := rfl
                          rw [hW, hBad] at hChk
                          simp only [Bool.false_eq_true, ↓reduceIte] at hChk ⊢
                          cases hTermFast : checkArm64TermFast cc (IdxTree.ofList hints.blocks)
                              (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc)
                              (BitVec.ofNat 64 curOff) insn fst remOps term with
                          | true =>
                              rw [hTermFast] at hChk
                              simp only [↓reduceIte] at hChk
                              split at hChk
                              · rename_i hSlots
                                simp only [checkTermFreeSlotsFast_eq, checkTermD64SpillsFast_eq] at hSlots
                                have hTermRef := checkArm64TermFast_sound cc
                                  (mcfgOfBase 0#64 entry hints.blocks) hints.blocks hMcfg
                                  (BitVec.ofNat 64 curOff) insn remOps term hRel hTermFast
                                -- Notice `checkArm64TermFast = true` excludes `.tailCall`/`.tailCallInd`/`.switch`,
                                -- so `TailBrFast` and `SwitchFast` are both `false`!
                                have hNotTail : checkArm64AtomTailBrFast ccTable cc hints curOff insn st remOps term = false := by
                                  cases insn with
                                  | br r =>
                                      cases term with
                                      | unreachable => simp [checkArm64AtomTailBrFast, checkArm64AtomTailBr]
                                      | _ => cases remOps <;> simp [checkArm64TermFast] at hTermFast
                                  | _ => rfl
                                have hNotSw : checkArm64AtomSwitchFast atom hints (mcfgOfBase 0#64 entry hints.blocks)
                                    (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
                                    (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
                                    (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
                                    (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
                                    curOff insn st remOps term = false := by
                                  cases insn with
                                  | br r =>
                                      cases term with
                                      | unreachable => rfl
                                      | _ => cases remOps <;> simp [checkArm64TermFast] at hTermFast
                                  | _ => rfl
                                simp only [hNotTail, hNotSw, hTermRef, Bool.false_eq_true, ↓reduceIte]
                                exact hSlots
                              · cases hChk
                          | false =>
                              rw [hTermFast] at hChk
                              simp only [Bool.false_eq_true, ↓reduceIte] at hChk
                              -- Split `if fallbackTerm then ... else ...` without consuming `insn`!
                              have hIf : ∀ (fb : Bool) (x : Option BytesCursor),
                                  (if fb = true then some (curOff + 4, some (b0, b1, b2, b3), remRest) else x) = some curOut →
                                  fb = true ∨ (fb = false ∧ x = some curOut) := by
                                intro fb x hx; cases fb
                                · exact Or.inr ⟨rfl, hx⟩
                                · exact Or.inl rfl
                              rcases hIf _ _ hChk with hFbTerm | ⟨hNoFbTerm, hChk⟩
                              · have hLoopEq := checkArm64AtomBlockInsnsFastLoop_equiv atom ccTable cc hints
                                  (mcfgOfBase 0#64 entry hints.blocks) initFreeSlots
                                  (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
                                  (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
                                  (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
                                  (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
                                  localBaseOff anyBlkD64 forbidTpidr term 1 curOff
                                  (prevB?.map word32Of4Bytes) (b0 :: b1 :: b2 :: b3 :: remRest)
                                  fst.toStepState st freeSlots d64Spills remOps
                                  (fastStepState_rel_toStepState_equiv hRel)
                                unfold checkArm64AtomBlockInsnsFastLoop at hLoopEq
                                rw [hReloc] at hLoopEq; dsimp only at hLoopEq
                                rw [AtomSep.FastDecode.decodeFastBytes4_sound b0 b1 b2 b3 insn hDecFast] at hLoopEq
                                dsimp only at hLoopEq
                                simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hLoopEq
                                rw [← hLoopEq]
                                cases insn with
                                | br r =>
                                    dsimp only at hFbTerm
                                    simp only [checkTermFreeSlotsFast_eq, checkTermD64SpillsFast_eq] at hFbTerm
                                    split at hFbTerm
                                    · rename_i hTB; simp only [hTB, ↓reduceIte]; exact hFbTerm
                                    · rename_i hTB
                                      simp only [hTB]
                                      simp only [Bool.and_eq_true] at hFbTerm
                                      simp only [hFbTerm.1.1, ↓reduceIte]
                                      exact Bool.and_eq_true _ _ |>.mpr ⟨hFbTerm.1.2, hFbTerm.2⟩
                                | system isBrk imm16 =>
                                    dsimp only at hFbTerm
                                    simp only [checkTermFreeSlotsFast_eq, checkTermD64SpillsFast_eq,
                                      Bool.and_eq_true] at hFbTerm
                                    simp only [checkArm64AtomTailBrFast, checkArm64AtomSwitchFast,
                                      Bool.false_eq_true, ↓reduceIte, hFbTerm.1.1]
                                    exact Bool.and_eq_true _ _ |>.mpr ⟨hFbTerm.1.2, hFbTerm.2⟩
                                | _ => cases hFbTerm
                              · have hNotTail : checkArm64AtomTailBrFast ccTable cc hints curOff insn st remOps term = false := by
                                  cases insn with
                                  | br r =>
                                      cases hStep : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64
                                          forbidTpidr 0 curOff (b0, b1, b2, b3) remRest (.br r) fst freeSlots d64Spills remOps with
                                      | step1 fst' fs' d64' opsRest =>
                                          have hS := (checkArm64AtomNonRelocStepSuperFast_sound atom ccTable cc hints localBaseOff
                                            anyBlkD64 forbidTpidr 0 curOff (b0, b1, b2, b3) remRest (.br r) freeSlots d64Spills
                                            remOps hRel).1 fst' fs' d64' opsRest hStep
                                          rcases hS with ⟨_, _, hFast⟩
                                          simp [checkArm64AtomNonRelocStepFast, findArm64InsnSplitFast] at hFast
                                      | _ => rw [hStep] at hChk; cases hChk
                                  | _ => rfl
                                have hNotSw : checkArm64AtomSwitchFast atom hints (mcfgOfBase 0#64 entry hints.blocks)
                                    (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
                                    (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
                                    (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
                                    (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
                                    curOff insn st remOps term = false := by
                                  cases insn with
                                  | br r =>
                                      cases hStep : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64
                                          forbidTpidr 0 curOff (b0, b1, b2, b3) remRest (.br r) fst freeSlots d64Spills remOps with
                                      | step1 fst' fs' d64' opsRest =>
                                          have hS := (checkArm64AtomNonRelocStepSuperFast_sound atom ccTable cc hints localBaseOff
                                            anyBlkD64 forbidTpidr 0 curOff (b0, b1, b2, b3) remRest (.br r) freeSlots d64Spills
                                            remOps hRel).1 fst' fs' d64' opsRest hStep
                                          rcases hS with ⟨_, _, hFast⟩
                                          simp [checkArm64AtomNonRelocStepFast, findArm64InsnSplitFast] at hFast
                                      | _ => rw [hStep] at hChk; cases hChk
                                  | _ => rfl
                                have hNotTerm : checkArm64Term cc (mcfgOfBase 0#64 entry hints.blocks)
                                    (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
                                    (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
                                    (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
                                    (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
                                    (BitVec.ofNat 64 curOff) insn st remOps term = false := by
                                  cases insn with
                                  | system isBrk imm16 =>
                                      cases hT : checkArm64Term cc (mcfgOfBase 0#64 entry hints.blocks)
                                          (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
                                          (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
                                          (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
                                          (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
                                          (BitVec.ofNat 64 curOff) (.system isBrk imm16) st remOps term with
                                      | false => rfl
                                      | true =>
                                          have hTEq := checkArm64Term_equiv (fastStepState_rel_toStepState_equiv hRel)
                                            cc (mcfgOfBase 0#64 entry hints.blocks)
                                            (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
                                            (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
                                            (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
                                            (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
                                            (BitVec.ofNat 64 curOff) (.system isBrk imm16) remOps term
                                          have hUnr : term = .unreachable := by
                                            cases term with
                                            | unreachable => rfl
                                            | _ => cases isBrk <;> simp [checkArm64Term] at hT
                                          subst hUnr
                                          rw [← hTEq] at hT
                                          dsimp only at hNoFbTerm
                                          simp [hT, checkTermFreeSlotsFast, checkTermD64SpillsFast] at hNoFbTerm
                                  | _ =>
                                      rw [← checkArm64TermFast_eq_nonSystem cc entry hints.blocks _ _ remOps term hRel
                                        (by intro _ _ h; cases h)]
                                      exact hTermFast
                                simp only [hNotTail, hNotSw, hNotTerm, Bool.false_eq_true, ↓reduceIte]
                                cases hStep : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64
                                    forbidTpidr 0 curOff (b0, b1, b2, b3) remRest insn fst freeSlots d64Spills remOps with
                                | step1 fst' fs' d64' opsRest =>
                                    rw [hStep] at hChk
                                    rcases (checkArm64AtomNonRelocStepSuperFast_sound atom ccTable cc hints localBaseOff anyBlkD64
                                      forbidTpidr 0 curOff (b0, b1, b2, b3) remRest insn freeSlots d64Spills remOps hRel).1
                                      fst' fs' d64' opsRest hStep with ⟨st', hRel', hRef⟩
                                    rw [hW] at hRef
                                    rw [hRef]; dsimp only
                                    exact ih 0 (by omega) _ _ _ _ st' _ _ _ _ hRel' hChk
                                | probe5 _ _ _ | goMulti _ _ _ _ | fail => rw [hStep] at hChk; cases hChk
                  | succ m =>
                      dsimp only at hChk ⊢
                      have hW : word32Of4Bytes (b0, b1, b2, b3) = b3 ++ b2 ++ b1 ++ b0 := rfl
                      cases hStep : checkArm64AtomNonRelocStepSuperFast atom ccTable cc hints localBaseOff anyBlkD64
                          forbidTpidr (m + 1) curOff (b0, b1, b2, b3) remRest insn fst freeSlots d64Spills remOps with
                      | step1 fst' fs' d64' opsRest =>
                          rw [hStep] at hChk
                          rcases (checkArm64AtomNonRelocStepSuperFast_sound atom ccTable cc hints localBaseOff anyBlkD64
                            forbidTpidr (m + 1) curOff (b0, b1, b2, b3) remRest insn freeSlots d64Spills remOps hRel).1
                            fst' fs' d64' opsRest hStep with ⟨st', hRel', hRef⟩
                          rw [hW] at hRef; rw [hRef]; dsimp only
                          exact ih (m + 1) (by omega) _ _ _ _ st' _ _ _ _ hRel' hChk
                      | probe5 remRest20 fst' opsRest =>
                          rw [hStep] at hChk
                          rcases (checkArm64AtomNonRelocStepSuperFast_sound atom ccTable cc hints localBaseOff anyBlkD64
                            forbidTpidr (m + 1) curOff (b0, b1, b2, b3) remRest insn freeSlots d64Spills remOps hRel).2.1
                            remRest20 fst' opsRest hStep with ⟨st', hRel', hRef⟩
                          rw [hW] at hRef; rw [hRef]; dsimp only
                          cases m with
                          | zero => cases hChk
                          | succ m1 =>
                            cases m1 with
                            | zero => cases hChk
                            | succ m2 =>
                              cases m2 with
                              | zero => cases hChk
                              | succ n' =>
                                simp only [Option.map_eq_some_iff] at hChk
                                rcases hChk with ⟨cur1, hRec, _⟩
                                exact ih n' (by omega) _ _ _ _ st' _ _ _ _ hRel' hRec
                      | goMulti extra remAfter fst' fs' =>
                          rw [hStep] at hChk
                          rcases (checkArm64AtomNonRelocStepSuperFast_sound atom ccTable cc hints localBaseOff anyBlkD64
                            forbidTpidr (m + 1) curOff (b0, b1, b2, b3) remRest insn freeSlots d64Spills remOps hRel).2.2
                            extra remAfter fst' fs' hStep with ⟨st', hRel', hRef⟩
                          rw [hW] at hRef; rw [hRef]; dsimp only
                          simp only [Option.map_eq_some_iff] at hChk
                          rcases hChk with ⟨cur1, hRec, _⟩
                          cases extra with
                          | succ e1 =>
                              cases e1 with
                              | zero =>
                                  exact ih m (by omega) _ _ _ _ st' _ _ _ _ hRel' hRec
                              | succ e2 =>
                                  cases e2 with
                                  | zero =>
                                      cases m with
                                      | zero => cases hRec
                                      | succ n' => exact ih n' (by omega) _ _ _ _ st' _ _ _ _ hRel' hRec
                                  | succ e3 =>
                                      cases e3 with
                                      | zero =>
                                          cases m with
                                          | zero => cases hRec
                                          | succ m1 =>
                                            cases m1 with
                                            | zero => cases hRec
                                            | succ n' => exact ih n' (by omega) _ _ _ _ st' _ _ _ _ hRel' hRec
                                      | succ e4 =>
                                          cases e4 with
                                          | zero =>
                                              cases m with
                                              | zero => cases hRec
                                              | succ m1 =>
                                                cases m1 with
                                                | zero => cases hRec
                                                | succ m2 =>
                                                  cases m2 with
                                                  | zero => cases hRec
                                                  | succ n' => exact ih n' (by omega) _ _ _ _ st' _ _ _ _ hRel' hRec
                                          | succ _ => cases hRec
                          | zero => cases hRec
                      | fail => rw [hStep] at hChk; cases hChk

public theorem checkArm64AtomBlocksAuxSuperFast_to_noTpidrAux
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (entry : BlockId) (initFreeSlots : List Int)
    (localBaseOff : Option Int) (anyBlkD64 : Bool) :
    ∀ (cur : BytesCursor) (hs : List Arm64AtomBlockHint) (bs : List V4Block),
      CursorValid atom.bytes cur →
      checkArm64AtomBlocksAuxSuperFast atom ccTable cc hints entry initFreeSlots
        (IdxTree.ofList hints.blocks) (RelocIndex.ofList atom.relocs)
        (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc)
        localBaseOff anyBlkD64 true cur hs bs = true →
      checkArm64AtomBlocksAuxNoTpidr atom ccTable cc hints
        (mcfgOfBase 0#64 entry hints.blocks) initFreeSlots
        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
        localBaseOff anyBlkD64 hs bs = true
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, _, h => by simp [checkArm64AtomBlocksAuxSuperFast] at h
  | _, _ :: _, [], _, h => by simp [checkArm64AtomBlocksAuxSuperFast] at h
  | cur, h :: hs, b :: bs, hCur, hChk => by
      simp only [checkArm64AtomBlocksAuxSuperFast] at hChk
      cases hBlk : checkArm64AtomBlockSuperFast atom ccTable cc hints entry initFreeSlots
          (IdxTree.ofList hints.blocks) (RelocIndex.ofList atom.relocs)
          (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc)
          localBaseOff anyBlkD64 true cur h b with
      | none => rw [hBlk] at hChk; cases hChk
      | some cur' =>
          rw [hBlk] at hChk
          have hCur' := (checkArm64AtomBlockSuperFast_cursor_indep atom ccTable cc hints entry initFreeSlots
            (IdxTree.ofList hints.blocks) (RelocIndex.ofList atom.relocs)
            (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc)
            localBaseOff anyBlkD64 true h b hCur hCur).2 cur' hBlk
          have hRest := checkArm64AtomBlocksAuxSuperFast_to_noTpidrAux atom ccTable cc hints entry
            initFreeSlots localBaseOff anyBlkD64 cur' hs bs hCur' hChk
          simp only [checkArm64AtomBlocksAuxNoTpidr, Bool.and_eq_true]
          refine ⟨?_, hRest⟩
          -- Prove `checkArm64AtomBlockWith ... = true` from `hBlk`.
          rcases b with ⟨bParams, bOps, bTerm⟩
          unfold checkArm64AtomBlockSuperFast at hBlk
          unfold checkArm64AtomBlockWith
          cases hDead : h.dead with
          | true =>
              simp only [hDead, ↓reduceIte] at hBlk ⊢
              cases bTerm with
              | unreachable =>
                  dsimp only at hBlk ⊢
                  by_cases hC : (!h.stop && bOps.isEmpty && true) = true
                  · exact hC
                  · simp only [hC] at hBlk; cases hBlk
              | _ =>
                  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hBlk; cases hBlk
          | false =>
              simp only [hDead, Bool.false_eq_true, ↓reduceIte] at hBlk ⊢
              cases hStop : h.stop with
              | true => simp [hStop] at hBlk
              | false =>
                  simp only [hStop, Bool.false_eq_true, ↓reduceIte] at hBlk ⊢
                  let st0 : Arm64StepState :=
                    { locMap := h.entryLocs, spOffset := h.spOff, savedMap := h.saved,
                      retState := h.retState, spills := hints.spills }
                  have hRel0 : FastStepState.Rel
                      { flm := FastLocMap.ofList h.entryLocs, spOffset := h.spOff, savedMap := h.saved,
                        inRegMask := savedInRegMask h.saved, retState := h.retState, spills := hints.spills } st0 :=
                    ⟨FastLocMap.rel_ofList h.entryLocs, rfl, rfl, rfl, rfl, rfl⟩
                  cases hU : checkArm64AtomUndefLocsFast cc h.undefLocs _ bOps with
                  | none => rw [hU] at hBlk; cases hBlk
                  | some p =>
                      rcases p with ⟨fst1, ops1⟩
                      rw [hU] at hBlk; dsimp only at hBlk
                      rcases checkArm64AtomUndefLocsFast_rel cc h.undefLocs hRel0 hU with ⟨st1, hRel1, hURef⟩
                      rw [hURef]; dsimp only
                      unfold checkArm64AtomBlockInsnsWith
                      cases hLen0 : Nat.beq h.insnsLen 0 with
                      | true =>
                          have hZ : h.insnsLen = 0 := Nat.eq_of_beq_eq_true hLen0
                          rw [hLen0] at hBlk; simp only [↓reduceIte] at hBlk
                          rw [hZ]; simp only [beq_self_eq_true, ↓reduceIte]
                          split at hBlk
                          · rename_i hCond
                            simp only [Bool.and_eq_true] at hCond
                            unfold checkArm64AtomBlockInsnsFastLoop
                            simp only [Bool.and_eq_true]
                            refine ⟨⟨checkArm64FallthroughFast_sound (mcfgOfBase 0#64 entry hints.blocks)
                              hints.blocks (mcfgOfBase_blocks_addr entry hints.blocks)
                              (BitVec.ofNat 64 h.off) ops1 bTerm hRel1 hCond.1.1, ?_⟩, ?_⟩
                            · rw [← checkTermFreeSlotsFast_eq hints.blocks initFreeSlots h.freeSlots bTerm]; exact hCond.1.2
                            · rw [← checkTermD64SpillsFast_eq hints.blocks h.d64Spills bTerm]; exact hCond.2
                          · cases hBlk
                      | false =>
                          have hNz : (h.insnsLen == 0) = false := hLen0
                          rw [hLen0] at hBlk; simp only [Bool.false_eq_true, ↓reduceIte] at hBlk
                          rw [hNz]; simp only [Bool.false_eq_true, ↓reduceIte]
                          cases hMod : Nat.beq (h.off % 4) 0 with
                          | false => simp [hMod] at hBlk
                          | true =>
                              have hModEq : h.off % 4 = 0 := Nat.eq_of_beq_eq_true hMod
                              simp only [hMod, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hBlk
                              simp only [hModEq, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                              have hSeek := seekBytes_sound atom.bytes h.off hCur
                              have hSound := checkArm64AtomBlockInsnsSuperFast_sound atom ccTable cc hints entry
                                initFreeSlots localBaseOff anyBlkD64 true bTerm h.insnsLen h.off
                                (seekBytes atom.bytes h.off cur).1 (seekBytes atom.bytes h.off cur).2
                                fst1 st1 h.freeSlots h.d64Spills ops1 cur' hRel1 hBlk
                              rw [hSeek.1, hSeek.2] at hSound
                              by_cases hGe4 : 4 ≤ h.off
                              · simp only [hGe4, ↓reduceIte] at hSound ⊢
                                have hDrop4 : (atom.bytes.drop (h.off - 4)).drop 4 = atom.bytes.drop h.off := by
                                  rw [List.drop_drop]; congr 1; omega
                                rwa [hDrop4]
                              · simp only [hGe4, ↓reduceIte] at hSound ⊢
                                exact hSound

end ProofLib.Arm64.V4

