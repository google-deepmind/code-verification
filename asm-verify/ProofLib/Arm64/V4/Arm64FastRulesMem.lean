/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64FastHelpers
public import ProofLib.Arm64.V4.Arm64RulesMem
public import ProofLib.Arm64.V4.Arm64RulesSimdMem
public import ProofLib.Arm64.V4.Arm64RulesMemExt
public import ProofLib.Arm64.V4.Arm64Rules

/-!
# Fast-State Cert 1 Memory, SIMD Memory, & Extended Memory Checkers (`ProofLib.Arm64.V4.Arm64FastRulesMem`)

Drop-in `FastStepState` + `stripPrefixOps?` checkers for AArch64 scalar memory (`LDR*`/`STR*`/32-bit
`LDP`/`LDPSW`/`STP`), SIMD/FP memory (`LDR`/`STR`/`LDP`/`STP` SIMD across `B8`/`H16`/`S32`/`D64`/
`Q128`), and extended memory rules (SP-relative `allocaAddr 0` address and memory accesses, 64-bit
and 32-bit pair `LDP`/`STP`, and 0-op frame-pointer setup), eliminating `LocMap` list traversals,
`PreservedMap.hasInReg` linear scans, `Decidable`/`dite`, `List.take`/`List.drop`, and quadratic
prefix scanning in kernel `decide +kernel`.

- **Layer / Role**: AArch64 V4 L0 → L1 fast memory checker rules (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V4

open _root_.Arm64
open ProofLib.V4
open ProofLib.V4.L1

public section

/-! ## 1. Pure Primitives & Shared Fast Memory Helpers -/

/-- Structural `Int` equality avoiding `DecidableEq Int`. -/
@[expose] def intEqFast : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.beq a b
  | .negSucc a, .negSucc b => Nat.beq a b
  | _, _ => false

/-- Structural `Int` less-or-equal avoiding `DecidableLE Int`. -/
@[expose] def intLeFast : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.ble a b
  | .negSucc _, .ofNat _ => true
  | .ofNat _, .negSucc _ => false
  | .negSucc a, .negSucc b => Nat.ble b a

/-- Pure `Nat.beq` check for whether a register is a tracked GPR (`X0..X30`), avoiding `dite`. -/
@[expose] def isTrackedGprFast : Reg → Bool
  | .gpr idx => !(Nat.beq idx.toNat 31)
  | _ => false

/-- Direct `FastLocMap` version of `lookupRegOps` (zero `dite` / `LocMap.lookup`). -/
@[expose] def lookupRegOpsFast (fm : FastLocMap) (r : Reg) : Option (List Op × Nat × VarId) :=
  match r with
  | .xzr => some ([.pure (.const .w64 0#64) []], 1, 0)
  | _ =>
      match fm.lookupReg true r with
      | some v => some ([], 0, v)
      | none => none

/-- Direct `FastLocMap` version of `lookupReg32Op` (zero `dite` / `LocMap.lookup`). -/
@[expose] def lookupReg32OpFast (fm : FastLocMap) (r : Reg) : Option Op :=
  match r with
  | .xzr => some (.pure (.const .w32 0#32) [])
  | _ =>
      match fm.lookupReg false r with
      | none => none
      | some vVar => some (.pure (.trunc .w64 .w32) [vVar])

/-- Direct zero-`dite` version of `ldp32ExtOps`. -/
@[expose] def ldp32ExtOpsFast (signed : Bool) (rt1 rt2 : Reg) :
    List Op × Nat × VarId × VarId :=
  match signed with
  | true => ([.pure (.sext .w32 .w64) [3], .pure (.sext .w32 .w64) [1]], 2, 1, 0)
  | false =>
      let has1 := isTrackedGprFast rt1
      let has2 := isTrackedGprFast rt2
      let ops1 : List Op := match has1 with | true => [.pure (.zext .w32 .w64) [3]] | false => []
      let k1 : Nat := match has1 with | true => 1 | false => 0
      let ops2 : List Op := match has2 with | true => [.pure (.zext .w32 .w64) [k1]] | false => []
      let k2 : Nat := match has2 with | true => 1 | false => 0
      (ops1 ++ ops2, Nat.add k1 k2, k2, 0)

/-- Zero-`Decidable` version of `checkSpillDemote`. -/
@[expose] def checkSpillDemoteFast (desc : SpillSlotDesc) (curSpOffset imm slotOff : Int)
    (w : MemW) : Bool :=
  intEqFast (curSpOffset + imm) (desc.offsetFromEntrySp + slotOff) &&
  intLeFast 0 slotOff &&
  intLeFast (slotOff + Int.ofNat w.bytes) (Int.ofNat desc.size)

/-- Fast `checkSpillDemotePrefix` operating directly on `FastStepState` with O(1) empty-spills exit. -/
@[expose] def checkSpillDemotePrefixFast
    (fst : FastStepState) (spVar : VarId) (imm : BitVec 64) (accessW : MemW) (ops : List Op) :
    Option AddrCheckRes :=
  match fst.spills with
  | [] => none
  | _ :: _ =>
      match ops with
      | .pure (.allocaAddr slot slotOff) [] :: rest =>
          match fst.spills.any (fun desc =>
              Nat.beq desc.slot slot &&
              checkSpillDemoteFast desc fst.spOffset imm.toInt slotOff accessW) with
          | false => none
          | true =>
              let expectedTail : List Op :=
                [ .pure (.const .w64 imm) [],
                  .pure (.bin .add .w64) [Nat.add spVar 2, 0],
                  .pure (.cmp .eq .w64) [2, 0],
                  .assert 0 ] ++ spAlignAssertOps (Nat.add spVar 4)
              match stripPrefixOps? rest expectedTail with
              | some restTail =>
                  some { pushed := 8, eaVar := 7, wbVar? := none, restOps := restTail }
              | none => none
      | _ => none

/-- Fast `checkAddrOps` over `FastStepState`, using `lookupRegOpsFast`, `stripPrefixOps?`, and
    pure `Nat` comparisons with zero `dite` / `Decidable`. -/
@[expose] def checkAddrOpsFast
    (fst : FastStepState) (addr : AddrMode) (accessW : MemW) (ops : List Op) :
    Option AddrCheckRes :=
  match addr with
  | .Offset base imm | .UnscaledOffset base imm =>
      match lookupRegOpsFast fst.flm base with
      | none => none
      | some (bOps, kb, bVar) =>
          let spillRes? : Option AddrCheckRes :=
            match base with
            | .sp => checkSpillDemotePrefixFast fst bVar imm accessW ops
            | _ => none
          match spillRes? with
          | some res => some res
          | none =>
              let (spOps, ks, bVar1) := baseSpOps base bVar
              let basePref := bOps ++ spOps
              match Nat.beq imm.toNat 0 with
              | true => matchOpsPrefix ops basePref (Nat.add kb ks) bVar1 none
              | false =>
                  let addPref := basePref ++
                    [.pure (.const .w64 imm) [], .pure (.bin .add .w64) [Nat.add bVar1 1, 0]]
                  matchOpsPrefix ops addPref (Nat.add (Nat.add kb ks) 2) 0 none
  | .PreIndex base imm =>
      match lookupRegOpsFast fst.flm base with
      | none => none
      | some (bOps, kb, bVar) =>
          let (spOps, ks, bVar1) := baseSpOps base bVar
          let pref := bOps ++ spOps ++
            [.pure (.const .w64 imm) [], .pure (.bin .add .w64) [Nat.add bVar1 1, 0]]
          matchOpsPrefix ops pref (Nat.add (Nat.add kb ks) 2) 0 (some 0)
  | .PostIndex base imm =>
      match lookupRegOpsFast fst.flm base with
      | none => none
      | some (bOps, kb, bVar) =>
          let (spOps, ks, bVar1) := baseSpOps base bVar
          let pref := bOps ++ spOps ++
            [.pure (.const .w64 imm) [], .pure (.bin .add .w64) [Nat.add bVar1 1, 0]]
          matchOpsPrefix ops pref (Nat.add (Nat.add kb ks) 2) (Nat.add bVar1 2) (some 0)
  | .RegOffset base index ext amount =>
      match Nat.blt amount 64 with
      | false => none
      | true =>
          match lookupRegOpsFast fst.flm base, lookupRegOpsFast fst.flm index with
          | some (bOps, kb, bVar), some (iOps, ki, iVar0) =>
              let (spOps, ks, bVar1) := baseSpOps base bVar
              let iVar := match Nat.beq ki 0 with
                | true => Nat.add (Nat.add iVar0 kb) ks
                | false => iVar0
              let (eOps, ke, eVar) := extendIdxOps iVar ext amount
              let pref := bOps ++ spOps ++ iOps ++ eOps ++
                [.pure (.bin .add .w64) [Nat.add (Nat.add bVar1 ki) ke, eVar]]
              matchOpsPrefix ops pref (Nat.add (Nat.add (Nat.add (Nat.add kb ks) ki) ke) 1) 0 none
          | _, _ => none

/-- Fast `checkAddrWbUpdate` on `FastStepState` / `FastLocMap`, using `maskHasGprIdx`,
    `canWriteGprIdxFast`, and `setGprIdx` with zero `dite` or `PreservedMap` traversal. -/
@[expose] def checkAddrWbUpdateFast (cc : CallConv Arm64Loc) (fst : FastStepState)
    (addr : AddrMode) (fmCur : FastLocMap) (wbVar? : Option VarId) :
    Option (FastLocMap × Int) :=
  match addr, wbVar? with
  | .PreIndex base imm, some wbV | .PostIndex base imm, some wbV =>
      match base with
      | .sp =>
          match maskHasGprIdx fst.inRegMask 31 with
          | true => none
          | false => some (fmCur.setGprIdx 31 wbV, fst.spOffset + imm.toInt)
      | .xzr => some (fmCur, fst.spOffset)
      | .gpr idx =>
          let n := idx.toNat
          match Nat.beq n 31 with
          | true => some (fmCur, fst.spOffset)
          | false =>
              match canWriteGprIdxFast cc fst n with
              | true => some (fmCur.setGprIdx n wbV, fst.spOffset)
              | false => none
  | .Offset _ _, none | .UnscaledOffset _ _, none | .RegOffset _ _ _ _, none =>
      some (fmCur, fst.spOffset)
  | _, _ => none

/-- Fast `checkGprWriteUpdate` on `FastStepState` / `FastLocMap` (zero `dite` / `LocMap.set`). -/
@[expose] def checkGprWriteUpdateFast (cc : CallConv Arm64Loc) (fst : FastStepState)
    (rt : Reg) (fmCur : FastLocMap) (valVar : VarId) : Option FastLocMap :=
  match rt with
  | .sp => none
  | .xzr => some fmCur
  | .gpr idx =>
      let n := idx.toNat
      match Nat.beq n 31 with
      | true => some fmCur
      | false =>
          match canWriteGprIdxFast cc fst n with
          | true => some (fmCur.setGprIdx n valVar)
          | false => none

/-- Fast `checkVRegWriteUpdate` on `FastStepState` / `FastLocMap` (zero `dite` / `LocMap.set`). -/
@[expose] def checkVRegWriteUpdateFast (fst : FastStepState)
    (vt : VReg) (fmCur : FastLocMap) (valVar : VarId) : Option FastLocMap :=
  match canWriteVRegIdxFast fst vt.toNat with
  | true => some (fmCur.setVRegIdx vt.toNat valVar)
  | false => none

/-! ### Relational & Prefix-Agreement Lemmas for Shared Helpers -/

private theorem nat_beq_eq_decide (a b : Nat) : Nat.beq a b = decide (a = b) := by
  cases h : Nat.beq a b with
  | true => have := Nat.eq_of_beq_eq_true h; subst this; simp
  | false =>
      have hne : a ≠ b := fun heq => by subst heq; simp at h
      simp [hne]

private theorem nat_ble_eq_decide (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  cases h : Nat.ble a b with
  | true => have hle := Nat.le_of_ble_eq_true h; simp [hle]
  | false =>
      have hgt : ¬ a ≤ b := fun hle => by
        have : Nat.ble a b = true := Nat.ble_eq.mpr hle
        rw [this] at h; cases h
      simp [hgt]

private theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl

private theorem intEqFast_eq_decide (a b : Int) : intEqFast a b = decide (a = b) := by
  cases a <;> cases b <;> simp [intEqFast, nat_beq_eq_decide] <;> omega

private theorem intLeFast_eq_decide (a b : Int) : intLeFast a b = decide (a ≤ b) := by
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n => simpa [intLeFast] using nat_ble_eq_decide m n
      | negSucc n => simp [intLeFast]; omega
  | negSucc m =>
      cases b with
      | ofNat n => simp [intLeFast]; omega
      | negSucc n =>
          have h1 : Int.negSucc m ≤ Int.negSucc n ↔ n ≤ m := by omega
          simp [intLeFast, h1, nat_ble_eq_decide]

private theorem bv64_toNat_beq_zero (imm : BitVec 64) :
    Nat.beq imm.toNat 0 = (imm == 0#64) := by
  cases h : Nat.beq imm.toNat 0 with
  | true =>
      have h0 : imm = 0#64 := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h)
      subst h0; rfl
  | false =>
      have hne : imm ≠ 0#64 := fun heq => by subst heq; cases h
      simp [hne]

private theorem ofVReg_eq (vt : VReg) : Arm64Loc.ofVReg vt = .v ⟨vt.toNat, vt.isLt⟩ := by
  simpa using Arm64Loc.ofVReg_toVReg? ⟨vt.toNat, vt.isLt⟩

private theorem stripPrefixOps?_append : ∀ (ops p1 p2 : List Op),
    stripPrefixOps? ops (p1 ++ p2) =
      match stripPrefixOps? ops p1 with
      | none => none
      | some rest => stripPrefixOps? rest p2
  | ops, [], p2 => by simp [stripPrefixOps?]
  | [], _ :: _, _ => by simp [stripPrefixOps?]
  | o :: os, x :: p1, p2 => by
      simp only [List.cons_append, stripPrefixOps?]
      cases arm64OpEq o x with
      | false => rfl
      | true => exact stripPrefixOps?_append os p1 p2

private theorem matchOpsPrefix_append_none_fast {ops p1 p2 : List Op} {k1 k2 : Nat}
    {e1 e2 : VarId} {wb1 wb2 : Option VarId}
    (h : matchOpsPrefix ops p1 k1 e1 wb1 = none) :
    matchOpsPrefix ops (p1 ++ p2) k2 e2 wb2 = none := by
  unfold matchOpsPrefix at h ⊢
  rw [stripPrefixOps?_append]
  cases hs : stripPrefixOps? ops p1 with
  | none => rfl
  | some _ => rw [hs] at h; cases h

theorem isTrackedGprFast_eq (r : Reg) :
    isTrackedGprFast r = (arm64GprLoc? r).isSome := by
  cases r with
  | xzr | sp => rfl
  | gpr idx =>
      have hlt32 : idx.toNat < 32 := idx.isLt
      simp only [isTrackedGprFast]
      cases hEq : Nat.beq idx.toNat 31 with
      | true =>
          have h31 : idx.toNat = 31 := Nat.eq_of_beq_eq_true hEq
          simp [arm64GprLoc?, h31]
      | false =>
          have hne : idx.toNat ≠ 31 := fun h => by
            have : Nat.beq idx.toNat 31 = true := by rw [h]; rfl
            rw [this] at hEq; cases hEq
          have hlt31 : idx.toNat < 31 := by omega
          simp [arm64GprLoc?, hlt31]

theorem ldp32ExtOpsFast_eq (signed : Bool) (rt1 rt2 : Reg) :
    ldp32ExtOpsFast signed rt1 rt2 = ldp32ExtOps signed rt1 rt2 := by
  unfold ldp32ExtOpsFast ldp32ExtOps
  cases signed with
  | true => rfl
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, isTrackedGprFast_eq]
      cases (arm64GprLoc? rt1).isSome <;> cases (arm64GprLoc? rt2).isSome <;> rfl

theorem lookupRegOpsFast_eq {fm : FastLocMap} {lm : LocMap Arm64Loc}
    (hRel : FastLocMap.Rel fm lm) (r : Reg) :
    lookupRegOpsFast fm r = lookupRegOps lm r := by
  unfold lookupRegOpsFast lookupRegOps
  cases r with
  | xzr => rfl
  | sp =>
      simp only [FastLocMap.lookupReg_eq, ↓reduceIte, arm64RegOrSpLoc?, hRel.2 .sp]; rfl
  | gpr idx =>
      simp only [FastLocMap.lookupReg_eq, ↓reduceIte]
      cases arm64RegOrSpLoc? (.gpr idx) with
      | none => rfl
      | some l => simp only [hRel.2 l]; rfl

theorem lookupReg32OpFast_eq {fm : FastLocMap} {lm : LocMap Arm64Loc}
    (hRel : FastLocMap.Rel fm lm) (r : Reg) :
    lookupReg32OpFast fm r = lookupReg32Op lm r := by
  unfold lookupReg32OpFast lookupReg32Op
  cases r with
  | xzr => rfl
  | sp =>
      simp only [FastLocMap.lookupReg_eq, Bool.false_eq_true, ↓reduceIte, arm64GprLoc?]
  | gpr idx =>
      simp only [FastLocMap.lookupReg_eq, Bool.false_eq_true, ↓reduceIte]
      cases arm64GprLoc? (.gpr idx) with
      | none => rfl
      | some l => simp only [hRel.2 l]; rfl

theorem checkSpillDemoteFast_eq (desc : SpillSlotDesc) (curSpOffset imm slotOff : Int)
    (w : MemW) :
    checkSpillDemoteFast desc curSpOffset imm slotOff w =
      checkSpillDemote desc curSpOffset imm slotOff w := by
  unfold checkSpillDemoteFast checkSpillDemote
  simp only [intEqFast_eq_decide, intLeFast_eq_decide]
  rfl

theorem checkSpillDemotePrefixFast_eq {fst : FastStepState} {st : Arm64StepState}
    (hRel : FastStepState.Rel fst st) (spVar : VarId) (imm : BitVec 64)
    (accessW : MemW) (ops : List Op) :
    checkSpillDemotePrefixFast fst spVar imm accessW ops =
      checkSpillDemotePrefix st spVar imm accessW ops := by
  rcases hRel with ⟨_, hSp, _, _, _, hSpills⟩
  unfold checkSpillDemotePrefixFast checkSpillDemotePrefix
  rw [hSp, hSpills]
  cases hS : st.spills with
  | nil =>
      cases ops with
      | nil => rfl
      | cons o rest =>
          cases o <;> try rfl
          rename_i pop args
          cases pop <;> try rfl
          cases args <;> rfl
  | cons d ds =>
      cases ops with
      | nil => rfl
      | cons o rest =>
          cases o <;> try rfl
          rename_i pop args
          cases pop <;> try rfl
          rename_i slot slotOff
          cases args with
          | cons _ _ => rfl
          | nil =>
              have hPred : (fun desc : SpillSlotDesc =>
                  Nat.beq desc.slot slot &&
                    checkSpillDemoteFast desc st.spOffset imm.toInt slotOff accessW) =
                  (fun desc : SpillSlotDesc =>
                  decide (desc.slot = slot) &&
                    checkSpillDemote desc st.spOffset imm.toInt slotOff accessW) := by
                funext desc
                rw [nat_beq_eq_decide, checkSpillDemoteFast_eq]
              simp only [hPred]; cases (d :: ds).any _ <;> rfl

theorem checkAddrOpsFast_eq {fst : FastStepState} {st : Arm64StepState}
    (hRel : FastStepState.Rel fst st) (addr : AddrMode) (accessW : MemW) (ops : List Op) :
    checkAddrOpsFast fst addr accessW ops = checkAddrOps st addr accessW ops := by
  have hLocRel := hRel.1
  cases addr with
  | Offset base imm | UnscaledOffset base imm =>
      simp only [checkAddrOpsFast, checkAddrOps]
      rw [lookupRegOpsFast_eq hLocRel base]
      cases lookupRegOps st.locMap base with
      | none => rfl
      | some p =>
          rcases p with ⟨bOps, kb, bVar⟩; dsimp only
          cases base with
          | sp =>
              dsimp only
              rw [checkSpillDemotePrefixFast_eq hRel bVar imm accessW ops]
              cases checkSpillDemotePrefix st bVar imm accessW ops with
              | some _ => rfl
              | none =>
                  dsimp only; rw [bv64_toNat_beq_zero imm]
                  cases hZ : (imm == 0#64) with
                  | false => rfl
                  | true =>
                      dsimp only
                      cases hM : matchOpsPrefix ops (bOps ++ (baseSpOps .sp bVar).1)
                          (kb + (baseSpOps .sp bVar).2.1) (baseSpOps .sp bVar).2.2 none with
                      | some _ => rfl
                      | none => symm; exact matchOpsPrefix_append_none_fast hM
          | gpr _ | xzr =>
              dsimp only; rw [bv64_toNat_beq_zero imm]
              cases hZ : (imm == 0#64) with
              | false => rfl
              | true =>
                  dsimp only
                  cases hM : matchOpsPrefix ops (bOps ++ (baseSpOps _ bVar).1)
                      (kb + (baseSpOps _ bVar).2.1) (baseSpOps _ bVar).2.2 none with
                  | some _ => rfl
                  | none => symm; exact matchOpsPrefix_append_none_fast hM
  | PreIndex base imm | PostIndex base imm =>
      simp only [checkAddrOpsFast, checkAddrOps]
      rw [lookupRegOpsFast_eq hLocRel base]
      cases lookupRegOps st.locMap base <;> rfl
  | RegOffset base index ext amount =>
      simp only [checkAddrOpsFast, checkAddrOps]
      cases hLt : Nat.blt amount 64 with
      | false =>
          have hGe : ¬ (amount < 64) := fun h => by
            have := (@Nat.blt_eq amount 64).mpr h; rw [this] at hLt; cases hLt
          simp [hGe]
      | true =>
          have hLtP : amount < 64 := (@Nat.blt_eq amount 64).mp hLt
          simp only [hLtP, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [lookupRegOpsFast_eq hLocRel base, lookupRegOpsFast_eq hLocRel index]
          cases lookupRegOps st.locMap base with
          | none => rfl
          | some p1 =>
              cases lookupRegOps st.locMap index with
              | none => rfl
              | some p2 =>
                  rcases p1 with ⟨bOps, kb, bVar⟩; rcases p2 with ⟨iOps, ki, iVar0⟩; dsimp only
                  cases hKi : Nat.beq ki 0 with
                  | true => have h0 := Nat.eq_of_beq_eq_true hKi; subst h0; rfl
                  | false =>
                      have hne : ki ≠ 0 := fun h => by subst h; cases hKi
                      simp [hne]

theorem checkAddrWbUpdateFast_rel (cc : CallConv Arm64Loc)
    {fst : FastStepState} {st : Arm64StepState}
    {fmCur fm' : FastLocMap} {lmCur : LocMap Arm64Loc}
    (addr : AddrMode) (wbVar? : Option VarId) (spOff' : Int)
    (hRel : FastStepState.Rel fst st)
    (hFm : FastLocMap.Rel fmCur lmCur)
    (hChk : checkAddrWbUpdateFast cc fst addr fmCur wbVar? = some (fm', spOff')) :
    ∃ lm', checkAddrWbUpdate cc st addr lmCur wbVar? = some (lm', spOff') ∧
      FastLocMap.Rel fm' lm' := by
  rcases hRel with ⟨hLocRel, hSp, hSaved, hMask, hRet, hSpills⟩
  have hRelFull : FastStepState.Rel fst st := ⟨hLocRel, hSp, hSaved, hMask, hRet, hSpills⟩
  cases addr with
  | Offset _ _ | UnscaledOffset _ _ | RegOffset _ _ _ _ =>
      cases wbVar? with
      | some _ => simp [checkAddrWbUpdateFast] at hChk
      | none =>
          simp only [checkAddrWbUpdateFast, Option.some.injEq, Prod.mk.injEq] at hChk
          rcases hChk with ⟨rfl, rfl⟩
          exact ⟨lmCur, by simp [checkAddrWbUpdate, hSp], hFm⟩
  | PreIndex base imm | PostIndex base imm =>
      cases wbVar? with
      | none => simp [checkAddrWbUpdateFast] at hChk
      | some wbV =>
          cases base with
          | sp =>
              simp only [checkAddrWbUpdateFast] at hChk
              cases hM : maskHasGprIdx fst.inRegMask 31 with
              | true => simp [hM] at hChk
              | false =>
                  simp only [hM, Option.some.injEq, Prod.mk.injEq] at hChk
                  rcases hChk with ⟨rfl, rfl⟩
                  have hNotIn : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp = false := by
                    rw [← maskHasInReg_savedInRegMask, ← hMask, ← maskHasGprIdx_eq_sp]; exact hM
                  refine ⟨@LocMap.set Arm64Loc arm64LocDecEq lmCur .sp wbV, ?_, ?_⟩
                  · simp [checkAddrWbUpdate, hNotIn, hSp]
                  · rw [FastLocMap.setGprIdx_eq_sp]; exact FastLocMap.rel_set hFm .sp wbV
          | xzr =>
              simp only [checkAddrWbUpdateFast, Option.some.injEq, Prod.mk.injEq] at hChk
              rcases hChk with ⟨rfl, rfl⟩
              exact ⟨lmCur, by simp [checkAddrWbUpdate, hSp], hFm⟩
          | gpr idx =>
              have hlt32 : idx.toNat < 32 := idx.isLt
              simp only [checkAddrWbUpdateFast] at hChk
              cases hEq : Nat.beq idx.toNat 31 with
              | true =>
                  rw [hEq] at hChk; simp only [Option.some.injEq, Prod.mk.injEq] at hChk
                  rcases hChk with ⟨rfl, rfl⟩
                  have h31 : idx.toNat = 31 := Nat.eq_of_beq_eq_true hEq
                  exact ⟨lmCur, by simp [checkAddrWbUpdate, arm64GprLoc?, h31, hSp], hFm⟩
              | false =>
                  rw [hEq] at hChk
                  have hne : idx.toNat ≠ 31 := fun h => by
                    have : Nat.beq idx.toNat 31 = true := by rw [h]; rfl
                    rw [this] at hEq; cases hEq
                  have hlt31 : idx.toNat < 31 := by omega
                  let nFin : Fin 31 := ⟨idx.toNat, hlt31⟩
                  cases hW : canWriteGprIdxFast cc fst idx.toNat with
                  | false => simp [hW] at hChk
                  | true =>
                      simp only [hW, Option.some.injEq, Prod.mk.injEq] at hChk
                      rcases hChk with ⟨rfl, rfl⟩
                      have hCan : canClobberLoc cc st (.x nFin) = true := by
                        unfold canClobberLoc
                        rw [← canWriteGprIdxFast_eq_x cc hRelFull nFin]; exact hW
                      refine ⟨@LocMap.set Arm64Loc arm64LocDecEq lmCur (.x nFin) wbV, ?_, ?_⟩
                      · simp [checkAddrWbUpdate, arm64GprLoc?, hlt31, hCan, hSp, nFin]
                      · change FastLocMap.Rel (fmCur.setGprIdx nFin.val wbV) _
                        rw [FastLocMap.setGprIdx_eq_x]; exact FastLocMap.rel_set hFm (.x nFin) wbV

theorem checkGprWriteUpdateFast_rel (cc : CallConv Arm64Loc)
    {fst : FastStepState} {st : Arm64StepState}
    {fmCur fm' : FastLocMap} {lmCur : LocMap Arm64Loc}
    (rt : Reg) (valVar : VarId)
    (hRel : FastStepState.Rel fst st)
    (hFm : FastLocMap.Rel fmCur lmCur)
    (hChk : checkGprWriteUpdateFast cc fst rt fmCur valVar = some fm') :
    ∃ lm', checkGprWriteUpdate cc st rt lmCur valVar = some lm' ∧
      FastLocMap.Rel fm' lm' := by
  cases rt with
  | sp => simp [checkGprWriteUpdateFast] at hChk
  | xzr =>
      simp only [checkGprWriteUpdateFast, Option.some.injEq] at hChk
      subst hChk; exact ⟨lmCur, rfl, hFm⟩
  | gpr idx =>
      have hlt32 : idx.toNat < 32 := idx.isLt
      simp only [checkGprWriteUpdateFast] at hChk
      cases hEq : Nat.beq idx.toNat 31 with
      | true =>
          rw [hEq] at hChk; simp only [Option.some.injEq] at hChk; subst hChk
          have h31 : idx.toNat = 31 := Nat.eq_of_beq_eq_true hEq
          exact ⟨lmCur, by simp [checkGprWriteUpdate, arm64GprLoc?, h31], hFm⟩
      | false =>
          rw [hEq] at hChk
          have hne : idx.toNat ≠ 31 := fun h => by
            have : Nat.beq idx.toNat 31 = true := by rw [h]; rfl
            rw [this] at hEq; cases hEq
          have hlt31 : idx.toNat < 31 := by omega
          let nFin : Fin 31 := ⟨idx.toNat, hlt31⟩
          cases hW : canWriteGprIdxFast cc fst idx.toNat with
          | false => simp [hW] at hChk
          | true =>
              simp only [hW, Option.some.injEq] at hChk; subst hChk
              have hCan : canClobberLoc cc st (.x nFin) = true := by
                unfold canClobberLoc
                rw [← canWriteGprIdxFast_eq_x cc hRel nFin]; exact hW
              refine ⟨@LocMap.set Arm64Loc arm64LocDecEq lmCur (.x nFin) valVar, ?_, ?_⟩
              · simp [checkGprWriteUpdate, arm64GprLoc?, hlt31, hCan, nFin]
              · change FastLocMap.Rel (fmCur.setGprIdx nFin.val valVar) _
                rw [FastLocMap.setGprIdx_eq_x]; exact FastLocMap.rel_set hFm (.x nFin) valVar

theorem checkVRegWriteUpdateFast_rel (cc : CallConv Arm64Loc)
    {fst : FastStepState} {st : Arm64StepState}
    {fmCur fm' : FastLocMap} {lmCur : LocMap Arm64Loc}
    (vt : VReg) (valVar : VarId)
    (hRel : FastStepState.Rel fst st)
    (hFm : FastLocMap.Rel fmCur lmCur)
    (hChk : checkVRegWriteUpdateFast fst vt fmCur valVar = some fm') :
    ∃ lm', checkVRegWriteUpdate cc st vt lmCur valVar = some lm' ∧
      FastLocMap.Rel fm' lm' := by
  let nFin : Fin 32 := ⟨vt.toNat, vt.isLt⟩
  simp only [checkVRegWriteUpdateFast] at hChk
  cases hW : canWriteVRegIdxFast fst vt.toNat with
  | false => simp [hW] at hChk
  | true =>
      simp only [hW, Option.some.injEq] at hChk; subst hChk
      have hCan : canClobberLoc cc st (Arm64Loc.ofVReg vt) = true := by
        rw [ofVReg_eq]; unfold canClobberLoc
        rw [← canWriteVRegIdxFast_eq cc hRel nFin]; exact hW
      refine ⟨@LocMap.set Arm64Loc arm64LocDecEq lmCur (Arm64Loc.ofVReg vt) valVar, ?_, ?_⟩
      · simp [checkVRegWriteUpdate, hCan]
      · rw [ofVReg_eq]; change FastLocMap.Rel (fmCur.setVRegIdx nFin.val valVar) _
        rw [FastLocMap.setVRegIdx_eq]; exact FastLocMap.rel_set hFm (.v nFin) valVar

private theorem lookupRegOps_shape {lm : LocMap Arm64Loc} {r : Reg} {bOps : List Op} {k : Nat}
    {v : VarId} (h : lookupRegOps lm r = some (bOps, k, v)) :
    (r = .xzr ∧ bOps = [.pure (.const .w64 0#64) []] ∧ k = 1) ∨
    (r ≠ .xzr ∧ bOps = [] ∧ k = 0) := by
  cases r with
  | xzr => simp [lookupRegOps] at h; exact Or.inl ⟨rfl, h.1.symm, h.2.1.symm⟩
  | sp =>
      unfold lookupRegOps at h; simp only [arm64RegOrSpLoc?] at h
      split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
      rcases h with ⟨rfl, rfl, _⟩; exact Or.inr ⟨by decide, rfl, rfl⟩
  | gpr idx =>
      unfold lookupRegOps at h
      split at h
      · split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
        rcases h with ⟨rfl, rfl, _⟩; exact Or.inr ⟨(fun h => by cases h), rfl, rfl⟩
      · cases h

private theorem lookupRegOps_len {lm : LocMap Arm64Loc} {r : Reg} {bOps : List Op} {k : Nat}
    {v : VarId} (h : lookupRegOps lm r = some (bOps, k, v)) :
    bOps.length = arm64SplitMemRegLen r := by
  rcases lookupRegOps_shape h with ⟨rfl, rfl, _⟩ | ⟨hne, rfl, _⟩
  · rfl
  · cases r with | xzr => exact (hne rfl).elim | sp | gpr _ => rfl

private theorem lookupReg32Op_shape {lm : LocMap Arm64Loc} {r : Reg} {op : Op}
    (h : lookupReg32Op lm r = some op) :
    op = .pure (.const .w32 0#32) [] ∨ ∃ v, op = .pure (.trunc .w64 .w32) [v] := by
  cases r with
  | xzr => simp [lookupReg32Op] at h; exact Or.inl h.symm
  | sp => simp [lookupReg32Op, arm64GprLoc?] at h
  | gpr idx =>
      unfold lookupReg32Op at h
      split at h
      · simp at h
      · split at h <;> simp at h
        exact Or.inr ⟨_, h.symm⟩

private theorem baseSpOps_len (base : Reg) (bVar : VarId) :
    (baseSpOps base bVar).1.length = arm64SplitMemSpLen base := by
  cases base <;> rfl

private theorem extendIdxOps_len (idxVar : VarId) (ext : ExtendType) (amount : Nat) :
    (extendIdxOps idxVar ext amount).1.length = arm64SplitMemExtendIdxLen ext amount := by
  unfold extendIdxOps arm64SplitMemExtendIdxLen
  cases ext <;> cases (amount == 0) <;> rfl

private theorem matchOpsPrefix_some_iff {ops pref : List Op} {k : Nat} {ea : VarId}
    {wb? : Option VarId} {res : AddrCheckRes} :
    matchOpsPrefix ops pref k ea wb? = some res ↔
      ∃ tail, ops = pref ++ tail ∧ res = { pushed := k, eaVar := ea, wbVar? := wb?, restOps := tail } := by
  unfold matchOpsPrefix
  constructor
  · intro h
    cases hs : stripPrefixOps? ops pref with
    | none => rw [hs] at h; cases h
    | some tail =>
        rw [hs] at h; cases h
        exact ⟨tail, (stripPrefixOps?_some_iff ops pref tail).mp hs, rfl⟩
  · rintro ⟨tail, hApp, rfl⟩
    rw [(stripPrefixOps?_some_iff ops pref tail).mpr hApp]

private theorem checkAddrOps_offset_nonSpill {st : Arm64StepState} {base : Reg} {imm : BitVec 64}
    {bOps : List Op} {kb : Nat} {bVar : VarId} {remOps : List Op} {res : AddrCheckRes}
    (hB : lookupRegOps st.locMap base = some (bOps, kb, bVar))
    (hAddr :
      (let (spOps, ks, bVar1) := baseSpOps base bVar
       let basePref := bOps ++ spOps
       let addPref := basePref ++ [.pure (.const .w64 imm) [], .pure (.bin .add .w64) [bVar1 + 1, 0]]
       if imm == 0#64 then
         match matchOpsPrefix remOps basePref (kb + ks) bVar1 none with
         | some r => some r
         | none => matchOpsPrefix remOps addPref (kb + ks + 2) 0 none
       else matchOpsPrefix remOps addPref (kb + ks + 2) 0 none) = some res) :
    let (spOps, ks, bVar1) := baseSpOps base bVar
    let pref := if imm == 0#64 then bOps ++ spOps
                else bOps ++ spOps ++ [.pure (.const .w64 imm) [], .pure (.bin .add .w64) [bVar1 + 1, 0]]
    remOps = pref ++ res.restOps ∧
    pref.length = arm64SplitMemRegLen base + arm64SplitMemSpLen base + (if imm == 0#64 then 0 else 2) ∧
    (base = .sp → ∃ r, pref = .pure (.const .w64 15#64) [] :: r) ∧
    res.pushed = (if imm == 0#64 then kb + ks else kb + ks + 2) ∧
    res.eaVar = (if imm == 0#64 then bVar1 else 0) ∧
    res.wbVar? = none := by
  have hbl := lookupRegOps_len hB
  dsimp only at hAddr ⊢
  cases hZ : (imm == 0#64) with
  | false =>
      simp only [hZ, Bool.false_eq_true, ↓reduceIte] at hAddr ⊢
      rcases matchOpsPrefix_some_iff.mp hAddr with ⟨tail, hApp, rfl⟩
      refine ⟨hApp, by simp [hbl, baseSpOps_len]; omega, ?_, rfl, rfl, rfl⟩
      intro hSp; subst hSp
      have hNil : bOps = [] := by
        rcases lookupRegOps_shape hB with ⟨h, _, _⟩ | ⟨_, h, _⟩
        · cases h
        · exact h
      rw [hNil]; exact ⟨_, rfl⟩
  | true =>
      simp only [hZ, ↓reduceIte] at hAddr ⊢
      cases hM : matchOpsPrefix remOps (bOps ++ (baseSpOps base bVar).1)
          (kb + (baseSpOps base bVar).2.1) (baseSpOps base bVar).2.2 none with
      | none => rw [hM, matchOpsPrefix_append_none_fast hM] at hAddr; cases hAddr
      | some r =>
          rw [hM] at hAddr; cases hAddr
          rcases matchOpsPrefix_some_iff.mp hM with ⟨tail, hApp, rfl⟩
          refine ⟨hApp, by simp [hbl, baseSpOps_len], ?_, rfl, rfl, rfl⟩
          intro hSp; subst hSp
          have hNil : bOps = [] := by
            rcases lookupRegOps_shape hB with ⟨h, _, _⟩ | ⟨_, h, _⟩
            · cases h
            · exact h
          rw [hNil]; exact ⟨_, rfl⟩

private theorem checkAddrOps_split {st : Arm64StepState} {addr : AddrMode} {accessW : MemW}
    {remOps : List Op} {res : AddrCheckRes}
    (hAddr : checkAddrOps st addr accessW remOps = some res) :
    ∃ addrPref,
      remOps = addrPref ++ res.restOps ∧
      arm64SplitAddrPrefLen? st addr remOps = some addrPref.length ∧
      (∀ tail : List Op,
        checkAddrOps st addr accessW (addrPref ++ tail) = some { res with restOps := tail }) ∧
      (∀ (p q : List Op) (resP : AddrCheckRes),
        remOps = p ++ q → checkAddrOps st addr accessW p = some resP →
        p = addrPref ++ resP.restOps ∧ resP.pushed = res.pushed ∧
          resP.eaVar = res.eaVar ∧ resP.wbVar? = res.wbVar?) := by
  cases addr with
  | Offset base imm | UnscaledOffset base imm =>
      unfold checkAddrOps at hAddr; dsimp only at hAddr
      cases hB : lookupRegOps st.locMap base with
      | none => rw [hB] at hAddr; cases hAddr
      | some p0 =>
          rcases p0 with ⟨bOps, kb, bVar⟩; rw [hB] at hAddr; dsimp only at hAddr
          cases base with
          | sp =>
              dsimp only at hAddr
              cases hSp : checkSpillDemotePrefix st bVar imm accessW remOps with
              | some r =>
                  rw [hSp] at hAddr; cases hAddr
                  unfold checkSpillDemotePrefix at hSp
                  cases remOps with
                  | nil => cases hSp
                  | cons o0 rest0 =>
                      cases o0 <;> try cases hSp
                      rename_i pop args
                      cases pop <;> try cases hSp
                      rename_i slot slotOff
                      cases args <;> try cases hSp
                      dsimp only at hSp
                      split at hSp
                      · rename_i hAny
                        let expectedTail : List Op :=
                          [ .pure (.const .w64 imm) [], .pure (.bin .add .w64) [bVar + 2, 0],
                            .pure (.cmp .eq .w64) [2, 0], .assert 0 ] ++ spAlignAssertOps (bVar + 4)
                        cases hStrip : stripPrefixOps? rest0 expectedTail with
                        | none => rw [hStrip] at hSp; cases hSp
                        | some restTail =>
                            rw [hStrip] at hSp; cases hSp
                            have hApp := (stripPrefixOps?_some_iff rest0 expectedTail restTail).mp hStrip
                            have hNonEmpty : st.spills.isEmpty = false := by
                              cases hS : st.spills with | nil => simp [hS] at hAny | cons _ _ => rfl
                            let addrPref : List Op := .pure (.allocaAddr slot slotOff) [] :: expectedTail
                            refine ⟨addrPref, by simp only [addrPref, List.cons_append, hApp],
                              by simp [arm64SplitAddrPrefLen?, hNonEmpty, addrPref, expectedTail, spAlignAssertOps],
                              ?_, ?_⟩
                            · intro tail
                              unfold checkAddrOps; simp only [hB]
                              unfold checkSpillDemotePrefix
                              simp only [addrPref, List.cons_append, hAny, ↓reduceIte, List.nil_append]
                              have hStT : stripPrefixOps? (expectedTail ++ tail) expectedTail = some tail :=
                                (stripPrefixOps?_some_iff _ _ _).mpr rfl
                              simp only [expectedTail, List.cons_append, List.nil_append] at hStT ⊢
                              rw [hStT]
                            · intro p q resP hPQ hP
                              unfold checkAddrOps at hP; simp only [hB] at hP
                              cases hSpP : checkSpillDemotePrefix st bVar imm accessW p with
                              | some rP =>
                                  rw [hSpP] at hP; cases hP
                                  cases p with
                                  | nil => simp [checkSpillDemotePrefix] at hSpP
                                  | cons p0 ps =>
                                      simp only [List.cons_append, List.cons.injEq] at hPQ
                                      rcases hPQ with ⟨rfl, _⟩
                                      unfold checkSpillDemotePrefix at hSpP
                                      simp only [hAny, ↓reduceIte] at hSpP
                                      cases hStP : stripPrefixOps? ps expectedTail with
                                      | none => rw [hStP] at hSpP; cases hSpP
                                      | some rtP =>
                                          rw [hStP] at hSpP; cases hSpP
                                          have hAppP := (stripPrefixOps?_some_iff ps expectedTail rtP).mp hStP
                                          exact ⟨by simp only [addrPref, List.cons_append, hAppP], rfl, rfl, rfl⟩
                              | none =>
                                  rw [hSpP] at hP
                                  rcases checkAddrOps_offset_nonSpill hB hP with ⟨hAppP, _, hHead, _, _, _⟩
                                  rcases hHead rfl with ⟨r0, hR0⟩
                                  rw [hR0] at hAppP; rw [hAppP] at hPQ; simp at hPQ
                      · cases hSp
              | none =>
                  rw [hSp] at hAddr
                  rcases checkAddrOps_offset_nonSpill hB hAddr with ⟨hApp, hLen, hHead, hPush, hEa, hWb⟩
                  let spOps := (baseSpOps .sp bVar).1
                  let ks := (baseSpOps .sp bVar).2.1
                  let bVar1 := (baseSpOps .sp bVar).2.2
                  let pref : List Op :=
                    if imm == 0#64 then bOps ++ spOps
                    else bOps ++ spOps ++ [.pure (.const .w64 imm) [], .pure (.bin .add .w64) [bVar1 + 1, 0]]
                  rcases hHead rfl with ⟨r0, hR0⟩
                  refine ⟨pref, hApp, ?_, ?_, ?_⟩
                  · rw [hApp, hR0]; simp only [List.cons_append, arm64SplitAddrPrefLen?]
                    exact congrArg some hLen.symm
                  · intro tail'
                    unfold checkAddrOps; simp only [hB]
                    have hSpNone : checkSpillDemotePrefix st bVar imm accessW (pref ++ tail') = none := by
                      dsimp only [pref, spOps, bVar1, baseSpOps]; rw [hR0]; rfl
                    rw [hSpNone]; dsimp only
                    cases hZ : (imm == 0#64) with
                    | false =>
                        have hEqP : pref = bOps ++ spOps ++ [.pure (.const .w64 imm) [], .pure (.bin .add .w64) [bVar1 + 1, 0]] := by simp [pref, hZ]
                        rw [hEqP]; simp only [Bool.false_eq_true, ↓reduceIte, spOps, bVar1,
                          matchOpsPrefix, (stripPrefixOps?_some_iff _ _ _).mpr rfl]
                        cases res
                        simp only [hZ, Bool.false_eq_true, ↓reduceIte] at hPush hEa hWb
                        simp only [hPush, hEa, hWb, baseSpOps]
                    | true =>
                        have hEqP : pref = bOps ++ spOps := by simp [pref, hZ]
                        rw [hEqP]; simp only [↓reduceIte, spOps, 
                          matchOpsPrefix, (stripPrefixOps?_some_iff _ _ _).mpr rfl]
                        cases res
                        simp only [hZ, ↓reduceIte] at hPush hEa hWb
                        simp only [hPush, hEa, hWb, baseSpOps]
                  · intro p q resP hPQ hP
                    unfold checkAddrOps at hP; simp only [hB] at hP
                    have hSpNoneP : checkSpillDemotePrefix st bVar imm accessW p = none := by
                      cases p with
                      | nil => rfl
                      | cons p0 ps =>
                          rw [hApp, hR0] at hPQ; simp only [List.cons_append, List.cons.injEq] at hPQ
                          rw [← hPQ.1]; rfl
                    rw [hSpNoneP] at hP
                    rcases checkAddrOps_offset_nonSpill hB hP with ⟨hAppP, _, _, hPushP, hEaP, hWbP⟩
                    exact ⟨hAppP, hPushP.trans hPush.symm, hEaP.trans hEa.symm, hWbP.trans hWb.symm⟩
          | gpr idx | xzr =>
              dsimp only at hAddr
              rcases checkAddrOps_offset_nonSpill hB hAddr with ⟨hApp, hLen, _, hPush, hEa, hWb⟩
              let pref : List Op :=
                if imm == 0#64 then bOps ++ []
                else bOps ++ [] ++ [.pure (.const .w64 imm) [], .pure (.bin .add .w64) [bVar + 1, 0]]
              refine ⟨pref, hApp, by rw [hLen]; cases remOps <;> simp [arm64SplitAddrPrefLen?], ?_, ?_⟩
              · intro tail'
                unfold checkAddrOps; simp only [hB]
                cases hZ : (imm == 0#64) with
                | false =>
                    have hEqP : pref = bOps ++ [] ++ [.pure (.const .w64 imm) [], .pure (.bin .add .w64) [bVar + 1, 0]] := by simp [pref, hZ]
                    rw [hEqP]; simp only [Bool.false_eq_true, ↓reduceIte, baseSpOps,
                      matchOpsPrefix, (stripPrefixOps?_some_iff _ _ _).mpr rfl]
                    cases res
                    simp only [hZ, Bool.false_eq_true, ↓reduceIte] at hPush hEa hWb
                    simp only [hPush, hEa, hWb]
                | true =>
                    have hEqP : pref = bOps ++ [] := by simp [pref, hZ]
                    rw [hEqP]; simp only [↓reduceIte, baseSpOps,
                      matchOpsPrefix, (stripPrefixOps?_some_iff _ _ _).mpr rfl]
                    cases res
                    simp only [hZ, ↓reduceIte] at hPush hEa hWb
                    simp only [hPush, hEa, hWb]
              · intro p q resP _ hP
                unfold checkAddrOps at hP; simp only [hB] at hP
                rcases checkAddrOps_offset_nonSpill hB hP with ⟨hAppP, _, _, hPushP, hEaP, hWbP⟩
                exact ⟨hAppP, hPushP.trans hPush.symm, hEaP.trans hEa.symm, hWbP.trans hWb.symm⟩
  | PreIndex base imm | PostIndex base imm =>
      unfold checkAddrOps at hAddr; dsimp only at hAddr
      cases hB : lookupRegOps st.locMap base with
      | none => rw [hB] at hAddr; cases hAddr
      | some p0 =>
          rcases p0 with ⟨bOps, kb, bVar⟩; rw [hB] at hAddr; dsimp only at hAddr
          have hbl := lookupRegOps_len hB
          rcases matchOpsPrefix_some_iff.mp hAddr with ⟨tail, hApp, rfl⟩
          refine ⟨_, hApp, by simp [arm64SplitAddrPrefLen?, hbl, baseSpOps_len]; omega, ?_, ?_⟩
          · intro tail'
            unfold checkAddrOps; simp only [hB, matchOpsPrefix]
            rw [(stripPrefixOps?_some_iff _ _ tail').mpr rfl]
          · intro p q resP _ hP
            unfold checkAddrOps at hP; simp only [hB] at hP
            rcases matchOpsPrefix_some_iff.mp hP with ⟨tailP, hAppP, rfl⟩
            exact ⟨hAppP, rfl, rfl, rfl⟩
  | RegOffset base index ext amount =>
      unfold checkAddrOps at hAddr; dsimp only at hAddr
      split at hAddr
      · cases hAddr
      · rename_i hLt
        have hLt' : amount < 64 := by simpa using hLt
        cases hB : lookupRegOps st.locMap base with
        | none => rw [hB] at hAddr; cases hAddr
        | some p1 =>
            cases hI : lookupRegOps st.locMap index with
            | none => rw [hB, hI] at hAddr; cases hAddr
            | some p2 =>
                rcases p1 with ⟨bOps, kb, bVar⟩; rcases p2 with ⟨iOps, ki, iVar0⟩
                rw [hB, hI] at hAddr; dsimp only at hAddr
                have hbl := lookupRegOps_len hB; have hil := lookupRegOps_len hI
                rcases matchOpsPrefix_some_iff.mp hAddr with ⟨tail, hApp, rfl⟩
                refine ⟨_, hApp,
                  by simp [arm64SplitAddrPrefLen?, hLt', hbl, hil, baseSpOps_len, extendIdxOps_len]; omega,
                  ?_, ?_⟩
                · intro tail'
                  unfold checkAddrOps
                  simp only [hLt', decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hB, hI, matchOpsPrefix]
                  rw [(stripPrefixOps?_some_iff _ _ tail').mpr rfl]
                · intro p q resP _ hP
                  unfold checkAddrOps at hP; simp only [hLt', hB, hI] at hP
                  rcases matchOpsPrefix_some_iff.mp hP with ⟨tailP, hAppP, rfl⟩
                  exact ⟨hAppP, rfl, rfl, rfl⟩

private theorem arm64SplitAtNat_append : ∀ (pref tail : List Op),
    arm64SplitAtNat pref.length (pref ++ tail) = some (pref, tail)
  | [], _ => rfl
  | o :: pref, tail => by
      simp only [List.length_cons, List.cons_append, arm64SplitAtNat, arm64SplitAtNat_append pref tail]

private theorem loadExtOps_len (w : RegWidth) (sz : MemWidth) (signed : Bool) :
    (loadExtOps w sz signed).length = arm64SplitLoadExtLen w sz signed := by
  cases sz <;> cases w <;> cases signed <;> rfl

/-! ## 2. Factored Address-Tail Combinators & Scalar/SIMD Checkers (`checkArm64MemOrSimdFast`) -/

/-- Strip `expected` from `res.restOps`, shift `fst.flm`, and apply writeback. -/
@[expose] def finishAddrStoreFast (cc : CallConv Arm64Loc) (fst : FastStepState)
    (addr : AddrMode) (res : AddrCheckRes) (expected : List Op) (tailShift : Nat) :
    Option (FastStepState × List Op) :=
  match stripPrefixOps? res.restOps expected with
  | none => none
  | some opsRest =>
      match checkAddrWbUpdateFast cc fst addr (fst.flm.shift (Nat.add res.pushed tailShift))
          (res.wbVar?.map (Nat.add · tailShift)) with
      | none => none
      | some (fm1, spOff1) => some ({ fst with flm := fm1, spOffset := spOff1 }, opsRest)

/-- Strip `expected`, apply writeback, and write 1 GPR destination `rt := v`. -/
@[expose] def finishAddrLoad1GprFast (cc : CallConv Arm64Loc) (fst : FastStepState)
    (addr : AddrMode) (res : AddrCheckRes) (expected : List Op) (tailShift : Nat)
    (rt : Reg) (v : VarId) : Option (FastStepState × List Op) :=
  match finishAddrStoreFast cc fst addr res expected tailShift with
  | none => none
  | some (fst1, opsRest) =>
      match checkGprWriteUpdateFast cc fst rt fst1.flm v with
      | none => none
      | some fm2 => some ({ fst1 with flm := fm2 }, opsRest)

/-- Strip `expected`, apply writeback, and write 2 GPR destinations `rt1 := v1`, `rt2 := v2`. -/
@[expose] def finishAddrLoad2GprFast (cc : CallConv Arm64Loc) (fst : FastStepState)
    (addr : AddrMode) (res : AddrCheckRes) (expected : List Op) (tailShift : Nat)
    (rt1 rt2 : Reg) (v1 v2 : VarId) : Option (FastStepState × List Op) :=
  match finishAddrLoad1GprFast cc fst addr res expected tailShift rt1 v1 with
  | none => none
  | some (fst1, opsRest) =>
      match checkGprWriteUpdateFast cc fst rt2 fst1.flm v2 with
      | none => none
      | some fm3 => some ({ fst1 with flm := fm3 }, opsRest)

/-- Strip `expected`, apply writeback, and write 1 vector register destination `vt := v`. -/
@[expose] def finishAddrLoad1VRegFast (cc : CallConv Arm64Loc) (fst : FastStepState)
    (addr : AddrMode) (res : AddrCheckRes) (expected : List Op) (tailShift : Nat)
    (vt : VReg) (v : VarId) : Option (FastStepState × List Op) :=
  match finishAddrStoreFast cc fst addr res expected tailShift with
  | none => none
  | some (fst1, opsRest) =>
      match checkVRegWriteUpdateFast fst vt fst1.flm v with
      | none => none
      | some fm2 => some ({ fst1 with flm := fm2 }, opsRest)

/-- Strip `expected`, apply writeback, and write 2 vector register destinations `vt1 := v1`, `vt2 := v2`. -/
@[expose] def finishAddrLoad2VRegFast (cc : CallConv Arm64Loc) (fst : FastStepState)
    (addr : AddrMode) (res : AddrCheckRes) (expected : List Op) (tailShift : Nat)
    (vt1 vt2 : VReg) (v1 v2 : VarId) : Option (FastStepState × List Op) :=
  match finishAddrLoad1VRegFast cc fst addr res expected tailShift vt1 v1 with
  | none => none
  | some (fst1, opsRest) =>
      match checkVRegWriteUpdateFast fst vt2 fst1.flm v2 with
      | none => none
      | some fm3 => some ({ fst1 with flm := fm3 }, opsRest)

/-- Fast direct-prefix checker for scalar loads (`.ldr w sz signed rt addr`). -/
@[expose] def checkLdrInsnFast (cc : CallConv Arm64Loc) (w : RegWidth) (sz : MemWidth)
    (signed : Bool) (rt : Reg) (addr : AddrMode) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  match checkAddrOpsFast fst addr (arm64MemWidthToMemW sz) remOps with
  | none => none
  | some res =>
      let extOps := loadExtOps w sz signed
      finishAddrLoad1GprFast cc fst addr res (.load (arm64MemWidthToMemW sz) res.eaVar :: extOps)
        (Nat.add 1 extOps.length) rt 0

/-- Fast direct-prefix checker for scalar stores (`.str sz rt addr`). -/
@[expose] def checkStrInsnFast (cc : CallConv Arm64Loc) (sz : MemWidth)
    (rt : Reg) (addr : AddrMode) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  match checkAddrOpsFast fst addr (arm64MemWidthToMemW sz) remOps with
  | none => none
  | some res =>
      match lookupRegOpsFast (fst.flm.shift res.pushed) rt with
      | none => none
      | some (vOps, kv, vVar) =>
          let ti := strTruncInfo sz res.eaVar vVar kv
          finishAddrStoreFast cc fst addr res
            (vOps ++ ti.1 ++ [.store (arm64MemWidthToMemW sz) ti.2.2.2 ti.2.2.1])
            (Nat.add kv ti.2.1)

/-- Fast direct-prefix checker for packed 32-bit pair loads (`LDP Wt1, Wt2` / `LDPSW Xt1, Xt2`). -/
@[expose] def checkLdp32InsnFast (cc : CallConv Arm64Loc) (w : RegWidth) (signed : Bool)
    (rt1 rt2 : Reg) (addr : AddrMode) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  match w, signed with
  | .W32, false | .W64, true =>
      match checkAddrOpsFast fst addr .w64 remOps with
      | none => none
      | some res =>
          let extOp : CorePureOp := match signed with | true => .sext .w32 .w64 | false => .zext .w32 .w64
          let expected : List Op :=
            [ .load .w64 res.eaVar, .pure (.trunc .w64 .w32) [0], .pure extOp [0],
              .pure (.const .w64 32#64) [], .pure (.bin .lshr .w64) [3, 0],
              .pure (.trunc .w64 .w32) [0], .pure extOp [0] ]
          finishAddrLoad2GprFast cc fst addr res expected 7 rt1 rt2 4 0
  | _, _ => none

/-- Fast direct-prefix checker for packed 32-bit pair stores (`STP Wt1, Wt2`). -/
@[expose] def checkStp32InsnFast (cc : CallConv Arm64Loc) (rt1 rt2 : Reg) (addr : AddrMode)
    (fst : FastStepState) (remOps : List Op) : Option (FastStepState × List Op) :=
  match checkAddrOpsFast fst addr .w64 remOps with
  | none => none
  | some res =>
      match lookupRegOpsFast (fst.flm.shift res.pushed) rt1 with
      | none => none
      | some (v1Ops, k1, v1Var) =>
          match lookupRegOpsFast (fst.flm.shift (Nat.add res.pushed k1)) rt2 with
          | none => none
          | some (v2Ops, k2, v2Var) =>
              let v1' := Nat.add v1Var k2
              let ea' := Nat.add (Nat.add res.eaVar k1) k2
              let packTail : List Op :=
                [ .pure (.const .w64 0xffffffff#64) [], .pure (.bin .and .w64) [Nat.add v1' 1, 0],
                  .pure (.const .w64 32#64) [], .pure (.bin .shl .w64) [Nat.add v2Var 3, 0],
                  .pure (.bin .or .w64) [2, 0], .store .w64 (Nat.add ea' 5) 0 ]
              finishAddrStoreFast cc fst addr res (v1Ops ++ v2Ops ++ packTail)
                (Nat.add (Nat.add k1 k2) 5)

/-- Fast direct-prefix checker for SIMD/FP loads (`LDR`/`LDUR` SIMD across all widths). -/
@[expose] def checkLdrSimdInsnFast (cc : CallConv Arm64Loc) (sz : SimdMemSize) (vt : VReg)
    (addr : AddrMode) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  let mw := simdMemW sz
  match checkAddrOpsFast fst addr mw remOps with
  | none => none
  | some res =>
      match v128FromRawId? sz with
      | none => finishAddrLoad1VRegFast cc fst addr res [.load mw res.eaVar] 1 vt 0
      | some rid => finishAddrLoad1VRegFast cc fst addr res [.load mw res.eaVar, .isaRaw rid [0]] 2 vt 0

/-- Fast direct-prefix checker for SIMD/FP stores (`STR`/`STUR` SIMD across all widths). -/
@[expose] def checkStrSimdInsnFast (cc : CallConv Arm64Loc) (sz : SimdMemSize) (vt : VReg)
    (addr : AddrMode) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  let mw := simdMemW sz
  match checkAddrOpsFast fst addr mw remOps with
  | none => none
  | some res =>
      match (fst.flm.shift res.pushed).lookupVRegIdx vt.toNat with
      | none => none
      | some vVar =>
          match v128ToRawId? sz with
          | none => finishAddrStoreFast cc fst addr res [.store mw res.eaVar vVar] 0
          | some rid =>
              finishAddrStoreFast cc fst addr res [.isaRaw rid [vVar], .store mw (Nat.add res.eaVar 1) 0] 1

/-- Fast direct-prefix checker for SIMD/FP pair loads (`LDP` SIMD across all widths). -/
@[expose] def checkLdpSimdInsnFast (cc : CallConv Arm64Loc) (sz : SimdMemSize)
    (vt1 vt2 : VReg) (addr : AddrMode) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  let mw := simdMemW sz
  let step := BitVec.ofNat 64 sz.bytes
  match checkAddrOpsFast fst addr mw remOps with
  | none => none
  | some res =>
      match v128FromRawId? sz with
      | none =>
          let expected : List Op :=
            [ .load mw res.eaVar, .pure (.const .w64 step) [],
              .pure (.bin .add .w64) [Nat.add res.eaVar 2, 0], .load mw 0 ]
          finishAddrLoad2VRegFast cc fst addr res expected 4 vt1 vt2 3 0
      | some rid =>
          let expectedI : List Op :=
            [ .load mw res.eaVar, .isaRaw rid [0], .pure (.const .w64 step) [],
              .pure (.bin .add .w64) [Nat.add res.eaVar 3, 0], .load mw 0, .isaRaw rid [0] ]
          let expectedB : List Op :=
            [ .load mw res.eaVar, .pure (.const .w64 step) [],
              .pure (.bin .add .w64) [Nat.add res.eaVar 2, 0], .load mw 0,
              .isaRaw rid [3], .isaRaw rid [1] ]
          match finishAddrLoad2VRegFast cc fst addr res expectedI 6 vt1 vt2 4 0 with
          | some r => some r
          | none => finishAddrLoad2VRegFast cc fst addr res expectedB 6 vt1 vt2 1 0

/-- Fast direct-prefix checker for SIMD/FP pair stores (`STP` SIMD across all widths). -/
@[expose] def checkStpSimdInsnFast (cc : CallConv Arm64Loc) (sz : SimdMemSize)
    (vt1 vt2 : VReg) (addr : AddrMode) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  let mw := simdMemW sz
  let step := BitVec.ofNat 64 sz.bytes
  match checkAddrOpsFast fst addr mw remOps with
  | none => none
  | some res =>
      let fm0 := fst.flm.shift res.pushed
      match fm0.lookupVRegIdx vt1.toNat, fm0.lookupVRegIdx vt2.toNat with
      | some v1Var, some v2Var =>
          match v128ToRawId? sz with
          | none =>
              let expected : List Op :=
                [ .store mw res.eaVar v1Var, .pure (.const .w64 step) [],
                  .pure (.bin .add .w64) [Nat.add res.eaVar 1, 0], .store mw 0 (Nat.add v2Var 2) ]
              finishAddrStoreFast cc fst addr res expected 2
          | some rid =>
              let expectedI : List Op :=
                [ .isaRaw rid [v1Var], .store mw (Nat.add res.eaVar 1) 0,
                  .pure (.const .w64 step) [], .pure (.bin .add .w64) [Nat.add res.eaVar 2, 0],
                  .isaRaw rid [Nat.add v2Var 3], .store mw 1 0 ]
              let expectedB : List Op :=
                [ .isaRaw rid [v1Var], .isaRaw rid [Nat.add v2Var 1],
                  .store mw (Nat.add res.eaVar 2) 1, .pure (.const .w64 step) [],
                  .pure (.bin .add .w64) [Nat.add res.eaVar 3, 0], .store mw 0 2 ]
              match finishAddrStoreFast cc fst addr res expectedI 4 with
              | some r => some r
              | none => finishAddrStoreFast cc fst addr res expectedB 4
      | _, _ => none

/-- Unified fast direct-prefix checker for hot scalar & SIMD memory instructions handled by
    `findArm64InsnSplitFast` (`.ldr`, `.str`, 32-bit/signed-64 `.ldp`, 32-bit `.stp`,
    `.ldrSimd`, `.strSimd`, `.ldpSimd`, `.stpSimd`). -/
@[expose] def checkArm64MemOrSimdFast (cc : CallConv Arm64Loc) (insn : _root_.Arm64.Instr)
    (fst : FastStepState) (remOps : List Op) : Option (FastStepState × List Op) :=
  match insn with
  | .ldr w sz signed rt addr => checkLdrInsnFast cc w sz signed rt addr fst remOps
  | .str sz rt addr => checkStrInsnFast cc sz rt addr fst remOps
  | .ldp w signed rt1 rt2 addr => checkLdp32InsnFast cc w signed rt1 rt2 addr fst remOps
  | .stp .W32 rt1 rt2 addr => checkStp32InsnFast cc rt1 rt2 addr fst remOps
  | .ldrSimd sz vt addr => checkLdrSimdInsnFast cc sz vt addr fst remOps
  | .strSimd sz vt addr => checkStrSimdInsnFast cc sz vt addr fst remOps
  | .ldpSimd sz vt1 vt2 addr => checkLdpSimdInsnFast cc sz vt1 vt2 addr fst remOps
  | .stpSimd sz vt1 vt2 addr => checkStpSimdInsnFast cc sz vt1 vt2 addr fst remOps
  | _ => none

/-! ### Soundness & `findArm64InsnSplitFast` Agreement for `checkArm64MemOrSimdFast` -/

private theorem fastStepState_rel_update {fst : FastStepState} {st : Arm64StepState}
    {fm' : FastLocMap} {lm' : LocMap Arm64Loc} {spOff' : Int}
    (hRel : FastStepState.Rel fst st) (hFm : FastLocMap.Rel fm' lm') :
    FastStepState.Rel { fst with flm := fm', spOffset := spOff' }
      { st with locMap := lm', spOffset := spOff' } := by
  rcases hRel with ⟨_, _, hSaved, hMask, hRet, hSpills⟩
  exact ⟨hFm, rfl, hSaved, hMask, hRet, hSpills⟩

private theorem fastStepState_rel_update_flm {fst : FastStepState} {st : Arm64StepState}
    {fm' : FastLocMap} {lm' : LocMap Arm64Loc}
    (hRel : FastStepState.Rel fst st) (hFm : FastLocMap.Rel fm' lm') :
    FastStepState.Rel { fst with flm := fm' } { st with locMap := lm' } := by
  rcases hRel with ⟨_, hSp, hSaved, hMask, hRet, hSpills⟩
  exact ⟨hFm, hSp, hSaved, hMask, hRet, hSpills⟩

private theorem fastStepState_rel_update_flm_sp {fst : FastStepState} {st : Arm64StepState}
    {fm' : FastLocMap} {lm' : LocMap Arm64Loc}
    (hRel : FastStepState.Rel fst st) (hFm : FastLocMap.Rel fm' lm') :
    FastStepState.Rel { fst with flm := fm', spOffset := st.spOffset } { st with locMap := lm' } := by
  rcases hRel with ⟨_, _, hSaved, hMask, hRet, hSpills⟩
  exact ⟨hFm, rfl, hSaved, hMask, hRet, hSpills⟩

private theorem finishAddrStoreFast_sound {cc : CallConv Arm64Loc}
    {fst fst' : FastStepState} {st : Arm64StepState} {addr : AddrMode}
    {res : AddrCheckRes} {expected opsRest : List Op} {tailShift : Nat}
    (hRel : FastStepState.Rel fst st)
    (hFin : finishAddrStoreFast cc fst addr res expected tailShift = some (fst', opsRest)) :
    res.restOps = expected ++ opsRest ∧
    ∃ lm1 spOff1,
      checkAddrWbUpdate cc st addr (LocMap.shift st.locMap (res.pushed + tailShift))
        (res.wbVar?.map (· + tailShift)) = some (lm1, spOff1) ∧
      FastStepState.Rel fst' { st with locMap := lm1, spOffset := spOff1 } := by
  unfold finishAddrStoreFast at hFin
  cases hS : stripPrefixOps? res.restOps expected with
  | none => rw [hS] at hFin; cases hFin
  | some tail =>
      rw [hS] at hFin; dsimp only at hFin
      cases hWb : checkAddrWbUpdateFast cc fst addr
          (fst.flm.shift (Nat.add res.pushed tailShift))
          (res.wbVar?.map (Nat.add · tailShift)) with
      | none => rw [hWb] at hFin; cases hFin
      | some wbP =>
          rcases wbP with ⟨fm1, spOff1⟩; rw [hWb] at hFin
          simp only [Option.some.injEq, Prod.mk.injEq] at hFin
          rcases hFin with ⟨rfl, rfl⟩
          obtain ⟨lm1, hWbRef, hFm1⟩ := checkAddrWbUpdateFast_rel cc addr _ spOff1 hRel
            (FastLocMap.rel_shift hRel.1 _) hWb
          exact ⟨(stripPrefixOps?_some_iff _ _ _).mp hS, lm1, spOff1, hWbRef,
            fastStepState_rel_update hRel hFm1⟩

private theorem finishAddrLoad1GprFast_sound {cc : CallConv Arm64Loc}
    {fst fst' : FastStepState} {st : Arm64StepState} {addr : AddrMode}
    {res : AddrCheckRes} {expected opsRest : List Op} {tailShift : Nat}
    {rt : Reg} {v : VarId}
    (hRel : FastStepState.Rel fst st)
    (hFin : finishAddrLoad1GprFast cc fst addr res expected tailShift rt v = some (fst', opsRest)) :
    res.restOps = expected ++ opsRest ∧
    ∃ lm1 spOff1 lm2,
      checkAddrWbUpdate cc st addr (LocMap.shift st.locMap (res.pushed + tailShift))
        (res.wbVar?.map (· + tailShift)) = some (lm1, spOff1) ∧
      checkGprWriteUpdate cc st rt lm1 v = some lm2 ∧
      FastStepState.Rel fst' { st with locMap := lm2, spOffset := spOff1 } := by
  unfold finishAddrLoad1GprFast at hFin
  cases h0 : finishAddrStoreFast cc fst addr res expected tailShift with
  | none => rw [h0] at hFin; cases hFin
  | some p =>
      rcases p with ⟨fst1, tail⟩; rw [h0] at hFin; dsimp only at hFin
      rcases finishAddrStoreFast_sound hRel h0 with ⟨hApp, lm1, spOff1, hWbRef, hRel1⟩
      cases hG : checkGprWriteUpdateFast cc fst rt fst1.flm v with
      | none => rw [hG] at hFin; cases hFin
      | some fm2 =>
          rw [hG] at hFin; simp only [Option.some.injEq, Prod.mk.injEq] at hFin
          rcases hFin with ⟨rfl, rfl⟩
          obtain ⟨lm2, hGRef, hFm2⟩ := checkGprWriteUpdateFast_rel cc rt v hRel hRel1.1 hG
          exact ⟨hApp, lm1, spOff1, lm2, hWbRef, hGRef, fastStepState_rel_update_flm hRel1 hFm2⟩

private theorem finishAddrLoad2GprFast_sound {cc : CallConv Arm64Loc}
    {fst fst' : FastStepState} {st : Arm64StepState} {addr : AddrMode}
    {res : AddrCheckRes} {expected opsRest : List Op} {tailShift : Nat}
    {rt1 rt2 : Reg} {v1 v2 : VarId}
    (hRel : FastStepState.Rel fst st)
    (hFin : finishAddrLoad2GprFast cc fst addr res expected tailShift rt1 rt2 v1 v2 = some (fst', opsRest)) :
    res.restOps = expected ++ opsRest ∧
    ∃ lm1 spOff1 lm2 lm3,
      checkAddrWbUpdate cc st addr (LocMap.shift st.locMap (res.pushed + tailShift))
        (res.wbVar?.map (· + tailShift)) = some (lm1, spOff1) ∧
      checkGprWriteUpdate cc st rt1 lm1 v1 = some lm2 ∧
      checkGprWriteUpdate cc st rt2 lm2 v2 = some lm3 ∧
      FastStepState.Rel fst' { st with locMap := lm3, spOffset := spOff1 } := by
  unfold finishAddrLoad2GprFast at hFin
  cases h0 : finishAddrLoad1GprFast cc fst addr res expected tailShift rt1 v1 with
  | none => rw [h0] at hFin; cases hFin
  | some p =>
      rcases p with ⟨fst1, tail⟩; rw [h0] at hFin; dsimp only at hFin
      rcases finishAddrLoad1GprFast_sound hRel h0 with ⟨hApp, lm1, spOff1, lm2, hWbRef, hG1Ref, hRel1⟩
      cases hG2 : checkGprWriteUpdateFast cc fst rt2 fst1.flm v2 with
      | none => rw [hG2] at hFin; cases hFin
      | some fm3 =>
          rw [hG2] at hFin; simp only [Option.some.injEq, Prod.mk.injEq] at hFin
          rcases hFin with ⟨rfl, rfl⟩
          obtain ⟨lm3, hG2Ref, hFm3⟩ := checkGprWriteUpdateFast_rel cc rt2 v2 hRel hRel1.1 hG2
          exact ⟨hApp, lm1, spOff1, lm2, lm3, hWbRef, hG1Ref, hG2Ref, fastStepState_rel_update_flm hRel1 hFm3⟩

private theorem finishAddrLoad1VRegFast_sound {cc : CallConv Arm64Loc}
    {fst fst' : FastStepState} {st : Arm64StepState} {addr : AddrMode}
    {res : AddrCheckRes} {expected opsRest : List Op} {tailShift : Nat}
    {vt : VReg} {v : VarId}
    (hRel : FastStepState.Rel fst st)
    (hFin : finishAddrLoad1VRegFast cc fst addr res expected tailShift vt v = some (fst', opsRest)) :
    res.restOps = expected ++ opsRest ∧
    ∃ lm1 spOff1 lm2,
      checkAddrWbUpdate cc st addr (LocMap.shift st.locMap (res.pushed + tailShift))
        (res.wbVar?.map (· + tailShift)) = some (lm1, spOff1) ∧
      checkVRegWriteUpdate cc st vt lm1 v = some lm2 ∧
      FastStepState.Rel fst' { st with locMap := lm2, spOffset := spOff1 } := by
  unfold finishAddrLoad1VRegFast at hFin
  cases h0 : finishAddrStoreFast cc fst addr res expected tailShift with
  | none => rw [h0] at hFin; cases hFin
  | some p =>
      rcases p with ⟨fst1, tail⟩; rw [h0] at hFin; dsimp only at hFin
      rcases finishAddrStoreFast_sound hRel h0 with ⟨hApp, lm1, spOff1, hWbRef, hRel1⟩
      cases hV : checkVRegWriteUpdateFast fst vt fst1.flm v with
      | none => rw [hV] at hFin; cases hFin
      | some fm2 =>
          rw [hV] at hFin; simp only [Option.some.injEq, Prod.mk.injEq] at hFin
          rcases hFin with ⟨rfl, rfl⟩
          obtain ⟨lm2, hVRef, hFm2⟩ := checkVRegWriteUpdateFast_rel cc vt v hRel hRel1.1 hV
          exact ⟨hApp, lm1, spOff1, lm2, hWbRef, hVRef, fastStepState_rel_update_flm hRel1 hFm2⟩

private theorem finishAddrLoad2VRegFast_sound {cc : CallConv Arm64Loc}
    {fst fst' : FastStepState} {st : Arm64StepState} {addr : AddrMode}
    {res : AddrCheckRes} {expected opsRest : List Op} {tailShift : Nat}
    {vt1 vt2 : VReg} {v1 v2 : VarId}
    (hRel : FastStepState.Rel fst st)
    (hFin : finishAddrLoad2VRegFast cc fst addr res expected tailShift vt1 vt2 v1 v2 = some (fst', opsRest)) :
    res.restOps = expected ++ opsRest ∧
    ∃ lm1 spOff1 lm2 lm3,
      checkAddrWbUpdate cc st addr (LocMap.shift st.locMap (res.pushed + tailShift))
        (res.wbVar?.map (· + tailShift)) = some (lm1, spOff1) ∧
      checkVRegWriteUpdate cc st vt1 lm1 v1 = some lm2 ∧
      checkVRegWriteUpdate cc st vt2 lm2 v2 = some lm3 ∧
      FastStepState.Rel fst' { st with locMap := lm3, spOffset := spOff1 } := by
  unfold finishAddrLoad2VRegFast at hFin
  cases h0 : finishAddrLoad1VRegFast cc fst addr res expected tailShift vt1 v1 with
  | none => rw [h0] at hFin; cases hFin
  | some p =>
      rcases p with ⟨fst1, tail⟩; rw [h0] at hFin; dsimp only at hFin
      rcases finishAddrLoad1VRegFast_sound hRel h0 with ⟨hApp, lm1, spOff1, lm2, hWbRef, hV1Ref, hRel1⟩
      cases hV2 : checkVRegWriteUpdateFast fst vt2 fst1.flm v2 with
      | none => rw [hV2] at hFin; cases hFin
      | some fm3 =>
          rw [hV2] at hFin; simp only [Option.some.injEq, Prod.mk.injEq] at hFin
          rcases hFin with ⟨rfl, rfl⟩
          obtain ⟨lm3, hV2Ref, hFm3⟩ := checkVRegWriteUpdateFast_rel cc vt2 v2 hRel hRel1.1 hV2
          exact ⟨hApp, lm1, spOff1, lm2, lm3, hWbRef, hV1Ref, hV2Ref, fastStepState_rel_update_flm hRel1 hFm3⟩

private theorem lookupVRegIdx_shift_eq {fm : FastLocMap} {lm : LocMap Arm64Loc}
    (hRel : FastLocMap.Rel fm lm) (k : Nat) (vt : VReg) :
    (fm.shift k).lookupVRegIdx vt.toNat =
      @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift lm k) (Arm64Loc.ofVReg vt) := by
  rw [ofVReg_eq]
  change (fm.shift k).lookupVRegIdx (⟨vt.toNat, vt.isLt⟩ : Fin 32).val = _
  rw [FastLocMap.lookupVRegIdx_eq]
  exact (FastLocMap.rel_shift hRel k).2 _

private theorem arm64SplitAddrExact_of_parts {st st' : Arm64StepState} {addr : AddrMode}
    {chk : List Op → Option Arm64StepState} {tailLen : Nat}
    {remOps addrPref expected opsRest : List Op}
    (hApp : remOps = (addrPref ++ expected) ++ opsRest)
    (hPrefLen : arm64SplitAddrPrefLen? st addr remOps = some addrPref.length)
    (hTailLen : expected.length = tailLen)
    (hChk : chk (addrPref ++ expected) = some st') :
    arm64SplitAddrExact st addr chk tailLen remOps =
      some (st', addrPref ++ expected, opsRest) := by
  unfold arm64SplitAddrExact arm64SplitAtExact
  rw [hPrefLen]; dsimp only
  rw [show addrPref.length + tailLen = (addrPref ++ expected).length by rw [List.length_append, hTailLen],
    hApp, arm64SplitAtNat_append]; dsimp only; rw [hChk]

private theorem checkArm64MemOrSimdFast_core (cc : CallConv Arm64Loc) (insn : _root_.Arm64.Instr)
    {fst fst' : FastStepState} {st : Arm64StepState} {remOps opsRest : List Op}
    (hRel : FastStepState.Rel fst st)
    (hChk : checkArm64MemOrSimdFast cc insn fst remOps = some (fst', opsRest)) :
    ∃ ops1 st', remOps = ops1 ++ opsRest ∧ FastStepState.Rel fst' st' ∧
      (checkArm64MemInsn .erased cc 0#64 insn st ops1 = some st' ∨
       checkArm64SimdMemInsn .erased cc insn st ops1 = some st') ∧
      findArm64InsnSplitFast .erased cc 0#64 insn st remOps = some (st', ops1, opsRest) := by
  have hLocRel := hRel.1
  cases insn with
  | ldr w sz signed rt addr =>
      simp only [checkArm64MemOrSimdFast, checkLdrInsnFast, checkAddrOpsFast_eq hRel, nat_add_eq] at hChk
      cases hA : checkAddrOps st addr (arm64MemWidthToMemW sz) remOps with
      | none => rw [hA] at hChk; cases hChk
      | some res =>
          rw [hA] at hChk; dsimp only at hChk
          rcases checkAddrOps_split hA with ⟨addrPref, hAppA, hPrefLen, hAddrTail, _⟩
          rcases finishAddrLoad1GprFast_sound hRel hChk with ⟨hAppT, lm1, spOff1, lm2, hWb, hGpr, hRel'⟩
          let expected : List Op := .load (arm64MemWidthToMemW sz) res.eaVar :: loadExtOps w sz signed
          have hApp : remOps = (addrPref ++ expected) ++ opsRest := by rw [hAppA, hAppT, List.append_assoc]
          have hRef : checkLdrInsn cc w sz signed rt addr st (addrPref ++ expected) =
              some { st with locMap := lm2, spOffset := spOff1 } := by
            unfold checkLdrInsn; rw [hAddrTail expected]
            simp only [expected, List.singleton_append, (arm64OpsEq_iff _ _).mpr rfl, ↓reduceIte,
              Nat.add_assoc, hWb, hGpr]
          refine ⟨addrPref ++ expected, _, hApp, hRel', Or.inl hRef, ?_⟩
          exact arm64SplitAddrExact_of_parts hApp hPrefLen (by simp [expected, loadExtOps_len]; omega) hRef
  | str sz rt addr =>
      simp only [checkArm64MemOrSimdFast, checkStrInsnFast, checkAddrOpsFast_eq hRel, nat_add_eq] at hChk
      cases hA : checkAddrOps st addr (arm64MemWidthToMemW sz) remOps with
      | none => rw [hA] at hChk; cases hChk
      | some res =>
          rw [hA] at hChk; dsimp only at hChk
          rcases checkAddrOps_split hA with ⟨addrPref, hAppA, hPrefLen, hAddrTail, _⟩
          rw [lookupRegOpsFast_eq (FastLocMap.rel_shift hLocRel res.pushed) rt] at hChk
          cases hV : lookupRegOps (LocMap.shift st.locMap res.pushed) rt with
          | none => rw [hV] at hChk; cases hChk
          | some vp =>
              rcases vp with ⟨vOps, kv, vVar⟩; rw [hV] at hChk; dsimp only at hChk
              rcases finishAddrStoreFast_sound hRel hChk with ⟨hAppT, lm1, spOff1, hWb, hRel'⟩
              let ti := strTruncInfo sz res.eaVar vVar kv
              let expected : List Op := vOps ++ ti.1 ++ [.store (arm64MemWidthToMemW sz) ti.2.2.2 ti.2.2.1]
              have hApp : remOps = (addrPref ++ expected) ++ opsRest := by
                rw [hAppA, hAppT]; simp only [expected, ti, List.append_assoc]
              have hRef : checkStrInsn cc sz rt addr st (addrPref ++ expected) =
                  some { st with locMap := lm1, spOffset := spOff1 } := by
                unfold checkStrInsn; rw [hAddrTail expected]; dsimp only
                rw [hV]; dsimp only
                simp only [expected, ti, (arm64OpsEq_iff _ _).mpr rfl, ↓reduceIte, Nat.add_assoc, hWb]
              have hLen : expected.length = arm64SplitMemRegLen rt +
                  (match (generalizing := false) sz with | .X64 => (0 : Nat) | _ => 1) + 1 := by
                have hTi : ti.1.length = match (generalizing := false) sz with | .X64 => (0 : Nat) | _ => 1 := by
                  cases sz <;> rfl
                simp only [expected, List.length_append, List.length_cons, List.length_nil,
                  lookupRegOps_len hV, hTi]
              refine ⟨addrPref ++ expected, _, hApp, hRel', Or.inl hRef, ?_⟩
              exact arm64SplitAddrExact_of_parts hApp hPrefLen hLen hRef
  | ldp w signed rt1 rt2 addr =>
      simp only [checkArm64MemOrSimdFast, checkLdp32InsnFast] at hChk
      have hCase : (w = .W32 ∧ signed = false) ∨ (w = .W64 ∧ signed = true) := by
        cases w <;> cases signed <;> simp at hChk ⊢
      rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [checkAddrOpsFast_eq hRel] at hChk
        cases hA : checkAddrOps st addr .w64 remOps with
        | none => rw [hA] at hChk; cases hChk
        | some res =>
            rw [hA] at hChk; dsimp only at hChk
            rcases checkAddrOps_split hA with ⟨addrPref, hAppA, hPrefLen, hAddrTail, _⟩
            rcases finishAddrLoad2GprFast_sound hRel hChk with ⟨hAppT, lm1, spOff1, lm2, lm3, hWb, hG1, hG2, hRel'⟩
            let expected : List Op :=
              [ .load .w64 res.eaVar, .pure (.trunc .w64 .w32) [0], .pure (.zext .w32 .w64) [0],
                .pure (.const .w64 32#64) [], .pure (.bin .lshr .w64) [3, 0],
                .pure (.trunc .w64 .w32) [0], .pure (.zext .w32 .w64) [0] ]
            have hApp : remOps = (addrPref ++ expected) ++ opsRest := by rw [hAppA, hAppT, List.append_assoc]
            have hRef : checkLdp32Insn cc .W32 false rt1 rt2 addr st (addrPref ++ expected) =
                some { st with locMap := lm3, spOffset := spOff1 } := by
              unfold checkLdp32Insn
              simp only [show (!(RegWidth.W32 == RegWidth.W32 && !false || RegWidth.W32 == RegWidth.W64 && false)) = false from rfl,
                Bool.false_eq_true, ↓reduceIte]
              rw [hAddrTail expected]
              simp only [expected, (arm64OpsEq_iff _ _).mpr rfl, ↓reduceIte, hWb, hG1, hG2]
            refine ⟨addrPref ++ expected, _, hApp, hRel', Or.inl hRef, ?_⟩
            simp only [findArm64InsnSplitFast,
              show (RegWidth.W32 == RegWidth.W32 && !false || RegWidth.W32 == RegWidth.W64 && false) = true from rfl,
              ]
            exact arm64SplitAddrExact_of_parts hApp hPrefLen rfl hRef
      · rw [checkAddrOpsFast_eq hRel] at hChk
        cases hA : checkAddrOps st addr .w64 remOps with
        | none => rw [hA] at hChk; cases hChk
        | some res =>
            rw [hA] at hChk; dsimp only at hChk
            rcases checkAddrOps_split hA with ⟨addrPref, hAppA, hPrefLen, hAddrTail, _⟩
            rcases finishAddrLoad2GprFast_sound hRel hChk with ⟨hAppT, lm1, spOff1, lm2, lm3, hWb, hG1, hG2, hRel'⟩
            let expected : List Op :=
              [ .load .w64 res.eaVar, .pure (.trunc .w64 .w32) [0], .pure (.sext .w32 .w64) [0],
                .pure (.const .w64 32#64) [], .pure (.bin .lshr .w64) [3, 0],
                .pure (.trunc .w64 .w32) [0], .pure (.sext .w32 .w64) [0] ]
            have hApp : remOps = (addrPref ++ expected) ++ opsRest := by rw [hAppA, hAppT, List.append_assoc]
            have hRef : checkLdp32Insn cc .W64 true rt1 rt2 addr st (addrPref ++ expected) =
                some { st with locMap := lm3, spOffset := spOff1 } := by
              unfold checkLdp32Insn
              simp only [show (!(RegWidth.W64 == RegWidth.W32 && !true || RegWidth.W64 == RegWidth.W64 && true)) = false from rfl,
                Bool.false_eq_true, ↓reduceIte]
              rw [hAddrTail expected]
              simp only [expected, (arm64OpsEq_iff _ _).mpr rfl, ↓reduceIte, hWb, hG1, hG2]
            refine ⟨addrPref ++ expected, _, hApp, hRel', Or.inl hRef, ?_⟩
            simp only [findArm64InsnSplitFast,
              show (RegWidth.W64 == RegWidth.W32 && !true || RegWidth.W64 == RegWidth.W64 && true) = true from rfl,
              ]
            exact arm64SplitAddrExact_of_parts hApp hPrefLen rfl hRef
  | stp w rt1 rt2 addr =>
      cases w with
      | W64 => simp [checkArm64MemOrSimdFast] at hChk
      | W32 =>
          simp only [checkArm64MemOrSimdFast, checkStp32InsnFast, checkAddrOpsFast_eq hRel, nat_add_eq] at hChk
          cases hA : checkAddrOps st addr .w64 remOps with
          | none => rw [hA] at hChk; cases hChk
          | some res =>
              rw [hA] at hChk; dsimp only at hChk
              rcases checkAddrOps_split hA with ⟨addrPref, hAppA, hPrefLen, hAddrTail, _⟩
              rw [lookupRegOpsFast_eq (FastLocMap.rel_shift hLocRel res.pushed) rt1] at hChk
              cases hV1 : lookupRegOps (LocMap.shift st.locMap res.pushed) rt1 with
              | none => rw [hV1] at hChk; cases hChk
              | some vp1 =>
                  rcases vp1 with ⟨v1Ops, k1, v1Var⟩; rw [hV1] at hChk; dsimp only at hChk
                  rw [lookupRegOpsFast_eq (FastLocMap.rel_shift hLocRel (res.pushed + k1)) rt2] at hChk
                  cases hV2 : lookupRegOps (LocMap.shift st.locMap (res.pushed + k1)) rt2 with
                  | none => rw [hV2] at hChk; cases hChk
                  | some vp2 =>
                      rcases vp2 with ⟨v2Ops, k2, v2Var⟩; rw [hV2] at hChk; dsimp only at hChk
                      rcases finishAddrStoreFast_sound hRel hChk with ⟨hAppT, lm1, spOff1, hWb, hRel'⟩
                      let expected : List Op := v1Ops ++ v2Ops ++
                        [ .pure (.const .w64 0xffffffff#64) [], .pure (.bin .and .w64) [v1Var + k2 + 1, 0],
                          .pure (.const .w64 32#64) [], .pure (.bin .shl .w64) [v2Var + 3, 0],
                          .pure (.bin .or .w64) [2, 0], .store .w64 (res.eaVar + k1 + k2 + 5) 0 ]
                      have hApp : remOps = (addrPref ++ expected) ++ opsRest := by
                        rw [hAppA, hAppT]; simp only [expected, List.append_assoc]
                      have hRef : checkStp32Insn cc rt1 rt2 addr st (addrPref ++ expected) =
                          some { st with locMap := lm1, spOffset := spOff1 } := by
                        unfold checkStp32Insn; rw [hAddrTail expected]; dsimp only
                        rw [hV1]; dsimp only; rw [hV2]; dsimp only
                        simp only [expected, (arm64OpsEq_iff _ _).mpr rfl, ↓reduceIte]
                        rw [show res.pushed + k1 + k2 + 5 = res.pushed + (k1 + k2 + 5) by omega, hWb]
                      have hLen : expected.length = arm64SplitMemRegLen rt1 + arm64SplitMemRegLen rt2 + 6 := by
                        simp [expected, lookupRegOps_len hV1, lookupRegOps_len hV2]; omega
                      refine ⟨addrPref ++ expected, _, hApp, hRel', Or.inl hRef, ?_⟩
                      exact arm64SplitAddrExact_of_parts hApp hPrefLen hLen hRef
  | ldrSimd sz vt addr =>
      simp only [checkArm64MemOrSimdFast, checkLdrSimdInsnFast, checkAddrOpsFast_eq hRel] at hChk
      cases hA : checkAddrOps st addr (simdMemW sz) remOps with
      | none => rw [hA] at hChk; cases hChk
      | some res =>
          rw [hA] at hChk; dsimp only at hChk
          rcases checkAddrOps_split hA with ⟨addrPref, hAppA, hPrefLen, hAddrTail, _⟩
          cases hRid : v128FromRawId? sz with
          | none =>
              rw [hRid] at hChk
              have hSz : sz = .Q128 := by cases sz <;> simp [v128FromRawId?] at hRid ⊢
              rcases finishAddrLoad1VRegFast_sound hRel hChk with ⟨hAppT, lm1, spOff1, lm2, hWb, hV, hRel'⟩
              let expected : List Op := [.load (simdMemW sz) res.eaVar]
              have hApp : remOps = (addrPref ++ expected) ++ opsRest := by rw [hAppA, hAppT, List.append_assoc]
              have hRef : checkLdrSimdInsn cc sz vt addr st (addrPref ++ expected) =
                  some { st with locMap := lm2, spOffset := spOff1 } := by
                unfold checkLdrSimdInsn; dsimp only; rw [hAddrTail expected]; dsimp only
                rw [hRid]; simp only [expected, (arm64OpsEq_iff _ _).mpr rfl, ↓reduceIte, hWb, hV]
              refine ⟨addrPref ++ expected, _, hApp, hRel', Or.inr hRef, ?_⟩
              exact arm64SplitAddrExact_of_parts hApp hPrefLen (by subst hSz; rfl) hRef
          | some rid =>
              rw [hRid] at hChk
              rcases finishAddrLoad1VRegFast_sound hRel hChk with ⟨hAppT, lm1, spOff1, lm2, hWb, hV, hRel'⟩
              let expected : List Op := [.load (simdMemW sz) res.eaVar, .isaRaw rid [0]]
              have hApp : remOps = (addrPref ++ expected) ++ opsRest := by rw [hAppA, hAppT, List.append_assoc]
              have hRef : checkLdrSimdInsn cc sz vt addr st (addrPref ++ expected) =
                  some { st with locMap := lm2, spOffset := spOff1 } := by
                unfold checkLdrSimdInsn; dsimp only; rw [hAddrTail expected]; dsimp only
                rw [hRid]; simp only [expected, (arm64OpsEq_iff _ _).mpr rfl, ↓reduceIte, hWb, hV]
              refine ⟨addrPref ++ expected, _, hApp, hRel', Or.inr hRef, ?_⟩
              exact arm64SplitAddrExact_of_parts hApp hPrefLen
                (by cases sz <;> simp [v128FromRawId?, expected] at hRid ⊢) hRef
  | strSimd sz vt addr =>
      simp only [checkArm64MemOrSimdFast, checkStrSimdInsnFast, checkAddrOpsFast_eq hRel,
        lookupVRegIdx_shift_eq hLocRel, nat_add_eq] at hChk
      cases hA : checkAddrOps st addr (simdMemW sz) remOps with
      | none => rw [hA] at hChk; cases hChk
      | some res =>
          rw [hA] at hChk; dsimp only at hChk
          rcases checkAddrOps_split hA with ⟨addrPref, hAppA, hPrefLen, hAddrTail, _⟩
          cases hV : @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap res.pushed) (Arm64Loc.ofVReg vt) with
          | none => rw [hV] at hChk; cases hChk
          | some vVar =>
              rw [hV] at hChk; dsimp only at hChk
              cases hRid : v128ToRawId? sz with
              | none =>
                  rw [hRid] at hChk
                  have hSz : sz = .Q128 := by cases sz <;> simp [v128ToRawId?] at hRid ⊢
                  rcases finishAddrStoreFast_sound hRel hChk with ⟨hAppT, lm1, spOff1, hWb, hRel'⟩
                  let expected : List Op := [.store (simdMemW sz) res.eaVar vVar]
                  have hApp : remOps = (addrPref ++ expected) ++ opsRest := by rw [hAppA, hAppT, List.append_assoc]
                  have hWb0 : checkAddrWbUpdate cc st addr (LocMap.shift st.locMap res.pushed) res.wbVar? = some (lm1, spOff1) := by
                    simpa [Option.map_id] using hWb
                  have hRef : checkStrSimdInsn cc sz vt addr st (addrPref ++ expected) =
                      some { st with locMap := lm1, spOffset := spOff1 } := by
                    unfold checkStrSimdInsn; dsimp only; rw [hAddrTail expected]; dsimp only
                    rw [hV]; dsimp only; rw [hRid]; simp only [expected, (arm64OpsEq_iff _ _).mpr rfl, ↓reduceIte, hWb0]
                  refine ⟨addrPref ++ expected, _, hApp, hRel', Or.inr hRef, ?_⟩
                  exact arm64SplitAddrExact_of_parts hApp hPrefLen (by subst hSz; rfl) hRef
              | some rid =>
                  rw [hRid] at hChk
                  rcases finishAddrStoreFast_sound hRel hChk with ⟨hAppT, lm1, spOff1, hWb, hRel'⟩
                  let expected : List Op := [.isaRaw rid [vVar], .store (simdMemW sz) (res.eaVar + 1) 0]
                  have hApp : remOps = (addrPref ++ expected) ++ opsRest := by rw [hAppA, hAppT, List.append_assoc]
                  have hRef : checkStrSimdInsn cc sz vt addr st (addrPref ++ expected) =
                      some { st with locMap := lm1, spOffset := spOff1 } := by
                    unfold checkStrSimdInsn; dsimp only; rw [hAddrTail expected]; dsimp only
                    rw [hV]; dsimp only; rw [hRid]; simp only [expected, (arm64OpsEq_iff _ _).mpr rfl, ↓reduceIte, hWb]
                  refine ⟨addrPref ++ expected, _, hApp, hRel', Or.inr hRef, ?_⟩
                  exact arm64SplitAddrExact_of_parts hApp hPrefLen
                    (by cases sz <;> simp [v128ToRawId?, expected] at hRid ⊢) hRef
  | ldpSimd sz vt1 vt2 addr =>
      simp only [checkArm64MemOrSimdFast, checkLdpSimdInsnFast, checkAddrOpsFast_eq hRel, nat_add_eq] at hChk
      cases hA : checkAddrOps st addr (simdMemW sz) remOps with
      | none => rw [hA] at hChk; cases hChk
      | some res =>
          rw [hA] at hChk; dsimp only at hChk
          rcases checkAddrOps_split hA with ⟨addrPref, hAppA, hPrefLen, hAddrTail, _⟩
          cases hRid : v128FromRawId? sz with
          | none =>
              rw [hRid] at hChk; dsimp only at hChk
              have hSz : sz = .Q128 := by cases sz <;> simp [v128FromRawId?] at hRid ⊢
              rcases finishAddrLoad2VRegFast_sound hRel hChk with ⟨hAppT, lm1, spOff1, lm2, lm3, hWb, hV1, hV2, hRel'⟩
              let expected : List Op :=
                [ .load (simdMemW sz) res.eaVar, .pure (.const .w64 (BitVec.ofNat 64 sz.bytes)) [],
                  .pure (.bin .add .w64) [res.eaVar + 2, 0], .load (simdMemW sz) 0 ]
              have hApp : remOps = (addrPref ++ expected) ++ opsRest := by rw [hAppA, hAppT, List.append_assoc]
              have hRef : checkLdpSimdInsn cc sz vt1 vt2 addr st (addrPref ++ expected) =
                  some { st with locMap := lm3, spOffset := spOff1 } := by
                unfold checkLdpSimdInsn; dsimp only; rw [hAddrTail expected]; dsimp only
                rw [hRid]; simp only [expected, (arm64OpsEq_iff _ _).mpr rfl, ↓reduceIte, hWb, hV1, hV2]
              refine ⟨addrPref ++ expected, _, hApp, hRel', Or.inr hRef, ?_⟩
              exact arm64SplitAddrExact_of_parts hApp hPrefLen (by subst hSz; rfl) hRef
          | some rid =>
              rw [hRid] at hChk; dsimp only at hChk
              let expectedI : List Op :=
                [ .load (simdMemW sz) res.eaVar, .isaRaw rid [0], .pure (.const .w64 (BitVec.ofNat 64 sz.bytes)) [],
                  .pure (.bin .add .w64) [res.eaVar + 3, 0], .load (simdMemW sz) 0, .isaRaw rid [0] ]
              let expectedB : List Op :=
                [ .load (simdMemW sz) res.eaVar, .pure (.const .w64 (BitVec.ofNat 64 sz.bytes)) [],
                  .pure (.bin .add .w64) [res.eaVar + 2, 0], .load (simdMemW sz) 0,
                  .isaRaw rid [3], .isaRaw rid [1] ]
              cases hI : finishAddrLoad2VRegFast cc fst addr res expectedI 6 vt1 vt2 4 0 with
              | some r =>
                  rw [hI] at hChk; simp only [Option.some.injEq] at hChk; subst hChk
                  rcases finishAddrLoad2VRegFast_sound hRel hI with ⟨hAppT, lm1, spOff1, lm2, lm3, hWb, hV1, hV2, hRel'⟩
                  have hApp : remOps = (addrPref ++ expectedI) ++ opsRest := by rw [hAppA, hAppT, List.append_assoc]
                  have hRef : checkLdpSimdInsn cc sz vt1 vt2 addr st (addrPref ++ expectedI) =
                      some { st with locMap := lm3, spOffset := spOff1 } := by
                    unfold checkLdpSimdInsn; dsimp only; rw [hAddrTail expectedI]; dsimp only
                    rw [hRid]; simp only [expectedI, (arm64OpsEq_iff _ _).mpr rfl, ↓reduceIte, hWb, hV1, hV2]
                  refine ⟨addrPref ++ expectedI, _, hApp, hRel', Or.inr hRef, ?_⟩
                  exact arm64SplitAddrExact_of_parts hApp hPrefLen
                    (by cases sz <;> simp [v128FromRawId?, expectedI] at hRid ⊢) hRef
              | none =>
                  rw [hI] at hChk
                  rcases finishAddrLoad2VRegFast_sound hRel hChk with ⟨hAppT, lm1, spOff1, lm2, lm3, hWb, hV1, hV2, hRel'⟩
                  have hApp : remOps = (addrPref ++ expectedB) ++ opsRest := by rw [hAppA, hAppT, List.append_assoc]
                  have hNeIB : arm64OpsEq expectedB expectedI = false := by
                    simp [expectedB, expectedI, arm64OpsEq, arm64OpEq]
                  have hRef : checkLdpSimdInsn cc sz vt1 vt2 addr st (addrPref ++ expectedB) =
                      some { st with locMap := lm3, spOffset := spOff1 } := by
                    unfold checkLdpSimdInsn; dsimp only; rw [hAddrTail expectedB]; dsimp only
                    rw [hRid]; dsimp only
                    rw [show arm64OpsEq expectedB expectedI = false from hNeIB]
                    simp only [Bool.false_eq_true, ↓reduceIte, expectedB, (arm64OpsEq_iff _ _).mpr rfl, hWb, hV1, hV2]
                  refine ⟨addrPref ++ expectedB, _, hApp, hRel', Or.inr hRef, ?_⟩
                  exact arm64SplitAddrExact_of_parts hApp hPrefLen
                    (by cases sz <;> simp [v128FromRawId?, expectedB] at hRid ⊢) hRef
  | stpSimd sz vt1 vt2 addr =>
      simp only [checkArm64MemOrSimdFast, checkStpSimdInsnFast, checkAddrOpsFast_eq hRel,
        lookupVRegIdx_shift_eq hLocRel, nat_add_eq] at hChk
      cases hA : checkAddrOps st addr (simdMemW sz) remOps with
      | none => rw [hA] at hChk; cases hChk
      | some res =>
          rw [hA] at hChk; dsimp only at hChk
          rcases checkAddrOps_split hA with ⟨addrPref, hAppA, hPrefLen, hAddrTail, _⟩
          cases hV1 : @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap res.pushed) (Arm64Loc.ofVReg vt1) with
          | none => rw [hV1] at hChk; cases hChk
          | some v1Var =>
              cases hV2 : @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap res.pushed) (Arm64Loc.ofVReg vt2) with
              | none => rw [hV1, hV2] at hChk; cases hChk
              | some v2Var =>
                  rw [hV1, hV2] at hChk; dsimp only at hChk
                  cases hRid : v128ToRawId? sz with
                  | none =>
                      rw [hRid] at hChk; dsimp only at hChk
                      have hSz : sz = .Q128 := by cases sz <;> simp [v128ToRawId?] at hRid ⊢
                      rcases finishAddrStoreFast_sound hRel hChk with ⟨hAppT, lm1, spOff1, hWb, hRel'⟩
                      let expected : List Op :=
                        [ .store (simdMemW sz) res.eaVar v1Var, .pure (.const .w64 (BitVec.ofNat 64 sz.bytes)) [],
                          .pure (.bin .add .w64) [res.eaVar + 1, 0], .store (simdMemW sz) 0 (v2Var + 2) ]
                      have hApp : remOps = (addrPref ++ expected) ++ opsRest := by rw [hAppA, hAppT, List.append_assoc]
                      have hRef : checkStpSimdInsn cc sz vt1 vt2 addr st (addrPref ++ expected) =
                          some { st with locMap := lm1, spOffset := spOff1 } := by
                        unfold checkStpSimdInsn; dsimp only; rw [hAddrTail expected]; dsimp only
                        rw [hV1, hV2]; dsimp only; rw [hRid]
                        simp only [expected, (arm64OpsEq_iff _ _).mpr rfl, ↓reduceIte, hWb]
                      refine ⟨addrPref ++ expected, _, hApp, hRel', Or.inr hRef, ?_⟩
                      exact arm64SplitAddrExact_of_parts hApp hPrefLen (by subst hSz; rfl) hRef
                  | some rid =>
                      rw [hRid] at hChk; dsimp only at hChk
                      let expectedI : List Op :=
                        [ .isaRaw rid [v1Var], .store (simdMemW sz) (res.eaVar + 1) 0,
                          .pure (.const .w64 (BitVec.ofNat 64 sz.bytes)) [], .pure (.bin .add .w64) [res.eaVar + 2, 0],
                          .isaRaw rid [v2Var + 3], .store (simdMemW sz) 1 0 ]
                      let expectedB : List Op :=
                        [ .isaRaw rid [v1Var], .isaRaw rid [v2Var + 1], .store (simdMemW sz) (res.eaVar + 2) 1,
                          .pure (.const .w64 (BitVec.ofNat 64 sz.bytes)) [], .pure (.bin .add .w64) [res.eaVar + 3, 0],
                          .store (simdMemW sz) 0 2 ]
                      cases hI : finishAddrStoreFast cc fst addr res expectedI 4 with
                      | some r =>
                          rw [hI] at hChk; simp only [Option.some.injEq] at hChk; subst hChk
                          rcases finishAddrStoreFast_sound hRel hI with ⟨hAppT, lm1, spOff1, hWb, hRel'⟩
                          have hApp : remOps = (addrPref ++ expectedI) ++ opsRest := by rw [hAppA, hAppT, List.append_assoc]
                          have hRef : checkStpSimdInsn cc sz vt1 vt2 addr st (addrPref ++ expectedI) =
                              some { st with locMap := lm1, spOffset := spOff1 } := by
                            unfold checkStpSimdInsn; dsimp only; rw [hAddrTail expectedI]; dsimp only
                            rw [hV1, hV2]; dsimp only; rw [hRid]
                            simp only [expectedI, (arm64OpsEq_iff _ _).mpr rfl, Bool.true_or, ↓reduceIte, hWb]
                          refine ⟨addrPref ++ expectedI, _, hApp, hRel', Or.inr hRef, ?_⟩
                          exact arm64SplitAddrExact_of_parts hApp hPrefLen
                            (by cases sz <;> simp [v128ToRawId?, expectedI] at hRid ⊢) hRef
                      | none =>
                          rw [hI] at hChk
                          rcases finishAddrStoreFast_sound hRel hChk with ⟨hAppT, lm1, spOff1, hWb, hRel'⟩
                          have hApp : remOps = (addrPref ++ expectedB) ++ opsRest := by rw [hAppA, hAppT, List.append_assoc]
                          have hRef : checkStpSimdInsn cc sz vt1 vt2 addr st (addrPref ++ expectedB) =
                              some { st with locMap := lm1, spOffset := spOff1 } := by
                            unfold checkStpSimdInsn; dsimp only; rw [hAddrTail expectedB]; dsimp only
                            rw [hV1, hV2]; dsimp only; rw [hRid]
                            simp only [expectedB, (arm64OpsEq_iff _ _).mpr rfl, Bool.or_true, ↓reduceIte, hWb]
                          refine ⟨addrPref ++ expectedB, _, hApp, hRel', Or.inr hRef, ?_⟩
                          exact arm64SplitAddrExact_of_parts hApp hPrefLen
                            (by cases sz <;> simp [v128ToRawId?, expectedB] at hRid ⊢) hRef
  | _ => simp [checkArm64MemOrSimdFast] at hChk

/-- Soundness of `checkArm64MemOrSimdFast` relative to `checkArm64MemInsn` / `checkArm64SimdMemInsn`. -/
theorem checkArm64MemOrSimdFast_sound (cc : CallConv Arm64Loc) (insn : _root_.Arm64.Instr)
    (fst fst' : FastStepState) (st : Arm64StepState) (remOps opsRest : List Op)
    (hRel : FastStepState.Rel fst st)
    (hChk : checkArm64MemOrSimdFast cc insn fst remOps = some (fst', opsRest)) :
    ∃ ops1 st', remOps = ops1 ++ opsRest ∧ FastStepState.Rel fst' st' ∧
      (checkArm64MemInsn .erased cc 0#64 insn st ops1 = some st' ∨
       checkArm64SimdMemInsn .erased cc insn st ops1 = some st') := by
  rcases checkArm64MemOrSimdFast_core cc insn hRel hChk with ⟨ops1, st', hApp, hRel', hMem, _⟩
  exact ⟨ops1, st', hApp, hRel', hMem⟩

/-- Exact split-equivalence of `checkArm64MemOrSimdFast` against `findArm64InsnSplitFast`. -/
theorem checkArm64MemOrSimdFast_findSplit (cc : CallConv Arm64Loc) (insn : _root_.Arm64.Instr)
    (fst fst' : FastStepState) (st : Arm64StepState) (remOps opsRest : List Op)
    (hRel : FastStepState.Rel fst st)
    (hChk : checkArm64MemOrSimdFast cc insn fst remOps = some (fst', opsRest)) :
    ∃ ops1 st', remOps = ops1 ++ opsRest ∧ FastStepState.Rel fst' st' ∧
      findArm64InsnSplitFast .erased cc 0#64 insn st remOps = some (st', ops1, opsRest) := by
  rcases checkArm64MemOrSimdFast_core cc insn hRel hChk with ⟨ops1, st', hApp, hRel', _, hSplit⟩
  exact ⟨ops1, st', hApp, hRel', hSplit⟩

/-! ## 3. Fast Extended Memory Checkers (`checkArm64MemExtInsnFast`) -/

/-- Fast direct-prefix checker for general 64-bit pair loads (`LDP Xt1, Xt2, addr`). -/
@[expose] def checkLdp64InsnFast (cc : CallConv Arm64Loc) (rt1 rt2 : Reg)
    (addr : AddrMode) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  match checkAddrOpsFast fst addr .w64 remOps with
  | none => none
  | some res =>
      let expected : List Op :=
        [ .load .w64 res.eaVar, .pure (.const .w64 8#64) [],
          .pure (.bin .add .w64) [Nat.add res.eaVar 2, 0], .load .w64 0 ]
      finishAddrLoad2GprFast cc fst addr res expected 4 rt1 rt2 3 0

/-- Fast direct-prefix checker for general 64-bit pair stores (`STP Xt1, Xt2, addr`). -/
@[expose] def checkStp64InsnFast (cc : CallConv Arm64Loc) (rt1 rt2 : Reg)
    (addr : AddrMode) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  match checkAddrOpsFast fst addr .w64 remOps with
  | none => none
  | some res =>
      match lookupRegOpsFast (fst.flm.shift res.pushed) rt1 with
      | none => none
      | some (v1Ops, k1, v1Var) =>
          match lookupRegOpsFast (fst.flm.shift (Nat.add res.pushed k1)) rt2 with
          | none => none
          | some (v2Ops, k2, v2Var) =>
              let ea1 := Nat.add (Nat.add res.eaVar k1) k2
              let expected : List Op :=
                v1Ops ++ v2Ops ++
                [ .store .w64 ea1 (Nat.add v1Var k2), .pure (.const .w64 8#64) [],
                  .pure (.bin .add .w64) [Nat.add ea1 1, 0], .store .w64 0 (Nat.add v2Var 2) ]
              finishAddrStoreFast cc fst addr res expected (Nat.add (Nat.add k1 k2) 2)

/-- Fast direct-prefix checker for general 32-bit pair loads (`LDP Wt1, Wt2` / `LDPSW Xt1, Xt2`). -/
@[expose] def checkLdp32PairInsnFast (cc : CallConv Arm64Loc) (signed : Bool)
    (rt1 rt2 : Reg) (addr : AddrMode) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  match checkAddrOpsFast fst addr .w32 remOps with
  | none => none
  | some res =>
      let ext := ldp32ExtOpsFast signed rt1 rt2
      let expected : List Op :=
        [ .load .w32 res.eaVar, .pure (.const .w64 4#64) [],
          .pure (.bin .add .w64) [Nat.add res.eaVar 2, 0], .load .w32 0 ] ++ ext.1
      finishAddrLoad2GprFast cc fst addr res expected (Nat.add 4 ext.2.1) rt1 rt2 ext.2.2.1 ext.2.2.2

/-- Fast direct-prefix checker for general 32-bit pair stores (`STP Wt1, Wt2, addr`). -/
@[expose] def checkStp32PairInsnFast (cc : CallConv Arm64Loc) (rt1 rt2 : Reg)
    (addr : AddrMode) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  match checkAddrOpsFast fst addr .w32 remOps with
  | none => none
  | some res =>
      match lookupReg32OpFast (fst.flm.shift res.pushed) rt1 with
      | none => none
      | some v1Op =>
          match lookupReg32OpFast (fst.flm.shift (Nat.add res.pushed 1)) rt2 with
          | none => none
          | some v2Op =>
              let expected : List Op :=
                [ v1Op, v2Op, .store .w32 (Nat.add res.eaVar 2) 1,
                  .pure (.const .w64 4#64) [], .pure (.bin .add .w64) [Nat.add res.eaVar 3, 0],
                  .store .w32 0 2 ]
              finishAddrStoreFast cc fst addr res expected 4

/-- Fast direct-prefix checker for SP-relative 1-op `allocaAddr 0` address computation. -/
@[expose] def checkSpAllocaAddrInsnFast (cc : CallConv Arm64Loc) (localBaseOff : Int)
    (insn : _root_.Arm64.Instr) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  match insn, remOps with
  | .addSubImm .W64 op rd .sp imm12 shift12, op0 :: opsRest =>
      match op, rd with
      | .ADD, .sp | .SUB, .sp | .ADDS, _ | .SUBS, _ => none
      | _, _ =>
          let imm64 : BitVec 64 :=
            match shift12 with
            | true => (imm12.zeroExtend 64) <<< 12
            | false => imm12.zeroExtend 64
          let signedImm : Int := match op with | .SUB => -imm64.toInt | _ => imm64.toInt
          let off : Int := fst.spOffset + signedImm - localBaseOff
          match arm64OpEq op0 (.pure (.allocaAddr 0 off) []) with
          | false => none
          | true =>
              match checkGprWriteUpdateFast cc fst rd (fst.flm.shift 1) 0 with
              | none => none
              | some fm' => some ({ fst with flm := fm' }, opsRest)
  | _, _ => none

/-- Fast direct-prefix checker for SP-relative 1-op `allocaAddr 0` memory accesses. -/
@[expose] def checkSpAllocaMemInsnFast (cc : CallConv Arm64Loc) (localBaseOff : Int)
    (insn : _root_.Arm64.Instr) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  match intEqFast (fst.spOffset % 16) 0, remOps with
  | true, op0 :: rest =>
      match insn with
      | .ldr w sz signed rt (.Offset .sp imm)
      | .ldr w sz signed rt (.UnscaledOffset .sp imm) =>
          match arm64OpEq op0 (.pure (.allocaAddr 0 (fst.spOffset + imm.toInt - localBaseOff)) []) with
          | false => none
          | true =>
              let extOps := loadExtOps w sz signed
              match stripPrefixOps? rest (.load (arm64MemWidthToMemW sz) 0 :: extOps) with
              | none => none
              | some opsRest =>
                  match checkGprWriteUpdateFast cc fst rt (fst.flm.shift (Nat.add 2 extOps.length)) 0 with
                  | none => none
                  | some fm' => some ({ fst with flm := fm' }, opsRest)
      | .str sz rt (.Offset .sp imm)
      | .str sz rt (.UnscaledOffset .sp imm) =>
          match arm64OpEq op0 (.pure (.allocaAddr 0 (fst.spOffset + imm.toInt - localBaseOff)) []) with
          | false => none
          | true =>
              match lookupRegOpsFast (fst.flm.shift 1) rt with
              | none => none
              | some (vOps, kv, vVar) =>
                  let ti := strTruncInfo sz 0 vVar kv
                  match stripPrefixOps? rest (vOps ++ ti.1 ++ [.store (arm64MemWidthToMemW sz) ti.2.2.2 ti.2.2.1]) with
                  | none => none
                  | some opsRest =>
                      some ({ fst with flm := fst.flm.shift (Nat.add (Nat.add 1 kv) ti.2.1) }, opsRest)
      | .str sz rt (.PostIndex .sp imm) =>
          match maskHasGprIdx fst.inRegMask 31 with
          | true => none
          | false =>
              match arm64OpEq op0 (.pure (.allocaAddr 0 (fst.spOffset - localBaseOff)) []) with
              | false => none
              | true =>
                  match lookupRegOpsFast (fst.flm.shift 1) rt with
                  | none => none
                  | some (vOps, kv, vVar) =>
                      let ti := strTruncInfo sz 0 vVar kv
                      match stripPrefixOps? rest (vOps ++ ti.1 ++ [.store (arm64MemWidthToMemW sz) ti.2.2.2 ti.2.2.1]) with
                      | none => none
                      | some opsRest =>
                          some ({ fst with
                            flm := (fst.flm.shift (Nat.add (Nat.add 1 kv) ti.2.1)).kill .sp
                            spOffset := fst.spOffset + imm.toInt }, opsRest)
      | .ldp .W32 signed rt1 rt2 (.Offset .sp imm)
      | .ldp .W32 signed rt1 rt2 (.UnscaledOffset .sp imm) =>
          match arm64OpEq op0 (.pure (.allocaAddr 0 (fst.spOffset + imm.toInt - localBaseOff)) []) with
          | false => none
          | true =>
              let interleaved? : Option (FastStepState × List Op) :=
                match signed with
                | true => none
                | false =>
                    let expectedI : List Op :=
                      [ .load .w32 0, .pure (.zext .w32 .w64) [0], .pure (.const .w64 4#64) [],
                        .pure (.bin .add .w64) [3, 0], .load .w32 0, .pure (.zext .w32 .w64) [0] ]
                    match stripPrefixOps? rest expectedI with
                    | none => none
                    | some opsRest =>
                        match checkGprWriteUpdateFast cc fst rt1 (fst.flm.shift 7) 4 with
                        | none => none
                        | some fm1 =>
                            match checkGprWriteUpdateFast cc fst rt2 fm1 0 with
                            | none => none
                            | some fm2 => some ({ fst with flm := fm2 }, opsRest)
              match interleaved? with
              | some r => some r
              | none =>
                  let ext := ldp32ExtOpsFast signed rt1 rt2
                  let expectedT : List Op :=
                    [ .load .w32 0, .pure (.const .w64 4#64) [],
                      .pure (.bin .add .w64) [2, 0], .load .w32 0 ] ++ ext.1
                  match stripPrefixOps? rest expectedT with
                  | none => none
                  | some opsRest =>
                      match checkGprWriteUpdateFast cc fst rt1 (fst.flm.shift (Nat.add 5 ext.2.1)) ext.2.2.1 with
                      | none => none
                      | some fm1 =>
                          match checkGprWriteUpdateFast cc fst rt2 fm1 ext.2.2.2 with
                          | none => none
                          | some fm2 => some ({ fst with flm := fm2 }, opsRest)
      | .ldp .W64 false rt1 rt2 (.Offset .sp imm)
      | .ldp .W64 false rt1 rt2 (.UnscaledOffset .sp imm) =>
          match arm64OpEq op0 (.pure (.allocaAddr 0 (fst.spOffset + imm.toInt - localBaseOff)) []) with
          | false => none
          | true =>
              let expected : List Op :=
                [ .load .w64 0, .pure (.const .w64 8#64) [], .pure (.bin .add .w64) [2, 0], .load .w64 0 ]
              match stripPrefixOps? rest expected with
              | none => none
              | some opsRest =>
                  match checkGprWriteUpdateFast cc fst rt1 (fst.flm.shift 5) 3 with
                  | none => none
                  | some fm1 =>
                      match checkGprWriteUpdateFast cc fst rt2 fm1 0 with
                      | none => none
                      | some fm2 => some ({ fst with flm := fm2 }, opsRest)
      | .stp .W64 rt1 rt2 (.Offset .sp imm)
      | .stp .W64 rt1 rt2 (.UnscaledOffset .sp imm) =>
          match arm64OpEq op0 (.pure (.allocaAddr 0 (fst.spOffset + imm.toInt - localBaseOff)) []) with
          | false => none
          | true =>
              match lookupRegOpsFast (fst.flm.shift 1) rt1 with
              | none => none
              | some (v1Ops, k1, v1Var) =>
                  match lookupRegOpsFast (fst.flm.shift (Nat.add 1 k1)) rt2 with
                  | none => none
                  | some (v2Ops, k2, v2Var) =>
                      let ea1 := Nat.add k1 k2
                      let expected : List Op :=
                        v1Ops ++ v2Ops ++
                        [ .store .w64 ea1 (Nat.add v1Var k2), .pure (.const .w64 8#64) [],
                          .pure (.bin .add .w64) [Nat.add ea1 1, 0], .store .w64 0 (Nat.add v2Var 2) ]
                      match stripPrefixOps? rest expected with
                      | none => none
                      | some opsRest =>
                          some ({ fst with flm := fst.flm.shift (Nat.add (Nat.add (Nat.add 1 k1) k2) 2) }, opsRest)
      | .stp .W32 rt1 rt2 (.Offset .sp imm)
      | .stp .W32 rt1 rt2 (.UnscaledOffset .sp imm) =>
          match arm64OpEq op0 (.pure (.allocaAddr 0 (fst.spOffset + imm.toInt - localBaseOff)) []) with
          | false => none
          | true =>
              let compact? : Option (FastStepState × List Op) :=
                match lookupReg32OpFast (fst.flm.shift 1) rt1, lookupReg32OpFast (fst.flm.shift 2) rt2 with
                | some v1Op, some v2Op =>
                    let expected : List Op :=
                      [ v1Op, v2Op, .store .w32 2 1, .pure (.const .w64 4#64) [],
                        .pure (.bin .add .w64) [3, 0], .store .w32 0 2 ]
                    match stripPrefixOps? rest expected with
                    | none => none
                    | some opsRest => some ({ fst with flm := fst.flm.shift 5 }, opsRest)
                | _, _ => none
              match compact? with
              | some r => some r
              | none =>
                  match lookupRegOpsFast (fst.flm.shift 1) rt1 with
                  | none => none
                  | some (v1Ops, k1, v1Var) =>
                      match lookupRegOpsFast (fst.flm.shift (Nat.add 1 k1)) rt2 with
                      | none => none
                      | some (v2Ops, k2, v2Var) =>
                          let ea1 := Nat.add k1 k2
                          let expected : List Op :=
                            v1Ops ++ v2Ops ++
                            [ .pure (.trunc .w64 .w32) [Nat.add v1Var k2], .store .w32 (Nat.add ea1 1) 0,
                              .pure (.const .w64 4#64) [], .pure (.bin .add .w64) [Nat.add ea1 2, 0],
                              .pure (.trunc .w64 .w32) [Nat.add v2Var 3], .store .w32 1 0 ]
                          match stripPrefixOps? rest expected with
                          | none => none
                          | some opsRest =>
                              some ({ fst with flm := fst.flm.shift (Nat.add (Nat.add (Nat.add 1 k1) k2) 4) }, opsRest)
      | .ldrSimd sz vt (.Offset .sp imm)
      | .ldrSimd sz vt (.UnscaledOffset .sp imm) =>
          match arm64OpEq op0 (.pure (.allocaAddr 0 (fst.spOffset + imm.toInt - localBaseOff)) []) &&
              canWriteVRegIdxFast fst vt.toNat with
          | false => none
          | true =>
              match spAllocaV128FromRawId? sz with
              | none =>
                  match stripPrefixOps? rest [.load .w128 0] with
                  | none => none
                  | some opsRest => some ({ fst with flm := (fst.flm.shift 2).setVRegIdx vt.toNat 0 }, opsRest)
              | some rid =>
                  match stripPrefixOps? rest [.load (spAllocaSimdMemW sz) 0, .isaRaw rid [0]] with
                  | none => none
                  | some opsRest => some ({ fst with flm := (fst.flm.shift 3).setVRegIdx vt.toNat 0 }, opsRest)
      | .strSimd sz vt (.Offset .sp imm)
      | .strSimd sz vt (.UnscaledOffset .sp imm) =>
          match arm64OpEq op0 (.pure (.allocaAddr 0 (fst.spOffset + imm.toInt - localBaseOff)) []) with
          | false => none
          | true =>
              match (fst.flm.shift 1).lookupVRegIdx vt.toNat with
              | none => none
              | some vVar =>
                  match spAllocaV128ToRawId? sz with
                  | none =>
                      match stripPrefixOps? rest [.store .w128 0 vVar] with
                      | none => none
                      | some opsRest => some ({ fst with flm := fst.flm.shift 1 }, opsRest)
                  | some rid =>
                      match stripPrefixOps? rest [.isaRaw rid [vVar], .store (spAllocaSimdMemW sz) 1 0] with
                      | none => none
                      | some opsRest => some ({ fst with flm := fst.flm.shift 2 }, opsRest)
      | .ldpSimd sz vt1 vt2 (.Offset .sp imm)
      | .ldpSimd sz vt1 vt2 (.UnscaledOffset .sp imm) =>
          match arm64OpEq op0 (.pure (.allocaAddr 0 (fst.spOffset + imm.toInt - localBaseOff)) []) &&
              canWriteVRegIdxFast fst vt1.toNat && canWriteVRegIdxFast fst vt2.toNat with
          | false => none
          | true =>
              match spAllocaV128FromRawId? sz with
              | none =>
                  let expected : List Op :=
                    [ .load .w128 0, .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [2, 0], .load .w128 0 ]
                  match stripPrefixOps? rest expected with
                  | none => none
                  | some opsRest =>
                      some ({ fst with flm := ((fst.flm.shift 5).setVRegIdx vt1.toNat 3).setVRegIdx vt2.toNat 0 }, opsRest)
              | some rid =>
                  let mw := spAllocaSimdMemW sz
                  let expected : List Op :=
                    [ .load mw 0, .isaRaw rid [0], .pure (.const .w64 (BitVec.ofNat 64 sz.bytes)) [],
                      .pure (.bin .add .w64) [3, 0], .load mw 0, .isaRaw rid [0] ]
                  match stripPrefixOps? rest expected with
                  | none => none
                  | some opsRest =>
                      some ({ fst with flm := ((fst.flm.shift 7).setVRegIdx vt1.toNat 4).setVRegIdx vt2.toNat 0 }, opsRest)
      | .stpSimd sz vt1 vt2 (.Offset .sp imm)
      | .stpSimd sz vt1 vt2 (.UnscaledOffset .sp imm) =>
          match arm64OpEq op0 (.pure (.allocaAddr 0 (fst.spOffset + imm.toInt - localBaseOff)) []) with
          | false => none
          | true =>
              let fm1 := fst.flm.shift 1
              match fm1.lookupVRegIdx vt1.toNat, fm1.lookupVRegIdx vt2.toNat with
              | some v1Var, some v2Var =>
                  match spAllocaV128ToRawId? sz with
                  | none =>
                      let expected : List Op :=
                        [ .store .w128 0 v1Var, .pure (.const .w64 16#64) [],
                          .pure (.bin .add .w64) [1, 0], .store .w128 0 (Nat.add v2Var 2) ]
                      match stripPrefixOps? rest expected with
                      | none => none
                      | some opsRest => some ({ fst with flm := fst.flm.shift 3 }, opsRest)
                  | some rid =>
                      let mw := spAllocaSimdMemW sz
                      let expected : List Op :=
                        [ .isaRaw rid [v1Var], .store mw 1 0,
                          .pure (.const .w64 (BitVec.ofNat 64 sz.bytes)) [],
                          .pure (.bin .add .w64) [2, 0], .isaRaw rid [Nat.add v2Var 3], .store mw 1 0 ]
                      match stripPrefixOps? rest expected with
                      | none => none
                      | some opsRest => some ({ fst with flm := fst.flm.shift 5 }, opsRest)
              | _, _ => none
      | _ => none
  | _, _ => none

/-- Fast 0-op frame-pointer setup checker (`ADD X29, SP, #imm` when `localBaseOff? = none`). -/
@[expose] def checkArm64FramePtrSetupFast (cc : CallConv Arm64Loc)
    (insn : _root_.Arm64.Instr) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  match insn with
  | .addSubImm .W64 .ADD (.gpr 29#5) .sp _imm12 _shift12 =>
      match canWriteGprIdxFast cc fst 29 with
      | true => some ({ fst with flm := fst.flm.kill .x29 }, remOps)
      | false => none
  | _ => none

/-- Unified fast direct-prefix extended memory checker (`checkSpAllocaAddrInsnFast`,
    `checkSpAllocaMemInsnFast`, `checkLdp64InsnFast`, `checkLdp32PairInsnFast`,
    `checkStp64InsnFast`, `checkStp32PairInsnFast`, and `checkArm64FramePtrSetupFast`). -/
@[expose] def checkArm64MemExtInsnFast (cc : CallConv Arm64Loc) (localBaseOff? : Option Int)
    (insn : _root_.Arm64.Instr) (fst : FastStepState) (remOps : List Op) :
    Option (FastStepState × List Op) :=
  match localBaseOff? with
  | some localBaseOff =>
      match checkSpAllocaAddrInsnFast cc localBaseOff insn fst remOps with
      | some r => some r
      | none =>
          match checkSpAllocaMemInsnFast cc localBaseOff insn fst remOps with
          | some r => some r
          | none =>
              match insn with
              | .ldp .W64 false rt1 rt2 addr => checkLdp64InsnFast cc rt1 rt2 addr fst remOps
              | .ldp .W32 signed rt1 rt2 addr => checkLdp32PairInsnFast cc signed rt1 rt2 addr fst remOps
              | .stp .W64 rt1 rt2 addr => checkStp64InsnFast cc rt1 rt2 addr fst remOps
              | .stp .W32 rt1 rt2 addr => checkStp32PairInsnFast cc rt1 rt2 addr fst remOps
              | _ => none
  | none =>
      match insn with
      | .ldp .W64 false rt1 rt2 addr => checkLdp64InsnFast cc rt1 rt2 addr fst remOps
      | .ldp .W32 signed rt1 rt2 addr => checkLdp32PairInsnFast cc signed rt1 rt2 addr fst remOps
      | .stp .W64 rt1 rt2 addr => checkStp64InsnFast cc rt1 rt2 addr fst remOps
      | .stp .W32 rt1 rt2 addr => checkStp32PairInsnFast cc rt1 rt2 addr fst remOps
      | .addSubImm .W64 .ADD (.gpr 29#5) .sp _ _ => checkArm64FramePtrSetupFast cc insn fst remOps
      | _ => none

/-- Unified fast direct-prefix checker covering all hot scalar, SIMD, and non-alloca pair memory
    instructions (`LDR*`/`STR*`/32-bit & 64-bit `LDP`/`LDPSW`/`STP`, and SIMD `LDR`/`STR`/`LDP`/`STP`). -/
@[expose] def checkArm64MemInsnFast (cc : CallConv Arm64Loc) (insn : _root_.Arm64.Instr)
    (fst : FastStepState) (remOps : List Op) : Option (FastStepState × List Op) :=
  match checkArm64MemOrSimdFast cc insn fst remOps with
  | some r => some r
  | none =>
      match insn with
      | .ldp .W64 false rt1 rt2 addr => checkLdp64InsnFast cc rt1 rt2 addr fst remOps
      | .ldp .W32 signed rt1 rt2 addr => checkLdp32PairInsnFast cc signed rt1 rt2 addr fst remOps
      | .stp .W64 rt1 rt2 addr => checkStp64InsnFast cc rt1 rt2 addr fst remOps
      | .stp .W32 rt1 rt2 addr => checkStp32PairInsnFast cc rt1 rt2 addr fst remOps
      | _ => none

/-! ### Soundness & Minimality for `checkArm64MemExtInsnFast` -/

private theorem checkSpAllocaAddrInsn_none_of_not_addSub {cc localBaseOff insn st ops}
    (h : ∀ op rd imm12 shift12, insn ≠ .addSubImm .W64 op rd .sp imm12 shift12) :
    checkSpAllocaAddrInsn cc localBaseOff insn st ops = none := by
  cases insn with
  | addSubImm w op rd rn imm12 shift12 =>
      cases w with
      | W32 => rfl
      | W64 =>
          cases rn with
          | gpr _ | xzr => rfl
          | sp => exact (h op rd imm12 shift12 rfl).elim
  | _ => rfl

private theorem checkSpAllocaMemInsn_none_of_addSub {cc localBaseOff w op rd rn imm12 shift12 st ops} :
    checkSpAllocaMemInsn cc localBaseOff (.addSubImm w op rd rn imm12 shift12) st ops = none := by
  unfold checkSpAllocaMemInsn; split <;> rfl

/-- Any `checkAddrOps` match on `[sp, #imm]` starts with either `.const .w64 15#64` or
    `[.allocaAddr _, .const .w64 imm, .bin .add .w64 _]`. -/
private theorem checkAddrOps_sp_head {st : Arm64StepState} {addr : AddrMode} {mw : MemW}
    {ops : List Op} {res : AddrCheckRes}
    (hSp : (∃ imm, addr = .Offset .sp imm) ∨ (∃ imm, addr = .UnscaledOffset .sp imm))
    (hAddr : checkAddrOps st addr mw ops = some res) :
    (∃ r, ops = .pure (.const .w64 15#64) [] :: r) ∨
    (∃ slot slotOff imm v r, ops = .pure (.allocaAddr slot slotOff) [] ::
      .pure (.const .w64 imm) [] :: .pure (.bin .add .w64) [v, 0] :: r) := by
  rcases hSp with ⟨imm, rfl⟩ | ⟨imm, rfl⟩ <;> (
    unfold checkAddrOps at hAddr; dsimp only at hAddr
    cases hB : lookupRegOps st.locMap .sp with
    | none => rw [hB] at hAddr; cases hAddr
    | some bp =>
        rcases bp with ⟨bOps, kb, bVar⟩; rw [hB] at hAddr; dsimp only at hAddr
        cases hSpill : checkSpillDemotePrefix st bVar imm mw ops with
        | some _ =>
            unfold checkSpillDemotePrefix at hSpill
            cases ops with
            | nil => cases hSpill
            | cons o0 rest0 =>
                cases o0 <;> try cases hSpill
                rename_i pop args; cases pop <;> try cases hSpill
                rename_i slot slotOff; cases args <;> try cases hSpill
                dsimp only at hSpill; split at hSpill
                · cases hSt : stripPrefixOps? rest0
                      ([ .pure (.const .w64 imm) [], .pure (.bin .add .w64) [bVar + 2, 0],
                         .pure (.cmp .eq .w64) [2, 0], .assert 0 ] ++ spAlignAssertOps (bVar + 4)) with
                  | none => rw [hSt] at hSpill; cases hSpill
                  | some rt =>
                      have hApp := (stripPrefixOps?_some_iff rest0 _ rt).mp hSt
                      exact Or.inr ⟨slot, slotOff, imm, bVar + 2, _, by rw [hApp]; rfl⟩
                · cases hSpill
        | none =>
            rw [hSpill] at hAddr
            rcases checkAddrOps_offset_nonSpill hB hAddr with ⟨hApp, _, hHead, _, _, _⟩
            rcases hHead rfl with ⟨r0, hR0⟩
            exact Or.inl ⟨_, by rw [hApp, hR0]; rfl⟩)

/-- Every `checkSpAllocaMemInsn` match on an `.ldp`/`.stp` instruction begins with `.allocaAddr 0 _`
    and its 2nd/3rd ops cannot be `[.const .w64 _, .bin .add .w64 _]`, so `checkAddrOps` fails on
    every prefix of `ops1 ++ tail`, and conversely `checkSpAllocaMemInsn` fails on any prefix of a
    `checkAddrOps`-matched `remOps`. -/
private theorem checkSpAllocaMemInsn_ldp_stp_head {cc localBaseOff insn st ops st'}
    (hMem : checkSpAllocaMemInsn cc localBaseOff insn st ops = some st')
    (hPair : (∃ rt1 rt2 addr, insn = .ldp .W64 false rt1 rt2 addr) ∨
             (∃ signed rt1 rt2 addr, insn = .ldp .W32 signed rt1 rt2 addr) ∨
             (∃ rt1 rt2 addr, insn = .stp .W64 rt1 rt2 addr) ∨
             (∃ rt1 rt2 addr, insn = .stp .W32 rt1 rt2 addr)) :
    ∃ off rest, ops = .pure (.allocaAddr 0 off) [] :: rest ∧
      ∀ imm v r, ∀ q, rest ++ q ≠ .pure (.const .w64 imm) [] :: .pure (.bin .add .w64) [v, 0] :: r := by
  unfold checkSpAllocaMemInsn at hMem
  split at hMem
  · cases hMem
  · rcases hPair with ⟨rt1, rt2, addr, rfl⟩ | ⟨signed, rt1, rt2, addr, rfl⟩ |
                      ⟨rt1, rt2, addr, rfl⟩ | ⟨rt1, rt2, addr, rfl⟩
    · cases addr with
      | Offset base imm | UnscaledOffset base imm =>
          cases base with
          | gpr _ | xzr => cases hMem
          | sp =>
              cases ops with
              | nil => cases hMem
              | cons op0 rest =>
                  dsimp only at hMem; split at hMem
                  · rename_i hEq; simp only [Bool.and_eq_true, arm64OpEq_iff, arm64OpsEq_iff] at hEq
                    exact ⟨_, rest, by rw [hEq.1], fun _ _ _ _ h => by rw [hEq.2] at h; simp at h⟩
                  · cases hMem
      | _ => cases hMem
    · cases addr with
      | Offset base imm | UnscaledOffset base imm =>
          cases base with
          | gpr _ | xzr => cases hMem
          | sp =>
              cases ops with
              | nil => cases hMem
              | cons op0 rest =>
                  dsimp only at hMem; split at hMem
                  · rename_i hOp0; rw [arm64OpEq_iff] at hOp0
                    split at hMem
                    · rename_i hI; simp only [Bool.and_eq_true, arm64OpsEq_iff] at hI
                      exact ⟨_, rest, by rw [hOp0], fun _ _ _ _ h => by rw [hI.2] at h; simp at h⟩
                    · split at hMem
                      · rename_i hT; rw [arm64OpsEq_iff] at hT
                        exact ⟨_, rest, by rw [hOp0], fun _ _ _ _ h => by rw [hT] at h; simp at h⟩
                      · cases hMem
                  · cases hMem
      | _ => cases hMem
    · cases addr with
      | Offset base imm | UnscaledOffset base imm =>
          cases base with
          | gpr _ | xzr => cases hMem
          | sp =>
              cases ops with
              | nil => cases hMem
              | cons op0 rest =>
                  dsimp only at hMem; split at hMem
                  · rename_i hOp0; rw [arm64OpEq_iff] at hOp0
                    cases hV1 : lookupRegOps (LocMap.shift st.locMap 1) rt1 with
                    | none => rw [hV1] at hMem; cases hMem
                    | some vp1 =>
                        rcases vp1 with ⟨o1, k1, v1⟩; rw [hV1] at hMem; dsimp only at hMem
                        cases hV2 : lookupRegOps (LocMap.shift st.locMap (1 + k1)) rt2 with
                        | none => rw [hV2] at hMem; cases hMem
                        | some vp2 =>
                            rcases vp2 with ⟨o2, k2, v2⟩; rw [hV2] at hMem; dsimp only at hMem
                            split at hMem
                            · rename_i hEq; rw [arm64OpsEq_iff] at hEq
                              refine ⟨_, rest, by rw [hOp0], fun _ _ _ _ h => ?_⟩
                              rw [hEq] at h
                              rcases lookupRegOps_shape hV1 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
                                rcases lookupRegOps_shape hV2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
                                simp at h
                            · cases hMem
                  · cases hMem
      | _ => cases hMem
    · cases addr with
      | Offset base imm | UnscaledOffset base imm =>
          cases base with
          | gpr _ | xzr => cases hMem
          | sp =>
              cases ops with
              | nil => cases hMem
              | cons op0 rest =>
                  dsimp only at hMem; split at hMem
                  · rename_i hOp0; rw [arm64OpEq_iff] at hOp0
                    -- Either compact or fallback succeeded.
                    cases h31 : lookupReg32Op (LocMap.shift st.locMap 1) rt1 with
                    | some v1Op =>
                        rw [h31] at hMem; dsimp only at hMem
                        cases h32 : lookupReg32Op (LocMap.shift st.locMap 2) rt2 with
                        | some v2Op =>
                            rw [h32] at hMem; dsimp only at hMem
                            cases hEqC : arm64OpsEq rest
                                [v1Op, v2Op, .store .w32 2 1, .pure (.const .w64 4#64) [],
                                 .pure (.bin .add .w64) [3, 0], .store .w32 0 2] with
                            | true =>
                                have hEq := (arm64OpsEq_iff _ _).mp hEqC
                                refine ⟨_, rest, by rw [hOp0], fun _ _ _ _ h => ?_⟩
                                rw [hEq] at h
                                rcases lookupReg32Op_shape h31 with rfl | ⟨_, rfl⟩ <;> simp at h
                            | false =>
                                rw [hEqC] at hMem; simp only [Bool.false_eq_true, ↓reduceIte] at hMem
                                cases hV1 : lookupRegOps (LocMap.shift st.locMap 1) rt1 with
                                | none => rw [hV1] at hMem; cases hMem
                                | some vp1 =>
                                    rcases vp1 with ⟨o1, k1, v1⟩; rw [hV1] at hMem; dsimp only at hMem
                                    cases hV2 : lookupRegOps (LocMap.shift st.locMap (1 + k1)) rt2 with
                                    | none => rw [hV2] at hMem; cases hMem
                                    | some vp2 =>
                                        rcases vp2 with ⟨o2, k2, v2⟩; rw [hV2] at hMem; dsimp only at hMem
                                        split at hMem
                                        · rename_i hEq; rw [arm64OpsEq_iff] at hEq
                                          refine ⟨_, rest, by rw [hOp0], fun _ _ _ _ h => ?_⟩
                                          rw [hEq] at h
                                          rcases lookupRegOps_shape hV1 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
                                            rcases lookupRegOps_shape hV2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
                                            simp at h
                                        · cases hMem
                        | none =>
                            rw [h32] at hMem; dsimp only at hMem
                            cases hV1 : lookupRegOps (LocMap.shift st.locMap 1) rt1 with
                            | none => rw [hV1] at hMem; cases hMem
                            | some vp1 =>
                                rcases vp1 with ⟨o1, k1, v1⟩; rw [hV1] at hMem; dsimp only at hMem
                                cases hV2 : lookupRegOps (LocMap.shift st.locMap (1 + k1)) rt2 with
                                | none => rw [hV2] at hMem; cases hMem
                                | some vp2 =>
                                    rcases vp2 with ⟨o2, k2, v2⟩; rw [hV2] at hMem; dsimp only at hMem
                                    split at hMem
                                    · rename_i hEq; rw [arm64OpsEq_iff] at hEq
                                      refine ⟨_, rest, by rw [hOp0], fun _ _ _ _ h => ?_⟩
                                      rw [hEq] at h
                                      rcases lookupRegOps_shape hV1 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
                                        rcases lookupRegOps_shape hV2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
                                        simp at h
                                    · cases hMem
                    | none =>
                        rw [h31] at hMem; dsimp only at hMem
                        cases hV1 : lookupRegOps (LocMap.shift st.locMap 1) rt1 with
                        | none => rw [hV1] at hMem; cases hMem
                        | some vp1 =>
                            rcases vp1 with ⟨o1, k1, v1⟩; rw [hV1] at hMem; dsimp only at hMem
                            cases hV2 : lookupRegOps (LocMap.shift st.locMap (1 + k1)) rt2 with
                            | none => rw [hV2] at hMem; cases hMem
                            | some vp2 =>
                                rcases vp2 with ⟨o2, k2, v2⟩; rw [hV2] at hMem; dsimp only at hMem
                                split at hMem
                                · rename_i hEq; rw [arm64OpsEq_iff] at hEq
                                  refine ⟨_, rest, by rw [hOp0], fun _ _ _ _ h => ?_⟩
                                  rw [hEq] at h
                                  rcases lookupRegOps_shape hV1 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
                                    rcases lookupRegOps_shape hV2 with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
                                    simp at h
                                · cases hMem
                  · cases hMem
      | _ => cases hMem

private theorem checkSpAllocaMemInsn_none_of_addrOps_ldp_stp
    {cc : CallConv Arm64Loc} {localBaseOff : Int} {st : Arm64StepState}
    {addr : AddrMode} {mw : MemW} {remOps p q : List Op} {res : AddrCheckRes}
    {insn : _root_.Arm64.Instr}
    (hInsn : (∃ rt1 rt2, insn = .ldp .W64 false rt1 rt2 addr) ∨
             (∃ signed rt1 rt2, insn = .ldp .W32 signed rt1 rt2 addr) ∨
             (∃ rt1 rt2, insn = .stp .W64 rt1 rt2 addr) ∨
             (∃ rt1 rt2, insn = .stp .W32 rt1 rt2 addr))
    (hAddr : checkAddrOps st addr mw remOps = some res)
    (hPQ : remOps = p ++ q) :
    checkSpAllocaMemInsn cc localBaseOff insn st p = none := by
  cases hM : checkSpAllocaMemInsn cc localBaseOff insn st p with
  | none => rfl
  | some st' =>
      exfalso
      have hPair : (∃ rt1 rt2 a, insn = .ldp .W64 false rt1 rt2 a) ∨
                   (∃ signed rt1 rt2 a, insn = .ldp .W32 signed rt1 rt2 a) ∨
                   (∃ rt1 rt2 a, insn = .stp .W64 rt1 rt2 a) ∨
                   (∃ rt1 rt2 a, insn = .stp .W32 rt1 rt2 a) := by
        rcases hInsn with ⟨a, b, rfl⟩ | ⟨s, a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
        · exact Or.inl ⟨a, b, addr, rfl⟩
        · exact Or.inr (Or.inl ⟨s, a, b, addr, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨a, b, addr, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨a, b, addr, rfl⟩))
      have hSpAddr : (∃ imm, addr = .Offset .sp imm) ∨ (∃ imm, addr = .UnscaledOffset .sp imm) := by
        cases addr with
        | Offset base imm =>
            cases base with
            | sp => exact Or.inl ⟨imm, rfl⟩
            | gpr _ | xzr =>
                rcases hInsn with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                  (unfold checkSpAllocaMemInsn at hM; split at hM <;> cases hM)
        | UnscaledOffset base imm =>
            cases base with
            | sp => exact Or.inr ⟨imm, rfl⟩
            | gpr _ | xzr =>
                rcases hInsn with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                  (unfold checkSpAllocaMemInsn at hM; split at hM <;> cases hM)
        | _ =>
            rcases hInsn with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
              (unfold checkSpAllocaMemInsn at hM; split at hM <;> cases hM)
      obtain ⟨off, rest, hP, hNoAdd⟩ := checkSpAllocaMemInsn_ldp_stp_head hM hPair
      rcases checkAddrOps_sp_head hSpAddr hAddr with ⟨r, hRem⟩ | ⟨slot, slotOff, imm, v, r, hRem⟩
      · rw [hRem, hP] at hPQ; simp at hPQ
      · rw [hRem, hP] at hPQ; simp only [List.cons_append, List.cons.injEq] at hPQ
        exact hNoAdd imm v r q hPQ.2.symm

/-- `checkSpAllocaMemInsn` is prefix-free: two accepted lists that are prefixes of the same
    instruction stream must be equal. -/
private theorem checkSpAllocaMemInsn_prefix_free {cc localBaseOff insn st ops1 ops2 q1 q2 st1 st2}
    (h1 : checkSpAllocaMemInsn cc localBaseOff insn st ops1 = some st1)
    (h2 : checkSpAllocaMemInsn cc localBaseOff insn st ops2 = some st2)
    (hApp : ops1 ++ q1 = ops2 ++ q2) : ops1 = ops2 := by
  unfold checkSpAllocaMemInsn at h1 h2
  split at h1
  · cases h1
  · rename_i hMod; simp only [hMod] at h2
    cases insn with
    | ldr w sz signed rt addr =>
        cases addr with
        | Offset base imm | UnscaledOffset base imm =>
            cases base with
            | gpr _ | xzr => cases h1
            | sp =>
                rcases ops1 with _ | ⟨a1, r1⟩; · cases h1
                rcases ops2 with _ | ⟨a2, r2⟩; · cases h2
                dsimp only at h1 h2
                cases hA : (arm64OpEq a1 (.pure (.allocaAddr 0 (st.spOffset + imm.toInt - localBaseOff)) []) &&
                    arm64OpsEq r1 ([.load (arm64MemWidthToMemW sz) 0] ++ loadExtOps w sz signed)) with
                | false => simp only [hA, Bool.false_eq_true, ↓reduceIte] at h1; cases h1
                | true =>
                    cases hB : (arm64OpEq a2 (.pure (.allocaAddr 0 (st.spOffset + imm.toInt - localBaseOff)) []) &&
                        arm64OpsEq r2 ([.load (arm64MemWidthToMemW sz) 0] ++ loadExtOps w sz signed)) with
                    | false => simp only [hB, Bool.false_eq_true, ↓reduceIte] at h2; cases h2
                    | true =>
                        simp only [Bool.and_eq_true, arm64OpEq_iff, arm64OpsEq_iff] at hA hB
                        rw [hA.1, hA.2, hB.1, hB.2]
        | _ => cases h1
    | str sz rt addr =>
        cases addr with
        | Offset base imm | UnscaledOffset base imm =>
            cases base with
            | gpr _ | xzr => cases h1
            | sp =>
                rcases ops1 with _ | ⟨a1, r1⟩; · cases h1
                rcases ops2 with _ | ⟨a2, r2⟩; · cases h2
                dsimp only at h1 h2
                cases hA : arm64OpEq a1 (.pure (.allocaAddr 0 (st.spOffset + imm.toInt - localBaseOff)) []) with
                | false => simp only [hA, Bool.false_eq_true, ↓reduceIte] at h1; cases h1
                | true =>
                    cases hB : arm64OpEq a2 (.pure (.allocaAddr 0 (st.spOffset + imm.toInt - localBaseOff)) []) with
                    | false => simp only [hB, Bool.false_eq_true, ↓reduceIte] at h2; cases h2
                    | true =>
                        simp only [hA, ↓reduceIte] at h1; simp only [hB, ↓reduceIte] at h2
                        rw [arm64OpEq_iff] at hA hB
                        cases hV : lookupRegOps (LocMap.shift st.locMap 1) rt with
                        | none => rw [hV] at h1; cases h1
                        | some vp =>
                            rcases vp with ⟨vOps, kv, vVar⟩; rw [hV] at h1 h2; dsimp only at h1 h2
                            let ti := strTruncInfo sz 0 vVar kv
                            let exp : List Op := vOps ++ ti.1 ++ [.store (arm64MemWidthToMemW sz) ti.2.2.2 ti.2.2.1]
                            cases hC : arm64OpsEq r1 exp with
                            | false => dsimp only [exp, ti] at hC; simp only [hC, Bool.false_eq_true, ↓reduceIte] at h1; cases h1
                            | true =>
                                cases hD : arm64OpsEq r2 exp with
                                | false => dsimp only [exp, ti] at hD; simp only [hD, Bool.false_eq_true, ↓reduceIte] at h2; cases h2
                                | true => rw [arm64OpsEq_iff] at hC hD; rw [hA, hB, hC, hD]
        | PostIndex base imm =>
            cases base with
            | gpr _ | xzr => cases h1
            | sp =>
                cases hNotSp : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp with
                | true => simp [hNotSp] at h1
                | false =>
                    simp only [hNotSp, Bool.false_eq_true, ↓reduceIte] at h1 h2
                    rcases ops1 with _ | ⟨a1, r1⟩; · cases h1
                    rcases ops2 with _ | ⟨a2, r2⟩; · cases h2
                    dsimp only at h1 h2
                    cases hA : arm64OpEq a1 (.pure (.allocaAddr 0 (st.spOffset - localBaseOff)) []) with
                    | false => simp only [hA, Bool.false_eq_true, ↓reduceIte] at h1; cases h1
                    | true =>
                        cases hB : arm64OpEq a2 (.pure (.allocaAddr 0 (st.spOffset - localBaseOff)) []) with
                        | false => simp only [hB, Bool.false_eq_true, ↓reduceIte] at h2; cases h2
                        | true =>
                            simp only [hA, ↓reduceIte] at h1; simp only [hB, ↓reduceIte] at h2
                            rw [arm64OpEq_iff] at hA hB
                            cases hV : lookupRegOps (LocMap.shift st.locMap 1) rt with
                            | none => rw [hV] at h1; cases h1
                            | some vp =>
                                rcases vp with ⟨vOps, kv, vVar⟩; rw [hV] at h1 h2; dsimp only at h1 h2
                                let ti := strTruncInfo sz 0 vVar kv
                                let exp : List Op := vOps ++ ti.1 ++ [.store (arm64MemWidthToMemW sz) ti.2.2.2 ti.2.2.1]
                                cases hC : arm64OpsEq r1 exp with
                                | false => dsimp only [exp, ti] at hC; simp only [hC, Bool.false_eq_true, ↓reduceIte] at h1; cases h1
                                | true =>
                                    cases hD : arm64OpsEq r2 exp with
                                    | false => dsimp only [exp, ti] at hD; simp only [hD, Bool.false_eq_true, ↓reduceIte] at h2; cases h2
                                    | true => rw [arm64OpsEq_iff] at hC hD; rw [hA, hB, hC, hD]
        | _ => cases h1
    | ldp w signed rt1 rt2 addr =>
        cases addr with
        | Offset base imm | UnscaledOffset base imm =>
            cases base with
            | gpr _ | xzr => cases w <;> try cases signed <;> cases h1
            | sp =>
                cases w with
                | W32 =>
                    rcases ops1 with _ | ⟨a1, r1⟩; · cases h1
                    rcases ops2 with _ | ⟨a2, r2⟩; · cases h2
                    dsimp only at h1 h2
                    cases hA : arm64OpEq a1 (.pure (.allocaAddr 0 (st.spOffset + imm.toInt - localBaseOff)) []) with
                    | false => simp [hA] at h1
                    | true =>
                        cases hB : arm64OpEq a2 (.pure (.allocaAddr 0 (st.spOffset + imm.toInt - localBaseOff)) []) with
                        | false => simp [hB] at h2
                        | true =>
                            simp only [hA, ↓reduceIte] at h1; simp only [hB, ↓reduceIte] at h2
                            rw [arm64OpEq_iff] at hA hB
                            let expI : List Op :=
                              [ .load .w32 0, .pure (.zext .w32 .w64) [0], .pure (.const .w64 4#64) [],
                                .pure (.bin .add .w64) [3, 0], .load .w32 0, .pure (.zext .w32 .w64) [0] ]
                            let expT : List Op :=
                              [ .load .w32 0, .pure (.const .w64 4#64) [],
                                .pure (.bin .add .w64) [2, 0], .load .w32 0 ] ++ (ldp32ExtOps signed rt1 rt2).1
                            have hOr : ∀ r stR,
                                (if !signed && arm64OpsEq r expI then
                                    match checkGprWriteUpdate cc st rt1 (LocMap.shift st.locMap 7) 4 with
                                    | none => none
                                    | some lm1 =>
                                        match checkGprWriteUpdate cc st rt2 lm1 0 with
                                        | none => none
                                        | some lm2 => some { st with locMap := lm2 }
                                  else
                                    if arm64OpsEq r expT then
                                      match checkGprWriteUpdate cc st rt1 (LocMap.shift st.locMap (5 + (ldp32ExtOps signed rt1 rt2).2.1)) (ldp32ExtOps signed rt1 rt2).2.2.1 with
                                      | none => none
                                      | some lm1 =>
                                          match checkGprWriteUpdate cc st rt2 lm1 (ldp32ExtOps signed rt1 rt2).2.2.2 with
                                          | none => none
                                          | some lm2 => some { st with locMap := lm2 }
                                    else none) = some stR → r = expI ∨ r = expT := by
                              intro r stR hM
                              cases hI : (!signed && arm64OpsEq r expI) with
                              | true =>
                                  simp only [Bool.and_eq_true, arm64OpsEq_iff] at hI; exact Or.inl hI.2
                              | false =>
                                  simp only [hI, Bool.false_eq_true, ↓reduceIte] at hM
                                  cases hT : arm64OpsEq r expT with
                                  | false => simp [hT] at hM
                                  | true => exact Or.inr ((arm64OpsEq_iff _ _).mp hT)
                            rcases hOr r1 st1 h1 with hr1 | hr1 <;> rcases hOr r2 st2 h2 with hr2 | hr2
                            · rw [hA, hB, hr1, hr2]
                            · rw [hA, hB, hr1, hr2] at hApp; simp [expI, expT] at hApp
                            · rw [hA, hB, hr1, hr2] at hApp; simp [expI, expT] at hApp
                            · rw [hA, hB, hr1, hr2]
                | W64 =>
                    cases signed with
                    | true => cases h1
                    | false =>
                        rcases ops1 with _ | ⟨a1, r1⟩; · cases h1
                        rcases ops2 with _ | ⟨a2, r2⟩; · cases h2
                        dsimp only at h1 h2
                        let exp : List Op :=
                          [ .load .w64 0, .pure (.const .w64 8#64) [], .pure (.bin .add .w64) [2, 0], .load .w64 0 ]
                        cases hA : (arm64OpEq a1 (.pure (.allocaAddr 0 (st.spOffset + imm.toInt - localBaseOff)) []) &&
                            arm64OpsEq r1 exp) with
                        | false => simp [exp, hA] at h1
                        | true =>
                            cases hB : (arm64OpEq a2 (.pure (.allocaAddr 0 (st.spOffset + imm.toInt - localBaseOff)) []) &&
                                arm64OpsEq r2 exp) with
                            | false => simp [exp, hB] at h2
                            | true =>
                                simp only [Bool.and_eq_true, arm64OpEq_iff, arm64OpsEq_iff] at hA hB
                                rw [hA.1, hA.2, hB.1, hB.2]
        | _ => cases w <;> try cases signed <;> cases h1
    | stp w rt1 rt2 addr =>
        cases addr with
        | Offset base imm | UnscaledOffset base imm =>
            cases base with
            | gpr _ | xzr => cases w <;> cases h1
            | sp =>
                cases w with
                | W64 =>
                    rcases ops1 with _ | ⟨a1, r1⟩; · cases h1
                    rcases ops2 with _ | ⟨a2, r2⟩; · cases h2
                    dsimp only at h1 h2
                    cases hA : arm64OpEq a1 (.pure (.allocaAddr 0 (st.spOffset + imm.toInt - localBaseOff)) []) with
                    | false => simp [hA] at h1
                    | true =>
                        cases hB : arm64OpEq a2 (.pure (.allocaAddr 0 (st.spOffset + imm.toInt - localBaseOff)) []) with
                        | false => simp [hB] at h2
                        | true =>
                            simp only [hA, ↓reduceIte] at h1; simp only [hB, ↓reduceIte] at h2
                            rw [arm64OpEq_iff] at hA hB
                            cases hV1 : lookupRegOps (LocMap.shift st.locMap 1) rt1 with
                            | none => rw [hV1] at h1; cases h1
                            | some vp1 =>
                                rcases vp1 with ⟨o1, k1, v1⟩; rw [hV1] at h1 h2; dsimp only at h1 h2
                                cases hV2 : lookupRegOps (LocMap.shift st.locMap (1 + k1)) rt2 with
                                | none => rw [hV2] at h1; cases h1
                                | some vp2 =>
                                    rcases vp2 with ⟨o2, k2, v2⟩; rw [hV2] at h1 h2; dsimp only at h1 h2
                                    let exp : List Op := o1 ++ o2 ++
                                      [ .store .w64 (k1 + k2) (v1 + k2), .pure (.const .w64 8#64) [],
                                        .pure (.bin .add .w64) [k1 + k2 + 1, 0], .store .w64 0 (v2 + 2) ]
                                    cases hC : arm64OpsEq r1 exp with
                                    | false => dsimp only [exp] at hC; simp only [hC, Bool.false_eq_true, ↓reduceIte] at h1; cases h1
                                    | true =>
                                        cases hD : arm64OpsEq r2 exp with
                                        | false => dsimp only [exp] at hD; simp only [hD, Bool.false_eq_true, ↓reduceIte] at h2; cases h2
                                        | true => rw [arm64OpsEq_iff] at hC hD; rw [hA, hB, hC, hD]
                | W32 =>
                    cases ops1 with
                    | nil => cases h1
                    | cons a1 r1 =>
                        cases ops2 with
                        | nil => cases h2
                        | cons a2 r2 =>
                            dsimp only at h1 h2
                            cases hE1 : arm64OpEq a1 (.pure (.allocaAddr 0 (st.spOffset + imm.toInt - localBaseOff)) []) with
                            | false => simp [hE1] at h1
                            | true =>
                                cases hE2 : arm64OpEq a2 (.pure (.allocaAddr 0 (st.spOffset + imm.toInt - localBaseOff)) []) with
                                | false => simp [hE2] at h2
                                | true =>
                                    simp only [hE1, ↓reduceIte] at h1; simp only [hE2, ↓reduceIte] at h2
                                    have ha := (arm64OpEq_iff _ _).mp hE1
                                    have hb := (arm64OpEq_iff _ _).mp hE2
                                    have hExtract : ∀ rs stR,
                                        (match (match lookupReg32Op (LocMap.shift st.locMap 1) rt1 with
                                          | none => none
                                          | some v1Op =>
                                              match lookupReg32Op (LocMap.shift st.locMap 2) rt2 with
                                              | none => none
                                              | some v2Op =>
                                                  if arm64OpsEq rs [v1Op, v2Op, .store .w32 2 1, .pure (.const .w64 4#64) [],
                                                      .pure (.bin .add .w64) [3, 0], .store .w32 0 2] then
                                                    some { st with locMap := LocMap.shift st.locMap 5 }
                                                  else none) with
                                        | some s => some s
                                        | none =>
                                            match lookupRegOps (LocMap.shift st.locMap 1) rt1 with
                                            | none => none
                                            | some (v1Ops, k1, v1Var) =>
                                                match lookupRegOps (LocMap.shift st.locMap (1 + k1)) rt2 with
                                                | none => none
                                                | some (v2Ops, k2, v2Var) =>
                                                    let ea1 := k1 + k2; let v1' := v1Var + k2
                                                    if arm64OpsEq rs (v1Ops ++ v2Ops ++
                                                        [.pure (.trunc .w64 .w32) [v1'], .store .w32 (ea1 + 1) 0,
                                                         .pure (.const .w64 4#64) [], .pure (.bin .add .w64) [ea1 + 2, 0],
                                                         .pure (.trunc .w64 .w32) [v2Var + 3], .store .w32 1 0]) then
                                                      some { st with locMap := LocMap.shift st.locMap (1 + k1 + k2 + 4) }
                                                    else none) = some stR →
                                        (∃ v1Op v2Op, lookupReg32Op (LocMap.shift st.locMap 1) rt1 = some v1Op ∧
                                          lookupReg32Op (LocMap.shift st.locMap 2) rt2 = some v2Op ∧
                                          rs = [v1Op, v2Op, .store .w32 2 1, .pure (.const .w64 4#64) [],
                                                .pure (.bin .add .w64) [3, 0], .store .w32 0 2]) ∨
                                        (∃ v1Ops k1 v1Var v2Ops k2 v2Var,
                                          lookupRegOps (LocMap.shift st.locMap 1) rt1 = some (v1Ops, k1, v1Var) ∧
                                          lookupRegOps (LocMap.shift st.locMap (1 + k1)) rt2 = some (v2Ops, k2, v2Var) ∧
                                          rs = v1Ops ++ v2Ops ++
                                            [.pure (.trunc .w64 .w32) [v1Var + k2], .store .w32 (k1 + k2 + 1) 0,
                                             .pure (.const .w64 4#64) [], .pure (.bin .add .w64) [k1 + k2 + 2, 0],
                                             .pure (.trunc .w64 .w32) [v2Var + 3], .store .w32 1 0]) := by
                                      intro rs stR hM
                                      have hFallback : (match lookupRegOps (LocMap.shift st.locMap 1) rt1 with
                                          | none => none
                                          | some (v1Ops, k1, v1Var) =>
                                              match lookupRegOps (LocMap.shift st.locMap (1 + k1)) rt2 with
                                              | none => none
                                              | some (v2Ops, k2, v2Var) =>
                                                  let ea1 := k1 + k2; let v1' := v1Var + k2
                                                  if arm64OpsEq rs (v1Ops ++ v2Ops ++
                                                      [.pure (.trunc .w64 .w32) [v1'], .store .w32 (ea1 + 1) 0,
                                                       .pure (.const .w64 4#64) [], .pure (.bin .add .w64) [ea1 + 2, 0],
                                                       .pure (.trunc .w64 .w32) [v2Var + 3], .store .w32 1 0]) then
                                                    some { st with locMap := LocMap.shift st.locMap (1 + k1 + k2 + 4) }
                                                  else none) = some stR →
                                          (∃ v1Op v2Op, lookupReg32Op (LocMap.shift st.locMap 1) rt1 = some v1Op ∧
                                            lookupReg32Op (LocMap.shift st.locMap 2) rt2 = some v2Op ∧
                                            rs = [v1Op, v2Op, .store .w32 2 1, .pure (.const .w64 4#64) [],
                                                  .pure (.bin .add .w64) [3, 0], .store .w32 0 2]) ∨
                                          (∃ v1Ops k1 v1Var v2Ops k2 v2Var,
                                            lookupRegOps (LocMap.shift st.locMap 1) rt1 = some (v1Ops, k1, v1Var) ∧
                                            lookupRegOps (LocMap.shift st.locMap (1 + k1)) rt2 = some (v2Ops, k2, v2Var) ∧
                                            rs = v1Ops ++ v2Ops ++
                                              [.pure (.trunc .w64 .w32) [v1Var + k2], .store .w32 (k1 + k2 + 1) 0,
                                               .pure (.const .w64 4#64) [], .pure (.bin .add .w64) [k1 + k2 + 2, 0],
                                               .pure (.trunc .w64 .w32) [v2Var + 3], .store .w32 1 0]) := by
                                        intro hF
                                        generalize hV1 : lookupRegOps (LocMap.shift st.locMap 1) rt1 = optV1 at hF
                                        cases optV1 with
                                        | none => cases hF
                                        | some vp1 =>
                                            rcases vp1 with ⟨o1, k1, v1⟩; dsimp only at hF
                                            generalize hV2 : lookupRegOps (LocMap.shift st.locMap (1 + k1)) rt2 = optV2 at hF
                                            cases optV2 with
                                            | none => cases hF
                                            | some vp2 =>
                                                rcases vp2 with ⟨o2, k2, v2⟩; dsimp only at hF
                                                cases hEq : arm64OpsEq rs (o1 ++ o2 ++
                                                    [.pure (.trunc .w64 .w32) [v1 + k2], .store .w32 (k1 + k2 + 1) 0,
                                                     .pure (.const .w64 4#64) [], .pure (.bin .add .w64) [k1 + k2 + 2, 0],
                                                     .pure (.trunc .w64 .w32) [v2 + 3], .store .w32 1 0]) with
                                                | false => simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hF; cases hF
                                                | true => exact Or.inr ⟨o1, k1, v1, o2, k2, v2, rfl, hV2, (arm64OpsEq_iff _ _).mp hEq⟩
                                      generalize h31 : lookupReg32Op (LocMap.shift st.locMap 1) rt1 = opt31 at hM
                                      cases opt31 with
                                      | none => have hR := hFallback hM; simp only [h31] at hR; exact hR
                                      | some v1Op =>
                                          dsimp only at hM
                                          generalize h32 : lookupReg32Op (LocMap.shift st.locMap 2) rt2 = opt32 at hM
                                          cases opt32 with
                                          | none => have hR := hFallback hM; simp only [h31, h32] at hR; exact hR
                                          | some v2Op =>
                                              dsimp only at hM
                                              cases hEq : arm64OpsEq rs [v1Op, v2Op, .store .w32 2 1, .pure (.const .w64 4#64) [],
                                                  .pure (.bin .add .w64) [3, 0], .store .w32 0 2] with
                                              | true => exact Or.inl ⟨v1Op, v2Op, rfl, rfl, (arm64OpsEq_iff _ _).mp hEq⟩
                                              | false =>
                                                  rw [hEq] at hM; simp only [Bool.false_eq_true, ↓reduceIte] at hM
                                                  have hR := hFallback hM; simp only [h31, h32] at hR; exact hR
                                    rcases hExtract r1 st1 h1 with ⟨v1a, v2a, h31a, h32a, hr1⟩ | ⟨o1a, k1a, v1a, o2a, k2a, v2a, h1a, h2a, hr1⟩ <;>
                                      rcases hExtract r2 st2 h2 with ⟨v1b, v2b, h31b, h32b, hr2⟩ | ⟨o1b, k1b, v1b, o2b, k2b, v2b, h1b, h2b, hr2⟩
                                    · rw [h31a] at h31b; cases h31b; rw [h32a] at h32b; cases h32b; rw [ha, hb, hr1, hr2]
                                    · exfalso; rw [ha, hb, hr1, hr2] at hApp
                                      rcases lookupReg32Op_shape h31a with rfl | ⟨_, rfl⟩ <;>
                                        rcases lookupReg32Op_shape h32a with rfl | ⟨_, rfl⟩ <;>
                                        rcases lookupRegOps_shape h1b with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
                                        rcases lookupRegOps_shape h2b with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
                                        simp at hApp
                                    · exfalso; rw [ha, hb, hr1, hr2] at hApp
                                      rcases lookupReg32Op_shape h31b with rfl | ⟨_, rfl⟩ <;>
                                        rcases lookupReg32Op_shape h32b with rfl | ⟨_, rfl⟩ <;>
                                        rcases lookupRegOps_shape h1a with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
                                        rcases lookupRegOps_shape h2a with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
                                        simp at hApp
                                    · rw [h1a] at h1b; cases h1b; rw [h2a] at h2b; cases h2b; rw [ha, hb, hr1, hr2]
        | _ => cases w <;> cases h1
    | ldrSimd sz vt addr =>
        cases addr with
        | Offset base imm | UnscaledOffset base imm =>
            cases base with
            | gpr _ | xzr => cases h1
            | sp =>
                rcases ops1 with _ | ⟨a1, r1⟩; · cases h1
                rcases ops2 with _ | ⟨a2, r2⟩; · cases h2
                dsimp only at h1 h2
                cases hA : (arm64OpEq a1 (.pure (.allocaAddr 0 (st.spOffset + imm.toInt - localBaseOff)) []) &&
                    !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap (Arm64Loc.ofVReg vt) &&
                    @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [Arm64Loc.ofVReg vt]) with
                | false => simp [hA] at h1
                | true =>
                    cases hB : (arm64OpEq a2 (.pure (.allocaAddr 0 (st.spOffset + imm.toInt - localBaseOff)) []) &&
                        !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap (Arm64Loc.ofVReg vt) &&
                        @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [Arm64Loc.ofVReg vt]) with
                    | false => simp [hB] at h2
                    | true =>
                        simp only [hA, ↓reduceIte] at h1; simp only [hB, ↓reduceIte] at h2
                        simp only [Bool.and_eq_true, arm64OpEq_iff] at hA hB
                        cases hR : spAllocaV128FromRawId? sz with
                        | none =>
                            rw [hR] at h1 h2; dsimp only at h1 h2
                            cases hC : arm64OpsEq r1 [.load .w128 0] with
                            | false => simp [hC] at h1
                            | true =>
                                cases hD : arm64OpsEq r2 [.load .w128 0] with
                                | false => simp [hD] at h2
                                | true => rw [arm64OpsEq_iff] at hC hD; rw [hA.1.1, hB.1.1, hC, hD]
                        | some rid =>
                            rw [hR] at h1 h2; dsimp only at h1 h2
                            cases hC : arm64OpsEq r1 [.load (spAllocaSimdMemW sz) 0, .isaRaw rid [0]] with
                            | false => simp [hC] at h1
                            | true =>
                                cases hD : arm64OpsEq r2 [.load (spAllocaSimdMemW sz) 0, .isaRaw rid [0]] with
                                | false => simp [hD] at h2
                                | true => rw [arm64OpsEq_iff] at hC hD; rw [hA.1.1, hB.1.1, hC, hD]
        | _ => cases h1
    | strSimd sz vt addr =>
        cases addr with
        | Offset base imm | UnscaledOffset base imm =>
            cases base with
            | gpr _ | xzr => cases h1
            | sp =>
                rcases ops1 with _ | ⟨a1, r1⟩; · cases h1
                rcases ops2 with _ | ⟨a2, r2⟩; · cases h2
                dsimp only at h1 h2
                cases hA : arm64OpEq a1 (.pure (.allocaAddr 0 (st.spOffset + imm.toInt - localBaseOff)) []) with
                | false => simp [hA] at h1
                | true =>
                    cases hB : arm64OpEq a2 (.pure (.allocaAddr 0 (st.spOffset + imm.toInt - localBaseOff)) []) with
                    | false => simp [hB] at h2
                    | true =>
                        simp only [hA, ↓reduceIte] at h1; simp only [hB, ↓reduceIte] at h2
                        rw [arm64OpEq_iff] at hA hB
                        cases hV : @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) (Arm64Loc.ofVReg vt) with
                        | none => rw [hV] at h1; cases h1
                        | some vVar =>
                            rw [hV] at h1 h2; dsimp only at h1 h2
                            cases hR : spAllocaV128ToRawId? sz with
                            | none =>
                                rw [hR] at h1 h2; dsimp only at h1 h2
                                cases hC : arm64OpsEq r1 [.store .w128 0 vVar] with
                                | false => simp [hC] at h1
                                | true =>
                                    cases hD : arm64OpsEq r2 [.store .w128 0 vVar] with
                                    | false => simp [hD] at h2
                                    | true => rw [arm64OpsEq_iff] at hC hD; rw [hA, hB, hC, hD]
                            | some rid =>
                                rw [hR] at h1 h2; dsimp only at h1 h2
                                cases hC : arm64OpsEq r1 [.isaRaw rid [vVar], .store (spAllocaSimdMemW sz) 1 0] with
                                | false => simp [hC] at h1
                                | true =>
                                    cases hD : arm64OpsEq r2 [.isaRaw rid [vVar], .store (spAllocaSimdMemW sz) 1 0] with
                                    | false => simp [hD] at h2
                                    | true => rw [arm64OpsEq_iff] at hC hD; rw [hA, hB, hC, hD]
        | _ => cases h1
    | ldpSimd sz vt1 vt2 addr =>
        cases addr with
        | Offset base imm | UnscaledOffset base imm =>
            cases base with
            | gpr _ | xzr => cases h1
            | sp =>
                rcases ops1 with _ | ⟨a1, r1⟩; · cases h1
                rcases ops2 with _ | ⟨a2, r2⟩; · cases h2
                dsimp only at h1 h2
                cases hA : (arm64OpEq a1 (.pure (.allocaAddr 0 (st.spOffset + imm.toInt - localBaseOff)) []) &&
                    !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap (Arm64Loc.ofVReg vt1) &&
                    @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [Arm64Loc.ofVReg vt1] &&
                    !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap (Arm64Loc.ofVReg vt2) &&
                    @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [Arm64Loc.ofVReg vt2]) with
                | false => simp [hA] at h1
                | true =>
                    cases hB : (arm64OpEq a2 (.pure (.allocaAddr 0 (st.spOffset + imm.toInt - localBaseOff)) []) &&
                        !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap (Arm64Loc.ofVReg vt1) &&
                        @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [Arm64Loc.ofVReg vt1] &&
                        !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap (Arm64Loc.ofVReg vt2) &&
                        @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [Arm64Loc.ofVReg vt2]) with
                    | false => simp [hB] at h2
                    | true =>
                        simp only [hA, ↓reduceIte] at h1; simp only [hB, ↓reduceIte] at h2
                        simp only [Bool.and_eq_true, arm64OpEq_iff] at hA hB
                        cases hR : spAllocaV128FromRawId? sz with
                        | none =>
                            rw [hR] at h1 h2; dsimp only at h1 h2
                            let exp : List Op :=
                              [ .load .w128 0, .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [2, 0], .load .w128 0 ]
                            cases hC : arm64OpsEq r1 exp with
                            | false => simp [exp, hC] at h1
                            | true =>
                                cases hD : arm64OpsEq r2 exp with
                                | false => simp [exp, hD] at h2
                                | true => rw [arm64OpsEq_iff] at hC hD; rw [hA.1.1.1.1, hB.1.1.1.1, hC, hD]
                        | some rid =>
                            rw [hR] at h1 h2; dsimp only at h1 h2
                            let exp : List Op :=
                              [ .load (spAllocaSimdMemW sz) 0, .isaRaw rid [0],
                                .pure (.const .w64 (BitVec.ofNat 64 sz.bytes)) [], .pure (.bin .add .w64) [3, 0],
                                .load (spAllocaSimdMemW sz) 0, .isaRaw rid [0] ]
                            cases hC : arm64OpsEq r1 exp with
                            | false => simp [exp, hC] at h1
                            | true =>
                                cases hD : arm64OpsEq r2 exp with
                                | false => simp [exp, hD] at h2
                                | true => rw [arm64OpsEq_iff] at hC hD; rw [hA.1.1.1.1, hB.1.1.1.1, hC, hD]
        | _ => cases h1
    | stpSimd sz vt1 vt2 addr =>
        cases addr with
        | Offset base imm | UnscaledOffset base imm =>
            cases base with
            | gpr _ | xzr => cases h1
            | sp =>
                rcases ops1 with _ | ⟨a1, r1⟩; · cases h1
                rcases ops2 with _ | ⟨a2, r2⟩; · cases h2
                dsimp only at h1 h2
                cases hA : arm64OpEq a1 (.pure (.allocaAddr 0 (st.spOffset + imm.toInt - localBaseOff)) []) with
                | false => simp [hA] at h1
                | true =>
                    cases hB : arm64OpEq a2 (.pure (.allocaAddr 0 (st.spOffset + imm.toInt - localBaseOff)) []) with
                    | false => simp [hB] at h2
                    | true =>
                        simp only [hA, ↓reduceIte] at h1; simp only [hB, ↓reduceIte] at h2
                        rw [arm64OpEq_iff] at hA hB
                        cases hV1 : @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) (Arm64Loc.ofVReg vt1) with
                        | none => rw [hV1] at h1; cases h1
                        | some v1Var =>
                            cases hV2 : @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) (Arm64Loc.ofVReg vt2) with
                            | none => rw [hV1, hV2] at h1; cases h1
                            | some v2Var =>
                                rw [hV1, hV2] at h1 h2; dsimp only at h1 h2
                                cases hR : spAllocaV128ToRawId? sz with
                                | none =>
                                    rw [hR] at h1 h2; dsimp only at h1 h2
                                    let exp : List Op :=
                                      [ .store .w128 0 v1Var, .pure (.const .w64 16#64) [],
                                        .pure (.bin .add .w64) [1, 0], .store .w128 0 (v2Var + 2) ]
                                    cases hC : arm64OpsEq r1 exp with
                                    | false => dsimp only [exp] at hC; simp only [hC, Bool.false_eq_true, ↓reduceIte] at h1; cases h1
                                    | true =>
                                        cases hD : arm64OpsEq r2 exp with
                                        | false => dsimp only [exp] at hD; simp only [hD, Bool.false_eq_true, ↓reduceIte] at h2; cases h2
                                        | true => rw [arm64OpsEq_iff] at hC hD; rw [hA, hB, hC, hD]
                                | some rid =>
                                    rw [hR] at h1 h2; dsimp only at h1 h2
                                    let exp : List Op :=
                                      [ .isaRaw rid [v1Var], .store (spAllocaSimdMemW sz) 1 0,
                                        .pure (.const .w64 (BitVec.ofNat 64 sz.bytes)) [], .pure (.bin .add .w64) [2, 0],
                                        .isaRaw rid [v2Var + 3], .store (spAllocaSimdMemW sz) 1 0 ]
                                    cases hC : arm64OpsEq r1 exp with
                                    | false => dsimp only [exp] at hC; simp only [hC, Bool.false_eq_true, ↓reduceIte] at h1; cases h1
                                    | true =>
                                        cases hD : arm64OpsEq r2 exp with
                                        | false => dsimp only [exp] at hD; simp only [hD, Bool.false_eq_true, ↓reduceIte] at h2; cases h2
                                        | true => rw [arm64OpsEq_iff] at hC hD; rw [hA, hB, hC, hD]
        | _ => cases h1
    | _ => cases h1

private theorem checkPairExtFast_sound (cc : CallConv Arm64Loc) (localBaseOff? : Option Int)
    (insn : _root_.Arm64.Instr) {fst fst' : FastStepState} {st : Arm64StepState}
    {remOps opsRest : List Op}
    (hRel : FastStepState.Rel fst st)
    (hPair : (match insn with
      | .ldp .W64 false rt1 rt2 addr => checkLdp64InsnFast cc rt1 rt2 addr fst remOps
      | .ldp .W32 signed rt1 rt2 addr => checkLdp32PairInsnFast cc signed rt1 rt2 addr fst remOps
      | .stp .W64 rt1 rt2 addr => checkStp64InsnFast cc rt1 rt2 addr fst remOps
      | .stp .W32 rt1 rt2 addr => checkStp32PairInsnFast cc rt1 rt2 addr fst remOps
      | _ => none) = some (fst', opsRest)) :
    ∃ ops1 st', remOps = ops1 ++ opsRest ∧ FastStepState.Rel fst' st' ∧
      checkArm64MemExtInsn cc localBaseOff? insn st ops1 = some st' ∧
      ∀ (p q : List Op), remOps = p ++ q → p.length < ops1.length →
        checkArm64MemExtInsn cc localBaseOff? insn st p = none := by
  have hLocRel := hRel.1
  cases insn with
  | ldp w signed rt1 rt2 addr =>
      cases w with
      | W64 =>
          cases signed with
          | true => simp at hPair
          | false =>
              simp only [checkLdp64InsnFast, checkAddrOpsFast_eq hRel, nat_add_eq] at hPair
              cases hA : checkAddrOps st addr .w64 remOps with
              | none => rw [hA] at hPair; cases hPair
              | some res =>
                  rw [hA] at hPair; dsimp only at hPair
                  rcases checkAddrOps_split hA with ⟨addrPref, hAppA, _, hAddrTail, hAddrAgree⟩
                  rcases finishAddrLoad2GprFast_sound hRel hPair with ⟨hAppT, lm1, spOff1, lm2, lm3, hWb, hG1, hG2, hRel'⟩
                  let expected : List Op :=
                    [ .load .w64 res.eaVar, .pure (.const .w64 8#64) [],
                      .pure (.bin .add .w64) [res.eaVar + 2, 0], .load .w64 0 ]
                  have hApp : remOps = (addrPref ++ expected) ++ opsRest := by rw [hAppA, hAppT, List.append_assoc]
                  have hRef : checkLdp64Insn cc rt1 rt2 addr st (addrPref ++ expected) =
                      some { st with locMap := lm3, spOffset := spOff1 } := by
                    unfold checkLdp64Insn; rw [hAddrTail expected]
                    simp only [expected, (arm64OpsEq_iff _ _).mpr rfl, ↓reduceIte, hWb, hG1, hG2]
                  have hSpNone : ∀ p q, remOps = p ++ q → ∀ b,
                      checkSpAllocaMemInsn cc b (.ldp .W64 false rt1 rt2 addr) st p = none := fun p q hPQ b =>
                    checkSpAllocaMemInsn_none_of_addrOps_ldp_stp (Or.inl ⟨rt1, rt2, rfl⟩) hA hPQ
                  refine ⟨addrPref ++ expected, _, hApp, hRel', ?_, ?_⟩
                  · cases localBaseOff? with
                    | none => exact hRef
                    | some b =>
                        simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, hSpNone _ _ hApp b]; exact hRef
                  · intro p q hPQ hLt
                    have hNone : checkLdp64Insn cc rt1 rt2 addr st p = none := by
                      cases hC : checkLdp64Insn cc rt1 rt2 addr st p with
                      | none => rfl
                      | some _ =>
                          unfold checkLdp64Insn at hC
                          cases hAP : checkAddrOps st addr .w64 p with
                          | none => rw [hAP] at hC; cases hC
                          | some resP =>
                              rw [hAP] at hC; dsimp only at hC
                              rcases hAddrAgree p q resP hPQ hAP with ⟨hPApp, _, hEa, _⟩
                              split at hC <;> try cases hC
                              rename_i hEq; rw [arm64OpsEq_iff] at hEq
                              have : p = addrPref ++ expected := by rw [hPApp, hEq, hEa]
                              rw [this] at hLt; omega
                    cases localBaseOff? with
                    | none => exact hNone
                    | some b =>
                        simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, hSpNone p q hPQ b]; exact hNone
      | W32 =>
          simp only [checkLdp32PairInsnFast, checkAddrOpsFast_eq hRel, ldp32ExtOpsFast_eq, nat_add_eq] at hPair
          cases hA : checkAddrOps st addr .w32 remOps with
          | none => rw [hA] at hPair; cases hPair
          | some res =>
              rw [hA] at hPair; dsimp only at hPair
              rcases checkAddrOps_split hA with ⟨addrPref, hAppA, _, hAddrTail, hAddrAgree⟩
              rcases finishAddrLoad2GprFast_sound hRel hPair with ⟨hAppT, lm1, spOff1, lm2, lm3, hWb, hG1, hG2, hRel'⟩
              let ext := ldp32ExtOps signed rt1 rt2
              let expected : List Op :=
                [ .load .w32 res.eaVar, .pure (.const .w64 4#64) [],
                  .pure (.bin .add .w64) [res.eaVar + 2, 0], .load .w32 0 ] ++ ext.1
              have hApp : remOps = (addrPref ++ expected) ++ opsRest := by
                rw [hAppA, hAppT]; simp only [expected, ext, List.append_assoc]
              have hRef : checkLdp32PairInsn cc signed rt1 rt2 addr st (addrPref ++ expected) =
                  some { st with locMap := lm3, spOffset := spOff1 } := by
                unfold checkLdp32PairInsn; rw [hAddrTail expected]
                simp only [expected, ext, (arm64OpsEq_iff _ _).mpr rfl, ↓reduceIte, hWb, hG1, hG2]
              have hSpNone : ∀ p q, remOps = p ++ q → ∀ b,
                  checkSpAllocaMemInsn cc b (.ldp .W32 signed rt1 rt2 addr) st p = none := fun p q hPQ b =>
                checkSpAllocaMemInsn_none_of_addrOps_ldp_stp (Or.inr (Or.inl ⟨signed, rt1, rt2, rfl⟩)) hA hPQ
              refine ⟨addrPref ++ expected, _, hApp, hRel', ?_, ?_⟩
              · cases localBaseOff? with
                | none => exact hRef
                | some b =>
                    simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, hSpNone _ _ hApp b]; exact hRef
              · intro p q hPQ hLt
                have hNone : checkLdp32PairInsn cc signed rt1 rt2 addr st p = none := by
                  cases hC : checkLdp32PairInsn cc signed rt1 rt2 addr st p with
                  | none => rfl
                  | some _ =>
                      unfold checkLdp32PairInsn at hC
                      cases hAP : checkAddrOps st addr .w32 p with
                      | none => rw [hAP] at hC; cases hC
                      | some resP =>
                          rw [hAP] at hC; dsimp only at hC
                          rcases hAddrAgree p q resP hPQ hAP with ⟨hPApp, _, hEa, _⟩
                          split at hC <;> try cases hC
                          rename_i hEq; rw [arm64OpsEq_iff] at hEq
                          have : p = addrPref ++ expected := by rw [hPApp, hEq, hEa]
                          rw [this] at hLt; omega
                cases localBaseOff? with
                | none => exact hNone
                | some b =>
                    simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, hSpNone p q hPQ b]; exact hNone
  | stp w rt1 rt2 addr =>
      cases w with
      | W64 =>
          simp only [checkStp64InsnFast, checkAddrOpsFast_eq hRel, nat_add_eq] at hPair
          cases hA : checkAddrOps st addr .w64 remOps with
          | none => rw [hA] at hPair; cases hPair
          | some res =>
              rw [hA] at hPair; dsimp only at hPair
              rcases checkAddrOps_split hA with ⟨addrPref, hAppA, _, hAddrTail, hAddrAgree⟩
              rw [lookupRegOpsFast_eq (FastLocMap.rel_shift hLocRel res.pushed) rt1] at hPair
              cases hV1 : lookupRegOps (LocMap.shift st.locMap res.pushed) rt1 with
              | none => rw [hV1] at hPair; cases hPair
              | some vp1 =>
                  rcases vp1 with ⟨v1Ops, k1, v1Var⟩; rw [hV1] at hPair; dsimp only at hPair
                  rw [lookupRegOpsFast_eq (FastLocMap.rel_shift hLocRel (res.pushed + k1)) rt2] at hPair
                  cases hV2 : lookupRegOps (LocMap.shift st.locMap (res.pushed + k1)) rt2 with
                  | none => rw [hV2] at hPair; cases hPair
                  | some vp2 =>
                      rcases vp2 with ⟨v2Ops, k2, v2Var⟩; rw [hV2] at hPair; dsimp only at hPair
                      rcases finishAddrStoreFast_sound hRel hPair with ⟨hAppT, lm1, spOff1, hWb, hRel'⟩
                      let ea1 := res.eaVar + k1 + k2
                      let expected : List Op := v1Ops ++ v2Ops ++
                        [ .store .w64 ea1 (v1Var + k2), .pure (.const .w64 8#64) [],
                          .pure (.bin .add .w64) [ea1 + 1, 0], .store .w64 0 (v2Var + 2) ]
                      have hApp : remOps = (addrPref ++ expected) ++ opsRest := by
                        rw [hAppA, hAppT]; simp only [expected, ea1, List.append_assoc]
                      have hRef : checkStp64Insn cc rt1 rt2 addr st (addrPref ++ expected) =
                          some { st with locMap := lm1, spOffset := spOff1 } := by
                        unfold checkStp64Insn; rw [hAddrTail expected]; dsimp only
                        rw [hV1]; dsimp only; rw [hV2]; dsimp only
                        simp only [expected, ea1, (arm64OpsEq_iff _ _).mpr rfl, ↓reduceIte]
                        rw [show res.pushed + k1 + k2 + 2 = res.pushed + (k1 + k2 + 2) by omega, hWb]
                      have hSpNone : ∀ p q, remOps = p ++ q → ∀ b,
                          checkSpAllocaMemInsn cc b (.stp .W64 rt1 rt2 addr) st p = none := fun p q hPQ b =>
                        checkSpAllocaMemInsn_none_of_addrOps_ldp_stp (Or.inr (Or.inr (Or.inl ⟨rt1, rt2, rfl⟩))) hA hPQ
                      refine ⟨addrPref ++ expected, _, hApp, hRel', ?_, ?_⟩
                      · cases localBaseOff? with
                        | none => exact hRef
                        | some b =>
                            simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, hSpNone _ _ hApp b]; exact hRef
                      · intro p q hPQ hLt
                        have hNone : checkStp64Insn cc rt1 rt2 addr st p = none := by
                          cases hC : checkStp64Insn cc rt1 rt2 addr st p with
                          | none => rfl
                          | some _ =>
                              unfold checkStp64Insn at hC
                              cases hAP : checkAddrOps st addr .w64 p with
                              | none => rw [hAP] at hC; cases hC
                              | some resP =>
                                  rw [hAP] at hC; dsimp only at hC
                                  rcases hAddrAgree p q resP hPQ hAP with ⟨hPApp, hPush, hEa, _⟩
                                  rw [hPush, hV1] at hC; dsimp only at hC
                                  rw [hV2] at hC
                                  dsimp only at hC; split at hC <;> try cases hC
                                  rename_i hEq; rw [arm64OpsEq_iff] at hEq
                                  have : p = addrPref ++ expected := by rw [hPApp, hEq, hEa]
                                  rw [this] at hLt; omega
                        cases localBaseOff? with
                        | none => exact hNone
                        | some b =>
                            simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, hSpNone p q hPQ b]; exact hNone
      | W32 =>
          simp only [checkStp32PairInsnFast, checkAddrOpsFast_eq hRel, nat_add_eq] at hPair
          cases hA : checkAddrOps st addr .w32 remOps with
          | none => rw [hA] at hPair; cases hPair
          | some res =>
              rw [hA] at hPair; dsimp only at hPair
              rcases checkAddrOps_split hA with ⟨addrPref, hAppA, _, hAddrTail, hAddrAgree⟩
              rw [lookupReg32OpFast_eq (FastLocMap.rel_shift hLocRel res.pushed) rt1] at hPair
              cases hV1 : lookupReg32Op (LocMap.shift st.locMap res.pushed) rt1 with
              | none => rw [hV1] at hPair; cases hPair
              | some v1Op =>
                  rw [hV1] at hPair; dsimp only at hPair
                  rw [lookupReg32OpFast_eq (FastLocMap.rel_shift hLocRel (res.pushed + 1)) rt2] at hPair
                  cases hV2 : lookupReg32Op (LocMap.shift st.locMap (res.pushed + 1)) rt2 with
                  | none => rw [hV2] at hPair; cases hPair
                  | some v2Op =>
                      rw [hV2] at hPair; dsimp only at hPair
                      rcases finishAddrStoreFast_sound hRel hPair with ⟨hAppT, lm1, spOff1, hWb, hRel'⟩
                      let expected : List Op :=
                        [ v1Op, v2Op, .store .w32 (res.eaVar + 2) 1,
                          .pure (.const .w64 4#64) [], .pure (.bin .add .w64) [res.eaVar + 3, 0], .store .w32 0 2 ]
                      have hApp : remOps = (addrPref ++ expected) ++ opsRest := by rw [hAppA, hAppT, List.append_assoc]
                      have hRef : checkStp32PairInsn cc rt1 rt2 addr st (addrPref ++ expected) =
                          some { st with locMap := lm1, spOffset := spOff1 } := by
                        unfold checkStp32PairInsn; rw [hAddrTail expected]; dsimp only
                        rw [hV1]; dsimp only; rw [hV2]; dsimp only
                        simp only [expected, (arm64OpsEq_iff _ _).mpr rfl, ↓reduceIte, hWb]
                      have hSpNone : ∀ p q, remOps = p ++ q → ∀ b,
                          checkSpAllocaMemInsn cc b (.stp .W32 rt1 rt2 addr) st p = none := fun p q hPQ b =>
                        checkSpAllocaMemInsn_none_of_addrOps_ldp_stp (Or.inr (Or.inr (Or.inr ⟨rt1, rt2, rfl⟩))) hA hPQ
                      refine ⟨addrPref ++ expected, _, hApp, hRel', ?_, ?_⟩
                      · cases localBaseOff? with
                        | none => exact hRef
                        | some b =>
                            simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, hSpNone _ _ hApp b]; exact hRef
                      · intro p q hPQ hLt
                        have hNone : checkStp32PairInsn cc rt1 rt2 addr st p = none := by
                          cases hC : checkStp32PairInsn cc rt1 rt2 addr st p with
                          | none => rfl
                          | some _ =>
                              unfold checkStp32PairInsn at hC
                              cases hAP : checkAddrOps st addr .w32 p with
                              | none => rw [hAP] at hC; cases hC
                              | some resP =>
                                  rw [hAP] at hC; dsimp only at hC
                                  rcases hAddrAgree p q resP hPQ hAP with ⟨hPApp, hPush, hEa, _⟩
                                  rw [hPush, hV1] at hC; dsimp only at hC
                                  rw [hV2] at hC
                                  dsimp only at hC; split at hC <;> try cases hC
                                  rename_i hEq; rw [arm64OpsEq_iff] at hEq
                                  have : p = addrPref ++ expected := by rw [hPApp, hEq, hEa]
                                  rw [this] at hLt; omega
                        cases localBaseOff? with
                        | none => exact hNone
                        | some b =>
                            simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, hSpNone p q hPQ b]; exact hNone
  | _ => simp at hPair

private theorem checkSpAllocaMemInsnFast_spec (cc : CallConv Arm64Loc) (localBaseOff : Int)
    (insn : _root_.Arm64.Instr) {fst fst' : FastStepState} {st : Arm64StepState}
    {remOps opsRest : List Op}
    (hRel : FastStepState.Rel fst st)
    (hChk : checkSpAllocaMemInsnFast cc localBaseOff insn fst remOps = some (fst', opsRest)) :
    ∃ ops1 st', remOps = ops1 ++ opsRest ∧ FastStepState.Rel fst' st' ∧
      checkSpAllocaMemInsn cc localBaseOff insn st ops1 = some st' := by
  have hLocRel := hRel.1
  have hSpOff := hRel.2.1
  unfold checkSpAllocaMemInsnFast at hChk
  rw [hSpOff] at hChk
  simp only [nat_add_eq] at hChk
  cases hMod : intEqFast (st.spOffset % 16) 0 with
  | false => simp [hMod] at hChk
  | true =>
      have hModDec : decide (st.spOffset % 16 = 0) = true := by rw [← intEqFast_eq_decide]; exact hMod
      cases remOps with
      | nil => simp [hMod] at hChk
      | cons op0 rest =>
          simp only [hMod] at hChk
          cases insn with
          | ldr w sz signed rt addr =>
              cases addr with
              | Offset base imm | UnscaledOffset base imm =>
                  cases base with
                  | gpr _ | xzr => simp at hChk
                  | sp =>
                      dsimp only at hChk
                      cases hOp0 : arm64OpEq op0 (.pure (.allocaAddr 0 (st.spOffset + imm.toInt - localBaseOff)) []) with
                      | false => rw [hOp0] at hChk; cases hChk
                      | true =>
                          rw [hOp0] at hChk; dsimp only at hChk
                          have hEq0 := (arm64OpEq_iff _ _).mp hOp0; subst hEq0
                          let expected : List Op := .load (arm64MemWidthToMemW sz) 0 :: loadExtOps w sz signed
                          cases hS : stripPrefixOps? rest expected with
                          | none => rw [hS] at hChk; cases hChk
                          | some tail =>
                              rw [hS] at hChk; dsimp only at hChk
                              cases hG : checkGprWriteUpdateFast cc fst rt (fst.flm.shift (2 + (loadExtOps w sz signed).length)) 0 with
                              | none => rw [hG] at hChk; cases hChk
                              | some fm' =>
                                  rw [hG] at hChk; simp only [Option.some.injEq, Prod.mk.injEq] at hChk
                                  rcases hChk with ⟨rfl, rfl⟩
                                  obtain ⟨lm', hGRef, hFm'⟩ := checkGprWriteUpdateFast_rel cc rt 0 hRel (FastLocMap.rel_shift hLocRel _) hG
                                  refine ⟨_ :: expected, { st with locMap := lm' },
                                    by rw [(stripPrefixOps?_some_iff _ _ _).mp hS]; rfl,
                                    fastStepState_rel_update_flm_sp hRel hFm', ?_⟩
                                  unfold checkSpAllocaMemInsn
                                  simp only [hModDec, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                    expected, List.singleton_append, (arm64OpEq_iff _ _).mpr rfl,
                                    (arm64OpsEq_iff _ _).mpr rfl, Bool.and_self, hGRef]
              | _ => simp at hChk
          | str sz rt addr =>
              cases addr with
              | Offset base imm | UnscaledOffset base imm =>
                  cases base with
                  | gpr _ | xzr => simp at hChk
                  | sp =>
                      dsimp only at hChk
                      cases hOp0 : arm64OpEq op0 (.pure (.allocaAddr 0 (st.spOffset + imm.toInt - localBaseOff)) []) with
                      | false => rw [hOp0] at hChk; cases hChk
                      | true =>
                          rw [hOp0] at hChk; dsimp only at hChk
                          have hEq0 := (arm64OpEq_iff _ _).mp hOp0; subst hEq0
                          rw [lookupRegOpsFast_eq (FastLocMap.rel_shift hLocRel 1) rt] at hChk
                          cases hV : lookupRegOps (LocMap.shift st.locMap 1) rt with
                          | none => rw [hV] at hChk; cases hChk
                          | some vp =>
                              rcases vp with ⟨vOps, kv, vVar⟩; rw [hV] at hChk; dsimp only at hChk
                              let ti := strTruncInfo sz 0 vVar kv
                              let expected : List Op := vOps ++ ti.1 ++ [.store (arm64MemWidthToMemW sz) ti.2.2.2 ti.2.2.1]
                              cases hS : stripPrefixOps? rest expected with
                              | none => rw [hS] at hChk; cases hChk
                              | some tail =>
                                  rw [hS] at hChk; simp only [Option.some.injEq, Prod.mk.injEq] at hChk
                                  rcases hChk with ⟨rfl, rfl⟩
                                  refine ⟨_ :: expected, { st with locMap := LocMap.shift st.locMap (1 + kv + ti.2.1) },
                                    by rw [(stripPrefixOps?_some_iff _ _ _).mp hS]; rfl,
                                    fastStepState_rel_update_flm_sp hRel (FastLocMap.rel_shift hLocRel _), ?_⟩
                                  unfold checkSpAllocaMemInsn
                                  simp only [hModDec, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                    expected, ti, (arm64OpEq_iff _ _).mpr rfl, hV, (arm64OpsEq_iff _ _).mpr rfl]
              | PostIndex base imm =>
                  cases base with
                  | gpr _ | xzr => simp at hChk
                  | sp =>
                      cases hM : maskHasGprIdx fst.inRegMask 31 with
                      | true => rw [hM] at hChk; cases hChk
                      | false =>
                          rw [hM] at hChk; dsimp only at hChk
                          have hNotIn : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp = false := by
                            rw [← maskHasInReg_savedInRegMask, ← hRel.2.2.2.1, ← maskHasGprIdx_eq_sp]; exact hM
                          cases hOp0 : arm64OpEq op0 (.pure (.allocaAddr 0 (st.spOffset - localBaseOff)) []) with
                          | false => rw [hOp0] at hChk; cases hChk
                          | true =>
                              rw [hOp0] at hChk; dsimp only at hChk
                              have hEq0 := (arm64OpEq_iff _ _).mp hOp0; subst hEq0
                              rw [lookupRegOpsFast_eq (FastLocMap.rel_shift hLocRel 1) rt] at hChk
                              cases hV : lookupRegOps (LocMap.shift st.locMap 1) rt with
                              | none => rw [hV] at hChk; cases hChk
                              | some vp =>
                                  rcases vp with ⟨vOps, kv, vVar⟩; rw [hV] at hChk; dsimp only at hChk
                                  let ti := strTruncInfo sz 0 vVar kv
                                  let expected : List Op := vOps ++ ti.1 ++ [.store (arm64MemWidthToMemW sz) ti.2.2.2 ti.2.2.1]
                                  cases hS : stripPrefixOps? rest expected with
                                  | none => rw [hS] at hChk; cases hChk
                                  | some tail =>
                                      rw [hS] at hChk; simp only [Option.some.injEq, Prod.mk.injEq] at hChk
                                      rcases hChk with ⟨rfl, rfl⟩
                                      refine ⟨_ :: expected, { st with
                                          locMap := @LocMap.kill Arm64Loc arm64LocDecEq (LocMap.shift st.locMap (1 + kv + ti.2.1)) .sp
                                          spOffset := st.spOffset + imm.toInt },
                                        by rw [(stripPrefixOps?_some_iff _ _ _).mp hS]; rfl, ?_, ?_⟩
                                      · exact fastStepState_rel_update hRel (FastLocMap.rel_kill (FastLocMap.rel_shift hLocRel _) .sp)
                                      · unfold checkSpAllocaMemInsn
                                        simp only [hModDec, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hNotIn,
                                          expected, ti, (arm64OpEq_iff _ _).mpr rfl, hV, (arm64OpsEq_iff _ _).mpr rfl]
              | _ => simp at hChk
          | ldp w signed rt1 rt2 addr =>
              cases addr with
              | Offset base imm | UnscaledOffset base imm =>
                  cases base with
                  | gpr _ | xzr => cases w <;> try cases signed <;> simp at hChk
                  | sp =>
                      cases w with
                      | W32 =>
                          dsimp only at hChk
                          cases hOp0 : arm64OpEq op0 (.pure (.allocaAddr 0 (st.spOffset + imm.toInt - localBaseOff)) []) with
                          | false => rw [hOp0] at hChk; cases hChk
                          | true =>
                              rw [hOp0] at hChk; dsimp only at hChk
                              have hEq0 := (arm64OpEq_iff _ _).mp hOp0; subst hEq0
                              let expectedI : List Op :=
                                [ .load .w32 0, .pure (.zext .w32 .w64) [0], .pure (.const .w64 4#64) [],
                                  .pure (.bin .add .w64) [3, 0], .load .w32 0, .pure (.zext .w32 .w64) [0] ]
                              let ext := ldp32ExtOps signed rt1 rt2
                              let expectedT : List Op :=
                                [ .load .w32 0, .pure (.const .w64 4#64) [],
                                  .pure (.bin .add .w64) [2, 0], .load .w32 0 ] ++ ext.1
                              have hTrailing : (match stripPrefixOps? rest expectedT with
                                | none => none
                                | some opsRest =>
                                    match checkGprWriteUpdateFast cc fst rt1 (fst.flm.shift (5 + ext.2.1)) ext.2.2.1 with
                                    | none => none
                                    | some fm1 =>
                                        match checkGprWriteUpdateFast cc fst rt2 fm1 ext.2.2.2 with
                                        | none => none
                                        | some fm2 => some ({ fst with flm := fm2, spOffset := st.spOffset }, opsRest)) =
                                some (fst', opsRest) →
                                ∃ ops1 st', .pure (.allocaAddr 0 (st.spOffset + imm.toInt - localBaseOff)) [] :: rest =
                                  ops1 ++ opsRest ∧ FastStepState.Rel fst' st' ∧
                                  ∀ a, (a = .Offset .sp imm ∨ a = .UnscaledOffset .sp imm) →
                                    checkSpAllocaMemInsn cc localBaseOff (.ldp .W32 signed rt1 rt2 a) st ops1 = some st' := by
                                intro hT
                                cases hS : stripPrefixOps? rest expectedT with
                                | none => rw [hS] at hT; cases hT
                                | some tail =>
                                    rw [hS] at hT; dsimp only at hT
                                    cases hG1 : checkGprWriteUpdateFast cc fst rt1 (fst.flm.shift (5 + ext.2.1)) ext.2.2.1 with
                                    | none => rw [hG1] at hT; cases hT
                                    | some fm1 =>
                                        rw [hG1] at hT; dsimp only at hT
                                        cases hG2 : checkGprWriteUpdateFast cc fst rt2 fm1 ext.2.2.2 with
                                        | none => rw [hG2] at hT; cases hT
                                        | some fm2 =>
                                            rw [hG2] at hT; simp only [Option.some.injEq, Prod.mk.injEq] at hT
                                            rcases hT with ⟨rfl, rfl⟩
                                            obtain ⟨lm1, hG1R, hF1⟩ := checkGprWriteUpdateFast_rel cc rt1 _ hRel (FastLocMap.rel_shift hLocRel _) hG1
                                            obtain ⟨lm2, hG2R, hF2⟩ := checkGprWriteUpdateFast_rel cc rt2 _ hRel hF1 hG2
                                            have hNeIT : arm64OpsEq expectedT expectedI = false := by
                                              simp [expectedT, expectedI, arm64OpsEq, arm64OpEq, arm64CorePureOpEq]
                                            refine ⟨_ :: expectedT, { st with locMap := lm2 },
                                              by rw [(stripPrefixOps?_some_iff _ _ _).mp hS]; rfl,
                                              fastStepState_rel_update_flm_sp hRel hF2, ?_⟩
                                            intro a ha
                                            rcases ha with rfl | rfl <;> (
                                              unfold checkSpAllocaMemInsn
                                              simp only [hModDec, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                                (arm64OpEq_iff _ _).mpr rfl]
                                              rw [show arm64OpsEq expectedT expectedI = false from hNeIT]
                                              simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                                                expectedT, ext, (arm64OpsEq_iff _ _).mpr rfl, hG1R, hG2R])
                              cases signed with
                              | true =>
                                  simp only [ldp32ExtOpsFast_eq] at hChk
                                  rcases hTrailing hChk with ⟨ops1, st', h1, h2, h3⟩
                                  exact ⟨ops1, st', h1, h2, h3 _ (by first | exact Or.inl rfl | exact Or.inr rfl)⟩
                              | false =>
                                  dsimp only at hChk
                                  cases hS : stripPrefixOps? rest expectedI with
                                  | none =>
                                      rw [hS] at hChk; simp only [ldp32ExtOpsFast_eq] at hChk
                                      rcases hTrailing hChk with ⟨ops1, st', h1, h2, h3⟩
                                      exact ⟨ops1, st', h1, h2, h3 _ (by first | exact Or.inl rfl | exact Or.inr rfl)⟩
                                  | some tail =>
                                      rw [hS] at hChk; dsimp only at hChk
                                      cases hG1 : checkGprWriteUpdateFast cc fst rt1 (fst.flm.shift 7) 4 with
                                      | none =>
                                          rw [hG1] at hChk; simp only [ldp32ExtOpsFast_eq] at hChk
                                          rcases hTrailing hChk with ⟨ops1, st', h1, h2, h3⟩
                                          exact ⟨ops1, st', h1, h2, h3 _ (by first | exact Or.inl rfl | exact Or.inr rfl)⟩
                                      | some fm1 =>
                                          rw [hG1] at hChk; dsimp only at hChk
                                          cases hG2 : checkGprWriteUpdateFast cc fst rt2 fm1 0 with
                                          | none =>
                                              rw [hG2] at hChk; simp only [ldp32ExtOpsFast_eq] at hChk
                                              rcases hTrailing hChk with ⟨ops1, st', h1, h2, h3⟩
                                              exact ⟨ops1, st', h1, h2, h3 _ (by first | exact Or.inl rfl | exact Or.inr rfl)⟩
                                          | some fm2 =>
                                              rw [hG2] at hChk; simp only [Option.some.injEq, Prod.mk.injEq] at hChk
                                              rcases hChk with ⟨rfl, rfl⟩
                                              obtain ⟨lm1, hG1R, hF1⟩ := checkGprWriteUpdateFast_rel cc rt1 4 hRel (FastLocMap.rel_shift hLocRel 7) hG1
                                              obtain ⟨lm2, hG2R, hF2⟩ := checkGprWriteUpdateFast_rel cc rt2 0 hRel hF1 hG2
                                              refine ⟨_ :: expectedI, { st with locMap := lm2 },
                                                by rw [(stripPrefixOps?_some_iff _ _ _).mp hS]; rfl,
                                                fastStepState_rel_update_flm_sp hRel hF2, ?_⟩
                                              unfold checkSpAllocaMemInsn
                                              simp only [hModDec, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                                (arm64OpEq_iff _ _).mpr rfl, Bool.not_false, Bool.true_and,
                                                expectedI, (arm64OpsEq_iff _ _).mpr rfl, hG1R, hG2R]
                      | W64 =>
                          cases signed with
                          | true => simp at hChk
                          | false =>
                              dsimp only at hChk
                              cases hOp0 : arm64OpEq op0 (.pure (.allocaAddr 0 (st.spOffset + imm.toInt - localBaseOff)) []) with
                              | false => rw [hOp0] at hChk; cases hChk
                              | true =>
                                  rw [hOp0] at hChk; dsimp only at hChk
                                  have hEq0 := (arm64OpEq_iff _ _).mp hOp0; subst hEq0
                                  let expected : List Op :=
                                    [ .load .w64 0, .pure (.const .w64 8#64) [], .pure (.bin .add .w64) [2, 0], .load .w64 0 ]
                                  cases hS : stripPrefixOps? rest expected with
                                  | none => rw [hS] at hChk; cases hChk
                                  | some tail =>
                                      rw [hS] at hChk; dsimp only at hChk
                                      cases hG1 : checkGprWriteUpdateFast cc fst rt1 (fst.flm.shift 5) 3 with
                                      | none => rw [hG1] at hChk; cases hChk
                                      | some fm1 =>
                                          rw [hG1] at hChk; dsimp only at hChk
                                          cases hG2 : checkGprWriteUpdateFast cc fst rt2 fm1 0 with
                                          | none => rw [hG2] at hChk; cases hChk
                                          | some fm2 =>
                                              rw [hG2] at hChk; simp only [Option.some.injEq, Prod.mk.injEq] at hChk
                                              rcases hChk with ⟨rfl, rfl⟩
                                              obtain ⟨lm1, hG1R, hF1⟩ := checkGprWriteUpdateFast_rel cc rt1 3 hRel (FastLocMap.rel_shift hLocRel 5) hG1
                                              obtain ⟨lm2, hG2R, hF2⟩ := checkGprWriteUpdateFast_rel cc rt2 0 hRel hF1 hG2
                                              refine ⟨_ :: expected, { st with locMap := lm2 },
                                                by rw [(stripPrefixOps?_some_iff _ _ _).mp hS]; rfl,
                                                fastStepState_rel_update_flm_sp hRel hF2, ?_⟩
                                              unfold checkSpAllocaMemInsn
                                              simp only [hModDec, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                                expected, (arm64OpEq_iff _ _).mpr rfl, (arm64OpsEq_iff _ _).mpr rfl,
                                                Bool.true_and, hG1R, hG2R]
              | _ => cases w <;> try cases signed <;> simp at hChk
          | stp w rt1 rt2 addr =>
              cases addr with
              | Offset base imm | UnscaledOffset base imm =>
                  cases base with
                  | gpr _ | xzr => cases w <;> simp at hChk
                  | sp =>
                      cases w with
                      | W64 =>
                          dsimp only at hChk
                          cases hOp0 : arm64OpEq op0 (.pure (.allocaAddr 0 (st.spOffset + imm.toInt - localBaseOff)) []) with
                          | false => rw [hOp0] at hChk; cases hChk
                          | true =>
                              rw [hOp0] at hChk; dsimp only at hChk
                              have hEq0 := (arm64OpEq_iff _ _).mp hOp0; subst hEq0
                              rw [lookupRegOpsFast_eq (FastLocMap.rel_shift hLocRel 1) rt1] at hChk
                              cases hV1 : lookupRegOps (LocMap.shift st.locMap 1) rt1 with
                              | none => rw [hV1] at hChk; cases hChk
                              | some vp1 =>
                                  rcases vp1 with ⟨v1Ops, k1, v1Var⟩; rw [hV1] at hChk; dsimp only at hChk
                                  rw [lookupRegOpsFast_eq (FastLocMap.rel_shift hLocRel (1 + k1)) rt2] at hChk
                                  cases hV2 : lookupRegOps (LocMap.shift st.locMap (1 + k1)) rt2 with
                                  | none => rw [hV2] at hChk; cases hChk
                                  | some vp2 =>
                                      rcases vp2 with ⟨v2Ops, k2, v2Var⟩; rw [hV2] at hChk; dsimp only at hChk
                                      let ea1 := k1 + k2
                                      let expected : List Op := v1Ops ++ v2Ops ++
                                        [ .store .w64 ea1 (v1Var + k2), .pure (.const .w64 8#64) [],
                                          .pure (.bin .add .w64) [ea1 + 1, 0], .store .w64 0 (v2Var + 2) ]
                                      cases hS : stripPrefixOps? rest expected with
                                      | none => rw [hS] at hChk; cases hChk
                                      | some tail =>
                                          rw [hS] at hChk; simp only [Option.some.injEq, Prod.mk.injEq] at hChk
                                          rcases hChk with ⟨rfl, rfl⟩
                                          refine ⟨_ :: expected, { st with locMap := LocMap.shift st.locMap (1 + k1 + k2 + 2) },
                                            by rw [(stripPrefixOps?_some_iff _ _ _).mp hS]; rfl,
                                            fastStepState_rel_update_flm_sp hRel (FastLocMap.rel_shift hLocRel _), ?_⟩
                                          unfold checkSpAllocaMemInsn
                                          simp only [hModDec, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                            expected, ea1, (arm64OpEq_iff _ _).mpr rfl, hV1, hV2, (arm64OpsEq_iff _ _).mpr rfl]
                      | W32 =>
                          dsimp only at hChk
                          cases hOp0 : arm64OpEq op0 (.pure (.allocaAddr 0 (st.spOffset + imm.toInt - localBaseOff)) []) with
                          | false => rw [hOp0] at hChk; cases hChk
                          | true =>
                              rw [hOp0] at hChk; dsimp only at hChk
                              have hEq0 := (arm64OpEq_iff _ _).mp hOp0; subst hEq0
                              rw [lookupReg32OpFast_eq (FastLocMap.rel_shift hLocRel 1) rt1,
                                  lookupReg32OpFast_eq (FastLocMap.rel_shift hLocRel 2) rt2] at hChk
                              have hFallback : (match lookupRegOpsFast (fst.flm.shift 1) rt1 with
                                | none => none
                                | some (v1Ops, k1, v1Var) =>
                                    match lookupRegOpsFast (fst.flm.shift (1 + k1)) rt2 with
                                    | none => none
                                    | some (v2Ops, k2, v2Var) =>
                                        let ea1 := k1 + k2
                                        let expectedF : List Op := v1Ops ++ v2Ops ++
                                          [ .pure (.trunc .w64 .w32) [v1Var + k2], .store .w32 (ea1 + 1) 0,
                                            .pure (.const .w64 4#64) [], .pure (.bin .add .w64) [ea1 + 2, 0],
                                            .pure (.trunc .w64 .w32) [v2Var + 3], .store .w32 1 0 ]
                                        match stripPrefixOps? rest expectedF with
                                        | none => none
                                        | some opsRest => some ({ fst with flm := fst.flm.shift (1 + k1 + k2 + 4), spOffset := st.spOffset }, opsRest)) =
                                some (fst', opsRest) →
                                ∃ ops1 st', .pure (.allocaAddr 0 (st.spOffset + imm.toInt - localBaseOff)) [] :: rest =
                                  ops1 ++ opsRest ∧ FastStepState.Rel fst' st' ∧
                                  ∀ a, (a = .Offset .sp imm ∨ a = .UnscaledOffset .sp imm) →
                                    checkSpAllocaMemInsn cc localBaseOff (.stp .W32 rt1 rt2 a) st ops1 = some st' := by
                                intro hF
                                rw [lookupRegOpsFast_eq (FastLocMap.rel_shift hLocRel 1) rt1] at hF
                                cases hV1 : lookupRegOps (LocMap.shift st.locMap 1) rt1 with
                                | none => rw [hV1] at hF; cases hF
                                | some vp1 =>
                                    rcases vp1 with ⟨v1Ops, k1, v1Var⟩; rw [hV1] at hF; dsimp only at hF
                                    rw [lookupRegOpsFast_eq (FastLocMap.rel_shift hLocRel (1 + k1)) rt2] at hF
                                    cases hV2 : lookupRegOps (LocMap.shift st.locMap (1 + k1)) rt2 with
                                    | none => rw [hV2] at hF; cases hF
                                    | some vp2 =>
                                        rcases vp2 with ⟨v2Ops, k2, v2Var⟩; rw [hV2] at hF; dsimp only at hF
                                        let ea1 := k1 + k2
                                        let expectedF : List Op := v1Ops ++ v2Ops ++
                                          [ .pure (.trunc .w64 .w32) [v1Var + k2], .store .w32 (ea1 + 1) 0,
                                            .pure (.const .w64 4#64) [], .pure (.bin .add .w64) [ea1 + 2, 0],
                                            .pure (.trunc .w64 .w32) [v2Var + 3], .store .w32 1 0 ]
                                        cases hS : stripPrefixOps? rest expectedF with
                                        | none => rw [hS] at hF; cases hF
                                        | some tail =>
                                            rw [hS] at hF; simp only [Option.some.injEq, Prod.mk.injEq] at hF
                                            rcases hF with ⟨rfl, rfl⟩
                                            refine ⟨_ :: expectedF, { st with locMap := LocMap.shift st.locMap (1 + k1 + k2 + 4) },
                                              by rw [(stripPrefixOps?_some_iff _ _ _).mp hS]; rfl,
                                              fastStepState_rel_update_flm_sp hRel (FastLocMap.rel_shift hLocRel _), ?_⟩
                                            intro a ha
                                            rcases ha with rfl | rfl <;> (
                                              unfold checkSpAllocaMemInsn
                                              simp only [hModDec, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                                (arm64OpEq_iff _ _).mpr rfl]
                                              cases h31 : lookupReg32Op (LocMap.shift st.locMap 1) rt1 with
                                              | none =>
                                                  simp only [hV1, hV2, expectedF, ea1, (arm64OpsEq_iff _ _).mpr rfl, ↓reduceIte]
                                              | some v1Op =>
                                                  cases h32 : lookupReg32Op (LocMap.shift st.locMap 2) rt2 with
                                                  | none =>
                                                      simp only [hV1, hV2, expectedF, ea1, (arm64OpsEq_iff _ _).mpr rfl, ↓reduceIte]
                                                  | some v2Op =>
                                                      have hNeC : arm64OpsEq expectedF [v1Op, v2Op, .store .w32 2 1,
                                                          .pure (.const .w64 4#64) [], .pure (.bin .add .w64) [3, 0],
                                                          .store .w32 0 2] = false := by
                                                        cases hEqC : arm64OpsEq expectedF [v1Op, v2Op, .store .w32 2 1,
                                                            .pure (.const .w64 4#64) [], .pure (.bin .add .w64) [3, 0],
                                                            .store .w32 0 2] with
                                                        | false => rfl
                                                        | true =>
                                                            rw [arm64OpsEq_iff] at hEqC
                                                            rcases lookupReg32Op_shape h31 with rfl | ⟨_, rfl⟩ <;>
                                                              rcases lookupReg32Op_shape h32 with rfl | ⟨_, rfl⟩ <;>
                                                              rcases lookupRegOps_shape hV1 with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;>
                                                              rcases lookupRegOps_shape hV2 with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;>
                                                              simp [expectedF, h1, h2] at hEqC
                                                      simp only [hNeC, Bool.false_eq_true, ↓reduceIte,
                                                        hV1, hV2, expectedF, ea1, (arm64OpsEq_iff _ _).mpr rfl])
                              cases h31 : lookupReg32Op (LocMap.shift st.locMap 1) rt1 with
                              | none =>
                                  rw [h31] at hChk
                                  rcases hFallback hChk with ⟨ops1, st', h1, h2, h3⟩
                                  exact ⟨ops1, st', h1, h2, h3 _ (by first | exact Or.inl rfl | exact Or.inr rfl)⟩
                              | some v1Op =>
                                  rw [h31] at hChk
                                  cases h32 : lookupReg32Op (LocMap.shift st.locMap 2) rt2 with
                                  | none =>
                                      rw [h32] at hChk
                                      rcases hFallback hChk with ⟨ops1, st', h1, h2, h3⟩
                                      exact ⟨ops1, st', h1, h2, h3 _ (by first | exact Or.inl rfl | exact Or.inr rfl)⟩
                                  | some v2Op =>
                                      rw [h32] at hChk; dsimp only at hChk
                                      let expectedC : List Op :=
                                        [ v1Op, v2Op, .store .w32 2 1, .pure (.const .w64 4#64) [],
                                          .pure (.bin .add .w64) [3, 0], .store .w32 0 2 ]
                                      cases hS : stripPrefixOps? rest expectedC with
                                      | none =>
                                          rw [hS] at hChk
                                          rcases hFallback hChk with ⟨ops1, st', h1, h2, h3⟩
                                          exact ⟨ops1, st', h1, h2, h3 _ (by first | exact Or.inl rfl | exact Or.inr rfl)⟩
                                      | some tail =>
                                          rw [hS] at hChk; simp only [Option.some.injEq, Prod.mk.injEq] at hChk
                                          rcases hChk with ⟨rfl, rfl⟩
                                          refine ⟨_ :: expectedC, { st with locMap := LocMap.shift st.locMap 5 },
                                            by rw [(stripPrefixOps?_some_iff _ _ _).mp hS]; rfl,
                                            fastStepState_rel_update_flm_sp hRel (FastLocMap.rel_shift hLocRel 5), ?_⟩
                                          unfold checkSpAllocaMemInsn
                                          simp only [hModDec, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                            (arm64OpEq_iff _ _).mpr rfl, h31, h32, expectedC,
                                            (arm64OpsEq_iff _ _).mpr rfl]
              | _ => cases w <;> simp at hChk
          | ldrSimd sz vt addr =>
              cases addr with
              | Offset base imm | UnscaledOffset base imm =>
                  cases base with
                  | gpr _ | xzr => simp at hChk
                  | sp =>
                      dsimp only at hChk
                      cases hCond : (arm64OpEq op0 (.pure (.allocaAddr 0 (st.spOffset + imm.toInt - localBaseOff)) []) &&
                          canWriteVRegIdxFast fst vt.toNat) with
                      | false => rw [hCond] at hChk; cases hChk
                      | true =>
                          rw [hCond] at hChk; dsimp only at hChk
                          simp only [Bool.and_eq_true, arm64OpEq_iff] at hCond
                          rcases hCond with ⟨rfl, hCanV⟩
                          let nFin : Fin 32 := ⟨vt.toNat, vt.isLt⟩
                          have hCanRef : (!@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap (Arm64Loc.ofVReg vt) &&
                              @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [Arm64Loc.ofVReg vt]) = true := by
                            rw [ofVReg_eq, ← canWriteVRegIdxFast_eq cc hRel nFin]; exact hCanV
                          cases hRid : spAllocaV128FromRawId? sz with
                          | none =>
                              rw [hRid] at hChk; dsimp only at hChk
                              cases hS : stripPrefixOps? rest [.load .w128 0] with
                              | none => rw [hS] at hChk; cases hChk
                              | some tail =>
                                  rw [hS] at hChk; simp only [Option.some.injEq, Prod.mk.injEq] at hChk
                                  rcases hChk with ⟨rfl, rfl⟩
                                  have hFm' : FastLocMap.Rel ((fst.flm.shift 2).setVRegIdx vt.toNat 0)
                                      (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 2) (Arm64Loc.ofVReg vt) 0) := by
                                    rw [ofVReg_eq]; change FastLocMap.Rel ((fst.flm.shift 2).setVRegIdx nFin.val 0) _
                                    rw [FastLocMap.setVRegIdx_eq]; exact FastLocMap.rel_set (FastLocMap.rel_shift hLocRel 2) (.v nFin) 0
                                  refine ⟨[_, .load .w128 0], _, by rw [(stripPrefixOps?_some_iff _ _ _).mp hS]; rfl,
                                    fastStepState_rel_update_flm_sp hRel hFm', ?_⟩
                                  unfold checkSpAllocaMemInsn
                                  simp only [hModDec, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                    (arm64OpEq_iff _ _).mpr rfl, Bool.true_and, hCanRef,
                                    hRid, (arm64OpsEq_iff _ _).mpr rfl]
                          | some rid =>
                              rw [hRid] at hChk; dsimp only at hChk
                              cases hS : stripPrefixOps? rest [.load (spAllocaSimdMemW sz) 0, .isaRaw rid [0]] with
                              | none => rw [hS] at hChk; cases hChk
                              | some tail =>
                                  rw [hS] at hChk; simp only [Option.some.injEq, Prod.mk.injEq] at hChk
                                  rcases hChk with ⟨rfl, rfl⟩
                                  have hFm' : FastLocMap.Rel ((fst.flm.shift 3).setVRegIdx vt.toNat 0)
                                      (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 3) (Arm64Loc.ofVReg vt) 0) := by
                                    rw [ofVReg_eq]; change FastLocMap.Rel ((fst.flm.shift 3).setVRegIdx nFin.val 0) _
                                    rw [FastLocMap.setVRegIdx_eq]; exact FastLocMap.rel_set (FastLocMap.rel_shift hLocRel 3) (.v nFin) 0
                                  refine ⟨[_, .load (spAllocaSimdMemW sz) 0, .isaRaw rid [0]], _,
                                    by rw [(stripPrefixOps?_some_iff _ _ _).mp hS]; rfl,
                                    fastStepState_rel_update_flm_sp hRel hFm', ?_⟩
                                  unfold checkSpAllocaMemInsn
                                  simp only [hModDec, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                    (arm64OpEq_iff _ _).mpr rfl, Bool.true_and, hCanRef,
                                    hRid, (arm64OpsEq_iff _ _).mpr rfl]
              | _ => simp at hChk
          | strSimd sz vt addr =>
              cases addr with
              | Offset base imm | UnscaledOffset base imm =>
                  cases base with
                  | gpr _ | xzr => simp at hChk
                  | sp =>
                      dsimp only at hChk
                      cases hOp0 : arm64OpEq op0 (.pure (.allocaAddr 0 (st.spOffset + imm.toInt - localBaseOff)) []) with
                      | false => rw [hOp0] at hChk; cases hChk
                      | true =>
                          rw [hOp0] at hChk; dsimp only at hChk
                          have hEq0 := (arm64OpEq_iff _ _).mp hOp0; subst hEq0
                          rw [lookupVRegIdx_shift_eq hLocRel 1 vt] at hChk
                          cases hV : @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) (Arm64Loc.ofVReg vt) with
                          | none => rw [hV] at hChk; cases hChk
                          | some vVar =>
                              rw [hV] at hChk; dsimp only at hChk
                              cases hRid : spAllocaV128ToRawId? sz with
                              | none =>
                                  rw [hRid] at hChk; dsimp only at hChk
                                  cases hS : stripPrefixOps? rest [.store .w128 0 vVar] with
                                  | none => rw [hS] at hChk; cases hChk
                                  | some tail =>
                                      rw [hS] at hChk; simp only [Option.some.injEq, Prod.mk.injEq] at hChk
                                      rcases hChk with ⟨rfl, rfl⟩
                                      refine ⟨[_, .store .w128 0 vVar], { st with locMap := LocMap.shift st.locMap 1 },
                                        by rw [(stripPrefixOps?_some_iff _ _ _).mp hS]; rfl,
                                        fastStepState_rel_update_flm_sp hRel (FastLocMap.rel_shift hLocRel 1), ?_⟩
                                      unfold checkSpAllocaMemInsn
                                      simp only [hModDec, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                        (arm64OpEq_iff _ _).mpr rfl, hV, hRid, (arm64OpsEq_iff _ _).mpr rfl]
                              | some rid =>
                                  rw [hRid] at hChk; dsimp only at hChk
                                  cases hS : stripPrefixOps? rest [.isaRaw rid [vVar], .store (spAllocaSimdMemW sz) 1 0] with
                                  | none => rw [hS] at hChk; cases hChk
                                  | some tail =>
                                      rw [hS] at hChk; simp only [Option.some.injEq, Prod.mk.injEq] at hChk
                                      rcases hChk with ⟨rfl, rfl⟩
                                      refine ⟨[_, .isaRaw rid [vVar], .store (spAllocaSimdMemW sz) 1 0],
                                        { st with locMap := LocMap.shift st.locMap 2 },
                                        by rw [(stripPrefixOps?_some_iff _ _ _).mp hS]; rfl,
                                        fastStepState_rel_update_flm_sp hRel (FastLocMap.rel_shift hLocRel 2), ?_⟩
                                      unfold checkSpAllocaMemInsn
                                      simp only [hModDec, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                        (arm64OpEq_iff _ _).mpr rfl, hV, hRid, (arm64OpsEq_iff _ _).mpr rfl]
              | _ => simp at hChk
          | ldpSimd sz vt1 vt2 addr =>
              cases addr with
              | Offset base imm | UnscaledOffset base imm =>
                  cases base with
                  | gpr _ | xzr => simp at hChk
                  | sp =>
                      dsimp only at hChk
                      cases hCond : (arm64OpEq op0 (.pure (.allocaAddr 0 (st.spOffset + imm.toInt - localBaseOff)) []) &&
                          canWriteVRegIdxFast fst vt1.toNat && canWriteVRegIdxFast fst vt2.toNat) with
                      | false => rw [hCond] at hChk; cases hChk
                      | true =>
                          rw [hCond] at hChk; dsimp only at hChk
                          simp only [Bool.and_eq_true, arm64OpEq_iff] at hCond
                          rcases hCond with ⟨⟨rfl, hCan1⟩, hCan2⟩
                          let n1 : Fin 32 := ⟨vt1.toNat, vt1.isLt⟩; let n2 : Fin 32 := ⟨vt2.toNat, vt2.isLt⟩
                          have hAllCan : (!@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap (Arm64Loc.ofVReg vt1) &&
                              @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [Arm64Loc.ofVReg vt1] &&
                              !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap (Arm64Loc.ofVReg vt2) &&
                              @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [Arm64Loc.ofVReg vt2]) = true := by
                            have h1 : (!@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap (Arm64Loc.ofVReg vt1) &&
                                @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [Arm64Loc.ofVReg vt1]) = true := by
                              rw [ofVReg_eq, ← canWriteVRegIdxFast_eq cc hRel n1]; exact hCan1
                            have h2 : (!@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap (Arm64Loc.ofVReg vt2) &&
                                @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [Arm64Loc.ofVReg vt2]) = true := by
                              rw [ofVReg_eq, ← canWriteVRegIdxFast_eq cc hRel n2]; exact hCan2
                            simp only [Bool.and_eq_true] at h1 h2 ⊢; exact ⟨⟨⟨h1.1, h1.2⟩, h2.1⟩, h2.2⟩
                          cases hRid : spAllocaV128FromRawId? sz with
                          | none =>
                              rw [hRid] at hChk; dsimp only at hChk
                              let expected : List Op :=
                                [ .load .w128 0, .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [2, 0], .load .w128 0 ]
                              cases hS : stripPrefixOps? rest expected with
                              | none => rw [hS] at hChk; cases hChk
                              | some tail =>
                                  rw [hS] at hChk; simp only [Option.some.injEq, Prod.mk.injEq] at hChk
                                  rcases hChk with ⟨rfl, rfl⟩
                                  have hFm1 : FastLocMap.Rel ((fst.flm.shift 5).setVRegIdx vt1.toNat 3)
                                      (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 5) (Arm64Loc.ofVReg vt1) 3) := by
                                    rw [ofVReg_eq]; change FastLocMap.Rel ((fst.flm.shift 5).setVRegIdx n1.val 3) _
                                    rw [FastLocMap.setVRegIdx_eq]; exact FastLocMap.rel_set (FastLocMap.rel_shift hLocRel 5) (.v n1) 3
                                  have hFm2 : FastLocMap.Rel (((fst.flm.shift 5).setVRegIdx vt1.toNat 3).setVRegIdx vt2.toNat 0)
                                      (@LocMap.set Arm64Loc arm64LocDecEq (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 5) (Arm64Loc.ofVReg vt1) 3) (Arm64Loc.ofVReg vt2) 0) := by
                                    rw [ofVReg_eq]; change FastLocMap.Rel (((fst.flm.shift 5).setVRegIdx vt1.toNat 3).setVRegIdx n2.val 0) _
                                    rw [FastLocMap.setVRegIdx_eq]; exact FastLocMap.rel_set hFm1 (.v n2) 0
                                  refine ⟨_ :: expected, _, by rw [(stripPrefixOps?_some_iff _ _ _).mp hS]; rfl,
                                    fastStepState_rel_update_flm_sp hRel hFm2, ?_⟩
                                  unfold checkSpAllocaMemInsn
                                  simp only [hModDec, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                    expected, (arm64OpEq_iff _ _).mpr rfl, Bool.true_and, hAllCan, hRid, (arm64OpsEq_iff _ _).mpr rfl]
                          | some rid =>
                              rw [hRid] at hChk; dsimp only at hChk
                              let expected : List Op :=
                                [ .load (spAllocaSimdMemW sz) 0, .isaRaw rid [0],
                                  .pure (.const .w64 (BitVec.ofNat 64 sz.bytes)) [], .pure (.bin .add .w64) [3, 0],
                                  .load (spAllocaSimdMemW sz) 0, .isaRaw rid [0] ]
                              cases hS : stripPrefixOps? rest expected with
                              | none => rw [hS] at hChk; cases hChk
                              | some tail =>
                                  rw [hS] at hChk; simp only [Option.some.injEq, Prod.mk.injEq] at hChk
                                  rcases hChk with ⟨rfl, rfl⟩
                                  have hFm1 : FastLocMap.Rel ((fst.flm.shift 7).setVRegIdx vt1.toNat 4)
                                      (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 7) (Arm64Loc.ofVReg vt1) 4) := by
                                    rw [ofVReg_eq]; change FastLocMap.Rel ((fst.flm.shift 7).setVRegIdx n1.val 4) _
                                    rw [FastLocMap.setVRegIdx_eq]; exact FastLocMap.rel_set (FastLocMap.rel_shift hLocRel 7) (.v n1) 4
                                  have hFm2 : FastLocMap.Rel (((fst.flm.shift 7).setVRegIdx vt1.toNat 4).setVRegIdx vt2.toNat 0)
                                      (@LocMap.set Arm64Loc arm64LocDecEq (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 7) (Arm64Loc.ofVReg vt1) 4) (Arm64Loc.ofVReg vt2) 0) := by
                                    rw [ofVReg_eq]; change FastLocMap.Rel (((fst.flm.shift 7).setVRegIdx vt1.toNat 4).setVRegIdx n2.val 0) _
                                    rw [FastLocMap.setVRegIdx_eq]; exact FastLocMap.rel_set hFm1 (.v n2) 0
                                  refine ⟨_ :: expected, _, by rw [(stripPrefixOps?_some_iff _ _ _).mp hS]; rfl,
                                    fastStepState_rel_update_flm_sp hRel hFm2, ?_⟩
                                  unfold checkSpAllocaMemInsn
                                  simp only [hModDec, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                    expected, (arm64OpEq_iff _ _).mpr rfl, Bool.true_and, hAllCan, hRid, (arm64OpsEq_iff _ _).mpr rfl]
              | _ => simp at hChk
          | stpSimd sz vt1 vt2 addr =>
              cases addr with
              | Offset base imm | UnscaledOffset base imm =>
                  cases base with
                  | gpr _ | xzr => simp at hChk
                  | sp =>
                      dsimp only at hChk
                      cases hOp0 : arm64OpEq op0 (.pure (.allocaAddr 0 (st.spOffset + imm.toInt - localBaseOff)) []) with
                      | false => rw [hOp0] at hChk; cases hChk
                      | true =>
                          rw [hOp0] at hChk; dsimp only at hChk
                          have hEq0 := (arm64OpEq_iff _ _).mp hOp0; subst hEq0
                          rw [lookupVRegIdx_shift_eq hLocRel 1 vt1, lookupVRegIdx_shift_eq hLocRel 1 vt2] at hChk
                          cases hV1 : @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) (Arm64Loc.ofVReg vt1) with
                          | none => rw [hV1] at hChk; cases hChk
                          | some v1Var =>
                              cases hV2 : @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) (Arm64Loc.ofVReg vt2) with
                              | none => rw [hV1, hV2] at hChk; cases hChk
                              | some v2Var =>
                                  rw [hV1, hV2] at hChk; dsimp only at hChk
                                  cases hRid : spAllocaV128ToRawId? sz with
                                  | none =>
                                      rw [hRid] at hChk; dsimp only at hChk
                                      let expected : List Op :=
                                        [ .store .w128 0 v1Var, .pure (.const .w64 16#64) [],
                                          .pure (.bin .add .w64) [1, 0], .store .w128 0 (v2Var + 2) ]
                                      cases hS : stripPrefixOps? rest expected with
                                      | none => rw [hS] at hChk; cases hChk
                                      | some tail =>
                                          rw [hS] at hChk; simp only [Option.some.injEq, Prod.mk.injEq] at hChk
                                          rcases hChk with ⟨rfl, rfl⟩
                                          refine ⟨_ :: expected, { st with locMap := LocMap.shift st.locMap 3 },
                                            by rw [(stripPrefixOps?_some_iff _ _ _).mp hS]; rfl,
                                            fastStepState_rel_update_flm_sp hRel (FastLocMap.rel_shift hLocRel 3), ?_⟩
                                          unfold checkSpAllocaMemInsn
                                          simp only [hModDec, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                            expected, (arm64OpEq_iff _ _).mpr rfl, hV1, hV2, hRid, (arm64OpsEq_iff _ _).mpr rfl]
                                  | some rid =>
                                      rw [hRid] at hChk; dsimp only at hChk
                                      let expected : List Op :=
                                        [ .isaRaw rid [v1Var], .store (spAllocaSimdMemW sz) 1 0,
                                          .pure (.const .w64 (BitVec.ofNat 64 sz.bytes)) [], .pure (.bin .add .w64) [2, 0],
                                          .isaRaw rid [v2Var + 3], .store (spAllocaSimdMemW sz) 1 0 ]
                                      cases hS : stripPrefixOps? rest expected with
                                      | none => rw [hS] at hChk; cases hChk
                                      | some tail =>
                                          rw [hS] at hChk; simp only [Option.some.injEq, Prod.mk.injEq] at hChk
                                          rcases hChk with ⟨rfl, rfl⟩
                                          refine ⟨_ :: expected, { st with locMap := LocMap.shift st.locMap 5 },
                                            by rw [(stripPrefixOps?_some_iff _ _ _).mp hS]; rfl,
                                            fastStepState_rel_update_flm_sp hRel (FastLocMap.rel_shift hLocRel 5), ?_⟩
                                          unfold checkSpAllocaMemInsn
                                          simp only [hModDec, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                            expected, (arm64OpEq_iff _ _).mpr rfl, hV1, hV2, hRid, (arm64OpsEq_iff _ _).mpr rfl]
              | _ => simp at hChk
          | _ => simp at hChk

private theorem checkSpAllocaMemInsnFast_sound (cc : CallConv Arm64Loc) (localBaseOff : Int)
    (insn : _root_.Arm64.Instr) {fst fst' : FastStepState} {st : Arm64StepState}
    {remOps opsRest : List Op}
    (hRel : FastStepState.Rel fst st)
    (hChk : checkSpAllocaMemInsnFast cc localBaseOff insn fst remOps = some (fst', opsRest)) :
    ∃ ops1 st', remOps = ops1 ++ opsRest ∧ FastStepState.Rel fst' st' ∧
      checkArm64MemExtInsn cc (some localBaseOff) insn st ops1 = some st' ∧
      ∀ (p q : List Op), remOps = p ++ q → p.length < ops1.length →
        checkArm64MemExtInsn cc (some localBaseOff) insn st p = none := by
  obtain ⟨ops1, st', hApp, hRel', hMem⟩ := checkSpAllocaMemInsnFast_spec cc localBaseOff insn hRel hChk
  have hAddrNone : ∀ ops, checkSpAllocaAddrInsn cc localBaseOff insn st ops = none := fun ops =>
    checkSpAllocaAddrInsn_none_of_not_addSub fun op rd imm12 shift12 hEq => by
      subst hEq; rw [checkSpAllocaMemInsn_none_of_addSub] at hMem; cases hMem
  refine ⟨ops1, st', hApp, hRel', by simp only [checkArm64MemExtInsn, hAddrNone, hMem], ?_⟩
  intro p q hPQ hLt
  simp only [checkArm64MemExtInsn, hAddrNone]
  have hMemP : checkSpAllocaMemInsn cc localBaseOff insn st p = none := by
    cases hP : checkSpAllocaMemInsn cc localBaseOff insn st p with
    | none => rfl
    | some _ =>
        have hEq := checkSpAllocaMemInsn_prefix_free hMem hP (hApp.symm.trans hPQ)
        rw [hEq] at hLt; omega
  rw [hMemP]; dsimp only
  -- If `insn` is `.ldp`/`.stp`, show the non-alloca pair fallback also returns `none` on `p`.
  have hPairNone : ∀ {addr mw},
      ((∃ rt1 rt2, insn = .ldp .W64 false rt1 rt2 addr) ∨
       (∃ signed rt1 rt2, insn = .ldp .W32 signed rt1 rt2 addr) ∨
       (∃ rt1 rt2, insn = .stp .W64 rt1 rt2 addr) ∨
       (∃ rt1 rt2, insn = .stp .W32 rt1 rt2 addr)) →
      checkAddrOps st addr mw p = none := by
    intro addr mw hInsn
    cases hAP : checkAddrOps st addr mw p with
    | none => rfl
    | some resP =>
        exfalso
        have hSp : (∃ imm, addr = .Offset .sp imm) ∨ (∃ imm, addr = .UnscaledOffset .sp imm) := by
          cases addr with
          | Offset base imm =>
              cases base with
              | sp => exact Or.inl ⟨imm, rfl⟩
              | gpr _ | xzr =>
                  rcases hInsn with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                    (unfold checkSpAllocaMemInsn at hMem; split at hMem <;> cases hMem)
          | UnscaledOffset base imm =>
              cases base with
              | sp => exact Or.inr ⟨imm, rfl⟩
              | gpr _ | xzr =>
                  rcases hInsn with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                    (unfold checkSpAllocaMemInsn at hMem; split at hMem <;> cases hMem)
          | _ =>
              rcases hInsn with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                (unfold checkSpAllocaMemInsn at hMem; split at hMem <;> cases hMem)
        have hPairEx : (∃ rt1 rt2 a, insn = .ldp .W64 false rt1 rt2 a) ∨
                       (∃ signed rt1 rt2 a, insn = .ldp .W32 signed rt1 rt2 a) ∨
                       (∃ rt1 rt2 a, insn = .stp .W64 rt1 rt2 a) ∨
                       (∃ rt1 rt2 a, insn = .stp .W32 rt1 rt2 a) := by
          rcases hInsn with ⟨a, b, rfl⟩ | ⟨s, a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
          · exact Or.inl ⟨a, b, addr, rfl⟩
          · exact Or.inr (Or.inl ⟨s, a, b, addr, rfl⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨a, b, addr, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨a, b, addr, rfl⟩))
        obtain ⟨off, rest, hOps1, hNoAdd⟩ := checkSpAllocaMemInsn_ldp_stp_head hMem hPairEx
        have hEqStream := hApp.symm.trans hPQ
        rcases checkAddrOps_sp_head hSp hAP with ⟨r, hP⟩ | ⟨slot, slotOff, imm, v, r, hP⟩
        · rw [hOps1, hP] at hEqStream; simp at hEqStream
        · rw [hOps1, hP] at hEqStream; simp only [List.cons_append, List.cons.injEq] at hEqStream
          exact hNoAdd imm v (r ++ q) opsRest hEqStream.2
  cases insn with
  | ldp w signed rt1 rt2 addr =>
      cases w with
      | W64 =>
          cases signed with
          | true => rfl
          | false =>
              dsimp only; unfold checkLdp64Insn
              rw [hPairNone (Or.inl ⟨rt1, rt2, rfl⟩)]
      | W32 =>
          dsimp only; unfold checkLdp32PairInsn
          rw [hPairNone (Or.inr (Or.inl ⟨signed, rt1, rt2, rfl⟩))]
  | stp w rt1 rt2 addr =>
      cases w with
      | W64 =>
          dsimp only; unfold checkStp64Insn
          rw [hPairNone (Or.inr (Or.inr (Or.inl ⟨rt1, rt2, rfl⟩)))]
      | W32 =>
          dsimp only; unfold checkStp32PairInsn
          rw [hPairNone (Or.inr (Or.inr (Or.inr ⟨rt1, rt2, rfl⟩)))]
  | _ => rfl

/-- Soundness and minimal-prefix property of `checkArm64MemExtInsnFast` relative to
    `checkArm64MemExtInsn` (immediately implying exact agreement with `findArm64MemExtInsnSplit`). -/
theorem checkArm64MemExtInsnFast_sound (cc : CallConv Arm64Loc) (localBaseOff? : Option Int)
    (insn : _root_.Arm64.Instr) (fst fst' : FastStepState) (st : Arm64StepState)
    (remOps opsRest : List Op)
    (hRel : FastStepState.Rel fst st)
    (hChk : checkArm64MemExtInsnFast cc localBaseOff? insn fst remOps = some (fst', opsRest)) :
    ∃ ops1 st', remOps = ops1 ++ opsRest ∧ FastStepState.Rel fst' st' ∧
      checkArm64MemExtInsn cc localBaseOff? insn st ops1 = some st' ∧
      ∀ (p : List Op) (q : List Op), remOps = p ++ q → p.length < ops1.length →
        checkArm64MemExtInsn cc localBaseOff? insn st p = none := by
  have hLocRel := hRel.1
  have hSpOff := hRel.2.1
  cases localBaseOff? with
  | some localBaseOff =>
      unfold checkArm64MemExtInsnFast at hChk; dsimp only at hChk
      cases hAddr : checkSpAllocaAddrInsnFast cc localBaseOff insn fst remOps with
      | some r =>
          rw [hAddr] at hChk; simp only [Option.some.injEq] at hChk; subst hChk
          cases remOps with
          | nil =>
              cases insn <;> simp [checkSpAllocaAddrInsnFast] at hAddr
          | cons op0 tail =>
              cases insn with
              | addSubImm w op rd rn imm12 shift12 =>
                  cases w with
                  | W32 => simp [checkSpAllocaAddrInsnFast] at hAddr
                  | W64 =>
                      cases rn with
                      | gpr _ | xzr => simp [checkSpAllocaAddrInsnFast] at hAddr
                      | sp =>
                          cases op with
                          | ADDS | SUBS => simp [checkSpAllocaAddrInsnFast] at hAddr
                          | ADD | SUB =>
                              cases rd with
                              | sp => simp [checkSpAllocaAddrInsnFast] at hAddr
                              | xzr | gpr idx =>
                                  cases shift12 <;> (
                                    simp only [checkSpAllocaAddrInsnFast, hSpOff] at hAddr
                                    cases hEq0 : arm64OpEq op0 (.pure (.allocaAddr 0 _) []) with
                                    | false => rw [hEq0] at hAddr; cases hAddr
                                    | true =>
                                        rw [hEq0] at hAddr; dsimp only at hAddr
                                        have hOp0 := (arm64OpEq_iff _ _).mp hEq0
                                        cases hG : checkGprWriteUpdateFast cc fst _ (fst.flm.shift 1) 0 with
                                        | none => rw [hG] at hAddr; cases hAddr
                                        | some fm' =>
                                            rw [hG] at hAddr; simp only [Option.some.injEq, Prod.mk.injEq] at hAddr
                                            rcases hAddr with ⟨rfl, rfl⟩
                                            obtain ⟨lm', hGRef, hFm'⟩ := checkGprWriteUpdateFast_rel cc _ 0 hRel
                                              (FastLocMap.rel_shift hLocRel 1) hG
                                            refine ⟨[op0], { st with locMap := lm' }, rfl,
                                              fastStepState_rel_update_flm_sp hRel hFm', ?_, ?_⟩
                                            · subst hOp0
                                              simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn,
                                                Bool.false_eq_true, ↓reduceIte, (arm64OpsEq_iff _ _).mpr rfl, hGRef]
                                            · intro p _ _ hLt
                                              have hNil : p = [] := by cases p with | nil => rfl | cons _ _ => simp at hLt
                                              subst hNil
                                              simp only [checkArm64MemExtInsn, checkSpAllocaAddrInsn, arm64OpsEq,
                                                Bool.false_eq_true, ↓reduceIte, checkSpAllocaMemInsn_none_of_addSub])
              | _ => simp [checkSpAllocaAddrInsnFast] at hAddr
      | none =>
          rw [hAddr] at hChk
          cases hMem : checkSpAllocaMemInsnFast cc localBaseOff insn fst remOps with
          | some r =>
              rw [hMem] at hChk; simp only [Option.some.injEq] at hChk; subst hChk
              exact checkSpAllocaMemInsnFast_sound cc localBaseOff insn hRel hMem
          | none =>
              rw [hMem] at hChk
              exact checkPairExtFast_sound cc (some localBaseOff) insn hRel hChk
  | none =>
      unfold checkArm64MemExtInsnFast at hChk; dsimp only at hChk
      split at hChk
      · exact checkPairExtFast_sound cc none _ hRel hChk
      · exact checkPairExtFast_sound cc none _ hRel hChk
      · exact checkPairExtFast_sound cc none _ hRel hChk
      · exact checkPairExtFast_sound cc none _ hRel hChk
      · rename_i imm12 shift12
        simp only [checkArm64FramePtrSetupFast] at hChk
        cases hW : canWriteGprIdxFast cc fst 29 with
        | false => rw [hW] at hChk; cases hChk
        | true =>
            rw [hW] at hChk; simp only [Option.some.injEq, Prod.mk.injEq] at hChk
            rcases hChk with ⟨rfl, rfl⟩
            let n29 : Fin 31 := ⟨29, by decide⟩
            have hCan : (!@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .x29 &&
                @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [.x29]) = true := by
              change (!@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap (.x n29) &&
                  @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [.x n29]) = true
              rw [← canWriteGprIdxFast_eq_x cc hRel n29]; exact hW
            have hCanSplit := Bool.and_eq_true _ _ |>.mp hCan
            refine ⟨[], { st with locMap := @LocMap.kill Arm64Loc arm64LocDecEq st.locMap .x29 },
              rfl, fastStepState_rel_update_flm hRel (FastLocMap.rel_kill hLocRel .x29), ?_, ?_⟩
            · unfold checkArm64MemExtInsn checkArm64FramePtrSetup
              simp [hCanSplit.1, hCanSplit.2]
            · intro _ _ _ hLt; simp at hLt
      · cases hChk

end -- public section

end ProofLib.Arm64.V4
