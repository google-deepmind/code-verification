/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64FastState

/-!
# Direct-Index Fast-State Helpers & `LocMap` Lookup-Equivalence (`ProofLib.Arm64.V4.Arm64FastHelpers`)

Zero-`dite`, zero-`Decidable` direct-index accessors on `FastLocMap` / `FastStepState` (avoiding
`Fin 31` / `Arm64Loc` allocation in `arm64GprLoc?` / `arm64RegOrSpLoc?`), O(1) `retAddrDisjoint`
checks, direct flag-field `arm64CondOpsFast`, and `LocMapEquiv` / `StepStateEquiv` congruence
combinators shared by the fast Cert 1 checkers.

- **Layer / Role**: AArch64 V4 L0 → L1 fast checker helpers (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V4

open _root_.Arm64
open ProofLib.V4
open ProofLib.V4.L1

public section

/-! ## 1. Direct-Index `FastLocMap` Accessors (Zero `dite` / `Fin` Allocation) -/

/-- Direct lookup of GPR index `0..30` or `SP` (`31`) in `FastLocMap`. -/
@[expose] def FastLocMap.lookupGprIdx (m : FastLocMap) (n : Nat) : Option VarId :=
  match m.gpr.get n with
  | none => none
  | some base => some (Nat.sub m.depth base)

/-- Direct lookup of vector register index `0..31` in `FastLocMap`. -/
@[expose] def FastLocMap.lookupVRegIdx (m : FastLocMap) (n : Nat) : Option VarId :=
  match m.vec.get n with
  | none => none
  | some base => some (Nat.sub m.depth base)

/-- Direct register lookup for `Reg`, avoiding `arm64GprLoc?` / `arm64RegOrSpLoc?` `dite`. -/
@[expose] def FastLocMap.lookupReg (m : FastLocMap) (allowSp : Bool) (r : Reg) : Option VarId :=
  match r with
  | .gpr idx =>
      let n := idx.toNat
      match Nat.beq n 31 with
      | true => none
      | false => m.lookupGprIdx n
  | .sp =>
      match allowSp with
      | true => m.lookupGprIdx 31
      | false => none
  | .xzr => none

/-- Direct update of GPR index `0..30` or `SP` (`31`) in `FastLocMap`. -/
@[expose] def FastLocMap.setGprIdx (m : FastLocMap) (n : Nat) (v : VarId) : FastLocMap :=
  match Nat.ble v m.depth with
  | true => { m with gpr := m.gpr.set n (some (Nat.sub m.depth v)) }
  | false =>
      let m' := m.rebase v
      { m' with gpr := m'.gpr.set n (some 0) }

/-- Direct update of vector register index `0..31` in `FastLocMap`. -/
@[expose] def FastLocMap.setVRegIdx (m : FastLocMap) (n : Nat) (v : VarId) : FastLocMap :=
  match Nat.ble v m.depth with
  | true => { m with vec := m.vec.set n (some (Nat.sub m.depth v)) }
  | false =>
      let m' := m.rebase v
      { m' with vec := m'.vec.set n (some 0) }

/-- Direct `resolveLocs` on `FastLocMap`. -/
@[expose] def FastLocMap.resolveLocsFast (m : FastLocMap) : List Arm64Loc → Option (List VarId)
  | [] => some []
  | l :: rest =>
      match m.lookup l with
      | none => none
      | some v =>
          match m.resolveLocsFast rest with
          | none => none
          | some vs => some (v :: vs)

theorem FastLocMap.lookupGprIdx_eq_x (m : FastLocMap) (n : Fin 31) :
    m.lookupGprIdx n.val = m.lookup (.x n) := rfl

theorem FastLocMap.lookupGprIdx_eq_sp (m : FastLocMap) :
    m.lookupGprIdx 31 = m.lookup .sp := rfl

theorem FastLocMap.lookupVRegIdx_eq (m : FastLocMap) (n : Fin 32) :
    m.lookupVRegIdx n.val = m.lookup (.v n) := rfl

theorem FastLocMap.setGprIdx_eq_x (m : FastLocMap) (n : Fin 31) (v : VarId) :
    m.setGprIdx n.val v = m.set (.x n) v := rfl

theorem FastLocMap.setGprIdx_eq_sp (m : FastLocMap) (v : VarId) :
    m.setGprIdx 31 v = m.set .sp v := rfl

theorem FastLocMap.setVRegIdx_eq (m : FastLocMap) (n : Fin 32) (v : VarId) :
    m.setVRegIdx n.val v = m.set (.v n) v := rfl

theorem FastLocMap.lookupReg_eq (m : FastLocMap) (allowSp : Bool) (r : Reg) :
    m.lookupReg allowSp r =
      match (if allowSp then arm64RegOrSpLoc? r else arm64GprLoc? r) with
      | none => none
      | some l => m.lookup l := by
  cases r with
  | xzr => cases allowSp <;> rfl
  | sp => cases allowSp <;> rfl
  | gpr idx =>
      have hlt32 : idx.toNat < 32 := idx.isLt
      simp only [lookupReg]
      cases hEq : Nat.beq idx.toNat 31 with
      | true =>
          have h31 : idx.toNat = 31 := Nat.eq_of_beq_eq_true hEq
          cases allowSp <;> simp [arm64RegOrSpLoc?, arm64GprLoc?, h31]
      | false =>
          have hne : idx.toNat ≠ 31 := fun heq => by
            have : Nat.beq idx.toNat 31 = true := by rw [heq]; rfl
            rw [this] at hEq; cases hEq
          have hlt31 : idx.toNat < 31 := by omega
          cases allowSp <;> simp [arm64RegOrSpLoc?, arm64GprLoc?, hlt31] <;>
            exact lookupGprIdx_eq_x m ⟨idx.toNat, hlt31⟩

theorem FastLocMap.resolveLocsFast_eq {fm : FastLocMap} {lm : LocMap Arm64Loc}
    (hRel : FastLocMap.Rel fm lm) (ls : List Arm64Loc) :
    fm.resolveLocsFast ls = @resolveLocs Arm64Loc arm64LocDecEq lm ls := by
  have hLookup := hRel.2
  induction ls with
  | nil => rfl
  | cons l rest ih =>
      simp only [resolveLocsFast, resolveLocs, hLookup l]
      cases @LocMap.lookup Arm64Loc arm64LocDecEq lm l with
      | none => rfl
      | some v =>
          rw [ih]
          cases @resolveLocs Arm64Loc arm64LocDecEq lm rest <;> rfl

/-! ## 2. O(1) Bitmask & `retAddrDisjoint` Checks -/

/-- Direct bitmask test for GPR index `0..30` or `SP` (`31`). -/
@[expose] def maskHasGprIdx (mask n : Nat) : Bool :=
  !(Nat.beq (Nat.land mask (Nat.shiftLeft 1 n)) 0)

/-- Direct bitmask test for vector register index `0..31`. -/
@[expose] def maskHasVRegIdx (mask n : Nat) : Bool :=
  !(Nat.beq (Nat.land mask (Nat.shiftLeft 1 (Nat.add 32 n))) 0)

theorem maskHasGprIdx_eq_x (mask : Nat) (n : Fin 31) :
    maskHasGprIdx mask n.val = maskHasInReg mask (.x n) := rfl

theorem maskHasGprIdx_eq_sp (mask : Nat) :
    maskHasGprIdx mask 31 = maskHasInReg mask .sp := rfl

theorem maskHasVRegIdx_eq (mask : Nat) (n : Fin 32) :
    maskHasVRegIdx mask n.val = maskHasInReg mask (.v n) := rfl

/-- O(1) check for `@retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc retState [l]`. -/
@[expose] def retAddrDisjointLocFast (cc : CallConv Arm64Loc) (retState : SavedLocState)
    (l : Arm64Loc) : Bool :=
  match cc.callerReturnSlot with
  | true => true
  | false =>
      match retState with
      | .inReg => !(Nat.beq (arm64LocIdx l) 30)
      | .spilled _ _ => true

/-- Direct-index O(1) check for `retAddrDisjoint` on GPR index `n` (`0..30` or `31` for SP). -/
@[expose] def retAddrDisjointGprIdx (cc : CallConv Arm64Loc) (retState : SavedLocState)
    (n : Nat) : Bool :=
  match cc.callerReturnSlot with
  | true => true
  | false =>
      match retState with
      | .inReg => !(Nat.beq n 30)
      | .spilled _ _ => true

/-- Fast `retAddrDisjoint` for a list of locations without `decide` or `arm64LocDecEq`. -/
@[expose] def retAddrDisjointFast (cc : CallConv Arm64Loc) (retState : SavedLocState)
    (outs : List Arm64Loc) : Bool :=
  match cc.callerReturnSlot with
  | true => true
  | false =>
      match retState with
      | .inReg => outs.all fun l => !(Nat.beq (arm64LocIdx l) 30)
      | .spilled _ _ => true

private theorem not_beq_idx30_eq_decide (l : Arm64Loc) :
    (!(Nat.beq (arm64LocIdx l) 30)) =
      @decide (l ≠ Arm64Loc.x30) (instDecidableNot (dp := arm64LocDecEq l .x30)) := by
  by_cases h : l = .x30
  · subst h; decide
  · have hNeIdx : arm64LocIdx l ≠ 30 := fun heq => h (arm64LocIdx_inj heq)
    have hBeq : Nat.beq (arm64LocIdx l) 30 = false := by
      cases hb : Nat.beq (arm64LocIdx l) 30 with
      | false => rfl
      | true => exact (hNeIdx (Nat.eq_of_beq_eq_true hb)).elim
    simp [hBeq, h]

theorem retAddrDisjointLocFast_eq (cc : CallConv Arm64Loc) (retState : SavedLocState)
    (l : Arm64Loc) :
    retAddrDisjointLocFast cc retState l =
      @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc retState [l] := by
  unfold retAddrDisjointLocFast retAddrDisjoint
  cases cc.callerReturnSlot with
  | true => rfl
  | false =>
      cases retState with
      | spilled _ _ => rfl
      | inReg =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true]
          exact not_beq_idx30_eq_decide l

theorem retAddrDisjointGprIdx_eq_x (cc : CallConv Arm64Loc) (retState : SavedLocState)
    (n : Fin 31) :
    retAddrDisjointGprIdx cc retState n.val =
      @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc retState [.x n] :=
  retAddrDisjointLocFast_eq cc retState (.x n)

theorem retAddrDisjointGprIdx_eq_sp (cc : CallConv Arm64Loc) (retState : SavedLocState) :
    retAddrDisjointGprIdx cc retState 31 =
      @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc retState [.sp] :=
  retAddrDisjointLocFast_eq cc retState .sp

theorem retAddrDisjoint_vreg_true (cc : CallConv Arm64Loc) (retState : SavedLocState)
    (n : Fin 32) :
    @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc retState [.v n] = true := by
  rw [← retAddrDisjointLocFast_eq]
  unfold retAddrDisjointLocFast
  cases cc.callerReturnSlot with
  | true => rfl
  | false =>
      cases retState with
      | spilled _ _ => rfl
      | inReg =>
          have hne : Nat.beq (32 + n.val) 30 = false := by
            cases hb : Nat.beq (32 + n.val) 30 with
            | false => rfl
            | true =>
                have := Nat.eq_of_beq_eq_true hb
                omega
          simp [arm64LocIdx, hne]

theorem retAddrDisjointFast_eq (cc : CallConv Arm64Loc) (retState : SavedLocState)
    (outs : List Arm64Loc) :
    retAddrDisjointFast cc retState outs =
      @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc retState outs := by
  unfold retAddrDisjointFast retAddrDisjoint
  cases cc.callerReturnSlot with
  | true => rfl
  | false =>
      cases retState with
      | spilled _ _ => rfl
      | inReg =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          induction outs with
          | nil => rfl
          | cons l rest ih =>
              simp only [List.all_cons, not_beq_idx30_eq_decide l, ih]

/-- O(1) combined callee-saved + return-address check for writing GPR index `n` (`0..30` or `31`). -/
@[expose] def canWriteGprIdxFast (cc : CallConv Arm64Loc) (fst : FastStepState) (n : Nat) : Bool :=
  !maskHasGprIdx fst.inRegMask n && retAddrDisjointGprIdx cc fst.retState n

/-- O(1) callee-saved check for writing vector register index `n` (`0..31`). -/
@[expose] def canWriteVRegIdxFast (fst : FastStepState) (n : Nat) : Bool :=
  !maskHasVRegIdx fst.inRegMask n

theorem canWriteGprIdxFast_eq_x (cc : CallConv Arm64Loc) {fst : FastStepState} {st : Arm64StepState}
    (hRel : FastStepState.Rel fst st) (n : Fin 31) :
    canWriteGprIdxFast cc fst n.val =
      (!@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap (.x n) &&
       @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [.x n]) := by
  rcases hRel with ⟨_, _, hSaved, hMask, hRet, _⟩
  unfold canWriteGprIdxFast
  rw [maskHasGprIdx_eq_x, hMask, maskHasInReg_savedInRegMask,
      hRet, retAddrDisjointGprIdx_eq_x]

theorem canWriteGprIdxFast_eq_sp (cc : CallConv Arm64Loc) {fst : FastStepState} {st : Arm64StepState}
    (hRel : FastStepState.Rel fst st) :
    canWriteGprIdxFast cc fst 31 =
      (!@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp &&
       @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [.sp]) := by
  rcases hRel with ⟨_, _, hSaved, hMask, hRet, _⟩
  unfold canWriteGprIdxFast
  rw [maskHasGprIdx_eq_sp, hMask, maskHasInReg_savedInRegMask,
      hRet, retAddrDisjointGprIdx_eq_sp]

theorem canWriteVRegIdxFast_eq (cc : CallConv Arm64Loc) {fst : FastStepState} {st : Arm64StepState}
    (hRel : FastStepState.Rel fst st) (n : Fin 32) :
    canWriteVRegIdxFast fst n.val =
      (!@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap (.v n) &&
       @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [.v n]) := by
  rcases hRel with ⟨_, _, hSaved, hMask, hRet, _⟩
  unfold canWriteVRegIdxFast
  rw [maskHasVRegIdx_eq, hMask, maskHasInReg_savedInRegMask,
      retAddrDisjoint_vreg_true, Bool.and_true]

/-! ## 3. Direct Flag-Field `arm64CondOpsFast` -/

/-- O(1) `arm64CondOps` reading exploded flag fields directly from `FastLocMap`. -/
@[expose] def arm64CondOpsFast (cond : AsmCore.CondCode) (m : FastLocMap) :
    Option (List Op × VarId) :=
  match cond with
  | .EQ =>
      match m.lookup .flagZ with
      | some z => some ([], z) | none => none
  | .NE =>
      match m.lookup .flagZ with
      | some z => some ([.pure .boolNot [z]], 0) | none => none
  | .CS =>
      match m.lookup .flagC with
      | some c => some ([], c) | none => none
  | .CC =>
      match m.lookup .flagC with
      | some c => some ([.pure .boolNot [c]], 0) | none => none
  | .MI =>
      match m.lookup .flagN with
      | some n => some ([], n) | none => none
  | .PL =>
      match m.lookup .flagN with
      | some n => some ([.pure .boolNot [n]], 0) | none => none
  | .VS =>
      match m.lookup .flagV with
      | some v => some ([], v) | none => none
  | .VC =>
      match m.lookup .flagV with
      | some v => some ([.pure .boolNot [v]], 0) | none => none
  | .HI =>
      match m.lookup .flagC, m.lookup .flagZ with
      | some c, some z => some ([.pure .boolNot [z], .pure .boolAnd [c + 1, 0]], 0)
      | _, _ => none
  | .LS =>
      match m.lookup .flagC, m.lookup .flagZ with
      | some c, some z =>
          some ([.pure .boolNot [z], .pure .boolAnd [c + 1, 0], .pure .boolNot [0]], 0)
      | _, _ => none
  | .GE =>
      match m.lookup .flagN, m.lookup .flagV with
      | some n, some v => some ([.pure .boolXor [n, v], .pure .boolNot [0]], 0)
      | _, _ => none
  | .LT =>
      match m.lookup .flagN, m.lookup .flagV with
      | some n, some v => some ([.pure .boolXor [n, v]], 0)
      | _, _ => none
  | .GT =>
      match m.lookup .flagN, m.lookup .flagZ, m.lookup .flagV with
      | some n, some z, some v =>
          some ([.pure .boolNot [z], .pure .boolXor [n + 1, v + 1], .pure .boolNot [0],
            .pure .boolAnd [2, 0]], 0)
      | _, _, _ => none
  | .LE =>
      match m.lookup .flagN, m.lookup .flagZ, m.lookup .flagV with
      | some n, some z, some v =>
          some ([.pure .boolNot [z], .pure .boolXor [n + 1, v + 1], .pure .boolNot [0],
            .pure .boolAnd [2, 0], .pure .boolNot [0]], 0)
      | _, _, _ => none
  | .AL | .NV =>
      some ([.pure (.constBool true) []], 0)

theorem arm64CondOpsFast_eq {fm : FastLocMap} {lm : LocMap Arm64Loc}
    (hRel : FastLocMap.Rel fm lm) (cond : AsmCore.CondCode) :
    arm64CondOpsFast cond fm = arm64CondOps cond lm := by
  have hL := hRel.2
  have hN := hL .flagN
  have hZ := hL .flagZ
  have hC := hL .flagC
  have hV := hL .flagV
  cases cond <;> simp only [arm64CondOpsFast, arm64CondOps, hN, hZ, hC, hV,
    Option.bind_eq_bind]
  all_goals
    try (cases @LocMap.lookup Arm64Loc arm64LocDecEq lm .flagN <;> simp)
    try (cases @LocMap.lookup Arm64Loc arm64LocDecEq lm .flagZ <;> simp)
    try (cases @LocMap.lookup Arm64Loc arm64LocDecEq lm .flagC <;> simp)
    try (cases @LocMap.lookup Arm64Loc arm64LocDecEq lm .flagV <;> simp)

/-! ## 4. `LocMapEquiv` & `StepStateEquiv` Congruence Combinators -/

/-- Pointwise lookup equivalence of two `LocMap Arm64Loc` association lists. -/
@[expose] def LocMapEquiv (m1 m2 : LocMap Arm64Loc) : Prop :=
  ∀ l : Arm64Loc, @LocMap.lookup Arm64Loc arm64LocDecEq m1 l =
    @LocMap.lookup Arm64Loc arm64LocDecEq m2 l

/-- Pointwise equivalence of two `Arm64StepState`s (same `locMap` lookups, identical remaining fields). -/
structure StepStateEquiv (s1 s2 : Arm64StepState) : Prop where
  locEq : LocMapEquiv s1.locMap s2.locMap
  spEq : s1.spOffset = s2.spOffset
  savedEq : s1.savedMap = s2.savedMap
  retEq : s1.retState = s2.retState
  spillsEq : s1.spills = s2.spills

theorem LocMapEquiv.refl (m : LocMap Arm64Loc) : LocMapEquiv m m := fun _ => rfl

theorem LocMapEquiv.symm {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2) :
    LocMapEquiv m2 m1 := fun l => (h l).symm

theorem LocMapEquiv.trans {m1 m2 m3 : LocMap Arm64Loc}
    (h1 : LocMapEquiv m1 m2) (h2 : LocMapEquiv m2 m3) : LocMapEquiv m1 m3 :=
  fun l => (h1 l).trans (h2 l)

theorem LocMapEquiv.shift {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2) (k : Nat) :
    LocMapEquiv (LocMap.shift m1 k) (LocMap.shift m2 k) := by
  intro l
  rw [@LocMap.lookup_shift Arm64Loc arm64LocDecEq m1 k l,
      @LocMap.lookup_shift Arm64Loc arm64LocDecEq m2 k l, h l]

theorem LocMapEquiv.set {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2)
    (l : Arm64Loc) (v : VarId) :
    LocMapEquiv (@LocMap.set Arm64Loc arm64LocDecEq m1 l v)
      (@LocMap.set Arm64Loc arm64LocDecEq m2 l v) := by
  intro l'
  by_cases heq : l' = l
  · subst heq
    rw [@LocMap.lookup_set_self Arm64Loc arm64LocDecEq m1 l' v,
        @LocMap.lookup_set_self Arm64Loc arm64LocDecEq m2 l' v]
  · rw [@LocMap.lookup_set_ne Arm64Loc arm64LocDecEq m1 l l' v heq,
        @LocMap.lookup_set_ne Arm64Loc arm64LocDecEq m2 l l' v heq, h l']

theorem LocMapEquiv.kill {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2) (l : Arm64Loc) :
    LocMapEquiv (@LocMap.kill Arm64Loc arm64LocDecEq m1 l)
      (@LocMap.kill Arm64Loc arm64LocDecEq m2 l) := by
  intro l'
  by_cases heq : l' = l
  · subst heq
    rw [@LocMap.lookup_kill_self Arm64Loc arm64LocDecEq m1 l',
        @LocMap.lookup_kill_self Arm64Loc arm64LocDecEq m2 l']
  · rw [@LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq m1 l l' heq,
        @LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq m2 l l' heq, h l']

theorem LocMapEquiv.pushLocs {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2)
    (ls : List Arm64Loc) :
    LocMapEquiv (@LocMap.pushLocs Arm64Loc arm64LocDecEq m1 ls)
      (@LocMap.pushLocs Arm64Loc arm64LocDecEq m2 ls) := by
  unfold LocMap.pushLocs
  induction ls generalizing m1 m2 with
  | nil => exact h
  | cons l rest ih => exact ih ((h.shift 1).set l 0)

theorem LocMapEquiv.resolveLocs {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2)
    (ls : List Arm64Loc) :
    @resolveLocs Arm64Loc arm64LocDecEq m1 ls =
      @resolveLocs Arm64Loc arm64LocDecEq m2 ls := by
  induction ls with
  | nil => rfl
  | cons l rest ih => simp only [ProofLib.V4.L1.resolveLocs, h l, ih]

theorem LocMapEquiv.arm64CondOps {m1 m2 : LocMap Arm64Loc} (h : LocMapEquiv m1 m2)
    (cond : AsmCore.CondCode) :
    arm64CondOps cond m1 = arm64CondOps cond m2 := by
  have hN := h .flagN; have hZ := h .flagZ; have hC := h .flagC; have hV := h .flagV
  cases cond <;> simp only [ProofLib.Arm64.V4.arm64CondOps, hN, hZ, hC, hV]

theorem FastStepState.rel_equiv_trans {fst : FastStepState} {s1 s2 : Arm64StepState}
    (hRel : FastStepState.Rel fst s1) (hEq : StepStateEquiv s1 s2) :
    FastStepState.Rel fst s2 := by
  rcases hRel with ⟨⟨hWf, hL⟩, hSp, hSaved, hMask, hRet, hSpills⟩
  exact ⟨⟨hWf, fun l => (hL l).trans (hEq.locEq l)⟩,
    hSp.trans hEq.spEq, hSaved.trans hEq.savedEq,
    hEq.savedEq ▸ hMask, hRet.trans hEq.retEq, hSpills.trans hEq.spillsEq⟩

theorem FastStepState.toStepState_equiv {fst : FastStepState} {st : Arm64StepState}
    (hRel : FastStepState.Rel fst st) :
    StepStateEquiv fst.toStepState st := by
  rcases hRel with ⟨⟨_, hL⟩, hSp, hSaved, _, hRet, hSpills⟩
  exact ⟨fun l => (FastLocMap.lookup_toList fst.flm l).trans (hL l),
    hSp, hSaved, hRet, hSpills⟩

theorem StepStateEquiv.envMatches_iff {s1 s2 : Arm64StepState} (h : StepStateEquiv s1 s2)
    (env : List Val) (s : _root_.Arm64.State) :
    @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc s1.locMap env s ↔
      @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc s2.locMap env s := by
  constructor <;> intro hm l v hlu
  · exact hm l v ((h.locEq l).trans hlu)
  · exact hm l v ((h.locEq l).symm.trans hlu)

end -- public section

end ProofLib.Arm64.V4
