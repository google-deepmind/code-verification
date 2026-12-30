/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.VDec.Lift.FnLift

/-!
# Kernel-Fast Function Instruction Lifter & Frame Validator (`VDec.Lift.FnLiftFast`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Purpose**: Accelerates `decide +kernel` reduction inside `FnCert`'s per-block `_lift` and
  `_meta_ok` certificates with zero changes to `FnLift` or any soundness module:
  1. **Closed-branch instruction dispatch** (`liftFnInstFast` / `liftFnInstNoneFast`): pattern-matches
     `mi.reloc` and `mi.inst` *before* abstracting `(lay, st, flavor, stackArgs)` so Lean's C++ kernel
     never substitutes `(lay, st, flavor, stackArgs)` into ~100 unused `Instr.casesOn` branches on
     every lifted instruction.
  2. **Zero-`decide` / zero-`do` hot helpers**: uses `Nat.blt`/`Nat.ble`/`Nat.beq`, structural `Int`
     comparisons, direct `match` (no `Bind.bind`/`Option.bind`), single-lookup addressing/ALU paths,
     and a non-recursive 5-level unrolled callee-saved GPR `RegTree` mask for calls.
  3. **Fast `FrameLayout.checkValid`** (`checkFrameLayoutValidFast`) eliminating `decide` / `BEq`
     in `checkFnCertMeta`.
- **Soundness**: Every fast helper is proved strictly equal (`=`) to the reference `FnLift` /
  `FnLiftState` definition. All equivalence proofs are `private` so they stay in `.olean.private`.
-/

public section

set_option autoImplicit false

namespace VDec.Lift

open Arm64 AtomSep AtomSep.ObjLink VDec.IR

/-! ## 1. Fast Primitive Comparisons & List/Tree Helpers -/

@[expose] def fastIntBeq' : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.beq a b
  | .negSucc a, .negSucc b => Nat.beq a b
  | _, _ => false

@[expose] def fastIntBle : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.ble a b
  | .negSucc _, .ofNat _ => true
  | .ofNat _, .negSucc _ => false
  | .negSucc a, .negSucc b => Nat.ble b a

@[expose] def fastIntNonNeg : Int → Bool
  | .ofNat _ => true
  | .negSucc _ => false

@[expose] def fastListGet {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => fastListGet xs n

@[expose] def fastListGetJoin {α : Type} : List (Option α) → Nat → Option α
  | [], _ => none
  | x :: _, 0 => x
  | _ :: xs, n + 1 => fastListGetJoin xs n

@[expose] def fastRegBeq : Reg → Reg → Bool
  | .gpr a, .gpr b => Nat.beq a.toFin.val b.toFin.val
  | .sp, .sp => true
  | .xzr, .xzr => true
  | _, _ => false

@[expose] def fastVRegBeq (a b : VReg) : Bool :=
  Nat.beq a.toFin.val b.toFin.val

@[expose] def fastMapToDeBruijn (nextId : Nat) : List Nat → List Nat
  | [] => []
  | id :: rest => (nextId - 1 - id) :: fastMapToDeBruijn nextId rest

@[expose] def fastNegNat (n : Nat) : Int :=
  match n with
  | 0 => .ofNat 0
  | k + 1 => .negSucc k

@[expose] def fastIntMod16Zero (x : Int) : Bool :=
  match x with
  | .ofNat n => Nat.beq (Nat.land n 15) 0
  | .negSucc k => Nat.beq (Nat.land (k + 1) 15) 0

@[expose] def fastIntMod8Zero (x : Int) : Bool :=
  match x with
  | .ofNat n => Nat.beq (Nat.land n 7) 0
  | .negSucc k => Nat.beq (Nat.land (k + 1) 7) 0

private theorem nat_beq_eq_beq (a b : Nat) : Nat.beq a b = (a == b) := rfl

private theorem nat_ble_eq_decide' (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  cases h : Nat.ble a b with
  | true => exact (decide_eq_true (Nat.le_of_ble_eq_true h)).symm
  | false =>
      have hgt : b < a := Nat.lt_of_not_le (fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h)
      exact (decide_eq_false (Nat.not_le.mpr hgt)).symm

private theorem nat_blt_eq_decide' (a b : Nat) : Nat.blt a b = decide (a < b) := by
  cases h : Nat.blt a b with
  | true => exact (decide_eq_true (Nat.blt_eq.mp h)).symm
  | false =>
      have hge : b ≤ a := Nat.le_of_not_lt (fun hlt => by rw [Nat.blt_eq.mpr hlt] at h; cases h)
      exact (decide_eq_false (Nat.not_lt.mpr hge)).symm

private theorem fastIntBeq'_eq (a b : Int) : fastIntBeq' a b = (a == b) := by
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          dsimp only [fastIntBeq']
          cases h : Nat.beq m n with
          | true => rw [Nat.eq_of_beq_eq_true h]; simp
          | false =>
              have hne : Int.ofNat m ≠ Int.ofNat n := fun heq => Nat.ne_of_beq_eq_false h (Int.ofNat.inj heq)
              exact (beq_false_of_ne hne).symm
      | negSucc n =>
          dsimp only [fastIntBeq']
          have hne : Int.ofNat m ≠ Int.negSucc n := by intro h; cases h
          exact (beq_false_of_ne hne).symm
  | negSucc m =>
      cases b with
      | ofNat n =>
          dsimp only [fastIntBeq']
          have hne : Int.negSucc m ≠ Int.ofNat n := by intro h; cases h
          exact (beq_false_of_ne hne).symm
      | negSucc n =>
          dsimp only [fastIntBeq']
          cases h : Nat.beq m n with
          | true => rw [Nat.eq_of_beq_eq_true h]; simp
          | false =>
              have hne : Int.negSucc m ≠ Int.negSucc n := fun heq => Nat.ne_of_beq_eq_false h (Int.negSucc.inj heq)
              exact (beq_false_of_ne hne).symm

private theorem fastIntBle_eq (a b : Int) : fastIntBle a b = decide (a ≤ b) := by
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          dsimp only [fastIntBle]
          rw [nat_ble_eq_decide']
          by_cases h : m ≤ n
          · simp [h]
          · simp [h]
      | negSucc n =>
          dsimp only [fastIntBle]
          have : ¬(Int.ofNat m ≤ Int.negSucc n) := by simp [Int.ofNat_eq_natCast]; omega
          exact (decide_eq_false this).symm
  | negSucc m =>
      cases b with
      | ofNat n =>
          dsimp only [fastIntBle]
          have : Int.negSucc m ≤ Int.ofNat n := by simp [Int.ofNat_eq_natCast]; omega
          exact (decide_eq_true this).symm
      | negSucc n =>
          dsimp only [fastIntBle]
          rw [nat_ble_eq_decide']
          by_cases h : n ≤ m
          · have : Int.negSucc m ≤ Int.negSucc n := by omega
            simp [h, this]
          · have : ¬(Int.negSucc m ≤ Int.negSucc n) := by omega
            simp [h, this]

private theorem fastIntNonNeg_eq (a : Int) : fastIntNonNeg a = decide (0 ≤ a) := by
  cases a with
  | ofNat n => simp [fastIntNonNeg, Int.ofNat_eq_natCast]
  | negSucc n =>
      have : ¬(0 ≤ Int.negSucc n) := by omega
      simp [fastIntNonNeg, this]

private theorem fastNegNat_eq (n : Nat) : fastNegNat n = -(Int.ofNat n) := by
  cases n with
  | zero => rfl
  | succ k => rfl

private theorem fastIntMod16Zero_eq (x : Int) : fastIntMod16Zero x = (x % 16 == 0) := by
  have h15 : ∀ n : Nat, Nat.land n 15 = n % 16 := fun n => by
    change n &&& (2 ^ 4 - 1) = n % 2 ^ 4; exact Nat.and_two_pow_sub_one_eq_mod n 4
  cases x with
  | ofNat n =>
      dsimp only [fastIntMod16Zero]; rw [h15]
      cases h : Nat.beq (n % 16) 0 with
      | true =>
          have hm := Nat.eq_of_beq_eq_true h
          have hz : Int.ofNat n % 16 = 0 := by change (n : Int) % 16 = 0; omega
          exact (beq_iff_eq.mpr hz).symm
      | false =>
          have hm := Nat.ne_of_beq_eq_false h
          have hnz : Int.ofNat n % 16 ≠ 0 := by change (n : Int) % 16 ≠ 0; omega
          exact (beq_false_of_ne hnz).symm
  | negSucc k =>
      dsimp only [fastIntMod16Zero]; rw [h15]
      cases h : Nat.beq ((k + 1) % 16) 0 with
      | true =>
          have hm := Nat.eq_of_beq_eq_true h
          have hz : Int.negSucc k % 16 = 0 := by omega
          exact (beq_iff_eq.mpr hz).symm
      | false =>
          have hm := Nat.ne_of_beq_eq_false h
          have hnz : Int.negSucc k % 16 ≠ 0 := by omega
          exact (beq_false_of_ne hnz).symm

private theorem fastIntMod8Zero_eq (x : Int) : fastIntMod8Zero x = (x % 8 == 0) := by
  have h7 : ∀ n : Nat, Nat.land n 7 = n % 8 := fun n => by
    change n &&& (2 ^ 3 - 1) = n % 2 ^ 3; exact Nat.and_two_pow_sub_one_eq_mod n 3
  cases x with
  | ofNat n =>
      dsimp only [fastIntMod8Zero]; rw [h7]
      cases h : Nat.beq (n % 8) 0 with
      | true =>
          have hm := Nat.eq_of_beq_eq_true h
          have hz : Int.ofNat n % 8 = 0 := by change (n : Int) % 8 = 0; omega
          exact (beq_iff_eq.mpr hz).symm
      | false =>
          have hm := Nat.ne_of_beq_eq_false h
          have hnz : Int.ofNat n % 8 ≠ 0 := by change (n : Int) % 8 ≠ 0; omega
          exact (beq_false_of_ne hnz).symm
  | negSucc k =>
      dsimp only [fastIntMod8Zero]; rw [h7]
      cases h : Nat.beq ((k + 1) % 8) 0 with
      | true =>
          have hm := Nat.eq_of_beq_eq_true h
          have hz : Int.negSucc k % 8 = 0 := by omega
          exact (beq_iff_eq.mpr hz).symm
      | false =>
          have hm := Nat.ne_of_beq_eq_false h
          have hnz : Int.negSucc k % 8 ≠ 0 := by omega
          exact (beq_false_of_ne hnz).symm

private theorem fastListGet_eq {α : Type} : ∀ (xs : List α) (i : Nat), fastListGet xs i = xs[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => fastListGet_eq xs n

private theorem fastListGetJoin_eq {α : Type} : ∀ (xs : List (Option α)) (i : Nat),
    fastListGetJoin xs i = (xs[i]?).join
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => fastListGetJoin_eq xs n

private theorem fastRegBeq_eq (a b : Reg) : fastRegBeq a b = (a == b) := by
  cases a <;> cases b <;> rfl

private theorem fastVRegBeq_eq (a b : VReg) : fastVRegBeq a b = (a == b) := by
  unfold fastVRegBeq
  cases h : Nat.beq a.toFin.val b.toFin.val with
  | true =>
      have : a = b := BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true h))
      simp [this]
  | false =>
      have : a ≠ b := fun heq => Nat.ne_of_beq_eq_false h (congrArg (fun v : BitVec 5 => v.toFin.val) heq)
      exact (beq_false_of_ne this).symm

private theorem fastMapToDeBruijn_eq (nextId : Nat) : ∀ xs : List Nat,
    fastMapToDeBruijn nextId xs = xs.map (toDeBruijn nextId)
  | [] => rfl
  | x :: xs => by unfold fastMapToDeBruijn toDeBruijn; rw [fastMapToDeBruijn_eq nextId xs]; rfl

/-! ## 2. Fast `FrameLayout` Validation & Lookup -/

@[expose] def checkFramePartitionFast (frameSize : Nat) :
    Nat → Nat → Nat → List FrameRegion → Bool
  | curOff, _, _, [] => Nat.beq curOff frameSize
  | curOff, nextAlloca, nextSlot, .alloca id off sz :: rest =>
      Nat.beq id nextAlloca && Nat.beq off curOff && Nat.blt 0 sz &&
      checkFramePartitionFast frameSize (curOff + sz) (nextAlloca + 1) nextSlot rest
  | curOff, nextAlloca, nextSlot, .slot id off w :: rest =>
      Nat.beq id nextSlot && Nat.beq off curOff &&
      (Nat.beq w 4 || Nat.beq w 8 || Nat.beq w 16) && Nat.beq (off % w) 0 &&
      checkFramePartitionFast frameSize (curOff + w) nextAlloca (nextSlot + 1) rest
  | curOff, nextAlloca, nextSlot, .pad off sz :: rest =>
      Nat.beq off curOff && Nat.blt 0 sz &&
      checkFramePartitionFast frameSize (curOff + sz) nextAlloca nextSlot rest

@[expose] def checkFrameLayoutValidFast (lay : FrameLayout) : Bool :=
  Nat.beq (Nat.land lay.frameSize 15) 0 &&
  Nat.ble lay.frameSize 1048576 &&
  Nat.beq (Nat.land lay.stackArgsBytes 7) 0 &&
  Nat.ble lay.stackArgsBytes 1048576 &&
  checkFramePartitionFast lay.frameSize 0 0 0 lay.regions

private theorem checkFramePartitionFast_eq (frameSize : Nat) :
    ∀ (curOff nextAlloca nextSlot : Nat) (rs : List FrameRegion),
      checkFramePartitionFast frameSize curOff nextAlloca nextSlot rs =
        checkFramePartitionAux frameSize curOff nextAlloca nextSlot rs
  | _, _, _, [] => rfl
  | curOff, na, ns, .alloca id off sz :: rest => by
      unfold checkFramePartitionFast checkFramePartitionAux
      rw [nat_blt_eq_decide', checkFramePartitionFast_eq frameSize (curOff + sz) (na + 1) ns rest]; rfl
  | curOff, na, ns, .slot id off w :: rest => by
      unfold checkFramePartitionFast checkFramePartitionAux
      rw [checkFramePartitionFast_eq frameSize (curOff + w) na (ns + 1) rest]; rfl
  | curOff, na, ns, .pad off sz :: rest => by
      unfold checkFramePartitionFast checkFramePartitionAux
      rw [nat_blt_eq_decide', checkFramePartitionFast_eq frameSize (curOff + sz) na ns rest]; rfl

theorem checkFrameLayoutValidFast_eq (lay : FrameLayout) :
    checkFrameLayoutValidFast lay = lay.checkValid := by
  unfold checkFrameLayoutValidFast FrameLayout.checkValid
  have h15 : Nat.land lay.frameSize 15 = lay.frameSize % 16 := by
    change lay.frameSize &&& (2 ^ 4 - 1) = lay.frameSize % 2 ^ 4
    exact Nat.and_two_pow_sub_one_eq_mod lay.frameSize 4
  have h7 : Nat.land lay.stackArgsBytes 7 = lay.stackArgsBytes % 8 := by
    change lay.stackArgsBytes &&& (2 ^ 3 - 1) = lay.stackArgsBytes % 2 ^ 3
    exact Nat.and_two_pow_sub_one_eq_mod lay.stackArgsBytes 3
  rw [h15, h7, nat_ble_eq_decide', nat_ble_eq_decide', checkFramePartitionFast_eq]; rfl

@[expose] def findSlotExactFastAux (off width : Nat) : List FrameRegion → Option Nat
  | [] => none
  | .slot id sOff sW :: rest =>
      match Nat.beq sOff off with
      | true => match Nat.beq sW width with | true => some id | false => findSlotExactFastAux off width rest
      | false => findSlotExactFastAux off width rest
  | _ :: rest => findSlotExactFastAux off width rest

@[expose] def findAllocaPtrStrictFastAux (off : Nat) : List FrameRegion → Option (Nat × Int)
  | [] => none
  | .alloca id aOff sz :: rest =>
      match Nat.ble aOff off with
      | true =>
          match Nat.blt off (aOff + sz) with
          | true => some (id, Int.ofNat (off - aOff))
          | false => findAllocaPtrStrictFastAux off rest
      | false => findAllocaPtrStrictFastAux off rest
  | _ :: rest => findAllocaPtrStrictFastAux off rest

@[expose] def findAllocaPtrNonStrictFastAux (off : Nat) : List FrameRegion → Option (Nat × Int)
  | [] => none
  | .alloca id aOff sz :: rest =>
      match Nat.ble aOff off with
      | true =>
          match Nat.ble off (aOff + sz) with
          | true => some (id, Int.ofNat (off - aOff))
          | false => findAllocaPtrNonStrictFastAux off rest
      | false => findAllocaPtrNonStrictFastAux off rest
  | _ :: rest => findAllocaPtrNonStrictFastAux off rest

@[expose] def findAllocaPtrFast (lay : FrameLayout) (off : Nat) : Option (Nat × Int) :=
  match findAllocaPtrStrictFastAux off lay.regions with
  | some res => some res
  | none => findAllocaPtrNonStrictFastAux off lay.regions

private theorem findSlotExactFastAux_eq (off width : Nat) : ∀ rs : List FrameRegion,
    findSlotExactFastAux off width rs = FrameLayout.findSlotExactAux off width rs
  | [] => rfl
  | .alloca _ _ _ :: rest => findSlotExactFastAux_eq off width rest
  | .pad _ _ :: rest => findSlotExactFastAux_eq off width rest
  | .slot id sOff sW :: rest => by
      dsimp only [findSlotExactFastAux, FrameLayout.findSlotExactAux]
      change (match sOff == off with
        | true => (match sW == width with | true => some id | false => findSlotExactFastAux off width rest)
        | false => findSlotExactFastAux off width rest) = _
      cases sOff == off with
      | false => simpa using findSlotExactFastAux_eq off width rest
      | true =>
          cases sW == width with
          | true => rfl
          | false => simpa using findSlotExactFastAux_eq off width rest

private theorem findAllocaPtrStrictFastAux_eq (off : Nat) : ∀ rs : List FrameRegion,
    findAllocaPtrStrictFastAux off rs = FrameLayout.findAllocaPtrStrictAux off rs
  | [] => rfl
  | .slot _ _ _ :: rest => findAllocaPtrStrictFastAux_eq off rest
  | .pad _ _ :: rest => findAllocaPtrStrictFastAux_eq off rest
  | .alloca id aOff sz :: rest => by
      dsimp only [findAllocaPtrStrictFastAux, FrameLayout.findAllocaPtrStrictAux]
      rw [nat_ble_eq_decide', nat_blt_eq_decide']
      cases decide (aOff ≤ off) with
      | false => simpa using findAllocaPtrStrictFastAux_eq off rest
      | true =>
          cases decide (off < aOff + sz) with
          | true => rfl
          | false => simpa using findAllocaPtrStrictFastAux_eq off rest

private theorem findAllocaPtrNonStrictFastAux_eq (off : Nat) : ∀ rs : List FrameRegion,
    findAllocaPtrNonStrictFastAux off rs = FrameLayout.findAllocaPtrAux off rs
  | [] => rfl
  | .slot _ _ _ :: rest => findAllocaPtrNonStrictFastAux_eq off rest
  | .pad _ _ :: rest => findAllocaPtrNonStrictFastAux_eq off rest
  | .alloca id aOff sz :: rest => by
      dsimp only [findAllocaPtrNonStrictFastAux, FrameLayout.findAllocaPtrAux]
      rw [nat_ble_eq_decide', nat_ble_eq_decide']
      cases decide (aOff ≤ off) with
      | false => simpa using findAllocaPtrNonStrictFastAux_eq off rest
      | true =>
          cases decide (off ≤ aOff + sz) with
          | true => rfl
          | false => simpa using findAllocaPtrNonStrictFastAux_eq off rest

private theorem findAllocaPtrFast_eq (lay : FrameLayout) (off : Nat) :
    findAllocaPtrFast lay off = lay.findAllocaPtr off := by
  dsimp only [findAllocaPtrFast, FrameLayout.findAllocaPtr]
  rw [findAllocaPtrStrictFastAux_eq, findAllocaPtrNonStrictFastAux_eq]
  rfl

/-! ## 3. Fast Register, Materialization, Slot, & Call-Clobber Helpers -/

@[expose] def materializeEntrySpFast (lay : FrameLayout) (st : FnLiftState) (off : Int) :
    Option (Nat × FnLiftState) :=
  match Int.ofNat lay.frameSize + off with
  | .ofNat rel =>
      match findAllocaPtrFast lay rel with
      | some (aId, delta) => some (st.emit0 (.allocaAddr aId delta))
      | none => none
  | .negSucc _ => none

private theorem materializeEntrySpFast_eq (lay : FrameLayout) (st : FnLiftState) (off : Int) :
    materializeEntrySpFast lay st off = materializeEntrySp lay st off := by
  dsimp only [materializeEntrySpFast, materializeEntrySp]
  cases h : Int.ofNat lay.frameSize + off with
  | ofNat rel =>
      have hnn : 0 ≤ Int.ofNat rel := Int.natCast_nonneg rel
      have htn : (Int.ofNat rel).toNat = rel := rfl
      simp only [findAllocaPtrFast_eq, hnn, decide_true, ↓reduceIte, htn]; rfl
  | negSucc k =>
      have hnn : ¬(0 ≤ Int.negSucc k) := by omega
      simp [hnn]

@[expose] def materialize64Fast (lay : FrameLayout) (st : FnLiftState) : SymVal → Option (Nat × FnLiftState)
  | .ssa id .i64 => some (id, st)
  | .ssa id .i32 => some (st.emit1 .zext32to64 id)
  | .ssa _ _ => none
  | .entrySp off => materializeEntrySpFast lay st off
  | .savedCallee _ | .savedD _ | .symPage _ _ _ | .gotPage _ _ | .codeAnchor _ | .codeTarget _ _ _ =>
      some (st.pushOp .undef64)

private theorem materialize64Fast_eq (lay : FrameLayout) (st : FnLiftState) (sv : SymVal) :
    materialize64Fast lay st sv = materialize64 lay st sv := by
  cases sv with
  | ssa id ty => cases ty <;> rfl
  | entrySp off => exact materializeEntrySpFast_eq lay st off
  | savedCallee _ | savedD _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ | codeTarget _ _ _ => rfl

@[expose] def writeGprFast (st : FnLiftState) (rd : Reg) (v : SymVal) : Option FnLiftState :=
  match rd with
  | .xzr => some st
  | .sp => none
  | .gpr idx =>
      match Nat.blt idx.toFin.val 31 with
      | true => some { st with gpr := st.gpr.set (some v) idx.toFin.val }
      | false => none

@[expose] def readGprFast (st : FnLiftState) (r : Reg) : Option SymVal :=
  match r with
  | .gpr idx =>
      match Nat.blt idx.toFin.val 31 with
      | true => st.gpr.get idx.toFin.val
      | false => none
  | .sp | .xzr => none

@[expose] def readRegSymFast (st : FnLiftState) (r : Reg) : Option SymVal :=
  match r with
  | .sp => some (.entrySp st.spOff)
  | .xzr => none
  | .gpr idx =>
      match Nat.blt idx.toFin.val 31 with
      | true => st.gpr.get idx.toFin.val
      | false => none

@[expose] def readReg64Fast (lay : FrameLayout) (st : FnLiftState) (r : Reg) :
    Option (Nat × FnLiftState) :=
  match r with
  | .xzr => some (st.emit0 (.const64 0#64))
  | .sp => materializeEntrySpFast lay st st.spOff
  | .gpr idx =>
      match Nat.blt idx.toFin.val 31 with
      | true =>
          match st.gpr.get idx.toFin.val with
          | some sv => materialize64Fast lay st sv
          | none => none
      | false => none

@[expose] def readReg64OrUndefFast (lay : FrameLayout) (st : FnLiftState) (r : Reg) :
    Option (Nat × FnLiftState) :=
  match r with
  | .xzr => some (st.emit0 (.const64 0#64))
  | .sp => materializeEntrySpFast lay st st.spOff
  | .gpr idx =>
      match Nat.blt idx.toFin.val 31 with
      | true =>
          match st.gpr.get idx.toFin.val with
          | some sv => materialize64Fast lay st sv
          | none => some (st.pushOp .undef64)
      | false => none

@[expose] def readReg32Fast (st : FnLiftState) (r : Reg) : Option (Nat × FnLiftState) :=
  match r with
  | .xzr => some (st.emit0 (.const32 0#32))
  | .sp => none
  | .gpr idx =>
      match Nat.blt idx.toFin.val 31 with
      | true =>
          match st.gpr.get idx.toFin.val with
          | some sv => materialize32 st sv
          | none => none
      | false => none

@[expose] def readReg32OrUndefFast (st : FnLiftState) (r : Reg) : Option (Nat × FnLiftState) :=
  match r with
  | .xzr => some (st.emit0 (.const32 0#32))
  | .sp => none
  | .gpr idx =>
      match Nat.blt idx.toFin.val 31 with
      | true =>
          match st.gpr.get idx.toFin.val with
          | some sv => materialize32 st sv
          | none =>
              let (id64, st1) := st.pushOp .undef64
              some (st1.emit1 .trunc64to32 id64)
      | false => none

@[expose] def setSlotFast (st : FnLiftState) (id : Nat) (v : Option SymVal) : Option FnLiftState :=
  match Nat.blt id st.slots.length with
  | true => some { st with slots := st.slots.set id v }
  | false => none

@[expose] def readPrivateSlot64Fast (st : FnLiftState) (slotId : Nat) : Option SymVal :=
  match fastListGetJoin st.slots slotId with
  | some (.ssa _ .i32) => none
  | opt => opt

@[expose] def readRegSymForSlot64Fast (st : FnLiftState) (rt : Reg) : Option (SymVal × FnLiftState) :=
  match rt with
  | .xzr =>
      let (zId, st1) := st.emit0 (.const64 0#64)
      some (.ssa zId .i64, st1)
  | .sp => some (.entrySp st.spOff, st)
  | .gpr idx =>
      match Nat.blt idx.toFin.val 31 with
      | false => none
      | true =>
          match st.gpr.get idx.toFin.val with
          | some (.ssa id .i32) =>
              let (id64, st1) := st.emit1 .zext32to64 id
              some (.ssa id64 .i64, st1)
          | some sv => some (sv, st)
          | none =>
              let (uId, st1) := st.pushOp .undef64
              some (.ssa uId .i64, st1)

private theorem writeGprFast_eq (st : FnLiftState) (rd : Reg) (v : SymVal) :
    writeGprFast st rd v = st.writeGpr rd v := by
  cases rd with
  | xzr | sp => rfl
  | gpr idx =>
      dsimp only [writeGprFast, FnLiftState.writeGpr]
      have hto : idx.toFin.val = idx.toNat := rfl
      rw [hto, nat_blt_eq_decide']
      cases decide (idx.toNat < 31) <;> rfl

private theorem readGprFast_eq (st : FnLiftState) (r : Reg) :
    readGprFast st r = st.readGpr r := by
  cases r with
  | xzr | sp => rfl
  | gpr idx =>
      dsimp only [readGprFast, FnLiftState.readGpr]
      have hto : idx.toFin.val = idx.toNat := rfl
      rw [hto, nat_blt_eq_decide']
      cases decide (idx.toNat < 31) <;> rfl

private theorem readRegSymFast_eq (st : FnLiftState) (r : Reg) :
    readRegSymFast st r = st.readRegSym r := by
  cases r with
  | xzr | sp => rfl
  | gpr idx =>
      dsimp only [readRegSymFast, FnLiftState.readRegSym]
      have hto : idx.toFin.val = idx.toNat := rfl
      rw [hto, nat_blt_eq_decide']
      cases decide (idx.toNat < 31) <;> rfl

private theorem readReg64Fast_eq (lay : FrameLayout) (st : FnLiftState) (r : Reg) :
    readReg64Fast lay st r = st.readReg64 lay r := by
  cases r with
  | xzr => rfl
  | sp => exact materializeEntrySpFast_eq lay st st.spOff
  | gpr idx =>
      dsimp only [readReg64Fast, FnLiftState.readReg64]
      have hto : idx.toFin.val = idx.toNat := rfl
      rw [hto, nat_blt_eq_decide']
      cases decide (idx.toNat < 31) with
      | false => rfl
      | true =>
          cases st.gpr.get idx.toNat with
          | none => rfl
          | some sv => exact materialize64Fast_eq lay st sv

private theorem readReg64OrUndefFast_eq (lay : FrameLayout) (st : FnLiftState) (r : Reg) :
    readReg64OrUndefFast lay st r = st.readReg64OrUndef lay r := by
  cases r with
  | xzr => rfl
  | sp => exact materializeEntrySpFast_eq lay st st.spOff
  | gpr idx =>
      dsimp only [readReg64OrUndefFast, FnLiftState.readReg64OrUndef]
      have hto : idx.toFin.val = idx.toNat := rfl
      rw [hto, nat_blt_eq_decide']
      cases decide (idx.toNat < 31) with
      | false => rfl
      | true =>
          cases st.gpr.get idx.toNat with
          | none => rfl
          | some sv => exact materialize64Fast_eq lay st sv

private theorem readReg32Fast_eq (st : FnLiftState) (r : Reg) :
    readReg32Fast st r = st.readReg32 r := by
  cases r with
  | xzr | sp => rfl
  | gpr idx =>
      dsimp only [readReg32Fast, FnLiftState.readReg32]
      have hto : idx.toFin.val = idx.toNat := rfl
      rw [hto, nat_blt_eq_decide']
      cases decide (idx.toNat < 31) <;> rfl

private theorem readReg32OrUndefFast_eq (st : FnLiftState) (r : Reg) :
    readReg32OrUndefFast st r = st.readReg32OrUndef r := by
  cases r with
  | xzr | sp => rfl
  | gpr idx =>
      dsimp only [readReg32OrUndefFast, FnLiftState.readReg32OrUndef]
      have hto : idx.toFin.val = idx.toNat := rfl
      rw [hto, nat_blt_eq_decide']
      cases decide (idx.toNat < 31) <;> rfl

private theorem setSlotFast_eq (st : FnLiftState) (id : Nat) (v : Option SymVal) :
    setSlotFast st id v = st.setLoc (.slot id) v := by
  dsimp only [setSlotFast, FnLiftState.setLoc]
  rw [nat_blt_eq_decide']
  cases decide (id < st.slots.length) <;> rfl

private theorem readPrivateSlot64Fast_eq (st : FnLiftState) (slotId : Nat) :
    readPrivateSlot64Fast st slotId = readPrivateSlot64 st slotId := by
  dsimp only [readPrivateSlot64Fast, readPrivateSlot64]
  rw [fastListGetJoin_eq]; rfl

private theorem readRegSymForSlot64Fast_eq (st : FnLiftState) (rt : Reg) :
    readRegSymForSlot64Fast st rt = readRegSymForSlot64 st rt := by
  cases rt with
  | xzr | sp => rfl
  | gpr idx =>
      dsimp only [readRegSymForSlot64Fast, readRegSymForSlot64, FnLiftState.readRegSym]
      have hto : idx.toFin.val = idx.toNat := rfl
      rw [hto, nat_blt_eq_decide']
      cases decide (idx.toNat < 31) with
      | false => simp
      | true =>
          simp only [↓reduceIte]
          cases st.gpr.get idx.toNat with
          | none => rfl
          | some sv => cases sv with | ssa _ ty => cases ty <;> rfl | _ => rfl

/-- Non-recursive 5-level unrolled callee-saved GPR tree masker (zero `decide`, zero recursion on
    standard 32-entry depth-5 trees). -/
@[expose] def maskD4Clear {α : Type} (keep : Nat → Bool) (base : Nat) :
    RegTree (Option α) → RegTree (Option α)
  | .node (.leaf _) (.leaf _) => .node (.leaf none) (.leaf none)
  | t => maskRegTreeAux keep base 16 t

@[expose] def maskD4KeepHi {α : Type} (keep : Nat → Bool) (base : Nat) :
    RegTree (Option α) → RegTree (Option α)
  | .node (.leaf _) (.leaf v) => .node (.leaf none) (.leaf v)
  | t => maskRegTreeAux keep base 16 t

@[expose] def maskD3 {α : Type} (keep : Nat → Bool) (base : Nat)
    (f0 f1 : RegTree (Option α) → RegTree (Option α)) : RegTree (Option α) → RegTree (Option α)
  | .node l r => .node (f0 l) (f1 r)
  | t => maskRegTreeAux keep base 8 t

@[expose] def maskD2 {α : Type} (keep : Nat → Bool) (base : Nat)
    (f0 f1 : RegTree (Option α) → RegTree (Option α)) : RegTree (Option α) → RegTree (Option α)
  | .node l r => .node (f0 l) (f1 r)
  | t => maskRegTreeAux keep base 4 t

@[expose] def maskD1 {α : Type} (keep : Nat → Bool) (base : Nat)
    (f0 f1 : RegTree (Option α) → RegTree (Option α)) : RegTree (Option α) → RegTree (Option α)
  | .node l r => .node (f0 l) (f1 r)
  | t => maskRegTreeAux keep base 2 t

@[expose] def maskGprSysv {α : Type} : RegTree (Option α) → RegTree (Option α)
  | .node l r =>
      .node
        (maskD1 isCalleeSavedGprIdx 0
          (maskD2 isCalleeSavedGprIdx 0
            (maskD3 isCalleeSavedGprIdx 0 (maskD4Clear isCalleeSavedGprIdx 0) (maskD4KeepHi isCalleeSavedGprIdx 8))
            (maskD3 isCalleeSavedGprIdx 4 (maskD4KeepHi isCalleeSavedGprIdx 4) (maskD4KeepHi isCalleeSavedGprIdx 12)))
          (maskD2 isCalleeSavedGprIdx 2
            (maskD3 isCalleeSavedGprIdx 2 (maskD4Clear isCalleeSavedGprIdx 2) (maskD4KeepHi isCalleeSavedGprIdx 10))
            (maskD3 isCalleeSavedGprIdx 6 (maskD4KeepHi isCalleeSavedGprIdx 6) (maskD4Clear isCalleeSavedGprIdx 14)))
          l)
        (maskD1 isCalleeSavedGprIdx 1
          (maskD2 isCalleeSavedGprIdx 1
            (maskD3 isCalleeSavedGprIdx 1 (maskD4Clear isCalleeSavedGprIdx 1) (maskD4KeepHi isCalleeSavedGprIdx 9))
            (maskD3 isCalleeSavedGprIdx 5 (maskD4KeepHi isCalleeSavedGprIdx 5) (maskD4KeepHi isCalleeSavedGprIdx 13)))
          (maskD2 isCalleeSavedGprIdx 3
            (maskD3 isCalleeSavedGprIdx 3 (maskD4KeepHi isCalleeSavedGprIdx 3) (maskD4KeepHi isCalleeSavedGprIdx 11))
            (maskD3 isCalleeSavedGprIdx 7 (maskD4KeepHi isCalleeSavedGprIdx 7) (maskD4Clear isCalleeSavedGprIdx 15)))
          r)
  | t => maskRegTreeAux isCalleeSavedGprIdx 0 1 t

@[expose] def maskGprFixedX18 {α : Type} : RegTree (Option α) → RegTree (Option α)
  | .node l r =>
      let keep := isCalleeSavedGprIdxFor .fixedX18
      .node
        (maskD1 keep 0
          (maskD2 keep 0
            (maskD3 keep 0 (maskD4Clear keep 0) (maskD4KeepHi keep 8))
            (maskD3 keep 4 (maskD4KeepHi keep 4) (maskD4KeepHi keep 12)))
          (maskD2 keep 2
            (maskD3 keep 2 (maskD4KeepHi keep 2) (maskD4KeepHi keep 10))
            (maskD3 keep 6 (maskD4KeepHi keep 6) (maskD4Clear keep 14)))
          l)
        (maskD1 keep 1
          (maskD2 keep 1
            (maskD3 keep 1 (maskD4Clear keep 1) (maskD4KeepHi keep 9))
            (maskD3 keep 5 (maskD4KeepHi keep 5) (maskD4KeepHi keep 13)))
          (maskD2 keep 3
            (maskD3 keep 3 (maskD4KeepHi keep 3) (maskD4KeepHi keep 11))
            (maskD3 keep 7 (maskD4KeepHi keep 7) (maskD4Clear keep 15)))
          r)
  | t => maskRegTreeAux (isCalleeSavedGprIdxFor .fixedX18) 0 1 t

private theorem maskD4Clear_eq {α : Type} (keep : Nat → Bool) (base : Nat)
    (h0 : keep base = false) (h1 : keep (base + 16) = false) (t : RegTree (Option α)) :
    maskD4Clear keep base t = maskRegTreeAux keep base 16 t := by
  cases t with
  | leaf _ => rfl
  | node l r =>
      cases l with
      | node _ _ => rfl
      | leaf _ =>
          cases r with
          | node _ _ => rfl
          | leaf _ => simp [maskD4Clear, maskRegTreeAux, h0, h1]

private theorem maskD4KeepHi_eq {α : Type} (keep : Nat → Bool) (base : Nat)
    (h0 : keep base = false) (h1 : keep (base + 16) = true) (t : RegTree (Option α)) :
    maskD4KeepHi keep base t = maskRegTreeAux keep base 16 t := by
  cases t with
  | leaf _ => rfl
  | node l r =>
      cases l with
      | node _ _ => rfl
      | leaf _ =>
          cases r with
          | node _ _ => rfl
          | leaf _ => simp [maskD4KeepHi, maskRegTreeAux, h0, h1]

private theorem maskD3_eq {α : Type} (keep : Nat → Bool) (base : Nat)
    (f0 f1 : RegTree (Option α) → RegTree (Option α))
    (hf0 : ∀ t, f0 t = maskRegTreeAux keep base 16 t)
    (hf1 : ∀ t, f1 t = maskRegTreeAux keep (base + 8) 16 t) (t : RegTree (Option α)) :
    maskD3 keep base f0 f1 t = maskRegTreeAux keep base 8 t := by
  cases t with
  | leaf _ => rfl
  | node l r => simp only [maskD3, maskRegTreeAux, hf0, hf1]

private theorem maskD2_eq {α : Type} (keep : Nat → Bool) (base : Nat)
    (f0 f1 : RegTree (Option α) → RegTree (Option α))
    (hf0 : ∀ t, f0 t = maskRegTreeAux keep base 8 t)
    (hf1 : ∀ t, f1 t = maskRegTreeAux keep (base + 4) 8 t) (t : RegTree (Option α)) :
    maskD2 keep base f0 f1 t = maskRegTreeAux keep base 4 t := by
  cases t with
  | leaf _ => rfl
  | node l r => simp only [maskD2, maskRegTreeAux, hf0, hf1]

private theorem maskD1_eq {α : Type} (keep : Nat → Bool) (base : Nat)
    (f0 f1 : RegTree (Option α) → RegTree (Option α))
    (hf0 : ∀ t, f0 t = maskRegTreeAux keep base 4 t)
    (hf1 : ∀ t, f1 t = maskRegTreeAux keep (base + 2) 4 t) (t : RegTree (Option α)) :
    maskD1 keep base f0 f1 t = maskRegTreeAux keep base 2 t := by
  cases t with
  | leaf _ => rfl
  | node l r => simp only [maskD1, maskRegTreeAux, hf0, hf1]

private theorem maskGprSysv_eq {α : Type} (t : RegTree (Option α)) :
    maskGprSysv t = maskRegTreeAux isCalleeSavedGprIdx 0 1 t := by
  cases t with
  | leaf _ => rfl
  | node l r =>
      dsimp only [maskGprSysv, maskRegTreeAux]
      congr 1
      · exact maskD1_eq isCalleeSavedGprIdx 0 _ _
          (maskD2_eq isCalleeSavedGprIdx 0 _ _
            (maskD3_eq isCalleeSavedGprIdx 0 _ _ (maskD4Clear_eq isCalleeSavedGprIdx 0 rfl rfl) (maskD4KeepHi_eq isCalleeSavedGprIdx 8 rfl rfl))
            (maskD3_eq isCalleeSavedGprIdx 4 _ _ (maskD4KeepHi_eq isCalleeSavedGprIdx 4 rfl rfl) (maskD4KeepHi_eq isCalleeSavedGprIdx 12 rfl rfl)))
          (maskD2_eq isCalleeSavedGprIdx 2 _ _
            (maskD3_eq isCalleeSavedGprIdx 2 _ _ (maskD4Clear_eq isCalleeSavedGprIdx 2 rfl rfl) (maskD4KeepHi_eq isCalleeSavedGprIdx 10 rfl rfl))
            (maskD3_eq isCalleeSavedGprIdx 6 _ _ (maskD4KeepHi_eq isCalleeSavedGprIdx 6 rfl rfl) (maskD4Clear_eq isCalleeSavedGprIdx 14 rfl rfl)))
          l
      · exact maskD1_eq isCalleeSavedGprIdx 1 _ _
          (maskD2_eq isCalleeSavedGprIdx 1 _ _
            (maskD3_eq isCalleeSavedGprIdx 1 _ _ (maskD4Clear_eq isCalleeSavedGprIdx 1 rfl rfl) (maskD4KeepHi_eq isCalleeSavedGprIdx 9 rfl rfl))
            (maskD3_eq isCalleeSavedGprIdx 5 _ _ (maskD4KeepHi_eq isCalleeSavedGprIdx 5 rfl rfl) (maskD4KeepHi_eq isCalleeSavedGprIdx 13 rfl rfl)))
          (maskD2_eq isCalleeSavedGprIdx 3 _ _
            (maskD3_eq isCalleeSavedGprIdx 3 _ _ (maskD4KeepHi_eq isCalleeSavedGprIdx 3 rfl rfl) (maskD4KeepHi_eq isCalleeSavedGprIdx 11 rfl rfl))
            (maskD3_eq isCalleeSavedGprIdx 7 _ _ (maskD4KeepHi_eq isCalleeSavedGprIdx 7 rfl rfl) (maskD4Clear_eq isCalleeSavedGprIdx 15 rfl rfl)))
          r

private theorem maskGprFixedX18_eq {α : Type} (t : RegTree (Option α)) :
    maskGprFixedX18 t = maskRegTreeAux (isCalleeSavedGprIdxFor .fixedX18) 0 1 t := by
  cases t with
  | leaf _ => rfl
  | node l r =>
      dsimp only [maskGprFixedX18, maskRegTreeAux]
      let k := isCalleeSavedGprIdxFor .fixedX18
      congr 1
      · exact maskD1_eq k 0 _ _
          (maskD2_eq k 0 _ _
            (maskD3_eq k 0 _ _ (maskD4Clear_eq k 0 rfl rfl) (maskD4KeepHi_eq k 8 rfl rfl))
            (maskD3_eq k 4 _ _ (maskD4KeepHi_eq k 4 rfl rfl) (maskD4KeepHi_eq k 12 rfl rfl)))
          (maskD2_eq k 2 _ _
            (maskD3_eq k 2 _ _ (maskD4KeepHi_eq k 2 rfl rfl) (maskD4KeepHi_eq k 10 rfl rfl))
            (maskD3_eq k 6 _ _ (maskD4KeepHi_eq k 6 rfl rfl) (maskD4Clear_eq k 14 rfl rfl)))
          l
      · exact maskD1_eq k 1 _ _
          (maskD2_eq k 1 _ _
            (maskD3_eq k 1 _ _ (maskD4Clear_eq k 1 rfl rfl) (maskD4KeepHi_eq k 9 rfl rfl))
            (maskD3_eq k 5 _ _ (maskD4KeepHi_eq k 5 rfl rfl) (maskD4KeepHi_eq k 13 rfl rfl)))
          (maskD2_eq k 3 _ _
            (maskD3_eq k 3 _ _ (maskD4KeepHi_eq k 3 rfl rfl) (maskD4KeepHi_eq k 11 rfl rfl))
            (maskD3_eq k 7 _ _ (maskD4KeepHi_eq k 7 rfl rfl) (maskD4Clear_eq k 15 rfl rfl)))
          r

@[expose] def clobberForCallFast (st : FnLiftState)
    (flavor : AtomSep.AbiFlavor) (preserveDMask : BitVec 8) : FnLiftState :=
  let gpr' := match flavor with
    | .sysv => maskGprSysv st.gpr
    | .fixedX18 => maskGprFixedX18 st.gpr
    | .goInternal => maskRegTreeAux (isCalleeSavedGprIdxFor .goInternal) 0 1 st.gpr
  let dSaved' := match flavor with
    | .goInternal => 0#8
    | _ => st.dSaved
  let st0 : FnLiftState :=
    { st with gpr := gpr', vreg := RegTree.mk32 none, flags := none, exclMon := none, dSaved := dSaved' }
  match flavor with
  | .goInternal => st0
  | _ =>
    match Nat.beq preserveDMask.toFin.val 0 with
    | true => st0
    | false => preserveCalleeSavedDAux st.vreg preserveDMask SimdCalleeReg.all st0

private theorem clobberForCallFast_eq (st : FnLiftState) (flavor : AtomSep.AbiFlavor)
    (preserveDMask : BitVec 8) :
    clobberForCallFast st flavor preserveDMask = st.clobberForCall flavor preserveDMask := by
  unfold clobberForCallFast FnLiftState.clobberForCall
  cases flavor with
  | goInternal =>
      have hEq : (AtomSep.AbiFlavor.goInternal == AtomSep.AbiFlavor.goInternal) = true := by decide
      simp [hEq]
  | sysv =>
      have hNe : (AtomSep.AbiFlavor.sysv == AtomSep.AbiFlavor.goInternal) = false := by decide
      have hgpr : maskGprSysv st.gpr = maskRegTreeAux (isCalleeSavedGprIdxFor .sysv) 0 1 st.gpr :=
        maskGprSysv_eq st.gpr
      rw [hgpr]
      cases h : Nat.beq preserveDMask.toFin.val 0 with
      | true =>
          have : preserveDMask = 0#8 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true h))
          simp [this, hNe]
      | false =>
          have : preserveDMask ≠ 0#8 := fun heq => Nat.ne_of_beq_eq_false h (congrArg (fun v : BitVec 8 => v.toFin.val) heq)
          simp [beq_false_of_ne this, hNe]
  | fixedX18 =>
      have hNe : (AtomSep.AbiFlavor.fixedX18 == AtomSep.AbiFlavor.goInternal) = false := by decide
      rw [maskGprFixedX18_eq]
      cases h : Nat.beq preserveDMask.toFin.val 0 with
      | true =>
          have : preserveDMask = 0#8 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true h))
          simp [this, hNe]
      | false =>
          have : preserveDMask ≠ 0#8 := fun heq => Nat.ne_of_beq_eq_false h (congrArg (fun v : BitVec 8 => v.toFin.val) heq)
          simp [beq_false_of_ne this, hNe]

/-! ## 4. Fast Direct Frame-Slot & Addressing-Mode Helpers -/

@[expose] def isFrameBaseRegFast : Reg → Bool
  | .sp => true
  | .gpr idx => Nat.beq idx.toFin.val 29
  | .xzr => false

@[expose] def resolveDirectPrivateSlotFast (lay : FrameLayout) (rn : Reg) (st : FnLiftState)
    (imm : BitVec 64) (width : Nat) : Option Nat :=
  match isFrameBaseRegFast rn with
  | false => none
  | true =>
      match readRegSymFast st rn with
      | some (.entrySp baseOff) =>
          let effOff : Int := baseOff + imm.toInt
          match fastIntBle st.spOff effOff with
          | false => none
          | true =>
              match Int.ofNat lay.frameSize + effOff with
              | .ofNat rel => findSlotExactFastAux rel width lay.regions
              | .negSucc _ => none
      | _ => none

@[expose] def resolveDirectPrivateSlotPairFast (lay : FrameLayout) (rn : Reg) (st : FnLiftState)
    (imm : BitVec 64) : Option (Nat × Nat) :=
  match isFrameBaseRegFast rn with
  | false => none
  | true =>
      match readRegSymFast st rn with
      | some (.entrySp baseOff) =>
          let effOff : Int := baseOff + imm.toInt
          match fastIntBle st.spOff effOff with
          | false => none
          | true =>
              match Int.ofNat lay.frameSize + effOff with
              | .ofNat rel =>
                  match findSlotExactFastAux rel 8 lay.regions with
                  | none => none
                  | some s1 =>
                      match findSlotExactFastAux (rel + 8) 8 lay.regions with
                      | some s2 => some (s1, s2)
                      | none => none
              | .negSucc _ => none
      | _ => none

@[expose] def resolveDirectStackArgFast (lay : FrameLayout) (rn : Reg) (st : FnLiftState)
    (imm : BitVec 64) (width : Nat) : Option (Nat × Nat) :=
  match isFrameBaseRegFast rn with
  | false => none
  | true =>
      match readRegSymFast st rn with
      | some (.entrySp baseOff) =>
          match baseOff + imm.toInt with
          | .ofNat offNat =>
              let slotIdx := offNat / 8
              let byteOff := offNat % 8
              match Nat.blt slotIdx (lay.stackArgsBytes / 8) with
              | true =>
                  match Nat.ble (byteOff + width) 8 with
                  | true => some (slotIdx, byteOff)
                  | false => none
              | false => none
          | .negSucc _ => none
      | _ => none

@[expose] def resolveDirectStackArgPairFast (lay : FrameLayout) (rn : Reg) (st : FnLiftState)
    (imm : BitVec 64) : Option (Nat × Nat) :=
  match isFrameBaseRegFast rn with
  | false => none
  | true =>
      match readRegSymFast st rn with
      | some (.entrySp baseOff) =>
          match baseOff + imm.toInt with
          | .ofNat offNat =>
              match Nat.beq (Nat.land offNat 7) 0 with
              | false => none
              | true =>
                  let slotIdx := offNat / 8
                  match Nat.blt (slotIdx + 1) (lay.stackArgsBytes / 8) with
                  | true => some (slotIdx, slotIdx + 1)
                  | false => none
          | .negSucc _ => none
      | _ => none

private theorem isFrameBaseRegFast_eq (rn : Reg) :
    isFrameBaseRegFast rn =
      (match rn with | .sp => true | .gpr idx => idx == 29#5 | .xzr => false) := by
  cases rn with
  | sp | xzr => rfl
  | gpr idx =>
      dsimp only [isFrameBaseRegFast]
      cases h : Nat.beq idx.toFin.val 29 with
      | true =>
          have : idx = 29#5 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true h))
          rw [this]; rfl
      | false =>
          have : idx ≠ 29#5 := fun heq => Nat.ne_of_beq_eq_false h (congrArg (fun v : BitVec 5 => v.toFin.val) heq)
          exact (beq_false_of_ne this).symm

private theorem resolveDirectPrivateSlotFast_eq (lay : FrameLayout) (rn : Reg) (st : FnLiftState)
    (imm : BitVec 64) (width : Nat) :
    resolveDirectPrivateSlotFast lay rn st imm width = resolveDirectPrivateSlot lay rn st imm width := by
  dsimp only [resolveDirectPrivateSlotFast, resolveDirectPrivateSlot]
  rw [isFrameBaseRegFast_eq, readRegSymFast_eq]
  cases rn with
  | xzr => rfl
  | sp =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, FnLiftState.readRegSym]
      rw [fastIntBle_eq]
      cases decide (st.spOff ≤ st.spOff + imm.toInt) with
      | false => simp
      | true =>
          simp only [Bool.true_and]
          cases h : Int.ofNat lay.frameSize + (st.spOff + imm.toInt) with
          | ofNat rel =>
              have hnn : 0 ≤ Int.ofNat rel := Int.natCast_nonneg rel
              have htn : (Int.ofNat rel).toNat = rel := rfl
              simp only [hnn, decide_true, ↓reduceIte, htn, FrameLayout.findSlotExact, findSlotExactFastAux_eq]
          | negSucc k =>
              have hnn : ¬(0 ≤ Int.negSucc k) := by omega
              simp [hnn]
  | gpr idx =>
      dsimp only []
      by_cases h29 : (idx == 29#5) = true
      · simp only [h29, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases st.readRegSym (.gpr idx) with
        | none => rfl
        | some sv =>
            cases sv with
            | entrySp baseOff =>
                dsimp only []
                rw [fastIntBle_eq]
                cases decide (st.spOff ≤ baseOff + imm.toInt) with
                | false => simp
                | true =>
                    simp only [Bool.true_and]
                    cases h : Int.ofNat lay.frameSize + (baseOff + imm.toInt) with
                    | ofNat rel =>
                        have hnn : 0 ≤ Int.ofNat rel := Int.natCast_nonneg rel
                        have htn : (Int.ofNat rel).toNat = rel := rfl
                        simp only [hnn, decide_true, ↓reduceIte, htn, FrameLayout.findSlotExact,
                          findSlotExactFastAux_eq]
                    | negSucc k =>
                        have hnn : ¬(0 ≤ Int.negSucc k) := by omega
                        simp [hnn]
            | _ => rfl
      · have hne : (idx == 29#5) = false := Bool.eq_false_iff.mpr h29
        simp [hne]

private theorem resolveDirectPrivateSlotPairFast_eq (lay : FrameLayout) (rn : Reg) (st : FnLiftState)
    (imm : BitVec 64) :
    resolveDirectPrivateSlotPairFast lay rn st imm = resolveDirectPrivateSlotPair lay rn st imm := by
  dsimp only [resolveDirectPrivateSlotPairFast, resolveDirectPrivateSlotPair]
  rw [isFrameBaseRegFast_eq, readRegSymFast_eq]
  cases rn with
  | xzr => rfl
  | sp =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, FnLiftState.readRegSym]
      rw [fastIntBle_eq]
      cases decide (st.spOff ≤ st.spOff + imm.toInt) with
      | false => simp
      | true =>
          simp only [Bool.true_and]
          cases h : Int.ofNat lay.frameSize + (st.spOff + imm.toInt) with
          | ofNat rel =>
              have hnn : 0 ≤ Int.ofNat rel := Int.natCast_nonneg rel
              have htn : (Int.ofNat rel).toNat = rel := rfl
              simp only [hnn, decide_true, ↓reduceIte, htn, FrameLayout.findSlotExact, findSlotExactFastAux_eq]
              cases FrameLayout.findSlotExactAux rel 8 lay.regions with
              | none => rfl
              | some s1 => cases FrameLayout.findSlotExactAux (rel + 8) 8 lay.regions <;> rfl
          | negSucc k =>
              have hnn : ¬(0 ≤ Int.negSucc k) := by omega
              simp [hnn]
  | gpr idx =>
      dsimp only []
      by_cases h29 : (idx == 29#5) = true
      · simp only [h29, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases st.readRegSym (.gpr idx) with
        | none => rfl
        | some sv =>
            cases sv with
            | entrySp baseOff =>
                dsimp only []
                rw [fastIntBle_eq]
                cases decide (st.spOff ≤ baseOff + imm.toInt) with
                | false => simp
                | true =>
                    simp only [Bool.true_and]
                    cases h : Int.ofNat lay.frameSize + (baseOff + imm.toInt) with
                    | ofNat rel =>
                        have hnn : 0 ≤ Int.ofNat rel := Int.natCast_nonneg rel
                        have htn : (Int.ofNat rel).toNat = rel := rfl
                        simp only [hnn, decide_true, ↓reduceIte, htn, FrameLayout.findSlotExact,
                          findSlotExactFastAux_eq]
                        cases FrameLayout.findSlotExactAux rel 8 lay.regions with
                        | none => rfl
                        | some s1 => cases FrameLayout.findSlotExactAux (rel + 8) 8 lay.regions <;> rfl
                    | negSucc k =>
                        have hnn : ¬(0 ≤ Int.negSucc k) := by omega
                        simp [hnn]
            | _ => rfl
      · have hne : (idx == 29#5) = false := Bool.eq_false_iff.mpr h29
        simp [hne]

private theorem resolveDirectStackArgFast_eq (lay : FrameLayout) (rn : Reg) (st : FnLiftState)
    (imm : BitVec 64) (width : Nat) :
    resolveDirectStackArgFast lay rn st imm width = resolveDirectStackArg lay rn st imm width := by
  dsimp only [resolveDirectStackArgFast, resolveDirectStackArg]
  rw [isFrameBaseRegFast_eq, readRegSymFast_eq]
  cases rn with
  | xzr => rfl
  | sp =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, FnLiftState.readRegSym]
      cases h : st.spOff + imm.toInt with
      | ofNat offNat =>
          have hnn : 0 ≤ Int.ofNat offNat := Int.natCast_nonneg offNat
          have htn : (Int.ofNat offNat).toNat = offNat := rfl
          simp only [hnn, decide_true, ↓reduceIte, htn, FrameLayout.numStackArgs,
            nat_blt_eq_decide', nat_ble_eq_decide']
          cases decide (offNat / 8 < lay.stackArgsBytes / 8) <;>
          cases decide (offNat % 8 + width ≤ 8) <;> simp
      | negSucc k =>
          have hnn : ¬(0 ≤ Int.negSucc k) := by omega
          simp [hnn]
  | gpr idx =>
      dsimp only []
      by_cases h29 : (idx == 29#5) = true
      · simp only [h29, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases st.readRegSym (.gpr idx) with
        | none => rfl
        | some sv =>
            cases sv with
            | entrySp baseOff =>
                dsimp only []
                cases h : baseOff + imm.toInt with
                | ofNat offNat =>
                    have hnn : 0 ≤ Int.ofNat offNat := Int.natCast_nonneg offNat
                    have htn : (Int.ofNat offNat).toNat = offNat := rfl
                    simp only [hnn, decide_true, ↓reduceIte, htn, FrameLayout.numStackArgs,
                      nat_blt_eq_decide', nat_ble_eq_decide']
                    cases decide (offNat / 8 < lay.stackArgsBytes / 8) <;>
                    cases decide (offNat % 8 + width ≤ 8) <;> simp
                | negSucc k =>
                    have hnn : ¬(0 ≤ Int.negSucc k) := by omega
                    simp [hnn]
            | _ => rfl
      · have hne : (idx == 29#5) = false := Bool.eq_false_iff.mpr h29
        simp [hne]

private theorem resolveDirectStackArgPairFast_eq (lay : FrameLayout) (rn : Reg) (st : FnLiftState)
    (imm : BitVec 64) :
    resolveDirectStackArgPairFast lay rn st imm = resolveDirectStackArgPair lay rn st imm := by
  dsimp only [resolveDirectStackArgPairFast, resolveDirectStackArgPair]
  rw [isFrameBaseRegFast_eq, readRegSymFast_eq]
  cases rn with
  | xzr => rfl
  | sp =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, FnLiftState.readRegSym]
      cases h : st.spOff + imm.toInt with
      | ofNat offNat =>
          have hnn : 0 ≤ Int.ofNat offNat := Int.natCast_nonneg offNat
          have htn : (Int.ofNat offNat).toNat = offNat := rfl
          have hmod : Nat.beq (Nat.land offNat 7) 0 = (Int.ofNat offNat % 8 == 0) :=
            fastIntMod8Zero_eq (Int.ofNat offNat)
          simp only [hmod, hnn, decide_true, Bool.true_and, FrameLayout.numStackArgs, nat_blt_eq_decide']
          cases (Int.ofNat offNat % 8 == 0) with
          | false => simp
          | true =>
              simp only [↓reduceIte, htn]
              cases decide (offNat / 8 + 1 < lay.stackArgsBytes / 8) <;> simp
      | negSucc k =>
          have hnn : ¬(0 ≤ Int.negSucc k) := by omega
          simp [hnn]
  | gpr idx =>
      dsimp only []
      by_cases h29 : (idx == 29#5) = true
      · simp only [h29, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases st.readRegSym (.gpr idx) with
        | none => rfl
        | some sv =>
            cases sv with
            | entrySp baseOff =>
                dsimp only []
                cases h : baseOff + imm.toInt with
                | ofNat offNat =>
                    have hnn : 0 ≤ Int.ofNat offNat := Int.natCast_nonneg offNat
                    have htn : (Int.ofNat offNat).toNat = offNat := rfl
                    have hmod : Nat.beq (Nat.land offNat 7) 0 = (Int.ofNat offNat % 8 == 0) :=
                      fastIntMod8Zero_eq (Int.ofNat offNat)
                    simp only [hmod, hnn, decide_true, Bool.true_and, FrameLayout.numStackArgs,
                      nat_blt_eq_decide']
                    cases (Int.ofNat offNat % 8 == 0) with
                    | false => simp
                    | true =>
                        simp only [↓reduceIte, htn]
                        cases decide (offNat / 8 + 1 < lay.stackArgsBytes / 8) <;> simp
                | negSucc k =>
                    have hnn : ¬(0 ≤ Int.negSucc k) := by omega
                    simp [hnn]
            | _ => rfl
      · have hne : (idx == 29#5) = false := Bool.eq_false_iff.mpr h29
        simp [hne]

private theorem resolveDirectPrivateSlot_of_not_fb {lay : FrameLayout} {rn : Reg} {st : FnLiftState}
    {imm : BitVec 64} {w : Nat} (hfb : isFrameBaseRegFast rn = false) :
    resolveDirectPrivateSlot lay rn st imm w = none := by
  rw [← resolveDirectPrivateSlotFast_eq]; simp [resolveDirectPrivateSlotFast, hfb]

private theorem resolveDirectPrivateSlotPair_of_not_fb {lay : FrameLayout} {rn : Reg} {st : FnLiftState}
    {imm : BitVec 64} (hfb : isFrameBaseRegFast rn = false) :
    resolveDirectPrivateSlotPair lay rn st imm = none := by
  rw [← resolveDirectPrivateSlotPairFast_eq]; simp [resolveDirectPrivateSlotPairFast, hfb]

private theorem resolveDirectStackArg_of_not_fb {lay : FrameLayout} {rn : Reg} {st : FnLiftState}
    {imm : BitVec 64} {w : Nat} (hfb : isFrameBaseRegFast rn = false) :
    resolveDirectStackArg lay rn st imm w = none := by
  rw [← resolveDirectStackArgFast_eq]; simp [resolveDirectStackArgFast, hfb]

private theorem resolveDirectStackArgPair_of_not_fb {lay : FrameLayout} {rn : Reg} {st : FnLiftState}
    {imm : BitVec 64} (hfb : isFrameBaseRegFast rn = false) :
    resolveDirectStackArgPair lay rn st imm = none := by
  rw [← resolveDirectStackArgPairFast_eq]; simp [resolveDirectStackArgPairFast, hfb]

/-- Single-lookup fast addressing-mode lifter (avoids reading `rn` twice on `.Offset`/`.UnscaledOffset`,
    avoids `BEq BitVec 64`, and avoids `do`/`Bind.bind`). -/
@[expose] def liftFnAddrOffsetFast (lay : FrameLayout) (st : FnLiftState) (rn : Reg) (imm : BitVec 64) :
    Option (Nat × Option (Reg × Nat) × FnLiftState) :=
  let finish (baseId : Nat) (st1 : FnLiftState) : Option (Nat × Option (Reg × Nat) × FnLiftState) :=
    match Nat.beq imm.toFin.val 0 with
    | true => some (baseId, none, st1)
    | false =>
        let (immId, st2) := st1.emit0 (.const64 imm)
        let (addrId, st3) := st2.emit2 .add64 baseId immId
        some (addrId, none, st3)
  let handleEntrySp (baseOff : Int) : Option (Nat × Option (Reg × Nat) × FnLiftState) :=
    let targetOff : Int := baseOff + imm.toInt
    let matTarget := materializeEntrySpFast lay st targetOff
    match Nat.beq imm.toFin.val 0 with
    | true =>
        match matTarget with
        | some (addrId, st1) => some (addrId, none, st1)
        | none =>
            match materializeEntrySpFast lay st baseOff with
            | some (baseId, st1) => finish baseId st1
            | none => none
    | false =>
        let matBase := materializeEntrySpFast lay st baseOff
        match isSameEntrySpAlloca matBase matTarget with
        | true =>
            match matBase with
            | some (baseId, st1) => finish baseId st1
            | none => none
        | false =>
            match matTarget with
            | some (addrId, st1) => some (addrId, none, st1)
            | none =>
                match matBase with
                | some (baseId, st1) => finish baseId st1
                | none => none
  match rn with
  | .gpr idx =>
      match Nat.blt idx.toFin.val 31 with
      | false => none
      | true =>
          match st.gpr.get idx.toFin.val with
          | some (.ssa id .i64) => finish id st
          | some (.ssa id .i32) =>
              let (zId, st1) := st.emit1 .zext32to64 id
              finish zId st1
          | some (.entrySp baseOff) => handleEntrySp baseOff
          | some (.ssa _ _) => none
          | some _ =>
              let (uId, st1) := st.pushOp .undef64
              finish uId st1
          | none => none
  | .sp => handleEntrySp st.spOff
  | .xzr =>
      let (zId, st1) := st.emit0 (.const64 0#64)
      finish zId st1

@[expose] def liftFnAddrModeFast (lay : FrameLayout) (st : FnLiftState) (addr : AddrMode) :
    Option (Nat × Option (Reg × Nat) × FnLiftState) :=
  match addr with
  | .Offset rn imm | .UnscaledOffset rn imm => liftFnAddrOffsetFast lay st rn imm
  | .PreIndex rn imm =>
      match rn with
      | .sp => none
      | _ =>
          match readReg64Fast lay st rn with
          | none => none
          | some (baseId, st1) =>
              let (immId, st2) := st1.emit0 (.const64 imm)
              let (addrId, st3) := st2.emit2 .add64 baseId immId
              some (addrId, some (rn, addrId), st3)
  | .PostIndex rn imm =>
      match rn with
      | .sp => none
      | _ =>
          match readReg64Fast lay st rn with
          | none => none
          | some (baseId, st1) =>
              let (immId, st2) := st1.emit0 (.const64 imm)
              let (wbId, st3) := st2.emit2 .add64 baseId immId
              some (baseId, some (rn, wbId), st3)
  | .RegOffset rn rm ext shiftAmt =>
      match Nat.ble shiftAmt 4 with
      | false => none
      | true =>
          match ext with
          | .UXTX | .SXTX =>
              match readReg64Fast lay st rn with
              | none => none
              | some (baseId, st1) =>
                  match readReg64Fast lay st1 rm with
                  | none => none
                  | some (rmId, st2) =>
                      let (offId, st3) := match Nat.beq shiftAmt 0 with
                        | true => (rmId, st2)
                        | false => st2.emit1 (.shl64Imm shiftAmt) rmId
                      let (addrId, st4) := st3.emit2 .add64 baseId offId
                      some (addrId, none, st4)
          | .UXTW =>
              match readReg64Fast lay st rn with
              | none => none
              | some (baseId, st1) =>
                  match readReg32Fast st1 rm with
                  | none => none
                  | some (idx32Id, st2) =>
                      let (idx64Id, st3) := st2.emit1 .zext32to64 idx32Id
                      let (offId, st4) := match Nat.beq shiftAmt 0 with
                        | true => (idx64Id, st3)
                        | false => st3.emit1 (.shl64Imm shiftAmt) idx64Id
                      let (addrId, st5) := st4.emit2 .add64 baseId offId
                      some (addrId, none, st5)
          | .SXTW =>
              match readReg64Fast lay st rn with
              | none => none
              | some (baseId, st1) =>
                  match readReg32Fast st1 rm with
                  | none => none
                  | some (idx32Id, st2) =>
                      let (idx64Id, st3) := st2.emit1 .sext32to64 idx32Id
                      let (offId, st4) := match Nat.beq shiftAmt 0 with
                        | true => (idx64Id, st3)
                        | false => st3.emit1 (.shl64Imm shiftAmt) idx64Id
                      let (addrId, st5) := st4.emit2 .add64 baseId offId
                      some (addrId, none, st5)
          | _ => none

private theorem imm64_beq_zero (imm : BitVec 64) :
    Nat.beq imm.toFin.val 0 = (imm == 0#64) := by
  cases h : Nat.beq imm.toFin.val 0 with
  | true =>
      have : imm = 0#64 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true h))
      simp [this]
  | false =>
      have : imm ≠ 0#64 := fun heq => Nat.ne_of_beq_eq_false h (congrArg (fun v : BitVec 64 => v.toFin.val) heq)
      exact (beq_false_of_ne this).symm

private theorem liftFnAddrOffsetFast_eq (lay : FrameLayout) (st : FnLiftState) (rn : Reg) (imm : BitVec 64) :
    liftFnAddrOffsetFast lay st rn imm = liftFnAddrMode lay st (.Offset rn imm) := by
  dsimp only [liftFnAddrOffsetFast, liftFnAddrMode]
  simp only [materializeEntrySpFast_eq, imm64_beq_zero, Bind.bind, Option.bind]
  cases rn with
  | xzr =>
      simp only [FnLiftState.readRegSym, FnLiftState.readReg64]
      cases (imm == 0#64) <;> rfl
  | sp =>
      dsimp only [FnLiftState.readRegSym, FnLiftState.readReg64, bne]
      by_cases himm : (imm == 0#64) = true
      · simp only [himm, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        cases materializeEntrySp lay st (st.spOff + imm.toInt) with
        | some p => rfl
        | none => cases materializeEntrySp lay st st.spOff <;> rfl
      · have hne : (imm == 0#64) = false := Bool.eq_false_iff.mpr himm
        simp only [hne, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        cases isSameEntrySpAlloca (materializeEntrySp lay st st.spOff) (materializeEntrySp lay st (st.spOff + imm.toInt)) with
        | true =>
            simp only [↓reduceIte]
            cases materializeEntrySp lay st st.spOff <;> rfl
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases materializeEntrySp lay st (st.spOff + imm.toInt) with
            | some p => rfl
            | none => cases materializeEntrySp lay st st.spOff <;> rfl
  | gpr idx =>
      have hto : idx.toFin.val = idx.toNat := rfl
      simp only [FnLiftState.readRegSym, FnLiftState.readReg64, hto, nat_blt_eq_decide']
      cases decide (idx.toNat < 31) with
      | false => rfl
      | true =>
          simp only [↓reduceIte]
          cases st.gpr.get idx.toNat with
          | none => rfl
          | some sv =>
              cases sv with
              | ssa id ty =>
                  cases ty with
                  | i64 => cases (imm == 0#64) <;> rfl
                  | i32 => cases (imm == 0#64) <;> rfl
                  | v128 | flags => rfl
              | entrySp baseOff =>
                  simp only [bne]
                  cases (imm == 0#64) with
                  | true =>
                      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, materialize64]
                      cases materializeEntrySp lay st (baseOff + imm.toInt) with
                      | some p => rfl
                      | none => cases materializeEntrySp lay st baseOff <;> rfl
                  | false =>
                      simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, materialize64]
                      cases isSameEntrySpAlloca (materializeEntrySp lay st baseOff) (materializeEntrySp lay st (baseOff + imm.toInt)) with
                      | true =>
                          simp only [↓reduceIte]
                          cases materializeEntrySp lay st baseOff <;> rfl
                      | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte]
                          cases materializeEntrySp lay st (baseOff + imm.toInt) with
                          | some p => rfl
                          | none => cases materializeEntrySp lay st baseOff <;> rfl
              | savedCallee _ | savedD _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ | codeTarget _ _ _ =>
                  cases (imm == 0#64) <;> rfl

private theorem liftFnAddrModeFast_eq (lay : FrameLayout) (st : FnLiftState) (addr : AddrMode) :
    liftFnAddrModeFast lay st addr = liftFnAddrMode lay st addr := by
  cases addr with
  | Offset rn imm => exact liftFnAddrOffsetFast_eq lay st rn imm
  | UnscaledOffset rn imm => exact liftFnAddrOffsetFast_eq lay st rn imm
  | PreIndex rn imm =>
      unfold liftFnAddrModeFast liftFnAddrMode
      simp only [readReg64Fast_eq, Bind.bind, Option.bind]
      cases rn with
      | sp => rfl
      | gpr _ | xzr =>
          simp only [show (Reg.gpr _ == Reg.sp) = false from rfl, show (Reg.xzr == Reg.sp) = false from rfl,
            Bool.false_eq_true, ↓reduceIte]
          cases st.readReg64 lay _ <;> rfl
  | PostIndex rn imm =>
      unfold liftFnAddrModeFast liftFnAddrMode
      simp only [readReg64Fast_eq, Bind.bind, Option.bind]
      cases rn with
      | sp => rfl
      | gpr _ | xzr =>
          simp only [show (Reg.gpr _ == Reg.sp) = false from rfl, show (Reg.xzr == Reg.sp) = false from rfl,
            Bool.false_eq_true, ↓reduceIte]
          cases st.readReg64 lay _ <;> rfl
  | RegOffset rn rm ext shiftAmt =>
      dsimp only [liftFnAddrModeFast, liftFnAddrMode]
      simp only [nat_ble_eq_decide', readReg64Fast_eq, readReg32Fast_eq, Bind.bind, Option.bind]
      cases ext <;> cases decide (shiftAmt ≤ 4) <;> try rfl
      all_goals
        simp only [↓reduceIte]
        cases st.readReg64 lay rn with
        | none => rfl
        | some p1 =>
            rcases p1 with ⟨bId, st1⟩
            dsimp only []
            first
            | cases st1.readReg64 lay rm with
              | none => rfl
              | some p2 =>
                  dsimp only []
                  rw [nat_beq_eq_beq]
                  cases (shiftAmt == 0) <;> rfl
            | cases st1.readReg32 rm with
              | none => rfl
              | some p2 =>
                  dsimp only []
                  rw [nat_beq_eq_beq]
                  cases (shiftAmt == 0) <;> rfl

/-! ## 5. Fast Closed-Branch Instruction Lifters -/

@[expose] def liftFnShiftImmFast (st : FnLiftState) (w : RegWidth) (sh : ShiftType) (amt : Nat)
    (rmId : Nat) (allowRor : Bool) : Option (Nat × FnLiftState) :=
  match sh, allowRor with
  | .ROR, false => none
  | _, _ =>
      match Nat.beq amt 0 with
      | true => some (rmId, st)
      | false =>
          match w, sh with
          | .W64, .LSL => some (st.emit1 (.shl64Imm amt) rmId)
          | .W64, .LSR => some (st.emit1 (.lsr64Imm amt) rmId)
          | .W64, .ASR => some (st.emit1 (.asr64Imm amt) rmId)
          | .W64, .ROR =>
              let (kId, st1) := st.emit0 (.const64 (BitVec.ofNat 64 (Nat.land amt 63)))
              some (st1.emit2 .ror64 rmId kId)
          | .W32, .LSL => some (st.emit1 (.shl32Imm amt) rmId)
          | .W32, .LSR => some (st.emit1 (.lsr32Imm amt) rmId)
          | .W32, .ASR => some (st.emit1 (.asr32Imm amt) rmId)
          | .W32, .ROR =>
              let (kId, st1) := st.emit0 (.const32 (BitVec.ofNat 32 (Nat.land amt 31)))
              some (st1.emit2 .ror32 rmId kId)

private theorem liftFnShiftImmFast_eq (st : FnLiftState) (w : RegWidth) (sh : ShiftType)
    (amt rmId : Nat) (allowRor : Bool) :
    liftFnShiftImmFast st w sh amt rmId allowRor = liftFnShiftImm st w sh amt rmId allowRor := by
  have h63 : Nat.land amt 63 = amt % 64 := by
    change amt &&& (2 ^ 6 - 1) = amt % 2 ^ 6; exact Nat.and_two_pow_sub_one_eq_mod amt 6
  have h31 : Nat.land amt 31 = amt % 32 := by
    change amt &&& (2 ^ 5 - 1) = amt % 2 ^ 5; exact Nat.and_two_pow_sub_one_eq_mod amt 5
  unfold liftFnShiftImmFast liftFnShiftImm
  cases sh <;> cases allowRor <;> try rfl
  all_goals
    simp only [h63, h31]
    cases h : Nat.beq amt 0 with
    | true => change some (rmId, st) = if (amt == 0) = true then some (rmId, st) else _; rw [← nat_beq_eq_beq, h]; rfl
    | false =>
        change _ = if (amt == 0) = true then some (rmId, st) else _
        rw [← nat_beq_eq_beq, h]; cases w <;> rfl

@[expose] def liftInstNopFast (_lay : FrameLayout) (st : FnLiftState)
    (_flavor : AtomSep.AbiFlavor) (_stackArgs : List (Option Nat)) : Option FnLiftState :=
  some st

@[expose] def liftInstHintFast (imm : BitVec 7) (_lay : FrameLayout) (st : FnLiftState)
    (_flavor : AtomSep.AbiFlavor) (_stackArgs : List (Option Nat)) : Option FnLiftState :=
  if isPureNopHint imm then some st else none

@[expose] def liftInstBarrierFast (op2 : BitVec 3)
    (_lay : FrameLayout) (st : FnLiftState) (_flavor : AtomSep.AbiFlavor) (_stackArgs : List (Option Nat)) :
    Option FnLiftState :=
  match Nat.beq op2.toFin.val 2 with
  | true => some { st with exclMon := none }
  | false => some st

@[expose] def liftInstMoveWideFast (w : RegWidth) (op : MoveWideOp) (rd : Reg) (imm16 : BitVec 16) (hw : Nat)
    (lay : FrameLayout) (st : FnLiftState) (_flavor : AtomSep.AbiFlavor) (_stackArgs : List (Option Nat)) :
    Option FnLiftState :=
  let shiftedNat := Nat.shiftLeft imm16.toFin.val hw
  let shifted : BitVec 64 := BitVec.ofNat 64 shiftedNat
  match w, op with
  | .W64, .MOVZ =>
      let (id, st1) := st.emit0 (.const64 shifted)
      writeGprFast st1 rd (.ssa id .i64)
  | .W32, .MOVZ =>
      let (id, st1) := st.emit0 (.const32 (BitVec.ofNat 32 shiftedNat))
      writeGprFast st1 rd (.ssa id .i32)
  | .W64, .MOVN =>
      let (id, st1) := st.emit0 (.const64 (~~~shifted))
      writeGprFast st1 rd (.ssa id .i64)
  | .W32, .MOVN =>
      let (id, st1) := st.emit0 (.const32 ((~~~shifted).truncate 32))
      writeGprFast st1 rd (.ssa id .i32)
  | .W64, .MOVK =>
      match readReg64Fast lay st rd with
      | none => none
      | some (oldId, st1) =>
          let mask : BitVec 64 := ~~~(BitVec.ofNat 64 (Nat.shiftLeft 0xffff hw))
          let (maskId, st2) := st1.emit0 (.const64 mask)
          let (clearedId, st3) := st2.emit2 .and64 oldId maskId
          let (insId, st4) := st3.emit0 (.const64 shifted)
          let (resId, st5) := st4.emit2 .or64 clearedId insId
          writeGprFast st5 rd (.ssa resId .i64)
  | .W32, .MOVK =>
      match readReg32Fast st rd with
      | none => none
      | some (oldId, st1) =>
          let mask : BitVec 32 := (~~~(BitVec.ofNat 64 (Nat.shiftLeft 0xffff hw))).truncate 32
          let (maskId, st2) := st1.emit0 (.const32 mask)
          let (clearedId, st3) := st2.emit2 .and32 oldId maskId
          let (insId, st4) := st3.emit0 (.const32 (BitVec.ofNat 32 shiftedNat))
          let (resId, st5) := st4.emit2 .or32 clearedId insId
          writeGprFast st5 rd (.ssa resId .i32)

@[expose] def liftInstAddSubImmGenFast (lay : FrameLayout) (st : FnLiftState)
    (w : RegWidth) (op : AddSubOp) (rd rn : Reg) (imm12 : BitVec 12) (shift12 : Bool) :
    Option FnLiftState :=
  let immNat := match shift12 with | true => Nat.shiftLeft imm12.toFin.val 12 | false => imm12.toFin.val
  match w with
  | .W64 =>
      match readReg64Fast lay st rn with
      | none => none
      | some (rnId, st1) =>
          let (immId, st2) := st1.emit0 (.const64 (BitVec.ofNat 64 immNat))
          let (resId, st3) := st2.emit2 (match op with | .ADD | .ADDS => .add64 | .SUB | .SUBS => .sub64) rnId immId
          let st4 := match op with
            | .ADDS => let (fId, s) := st3.emit2 .addFlags64 rnId immId; { s with flags := some fId }
            | .SUBS => let (fId, s) := st3.emit2 .subFlags64 rnId immId; { s with flags := some fId }
            | .ADD | .SUB => st3
          writeGprFast st4 rd (.ssa resId .i64)
  | .W32 =>
      match readReg32Fast st rn with
      | none => none
      | some (rnId, st1) =>
          let (immId, st2) := st1.emit0 (.const32 (BitVec.ofNat 32 immNat))
          let (resId, st3) := st2.emit2 (match op with | .ADD | .ADDS => .add32 | .SUB | .SUBS => .sub32) rnId immId
          let st4 := match op with
            | .ADDS => let (fId, s) := st3.emit2 .addFlags32 rnId immId; { s with flags := some fId }
            | .SUBS => let (fId, s) := st3.emit2 .subFlags32 rnId immId; { s with flags := some fId }
            | .ADD | .SUB => st3
          writeGprFast st4 rd (.ssa resId .i32)

@[expose] def liftInstAddSubImmFast (w : RegWidth) (op : AddSubOp) (rd rn : Reg)
    (imm12 : BitVec 12) (shift12 : Bool) (lay : FrameLayout) (st : FnLiftState)
    (_flavor : AtomSep.AbiFlavor) (_stackArgs : List (Option Nat)) : Option FnLiftState :=
  match w with
  | .W32 => liftInstAddSubImmGenFast lay st .W32 op rd rn imm12 shift12
  | .W64 =>
      match op with
      | .ADDS | .SUBS => liftInstAddSubImmGenFast lay st .W64 op rd rn imm12 shift12
      | .ADD | .SUB =>
          match rd with
          | .xzr => liftInstAddSubImmGenFast lay st .W64 op .xzr rn imm12 shift12
          | _ =>
              match readRegSymFast st rn with
              | some (.entrySp baseOff) =>
                  let immVal := match shift12 with
                    | true => Nat.shiftLeft imm12.toFin.val 12
                    | false => imm12.toFin.val
                  let newOff : Int := match op with
                    | .ADD => baseOff + Int.ofNat immVal
                    | .SUB => baseOff - Int.ofNat immVal
                    | _ => baseOff
                  match fastIntBle (fastNegNat lay.frameSize) newOff && fastIntBle newOff 0 with
                  | false => none
                  | true =>
                      match rd with
                      | .sp =>
                          match fastIntMod16Zero newOff with
                          | true => some { st with spOff := newOff }
                          | false => none
                      | .gpr _ => writeGprFast st rd (.entrySp newOff)
                      | .xzr => none
              | _ => liftInstAddSubImmGenFast lay st .W64 op rd rn imm12 shift12

@[expose] def liftInstAddSubShiftGenFast (lay : FrameLayout) (st : FnLiftState)
    (w : RegWidth) (op : AddSubOp) (rd rn rm : Reg) (sh : ShiftType) (amt : Nat) :
    Option FnLiftState :=
  match w with
  | .W64 =>
      match readReg64Fast lay st rn with
      | none => none
      | some (rnId, st1) =>
          match readReg64Fast lay st1 rm with
          | none => none
          | some (rmId, st2) =>
              match liftFnShiftImmFast st2 .W64 sh amt rmId false with
              | none => none
              | some (op2Id, st3) =>
                  let (resId, st4) := st3.emit2 (match op with | .ADD | .ADDS => .add64 | .SUB | .SUBS => .sub64) rnId op2Id
                  let st5 := match op with
                    | .ADDS => let (fId, s) := st4.emit2 .addFlags64 rnId op2Id; { s with flags := some fId }
                    | .SUBS => let (fId, s) := st4.emit2 .subFlags64 rnId op2Id; { s with flags := some fId }
                    | .ADD | .SUB => st4
                  writeGprFast st5 rd (.ssa resId .i64)
  | .W32 =>
      match readReg32Fast st rn with
      | none => none
      | some (rnId, st1) =>
          match readReg32Fast st1 rm with
          | none => none
          | some (rmId, st2) =>
              match liftFnShiftImmFast st2 .W32 sh amt rmId false with
              | none => none
              | some (op2Id, st3) =>
                  let (resId, st4) := st3.emit2 (match op with | .ADD | .ADDS => .add32 | .SUB | .SUBS => .sub32) rnId op2Id
                  let st5 := match op with
                    | .ADDS => let (fId, s) := st4.emit2 .addFlags32 rnId op2Id; { s with flags := some fId }
                    | .SUBS => let (fId, s) := st4.emit2 .subFlags32 rnId op2Id; { s with flags := some fId }
                    | .ADD | .SUB => st4
                  writeGprFast st5 rd (.ssa resId .i32)

@[expose] def liftInstAddSubShiftFast (w : RegWidth) (op : AddSubOp) (rd rn rm : Reg)
    (sh : ShiftType) (amt : Nat) (lay : FrameLayout) (st : FnLiftState)
    (_flavor : AtomSep.AbiFlavor) (_stackArgs : List (Option Nat)) : Option FnLiftState :=
  match w, op, sh with
  | .W64, .ADD, .LSL =>
      match readGprFast st rn with
      | some (.codeAnchor anchorOff) =>
          match Nat.blt amt 64 with
          | false => none
          | true =>
              match readReg64Fast lay st rm with
              | none => none
              | some (offId, st1) => writeGprFast st1 rd (.codeTarget anchorOff offId amt)
      | some svN =>
          match readGprFast st rm with
          | some (.codeAnchor anchorOff) =>
              match Nat.beq amt 0 with
              | false => none
              | true =>
                  match materialize64Fast lay st svN with
                  | none => none
                  | some (offId, st1) => writeGprFast st1 rd (.codeTarget anchorOff offId 0)
          | some svM =>
              match materialize64Fast lay st svN with
              | none => none
              | some (rnId, st1) =>
                  match materialize64Fast lay st1 svM with
                  | none => none
                  | some (rmId, st2) =>
                      let (op2Id, st3) := match Nat.beq amt 0 with
                        | true => (rmId, st2)
                        | false => st2.emit1 (.shl64Imm amt) rmId
                      let (resId, st4) := st3.emit2 .add64 rnId op2Id
                      writeGprFast st4 rd (.ssa resId .i64)
          | none => liftInstAddSubShiftGenFast lay st .W64 .ADD rd rn rm .LSL amt
      | none =>
          match readGprFast st rm with
          | some (.codeAnchor anchorOff) =>
              match Nat.beq amt 0 with
              | false => none
              | true =>
                  match readReg64Fast lay st rn with
                  | none => none
                  | some (offId, st1) => writeGprFast st1 rd (.codeTarget anchorOff offId 0)
          | _ => liftInstAddSubShiftGenFast lay st .W64 .ADD rd rn rm .LSL amt
  | _, _, _ => liftInstAddSubShiftGenFast lay st w op rd rn rm sh amt

@[expose] def liftInstLogicalShiftGenFast (lay : FrameLayout) (st : FnLiftState)
    (w : RegWidth) (op : LogicalOp) (rd rn rm : Reg) (sh : ShiftType) (amt : Nat) :
    Option FnLiftState :=
  match w with
  | .W64 =>
      match readReg64Fast lay st rn with
      | none => none
      | some (rnId, st1) =>
          match readReg64Fast lay st1 rm with
          | none => none
          | some (rmId, st2) =>
              match liftFnShiftImmFast st2 .W64 sh amt rmId true with
              | none => none
              | some (op2Id, st3) =>
                  let op' : PureOp := match op with
                    | .AND | .ANDS => .and64 | .ORR => .or64 | .EOR => .xor64
                    | .BIC | .BICS => .bic64 | .ORN => .orn64 | .EON => .eon64
                  let (resId, st4) := st3.emit2 op' rnId op2Id
                  let st5 := match op with
                    | .ANDS => let (fId, s) := st4.emit2 .andFlags64 rnId op2Id; { s with flags := some fId }
                    | .BICS =>
                        let (notId, s1) := st4.emit1 .not64 op2Id
                        let (fId, s2) := s1.emit2 .andFlags64 rnId notId
                        { s2 with flags := some fId }
                    | _ => st4
                  writeGprFast st5 rd (.ssa resId .i64)
  | .W32 =>
      match readReg32Fast st rn with
      | none => none
      | some (rnId, st1) =>
          match readReg32Fast st1 rm with
          | none => none
          | some (rmId, st2) =>
              match liftFnShiftImmFast st2 .W32 sh amt rmId true with
              | none => none
              | some (op2Id, st3) =>
                  let op' : PureOp := match op with
                    | .AND | .ANDS => .and32 | .ORR => .or32 | .EOR => .xor32
                    | .BIC | .BICS => .bic32 | .ORN => .orn32 | .EON => .eon32
                  let (resId, st4) := st3.emit2 op' rnId op2Id
                  let st5 := match op with
                    | .ANDS => let (fId, s) := st4.emit2 .andFlags32 rnId op2Id; { s with flags := some fId }
                    | .BICS =>
                        let (notId, s1) := st4.emit1 .not32 op2Id
                        let (fId, s2) := s1.emit2 .andFlags32 rnId notId
                        { s2 with flags := some fId }
                    | _ => st4
                  writeGprFast st5 rd (.ssa resId .i32)

@[expose] def liftInstLogicalShiftFast (w : RegWidth) (op : LogicalOp) (rd rn rm : Reg)
    (sh : ShiftType) (amt : Nat) (lay : FrameLayout) (st : FnLiftState)
    (_flavor : AtomSep.AbiFlavor) (_stackArgs : List (Option Nat)) : Option FnLiftState :=
  match w, op, rn, sh, amt with
  | .W64, .ORR, .xzr, .LSL, 0 =>
      match readRegSymFast st rm with
      | some (.entrySp off) => writeGprFast st rd (.entrySp off)
      | some (.savedCallee c) => writeGprFast st rd (.savedCallee c)
      | some (.symPage symId target addend) => writeGprFast st rd (.symPage symId target addend)
      | some (.gotPage symId target) => writeGprFast st rd (.gotPage symId target)
      | some (.codeAnchor anchorOff) => writeGprFast st rd (.codeAnchor anchorOff)
      | some (.codeTarget anchorOff offId shift) => writeGprFast st rd (.codeTarget anchorOff offId shift)
      | some sv =>
          let (rnId, st1) := st.emit0 (.const64 0#64)
          match materialize64Fast lay st1 sv with
          | none => none
          | some (rmId, st2) =>
              let (resId, st3) := st2.emit2 .or64 rnId rmId
              writeGprFast st3 rd (.ssa resId .i64)
      | none =>
          match rm with
          | .xzr =>
              let (rnId, st1) := st.emit0 (.const64 0#64)
              let (rmId, st2) := st1.emit0 (.const64 0#64)
              let (resId, st3) := st2.emit2 .or64 rnId rmId
              writeGprFast st3 rd (.ssa resId .i64)
          | _ => none
  | _, _, _, _, _ => liftInstLogicalShiftGenFast lay st w op rd rn rm sh amt

@[expose] def liftInstLogicalImmFast (w : RegWidth) (op : LogicalOp) (rd rn : Reg) (imm : BitVec 64)
    (lay : FrameLayout) (st : FnLiftState) (_flavor : AtomSep.AbiFlavor) (_stackArgs : List (Option Nat)) :
    Option FnLiftState :=
  match w with
  | .W64 =>
      match readReg64Fast lay st rn with
      | none => none
      | some (rnId, st1) =>
          let (immId, st2) := st1.emit0 (.const64 imm)
          match op with
          | .AND =>
              let (resId, st3) := st2.emit2 .and64 rnId immId
              writeGprFast st3 rd (.ssa resId .i64)
          | .ANDS =>
              let (resId, st3) := st2.emit2 .and64 rnId immId
              let (fId, st4) := st3.emit2 .andFlags64 rnId immId
              writeGprFast { st4 with flags := some fId } rd (.ssa resId .i64)
          | .ORR =>
              let (resId, st3) := st2.emit2 .or64 rnId immId
              writeGprFast st3 rd (.ssa resId .i64)
          | .EOR =>
              let (resId, st3) := st2.emit2 .xor64 rnId immId
              writeGprFast st3 rd (.ssa resId .i64)
          | _ => none
  | .W32 =>
      match readReg32Fast st rn with
      | none => none
      | some (rnId, st1) =>
          let (immId, st2) := st1.emit0 (.const32 (imm.truncate 32))
          match op with
          | .AND =>
              let (resId, st3) := st2.emit2 .and32 rnId immId
              writeGprFast st3 rd (.ssa resId .i32)
          | .ANDS =>
              let (resId, st3) := st2.emit2 .and32 rnId immId
              let (fId, st4) := st3.emit2 .andFlags32 rnId immId
              writeGprFast { st4 with flags := some fId } rd (.ssa resId .i32)
          | .ORR =>
              let (resId, st3) := st2.emit2 .or32 rnId immId
              writeGprFast st3 rd (.ssa resId .i32)
          | .EOR =>
              let (resId, st3) := st2.emit2 .xor32 rnId immId
              writeGprFast st3 rd (.ssa resId .i32)
          | _ => none

@[expose] def liftInstLdrGenFast (lay : FrameLayout) (st : FnLiftState)
    (rw : RegWidth) (mw : MemWidth) (signed : Bool) (rt : Reg) (addr : AddrMode) :
    Option FnLiftState :=
  match liftFnAddrModeFast lay st addr with
  | none => none
  | some (addrId, wb?, st1) =>
      let out64 := match rw with | .W64 => true | .W32 => false
      let (valId, st2) := st1.pushOp (.load mw signed out64 (toDeBruijn st1.nextId addrId))
      match wb? with
      | none => writeGprFast st2 rt (.ssa valId (tyOfWidth rw))
      | some (wbReg, wbId) =>
          match fastRegBeq rt wbReg with
          | true => none
          | false =>
              match writeGprFast st2 wbReg (.ssa wbId .i64) with
              | none => none
              | some st3 => writeGprFast st3 rt (.ssa valId (tyOfWidth rw))

@[expose] def liftInstLdrFast (rw : RegWidth) (mw : MemWidth) (signed : Bool) (rt : Reg) (addr : AddrMode)
    (lay : FrameLayout) (st : FnLiftState) (_flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) :
    Option FnLiftState :=
  match addr with
  | .Offset rn imm | .UnscaledOffset rn imm =>
      match isFrameBaseRegFast rn with
      | false => liftInstLdrGenFast lay st rw mw signed rt addr
      | true =>
          match rw, mw, signed with
          | .W64, .X64, false =>
              match resolveDirectPrivateSlotFast lay rn st imm 8 with
              | some slotId =>
                  match readPrivateSlot64Fast st slotId with
                  | none => none
                  | some sv => writeGprFast st rt sv
              | none =>
                  match resolveDirectStackArgFast lay rn st imm 8 with
                  | some (slotIdx, byteOff) =>
                      match fastListGetJoin stackArgs slotIdx with
                      | none => none
                      | some id => liftReadStackArgScalar st .W64 .X64 false rt id byteOff
                  | none => liftInstLdrGenFast lay st .W64 .X64 false rt addr
          | .W32, .W32, false =>
              match resolveDirectPrivateSlotFast lay rn st imm 8 with
              | some slotId =>
                  match fastListGetJoin st.slots slotId with
                  | some (.ssa id .i32) => writeGprFast st rt (.ssa id .i32)
                  | _ => none
              | none =>
                  match resolveDirectStackArgFast lay rn st imm 4 with
                  | some (slotIdx, byteOff) =>
                      match fastListGetJoin stackArgs slotIdx with
                      | none => none
                      | some id => liftReadStackArgScalar st .W32 .W32 false rt id byteOff
                  | none => liftInstLdrGenFast lay st .W32 .W32 false rt addr
          | _, _, _ =>
              match resolveDirectStackArgFast lay rn st imm mw.bytes with
              | some (slotIdx, byteOff) =>
                  match fastListGetJoin stackArgs slotIdx with
                  | none => none
                  | some id => liftReadStackArgScalar st rw mw signed rt id byteOff
              | none => liftInstLdrGenFast lay st rw mw signed rt addr
  | .PostIndex .sp imm =>
      match rw, mw, signed with
      | .W64, .X64, false =>
          match resolveDirectPrivateSlotFast lay .sp st 0#64 8 with
          | none => none
          | some slotId =>
              match readPrivateSlot64Fast st slotId with
              | none => none
              | some sv =>
                  let newOff : Int := st.spOff + imm.toInt
                  match fastIntBle (fastNegNat lay.frameSize) newOff &&
                        fastIntBle newOff 0 && fastIntMod16Zero newOff with
                  | false => none
                  | true => writeGprFast { st with spOff := newOff } rt sv
      | _, _, _ => liftInstLdrGenFast lay st rw mw signed rt addr
  | _ => liftInstLdrGenFast lay st rw mw signed rt addr

@[expose] def liftInstStrGenFast (lay : FrameLayout) (st : FnLiftState)
    (mw : MemWidth) (rt : Reg) (addr : AddrMode) : Option FnLiftState :=
  match liftFnAddrModeFast lay st addr with
  | none => none
  | some (addrId, wb?, st1) =>
      match (match mw with | .X64 => readReg64OrUndefFast lay st1 rt | _ => readReg32OrUndefFast st1 rt) with
      | none => none
      | some (valId, st2) =>
          let st3 := st2.pushEffect (.store mw (toDeBruijn st2.nextId addrId) (toDeBruijn st2.nextId valId))
          match wb? with
          | none => some st3
          | some (wbReg, wbId) =>
              match fastRegBeq rt wbReg with
              | true => none
              | false => writeGprFast st3 wbReg (.ssa wbId .i64)

@[expose] def liftInstStrFast (mw : MemWidth) (rt : Reg) (addr : AddrMode)
    (lay : FrameLayout) (st : FnLiftState) (_flavor : AtomSep.AbiFlavor) (_stackArgs : List (Option Nat)) :
    Option FnLiftState :=
  let st := { st with exclMon := none }
  match mw, addr with
  | .X64, .Offset rn imm | .X64, .UnscaledOffset rn imm =>
      match isFrameBaseRegFast rn with
      | false => liftInstStrGenFast lay st .X64 rt addr
      | true =>
          match resolveDirectPrivateSlotFast lay rn st imm 8 with
          | some slotId =>
              match readRegSymForSlot64Fast st rt with
              | none => none
              | some (sv, st1) => setSlotFast st1 slotId (some sv)
          | none => liftInstStrGenFast lay st .X64 rt addr
  | .W32, .Offset rn imm | .W32, .UnscaledOffset rn imm =>
      match isFrameBaseRegFast rn with
      | false => liftInstStrGenFast lay st .W32 rt addr
      | true =>
          match resolveDirectPrivateSlotFast lay rn st imm 8 with
          | some slotId =>
              match readReg32Fast st rt with
              | none => none
              | some (id, st1) => setSlotFast st1 slotId (some (.ssa id .i32))
          | none => liftInstStrGenFast lay st .W32 rt addr
  | .X64, .PreIndex .sp imm =>
      let newOff : Int := st.spOff + imm.toInt
      match fastIntBle (fastNegNat lay.frameSize) newOff &&
            fastIntBle newOff 0 && fastIntMod16Zero newOff with
      | false => none
      | true =>
          let st0 : FnLiftState := { st with spOff := newOff }
          match resolveDirectPrivateSlotFast lay .sp st0 0#64 8 with
          | some slotId =>
              match readRegSymForSlot64Fast st rt with
              | none => none
              | some (sv, st1) => setSlotFast { st1 with spOff := newOff } slotId (some sv)
          | none =>
              match materializeEntrySpFast lay st newOff with
              | none => none
              | some (addrId, st1) =>
                  match readReg64Fast lay st1 rt with
                  | none => none
                  | some (valId, st2) =>
                      let st3 := st2.pushEffect (.store .X64 (toDeBruijn st2.nextId addrId) (toDeBruijn st2.nextId valId))
                      some { st3 with spOff := newOff }
  | .X64, .PostIndex .sp imm =>
      let newOff : Int := st.spOff + imm.toInt
      match fastIntBle (fastNegNat lay.frameSize) newOff &&
            fastIntBle newOff 0 && fastIntMod16Zero newOff with
      | false => none
      | true =>
          match resolveDirectPrivateSlotFast lay .sp st 0#64 8 with
          | some slotId =>
              match readRegSymForSlot64Fast st rt with
              | none => none
              | some (sv, st1) => setSlotFast { st1 with spOff := newOff } slotId (some sv)
          | none =>
              match materializeEntrySpFast lay st st.spOff with
              | none => none
              | some (addrId, st1) =>
                  match readReg64Fast lay st1 rt with
                  | none => none
                  | some (valId, st2) =>
                      let st3 := st2.pushEffect (.store .X64 (toDeBruijn st2.nextId addrId) (toDeBruijn st2.nextId valId))
                      some { st3 with spOff := newOff }
  | _, _ => liftInstStrGenFast lay st mw rt addr

@[expose] def liftInstStpGenFast (lay : FrameLayout) (st : FnLiftState)
    (rt1 rt2 : Reg) (addr : AddrMode) : Option FnLiftState :=
  match liftFnAddrModeFast lay st addr with
  | none => none
  | some (addrId, wb?, st1) =>
      match readReg64OrUndefFast lay st1 rt1 with
      | none => none
      | some (v1Id, st2) =>
          match readReg64OrUndefFast lay st2 rt2 with
          | none => none
          | some (v2Id, st3) =>
              let st4 := st3.pushEffect (.storePair64
                (toDeBruijn st3.nextId addrId) (toDeBruijn st3.nextId v1Id) (toDeBruijn st3.nextId v2Id))
              match wb? with
              | none => some st4
              | some (wbReg, wbId) => writeGprFast st4 wbReg (.ssa wbId .i64)

@[expose] def liftInstStpFast (w : RegWidth) (rt1 rt2 : Reg) (addr : AddrMode)
    (lay : FrameLayout) (st : FnLiftState) (_flavor : AtomSep.AbiFlavor) (_stackArgs : List (Option Nat)) :
    Option FnLiftState :=
  let st := { st with exclMon := none }
  match w, addr with
  | .W64, .Offset rn imm =>
      match isFrameBaseRegFast rn with
      | false => liftInstStpGenFast lay st rt1 rt2 addr
      | true =>
          match resolveDirectPrivateSlotPairFast lay rn st imm with
          | some (s1, s2) =>
              match readRegSymForSlot64Fast st rt1 with
              | none => none
              | some (sv1, st1) =>
                  match readRegSymForSlot64Fast st1 rt2 with
                  | none => none
                  | some (sv2, st2) =>
                      match setSlotFast st2 s1 (some sv1) with
                      | none => none
                      | some st3 => setSlotFast st3 s2 (some sv2)
          | none => liftInstStpGenFast lay st rt1 rt2 addr
  | .W64, .PreIndex .sp imm =>
      let newOff : Int := st.spOff + imm.toInt
      match fastIntBle (fastNegNat lay.frameSize) newOff &&
            fastIntBle newOff 0 && fastIntMod16Zero newOff with
      | false => none
      | true =>
          let st0 : FnLiftState := { st with spOff := newOff }
          match resolveDirectPrivateSlotPairFast lay .sp st0 0#64 with
          | none => none
          | some (s1, s2) =>
              match readRegSymForSlot64Fast st rt1 with
              | none => none
              | some (sv1, st1) =>
                  match readRegSymForSlot64Fast st1 rt2 with
                  | none => none
                  | some (sv2, st2) =>
                      match setSlotFast { st2 with spOff := newOff } s1 (some sv1) with
                      | none => none
                      | some st4 => setSlotFast st4 s2 (some sv2)
  | .W64, .UnscaledOffset _ _ | .W64, .PreIndex _ _ | .W64, .PostIndex _ _ =>
      liftInstStpGenFast lay st rt1 rt2 addr
  | .W32, .Offset _ _ | .W32, .UnscaledOffset _ _
  | .W32, .PreIndex _ _ | .W32, .PostIndex _ _ =>
      liftFnStpGen32 lay st rt1 rt2 addr
  | _, _ => none

@[expose] def liftInstLdpGenFast (lay : FrameLayout) (st : FnLiftState)
    (rt1 rt2 : Reg) (addr : AddrMode) : Option FnLiftState :=
  match fastRegBeq rt1 rt2 with
  | true => none
  | false =>
      match liftFnAddrModeFast lay st addr with
      | none => none
      | some (addrId, wb?, st1) =>
          let (baseId, st2) := st1.pushPairOp (.loadPair64 (toDeBruijn st1.nextId addrId))
          let st3? := match wb? with
            | none => some st2
            | some (wbReg, wbId) =>
                match fastRegBeq rt1 wbReg || fastRegBeq rt2 wbReg with
                | true => none
                | false => writeGprFast st2 wbReg (.ssa wbId .i64)
          match st3? with
          | none => none
          | some st3 =>
              match writeGprFast st3 rt1 (.ssa baseId .i64) with
              | none => none
              | some st4 => writeGprFast st4 rt2 (.ssa (baseId + 1) .i64)

@[expose] def liftInstLdpFast (w : RegWidth) (signed : Bool) (rt1 rt2 : Reg) (addr : AddrMode)
    (lay : FrameLayout) (st : FnLiftState) (_flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) :
    Option FnLiftState :=
  match w, signed, addr with
  | .W64, false, .Offset rn imm =>
      match fastRegBeq rt1 rt2 with
      | true => none
      | false =>
          match isFrameBaseRegFast rn with
          | false => liftInstLdpGenFast lay st rt1 rt2 addr
          | true =>
              match resolveDirectPrivateSlotPairFast lay rn st imm with
              | some (s1, s2) =>
                  match readPrivateSlot64Fast st s1 with
                  | none => none
                  | some sv1 =>
                      match readPrivateSlot64Fast st s2 with
                      | none => none
                      | some sv2 =>
                          match writeGprFast st rt1 sv1 with
                          | none => none
                          | some st1 => writeGprFast st1 rt2 sv2
              | none =>
                  match resolveDirectStackArgPairFast lay rn st imm with
                  | some (s1, s2) =>
                      match fastListGetJoin stackArgs s1 with
                      | none => none
                      | some id1 =>
                          match fastListGetJoin stackArgs s2 with
                          | none => none
                          | some id2 =>
                              match writeGprFast st rt1 (.ssa id1 .i64) with
                              | none => none
                              | some st1 => writeGprFast st1 rt2 (.ssa id2 .i64)
                  | none => liftInstLdpGenFast lay st rt1 rt2 addr
  | .W64, false, .PostIndex .sp imm =>
      match fastRegBeq rt1 rt2 with
      | true => none
      | false =>
          match resolveDirectPrivateSlotPairFast lay .sp st 0#64 with
          | none => none
          | some (s1, s2) =>
              match readPrivateSlot64Fast st s1 with
              | none => none
              | some sv1 =>
                  match readPrivateSlot64Fast st s2 with
                  | none => none
                  | some sv2 =>
                      let newOff : Int := st.spOff + imm.toInt
                      match fastIntBle (fastNegNat lay.frameSize) newOff &&
                            fastIntBle newOff 0 && fastIntMod16Zero newOff with
                      | false => none
                      | true =>
                          match writeGprFast { st with spOff := newOff } rt1 sv1 with
                          | none => none
                          | some st1 => writeGprFast st1 rt2 sv2
  | .W64, false, .UnscaledOffset _ _ | .W64, false, .PreIndex _ _ | .W64, false, .PostIndex _ _ =>
      liftInstLdpGenFast lay st rt1 rt2 addr
  | _, _, _ => liftFnInst lay st { inst := .ldp w signed rt1 rt2 addr, reloc := .none } _flavor stackArgs

@[expose] def liftInstLdrSimdGenFast (lay : FrameLayout) (st : FnLiftState)
    (sz : SimdMemSize) (vt : VReg) (addr : AddrMode) : Option FnLiftState :=
  match liftFnAddrModeFast lay st addr with
  | none => none
  | some (addrId, wb?, st1) =>
      let (valId, st2) := match sz with
        | .Q128 => st1.pushOp (.loadQ (toDeBruijn st1.nextId addrId))
        | .D64  => st1.pushOp (.loadD (toDeBruijn st1.nextId addrId))
        | .S32  =>
            let (xId, s) := st1.pushOp (.load .W32 false true (toDeBruijn st1.nextId addrId))
            s.emit1 .fmovDFrom64 xId
        | .H16  =>
            let (xId, s) := st1.pushOp (.load .H16 false true (toDeBruijn st1.nextId addrId))
            s.emit1 .fmovDFrom64 xId
        | .B8   =>
            let (xId, s) := st1.pushOp (.load .B8 false true (toDeBruijn st1.nextId addrId))
            s.emit1 .fmovDFrom64 xId
      match wb? with
      | none => st2.writeVreg vt valId
      | some (wbReg, wbId) =>
          match writeGprFast st2 wbReg (.ssa wbId .i64) with
          | none => none
          | some st3 => st3.writeVreg vt valId

@[expose] def liftInstLdrSimdFast (sz : SimdMemSize) (vt : VReg) (addr : AddrMode)
    (lay : FrameLayout) (st : FnLiftState) (_flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) :
    Option FnLiftState :=
  match sz, addr with
  | .D64, .Offset rn imm | .D64, .UnscaledOffset rn imm =>
      match isFrameBaseRegFast rn with
      | false => liftInstLdrSimdGenFast lay st .D64 vt addr
      | true =>
          match resolveDirectPrivateSlotFast lay rn st imm 8 with
          | some slotId =>
              match readPrivateSlot64Fast st slotId with
              | some (.savedD c) =>
                  match fastVRegBeq vt c.toIdx with
                  | true => some (st.restoreDSaved c)
                  | false => none
              | _ => none
          | none =>
              match resolveDirectStackArgFast lay rn st imm 8 with
              | some (slotIdx, 0) =>
                  match fastListGetJoin stackArgs slotIdx with
                  | none => none
                  | some id =>
                      let (vId, st1) := st.emit1 .fmovDFrom64 id
                      st1.writeVreg vt vId
              | _ => liftInstLdrSimdGenFast lay st .D64 vt addr
  | .Q128, .Offset rn imm | .Q128, .UnscaledOffset rn imm =>
      match isFrameBaseRegFast rn with
      | false => liftInstLdrSimdGenFast lay st .Q128 vt addr
      | true =>
          match resolveDirectStackArgPairFast lay rn st imm with
          | some (s1, s2) =>
              match fastListGetJoin stackArgs s1 with
              | none => none
              | some id1 =>
                  match fastListGetJoin stackArgs s2 with
                  | none => none
                  | some id2 =>
                      let (v0Id, st1) := st.emit1 .fmovDFrom64 id1
                      let (vId, st2) := st1.emit2 .fmovHiDFrom64 v0Id id2
                      st2.writeVreg vt vId
          | none => liftInstLdrSimdGenFast lay st .Q128 vt addr
  | .D64, .PostIndex .sp imm =>
      match resolveDirectPrivateSlotFast lay .sp st 0#64 8 with
      | none => none
      | some slotId =>
          match readPrivateSlot64Fast st slotId with
          | some (.savedD c) =>
              match fastVRegBeq vt c.toIdx with
              | false => none
              | true =>
                  let newOff : Int := st.spOff + imm.toInt
                  match fastIntBle (fastNegNat lay.frameSize) newOff &&
                        fastIntBle newOff 0 && fastIntMod16Zero newOff with
                  | false => none
                  | true => some { st.restoreDSaved c with spOff := newOff }
          | _ => none
  | _, _ => liftInstLdrSimdGenFast lay st sz vt addr

@[expose] def liftInstStrSimdGenFast (lay : FrameLayout) (st : FnLiftState)
    (sz : SimdMemSize) (vt : VReg) (addr : AddrMode) : Option FnLiftState :=
  match liftFnAddrModeFast lay st addr with
  | none => none
  | some (addrId, wb?, st1) =>
      match st1.vreg.get vt.toFin.val with
      | none => none
      | some vnId =>
          let st2 := match sz with
            | .Q128 => st1.pushEffect (.storeQ (toDeBruijn st1.nextId addrId) (toDeBruijn st1.nextId vnId))
            | .D64  => st1.pushEffect (.storeD (toDeBruijn st1.nextId addrId) (toDeBruijn st1.nextId vnId))
            | .S32  =>
                let (xId, s) := st1.emit1 .fmov64FromD vnId
                s.pushEffect (.store .W32 (toDeBruijn s.nextId addrId) (toDeBruijn s.nextId xId))
            | .H16  =>
                let (xId, s) := st1.emit1 .fmov64FromD vnId
                s.pushEffect (.store .H16 (toDeBruijn s.nextId addrId) (toDeBruijn s.nextId xId))
            | .B8   =>
                let (xId, s) := st1.emit1 .fmov64FromD vnId
                s.pushEffect (.store .B8 (toDeBruijn s.nextId addrId) (toDeBruijn s.nextId xId))
          match wb? with
          | none => some st2
          | some (wbReg, wbId) => writeGprFast st2 wbReg (.ssa wbId .i64)

@[expose] def liftInstStrSimdFast (sz : SimdMemSize) (vt : VReg) (addr : AddrMode)
    (lay : FrameLayout) (st : FnLiftState) (_flavor : AtomSep.AbiFlavor) (_stackArgs : List (Option Nat)) :
    Option FnLiftState :=
  let st := { st with exclMon := none }
  match sz, addr with
  | .D64, .Offset rn imm | .D64, .UnscaledOffset rn imm =>
      match isFrameBaseRegFast rn with
      | false => liftInstStrSimdGenFast lay st .D64 vt addr
      | true =>
          match resolveDirectPrivateSlotFast lay rn st imm 8 with
          | some slotId =>
              match SimdCalleeReg.ofVReg? vt with
              | some c =>
                  if st.dSaved.getLsbD c.bitIdx then setSlotFast st slotId (some (.savedD c))
                  else none
              | none => none
          | none => liftInstStrSimdGenFast lay st .D64 vt addr
  | .D64, .PreIndex .sp imm =>
      let newOff : Int := st.spOff + imm.toInt
      match fastIntBle (fastNegNat lay.frameSize) newOff &&
            fastIntBle newOff 0 && fastIntMod16Zero newOff with
      | false => none
      | true =>
          let st0 : FnLiftState := { st with spOff := newOff }
          match resolveDirectPrivateSlotFast lay .sp st0 0#64 8 with
          | none => none
          | some slotId =>
              match SimdCalleeReg.ofVReg? vt with
              | some c =>
                  if st.dSaved.getLsbD c.bitIdx then setSlotFast st0 slotId (some (.savedD c))
                  else none
              | none => none
  | _, _ => liftInstStrSimdGenFast lay st sz vt addr

@[expose] def liftInstBitfieldFast (w : RegWidth) (op : BitfieldOp) (rd rn : Reg) (immr imms : Nat)
    (lay : FrameLayout) (st : FnLiftState) (_flavor : AtomSep.AbiFlavor) (_stackArgs : List (Option Nat)) :
    Option FnLiftState :=
  match w, op with
  | .W64, .UBFM =>
      match Nat.blt immr 64 with
      | false => none
      | true =>
          match Nat.beq imms 63 with
          | true =>
              match readReg64Fast lay st rn with
              | none => none
              | some (rnId, st1) =>
                  let (resId, st2) := st1.emit1 (.lsr64Imm immr) rnId
                  writeGprFast st2 rd (.ssa resId .i64)
          | false =>
              match Nat.beq (imms + 1) immr with
              | true =>
                  match readReg64Fast lay st rn with
                  | none => none
                  | some (rnId, st1) =>
                      let (resId, st2) := st1.emit1 (.shl64Imm (64 - immr)) rnId
                      writeGprFast st2 rd (.ssa resId .i64)
              | false =>
                  match Nat.blt imms 64 with
                  | false => none
                  | true =>
                      match readReg64Fast lay st rn with
                      | none => none
                      | some (rnId, st1) =>
                          let (resId, st2) := st1.emit1 (.ubfm64 immr imms) rnId
                          writeGprFast st2 rd (.ssa resId .i64)
  | .W32, .UBFM =>
      match Nat.blt immr 32 with
      | false => none
      | true =>
          match Nat.beq imms 31 with
          | true =>
              match readReg32Fast st rn with
              | none => none
              | some (rnId, st1) =>
                  let (resId, st2) := st1.emit1 (.lsr32Imm immr) rnId
                  writeGprFast st2 rd (.ssa resId .i32)
          | false =>
              match Nat.beq (imms + 1) immr with
              | true =>
                  match readReg32Fast st rn with
                  | none => none
                  | some (rnId, st1) =>
                      let (resId, st2) := st1.emit1 (.shl32Imm (32 - immr)) rnId
                      writeGprFast st2 rd (.ssa resId .i32)
              | false =>
                  match Nat.ble immr imms && Nat.blt imms 31 with
                  | true =>
                      match readReg32Fast st rn with
                      | none => none
                      | some (rnId, st1) =>
                          let (shId, st2) := match Nat.beq immr 0 with
                            | true => (rnId, st1)
                            | false => st1.emit1 (.lsr32Imm immr) rnId
                          let mask : BitVec 32 := BitVec.ofNat 32 ((1 <<< (imms - immr + 1)) - 1)
                          let (maskId, st3) := st2.emit0 (.const32 mask)
                          let (resId, st4) := st3.emit2 .and32 shId maskId
                          writeGprFast st4 rd (.ssa resId .i32)
                  | false =>
                      match Nat.blt imms 32 with
                      | false => none
                      | true =>
                          match readReg32Fast st rn with
                          | none => none
                          | some (rnId, st1) =>
                              let (resId, st2) := st1.emit1 (.ubfm32 immr imms) rnId
                              writeGprFast st2 rd (.ssa resId .i32)
  | .W64, .SBFM =>
      match Nat.blt immr 64 with
      | false => none
      | true =>
          match Nat.beq imms 63 with
          | true =>
              match readReg64Fast lay st rn with
              | none => none
              | some (rnId, st1) =>
                  let (resId, st2) := st1.emit1 (.asr64Imm immr) rnId
                  writeGprFast st2 rd (.ssa resId .i64)
          | false =>
              match Nat.blt imms 64 with
              | false => none
              | true =>
                  match readReg64Fast lay st rn with
                  | none => none
                  | some (rnId, st1) =>
                      let (resId, st2) := st1.emit1 (.sbfm64 immr imms) rnId
                      writeGprFast st2 rd (.ssa resId .i64)
  | .W32, .SBFM =>
      match Nat.blt immr 32 with
      | false => none
      | true =>
          match Nat.beq imms 31 with
          | true =>
              match readReg32Fast st rn with
              | none => none
              | some (rnId, st1) =>
                  let (resId, st2) := st1.emit1 (.asr32Imm immr) rnId
                  writeGprFast st2 rd (.ssa resId .i32)
          | false =>
              match Nat.blt imms 32 with
              | false => none
              | true =>
                  match readReg32Fast st rn with
                  | none => none
                  | some (rnId, st1) =>
                      let (resId, st2) := st1.emit1 (.sbfm32 immr imms) rnId
                      writeGprFast st2 rd (.ssa resId .i32)
  | .W64, .BFM =>
      match Nat.blt immr 64 && Nat.blt imms 64 with
      | false => none
      | true =>
          match readReg64Fast lay st rd with
          | none => none
          | some (rdId, st1) =>
              match readReg64Fast lay st1 rn with
              | none => none
              | some (rnId, st2) =>
                  let (resId, st3) := st2.emit2 (.bfm64 immr imms) rdId rnId
                  writeGprFast st3 rd (.ssa resId .i64)
  | .W32, .BFM =>
      match Nat.blt immr 32 && Nat.blt imms 32 with
      | false => none
      | true =>
          match readReg32Fast st rd with
          | none => none
          | some (rdId, st1) =>
              match readReg32Fast st1 rn with
              | none => none
              | some (rnId, st2) =>
                  let (resId, st3) := st2.emit2 (.bfm32 immr imms) rdId rnId
                  writeGprFast st3 rd (.ssa resId .i32)

@[expose] def liftInstExtrFast (w : RegWidth) (rd rn rm : Reg) (lsb : Nat)
    (lay : FrameLayout) (st : FnLiftState) (_flavor : AtomSep.AbiFlavor) (_stackArgs : List (Option Nat)) :
    Option FnLiftState :=
  match w with
  | .W64 =>
      match Nat.blt lsb 64 with
      | false => none
      | true =>
          match readReg64Fast lay st rn with
          | none => none
          | some (rnId, st1) =>
              match readReg64Fast lay st1 rm with
              | none => none
              | some (rmId, st2) =>
                  let (resId, st3) := st2.emit2 (.extr64 lsb) rnId rmId
                  writeGprFast st3 rd (.ssa resId .i64)
  | .W32 =>
      match Nat.blt lsb 32 with
      | false => none
      | true =>
          match readReg32Fast st rn with
          | none => none
          | some (rnId, st1) =>
              match readReg32Fast st1 rm with
              | none => none
              | some (rmId, st2) =>
                  let (resId, st3) := st2.emit2 (.extr32 lsb) rnId rmId
                  writeGprFast st3 rd (.ssa resId .i32)

@[expose] def liftInstDataProc3Fast (w : RegWidth) (op : DataProc3Op) (rd rn rm ra : Reg)
    (lay : FrameLayout) (st : FnLiftState) (_flavor : AtomSep.AbiFlavor) (_stackArgs : List (Option Nat)) :
    Option FnLiftState :=
  match w, op, ra with
  | .W64, .MADD, .xzr =>
      match readReg64Fast lay st rn with
      | none => none
      | some (rnId, st1) =>
          match readReg64Fast lay st1 rm with
          | none => none
          | some (rmId, st2) =>
              let (resId, st3) := st2.emit2 .mul64 rnId rmId
              writeGprFast st3 rd (.ssa resId .i64)
  | .W32, .MADD, .xzr =>
      match readReg32Fast st rn with
      | none => none
      | some (rnId, st1) =>
          match readReg32Fast st1 rm with
          | none => none
          | some (rmId, st2) =>
              let (resId, st3) := st2.emit2 .mul32 rnId rmId
              writeGprFast st3 rd (.ssa resId .i32)
  | .W64, .UMULH, _ =>
      match readReg64Fast lay st rn with
      | none => none
      | some (rnId, st1) =>
          match readReg64Fast lay st1 rm with
          | none => none
          | some (rmId, st2) =>
              let (resId, st3) := st2.emit2 .umulh rnId rmId
              writeGprFast st3 rd (.ssa resId .i64)
  | _, _, _ => liftFnInst lay st { inst := .dataProc3 w op rd rn rm ra, reloc := .none } _flavor _stackArgs

@[expose] def liftInstCondSelectFast (w : RegWidth) (op : CondSelectOp) (rd rn rm : Reg) (cond : CondCode)
    (lay : FrameLayout) (st : FnLiftState) (_flavor : AtomSep.AbiFlavor) (_stackArgs : List (Option Nat)) :
    Option FnLiftState :=
  match st.flags with
  | none => none
  | some fId =>
      match w with
      | .W64 =>
          match readReg64Fast lay st rn with
          | none => none
          | some (rnId, st1) =>
              match readReg64Fast lay st1 rm with
              | none => none
              | some (rmId, st2) =>
                  let pOp : PureOp := match op with
                    | .CSEL => .csel64 cond | .CSINC => .csinc64 cond
                    | .CSINV => .csinv64 cond | .CSNEG => .csneg64 cond
                  let (resId, st3) := st2.emit3 pOp rnId rmId fId
                  writeGprFast st3 rd (.ssa resId .i64)
      | .W32 =>
          match readReg32Fast st rn with
          | none => none
          | some (rnId, st1) =>
              match readReg32Fast st1 rm with
              | none => none
              | some (rmId, st2) =>
                  let pOp : PureOp := match op with
                    | .CSEL => .csel32 cond | .CSINC => .csinc32 cond
                    | .CSINV => .csinv32 cond | .CSNEG => .csneg32 cond
                  let (resId, st3) := st2.emit3 pOp rnId rmId fId
                  writeGprFast st3 rd (.ssa resId .i32)

@[expose] def liftInstSimdThreeSameFast (q u : Bool) (size : BitVec 2) (rm : VReg) (opcode : BitVec 5)
    (rn rd : VReg) (_lay : FrameLayout) (st : FnLiftState)
    (_flavor : AtomSep.AbiFlavor) (_stackArgs : List (Option Nat)) : Option FnLiftState :=
  if !q && u && size == 0b00#2 && opcode == 0b10001#5 then
    match st.vreg.get rn.toFin.val with
    | none => none
    | some vnId =>
        match st.vreg.get rm.toFin.val with
        | none => none
        | some vmId =>
            let (resId, st1) := st.emit2 .cmeq8b vnId vmId
            st1.writeVreg rd resId
  else if !validSimdThreeSame q u size opcode then none
  else if simdThreeSameIsRmw u size opcode then
    match st.vreg.get rn.toFin.val with
    | none => none
    | some vnId =>
        match st.vreg.get rm.toFin.val with
        | none => none
        | some vmId =>
            match st.vreg.get rd.toFin.val with
            | none => none
            | some vdId =>
                let (resId, st1) := st.emit3 (.simdThreeSame q u size opcode) vnId vmId vdId
                st1.writeVreg rd resId
  else
    match st.vreg.get rn.toFin.val with
    | none => none
    | some vnId =>
        match st.vreg.get rm.toFin.val with
        | none => none
        | some vmId =>
            let (resId, st1) := st.emit2 (.simdThreeSame q u size opcode) vnId vmId
            st1.writeVreg rd resId

@[expose] def liftInstLdpSimdFast (sz : SimdMemSize) (vt1 vt2 : VReg) (addr : AddrMode)
    (lay : FrameLayout) (st : FnLiftState) (flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) :
    Option FnLiftState :=
  match sz, addr with
  | .Q128, .Offset rn imm | .Q128, .UnscaledOffset rn imm =>
      match fastVRegBeq vt1 vt2 with
      | true => none
      | false =>
          match liftFnAddrOffsetFast lay st rn imm with
          | none => none
          | some (addrId, _, st1) =>
              let (baseId, st2) := st1.pushPairOp (.loadPairQ (toDeBruijn st1.nextId addrId))
              match st2.writeVreg vt1 baseId with
              | none => none
              | some st3 => st3.writeVreg vt2 (baseId + 1)
  | _, _ => liftFnInst lay st { inst := .ldpSimd sz vt1 vt2 addr, reloc := .none } flavor stackArgs

@[expose] def liftInstStpSimdFast (sz : SimdMemSize) (vt1 vt2 : VReg) (addr : AddrMode)
    (lay : FrameLayout) (st : FnLiftState) (flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) :
    Option FnLiftState :=
  match sz, addr with
  | .Q128, .Offset rn imm | .Q128, .UnscaledOffset rn imm =>
      let st := { st with exclMon := none }
      match liftFnAddrOffsetFast lay st rn imm with
      | none => none
      | some (addrId, _, st1) =>
          match st1.vreg.get vt1.toFin.val with
          | none => none
          | some v1Id =>
              match st1.vreg.get vt2.toFin.val with
              | none => none
              | some v2Id =>
                  some (st1.pushEffect (.storePairQ
                    (toDeBruijn st1.nextId addrId) (toDeBruijn st1.nextId v1Id) (toDeBruijn st1.nextId v2Id)))
  | _, _ => liftFnInst lay st { inst := .stpSimd sz vt1 vt2 addr, reloc := .none } flavor stackArgs

@[expose] def liftInstNoneFallback (inst : Instr) (lay : FrameLayout) (st : FnLiftState)
    (flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) : Option FnLiftState :=
  liftFnInst lay st { inst := inst, reloc := .none } flavor stackArgs

/-- Closed-branch dispatcher on `Instr`: matches `inst` BEFORE abstracting `(lay, st, flavor, stackArgs)`
    so `Instr.casesOn` performs zero substitution into unused instruction branches. -/
@[expose] def liftFnInstNoneFast : Instr → FrameLayout → FnLiftState → AtomSep.AbiFlavor →
    List (Option Nat) → Option FnLiftState
  | .nop | .prfm _ _ | .prfmLit _ _ => liftInstNopFast
  | .hint imm => liftInstHintFast imm
  | .barrier _ op2 => liftInstBarrierFast op2
  | .moveWide w op rd imm16 hw => liftInstMoveWideFast w op rd imm16 hw
  | .addSubImm w op rd rn imm12 shift12 => liftInstAddSubImmFast w op rd rn imm12 shift12
  | .addSubShift w op rd rn rm sh amt => liftInstAddSubShiftFast w op rd rn rm sh amt
  | .logicalShift w op rd rn rm sh amt => liftInstLogicalShiftFast w op rd rn rm sh amt
  | .logicalImm w op rd rn imm => liftInstLogicalImmFast w op rd rn imm
  | .ldr rw mw signed rt addr => liftInstLdrFast rw mw signed rt addr
  | .str mw rt addr => liftInstStrFast mw rt addr
  | .stp w rt1 rt2 addr => liftInstStpFast w rt1 rt2 addr
  | .ldp w signed rt1 rt2 addr => liftInstLdpFast w signed rt1 rt2 addr
  | .ldrSimd sz vt addr => liftInstLdrSimdFast sz vt addr
  | .strSimd sz vt addr => liftInstStrSimdFast sz vt addr
  | .ldpSimd sz vt1 vt2 addr => liftInstLdpSimdFast sz vt1 vt2 addr
  | .stpSimd sz vt1 vt2 addr => liftInstStpSimdFast sz vt1 vt2 addr
  | .bitfield w op rd rn immr imms => liftInstBitfieldFast w op rd rn immr imms
  | .extr w rd rn rm lsb => liftInstExtrFast w rd rn rm lsb
  | .dataProc3 w op rd rn rm ra => liftInstDataProc3Fast w op rd rn rm ra
  | .condSelect w op rd rn rm cond => liftInstCondSelectFast w op rd rn rm cond
  | .simdThreeSame q u size rm opcode rn rd => liftInstSimdThreeSameFast q u size rm opcode rn rd
  | inst => liftInstNoneFallback inst

/-! ## 6. Fast Relocation Instruction Lifters & Fused Block Body Lifter -/

@[expose] def liftCallArgsFastAux (lay : FrameLayout) :
    Nat → Nat → FnLiftState → Option (List Nat × FnLiftState)
  | _, 0, st => some ([], st)
  | i, n + 1, st =>
      match readReg64OrUndefFast lay st (.gpr (BitVec.ofNat 5 i)) with
      | none => none
      | some (id, st1) =>
          match liftCallArgsFastAux lay (i + 1) n st1 with
          | none => none
          | some (rest, st2) => some (id :: rest, st2)

@[expose] def liftCallAllArgsFast (lay : FrameLayout) (isSret : Bool) (argCount vargCount : Nat)
    (st : FnLiftState) : Option (List Nat × FnLiftState) :=
  let gprRes := match isSret with
    | true =>
        match readReg64Fast lay st (.gpr 8#5) with
        | none => none
        | some (x8Id, st0) =>
            match liftCallArgsFastAux lay 0 argCount st0 with
            | none => none
            | some (argIds, st1) => some (x8Id :: argIds, st1)
    | false => liftCallArgsFastAux lay 0 argCount st
  match vargCount with
  | 0 => gprRes
  | _ + 1 =>
      match gprRes with
      | none => none
      | some (gprIds, st1) =>
          let (vIds, st2) := liftCallVArgsAux 0 vargCount st1
          some (gprIds ++ vIds, st2)

@[expose] def bindCallRetRegsFast (st : FnLiftState) (retBase retCount vretCount : Nat) :
    Option FnLiftState :=
  let stGpr? := match retCount with
    | 0 => some st
    | 1 => writeGprFast st (.gpr 0#5) (.ssa retBase .i64)
    | 2 =>
        match writeGprFast st (.gpr 0#5) (.ssa retBase .i64) with
        | none => none
        | some st1 => writeGprFast st1 (.gpr 1#5) (.ssa (retBase + 1) .i64)
    | _ => none
  match vretCount with
  | 0 => stGpr?
  | _ + 1 =>
      match stGpr? with
      | none => none
      | some stGpr => bindCallVRetRegsAux 0 (retBase + retCount) vretCount stGpr

@[expose] def liftInstCallFast (isSret : Bool) (symId : SymId) (argCount retCount : Nat)
    (preserveDMask : BitVec 8) (vargCount vretCount : Nat)
    (lay : FrameLayout) (st : FnLiftState) (flavor : AtomSep.AbiFlavor) (_stackArgs : List (Option Nat)) :
    Option FnLiftState :=
  match fastIntBeq' st.spOff (fastNegNat lay.frameSize) with
  | false => none
  | true =>
      match liftCallAllArgsFast lay isSret argCount vargCount st with
      | none => none
      | some (argIds, st1) =>
          let argDbs := fastMapToDeBruijn st1.nextId argIds
          let (retBase, st2) := st1.pushCall symId argDbs retCount vretCount
          let st3 := clobberForCallFast st2 flavor preserveDMask
          bindCallRetRegsFast st3 retBase retCount vretCount

@[expose] def liftInstAdrpAddFast (symId : SymId) (addend : Int) (rd : Reg)
    (_lay : FrameLayout) (st : FnLiftState) (_flavor : AtomSep.AbiFlavor) (_stackArgs : List (Option Nat)) :
    Option FnLiftState :=
  let st := { st with exclMon := none }
  let (valId, st1) := st.emit0 (.symAddr symId addend)
  writeGprFast st1 rd (.ssa valId .i64)

@[expose] def liftInstGotPairFast (symId : SymId) (rd : Reg)
    (_lay : FrameLayout) (st : FnLiftState) (_flavor : AtomSep.AbiFlavor) (_stackArgs : List (Option Nat)) :
    Option FnLiftState :=
  let st := { st with exclMon := none }
  let (valId, st1) := st.emit0 (.symAddr symId 0)
  writeGprFast st1 rd (.ssa valId .i64)

@[expose] def liftInstRelocFallback (mi : FnMachInst) (lay : FrameLayout) (st : FnLiftState)
    (flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) : Option FnLiftState :=
  liftFnInst lay st mi flavor stackArgs

/-- Closed-branch top-level instruction lifter: dispatches on `mi.reloc` (and `mi.inst` when `.none`)
    before taking `(lay, st, flavor, stackArgs)`. -/
@[expose] def liftFnInstFast (mi : FnMachInst) :
    FrameLayout → FnLiftState → AtomSep.AbiFlavor → List (Option Nat) → Option FnLiftState :=
  match mi.reloc with
  | .none => liftFnInstNoneFast mi.inst
  | .call26 symId _ argCount retCount preserveDMask _ vargCount vretCount =>
      liftInstCallFast false symId argCount retCount preserveDMask vargCount vretCount
  | .call26Sret symId _ argCount retCount preserveDMask _ vargCount vretCount =>
      liftInstCallFast true symId argCount retCount preserveDMask vargCount vretCount
  | .selfCall symId argCount retCount isSret preserveDMask vargCount vretCount =>
      liftInstCallFast isSret symId argCount retCount preserveDMask vargCount vretCount
  | .adrpAdd symId _ addend rd => liftInstAdrpAddFast symId addend rd
  | .gotPair symId _ rd => liftInstGotPairFast symId rd
  | _ => liftInstRelocFallback mi

/-- Fused straight-line block instruction lifter that computes both the final `FnLiftState` and the
    accumulated byte offset `accOff + fnMachInstsByteLen insts` in a single pass. -/
@[expose] def liftFnInstsAndOffFast (lay : FrameLayout) (flavor : AtomSep.AbiFlavor)
    (stackArgs : List (Option Nat)) : FnLiftState → Nat → List FnMachInst → Option (FnLiftState × Nat)
  | st, off, [] => some (st, off)
  | st, off, mi :: rest =>
      match liftFnInstFast mi lay st flavor stackArgs with
      | none => none
      | some st1 => liftFnInstsAndOffFast lay flavor stackArgs st1 (off + mi.byteSize) rest

/-! ## 7. Equivalence Proofs (`private`, stored in `.olean.private`) -/

private theorem bv_zeroExtend64_shiftLeft (imm : BitVec 16) (hw : Nat) :
    (imm.zeroExtend 64) <<< hw = BitVec.ofNat 64 (Nat.shiftLeft imm.toFin.val hw) := by
  apply BitVec.eq_of_toNat_eq
  have hlt : imm.toNat < 2 ^ 64 := Nat.lt_trans imm.isLt (by decide)
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rfl

private theorem bv_zeroExtend64_shiftLeft_trunc32 (imm : BitVec 16) (hw : Nat) :
    ((imm.zeroExtend 64) <<< hw).truncate 32 = BitVec.ofNat 32 (Nat.shiftLeft imm.toFin.val hw) := by
  rw [bv_zeroExtend64_shiftLeft]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd _ ⟨2 ^ 32, by decide⟩

private theorem bv_imm12_shift64 (imm12 : BitVec 12) (shift12 : Bool) :
    (imm12.zeroExtend 64) <<< (if shift12 then 12 else 0) =
      BitVec.ofNat 64 (match shift12 with | true => Nat.shiftLeft imm12.toFin.val 12 | false => imm12.toFin.val) := by
  cases shift12 with
  | false =>
      apply BitVec.eq_of_toNat_eq
      have hlt : imm12.toNat < 2 ^ 64 := Nat.lt_trans imm12.isLt (by decide)
      simp [Nat.mod_eq_of_lt hlt]
  | true =>
      apply BitVec.eq_of_toNat_eq
      have hlt : imm12.toNat < 2 ^ 64 := Nat.lt_trans imm12.isLt (by decide)
      simp only [↓reduceIte, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt]
      rfl

private theorem bv_imm12_shift32 (imm12 : BitVec 12) (shift12 : Bool) :
    (imm12.zeroExtend 32) <<< (if shift12 then 12 else 0) =
      BitVec.ofNat 32 (match shift12 with | true => Nat.shiftLeft imm12.toFin.val 12 | false => imm12.toFin.val) := by
  cases shift12 with
  | false =>
      apply BitVec.eq_of_toNat_eq
      have hlt : imm12.toNat < 2 ^ 32 := Nat.lt_trans imm12.isLt (by decide)
      simp [Nat.mod_eq_of_lt hlt]
  | true =>
      apply BitVec.eq_of_toNat_eq
      have hlt : imm12.toNat < 2 ^ 32 := Nat.lt_trans imm12.isLt (by decide)
      simp only [↓reduceIte, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt]
      rfl

private theorem bv_ffff_shiftLeft (hw : Nat) :
    (0xffff#64 <<< hw) = BitVec.ofNat 64 (Nat.shiftLeft 0xffff hw) := by
  apply BitVec.eq_of_toNat_eq; rfl

private theorem liftInstMoveWideFast_eq (w : RegWidth) (op : MoveWideOp) (rd : Reg)
    (imm16 : BitVec 16) (hw : Nat) (lay : FrameLayout) (st : FnLiftState)
    (flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) :
    liftInstMoveWideFast w op rd imm16 hw lay st flavor stackArgs =
      liftFnInst lay st { inst := .moveWide w op rd imm16 hw, reloc := .none } flavor stackArgs := by
  dsimp only [liftInstMoveWideFast, liftFnInst]
  rw [bv_zeroExtend64_shiftLeft, bv_ffff_shiftLeft]
  have htr : (BitVec.ofNat 64 (Nat.shiftLeft imm16.toFin.val hw)).truncate 32 =
      BitVec.ofNat 32 (Nat.shiftLeft imm16.toFin.val hw) := by
    rw [← bv_zeroExtend64_shiftLeft]; exact bv_zeroExtend64_shiftLeft_trunc32 imm16 hw
  simp only [htr, writeGprFast_eq, readReg64Fast_eq, readReg32Fast_eq, Bind.bind, Option.bind]
  cases w <;> cases op <;> try rfl
  · cases st.readReg32 rd <;> rfl
  · cases st.readReg64 lay rd <;> rfl

private theorem liftInstAddSubImmGenFast_eq (lay : FrameLayout) (st : FnLiftState)
    (w : RegWidth) (op : AddSubOp) (rd rn : Reg) (imm12 : BitVec 12) (shift12 : Bool) :
    liftInstAddSubImmGenFast lay st w op rd rn imm12 shift12 =
      liftFnAddSubImmGen lay st w op rd rn imm12 shift12 := by
  unfold liftInstAddSubImmGenFast liftFnAddSubImmGen
  simp only [bv_imm12_shift64, bv_imm12_shift32, readReg64Fast_eq, readReg32Fast_eq,
    writeGprFast_eq, Bind.bind, Option.bind]
  cases w with
  | W64 => cases st.readReg64 lay rn <;> rfl
  | W32 => cases st.readReg32 rn <;> rfl

private theorem liftInstAddSubImmFast_eq (w : RegWidth) (op : AddSubOp) (rd rn : Reg)
    (imm12 : BitVec 12) (shift12 : Bool) (lay : FrameLayout) (st : FnLiftState)
    (flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) :
    liftInstAddSubImmFast w op rd rn imm12 shift12 lay st flavor stackArgs =
      liftFnInst lay st { inst := .addSubImm w op rd rn imm12 shift12, reloc := .none } flavor stackArgs := by
  have himmVal : (match shift12 with | true => Nat.shiftLeft imm12.toFin.val 12 | false => imm12.toFin.val) =
      imm12.toNat * (if shift12 then 4096 else 1) := by
    cases shift12 with
    | false => simp
    | true => change imm12.toNat <<< 12 = imm12.toNat * 4096; simp [Nat.shiftLeft_eq]
  unfold liftInstAddSubImmFast liftFnInst
  simp only [liftInstAddSubImmGenFast_eq, readRegSymFast_eq, writeGprFast_eq,
    fastNegNat_eq, fastIntBle_eq, fastIntMod16Zero_eq, himmVal]
  cases w with
  | W32 =>
      cases st.readRegSym rn with
      | some sv => cases sv <;> rfl
      | none => rfl
  | W64 =>
      cases op with
      | ADDS | SUBS =>
          cases st.readRegSym rn with
          | some sv => cases sv <;> rfl
          | none => rfl
      | ADD =>
          cases rd with
          | xzr =>
              cases st.readRegSym rn with
              | some sv => cases sv <;> rfl
              | none => rfl
          | sp =>
              cases st.readRegSym rn with
              | some sv =>
                  cases sv with
                  | entrySp baseOff =>
                      dsimp only []
                      cases decide (-(Int.ofNat lay.frameSize) ≤ baseOff + Int.ofNat (imm12.toNat * (if shift12 then 4096 else 1))) <;>
                      cases decide (baseOff + Int.ofNat (imm12.toNat * (if shift12 then 4096 else 1)) ≤ 0) <;>
                      cases ((baseOff + Int.ofNat (imm12.toNat * (if shift12 then 4096 else 1))) % 16 == 0) <;>
                      rfl
                  | _ => rfl
              | none => rfl
          | gpr idx =>
              cases st.readRegSym rn with
              | some sv =>
                  cases sv with
                  | entrySp baseOff =>
                      dsimp only []
                      cases decide (-(Int.ofNat lay.frameSize) ≤ baseOff + Int.ofNat (imm12.toNat * (if shift12 then 4096 else 1))) <;>
                      cases decide (baseOff + Int.ofNat (imm12.toNat * (if shift12 then 4096 else 1)) ≤ 0) <;> rfl
                  | _ => rfl
              | none => rfl
      | SUB =>
          cases rd with
          | xzr =>
              cases st.readRegSym rn with
              | some sv => cases sv <;> rfl
              | none => rfl
          | sp =>
              cases st.readRegSym rn with
              | some sv =>
                  cases sv with
                  | entrySp baseOff =>
                      dsimp only []
                      cases decide (-(Int.ofNat lay.frameSize) ≤ baseOff - Int.ofNat (imm12.toNat * (if shift12 then 4096 else 1))) <;>
                      cases decide (baseOff - Int.ofNat (imm12.toNat * (if shift12 then 4096 else 1)) ≤ 0) <;>
                      cases ((baseOff - Int.ofNat (imm12.toNat * (if shift12 then 4096 else 1))) % 16 == 0) <;>
                      rfl
                  | _ => rfl
              | none => rfl
          | gpr idx =>
              cases st.readRegSym rn with
              | some sv =>
                  cases sv with
                  | entrySp baseOff =>
                      dsimp only []
                      cases decide (-(Int.ofNat lay.frameSize) ≤ baseOff - Int.ofNat (imm12.toNat * (if shift12 then 4096 else 1))) <;>
                      cases decide (baseOff - Int.ofNat (imm12.toNat * (if shift12 then 4096 else 1)) ≤ 0) <;> rfl
                  | _ => rfl
              | none => rfl

private theorem liftInstAddSubShiftGenFast_eq (lay : FrameLayout) (st : FnLiftState)
    (w : RegWidth) (op : AddSubOp) (rd rn rm : Reg) (sh : ShiftType) (amt : Nat) :
    liftInstAddSubShiftGenFast lay st w op rd rn rm sh amt =
      liftFnAddSubShiftGen lay st w op rd rn rm sh amt := by
  dsimp only [liftInstAddSubShiftGenFast, liftFnAddSubShiftGen]
  simp only [readReg64Fast_eq, readReg32Fast_eq, liftFnShiftImmFast_eq, writeGprFast_eq,
    Bind.bind, Option.bind]
  cases w with
  | W64 =>
      cases st.readReg64 lay rn with
      | none => rfl
      | some p1 =>
          rcases p1 with ⟨rnId, st1⟩; dsimp only []
          cases st1.readReg64 lay rm with
          | none => rfl
          | some p2 =>
              rcases p2 with ⟨rmId, st2⟩; dsimp only []
              cases liftFnShiftImm st2 .W64 sh amt rmId false <;> rfl
  | W32 =>
      cases st.readReg32 rn with
      | none => rfl
      | some p1 =>
          rcases p1 with ⟨rnId, st1⟩; dsimp only []
          cases st1.readReg32 rm with
          | none => rfl
          | some p2 =>
              rcases p2 with ⟨rmId, st2⟩; dsimp only []
              cases liftFnShiftImm st2 .W32 sh amt rmId false <;> rfl

private theorem readReg64_of_readGpr_some {lay : FrameLayout} {st : FnLiftState} {r : Reg} {sv : SymVal}
    (h : st.readGpr r = some sv) : st.readReg64 lay r = materialize64 lay st sv := by
  cases r with
  | sp | xzr => cases h
  | gpr idx =>
      unfold FnLiftState.readGpr at h
      unfold FnLiftState.readReg64
      cases hlt : decide (idx.toNat < 31) with
      | false => simp [hlt] at h
      | true => simp [hlt] at h ⊢; rw [h]

private theorem materialize64_preserves_gpr (lay : FrameLayout) (st : FnLiftState) (sv : SymVal)
    {id : Nat} {st1 : FnLiftState} (h : materialize64 lay st sv = some (id, st1)) :
    st1.gpr = st.gpr := by
  cases sv with
  | ssa _ ty =>
      cases ty <;> simp [materialize64, FnLiftState.emit1, FnLiftState.pushOp] at h
      · exact h.2.symm ▸ rfl
      · exact h.2.symm ▸ rfl
  | entrySp off =>
      dsimp only [materialize64, materializeEntrySp] at h
      by_cases hnn : 0 ≤ (lay.frameSize : Int) + off
      · have hnn' : decide (0 ≤ Int.ofNat lay.frameSize + off) = true := decide_eq_true hnn
        rw [hnn'] at h; simp only [↓reduceIte] at h
        cases hfind : lay.findAllocaPtr (Int.ofNat lay.frameSize + off).toNat with
        | none => rw [hfind] at h; cases h
        | some p =>
            rcases p with ⟨aId, delta⟩
            rw [hfind] at h
            simp only [Option.some.injEq, FnLiftState.emit0, FnLiftState.pushOp, Prod.mk.injEq] at h
            rw [← h.2]
      · have hnn' : decide (0 ≤ Int.ofNat lay.frameSize + off) = false := decide_eq_false hnn
        rw [hnn'] at h; cases h
  | savedCallee _ | savedD _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ | codeTarget _ _ _ =>
      simp only [materialize64, FnLiftState.pushOp, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]

private theorem liftInstAddSubShiftFast_eq (w : RegWidth) (op : AddSubOp) (rd rn rm : Reg)
    (sh : ShiftType) (amt : Nat) (lay : FrameLayout) (st : FnLiftState)
    (flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) :
    liftInstAddSubShiftFast w op rd rn rm sh amt lay st flavor stackArgs =
      liftFnInst lay st { inst := .addSubShift w op rd rn rm sh amt, reloc := .none } flavor stackArgs := by
  dsimp only [liftInstAddSubShiftFast, liftFnInst]
  simp only [liftInstAddSubShiftGenFast_eq, readGprFast_eq, readReg64Fast_eq, materialize64Fast_eq,
    writeGprFast_eq, nat_blt_eq_decide', Bind.bind, Option.bind]
  cases w with
  | W32 => rfl
  | W64 =>
      cases op with
      | ADDS | SUB | SUBS => rfl
      | ADD =>
          cases sh with
          | LSR | ASR | ROR => rfl
          | LSL =>
              cases hrn : st.readGpr rn with
              | none =>
                  cases hrm : st.readGpr rm with
                  | none => rfl
                  | some svM =>
                      cases svM with
                      | codeAnchor anchorOff =>
                          dsimp only []
                          rw [nat_beq_eq_beq]
                          cases (amt == 0) with
                          | false => rfl
                          | true => cases st.readReg64 lay rn <;> rfl
                      | _ => rfl
              | some svN =>
                  cases svN with
                  | codeAnchor anchorOff =>
                      dsimp only []
                      cases decide (amt < 64) with
                      | false => rfl
                      | true => cases st.readReg64 lay rm <;> rfl
                  | ssa _ _ | entrySp _ | savedCallee _ | savedD _ | symPage _ _ _ | gotPage _ _ | codeTarget _ _ _ =>
                      cases hrm : st.readGpr rm with
                      | none => rfl
                      | some svM =>
                          cases svM with
                          | codeAnchor anchorOff =>
                              dsimp only []
                              rw [readReg64_of_readGpr_some hrn, nat_beq_eq_beq]
                              cases (amt == 0) with
                              | false => rfl
                              | true => cases materialize64 lay st _ <;> rfl
                          | ssa _ _ | entrySp _ | savedCallee _ | savedD _ | symPage _ _ _ | gotPage _ _ | codeTarget _ _ _ =>
                              dsimp only [liftFnAddSubShiftGen, Bind.bind, Option.bind]
                              rw [readReg64_of_readGpr_some hrn]
                              cases hm1 : materialize64 lay st _ with
                              | none => rfl
                              | some p1 =>
                                  rcases p1 with ⟨rnId, st1⟩
                                  dsimp only []
                                  have hrm1 : st1.readGpr rm = st.readGpr rm := by
                                    cases rm with
                                    | sp | xzr => rfl
                                    | gpr idx =>
                                        simp only [FnLiftState.readGpr, materialize64_preserves_gpr lay st _ hm1]
                                  rw [hrm] at hrm1
                                  rw [readReg64_of_readGpr_some hrm1]
                                  cases materialize64 lay st1 _ with
                                  | none => rfl
                                  | some p2 =>
                                      rcases p2 with ⟨rmId, st2⟩
                                      dsimp only [liftFnShiftImm]
                                      rw [nat_beq_eq_beq]
                                      cases (amt == 0) <;> rfl

private theorem liftInstLogicalShiftGenFast_eq (lay : FrameLayout) (st : FnLiftState)
    (w : RegWidth) (op : LogicalOp) (rd rn rm : Reg) (sh : ShiftType) (amt : Nat) :
    liftInstLogicalShiftGenFast lay st w op rd rn rm sh amt =
      liftFnLogicalShiftGen lay st w op rd rn rm sh amt := by
  dsimp only [liftInstLogicalShiftGenFast, liftFnLogicalShiftGen]
  simp only [readReg64Fast_eq, readReg32Fast_eq, liftFnShiftImmFast_eq, writeGprFast_eq,
    Bind.bind, Option.bind]
  cases w with
  | W64 =>
      cases st.readReg64 lay rn with
      | none => rfl
      | some p1 =>
          rcases p1 with ⟨rnId, st1⟩; dsimp only []
          cases st1.readReg64 lay rm with
          | none => rfl
          | some p2 =>
              rcases p2 with ⟨rmId, st2⟩; dsimp only []
              cases liftFnShiftImm st2 .W64 sh amt rmId true with
              | none => rfl
              | some p3 => cases op <;> rfl
  | W32 =>
      cases st.readReg32 rn with
      | none => rfl
      | some p1 =>
          rcases p1 with ⟨rnId, st1⟩; dsimp only []
          cases st1.readReg32 rm with
          | none => rfl
          | some p2 =>
              rcases p2 with ⟨rmId, st2⟩; dsimp only []
              cases liftFnShiftImm st2 .W32 sh amt rmId true with
              | none => rfl
              | some p3 => cases op <;> rfl

private theorem liftInstLogicalShiftFast_eq (w : RegWidth) (op : LogicalOp) (rd rn rm : Reg)
    (sh : ShiftType) (amt : Nat) (lay : FrameLayout) (st : FnLiftState)
    (flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) :
    liftInstLogicalShiftFast w op rd rn rm sh amt lay st flavor stackArgs =
      liftFnInst lay st { inst := .logicalShift w op rd rn rm sh amt, reloc := .none } flavor stackArgs := by
  unfold liftInstLogicalShiftFast liftFnInst
  simp only [liftInstLogicalShiftGenFast_eq, readRegSymFast_eq, writeGprFast_eq, materialize64Fast_eq]
  cases w with
  | W32 => cases st.readRegSym rm with | none => rfl | some sv => cases sv <;> rfl
  | W64 =>
      cases op with
      | AND | ANDS | EOR | BIC | BICS | ORN | EON =>
          cases st.readRegSym rm with | none => rfl | some sv => cases sv <;> rfl
      | ORR =>
          cases rn with
          | sp | gpr _ =>
              cases st.readRegSym rm with | none => rfl | some sv => cases sv <;> rfl
          | xzr =>
              cases sh with
              | LSR | ASR | ROR =>
                  cases st.readRegSym rm with | none => rfl | some sv => cases sv <;> rfl
              | LSL =>
                  cases amt with
                  | succ _ =>
                      cases st.readRegSym rm with | none => rfl | some sv => cases sv <;> rfl
                  | zero =>
                      cases hrm : st.readRegSym rm with
                      | some sv =>
                          cases sv with
                          | entrySp _ | savedCallee _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ | codeTarget _ _ _ => rfl
                          | ssa _ _ | savedD _ =>
                              dsimp only [liftFnLogicalShiftGen, FnLiftState.readReg64, Bind.bind, Option.bind]
                              cases rm with
                              | sp => cases hrm
                              | xzr => cases hrm
                              | gpr idx =>
                                  unfold FnLiftState.readRegSym at hrm
                                  cases hlt : decide (idx.toNat < 31) with
                                  | false => simp [hlt] at hrm
                                  | true =>
                                      simp only [hlt, ↓reduceIte] at hrm ⊢
                                      have hgpr : (st.emit0 (.const64 0#64)).2.gpr = st.gpr := rfl
                                      rw [hgpr, hrm]; dsimp only []
                                      cases materialize64 lay (st.emit0 (.const64 0#64)).2 _ with
                                      | none => rfl
                                      | some p => rcases p with ⟨_, _⟩; rfl
                      | none =>
                          dsimp only [liftFnLogicalShiftGen, FnLiftState.readReg64, Bind.bind, Option.bind]
                          cases rm with
                          | sp => cases hrm
                          | xzr => rfl
                          | gpr idx =>
                              unfold FnLiftState.readRegSym at hrm
                              cases hlt : decide (idx.toNat < 31) with
                              | false => simp [hlt]
                              | true =>
                                  simp only [hlt, ↓reduceIte] at hrm ⊢
                                  have hgpr : (st.emit0 (.const64 0#64)).2.gpr = st.gpr := rfl
                                  rw [hgpr, hrm]

private theorem liftInstLogicalImmFast_eq (w : RegWidth) (op : LogicalOp) (rd rn : Reg) (imm : BitVec 64)
    (lay : FrameLayout) (st : FnLiftState) (flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) :
    liftInstLogicalImmFast w op rd rn imm lay st flavor stackArgs =
      liftFnInst lay st { inst := .logicalImm w op rd rn imm, reloc := .none } flavor stackArgs := by
  unfold liftInstLogicalImmFast liftFnInst
  simp only [readReg64Fast_eq, readReg32Fast_eq, writeGprFast_eq, Bind.bind, Option.bind]
  cases w with
  | W64 =>
      cases st.readReg64 lay rn with
      | none => rfl
      | some p => cases op <;> rfl
  | W32 =>
      cases st.readReg32 rn with
      | none => rfl
      | some p => cases op <;> rfl

private theorem liftInstLdrGenFast_eq (lay : FrameLayout) (st : FnLiftState)
    (rw : RegWidth) (mw : MemWidth) (signed : Bool) (rt : Reg) (addr : AddrMode) :
    liftInstLdrGenFast lay st rw mw signed rt addr = liftFnLdrGen lay st rw mw signed rt addr := by
  unfold liftInstLdrGenFast liftFnLdrGen
  simp only [liftFnAddrModeFast_eq, fastRegBeq_eq, writeGprFast_eq, Bind.bind, Option.bind]
  cases liftFnAddrMode lay st addr with
  | none => rfl
  | some p =>
      rcases p with ⟨addrId, wb?, st1⟩
      have hout : (match rw with | .W64 => true | .W32 => false) = (rw == .W64) := by cases rw <;> rfl
      simp only [hout]
      cases wb? with
      | none => rfl
      | some wb =>
          rcases wb with ⟨wbReg, wbId⟩; dsimp only []
          cases (rt == wbReg) with
          | true => rfl
          | false => cases (st1.pushOp _).2.writeGpr wbReg _ <;> rfl

private theorem liftInstLdrFast_eq (rw : RegWidth) (mw : MemWidth) (signed : Bool) (rt : Reg)
    (addr : AddrMode) (lay : FrameLayout) (st : FnLiftState)
    (flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) :
    liftInstLdrFast rw mw signed rt addr lay st flavor stackArgs =
      liftFnInst lay st { inst := .ldr rw mw signed rt addr, reloc := .none } flavor stackArgs := by
  dsimp only [liftInstLdrFast, liftFnInst]
  simp only [liftInstLdrGenFast_eq, resolveDirectPrivateSlotFast_eq, resolveDirectStackArgFast_eq,
    readPrivateSlot64Fast_eq, fastListGetJoin_eq, writeGprFast_eq, fastNegNat_eq, fastIntBle_eq,
    fastIntMod16Zero_eq, Bind.bind, Option.bind]
  cases addr with
  | Offset rn imm | UnscaledOffset rn imm =>
      cases hfb : isFrameBaseRegFast rn with
      | false =>
          have hps := resolveDirectPrivateSlot_of_not_fb (lay := lay) (st := st) (imm := imm) (w := 8) hfb
          have hsa : ∀ w, resolveDirectStackArg lay rn st imm w = none := fun w =>
            resolveDirectStackArg_of_not_fb hfb
          cases rw <;> cases mw <;> cases signed <;> simp [hfb, hps, hsa]
      | true =>
          simp only [hfb]
          cases rw <;> cases mw <;> cases signed
          all_goals
            dsimp only []
            first
            | (cases resolveDirectPrivateSlot lay rn st imm 8 with
               | some sid =>
                   dsimp only []
                   first
                   | (cases readPrivateSlot64 st sid <;> rfl)
                   | (cases (st.slots[sid]?).join with
                      | none => rfl
                      | some sv => cases sv with | ssa _ ty => cases ty <;> rfl | _ => rfl)
               | none =>
                   dsimp only []
                   cases resolveDirectStackArg lay rn st imm _ with
                   | none => rfl
                   | some p => rcases p with ⟨sIdx, bo⟩; dsimp only []; cases (stackArgs[sIdx]?).join <;> rfl)
            | (cases resolveDirectStackArg lay rn st imm _ with
               | none => rfl
               | some p => rcases p with ⟨sIdx, bo⟩; dsimp only []; cases (stackArgs[sIdx]?).join <;> rfl)
  | PostIndex rn imm =>
      cases rn with
      | gpr _ | xzr => cases rw <;> cases mw <;> cases signed <;> rfl
      | sp =>
          cases rw <;> cases mw <;> cases signed <;> try rfl
          dsimp only []
          cases resolveDirectPrivateSlot lay .sp st 0#64 8 with
          | none => rfl
          | some sid =>
              dsimp only []
              cases readPrivateSlot64 st sid with
              | none => rfl
              | some sv =>
                  dsimp only []
                  cases decide (-(Int.ofNat lay.frameSize) ≤ st.spOff + imm.toInt) <;>
                  cases decide (st.spOff + imm.toInt ≤ 0) <;>
                  cases ((st.spOff + imm.toInt) % 16 == 0) <;> rfl
  | PreIndex _ _ | RegOffset _ _ _ _ => cases rw <;> cases mw <;> cases signed <;> rfl

private theorem liftInstStrGenFast_eq (lay : FrameLayout) (st : FnLiftState)
    (mw : MemWidth) (rt : Reg) (addr : AddrMode) :
    liftInstStrGenFast lay st mw rt addr = liftFnStrGen lay st mw rt addr := by
  dsimp only [liftInstStrGenFast, liftFnStrGen]
  simp only [liftFnAddrModeFast_eq, readReg64OrUndefFast_eq, readReg32OrUndefFast_eq,
    fastRegBeq_eq, writeGprFast_eq, Bind.bind, Option.bind]
  cases liftFnAddrMode lay st addr with
  | none => rfl
  | some p =>
      rcases p with ⟨addrId, wb?, st1⟩
      dsimp only []
      cases mw <;>
        (first
         | cases st1.readReg64OrUndef lay rt with
           | none => rfl
           | some p2 =>
               rcases p2 with ⟨valId, st2⟩; dsimp only []
               cases wb? with
               | none => rfl
               | some wb => rcases wb with ⟨wbReg, wbId⟩; dsimp only []; cases (rt == wbReg) <;> rfl
         | cases st1.readReg32OrUndef rt with
           | none => rfl
           | some p2 =>
               rcases p2 with ⟨valId, st2⟩; dsimp only []
               cases wb? with
               | none => rfl
               | some wb => rcases wb with ⟨wbReg, wbId⟩; dsimp only []; cases (rt == wbReg) <;> rfl)

private theorem liftInstStrFast_eq (mw : MemWidth) (rt : Reg) (addr : AddrMode)
    (lay : FrameLayout) (st : FnLiftState) (flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) :
    liftInstStrFast mw rt addr lay st flavor stackArgs =
      liftFnInst lay st { inst := .str mw rt addr, reloc := .none } flavor stackArgs := by
  dsimp only [liftInstStrFast, liftFnInst]
  let stC : FnLiftState := { st with exclMon := none }
  simp only [liftInstStrGenFast_eq, resolveDirectPrivateSlotFast_eq, readRegSymForSlot64Fast_eq,
    setSlotFast_eq, readReg32Fast_eq, readReg64Fast_eq, materializeEntrySpFast_eq,
    fastNegNat_eq, fastIntBle_eq, fastIntMod16Zero_eq, Bind.bind, Option.bind]
  cases mw with
  | B8 | H16 => cases addr <;> rfl
  | W32 =>
      cases addr with
      | Offset rn imm | UnscaledOffset rn imm =>
          cases hfb : isFrameBaseRegFast rn with
          | false =>
              have hps := resolveDirectPrivateSlot_of_not_fb (lay := lay) (st := { st with exclMon := none }) (imm := imm) (w := 8) hfb
              simp [hfb, hps]
          | true =>
              simp only [hfb]
              cases resolveDirectPrivateSlot lay rn stC imm 8 with
              | none => rfl
              | some sid => dsimp only []; cases stC.readReg32 rt with | none => rfl | some p => rcases p with ⟨_, _⟩; rfl
      | _ => rfl
  | X64 =>
      cases addr with
      | Offset rn imm | UnscaledOffset rn imm =>
          cases hfb : isFrameBaseRegFast rn with
          | false =>
              have hps := resolveDirectPrivateSlot_of_not_fb (lay := lay) (st := { st with exclMon := none }) (imm := imm) (w := 8) hfb
              simp [hfb, hps]
          | true =>
              simp only [hfb]
              cases resolveDirectPrivateSlot lay rn stC imm 8 with
              | none => rfl
              | some sid => dsimp only []; cases readRegSymForSlot64 stC rt with | none => rfl | some p => rcases p with ⟨_, _⟩; rfl
      | PreIndex rn imm =>
          cases rn with
          | gpr _ | xzr => rfl
          | sp =>
              dsimp only []
              cases decide (-(Int.ofNat lay.frameSize) ≤ stC.spOff + imm.toInt) <;>
              cases decide (stC.spOff + imm.toInt ≤ 0) <;>
              cases ((stC.spOff + imm.toInt) % 16 == 0) <;> try rfl
              simp only [Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases resolveDirectPrivateSlot lay .sp { stC with spOff := stC.spOff + imm.toInt } 0#64 8 with
              | some sid => dsimp only []; cases readRegSymForSlot64 stC rt with | none => rfl | some p => rcases p with ⟨_, _⟩; rfl
              | none =>
                  dsimp only []
                  cases materializeEntrySp lay stC (stC.spOff + imm.toInt) with
                  | none => rfl
                  | some p =>
                      rcases p with ⟨_, st1⟩; dsimp only []
                      cases st1.readReg64 lay rt with | none => rfl | some p2 => rcases p2 with ⟨_, _⟩; rfl
      | PostIndex rn imm =>
          cases rn with
          | gpr _ | xzr => rfl
          | sp =>
              dsimp only []
              cases decide (-(Int.ofNat lay.frameSize) ≤ stC.spOff + imm.toInt) <;>
              cases decide (stC.spOff + imm.toInt ≤ 0) <;>
              cases ((stC.spOff + imm.toInt) % 16 == 0) <;> try rfl
              simp only [Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases resolveDirectPrivateSlot lay .sp stC 0#64 8 with
              | some sid => dsimp only []; cases readRegSymForSlot64 stC rt with | none => rfl | some p => rcases p with ⟨_, _⟩; rfl
              | none =>
                  dsimp only []
                  cases materializeEntrySp lay stC stC.spOff with
                  | none => rfl
                  | some p =>
                      rcases p with ⟨_, st1⟩; dsimp only []
                      cases st1.readReg64 lay rt with | none => rfl | some p2 => rcases p2 with ⟨_, _⟩; rfl
      | RegOffset _ _ _ _ => rfl

private theorem liftInstStpGenFast_eq (lay : FrameLayout) (st : FnLiftState)
    (rt1 rt2 : Reg) (addr : AddrMode) :
    liftInstStpGenFast lay st rt1 rt2 addr = liftFnStpGen lay st rt1 rt2 addr := by
  dsimp only [liftInstStpGenFast, liftFnStpGen]
  simp only [liftFnAddrModeFast_eq, readReg64OrUndefFast_eq, writeGprFast_eq, Bind.bind, Option.bind]
  cases liftFnAddrMode lay st addr with
  | none => rfl
  | some p =>
      rcases p with ⟨addrId, wb?, st1⟩; dsimp only []
      cases st1.readReg64OrUndef lay rt1 with
      | none => rfl
      | some p2 =>
          rcases p2 with ⟨v1Id, st2⟩; dsimp only []
          cases st2.readReg64OrUndef lay rt2 with
          | none => rfl
          | some p3 => rcases p3 with ⟨v2Id, st3⟩; dsimp only []; cases wb? <;> rfl

private theorem liftInstStpFast_eq (w : RegWidth) (rt1 rt2 : Reg) (addr : AddrMode)
    (lay : FrameLayout) (st : FnLiftState) (flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) :
    liftInstStpFast w rt1 rt2 addr lay st flavor stackArgs =
      liftFnInst lay st { inst := .stp w rt1 rt2 addr, reloc := .none } flavor stackArgs := by
  dsimp only [liftInstStpFast, liftFnInst]
  let stC : FnLiftState := { st with exclMon := none }
  simp only [liftInstStpGenFast_eq, resolveDirectPrivateSlotPairFast_eq, readRegSymForSlot64Fast_eq,
    setSlotFast_eq, fastNegNat_eq, fastIntBle_eq, fastIntMod16Zero_eq, Bind.bind, Option.bind]
  cases w with
  | W32 => cases addr <;> rfl
  | W64 =>
      cases addr with
      | Offset rn imm =>
          cases hfb : isFrameBaseRegFast rn with
          | false =>
              have hps := resolveDirectPrivateSlotPair_of_not_fb (lay := lay) (st := { st with exclMon := none }) (imm := imm) hfb
              simp [hfb, hps]
          | true =>
              simp only [hfb]
              cases resolveDirectPrivateSlotPair lay rn stC imm with
              | none => rfl
              | some sp =>
                  rcases sp with ⟨s1, s2⟩; dsimp only []
                  cases readRegSymForSlot64 stC rt1 with
                  | none => rfl
                  | some p1 =>
                      rcases p1 with ⟨sv1, st1⟩; dsimp only []
                      cases readRegSymForSlot64 st1 rt2 with
                      | none => rfl
                      | some p2 =>
                          rcases p2 with ⟨sv2, st2⟩; dsimp only []
                          cases st2.setLoc (.slot s1) (some sv1) <;> rfl
      | PreIndex rn imm =>
          cases rn with
          | gpr _ | xzr => rfl
          | sp =>
              dsimp only []
              cases decide (-(Int.ofNat lay.frameSize) ≤ stC.spOff + imm.toInt) <;>
              cases decide (stC.spOff + imm.toInt ≤ 0) <;>
              cases ((stC.spOff + imm.toInt) % 16 == 0) <;> try rfl
              simp only [Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases resolveDirectPrivateSlotPair lay .sp { stC with spOff := stC.spOff + imm.toInt } 0#64 with
              | none => rfl
              | some sp =>
                  rcases sp with ⟨s1, s2⟩; dsimp only []
                  cases readRegSymForSlot64 stC rt1 with
                  | none => rfl
                  | some p1 =>
                      rcases p1 with ⟨sv1, st1⟩; dsimp only []
                      cases readRegSymForSlot64 st1 rt2 with
                      | none => rfl
                      | some p2 =>
                          rcases p2 with ⟨sv2, st2⟩; dsimp only []
                          cases FnLiftState.setLoc { st2 with spOff := stC.spOff + imm.toInt } (.slot s1) (some sv1) <;> rfl
      | UnscaledOffset _ _ | PostIndex _ _ | RegOffset _ _ _ _ => rfl

private theorem liftInstLdpGenFast_eq (lay : FrameLayout) (st : FnLiftState)
    (rt1 rt2 : Reg) (addr : AddrMode) :
    liftInstLdpGenFast lay st rt1 rt2 addr = liftFnLdpGen lay st rt1 rt2 addr := by
  dsimp only [liftInstLdpGenFast, liftFnLdpGen]
  simp only [fastRegBeq_eq, liftFnAddrModeFast_eq, writeGprFast_eq, Bind.bind, Option.bind]
  cases (rt1 == rt2) with
  | true => rfl
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases liftFnAddrMode lay st addr with
      | none => rfl
      | some p =>
          rcases p with ⟨addrId, wb?, st1⟩; dsimp only []
          cases wb? with
          | none =>
              dsimp only []
              cases (st1.pushPairOp _).2.writeGpr rt1 _ <;> rfl
          | some wb =>
              rcases wb with ⟨wbReg, wbId⟩; dsimp only []
              cases (rt1 == wbReg || rt2 == wbReg) with
              | true => rfl
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  cases (st1.pushPairOp _).2.writeGpr wbReg _ with
                  | none => rfl
                  | some st3 => dsimp only []; cases st3.writeGpr rt1 _ <;> rfl

private theorem liftInstLdpFast_eq (w : RegWidth) (signed : Bool) (rt1 rt2 : Reg) (addr : AddrMode)
    (lay : FrameLayout) (st : FnLiftState) (flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) :
    liftInstLdpFast w signed rt1 rt2 addr lay st flavor stackArgs =
      liftFnInst lay st { inst := .ldp w signed rt1 rt2 addr, reloc := .none } flavor stackArgs := by
  dsimp only [liftInstLdpFast]
  cases w with
  | W32 => rfl
  | W64 =>
      cases signed with
      | true => rfl
      | false =>
          cases addr with
          | Offset rn imm =>
              dsimp only [liftFnInst]
              simp only [fastRegBeq_eq, liftInstLdpGenFast_eq, resolveDirectPrivateSlotPairFast_eq,
                resolveDirectStackArgPairFast_eq, readPrivateSlot64Fast_eq, fastListGetJoin_eq,
                writeGprFast_eq, Bind.bind, Option.bind]
              cases (rt1 == rt2) with
              | true => rfl
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  cases hfb : isFrameBaseRegFast rn with
                  | false =>
                      have hps := resolveDirectPrivateSlotPair_of_not_fb (lay := lay) (st := st) (imm := imm) hfb
                      have hsa := resolveDirectStackArgPair_of_not_fb (lay := lay) (st := st) (imm := imm) hfb
                      simp [hps, hsa]
                  | true =>
                      cases resolveDirectPrivateSlotPair lay rn st imm with
                      | some sp =>
                          rcases sp with ⟨s1, s2⟩; dsimp only []
                          cases readPrivateSlot64 st s1 with
                          | none => rfl
                          | some sv1 =>
                              dsimp only []
                              cases readPrivateSlot64 st s2 with
                              | none => rfl
                              | some sv2 => dsimp only []; cases st.writeGpr rt1 sv1 <;> rfl
                      | none =>
                          dsimp only []
                          cases resolveDirectStackArgPair lay rn st imm with
                          | none => rfl
                          | some sp =>
                              rcases sp with ⟨s1, s2⟩; dsimp only []
                              cases (stackArgs[s1]?).join with
                              | none => rfl
                              | some id1 =>
                                  dsimp only []
                                  cases (stackArgs[s2]?).join with
                                  | none => rfl
                                  | some id2 => dsimp only []; cases st.writeGpr rt1 (.ssa id1 .i64) <;> rfl
          | PostIndex rn imm =>
              cases rn with
              | gpr _ | xzr =>
                  dsimp only [liftFnInst]; exact liftInstLdpGenFast_eq lay st rt1 rt2 _
              | sp =>
                  dsimp only [liftFnInst]
                  simp only [fastRegBeq_eq, resolveDirectPrivateSlotPairFast_eq, readPrivateSlot64Fast_eq,
                    writeGprFast_eq, fastNegNat_eq, fastIntBle_eq, fastIntMod16Zero_eq, Bind.bind, Option.bind]
                  cases (rt1 == rt2) with
                  | true => rfl
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      cases resolveDirectPrivateSlotPair lay .sp st 0#64 with
                      | none => rfl
                      | some sp =>
                          rcases sp with ⟨s1, s2⟩; dsimp only []
                          cases readPrivateSlot64 st s1 with
                          | none => rfl
                          | some sv1 =>
                              dsimp only []
                              cases readPrivateSlot64 st s2 with
                              | none => rfl
                              | some sv2 =>
                                  dsimp only []
                                  cases decide (-(Int.ofNat lay.frameSize) ≤ st.spOff + imm.toInt) <;>
                                  cases decide (st.spOff + imm.toInt ≤ 0) <;>
                                  cases ((st.spOff + imm.toInt) % 16 == 0) <;> try rfl
                                  simp only [Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                  cases FnLiftState.writeGpr { st with spOff := st.spOff + imm.toInt } rt1 sv1 <;> rfl
          | UnscaledOffset _ _ | PreIndex _ _ =>
              dsimp only [liftFnInst]; exact liftInstLdpGenFast_eq lay st rt1 rt2 _
          | RegOffset _ _ _ _ => rfl

private theorem liftInstLdrSimdGenFast_eq (lay : FrameLayout) (st : FnLiftState)
    (sz : SimdMemSize) (vt : VReg) (addr : AddrMode) :
    liftInstLdrSimdGenFast lay st sz vt addr = liftFnLdrSimdGen lay st sz vt addr := by
  dsimp only [liftInstLdrSimdGenFast, liftFnLdrSimdGen]
  simp only [liftFnAddrModeFast_eq, writeGprFast_eq, Bind.bind, Option.bind]
  cases liftFnAddrMode lay st addr with
  | none => rfl
  | some p =>
      rcases p with ⟨addrId, wb?, st1⟩; dsimp only []
      cases wb? with
      | none => rfl
      | some wb => rcases wb with ⟨wbReg, wbId⟩; dsimp only []; cases FnLiftState.writeGpr _ wbReg _ <;> rfl

private theorem liftInstLdrSimdFast_eq (sz : SimdMemSize) (vt : VReg) (addr : AddrMode)
    (lay : FrameLayout) (st : FnLiftState) (flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) :
    liftInstLdrSimdFast sz vt addr lay st flavor stackArgs =
      liftFnInst lay st { inst := .ldrSimd sz vt addr, reloc := .none } flavor stackArgs := by
  dsimp only [liftInstLdrSimdFast, liftFnInst]
  simp only [liftInstLdrSimdGenFast_eq, resolveDirectPrivateSlotFast_eq, resolveDirectStackArgFast_eq,
    resolveDirectStackArgPairFast_eq, readPrivateSlot64Fast_eq, fastListGetJoin_eq,
    fastVRegBeq_eq, fastNegNat_eq, fastIntBle_eq, fastIntMod16Zero_eq, Bind.bind, Option.bind]
  cases sz with
  | B8 | H16 | S32 => cases addr <;> rfl
  | Q128 =>
      cases addr with
      | Offset rn imm | UnscaledOffset rn imm =>
          cases hfb : isFrameBaseRegFast rn with
          | false =>
              have hsa := resolveDirectStackArgPair_of_not_fb (lay := lay) (st := st) (imm := imm) hfb
              simp [hfb, hsa]
          | true =>
              simp only [hfb]
              cases resolveDirectStackArgPair lay rn st imm with
              | none => rfl
              | some sp =>
                  rcases sp with ⟨s1, s2⟩; dsimp only []
                  cases (stackArgs[s1]?).join with
                  | none => rfl
                  | some id1 => dsimp only []; cases (stackArgs[s2]?).join <;> rfl
      | _ => rfl
  | D64 =>
      cases addr with
      | Offset rn imm | UnscaledOffset rn imm =>
          cases hfb : isFrameBaseRegFast rn with
          | false =>
              have hps := resolveDirectPrivateSlot_of_not_fb (lay := lay) (st := st) (imm := imm) (w := 8) hfb
              have hsa := resolveDirectStackArg_of_not_fb (lay := lay) (st := st) (imm := imm) (w := 8) hfb
              simp [hfb, hps, hsa]
          | true =>
              simp only [hfb]
              cases resolveDirectPrivateSlot lay rn st imm 8 with
              | some sid =>
                  dsimp only []
                  cases readPrivateSlot64 st sid with
                  | some sv =>
                      cases sv with
                      | savedD c => dsimp only []; cases (vt == c.toIdx) <;> rfl
                      | _ => rfl
                  | none => rfl
              | none =>
                  dsimp only []
                  cases resolveDirectStackArg lay rn st imm 8 with
                  | none => rfl
                  | some p =>
                      rcases p with ⟨sIdx, bo⟩
                      cases bo with
                      | zero => simp only []; cases (stackArgs[sIdx]?).join <;> rfl
                      | succ _ => rfl
      | PostIndex rn imm =>
          cases rn with
          | gpr _ | xzr => rfl
          | sp =>
              dsimp only []
              cases resolveDirectPrivateSlot lay .sp st 0#64 8 with
              | none => rfl
              | some sid =>
                  dsimp only []
                  cases readPrivateSlot64 st sid with
                  | some sv =>
                      cases sv with
                      | savedD c =>
                          dsimp only [bne]
                          by_cases hvt : (vt == c.toIdx) = true
                          · simp only [hvt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                            cases decide (-(Int.ofNat lay.frameSize) ≤ st.spOff + imm.toInt) <;>
                            cases decide (st.spOff + imm.toInt ≤ 0) <;>
                            cases ((st.spOff + imm.toInt) % 16 == 0) <;> rfl
                          · have hne : (vt == c.toIdx) = false := Bool.eq_false_iff.mpr hvt
                            simp [hne]
                      | _ => rfl
                  | none => rfl
      | PreIndex _ _ | RegOffset _ _ _ _ => rfl

private theorem liftInstStrSimdGenFast_eq (lay : FrameLayout) (st : FnLiftState)
    (sz : SimdMemSize) (vt : VReg) (addr : AddrMode) :
    liftInstStrSimdGenFast lay st sz vt addr = liftFnStrSimdGen lay st sz vt addr := by
  dsimp only [liftInstStrSimdGenFast, liftFnStrSimdGen]
  simp only [liftFnAddrModeFast_eq, writeGprFast_eq, FnLiftState.readVreg, Bind.bind, Option.bind]
  cases liftFnAddrMode lay st addr with
  | none => rfl
  | some p =>
      rcases p with ⟨addrId, wb?, st1⟩; dsimp only []
      have hto : vt.toFin.val = vt.toNat := rfl
      rw [hto]
      cases st1.vreg.get vt.toNat with
      | none => rfl
      | some vnId => cases wb? <;> rfl

private theorem liftInstStrSimdFast_eq (sz : SimdMemSize) (vt : VReg) (addr : AddrMode)
    (lay : FrameLayout) (st : FnLiftState) (flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) :
    liftInstStrSimdFast sz vt addr lay st flavor stackArgs =
      liftFnInst lay st { inst := .strSimd sz vt addr, reloc := .none } flavor stackArgs := by
  dsimp only [liftInstStrSimdFast, liftFnInst]
  let stC : FnLiftState := { st with exclMon := none }
  simp only [liftInstStrSimdGenFast_eq, resolveDirectPrivateSlotFast_eq, setSlotFast_eq,
    fastNegNat_eq, fastIntBle_eq, fastIntMod16Zero_eq, Bind.bind, Option.bind]
  cases sz with
  | B8 | H16 | S32 | Q128 => cases addr <;> rfl
  | D64 =>
      cases addr with
      | Offset rn imm | UnscaledOffset rn imm =>
          cases hfb : isFrameBaseRegFast rn with
          | false =>
              have hps := resolveDirectPrivateSlot_of_not_fb (lay := lay) (st := { st with exclMon := none }) (imm := imm) (w := 8) hfb
              simp [hfb, hps]
          | true =>
              simp only [hfb]
              cases resolveDirectPrivateSlot lay rn stC imm 8 with
              | none => rfl
              | some sid => dsimp only []; cases SimdCalleeReg.ofVReg? vt <;> rfl
      | PreIndex rn imm =>
          cases rn with
          | gpr _ | xzr => rfl
          | sp =>
              dsimp only []
              cases decide (-(Int.ofNat lay.frameSize) ≤ stC.spOff + imm.toInt) <;>
              cases decide (stC.spOff + imm.toInt ≤ 0) <;>
              cases ((stC.spOff + imm.toInt) % 16 == 0) <;> try rfl
              simp only [Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases resolveDirectPrivateSlot lay .sp { stC with spOff := stC.spOff + imm.toInt } 0#64 8 with
              | none => rfl
              | some sid => dsimp only []; cases SimdCalleeReg.ofVReg? vt <;> rfl
      | PostIndex _ _ | RegOffset _ _ _ _ => rfl

private theorem liftInstBitfieldFast_eq (w : RegWidth) (op : BitfieldOp) (rd rn : Reg)
    (immr imms : Nat) (lay : FrameLayout) (st : FnLiftState)
    (flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) :
    liftInstBitfieldFast w op rd rn immr imms lay st flavor stackArgs =
      liftFnInst lay st { inst := .bitfield w op rd rn immr imms, reloc := .none } flavor stackArgs := by
  dsimp only [liftInstBitfieldFast, liftFnInst]
  simp only [readReg64Fast_eq, readReg32Fast_eq, writeGprFast_eq,
    nat_blt_eq_decide', nat_ble_eq_decide', nat_beq_eq_beq, Bind.bind, Option.bind]
  cases w with
  | W32 =>
    cases op with
    | UBFM =>
      by_cases hr : immr < 32
      · have hrt : decide (immr < 32) = true := decide_eq_true hr
        simp only [hrt, Bool.and_true, Bool.true_and]
        by_cases h31 : imms = 31
        · simp only [h31, beq_self_eq_true, ↓reduceIte]
          cases st.readReg32 rn with | none => rfl | some p => rcases p with ⟨_, _⟩; rfl
        · have h31f : (imms == 31) = false := beq_false_of_ne h31
          simp only [h31f, Bool.false_eq_true, ↓reduceIte]
          by_cases hsh : imms + 1 = immr
          · simp only [hsh, beq_self_eq_true, ↓reduceIte]
            cases st.readReg32 rn with | none => rfl | some p => rcases p with ⟨_, _⟩; rfl
          · have hshf : (imms + 1 == immr) = false := beq_false_of_ne hsh
            simp only [hshf, Bool.false_eq_true, ↓reduceIte]
            by_cases hle : immr ≤ imms ∧ imms < 31
            · have h1 : decide (immr ≤ imms) = true := decide_eq_true hle.1
              have h2 : decide (imms < 31) = true := decide_eq_true hle.2
              simp only [h1, h2, Bool.and_true, ↓reduceIte]
              cases st.readReg32 rn with
              | none => rfl
              | some p => rcases p with ⟨_, _⟩; dsimp only []; cases (immr == 0) <;> rfl
            · have hnot : (decide (immr ≤ imms) && decide (imms < 31)) = false := by
                cases h1 : decide (immr ≤ imms) <;> cases h2 : decide (imms < 31) <;> try rfl
                exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ hle
              simp only [hnot, Bool.false_eq_true, ↓reduceIte]
              cases decide (imms < 32) with
              | false => rfl
              | true => simp only [↓reduceIte]; cases st.readReg32 rn with | none => rfl | some p => rcases p with ⟨_, _⟩; rfl
      · have hrf : decide (immr < 32) = false := decide_eq_false hr
        have hnot : (decide (immr ≤ imms) && decide (imms < 31)) = false := by
          cases h1 : decide (immr ≤ imms) <;> cases h2 : decide (imms < 31) <;> try rfl
          have := of_decide_eq_true h1; have := of_decide_eq_true h2; omega
        simp [hrf, hnot]
    | SBFM =>
      by_cases hr : immr < 32
      · have hrt : decide (immr < 32) = true := decide_eq_true hr
        simp only [hrt, Bool.and_true, Bool.true_and]
        by_cases h31 : imms = 31
        · simp only [h31, beq_self_eq_true, ↓reduceIte]
          cases st.readReg32 rn with | none => rfl | some p => rcases p with ⟨_, _⟩; rfl
        · have h31f : (imms == 31) = false := beq_false_of_ne h31
          simp only [h31f, Bool.false_eq_true, ↓reduceIte]
          cases decide (imms < 32) with
          | false => rfl
          | true => simp only [↓reduceIte]; cases st.readReg32 rn with | none => rfl | some p => rcases p with ⟨_, _⟩; rfl
      · simp [decide_eq_false hr]
    | BFM =>
      cases decide (immr < 32) with
      | false => rfl
      | true =>
          cases decide (imms < 32) with
          | false => rfl
          | true =>
              simp only [Bool.and_true, ↓reduceIte]
              cases st.readReg32 rd with
              | none => rfl
              | some p => rcases p with ⟨_, st1⟩; dsimp only []; cases st1.readReg32 rn with | none => rfl | some p2 => rcases p2 with ⟨_, _⟩; rfl
  | W64 =>
    cases op with
    | UBFM =>
      by_cases hr : immr < 64
      · have hrt : decide (immr < 64) = true := decide_eq_true hr
        simp only [hrt, Bool.and_true, Bool.true_and]
        by_cases h63 : imms = 63
        · simp only [h63, beq_self_eq_true, ↓reduceIte]
          cases st.readReg64 lay rn with | none => rfl | some p => rcases p with ⟨_, _⟩; rfl
        · have h63f : (imms == 63) = false := beq_false_of_ne h63
          simp only [h63f, Bool.false_eq_true, ↓reduceIte]
          by_cases hsh : imms + 1 = immr
          · simp only [hsh, beq_self_eq_true, ↓reduceIte]
            cases st.readReg64 lay rn with | none => rfl | some p => rcases p with ⟨_, _⟩; rfl
          · have hshf : (imms + 1 == immr) = false := beq_false_of_ne hsh
            simp only [hshf, Bool.false_eq_true, ↓reduceIte]
            cases decide (imms < 64) with
            | false => rfl
            | true => simp only [↓reduceIte]; cases st.readReg64 lay rn with | none => rfl | some p => rcases p with ⟨_, _⟩; rfl
      · simp [decide_eq_false hr]
    | SBFM =>
      by_cases hr : immr < 64
      · have hrt : decide (immr < 64) = true := decide_eq_true hr
        simp only [hrt, Bool.and_true, Bool.true_and]
        by_cases h63 : imms = 63
        · simp only [h63, beq_self_eq_true, ↓reduceIte]
          cases st.readReg64 lay rn with | none => rfl | some p => rcases p with ⟨_, _⟩; rfl
        · have h63f : (imms == 63) = false := beq_false_of_ne h63
          simp only [h63f, Bool.false_eq_true, ↓reduceIte]
          cases decide (imms < 64) with
          | false => rfl
          | true => simp only [↓reduceIte]; cases st.readReg64 lay rn with | none => rfl | some p => rcases p with ⟨_, _⟩; rfl
      · simp [decide_eq_false hr]
    | BFM =>
      cases decide (immr < 64) with
      | false => rfl
      | true =>
          cases decide (imms < 64) with
          | false => rfl
          | true =>
              simp only [Bool.and_true, ↓reduceIte]
              cases st.readReg64 lay rd with
              | none => rfl
              | some p => rcases p with ⟨_, st1⟩; dsimp only []; cases st1.readReg64 lay rn with | none => rfl | some p2 => rcases p2 with ⟨_, _⟩; rfl

private theorem liftInstExtrFast_eq (w : RegWidth) (rd rn rm : Reg) (lsb : Nat)
    (lay : FrameLayout) (st : FnLiftState) (flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) :
    liftInstExtrFast w rd rn rm lsb lay st flavor stackArgs =
      liftFnInst lay st { inst := .extr w rd rn rm lsb, reloc := .none } flavor stackArgs := by
  dsimp only [liftInstExtrFast, liftFnInst]
  simp only [readReg64Fast_eq, readReg32Fast_eq, writeGprFast_eq, nat_blt_eq_decide', Bind.bind, Option.bind]
  cases w with
  | W64 =>
      cases decide (lsb < 64) with
      | false => rfl
      | true =>
          cases st.readReg64 lay rn with
          | none => rfl
          | some p => rcases p with ⟨_, st1⟩; dsimp only []; cases st1.readReg64 lay rm with | none => rfl | some p2 => rcases p2 with ⟨_, _⟩; rfl
  | W32 =>
      cases decide (lsb < 32) with
      | false => rfl
      | true =>
          cases st.readReg32 rn with
          | none => rfl
          | some p => rcases p with ⟨_, st1⟩; dsimp only []; cases st1.readReg32 rm with | none => rfl | some p2 => rcases p2 with ⟨_, _⟩; rfl

private theorem liftInstDataProc3Fast_eq (w : RegWidth) (op : DataProc3Op) (rd rn rm ra : Reg)
    (lay : FrameLayout) (st : FnLiftState) (flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) :
    liftInstDataProc3Fast w op rd rn rm ra lay st flavor stackArgs =
      liftFnInst lay st { inst := .dataProc3 w op rd rn rm ra, reloc := .none } flavor stackArgs := by
  dsimp only [liftInstDataProc3Fast]
  cases w with
  | W64 =>
      cases op with
      | MADD =>
          cases ra with
          | xzr =>
              dsimp only [liftFnInst]
              simp only [readReg64Fast_eq, writeGprFast_eq, Bind.bind, Option.bind]
              cases st.readReg64 lay rn with
              | none => rfl
              | some p => rcases p with ⟨_, st1⟩; dsimp only []; cases st1.readReg64 lay rm with | none => rfl | some p2 => rcases p2 with ⟨_, _⟩; rfl
          | _ => rfl
      | UMULH =>
          dsimp only [liftFnInst]
          simp only [readReg64Fast_eq, writeGprFast_eq, Bind.bind, Option.bind]
          cases st.readReg64 lay rn with
          | none => rfl
          | some p => rcases p with ⟨_, st1⟩; dsimp only []; cases st1.readReg64 lay rm with | none => rfl | some p2 => rcases p2 with ⟨_, _⟩; rfl
      | _ => rfl
  | W32 =>
      cases op with
      | MADD =>
          cases ra with
          | xzr =>
              dsimp only [liftFnInst]
              simp only [readReg32Fast_eq, writeGprFast_eq, Bind.bind, Option.bind]
              cases st.readReg32 rn with
              | none => rfl
              | some p => rcases p with ⟨_, st1⟩; dsimp only []; cases st1.readReg32 rm with | none => rfl | some p2 => rcases p2 with ⟨_, _⟩; rfl
          | _ => rfl
      | _ => rfl

private theorem liftInstCondSelectFast_eq (w : RegWidth) (op : CondSelectOp) (rd rn rm : Reg)
    (cond : CondCode) (lay : FrameLayout) (st : FnLiftState)
    (flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) :
    liftInstCondSelectFast w op rd rn rm cond lay st flavor stackArgs =
      liftFnInst lay st { inst := .condSelect w op rd rn rm cond, reloc := .none } flavor stackArgs := by
  dsimp only [liftInstCondSelectFast, liftFnInst]
  simp only [readReg64Fast_eq, readReg32Fast_eq, writeGprFast_eq, Bind.bind, Option.bind]
  cases st.flags with
  | none => rfl
  | some fId =>
      dsimp only []
      cases w with
      | W64 =>
          cases st.readReg64 lay rn with
          | none => rfl
          | some p => rcases p with ⟨_, st1⟩; dsimp only []; cases st1.readReg64 lay rm with | none => rfl | some p2 => rcases p2 with ⟨_, _⟩; rfl
      | W32 =>
          cases st.readReg32 rn with
          | none => rfl
          | some p => rcases p with ⟨_, st1⟩; dsimp only []; cases st1.readReg32 rm with | none => rfl | some p2 => rcases p2 with ⟨_, _⟩; rfl

private theorem liftInstSimdThreeSameFast_eq (q u : Bool) (size : BitVec 2) (rm : VReg)
    (opcode : BitVec 5) (rn rd : VReg) (lay : FrameLayout) (st : FnLiftState)
    (flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) :
    liftInstSimdThreeSameFast q u size rm opcode rn rd lay st flavor stackArgs =
      liftFnInst lay st { inst := .simdThreeSame q u size rm opcode rn rd, reloc := .none } flavor stackArgs := by
  unfold liftInstSimdThreeSameFast liftFnInst
  simp only [FnLiftState.readVreg, Bind.bind, Option.bind]
  have hrn : rn.toFin.val = rn.toNat := rfl
  have hrm : rm.toFin.val = rm.toNat := rfl
  have hrd : rd.toFin.val = rd.toNat := rfl
  rw [hrn, hrm, hrd]
  split
  · cases st.vreg.get rn.toNat with | none => rfl | some _ => cases st.vreg.get rm.toNat <;> rfl
  · split
    · rfl
    · split
      · cases st.vreg.get rn.toNat with
        | none => rfl
        | some _ => cases st.vreg.get rm.toNat with | none => rfl | some _ => cases st.vreg.get rd.toNat <;> rfl
      · cases st.vreg.get rn.toNat with | none => rfl | some _ => cases st.vreg.get rm.toNat <;> rfl

private theorem liftFnAddrMode_offset_wb_none (lay : FrameLayout) (st : FnLiftState) (rn : Reg)
    (imm : BitVec 64) {addrId : Nat} {wb? : Option (Reg × Nat)} {st1 : FnLiftState}
    (h : liftFnAddrMode lay st (.Offset rn imm) = some (addrId, wb?, st1)) : wb? = none := by
  dsimp only [liftFnAddrMode, Bind.bind, Option.bind] at h
  have hfb : ∀ {a : Nat} {b : Option (Reg × Nat)} {c : FnLiftState},
      (do
        let (baseId, st1) ← st.readReg64 lay rn
        if imm == 0#64 then some (baseId, none, st1)
        else
          let (immId, st2) := st1.emit0 (.const64 imm)
          let (addrId, st3) := st2.emit2 .add64 baseId immId
          some (addrId, none, st3)) = some (a, b, c) → b = none := by
    intro a b c hf
    dsimp only [Bind.bind, Option.bind] at hf
    cases hr : st.readReg64 lay rn with
    | none => rw [hr] at hf; cases hf
    | some x =>
        rw [hr] at hf; dsimp only [] at hf
        by_cases hi : (imm == 0#64) = true
        · rw [hi] at hf; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hf; exact hf.2.1.symm
        · have hif : (imm == 0#64) = false := Bool.eq_false_iff.mpr hi
          rw [hif] at hf; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hf; exact hf.2.1.symm
  cases hsym : st.readRegSym rn with
  | none => rw [hsym] at h; exact hfb h
  | some sv =>
      cases sv with
      | entrySp baseOff =>
          rw [hsym] at h; dsimp only [] at h
          by_cases hcond : ((imm != 0#64) && isSameEntrySpAlloca (materializeEntrySp lay st baseOff) (materializeEntrySp lay st (baseOff + imm.toInt))) = true
          · rw [hcond] at h; simp only [↓reduceIte] at h; exact hfb h
          · have hcf : ((imm != 0#64) && isSameEntrySpAlloca (materializeEntrySp lay st baseOff) (materializeEntrySp lay st (baseOff + imm.toInt))) = false := Bool.eq_false_iff.mpr hcond
            rw [hcf] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
            cases hmt : materializeEntrySp lay st (baseOff + imm.toInt) with
            | none => rw [hmt] at h; exact hfb h
            | some p => rcases p with ⟨_, _⟩; rw [hmt] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.2.1.symm
      | _ => rw [hsym] at h; exact hfb h

private theorem liftInstLdpSimdFast_eq (sz : SimdMemSize) (vt1 vt2 : VReg) (addr : AddrMode)
    (lay : FrameLayout) (st : FnLiftState) (flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) :
    liftInstLdpSimdFast sz vt1 vt2 addr lay st flavor stackArgs =
      liftFnInst lay st { inst := .ldpSimd sz vt1 vt2 addr, reloc := .none } flavor stackArgs := by
  dsimp only [liftInstLdpSimdFast]
  cases sz with
  | B8 | H16 | S32 | D64 => rfl
  | Q128 =>
      cases addr with
      | Offset rn imm | UnscaledOffset rn imm =>
          dsimp only [liftFnInst, liftFnLdpSimdGen]
          simp only [fastVRegBeq_eq, liftFnAddrOffsetFast_eq, Bind.bind, Option.bind]
          cases (vt1 == vt2) with
          | true => rfl
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hsame : liftFnAddrMode lay st (.UnscaledOffset rn imm) = liftFnAddrMode lay st (.Offset rn imm) := rfl
              try rw [hsame]
              cases h : liftFnAddrMode lay st (.Offset rn imm) with
              | none => rfl
              | some p =>
                  rcases p with ⟨addrId, wb?, st1⟩
                  have := liftFnAddrMode_offset_wb_none lay st rn imm h; subst this
                  dsimp only []
                  cases (st1.pushPairOp _).2.writeVreg vt1 _ <;> rfl
      | _ => rfl

private theorem liftInstStpSimdFast_eq (sz : SimdMemSize) (vt1 vt2 : VReg) (addr : AddrMode)
    (lay : FrameLayout) (st : FnLiftState) (flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) :
    liftInstStpSimdFast sz vt1 vt2 addr lay st flavor stackArgs =
      liftFnInst lay st { inst := .stpSimd sz vt1 vt2 addr, reloc := .none } flavor stackArgs := by
  dsimp only [liftInstStpSimdFast]
  cases sz with
  | B8 | H16 | S32 | D64 => rfl
  | Q128 =>
      cases addr with
      | Offset rn imm | UnscaledOffset rn imm =>
          dsimp only [liftFnInst, liftFnStpSimdGen]
          generalize { st with exclMon := none } = st
          simp only [liftFnAddrOffsetFast_eq, FnLiftState.readVreg, Bind.bind, Option.bind]
          have h1 : vt1.toFin.val = vt1.toNat := rfl
          have h2 : vt2.toFin.val = vt2.toNat := rfl
          rw [h1, h2]
          have hsame : liftFnAddrMode lay st (.UnscaledOffset rn imm) = liftFnAddrMode lay st (.Offset rn imm) := rfl
          try rw [hsame]
          cases h : liftFnAddrMode lay st (.Offset rn imm) with
          | none => rfl
          | some p =>
              rcases p with ⟨addrId, wb?, st1⟩
              have := liftFnAddrMode_offset_wb_none lay st rn imm h; subst this
              dsimp only []
              cases st1.vreg.get vt1.toNat with
              | none => rfl
              | some _ => dsimp only []; cases st1.vreg.get vt2.toNat <;> rfl
      | _ => rfl

private theorem liftFnInstNoneFast_eq (inst : Instr) (lay : FrameLayout) (st : FnLiftState)
    (flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) :
    liftFnInstNoneFast inst lay st flavor stackArgs =
      liftFnInst lay st { inst := inst, reloc := .none } flavor stackArgs := by
  cases inst with
  | nop | prfm _ _ | prfmLit _ _ | hint _ => rfl
  | barrier _ op2 =>
      dsimp only [liftFnInstNoneFast, liftInstBarrierFast, liftFnInst]
      cases h : Nat.beq op2.toFin.val 2 with
      | true =>
          have : op2 = 2#3 := BitVec.eq_of_toFin_eq (Fin.ext (Nat.eq_of_beq_eq_true h))
          simp [this]
      | false =>
          have : op2 ≠ 2#3 := fun heq => Nat.ne_of_beq_eq_false h (congrArg (fun v : BitVec 3 => v.toFin.val) heq)
          simp [beq_false_of_ne this]
  | moveWide w op rd imm16 hw => exact liftInstMoveWideFast_eq w op rd imm16 hw lay st flavor stackArgs
  | addSubImm w op rd rn imm12 shift12 => exact liftInstAddSubImmFast_eq w op rd rn imm12 shift12 lay st flavor stackArgs
  | addSubShift w op rd rn rm sh amt => exact liftInstAddSubShiftFast_eq w op rd rn rm sh amt lay st flavor stackArgs
  | logicalShift w op rd rn rm sh amt => exact liftInstLogicalShiftFast_eq w op rd rn rm sh amt lay st flavor stackArgs
  | logicalImm w op rd rn imm => exact liftInstLogicalImmFast_eq w op rd rn imm lay st flavor stackArgs
  | ldr rw mw signed rt addr => exact liftInstLdrFast_eq rw mw signed rt addr lay st flavor stackArgs
  | str mw rt addr => exact liftInstStrFast_eq mw rt addr lay st flavor stackArgs
  | stp w rt1 rt2 addr => exact liftInstStpFast_eq w rt1 rt2 addr lay st flavor stackArgs
  | ldp w signed rt1 rt2 addr => exact liftInstLdpFast_eq w signed rt1 rt2 addr lay st flavor stackArgs
  | ldrSimd sz vt addr => exact liftInstLdrSimdFast_eq sz vt addr lay st flavor stackArgs
  | strSimd sz vt addr => exact liftInstStrSimdFast_eq sz vt addr lay st flavor stackArgs
  | ldpSimd sz vt1 vt2 addr => exact liftInstLdpSimdFast_eq sz vt1 vt2 addr lay st flavor stackArgs
  | stpSimd sz vt1 vt2 addr => exact liftInstStpSimdFast_eq sz vt1 vt2 addr lay st flavor stackArgs
  | bitfield w op rd rn immr imms => exact liftInstBitfieldFast_eq w op rd rn immr imms lay st flavor stackArgs
  | extr w rd rn rm lsb => exact liftInstExtrFast_eq w rd rn rm lsb lay st flavor stackArgs
  | dataProc3 w op rd rn rm ra => exact liftInstDataProc3Fast_eq w op rd rn rm ra lay st flavor stackArgs
  | condSelect w op rd rn rm cond => exact liftInstCondSelectFast_eq w op rd rn rm cond lay st flavor stackArgs
  | simdThreeSame q u size rm opcode rn rd => exact liftInstSimdThreeSameFast_eq q u size rm opcode rn rd lay st flavor stackArgs
  | _ => rfl

private theorem liftCallArgsFastAux_eq (lay : FrameLayout) :
    ∀ (i n : Nat) (st : FnLiftState),
      liftCallArgsFastAux lay i n st = liftCallArgsAux lay i n st
  | _, 0, _ => rfl
  | i, n + 1, st => by
      dsimp only [liftCallArgsFastAux, liftCallArgsAux]
      simp only [readReg64OrUndefFast_eq, Bind.bind, Option.bind]
      cases st.readReg64OrUndef lay (.gpr (BitVec.ofNat 5 i)) with
      | none => rfl
      | some p =>
          rcases p with ⟨id, st1⟩; dsimp only []
          rw [liftCallArgsFastAux_eq lay (i + 1) n st1]
          cases liftCallArgsAux lay (i + 1) n st1 with | none => rfl | some p2 => rcases p2 with ⟨_, _⟩; rfl

private theorem liftCallAllArgsFast_eq (lay : FrameLayout) (isSret : Bool) (argCount vargCount : Nat)
    (st : FnLiftState) :
    liftCallAllArgsFast lay isSret argCount vargCount st =
      liftCallAllArgs lay isSret argCount vargCount st := by
  dsimp only [liftCallAllArgsFast, liftCallAllArgs]
  simp only [readReg64Fast_eq, liftCallArgsFastAux_eq, Bind.bind, Option.bind]
  cases vargCount with
  | zero =>
      cases isSret with
      | false => rfl
      | true =>
          cases st.readReg64 lay (.gpr 8#5) with
          | none => rfl
          | some p => rcases p with ⟨_, st0⟩; dsimp only []; cases liftCallArgsAux lay 0 argCount st0 with | none => rfl | some p2 => rcases p2 with ⟨_, _⟩; rfl
  | succ k =>
      cases isSret with
      | false =>
          cases liftCallArgsAux lay 0 argCount st with | none => rfl | some p => rcases p with ⟨_, _⟩; rfl
      | true =>
          cases st.readReg64 lay (.gpr 8#5) with
          | none => rfl
          | some p => rcases p with ⟨_, st0⟩; dsimp only []; cases liftCallArgsAux lay 0 argCount st0 with | none => rfl | some p2 => rcases p2 with ⟨_, _⟩; rfl

private theorem bindCallRetRegsFast_eq (st : FnLiftState) (retBase retCount vretCount : Nat) :
    bindCallRetRegsFast st retBase retCount vretCount =
      bindCallRetRegs st retBase retCount vretCount := by
  unfold bindCallRetRegsFast bindCallRetRegs
  simp only [writeGprFast_eq, Bind.bind, Option.bind]
  cases vretCount with
  | zero =>
      cases retCount with
      | zero => rfl
      | succ n =>
          cases n with
          | zero => rfl
          | succ m =>
              cases m with
              | zero => cases st.writeGpr (.gpr 0#5) (.ssa retBase .i64) <;> rfl
              | succ _ => rfl
  | succ k =>
      cases retCount with
      | zero => rfl
      | succ n =>
          cases n with
          | zero => cases st.writeGpr (.gpr 0#5) (.ssa retBase .i64) <;> rfl
          | succ m =>
              cases m with
              | zero =>
                  cases st.writeGpr (.gpr 0#5) (.ssa retBase .i64) with
                  | none => rfl
                  | some st1 => cases st1.writeGpr (.gpr 1#5) (.ssa (retBase + 1) .i64) <;> rfl
              | succ _ => rfl

private theorem liftInstCallFast_eq (isSret : Bool) (symId : SymId) (argCount retCount : Nat)
    (preserveDMask : BitVec 8) (vargCount vretCount : Nat)
    (lay : FrameLayout) (st : FnLiftState) (flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) :
    liftInstCallFast isSret symId argCount retCount preserveDMask vargCount vretCount lay st flavor stackArgs =
      (do
        if st.spOff != -(Int.ofNat lay.frameSize) then none
        let (argIds, st1) ← liftCallAllArgs lay isSret argCount vargCount st
        let argDbs := argIds.map (toDeBruijn st1.nextId)
        let (retBase, st2) := st1.pushCall symId argDbs retCount vretCount
        let st3 := st2.clobberForCall flavor preserveDMask
        bindCallRetRegs st3 retBase retCount vretCount) := by
  dsimp only [liftInstCallFast, Bind.bind, Option.bind]
  simp only [fastNegNat_eq, fastIntBeq'_eq, liftCallAllArgsFast_eq, fastMapToDeBruijn_eq,
    clobberForCallFast_eq, bindCallRetRegsFast_eq, bne]
  by_cases hsp : st.spOff = -(Int.ofNat lay.frameSize)
  · have hspt : (st.spOff == -(Int.ofNat lay.frameSize)) = true := beq_iff_eq.mpr hsp
    simp only [hspt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases liftCallAllArgs lay isSret argCount vargCount st with
    | none => rfl
    | some p => rcases p with ⟨_, _⟩; rfl
  · have hspf : (st.spOff == -(Int.ofNat lay.frameSize)) = false := beq_false_of_ne hsp
    simp only [hspf, Bool.not_false, ↓reduceIte]

theorem liftFnInstFast_eq (mi : FnMachInst) (lay : FrameLayout) (st : FnLiftState)
    (flavor : AtomSep.AbiFlavor) (stackArgs : List (Option Nat)) :
    liftFnInstFast mi lay st flavor stackArgs = liftFnInst lay st mi flavor stackArgs := by
  rcases mi with ⟨inst, reloc⟩
  dsimp only [liftFnInstFast]
  cases reloc with
  | none => exact liftFnInstNoneFast_eq inst lay st flavor stackArgs
  | call26 symId _ argCount retCount preserveDMask _ vargCount vretCount =>
      exact liftInstCallFast_eq false symId argCount retCount preserveDMask vargCount vretCount lay st flavor stackArgs
  | call26Sret symId _ argCount retCount preserveDMask _ vargCount vretCount =>
      exact liftInstCallFast_eq true symId argCount retCount preserveDMask vargCount vretCount lay st flavor stackArgs
  | selfCall symId argCount retCount isSret preserveDMask vargCount vretCount =>
      exact liftInstCallFast_eq isSret symId argCount retCount preserveDMask vargCount vretCount lay st flavor stackArgs
  | adrpAdd symId _ addend rd =>
      dsimp only [liftInstAdrpAddFast, liftFnInst]; exact writeGprFast_eq _ rd _
  | gotPair symId _ rd =>
      dsimp only [liftInstGotPairFast, liftFnInst]; exact writeGprFast_eq _ rd _
  | _ => rfl

theorem liftFnInstsAndOffFast_eq (lay : FrameLayout) (flavor : AtomSep.AbiFlavor)
    (stackArgs : List (Option Nat)) :
    ∀ (st : FnLiftState) (off : Nat) (insts : List FnMachInst),
      liftFnInstsAndOffFast lay flavor stackArgs st off insts =
        (liftFnInsts lay st insts flavor stackArgs).map (fun st' => (st', off + fnMachInstsByteLen insts))
  | _, off, [] => by simp [liftFnInstsAndOffFast, liftFnInsts, fnMachInstsByteLen]
  | st, off, mi :: rest => by
      dsimp only [liftFnInstsAndOffFast, liftFnInsts, fnMachInstsByteLen]
      simp only [liftFnInstFast_eq, Bind.bind, Option.bind]
      cases liftFnInst lay st mi flavor stackArgs with
      | none => rfl
      | some st1 =>
          dsimp only []
          rw [liftFnInstsAndOffFast_eq lay flavor stackArgs st1 (off + mi.byteSize) rest]
          have hadd : off + mi.byteSize + fnMachInstsByteLen rest = off + (mi.byteSize + fnMachInstsByteLen rest) := by omega
          rw [hadd]

end VDec.Lift
