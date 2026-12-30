/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA.Decode
public import ProofLib.Arm64.Origin.StepDefs
public import ProofLib.Arm64.Object.Types

/-!
# Decidable CFG Base-Origin Checker & Kildall Fixpoint Inference (`ProofLib.Arm64.Origin.CfgCheck`)

- **Layer / Role**: Untrusted AArch64 ISA-level metatheory (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
- **Purpose**:
  1. `checkOriginInv`: decidable O(N) certificate checker verifying that an array `inv` of
     `AbsState` invariants is inductive across every reachable instruction slot of a decoded
     AArch64 word array `ws : Array (BitVec 32)` under `policy : WritePolicy`.
  2. `inferOriginInv`: untrusted Kildall monotone worklist fixpoint inference computing `inv`
     automatically from `(policy, ws, entryIdx, entryAbs)`.
  3. `checkOriginAuto`, `checkOriginBytes`, `checkOriginAtom`: one-call `by decide` checkers
     running `inferOriginInv` and certifying the resulting invariant through `checkOriginInv`
     (so soundness depends *only* on `checkOriginInv`, never on worklist termination or ordering).
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.Origin

open _root_.Arm64

/-! ## 1. Branch Target Resolution & Little-Endian Word Decoding -/

/-- Resolve a relative byte offset `off : BitVec 64` from instruction index `i` within a code
    region of length `n` words, checking 4-byte alignment and `[0, n)` bounds. -/
@[inline, expose] def targetIdx? (n i : Nat) (off : BitVec 64) : Option Nat :=
  let d := off.toInt
  if d % 4 == 0 then
    let j := (i : Int) + d / 4
    if 0 ≤ j && j < (n : Int) then some j.toNat else none
  else none

/-- Soundness of `targetIdx?`: holds unconditionally at any base address `base : BitVec 64`. -/
theorem targetIdx?_sound {n i j : Nat} {off : BitVec 64}
    (h : targetIdx? n i off = some j) (base : BitVec 64) :
    j < n ∧ (base + BitVec.ofNat 64 (4 * i)) + off = base + BitVec.ofNat 64 (4 * j) := by
  simp only [targetIdx?] at h
  split at h
  · rename_i hmod
    split at h
    · rename_i hbounds
      simp only [Option.some.injEq] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
      have hmod0 : off.toInt % 4 = 0 := beq_iff_eq.mp hmod
      have hjInt : ((j : Nat) : Int) = (i : Int) + off.toInt / 4 := by
        rw [← h]; omega
      have hjLt : j < n := by omega
      refine ⟨hjLt, ?_⟩
      rw [BitVec.add_assoc]
      congr 1
      have h4j : (4 * (j : Int)) = (4 * (i : Int)) + off.toInt := by omega
      have h1 : BitVec.ofNat 64 (4 * i) = BitVec.ofInt 64 (4 * (i : Int)) := by
        rw [← BitVec.ofInt_natCast]; simp
      have h2 : BitVec.ofNat 64 (4 * j) = BitVec.ofInt 64 (4 * (j : Int)) := by
        rw [← BitVec.ofInt_natCast]; simp
      have hof : off = BitVec.ofInt 64 off.toInt := (@BitVec.ofInt_toInt 64 off).symm
      rw [h1, h2, hof, ← BitVec.ofInt_add, h4j]
    · cases h
  · cases h

/-- Fallthrough address arithmetic `base + 4*i + 4 = base + 4*(i+1)` (unconditional on `base`). -/
theorem fallthrough_pc_eq (base : BitVec 64) (i : Nat) :
    (base + BitVec.ofNat 64 (4 * i)) + 4#64 = base + BitVec.ofNat 64 (4 * (i + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  have h4 : (4#64 : BitVec 64) = BitVec.ofNat 64 4 := rfl
  rw [h4, ← BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

/-- Convert a little-endian instruction byte list (length multiple of 4) into a list of 32-bit
    instruction words. -/
@[expose] def bytesToWordList : List (BitVec 8) → List (BitVec 32)
  | b0 :: b1 :: b2 :: b3 :: rest =>
      let w : BitVec 32 :=
        b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8) |||
        (b2.zeroExtend 32 <<< 16) ||| (b3.zeroExtend 32 <<< 24)
      w :: bytesToWordList rest
  | _ => []

/-! ## 2. Certified O(N) CFG Invariant Checker (`checkOriginInv`) -/

/-- Check that target slot `j` has an invariant `invJ` with `abs'.le invJ`. -/
@[inline, expose] def checkEdge (inv : Array (Option AbsState)) (j : Nat) (abs' : AbsState) : Bool :=
  match inv[j]? with
  | some (some invJ) => abs'.le invJ
  | _ => false

/-- Check one reachable instruction slot `i` under abstract state `abs`. -/
@[expose] def checkSlot (policy : WritePolicy) (ws : Array (BitVec 32))
    (inv : Array (Option AbsState)) (i : Nat) (abs : AbsState) : Bool :=
  match ws[i]? with
  | none => false
  | some w =>
    match decode w with
    | none => false
    | some inst =>
      match checkInstr policy abs inst with
      | none => false
      | some eff =>
        match eff with
        | .fallthrough abs' =>
            checkEdge inv (i + 1) abs'
        | .jump off abs' =>
            match targetIdx? ws.size i off with
            | some j => checkEdge inv j abs'
            | none => false
        | .condBranch off takenAbs fallAbs =>
            checkEdge inv (i + 1) fallAbs &&
            match targetIdx? ws.size i off with
            | some j => checkEdge inv j takenAbs
            | none => false
        | .ret _ => true

/-- Check every slot `0..k-1` via tail recursion (kernel-friendly for `decide`). -/
@[expose] def checkSlotsAux (policy : WritePolicy) (ws : Array (BitVec 32))
    (inv : Array (Option AbsState)) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let ok :=
      match inv[k]? with
      | some (some abs) => checkSlot policy ws inv k abs
      | _ => true
    ok && checkSlotsAux policy ws inv k

/-- Certified O(N) checker verifying that `inv` is a valid base-origin CFG invariant for
    `(policy, ws, entryIdx, entryAbs)`. -/
@[expose] def checkOriginInv (policy : WritePolicy) (ws : Array (BitVec 32))
    (entryIdx : Nat) (entryAbs : AbsState) (inv : Array (Option AbsState)) : Bool :=
  decide (inv.size = ws.size) &&
  decide (ws.size < 2 ^ 60) &&
  decide (entryIdx < ws.size) &&
  (match inv[entryIdx]? with
   | some (some abs0) => entryAbs.le abs0
   | _ => false) &&
  checkSlotsAux policy ws inv ws.size

private theorem checkSlotsAux_sound {policy : WritePolicy} {ws : Array (BitVec 32)}
    {inv : Array (Option AbsState)} :
    ∀ {k i : Nat} {abs : AbsState},
      checkSlotsAux policy ws inv k = true → i < k → inv[i]? = some (some abs) →
      checkSlot policy ws inv i abs = true
  | 0, _, _, _, hi, _ => by omega
  | k + 1, i, abs, hchk, hi, hinv => by
    simp only [checkSlotsAux, Bool.and_eq_true] at hchk
    by_cases heq : i = k
    · subst heq; rw [hinv] at hchk; exact hchk.1
    · exact checkSlotsAux_sound hchk.2 (by omega) hinv

/-- Extract the slot check for any `i < ws.size` with `inv[i]? = some (some abs)`. -/
theorem checkOriginInv_slot {policy : WritePolicy} {ws : Array (BitVec 32)}
    {entryIdx : Nat} {entryAbs : AbsState} {inv : Array (Option AbsState)}
    (hchk : checkOriginInv policy ws entryIdx entryAbs inv = true)
    {i : Nat} (hi : i < ws.size) {abs : AbsState} (hinv : inv[i]? = some (some abs)) :
    checkSlot policy ws inv i abs = true := by
  simp only [checkOriginInv, Bool.and_eq_true] at hchk
  exact checkSlotsAux_sound hchk.2 hi hinv

/-- Extract the entry invariant witness from `checkOriginInv`. -/
theorem checkOriginInv_entry {policy : WritePolicy} {ws : Array (BitVec 32)}
    {entryIdx : Nat} {entryAbs : AbsState} {inv : Array (Option AbsState)}
    (hchk : checkOriginInv policy ws entryIdx entryAbs inv = true) :
    inv.size = ws.size ∧ ws.size < 2 ^ 60 ∧ entryIdx < ws.size ∧
    ∃ abs0, inv[entryIdx]? = some (some abs0) ∧ entryAbs.le abs0 = true := by
  simp only [checkOriginInv, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hsz, hlt⟩, hent⟩, hle⟩, _⟩
  cases hget : inv[entryIdx]? with
  | none => rw [hget] at hle; cases hle
  | some opt =>
    cases opt with
    | none => rw [hget] at hle; cases hle
    | some abs0 =>
      rw [hget] at hle
      exact ⟨hsz, hlt, hent, abs0, rfl, hle⟩

/-! ## 3. Untrusted Kildall Worklist Inference & One-Call `by decide` Entrypoints -/

/-- Back-edge widening on `AbsVal`: immediately widens drifting `.ptr` / `.constInt` intervals
    to `.top` on loop back-edges so worklist inference converges in O(1) passes. -/
@[expose] def widenVal (a b : AbsVal) : AbsVal :=
  match a, b with
  | .ptr o1 l1 h1, .ptr o2 l2 h2 =>
      if o1 == o2 && l1 == l2 && h1 == h2 then .ptr o1 l1 h1 else .top
  | .constInt l1 h1, .constInt l2 h2 =>
      if l1 == l2 && h1 == h2 then .constInt l1 h1 else .top
  | a, b => a.join b

/-- Back-edge widening on `AbsState`. -/
@[expose] def widenAbsState (a b : AbsState) : AbsState :=
  let regs' := a.regs.filterMap fun (r, va) =>
    match widenVal va (b.getReg r) with
    | .top => none
    | vj => some (r, vj)
  let spills' := a.spills.filterMap fun (off, va) =>
    match widenVal va (b.getSpill off) with
    | .top => none
    | vj => some (off, vj)
  let fz' := if a.flagsZ == b.flagsZ then a.flagsZ else none
  let fc' := if a.flagsCmp == b.flagsCmp then a.flagsCmp else none
  { regs := regs', spills := spills', flagsZ := fz', flagsCmp := fc' }

/-- Join `abs'` into `inv[j]` (using back-edge widening when `j ≤ srcIdx`) and push `j` onto
    worklist `wl` iff `inv[j]` was newly populated or weakened. -/
@[expose] def propagateEdge (inv : Array (Option AbsState)) (wl : List Nat)
    (srcIdx j : Nat) (abs' : AbsState) : Array (Option AbsState) × List Nat :=
  if hj : j < inv.size then
    match inv[j] with
    | none => (inv.set j (some abs'), j :: wl)
    | some old =>
      if abs'.le old then (inv, wl)
      else
        let joined := if j ≤ srcIdx then widenAbsState old abs' else old.join abs'
        (inv.set j (some joined), j :: wl)
  else (inv, wl)

/-- Bounded Kildall worklist loop computing a CFG invariant array `inv`. Soundness never depends
    on this loop because `checkOriginAuto` always validates its result with `checkOriginInv`. -/
@[expose] def inferWorklist (policy : WritePolicy) (ws : Array (BitVec 32)) :
    Nat → Array (Option AbsState) → List Nat → Array (Option AbsState)
  | 0, inv, _ => inv
  | _, inv, [] => inv
  | fuel + 1, inv, i :: wl =>
    match inv[i]? with
    | some (some abs) =>
      match ws[i]? with
      | some w =>
        match decode w with
        | some inst =>
          match checkInstr policy abs inst with
          | some (.fallthrough abs') =>
              let (inv1, wl1) := propagateEdge inv wl i (i + 1) abs'
              inferWorklist policy ws fuel inv1 wl1
          | some (.jump off abs') =>
              match targetIdx? ws.size i off with
              | some j =>
                  let (inv1, wl1) := propagateEdge inv wl i j abs'
                  inferWorklist policy ws fuel inv1 wl1
              | none => inferWorklist policy ws fuel inv wl
          | some (.condBranch off takenAbs fallAbs) =>
              let (inv1, wl1) := propagateEdge inv wl i (i + 1) fallAbs
              let (inv2, wl2) :=
                match targetIdx? ws.size i off with
                | some j => propagateEdge inv1 wl1 i j takenAbs
                | none => (inv1, wl1)
              inferWorklist policy ws fuel inv2 wl2
          | some (.ret _) => inferWorklist policy ws fuel inv wl
          | none => inferWorklist policy ws fuel inv wl
        | none => inferWorklist policy ws fuel inv wl
      | none => inferWorklist policy ws fuel inv wl
    | _ => inferWorklist policy ws fuel inv wl

/-- Infer a candidate CFG base-origin invariant for `(policy, ws, entryIdx, entryAbs)`. -/
@[expose] def inferOriginInv (policy : WritePolicy) (ws : Array (BitVec 32))
    (entryIdx : Nat) (entryAbs : AbsState) : Array (Option AbsState) :=
  if entryIdx < ws.size then
    let inv0 := (Array.replicate ws.size none).set! entryIdx (some entryAbs)
    let fuel := max 64 (ws.size * 32)
    inferWorklist policy ws fuel inv0 [entryIdx]
  else Array.replicate ws.size none

/-- One-call decidable base-origin checker on a 32-bit word array `ws`. -/
@[expose] def checkOriginAuto (policy : WritePolicy) (ws : Array (BitVec 32))
    (entryIdx : Nat) (entryAbs : AbsState) : Bool :=
  checkOriginInv policy ws entryIdx entryAbs (inferOriginInv policy ws entryIdx entryAbs)

/-- One-call decidable base-origin checker on a little-endian instruction byte list `bs`. -/
@[expose] def checkOriginBytes (policy : WritePolicy) (bs : List (BitVec 8))
    (entryIdx : Nat) (entryAbs : AbsState) : Bool :=
  decide (bs.length % 4 = 0) &&
  checkOriginAuto policy (bytesToWordList bs).toArray entryIdx entryAbs

/-- One-call decidable base-origin checker directly on a `CodeAtom` (`bs := atom.bytes`). -/
@[expose] def checkOriginAtom (policy : WritePolicy) (atom : AtomSep.ObjLink.CodeAtom)
    (entryIdx : Nat) (entryAbs : AbsState) : Bool :=
  checkOriginBytes policy atom.bytes entryIdx entryAbs

end ProofLib.Arm64.Origin
