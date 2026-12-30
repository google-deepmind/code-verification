/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.CT.StepDefs

/-!
# Decidable CFG Constant-Time Checker & Kildall Fixpoint Inference (`ProofLib.Arm64.CT.CfgCheck`)

- **Layer / Role**: Untrusted AArch64 constant-time lifting metatheory (`prooflib-arm64`,
  `Role::Proof`, `0 TCB`).
- **Purpose**:
  1. `checkCtInv`: decidable O(N) certificate checker verifying that an array `inv` of `AbsState`
     invariants is inductive across every reachable instruction slot of a decoded AArch64 word array
     `ws : Array (BitVec 32)`.
  2. `inferCtInv`: untrusted Kildall monotone worklist fixpoint inference computing `inv`
     automatically from `(model, ws, entryIdx, entryAbs)`.
  3. `checkCtAuto` / `checkCtBytes`: one-call `by decide` checkers running `inferCtInv` and
     certifying the resulting invariant through `checkCtInv` (so soundness depends *only* on
     `checkCtInv`, never on worklist termination or ordering).
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.CT

open _root_.Arm64 _root_.Arm64.Process Specs.Dsl

/-! ## 1. Branch Target Resolution & Exit `DIT` Check -/

/-- Check whether `abs` satisfies `model.Exit` at a `RET .lr` instruction. -/
@[inline, expose] def exitDitOk (model : LeakageModel) (abs : AbsState) : Bool :=
  match model with
  | .armFeatDit _ | .armFeatDitPlusFmov _ => abs.ditKnown == some true
  | .classicCt => true

/-- Resolve a relative byte offset `off : BitVec 64` from instruction index `i` within a code
    region of length `n` words, checking 4-byte alignment and `[0, n)` bounds. -/
@[inline, expose] def targetIdx? (n i : Nat) (off : BitVec 64) : Option Nat :=
  let d := off.toInt
  if d % 4 == 0 then
    let j := (i : Int) + d / 4
    if 0 ≤ j && j < (n : Int) then some j.toNat else none
  else none

/-- Soundness of `targetIdx?`: holds unconditionally at *any* base address `base : BitVec 64`
    (zero wraparound side-conditions on `base`!). -/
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

/-- A fresh return address `base + 4 * n` is disjoint from every slot `base + 4 * i` (`i < n`)
    whenever `4 * n < 2^64` (unconditional on `base`). -/
theorem freshLr_ne_slot (base : BitVec 64) {n i : Nat} (hi : i < n) (hn : n < 2 ^ 60) :
    base + BitVec.ofNat 64 (4 * i) ≠ base + BitVec.ofNat 64 (4 * n) := by
  intro heq
  have h1 : BitVec.ofNat 64 (4 * i) = BitVec.ofNat 64 (4 * n) := by
    have hsub := congrArg (fun x => x - base) heq
    have hc : ∀ a : BitVec 64, (base + a) - base = a := fun a => by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    simpa [hc] using hsub
  have h2 := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_ofNat] at h2
  have hlt1 : 4 * i < 2 ^ 64 := by omega
  have hlt2 : 4 * n < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h2
  omega

/-! ## 2. Certified CFG Invariant Checker (`checkCtInv`) -/

/-- Check that target slot `j` has an invariant `invJ` with `abs'.le invJ`. -/
@[inline, expose] def checkEdge (inv : Array (Option AbsState)) (j : Nat) (abs' : AbsState) : Bool :=
  match inv[j]? with
  | some (some invJ) => abs'.le invJ
  | _ => false

/-- Check one reachable instruction slot `i` under abstract state `abs`. -/
@[expose] def checkSlot (model : LeakageModel) (ws : Array (BitVec 32))
    (inv : Array (Option AbsState)) (i : Nat) (abs : AbsState) : Bool :=
  match ws[i]? with
  | none => false
  | some w =>
    match decode w with
    | none => false
    | some inst =>
      match checkInstr model abs inst with
      | none => false
      | some eff =>
        match eff with
        | .fallthrough abs' =>
            noLrTouch inst && checkEdge inv (i + 1) abs'
        | .jump off abs' =>
            noLrTouch inst &&
            match targetIdx? ws.size i off with
            | some j => checkEdge inv j abs'
            | none => false
        | .condBranch off abs' =>
            noLrTouch inst &&
            checkEdge inv (i + 1) abs' &&
            match targetIdx? ws.size i off with
            | some j => checkEdge inv j abs'
            | none => false
        | .ret abs' =>
            (match inst with | .ret .lr => true | _ => false) &&
            exitDitOk model abs'

/-- Check every slot `0..ws.size-1` via tail recursion (kernel-friendly for `decide`). -/
@[expose] def checkSlotsAux (model : LeakageModel) (ws : Array (BitVec 32))
    (inv : Array (Option AbsState)) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let ok :=
      match inv[k]? with
      | some (some abs) => checkSlot model ws inv k abs
      | _ => true
    ok && checkSlotsAux model ws inv k

/-- Certified O(N) checker verifying that `inv` is a valid constant-time CFG invariant for
    `(model, ws, entryIdx, entryAbs)`. -/
@[expose] def checkCtInv (model : LeakageModel) (ws : Array (BitVec 32))
    (entryIdx : Nat) (entryAbs : AbsState) (inv : Array (Option AbsState)) : Bool :=
  decide (inv.size = ws.size) &&
  decide (ws.size < 2 ^ 60) &&
  decide (entryIdx < ws.size) &&
  (match inv[entryIdx]? with
   | some (some abs0) => entryAbs.le abs0
   | _ => false) &&
  checkSlotsAux model ws inv ws.size

private theorem checkSlotsAux_sound {model : LeakageModel} {ws : Array (BitVec 32)}
    {inv : Array (Option AbsState)} :
    ∀ {k i : Nat} {abs : AbsState},
      checkSlotsAux model ws inv k = true → i < k → inv[i]? = some (some abs) →
      checkSlot model ws inv i abs = true
  | 0, _, _, _, hi, _ => by omega
  | k + 1, i, abs, hchk, hi, hinv => by
    simp only [checkSlotsAux, Bool.and_eq_true] at hchk
    by_cases heq : i = k
    · subst heq; rw [hinv] at hchk; exact hchk.1
    · exact checkSlotsAux_sound hchk.2 (by omega) hinv

/-- Structural extraction from `checkCtInv = true`. -/
theorem checkCtInv_spec {model : LeakageModel} {ws : Array (BitVec 32)}
    {entryIdx : Nat} {entryAbs : AbsState} {inv : Array (Option AbsState)}
    (h : checkCtInv model ws entryIdx entryAbs inv = true) :
    inv.size = ws.size ∧
    ws.size < 2 ^ 60 ∧
    entryIdx < ws.size ∧
    (∃ abs0, inv[entryIdx]? = some (some abs0) ∧ entryAbs.le abs0 = true) ∧
    (∀ i abs, i < ws.size → inv[i]? = some (some abs) → checkSlot model ws inv i abs = true) := by
  simp only [checkCtInv, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hsz, hlt⟩, hentry⟩, h0⟩, hslots⟩
  refine ⟨hsz, hlt, hentry, ?_, fun i abs hi hinv => checkSlotsAux_sound hslots hi hinv⟩
  cases he : inv[entryIdx]? with
  | none => rw [he] at h0; cases h0
  | some opt0 =>
    cases opt0 with
    | none => rw [he] at h0; cases h0
    | some abs0 => rw [he] at h0; exact ⟨abs0, rfl, h0⟩

theorem checkEdge_spec {inv : Array (Option AbsState)} {j : Nat} {abs' : AbsState}
    (h : checkEdge inv j abs' = true) :
    ∃ invJ, j < inv.size ∧ inv[j]? = some (some invJ) ∧ abs'.le invJ = true := by
  simp only [checkEdge] at h
  cases hj : inv[j]? with
  | none => rw [hj] at h; cases h
  | some optJ =>
    cases optJ with
    | none => rw [hj] at h; cases h
    | some invJ =>
      rw [hj] at h
      have hlt : j < inv.size := by
        cases Nat.lt_or_ge j inv.size with
        | inl hlt => exact hlt
        | inr hge =>
          have hnone : inv[j]? = none := Array.getElem?_eq_none_iff.mpr hge
          rw [hnone] at hj
          cases hj
      exact ⟨invJ, hlt, rfl, h⟩

/-! ## 3. Automatic Kildall Worklist Inference & One-Call `checkCtAuto` / `checkCtBytes` -/

/-- Merge `abs'` into `inv[j]`, returning the updated `(inv, wl)` pair. -/
@[inline, expose] def pushEdge (inv : Array (Option AbsState)) (wl : List Nat)
    (j : Nat) (abs' : AbsState) : Array (Option AbsState) × List Nat :=
  if h : j < inv.size then
    match inv[j] with
    | none => (inv.set j (some abs'), j :: wl)
    | some old =>
      if abs'.le old then (inv, wl)
      else (inv.set j (some (old.join abs')), j :: wl)
  else (inv, wl)

/-- Bounded Kildall worklist loop computing a monotone CFG fixpoint over `AbsState`. -/
@[expose] def inferLoop (model : LeakageModel) (ws : Array (BitVec 32)) :
    Nat → Array (Option AbsState) → List Nat → Array (Option AbsState)
  | 0, inv, _ => inv
  | _, inv, [] => inv
  | fuel + 1, inv, i :: wl =>
    match inv[i]?, ws[i]? with
    | some (some abs), some w =>
      match decode w with
      | some inst =>
        match checkInstr model abs inst with
        | some (.fallthrough abs') =>
            let (inv1, wl1) := pushEdge inv wl (i + 1) abs'
            inferLoop model ws fuel inv1 wl1
        | some (.jump off abs') =>
            match targetIdx? ws.size i off with
            | some j =>
                let (inv1, wl1) := pushEdge inv wl j abs'
                inferLoop model ws fuel inv1 wl1
            | none => inferLoop model ws fuel inv wl
        | some (.condBranch off abs') =>
            let (inv1, wl1) := pushEdge inv wl (i + 1) abs'
            match targetIdx? ws.size i off with
            | some j =>
                let (inv2, wl2) := pushEdge inv1 wl1 j abs'
                inferLoop model ws fuel inv2 wl2
            | none => inferLoop model ws fuel inv1 wl1
        | some (.ret _) | none => inferLoop model ws fuel inv wl
      | none => inferLoop model ws fuel inv wl
    | _, _ => inferLoop model ws fuel inv wl

/-- Untrusted automatic Kildall fixpoint inference over `ws : Array (BitVec 32)`. -/
@[expose] def inferCtInv (model : LeakageModel) (ws : Array (BitVec 32))
    (entryIdx : Nat) (entryAbs : AbsState) : Array (Option AbsState) :=
  let init := Array.replicate ws.size none
  if h : entryIdx < init.size then
    inferLoop model ws (ws.size * 68 + 1) (init.set entryIdx (some entryAbs)) [entryIdx]
  else init

/-- One-call decidable constant-time checker over a word list `ws : List (BitVec 32)`.
    Runs `inferCtInv` and certifies the resulting invariant with `checkCtInv`. -/
@[expose] def checkCtAuto (model : LeakageModel) (ws : List (BitVec 32))
    (entryIdx : Nat) (entryAbs : AbsState) : Bool :=
  let arr := ws.toArray
  let inv := inferCtInv model arr entryIdx entryAbs
  checkCtInv model arr entryIdx entryAbs inv

/-- Soundness wrapper: `checkCtAuto = true` yields an explicit certified invariant `inv`. -/
theorem checkCtAuto_sound {model : LeakageModel} {ws : List (BitVec 32)}
    {entryIdx : Nat} {entryAbs : AbsState}
    (h : checkCtAuto model ws entryIdx entryAbs = true) :
    ∃ inv, checkCtInv model ws.toArray entryIdx entryAbs inv = true :=
  ⟨inferCtInv model ws.toArray entryIdx entryAbs, h⟩

/-- Convert a 4-byte-aligned little-endian byte list into 32-bit instruction words. -/
@[expose] def bytesToWordList : List (BitVec 8) → List (BitVec 32)
  | b0 :: b1 :: b2 :: b3 :: rest =>
      let w : BitVec 32 := b3 ++ b2 ++ b1 ++ b0
      w :: bytesToWordList rest
  | _ => []

/-- One-call decidable constant-time checker over raw little-endian instruction bytes
    (matching `CodeBytesLoaded base bs m` / `Atom.bytes`). -/
@[expose] def checkCtBytes (model : LeakageModel) (bs : List (BitVec 8))
    (entryIdx : Nat) (entryAbs : AbsState) : Bool :=
  decide (bs.length % 4 = 0) &&
  checkCtAuto model (bytesToWordList bs) entryIdx entryAbs

/-! ## 4. Byte-to-Word Fetch Bridges -/

/-- Little-endian concatenation of 4 bytes equals `Memory.readWord32` when those 4 bytes are stored
    at `a, a+1, a+2, a+3`. -/
theorem bytesToWordList_len {bs : List (BitVec 8)} (hmod : bs.length % 4 = 0) :
    (bytesToWordList bs).length * 4 = bs.length := by
  match bs with
  | [] => rfl
  | [b0] => simp at hmod
  | [b0, b1] => simp at hmod
  | [b0, b1, b2] => simp at hmod
  | b0 :: b1 :: b2 :: b3 :: rest =>
    have hrest : rest.length % 4 = 0 := by simp at hmod; omega
    have ih := bytesToWordList_len hrest
    simp [bytesToWordList]; omega

/-- Extracting the `i`-th word from `bytesToWordList bs` matches the 4 bytes at offset `4*i`. -/
theorem bytesToWordList_getElem? {bs : List (BitVec 8)} {i : Nat} {w : BitVec 32}
    (hw : (bytesToWordList bs)[i]? = some w) :
    ∃ b0 b1 b2 b3,
      bs[4 * i]? = some b0 ∧
      bs[4 * i + 1]? = some b1 ∧
      bs[4 * i + 2]? = some b2 ∧
      bs[4 * i + 3]? = some b3 ∧
      w = b3 ++ b2 ++ b1 ++ b0 := by
  match bs, i with
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => simp [bytesToWordList] at hw
  | b0 :: b1 :: b2 :: b3 :: _, 0 =>
    simp only [bytesToWordList, List.getElem?_cons_zero, Option.some.injEq] at hw
    exact ⟨b0, b1, b2, b3, rfl, rfl, rfl, rfl, hw.symm⟩
  | _ :: _ :: _ :: _ :: rest, k + 1 =>
    simp only [bytesToWordList, List.getElem?_cons_succ] at hw
    have hrec := @bytesToWordList_getElem? rest k w hw
    rcases hrec with ⟨c0, c1, c2, c3, h0, h1, h2, h3, hweq⟩
    refine ⟨c0, c1, c2, c3, ?_, ?_, ?_, ?_, hweq⟩
    · rw [show 4 * (k + 1) = (4 * k) + 1 + 1 + 1 + 1 by omega]; exact h0
    · rw [show 4 * (k + 1) + 1 = (4 * k + 1) + 1 + 1 + 1 + 1 by omega]; exact h1
    · rw [show 4 * (k + 1) + 2 = (4 * k + 2) + 1 + 1 + 1 + 1 by omega]; exact h2
    · rw [show 4 * (k + 1) + 3 = (4 * k + 3) + 1 + 1 + 1 + 1 by omega]; exact h3

end ProofLib.Arm64.CT

end
