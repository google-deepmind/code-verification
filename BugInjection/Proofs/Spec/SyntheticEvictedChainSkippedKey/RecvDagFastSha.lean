/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Concrete.MachineEvents

/-!
# Fast Kernel Byte Equality and Anchor-Suffix Check

Defines `bytesEq` (`Nat.beq`-based `HwBytes` equality) and `checkSuffixNot0100` together with
their soundness equivalences `bytesEq_eq_beq` and `checkSuffixNot0100_eq` for `rfl_kernel`
DAG and SPQR certificates.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagFastSha

open DY.Libsignal (HwBytes)

def bytesEq : HwBytes → HwBytes → Bool
  | [], [] => true
  | x :: xs, y :: ys =>
    match Nat.beq x.toFin.val y.toFin.val with
    | true => bytesEq xs ys
    | false => false
  | _, _ => false

private theorem nat_beq_toFin_eq (x y : BitVec 8) :
    Nat.beq x.toFin.val y.toFin.val = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  simp [Nat.beq_eq, BitVec.toNat_inj]

theorem bytesEq_eq_beq : ∀ (xs ys : HwBytes), bytesEq xs ys = (xs == ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    have hxy := nat_beq_toFin_eq x y
    have ih := bytesEq_eq_beq xs ys
    rw [bytesEq, hxy]
    change (match x == y with | true => bytesEq xs ys | false => false) = ((x == y) && (xs == ys))
    cases (x == y) <;> simp [ih]

def checkSuffixNot0100 (len : Nat) (v : HwBytes) : Bool :=
  if Nat.ble 38 len then
    match v.drop (len - 2) with
    | [a, b] => !(Nat.beq a.toFin.val 1 && Nat.beq b.toFin.val 0)
    | _ => true
  else true

theorem checkSuffixNot0100_eq (v : HwBytes) :
    checkSuffixNot0100 v.length v =
      !(decide (38 ≤ v.length) && (v.drop (v.length - 2) == [0x01#8, 0x00#8])) := by
  unfold checkSuffixNot0100
  have hble : Nat.ble 38 v.length = decide (38 ≤ v.length) := by
    apply Bool.eq_iff_iff.mpr; simp [Nat.ble_eq]
  rw [hble]
  by_cases h38 : 38 ≤ v.length
  · simp only [decide_eq_true h38, ↓reduceIte, Bool.true_and]
    match v.drop (v.length - 2) with
    | [] => rfl
    | [a] =>
      change true = !((a == 0x01#8) && false); simp
    | [a, b] =>
      dsimp only
      have ha : Nat.beq a.toFin.val 1 = (a == 0x01#8) := nat_beq_toFin_eq a 0x01#8
      have hb : Nat.beq b.toFin.val 0 = (b == 0x00#8) := nat_beq_toFin_eq b 0x00#8
      rw [ha, hb]
      change (!(a == 0x01#8 && b == 0x00#8)) = (!(a == 0x01#8 && (b == 0x00#8 && true)))
      simp
    | a :: b :: _ :: _ =>
      change true = !((a == 0x01#8) && ((b == 0x00#8) && false)); simp
  · simp [h38]

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagFastSha
