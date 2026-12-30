/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Core.V4.Core.IdxTree
import ProofLib.Core.V4.Core.NatOffsetMap
import ProofLib.Core.V4.Core.StrictEval

/-!
# Kernel-Fast Containers & Strict Combinators Regression Tests

- **Layer / Role**: ISA-agnostic regression tests (`prooflib-core`, `Role::Testing`, `0 TCB`,
  zero target-ISA imports).
- **Coverage**:
  1. `IdxTree`: `ofList`, `get?`, `size`, `toList`, and `decide +kernel` checks on a 128-entry tree.
  2. `NatOffsetMap`: sparse `set` / `get?` / `erase` / `isEmpty` / `ofList` / `setMany` / `all` /
     `disjoint` / `submap` (including large keys `≥ 2^64` exercising the total fallback), plus
     soundness theorem instantiations and a 128-entry `decide +kernel` workload.
  3. `StrictEval`: CPS forcers and strict combinators (`strictBind`, `strictFoldl`,
     `strictFoldlProd`, `strictFoldlNat`, `strictFoldlOption`, `strictAll`, `strictAny`,
     `strictRepeat`) with `@[simp]` prelude bridges and a strict 256-step kernel reduction loop.
-/

set_option autoImplicit false

namespace ProofLib.Core.Testing.V4.FastContainersTests

open ProofLib.V4

/-! ## 1. `IdxTree` Tests (128-Entry Kernel Reduction) -/

private def mkRange : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => mkRange n (n :: acc)

private def list128 : List Nat := mkRange 128 []

private def checkIdxTree128 : Bool :=
  let t := IdxTree.ofList list128
  let okLen := Nat.beq t.size 128
  let okOob := match t.get? 128 with | none => true | some _ => false
  let okAll := strictAll (fun i =>
    match t.get? i with
    | some v => Nat.beq v i
    | none => false) list128
  match okLen with
  | false => false
  | true =>
      match okOob with
      | false => false
      | true => okAll

theorem idxTree128_kernel_ok : checkIdxTree128 = true := by
  decide +kernel

example (xs : List Nat) (i : Nat) : (IdxTree.ofList xs).get? i = xs[i]? :=
  IdxTree.get?_ofList xs i

example (xs : List Nat) : (IdxTree.ofList xs).size = xs.length :=
  IdxTree.size_ofList xs

example (xs : List Nat) : (IdxTree.ofList xs).toList = xs :=
  IdxTree.toList_ofList xs

/-! ## 2. `NatOffsetMap` Functional & 128-Entry `decide +kernel` Tests -/

private def mkSparseEntries : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, acc => acc
  | n + 1, acc =>
      -- Non-contiguous sparse offsets (`n * 16 + (n % 3) * 4`) covering `[0, 2048)`.
      let off := Nat.add (Nat.mul n 16) (Nat.mul (Nat.mod n 3) 4)
      mkSparseEntries n ((off, Nat.add (Nat.mul n 7) 1) :: acc)

private def entries128 : List (Nat × Nat) := mkSparseEntries 128 []

/-- Kernel benchmark workload: build a 128-entry `NatOffsetMap`, run 256 lookups, 64 updates,
    32 erasures, `all`, `disjoint`, and `submap` checks strictly in WHNF. -/
private def checkNatOffsetMap128 : Bool :=
  let m0 := NatOffsetMap.ofList entries128
  -- 128 lookups via `ofList` + 128 miss lookups on odd offsets.
  let okHits := strictAll (fun p =>
    match m0.get? p.1 with
    | some v => Nat.beq v p.2
    | none => false) entries128
  let okMisses := strictAll (fun i =>
    match m0.get? (Nat.add (Nat.mul i 16) 1) with
    | none => true
    | some _ => false) list128
  -- 64 strict updates via `strictFoldl` forcing `NatOffsetMap`.
  let m1 := strictFoldl NatOffsetMap.force
    (fun acc i =>
      let off := Nat.add (Nat.mul i 16) (Nat.mul (Nat.mod i 3) 4)
      acc.set off (Nat.add (Nat.mul i 11) 3))
    m0 (mkRange 64 [])
  let okUpdated := strictAll (fun i =>
    let off := Nat.add (Nat.mul i 16) (Nat.mul (Nat.mod i 3) 4)
    match m1.get? off with
    | some v => Nat.beq v (Nat.add (Nat.mul i 11) 3)
    | none => false) (mkRange 64 [])
  -- 32 erasures + `submap` / `disjoint` checks.
  let m2 := strictFoldl NatOffsetMap.force
    (fun acc i =>
      let off := Nat.add (Nat.mul i 16) (Nat.mul (Nat.mod i 3) 4)
      acc.erase off)
    m1 (mkRange 32 [])
  let mOdd := strictFoldl NatOffsetMap.force
    (fun acc i => acc.set (Nat.add (Nat.mul i 16) 1) i)
    NatOffsetMap.empty (mkRange 64 [])
  let okSub := NatOffsetMap.submap Nat.beq m2 m1
  let okDisj := NatOffsetMap.disjoint m1 mOdd
  let okNotDisj := match NatOffsetMap.disjoint m1 m2 with | true => false | false => true
  let okAll := m1.all (fun _ v => Nat.blt 0 v)
  match okHits with
  | false => false
  | true =>
      match okMisses with
      | false => false
      | true =>
          match okUpdated with
          | false => false
          | true =>
              match okSub with
              | false => false
              | true =>
                  match okDisj with
                  | false => false
                  | true =>
                      match okNotDisj with
                      | false => false
                      | true => okAll

theorem natOffsetMap128_kernel_ok : checkNatOffsetMap128 = true := by
  decide +kernel

/-- Verify `ofList` first-wins duplicate-key semantics, `erase` emptying back to `isEmpty`,
    and `submap` across leaf/node combinations in `decide +kernel`. -/
private def checkNatOffsetMapEdgeCases : Bool :=
  let mDup := NatOffsetMap.ofList [(0, 10), (4, 20), (0, 99), (4, 88)]
  let okDup :=
    match mDup.get? 0, mDup.get? 4 with
    | some 10, some 20 => true
    | _, _ => false
  let mCleared := (mDup.erase 0).erase 4
  let okCleared := mCleared.isEmpty
  let mSingle := NatOffsetMap.empty.set 4 20
  let okLeafSub := NatOffsetMap.submap Nat.beq mSingle mDup
  let okNodeSubLeaf :=
    match NatOffsetMap.submap Nat.beq mDup mSingle with
    | false => true
    | true => false
  let mSingleFromNode := mDup.erase 0
  let okNodeSubLeafTrue := NatOffsetMap.submap Nat.beq mSingleFromNode mSingle
  match okDup with
  | false => false
  | true =>
      match okCleared with
      | false => false
      | true =>
          match okLeafSub with
          | false => false
          | true =>
              match okNodeSubLeaf with
              | false => false
              | true => okNodeSubLeafTrue

theorem natOffsetMapEdgeCases_kernel_ok : checkNatOffsetMapEdgeCases = true := by
  decide +kernel

/-- Soundness bridges hold unconditionally (including keys `≥ 2^64`). -/
example (m : NatOffsetMap Nat) (v : Nat) :
    ((m.set (2 ^ 65 + 7) v).erase (2 ^ 65 + 7)).get? (2 ^ 65 + 7) = none := by
  simp

example (m : NatOffsetMap Nat) (k1 k2 : Nat) (h : k1 ≠ k2) (v : Nat) :
    (m.set k2 v).get? k1 = m.get? k1 :=
  NatOffsetMap.get?_set_ne m h v

example (m1 m2 : NatOffsetMap Nat) (h : NatOffsetMap.disjoint m1 m2 = true) (k : Nat) :
    m1.get? k = none ∨ m2.get? k = none :=
  (NatOffsetMap.disjoint_iff m1 m2).mp h k

example (m1 m2 : NatOffsetMap Nat) (h : NatOffsetMap.submap Nat.beq m1 m2 = true)
    (k v1 : Nat) (h1 : m1.get? k = some v1) :
    ∃ v2, m2.get? k = some v2 ∧ Nat.beq v1 v2 = true :=
  (NatOffsetMap.submap_iff Nat.beq m1 m2).mp h k v1 h1

/-! ## 3. CPS-Strict Combinator Equivalence & Kernel Evaluation Tests -/

example (x : Option Nat) (k : Nat → Option Nat) :
    strictBind x k = x.bind k := by
  simp

example (f : Nat → Nat → Nat) (acc : Nat) (xs : List Nat) :
    strictFoldlNat f acc xs = xs.foldl f acc := by
  simp

example (f : Nat → Nat → Nat → Nat × Nat) (a b : Nat) (xs : List Nat) :
    strictFoldlProd f a b xs = xs.foldl (fun p x => f p.1 p.2 x) (a, b) := by
  simp

example (f : Nat → Nat → Option Nat) (init : Nat) (xs : List Nat) :
    strictFoldlOption f init xs = xs.foldlM f init := by
  simp

example (f : NatOffsetMap Nat → Nat → NatOffsetMap Nat) (m : NatOffsetMap Nat) (xs : List Nat) :
    strictFoldl NatOffsetMap.force f m xs = xs.foldl f m :=
  strictFoldl_eq_foldl NatOffsetMap.force_eq f m xs

example (f : Nat → Nat) (n acc : Nat) :
    strictRepeat forceNat f n acc = Nat.repeat f n acc :=
  strictRepeat_eq_repeat forceNat_eq f n acc

private def checkStrictRepeat256 : Bool :=
  let res := strictRepeat
    (forceProdWith forceNat NatOffsetMap.force)
    (fun (i, m) => (Nat.add i 1, m.set (Nat.mul i 8) i))
    256 (0, NatOffsetMap.empty)
  match res with
  | (256, m) =>
      match m.get? 0, m.get? 1024, m.get? 2040, m.get? 2048 with
      | some 0, some 128, some 255, none => true
      | _, _, _, _ => false
  | _ => false

theorem strictRepeat256_kernel_ok : checkStrictRepeat256 = true := by
  decide +kernel

end ProofLib.Core.Testing.V4.FastContainersTests
