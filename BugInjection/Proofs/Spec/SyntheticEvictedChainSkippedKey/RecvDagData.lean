/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData

/-! # Concrete DAG Dispatch and Named Node IDs

Re-exports `dagTree`, `dagOp`, `dagBytes`, `dagSize`, `rangeAll`, `rangeAll_trans`, and named
protocol node IDs backed directly by `RecvDagRealData.dagTreeReal`. -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagData

open DY.Libsignal (HwBytes)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagDefs (DagOp)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagTree (BinTree)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData
  (dagTreeReal dagOpReal dagBytesReal)

abbrev dagSize : Nat := RecvDagRealData.dagSize
abbrev dagTree : BinTree (DagOp × HwBytes) := dagTreeReal
abbrev dagOp : Nat → DagOp := dagOpReal
abbrev dagBytes : Nat → HwBytes := dagBytesReal

/-- Unboxed 54-bit polynomial hash over up to 64 prefix bytes, collision-free on `isAI` nodes. -/
def fastByteHash64 : Nat → Nat → HwBytes → Nat
  | 0, acc, _ => acc
  | _, acc, [] => acc
  | fuel + 1, acc, b :: bs =>
    fastByteHash64 fuel ((acc * 131 + b.toFin.val + 1) % 18014398509481984) bs

def fastBytesKey (bs : HwBytes) : Nat :=
  fastByteHash64 64 0 bs

def fastBucketIdx (hk : Nat) : Nat := hk % 512

abbrev rangeAll : (Nat → Bool) → Nat → Nat → Bool := RecvDagRealData.rangeAll

theorem rangeAll_trans {f : Nat → Bool} {a b c : Nat}
    (h1 : rangeAll f a b = true) (h2 : rangeAll f b c = true)
    (hab : a ≤ b := by decide) (hbc : b ≤ c := by decide) :
    rangeAll f a c = true :=
  RecvDagRealData.rangeAll_trans h1 h2 hab hbc

def wmkInfo1Id : Nat := 13
def wmkInfo2Id : Nat := 14
def wmkInfo3Id : Nat := 15
def honestSaltIds : List Nat := [8, 100, 120, 165, 258, 414, 649, 979, 1420, 1988, 2699, 3569, 4614]

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagData
