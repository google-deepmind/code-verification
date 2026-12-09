/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagTree -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealDefs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealShard0 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealShard1 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealShard2 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealShard3 -- proof-setup: allow-public-import

/-!
# Real-Primitive Concrete DAG Dispatch

Combines the 4 low-bit `BinTree` shards (`RecvDagRealShard0`–`RecvDagRealShard3`) into
`dagTreeReal`, defines `dagOpReal` and `dagBytesReal`, and provides `rangeAll` / `certRangeOkReal`
range certificate combinators.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData

open DY.Libsignal (HwBytes)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagDefs (DagOp)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealDefs
  (dagNodeOkReal fastTreeNodeOkReal fastTreeNodeOkReal_sound)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagTree (BinTree btGet)

public section

set_option autoImplicit false

@[expose] def dagSize : Nat := 6720

@[expose] def rangeAll (f : Nat → Bool) (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all fun k => f (lo + k)

theorem rangeAll_trans {f : Nat → Bool} {a b c : Nat}
    (h1 : rangeAll f a b = true) (h2 : rangeAll f b c = true)
    (hab : a ≤ b := by decide) (hbc : b ≤ c := by decide) :
    rangeAll f a c = true := by
  unfold rangeAll at h1 h2 ⊢
  have hsub : c - a = (b - a) + (c - b) := by omega
  rw [hsub, List.range_add, List.all_append, h1, Bool.true_and, List.all_map]
  apply List.all_eq_true.mpr
  intro k hk
  have heq : a + (b - a + k) = b + k := by omega
  simpa [Function.comp_def, heq] using List.all_eq_true.mp h2 k hk

@[expose] def dagTreeReal : BinTree (DagOp × HwBytes) :=
  .branch
    (.branch RecvDagRealShard0.subTree0 RecvDagRealShard2.subTree2)
    (.branch RecvDagRealShard1.subTree1 RecvDagRealShard3.subTree3)

@[expose] def dagOpReal (id : Nat) : DagOp :=
  match btGet 13 dagTreeReal id with
  | some p => p.1
  | none => .lit []

@[expose] def dagBytesReal (id : Nat) : HwBytes :=
  match btGet 13 dagTreeReal id with
  | some p => p.2
  | none => []

@[expose] def certRangeOkReal (lo hi : Nat) : Bool :=
  rangeAll (fastTreeNodeOkReal dagTreeReal dagBytesReal) lo hi

theorem certRangeOkReal_trans {a b c : Nat}
    (h1 : certRangeOkReal a b = true) (h2 : certRangeOkReal b c = true)
    (hab : a ≤ b := by decide) (hbc : b ≤ c := by decide) :
    certRangeOkReal a c = true :=
  rangeAll_trans h1 h2 hab hbc

private theorem dagOpReal_of_btGet {id : Nat} (p : DagOp × HwBytes)
    (h : btGet 13 dagTreeReal id = some p) : dagOpReal id = p.1 := by
  simp [dagOpReal, h]

private theorem dagBytesReal_of_btGet {id : Nat} (p : DagOp × HwBytes)
    (h : btGet 13 dagTreeReal id = some p) : dagBytesReal id = p.2 := by
  simp [dagBytesReal, h]

theorem dagNodeOkReal_of_certRangeOkReal {lo hi : Nat} (h : certRangeOkReal lo hi = true)
    {i : Nat} (hlo : lo ≤ i) (hhi : i < hi) :
    dagNodeOkReal dagOpReal dagBytesReal i = true := by
  unfold certRangeOkReal rangeAll at h
  have hmem : i - lo ∈ List.range (hi - lo) := List.mem_range.mpr (by omega)
  have hk := List.all_eq_true.mp h (i - lo) hmem
  have heq : lo + (i - lo) = i := by omega
  rw [heq] at hk
  exact fastTreeNodeOkReal_sound dagOpReal_of_btGet dagBytesReal_of_btGet hk

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData
