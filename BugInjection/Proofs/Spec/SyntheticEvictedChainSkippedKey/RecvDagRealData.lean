/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagData -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealDefs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData0 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData1 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData2 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData3 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData4 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData5 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData6 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData7 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData8 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData9 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData10 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData11 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData12 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData13 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData14 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData15 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData16 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData17 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData18 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData19 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData20 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData21 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData22 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData23 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData24 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData25 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData26 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData27 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData28 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData29 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData30 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData31 -- proof-setup: allow-public-import

/-!
# Real-Primitive Concrete DAG Dispatch

Combines the 32 low-bit `BinTree` stripes (`RecvDagRealData0`–`RecvDagRealData31`) into
`dagTreeReal`, defines `dagOpReal` and `dagBytesReal`, proves `dagOpReal = dagOp`, and provides
`certRangeOkReal` range certificate combinators.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData

open DY.Libsignal (HwBytes)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagData
  (dagOp dagSize rangeAll rangeAll_trans)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagDefs (DagOp)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealDefs
  (dagNodeOkReal fastTreeNodeOkReal fastTreeNodeOkReal_sound)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagTree (BinTree btGet)

public section

set_option autoImplicit false

@[expose] def dagTreeReal : BinTree (DagOp × HwBytes) :=
  .branch (.branch (.branch (.branch (.branch (RecvDagRealData0.subTree0) (RecvDagRealData16.subTree16)) (.branch (RecvDagRealData8.subTree8) (RecvDagRealData24.subTree24))) (.branch (.branch (RecvDagRealData4.subTree4) (RecvDagRealData20.subTree20)) (.branch (RecvDagRealData12.subTree12) (RecvDagRealData28.subTree28)))) (.branch (.branch (.branch (RecvDagRealData2.subTree2) (RecvDagRealData18.subTree18)) (.branch (RecvDagRealData10.subTree10) (RecvDagRealData26.subTree26))) (.branch (.branch (RecvDagRealData6.subTree6) (RecvDagRealData22.subTree22)) (.branch (RecvDagRealData14.subTree14) (RecvDagRealData30.subTree30))))) (.branch (.branch (.branch (.branch (RecvDagRealData1.subTree1) (RecvDagRealData17.subTree17)) (.branch (RecvDagRealData9.subTree9) (RecvDagRealData25.subTree25))) (.branch (.branch (RecvDagRealData5.subTree5) (RecvDagRealData21.subTree21)) (.branch (RecvDagRealData13.subTree13) (RecvDagRealData29.subTree29)))) (.branch (.branch (.branch (RecvDagRealData3.subTree3) (RecvDagRealData19.subTree19)) (.branch (RecvDagRealData11.subTree11) (RecvDagRealData27.subTree27))) (.branch (.branch (RecvDagRealData7.subTree7) (RecvDagRealData23.subTree23)) (.branch (RecvDagRealData15.subTree15) (RecvDagRealData31.subTree31)))))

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
