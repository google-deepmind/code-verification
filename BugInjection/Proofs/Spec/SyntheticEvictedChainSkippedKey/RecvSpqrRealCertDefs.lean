/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvSpqrRealLits -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvSpqrRealExtra -- proof-setup: allow-public-import

/-!
# Shared Definitions for SPQR V1 `ownKeys` Kernel Certificate Shards
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealCertDefs

open DY.Libsignal.Composed.Refinement (spqrKeyBytes)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagData
  (honestSaltIds rangeAll rangeAll_trans)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagFastSha (bytesEq)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData (dagBytesReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalkSend (getSendRow)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealExtra (extraOwnSaltFor)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealLits
  (lits24 ownKeyItemHybrid spqrRecvKeyHybrid)

public section

set_option autoImplicit false

@[expose] noncomputable def ownKeyOrExtra (k i : Nat) : Bool :=
  ownKeyItemHybrid k i ||
  let j := if k = 24 then 0 else (k - 5) / 2 + 2
  let msgB := dagBytesReal (getSendRow j).pq_id
  let keyOut := spqrRecvKeyHybrid (lits24.getD i []) msgB
  match extraOwnSaltFor k with
  | some eb => bytesEq (spqrKeyBytes keyOut) eb
  | none => false

@[expose] noncomputable def ownKeyOrExtraFast (k i : Nat) : Bool :=
  let j := if k = 24 then 0 else (k - 5) / 2 + 2
  let nSalts := if k = 24 then 13 else (k - 5) / 2 + 4
  forceListBV8 (lits24.getD i []) fun stB =>
  forceListBV8 (dagBytesReal (getSendRow j).pq_id) fun msgB =>
  forceListBV8 (spqrKeyBytes (spqrRecvKeyHybrid stB msgB)) fun kb =>
  ((honestSaltIds.take nSalts).any fun s_id => bytesEq kb (dagBytesReal s_id)) ||
  match extraOwnSaltFor k with
  | some eb => bytesEq kb eb
  | none => false

theorem ownKeyOrExtraFast_eq (k i : Nat) :
    ownKeyOrExtraFast k i = ownKeyOrExtra k i := by
  unfold ownKeyOrExtraFast ownKeyOrExtra ownKeyItemHybrid
  simp only [forceListBV8_eq]

@[expose] noncomputable def ownKeyRange (k lo hi : Nat) : Bool :=
  rangeAll (ownKeyOrExtraFast k) lo hi

theorem ownKeyRange_trans {k a b c : Nat}
    (h1 : ownKeyRange k a b = true) (h2 : ownKeyRange k b c = true)
    (hab : a ≤ b := by decide) (hbc : b ≤ c := by decide) :
    ownKeyRange k a c = true :=
  rangeAll_trans h1 h2 hab hbc

theorem ownKey_of_range {k : Nat} (h : ownKeyRange k 0 k = true)
    {i : Nat} (hi : i < k) : ownKeyOrExtra k i = true := by
  rw [← ownKeyOrExtraFast_eq]
  unfold ownKeyRange rangeAll at h
  simpa using List.all_eq_true.mp h i (List.mem_range.mpr hi)

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealCertDefs
