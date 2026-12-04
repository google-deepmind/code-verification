/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvSpqrRealLits -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvSpqrRealExtra -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel

/-!
# SPQR V1 `ownKeys` Kernel Certificates (`RecvSpqrRealCert1`)
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealCert1

open scoped LibsignalBinary.Proofs.Common.RflKernel
open DY.Libsignal.Composed.Refinement (spqrKeyBytes)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagData (honestSaltIds)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagFastSha (bytesEq)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData (dagBytesReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalkSend (getSendRow)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealExtra (extraOwnSaltFor)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealLits
  (lits24 ownKeyItemHybrid spqrRecvKeyHybrid)

public section

set_option autoImplicit false
set_option maxRecDepth 200000

@[expose] noncomputable def ownKeyOrExtra (k i : Nat) : Bool :=
  ownKeyItemHybrid k i ||
  let j := if k = 24 then 0 else (k - 5) / 2 + 2
  let msgB := dagBytesReal (getSendRow j).pq_id
  let keyOut := spqrRecvKeyHybrid (lits24.getD i []) msgB
  match extraOwnSaltFor k with
  | some eb => bytesEq (spqrKeyBytes keyOut) eb
  | none => false

private noncomputable def ownKeyOrExtraFast1 (k i : Nat) : Bool :=
  let j := if k = 24 then 0 else (k - 5) / 2 + 2
  let nSalts := if k = 24 then 13 else (k - 5) / 2 + 4
  forceListBV8 (lits24.getD i []) fun stB =>
  forceListBV8 (dagBytesReal (getSendRow j).pq_id) fun msgB =>
  forceListBV8 (spqrKeyBytes (spqrRecvKeyHybrid stB msgB)) fun kb =>
  ((honestSaltIds.take nSalts).any fun s_id => bytesEq kb (dagBytesReal s_id)) ||
  match extraOwnSaltFor k with
  | some eb => bytesEq kb eb
  | none => false

private theorem ownKeyOrExtraFast1_eq (k i : Nat) :
    ownKeyOrExtraFast1 k i = ownKeyOrExtra k i := by
  unfold ownKeyOrExtraFast1 ownKeyOrExtra ownKeyItemHybrid
  simp only [forceListBV8_eq]
private theorem ok_5_0 : ownKeyOrExtraFast1 5 0 = true := by rfl_kernel
private theorem ok_5_1 : ownKeyOrExtraFast1 5 1 = true := by rfl_kernel
private theorem ok_5_2 : ownKeyOrExtraFast1 5 2 = true := by rfl_kernel
private theorem ok_5_3 : ownKeyOrExtraFast1 5 3 = true := by rfl_kernel
private theorem ok_5_4 : ownKeyOrExtraFast1 5 4 = true := by rfl_kernel
theorem ownKey_fast_5 {i : Nat} (hi : i < 5) : ownKeyOrExtra 5 i = true := by
  rw [← ownKeyOrExtraFast1_eq]
  if h0 : i = 0 then subst h0; exact ok_5_0 else
  if h1 : i = 1 then subst h1; exact ok_5_1 else
  if h2 : i = 2 then subst h2; exact ok_5_2 else
  if h3 : i = 3 then subst h3; exact ok_5_3 else
  have hlast : i = 4 := by omega
  subst hlast; exact ok_5_4
private theorem ok_7_0 : ownKeyOrExtraFast1 7 0 = true := by rfl_kernel
private theorem ok_7_1 : ownKeyOrExtraFast1 7 1 = true := by rfl_kernel
private theorem ok_7_2 : ownKeyOrExtraFast1 7 2 = true := by rfl_kernel
private theorem ok_7_3 : ownKeyOrExtraFast1 7 3 = true := by rfl_kernel
private theorem ok_7_4 : ownKeyOrExtraFast1 7 4 = true := by rfl_kernel
private theorem ok_7_5 : ownKeyOrExtraFast1 7 5 = true := by rfl_kernel
private theorem ok_7_6 : ownKeyOrExtraFast1 7 6 = true := by rfl_kernel
theorem ownKey_fast_7 {i : Nat} (hi : i < 7) : ownKeyOrExtra 7 i = true := by
  rw [← ownKeyOrExtraFast1_eq]
  if h0 : i = 0 then subst h0; exact ok_7_0 else
  if h1 : i = 1 then subst h1; exact ok_7_1 else
  if h2 : i = 2 then subst h2; exact ok_7_2 else
  if h3 : i = 3 then subst h3; exact ok_7_3 else
  if h4 : i = 4 then subst h4; exact ok_7_4 else
  if h5 : i = 5 then subst h5; exact ok_7_5 else
  have hlast : i = 6 := by omega
  subst hlast; exact ok_7_6
private theorem ok_9_0 : ownKeyOrExtraFast1 9 0 = true := by rfl_kernel
private theorem ok_9_1 : ownKeyOrExtraFast1 9 1 = true := by rfl_kernel
private theorem ok_9_2 : ownKeyOrExtraFast1 9 2 = true := by rfl_kernel
private theorem ok_9_3 : ownKeyOrExtraFast1 9 3 = true := by rfl_kernel
private theorem ok_9_4 : ownKeyOrExtraFast1 9 4 = true := by rfl_kernel
private theorem ok_9_5 : ownKeyOrExtraFast1 9 5 = true := by rfl_kernel
private theorem ok_9_6 : ownKeyOrExtraFast1 9 6 = true := by rfl_kernel
private theorem ok_9_7 : ownKeyOrExtraFast1 9 7 = true := by rfl_kernel
private theorem ok_9_8 : ownKeyOrExtraFast1 9 8 = true := by rfl_kernel
theorem ownKey_fast_9 {i : Nat} (hi : i < 9) : ownKeyOrExtra 9 i = true := by
  rw [← ownKeyOrExtraFast1_eq]
  if h0 : i = 0 then subst h0; exact ok_9_0 else
  if h1 : i = 1 then subst h1; exact ok_9_1 else
  if h2 : i = 2 then subst h2; exact ok_9_2 else
  if h3 : i = 3 then subst h3; exact ok_9_3 else
  if h4 : i = 4 then subst h4; exact ok_9_4 else
  if h5 : i = 5 then subst h5; exact ok_9_5 else
  if h6 : i = 6 then subst h6; exact ok_9_6 else
  if h7 : i = 7 then subst h7; exact ok_9_7 else
  have hlast : i = 8 := by omega
  subst hlast; exact ok_9_8

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealCert1
