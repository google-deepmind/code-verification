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
# SPQR V1 `ownKeys` Kernel Certificates (`RecvSpqrRealCert2`)
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealCert2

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
private theorem ok_11_0 : ownKeyOrExtraFast1 11 0 = true := by rfl_kernel
private theorem ok_11_1 : ownKeyOrExtraFast1 11 1 = true := by rfl_kernel
private theorem ok_11_2 : ownKeyOrExtraFast1 11 2 = true := by rfl_kernel
private theorem ok_11_3 : ownKeyOrExtraFast1 11 3 = true := by rfl_kernel
private theorem ok_11_4 : ownKeyOrExtraFast1 11 4 = true := by rfl_kernel
private theorem ok_11_5 : ownKeyOrExtraFast1 11 5 = true := by rfl_kernel
private theorem ok_11_6 : ownKeyOrExtraFast1 11 6 = true := by rfl_kernel
private theorem ok_11_7 : ownKeyOrExtraFast1 11 7 = true := by rfl_kernel
private theorem ok_11_8 : ownKeyOrExtraFast1 11 8 = true := by rfl_kernel
private theorem ok_11_9 : ownKeyOrExtraFast1 11 9 = true := by rfl_kernel
private theorem ok_11_10 : ownKeyOrExtraFast1 11 10 = true := by rfl_kernel
theorem ownKey_fast_11 {i : Nat} (hi : i < 11) : ownKeyOrExtra 11 i = true := by
  rw [← ownKeyOrExtraFast1_eq]
  if h0 : i = 0 then subst h0; exact ok_11_0 else
  if h1 : i = 1 then subst h1; exact ok_11_1 else
  if h2 : i = 2 then subst h2; exact ok_11_2 else
  if h3 : i = 3 then subst h3; exact ok_11_3 else
  if h4 : i = 4 then subst h4; exact ok_11_4 else
  if h5 : i = 5 then subst h5; exact ok_11_5 else
  if h6 : i = 6 then subst h6; exact ok_11_6 else
  if h7 : i = 7 then subst h7; exact ok_11_7 else
  if h8 : i = 8 then subst h8; exact ok_11_8 else
  if h9 : i = 9 then subst h9; exact ok_11_9 else
  have hlast : i = 10 := by omega
  subst hlast; exact ok_11_10
private theorem ok_13_0 : ownKeyOrExtraFast1 13 0 = true := by rfl_kernel
private theorem ok_13_1 : ownKeyOrExtraFast1 13 1 = true := by rfl_kernel
private theorem ok_13_2 : ownKeyOrExtraFast1 13 2 = true := by rfl_kernel
private theorem ok_13_3 : ownKeyOrExtraFast1 13 3 = true := by rfl_kernel
private theorem ok_13_4 : ownKeyOrExtraFast1 13 4 = true := by rfl_kernel
private theorem ok_13_5 : ownKeyOrExtraFast1 13 5 = true := by rfl_kernel
private theorem ok_13_6 : ownKeyOrExtraFast1 13 6 = true := by rfl_kernel
private theorem ok_13_7 : ownKeyOrExtraFast1 13 7 = true := by rfl_kernel
private theorem ok_13_8 : ownKeyOrExtraFast1 13 8 = true := by rfl_kernel
private theorem ok_13_9 : ownKeyOrExtraFast1 13 9 = true := by rfl_kernel
private theorem ok_13_10 : ownKeyOrExtraFast1 13 10 = true := by rfl_kernel
private theorem ok_13_11 : ownKeyOrExtraFast1 13 11 = true := by rfl_kernel
private theorem ok_13_12 : ownKeyOrExtraFast1 13 12 = true := by rfl_kernel
theorem ownKey_fast_13 {i : Nat} (hi : i < 13) : ownKeyOrExtra 13 i = true := by
  rw [← ownKeyOrExtraFast1_eq]
  if h0 : i = 0 then subst h0; exact ok_13_0 else
  if h1 : i = 1 then subst h1; exact ok_13_1 else
  if h2 : i = 2 then subst h2; exact ok_13_2 else
  if h3 : i = 3 then subst h3; exact ok_13_3 else
  if h4 : i = 4 then subst h4; exact ok_13_4 else
  if h5 : i = 5 then subst h5; exact ok_13_5 else
  if h6 : i = 6 then subst h6; exact ok_13_6 else
  if h7 : i = 7 then subst h7; exact ok_13_7 else
  if h8 : i = 8 then subst h8; exact ok_13_8 else
  if h9 : i = 9 then subst h9; exact ok_13_9 else
  if h10 : i = 10 then subst h10; exact ok_13_10 else
  if h11 : i = 11 then subst h11; exact ok_13_11 else
  have hlast : i = 12 := by omega
  subst hlast; exact ok_13_12

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealCert2
