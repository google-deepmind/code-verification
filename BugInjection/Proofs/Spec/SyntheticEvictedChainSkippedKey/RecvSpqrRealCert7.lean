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
# SPQR V1 `ownKeys` Kernel Certificates (`RecvSpqrRealCert7`)
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealCert7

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
private theorem ok_23_0 : ownKeyOrExtraFast1 23 0 = true := by rfl_kernel
private theorem ok_23_1 : ownKeyOrExtraFast1 23 1 = true := by rfl_kernel
private theorem ok_23_2 : ownKeyOrExtraFast1 23 2 = true := by rfl_kernel
private theorem ok_23_3 : ownKeyOrExtraFast1 23 3 = true := by rfl_kernel
private theorem ok_23_4 : ownKeyOrExtraFast1 23 4 = true := by rfl_kernel
private theorem ok_23_5 : ownKeyOrExtraFast1 23 5 = true := by rfl_kernel
private theorem ok_23_6 : ownKeyOrExtraFast1 23 6 = true := by rfl_kernel
private theorem ok_23_7 : ownKeyOrExtraFast1 23 7 = true := by rfl_kernel
private theorem ok_23_8 : ownKeyOrExtraFast1 23 8 = true := by rfl_kernel
private theorem ok_23_9 : ownKeyOrExtraFast1 23 9 = true := by rfl_kernel
private theorem ok_23_10 : ownKeyOrExtraFast1 23 10 = true := by rfl_kernel
private theorem ok_23_11 : ownKeyOrExtraFast1 23 11 = true := by rfl_kernel
private theorem ok_23_12 : ownKeyOrExtraFast1 23 12 = true := by rfl_kernel
private theorem ok_23_13 : ownKeyOrExtraFast1 23 13 = true := by rfl_kernel
private theorem ok_23_14 : ownKeyOrExtraFast1 23 14 = true := by rfl_kernel
private theorem ok_23_15 : ownKeyOrExtraFast1 23 15 = true := by rfl_kernel
private theorem ok_23_16 : ownKeyOrExtraFast1 23 16 = true := by rfl_kernel
private theorem ok_23_17 : ownKeyOrExtraFast1 23 17 = true := by rfl_kernel
private theorem ok_23_18 : ownKeyOrExtraFast1 23 18 = true := by rfl_kernel
private theorem ok_23_19 : ownKeyOrExtraFast1 23 19 = true := by rfl_kernel
private theorem ok_23_20 : ownKeyOrExtraFast1 23 20 = true := by rfl_kernel
private theorem ok_23_21 : ownKeyOrExtraFast1 23 21 = true := by rfl_kernel
private theorem ok_23_22 : ownKeyOrExtraFast1 23 22 = true := by rfl_kernel
theorem ownKey_fast_23 {i : Nat} (hi : i < 23) : ownKeyOrExtra 23 i = true := by
  rw [← ownKeyOrExtraFast1_eq]
  if h0 : i = 0 then subst h0; exact ok_23_0 else
  if h1 : i = 1 then subst h1; exact ok_23_1 else
  if h2 : i = 2 then subst h2; exact ok_23_2 else
  if h3 : i = 3 then subst h3; exact ok_23_3 else
  if h4 : i = 4 then subst h4; exact ok_23_4 else
  if h5 : i = 5 then subst h5; exact ok_23_5 else
  if h6 : i = 6 then subst h6; exact ok_23_6 else
  if h7 : i = 7 then subst h7; exact ok_23_7 else
  if h8 : i = 8 then subst h8; exact ok_23_8 else
  if h9 : i = 9 then subst h9; exact ok_23_9 else
  if h10 : i = 10 then subst h10; exact ok_23_10 else
  if h11 : i = 11 then subst h11; exact ok_23_11 else
  if h12 : i = 12 then subst h12; exact ok_23_12 else
  if h13 : i = 13 then subst h13; exact ok_23_13 else
  if h14 : i = 14 then subst h14; exact ok_23_14 else
  if h15 : i = 15 then subst h15; exact ok_23_15 else
  if h16 : i = 16 then subst h16; exact ok_23_16 else
  if h17 : i = 17 then subst h17; exact ok_23_17 else
  if h18 : i = 18 then subst h18; exact ok_23_18 else
  if h19 : i = 19 then subst h19; exact ok_23_19 else
  if h20 : i = 20 then subst h20; exact ok_23_20 else
  if h21 : i = 21 then subst h21; exact ok_23_21 else
  have hlast : i = 22 := by omega
  subst hlast; exact ok_23_22

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealCert7
