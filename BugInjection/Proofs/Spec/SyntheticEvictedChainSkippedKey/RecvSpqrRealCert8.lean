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
# SPQR V1 `ownKeys` Kernel Certificates (`RecvSpqrRealCert8`)
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealCert8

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
private theorem ok_24_0 : ownKeyOrExtraFast1 24 0 = true := by rfl_kernel
private theorem ok_24_1 : ownKeyOrExtraFast1 24 1 = true := by rfl_kernel
private theorem ok_24_2 : ownKeyOrExtraFast1 24 2 = true := by rfl_kernel
private theorem ok_24_3 : ownKeyOrExtraFast1 24 3 = true := by rfl_kernel
private theorem ok_24_4 : ownKeyOrExtraFast1 24 4 = true := by rfl_kernel
private theorem ok_24_5 : ownKeyOrExtraFast1 24 5 = true := by rfl_kernel
private theorem ok_24_6 : ownKeyOrExtraFast1 24 6 = true := by rfl_kernel
private theorem ok_24_7 : ownKeyOrExtraFast1 24 7 = true := by rfl_kernel
private theorem ok_24_8 : ownKeyOrExtraFast1 24 8 = true := by rfl_kernel
private theorem ok_24_9 : ownKeyOrExtraFast1 24 9 = true := by rfl_kernel
private theorem ok_24_10 : ownKeyOrExtraFast1 24 10 = true := by rfl_kernel
private theorem ok_24_11 : ownKeyOrExtraFast1 24 11 = true := by rfl_kernel
private theorem ok_24_12 : ownKeyOrExtraFast1 24 12 = true := by rfl_kernel
private theorem ok_24_13 : ownKeyOrExtraFast1 24 13 = true := by rfl_kernel
private theorem ok_24_14 : ownKeyOrExtraFast1 24 14 = true := by rfl_kernel
private theorem ok_24_15 : ownKeyOrExtraFast1 24 15 = true := by rfl_kernel
private theorem ok_24_16 : ownKeyOrExtraFast1 24 16 = true := by rfl_kernel
private theorem ok_24_17 : ownKeyOrExtraFast1 24 17 = true := by rfl_kernel
private theorem ok_24_18 : ownKeyOrExtraFast1 24 18 = true := by rfl_kernel
private theorem ok_24_19 : ownKeyOrExtraFast1 24 19 = true := by rfl_kernel
private theorem ok_24_20 : ownKeyOrExtraFast1 24 20 = true := by rfl_kernel
private theorem ok_24_21 : ownKeyOrExtraFast1 24 21 = true := by rfl_kernel
private theorem ok_24_22 : ownKeyOrExtraFast1 24 22 = true := by rfl_kernel
private theorem ok_24_23 : ownKeyOrExtraFast1 24 23 = true := by rfl_kernel
theorem ownKey_fast_24 {i : Nat} (hi : i < 24) : ownKeyOrExtra 24 i = true := by
  rw [← ownKeyOrExtraFast1_eq]
  if h0 : i = 0 then subst h0; exact ok_24_0 else
  if h1 : i = 1 then subst h1; exact ok_24_1 else
  if h2 : i = 2 then subst h2; exact ok_24_2 else
  if h3 : i = 3 then subst h3; exact ok_24_3 else
  if h4 : i = 4 then subst h4; exact ok_24_4 else
  if h5 : i = 5 then subst h5; exact ok_24_5 else
  if h6 : i = 6 then subst h6; exact ok_24_6 else
  if h7 : i = 7 then subst h7; exact ok_24_7 else
  if h8 : i = 8 then subst h8; exact ok_24_8 else
  if h9 : i = 9 then subst h9; exact ok_24_9 else
  if h10 : i = 10 then subst h10; exact ok_24_10 else
  if h11 : i = 11 then subst h11; exact ok_24_11 else
  if h12 : i = 12 then subst h12; exact ok_24_12 else
  if h13 : i = 13 then subst h13; exact ok_24_13 else
  if h14 : i = 14 then subst h14; exact ok_24_14 else
  if h15 : i = 15 then subst h15; exact ok_24_15 else
  if h16 : i = 16 then subst h16; exact ok_24_16 else
  if h17 : i = 17 then subst h17; exact ok_24_17 else
  if h18 : i = 18 then subst h18; exact ok_24_18 else
  if h19 : i = 19 then subst h19; exact ok_24_19 else
  if h20 : i = 20 then subst h20; exact ok_24_20 else
  if h21 : i = 21 then subst h21; exact ok_24_21 else
  if h22 : i = 22 then subst h22; exact ok_24_22 else
  have hlast : i = 23 := by omega
  subst hlast; exact ok_24_23

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrRealCert8
