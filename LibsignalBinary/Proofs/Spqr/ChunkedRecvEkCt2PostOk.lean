/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib

/-!
# SPQR v1.6.0 `EkSentCt1Received::recv_ct2_chunk` Shared Slice & Register Helpers (`ChunkedRecvEkCt2PostOk`)

Retains the shared `word128_readSlice16` and `reaches_pull_regs` helpers imported by
`LinkSpqrPanicsEkCt2` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostOk

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp MachineRegs regsOwn Reaches)

private theorem getD_readSlice (bs : List (BitVec 8)) (off n k : Nat) (hk : k < n) :
    (AtomSep.Pure.readSlice bs off n).getD k 0#8 = bs.getD (off + k) 0#8 := by
  simp [AtomSep.Pure.readSlice, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]

theorem word128_readSlice16 (bs : List (BitVec 8)) (off : Nat) :
    word128OfBytesLE (AtomSep.Pure.readSlice bs off 16) 0 = word128OfBytesLE bs off := by
  unfold word128OfBytesLE word64OfBytesLE word32OfBytesLE; simp only [Nat.zero_add]
  repeat rw [getD_readSlice bs off 16 _ (by decide)]
  simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]

theorem reaches_pull_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pre rest : SepProp} {post : BitVec 64 → SepProp} {rb : MachineRegs}
    (hpull : pre ⊢ regsOwn rb ∗ rest)
    (h : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (regsOwn rb' ∗ rest) post) :
    Reaches onExit pc pre post :=
  Reaches.mono_pre hpull (h rb rfl)

end LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostOk
