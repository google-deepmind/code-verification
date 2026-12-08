/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble

/-!
# Additional Lemmas for SPQR V1 Assembly (`AssembleLemmas`)

**Checked by Lean.** Companion proof lemmas moved out of
`LibsignalBinary/Specifications/LibsignalSpqrV1/Assemble.lean`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SpecLemmas.LibsignalSpqrV1.AssembleLemmas

open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Bytes HkdfFn Recv SerializedMessage SerializedState
  SpqrApiDeps decodeState messageKeyToSalt? msgPreamble recv
  recv_key_valid_unless_greater_index_zero spqrHkdfWith stateVersion toSpqrModel toSpqrRecvModel)

/-- If `toSpqrRecvModel` panics on `(stateBytes, msgBytes)`, so does `toSpqrModel`. -/
theorem toSpqrModel_recvPanics_of_toSpqrRecvModel (D : SpqrApiDeps) (hkdf : HkdfFn)
    (stateBytes msgBytes : Bytes)
    (h : (toSpqrRecvModel D hkdf).recvPanics stateBytes msgBytes) :
    (toSpqrModel D hkdf).recvPanics stateBytes msgBytes := by
  simpa only [toSpqrRecvModel, toSpqrModel] using h

/-- Every `some k` key returned by `Top.recv D (spqrHkdfWith F)` outside the `Ordering::Greater` +
`msg.index == 0` special case (`src/lib.rs:406`, DEV-SPQR2) has `k.length = 32`. -/
theorem recv_some_key_length_32_unless_greater_index_zero (D : SpqrApiDeps) (F : ShaCompress)
    (stateBytes : SerializedState) (msgBytes : SerializedMessage) {r : Recv} {k : Bytes}
    (hok : recv D (spqrHkdfWith F) stateBytes msgBytes = Except.ok r)
    (hk : r.key = some k)
    (hnot : ¬ ∃ pre stPb,
      msgPreamble msgBytes = Except.ok pre ∧
      decodeState D stateBytes = Except.ok stPb ∧
      (stateVersion stPb).toU8 ≠ 0#8 ∧
      pre.version > (stateVersion stPb).toU8 ∧
      pre.index = 0#32) :
    k.length = 32 := by
  have hval := recv_key_valid_unless_greater_index_zero D F stateBytes msgBytes hok hnot
  simp only [hk, messageKeyToSalt?] at hval
  split at hval
  · assumption
  · contradiction

end Computational.Proofs.SpecLemmas.LibsignalSpqrV1.AssembleLemmas
