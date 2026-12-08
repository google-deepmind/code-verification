/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.HkdfSalt
public import LibsignalBinary.Specifications.Wire.SpqrPreamble

/-!
# `spqr::recv` on an Empty Post-Quantum State (`spqrRecvEmpty`)

**Checked by Lean.** Models `spqr::recv` on an empty post-quantum ratchet state (`state = []`,
DEV-LS24; see `Computational/docs/TRUSTED_BASE.md`): returns `Ok([], none)` if `msg_preamble(msg)`
succeeds (re-exported from `LibsignalBinary/Specifications/Wire/SpqrPreamble.lean`) and
`Err(MsgDecode)` (`.error false`) otherwise.
-/

@[expose] public section

namespace CryptoVerification.LibsignalSpqr

open CryptoGames.HKDF

/-- **`spqr::recv(state, msg)` on an empty `state`** (module docstring, `src/lib.rs:355–380`): the
new state `[]` and no message key if the preamble parses, else `Err(MsgDecode)` (`false`: not
`StateDecode`). -/
def spqrRecvEmpty (msg : List (BitVec 8)) : Except Bool (List (BitVec 8) × Salt) :=
  if msgPreambleOk msg then .ok ([], none) else .error false

end CryptoVerification.LibsignalSpqr
