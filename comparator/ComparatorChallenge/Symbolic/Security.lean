/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliElf
public import Symbolic.Specifications.Security.Readable

/-!
# Comparator challenge: symbolic security of the binary (`Symbolic/Theorems/Security.lean`)

**Trusted: the statement.** `signal_session_secure` has the same name and statement as in
`Symbolic/Theorems/Security.lean` (lake library `CliElfLib`), with `sorry` as its proof, importing
only specification modules. See `comparator/README.md`.
-/

@[expose] public section

set_option autoImplicit false

namespace Proven.Security

open CryptoVerification.SignalSession (cliElfBytes)
open DY.Libsignal.Composed.Security.Readable (SignalSessionSecureReadable)

theorem signal_session_secure :
    SignalSessionSecureReadable cliElfBytes :=
  sorry

end Proven.Security
