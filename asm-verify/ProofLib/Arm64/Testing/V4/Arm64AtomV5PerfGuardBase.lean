/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Core.V4.Core.IR
import ProofLib.Core.V4.Core.CallConv
import ProofLib.Arm64.V4.Arm64AtomBridge

/-!
# V5 Cert 1 `leanchecker` RSS Baseline Module (`Arm64AtomV5PerfGuardBase`)

Minimal leaf module sharing the exact import cone of `Arm64AtomV5PerfGuard` with zero
`decide +kernel` certificates, used by `scripts/dev/check-v5-cert1-leanchecker-rss.sh` to measure
pure `.olean` import-loading RSS so the regression guard isolates Cert 1 kernel delta RSS.

- **Layer / Role**: Untrusted kernel-performance baseline (`prooflib-arm64`, `Role::Test`, `0 TCB`).
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.V4.Arm64AtomV5PerfGuardBase

theorem baseline_ok : True := trivial

end ProofLib.Arm64.Testing.V4.Arm64AtomV5PerfGuardBase
