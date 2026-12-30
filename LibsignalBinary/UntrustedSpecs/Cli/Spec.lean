/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.Cli.SpecDefs
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.MainBridge3

/-!
# Extended Whole-Process `libsignal-cli` Specification Theorems

**Checked by Lean.** Pure public theorem facade for
`MainBridge2.bundleFilesFlat_publicBundle` and `MainBridge3.publicBundleOf_withinCap_and_parse`
(zero `ProofLib`, zero `GeneratedLean`, zero `VerifiedLibraries` in the public closure).
-/

public section

set_option autoImplicit false

namespace LibsignalBinary.UntrustedSpecs.Cli

open CryptoVerification.E2E (PreKeyBundleFields)
open CryptoVerification.SignalSession (bundleDir filesOf publicBundleOf)

/-- Canonical `publicBundleOf b` directory files are flat and below `2^31` bytes. -/
theorem bundleFilesFlat_publicBundle (b : PreKeyBundleFields) :
    BundleFilesFlatRaw ((publicBundleOf b).files bundleDir) :=
  LibsignalBinary.Proofs.Cli.MainBridge2.bundleFilesFlat_publicBundle b

/-- Canonical `publicBundleOf b` directory files lie within `fileCapBytes` and parse back to
`publicBundleOf b`. -/
theorem publicBundleOf_withinCap_and_parse (b : PreKeyBundleFields) :
    BundleReadWithinCap (filesOf ((publicBundleOf b).files bundleDir)) bundleDir ∧
    parseBundleDir (filesOf ((publicBundleOf b).files bundleDir)) bundleDir =
      some (publicBundleOf b) :=
  LibsignalBinary.Proofs.Cli.MainBridge3.publicBundleOf_withinCap_and_parse b

end LibsignalBinary.UntrustedSpecs.Cli
