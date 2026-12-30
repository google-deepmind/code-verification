/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

import Lake
open Lake DSL
open System (FilePath)

/-!
# [DEPRECATED] Backward-Compatibility AArch64 Umbrella (`VerifiedLibraries/lakefile.lean`)

**Deprecated for new packages:** require `VerifiedLibraries/Arm64` (`verified-libraries-arm64`) or
`VerifiedLibraries/X86` (`verified-libraries-x86`) directly instead of the root
`«verified-libraries»` umbrella. This root umbrella is retained temporarily for downstream
compatibility while existing workspaces migrate to the per-ISA subpackages:
- `VerifiedLibraries/Core/` (`verified-libraries-core`, pure TOML, zero ISA deps)
- `VerifiedLibraries/Arm64/` (`verified-libraries-arm64`, public AArch64 runtime libraries)
- `VerifiedLibraries/X86/` (`verified-libraries-x86`, x86-64 runtime libraries, zero Arm64 deps)

This umbrella intentionally excludes x86-64 packages so existing AArch64 consumers no longer inherit
`x86` or `prooflib-x86`.
-/

package «verified-libraries» where
  version := v!"0.1.0"
  srcDir := ".."
  packagesDir := "../.lake/packages"

require «verified-libraries-core» from "Core"
require «verified-libraries-arm64» from "Arm64"

target rustExports _pkg : Array FilePath := Job.async do
  setTraceCaption "rustExports"
  for pkgName in #[`«verified-libraries-arm64»] do
    if let some subPkg := (← getWorkspace).findPackageByName? pkgName then
      if (subPkg.findTargetDecl? `rustExports).isSome then
        let _ ← (← (subPkg.target `rustExports).fetch).await
  return #[]
