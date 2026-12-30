/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V5
public import ProofLib.Arm64.V5.Arm64Bridge
public import ProofLib.Arm64.V5.Arm64RawStep
public import ProofLib.Arm64.V5.Arm64CtBridge
public import ProofLib.Arm64.V5.CtLift
public import ProofLib.Arm64.V5.GoRepr
public import ProofLib.Arm64.V5.Arm64GoBridge
public import ProofLib.Arm64.V5.Functionalize
public import ProofLib.Arm64.V5.OriginLift

/-!
# AArch64 ProofLib V5 Umbrella (`ProofLib.Arm64.V5`)

Single root module for `ProofLibArm64V5` inside `ProofLib/Arm64`, re-exporting
`ProofLib.Core.V5` (`CorePureEval`, Tier 0 `MidProg` + `.traced` rules, Tier 1 `Mem2Reg` + `BufReaches`),
the AArch64 erased bridge (`ProofLib.Arm64.V5.Arm64Bridge`), raw steppers
(`ProofLib.Arm64.V5.Arm64RawStep`), the `.traced` constant-time bridge
(`ProofLib.Arm64.V5.Arm64CtBridge`), the Go `ABIInternal` representation & red-zone bridge
(`ProofLib.Arm64.V5.GoRepr`, `ProofLib.Arm64.V5.Arm64GoBridge`), ISA-level Certified Block &
Counted-Loop Functionalization (`ProofLib.Arm64.V5.Functionalize`), and SSA-level Certified
Read-Only & Write-Origin Lifting (`ProofLib.Arm64.V5.OriginLift`).

Concurrent V5 lowering (`ProofLib.Arm64.V5.Arm64Concurrent` / `ProofLib.Arm64.V5.Arm64ConcLower`)
is intentionally opt-in and not re-exported here so sequential V5 builds do not pull `MtWpUnified`.

See [`V5/COOKBOOK.md`](V5/COOKBOOK.md) for the tier selection guide, tactic reference, and
V1/V2/V4 `FnSpecAt`/`AbiCallOk` composition recipes.
-/
