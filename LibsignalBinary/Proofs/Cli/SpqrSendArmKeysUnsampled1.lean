/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib.Arm64 -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import

/-!
# `States::KeysUnsampled` Arm Budgets (`Cli.SpqrSendArmKeysUnsampled1`)

Heap and stack budget definitions for the `States::KeysUnsampled` arm of `spqr::send::<Coins>` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled1

open Arm64.Process (ProcessOutcome)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (CliSpqrSendBudgets)

/-- Physical-page heap budget consumed by the `States::KeysUnsampled` arm (`0x0178..0x0bfc`). -/
@[expose] def keysUnsampledArmPhys (B : CliSpqrSendBudgets) : Nat :=
  mallocPhysCost 64 + mallocPhysCost 1152 + mallocPhysCost 2400 +
    B.authMacHdrPhys + reallocPhysCost 128 + B.encodeBytesPhys 96 + B.nextChunkPhys

/-- Heap-slot budget consumed by the `States::KeysUnsampled` arm (`0x0178..0x0bfc`). -/
@[expose] def keysUnsampledArmSlots (B : CliSpqrSendBudgets) : Nat :=
  mallocSlotsCost 64 + mallocSlotsCost 1152 + mallocSlotsCost 2400 +
    B.authMacHdrSlots + reallocSlotsCost 128 + B.encodeBytesSlots 96 + B.nextChunkSlots

/-- Callee downward stack headroom required by the `States::KeysUnsampled` arm (`0x0178..0x0bfc`). -/
@[expose] def keysUnsampledArmStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets) : Nat :=
  Nat.max 80 (Nat.max B.mlkemFromSeedStack (Nat.max m.mallocStackNeed
    (Nat.max B.authMacHdrStack (Nat.max (96 + Nat.max 64 m.reallocStackNeed)
      (Nat.max B.encodeBytesStack (Nat.max B.nextChunkStack m.freeStackNeed))))))

end LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled1
