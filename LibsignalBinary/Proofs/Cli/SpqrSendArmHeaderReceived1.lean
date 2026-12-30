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
# `States::HeaderReceived` Heap & Stack Budgets (`Cli.SpqrSendArmHeaderReceived1`)

Defines the `HeaderReceived` arm heap and stack budgets (`headerReceivedStuckPhys`,
`headerReceivedStuckSlots`, `headerReceivedArmPhys`, `headerReceivedArmSlots`,
`headerReceivedArmStack`) shared by `SpqrSend`, `SpqrSend1a`, `SpqrSendVDecBase`,
`LinkBudgets`, and `MainDeps` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1

open Arm64.Process (ProcessOutcome)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (CliSpqrSendBudgets)

/-! ## 1. Arm Heap & Stack Budgets -/

/-- Heap physical cost up to `mlkemEncaps1Sym` entry (`0x0524..0x05d4`). -/
@[expose] def headerReceivedStuckPhys : Nat :=
  mallocPhysCost 2080 + mallocPhysCost 32

/-- Heap slot cost up to `mlkemEncaps1Sym` entry (`0x0524..0x05d4`). -/
@[expose] def headerReceivedStuckSlots : Nat :=
  mallocSlotsCost 2080 + mallocSlotsCost 32

/-- Physical-page heap budget consumed by the `States::HeaderReceived` arm (`0x0524..0x0944`). -/
@[expose] def headerReceivedArmPhys (B : CliSpqrSendBudgets) : Nat :=
  mallocPhysCost 2080 + mallocPhysCost 32 + mallocPhysCost 960 + mallocPhysCost 41 +
    B.hkdfToVecPhys + B.authUpdatePhys + mallocPhysCost 960 + B.encodeBytesPhys 960 + B.nextChunkPhys

/-- Heap-slot budget consumed by the `States::HeaderReceived` arm (`0x0524..0x0944`). -/
@[expose] def headerReceivedArmSlots (B : CliSpqrSendBudgets) : Nat :=
  mallocSlotsCost 2080 + mallocSlotsCost 32 + mallocSlotsCost 960 + mallocSlotsCost 41 +
    B.hkdfToVecSlots + B.authUpdateSlots + mallocSlotsCost 960 + B.encodeBytesSlots 960 + B.nextChunkSlots

/-- Callee downward stack headroom required by the `States::HeaderReceived` arm (`0x0524..0x0944`). -/
@[expose] def headerReceivedArmStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets) (callocStack : Nat) : Nat :=
  Nat.max 80 (Nat.max (Nat.max 48 callocStack) (Nat.max B.mlkemEncaps1Stack
    (Nat.max m.mallocStackNeed (Nat.max B.hkdfToVecStack
      (Nat.max B.authUpdateStack (Nat.max B.encodeBytesStack
        (Nat.max B.nextChunkStack m.freeStackNeed)))))))

end LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1
