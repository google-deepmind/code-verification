/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.VDec.Extract.GotBridge
public import ProofLib.Arm64.VDec.Extract.LiftMacro
public import ProofLib.Arm64.VDec.Extract.MProgAuto
public import ProofLib.Arm64.VDec.Extract.RWArray
public import ProofLib.Arm64.VDec.IR.Ergonomics
public import ProofLib.Arm64.VDec.High.Functional
public import ProofLib.Core.VDec.High.LoopCtx
public import ProofLib.Arm64.VDec.High.Norm
public import ProofLib.Arm64.VDec.High.StoreCoalesce
public import ProofLib.Arm64.VDec.Lift.FnCert
public import ProofLib.Arm64.VDec.Transfer.AutoEquiv
public import ProofLib.Arm64.VDec.Transfer.CallLoop
public import ProofLib.Arm64.VDec.Transfer.CrossOpt
public import ProofLib.Arm64.VDec.Transfer.Functionalize
public import ProofLib.Arm64.VDec.Transfer.MemIntrinsics
public meta import ProofLib.Arm64.VDec.Extract.LiftMacro
public meta import ProofLib.Arm64.VDec.Extract.MProgAuto
public meta import ProofLib.Arm64.VDec.IR.Ergonomics
public meta import ProofLib.Arm64.VDec.High.Norm
public meta import ProofLib.Arm64.VDec.High.StoreCoalesce
public meta import ProofLib.Arm64.VDec.Transfer.AutoEquiv
public meta import ProofLib.Arm64.VDec.Transfer.CrossOpt

/-!
# Verified Decompilation Umbrella (`ProofLib.VDec`)

- **Status**: **Deprecated VDec V1 umbrella** — prefer `ProofLib.Arm64.VDec.V2` (ARM64 production
  default) or `ProofLib.Arm64.V5` (forward-looking IR) for all new proofs.
- **Layer / Role**: Untrusted verified decompilation framework (`VDec` precompiled library,
  `libprooflib_ProofLib_VDec.so`).
- **Purpose**: Single plugin root for `ProofLib.VDec.*`, covering kernel-checked AArch64-to-LowIR
  lifting (`Lift`), shallow pure/state/monadic extraction (`Extract`), High-IR normalization and
  DWARF/language kits (`High`), and relational proof transfer (`Transfer`).
-/
