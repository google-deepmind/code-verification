/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.Frame.Checker
public import ProofLib.Arm64.ABI.Frame.IsaSound
public import ProofLib.Arm64.ABI.Frame.SepBridge
public import ProofLib.Arm64.ABI.Frame.EffectsBridge

/-!
# Certified ABI Frame & Stack-Bound Inference Umbrella (`ProofLib.Arm64.ABI.FrameCert`)

- **Layer / Role**: Untrusted AArch64 ISA-level metatheory (`ProofLib`, `Role::Proof`, `0` TCB).
- **Exports**:
  - `Spec`: `SavedReg`, `AbiRegMask`, `RegsMatchMask`, `instrWriteMask`, `FrameChunk`,
    `PrologueOp`, `EpilogueOp`, `EpiloguePlan`, `AbiFrameCert`, `checkAbiFrame{Bytes,Atom}`,
    `inferAbiFrame{Bytes,Atom}`, and Kildall CFG analyzer `CfgAbiCert` / `inferCfgAbiBytes` /
    `checkCfgAbiBytes`.
  - `IsaSound`: one-time ISA-level soundness theorems (`evalPureInstr?_of_isPcIndepPureNoSp`,
    `classifyPrologue_*_sound`, `classifyEpilogue_*_sound`, `checkCfgAbiBytes_reach_sound`).
  - `SepBridge`: `localFrameOwn`, `saveAreaInit`, `reaches_prologueSteps`,
    `reaches_epilogueSteps`, `reaches_frameExit`, `abiCallOk_of_frameCert`,
    `fnSpecAt_of_frameCert`.
  - `EffectsBridge`: public `prologueCtTrace`/`epilogueCtTrace`,
    `reachesEff_prologueSteps_ct`, `reachesEff_epilogueSteps_ct`,
    `reachesEff_of_frameCert_ct_bytes`, and `fnSpecEffAt_of_frameCert_ct`.
-/
