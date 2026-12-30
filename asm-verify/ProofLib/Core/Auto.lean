/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Auto.Solvers.PureCtx
public import ProofLib.Core.Auto.Solvers.BvNat
public import ProofLib.Core.Auto.Solvers.ByteSlice
public import ProofLib.Core.Auto.Solvers.AutoPure
public import ProofLib.Core.Auto.SL.Rules
public import ProofLib.Core.Auto.SL.Hints
public import ProofLib.Core.Auto.SL.MemAbduct
public import ProofLib.Core.Auto.SL.Engine
public import ProofLib.Core.Auto.V5.Rules
public import ProofLib.Core.Auto.V5.Step
public meta import ProofLib.Core.Auto.Solvers.PureCtx
public meta import ProofLib.Core.Auto.Solvers.BvNat
public meta import ProofLib.Core.Auto.Solvers.ByteSlice
public meta import ProofLib.Core.Auto.Solvers.AutoPure
public meta import ProofLib.Core.Auto.SL.Hints
public meta import ProofLib.Core.Auto.SL.MemAbduct
public meta import ProofLib.Core.Auto.SL.Engine
public meta import ProofLib.Core.Auto.V5.Step

/-!
# Opt-In ISA-Agnostic Proof Automation (`ProofLib.Core.Auto`)

Umbrella module for `ProofLibCoreAuto`:
- **Solvers**: `bv_nat`, `v5_bv_norm`, `v5_bv_solve`, `byte_slice_norm`, `byte_slice_solve`,
  `auto_pure`, `auto_pure_fast`, `cond_bv_solve`, `@[auto_pure_simp]`.
- **Diaframe-style SL**: `sl_unpack`, `sl_frame`, `sl_auto`, `sl_auto!`, `sl_apply`, `sl_have`,
  `sl_pack`, `@[sl_unfold]`, `@[sl_unfold_lhs]`, `@[sl_unfold_rhs]`, `@[sl_split]`, `@[sl_merge]`,
  `@[sl_pers]`, `@[sl_call_unfold]`.
- **Native-IPM V5**: `v5_call!`, `v5_tailcall!`, `v5_branch`, `v5_branch_true`, `v5_branch_false`,
  `v5_steps`, `v5_steps_block`, `v5_auto`, `v5_jump!`.
-/
