/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvCommon.Real7003KyberLits -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Real7003KyberMat23 -- build-order: serialize heavy leaves (CI memory)
meta import LibsignalBinary.Proofs.Common.RflKernel

/-!
# Certified `compI7003` Kyber-1024 Key Literals (`tHat`, `sHat`, `H(pk)`)
-/

namespace Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Real7003KyberKey

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Real7003KyberLits (checkKyberKeyLits7003)

public section
set_option autoImplicit false
set_option maxRecDepth 200000

theorem kyber7003_key_lits_ok : checkKyberKeyLits7003 = true := by
  rfl_kernel

end

end Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Real7003KyberKey
