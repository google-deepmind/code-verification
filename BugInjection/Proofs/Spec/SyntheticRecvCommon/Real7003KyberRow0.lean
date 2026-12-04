/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberSplit -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.Real7003KyberLits -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Real7003KyberKey -- build-order: serialize heavy leaves (CI memory)
meta import LibsignalBinary.Proofs.Common.RflKernel

/-!
# Certified `compI7003` Kyber-1024 Row 0 Encryption (`compKyber7003E0`)
-/

namespace Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Real7003KyberRow0

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberSplit (checkKyberRowEnc)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Real7003KyberLits (
  compKyber7003ATLit compKyber7003Ct0 compKyber7003E0 compKyber7003HPkLit compKyber7003THatLit
)

public section
set_option autoImplicit false
set_option maxRecDepth 200000

theorem kyber7003_row0_enc_ok :
    checkKyberRowEnc compKyber7003ATLit compKyber7003THatLit compKyber7003HPkLit
      compKyber7003E0 compKyber7003Ct0 = true := by
  rfl_kernel

end

end Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Real7003KyberRow0
