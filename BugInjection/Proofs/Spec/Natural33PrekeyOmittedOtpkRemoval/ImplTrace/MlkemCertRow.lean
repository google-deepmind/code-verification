/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkemDefs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Natural33PrekeyOmittedOtpkRemoval.ImplTrace.MlkemCertLits -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.Natural33PrekeyOmittedOtpkRemoval.ImplTrace.MlkemCertMatB -- build-order: serialize heavy leaves (CI memory)
meta import LibsignalBinary.Proofs.Common.RflKernel

/-!
# Certified `keepOpkMlkem768FromSeed` Row 1 (`koMlkemSeed1`)
-/

namespace Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.ImplTrace.MlkemCertRow

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemDefs (checkMlkemRowGivenMat)
open Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.ImplTrace.MlkemCertLits (
  koMlkemDk1 koMlkemMat1Lit koMlkemRho1Lit koMlkemSeed1
)

public section
set_option autoImplicit false
set_option maxRecDepth 200000

theorem ko_mlkem_row1_ok :
    checkMlkemRowGivenMat koMlkemMat1Lit koMlkemRho1Lit koMlkemSeed1 koMlkemDk1 = true := by
  rfl_kernel

end

end Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.ImplTrace.MlkemCertRow
