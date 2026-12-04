/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberDefs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Natural33PrekeyOmittedOtpkRemoval.ImplTrace.MlkemCertLits -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel

/-!
# Certified Rows 0 and 1 of `koMlkemSeed1` Matrix `A`
-/

namespace Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.ImplTrace.MlkemCertMatA

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (arrayGetDFast)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs (checkMatrixRowFast)
open Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.ImplTrace.MlkemCertLits (
  koMlkemMat1Lit koMlkemRho1Lit
)

public section
set_option autoImplicit false
set_option maxRecDepth 200000

theorem ko_mlkem_mat1_01_ok :
    (checkMatrixRowFast 3 0 koMlkemRho1Lit true (arrayGetDFast koMlkemMat1Lit 0 (Array.mk [])) &&
     checkMatrixRowFast 3 1 koMlkemRho1Lit true (arrayGetDFast koMlkemMat1Lit 1 (Array.mk []))) = true := by
  rfl_kernel

end

end Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.ImplTrace.MlkemCertMatA
