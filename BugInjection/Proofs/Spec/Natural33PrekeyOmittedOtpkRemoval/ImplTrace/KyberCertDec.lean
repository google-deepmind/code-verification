/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberSplit -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Natural33PrekeyOmittedOtpkRemoval.ImplTrace.KyberCertEnc -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel

/-!
# Certified `keepOpkHooks0` Kyber-1024 Row 1 Decryption & Shared Secret (`koKyberE1`)

Serializes after `KyberCertEnc` to keep concurrent CI memory bounded and certifies
`checkKyberRowDec` for `koKyberE1`/`koKyberCt1`/`koKyberSs1` via `rfl_kernel`.
-/

namespace Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.ImplTrace.KyberCertDec

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (
  compKyberHPkLit compKyberSHatLit
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberSplit (checkKyberRowDec)
open Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.ImplTrace.KyberCertEnc (
  koKyberCt1 koKyberE1 koKyberSs1
)

public section
set_option autoImplicit false
set_option maxRecDepth 200000

theorem ko_kyber_row1_dec_ok :
    checkKyberRowDec compKyberSHatLit compKyberHPkLit
      koKyberE1 koKyberCt1 koKyberSs1 = true := by
  rfl_kernel

end

end Symbolic.BugInjection.Proofs.Natural33PrekeyOmittedOtpkRemoval.ImplTrace.KyberCertDec
