/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealKdfCertsData
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealKdfCerts1
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealKdfCerts2
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealKdfCerts3

/-!
# Aggregated Pre-Certified Real HMAC-SHA-256 & AES-256-CBC Certificates for `Cheval26WeakStateIdx1`
-/

public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealKdfCerts

export Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealKdfCertsData
  (HkCert HkCertOk RkCert RkCertOk CkCert CkCertOk MkCert MkCertOk TrialCert TrialCertOk
   kdfZeroSaltBytes kdfFf32Bytes kdfPqxdhLabelBytes kdfWhisperRatchetBytes kdfWhisperMsgKeysBytes
   serIkACert serIkBCert innerWire37Cert innerWire40Cert innerWire80Cert
   hk1Cert chain1Cert step1Cert step2Cert mk1Cert sym1Cert mac1HmacCert
   mk2Cert sym2Cert mac2HmacCert trZ40Cert trS1_40Cert
   chainBobCert hk2Cert chain2Cert step5Cert mk5Cert sym5Cert mac5HmacCert
   chain81Cert step81Cert trZ81Cert trS1_81Cert trS2_81Cert trS5_81Cert)

export Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealKdfCerts1
  (hk1Cert_ok chain1Cert_ok step1Cert_ok step2Cert_ok mk1Cert_ok sym1Cert_eq mac1HmacCert_eq
   mk2Cert_ok sym2Cert_eq mac2HmacCert_eq)

export Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealKdfCerts2
  (trZ40Cert_ok trS1_40Cert_ok chainBobCert_ok hk2Cert_ok chain2Cert_ok step5Cert_ok
   mk5Cert_ok sym5Cert_eq mac5HmacCert_eq)

export Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealKdfCerts3
  (chain81Cert_ok step81Cert_ok trZ81Cert_ok trS1_81Cert_ok trS2_81Cert_ok trS5_81Cert_ok)

end Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealKdfCerts
