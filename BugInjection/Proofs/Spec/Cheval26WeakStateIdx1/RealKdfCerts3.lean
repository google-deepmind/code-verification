/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealKdfCertsData

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealKdfCerts3

open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (aesCbcEncryptFast hmacSha256Fast)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (compKyberSs1 compKyberSs2)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealSpqrCerts
  (ck1Cert_s1 ck1Cert_s2 ck2Cert_s1 pt35Fast pt38Fast pt78Fast)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealX25519Certs
  (dh1Cert dh2_s1Cert dh2_s2Cert dh3_s1Cert dh3_s2Cert dhBobCert dhS1Cert dhS2Cert)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealKdfCertsData

attribute [local irreducible] Symbolic.BugInjection.hexBytes

private theorem chain81Cert_0 : hmacSha256Fast hk2Cert.rk dhS1Cert = chain81Cert.prk := by decide +kernel
private theorem chain81Cert_1 : hmacSha256Fast chain81Cert.prk (kdfWhisperRatchetBytes ++ [1#8]) = chain81Cert.b1 := by
  decide +kernel
private theorem chain81Cert_2 :
    hmacSha256Fast chain81Cert.prk (chain81Cert.b1 ++ (kdfWhisperRatchetBytes ++ [2#8])) = chain81Cert.b2 := by
  decide +kernel
theorem chain81Cert_ok : RkCertOk hk2Cert.rk dhS1Cert chain81Cert := ⟨chain81Cert_0, chain81Cert_1, chain81Cert_2⟩

private theorem step81Cert_0 : hmacSha256Fast chain81Cert.b2 [2#8] = step81Cert.c1 := by decide +kernel
private theorem step81Cert_1 : hmacSha256Fast chain81Cert.b2 [1#8] = step81Cert.c2 := by decide +kernel
theorem step81Cert_ok : CkCertOk chain81Cert.b2 step81Cert := ⟨step81Cert_0, step81Cert_1⟩

private theorem trZ81Cert_0 : hmacSha256Fast kdfZeroSaltBytes step81Cert.c2 = trZ81Cert.keys.prk := by decide +kernel
private theorem trZ81Cert_1 : hmacSha256Fast trZ81Cert.keys.prk (kdfWhisperMsgKeysBytes ++ [1#8]) = trZ81Cert.keys.ck := by
  decide +kernel
private theorem trZ81Cert_2 :
    hmacSha256Fast trZ81Cert.keys.prk (trZ81Cert.keys.ck ++ (kdfWhisperMsgKeysBytes ++ [2#8])) = trZ81Cert.keys.macKey := by
  decide +kernel
private theorem trZ81Cert_3 :
    hmacSha256Fast trZ81Cert.keys.prk (trZ81Cert.keys.macKey ++ (kdfWhisperMsgKeysBytes ++ [3#8])) = trZ81Cert.keys.iv := by
  decide +kernel
private theorem trZ81Cert_4 :
    hmacSha256Fast trZ81Cert.keys.macKey (serIkACert ++ (serIkBCert ++ innerWire37Cert)) = trZ81Cert.hmac := by
  decide +kernel
theorem trZ81Cert_ok : TrialCertOk kdfZeroSaltBytes step81Cert.c2 serIkACert serIkBCert innerWire37Cert trZ81Cert :=
  ⟨⟨trZ81Cert_0, trZ81Cert_1, trZ81Cert_2, trZ81Cert_3⟩, trZ81Cert_4⟩

private theorem trS1_81Cert_0 : hmacSha256Fast ck1Cert_s1 step81Cert.c2 = trS1_81Cert.keys.prk := by decide +kernel
private theorem trS1_81Cert_1 : hmacSha256Fast trS1_81Cert.keys.prk (kdfWhisperMsgKeysBytes ++ [1#8]) = trS1_81Cert.keys.ck := by
  decide +kernel
private theorem trS1_81Cert_2 :
    hmacSha256Fast trS1_81Cert.keys.prk (trS1_81Cert.keys.ck ++ (kdfWhisperMsgKeysBytes ++ [2#8])) = trS1_81Cert.keys.macKey := by
  decide +kernel
private theorem trS1_81Cert_3 :
    hmacSha256Fast trS1_81Cert.keys.prk (trS1_81Cert.keys.macKey ++ (kdfWhisperMsgKeysBytes ++ [3#8])) = trS1_81Cert.keys.iv := by
  decide +kernel
private theorem trS1_81Cert_4 :
    hmacSha256Fast trS1_81Cert.keys.macKey (serIkACert ++ (serIkBCert ++ innerWire37Cert)) = trS1_81Cert.hmac := by
  decide +kernel
theorem trS1_81Cert_ok : TrialCertOk ck1Cert_s1 step81Cert.c2 serIkACert serIkBCert innerWire37Cert trS1_81Cert :=
  ⟨⟨trS1_81Cert_0, trS1_81Cert_1, trS1_81Cert_2, trS1_81Cert_3⟩, trS1_81Cert_4⟩

private theorem trS2_81Cert_0 : hmacSha256Fast ck2Cert_s1 step81Cert.c2 = trS2_81Cert.keys.prk := by decide +kernel
private theorem trS2_81Cert_1 : hmacSha256Fast trS2_81Cert.keys.prk (kdfWhisperMsgKeysBytes ++ [1#8]) = trS2_81Cert.keys.ck := by
  decide +kernel
private theorem trS2_81Cert_2 :
    hmacSha256Fast trS2_81Cert.keys.prk (trS2_81Cert.keys.ck ++ (kdfWhisperMsgKeysBytes ++ [2#8])) = trS2_81Cert.keys.macKey := by
  decide +kernel
private theorem trS2_81Cert_3 :
    hmacSha256Fast trS2_81Cert.keys.prk (trS2_81Cert.keys.macKey ++ (kdfWhisperMsgKeysBytes ++ [3#8])) = trS2_81Cert.keys.iv := by
  decide +kernel
private theorem trS2_81Cert_4 :
    hmacSha256Fast trS2_81Cert.keys.macKey (serIkACert ++ (serIkBCert ++ innerWire37Cert)) = trS2_81Cert.hmac := by
  decide +kernel
theorem trS2_81Cert_ok : TrialCertOk ck2Cert_s1 step81Cert.c2 serIkACert serIkBCert innerWire37Cert trS2_81Cert :=
  ⟨⟨trS2_81Cert_0, trS2_81Cert_1, trS2_81Cert_2, trS2_81Cert_3⟩, trS2_81Cert_4⟩

private theorem trS5_81Cert_0 : hmacSha256Fast ck1Cert_s2 step81Cert.c2 = trS5_81Cert.keys.prk := by decide +kernel
private theorem trS5_81Cert_1 : hmacSha256Fast trS5_81Cert.keys.prk (kdfWhisperMsgKeysBytes ++ [1#8]) = trS5_81Cert.keys.ck := by
  decide +kernel
private theorem trS5_81Cert_2 :
    hmacSha256Fast trS5_81Cert.keys.prk (trS5_81Cert.keys.ck ++ (kdfWhisperMsgKeysBytes ++ [2#8])) = trS5_81Cert.keys.macKey := by
  decide +kernel
private theorem trS5_81Cert_3 :
    hmacSha256Fast trS5_81Cert.keys.prk (trS5_81Cert.keys.macKey ++ (kdfWhisperMsgKeysBytes ++ [3#8])) = trS5_81Cert.keys.iv := by
  decide +kernel
private theorem trS5_81Cert_4 :
    hmacSha256Fast trS5_81Cert.keys.macKey (serIkACert ++ (serIkBCert ++ innerWire37Cert)) = trS5_81Cert.hmac := by
  decide +kernel
theorem trS5_81Cert_ok : TrialCertOk ck1Cert_s2 step81Cert.c2 serIkACert serIkBCert innerWire37Cert trS5_81Cert :=
  ⟨⟨trS5_81Cert_0, trS5_81Cert_1, trS5_81Cert_2, trS5_81Cert_3⟩, trS5_81Cert_4⟩

end Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealKdfCerts3
