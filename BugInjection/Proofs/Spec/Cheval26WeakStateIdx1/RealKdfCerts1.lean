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

namespace Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealKdfCerts1

open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (aesCbcEncryptFast hmacSha256Fast)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (compKyberSs1 compKyberSs2)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealSpqrCerts
  (ck1Cert_s1 ck1Cert_s2 ck2Cert_s1 pt35Fast pt38Fast pt78Fast)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealX25519Certs
  (dh1Cert dh2_s1Cert dh2_s2Cert dh3_s1Cert dh3_s2Cert dhBobCert dhS1Cert dhS2Cert)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealKdfCertsData

attribute [local irreducible] Symbolic.BugInjection.hexBytes

private theorem hk1Cert_0 :
    hmacSha256Fast kdfZeroSaltBytes (kdfFf32Bytes ++ (dh1Cert ++ (dh2_s1Cert ++ (dh3_s1Cert ++ compKyberSs1)))) = hk1Cert.prk := by
  decide +kernel
private theorem hk1Cert_1 : hmacSha256Fast hk1Cert.prk (kdfPqxdhLabelBytes ++ [1#8]) = hk1Cert.rk := by
  decide +kernel
private theorem hk1Cert_2 : hmacSha256Fast hk1Cert.prk (hk1Cert.rk ++ (kdfPqxdhLabelBytes ++ [2#8])) = hk1Cert.ck := by
  decide +kernel
private theorem hk1Cert_3 : hmacSha256Fast hk1Cert.prk (hk1Cert.ck ++ (kdfPqxdhLabelBytes ++ [3#8])) = hk1Cert.pqr := by
  decide +kernel
theorem hk1Cert_ok : HkCertOk dh1Cert dh2_s1Cert dh3_s1Cert compKyberSs1 hk1Cert :=
  ⟨hk1Cert_0, hk1Cert_1, hk1Cert_2, hk1Cert_3⟩

private theorem chain1Cert_0 : hmacSha256Fast hk1Cert.rk dhS1Cert = chain1Cert.prk := by decide +kernel
private theorem chain1Cert_1 : hmacSha256Fast chain1Cert.prk (kdfWhisperRatchetBytes ++ [1#8]) = chain1Cert.b1 := by
  decide +kernel
private theorem chain1Cert_2 :
    hmacSha256Fast chain1Cert.prk (chain1Cert.b1 ++ (kdfWhisperRatchetBytes ++ [2#8])) = chain1Cert.b2 := by
  decide +kernel
theorem chain1Cert_ok : RkCertOk hk1Cert.rk dhS1Cert chain1Cert := ⟨chain1Cert_0, chain1Cert_1, chain1Cert_2⟩

private theorem step1Cert_0 : hmacSha256Fast chain1Cert.b2 [2#8] = step1Cert.c1 := by decide +kernel
private theorem step1Cert_1 : hmacSha256Fast chain1Cert.b2 [1#8] = step1Cert.c2 := by decide +kernel
theorem step1Cert_ok : CkCertOk chain1Cert.b2 step1Cert := ⟨step1Cert_0, step1Cert_1⟩

private theorem step2Cert_0 : hmacSha256Fast step1Cert.c1 [2#8] = step2Cert.c1 := by decide +kernel
private theorem step2Cert_1 : hmacSha256Fast step1Cert.c1 [1#8] = step2Cert.c2 := by decide +kernel
theorem step2Cert_ok : CkCertOk step1Cert.c1 step2Cert := ⟨step2Cert_0, step2Cert_1⟩

private theorem mk1Cert_0 : hmacSha256Fast ck1Cert_s1 step1Cert.c2 = mk1Cert.prk := by decide +kernel
private theorem mk1Cert_1 : hmacSha256Fast mk1Cert.prk (kdfWhisperMsgKeysBytes ++ [1#8]) = mk1Cert.ck := by
  decide +kernel
private theorem mk1Cert_2 :
    hmacSha256Fast mk1Cert.prk (mk1Cert.ck ++ (kdfWhisperMsgKeysBytes ++ [2#8])) = mk1Cert.macKey := by
  decide +kernel
private theorem mk1Cert_3 :
    hmacSha256Fast mk1Cert.prk (mk1Cert.macKey ++ (kdfWhisperMsgKeysBytes ++ [3#8])) = mk1Cert.iv := by
  decide +kernel
theorem mk1Cert_ok : MkCertOk ck1Cert_s1 step1Cert.c2 mk1Cert := ⟨mk1Cert_0, mk1Cert_1, mk1Cert_2, mk1Cert_3⟩

theorem sym1Cert_eq : aesCbcEncryptFast mk1Cert.ck mk1Cert.iv pt35Fast = sym1Cert := by
  decide +kernel

theorem mac1HmacCert_eq :
    hmacSha256Fast mk1Cert.macKey (serIkACert ++ (serIkBCert ++ innerWire37Cert)) = mac1HmacCert := by
  decide +kernel

private theorem mk2Cert_0 : hmacSha256Fast ck2Cert_s1 step2Cert.c2 = mk2Cert.prk := by decide +kernel
private theorem mk2Cert_1 : hmacSha256Fast mk2Cert.prk (kdfWhisperMsgKeysBytes ++ [1#8]) = mk2Cert.ck := by
  decide +kernel
private theorem mk2Cert_2 :
    hmacSha256Fast mk2Cert.prk (mk2Cert.ck ++ (kdfWhisperMsgKeysBytes ++ [2#8])) = mk2Cert.macKey := by
  decide +kernel
private theorem mk2Cert_3 :
    hmacSha256Fast mk2Cert.prk (mk2Cert.macKey ++ (kdfWhisperMsgKeysBytes ++ [3#8])) = mk2Cert.iv := by
  decide +kernel
theorem mk2Cert_ok : MkCertOk ck2Cert_s1 step2Cert.c2 mk2Cert := ⟨mk2Cert_0, mk2Cert_1, mk2Cert_2, mk2Cert_3⟩

theorem sym2Cert_eq : aesCbcEncryptFast mk2Cert.ck mk2Cert.iv pt38Fast = sym2Cert := by
  decide +kernel

theorem mac2HmacCert_eq :
    hmacSha256Fast mk2Cert.macKey (serIkACert ++ (serIkBCert ++ innerWire40Cert)) = mac2HmacCert := by
  decide +kernel

end Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealKdfCerts1
