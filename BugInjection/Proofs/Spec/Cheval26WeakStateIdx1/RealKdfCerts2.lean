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

namespace Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealKdfCerts2

open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (aesCbcEncryptFast hmacSha256Fast)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (compKyberSs1 compKyberSs2)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealSpqrCerts
  (ck1Cert_s1 ck1Cert_s2 ck2Cert_s1 pt35Fast pt38Fast pt78Fast)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealX25519Certs
  (dh1Cert dh2_s1Cert dh2_s2Cert dh3_s1Cert dh3_s2Cert dhBobCert dhS1Cert dhS2Cert)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealKdfCertsData

attribute [local irreducible] Symbolic.BugInjection.hexBytes

private theorem trZ40Cert_0 : hmacSha256Fast kdfZeroSaltBytes step2Cert.c2 = trZ40Cert.keys.prk := by decide +kernel
private theorem trZ40Cert_1 : hmacSha256Fast trZ40Cert.keys.prk (kdfWhisperMsgKeysBytes ++ [1#8]) = trZ40Cert.keys.ck := by
  decide +kernel
private theorem trZ40Cert_2 :
    hmacSha256Fast trZ40Cert.keys.prk (trZ40Cert.keys.ck ++ (kdfWhisperMsgKeysBytes ++ [2#8])) = trZ40Cert.keys.macKey := by
  decide +kernel
private theorem trZ40Cert_3 :
    hmacSha256Fast trZ40Cert.keys.prk (trZ40Cert.keys.macKey ++ (kdfWhisperMsgKeysBytes ++ [3#8])) = trZ40Cert.keys.iv := by
  decide +kernel
private theorem trZ40Cert_4 :
    hmacSha256Fast trZ40Cert.keys.macKey (serIkACert ++ (serIkBCert ++ innerWire40Cert)) = trZ40Cert.hmac := by
  decide +kernel
theorem trZ40Cert_ok : TrialCertOk kdfZeroSaltBytes step2Cert.c2 serIkACert serIkBCert innerWire40Cert trZ40Cert :=
  ⟨⟨trZ40Cert_0, trZ40Cert_1, trZ40Cert_2, trZ40Cert_3⟩, trZ40Cert_4⟩

private theorem trS1_40Cert_0 : hmacSha256Fast ck1Cert_s1 step2Cert.c2 = trS1_40Cert.keys.prk := by decide +kernel
private theorem trS1_40Cert_1 : hmacSha256Fast trS1_40Cert.keys.prk (kdfWhisperMsgKeysBytes ++ [1#8]) = trS1_40Cert.keys.ck := by
  decide +kernel
private theorem trS1_40Cert_2 :
    hmacSha256Fast trS1_40Cert.keys.prk (trS1_40Cert.keys.ck ++ (kdfWhisperMsgKeysBytes ++ [2#8])) = trS1_40Cert.keys.macKey := by
  decide +kernel
private theorem trS1_40Cert_3 :
    hmacSha256Fast trS1_40Cert.keys.prk (trS1_40Cert.keys.macKey ++ (kdfWhisperMsgKeysBytes ++ [3#8])) = trS1_40Cert.keys.iv := by
  decide +kernel
private theorem trS1_40Cert_4 :
    hmacSha256Fast trS1_40Cert.keys.macKey (serIkACert ++ (serIkBCert ++ innerWire40Cert)) = trS1_40Cert.hmac := by
  decide +kernel
theorem trS1_40Cert_ok : TrialCertOk ck1Cert_s1 step2Cert.c2 serIkACert serIkBCert innerWire40Cert trS1_40Cert :=
  ⟨⟨trS1_40Cert_0, trS1_40Cert_1, trS1_40Cert_2, trS1_40Cert_3⟩, trS1_40Cert_4⟩

private theorem chainBobCert_0 : hmacSha256Fast chain1Cert.b1 dhBobCert = chainBobCert.prk := by decide +kernel
private theorem chainBobCert_1 : hmacSha256Fast chainBobCert.prk (kdfWhisperRatchetBytes ++ [1#8]) = chainBobCert.b1 := by
  decide +kernel
private theorem chainBobCert_2 :
    hmacSha256Fast chainBobCert.prk (chainBobCert.b1 ++ (kdfWhisperRatchetBytes ++ [2#8])) = chainBobCert.b2 := by
  decide +kernel
theorem chainBobCert_ok : RkCertOk chain1Cert.b1 dhBobCert chainBobCert := ⟨chainBobCert_0, chainBobCert_1, chainBobCert_2⟩

private theorem hk2Cert_0 :
    hmacSha256Fast kdfZeroSaltBytes (kdfFf32Bytes ++ (dh1Cert ++ (dh2_s2Cert ++ (dh3_s2Cert ++ compKyberSs2)))) = hk2Cert.prk := by
  decide +kernel
private theorem hk2Cert_1 : hmacSha256Fast hk2Cert.prk (kdfPqxdhLabelBytes ++ [1#8]) = hk2Cert.rk := by
  decide +kernel
private theorem hk2Cert_2 : hmacSha256Fast hk2Cert.prk (hk2Cert.rk ++ (kdfPqxdhLabelBytes ++ [2#8])) = hk2Cert.ck := by
  decide +kernel
private theorem hk2Cert_3 : hmacSha256Fast hk2Cert.prk (hk2Cert.ck ++ (kdfPqxdhLabelBytes ++ [3#8])) = hk2Cert.pqr := by
  decide +kernel
theorem hk2Cert_ok : HkCertOk dh1Cert dh2_s2Cert dh3_s2Cert compKyberSs2 hk2Cert :=
  ⟨hk2Cert_0, hk2Cert_1, hk2Cert_2, hk2Cert_3⟩

private theorem chain2Cert_0 : hmacSha256Fast hk2Cert.rk dhS2Cert = chain2Cert.prk := by decide +kernel
private theorem chain2Cert_1 : hmacSha256Fast chain2Cert.prk (kdfWhisperRatchetBytes ++ [1#8]) = chain2Cert.b1 := by
  decide +kernel
private theorem chain2Cert_2 :
    hmacSha256Fast chain2Cert.prk (chain2Cert.b1 ++ (kdfWhisperRatchetBytes ++ [2#8])) = chain2Cert.b2 := by
  decide +kernel
theorem chain2Cert_ok : RkCertOk hk2Cert.rk dhS2Cert chain2Cert := ⟨chain2Cert_0, chain2Cert_1, chain2Cert_2⟩

private theorem step5Cert_0 : hmacSha256Fast chain2Cert.b2 [2#8] = step5Cert.c1 := by decide +kernel
private theorem step5Cert_1 : hmacSha256Fast chain2Cert.b2 [1#8] = step5Cert.c2 := by decide +kernel
theorem step5Cert_ok : CkCertOk chain2Cert.b2 step5Cert := ⟨step5Cert_0, step5Cert_1⟩

private theorem mk5Cert_0 : hmacSha256Fast ck1Cert_s2 step5Cert.c2 = mk5Cert.prk := by decide +kernel
private theorem mk5Cert_1 : hmacSha256Fast mk5Cert.prk (kdfWhisperMsgKeysBytes ++ [1#8]) = mk5Cert.ck := by
  decide +kernel
private theorem mk5Cert_2 :
    hmacSha256Fast mk5Cert.prk (mk5Cert.ck ++ (kdfWhisperMsgKeysBytes ++ [2#8])) = mk5Cert.macKey := by
  decide +kernel
private theorem mk5Cert_3 :
    hmacSha256Fast mk5Cert.prk (mk5Cert.macKey ++ (kdfWhisperMsgKeysBytes ++ [3#8])) = mk5Cert.iv := by
  decide +kernel
theorem mk5Cert_ok : MkCertOk ck1Cert_s2 step5Cert.c2 mk5Cert := ⟨mk5Cert_0, mk5Cert_1, mk5Cert_2, mk5Cert_3⟩

theorem sym5Cert_eq : aesCbcEncryptFast mk5Cert.ck mk5Cert.iv pt78Fast = sym5Cert := by
  decide +kernel

theorem mac5HmacCert_eq :
    hmacSha256Fast mk5Cert.macKey (serIkACert ++ (serIkBCert ++ innerWire80Cert)) = mac5HmacCert := by
  decide +kernel

end Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealKdfCerts2
