/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertData

/-!
# Kernel Certificates B1: Trial Group Message Keys & MACs (`36`, `45`, `60`, `66`, `72`)
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay

open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (hmacSha256Fast)

theorem cert_tg36_prk : hmacSha256Fast (dagBytes 21) (lit_seed1) = lit_tg36_prk := by decide +kernel
theorem cert_tg36_ck : hmacSha256Fast lit_tg36_prk (wmkLblFast ++ [0x01#8]) = lit_tg36_ck := by decide +kernel
theorem cert_tg36_mk : hmacSha256Fast lit_tg36_prk (lit_tg36_ck ++ (wmkLblFast ++ [0x02#8])) = lit_tg36_mk := by decide +kernel
theorem cert_tg36_iv : hmacSha256Fast lit_tg36_prk (lit_tg36_mk ++ (wmkLblFast ++ [0x03#8])) = lit_tg36_iv := by decide +kernel
theorem cert_tg36_fmac : hmacSha256Fast lit_tg36_mk ((([0x05#8] : List (BitVec 8)) ++ lit_ikAPk) ++ ((([0x05#8] : List (BitVec 8)) ++ lit_ikBPk) ++ (dagBytes 106))) = lit_tg36_fmac := by decide +kernel

theorem cert_tg45_prk : hmacSha256Fast (dagBytes 23) (lit_seed2) = lit_tg45_prk := by decide +kernel
theorem cert_tg45_ck : hmacSha256Fast lit_tg45_prk (wmkLblFast ++ [0x01#8]) = lit_tg45_ck := by decide +kernel
theorem cert_tg45_mk : hmacSha256Fast lit_tg45_prk (lit_tg45_ck ++ (wmkLblFast ++ [0x02#8])) = lit_tg45_mk := by decide +kernel
theorem cert_tg45_iv : hmacSha256Fast lit_tg45_prk (lit_tg45_mk ++ (wmkLblFast ++ [0x03#8])) = lit_tg45_iv := by decide +kernel
theorem cert_tg45_fmac : hmacSha256Fast lit_tg45_mk ((([0x05#8] : List (BitVec 8)) ++ lit_ikAPk) ++ ((([0x05#8] : List (BitVec 8)) ++ lit_ikBPk) ++ (dagBytes 121))) = lit_tg45_fmac := by decide +kernel

theorem cert_tg60_prk : hmacSha256Fast (List.replicate 32 0x00#8) (lit_seed2) = lit_tg60_prk := by decide +kernel
theorem cert_tg60_ck : hmacSha256Fast lit_tg60_prk (wmkLblFast ++ [0x01#8]) = lit_tg60_ck := by decide +kernel
theorem cert_tg60_mk : hmacSha256Fast lit_tg60_prk (lit_tg60_ck ++ (wmkLblFast ++ [0x02#8])) = lit_tg60_mk := by decide +kernel
theorem cert_tg60_iv : hmacSha256Fast lit_tg60_prk (lit_tg60_mk ++ (wmkLblFast ++ [0x03#8])) = lit_tg60_iv := by decide +kernel
theorem cert_tg60_fmac : hmacSha256Fast lit_tg60_mk ((([0x05#8] : List (BitVec 8)) ++ lit_ikAPk) ++ ((([0x05#8] : List (BitVec 8)) ++ lit_ikBPk) ++ (dagBytes 121))) = lit_tg60_fmac := by decide +kernel

theorem cert_tg66_prk : hmacSha256Fast (dagBytes 21) (lit_seed2) = lit_tg66_prk := by decide +kernel
theorem cert_tg66_ck : hmacSha256Fast lit_tg66_prk (wmkLblFast ++ [0x01#8]) = lit_tg66_ck := by decide +kernel
theorem cert_tg66_mk : hmacSha256Fast lit_tg66_prk (lit_tg66_ck ++ (wmkLblFast ++ [0x02#8])) = lit_tg66_mk := by decide +kernel
theorem cert_tg66_iv : hmacSha256Fast lit_tg66_prk (lit_tg66_mk ++ (wmkLblFast ++ [0x03#8])) = lit_tg66_iv := by decide +kernel
theorem cert_tg66_fmac : hmacSha256Fast lit_tg66_mk ((([0x05#8] : List (BitVec 8)) ++ lit_ikAPk) ++ ((([0x05#8] : List (BitVec 8)) ++ lit_ikBPk) ++ (dagBytes 121))) = lit_tg66_fmac := by decide +kernel

theorem cert_tg72_prk : hmacSha256Fast (List.replicate 32 0x00#8) (lit_selfASeed) = lit_tg72_prk := by decide +kernel
theorem cert_tg72_ck : hmacSha256Fast lit_tg72_prk (wmkLblFast ++ [0x01#8]) = lit_tg72_ck := by decide +kernel
theorem cert_tg72_mk : hmacSha256Fast lit_tg72_prk (lit_tg72_ck ++ (wmkLblFast ++ [0x02#8])) = lit_tg72_mk := by decide +kernel
theorem cert_tg72_iv : hmacSha256Fast lit_tg72_prk (lit_tg72_mk ++ (wmkLblFast ++ [0x03#8])) = lit_tg72_iv := by decide +kernel
theorem cert_tg72_fmac : hmacSha256Fast lit_tg72_mk ((([0x05#8] : List (BitVec 8)) ++ lit_ikBPk) ++ ((([0x05#8] : List (BitVec 8)) ++ lit_ikAPk) ++ (dagBytes 106))) = lit_tg72_fmac := by decide +kernel

end Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
