/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertData

/-!
# Kernel Certificates B2: Trial Group Message Keys & MACs (`78`, `84`, `90`, `96` + `saltB2A1`)
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay

open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (hmacSha256Fast)

theorem cert_tg78_prk : hmacSha256Fast (dagBytes 21) (lit_selfASeed) = lit_tg78_prk := by decide +kernel
theorem cert_tg78_ck : hmacSha256Fast lit_tg78_prk (wmkLblFast ++ [0x01#8]) = lit_tg78_ck := by decide +kernel
theorem cert_tg78_mk : hmacSha256Fast lit_tg78_prk (lit_tg78_ck ++ (wmkLblFast ++ [0x02#8])) = lit_tg78_mk := by decide +kernel
theorem cert_tg78_iv : hmacSha256Fast lit_tg78_prk (lit_tg78_mk ++ (wmkLblFast ++ [0x03#8])) = lit_tg78_iv := by decide +kernel
theorem cert_tg78_fmac : hmacSha256Fast lit_tg78_mk ((([0x05#8] : List (BitVec 8)) ++ lit_ikBPk) ++ ((([0x05#8] : List (BitVec 8)) ++ lit_ikAPk) ++ (dagBytes 106))) = lit_tg78_fmac := by decide +kernel

theorem cert_tg84_prk : hmacSha256Fast (dagBytes 23) (lit_selfASeed) = lit_tg84_prk := by decide +kernel
theorem cert_tg84_ck : hmacSha256Fast lit_tg84_prk (wmkLblFast ++ [0x01#8]) = lit_tg84_ck := by decide +kernel
theorem cert_tg84_mk : hmacSha256Fast lit_tg84_prk (lit_tg84_ck ++ (wmkLblFast ++ [0x02#8])) = lit_tg84_mk := by decide +kernel
theorem cert_tg84_iv : hmacSha256Fast lit_tg84_prk (lit_tg84_mk ++ (wmkLblFast ++ [0x03#8])) = lit_tg84_iv := by decide +kernel
theorem cert_tg84_fmac : hmacSha256Fast lit_tg84_mk ((([0x05#8] : List (BitVec 8)) ++ lit_ikBPk) ++ ((([0x05#8] : List (BitVec 8)) ++ lit_ikAPk) ++ (dagBytes 106))) = lit_tg84_fmac := by decide +kernel

theorem cert_tg90_prk : hmacSha256Fast (List.replicate 32 0x00#8) (lit_seed1) = lit_tg90_prk := by decide +kernel
theorem cert_tg90_ck : hmacSha256Fast lit_tg90_prk (wmkLblFast ++ [0x01#8]) = lit_tg90_ck := by decide +kernel
theorem cert_tg90_mk : hmacSha256Fast lit_tg90_prk (lit_tg90_ck ++ (wmkLblFast ++ [0x02#8])) = lit_tg90_mk := by decide +kernel
theorem cert_tg90_iv : hmacSha256Fast lit_tg90_prk (lit_tg90_mk ++ (wmkLblFast ++ [0x03#8])) = lit_tg90_iv := by decide +kernel
theorem cert_tg90_fmac : hmacSha256Fast lit_tg90_mk ((([0x05#8] : List (BitVec 8)) ++ lit_ikAPk) ++ ((([0x05#8] : List (BitVec 8)) ++ lit_ikBPk) ++ (dagBytes 106))) = lit_tg90_fmac := by decide +kernel

theorem cert_tg96_prk : hmacSha256Fast (dagBytes 23) (lit_seed1) = lit_tg96_prk := by decide +kernel
theorem cert_tg96_ck : hmacSha256Fast lit_tg96_prk (wmkLblFast ++ [0x01#8]) = lit_tg96_ck := by decide +kernel
theorem cert_tg96_mk : hmacSha256Fast lit_tg96_prk (lit_tg96_ck ++ (wmkLblFast ++ [0x02#8])) = lit_tg96_mk := by decide +kernel
theorem cert_tg96_iv : hmacSha256Fast lit_tg96_prk (lit_tg96_mk ++ (wmkLblFast ++ [0x03#8])) = lit_tg96_iv := by decide +kernel
theorem cert_tg96_fmac : hmacSha256Fast lit_tg96_mk ((([0x05#8] : List (BitVec 8)) ++ lit_ikAPk) ++ ((([0x05#8] : List (BitVec 8)) ++ lit_ikBPk) ++ (dagBytes 106))) = lit_tg96_fmac := by decide +kernel

theorem cert_mac_ne_saltB2A1 :
    computeTrMacFast' lit_saltB2A1 lit_selfASeed (dagBytes 31) (dagBytes 28) (dagBytes 106) ≠
      dagBytes 110 := by decide +kernel

end Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
