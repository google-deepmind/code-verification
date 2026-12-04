/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.DH.X25519
public import Symbolic.Specifications.Refinement.Concretization
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealX25519
meta import LibsignalBinary.Proofs.Common.RflKernel

/-!
# Certified RFC 7748 X25519 DH Shard `RealX25519Dh1` for `EvictedChainSkippedKeyCli`

Certifies 6 unordered (12 ordered) DH pairs
(0 cached via `CompHooks0RealX25519.x25519DhFast`, 6 uncached =
12 single-ladder `rfl_kernel` proofs) without importing `DefsI0`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealX25519Dh1

open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoGames.RFC7748 (x25519)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (leBytes)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealX25519 (
  x25519Fast x25519Fast_eq
)

public section
set_option autoImplicit false

private theorem dh_of_fast {s p out : HwBytes}
    (h : (x25519Fast s p == out) = true) :
    x25519 s p = out :=
  (x25519Fast_eq s p).symm.trans (beq_iff_eq.mp h)

private theorem dh_9_10_cert :
    (x25519Fast (leBytes 32 0x7ab96faeb8bb35f4df5632246358c5e535a3cd3e82f2d20485fd23477fd7a348)
      (leBytes 32 0x18afcd3b2c45a6e31513c147125cebd8d36c51224a16162a08e1133ddb4adde7) ==
      leBytes 32 0x696a7eac3b5a47a4be92146ef5f0d9e47eb4b687b13780d6036e5a276378d071) = true := by
  rfl_kernel

theorem dh_9_10 :
    x25519 (leBytes 32 0x7ab96faeb8bb35f4df5632246358c5e535a3cd3e82f2d20485fd23477fd7a348)
      (leBytes 32 0x18afcd3b2c45a6e31513c147125cebd8d36c51224a16162a08e1133ddb4adde7) =
    leBytes 32 0x696a7eac3b5a47a4be92146ef5f0d9e47eb4b687b13780d6036e5a276378d071 :=
  dh_of_fast dh_9_10_cert

private theorem dh_10_9_cert :
    (x25519Fast (leBytes 32 0x44fee0c5fe38fe45d19634e04d985437210dddca13203719935c91bf9f1e4698)
      (leBytes 32 0x7c0e10b00809707b115a4c64e94f790efbe4807883c50d7ef7e577808154bbea) ==
      leBytes 32 0x696a7eac3b5a47a4be92146ef5f0d9e47eb4b687b13780d6036e5a276378d071) = true := by
  rfl_kernel

theorem dh_10_9 :
    x25519 (leBytes 32 0x44fee0c5fe38fe45d19634e04d985437210dddca13203719935c91bf9f1e4698)
      (leBytes 32 0x7c0e10b00809707b115a4c64e94f790efbe4807883c50d7ef7e577808154bbea) =
    leBytes 32 0x696a7eac3b5a47a4be92146ef5f0d9e47eb4b687b13780d6036e5a276378d071 :=
  dh_of_fast dh_10_9_cert

private theorem dh_10_11_cert :
    (x25519Fast (leBytes 32 0x44fee0c5fe38fe45d19634e04d985437210dddca13203719935c91bf9f1e4698)
      (leBytes 32 0x749b1fbb508f1add1ef2300ed875e28b197eed8a81275c1e88eaf963c2e6c0ae) ==
      leBytes 32 0x7180fd6dc0c33559ce6a7316793f5db8e095857a94efcf7e58bb293e90e650c3) = true := by
  rfl_kernel

theorem dh_10_11 :
    x25519 (leBytes 32 0x44fee0c5fe38fe45d19634e04d985437210dddca13203719935c91bf9f1e4698)
      (leBytes 32 0x749b1fbb508f1add1ef2300ed875e28b197eed8a81275c1e88eaf963c2e6c0ae) =
    leBytes 32 0x7180fd6dc0c33559ce6a7316793f5db8e095857a94efcf7e58bb293e90e650c3 :=
  dh_of_fast dh_10_11_cert

private theorem dh_11_10_cert :
    (x25519Fast (leBytes 32 0x7158c9d0ee929e19955f3885cbc39b16521866c8710ca1293668f94ac25d1ef8)
      (leBytes 32 0x18afcd3b2c45a6e31513c147125cebd8d36c51224a16162a08e1133ddb4adde7) ==
      leBytes 32 0x7180fd6dc0c33559ce6a7316793f5db8e095857a94efcf7e58bb293e90e650c3) = true := by
  rfl_kernel

theorem dh_11_10 :
    x25519 (leBytes 32 0x7158c9d0ee929e19955f3885cbc39b16521866c8710ca1293668f94ac25d1ef8)
      (leBytes 32 0x18afcd3b2c45a6e31513c147125cebd8d36c51224a16162a08e1133ddb4adde7) =
    leBytes 32 0x7180fd6dc0c33559ce6a7316793f5db8e095857a94efcf7e58bb293e90e650c3 :=
  dh_of_fast dh_11_10_cert

private theorem dh_11_12_cert :
    (x25519Fast (leBytes 32 0x7158c9d0ee929e19955f3885cbc39b16521866c8710ca1293668f94ac25d1ef8)
      (leBytes 32 0x775b26c0639d006eeee088cf6ce8a4c11e608beea345328b0e3018913401068b) ==
      leBytes 32 0x5e27ce73f659e204e82e81a0aed70d846c9181f13769c300c223cebf7ba13e9d) = true := by
  rfl_kernel

theorem dh_11_12 :
    x25519 (leBytes 32 0x7158c9d0ee929e19955f3885cbc39b16521866c8710ca1293668f94ac25d1ef8)
      (leBytes 32 0x775b26c0639d006eeee088cf6ce8a4c11e608beea345328b0e3018913401068b) =
    leBytes 32 0x5e27ce73f659e204e82e81a0aed70d846c9181f13769c300c223cebf7ba13e9d :=
  dh_of_fast dh_11_12_cert

private theorem dh_12_11_cert :
    (x25519Fast (leBytes 32 0x64f3d1f254b205c98b0f68af93eb3bab2c0cea6681f44bd72d39ecee087f99e8)
      (leBytes 32 0x749b1fbb508f1add1ef2300ed875e28b197eed8a81275c1e88eaf963c2e6c0ae) ==
      leBytes 32 0x5e27ce73f659e204e82e81a0aed70d846c9181f13769c300c223cebf7ba13e9d) = true := by
  rfl_kernel

theorem dh_12_11 :
    x25519 (leBytes 32 0x64f3d1f254b205c98b0f68af93eb3bab2c0cea6681f44bd72d39ecee087f99e8)
      (leBytes 32 0x749b1fbb508f1add1ef2300ed875e28b197eed8a81275c1e88eaf963c2e6c0ae) =
    leBytes 32 0x5e27ce73f659e204e82e81a0aed70d846c9181f13769c300c223cebf7ba13e9d :=
  dh_of_fast dh_12_11_cert

private theorem dh_12_13_cert :
    (x25519Fast (leBytes 32 0x64f3d1f254b205c98b0f68af93eb3bab2c0cea6681f44bd72d39ecee087f99e8)
      (leBytes 32 0x1dfa6a8312923fc0a5dea23acd80e95ab1ab9034286f199aba42da1f4d4b0c93) ==
      leBytes 32 0x568ec81f3c0d5fcc7d973ae3ad34b34f68228b8191412bb078257ad99522ae5d) = true := by
  rfl_kernel

theorem dh_12_13 :
    x25519 (leBytes 32 0x64f3d1f254b205c98b0f68af93eb3bab2c0cea6681f44bd72d39ecee087f99e8)
      (leBytes 32 0x1dfa6a8312923fc0a5dea23acd80e95ab1ab9034286f199aba42da1f4d4b0c93) =
    leBytes 32 0x568ec81f3c0d5fcc7d973ae3ad34b34f68228b8191412bb078257ad99522ae5d :=
  dh_of_fast dh_12_13_cert

private theorem dh_13_12_cert :
    (x25519Fast (leBytes 32 0x5091e46c8a462fafa36f7cd4701d28a9af37bdd2ec8556c2efaeba78adf3fe10)
      (leBytes 32 0x775b26c0639d006eeee088cf6ce8a4c11e608beea345328b0e3018913401068b) ==
      leBytes 32 0x568ec81f3c0d5fcc7d973ae3ad34b34f68228b8191412bb078257ad99522ae5d) = true := by
  rfl_kernel

theorem dh_13_12 :
    x25519 (leBytes 32 0x5091e46c8a462fafa36f7cd4701d28a9af37bdd2ec8556c2efaeba78adf3fe10)
      (leBytes 32 0x775b26c0639d006eeee088cf6ce8a4c11e608beea345328b0e3018913401068b) =
    leBytes 32 0x568ec81f3c0d5fcc7d973ae3ad34b34f68228b8191412bb078257ad99522ae5d :=
  dh_of_fast dh_13_12_cert

private theorem dh_13_14_cert :
    (x25519Fast (leBytes 32 0x5091e46c8a462fafa36f7cd4701d28a9af37bdd2ec8556c2efaeba78adf3fe10)
      (leBytes 32 0x4b52caeff9817db663605252f70d8c479b7c027de60916a16d63da853be8e423) ==
      leBytes 32 0x2826019da073fd6342c5c9bfda08c7434190fa81fa858028e3920527ce29660) = true := by
  rfl_kernel

theorem dh_13_14 :
    x25519 (leBytes 32 0x5091e46c8a462fafa36f7cd4701d28a9af37bdd2ec8556c2efaeba78adf3fe10)
      (leBytes 32 0x4b52caeff9817db663605252f70d8c479b7c027de60916a16d63da853be8e423) =
    leBytes 32 0x2826019da073fd6342c5c9bfda08c7434190fa81fa858028e3920527ce29660 :=
  dh_of_fast dh_13_14_cert

private theorem dh_14_13_cert :
    (x25519Fast (leBytes 32 0x51f6004c25efd78deca62602331a243772cbd56f6f37b952d8721c97b87fefe8)
      (leBytes 32 0x1dfa6a8312923fc0a5dea23acd80e95ab1ab9034286f199aba42da1f4d4b0c93) ==
      leBytes 32 0x2826019da073fd6342c5c9bfda08c7434190fa81fa858028e3920527ce29660) = true := by
  rfl_kernel

theorem dh_14_13 :
    x25519 (leBytes 32 0x51f6004c25efd78deca62602331a243772cbd56f6f37b952d8721c97b87fefe8)
      (leBytes 32 0x1dfa6a8312923fc0a5dea23acd80e95ab1ab9034286f199aba42da1f4d4b0c93) =
    leBytes 32 0x2826019da073fd6342c5c9bfda08c7434190fa81fa858028e3920527ce29660 :=
  dh_of_fast dh_14_13_cert

private theorem dh_14_15_cert :
    (x25519Fast (leBytes 32 0x51f6004c25efd78deca62602331a243772cbd56f6f37b952d8721c97b87fefe8)
      (leBytes 32 0x4cac1f601c3e378f9354e009959e2521abb842c84b16e2865c5234d3a4dc5ccc) ==
      leBytes 32 0x64ef8950d8cfad47b4f8a251f571586501657ae3326021448f4508a0bafceb81) = true := by
  rfl_kernel

theorem dh_14_15 :
    x25519 (leBytes 32 0x51f6004c25efd78deca62602331a243772cbd56f6f37b952d8721c97b87fefe8)
      (leBytes 32 0x4cac1f601c3e378f9354e009959e2521abb842c84b16e2865c5234d3a4dc5ccc) =
    leBytes 32 0x64ef8950d8cfad47b4f8a251f571586501657ae3326021448f4508a0bafceb81 :=
  dh_of_fast dh_14_15_cert

private theorem dh_15_14_cert :
    (x25519Fast (leBytes 32 0x66e22059750f93dd3088c0266cc3be301c13adb2a7842c190c7fc19c19164668)
      (leBytes 32 0x4b52caeff9817db663605252f70d8c479b7c027de60916a16d63da853be8e423) ==
      leBytes 32 0x64ef8950d8cfad47b4f8a251f571586501657ae3326021448f4508a0bafceb81) = true := by
  rfl_kernel

theorem dh_15_14 :
    x25519 (leBytes 32 0x66e22059750f93dd3088c0266cc3be301c13adb2a7842c190c7fc19c19164668)
      (leBytes 32 0x4b52caeff9817db663605252f70d8c479b7c027de60916a16d63da853be8e423) =
    leBytes 32 0x64ef8950d8cfad47b4f8a251f571586501657ae3326021448f4508a0bafceb81 :=
  dh_of_fast dh_15_14_cert

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealX25519Dh1
