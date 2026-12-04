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
# Certified RFC 7748 X25519 Public Keys for `EvictedChainSkippedKeyCli`

Certifies clamping, canonical `decodeU255`, and basepoint public-key derivation for all 16
X25519 keys (`Fin 16`) without importing `DefsI0`. Indices `0..4` reuse `CompHooks0RealX25519`
via `x25519PubFast` (0 Montgomery ladders); indices `5..15` run 11 independent single-ladder
`rfl_kernel` checks.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealX25519Pub

open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoGames.RFC7748 (decodeU255 x25519 x25519Basepoint)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (leBytes)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealX25519 (
  x25519Fast x25519Fast_eq x25519PubFast x25519PubFast_eq_ref
)
open VerifiedLibraries.Common (clampScalar)

public section
set_option autoImplicit false

@[expose] def secNat (i : Fin 16) : Nat :=
  match i.val with
  | 0 => 0x65385b1d0d73750ca8125bca3c7e3bf70682a12a5e17055929b1566240215318
  | 1 => 0x5e9c4282ed6763a8c28ebb7233e51d1950937b3041d5d4ac13ac2650f5f8df00
  | 2 => 0x6385622579df091d9039fcd19c5dd34f7a2af4f99132c5932ff0a06b4bd52080
  | 3 => 0x5ebeb27d522a4e8b1b9ec6ebbda97281992ffac69a7acd4c118e846ea93bc948
  | 4 => 0x66964f30e299608354c3ce2401e61e48206f8f36b8468efae8fb77c019042648
  | 5 => 0x57904732f1bc41dd3191d85cef29f61ab333f1de246c0abcddcea107072d8550
  | 6 => 0x58baa6d6b82ec49a37fe1082ccf397e5d48f29e208dffc4beb01bffe1aa79950
  | 7 => 0x7599def579678f793d17bfa4d0db9d626035fccdadd3d8e4759b35eaf6c2da08
  | 8 => 0x6ca66941f779b6dfd783e5be92f36f357a2c0df73dba180da59759d7ac7ee8a8
  | 9 => 0x7ab96faeb8bb35f4df5632246358c5e535a3cd3e82f2d20485fd23477fd7a348
  | 10 => 0x44fee0c5fe38fe45d19634e04d985437210dddca13203719935c91bf9f1e4698
  | 11 => 0x7158c9d0ee929e19955f3885cbc39b16521866c8710ca1293668f94ac25d1ef8
  | 12 => 0x64f3d1f254b205c98b0f68af93eb3bab2c0cea6681f44bd72d39ecee087f99e8
  | 13 => 0x5091e46c8a462fafa36f7cd4701d28a9af37bdd2ec8556c2efaeba78adf3fe10
  | 14 => 0x51f6004c25efd78deca62602331a243772cbd56f6f37b952d8721c97b87fefe8
  | _ => 0x66e22059750f93dd3088c0266cc3be301c13adb2a7842c190c7fc19c19164668

@[expose] def secBytes (i : Fin 16) : HwBytes :=
  leBytes 32 (secNat i)

@[expose] def canonicalU (j : Fin 16) : Nat :=
  match j.val with
  | 0 => 0x3c01432d659f6956d79efdb84cf363bd3effef89cb39f4513184d598b479f75a
  | 1 => 0x627fac8bff0348b0c032b515e585e882aa28244c58ceadfb6f2c8876f3506df7
  | 2 => 0x1814e39f6c4912ea4cff03837272d451a1ac17771cbf3a0572c2e6bc9688b8b6
  | 3 => 0x4dc349100e5b5e487b92852d337badcba1b1139305b83213f7868f2c4f90bbab
  | 4 => 0x3fd3bf370a6f0d82bce23a6bc81073a3968030a12fd4407213598fb0a385fc5b
  | 5 => 0x4a0f460fe301182fc1f6649d265293f6015b9d019228dea3dd6c6dab69c19b00
  | 6 => 0x31a193d2d1dc63dd261d38fbf84e92cb27fedda510a9f301e2e9f33292755d8b
  | 7 => 0x2d1ef979d09ad8d12aaf718716a3749d3f803d4692788d23f063c6eac5c77d9b
  | 8 => 0x5c65bf5107c81941152795f6dd56dfb6209c462f5b5f1d21a44e96e24cece8f4
  | 9 => 0x7c0e10b00809707b115a4c64e94f790efbe4807883c50d7ef7e577808154bbea
  | 10 => 0x18afcd3b2c45a6e31513c147125cebd8d36c51224a16162a08e1133ddb4adde7
  | 11 => 0x749b1fbb508f1add1ef2300ed875e28b197eed8a81275c1e88eaf963c2e6c0ae
  | 12 => 0x775b26c0639d006eeee088cf6ce8a4c11e608beea345328b0e3018913401068b
  | 13 => 0x1dfa6a8312923fc0a5dea23acd80e95ab1ab9034286f199aba42da1f4d4b0c93
  | 14 => 0x4b52caeff9817db663605252f70d8c479b7c027de60916a16d63da853be8e423
  | _ => 0x4cac1f601c3e378f9354e009959e2521abb842c84b16e2865c5234d3a4dc5ccc

@[expose] def pubBytes (j : Fin 16) : HwBytes :=
  leBytes 32 (canonicalU j)

private theorem leBytes_length (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [leBytes, ih (v / 256)]

theorem secBytes_length (i : Fin 16) : (secBytes i).length = 32 :=
  leBytes_length 32 (secNat i)

private theorem clamp_and_u_cert :
    ((List.finRange 16).all fun i =>
      decide (clampScalar (secBytes i) = secNat i) &&
      decide (canonicalU i = decodeU255 (pubBytes i))) = true := by
  rfl_kernel

private theorem pub_of_cached {s p : HwBytes} (hs : s.length = 32)
    (h : ((x25519PubFast ⟨s, hs⟩).toList == p) = true) :
    x25519 s x25519Basepoint = p := by
  have heq : (x25519PubFast ⟨s, hs⟩).toList = p := beq_iff_eq.mp h
  rw [x25519PubFast_eq_ref] at heq
  exact heq

private theorem pub_of_fast {s p : HwBytes}
    (h : (x25519Fast s x25519Basepoint == p) = true) :
    x25519 s x25519Basepoint = p :=
  (x25519Fast_eq s x25519Basepoint).symm.trans (beq_iff_eq.mp h)

private theorem pub_0_cert :
    ((x25519PubFast ⟨secBytes ⟨0, by decide⟩, secBytes_length ⟨0, by decide⟩⟩).toList ==
      pubBytes ⟨0, by decide⟩) = true := by
  rfl_kernel

private theorem pub_1_cert :
    ((x25519PubFast ⟨secBytes ⟨1, by decide⟩, secBytes_length ⟨1, by decide⟩⟩).toList ==
      pubBytes ⟨1, by decide⟩) = true := by
  rfl_kernel

private theorem pub_2_cert :
    ((x25519PubFast ⟨secBytes ⟨2, by decide⟩, secBytes_length ⟨2, by decide⟩⟩).toList ==
      pubBytes ⟨2, by decide⟩) = true := by
  rfl_kernel

private theorem pub_3_cert :
    ((x25519PubFast ⟨secBytes ⟨3, by decide⟩, secBytes_length ⟨3, by decide⟩⟩).toList ==
      pubBytes ⟨3, by decide⟩) = true := by
  rfl_kernel

private theorem pub_4_cert :
    ((x25519PubFast ⟨secBytes ⟨4, by decide⟩, secBytes_length ⟨4, by decide⟩⟩).toList ==
      pubBytes ⟨4, by decide⟩) = true := by
  rfl_kernel

private theorem pub_5_cert :
    (x25519Fast (secBytes ⟨5, by decide⟩) x25519Basepoint ==
      pubBytes ⟨5, by decide⟩) = true := by
  rfl_kernel

private theorem pub_6_cert :
    (x25519Fast (secBytes ⟨6, by decide⟩) x25519Basepoint ==
      pubBytes ⟨6, by decide⟩) = true := by
  rfl_kernel

private theorem pub_7_cert :
    (x25519Fast (secBytes ⟨7, by decide⟩) x25519Basepoint ==
      pubBytes ⟨7, by decide⟩) = true := by
  rfl_kernel

private theorem pub_8_cert :
    (x25519Fast (secBytes ⟨8, by decide⟩) x25519Basepoint ==
      pubBytes ⟨8, by decide⟩) = true := by
  rfl_kernel

private theorem pub_9_cert :
    (x25519Fast (secBytes ⟨9, by decide⟩) x25519Basepoint ==
      pubBytes ⟨9, by decide⟩) = true := by
  rfl_kernel

private theorem pub_10_cert :
    (x25519Fast (secBytes ⟨10, by decide⟩) x25519Basepoint ==
      pubBytes ⟨10, by decide⟩) = true := by
  rfl_kernel

private theorem pub_11_cert :
    (x25519Fast (secBytes ⟨11, by decide⟩) x25519Basepoint ==
      pubBytes ⟨11, by decide⟩) = true := by
  rfl_kernel

private theorem pub_12_cert :
    (x25519Fast (secBytes ⟨12, by decide⟩) x25519Basepoint ==
      pubBytes ⟨12, by decide⟩) = true := by
  rfl_kernel

private theorem pub_13_cert :
    (x25519Fast (secBytes ⟨13, by decide⟩) x25519Basepoint ==
      pubBytes ⟨13, by decide⟩) = true := by
  rfl_kernel

private theorem pub_14_cert :
    (x25519Fast (secBytes ⟨14, by decide⟩) x25519Basepoint ==
      pubBytes ⟨14, by decide⟩) = true := by
  rfl_kernel

private theorem pub_15_cert :
    (x25519Fast (secBytes ⟨15, by decide⟩) x25519Basepoint ==
      pubBytes ⟨15, by decide⟩) = true := by
  rfl_kernel

private theorem pub_eq_all (i : Fin 16) :
    x25519 (secBytes i) x25519Basepoint = pubBytes i := by
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact pub_of_cached (secBytes_length ⟨0, by decide⟩) pub_0_cert
  | 1, _ => exact pub_of_cached (secBytes_length ⟨1, by decide⟩) pub_1_cert
  | 2, _ => exact pub_of_cached (secBytes_length ⟨2, by decide⟩) pub_2_cert
  | 3, _ => exact pub_of_cached (secBytes_length ⟨3, by decide⟩) pub_3_cert
  | 4, _ => exact pub_of_cached (secBytes_length ⟨4, by decide⟩) pub_4_cert
  | 5, _ => exact pub_of_fast pub_5_cert
  | 6, _ => exact pub_of_fast pub_6_cert
  | 7, _ => exact pub_of_fast pub_7_cert
  | 8, _ => exact pub_of_fast pub_8_cert
  | 9, _ => exact pub_of_fast pub_9_cert
  | 10, _ => exact pub_of_fast pub_10_cert
  | 11, _ => exact pub_of_fast pub_11_cert
  | 12, _ => exact pub_of_fast pub_12_cert
  | 13, _ => exact pub_of_fast pub_13_cert
  | 14, _ => exact pub_of_fast pub_14_cert
  | 15, _ => exact pub_of_fast pub_15_cert
  | _ + 16, h => exact absurd h (by omega)

theorem keys_cert (i : Fin 16) :
    clampScalar (secBytes i) = secNat i ∧
    x25519 (secBytes i) x25519Basepoint = pubBytes i ∧
    canonicalU i = decodeU255 (pubBytes i) := by
  have hall := List.all_eq_true.mp clamp_and_u_cert i (List.mem_finRange i)
  rcases (Bool.and_eq_true _ _).mp hall with ⟨h1, h2⟩
  exact ⟨of_decide_eq_true h1, pub_eq_all i, of_decide_eq_true h2⟩

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealX25519Pub
