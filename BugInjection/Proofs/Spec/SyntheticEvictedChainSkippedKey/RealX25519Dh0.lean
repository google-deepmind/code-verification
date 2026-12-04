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
# Certified RFC 7748 X25519 DH Shard `RealX25519Dh0` for `EvictedChainSkippedKeyCli`

Certifies 9 unordered (18 ordered) DH pairs
(4 cached via `CompHooks0RealX25519.x25519DhFast`, 5 uncached =
10 single-ladder `rfl_kernel` proofs) without importing `DefsI0`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealX25519Dh0

open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoGames.RFC7748 (x25519)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (leBytes)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealX25519 (
  x25519DhFast x25519DhFast_eq_ref x25519Fast x25519Fast_eq
)

public section
set_option autoImplicit false

private theorem leBytes_length (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [leBytes, ih (v / 256)]

private def v32 (n : Nat) : List.Vector (BitVec 8) 32 :=
  ⟨leBytes 32 n, leBytes_length 32 n⟩

private theorem dh_of_cached {s p out : Nat}
    (h : ((x25519DhFast (v32 s) (v32 p)).toList == leBytes 32 out) = true) :
    x25519 (leBytes 32 s) (leBytes 32 p) = leBytes 32 out := by
  have heq : (x25519DhFast (v32 s) (v32 p)).toList = leBytes 32 out := beq_iff_eq.mp h
  rw [x25519DhFast_eq_ref] at heq
  exact heq

private theorem dh_of_fast {s p out : HwBytes}
    (h : (x25519Fast s p == out) = true) :
    x25519 s p = out :=
  (x25519Fast_eq s p).symm.trans (beq_iff_eq.mp h)

private theorem dh_0_2_cert :
    ((x25519DhFast
        (v32 0x65385b1d0d73750ca8125bca3c7e3bf70682a12a5e17055929b1566240215318)
        (v32 0x1814e39f6c4912ea4cff03837272d451a1ac17771cbf3a0572c2e6bc9688b8b6)).toList ==
      leBytes 32 0x2b1507edf1e8d4f38a3da9d3571b67ea7ee5b0606ab27e0c41dfd01e683e373b) = true := by
  rfl_kernel

theorem dh_0_2 :
    x25519 (leBytes 32 0x65385b1d0d73750ca8125bca3c7e3bf70682a12a5e17055929b1566240215318)
      (leBytes 32 0x1814e39f6c4912ea4cff03837272d451a1ac17771cbf3a0572c2e6bc9688b8b6) =
    leBytes 32 0x2b1507edf1e8d4f38a3da9d3571b67ea7ee5b0606ab27e0c41dfd01e683e373b :=
  dh_of_cached dh_0_2_cert

private theorem dh_2_0_cert :
    ((x25519DhFast
        (v32 0x6385622579df091d9039fcd19c5dd34f7a2af4f99132c5932ff0a06b4bd52080)
        (v32 0x3c01432d659f6956d79efdb84cf363bd3effef89cb39f4513184d598b479f75a)).toList ==
      leBytes 32 0x2b1507edf1e8d4f38a3da9d3571b67ea7ee5b0606ab27e0c41dfd01e683e373b) = true := by
  rfl_kernel

theorem dh_2_0 :
    x25519 (leBytes 32 0x6385622579df091d9039fcd19c5dd34f7a2af4f99132c5932ff0a06b4bd52080)
      (leBytes 32 0x3c01432d659f6956d79efdb84cf363bd3effef89cb39f4513184d598b479f75a) =
    leBytes 32 0x2b1507edf1e8d4f38a3da9d3571b67ea7ee5b0606ab27e0c41dfd01e683e373b :=
  dh_of_cached dh_2_0_cert

private theorem dh_1_3_cert :
    ((x25519DhFast
        (v32 0x5e9c4282ed6763a8c28ebb7233e51d1950937b3041d5d4ac13ac2650f5f8df00)
        (v32 0x4dc349100e5b5e487b92852d337badcba1b1139305b83213f7868f2c4f90bbab)).toList ==
      leBytes 32 0x54151271fa3dd6f78b354f259b6c06bad17e64fc6967b26f10367cff0436cdf3) = true := by
  rfl_kernel

theorem dh_1_3 :
    x25519 (leBytes 32 0x5e9c4282ed6763a8c28ebb7233e51d1950937b3041d5d4ac13ac2650f5f8df00)
      (leBytes 32 0x4dc349100e5b5e487b92852d337badcba1b1139305b83213f7868f2c4f90bbab) =
    leBytes 32 0x54151271fa3dd6f78b354f259b6c06bad17e64fc6967b26f10367cff0436cdf3 :=
  dh_of_cached dh_1_3_cert

private theorem dh_3_1_cert :
    ((x25519DhFast
        (v32 0x5ebeb27d522a4e8b1b9ec6ebbda97281992ffac69a7acd4c118e846ea93bc948)
        (v32 0x627fac8bff0348b0c032b515e585e882aa28244c58ceadfb6f2c8876f3506df7)).toList ==
      leBytes 32 0x54151271fa3dd6f78b354f259b6c06bad17e64fc6967b26f10367cff0436cdf3) = true := by
  rfl_kernel

theorem dh_3_1 :
    x25519 (leBytes 32 0x5ebeb27d522a4e8b1b9ec6ebbda97281992ffac69a7acd4c118e846ea93bc948)
      (leBytes 32 0x627fac8bff0348b0c032b515e585e882aa28244c58ceadfb6f2c8876f3506df7) =
    leBytes 32 0x54151271fa3dd6f78b354f259b6c06bad17e64fc6967b26f10367cff0436cdf3 :=
  dh_of_cached dh_3_1_cert

private theorem dh_2_3_cert :
    ((x25519DhFast
        (v32 0x6385622579df091d9039fcd19c5dd34f7a2af4f99132c5932ff0a06b4bd52080)
        (v32 0x4dc349100e5b5e487b92852d337badcba1b1139305b83213f7868f2c4f90bbab)).toList ==
      leBytes 32 0x6b77c765b6556603b9ce3789d8135f9f017ce167088d37af655befa4f2f390e3) = true := by
  rfl_kernel

theorem dh_2_3 :
    x25519 (leBytes 32 0x6385622579df091d9039fcd19c5dd34f7a2af4f99132c5932ff0a06b4bd52080)
      (leBytes 32 0x4dc349100e5b5e487b92852d337badcba1b1139305b83213f7868f2c4f90bbab) =
    leBytes 32 0x6b77c765b6556603b9ce3789d8135f9f017ce167088d37af655befa4f2f390e3 :=
  dh_of_cached dh_2_3_cert

private theorem dh_3_2_cert :
    ((x25519DhFast
        (v32 0x5ebeb27d522a4e8b1b9ec6ebbda97281992ffac69a7acd4c118e846ea93bc948)
        (v32 0x1814e39f6c4912ea4cff03837272d451a1ac17771cbf3a0572c2e6bc9688b8b6)).toList ==
      leBytes 32 0x6b77c765b6556603b9ce3789d8135f9f017ce167088d37af655befa4f2f390e3) = true := by
  rfl_kernel

theorem dh_3_2 :
    x25519 (leBytes 32 0x5ebeb27d522a4e8b1b9ec6ebbda97281992ffac69a7acd4c118e846ea93bc948)
      (leBytes 32 0x1814e39f6c4912ea4cff03837272d451a1ac17771cbf3a0572c2e6bc9688b8b6) =
    leBytes 32 0x6b77c765b6556603b9ce3789d8135f9f017ce167088d37af655befa4f2f390e3 :=
  dh_of_cached dh_3_2_cert

private theorem dh_2_4_cert :
    ((x25519DhFast
        (v32 0x6385622579df091d9039fcd19c5dd34f7a2af4f99132c5932ff0a06b4bd52080)
        (v32 0x3fd3bf370a6f0d82bce23a6bc81073a3968030a12fd4407213598fb0a385fc5b)).toList ==
      leBytes 32 0x863177d59a538caa707d477ef3bc0bcd29ddbc0055aeeedb3b5795a24d424bf) = true := by
  rfl_kernel

theorem dh_2_4 :
    x25519 (leBytes 32 0x6385622579df091d9039fcd19c5dd34f7a2af4f99132c5932ff0a06b4bd52080)
      (leBytes 32 0x3fd3bf370a6f0d82bce23a6bc81073a3968030a12fd4407213598fb0a385fc5b) =
    leBytes 32 0x863177d59a538caa707d477ef3bc0bcd29ddbc0055aeeedb3b5795a24d424bf :=
  dh_of_cached dh_2_4_cert

private theorem dh_4_2_cert :
    ((x25519DhFast
        (v32 0x66964f30e299608354c3ce2401e61e48206f8f36b8468efae8fb77c019042648)
        (v32 0x1814e39f6c4912ea4cff03837272d451a1ac17771cbf3a0572c2e6bc9688b8b6)).toList ==
      leBytes 32 0x863177d59a538caa707d477ef3bc0bcd29ddbc0055aeeedb3b5795a24d424bf) = true := by
  rfl_kernel

theorem dh_4_2 :
    x25519 (leBytes 32 0x66964f30e299608354c3ce2401e61e48206f8f36b8468efae8fb77c019042648)
      (leBytes 32 0x1814e39f6c4912ea4cff03837272d451a1ac17771cbf3a0572c2e6bc9688b8b6) =
    leBytes 32 0x863177d59a538caa707d477ef3bc0bcd29ddbc0055aeeedb3b5795a24d424bf :=
  dh_of_cached dh_4_2_cert

private theorem dh_4_5_cert :
    (x25519Fast (leBytes 32 0x66964f30e299608354c3ce2401e61e48206f8f36b8468efae8fb77c019042648)
      (leBytes 32 0x4a0f460fe301182fc1f6649d265293f6015b9d019228dea3dd6c6dab69c19b00) ==
      leBytes 32 0x41390a6cf70bb8d460044b93018074710b15249a39767762e2b75f3dd3ab9568) = true := by
  rfl_kernel

theorem dh_4_5 :
    x25519 (leBytes 32 0x66964f30e299608354c3ce2401e61e48206f8f36b8468efae8fb77c019042648)
      (leBytes 32 0x4a0f460fe301182fc1f6649d265293f6015b9d019228dea3dd6c6dab69c19b00) =
    leBytes 32 0x41390a6cf70bb8d460044b93018074710b15249a39767762e2b75f3dd3ab9568 :=
  dh_of_fast dh_4_5_cert

private theorem dh_5_4_cert :
    (x25519Fast (leBytes 32 0x57904732f1bc41dd3191d85cef29f61ab333f1de246c0abcddcea107072d8550)
      (leBytes 32 0x3fd3bf370a6f0d82bce23a6bc81073a3968030a12fd4407213598fb0a385fc5b) ==
      leBytes 32 0x41390a6cf70bb8d460044b93018074710b15249a39767762e2b75f3dd3ab9568) = true := by
  rfl_kernel

theorem dh_5_4 :
    x25519 (leBytes 32 0x57904732f1bc41dd3191d85cef29f61ab333f1de246c0abcddcea107072d8550)
      (leBytes 32 0x3fd3bf370a6f0d82bce23a6bc81073a3968030a12fd4407213598fb0a385fc5b) =
    leBytes 32 0x41390a6cf70bb8d460044b93018074710b15249a39767762e2b75f3dd3ab9568 :=
  dh_of_fast dh_5_4_cert

private theorem dh_5_6_cert :
    (x25519Fast (leBytes 32 0x57904732f1bc41dd3191d85cef29f61ab333f1de246c0abcddcea107072d8550)
      (leBytes 32 0x31a193d2d1dc63dd261d38fbf84e92cb27fedda510a9f301e2e9f33292755d8b) ==
      leBytes 32 0x7f6433f90c337ddbdacc5bc54e3c34e5da67180473c9b79250e4edeb2a3458b2) = true := by
  rfl_kernel

theorem dh_5_6 :
    x25519 (leBytes 32 0x57904732f1bc41dd3191d85cef29f61ab333f1de246c0abcddcea107072d8550)
      (leBytes 32 0x31a193d2d1dc63dd261d38fbf84e92cb27fedda510a9f301e2e9f33292755d8b) =
    leBytes 32 0x7f6433f90c337ddbdacc5bc54e3c34e5da67180473c9b79250e4edeb2a3458b2 :=
  dh_of_fast dh_5_6_cert

private theorem dh_6_5_cert :
    (x25519Fast (leBytes 32 0x58baa6d6b82ec49a37fe1082ccf397e5d48f29e208dffc4beb01bffe1aa79950)
      (leBytes 32 0x4a0f460fe301182fc1f6649d265293f6015b9d019228dea3dd6c6dab69c19b00) ==
      leBytes 32 0x7f6433f90c337ddbdacc5bc54e3c34e5da67180473c9b79250e4edeb2a3458b2) = true := by
  rfl_kernel

theorem dh_6_5 :
    x25519 (leBytes 32 0x58baa6d6b82ec49a37fe1082ccf397e5d48f29e208dffc4beb01bffe1aa79950)
      (leBytes 32 0x4a0f460fe301182fc1f6649d265293f6015b9d019228dea3dd6c6dab69c19b00) =
    leBytes 32 0x7f6433f90c337ddbdacc5bc54e3c34e5da67180473c9b79250e4edeb2a3458b2 :=
  dh_of_fast dh_6_5_cert

private theorem dh_6_7_cert :
    (x25519Fast (leBytes 32 0x58baa6d6b82ec49a37fe1082ccf397e5d48f29e208dffc4beb01bffe1aa79950)
      (leBytes 32 0x2d1ef979d09ad8d12aaf718716a3749d3f803d4692788d23f063c6eac5c77d9b) ==
      leBytes 32 0x5811d89c4ad6e354fcab640b7bc8fe5d68931588be9ae51875dc61c36042a626) = true := by
  rfl_kernel

theorem dh_6_7 :
    x25519 (leBytes 32 0x58baa6d6b82ec49a37fe1082ccf397e5d48f29e208dffc4beb01bffe1aa79950)
      (leBytes 32 0x2d1ef979d09ad8d12aaf718716a3749d3f803d4692788d23f063c6eac5c77d9b) =
    leBytes 32 0x5811d89c4ad6e354fcab640b7bc8fe5d68931588be9ae51875dc61c36042a626 :=
  dh_of_fast dh_6_7_cert

private theorem dh_7_6_cert :
    (x25519Fast (leBytes 32 0x7599def579678f793d17bfa4d0db9d626035fccdadd3d8e4759b35eaf6c2da08)
      (leBytes 32 0x31a193d2d1dc63dd261d38fbf84e92cb27fedda510a9f301e2e9f33292755d8b) ==
      leBytes 32 0x5811d89c4ad6e354fcab640b7bc8fe5d68931588be9ae51875dc61c36042a626) = true := by
  rfl_kernel

theorem dh_7_6 :
    x25519 (leBytes 32 0x7599def579678f793d17bfa4d0db9d626035fccdadd3d8e4759b35eaf6c2da08)
      (leBytes 32 0x31a193d2d1dc63dd261d38fbf84e92cb27fedda510a9f301e2e9f33292755d8b) =
    leBytes 32 0x5811d89c4ad6e354fcab640b7bc8fe5d68931588be9ae51875dc61c36042a626 :=
  dh_of_fast dh_7_6_cert

private theorem dh_7_8_cert :
    (x25519Fast (leBytes 32 0x7599def579678f793d17bfa4d0db9d626035fccdadd3d8e4759b35eaf6c2da08)
      (leBytes 32 0x5c65bf5107c81941152795f6dd56dfb6209c462f5b5f1d21a44e96e24cece8f4) ==
      leBytes 32 0x43b238732f882e899e4b738c21319ad8e60d9f444db1e8e876927316d877710a) = true := by
  rfl_kernel

theorem dh_7_8 :
    x25519 (leBytes 32 0x7599def579678f793d17bfa4d0db9d626035fccdadd3d8e4759b35eaf6c2da08)
      (leBytes 32 0x5c65bf5107c81941152795f6dd56dfb6209c462f5b5f1d21a44e96e24cece8f4) =
    leBytes 32 0x43b238732f882e899e4b738c21319ad8e60d9f444db1e8e876927316d877710a :=
  dh_of_fast dh_7_8_cert

private theorem dh_8_7_cert :
    (x25519Fast (leBytes 32 0x6ca66941f779b6dfd783e5be92f36f357a2c0df73dba180da59759d7ac7ee8a8)
      (leBytes 32 0x2d1ef979d09ad8d12aaf718716a3749d3f803d4692788d23f063c6eac5c77d9b) ==
      leBytes 32 0x43b238732f882e899e4b738c21319ad8e60d9f444db1e8e876927316d877710a) = true := by
  rfl_kernel

theorem dh_8_7 :
    x25519 (leBytes 32 0x6ca66941f779b6dfd783e5be92f36f357a2c0df73dba180da59759d7ac7ee8a8)
      (leBytes 32 0x2d1ef979d09ad8d12aaf718716a3749d3f803d4692788d23f063c6eac5c77d9b) =
    leBytes 32 0x43b238732f882e899e4b738c21319ad8e60d9f444db1e8e876927316d877710a :=
  dh_of_fast dh_8_7_cert

private theorem dh_8_9_cert :
    (x25519Fast (leBytes 32 0x6ca66941f779b6dfd783e5be92f36f357a2c0df73dba180da59759d7ac7ee8a8)
      (leBytes 32 0x7c0e10b00809707b115a4c64e94f790efbe4807883c50d7ef7e577808154bbea) ==
      leBytes 32 0x52d995fb26385523e560f835d70e2f7b0e66690b1a6f9f8b79c34dc6c47752fc) = true := by
  rfl_kernel

theorem dh_8_9 :
    x25519 (leBytes 32 0x6ca66941f779b6dfd783e5be92f36f357a2c0df73dba180da59759d7ac7ee8a8)
      (leBytes 32 0x7c0e10b00809707b115a4c64e94f790efbe4807883c50d7ef7e577808154bbea) =
    leBytes 32 0x52d995fb26385523e560f835d70e2f7b0e66690b1a6f9f8b79c34dc6c47752fc :=
  dh_of_fast dh_8_9_cert

private theorem dh_9_8_cert :
    (x25519Fast (leBytes 32 0x7ab96faeb8bb35f4df5632246358c5e535a3cd3e82f2d20485fd23477fd7a348)
      (leBytes 32 0x5c65bf5107c81941152795f6dd56dfb6209c462f5b5f1d21a44e96e24cece8f4) ==
      leBytes 32 0x52d995fb26385523e560f835d70e2f7b0e66690b1a6f9f8b79c34dc6c47752fc) = true := by
  rfl_kernel

theorem dh_9_8 :
    x25519 (leBytes 32 0x7ab96faeb8bb35f4df5632246358c5e535a3cd3e82f2d20485fd23477fd7a348)
      (leBytes 32 0x5c65bf5107c81941152795f6dd56dfb6209c462f5b5f1d21a44e96e24cece8f4) =
    leBytes 32 0x52d995fb26385523e560f835d70e2f7b0e66690b1a6f9f8b79c34dc6c47752fc :=
  dh_of_fast dh_9_8_cert

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealX25519Dh0
