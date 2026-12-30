/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1 -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession

/-!
# `MessageKeyGenerator::generate_keys` Seed Call Spec (`Protocol.RatchetKeys3a`)

Exports `messageKeyGenGenerateKeysCallSpec` (`P111`, `.seed` specialization) for
`Protocol.RatchetKeys3` and `Protocol.BundleSpec2` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.RatchetKeys3a

open AtomSep (AbiSpec SepProp ptsToUninit)
open CryptoGames.HKDF (Salt)
open CryptoGames.LibsignalSession (ShaCompress MessageKeyGenerator)
open LibsignalBinary.Proofs.Protocol.DefsLayout (OptVecU8Own)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1 (MessageKeyGeneratorOwn MessageKeysAt)

/-- `.seed g` specialization (`rfl`-identical to `Cli.SpqrSendExtDeps.messageKeyGenGenerateKeysCallSpec`). -/
@[expose] def messageKeyGenGenerateKeysCallSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator) (salt : Salt)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = mkgPtr ∧ rb.x1 = optKeyPtr ∧ rb.x8 = sretPtr ∧
      optKeyPtr.toNat % 8 = 0 ∧ optKeyPtr.toNat + 24 ≤ 2 ^ 64 ∧
      sretPtr.toNat + 0x54 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 0x54 ∗
    MessageKeyGeneratorOwn block mkgPtr .full mkg ∗
    OptVecU8Own block optKeyPtr .full (salt.map List.Vector.toList) ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail ≤ physAfter ∧ slotsAvail ≤ slotsAfter⌝ ∗
      MessageKeysAt sretPtr .full (mkg.generateKeys F salt) ∗
      ptsToUninit mkgPtr 0x58 ∗
      ptsToUninit optKeyPtr 24 ∗
      heap physAfter slotsAfter

#derive_abi_frames messageKeyGenGenerateKeysCallSpec

end LibsignalBinary.Proofs.Protocol.RatchetKeys3a
