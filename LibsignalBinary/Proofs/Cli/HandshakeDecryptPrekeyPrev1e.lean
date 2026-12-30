/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import

/-!
# `Chain::merge` `MessageKey` Tag & Capacity-Tracked Ownership (`Cli.HandshakeDecryptPrekeyPrev1e`)

Defines the closed `MkBytesTag` selector and capacity-tracked `VecProtoMessageKeyCapOwn` /
`ProtoChainCapOwn` ownership predicates used by `HandshakeDecryptPrekeyPrev1` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1e

open AtomSep (
  SepProp Dfrac Entails emp ptsToU64 ptsToUninit sepExists_intro
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own ProtoMessageKeyData ProtoMessageKeySliceOwn
  OptProtoChainKeyOwn ProtoChainData ProtoChainOwn
)

/-- Closed tag selector for the four `bytes` fields of `chain::MessageKey`. -/
inductive MkBytesTag | cipher | mac | iv | seed deriving DecidableEq

@[expose] def MkBytesTag.tagByte : MkBytesTag → BitVec 8
  | .cipher => 0x12#8 | .mac => 0x1a#8 | .iv => 0x22#8 | .seed => 0x2a#8

@[expose] def MkBytesTag.tagVal : MkBytesTag → BitVec 64
  | .cipher => 18#64 | .mac => 26#64 | .iv => 34#64 | .seed => 42#64

@[expose] def MkBytesTag.spOff : MkBytesTag → BitVec 64
  | .cipher => 8#64 | .mac => 32#64 | .iv => 56#64 | .seed => 80#64

@[expose] def VecProtoMessageKeyCapOwn (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (hdrPtr : BitVec 64) (dq : Dfrac) (mks : List ProtoMessageKeyData) : SepProp :=
  ∃ₛ bufPtr : BitVec 64,
    ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ mks.length ≤ cap ∧ cap < 2 ^ 63 ∧ 104 * cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 104 * cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
    ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 mks.length) ∗
    (if cap = 0 then emp
     else ProtoMessageKeySliceOwn block bufPtr dq mks ∗
       (if dq = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * mks.length)) (104 * (cap - mks.length)) ∗
          block bufPtr (104 * cap)
        else emp))

@[expose] def ProtoChainCapOwn (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (chainPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) : SepProp :=
  ⌜chainPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗
  RustVecU8Own block chainPtr dq ch.senderRatchetKey ∗
  RustVecU8Own block (chainPtr + 24#64) dq ch.senderRatchetKeyPrivate ∗
  VecProtoMessageKeyCapOwn block cap (chainPtr + 48#64) dq ch.messageKeys ∗
  OptProtoChainKeyOwn block (chainPtr + 72#64) dq ch.chainKey

theorem protoChainCapOwn_to_own {block : BitVec 64 → Nat → SepProp} {cap : Nat}
    {chainPtr : BitVec 64} {dq : Dfrac} {ch : ProtoChainData} :
    ProtoChainCapOwn block cap chainPtr dq ch ⊢ ProtoChainOwn block chainPtr dq ch := by
  unfold ProtoChainCapOwn ProtoChainOwn
  sep_cancel
  exact sepExists_intro (fun c => VecProtoMessageKeyCapOwn block c (chainPtr + 48#64) dq ch.messageKeys) cap

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1e
