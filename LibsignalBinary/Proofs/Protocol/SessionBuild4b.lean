/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode1 -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import

/-!
# `SessionState::unacknowledged_pre_key_message_items` Specs (`Protocol.SessionBuild4b`, `P067`)

Shared ABI specifications, `UnackItemsVal`/`UnackItemsResultOwn` layouts, and pure `unackEval`
for `SessionState::unacknowledged_pre_key_message_items` (`0x26635c`, `82i`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionBuild4b

open AtomSep (AbiSpec Dfrac SepProp ptsTo ptsToU32 ptsToU64 ptsToUninit)
open CryptoGames.LibsignalSession (PublicKey)
open LibsignalBinary.Proofs.Protocol.DefsLayout (PublicKeyAt ProtoSessionData SessionStructureOwn)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (SessionStructureU32Own)
open LibsignalBinary.Generated.Protocol (
  rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState36unacknowledged_pre_key_message_itemsAtom
)

abbrev sessionUnackItemsAtom :=
  rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState36unacknowledged_pre_key_message_itemsAtom

@[expose] def sessionStateUnackItemsSym : String :=
  "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState36unacknowledged_pre_key_message_items"

/-- `8`-byte `Option<PreKeyId>` (`rfl`-identical to `Cli.ExtDepsTypes.OptPreKeyIdAt`). -/
@[expose] def OptPreKeyIdAt (ptr : BitVec 64) (dq : Dfrac) (opt : Option (BitVec 32)) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail4 : List (BitVec 8),
      ⌜ptr.toNat + 8 ≤ 2 ^ 64 ∧ tail4.length = 4⌝ ∗
      ptsToU32 ptr dq 0#32 ∗
      ptsTo (ptr + 4#64) dq tail4
  | some id =>
    ⌜ptr.toNat + 8 ≤ 2 ^ 64⌝ ∗
    ptsToU32 ptr dq 1#32 ∗
    ptsToU32 (ptr + 4#64) dq id

/-- Borrowed `UnacknowledgedPreKeyMessageItems<'a>` payload (`88 = 0x58` B, `align 8`;
`rfl`-identical to `Cli.ExtDepsProtocolLayout.UnackItemsVal`). -/
structure UnackItemsVal where
  preKeyId : Option (BitVec 32)
  kyberPreKeyId : Option (BitVec 32)
  tvSec : BitVec 64
  tvNsec : BitVec 32
  baseKey : PublicKey
  kyberCtSlice : Option (BitVec 64 × List (BitVec 8))
  signedPreKeyId : BitVec 32

/-- `88 = 0x58`-byte `Result<Option<UnacknowledgedPreKeyMessageItems<'a>>, InvalidSessionError>`
(`rfl`-identical to `Cli.ExtDepsProtocolLayout.UnackItemsResultOwn`). -/
@[expose] def UnackItemsResultOwn (sretPtr : BitVec 64)
    (res : Option (Option UnackItemsVal)) : SepProp :=
  match res with
  | some (some it) =>
    ∃ₛ padTs4 padEnd4 : List (BitVec 8),
      ⌜sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧ padTs4.length = 4 ∧ padEnd4.length = 4⌝ ∗
      OptPreKeyIdAt sretPtr .full it.preKeyId ∗
      OptPreKeyIdAt (sretPtr + 8#64) .full it.kyberPreKeyId ∗
      ptsToU64 (sretPtr + 0x10#64) .full it.tvSec ∗
      ptsToU32 (sretPtr + 0x18#64) .full it.tvNsec ∗
      ptsTo (sretPtr + 0x1c#64) .full padTs4 ∗
      PublicKeyAt (sretPtr + 0x20#64) .full it.baseKey ∗
      (match it.kyberCtSlice with
       | none =>
         ∃ₛ tail8 : List (BitVec 8),
           ⌜tail8.length = 8⌝ ∗
           ptsToU64 (sretPtr + 0x40#64) .full 0#64 ∗
           ptsTo (sretPtr + 0x48#64) .full tail8
       | some (ctPtr, ctBs) =>
         ⌜ctPtr ≠ 0#64 ∧ ctBs.length < 2 ^ 63 ∧ ctPtr.toNat + ctBs.length ≤ 2 ^ 64⌝ ∗
         ptsToU64 (sretPtr + 0x40#64) .full ctPtr ∗
         ptsToU64 (sretPtr + 0x48#64) .full (BitVec.ofNat 64 ctBs.length)) ∗
      ptsToU32 (sretPtr + 0x50#64) .full it.signedPreKeyId ∗
      ptsTo (sretPtr + 0x54#64) .full padEnd4
  | some none =>
    ∃ₛ tail84 : List (BitVec 8),
      ⌜sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧ tail84.length = 84⌝ ∗
      ptsToU32 sretPtr .full 2#32 ∗
      ptsTo (sretPtr + 4#64) .full tail84
  | none =>
    ∃ₛ pad4 tail64 : List (BitVec 8), ∃ₛ sPtr : BitVec 64, ∃ₛ sBs : List (BitVec 8),
      ⌜sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧ pad4.length = 4 ∧ tail64.length = 64 ∧
        sPtr ≠ 0#64 ∧ sBs.length < 2 ^ 63 ∧ sPtr.toNat + sBs.length ≤ 2 ^ 64⌝ ∗
      ptsToU32 sretPtr .full 0xffffffff#32 ∗
      ptsTo (sretPtr + 4#64) .full pad4 ∗
      ptsToU64 (sretPtr + 8#64) .full sPtr ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 sBs.length) ∗
      ptsTo (sretPtr + 24#64) .full tail64 ∗
      ptsTo sPtr .discarded sBs

/-- Concrete pure evaluator for `SessionState::unacknowledged_pre_key_message_items`. -/
@[expose] def unackEval (sd : ProtoSessionData) :
    Option (Option (Option (BitVec 32) × Option (BitVec 32) ×
      BitVec 64 × BitVec 32 × PublicKey × Option (List (BitVec 8)) × BitVec 32)) :=
  match sd.pendingPreKey with
  | none => some none
  | some p =>
    match PublicKey.deserialize p.baseKey with
    | .error _ => none
    | .ok bk =>
      some (some (p.preKeyId,
        sd.pendingKyberPreKey.map (·.preKeyId),
        p.timestamp, 0#32, bk,
        sd.pendingKyberPreKey.map (·.ciphertext),
        p.signedPreKeyId))

theorem unackEval_clear_pqr (sd : ProtoSessionData) :
    unackEval { sd with pqRatchetState := [] } = unackEval sd := rfl

/-- `SessionStructureU32Own` contract for `SessionState::unacknowledged_pre_key_message_items`. -/
@[expose] def sessionStateUnackItemsU32Spec (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData)
    (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = selfPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 0x58 ∗ SessionStructureU32Own block selfPtr dq sd
  post := fun _ _ =>
    (match unackEval sd with
     | none => UnackItemsResultOwn sretPtr none ∗ SessionStructureU32Own block selfPtr dq sd
     | some none => UnackItemsResultOwn sretPtr (some none) ∗ SessionStructureU32Own block selfPtr dq sd
     | some (some (opkId, kpkId, tvSec, tvNsec, bk, none, spkId)) =>
       UnackItemsResultOwn sretPtr
         (some (some ⟨opkId, kpkId, tvSec, tvNsec, bk, none, spkId⟩)) ∗
       SessionStructureU32Own block selfPtr dq sd
     | some (some (opkId, kpkId, tvSec, tvNsec, bk, some ctBs, spkId)) =>
       ∃ₛ ctPtr : BitVec 64, ∃ₛ dqCt : Dfrac, ∃ₛ restore : SepProp,
         UnackItemsResultOwn sretPtr
           (some (some ⟨opkId, kpkId, tvSec, tvNsec, bk, some (ctPtr, ctBs), spkId⟩)) ∗
         ptsTo ctPtr dqCt ctBs ∗
         restore ∗
         ((ptsTo ctPtr dqCt ctBs ∗ restore) -∗ SessionStructureU32Own block selfPtr dq sd))

#derive_abi_frames sessionStateUnackItemsU32Spec

/-- `SessionState::unacknowledged_pre_key_message_items` (`rfl`-identical to
`Cli.ExtDepsProtocol2.sessionStateUnackItemsSpec`). -/
@[expose] def sessionStateUnackItemsSpec (block : BitVec 64 → Nat → SepProp)
    (evalFn : ProtoSessionData → Option (Option (Option (BitVec 32) × Option (BitVec 32) ×
      BitVec 64 × BitVec 32 × PublicKey × Option (List (BitVec 8)) × BitVec 32)))
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData)
    (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = selfPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 0x58 ∗ SessionStructureOwn block selfPtr dq sd
  post := fun _ _ =>
    (match evalFn sd with
     | none => UnackItemsResultOwn sretPtr none ∗ SessionStructureOwn block selfPtr dq sd
     | some none => UnackItemsResultOwn sretPtr (some none) ∗ SessionStructureOwn block selfPtr dq sd
     | some (some (opkId, kpkId, tvSec, tvNsec, bk, none, spkId)) =>
       UnackItemsResultOwn sretPtr
         (some (some ⟨opkId, kpkId, tvSec, tvNsec, bk, none, spkId⟩)) ∗
       SessionStructureOwn block selfPtr dq sd
     | some (some (opkId, kpkId, tvSec, tvNsec, bk, some ctBs, spkId)) =>
       ∃ₛ ctPtr : BitVec 64, ∃ₛ dqCt : Dfrac, ∃ₛ restore : SepProp,
         UnackItemsResultOwn sretPtr
           (some (some ⟨opkId, kpkId, tvSec, tvNsec, bk, some (ctPtr, ctBs), spkId⟩)) ∗
         ptsTo ctPtr dqCt ctBs ∗
         restore ∗
         ((ptsTo ctPtr dqCt ctBs ∗ restore) -∗ SessionStructureOwn block selfPtr dq sd))

#derive_abi_frames sessionStateUnackItemsSpec

end LibsignalBinary.Proofs.Protocol.SessionBuild4b
