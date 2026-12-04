/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.RealPrims.CryptoEval -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.RealPrims.NoCollision -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagFastSha -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoDagWalkSend -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoTrials -- proof-setup: allow-public-import

/-!
# Ground MAC Slice Definitions for Cross-Role `extraOwnSaltFor` Non-Collision

Defines `wmkBytesLit`, `computeTrMacGround`, and `checkExtraSlice` (plus `checkExtraSlice_trans`)
used by `RecvMemoRealExtra0`–`RecvMemoRealExtra2` and `RecvMemoRealCheck`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealExtraDefs

open DY.Libsignal (HwBytes)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (hkdfBlock2Fast hmacSha256Fast)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision (computeTrMacFast whisperMessageKeysBytes)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagFastSha (bytesEq)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData (dagBytesReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalkSend (getSendRow)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTrials (allSeedTuples)

public section

set_option autoImplicit false

@[expose] def wmkBytesLit : HwBytes :=
  [87#8, 104#8, 105#8, 115#8, 112#8, 101#8, 114#8, 77#8, 101#8, 115#8, 115#8, 97#8, 103#8,
   101#8, 75#8, 101#8, 121#8, 115#8]

theorem whisperMessageKeysBytes_eq : whisperMessageKeysBytes = wmkBytesLit := by
  unfold whisperMessageKeysBytes
  have hs : "WhisperMessageKeys".toUTF8 = "WhisperMessageKeys".toList.utf8Encode := by
    conv_lhs => rw [← String.ofList_toList (s := "WhisperMessageKeys")]
    rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList]
  rw [hs]
  decide +kernel

@[expose] def computeTrMacGround (salt seed senderIk receiverIk wire : HwBytes) : HwBytes :=
  forceListBV8 salt fun saltBs =>
  forceListBV8 seed fun seedBs =>
  forceListBV8 senderIk fun sIkBs =>
  forceListBV8 receiverIk fun rIkBs =>
  forceListBV8 wire fun wireBs =>
  forceListBV8 (hmacSha256Fast saltBs seedBs) fun prk =>
  forceListBV8 (hkdfBlock2Fast prk wmkBytesLit) fun macKey =>
  forceListBV8 (hmacSha256Fast macKey (sIkBs ++ (rIkBs ++ wireBs))) fun tag =>
  tag.take 8

theorem computeTrMacFast_eq_ground (salt seed senderIk receiverIk wire : HwBytes) :
    computeTrMacFast salt seed senderIk receiverIk wire =
      computeTrMacGround salt seed senderIk receiverIk wire := by
  unfold computeTrMacFast computeTrMacGround
  simp only [forceListBV8_eq, whisperMessageKeysBytes_eq]

@[expose] def checkExtraSlice (k lo cnt : Nat) (eb : HwBytes) : Bool :=
  let j := if k = 24 then 0 else (k - 5) / 2 + 2
  let nSalts := if k = 24 then 13 else (k - 5) / 2 + 4
  let wid := (getSendRow j).wire_id
  let mid := (getSendRow j).mac_id
  forceListBV8 eb fun ebBs =>
  forceListBV8 (dagBytesReal wid) fun wBs =>
  forceListBV8 (dagBytesReal mid) fun mBs =>
  ((allSeedTuples.drop lo).take cnt).all fun (ns, sid, pid, mkid, w) =>
    (ns != nSalts) || (w != wid) ||
    !bytesEq (computeTrMacGround ebBs (dagBytesReal sid) (dagBytesReal pid)
      (dagBytesReal mkid) wBs) mBs

private theorem list_drop_take_add {α : Type} :
    ∀ (lo : Nat) (l : List α) (c1 c2 : Nat),
      (l.drop lo).take (c1 + c2) = (l.drop lo).take c1 ++ (l.drop (lo + c1)).take c2
  | 0, l, c1, c2 => by simp [List.take_add]
  | lo + 1, [], _, _ => by simp
  | lo + 1, _ :: xs, c1, c2 => by simpa [Nat.succ_add] using list_drop_take_add lo xs c1 c2

theorem checkExtraSlice_trans {k lo c1 c2 : Nat} {eb : HwBytes}
    (h1 : checkExtraSlice k lo c1 eb = true)
    (h2 : checkExtraSlice k (lo + c1) c2 eb = true) :
    checkExtraSlice k lo (c1 + c2) eb = true := by
  unfold checkExtraSlice at h1 h2 ⊢
  simp only [forceListBV8_eq] at h1 h2 ⊢
  rw [list_drop_take_add, List.all_append, h1, h2]
  rfl

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealExtraDefs
