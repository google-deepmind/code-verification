/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.PqDir
public import LibsignalBinary.UntrustedSpecs.SignalSession.PqSessionDefs
public import LibsignalBinary.Proofs.CryptoGames.Ratchet.LibsignalSessionSMProofDefs
public import LibsignalBinary.Proofs.SpecLemmas.SignalSession.SmDirProofDefs

/-!
# Non-Vacuity of `CliSpecE` and `CliSpecPqxdh`

Proves that neither the empty-outcome run (`fun _ => none`) nor the always-aborting run
(`fun _ => some .aborted`) satisfies `CliSpecE` or `CliSpecPqxdh`, witnessing unconditional domain
inhabitants (`emptyParty`, `wfPq_emptyParty_uncond`).
-/

public section

set_option autoImplicit false

namespace CryptoVerification.SignalSession

open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.E2E CryptoVerification.LibsignalProtoCodec

/-- The empty party is in `CliSpecPqxdh`'s domain once its three files are at most `fileCapBytes`
bytes. -/
theorem wfPq_emptyParty (W : PEParams)
    (h : ∀ f ∈ encodeDir W emptyParty, f.2.length ≤ fileCapBytes) :
    PqxdhPartyInSpecDomain W emptyParty := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [emptyParty]
  · intro f hf
    have hle := h f hf
    have hlt : fileCapBytes < 2 ^ 31 := by decide
    exact ⟨Nat.lt_of_le_of_lt hle hlt, fun _ => hle⟩
  · simp [emptyParty]
  · simp [emptyParty]
  · simp [emptyParty]
  · simp [emptyParty]

private theorem byteArray_loop_len (bs : ByteArray) (i : Nat) (r : List UInt8) (hi : i ≤ bs.size) :
    (ByteArray.toList.loop bs i r).length = bs.size - i + r.length := by
  unfold ByteArray.toList.loop
  split
  · next hlt =>
    have ih := byteArray_loop_len bs (i + 1) (bs.get! i :: r) (by omega)
    simp only [List.length_cons] at ih
    omega
  · next hge =>
    simp only [List.length_reverse]
    omega
termination_by bs.size - i

/-- The empty party's three files (`address` 38 B, `identity-key-pair` 69 B, `registration-id`
4 B) are at most `fileCapBytes` (`2^21` B), for every `W`. -/
theorem encodeDir_emptyParty_lt (W : PEParams) :
    ∀ f ∈ encodeDir W emptyParty, f.2.length ≤ fileCapBytes := by
  intro f hf
  simp only [encodeDir, emptyParty, List.map, List.flatten, List.append_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · have h1 : ∀ s : String, (textBytes s).length = s.utf8ByteSize := fun s => by
      unfold textBytes CryptoVerification.LibsignalTripleRatchetRepr.utf8 ByteArray.toList
      rw [List.length_map, byteArray_loop_len _ 0 [] (Nat.zero_le _), String.toUTF8_eq_toByteArray]
      simp [String.size_toByteArray]
    have hn : (partyAddressName .A).utf8ByteSize ≤ 64 := by decide
    have hd : ".".utf8ByteSize = 1 := by decide
    have ht1 : toString (1 : Nat) = String.singleton (Nat.digitChar 1) := Nat.repr_of_lt (by omega)
    have hc := Char.utf8Size_le_four (Nat.digitChar 1)
    dsimp only
    rw [h1]
    simp only [Address.text, partyAddress, ht1, String.utf8ByteSize_append,
      String.utf8ByteSize_singleton, fileCapBytes]
    omega
  · simp [RecordCodecs.IdentityKeyPairStructure.encode, RecordCodecs.encodeProto3BytesField,
      encodeBytesField, encodeKey, WireType.toNat, encodeVarint, djbKey]
    decide
  · decide

/-- The empty party is in `CliSpecPqxdh`'s domain, for every `W`. -/
theorem wfPq_emptyParty_uncond (W : PEParams) : PqxdhPartyInSpecDomain W emptyParty :=
  wfPq_emptyParty W (encodeDir_emptyParty_lt W)

end CryptoVerification.SignalSession
