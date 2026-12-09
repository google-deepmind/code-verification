/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit

/-!
# Pure Specification of `Natural/Bug01` Mutated `HandshakeKeys::derive` (`SynPqxdh.NaturalBug01Defs`)

Image-free pure model of `natural-01-pqxdh-pqr-chain-key-alias`, where
`HandshakeKeys::derive_with_label` expands only 64 bytes `(rk, ck)` from HKDF-SHA256 and aliases
`pqr_key := ck` instead of deriving a third 32-byte HKDF block.
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.SynPqxdh.NaturalBug01Defs

open CryptoGames.HMAC (hmacWith)
open CryptoGames.HKDF (hkdf hkdfExtract hkdfExpand hkdfBlocks bytesToKey32)
open CryptoGames.LibsignalSession (ShaCompress ChainKey)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (hmacWith_length)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (pqxdhInfoBytes)

/-- Mutated HKDF-SHA256 `HandshakeKeys::derive` for `Natural/Bug01`: expands 64 bytes
`(rk, ck)` and aliases `pqrKey := ck`. -/
@[expose] def natBug01DeriveKeys (F : ShaCompress) (secretsBs : List (BitVec 8)) :
    List (BitVec 8) × ChainKey × List (BitVec 8) :=
  let okm := hkdf F none secretsBs pqxdhInfoBytes 64
  (okm.take 32, ⟨bytesToKey32 ((okm.drop 32).take 32), 0#32⟩, (okm.drop 32).take 32)

theorem hkdfExpand_64_eq (F : ShaCompress) (prk info : List (BitVec 8)) :
    hkdfExpand F prk info 64 =
      hmacWith F prk (info ++ [1#8]) ++
      hmacWith F prk (hmacWith F prk (info ++ [1#8]) ++ info ++ [2#8]) := by
  let t1 := hmacWith F prk (info ++ [1#8])
  let t2 := hmacWith F prk (t1 ++ info ++ [2#8])
  have ht1 : t1.length = 32 := hmacWith_length F _ _
  have ht2 : t2.length = 32 := hmacWith_length F _ _
  have hb2 : hkdfBlocks F prk info 2 = [t1, t2] := by
    simp [hkdfBlocks, t1, t2, List.append_assoc]
  unfold hkdfExpand
  rw [show (64 + 31) / 32 = 2 by decide, hb2]
  simp only [List.flatten, List.append_eq, List.append_nil]
  have hlen : (t1 ++ t2).length = 64 := by simp [List.length_append, ht1, ht2]
  exact List.take_of_length_le (Nat.le_of_eq hlen)

theorem hkdfExpand_64_length (F : ShaCompress) (prk info : List (BitVec 8)) :
    (hkdfExpand F prk info 64).length = 64 := by
  rw [hkdfExpand_64_eq]
  simp only [List.length_append, hmacWith_length]

theorem natBug01DeriveKeys_lengths (F : ShaCompress) (secretsBs : List (BitVec 8)) :
    (natBug01DeriveKeys F secretsBs).1.length = 32 ∧
    (natBug01DeriveKeys F secretsBs).2.1.index = 0#32 ∧
    (natBug01DeriveKeys F secretsBs).2.2.length = 32 := by
  unfold natBug01DeriveKeys hkdf
  have h64 := hkdfExpand_64_length F (hkdfExtract F none secretsBs) pqxdhInfoBytes
  refine ⟨?_, rfl, ?_⟩ <;> simp [h64]

end BugInjection.Proofs.Computational.SynPqxdh.NaturalBug01Defs
