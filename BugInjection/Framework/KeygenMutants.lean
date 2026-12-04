/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.KeygenShape

/-!
# `keygen` Mutant SpecHalf Disproof Witnesses

Provides concrete, non-vacuous `SpecHalf` refutation theorems against `SignalSessionSecureKeygen`
and `SignalSessionSecureFull` (using closed `realOpaqueSem` with no existential
`SetupSymbolSemantics`) for five `keygen` bug classes:
1. Weak, unclamped, or wrong X25519 identity or signed pre-key published in `public/*`;
2. Corrupted, missing, or swapped XEdDSA signature in `public/signed-pre-keys/1`;
3. RNG coin reuse across keys or XEdDSA nonces (violating `PartyPublicMatches` under fresh coins);
4. Private-key exfiltration into `public/identity-key` or non-empty `stdout`;
5. Wrong Kyber-1024 keygen variant (e.g., FIPS-203 `SHA3-512(d ‖ 4)` vs Round-3 `SHA3-512(d)`).

At `τ = []`, `CollisionAfterExplainedPrefixKeygen` is vacuous (`[] ≠ evs₁ ++ _ :: _`), so every
explanation must satisfy `ExplainsKeygen` and hence `PartyPublicMatches` on Bob's `rawDirB` under
`realOpaqueSem interp` (`kemPk = realKemPk`, `sign = realXeddsaSignSym`). Each `Fits*` predicate
contradicts the corresponding `public/*` file equation (using `(realXeddsaSignSym _ _ _).length = 64`
or equal `pubBytes` lengths to cancel the append in `FitsRngCoinReuse`).
-/

public section

set_option autoImplicit false

namespace Symbolic.BugInjection.KeygenMutants

open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (ecKey kyberKey pubBytes)
open DY.Libsignal.Composed.Refinement.Keygen (
  KeygenSetupWF PartyPublicMatches keygenIkSec keygenLrKyberNonce keygenLrKyberSeed
  keygenSpkNonce keygenSpkSec realKemPk realOpaqueSem realXeddsaSignSym
)
open CryptoVerification.SignalSession (le32)
open Symbolic.BugInjection (KeygenWitnessRec cliCompShapeKeygen)

/-- Bug class 1 (`fits` predicate): mutant Bob writes a wrong/unclamped X25519 public key into
`public/identity-key`. -/
@[expose] def FitsBadIdentityPub (elf : ElfImage) (interp : ExternInterpretation)
    (r : KeygenWitnessRec elf) : Prop :=
  KeygenSetupWF r.ks ∧
  r.kb.rawDirB "public/identity-key" ≠ some (ecKey (pubBytes interp (keygenIkSec r.ks.coinsB)))

/-- Bug class 2 (`fits` predicate): mutant Bob writes a corrupted/swapped XEdDSA signature in
`public/signed-pre-keys/1` (pinned `realXeddsaSignSym` makes existential absorption impossible). -/
@[expose] def FitsCorruptedSpkSig (elf : ElfImage) (interp : ExternInterpretation)
    (r : KeygenWitnessRec elf) : Prop :=
  KeygenSetupWF r.ks ∧
  let spkPub := ecKey (pubBytes interp (keygenSpkSec r.ks.coinsB))
  r.kb.rawDirB "public/signed-pre-keys/1" ≠
    some (le32 1#32 ++ spkPub ++
      realXeddsaSignSym (keygenIkSec r.ks.coinsB) (keygenSpkNonce r.ks.coinsB) spkPub)

/-- Bug class 3 (`fits` predicate): mutant Bob reuses RNG coins across `ik` and `spk` (so
`public/signed-pre-keys/1` publishes `ik`'s public key rather than `spk`'s distinct public key,
with either a 64-byte XEdDSA signature or equal-length X25519 public keys). -/
@[expose] def FitsRngCoinReuse (elf : ElfImage) (interp : ExternInterpretation)
    (r : KeygenWitnessRec elf) : Prop :=
  KeygenSetupWF r.ks ∧
  pubBytes interp (keygenIkSec r.ks.coinsB) ≠ pubBytes interp (keygenSpkSec r.ks.coinsB) ∧
  ∃ sig,
    (sig.length = 64 ∨
      (pubBytes interp (keygenIkSec r.ks.coinsB)).length =
        (pubBytes interp (keygenSpkSec r.ks.coinsB)).length) ∧
    r.kb.rawDirB "public/signed-pre-keys/1" =
      some (le32 1#32 ++ ecKey (pubBytes interp (keygenIkSec r.ks.coinsB)) ++ sig)

/-- Bug class 4 (`fits` predicate): mutant Bob exfiltrates raw private key bytes into
`public/identity-key` (differing from the 33-byte `0x05 ‖ pk` public key). -/
@[expose] def FitsPublicSecretExfil (elf : ElfImage) (interp : ExternInterpretation)
    (r : KeygenWitnessRec elf) : Prop :=
  KeygenSetupWF r.ks ∧
  r.kb.rawDirB "public/identity-key" = some (keygenIkSec r.ks.coinsB) ∧
  keygenIkSec r.ks.coinsB ≠ ecKey (pubBytes interp (keygenIkSec r.ks.coinsB))

/-- Bug class 5 (`fits` predicate): mutant Bob runs a wrong Kyber-1024 variant (e.g. FIPS-203
`SHA3-512(d ‖ 4)` instead of Round-3 `SHA3-512(d)`), so `public/last-resort-kyber-pre-keys/1`
disagrees with `realKemPk` / `realXeddsaSignSym`. -/
@[expose] noncomputable def FitsWrongKyberVariant (elf : ElfImage) (_interp : ExternInterpretation)
    (r : KeygenWitnessRec elf) : Prop :=
  KeygenSetupWF r.ks ∧
  let lrPub := kyberKey (realKemPk (keygenLrKyberSeed r.ks.coinsB))
  r.kb.rawDirB "public/last-resort-kyber-pre-keys/1" ≠
    some (le32 1#32 ++ lrPub ++
      realXeddsaSignSym (keygenIkSec r.ks.coinsB) (keygenLrKyberNonce r.ks.coinsB) lrPub)

private theorem bobPublicMatches_of_explained_nil {elf : ElfImage}
    {interp : ExternInterpretation} {r : KeygenWitnessRec elf}
    (h : (cliCompShapeKeygen elf).explained interp r () []) :
    PartyPublicMatches interp (realOpaqueSem interp) r.ks.coinsB r.ks.nB r.kb.rawDirB := by
  rcases h with ⟨g, ss, vis, hE⟩ | ⟨evs₁, ev, evs₂, g, ss, vis, hnil, _, _⟩
  · exact hE.1.2
  · cases evs₁ <;> simp at hnil

private theorem realXeddsaSignSym_length (sk nonce msg : HwBytes) :
    (realXeddsaSignSym sk nonce msg).length = 64 := by
  simp [realXeddsaSignSym, CryptoGames.XEdDSA.realXeddsaSign,
    CryptoGames.XEdDSA.realXeddsaPrims, CryptoGames.XEdDSA.realXeddsaPrimsBase,
    CryptoGames.XEdDSA.realScalarAdd, VerifiedLibraries.Common.encodeEd,
    VerifiedLibraries.Common.natToLeBytes]

theorem unclamped_or_weak_x25519_spec_half (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf (FitsBadIdentityPub elf) [] := by
  intro interp r ⟨hwf, hbad⟩
  refine ⟨hwf, fun _ _ hexp => hbad ?_⟩
  exact (bobPublicMatches_of_explained_nil hexp).1

theorem corrupted_xeddsa_sig_spec_half (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf (FitsCorruptedSpkSig elf) [] := by
  intro interp r ⟨hwf, hbad⟩
  refine ⟨hwf, fun _ _ hexp => hbad ?_⟩
  exact (bobPublicMatches_of_explained_nil hexp).2.2.1

theorem rng_coin_reuse_spec_half (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf (FitsRngCoinReuse elf) [] := by
  intro interp r ⟨hwf, hne, sig, hlen, hreuse⟩
  refine ⟨hwf, fun _ _ hexp => hne ?_⟩
  have hgood := (bobPublicMatches_of_explained_nil hexp).2.2.1
  rw [hreuse] at hgood
  have hbytes :
      le32 1#32 ++ ecKey (pubBytes interp (keygenIkSec r.ks.coinsB)) ++ sig =
      le32 1#32 ++ ecKey (pubBytes interp (keygenSpkSec r.ks.coinsB)) ++
        realXeddsaSignSym (keygenIkSec r.ks.coinsB) (keygenSpkNonce r.ks.coinsB)
          (ecKey (pubBytes interp (keygenSpkSec r.ks.coinsB))) :=
    Option.some.inj hgood
  have htail :
      ecKey (pubBytes interp (keygenIkSec r.ks.coinsB)) ++ sig =
      ecKey (pubBytes interp (keygenSpkSec r.ks.coinsB)) ++
        realXeddsaSignSym (keygenIkSec r.ks.coinsB) (keygenSpkNonce r.ks.coinsB)
          (ecKey (pubBytes interp (keygenSpkSec r.ks.coinsB))) := by
    have hbytes' :
        le32 1#32 ++ (ecKey (pubBytes interp (keygenIkSec r.ks.coinsB)) ++ sig) =
        le32 1#32 ++ (ecKey (pubBytes interp (keygenSpkSec r.ks.coinsB)) ++
          realXeddsaSignSym (keygenIkSec r.ks.coinsB) (keygenSpkNonce r.ks.coinsB)
            (ecKey (pubBytes interp (keygenSpkSec r.ks.coinsB)))) := by
      simpa only [List.append_assoc] using hbytes
    exact List.append_cancel_left hbytes'
  have hec : ecKey (pubBytes interp (keygenIkSec r.ks.coinsB)) =
      ecKey (pubBytes interp (keygenSpkSec r.ks.coinsB)) := by
    rcases hlen with hsig | hpk
    · exact (List.append_inj' htail (by rw [hsig, realXeddsaSignSym_length])).1
    · exact (List.append_inj htail (by simp [ecKey, hpk])).1
  exact (List.cons.inj hec).2

theorem public_secret_exfil_spec_half (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf (FitsPublicSecretExfil elf) [] := by
  intro interp r ⟨hwf, hexfil, hne⟩
  refine ⟨hwf, fun _ _ hexp => hne ?_⟩
  have hgood := (bobPublicMatches_of_explained_nil hexp).1
  rw [hexfil] at hgood
  exact Option.some.inj hgood

theorem fips203_vs_round3_kyber_spec_half (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf (FitsWrongKyberVariant elf) [] := by
  intro interp r ⟨hwf, hbad⟩
  refine ⟨hwf, fun _ _ hexp => hbad ?_⟩
  have hgood := (bobPublicMatches_of_explained_nil hexp).2.2.2.1
  dsimp only [realOpaqueSem] at hgood
  exact hgood

/-- Combined `SpecHalf` bundle for all 5 flagship `keygen` mutant bug classes against
`cliCompShapeKeygen` (refuting both `SignalSessionSecureKeygen` and `SignalSessionSecureFull`). -/
theorem keygen_mutant_spec_witnesses (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf (FitsBadIdentityPub elf) [] ∧
    (cliCompShapeKeygen elf).SpecHalf (FitsCorruptedSpkSig elf) [] ∧
    (cliCompShapeKeygen elf).SpecHalf (FitsRngCoinReuse elf) [] ∧
    (cliCompShapeKeygen elf).SpecHalf (FitsPublicSecretExfil elf) [] ∧
    (cliCompShapeKeygen elf).SpecHalf (FitsWrongKyberVariant elf) [] :=
  ⟨unclamped_or_weak_x25519_spec_half elf,
   corrupted_xeddsa_sig_spec_half elf,
   rng_coin_reuse_spec_half elf,
   public_secret_exfil_spec_half elf,
   fips203_vs_round3_kyber_spec_half elf⟩

end Symbolic.BugInjection.KeygenMutants
