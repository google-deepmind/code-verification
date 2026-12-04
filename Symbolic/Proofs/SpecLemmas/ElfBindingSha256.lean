/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.ElfBinding
public import Symbolic.Proofs.SpecLemmas.ElfBindingProofDefs -- proof-setup: allow-public-import

/-!
# Placed CLI SHA-256 Guard Bridge Helpers

**Checked by Lean.** Pure and placed helper lemmas discharging `Sha256AgreesOnInput` at
`W.C.F = sha256Compress` and lifting `ExternContractsHoldCli`, `HooksMatchInterpretation`,
`HooksMatchPlaced`, `initDirs`, and `ValidCall` across `withRealSha256Interp` / `withRealSha256`.
-/

public section

set_option autoImplicit false

namespace DY.Libsignal.Composed.Refinement.Cli

open Arm64 Arm64.Process
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.Composed.Refinement
open CryptoVerification.SignalSession (CliHooks)

/-- Replaces `W.C.F` with the FIPS 180-4 SHA-256 block compression function
`CryptoVerification.LibsignalSpqrV1.sha256Compress` executed by the linked ELF code. -/
@[expose] def withRealSha256 (W : CliHooks) : CliHooks :=
  { W with C := { W.C with F := CryptoVerification.LibsignalSpqrV1.sha256Compress } }

/-- Per-call domain guard requiring that on any spec-domain transition matching `i`, the model
transition at `W.C.F` agrees with `CryptoVerification.LibsignalSpqrV1.sha256Compress`
(`withRealSha256 W`). -/
abbrev Sha256AgreesOnInput (W : CliHooks)
    (i : CryptoVerification.SignalSession.Inputs) : Prop :=
  ElfGuard.ModelAgreesOnInput ⟨W.C, W.Q⟩ ⟨(withRealSha256 W).C, (withRealSha256 W).Q⟩ i

/-- When `W.C.F` already equals `sha256Compress`, `withRealSha256 W` is `W` itself. -/
theorem withRealSha256_eq_self_of_eq {W : CliHooks}
    (hF : W.C.F = CryptoVerification.LibsignalSpqrV1.sha256Compress) :
    withRealSha256 W = W := by
  cases W with
  | mk C Q =>
    cases C
    dsimp only at hF
    subst hF
    rfl

/-- At `W.C.F = sha256Compress`, the per-call domain guard `Sha256AgreesOnInput W i` is
equivalent to `True`. -/
theorem sha256AgreesOnInput_iff_true_of_eq {W : CliHooks}
    (hF : W.C.F = CryptoVerification.LibsignalSpqrV1.sha256Compress)
    (i : CryptoVerification.SignalSession.Inputs) :
    Sha256AgreesOnInput W i ↔ True := by
  unfold Sha256AgreesOnInput ElfGuard.ModelAgreesOnInput
  rw [withRealSha256_eq_self_of_eq hF]
  simp

/-- When `W` satisfies all 9 closed primitive equations of `realCliHooks`, `W` equals
`realCliHooks`. -/
theorem eq_realCliHooks_of_eqs {W : CliHooks}
    (hF : W.C.F = CryptoVerification.LibsignalSpqrV1.sha256Compress)
    (hE : W.C.E = CryptoGames.AES256.aes256Enc)
    (hD : W.C.D = CryptoGames.AES256.aes256Dec)
    (hX : W.C.X = CryptoGames.RFC7748.x25519Ref)
    (hPub : W.C.pubKey = CryptoGames.RFC7748.x25519PubFromSecretRef)
    (hF512 : W.Q.F512 = CryptoGames.SHA512.sha512CompressState)
    (hEnc : W.Q.encaps = CryptoGames.MLKEM.kyber1024EncapsVec)
    (hDec : W.Q.decaps = CryptoGames.MLKEM.kyber1024DecapsVec)
    (hK : W.Q.K = CryptoGames.MLKEM.mlkem768Incremental) :
    W = realCliHooks := by
  rcases W with ⟨⟨_, _, _, _, _⟩, ⟨_, _, _, _⟩⟩
  dsimp only at hF hE hD hX hPub hF512 hEnc hDec hK
  subst hF hE hD hX hPub hF512 hEnc hDec hK
  rfl

/-- At `W = realCliHooks`, the per-call domain guard `RealHooksAgreeOnInput W i` is equivalent
to `True`. -/
theorem realHooksAgreeOnInput_iff_true_of_eq {W : CliHooks}
    (hW : W = realCliHooks)
    (i : CryptoVerification.SignalSession.Inputs) :
    RealHooksAgreeOnInput W i ↔ True := by
  subst hW
  refine iff_true_intro ⟨fun _ _ _ _ _ hdom _ _ => ⟨rfl, hdom⟩, ?_⟩
  unfold ElfGuard.ModelAgreesOnInput
  simp

/-- At `W = realCliHooks`, `elfRelGuarded` equals the unguarded `runFnToRelation` of `cliRun`. -/
theorem elfRel_eq_runFnToRelation_of_eq
    (elf : ElfImage) (interp : ExternInterpretation)
    {W : CliHooks} (hW : W = realCliHooks) :
    elfRelGuarded elf interp W =
      runFnToRelation (CryptoVerification.SignalSession.cliRun elf) := by
  funext i o
  exact propext (and_iff_left ((realHooksAgreeOnInput_iff_true_of_eq hW i).mpr trivial))

/-- Overrides `sha256CompressSymbol` on 2-argument calls in `interp` with `sha256Compress`,
leaving all other symbols (and malformed argument lists) unchanged. -/
noncomputable def withRealSha256Interp (interp : ExternInterpretation) : ExternInterpretation :=
  fun sym args =>
    if sym = DY.Libsignal.Refinement.sha256CompressSymbol then
      match args with
      | [st_b, blk] =>
        some (DY.Libsignal.Refinement.shaStateBytes
          (CryptoVerification.LibsignalSpqrV1.sha256Compress
            (DY.Libsignal.Refinement.shaStateOfBytes st_b) blk))
      | _ => interp sym args
    else interp sym args

private theorem withRealSha256Interp_ne (interp : ExternInterpretation) {sym : String}
    (hne : sym ≠ DY.Libsignal.Refinement.sha256CompressSymbol)
    (args : List CryptoProofLib.Refinement.ByteString) :
    withRealSha256Interp interp sym args = interp sym args := by
  simp [withRealSha256Interp, hne]

private theorem word32_of_le_mod_div (w : BitVec 32) :
    BitVec.ofNat 32
      (w.toNat % 256 + 256 * (w.toNat >>> 8 % 256) +
        65536 * (w.toNat >>> 16 % 256) + 16777216 * (w.toNat >>> 24 % 256)) = w := by
  apply BitVec.eq_of_toNat_eq
  have hw : w.toNat < 4294967296 := w.isLt
  simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- Decoding `shaStateBytes s` with `shaStateOfBytes` recovers `s`. -/
theorem shaStateOfBytes_shaStateBytes (s : CryptoGames.HMAC.ShaState) :
    DY.Libsignal.Refinement.shaStateOfBytes (DY.Libsignal.Refinement.shaStateBytes s) = s := by
  rcases s with ⟨l, hl⟩
  rcases l with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | tl⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hl)
  apply List.Vector.eq
  simp [DY.Libsignal.Refinement.shaStateBytes, DY.Libsignal.Refinement.shaStateOfBytes,
    List.Vector.toList, List.Vector.ofFn, List.getD_eq_getElem?_getD, word32_of_le_mod_div]
  rfl

/-- `sha256CompressFunction (withRealSha256Interp interp)` equals `sha256Compress`. -/
theorem sha256CompressFunction_withRealSha256Interp (interp : ExternInterpretation) :
    DY.Libsignal.Refinement.sha256CompressFunction (withRealSha256Interp interp) =
      CryptoVerification.LibsignalSpqrV1.sha256Compress := by
  funext st blk
  simp [DY.Libsignal.Refinement.sha256CompressFunction, withRealSha256Interp,
    shaStateOfBytes_shaStateBytes]

/-- `HooksMatchInterpretation` lifts from `(interp, W)` to `(withRealSha256Interp interp, withRealSha256 W)`. -/
theorem hooksMatchInterpretation_withRealSha256 {interp : ExternInterpretation} {W : CliHooks}
    (h : HooksMatchInterpretation interp W) :
    HooksMatchInterpretation (withRealSha256Interp interp) (withRealSha256 W) := by
  refine ⟨(sha256CompressFunction_withRealSha256Interp interp).symm, ?_⟩
  rcases h with ⟨_, hE, hD, hX, hPub, hEnc, hDec⟩
  refine ⟨fun p k iv hk hiv => ?_, fun c k iv hk hiv => ?_, fun a b => ?_, fun a => ?_,
    fun pk rand => ?_, fun sk ct => ?_⟩
  · rw [withRealSha256Interp_ne interp (by decide)]; exact hE p k iv hk hiv
  · rw [withRealSha256Interp_ne interp (by decide)]; exact hD c k iv hk hiv
  · rw [withRealSha256Interp_ne interp (by decide)]; exact hX a b
  · rw [withRealSha256Interp_ne interp (by decide)]; exact hPub a
  · rw [withRealSha256Interp_ne interp (by decide)]; exact hEnc pk rand
  · rw [withRealSha256Interp_ne interp (by decide)]; exact hDec sk ct

/-- `HooksMatchPlaced` lifts from `(interp, W)` to `(withRealSha256Interp interp, withRealSha256 W)`. -/
theorem hooksMatchPlaced_withRealSha256 {interp : ExternInterpretation} {W : CliHooks}
    (h : HooksMatchPlaced interp W) :
    HooksMatchPlaced (withRealSha256Interp interp) (withRealSha256 W) :=
  ⟨hooksMatchInterpretation_withRealSha256 h.1, h.2.1, h.2.2⟩

/-- `ExternContractsHoldCli` is preserved by `withRealSha256Interp`. -/
theorem externContractsHoldCli_withRealSha256Interp {interp : ExternInterpretation}
    (h : ExternContractsHoldCli interp) :
    ExternContractsHoldCli (withRealSha256Interp interp) := by
  rcases h with ⟨hlaws, hcanon, htor⟩
  have hne_ag : DY.Libsignal.Refinement.x25519AgreementSymbol ≠
      DY.Libsignal.Refinement.sha256CompressSymbol := by decide
  have hne_pk : DY.Libsignal.Refinement.x25519PublicKeySymbol ≠
      DY.Libsignal.Refinement.sha256CompressSymbol := by decide
  have hne_ts : DY.Libsignal.Refinement.x25519TorsionSymbol ≠
      DY.Libsignal.Refinement.sha256CompressSymbol := by decide
  have hne_enc : DY.Libsignal.Refinement.aesCbcEncryptSymbol ≠
      DY.Libsignal.Refinement.sha256CompressSymbol := by decide
  have hne_dec : DY.Libsignal.Refinement.aesCbcDecryptSymbol ≠
      DY.Libsignal.Refinement.sha256CompressSymbol := by decide
  have hne_hm : DY.Libsignal.PQXDH.Refinement.libcruxHmacSymbol ≠
      DY.Libsignal.Refinement.sha256CompressSymbol := by decide
  have hts : DY.Libsignal.Refinement.torsionShift (withRealSha256Interp interp) =
      DY.Libsignal.Refinement.torsionShift interp := by
    funext point t
    simp only [DY.Libsignal.Refinement.torsionShift, withRealSha256Interp_ne interp hne_ts]
  refine ⟨?_, ?_, ?_⟩
  · refine
      { x25519_agreement_commutes := fun a b => by
          simp only [withRealSha256Interp_ne interp hne_ag, withRealSha256Interp_ne interp hne_pk]
          exact hlaws.x25519_agreement_commutes a b
        x25519_agreement_length := fun s p => by
          simp only [withRealSha256Interp_ne interp hne_ag]
          exact hlaws.x25519_agreement_length s p
        x25519_public_key_length := fun s => by
          simp only [withRealSha256Interp_ne interp hne_pk]
          exact hlaws.x25519_public_key_length s
        x25519_agreement_reads_u_coordinate := fun s p p' hp hp' hu => by
          simp only [withRealSha256Interp_ne interp hne_ag]
          exact hlaws.x25519_agreement_reads_u_coordinate s p p' hp hp' hu
        x25519_agreement_torsion_invariant := fun s p t => by
          simp only [hts, withRealSha256Interp_ne interp hne_ag]
          exact hlaws.x25519_agreement_torsion_invariant s p t
        x25519_agreement_zero_iff_low_order := fun s p hs hp => by
          simp only [withRealSha256Interp_ne interp hne_ag]
          exact hlaws.x25519_agreement_zero_iff_low_order s p hs hp
        x25519_public_key_not_low_order := fun s hs => by
          simp only [withRealSha256Interp_ne interp hne_pk]
          exact hlaws.x25519_public_key_not_low_order s hs
        aes_cbc_decrypt_inverts_encrypt := fun pt k iv => by
          simp only [withRealSha256Interp_ne interp hne_dec, withRealSha256Interp_ne interp hne_enc]
          exact hlaws.aes_cbc_decrypt_inverts_encrypt pt k iv
        aes_cbc_encrypt_of_decrypt := fun c k iv p hk hiv hd => by
          simp only [withRealSha256Interp_ne interp hne_dec] at hd
          simp only [withRealSha256Interp_ne interp hne_enc]
          exact hlaws.aes_cbc_encrypt_of_decrypt c k iv p hk hiv hd
        hmac_tag_length := fun k d t ht => by
          simp only [withRealSha256Interp_ne interp hne_hm] at ht
          exact hlaws.hmac_tag_length k d t ht }
  · intro s
    simp only [withRealSha256Interp_ne interp hne_pk]
    exact hcanon s
  · intro s t k hk hu1 hu2
    simp only [hts, withRealSha256Interp_ne interp hne_pk] at hu1 hu2
    exact htor s t k hk hu1 hu2

/-- `initDirs` does not consult `sha256CompressSymbol`, so it is invariant under `withRealSha256Interp`. -/
theorem initDirs_withRealSha256Interp (interp : ExternInterpretation) (r : ProtocolSetup) :
    initDirs (withRealSha256Interp interp) r = initDirs interp r := by
  have hne_pk : DY.Libsignal.Refinement.x25519PublicKeySymbol ≠
      DY.Libsignal.Refinement.sha256CompressSymbol := by decide
  have hpub : pubBytes (withRealSha256Interp interp) = pubBytes interp := by
    funext b
    simp only [pubBytes, withRealSha256Interp_ne interp hne_pk]
  funext p
  simp only [initDirs, commonFiles, bobPreKeyFiles, hpub]

/-- `ValidCall` does not consult `sha256CompressSymbol`, so it is invariant under `withRealSha256Interp`. -/
theorem validCall_withRealSha256Interp (interp : ExternInterpretation) (r : ProtocolSetup)
    (t : CliTurn) (c : CliCall) :
    ValidCall (withRealSha256Interp interp) r t c ↔ ValidCall interp r t c := by
  have hne_pk : DY.Libsignal.Refinement.x25519PublicKeySymbol ≠
      DY.Libsignal.Refinement.sha256CompressSymbol := by decide
  have hpub : pubBytes (withRealSha256Interp interp) = pubBytes interp := by
    funext b
    simp only [pubBytes, withRealSha256Interp_ne interp hne_pk]
  unfold ValidCall HonestBundleFiles HonestBundle
  cases c.cmd <;> simp only [hpub]

end DY.Libsignal.Composed.Refinement.Cli
