/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.DefsI0

/-!
# Cryptographic Laws and Satisfiability for `evictedI0`

Proves `ExternContractsHoldCli evictedI0`, `HooksMatchInterpretation evictedI0 evictedHooks0`,
and satisfiability of `evictedCompFitsPinned` for `EvictedChainSkippedKeyCli`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.I0Laws

open DY.X25519 (isLowOrderKey lowOrderUs uCoord leValue p25519)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement
  (x25519PublicKeySymbol x25519AgreementSymbol x25519TorsionSymbol torsionShift
   aesCbcEncryptSymbol aesCbcDecryptSymbol sha256CompressSymbol ExternCryptoLawsHold)
open DY.Libsignal.PQXDH.Refinement
  (kyberEncapsSymbol kyberDecapsSymbol
   mlkem768Encaps1Symbol libcruxHmacSymbol X25519TorsionShiftsRejected)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup ProtocolSetupWF gamma gamma' randTerm setupRandomsAt setupPublic secretBytes
   X25519PubCanonical kyberEncapsBytes kyberDecapsBytes concretizeRandom concretizeKemPk
   concretizeSign concretizeAll slice)
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli HooksMatchInterpretation HooksMatchPlaced)
open Symbolic.BugInjection (PQXDHSpqrSetup TorsionShiftsRecorded fillFresh fillFresh_ne_11_17)
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0
  (compDefaultPub compDefaultDh compKyberEncaps compKyberDecaps compKyberCt0 compKyberCt1
   compKyberCt2 compDefaultKyberCt compKyberSs0 compKyberSs1 compKyberSs2 compDefaultKyberSs
   compToEdwards compTorsionFree compHmac)
open Symbolic.BugInjection.Proofs.Common443.CompI0Laws
  (leBytes_length compHmac_length compI0_kyberCorrectOn
   compAesDec_compAesPerm compAesPerm_of_compAesDec compAesPerm_length)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsShaRows (evictedSha256)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsI0
  (evictedPubOfIdx evictedPubOfOpt evictedSecretIdx evictedPointIdxOfU evictedPointIdx
   evictedDhByIdx evictedLookupPub evictedLookupDh
   evictedAesBlock evictedAesPerm evictedAesDec evictedAesPermFast evictedMlkem768Encaps1
   evictedI0 evictedHooks0 evictedRecordsI0 evictedCompFitsPinned
   evictedAesPt0 evictedAesK0 evictedAesIv0 evictedAesCt0
   evictedAesPt1 evictedAesK1 evictedAesIv1 evictedAesCt1
   evictedAesPt2 evictedAesK2 evictedAesIv2 evictedAesCt2
   evictedAesPt3 evictedAesK3 evictedAesIv3 evictedAesCt3
   evictedAesPt4 evictedAesK4 evictedAesIv4 evictedAesCt4
   evictedAesPt5 evictedAesK5 evictedAesIv5 evictedAesCt5
   evictedAesPt6 evictedAesK6 evictedAesIv6 evictedAesCt6
   evictedAesPt7 evictedAesK7 evictedAesIv7 evictedAesCt7
   evictedAesPt8 evictedAesK8 evictedAesIv8 evictedAesCt8
   evictedAesPt9 evictedAesK9 evictedAesIv9 evictedAesCt9
   evictedAesPt10 evictedAesK10 evictedAesIv10 evictedAesCt10
   evictedAesPt11 evictedAesK11 evictedAesIv11 evictedAesCt11)

theorem evictedI0_publicKey (sk : HwBytes) :
    evictedI0 x25519PublicKeySymbol [sk] = some (evictedLookupPub sk) := rfl
theorem evictedI0_agreement (sk pk : HwBytes) :
    evictedI0 x25519AgreementSymbol [sk, pk] = some (evictedLookupDh sk pk) := rfl
theorem evictedI0_aesEncrypt (text k iv : HwBytes) :
    evictedI0 aesCbcEncryptSymbol [text, k, iv] = some (evictedAesPerm k iv text) := rfl
theorem evictedI0_aesDecrypt (ct k iv : HwBytes) :
    evictedI0 aesCbcDecryptSymbol [ct, k, iv] = evictedAesDec k iv ct := rfl
theorem evictedI0_kyberEncaps (pk rand : HwBytes) :
    evictedI0 kyberEncapsSymbol [pk, rand] = some (compKyberEncaps rand) := rfl
theorem evictedI0_hmac (k d : HwBytes) :
    evictedI0 libcruxHmacSymbol [k, d] = some (compHmac k d) := rfl
theorem evictedI0_sha256Compress (st blk : HwBytes) :
    evictedI0 sha256CompressSymbol [st, blk] = some (evictedSha256 st blk) := rfl

theorem evictedPubOfOpt_lt_p25519 : ∀ o : Option (Fin 16),
    leValue ((evictedPubOfOpt o).map BitVec.toNat) < p25519
  | none => by decide
  | some i => by revert i; decide

theorem evictedLookupPub_lt_p25519 (s : HwBytes) :
    leValue ((evictedLookupPub s).map BitVec.toNat) < p25519 :=
  evictedPubOfOpt_lt_p25519 (evictedSecretIdx s)

theorem evictedPubOfOpt_not_lowOrder : ∀ o : Option (Fin 16),
    isLowOrderKey ((evictedPubOfOpt o).map BitVec.toNat) = false
  | none => by decide
  | some i => by revert i; decide

theorem evictedLookupPub_not_lowOrder (s : HwBytes) :
    isLowOrderKey ((evictedLookupPub s).map BitVec.toNat) = false :=
  evictedPubOfOpt_not_lowOrder (evictedSecretIdx s)

theorem evictedPointIdx_evictedPubOfOpt : ∀ o : Option (Fin 16),
    evictedPointIdx (evictedPubOfOpt o) = o
  | none => by decide
  | some i => by revert i; decide

theorem evictedPointIdx_evictedLookupPub (s : HwBytes) :
    evictedPointIdx (evictedLookupPub s) = evictedSecretIdx s :=
  evictedPointIdx_evictedPubOfOpt (evictedSecretIdx s)

theorem evictedDhByIdx_comm (i j : Fin 16) : evictedDhByIdx i j = evictedDhByIdx j i := by
  revert i j; decide

theorem evictedLookupDh_comm (a b : HwBytes) :
    evictedLookupDh a (evictedLookupPub b) = evictedLookupDh b (evictedLookupPub a) := by
  unfold evictedLookupDh
  rw [evictedLookupPub_not_lowOrder, evictedLookupPub_not_lowOrder,
      evictedPointIdx_evictedLookupPub, evictedPointIdx_evictedLookupPub]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases evictedSecretIdx a <;> cases evictedSecretIdx b <;>
    first | rfl | exact evictedDhByIdx_comm _ _

theorem evictedDhByIdx_ne_zero (i j : Fin 16) :
    evictedDhByIdx i j ≠ List.replicate 32 0#8 := by
  revert i j; decide

theorem evictedLookupDh_ne_zero_of_not_lowOrder (s p : HwBytes)
    (hlo : isLowOrderKey (p.map BitVec.toNat) = false) :
    evictedLookupDh s p ≠ List.replicate 32 0#8 := by
  unfold evictedLookupDh; rw [hlo]; simp only [Bool.false_eq_true, ↓reduceIte]
  cases evictedSecretIdx s <;> cases evictedPointIdx p <;> dsimp only <;>
    first | exact evictedDhByIdx_ne_zero _ _ | decide

theorem torsionShift_evictedI0 (p : HwBytes) (t : Fin 8) :
    torsionShift evictedI0 p t = p := by
  unfold torsionShift; split <;> rfl

theorem evictedAesDec_evictedAesPerm (k iv text : HwBytes) :
    evictedAesDec k iv (evictedAesPerm k iv text) = some text :=
  compAesDec_compAesPerm k iv text

theorem evictedAesPerm_of_evictedAesDec {k iv ct pt : HwBytes}
    (hdec : evictedAesDec k iv ct = some pt) :
    evictedAesPerm k iv pt = ct :=
  compAesPerm_of_compAesDec hdec

theorem evictedAesPerm_length (k iv text : HwBytes) :
    (evictedAesPerm k iv text).length = 16 * (text.length / 16 + 1) :=
  compAesPerm_length k iv text

theorem evictedAesPerm_pt0 :
    evictedAesPerm evictedAesK0 evictedAesIv0 evictedAesPt0 = evictedAesCt0 := by
  decide +kernel

theorem evictedAesPerm_pt1 :
    evictedAesPerm evictedAesK1 evictedAesIv1 evictedAesPt1 = evictedAesCt1 := by
  decide +kernel

theorem evictedAesPerm_pt2 :
    evictedAesPerm evictedAesK2 evictedAesIv2 evictedAesPt2 = evictedAesCt2 := by
  decide +kernel

theorem evictedAesPerm_pt3 :
    evictedAesPerm evictedAesK3 evictedAesIv3 evictedAesPt3 = evictedAesCt3 := by
  decide +kernel

theorem evictedAesPerm_pt4 :
    evictedAesPerm evictedAesK4 evictedAesIv4 evictedAesPt4 = evictedAesCt4 := by
  decide +kernel

theorem evictedAesPerm_pt5 :
    evictedAesPerm evictedAesK5 evictedAesIv5 evictedAesPt5 = evictedAesCt5 := by
  decide +kernel

theorem evictedAesPerm_pt6 :
    evictedAesPerm evictedAesK6 evictedAesIv6 evictedAesPt6 = evictedAesCt6 := by
  decide +kernel

theorem evictedAesPerm_pt7 :
    evictedAesPerm evictedAesK7 evictedAesIv7 evictedAesPt7 = evictedAesCt7 := by
  decide +kernel

theorem evictedAesPerm_pt8 :
    evictedAesPerm evictedAesK8 evictedAesIv8 evictedAesPt8 = evictedAesCt8 := by
  decide +kernel

theorem evictedAesPerm_pt9 :
    evictedAesPerm evictedAesK9 evictedAesIv9 evictedAesPt9 = evictedAesCt9 := by
  decide +kernel

theorem evictedAesPerm_pt10 :
    evictedAesPerm evictedAesK10 evictedAesIv10 evictedAesPt10 = evictedAesCt10 := by
  decide +kernel

theorem evictedAesPerm_pt11 :
    evictedAesPerm evictedAesK11 evictedAesIv11 evictedAesPt11 = evictedAesCt11 := by
  decide +kernel

theorem evictedAesPermFast_eq (k iv text : HwBytes) :
    evictedAesPermFast k iv text = evictedAesPerm k iv text := by
  unfold evictedAesPermFast
  by_cases h0 : (k == evictedAesK0 && iv == evictedAesIv0 && text == evictedAesPt0) = true
  · simp only [h0, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at h0
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h0; exact evictedAesPerm_pt0.symm
  simp only [h0]
  by_cases h1 : (k == evictedAesK1 && iv == evictedAesIv1 && text == evictedAesPt1) = true
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h1; exact evictedAesPerm_pt1.symm
  simp only [h1]
  by_cases h2 : (k == evictedAesK2 && iv == evictedAesIv2 && text == evictedAesPt2) = true
  · simp only [h2, Bool.false_eq_true, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at h2
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2; exact evictedAesPerm_pt2.symm
  simp only [h2]
  by_cases h3 : (k == evictedAesK3 && iv == evictedAesIv3 && text == evictedAesPt3) = true
  · simp only [h3, Bool.false_eq_true, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at h3
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h3; exact evictedAesPerm_pt3.symm
  simp only [h3]
  by_cases h4 : (k == evictedAesK4 && iv == evictedAesIv4 && text == evictedAesPt4) = true
  · simp only [h4, Bool.false_eq_true, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at h4
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h4; exact evictedAesPerm_pt4.symm
  simp only [h4]
  by_cases h5 : (k == evictedAesK5 && iv == evictedAesIv5 && text == evictedAesPt5) = true
  · simp only [h5, Bool.false_eq_true, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at h5
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h5; exact evictedAesPerm_pt5.symm
  simp only [h5]
  by_cases h6 : (k == evictedAesK6 && iv == evictedAesIv6 && text == evictedAesPt6) = true
  · simp only [h6, Bool.false_eq_true, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at h6
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h6; exact evictedAesPerm_pt6.symm
  simp only [h6]
  by_cases h7 : (k == evictedAesK7 && iv == evictedAesIv7 && text == evictedAesPt7) = true
  · simp only [h7, Bool.false_eq_true, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at h7
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h7; exact evictedAesPerm_pt7.symm
  simp only [h7]
  by_cases h8 : (k == evictedAesK8 && iv == evictedAesIv8 && text == evictedAesPt8) = true
  · simp only [h8, Bool.false_eq_true, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at h8
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h8; exact evictedAesPerm_pt8.symm
  simp only [h8]
  by_cases h9 : (k == evictedAesK9 && iv == evictedAesIv9 && text == evictedAesPt9) = true
  · simp only [h9, Bool.false_eq_true, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at h9
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h9; exact evictedAesPerm_pt9.symm
  simp only [h9]
  by_cases h10 : (k == evictedAesK10 && iv == evictedAesIv10 && text == evictedAesPt10) = true
  · simp only [h10, Bool.false_eq_true, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at h10
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h10; exact evictedAesPerm_pt10.symm
  simp only [h10]
  by_cases h11 : (k == evictedAesK11 && iv == evictedAesIv11 && text == evictedAesPt11) = true
  · simp only [h11, Bool.false_eq_true, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at h11
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h11; exact evictedAesPerm_pt11.symm
  simp only [h11, Bool.false_eq_true, ↓reduceIte]

theorem evictedI0_cryptoEquationsHold : ExternCryptoLawsHold evictedI0 where
  x25519_agreement_commutes a b := by
    simp only [evictedI0_publicKey, evictedI0_agreement, Option.getD_some]
    exact congrArg some (evictedLookupDh_comm a b)
  x25519_agreement_length a p := by simp [evictedI0_agreement, DefsI0.evictedLookupDh_length]
  x25519_public_key_length a := by simp [evictedI0_publicKey, DefsI0.evictedLookupPub_length]
  x25519_agreement_reads_u_coordinate a b b' hb hb' hu := by
    simp only [evictedI0_agreement]; congr 1
    have hl : isLowOrderKey (b.map BitVec.toNat) = isLowOrderKey (b'.map BitVec.toNat) := by
      simp only [isLowOrderKey, List.length_map, hb, hb']
      exact congrArg (fun u => (32 == 32 && lowOrderUs.contains u)) hu
    have hp : evictedPointIdx b = evictedPointIdx b' := by simp only [evictedPointIdx, hb, hb', hu]
    unfold evictedLookupDh; rw [hl, hp]
  x25519_agreement_torsion_invariant secret point t := by
    rw [torsionShift_evictedI0]
  x25519_agreement_zero_iff_low_order a b _ _ := by
    rw [evictedI0_agreement, Option.getD_some]
    cases h : isLowOrderKey (b.map BitVec.toNat)
    · simp only [Bool.false_eq_true, iff_false]; exact evictedLookupDh_ne_zero_of_not_lowOrder a b h
    · unfold evictedLookupDh; simp [h]
  x25519_public_key_not_low_order a _ := by simp [evictedI0_publicKey, evictedLookupPub_not_lowOrder]
  aes_cbc_decrypt_inverts_encrypt plaintext key iv := by
    rw [evictedI0_aesEncrypt, evictedI0_aesDecrypt, Option.getD_some]
    exact evictedAesDec_evictedAesPerm key iv plaintext
  aes_cbc_encrypt_of_decrypt c k iv p _ _ h := by
    rw [evictedI0_aesDecrypt] at h; rw [evictedI0_aesEncrypt]
    exact congrArg some (evictedAesPerm_of_evictedAesDec h)
  hmac_tag_length k d t h := by
    rw [evictedI0_hmac, Option.some.injEq] at h; rw [← h]; exact compHmac_length k d

theorem evictedI0_pubCanonical : X25519PubCanonical evictedI0 := by
  intro s; rw [evictedI0_publicKey, Option.getD_some]; exact evictedLookupPub_lt_p25519 s

theorem evictedI0_torsionShiftsRejected : X25519TorsionShiftsRejected evictedI0 := by
  intro s t k _ hu hne _
  rw [torsionShift_evictedI0] at hu
  exact hne hu

theorem evictedI0_externContractsHoldCli : ExternContractsHoldCli evictedI0 :=
  ⟨evictedI0_cryptoEquationsHold, evictedI0_pubCanonical, evictedI0_torsionShiftsRejected⟩

theorem evictedI0_hooksAgree : HooksMatchInterpretation evictedI0 evictedHooks0 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p k iv _ _; rfl
  · intro c k iv _ _; rfl
  · intro a b; rfl
  · intro a; rfl
  · intro pk rand
    rw [evictedI0_kyberEncaps]
    exact congrArg some (List.take_append_drop 1568 (compKyberEncaps rand.toList)).symm
  · intro sk ct; rfl

theorem evictedI0_hooksAgreePlaced : HooksMatchPlaced evictedI0 evictedHooks0 :=
  ⟨evictedI0_hooksAgree, rfl, rfl⟩

theorem evictedI0_kyberCorrectOn (r : ProtocolSetup) (cts : List HwBytes) :
    ∀ ct ∈ cts, ∀ e ss, e.length = 32 → kyberEncapsBytes evictedI0 r e = some (ct, ss) →
      kyberDecapsBytes evictedI0 r ct = some ss :=
  compI0_kyberCorrectOn r cts

theorem evictedI0_gamma_randTerm_pos (w : PQXDHSpqrSetup) (i n : Nat) (hn : n ≠ 0) :
    gamma evictedI0 w.compSem w.compGhost (randTerm i n) = w.compGhost.σ i n := by
  unfold gamma gamma'; conv => lhs; unfold randTerm
  rw [DY.Bytes.rec_eq (concretizeRandom w.compGhost) (concretizeAll evictedI0 w.compSem w.compGhost)]
  simp only [concretizeRandom, hn, ite_false]; rfl

theorem evictedI0_gamma_kemPk (w : PQXDHSpqrSetup) (sk : DY.Bytes) :
    gamma evictedI0 w.compSem w.compGhost (DY.PQKem.kemPk sk) =
      w.compSem.kemPk (gamma evictedI0 w.compSem w.compGhost sk) := by
  unfold gamma gamma'
  show ((({sk} : DY.PQKem.Pk.SubF DY.Bytes).pack).rec (concretizeAll evictedI0 w.compSem w.compGhost)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeKemPk w.compSem) (concretizeAll evictedI0 w.compSem w.compGhost)]; rfl

theorem evictedI0_gamma_sign (w : PQXDHSpqrSetup) (sk n m : DY.Bytes) :
    gamma evictedI0 w.compSem w.compGhost (DY.Signature.sign sk n m) =
      w.compSem.sign (gamma evictedI0 w.compSem w.compGhost sk)
        (gamma evictedI0 w.compSem w.compGhost n) (gamma evictedI0 w.compSem w.compGhost m) := by
  unfold gamma gamma'
  show ((({sk, nonce := n, msg := m} : DY.Signature.Sign.SubF DY.Bytes).pack).rec (concretizeAll evictedI0 w.compSem w.compGhost)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeSign w.compSem) (concretizeAll evictedI0 w.compSem w.compGhost)]; rfl

theorem evictedRecordsI0_ne (w : PQXDHSpqrSetup) :
    (evictedRecordsI0 w).alice ≠ (evictedRecordsI0 w).bob := by
  show ("alice" : String) ≠ "bob"; decide

theorem evictedRecordsI0_randomsAt (w : PQXDHSpqrSetup) :
    setupRandomsAt (evictedRecordsI0 w) =
      [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] := by
  rw [Symbolic.Swarm.CREF.b1_setupRandomsAt_eq (evictedRecordsI0 w) (evictedRecordsI0_ne w)]; rfl

theorem evictedCompFitsPinned_sub_fits :
    ∀ iw r, evictedCompFitsPinned iw r →
      Symbolic.BugInjection.Synthetic.Witnesses.EvictedChainSkippedKeyCli.fits iw r := by
  rintro iw r ⟨⟨hc, _, _, _, _, _⟩, hext, hhooks⟩
  exact ⟨hc, hext, hhooks⟩

theorem evictedCompFitsPinned_satisfiable :
    ∃ iw r, evictedCompFitsPinned iw r := by
  let w := Symbolic.BugInjection.Synthetic.Witnesses.EvictedChainSkippedKeyCli.setup
  have hpl : w.Plausible := by decide +kernel
  have hw : w.withOpk = false := rfl
  obtain ⟨ha, hb, hs, hss, hk, hks, hsec, hslice, hnd, _, _⟩ := hpl
  have h5 := Symbolic.Swarm.CREF.b1_setupPublic_5 (evictedRecordsI0 w) (evictedRecordsI0_ne w)
  have h6 := Symbolic.Swarm.CREF.b1_setupPublic_6 (evictedRecordsI0 w) (evictedRecordsI0_ne w)
  have h7 := Symbolic.Swarm.CREF.b1_setupPublic_7 (evictedRecordsI0 w) (evictedRecordsI0_ne w)
  have hR := evictedRecordsI0_randomsAt w
  have o5 : (evictedRecordsI0 w).opaqueBytes (setupPublic (evictedRecordsI0 w) 5) = w.spkSig := by
    rw [h5]; show gamma evictedI0 w.compSem w.compGhost _ = _
    rw [evictedI0_gamma_sign]
    show (if gamma evictedI0 w.compSem w.compGhost (randTerm 11 64) = fillFresh 11 64 then _ else _) = _
    rw [evictedI0_gamma_randTerm_pos w 11 64 (by decide)]
    simp [PQXDHSpqrSetup.compGhost, PQXDHSpqrSetup.fresh]
  have o6 : (evictedRecordsI0 w).opaqueBytes (setupPublic (evictedRecordsI0 w) 6) = w.kyberPk := by
    rw [h6]; show gamma evictedI0 w.compSem w.compGhost _ = _; rw [evictedI0_gamma_kemPk]; rfl
  have o7 : (evictedRecordsI0 w).opaqueBytes (setupPublic (evictedRecordsI0 w) 7) = w.kyberPkSig := by
    rw [h7]; show gamma evictedI0 w.compSem w.compGhost _ = _
    rw [evictedI0_gamma_sign]
    show (if gamma evictedI0 w.compSem w.compGhost (randTerm 17 64) = fillFresh 11 64 then _ else _) = _
    rw [evictedI0_gamma_randTerm_pos w 17 64 (by decide)]
    simp [PQXDHSpqrSetup.compGhost, PQXDHSpqrSetup.fresh, fillFresh_ne_11_17]
  have hwf : ProtocolSetupWF (evictedRecordsI0 w) := by
    refine ⟨evictedRecordsI0_ne w, ?_, ?_, ?_, ?_, ?_, hsec, ?_⟩
    · rw [hR]; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [evictedRecordsI0, PQXDHSpqrSetup.fresh, fillFresh, ha, hb, hs]
    · rw [hR]; simpa [hw, evictedRecordsI0, PQXDHSpqrSetup.fresh] using hnd
    · exact (congrArg List.length o5).trans hss
    · exact (congrArg List.length o6).trans hk
    · exact (congrArg List.length o7).trans hks
    · exact hslice.trans o6.symm
  have hs0 : secretBytes (evictedRecordsI0 w) 0 = w.aliceId := by
    rw [secretBytes, hR]; simp [evictedRecordsI0, PQXDHSpqrSetup.fresh]
  have hs1 : secretBytes (evictedRecordsI0 w) 1 = w.bobId := by
    rw [secretBytes, hR]; simp [evictedRecordsI0, PQXDHSpqrSetup.fresh]
  have hs2 : secretBytes (evictedRecordsI0 w) 2 = w.spk := by
    rw [secretBytes, hR]; simp [evictedRecordsI0, PQXDHSpqrSetup.fresh]
  have hs3 : secretBytes (evictedRecordsI0 w) 3 = fillFresh 11 64 := by
    rw [secretBytes, hR]; simp [evictedRecordsI0, PQXDHSpqrSetup.fresh]
  have hs4 : secretBytes (evictedRecordsI0 w) 4 = fillFresh 16 64 := by
    rw [secretBytes, hR]; simp [evictedRecordsI0, PQXDHSpqrSetup.fresh]
  have hs5 : secretBytes (evictedRecordsI0 w) 5 = fillFresh 17 64 := by
    rw [secretBytes, hR]; simp [evictedRecordsI0, PQXDHSpqrSetup.fresh]
  exact ⟨(evictedI0, evictedHooks0), evictedRecordsI0 w,
    ⟨⟨hwf, rfl, rfl, rfl, rfl, rfl, hs0, hs1, hs2, o5, o6, o7, rfl,
      evictedI0_cryptoEquationsHold, evictedI0_pubCanonical,
      evictedI0_kyberCorrectOn (evictedRecordsI0 w) w.kyberCts⟩,
     rfl, ⟨hs3, hs4, hs5⟩, ⟨rfl, rfl⟩,
     evictedI0_torsionShiftsRejected, fun _ h => nomatch h⟩,
    evictedI0_externContractsHoldCli, evictedI0_hooksAgree⟩

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.I0Laws
