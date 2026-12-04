/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.DefsI0

/-!
# Cryptographic Contracts, Hook Agreement, and Satisfiability of `cliCompFitsPinned`
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.I0Laws

open DY.X25519 (isLowOrderKey lowOrderUs)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement
  (x25519PublicKeySymbol x25519AgreementSymbol x25519TorsionSymbol torsionShift
   aesCbcEncryptSymbol aesCbcDecryptSymbol sha256CompressSymbol ExternCryptoLawsHold)
open DY.Libsignal.PQXDH.Refinement
  (kyberEncapsSymbol kyberDecapsSymbol
   libcruxHmacSymbol X25519TorsionShiftsRejected)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup ProtocolSetupWF gamma gamma' randTerm setupRandomsAt setupPublic secretBytes
   X25519PubCanonical kyberEncapsBytes kyberDecapsBytes concretizeRandom concretizeKemPk
   concretizeSign concretizeAll slice)
open DY.Libsignal.Composed.Refinement.Cli (ExternContractsHoldCli HooksMatchInterpretation HooksMatchPlaced)
open Symbolic.BugInjection (PQXDHSpqrSetup fillFresh fillFresh_ne_11_17)
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0
  (compPointIdx compLookupPub compLookupDh compKyberEncaps compKyberDecaps)
open Symbolic.BugInjection.Proofs.Common443.CompI0Laws
  (leBytes_length compHmac_length compI0_kyberCorrectOn
   compAesDec_compAesPerm compAesPerm_of_compAesDec compAesPerm_length
   compLookupPub_length compLookupPub_lt_p25519 compLookupPub_not_lowOrder
   compLookupDh_comm compLookupDh_length compLookupDh_ne_zero_of_not_lowOrder)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.DefsShaRows (dhRatchetSha256)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.DefsI0
  (dhAesPt0 dhAesK0 dhAesIv0 dhAesC00 dhAesC01
   dhRatchetAesBlock dhRatchetAesInvBlock dhRatchetAesPerm dhRatchetAesDec
   dhRatchetAesPermFast dhRatchetHmac
   dhRatchetI0 dhRatchetHooks0 dhRatchetRecordsI0 cliCompFitsPinned)

theorem dhRatchetI0_publicKey (sk : HwBytes) :
    dhRatchetI0 x25519PublicKeySymbol [sk] = some (compLookupPub sk) := rfl
theorem dhRatchetI0_agreement (sk pk : HwBytes) :
    dhRatchetI0 x25519AgreementSymbol [sk, pk] = some (compLookupDh sk pk) := rfl
theorem dhRatchetI0_torsion (pt : HwBytes) (b : BitVec 8) :
    dhRatchetI0 x25519TorsionSymbol [pt, [b]] = none := rfl
theorem dhRatchetI0_aesEncrypt (text k iv : HwBytes) :
    dhRatchetI0 aesCbcEncryptSymbol [text, k, iv] = some (dhRatchetAesPerm k iv text) := rfl
theorem dhRatchetI0_aesDecrypt (ct k iv : HwBytes) :
    dhRatchetI0 aesCbcDecryptSymbol [ct, k, iv] = dhRatchetAesDec k iv ct := rfl
theorem dhRatchetI0_kyberEncaps (pk rand : HwBytes) :
    dhRatchetI0 kyberEncapsSymbol [pk, rand] = some (compKyberEncaps rand) := rfl
theorem dhRatchetI0_kyberDecaps (sk ct : HwBytes) :
    dhRatchetI0 kyberDecapsSymbol [sk, ct] = some (compKyberDecaps ct) := rfl
theorem dhRatchetI0_hmac (k d : HwBytes) :
    dhRatchetI0 libcruxHmacSymbol [k, d] = some (dhRatchetHmac k d) := rfl
theorem dhRatchetI0_sha256Compress (st blk : HwBytes) :
    dhRatchetI0 sha256CompressSymbol [st, blk] = some (dhRatchetSha256 st blk) := rfl

theorem torsionShift_dhRatchetI0 (p : HwBytes) (t : Fin 8) :
    torsionShift dhRatchetI0 p t = p := by
  unfold torsionShift; split <;> rfl

theorem dhRatchetHmac_length (k d : HwBytes) : (dhRatchetHmac k d).length = 32 := by
  unfold dhRatchetHmac
  split
  · exact leBytes_length 32 _
  · exact compHmac_length k d

theorem dhRatchetAesDec_dhRatchetAesPerm (k iv text : HwBytes) :
    dhRatchetAesDec k iv (dhRatchetAesPerm k iv text) = some text :=
  compAesDec_compAesPerm k iv text

theorem dhRatchetAesPerm_of_dhRatchetAesDec {k iv ct pt : HwBytes}
    (hdec : dhRatchetAesDec k iv ct = some pt) :
    dhRatchetAesPerm k iv pt = ct :=
  compAesPerm_of_compAesDec hdec

theorem dhRatchetAesPerm_length (k iv text : HwBytes) :
    (dhRatchetAesPerm k iv text).length = 16 * (text.length / 16 + 1) :=
  compAesPerm_length k iv text

theorem dhRatchetAesPerm_pt0 :
    dhRatchetAesPerm dhAesK0 dhAesIv0 dhAesPt0 = dhAesC00 ++ dhAesC01 := by
  decide +kernel

theorem dhRatchetAesPermFast_eq (k iv text : HwBytes) :
    dhRatchetAesPermFast k iv text = dhRatchetAesPerm k iv text := by
  unfold dhRatchetAesPermFast
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact dhRatchetAesPerm_pt0.symm
  · rfl

theorem dhRatchetI0_cryptoEquationsHold : ExternCryptoLawsHold dhRatchetI0 where
  x25519_agreement_commutes a b := by
    simp only [dhRatchetI0_publicKey, dhRatchetI0_agreement, Option.getD_some]
    exact congrArg some (compLookupDh_comm a b)
  x25519_agreement_length a p := by simp [dhRatchetI0_agreement, compLookupDh_length]
  x25519_public_key_length a := by simp [dhRatchetI0_publicKey, compLookupPub_length]
  x25519_agreement_reads_u_coordinate a b b' hb hb' hu := by
    simp only [dhRatchetI0_agreement]; congr 1
    have hl : isLowOrderKey (b.map BitVec.toNat) = isLowOrderKey (b'.map BitVec.toNat) := by
      simp only [isLowOrderKey, List.length_map, hb, hb']
      exact congrArg (fun u => (32 == 32 && lowOrderUs.contains u)) hu
    have hp : compPointIdx b = compPointIdx b' := by simp only [compPointIdx, hb, hb', hu]
    unfold compLookupDh; rw [hl, hp]
  x25519_agreement_torsion_invariant secret point t := by
    rw [torsionShift_dhRatchetI0]
  x25519_agreement_zero_iff_low_order a b _ _ := by
    rw [dhRatchetI0_agreement, Option.getD_some]
    cases h : isLowOrderKey (b.map BitVec.toNat)
    · simp only [Bool.false_eq_true, iff_false]; exact compLookupDh_ne_zero_of_not_lowOrder a b h
    · unfold compLookupDh; simp [h]
  x25519_public_key_not_low_order a _ := by simp [dhRatchetI0_publicKey, compLookupPub_not_lowOrder]
  aes_cbc_decrypt_inverts_encrypt plaintext key iv := by
    rw [dhRatchetI0_aesEncrypt, dhRatchetI0_aesDecrypt, Option.getD_some]
    exact dhRatchetAesDec_dhRatchetAesPerm key iv plaintext
  aes_cbc_encrypt_of_decrypt c k iv p _ _ h := by
    rw [dhRatchetI0_aesDecrypt] at h; rw [dhRatchetI0_aesEncrypt]
    exact congrArg some (dhRatchetAesPerm_of_dhRatchetAesDec h)
  hmac_tag_length k d t h := by
    rw [dhRatchetI0_hmac, Option.some.injEq] at h; rw [← h]; exact dhRatchetHmac_length k d

theorem dhRatchetI0_pubCanonical : X25519PubCanonical dhRatchetI0 := by
  intro s; rw [dhRatchetI0_publicKey, Option.getD_some]; exact compLookupPub_lt_p25519 s

theorem dhRatchetI0_torsionShiftsRejected : X25519TorsionShiftsRejected dhRatchetI0 := by
  intro s t k _ hu hne _
  rw [torsionShift_dhRatchetI0] at hu
  exact hne hu

theorem dhRatchetI0_externContractsHoldCli : ExternContractsHoldCli dhRatchetI0 :=
  ⟨dhRatchetI0_cryptoEquationsHold, dhRatchetI0_pubCanonical, dhRatchetI0_torsionShiftsRejected⟩

theorem dhRatchetI0_hooksAgree : HooksMatchInterpretation dhRatchetI0 dhRatchetHooks0 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p k iv _ _; rfl
  · intro c k iv _ _; rfl
  · intro a b; rfl
  · intro a; rfl
  · intro pk rand
    rw [dhRatchetI0_kyberEncaps]
    exact congrArg some (List.take_append_drop 1568 (compKyberEncaps rand.toList)).symm
  · intro sk ct; rfl

theorem dhRatchetI0_hooksAgreePlaced : HooksMatchPlaced dhRatchetI0 dhRatchetHooks0 :=
  ⟨dhRatchetI0_hooksAgree, rfl, rfl⟩

theorem dhRatchetI0_kyberCorrectOn (r : ProtocolSetup) (cts : List HwBytes) :
    ∀ ct ∈ cts, ∀ e ss, e.length = 32 → kyberEncapsBytes dhRatchetI0 r e = some (ct, ss) →
      kyberDecapsBytes dhRatchetI0 r ct = some ss :=
  compI0_kyberCorrectOn r cts

theorem dhRatchetI0_gamma_randTerm_pos (w : PQXDHSpqrSetup) (i n : Nat) (hn : n ≠ 0) :
    gamma dhRatchetI0 w.compSem w.compGhost (randTerm i n) = w.compGhost.σ i n := by
  unfold gamma gamma'; conv => lhs; unfold randTerm
  rw [DY.Bytes.rec_eq (concretizeRandom w.compGhost) (concretizeAll dhRatchetI0 w.compSem w.compGhost)]
  simp only [concretizeRandom, hn, ite_false]; rfl

theorem dhRatchetI0_gamma_kemPk (w : PQXDHSpqrSetup) (sk : DY.Bytes) :
    gamma dhRatchetI0 w.compSem w.compGhost (DY.PQKem.kemPk sk) =
      w.compSem.kemPk (gamma dhRatchetI0 w.compSem w.compGhost sk) := by
  unfold gamma gamma'
  show ((({sk} : DY.PQKem.Pk.SubF DY.Bytes).pack).rec (concretizeAll dhRatchetI0 w.compSem w.compGhost)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeKemPk w.compSem) (concretizeAll dhRatchetI0 w.compSem w.compGhost)]; rfl

theorem dhRatchetI0_gamma_sign (w : PQXDHSpqrSetup) (sk n m : DY.Bytes) :
    gamma dhRatchetI0 w.compSem w.compGhost (DY.Signature.sign sk n m) =
      w.compSem.sign (gamma dhRatchetI0 w.compSem w.compGhost sk)
        (gamma dhRatchetI0 w.compSem w.compGhost n) (gamma dhRatchetI0 w.compSem w.compGhost m) := by
  unfold gamma gamma'
  show ((({sk, nonce := n, msg := m} : DY.Signature.Sign.SubF DY.Bytes).pack).rec (concretizeAll dhRatchetI0 w.compSem w.compGhost)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeSign w.compSem) (concretizeAll dhRatchetI0 w.compSem w.compGhost)]; rfl

theorem dhRatchetRecordsI0_ne (w : PQXDHSpqrSetup) :
    (dhRatchetRecordsI0 w).alice ≠ (dhRatchetRecordsI0 w).bob := by
  show ("alice" : String) ≠ "bob"; decide

theorem dhRatchetRecordsI0_randomsAt (w : PQXDHSpqrSetup) :
    setupRandomsAt (dhRatchetRecordsI0 w) =
      [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] := by
  rw [Symbolic.Swarm.CREF.b1_setupRandomsAt_eq (dhRatchetRecordsI0 w) (dhRatchetRecordsI0_ne w)]; rfl

theorem cliCompFitsPinned_sub_fits :
    ∀ iw r, cliCompFitsPinned iw r →
      Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.fits iw r := by
  rintro iw r ⟨⟨hc, _, _, _, _, _⟩, hext, hhooks⟩
  exact ⟨hc, hext, hhooks⟩

theorem cliCompFitsPinned_satisfiable :
    ∃ iw r, cliCompFitsPinned iw r := by
  let w := Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.setup
  have hpl : w.Plausible := by decide +kernel
  have hw : w.withOpk = false := rfl
  obtain ⟨ha, hb, hs, hss, hk, hks, hsec, hslice, hnd, _, _⟩ := hpl
  have h5 := Symbolic.Swarm.CREF.b1_setupPublic_5 (dhRatchetRecordsI0 w) (dhRatchetRecordsI0_ne w)
  have h6 := Symbolic.Swarm.CREF.b1_setupPublic_6 (dhRatchetRecordsI0 w) (dhRatchetRecordsI0_ne w)
  have h7 := Symbolic.Swarm.CREF.b1_setupPublic_7 (dhRatchetRecordsI0 w) (dhRatchetRecordsI0_ne w)
  have hR := dhRatchetRecordsI0_randomsAt w
  have o5 : (dhRatchetRecordsI0 w).opaqueBytes (setupPublic (dhRatchetRecordsI0 w) 5) = w.spkSig := by
    rw [h5]; show gamma dhRatchetI0 w.compSem w.compGhost _ = _
    rw [dhRatchetI0_gamma_sign]
    show (if gamma dhRatchetI0 w.compSem w.compGhost (randTerm 11 64) = fillFresh 11 64 then _ else _) = _
    rw [dhRatchetI0_gamma_randTerm_pos w 11 64 (by decide)]
    simp [PQXDHSpqrSetup.compGhost, PQXDHSpqrSetup.fresh]
  have o6 : (dhRatchetRecordsI0 w).opaqueBytes (setupPublic (dhRatchetRecordsI0 w) 6) = w.kyberPk := by
    rw [h6]; show gamma dhRatchetI0 w.compSem w.compGhost _ = _; rw [dhRatchetI0_gamma_kemPk]; rfl
  have o7 : (dhRatchetRecordsI0 w).opaqueBytes (setupPublic (dhRatchetRecordsI0 w) 7) = w.kyberPkSig := by
    rw [h7]; show gamma dhRatchetI0 w.compSem w.compGhost _ = _
    rw [dhRatchetI0_gamma_sign]
    show (if gamma dhRatchetI0 w.compSem w.compGhost (randTerm 17 64) = fillFresh 11 64 then _ else _) = _
    rw [dhRatchetI0_gamma_randTerm_pos w 17 64 (by decide)]
    simp [PQXDHSpqrSetup.compGhost, PQXDHSpqrSetup.fresh, fillFresh_ne_11_17]
  have hwf : ProtocolSetupWF (dhRatchetRecordsI0 w) := by
    refine ⟨dhRatchetRecordsI0_ne w, ?_, ?_, ?_, ?_, ?_, hsec, ?_⟩
    · rw [hR]; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [dhRatchetRecordsI0, PQXDHSpqrSetup.fresh, fillFresh, ha, hb, hs]
    · rw [hR]; simpa [hw, dhRatchetRecordsI0, PQXDHSpqrSetup.fresh] using hnd
    · exact (congrArg List.length o5).trans hss
    · exact (congrArg List.length o6).trans hk
    · exact (congrArg List.length o7).trans hks
    · exact hslice.trans o6.symm
  have hs0 : secretBytes (dhRatchetRecordsI0 w) 0 = w.aliceId := by
    rw [secretBytes, hR]; simp [dhRatchetRecordsI0, PQXDHSpqrSetup.fresh]
  have hs1 : secretBytes (dhRatchetRecordsI0 w) 1 = w.bobId := by
    rw [secretBytes, hR]; simp [dhRatchetRecordsI0, PQXDHSpqrSetup.fresh]
  have hs2 : secretBytes (dhRatchetRecordsI0 w) 2 = w.spk := by
    rw [secretBytes, hR]; simp [dhRatchetRecordsI0, PQXDHSpqrSetup.fresh]
  have hs3 : secretBytes (dhRatchetRecordsI0 w) 3 = fillFresh 11 64 := by
    rw [secretBytes, hR]; simp [dhRatchetRecordsI0, PQXDHSpqrSetup.fresh]
  have hs4 : secretBytes (dhRatchetRecordsI0 w) 4 = fillFresh 16 64 := by
    rw [secretBytes, hR]; simp [dhRatchetRecordsI0, PQXDHSpqrSetup.fresh]
  have hs5 : secretBytes (dhRatchetRecordsI0 w) 5 = fillFresh 17 64 := by
    rw [secretBytes, hR]; simp [dhRatchetRecordsI0, PQXDHSpqrSetup.fresh]
  exact ⟨(dhRatchetI0, dhRatchetHooks0), dhRatchetRecordsI0 w,
    ⟨⟨hwf, rfl, rfl, rfl, rfl, rfl, hs0, hs1, hs2, o5, o6, o7, rfl,
      dhRatchetI0_cryptoEquationsHold, dhRatchetI0_pubCanonical,
      dhRatchetI0_kyberCorrectOn (dhRatchetRecordsI0 w) w.kyberCts⟩,
     rfl, ⟨hs3, hs4, hs5⟩, ⟨rfl, rfl⟩,
     dhRatchetI0_torsionShiftsRejected, fun _ h => nomatch h⟩,
    dhRatchetI0_externContractsHoldCli, dhRatchetI0_hooksAgree⟩

end Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.I0Laws
