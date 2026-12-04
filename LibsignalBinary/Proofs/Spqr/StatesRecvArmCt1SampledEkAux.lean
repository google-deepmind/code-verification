/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAux

/-!
# SPQR v1.6.0 `States::recv` `Ct1Sampled` EK Entry Helpers (`StatesRecvArmCt1SampledEkAux`)

Sub-atom (`0x1df8..0x1f24`), pure non-panic/length inversions, and spatial byte-layout helpers for
`Ct1Sampled` EK chunk handling in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledEkAux

open Arm64
open Carbon (
  SepProp Dfrac Entails
  ptsTo ptsToU64 ptsToUninit
  ptsTo_uninit_of_full ptsToUninit_add
  sepConj_assoc sepConj_comm sepConj_mono sepConj_mono_left
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_frame_r bupd_mono
)
open Carbon.ObjLink (CodeAtom)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch Chunk Error PolyEncoder PolyDecoder Message States MlKem spqrPolyApi spqrAuthApi
  encaps2 bytesToVector? ENCAPSULATION_STATE_SIZE ENCAPSULATION_KEY_SIZE
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent Ct1SentEkReceived Ct2Sent)
open CryptoVerification.LibsignalSpqrV1.Chunked.SendCt (send_ct2_encoder)
open LibsignalBinary.Proofs.Spqr.Defs (
  extMemcpySym spqrPolyDecoderAddChunkSym spqrPolyDecoderDecodedMsgSym
  vecNoneNicheWord SpqrByteVecOwn AuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable add_ofNat_bound relocatable_spqrByteVecOwn relocatable_ptsToU64
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (UnchunkedCt1SentEkReceivedOwn)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (statesRecvAtom)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  ct1SentRecvEkAtom ct1SentEkRecvSendCt2Atom sendCt2EncoderAtom
  except_bind_ok
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  DropVecSlot bs_words1 bs_words4 leBytes64_length leBytes128_length
  leBytes128_word128_exact ptsTo_merge_off ptsTo_merge_zero
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (checkSubCodeAtom)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAux (
  spqrByteVecOwn_reloc_word0 word64OfBytesLE_append_left
)

/-! ## 1. Sub-Atom (`0x1df8..0x1f24`, `300` B) -/

@[expose] def ct1SampledEkEntrySubAtom : CodeAtom :=
  { id := { unit := "__states_recv_sub", idx := 0x1df8 }
    align := 4
    bytes := [
      0xfa#8, 0x03#8, 0x1f#8, 0x2a#8, 0x20#8, 0x84#8, 0x4e#8, 0xad#8, 0xe0#8, 0x43#8, 0x2a#8, 0x91#8, 0xf9#8, 0x03#8, 0x01#8, 0xaa#8,
      0x02#8, 0x32#8, 0x80#8, 0x52#8, 0xe0#8, 0xa3#8, 0x83#8, 0x3d#8, 0x20#8, 0x88#8, 0x4f#8, 0xad#8, 0xe1#8, 0xa7#8, 0x83#8, 0x3d#8,
      0xe0#8, 0xab#8, 0x83#8, 0x3d#8, 0x21#8, 0x80#8, 0x4c#8, 0xad#8, 0xe2#8, 0xaf#8, 0x83#8, 0x3d#8, 0xe0#8, 0x97#8, 0x83#8, 0x3d#8,
      0x22#8, 0x80#8, 0x4d#8, 0xad#8, 0x21#8, 0x40#8, 0x08#8, 0x91#8, 0xe1#8, 0x93#8, 0x83#8, 0x3d#8, 0xe2#8, 0x9b#8, 0x83#8, 0x3d#8,
      0xe0#8, 0x9f#8, 0x83#8, 0x3d#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x43#8, 0x2a#8, 0x91#8, 0xe1#8, 0x2a#8, 0x00#8, 0x91#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x23#8, 0x3b#8, 0x91#8, 0xe0#8, 0x43#8, 0x2a#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0xe8#8, 0x67#8, 0x47#8, 0xf9#8, 0x1f#8, 0x05#8, 0x00#8, 0xb1#8, 0xa0#8, 0x18#8, 0x00#8, 0x54#8, 0xe0#8, 0x43#8, 0x1c#8, 0x91#8,
      0xe1#8, 0x03#8, 0x39#8, 0x91#8, 0xe3#8, 0x23#8, 0x3b#8, 0x91#8, 0xe2#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0xe8#8, 0x8b#8, 0x43#8, 0xf9#8, 0xfb#8, 0x8f#8, 0x43#8, 0xf9#8, 0xf4#8, 0x97#8, 0x43#8, 0xf9#8, 0xfc#8, 0x93#8, 0x43#8, 0xf9#8,
      0x1f#8, 0x05#8, 0x00#8, 0xb1#8, 0xc0#8, 0x36#8, 0x00#8, 0x54#8, 0xe0#8, 0xd7#8, 0xc1#8, 0x3d#8, 0xe1#8, 0xdb#8, 0xc1#8, 0x3d#8,
      0xe2#8, 0xe3#8, 0xc1#8, 0x3d#8, 0xe8#8, 0x73#8, 0x07#8, 0xf9#8, 0xe0#8, 0xcb#8, 0x83#8, 0x3d#8, 0xe0#8, 0xdf#8, 0xc1#8, 0x3d#8,
      0xe1#8, 0xcf#8, 0x83#8, 0x3d#8, 0xe1#8, 0xcf#8, 0xc1#8, 0x3d#8, 0xe0#8, 0xd3#8, 0x83#8, 0x3d#8, 0xe0#8, 0xd3#8, 0xc1#8, 0x3d#8,
      0xe1#8, 0xc3#8, 0x83#8, 0x3d#8, 0xe1#8, 0xcb#8, 0xc1#8, 0x3d#8, 0xe0#8, 0xc7#8, 0x83#8, 0x3d#8, 0xe0#8, 0xc7#8, 0xc1#8, 0x3d#8,
      0xe2#8, 0xd7#8, 0x83#8, 0x3d#8, 0xfb#8, 0x77#8, 0x07#8, 0xf9#8, 0xfc#8, 0x7b#8, 0x07#8, 0xf9#8, 0xf4#8, 0x7f#8, 0x07#8, 0xf9#8,
      0x7a#8, 0x35#8, 0x00#8, 0x36#8, 0xa0#8, 0x63#8, 0x03#8, 0xd1#8, 0xe1#8, 0x83#8, 0x3b#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0xbb#8, 0x8b#8, 0x76#8, 0xa9#8, 0xe0#8, 0x43#8, 0x1c#8, 0x91#8, 0xb4#8, 0xeb#8, 0x77#8, 0xa9#8, 0x00#8, 0x83#8, 0xc8#8, 0x3c#8,
      0x01#8, 0x83#8, 0xc9#8, 0x3c#8, 0x02#8, 0x83#8, 0xca#8, 0x3c#8, 0xa4#8, 0x83#8, 0x58#8, 0xf8#8, 0xe1#8, 0x03#8, 0x1b#8, 0xaa#8,
      0xe0#8, 0x2b#8, 0x82#8, 0x3d#8, 0xa8#8, 0xe3#8, 0x75#8, 0xa9#8, 0xe3#8, 0x03#8, 0x1a#8, 0xaa#8, 0xe1#8, 0x2f#8, 0x82#8, 0x3d#8,
      0xe2#8, 0x33#8, 0x82#8, 0x3d#8, 0xe8#8, 0x6b#8, 0x04#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
    ]
    relocs := [
      { offset := 0x44, kind := .call26, target := .sym extMemcpySym false, addend := 0 },
      { offset := 0x50, kind := .call26, target := .sym spqrPolyDecoderAddChunkSym false, addend := 0 },
      { offset := 0x5c, kind := .call26, target := .sym spqrPolyDecoderDecodedMsgSym false, addend := 0 },
      { offset := 0x7c, kind := .call26, target := .atom ct1SentRecvEkAtom.id 0, addend := 0 },
      { offset := 0xec, kind := .call26, target := .atom ct1SentEkRecvSendCt2Atom.id 0, addend := 0 },
      { offset := 0x128, kind := .call26, target := .atom sendCt2EncoderAtom.id 0, addend := 0 }
    ] }

set_option maxRecDepth 80000 in
theorem ct1SampledEkEntrySubAtom_ok :
    checkSubCodeAtom statesRecvAtom ct1SampledEkEntrySubAtom 0x1df8 = true := by decide

/-! ## 2. Pure Model Inversions (`Ct1Sent::recv_ek`, `send_ct2`, `States.recv`) -/

theorem ct1Sent_recv_ek_eq_epoch {F : ShaCompress} (K : MlKem)
    (u : Ct1Sent (spqrAuthApi F)) (ep : Epoch) (ek : List (BitVec 8))
    (heq : ep = u.epoch) :
    !(u.recv_ek K ep ek).isPanic = true ∧
    (∀ uc1, u.recv_ek K ep ek = .ok uc1 → uc1.ct1 = u.ct1) := by
  subst heq
  unfold Ct1Sent.recv_ek
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  cases CryptoVerification.LibsignalSpqrV1.ek_matches_header K ek u.hdr <;>
    simp [CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
      CryptoVerification.LibsignalSpqrV1.StatesError.isPanic]

theorem send_ct2_lengths {F : ShaCompress} {K : MlKem}
    {uc1 : Ct1SentEkReceived (spqrAuthApi F)}
    {uc2 : Ct2Sent (spqrAuthApi F)} {ct2 mac : List (BitVec 8)}
    (h : uc1.send_ct2 K = .ok (uc2, ct2, mac)) :
    ct2.length = 128 ∧ mac.length = 32 := by
  unfold Ct1SentEkReceived.send_ct2 at h
  rcases except_bind_ok h with ⟨ct2', hct2, h1⟩
  rcases except_bind_ok h1 with ⟨mac', hmac, h2⟩
  cases h2
  have hlen_ct2 : ct2.length = 128 := by
    unfold encaps2 at hct2
    rcases except_bind_ok hct2 with ⟨maybeFix, _, h3⟩
    dsimp only at h3
    cases hes : bytesToVector? ENCAPSULATION_STATE_SIZE (maybeFix.getD uc1.es) with
    | none => simp [hes] at h3
    | some esVec =>
      cases hek : bytesToVector? ENCAPSULATION_KEY_SIZE uc1.ek with
      | none => simp [hes, hek] at h3
      | some ekVec =>
        simp only [hes, hek] at h3
        cases h3
        exact List.Vector.toList_length (K.encaps2 esVec ekVec)
  have hlen_mac : mac.length = 32 := by
    change CryptoVerification.LibsignalSpqrV1.liftSpqrPanic (uc1.auth.macCt F uc1.epoch (uc1.ct1 ++ ct2)) = .ok mac at hmac
    cases hm : uc1.auth.macCt F uc1.epoch (uc1.ct1 ++ ct2) with
    | error _ => simp [hm, CryptoVerification.LibsignalSpqrV1.liftSpqrPanic] at hmac
    | ok m =>
      simp only [hm, CryptoVerification.LibsignalSpqrV1.liftSpqrPanic, Except.ok.injEq] at hmac
      subst hmac
      unfold CryptoVerification.LibsignalSpqrV1.Authenticator.macCt at hm
      dsimp only at hm
      split at hm
      · simp only [Except.ok.injEq] at hm
        rw [← hm]
        exact CryptoVerification.LibsignalSpqrV1.Authenticator.length_macCtUnchecked F uc1.auth uc1.epoch _
      · cases hm
  exact ⟨hlen_ct2, hlen_mac⟩

/-- Complete non-panic inversion of `States.recv K (.ct1Sampled s) msg` when `msg.epoch = s.uc.epoch`
and `msg.payload` is `.ek chunk` (`ack = false`) or `.ekCt1Ack chunk` (`ack = true`). -/
theorem ct1Sampled_recv_ek_inv {F : ShaCompress} (K : MlKem)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (chunk : Chunk) (ack : Bool)
    (heq : msg.epoch = s.uc.epoch)
    (hpay : (ack = false ∧ msg.payload = .ek chunk) ∨ (ack = true ∧ msg.payload = .ekCt1Ack chunk))
    (hnp : !(States.recv K (.ct1Sampled s) msg).isPanic = true) :
    ∃ (d1 : PolyDecoder) (optMsg : Option (List (BitVec 8))),
      s.receiving_ek.addChunk chunk = .ok d1 ∧
      d1.decodedMessage = .ok optMsg ∧
      (optMsg = none →
        States.recv K (.ct1Sampled s) msg =
          if ack then .ok { key := none, state := .ct1Acknowledged { uc := s.uc, receiving_ek := d1 } }
          else .ok { key := none, state := .ct1Sampled { uc := s.uc, sending_ct1 := s.sending_ct1, receiving_ek := d1 } }) ∧
      (∀ ek, optMsg = some ek →
        (∀ err, s.uc.recv_ek K msg.epoch ek = .error (.err err) →
          States.recv K (.ct1Sampled s) msg = .error (.err err)) ∧
        (∀ uc1, s.uc.recv_ek K msg.epoch ek = .ok uc1 →
          (ack = false →
            States.recv K (.ct1Sampled s) msg =
              .ok { key := none, state := .ekReceivedCt1Sampled { uc := uc1, sending_ct1 := s.sending_ct1 } }) ∧
          (ack = true →
            ∃ uc2 ct2 mac enc2,
              uc1.send_ct2 K = .ok (uc2, ct2, mac) ∧
              send_ct2_encoder spqrPolyApi ct2 mac = .ok enc2 ∧
              States.recv K (.ct1Sampled s) msg =
                .ok { key := none, state := .ct2Sampled { uc := uc2, sending_ct2 := enc2 } }))) := by
  have hep_s : s.epoch = s.uc.epoch := rfl
  have hrecv_body :
      States.recv K (.ct1Sampled s) msg =
        (match s.recv_ek_chunk K msg.epoch chunk ack with
         | .ok (.stillReceivingStillSending s') => .ok { key := none, state := .ct1Sampled s' }
         | .ok (.stillReceiving s') => .ok { key := none, state := .ct1Acknowledged s' }
         | .ok (.stillSending s') => .ok { key := none, state := .ekReceivedCt1Sampled s' }
         | .ok (.done s') => .ok { key := none, state := .ct2Sampled s' }
         | .error e => .error e) := by
    unfold States.recv
    rcases hpay with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ <;>
      (rw [hp]; simp only [hep_s, heq, gt_iff_lt, BitVec.lt_irrefl, ↓reduceIte, Bind.bind, Except.bind];
       rcases s.recv_ek_chunk K s.uc.epoch chunk _ with _ | ⟨_ | _ | _ | _⟩ <;> rfl)
  rw [hrecv_body] at hnp ⊢
  unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.recv_ek_chunk at hnp ⊢
  have hadd_def : spqrPolyApi.add_chunk s.receiving_ek chunk =
      (s.receiving_ek.addChunk chunk).mapError CryptoVerification.LibsignalSpqrV1.PolyPanic.toSpqrPanic := rfl
  rw [hadd_def] at hnp ⊢
  cases hadd : s.receiving_ek.addChunk chunk with
  | error e =>
    simp [hadd, Except.mapError, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
      Bind.bind, Except.bind, CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
      CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hnp
  | ok d1 =>
    simp only [hadd, Except.mapError, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
      Bind.bind, Except.bind] at hnp ⊢
    have hdec_def : spqrPolyApi.decoded_message d1 =
        (d1.decodedMessage).mapError CryptoVerification.LibsignalSpqrV1.PolyPanic.toSpqrPanic := rfl
    rw [hdec_def] at hnp ⊢
    cases hdec : d1.decodedMessage with
    | error e =>
      simp [hdec, Except.mapError, CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
        CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hnp
    | ok optMsg =>
      simp only [hdec, Except.mapError] at hnp ⊢
      refine ⟨d1, optMsg, rfl, hdec, ?_, ?_⟩
      · intro hnone; subst hnone
        cases ack <;> rfl
      · intro ek hsome; subst hsome
        refine ⟨?_, ?_⟩
        · intro err herr; simp [herr]
        · intro uc1 huc1
          simp only [huc1] at hnp ⊢
          refine ⟨fun hf => by subst hf; rfl, fun ht => ?_⟩
          subst ht
          simp only [↓reduceIte] at hnp ⊢
          cases hs2 : uc1.send_ct2 K with
          | error p =>
            simp [hs2, CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
              CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hnp
          | ok out3 =>
            rcases out3 with ⟨uc2, ct2, mac⟩
            simp only [hs2] at hnp ⊢
            cases henc : send_ct2_encoder spqrPolyApi ct2 mac with
            | error p =>
              simp [henc, CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
                CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hnp
            | ok enc2 =>
              exact ⟨uc2, ct2, mac, enc2, rfl, henc, rfl⟩

/-! ## 3. Spatial Niche, Vec-Opening, & Chunk-Splitting Helpers -/

theorem add_one_ne_zero_of_ne_niche {w : BitVec 64} (hne : w ≠ vecNoneNicheWord) :
    (w + 1#64 == 0#64) = false ∧ decide (w + 1#64 = 0#64) = false := by
  have h1 : w + 1#64 ≠ 0#64 := by
    intro heq
    apply hne
    have hsub : (w + 1#64) - 1#64 = 0#64 - 1#64 := congrArg (· - 1#64) heq
    have hsimp : (w + 1#64) - 1#64 = w := by bv_omega
    have hn : (0#64 : BitVec 64) - 1#64 = vecNoneNicheWord := rfl
    rw [hsimp, hn] at hsub
    exact hsub
  exact ⟨beq_false_of_ne h1, decide_eq_false h1⟩

/-- Relocate `UnchunkedCt1SentEkReceivedOwn` (`128` B) while recording `word0 ≠ vecNoneNicheWord`. -/
theorem unchunkedCt1SentEkReceived_reloc_word0 {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (u : Ct1SentEkReceived (spqrAuthApi F)) :
    UnchunkedCt1SentEkReceivedOwn block ptr .full u ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 128 ∧
          word64OfBytesLE bs 0 ≠ vecNoneNicheWord ∧
          (∀ dst : BitVec 64, dst.toNat + 0x80 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H) ⊢ UnchunkedCt1SentEkReceivedOwn block dst .full u)⌝ ∗
        ptsTo ptr .full bs ∗ H := by
  conv_lhs => unfold UnchunkedCt1SentEkReceivedOwn AuthenticatorOwn
  apply pure_sepConj_elim_left; intro hbnd
  rw [sepConj_assoc]
  apply pure_sepConj_elim_left; intro _
  have htailRel := Relocatable.seq
    (Relocatable.seq
      (Relocatable.seq
        (relocatable_spqrByteVecOwn block u.auth.macKey)
        (relocatable_spqrByteVecOwn block u.es))
      (Relocatable.seq
        (relocatable_spqrByteVecOwn block u.ek)
        (relocatable_spqrByteVecOwn block u.ct1)))
    (relocatable_ptsToU64 u.epoch)
  have hbnd24 : (ptr + 24#64).toNat + 104 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 24) (n2 := 104) (by omega)
  have hstep1 := spqrByteVecOwn_reloc_word0 block ptr u.auth.rootKey
  have hstep2 := htailRel (ptr + 24#64) hbnd24
  have hassoc :
      ((SpqrByteVecOwn block ptr .full u.auth.rootKey ∗
        SpqrByteVecOwn block (ptr + 24#64) .full u.auth.macKey) ∗
       SpqrByteVecOwn block (ptr + 0x30#64) .full u.es ∗
       SpqrByteVecOwn block (ptr + 0x48#64) .full u.ek ∗
       SpqrByteVecOwn block (ptr + 0x60#64) .full u.ct1 ∗
       ptsToU64 (ptr + 0x78#64) .full u.epoch) ⊢
      (SpqrByteVecOwn block ptr .full u.auth.rootKey ∗
       ((((SpqrByteVecOwn block (ptr + 24#64) .full u.auth.macKey ∗
           SpqrByteVecOwn block ((ptr + 24#64) + 24#64) .full u.es) ∗
          (SpqrByteVecOwn block (((ptr + 24#64) + 48#64)) .full u.ek ∗
           SpqrByteVecOwn block (((ptr + 24#64) + 48#64) + 24#64) .full u.ct1)) ∗
         ptsToU64 ((ptr + 24#64) + 96#64) .full u.epoch))) := by
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sep_perm
  refine Entails.trans hassoc (Entails.trans (sepConj_mono hstep1 hstep2) ?_)
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bs1
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro H1
  rw [sepExists_sepConj_right]; apply sepExists_elim; intro bs2
  rw [sepExists_sepConj_right]; apply sepExists_elim; intro H2
  conv_lhs => rw [sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨hb1, hn1, _, hrec1⟩
  conv_lhs => rw [← sepConj_assoc, sepConj_comm (ptsTo _ _ _ ∗ H1) ⌜_⌝, sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨hb2, hrec2⟩
  have hm := ptsTo_merge_zero ptr 24 bs1 bs2 hb1 (by omega)
  refine Entails.trans ?_ (sepExists_intro _ (bs1 ++ bs2))
  refine Entails.trans ?_ (sepExists_intro _ (H1 ∗ H2))
  have hw0 : word64OfBytesLE (bs1 ++ bs2) 0 = word64OfBytesLE bs1 0 :=
    word64OfBytesLE_append_left (by omega)
  refine pure_sepConj_intro_left
    ⟨by rw [List.length_append, hb1, hb2], by rw [hw0]; exact hn1, ?_⟩ ?_
  · intro dst hdst
    have hd := (ptsTo_merge_zero dst 24 bs1 bs2 hb1 (by omega)).symm
    rw [hd]
    have hperm_in :
        ((ptsTo dst .full bs1 ∗ ptsTo (dst + 24#64) .full bs2) ∗ H1 ∗ H2) ⊢
        ((ptsTo dst .full bs1 ∗ H1) ∗ (ptsTo (dst + 24#64) .full bs2 ∗ H2)) := by sep_perm
    have hr1 := hrec1 dst (by omega)
    have hr2 := hrec2 (dst + 24#64) (add_ofNat_bound (n1 := 24) (n2 := 104) (by omega))
    refine Entails.trans hperm_in (Entails.trans (sepConj_mono hr1 hr2) ?_)
    unfold UnchunkedCt1SentEkReceivedOwn AuthenticatorOwn
    apply pure_sepConj_intro_left hdst
    refine Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left (by omega) Entails.rfl) Entails.rfl)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sep_perm
  · have hperm_out :
        ((ptsTo ptr .full bs1 ∗ H1) ∗ ptsTo (ptr + 24#64) .full bs2 ∗ H2) ⊢
        ((ptsTo ptr .full bs1 ∗ ptsTo (ptr + 24#64) .full bs2) ∗ H1 ∗ H2) := by sep_perm
    refine Entails.trans hperm_out ?_
    rw [hm]; exact Entails.rfl

/-- Open a non-empty `SpqrByteVecOwn` (`0 < bs.length`) into its 3 header words, borrowed `ptsTo bufPtr bs`,
and a deferred `DropVecSlot` reconstruction. -/
theorem spqrByteVecOwn_open_nonempty (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (bs : List (BitVec 8)) (hne : 0 < bs.length) :
    SpqrByteVecOwn block hdrPtr .full bs ⊢
      ∃ₛ (capW bufPtr : BitVec 64) (Hdrop : SepProp),
        ⌜bufPtr.toNat + bs.length ≤ 2 ^ 64 ∧
          ((ptsTo bufPtr .full bs ∗ Hdrop) ⊢ |==> DropVecSlot block capW bufPtr)⌝ ∗
        ptsToU64 hdrPtr .full capW ∗
        ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo bufPtr .full bs ∗
        Hdrop := by
  unfold SpqrByteVecOwn
  apply sepExists_elim; intro cap
  apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; rintro ⟨_, hlen, hcap63, hnz, hbuf64⟩
  have hcap_ne0 : cap ≠ 0 := by omega
  have hcap_val : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcnz : BitVec.ofNat 64 cap ≠ 0#64 := fun e =>
    hcap_ne0 (by simpa [hcap_val] using congrArg BitVec.toNat e)
  simp only [hcap_ne0, ↓reduceIte]
  let capW := BitVec.ofNat 64 cap
  let Hdrop := ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
  have hdrop : (ptsTo bufPtr .full bs ∗ Hdrop) ⊢ |==> DropVecSlot block capW bufPtr := by
    dsimp only [Hdrop, capW]
    have h1 : ptsTo bufPtr .full bs ⊢ |==> ptsToUninit bufPtr bs.length := ptsTo_uninit_of_full _ _
    have h12 : (ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
        |==> ptsToUninit bufPtr cap := by
      refine Entails.trans (sepConj_mono_left _ h1)
        (Entails.trans (bupd_frame_r _ _) (bupd_mono (Entails.of_eq ?_)))
      rw [← ptsToUninit_add (by omega), Nat.add_sub_of_le hlen]
    refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm)
      (Entails.trans (sepConj_mono_left _ h12)
        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
    unfold DropVecSlot; simp only [hcnz, ↓reduceIte, hcap_val]
    exact pure_sepConj_intro_left hnz (by sep_perm)
  refine Entails.trans ?_ (sepExists_intro _ capW)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (sepExists_intro _ Hdrop)
  exact pure_sepConj_intro_left ⟨by omega, hdrop⟩ (by dsimp only [capW, Hdrop]; sep_perm)

private theorem bs_q1 {bs : List (BitVec 8)} (h : bs.length = 16) :
    ∃ q : BitVec 128, bs = leBytes128 q :=
  ⟨word128OfBytesLE bs 0, (leBytes128_word128_exact h).symm⟩

private theorem bs_q2 {bs : List (BitVec 8)} (h : bs.length = 32) :
    ∃ q0 q1 : BitVec 128, bs = leBytes128 q0 ++ leBytes128 q1 := by
  have hsp : bs = bs.take 16 ++ bs.drop 16 := (List.take_append_drop 16 bs).symm
  rcases bs_q1 (by simp [h] : (bs.take 16).length = 16) with ⟨q0, h0⟩
  rcases bs_q1 (by simp [h] : (bs.drop 16).length = 16) with ⟨q1, h1⟩
  exact ⟨q0, q1, by rw [hsp, h0, h1]⟩

private theorem split_32_32_32_32 (bs : List (BitVec 8)) :
    bs = bs.take 32 ++ ((bs.drop 32).take 32 ++ ((bs.drop 64).take 32 ++ bs.drop 96)) := by
  have s1 : bs = bs.take 32 ++ bs.drop 32 := (List.take_append_drop 32 bs).symm
  have s2 : bs.drop 32 = (bs.drop 32).take 32 ++ bs.drop 64 := by
    simpa [List.drop_drop] using (List.take_append_drop 32 (bs.drop 32)).symm
  have s3 : bs.drop 64 = (bs.drop 64).take 32 ++ bs.drop 96 := by
    simpa [List.drop_drop] using (List.take_append_drop 32 (bs.drop 64)).symm
  exact s1.trans (congrArg (bs.take 32 ++ ·) (s2.trans (congrArg ((bs.drop 32).take 32 ++ ·) s3)))

/-- Decompose `128` bytes into 8 `BitVec 128` words for `ldp q, q` / `str q` copying. -/
theorem decompose_128_q8 {bs : List (BitVec 8)} (h : bs.length = 128) :
    ∃ q0 q1 q2 q3 q4 q5 q6 q7 : BitVec 128,
      bs = (leBytes128 q0 ++ leBytes128 q1) ++
        ((leBytes128 q2 ++ leBytes128 q3) ++
          ((leBytes128 q4 ++ leBytes128 q5) ++ (leBytes128 q6 ++ leBytes128 q7))) := by
  have hsplit := split_32_32_32_32 bs
  rcases bs_q2 (by simp [h] : (bs.take 32).length = 32) with ⟨q0, q1, e0⟩
  rcases bs_q2 (by simp [h] : ((bs.drop 32).take 32).length = 32) with ⟨q2, q3, e1⟩
  rcases bs_q2 (by simp [h] : ((bs.drop 64).take 32).length = 32) with ⟨q4, q5, e2⟩
  rcases bs_q2 (by simp [h] : (bs.drop 96).length = 32) with ⟨q6, q7, e3⟩
  exact ⟨q0, q1, q2, q3, q4, q5, q6, q7, by rw [hsplit, e0, e1, e2, e3]⟩

/-- Decompose `128` bytes (`uc1`) into 4 leading `BitVec 64` words + 6 `BitVec 128` words. -/
theorem decompose_128_w4_q6 {bs : List (BitVec 8)} (h : bs.length = 128) :
    ∃ (w0 w1 w2 w3 : BitVec 64) (q2 q3 q4 q5 q6 q7 : BitVec 128),
      w0 = word64OfBytesLE bs 0 ∧
      bs.take 16 = leBytes64 w0 ++ leBytes64 w1 ∧
      (bs.drop 16).take 16 = leBytes64 w2 ++ leBytes64 w3 ∧
      bs = (leBytes64 w0 ++ leBytes64 w1) ++ ((leBytes64 w2 ++ leBytes64 w3) ++
        (leBytes128 q2 ++ (leBytes128 q3 ++ (leBytes128 q4 ++
          (leBytes128 q5 ++ (leBytes128 q6 ++ leBytes128 q7)))))) := by
  have hsp := split_32_32_32_32 bs
  rcases bs_words4 (by simp [h] : (bs.take 32).length = 32) with ⟨w0, w1, w2, w3, ew⟩
  rcases bs_q2 (by simp [h] : ((bs.drop 32).take 32).length = 32) with ⟨q2, q3, e1⟩
  rcases bs_q2 (by simp [h] : ((bs.drop 64).take 32).length = 32) with ⟨q4, q5, e2⟩
  rcases bs_q2 (by simp [h] : (bs.drop 96).length = 32) with ⟨q6, q7, e3⟩
  have hbs : bs = (leBytes64 w0 ++ leBytes64 w1) ++ ((leBytes64 w2 ++ leBytes64 w3) ++
      (leBytes128 q2 ++ (leBytes128 q3 ++ (leBytes128 q4 ++
        (leBytes128 q5 ++ (leBytes128 q6 ++ leBytes128 q7)))))) := by
    rw [hsp, ew, e1, e2, e3]; simp only [List.append_assoc]
  have hw0 : w0 = word64OfBytesLE bs 0 := by
    rw [hbs, List.append_assoc, Carbon.word64OfBytesLE_append_leBytes64_zero]
  have ht16 : bs.take 16 = leBytes64 w0 ++ leBytes64 w1 := by
    rw [hbs, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have hd16 : (bs.drop 16).take 16 = leBytes64 w2 ++ leBytes64 w3 := by
    have hd : ∀ ys : List (BitVec 8), ((leBytes64 w0 ++ leBytes64 w1) ++ ys).drop 16 = ys := fun ys => by
      have hl := @List.drop_left (BitVec 8) (leBytes64 w0 ++ leBytes64 w1) ys
      simpa using hl
    rw [hbs, hd, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  exact ⟨w0, w1, w2, w3, q2, q3, q4, q5, q6, q7, hw0, ht16, hd16, hbs⟩

/-- Decompose `56` bytes (`uc2`) into 3 `BitVec 128` words + 1 `BitVec 64` word. -/
theorem decompose_56_q3_w1 {bs : List (BitVec 8)} (h : bs.length = 56) :
    ∃ (q0 q1 q2 : BitVec 128) (w3 : BitVec 64),
      bs = leBytes128 q0 ++ (leBytes128 q1 ++ (leBytes128 q2 ++ leBytes64 w3)) := by
  have s1 : bs = bs.take 32 ++ bs.drop 32 := (List.take_append_drop 32 bs).symm
  have s2 : bs.drop 32 = (bs.drop 32).take 16 ++ bs.drop 48 := by
    simpa [List.drop_drop] using (List.take_append_drop 16 (bs.drop 32)).symm
  have hsp : bs = bs.take 32 ++ ((bs.drop 32).take 16 ++ bs.drop 48) :=
    s1.trans (congrArg (bs.take 32 ++ ·) s2)
  rcases bs_q2 (by simp [h] : (bs.take 32).length = 32) with ⟨q0, q1, e0⟩
  rcases bs_q1 (by simp [h] : ((bs.drop 32).take 16).length = 16) with ⟨q2, e1⟩
  rcases bs_words1 (by simp [h] : (bs.drop 48).length = 8) with ⟨w3, e2⟩
  exact ⟨q0, q1, q2, w3, by rw [hsp, e0, e1, e2]; simp only [List.append_assoc]⟩

end LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledEkAux
