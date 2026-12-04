/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAux

/-!
# SPQR v1.6.0 `States::recv` `SendCt` Pure Reductions & Result Packing (`StatesRecvArmSendCtPack`)

Pure `States.recv` step equations, `word0`-non-niche `Relocatable` unpackers, and `StatesRecvResultOwn`
envelope packers for `noHeaderReceived` and `ct1Acknowledged` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtPack

open Arm64
open Carbon (
  Dfrac Entails SepProp
  ptsTo ptsToU64
  sepConj_assoc sepConj_comm sepConj_mono
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Chunk Message MlKem States StatesResult V1Recv spqrAuthApi spqrPolyApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord AuthenticatorOwn PolyDecoderOwn SpqrByteVecOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable add_ofNat_bound
  relocatable_ptsToU64 relocatable_spqrByteVecOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  ChunkedCt2SampledOwn StatesOwn UnchunkedCt1SentOwn
  UnchunkedHeaderReceivedOwn UnchunkedNoHeaderReceivedOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (StatesRecvResultOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (resultErrNicheWord)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  pack_optEpochSecret_none pack_tagged_statesOwn ptsTo_merge_zero
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAux (
  spqrByteVecOwn_reloc_word0 word64OfBytesLE_append_left
)

/-! ## 1. Pure `States.recv` Reductions (`noHeaderReceived` & `ct1Acknowledged`) -/

abbrev NoHdrTy (F : ShaCompress) : Type :=
  CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived spqrPolyApi (spqrAuthApi F)

abbrev HdrRecvTy (F : ShaCompress) : Type :=
  CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F)

abbrev Ct1AckTy (F : ShaCompress) : Type :=
  CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged spqrPolyApi (spqrAuthApi F)

abbrev Ct2SampledTy (F : ShaCompress) : Type :=
  CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F)

theorem noHdr_recv_gt {F : ShaCompress} {K : MlKem}
    {s : NoHdrTy F} {msg : Message spqrPolyApi} (h : s.uc.epoch < msg.epoch) :
    (States.noHeaderReceived s).recv K msg = .error (.err (.epochOutOfRange msg.epoch)) := by
  unfold States.recv CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.epoch
  simp [show msg.epoch > s.uc.epoch from h]

theorem noHdr_recv_lt {F : ShaCompress} {K : MlKem}
    {s : NoHdrTy F} {msg : Message spqrPolyApi} (h : msg.epoch < s.uc.epoch) :
    (States.noHeaderReceived s).recv K msg =
      .ok { key := none, state := .noHeaderReceived s } := by
  have hng : ¬(msg.epoch > s.uc.epoch) := by simp [BitVec.lt_def] at h ⊢; omega
  unfold States.recv CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.epoch
  simp [hng, h]

theorem noHdr_recv_non_hdr {F : ShaCompress} {K : MlKem}
    {s : NoHdrTy F} {msg : Message spqrPolyApi}
    (heq : msg.epoch = s.uc.epoch) (hnot : ∀ c, msg.payload ≠ .hdr c) :
    (States.noHeaderReceived s).recv K msg =
      .ok { key := none, state := .noHeaderReceived s } := by
  unfold States.recv CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.epoch
  cases hp : msg.payload with
  | hdr c => exact False.elim (hnot c hp)
  | _ => simp [heq]

theorem noHdr_recv_hdr_nopanic {F : ShaCompress} {K : MlKem}
    {s : NoHdrTy F} {msg : Message spqrPolyApi} {c : Chunk}
    (heq : msg.epoch = s.uc.epoch) (hp : msg.payload = .hdr c)
    (hnp : !((States.noHeaderReceived s).recv K msg).isPanic) :
    !(s.recv_hdr_chunk msg.epoch c).isPanic := by
  revert hnp
  unfold States.recv CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.epoch
  rw [hp]; simp only [heq, BitVec.lt_irrefl, ↓reduceIte, Bind.bind, Except.bind]
  cases s.recv_hdr_chunk s.uc.epoch c with
  | ok r => cases r <;> simp [StatesResult.isPanic]
  | error e => cases e <;> simp [StatesResult.isPanic]

theorem noHdr_recv_hdr_eq {F : ShaCompress} {K : MlKem}
    {s : NoHdrTy F} {msg : Message spqrPolyApi} {c : Chunk}
    (heq : msg.epoch = s.uc.epoch) (hp : msg.payload = .hdr c) :
    (States.noHeaderReceived s).recv K msg =
      (match s.recv_hdr_chunk msg.epoch c with
       | .ok (.stillReceiving s') => .ok { key := none, state := .noHeaderReceived s' }
       | .ok (.done s') => .ok { key := none, state := .headerReceived s' }
       | .error e => .error e) := by
  unfold States.recv CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.epoch
  rw [hp]; simp only [heq, BitVec.lt_irrefl, ↓reduceIte, Bind.bind, Except.bind]
  rcases s.recv_hdr_chunk s.uc.epoch c with _ | ⟨_ | _⟩ <;> rfl

theorem ct1Ack_recv_gt {F : ShaCompress} {K : MlKem}
    {s : Ct1AckTy F} {msg : Message spqrPolyApi} (h : s.uc.epoch < msg.epoch) :
    (States.ct1Acknowledged s).recv K msg = .error (.err (.epochOutOfRange msg.epoch)) := by
  unfold States.recv CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.epoch
  simp [show msg.epoch > s.uc.epoch from h]

theorem ct1Ack_recv_lt {F : ShaCompress} {K : MlKem}
    {s : Ct1AckTy F} {msg : Message spqrPolyApi} (h : msg.epoch < s.uc.epoch) :
    (States.ct1Acknowledged s).recv K msg =
      .ok { key := none, state := .ct1Acknowledged s } := by
  have hng : ¬(msg.epoch > s.uc.epoch) := by simp [BitVec.lt_def] at h ⊢; omega
  unfold States.recv CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.epoch
  simp [hng, h]

theorem ct1Ack_recv_non_ek {F : ShaCompress} {K : MlKem}
    {s : Ct1AckTy F} {msg : Message spqrPolyApi}
    (heq : msg.epoch = s.uc.epoch)
    (h1 : ∀ c, msg.payload ≠ .ek c) (h2 : ∀ c, msg.payload ≠ .ekCt1Ack c) :
    (States.ct1Acknowledged s).recv K msg =
      .ok { key := none, state := .ct1Acknowledged s } := by
  unfold States.recv CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.epoch
  cases hp : msg.payload with
  | ek c => exact False.elim (h1 c hp)
  | ekCt1Ack c => exact False.elim (h2 c hp)
  | _ => simp [heq]

theorem ct1Ack_recv_ek_eq {F : ShaCompress} {K : MlKem}
    {s : Ct1AckTy F} {msg : Message spqrPolyApi} {c : Chunk}
    (heq : msg.epoch = s.uc.epoch) (hp : msg.payload = .ek c ∨ msg.payload = .ekCt1Ack c) :
    (States.ct1Acknowledged s).recv K msg =
      (match s.recv_ek_chunk K msg.epoch c with
       | .ok (.stillReceiving s') => .ok { key := none, state := .ct1Acknowledged s' }
       | .ok (.done s') => .ok { key := none, state := .ct2Sampled s' }
       | .error e => .error e) := by
  unfold States.recv CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.epoch
  rcases hp with h | h <;>
    (rw [h]; simp only [heq, BitVec.lt_irrefl, ↓reduceIte, Bind.bind, Except.bind];
     rcases s.recv_ek_chunk K s.uc.epoch c with _ | ⟨_ | _⟩ <;> rfl)

theorem ct1Ack_recv_ek_nopanic {F : ShaCompress} {K : MlKem}
    {s : Ct1AckTy F} {msg : Message spqrPolyApi} {c : Chunk}
    (heq : msg.epoch = s.uc.epoch) (hp : msg.payload = .ek c ∨ msg.payload = .ekCt1Ack c)
    (hnp : !((States.ct1Acknowledged s).recv K msg).isPanic) :
    !(s.recv_ek_chunk K msg.epoch c).isPanic := by
  rw [ct1Ack_recv_ek_eq heq hp] at hnp
  revert hnp
  cases s.recv_ek_chunk K msg.epoch c with
  | ok r => cases r <;> simp [StatesResult.isPanic]
  | error e => cases e <;> simp [StatesResult.isPanic]

/-! ## 2. Non-Niche `word0` Unpackers & Result Envelope Packers -/

theorem unchunkedHdrRecv_reloc_word0 {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (u : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived (spqrAuthApi F)) :
    UnchunkedHeaderReceivedOwn block ptr .full u ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 0x50 ∧
          word64OfBytesLE bs 0 ≠ vecNoneNicheWord ∧
          word64OfBytesLE bs 0 ≠ resultErrNicheWord ∧
          (∀ dst : BitVec 64, dst.toNat + 0x50 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H) ⊢ UnchunkedHeaderReceivedOwn block dst .full u)⌝ ∗
        ptsTo ptr .full bs ∗ H := by
  conv_lhs => unfold UnchunkedHeaderReceivedOwn AuthenticatorOwn
  apply pure_sepConj_elim_left; intro hbnd
  rw [sepConj_assoc]
  apply pure_sepConj_elim_left; intro _
  have htailRel := Relocatable.seq
    (Relocatable.seq
      (relocatable_spqrByteVecOwn block u.auth.macKey)
      (relocatable_spqrByteVecOwn block u.hdr))
    (relocatable_ptsToU64 u.epoch)
  have hbnd24 : (ptr + 24#64).toNat + 56 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 24) (n2 := 56) (by omega)
  have hstep1 := spqrByteVecOwn_reloc_word0 block ptr u.auth.rootKey
  have hstep2 := htailRel (ptr + 24#64) hbnd24
  have hassoc :
      ((SpqrByteVecOwn block ptr .full u.auth.rootKey ∗
        SpqrByteVecOwn block (ptr + 24#64) .full u.auth.macKey) ∗
       SpqrByteVecOwn block (ptr + 0x30#64) .full u.hdr ∗
       ptsToU64 (ptr + 0x48#64) .full u.epoch) ⊢
      (SpqrByteVecOwn block ptr .full u.auth.rootKey ∗
       (((SpqrByteVecOwn block (ptr + 24#64) .full u.auth.macKey ∗
          SpqrByteVecOwn block ((ptr + 24#64) + 24#64) .full u.hdr) ∗
         ptsToU64 ((ptr + 24#64) + 48#64) .full u.epoch))) := by
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sep_perm
  refine Entails.trans hassoc (Entails.trans (sepConj_mono hstep1 hstep2) ?_)
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bs1
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro H1
  rw [sepExists_sepConj_right]; apply sepExists_elim; intro bs2
  rw [sepExists_sepConj_right]; apply sepExists_elim; intro H2
  conv_lhs => rw [sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨hb1, hn1, hn2, hrec1⟩
  conv_lhs => rw [← sepConj_assoc, sepConj_comm (ptsTo _ _ _ ∗ H1) ⌜_⌝, sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨hb2, hrec2⟩
  have hm := ptsTo_merge_zero ptr 24 bs1 bs2 hb1 (by omega)
  refine Entails.trans ?_ (sepExists_intro _ (bs1 ++ bs2))
  refine Entails.trans ?_ (sepExists_intro _ (H1 ∗ H2))
  have hw0 : word64OfBytesLE (bs1 ++ bs2) 0 = word64OfBytesLE bs1 0 :=
    word64OfBytesLE_append_left (by omega)
  refine pure_sepConj_intro_left
    ⟨by rw [List.length_append, hb1, hb2], by rw [hw0]; exact hn1, by rw [hw0]; exact hn2, ?_⟩ ?_
  · intro dst hdst
    have hd := (ptsTo_merge_zero dst 24 bs1 bs2 hb1 (by omega)).symm
    rw [hd]
    have hperm_in :
        ((ptsTo dst .full bs1 ∗ ptsTo (dst + 24#64) .full bs2) ∗ H1 ∗ H2) ⊢
        ((ptsTo dst .full bs1 ∗ H1) ∗ (ptsTo (dst + 24#64) .full bs2 ∗ H2)) := by sep_perm
    have hr1 := hrec1 dst (by omega)
    have hr2 := hrec2 (dst + 24#64) (add_ofNat_bound (n1 := 24) (n2 := 56) (by omega))
    refine Entails.trans hperm_in (Entails.trans (sepConj_mono hr1 hr2) ?_)
    unfold UnchunkedHeaderReceivedOwn AuthenticatorOwn
    apply pure_sepConj_intro_left hdst
    refine Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left (by omega) Entails.rfl) Entails.rfl)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sep_perm
  · have hperm_out :
        ((ptsTo ptr .full bs1 ∗ H1) ∗ ptsTo (ptr + 24#64) .full bs2 ∗ H2) ⊢
        ((ptsTo ptr .full bs1 ∗ ptsTo (ptr + 24#64) .full bs2) ∗ H1 ∗ H2) := by sep_perm
    refine Entails.trans hperm_out ?_
    rw [hm]; exact Entails.rfl

theorem unchunkedCt1Sent_reloc_word0 {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (u : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent (spqrAuthApi F)) :
    UnchunkedCt1SentOwn block ptr .full u ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 0x80 ∧
          word64OfBytesLE bs 0 ≠ vecNoneNicheWord ∧
          word64OfBytesLE bs 0 ≠ resultErrNicheWord ∧
          (∀ dst : BitVec 64, dst.toNat + 0x80 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H) ⊢ UnchunkedCt1SentOwn block dst .full u)⌝ ∗
        ptsTo ptr .full bs ∗ H := by
  conv_lhs => unfold UnchunkedCt1SentOwn AuthenticatorOwn
  apply pure_sepConj_elim_left; intro hbnd
  rw [sepConj_assoc]
  apply pure_sepConj_elim_left; intro _
  have htailRel := Relocatable.seq
    (Relocatable.seq
      (Relocatable.seq
        (relocatable_spqrByteVecOwn block u.auth.macKey)
        (relocatable_spqrByteVecOwn block u.hdr))
      (Relocatable.seq
        (relocatable_spqrByteVecOwn block u.es)
        (relocatable_spqrByteVecOwn block u.ct1)))
    (relocatable_ptsToU64 u.epoch)
  have hbnd24 : (ptr + 24#64).toNat + 104 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 24) (n2 := 104) (by omega)
  have hstep1 := spqrByteVecOwn_reloc_word0 block ptr u.auth.rootKey
  have hstep2 := htailRel (ptr + 24#64) hbnd24
  have hassoc :
      ((SpqrByteVecOwn block ptr .full u.auth.rootKey ∗
        SpqrByteVecOwn block (ptr + 24#64) .full u.auth.macKey) ∗
       SpqrByteVecOwn block (ptr + 0x30#64) .full u.hdr ∗
       SpqrByteVecOwn block (ptr + 0x48#64) .full u.es ∗
       SpqrByteVecOwn block (ptr + 0x60#64) .full u.ct1 ∗
       ptsToU64 (ptr + 0x78#64) .full u.epoch) ⊢
      (SpqrByteVecOwn block ptr .full u.auth.rootKey ∗
       ((((SpqrByteVecOwn block (ptr + 24#64) .full u.auth.macKey ∗
           SpqrByteVecOwn block ((ptr + 24#64) + 24#64) .full u.hdr) ∗
          (SpqrByteVecOwn block (((ptr + 24#64) + 48#64)) .full u.es ∗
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
  apply pure_sepConj_elim_left; rintro ⟨hb1, hn1, hn2, hrec1⟩
  conv_lhs => rw [← sepConj_assoc, sepConj_comm (ptsTo _ _ _ ∗ H1) ⌜_⌝, sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨hb2, hrec2⟩
  have hm := ptsTo_merge_zero ptr 24 bs1 bs2 hb1 (by omega)
  refine Entails.trans ?_ (sepExists_intro _ (bs1 ++ bs2))
  refine Entails.trans ?_ (sepExists_intro _ (H1 ∗ H2))
  have hw0 : word64OfBytesLE (bs1 ++ bs2) 0 = word64OfBytesLE bs1 0 :=
    word64OfBytesLE_append_left (by omega)
  refine pure_sepConj_intro_left
    ⟨by rw [List.length_append, hb1, hb2], by rw [hw0]; exact hn1, by rw [hw0]; exact hn2, ?_⟩ ?_
  · intro dst hdst
    have hd := (ptsTo_merge_zero dst 24 bs1 bs2 hb1 (by omega)).symm
    rw [hd]
    have hperm_in :
        ((ptsTo dst .full bs1 ∗ ptsTo (dst + 24#64) .full bs2) ∗ H1 ∗ H2) ⊢
        ((ptsTo dst .full bs1 ∗ H1) ∗ (ptsTo (dst + 24#64) .full bs2 ∗ H2)) := by sep_perm
    have hr1 := hrec1 dst (by omega)
    have hr2 := hrec2 (dst + 24#64) (add_ofNat_bound (n1 := 24) (n2 := 104) (by omega))
    refine Entails.trans hperm_in (Entails.trans (sepConj_mono hr1 hr2) ?_)
    unfold UnchunkedCt1SentOwn AuthenticatorOwn
    apply pure_sepConj_intro_left hdst
    refine Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left (by omega) Entails.rfl) Entails.rfl)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sep_perm
  · have hperm_out :
        ((ptsTo ptr .full bs1 ∗ H1) ∗ ptsTo (ptr + 24#64) .full bs2 ∗ H2) ⊢
        ((ptsTo ptr .full bs1 ∗ ptsTo (ptr + 24#64) .full bs2) ∗ H1 ∗ H2) := by sep_perm
    refine Entails.trans hperm_out ?_
    rw [hm]; exact Entails.rfl

theorem pack_noHdr_state_none {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr w20 : BitVec 64)
    (s' : NoHdrTy F) (outBs fullBs b1d0 : List (BitVec 8)) (Hrec rest : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hout_len : outBs.length = 928) (hfull_len : fullBs.length = 456) (hb1d0 : b1d0.length = 16)
    (hpref : outBs.take 464 = leBytes64 7#64 ++ fullBs)
    (hrec : ∀ dst : BitVec 64, dst.toNat + 456 ≤ 2 ^ 64 →
      (ptsTo dst .full fullBs ∗ Hrec) ⊢
        UnchunkedNoHeaderReceivedOwn block dst .full s'.uc ∗
        PolyDecoderOwn block (dst + 0x38#64) .full s'.receiving_hdr) :
    (ptsTo outPtr .full outBs ∗
     ptsTo (outPtr + 0x3a0#64) .full (leBytes64 vecNoneNicheWord ++ (leBytes64 w20 ++ b1d0)) ∗
     Hrec ∗ rest) ⊢
      StatesRecvResultOwn (F := F) block outPtr .full
        (.ok { key := none, state := .noHeaderReceived s' }) ∗ rest := by
  have hst : (ptsTo outPtr .full outBs ∗ Hrec) ⊢ StatesOwn block outPtr .full (.noHeaderReceived s') := by
    refine pack_tagged_statesOwn block outPtr 7#64 456 (.noHeaderReceived s') outBs fullBs Hrec
      hout_len (by decide) hfull_len hpref ?_
    have hr := hrec (outPtr + 8#64) (add_ofNat_bound (n1 := 8) (n2 := 456) (by omega))
    have hadj : (outPtr + 8#64) + 0x38#64 = outPtr + 0x40#64 := by
      simp [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadj] at hr
    unfold StatesOwn
    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono hr Entails.rfl)) ?_
    refine Entails.trans ?_ (sepExists_intro _ (outBs.drop 464))
    exact pure_sepConj_intro_left ⟨by omega, by simp [hout_len]⟩ (by sep_perm)
  have hopt := pack_optEpochSecret_none block (outPtr + 0x3a0#64) w20 b1d0
    (add_ofNat_bound (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb1d0
  unfold StatesRecvResultOwn; dsimp only
  have hperm :
      (ptsTo outPtr .full outBs ∗
       ptsTo (outPtr + 0x3a0#64) .full (leBytes64 vecNoneNicheWord ++ (leBytes64 w20 ++ b1d0)) ∗
       Hrec ∗ rest) ⊢
      ((ptsTo outPtr .full outBs ∗ Hrec) ∗
       ptsTo (outPtr + 0x3a0#64) .full (leBytes64 vecNoneNicheWord ++ (leBytes64 w20 ++ b1d0)) ∗
       rest) := by sep_perm
  exact Entails.trans hperm
    (Entails.trans (sepConj_mono hst (sepConj_mono hopt Entails.rfl)) (by sep_perm))

theorem pack_hdrRecv_state_none {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr w20 : BitVec 64)
    (hr : HdrRecvTy F) (outBs fullBs b1d0 : List (BitVec 8)) (Hrec rest : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hout_len : outBs.length = 928) (hfull_len : fullBs.length = 480) (hb1d0 : b1d0.length = 16)
    (hpref : outBs.take 488 = leBytes64 8#64 ++ fullBs)
    (hrec : ∀ dst : BitVec 64, dst.toNat + 480 ≤ 2 ^ 64 →
      (ptsTo dst .full fullBs ∗ Hrec) ⊢
        UnchunkedHeaderReceivedOwn block dst .full hr.uc ∗
        PolyDecoderOwn block (dst + 0x50#64) .full hr.receiving_ek) :
    (ptsTo outPtr .full outBs ∗
     ptsTo (outPtr + 0x3a0#64) .full (leBytes64 vecNoneNicheWord ++ (leBytes64 w20 ++ b1d0)) ∗
     Hrec ∗ rest) ⊢
      StatesRecvResultOwn (F := F) block outPtr .full
        (.ok { key := none, state := .headerReceived hr }) ∗ rest := by
  have hst : (ptsTo outPtr .full outBs ∗ Hrec) ⊢ StatesOwn block outPtr .full (.headerReceived hr) := by
    refine pack_tagged_statesOwn block outPtr 8#64 480 (.headerReceived hr) outBs fullBs Hrec
      hout_len (by decide) hfull_len hpref ?_
    have hrc := hrec (outPtr + 8#64) (add_ofNat_bound (n1 := 8) (n2 := 480) (by omega))
    have hadj : (outPtr + 8#64) + 0x50#64 = outPtr + 0x58#64 := by
      simp [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadj] at hrc
    unfold StatesOwn
    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono hrc Entails.rfl)) ?_
    refine Entails.trans ?_ (sepExists_intro _ (outBs.drop 488))
    exact pure_sepConj_intro_left ⟨by omega, by simp [hout_len]⟩ (by sep_perm)
  have hopt := pack_optEpochSecret_none block (outPtr + 0x3a0#64) w20 b1d0
    (add_ofNat_bound (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb1d0
  unfold StatesRecvResultOwn; dsimp only
  have hperm :
      (ptsTo outPtr .full outBs ∗
       ptsTo (outPtr + 0x3a0#64) .full (leBytes64 vecNoneNicheWord ++ (leBytes64 w20 ++ b1d0)) ∗
       Hrec ∗ rest) ⊢
      ((ptsTo outPtr .full outBs ∗ Hrec) ∗
       ptsTo (outPtr + 0x3a0#64) .full (leBytes64 vecNoneNicheWord ++ (leBytes64 w20 ++ b1d0)) ∗
       rest) := by sep_perm
  exact Entails.trans hperm
    (Entails.trans (sepConj_mono hst (sepConj_mono hopt Entails.rfl)) (by sep_perm))

theorem pack_ct1Ack_state_none {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr w20 : BitVec 64)
    (s' : Ct1AckTy F) (outBs fullBs b1d0 : List (BitVec 8)) (Hrec rest : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hout_len : outBs.length = 928) (hfull_len : fullBs.length = 528) (hb1d0 : b1d0.length = 16)
    (hpref : outBs.take 536 = leBytes64 11#64 ++ fullBs)
    (hrec : ∀ dst : BitVec 64, dst.toNat + 528 ≤ 2 ^ 64 →
      (ptsTo dst .full fullBs ∗ Hrec) ⊢
        UnchunkedCt1SentOwn block dst .full s'.uc ∗
        PolyDecoderOwn block (dst + 0x80#64) .full s'.receiving_ek) :
    (ptsTo outPtr .full outBs ∗
     ptsTo (outPtr + 0x3a0#64) .full (leBytes64 vecNoneNicheWord ++ (leBytes64 w20 ++ b1d0)) ∗
     Hrec ∗ rest) ⊢
      StatesRecvResultOwn (F := F) block outPtr .full
        (.ok { key := none, state := .ct1Acknowledged s' }) ∗ rest := by
  have hst : (ptsTo outPtr .full outBs ∗ Hrec) ⊢ StatesOwn block outPtr .full (.ct1Acknowledged s') := by
    refine pack_tagged_statesOwn block outPtr 11#64 528 (.ct1Acknowledged s') outBs fullBs Hrec
      hout_len (by decide) hfull_len hpref ?_
    have hrc := hrec (outPtr + 8#64) (add_ofNat_bound (n1 := 8) (n2 := 528) (by omega))
    have hadj : (outPtr + 8#64) + 0x80#64 = outPtr + 0x88#64 := by
      simp [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadj] at hrc
    unfold StatesOwn
    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono hrc Entails.rfl)) ?_
    refine Entails.trans ?_ (sepExists_intro _ (outBs.drop 536))
    exact pure_sepConj_intro_left ⟨by omega, by simp [hout_len]⟩ (by sep_perm)
  have hopt := pack_optEpochSecret_none block (outPtr + 0x3a0#64) w20 b1d0
    (add_ofNat_bound (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb1d0
  unfold StatesRecvResultOwn; dsimp only
  have hperm :
      (ptsTo outPtr .full outBs ∗
       ptsTo (outPtr + 0x3a0#64) .full (leBytes64 vecNoneNicheWord ++ (leBytes64 w20 ++ b1d0)) ∗
       Hrec ∗ rest) ⊢
      ((ptsTo outPtr .full outBs ∗ Hrec) ∗
       ptsTo (outPtr + 0x3a0#64) .full (leBytes64 vecNoneNicheWord ++ (leBytes64 w20 ++ b1d0)) ∗
       rest) := by sep_perm
  exact Entails.trans hperm
    (Entails.trans (sepConj_mono hst (sepConj_mono hopt Entails.rfl)) (by sep_perm))

theorem pack_ct2Sampled_state_none {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr w20 : BitVec 64)
    (ct2s : Ct2SampledTy F) (outBs fullBs b1d0 : List (BitVec 8)) (Hrec rest : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hout_len : outBs.length = 928) (hfull_len : fullBs.length = 456) (hb1d0 : b1d0.length = 16)
    (hpref : outBs.take 464 = leBytes64 12#64 ++ fullBs)
    (hrec : ∀ dst : BitVec 64, dst.toNat + 456 ≤ 2 ^ 64 →
      (ptsTo dst .full fullBs ∗ Hrec) ⊢ ChunkedCt2SampledOwn block dst .full ct2s) :
    (ptsTo outPtr .full outBs ∗
     ptsTo (outPtr + 0x3a0#64) .full (leBytes64 vecNoneNicheWord ++ (leBytes64 w20 ++ b1d0)) ∗
     Hrec ∗ rest) ⊢
      StatesRecvResultOwn (F := F) block outPtr .full
        (.ok { key := none, state := .ct2Sampled ct2s }) ∗ rest := by
  have hst : (ptsTo outPtr .full outBs ∗ Hrec) ⊢ StatesOwn block outPtr .full (.ct2Sampled ct2s) := by
    refine pack_tagged_statesOwn block outPtr 12#64 456 (.ct2Sampled ct2s) outBs fullBs Hrec
      hout_len (by decide) hfull_len hpref ?_
    have hrc := hrec (outPtr + 8#64) (add_ofNat_bound (n1 := 8) (n2 := 456) (by omega))
    unfold StatesOwn
    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono hrc Entails.rfl)) ?_
    refine Entails.trans ?_ (sepExists_intro _ (outBs.drop 464))
    exact pure_sepConj_intro_left ⟨by omega, by simp [hout_len]⟩ (by sep_perm)
  have hopt := pack_optEpochSecret_none block (outPtr + 0x3a0#64) w20 b1d0
    (add_ofNat_bound (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb1d0
  unfold StatesRecvResultOwn; dsimp only
  have hperm :
      (ptsTo outPtr .full outBs ∗
       ptsTo (outPtr + 0x3a0#64) .full (leBytes64 vecNoneNicheWord ++ (leBytes64 w20 ++ b1d0)) ∗
       Hrec ∗ rest) ⊢
      ((ptsTo outPtr .full outBs ∗ Hrec) ∗
       ptsTo (outPtr + 0x3a0#64) .full (leBytes64 vecNoneNicheWord ++ (leBytes64 w20 ++ b1d0)) ∗
       rest) := by sep_perm
  exact Entails.trans hperm
    (Entails.trans (sepConj_mono hst (sepConj_mono hopt Entails.rfl)) (by sep_perm))

end LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtPack
