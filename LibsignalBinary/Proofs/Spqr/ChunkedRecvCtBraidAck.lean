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
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvCtLeaf -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.RawVecBase

/-!
# SPQR v1.6.0 `EkReceivedCt1Sampled::recv_ct1_ack` & Shared `send_ct2` Braid Helpers (`ChunkedRecvCtBraidAck`)

Proves `AbiCallOk` for `chunked::send_ct::EkReceivedCt1Sampled::recv_ct1_ack` and shared
`SendCt2OutOwn` unpacking/length lemmas in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidAck

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_mono sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch PolyEncoder MlKem spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (
  Ct1SentEkReceived Ct2Sent
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecOwn AuthenticatorOwn PointSliceOwn PolySliceOwn PolyEncoderOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable add_ofNat_bound relocatable_authenticatorOwn ptsToUninit_split2
)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  reclaim_byteVec_buf
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedCt1SentEkReceivedOwn UnchunkedCt2SentOwn
  ChunkedEkReceivedCt1SampledOwn ChunkedCt2SampledOwn
  dropGlueSpec dropGlueSpec_frameX16 dropGlueSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.RawVecBase (
  ptsToU64_pair_eq
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx LogFilterOff
  ct1SentEkRecvSendCt2Atom sendCt2EncoderAtom ekRecvCt1SampledRecvCt1AckAtom dropGluePoly16Atom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  SendCt2OutOwn
  ct1SentEkRecvSendCt2Spec ct1SentEkRecvSendCt2Spec_frameX16 ct1SentEkRecvSendCt2Spec_frameX30
  sendCt2EncoderSpec_frameX16 sendCt2EncoderSpec_frameX30
  ekRecvCt1SampledRecvCt1AckSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvCtLeaf (
  sendCt2EncPhysNeed sendCt2EncSlotsNeed sendCt2EncStackNeed send_ct2_encoder_ok
)

attribute [local simp]
  ct1SentEkRecvSendCt2Spec_frameX16 ct1SentEkRecvSendCt2Spec_frameX30
  sendCt2EncoderSpec_frameX16 sendCt2EncoderSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30

/-! ## 1. Budget Combinators & Shared Braid Helpers -/

/-- Parameterized physical heap budget for `EkReceivedCt1Sampled::recv_ct1_ack`. -/
@[expose] def ekRecvAckPhysNeedOf {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) (sendCt2PN : Nat → Nat) (ct1Len : Nat) : Nat :=
  sendCt2PN ct1Len + sendCt2EncPhysNeed deps

/-- Parameterized slot heap budget for `EkReceivedCt1Sampled::recv_ct1_ack`. -/
@[expose] def ekRecvAckSlotsNeedOf {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) (sendCt2SlN : Nat) : Nat :=
  sendCt2SlN + sendCt2EncSlotsNeed deps

/-- Parameterized stack budget for `EkReceivedCt1Sampled::recv_ct1_ack`. -/
@[expose] def ekRecvAckStackNeedOf {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) (sendCt2SN : Nat) : Nat :=
  0xb0 + Nat.max sendCt2SN
    (Nat.max (sendCt2EncStackNeed deps) (Nat.max deps.deallocSN deps.dropPoly16SN))

theorem pull_front (P : SepProp) : P = P := rfl
@[local simp] private theorem readSlice_pair64 (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  simp [AtomSep.Pure.readSlice]
theorem pull_pure_ne (p v : BitVec 64) {Q : Prop} :
    (⌜p ≠ v ∧ Q⌝ : SepProp) = ⌜p ≠ v ∧ Q⌝ := rfl
theorem pull_pure_len_right {P : Prop} (bs : List (BitVec 8)) (n : Nat) :
    (⌜P ∧ bs.length = n⌝ : SepProp) = ⌜P ∧ bs.length = n⌝ := rfl
theorem pull_pure_le_right {a : Nat} (b : Nat) : (⌜a ≤ b⌝ : SepProp) = ⌜a ≤ b⌝ := rfl
theorem pull_pure_entails {A B : SepProp} (H : SepProp) :
    (⌜(A ∗ H) ⊢ B⌝ : SepProp) = ⌜(A ∗ H) ⊢ B⌝ := rfl
theorem pull_sepExists_nat {Body : Nat → SepProp} :
    (∃ₛ n : Nat, Body n) = (∃ₛ n : Nat, Body n) := rfl

theorem reaches_unpack_reloc {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {sz : Nat} {P : BitVec 64 → SepProp} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hRel : Relocatable sz P) (ptr : BitVec 64) (hbnd : ptr.toNat + sz ≤ 2 ^ 64)
    (hk : ∀ (bs : List (BitVec 8)) (H : SepProp),
      bs.length = sz →
      (∀ dst, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ P dst) →
      Reaches onExit pc (ptsTo ptr .full bs ∗ H ∗ rest) post) :
    Reaches onExit pc (P ptr ∗ rest) post := by
  refine Reaches.mono_pre (sepConj_mono (hRel ptr hbnd) Entails.rfl) ?_
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro bs
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro H
  rw [sepConj_assoc, sepConj_assoc]
  exact Reaches.pure_left fun ⟨hlen, hrec⟩ => hk bs H hlen hrec

theorem pure_intro_left {φ : Prop} {P : SepProp} (hφ : φ) : P ⊢ ⌜φ⌝ ∗ P :=
  pure_sepConj_intro_left hφ Entails.rfl

theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

/-- Tail of an unpacked `SpqrByteVecOwn`. -/
def ByteVecTail (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (bufPtr : BitVec 64) (len : Nat) : SepProp :=
  if cap = 0 then emp
  else ptsToUninit (bufPtr + BitVec.ofNat 64 len) (cap - len) ∗ block bufPtr cap

theorem spqrByteVecOwn_unpack (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block hdrPtr .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo bufPtr .full bs ∗
        ByteVecTail block cap bufPtr bs.length := by
  unfold SpqrByteVecOwn ByteVecTail
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro hpure
  apply Entails.trans _ (sepExists_intro _ cap)
  apply Entails.trans _ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (pure_intro_left hpure)
  by_cases hc : cap = 0
  · subst hc
    have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hbs; simp only [↓reduceIte, ptsTo_nil, sepConj_emp]; exact Entails.rfl
  · simp only [hc, ↓reduceIte]; sep_perm

theorem reaches_unpack_byteVec {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hdrPtr : BitVec 64) (bs : List (BitVec 8))
    (hk : ∀ cap bufPtr,
      hdrPtr.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 →
      Reaches onExit pc
        (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
          ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsTo bufPtr .full bs ∗ ByteVecTail block cap bufPtr bs.length ∗ rest) post) :
    Reaches onExit pc (SpqrByteVecOwn block hdrPtr .full bs ∗ rest) post := by
  refine Reaches.mono_pre (sepConj_mono (spqrByteVecOwn_unpack block hdrPtr bs) Entails.rfl) ?_
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro cap
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro bufPtr
  rw [sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_assoc]
  exact Reaches.pure_left fun ⟨h1, h2, h3, h4, h5⟩ => hk cap bufPtr h1 h2 h3 h4 h5

theorem byteVecTail_reclaim {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {cap : Nat} {bufPtr : BitVec 64} {bs : List (BitVec 8)}
    (hcap0 : cap ≠ 0) (hle : bs.length ≤ cap) (hcap : cap < 2 ^ 63) :
    (ptsTo bufPtr .full bs ∗ ByteVecTail m.Block cap bufPtr bs.length) ⊢
      |==> (ptsToUninit bufPtr cap ∗ m.Block bufPtr cap) := by
  unfold ByteVecTail; simp only [hcap0, ↓reduceIte]
  exact reclaim_byteVec_buf m hle hcap

theorem cap_ofNat64_eq_zero_iff {cap : Nat} (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap == 0#64) = true ↔ cap = 0 := by
  rw [beq_iff_eq]
  constructor
  · intro h
    have hnat := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hnat
    exact hnat
  · rintro rfl; rfl

theorem ptsTo_48_split (p : BitVec 64) {bs : List (BitVec 8)}
    (_hbnd : p.toNat + 48 ≤ 2 ^ 64) (hlen : bs.length = 48) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (p + 0x20#64) .full (leBytes128 (word128OfBytesLE bs 32))) := by
  have hb : bs =
      (leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) ++
        leBytes128 (word128OfBytesLE bs 32) := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
    have h1 : bs = bs.take 32 ++ bs.drop 32 := (List.take_append_drop 32 bs).symm
    have h2 : bs.take 32 = bs.take 16 ++ (bs.drop 16).take 16 := by
      simpa [List.take_add] using (List.take_add (l := bs) (i := 16) (j := 16))
    have h3 : bs.drop 32 = (bs.drop 32).take 16 := by
      rw [List.take_of_length_le (by simp [hlen])]
    conv_lhs => rw [h1, h2, h3]
    simp [List.append_assoc]
  conv_lhs => rw [hb]
  rw [ptsTo_append (by simp only [List.length_append, AtomSep.length_leBytes128]; omega)]
  simp only [List.length_append, AtomSep.length_leBytes128]

theorem ptsTo_48_split3 (p : BitVec 64) {bs : List (BitVec 8)}
    (hbnd : p.toNat + 48 ≤ 2 ^ 64) (hlen : bs.length = 48) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (p + 0x10#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (p + 0x20#64) .full (leBytes128 (word128OfBytesLE bs 32))) := by
  rw [ptsTo_48_split p hbnd hlen,
      ptsTo_append (addr := p) (bs1 := leBytes128 (word128OfBytesLE bs 0))
        (bs2 := leBytes128 (word128OfBytesLE bs 16))
        (by simp only [AtomSep.length_leBytes128]; omega)]
  simp only [AtomSep.length_leBytes128, sepConj_assoc]

/-- Output byte lengths and `Ct2Sent` state produced by `Ct1SentEkReceived::send_ct2`. -/
theorem send_ct2_lengths {F : ShaCompress} {K : MlKem}
    {u : Ct1SentEkReceived (spqrAuthApi F)}
    {uc2 : Ct2Sent (spqrAuthApi F)} {ct2 mac : List (BitVec 8)}
    (h : u.send_ct2 K = .ok (uc2, ct2, mac)) :
    uc2 = { epoch := u.epoch, auth := u.auth } ∧ ct2.length = 128 ∧ mac.length = 32 := by
  unfold Ct1SentEkReceived.send_ct2 at h
  rcases henc : CryptoVerification.LibsignalSpqrV1.encaps2 K u.ek u.es with _ | ct2'
  · simp [henc, Bind.bind, Except.bind] at h
  have hct2_len : ct2'.length = 128 := by
    unfold CryptoVerification.LibsignalSpqrV1.encaps2 at henc
    rcases hfix :
        CryptoVerification.LibsignalSpqrV1.potentially_fix_state_incorrectly_encoded_by_libcrux_issue_1275 u.es
      with _ | maybeFix
    · simp [hfix, Bind.bind, Except.bind] at henc
    simp only [hfix, Bind.bind, Except.bind] at henc
    cases hb1 : CryptoVerification.LibsignalSpqrV1.bytesToVector?
        CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_STATE_SIZE (maybeFix.getD u.es) <;>
      cases hb2 : CryptoVerification.LibsignalSpqrV1.bytesToVector?
        CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE u.ek <;>
      simp [hb1, hb2] at henc
    subst henc
    exact (K.encaps2 _ _).toList_length
  simp only [henc, Bind.bind, Except.bind, liftM, monadLift, MonadLift.monadLift,
    CryptoVerification.LibsignalSpqrV1.liftSpqrPanic] at h
  have hmac_eq : (spqrAuthApi F).mac_ct u.auth u.epoch (u.ct1 ++ ct2') =
      u.auth.macCt F u.epoch (u.ct1 ++ ct2') := rfl
  rcases hmac : (spqrAuthApi F).mac_ct u.auth u.epoch (u.ct1 ++ ct2') with p | mac'
  · simp [hmac] at h
  · simp only [hmac, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨huc, rfl, rfl⟩
    rw [hmac_eq] at hmac
    unfold CryptoVerification.LibsignalSpqrV1.Authenticator.macCt at hmac
    dsimp only at hmac
    split at hmac <;> simp at hmac
    subst hmac
    exact ⟨huc.symm, hct2_len,
      CryptoVerification.LibsignalSpqrV1.Authenticator.length_macCtUnchecked _ _ _ _⟩

private theorem recv_ct1_ack_pure {F : ShaCompress} {K : MlKem}
    {self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled
      spqrPolyApi (spqrAuthApi F)}
    {ep : Epoch}
    {res : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F)}
    (h : self.recv_ct1_ack K ep = .ok res) :
    ep = self.uc.epoch ∧
      ∃ uc2 ct2 mac enc,
        self.uc.send_ct2 K = .ok (uc2, ct2, mac) ∧
        CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.send_ct2_encoder spqrPolyApi ct2 mac =
          .ok enc ∧
        res = { uc := uc2, sending_ct2 := enc } := by
  unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.recv_ct1_ack at h
  by_cases hne : ep != self.uc.epoch
  · simp [hne] at h
  · have hep : ep = self.uc.epoch := by simpa [bne_iff_ne] using hne
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
    rcases hs : self.uc.send_ct2 K with _ | ⟨uc2, ct2, mac⟩
    · simp [hs, Bind.bind, Except.bind] at h
    simp only [hs, Bind.bind, Except.bind] at h
    rcases he :
        CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.send_ct2_encoder spqrPolyApi ct2 mac
      with _ | enc
    · simp [he] at h
    simp only [he, Except.ok.injEq] at h
    exact ⟨hep, uc2, ct2, mac, enc, rfl, he, h.symm⟩

private theorem unchunkedCt1SentEkRecv_expose_epoch {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (u : Ct1SentEkReceived (spqrAuthApi F)) :
    UnchunkedCt1SentEkReceivedOwn block p .full u ⊢
      ∃ₛ H : SepProp,
        ⌜(ptsToU64 (p + 0x78#64) .full u.epoch ∗ H) ⊢
          UnchunkedCt1SentEkReceivedOwn block p .full u⌝ ∗
        ptsToU64 (p + 0x78#64) .full u.epoch ∗ H := by
  conv_lhs => unfold UnchunkedCt1SentEkReceivedOwn
  apply pure_sepConj_elim_left; intro hbnd
  let H := AuthenticatorOwn block p .full u.auth ∗
    SpqrByteVecOwn block (p + 0x30#64) .full u.es ∗
    SpqrByteVecOwn block (p + 0x48#64) .full u.ek ∗
    SpqrByteVecOwn block (p + 0x60#64) .full u.ct1
  have hrest : (ptsToU64 (p + 0x78#64) .full u.epoch ∗ H) ⊢
      UnchunkedCt1SentEkReceivedOwn block p .full u := by
    unfold UnchunkedCt1SentEkReceivedOwn; dsimp only [H]
    refine Entails.trans ?_ (pure_intro_left hbnd); sep_perm
  apply Entails.trans _ (sepExists_intro _ H)
  refine Entails.trans ?_ (pure_intro_left hrest)
  dsimp only [H]; sep_perm

private theorem polyEncoder_drop_ready
    {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) (p : BitVec 64) (enc : PolyEncoder) (pa sa : Nat) :
    ∃ (SliceOwn : SepProp),
      AbiCallOk onExit (pl.atomAddr dropGluePoly16Atom.id) ctx
        (dropGlueSpec m.Heap (p + 8#64) 0x180 SliceOwn pa sa deps.dropPoly16SN) ∧
      (PolyEncoderOwn m.Block p .full enc ⊢
        |==> (ptsToUninit p 8 ∗ SliceOwn ∗ ptsToUninit (p + 0x188#64) 8)) := by
  cases hs : enc.s with
  | points pts =>
    by_cases hlen : pts.length = 16
    · refine ⟨PointSliceOwn m.Block (p + 8#64) .full pts,
        deps.drop_poly16_pts_ok (p + 8#64) pts pa sa hlen, ?_⟩
      unfold PolyEncoderOwn; simp only [hs]
      apply sepExists_elim; intro pad0; apply sepExists_elim; intro pad1
      apply pure_sepConj_elim_left; rintro ⟨hbnd, hp0, hp1⟩
      rw [ptsToUninit_split2 p 4 4 (by decide), ptsToUninit_split2 (p + 0x188#64) 4 4 (by decide)]
      simp only [BitVec.add_assoc]; sep_frame
    · refine ⟨⌜False⌝, ?_, ?_⟩
      · apply AbiCallOk.of_exact_stack; intro rb _; dsimp only [dropGlueSpec]
        sep_rw [pull_front (⌜False⌝)]; exact Reaches.pure_left False.elim
      · unfold PolyEncoderOwn; simp only [hs]
        apply sepExists_elim; intro _; apply sepExists_elim; intro _
        apply pure_sepConj_elim_left; intro _
        sep_rw [pull_front (⌜pts.length = 16⌝)]
        exact pure_sepConj_elim_left fun h16 => False.elim (hlen h16)
  | polys polys =>
    by_cases hlen : polys.length = 16
    · refine ⟨PolySliceOwn m.Block (p + 8#64) .full polys,
        deps.drop_poly16_polys_ok (p + 8#64) polys pa sa hlen, ?_⟩
      unfold PolyEncoderOwn; simp only [hs]
      apply sepExists_elim; intro pad0; apply sepExists_elim; intro pad1
      apply pure_sepConj_elim_left; rintro ⟨hbnd, hp0, hp1⟩
      rw [ptsToUninit_split2 p 4 4 (by decide), ptsToUninit_split2 (p + 0x188#64) 4 4 (by decide)]
      simp only [BitVec.add_assoc]; sep_frame
    · refine ⟨⌜False⌝, ?_, ?_⟩
      · apply AbiCallOk.of_exact_stack; intro rb _; dsimp only [dropGlueSpec]
        sep_rw [pull_front (⌜False⌝)]; exact Reaches.pure_left False.elim
      · unfold PolyEncoderOwn; simp only [hs]
        apply sepExists_elim; intro _; apply sepExists_elim; intro _
        apply pure_sepConj_elim_left; intro _
        sep_rw [pull_front (⌜polys.length = 16⌝)]
        exact pure_sepConj_elim_left fun h16 => False.elim (hlen h16)

/-! ## 2. `EkReceivedCt1Sampled::recv_ct1_ack` (Parameterized by `send_ct2_ok`) -/

set_option maxHeartbeats 350000 in
/-- `AbiCallOk` for `EkReceivedCt1Sampled::recv_ct1_ack`, parameterized by `send_ct2`. -/
theorem ek_recv_ct1_sampled_recv_ct1_ack_of_send_ct2
    {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (sendCt2PN : Nat → Nat) (sendCt2SlN sendCt2SN : Nat)
    (hsend_ct2 : ∀ outPtr selfPtr self res dqLog logVal pa sa,
      AbiCallOk onExit (pl.atomAddr ct1SentEkRecvSendCt2Atom.id) ctx
        (ct1SentEkRecvSendCt2Spec F K m.Heap m.Block outPtr selfPtr self res
          (LogFilterOff pl dqLog logVal) pa sa (sendCt2PN self.ct1.length) sendCt2SlN sendCt2SN))
    (outPtr selfPtr : BitVec 64)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled
      spqrPolyApi (spqrAuthApi F))
    (ep : Epoch)
    (res : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (dqLog : Dfrac) (logVal : BitVec 64) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr ekRecvCt1SampledRecvCt1AckAtom.id) ctx
      (ekRecvCt1SampledRecvCt1AckSpec F K m.Heap m.Block outPtr selfPtr self ep res
        (LogFilterOff pl dqLog logVal) pa sa
        (ekRecvAckPhysNeedOf deps sendCt2PN self.uc.ct1.length)
        (ekRecvAckSlotsNeedOf deps sendCt2SlN)
        (ekRecvAckStackNeedOf deps sendCt2SN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded ekRecvCt1SampledRecvCt1AckAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hv38 := hpl.ven_ek_recv_ack 0x38 (by decide)
  have hv70 := hpl.ven_ek_recv_ack 0x70 (by decide)
  have hv84 := hpl.ven_ek_recv_ack 0x84 (by decide)
  have hv98 := hpl.ven_ek_recv_ack 0x98 (by decide)
  have hvb4 := hpl.ven_ek_recv_ack 0xb4 (by decide)
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [ekRecvCt1SampledRecvCt1AckSpec, ekRecvAckPhysNeedOf, ekRecvAckSlotsNeedOf,
    ekRecvAckStackNeedOf]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hres, hout_al, hout_bnd, hself_al, hself_bnd, hpn, hsln⟩ => ?_
  obtain ⟨hep_eq, uc2, ct2, mac, enc, hsend_res, henc_res, rfl⟩ := recv_ct1_ack_pure hres
  obtain ⟨_, hct2_len, hmac_len⟩ := send_ct2_lengths hsend_res
  subst hx0 hx1 hx2
  unfold ChunkedEkReceivedCt1SampledOwn
  sep_rw [pull_front (⌜rb.x1.toNat + 0x210 ≤ 2 ^ 64⌝)]
  apply Reaches.pure_left; intro _
  sep_rw [unchunkedCt1SentEkRecv_expose_epoch m.Block (rb.x1 + 0x190#64) self.uc]
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro Huc_rest
  sep_rw [pull_pure_entails Huc_rest]
  apply Reaches.pure_left; intro hrestore_uc
  have h208 : (rb.x1 + 0x190#64) + 0x78#64 = rb.x1 + 0x208#64 := by simp [BitVec.add_assoc]
  rw [h208] at hrestore_uc ⊢
  sym_stack_alloc 0xb0
  rw [ptsToUninit_split2 (rb.sp - 0xb0#64) 112 64 (by decide),
      ptsToUninit_split2 (rb.sp - 0xb0#64) 8 0x68 (by decide),
      ptsToUninit_split2 ((rb.sp - 0xb0#64) + 112#64) 16 48 (by decide),
      ptsToUninit_split2 (((rb.sp - 0xb0#64) + 112#64) + 16#64) 16 32 (by decide),
      ptsToUninit_split2 ((((rb.sp - 0xb0#64) + 112#64) + 16#64) + 16#64) 16 16 (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sym_steps
  sym_branch hcmp
  · exact False.elim ((bne_iff_ne.mp hcmp) hep_eq)
  sym_steps
  have hsp0_al : ((rb.sp - 0xb0#64) + 8#64).toNat % 8 = 0 ∧ ((rb.sp - 0xb0#64) + 8#64).toNat + 0x68 ≤ 2 ^ 64 := by
    constructor <;> bv_omega
  have hself190_al :
      (rb.x1 + 0x190#64).toNat % 8 = 0 ∧ (rb.x1 + 0x190#64).toNat + 0x80 ≤ 2 ^ 64 := by
    constructor <;> bv_omega
  sep_rw [hrestore_uc]
  have hct2_pa : sendCt2PN self.uc.ct1.length ≤ pa := by omega
  have hct2_sa : sendCt2SlN ≤ sa := by omega
  have hcall_ct2 := hsend_ct2 ((rb.sp - 0xb0#64) + 8#64) (rb.x1 + 0x190#64) self.uc (uc2, ct2, mac)
    dqLog logVal pa sa
  sym_call hcall_ct2
  sep_rw [pull_sepExists_nat]
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro pa1
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro sa1
  rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨hpa1, hsa1⟩
  dsimp only [SendCt2OutOwn]
  unfold UnchunkedCt2SentOwn
  sep_rw [pull_front (⌜((rb.sp - 0xb0#64) + 8#64).toNat + 0x68 ≤ 2 ^ 64⌝)]
  apply Reaches.pure_left; intro hsp8_68
  sep_rw [pull_front (⌜((rb.sp - 0xb0#64) + 8#64).toNat + 0x38 ≤ 2 ^ 64⌝)]
  apply Reaches.pure_left; intro hsp8_38
  sep_rw [pull_front (AuthenticatorOwn m.Block ((rb.sp - 0xb0#64) + 8#64) .full uc2.auth)]
  refine reaches_unpack_reloc (relocatable_authenticatorOwn m.Block uc2.auth)
    ((rb.sp - 0xb0#64) + 8#64) (by omega) fun authBs Hauth hauth_len hauth_rec => ?_
  have hsp_offs :
      ((rb.sp - 0xb0#64) + 8#64) + 0x10#64 = (rb.sp - 0xb0#64) + 0x18#64 ∧
      ((rb.sp - 0xb0#64) + 8#64) + 0x20#64 = (rb.sp - 0xb0#64) + 0x28#64 ∧
      ((rb.sp - 0xb0#64) + 8#64) + 0x30#64 = (rb.sp - 0xb0#64) + 0x38#64 ∧
      ((rb.sp - 0xb0#64) + 8#64) + 0x38#64 = (rb.sp - 0xb0#64) + 0x40#64 ∧
      ((rb.sp - 0xb0#64) + 8#64) + 0x50#64 = (rb.sp - 0xb0#64) + 0x58#64 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [BitVec.add_assoc]
  rw [ptsTo_48_split3 ((rb.sp - 0xb0#64) + 8#64) (by omega) hauth_len, hsp_offs.1, hsp_offs.2.1,
      hsp_offs.2.2.1, hsp_offs.2.2.2.1, hsp_offs.2.2.2.2]
  sep_rw [pull_front (SpqrByteVecOwn m.Block ((rb.sp - 0xb0#64) + 0x40#64) .full ct2)]
  refine reaches_unpack_byteVec ((rb.sp - 0xb0#64) + 0x40#64) ct2 fun ct2Cap ct2Buf _ hct2_le hct2_cap hct2_ne hct2_buf => ?_
  sep_rw [pull_front (SpqrByteVecOwn m.Block ((rb.sp - 0xb0#64) + 0x58#64) .full mac)]
  refine reaches_unpack_byteVec ((rb.sp - 0xb0#64) + 0x58#64) mac fun macCap macBuf _ hmac_le hmac_cap hmac_ne hmac_buf => ?_
  have hsp_vec_offs :
      ((rb.sp - 0xb0#64) + 0x40#64) + 8#64 = (rb.sp - 0xb0#64) + 0x48#64 ∧
      ((rb.sp - 0xb0#64) + 0x40#64) + 16#64 = (rb.sp - 0xb0#64) + 0x50#64 ∧
      ((rb.sp - 0xb0#64) + 0x58#64) + 8#64 = (rb.sp - 0xb0#64) + 0x60#64 ∧
      ((rb.sp - 0xb0#64) + 0x58#64) + 16#64 = (rb.sp - 0xb0#64) + 0x68#64 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [BitVec.add_assoc]
  rw [hsp_vec_offs.1, hsp_vec_offs.2.1, hsp_vec_offs.2.2.1, hsp_vec_offs.2.2.2]
  have hp38 : ((rb.sp - 0xb0#64) + 0x38#64) + 8#64 = (rb.sp - 0xb0#64) + 0x40#64 := by simp [BitVec.add_assoc]
  have hp48 : ((rb.sp - 0xb0#64) + 0x48#64) + 8#64 = (rb.sp - 0xb0#64) + 0x50#64 := by simp [BitVec.add_assoc]
  have hp58 : ((rb.sp - 0xb0#64) + 0x58#64) + 8#64 = (rb.sp - 0xb0#64) + 0x60#64 := by simp [BitVec.add_assoc]
  rw [← hp38]; sep_rw [ptsToU64_pair_eq ((rb.sp - 0xb0#64) + 0x38#64) uc2.epoch (BitVec.ofNat 64 ct2Cap)]
  rw [← hp48]; sep_rw [ptsToU64_pair_eq ((rb.sp - 0xb0#64) + 0x48#64) ct2Buf (BitVec.ofNat 64 ct2.length)]
  rw [← hp58]; sep_rw [ptsToU64_pair_eq ((rb.sp - 0xb0#64) + 0x58#64) (BitVec.ofNat 64 macCap) macBuf]
  rw [ptsToUninit_split2 rb.x0 0x190 0x38 (by decide),
      ptsToUninit_split2 (rb.x0 + 0x190#64) 32 24 (by decide),
      ptsToUninit_split2 ((rb.x0 + 0x190#64) + 32#64) 16 8 (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sym_steps
  have hout_uc2 :
      (ptsTo (rb.x0 + 0x190#64) .full
          (leBytes128 (word128OfBytesLE authBs 0) ++ leBytes128 (word128OfBytesLE authBs 16)) ∗
        ptsTo (rb.x0 + 0x1b0#64) .full (leBytes128 (word128OfBytesLE authBs 32)) ∗
        Hauth ∗
        ptsTo (rb.x0 + 0x1c0#64) .full (leBytes64 uc2.epoch)) ⊢
        UnchunkedCt2SentOwn m.Block (rb.x0 + 0x190#64) .full uc2 := by
    unfold UnchunkedCt2SentOwn ptsToU64
    have h1b0 : (rb.x0 + 0x190#64) + 0x20#64 = rb.x0 + 0x1b0#64 := by simp [BitVec.add_assoc]
    have h1c0 : (rb.x0 + 0x190#64) + 0x30#64 = rb.x0 + 0x1c0#64 := by simp [BitVec.add_assoc]
    have hbnd_uc2 : (rb.x0 + 0x190#64).toNat + 0x38 ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := 0x190) (n2 := 0x38) (by omega)
    rw [← h1b0, ← sepConj_assoc, ← ptsTo_48_split (rb.x0 + 0x190#64) (by omega) hauth_len, h1c0]
    sep_rw [hauth_rec (rb.x0 + 0x190#64) (by omega)]
    exact pure_intro_left hbnd_uc2
  sep_rw [hout_uc2]
  have hsp_loc_reclaim :
      (ptsTo (rb.sp - 0xb0#64) .full (leBytes64 rb.x2) ∗
        ptsTo ((rb.sp - 0xb0#64) + 8#64) .full (leBytes128 (word128OfBytesLE authBs 0)) ∗
        ptsTo ((rb.sp - 0xb0#64) + 24#64) .full (leBytes128 (word128OfBytesLE authBs 16)) ∗
        ptsTo ((rb.sp - 0xb0#64) + 40#64) .full (leBytes128 (word128OfBytesLE authBs 32)) ∗
        ptsTo ((rb.sp - 0xb0#64) + 56#64) .full (leBytes64 uc2.epoch ++ leBytes64 (BitVec.ofNat 64 ct2Cap)) ∗
        ptsTo ((rb.sp - 0xb0#64) + 72#64) .full (leBytes64 ct2Buf ++ leBytes64 (BitVec.ofNat 64 ct2.length)) ∗
        ptsTo ((rb.sp - 0xb0#64) + 88#64) .full (leBytes64 (BitVec.ofNat 64 macCap) ++ leBytes64 macBuf) ∗
        ptsToU64 ((rb.sp - 0xb0#64) + 104#64) .full (BitVec.ofNat 64 mac.length)) ⊢
        |==> ptsToUninit (rb.sp - 0xb0#64) 112 := by
    rw [ptsToUninit_split2 (rb.sp - 0xb0#64) 8 104 (by decide),
        ptsToUninit_split2 ((rb.sp - 0xb0#64) + 8#64) 48 56 (by decide),
        ptsToUninit_split2 ((rb.sp - 0xb0#64) + 8#64) 16 32 (by decide),
        ptsToUninit_split2 (((rb.sp - 0xb0#64) + 8#64) + 16#64) 16 16 (by decide),
        ptsToUninit_split2 (((rb.sp - 0xb0#64) + 8#64) + 48#64) 32 24 (by decide),
        ptsToUninit_split2 (((rb.sp - 0xb0#64) + 8#64) + 48#64) 16 16 (by decide),
        ptsToUninit_split2 ((((rb.sp - 0xb0#64) + 8#64) + 48#64) + 32#64) 16 8 (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sep_frame
  sep_rw [hsp_loc_reclaim]
  have henc_pa : sendCt2EncPhysNeed deps ≤ pa1 := by omega
  have henc_sa : sendCt2EncSlotsNeed deps ≤ sa1 := by omega
  have henc_call := send_ct2_encoder_ok hpl hctx deps rb.x0 ct2Buf macBuf .full .full ct2 mac enc
    pa1 sa1 hct2_len hmac_len
  sym_call henc_call
  sep_rw [pull_sepExists_nat]
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro pa2
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro sa2
  rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨hpa2, hsa2⟩
  sym_branch hcbz_mac
  · exfalso; have := (cap_ofNat64_eq_zero_iff hmac_cap).mp hcbz_mac; omega
  have hmac_nz : macCap ≠ 0 := by omega
  sep_rw [byteVecTail_reclaim m hmac_nz hmac_le hmac_cap]
  sym_steps
  have hfree_mac := deps.dealloc_no_refund_ok macBuf macCap pa2 sa2
  sym_call hfree_mac
  sym_branch hcbz_ct2
  · exfalso; have := (cap_ofNat64_eq_zero_iff hct2_cap).mp hcbz_ct2; omega
  have hct2_nz : ct2Cap ≠ 0 := by omega
  sep_rw [byteVecTail_reclaim m hct2_nz hct2_le hct2_cap]
  sym_steps
  have hfree_ct2 := deps.dealloc_no_refund_ok ct2Buf ct2Cap pa2 sa2
  sym_call hfree_ct2
  obtain ⟨SliceOwn, hdrop_call, hdrop_prep⟩ := polyEncoder_drop_ready deps rb.x1 self.sending_ct1 pa2 sa2
  sep_rw [hdrop_prep]
  sym_steps
  sym_stack_free
  sym_call hdrop_call
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro physAfter
  sep_rw [pull_pure_le_right physAfter]; apply pure_sepConj_elim_left; intro hpa_le
  have hout_res :
      (PolyEncoderOwn m.Block rb.x0 .full enc ∗
        UnchunkedCt2SentOwn m.Block (rb.x0 + 0x190#64) .full uc2) ⊢
        ChunkedCt2SampledOwn m.Block rb.x0 .full { uc := uc2, sending_ct2 := enc } := by
    unfold ChunkedCt2SampledOwn
    exact pure_intro_left hout_bnd
  sep_rw [hout_res]
  apply Entails.trans _ (sepExists_intro _ physAfter)
  apply Entails.trans _ (sepExists_intro _ sa2)
  refine Entails.trans ?_ (pure_intro_left ⟨by omega, by omega⟩)
  rw [ptsToUninit_split2 rb.x1 0x190 0x80 (by decide),
      ptsToUninit_split2 rb.x1 8 0x188 (by decide),
      ptsToUninit_split2 (rb.x1 + 8#64) 0x180 8 (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sep_frame

end LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidAck
