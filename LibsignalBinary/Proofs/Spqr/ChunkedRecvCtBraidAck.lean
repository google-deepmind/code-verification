/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Core.Pure
public import ProofLib.Arm64.Core.ObjUnit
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
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import GeneratedLean.VDec.SpqrV5ChunkedRecvCtAck1Decomp
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.StatesDefs

/-!
# SPQR v1.6.0 `EkReceivedCt1Sampled::recv_ct1_ack` & Shared `send_ct2` Braid Helpers (`ChunkedRecvCtBraidAck`)

Proves `AbiCallOk` for `chunked::send_ct::EkReceivedCt1Sampled::recv_ct1_ack` via ProofLib V5
(`SpqrV5ChunkedRecvCtAck1Decomp`) and shared `SendCt2OutOwn` unpacking/length lemmas in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidAck

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  tpidrOwn
  sepConj_assoc sepConj_emp emp_sepConj
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_left
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  sepImp_intro sepOr_elim
  ptsTo_nil ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSig FnSpecAt AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open ProofLib.V4 (
  V4CallSpec Val AllocaId AllocaSlot CallConv CallConvId
  wpFnTerm wpTerm envGetList
)
open ProofLib.V4.Tactics (wpTerm_tailCall_erased)
open ProofLib.Arm64.V4 (
  Arm64EnvCtx Arm64AtomCalleeDesc FrameChunksAbLayout
  Arm64AbiLowerSoundTermTpidrWithTailAlloca
  arm64V4Arch arm64AtomBridge_abiLowerSoundTermTpidrWithTailAlloca
  allocaRes allocaRes_singleton aapcs64CallConv
)
open ProofLib.Arm64.V4.Bridges (
  mkV4GprSpec matchGprList matchGprList_map_w64 callConvToCallSig?_aapcs64C
  wpOps_call_mkV4GprSpec_void_erased wpOps_call_mkV4GprSpec_ret64_erased
)
open ProofLib.Arm64.V5 (aapcs64GprVals)
open GeneratedLean.VDec.SpqrV5ChunkedRecvCtAck1Decomp (
  spqrChunkedRecvCtAck1_cc spqrChunkedRecvCtAck1_ccTable spqrChunkedRecvCtAck1_hints
  spqrChunkedRecvCtAck1_l1 spqrChunkedRecvCtAck1_l2 spqrChunkedRecvCtAck1_atom_ok
)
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
  dropGlueSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx LogFilterOff
  ct1SentEkRecvSendCt2Atom sendCt2EncoderAtom ekRecvCt1SampledRecvCt1AckAtom dropGluePoly16Atom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps freeBlockNoRefundSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  SendCt2OutOwn
  ct1SentEkRecvSendCt2Spec sendCt2EncoderSpec ekRecvCt1SampledRecvCt1AckSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvCtLeaf (
  sendCt2EncPhysNeed sendCt2EncSlotsNeed sendCt2EncStackNeed send_ct2_encoder_ok
)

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

/-! ## 2. ProofLib V5 Bridge Helpers & `EkReceivedCt1Sampled::recv_ct1_ack` -/

private theorem mallocngHeap_dup_tpidr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pa sa : Nat) :
    m.Heap pa sa ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ m.Heap pa sa := by
  rw [m.heap_eq_errno_sep pa sa]
  unfold VerifiedLibraries.MuslRust.ErrnoOwn
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro tp
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro ev
  refine Entails.trans ?_ (sepExists_intro _ tp)
  have hdup : tpidrOwn .discarded tp ⊢ tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp :=
    Entails.of_eq (AtomSep.pers_dup _)
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hdup)) ?_
  refine Entails.trans (by sep_perm) ?_
  refine sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ tp))
  rw [← sepConj_assoc]
  exact sepConj_mono_left _
    (sepExists_intro (fun errnoVal => tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full errnoVal) ev)

private theorem ekRecvAck_relocs_offsets_ok :
    ekRecvCt1SampledRecvCt1AckAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        ([0x38, 0x70, 0x84, 0x98, 0xb4, 0xd0] : List Nat).contains r.offset
      else true) = true := by
  decide +kernel

private theorem ekRecvAck_veneers_loaded {pl : LinkPlacement} {ctx : SepProp}
    (hpl : SpqrRecvPlacement pl) :
    ctx ⊢ AtomVeneersLoaded ekRecvCt1SampledRecvCt1AckAtom pl := by
  refine Entails.trans (Entails.trans (Entails.of_eq (emp_sepConj ctx).symm) (sepConj_elim_left _ _)) ?_
  refine atomVeneersLoaded_of_relocs fun r hr hkind => ?_
  have hall := List.all_eq_true.mp ekRecvAck_relocs_offsets_ok r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  simp only [hk, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq] at hall
  exact hpl.ven_ek_recv_ack r.offset hall

private theorem ack_no_call_sym3 :
    spqrChunkedRecvCtAck1_l1.blocks.all (fun b =>
      b.ops.all (fun op => match op with | .call 3 _ _ => false | _ => true)) = true := by
  decide +kernel

private theorem ack_only_tail_sym3 :
    spqrChunkedRecvCtAck1_l1.blocks.all (fun b =>
      match b.term with | .tailCall s _ _ => s == 3 | _ => true) = true := by
  decide +kernel

private theorem ack_ab0_align16 {ab : AllocaId → BitVec 64}
    (hAb : FrameChunksAbLayout 176 spqrChunkedRecvCtAck1_hints.chunks ab) :
    (ab 0).toNat % 16 = 0 := by
  unfold FrameChunksAbLayout at hAb
  rcases hAb with ⟨sp0, hspAl, hEq⟩
  have hab0 : ab 0 = sp0 + BitVec.ofInt 64 (-176) := by
    rw [hEq]; rfl
  rw [hab0, BitVec.toNat_add]
  have h176 : (BitVec.ofInt 64 (-176)).toNat = 2 ^ 64 - 176 := by decide
  have hlt : sp0.toNat < 2 ^ 64 := sp0.isLt
  rw [h176]
  omega

private theorem bv64_add_align8 {p : BitVec 64} {n : Nat}
    (hAl : p.toNat % 8 = 0) (hN8 : n % 8 = 0)
    (k : Nat) (hNlt : n < 2 ^ 64) (hPk : p.toNat + (n + k) ≤ 2 ^ 64) (hkPos : 0 < k) :
    (p + BitVec.ofNat 64 n).toNat % 8 = 0 ∧ (p + BitVec.ofNat 64 n).toNat + k ≤ 2 ^ 64 := by
  have hadd : (p + BitVec.ofNat 64 n).toNat = p.toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNlt,
        Nat.mod_eq_of_lt (by omega)]
  omega

private theorem abiCallOk_bupd_pre {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} (h : AbiCallOk onExit addr ctx spec) :
    AbiCallOk onExit addr ctx { spec with pre := fun rb => |==> spec.pre rb } := by
  rw [AbiCallOk.def_iff] at h ⊢
  intro rb cap hsp hcap
  dsimp only at hcap ⊢
  refine Reaches.bupd_left ?_ (h rb cap hsp hcap)
  refine Entails.trans (by sep_perm : _ ⊢ (|==> spec.pre rb) ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)) ?_
  exact Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_perm))

private theorem dropPolyEncoder_abiCallOk
    {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) (p : BitVec 64) (enc : PolyEncoder) (pa sa : Nat)
    (hp8 : (p + 8#64).toNat + 0x180 ≤ 2 ^ 64) :
    AbiCallOk onExit (pl.atomAddr dropGluePoly16Atom.id) ctx
      { stackNeed := deps.dropPoly16SN
        pre := fun rb =>
          ⌜rb.x0 = p + 8#64⌝ ∗ PolyEncoderOwn m.Block p .full enc ∗ m.Heap pa sa
        post := fun _ _ =>
          ∃ₛ physAfter : Nat,
            ⌜pa ≤ physAfter⌝ ∗ ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 0x180 ∗
              ptsToUninit (p + 0x188#64) 8 ∗ m.Heap physAfter sa } := by
  obtain ⟨SliceOwn, hdrop, hprep⟩ := polyEncoder_drop_ready deps p enc pa sa
  rw [AbiCallOk.def_iff] at hdrop ⊢
  intro rb cap hsp hcap
  dsimp only at hcap ⊢
  refine reaches_pure_4th fun hx0 => ?_
  have hStep := Reaches.frame (ptsToUninit p 8 ∗ ptsToUninit (p + 0x188#64) 8)
    (hdrop rb cap hsp hcap)
  refine Reaches.bupd_left ?_ (Reaches.mono_post (fun pc' => ?_) hStep)
  · refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ hprep)
        (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)))
    dsimp only [dropGlueSpec]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (pure_intro_left ⟨hx0, hp8⟩)))))
    sep_perm
  · dsimp only [dropGlueSpec]
    rw [sepConj_assoc]
    refine sepConj_mono_right _ ?_
    rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro rb'
    refine Entails.trans ?_ (sepExists_intro _ rb')
    rw [sepConj_assoc, sepConj_assoc, sepConj_assoc]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro physAfter
    refine Entails.trans ?_ (sepExists_intro _ physAfter)
    sep_perm

private theorem ack_cc_sig (ccId : CallConvId) (nArgs nRets : Nat) {sn : Nat}
    {calleeCc : CallConv ProofLib.Arm64.V4.Arm64Loc} {sig : CallSig}
    (hLk : spqrChunkedRecvCtAck1_ccTable.lookup ccId = some calleeCc)
    (hSig : ProofLib.Arm64.V4.callConvToCallSig? calleeCc sn .sysv = some sig)
    (hTable : spqrChunkedRecvCtAck1_ccTable.lookup ccId =
      some (aapcs64CallConv nArgs nRets 0 0 false))
    (hnA : nArgs ≤ 8 := by omega) (hnR : nRets ≤ 8 := by omega) :
    calleeCc = aapcs64CallConv nArgs nRets 0 0 false ∧ sig = CallSig.c nArgs nRets sn .sysv := by
  rw [hTable] at hLk
  have hcc : calleeCc = aapcs64CallConv nArgs nRets 0 0 false := (Option.some.inj hLk).symm
  subst hcc
  rw [callConvToCallSig?_aapcs64C nArgs nRets sn .sysv hnA hnR] at hSig
  exact ⟨rfl, (Option.some.inj hSig).symm⟩

private theorem entails_unpack_reloc {sz : Nat} {P : BitVec 64 → SepProp} {rest Q : SepProp}
    (hRel : Relocatable sz P) (ptr : BitVec 64) (hbnd : ptr.toNat + sz ≤ 2 ^ 64)
    (hk : ∀ (bs : List (BitVec 8)) (H : SepProp),
      bs.length = sz →
      (∀ dst, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ P dst) →
      (ptsTo ptr .full bs ∗ H ∗ rest) ⊢ Q) :
    (P ptr ∗ rest) ⊢ Q := by
  refine Entails.trans (sepConj_mono (hRel ptr hbnd) Entails.rfl) ?_
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro bs
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro H
  rw [sepConj_assoc, sepConj_assoc]
  exact pure_sepConj_elim_left fun ⟨hlen, hrec⟩ => hk bs H hlen hrec

private theorem entails_unpack_byteVec {block : BitVec 64 → Nat → SepProp} {rest Q : SepProp}
    (hdrPtr : BitVec 64) (bs : List (BitVec 8))
    (hk : ∀ cap bufPtr,
      hdrPtr.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 →
      (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo bufPtr .full bs ∗ ByteVecTail block cap bufPtr bs.length ∗ rest) ⊢ Q) :
    (SpqrByteVecOwn block hdrPtr .full bs ∗ rest) ⊢ Q := by
  refine Entails.trans (sepConj_mono (spqrByteVecOwn_unpack block hdrPtr bs) Entails.rfl) ?_
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
  rw [sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_assoc]
  exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5⟩ => hk cap bufPtr h1 h2 h3 h4 h5

private theorem wpTerm_tailCall_withTailAlloca_gpr0
    {envCtx : Arm64EnvCtx} {bid : ProofLib.V4.BlockId}
    {jump : ProofLib.V4.BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {sym : ProofLib.V4.SymId} {cc : CallConvId} {nArgs : Nat}
    {argVars : List ProofLib.V4.VarId} {env : List Val}
    {allocas : List AllocaSlot} {ab : AllocaId → BitVec 64}
    {P F : SepProp} {pre : List (BitVec 64) → SepProp}
    {cPost : List (BitVec 64) → List (BitVec 64) → SepProp} {argBvs : List (BitVec 64)}
    (hCall : envCtx.calls sym cc
      (ProofLib.Arm64.V4.V4CallSpec.withTailAlloca allocas ab (mkV4GprSpec cc nArgs 0 pre cPost)))
    (hArgs : envGetList env argVars = argBvs.map (Val.int .w64))
    (hLen : argBvs.length = nArgs)
    (hPre : P ⊢ ((|==> allocaRes allocas ab) ∗ pre argBvs ∗ F))
    (hTail : (cPost argBvs [] ∗ F) ⊢ tailPost []) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (.tailCall sym cc argVars) env := by
  refine wpTerm_tailCall_erased (A := arm64V4Arch) hCall (F := F) ?_ fun retVals => ?_
  · refine Entails.trans hPre ?_
    change ((|==> allocaRes allocas ab) ∗ pre argBvs ∗ F) ⊢
      ((|==> allocaRes allocas ab ∗
        (mkV4GprSpec cc nArgs 0 pre cPost).pre (envGetList env argVars)) ∗ F)
    rw [hArgs]; dsimp only [mkV4GprSpec]; rw [matchGprList_map_w64 hLen pre]; sep_perm
  · change ((mkV4GprSpec cc nArgs 0 pre cPost).post (envGetList env argVars) retVals ∗ F) ⊢
      tailPost retVals
    rw [hArgs]; dsimp only [mkV4GprSpec]
    rw [matchGprList_map_w64 hLen (fun xs => matchGprList 0 retVals (cPost xs))]
    cases retVals with
    | nil => exact hTail
    | cons _ _ =>
        dsimp only [matchGprList]
        exact Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim)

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
  have hven : ctx ⊢ AtomVeneersLoaded ekRecvCt1SampledRecvCt1AckAtom pl :=
    ekRecvAck_veneers_loaded hpl
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [ekRecvCt1SampledRecvCt1AckSpec, ekRecvAckPhysNeedOf, ekRecvAckSlotsNeedOf,
    ekRecvAckStackNeedOf] at hcap ⊢
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hres, hout_al, hout_bnd, hself_al, hself_bnd, hpn, hsln⟩ => ?_
  obtain ⟨hep_eq, uc2, ct2, mac, enc, hsend_res, henc_res, rfl⟩ := recv_ct1_ack_pure hres
  obtain ⟨_, hct2_len, hmac_len⟩ := send_ct2_lengths hsend_res
  subst hx0 hx1 hx2
  -- Extract persistent `tpidrOwn .discarded tp` from `m.Heap pa sa` while keeping `m.Heap pa sa`.
  have hDupPre :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsToUninit rb.x0 0x1c8 ∗
        ChunkedEkReceivedCt1SampledOwn m.Block rb.x1 .full self ∗
        m.Heap pa sa ∗ LogFilterOff pl dqLog logVal) ⊢
      ∃ₛ tp : BitVec 64,
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (ptsToUninit rb.x0 0x1c8 ∗
            ChunkedEkReceivedCt1SampledOwn m.Block rb.x1 .full self ∗
            m.Heap pa sa ∗ LogFilterOff pl dqLog logVal)) ∗
        tpidrOwn .discarded tp := by
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ (mallocngHeap_dup_tpidr m pa sa)) ?_)
    rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro tp
    refine Entails.trans ?_ (sepExists_intro _ tp)
    sep_perm
  refine Reaches.mono_pre hDupPre (Reaches.exists_left fun tp => ?_)
  have hself190_al :
      (rb.x1 + 0x190#64).toNat % 8 = 0 ∧ (rb.x1 + 0x190#64).toNat + 0x80 ≤ 2 ^ 64 :=
    bv64_add_align8 hself_al (by decide) 0x80 (by decide) (by omega) (by decide)
  have hself8_bnd : (rb.x1 + 8#64).toNat + 0x180 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 8) (n2 := 0x180) (by omega)
  let maxCS : Nat :=
    Nat.max sendCt2SN (Nat.max (sendCt2EncStackNeed deps) (Nat.max deps.deallocSN deps.dropPoly16SN))
  let calleeStack : Arm64AtomCalleeDesc → Nat := fun d =>
    match d.sym with
    | 0 => sendCt2SN
    | 1 => sendCt2EncStackNeed deps
    | 2 => deps.deallocSN
    | _ => deps.dropPoly16SN
  -- Specs for the 4 external callees (sym 0..2 via `Op.call`, sym 3 via `Term.tailCall` + `withTailAlloca`).
  let sendCt2Pre (ab : AllocaId → BitVec 64) (xs : List (BitVec 64)) : SepProp :=
    ⌜xs = [ab 0 + 8#64, rb.x1 + 0x190#64] ∧ (ab 0).toNat + 112 ≤ 2 ^ 64⌝ ∗
    ptsToUninit (ab 0 + 8#64) 0x68 ∗
    UnchunkedCt1SentEkReceivedOwn m.Block (rb.x1 + 0x190#64) .full self.uc ∗
    m.Heap pa sa ∗ LogFilterOff pl dqLog logVal
  let sendCt2Post (ab : AllocaId → BitVec 64) (_ _ : List (BitVec 64)) : SepProp :=
    ∃ₛ pa1 sa1 : Nat,
      ⌜pa - sendCt2PN self.uc.ct1.length ≤ pa1 ∧ sa - sendCt2SlN ≤ sa1⌝ ∗
      SendCt2OutOwn m.Block (ab 0 + 8#64) .full (uc2, ct2, mac) ∗
      ptsToUninit (rb.x1 + 0x190#64) 0x80 ∗
      m.Heap pa1 sa1 ∗ LogFilterOff pl dqLog logVal
  let encPre (ct2Buf macBuf : BitVec 64) (pa1 sa1 : Nat) (xs : List (BitVec 64)) : SepProp :=
    ⌜xs = [rb.x0, ct2Buf, BitVec.ofNat 64 ct2.length, macBuf, BitVec.ofNat 64 mac.length] ∧
      ct2Buf.toNat + ct2.length ≤ 2 ^ 64 ∧ macBuf.toNat + mac.length ≤ 2 ^ 64 ∧
      sendCt2EncPhysNeed deps ≤ pa1 ∧ sendCt2EncSlotsNeed deps ≤ sa1⌝ ∗
    ptsToUninit rb.x0 0x190 ∗ ptsTo ct2Buf .full ct2 ∗ ptsTo macBuf .full mac ∗ m.Heap pa1 sa1
  let encPost (ct2Buf macBuf : BitVec 64) (pa1 sa1 : Nat) (_ _ : List (BitVec 64)) : SepProp :=
    ∃ₛ pa2 sa2 : Nat,
      ⌜pa1 - sendCt2EncPhysNeed deps ≤ pa2 ∧ sa1 - sendCt2EncSlotsNeed deps ≤ sa2⌝ ∗
      PolyEncoderOwn m.Block rb.x0 .full enc ∗
      ptsTo ct2Buf .full ct2 ∗ ptsTo macBuf .full mac ∗ m.Heap pa2 sa2
  let deallocPre (ptr : BitVec 64) (req pa2 sa2 : Nat) (xs : List (BitVec 64)) : SepProp :=
    ⌜xs = [ptr, BitVec.ofNat 64 req, 1#64] ∧ ptr ≠ 0#64⌝ ∗
    (|==> (ptsToUninit ptr req ∗ m.Block ptr req)) ∗ m.Heap pa2 sa2
  let deallocPost (pa2 sa2 : Nat) (_ _ : List (BitVec 64)) : SepProp := m.Heap pa2 sa2
  let dropPre (pa2 sa2 : Nat) (xs : List (BitVec 64)) : SepProp :=
    ⌜xs = [rb.x1 + 8#64]⌝ ∗ PolyEncoderOwn m.Block rb.x1 .full self.sending_ct1 ∗ m.Heap pa2 sa2
  let dropPost (pa2 sa2 : Nat) (_ _ : List (BitVec 64)) : SepProp :=
    ∃ₛ physAfter : Nat,
      ⌜pa2 ≤ physAfter⌝ ∗ ptsToUninit rb.x1 8 ∗ ptsToUninit (rb.x1 + 8#64) 0x180 ∗
        ptsToUninit (rb.x1 + 0x188#64) 8 ∗ m.Heap physAfter sa2
  let envCtx (ab : AllocaId → BitVec 64) : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      callConvs := spqrChunkedRecvCtAck1_ccTable
      callsInd := fun _ _ _ => False
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = 1 ∧ spec = mkV4GprSpec 1 2 0 (sendCt2Pre ab) (sendCt2Post ab)) ∨
        (sym = 1 ∧ cc = 2 ∧ ∃ ct2Buf macBuf pa1 sa1,
          spec = mkV4GprSpec 2 5 1 (encPre ct2Buf macBuf pa1 sa1) (encPost ct2Buf macBuf pa1 sa1)) ∨
        (sym = 2 ∧ cc = 3 ∧ ∃ ptr req pa2 sa2,
          spec = mkV4GprSpec 3 3 0 (deallocPre ptr req pa2 sa2) (deallocPost pa2 sa2)) ∨
        (sym = 3 ∧ cc = 4 ∧ ∃ pa2 sa2,
          spec = ProofLib.Arm64.V4.V4CallSpec.withTailAlloca spqrChunkedRecvCtAck1_l1.allocas ab
            (mkV4GprSpec 4 1 0 (dropPre pa2 sa2) (dropPost pa2 sa2))) }
  have hCS : ∀ d ∈ spqrChunkedRecvCtAck1_hints.callees, calleeStack d ≤ maxCS := by
    intro d hd
    simp only [spqrChunkedRecvCtAck1_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hLowerL1 :
      Arm64AbiLowerSoundTermTpidrWithTailAlloca onExit (pl.atomAddr ekRecvCt1SampledRecvCt1AckAtom.id)
        ctx envCtx spqrChunkedRecvCtAck1_cc (176 + maxCS) .sysv
        (FrameChunksAbLayout 176 spqrChunkedRecvCtAck1_hints.chunks) spqrChunkedRecvCtAck1_l1 := by
    refine arm64AtomBridge_abiLowerSoundTermTpidrWithTailAlloca onExit
      ekRecvCt1SampledRecvCt1AckAtom pl ctx spqrChunkedRecvCtAck1_ccTable
      spqrChunkedRecvCtAck1_cc spqrChunkedRecvCtAck1_hints spqrChunkedRecvCtAck1_l1
      envCtx maxCS calleeStack (fun d => d.stackNeed) rfl (fun _ h => h) hcode hven
      spqrChunkedRecvCtAck1_atom_ok (fun d hd _ => hCS d hd)
      (fun d hd _ => Nat.le_trans (hCS d hd) (Nat.le_add_left _ _)) (fun _ h => by cases h) ?_ ?_
    · -- `hCalls`: direct `Op.call` sites (`sym ∈ {0, 1, 2}`).
      intro ab desc calleeCc sig spec hAb hOpCall hMem hLk hSig hCall
      simp only [spqrChunkedRecvCtAck1_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl
      · -- sym 0: `send_ct2`
        obtain ⟨rfl, rfl⟩ := ack_cc_sig 1 2 0 hLk hSig (by decide +kernel)
        rcases hCall with ⟨_, _, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        · refine ⟨rfl, ?_⟩
          have hAbAl : (ab 0).toNat % 8 = 0 := by have := ack_ab0_align16 hAb; omega
          have hFn := FnSpecAt.ofAbiCallOk (ccId := 1) (nArgs := 2) (nRets := 0)
            (preFn := sendCt2Pre ab) (postFn := sendCt2Post ab) (Nat.le_refl _)
            (fun rb0 => by
              dsimp only [sendCt2Pre, aapcs64GprVals, ct1SentEkRecvSendCt2Spec]
              refine pure_sepConj_elim_left fun ⟨hEq, hAbBnd⟩ => ?_
              injection hEq with h0 htl; injection htl with h1 _
              have hAb8 := bv64_add_align8 (n := 8) hAbAl (by decide) 0x68 (by decide) (by omega) (by decide)
              refine pure_intro_left ⟨h0, h1, hsend_res, hAb8.1, hAb8.2,
                hself190_al.1, hself190_al.2, ?_, ?_⟩ <;> omega)
            (fun _ _ => by dsimp only [sendCt2Post, ct1SentEkRecvSendCt2Spec]; exact Entails.rfl)
            (hsend_ct2 (ab 0 + 8#64) (rb.x1 + 0x190#64) self.uc (uc2, ct2, mac) dqLog logVal pa sa)
            (by omega) (by omega)
          change ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.atom _ 0) 0) _
          rw [LinkPlacement.resolveTarget_atom_zero]; exact hFn
        all_goals cases h0
      · -- sym 1: `send_ct2_encoder`
        obtain ⟨rfl, rfl⟩ := ack_cc_sig 2 5 1 hLk hSig (by decide +kernel)
        rcases hCall with ⟨h1, _⟩ | ⟨_, _, ct2Buf, macBuf, pa1, sa1, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · cases h1
        · refine ⟨rfl, ?_⟩
          have hFn := FnSpecAt.ofAbiCallOk (ccId := 2) (nArgs := 5) (nRets := 1)
            (preFn := encPre ct2Buf macBuf pa1 sa1) (postFn := encPost ct2Buf macBuf pa1 sa1) (Nat.le_refl _)
            (fun rb0 => by
              dsimp only [encPre, aapcs64GprVals, sendCt2EncoderSpec]
              refine pure_sepConj_elim_left fun ⟨hEq, hb1, hb2, hpa1, hsa1⟩ => ?_
              injection hEq with h0 htl; injection htl with h1 htl
              injection htl with h2 htl; injection htl with h3 htl; injection htl with h4 _
              exact pure_intro_left ⟨h0, h1, h2, h3, h4, henc_res, hout_al, by omega,
                hb1, hb2, hpa1, hsa1⟩)
            (fun _ _ => by dsimp only [encPost, sendCt2EncoderSpec]; exact Entails.rfl)
            (send_ct2_encoder_ok hpl hctx deps rb.x0 ct2Buf macBuf .full .full ct2 mac enc
              pa1 sa1 hct2_len hmac_len)
            (by omega) (by omega)
          change ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.atom _ 0) 0) _
          rw [LinkPlacement.resolveTarget_atom_zero]; exact hFn
        all_goals cases h1
      · -- sym 2: `___rust_dealloc`
        obtain ⟨rfl, rfl⟩ := ack_cc_sig 3 3 0 hLk hSig (by decide +kernel)
        rcases hCall with ⟨h2, _⟩ | ⟨h2, _⟩ | ⟨_, _, ptr, req, pa2, sa2, rfl⟩ | ⟨h2, _⟩
        · cases h2
        · cases h2
        · refine ⟨rfl, ?_⟩
          have hFn := FnSpecAt.ofAbiCallOk (ccId := 3) (nArgs := 3) (nRets := 0)
            (preFn := deallocPre ptr req pa2 sa2) (postFn := deallocPost pa2 sa2) (Nat.le_refl _)
            (fun rb0 => by
              dsimp only [deallocPre, aapcs64GprVals, freeBlockNoRefundSpec]
              refine pure_sepConj_elim_left fun ⟨hEq, hne⟩ => ?_
              injection hEq with h0 _
              refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
              refine Entails.trans ?_ (pure_intro_left ⟨h0, hne⟩)
              sep_perm)
            (fun _ _ => by dsimp only [deallocPost, freeBlockNoRefundSpec]; exact Entails.rfl)
            (abiCallOk_bupd_pre (deps.dealloc_no_refund_ok ptr req pa2 sa2))
            (by omega) (by omega)
          change ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym _ false) 0) _
          rw [LinkPlacement.resolveTarget_sym_zero]; exact hFn
        · cases h2
      · -- sym 3 is never called via `Op.call`
        rcases hOpCall with ⟨b, hb, _, hop⟩
        exact Bool.noConfusion (List.all_eq_true.mp (List.all_eq_true.mp ack_no_call_sym3 b hb) _ hop)
    · -- `hTailCalls`: `Term.tailCall` site (`sym = 3`: `drop_glue<Poly; 16>`).
      intro ab desc calleeCc sig spec _ hTail hMem hLk hSig hCall
      rcases hTail with ⟨b, hb, _, hterm⟩
      have hSym3 : desc.sym = 3 := by
        have hAll := List.all_eq_true.mp ack_only_tail_sym3 b hb
        rw [hterm] at hAll; exact beq_iff_eq.mp hAll
      simp only [spqrChunkedRecvCtAck1_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl
      · cases hSym3
      · cases hSym3
      · cases hSym3
      · obtain ⟨rfl, rfl⟩ := ack_cc_sig 4 1 0 hLk hSig (by decide +kernel)
        rcases hCall with ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨_, _, pa2, sa2, rfl⟩
        · cases h3
        · cases h3
        · cases h3
        · refine ⟨mkV4GprSpec 4 1 0 (dropPre pa2 sa2) (dropPost pa2 sa2),
            fun _ => AtomSep.bupd_frame_r _ _, fun _ _ => Entails.rfl, rfl, ?_⟩
          have hFn := FnSpecAt.ofAbiCallOk (ccId := 4) (nArgs := 1) (nRets := 0)
            (preFn := dropPre pa2 sa2) (postFn := dropPost pa2 sa2) (Nat.le_refl _)
            (fun rb0 => by
              dsimp only [dropPre, aapcs64GprVals]
              refine pure_sepConj_elim_left fun hEq => ?_
              injection hEq with h0 _; exact pure_intro_left h0)
            (fun _ _ => Entails.rfl)
            (dropPolyEncoder_abiCallOk deps rb.x1 self.sending_ct1 pa2 sa2 hself8_bnd)
            (by omega) (by omega)
          change ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.atom _ 0) 0) _
          rw [LinkPlacement.resolveTarget_atom_zero]; exact hFn
  have hLowerL2 :
      Arm64AbiLowerSoundTermTpidrWithTailAlloca onExit (pl.atomAddr ekRecvCt1SampledRecvCt1AckAtom.id)
        ctx envCtx spqrChunkedRecvCtAck1_cc (176 + maxCS) .sysv
        (FrameChunksAbLayout 176 spqrChunkedRecvCtAck1_hints.chunks) spqrChunkedRecvCtAck1_l2 :=
    Arm64AbiLowerSoundTermTpidrWithTailAlloca.of_refines (fnHi := spqrChunkedRecvCtAck1_l2)
      (fnLo := spqrChunkedRecvCtAck1_l1) (hPers := (inferInstance : SepPersistent ctx))
      rfl (AtomSep.Entails.refl ctx)
      (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx
        (inferInstance : SepPersistent ctx)
        spqrChunkedRecvCtAck1_l1 ProofLib.V4.L2.L2Hints.default
        (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
        (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
      hLowerL1
  let postRes : SepProp :=
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜pa - (sendCt2PN self.uc.ct1.length + sendCt2EncPhysNeed deps) ≤ physAfter ∧
        sa - (sendCt2SlN + sendCt2EncSlotsNeed deps) ≤ slotsAfter⌝ ∗
      ChunkedCt2SampledOwn m.Block rb.x0 .full { uc := uc2, sending_ct2 := enc } ∗
      ptsToUninit rb.x1 0x210 ∗
      m.Heap physAfter slotsAfter ∗
      LogFilterOff pl dqLog logVal
  obtain ⟨ab, hAb, hReach⟩ :=
    hLowerL2 tp rb cap (fun _ => postRes) (fun _ => postRes) hsp (by dsimp only [maxCS]; omega)
  refine Reaches.conseq ?_ (fun pc' => ?_) hReach
  · refine sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    refine sepImp_intro ?_
    refine Entails.trans (by sep_perm) (Entails.trans ?_ (ProofLib.V4.uninitBupd_intro arm64V4Arch.logic _))
    change (ptsToUninit rb.x0 0x1c8 ∗
        ChunkedEkReceivedCt1SampledOwn m.Block rb.x1 .full self ∗
        m.Heap pa sa ∗ LogFilterOff pl dqLog logVal ∗
        allocaRes spqrChunkedRecvCtAck1_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } spqrChunkedRecvCtAck1_l2 ab
        (fun _ => |==> (allocaRes spqrChunkedRecvCtAck1_l2.allocas ab ∗ postRes))
        (fun _ => |==> postRes)
        (fun out _ => onExit out) [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2]
    -- Unpack `ChunkedEkReceivedCt1SampledOwn`, `allocaRes` bound, and expose `self.uc.epoch @ selfPtr + 0x208`.
    unfold ChunkedEkReceivedCt1SampledOwn
    have hAllocaEq : allocaRes spqrChunkedRecvCtAck1_l2.allocas ab =
        (⌜(ab 0).toNat + 112 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 112) := by
      have hA : spqrChunkedRecvCtAck1_l2.allocas = [{ size := 112, align := 16 }] := rfl
      rw [hA, allocaRes_singleton, sepConj_emp]
    rw [hAllocaEq]
    sep_rw [pull_front (⌜(ab 0).toNat + 112 ≤ 2 ^ 64⌝)]
    apply pure_sepConj_elim_left; intro hAbBnd
    sep_rw [pull_front (⌜rb.x1.toNat + 0x210 ≤ 2 ^ 64⌝)]
    apply pure_sepConj_elim_left; intro _
    sep_rw [unchunkedCt1SentEkRecv_expose_epoch m.Block (rb.x1 + 0x190#64) self.uc]
    rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro Huc_rest
    sep_rw [pull_pure_entails Huc_rest]
    apply pure_sepConj_elim_left; intro hrestore_uc
    have h208 : (rb.x1 + 0x190#64) + 0x78#64 = rb.x1 + 0x208#64 := by simp [BitVec.add_assoc]
    rw [h208] at hrestore_uc ⊢
    rw [ptsToUninit_split2 (ab 0) 8 0x68 (by decide)]
    -- Enter Block 0 (`ep` check + store `ep` to `ab 0`).
    prog_enter
    prog_steps_block
    -- Branch on `!(self.uc.epoch == rb.x2)` (false since `hep_eq : rb.x2 = self.uc.epoch`).
    prog_branch_false by
      simp [hep_eq]
    -- Block 1: step to `send_ct2` call (`sym = 0`).
    prog_enter
    prog_steps_block
    -- Restore `UnchunkedCt1SentEkReceivedOwn` and invoke `send_ct2`.
    refine wpOps_call_mkV4GprSpec_void_erased (sym := 0) (cc := 1) (nArgs := 2)
      (argBvs := [ab 0 + 8#64, rb.x1 + 0x190#64])
      (F := ptsTo (ab 0) .full (leBytes64 rb.x2) ∗ ptsToUninit rb.x0 0x1c8 ∗
            PolyEncoderOwn m.Block rb.x1 .full self.sending_ct1)
      (Or.inl ⟨rfl, rfl, rfl⟩) (by rfl) rfl
      (by
        refine Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono_left _ hrestore_uc) ?_)
        refine Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_intro_left ⟨rfl, hAbBnd⟩)))
      ?_
    -- Unpack `send_ct2` postcondition (`pa1`, `sa1`, `SendCt2OutOwn`).
    sep_rw [pull_sepExists_nat]
    rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro pa1
    rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro sa1
    rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hpa1, hsa1⟩
    dsimp only [SendCt2OutOwn]
    unfold UnchunkedCt2SentOwn
    sep_rw [pull_front (⌜(ab 0 + 8#64).toNat + 0x68 ≤ 2 ^ 64⌝)]
    apply pure_sepConj_elim_left; intro hsp8_68
    sep_rw [pull_front (⌜(ab 0 + 8#64).toNat + 0x38 ≤ 2 ^ 64⌝)]
    apply pure_sepConj_elim_left; intro hsp8_38
    sep_rw [pull_front (AuthenticatorOwn m.Block (ab 0 + 8#64) .full uc2.auth)]
    refine entails_unpack_reloc (relocatable_authenticatorOwn m.Block uc2.auth)
      (ab 0 + 8#64) (by omega) fun authBs Hauth hauth_len hauth_rec => ?_
    have hsp_offs :
        (ab 0 + 8#64) + 0x10#64 = ab 0 + 0x18#64 ∧
        (ab 0 + 8#64) + 0x20#64 = ab 0 + 0x28#64 ∧
        (ab 0 + 8#64) + 0x30#64 = ab 0 + 0x38#64 ∧
        (ab 0 + 8#64) + 0x38#64 = ab 0 + 0x40#64 ∧
        (ab 0 + 8#64) + 0x50#64 = ab 0 + 0x58#64 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [BitVec.add_assoc]
    rw [ptsTo_48_split3 (ab 0 + 8#64) (by omega) hauth_len, hsp_offs.1, hsp_offs.2.1,
        hsp_offs.2.2.1, hsp_offs.2.2.2.1, hsp_offs.2.2.2.2]
    sep_rw [pull_front (SpqrByteVecOwn m.Block (ab 0 + 0x40#64) .full ct2)]
    refine entails_unpack_byteVec (ab 0 + 0x40#64) ct2 fun ct2Cap ct2Buf _ hct2_le hct2_cap hct2_ne hct2_buf => ?_
    sep_rw [pull_front (SpqrByteVecOwn m.Block (ab 0 + 0x58#64) .full mac)]
    refine entails_unpack_byteVec (ab 0 + 0x58#64) mac fun macCap macBuf _ hmac_le hmac_cap hmac_ne hmac_buf => ?_
    have hsp_vec_offs :
        (ab 0 + 0x40#64) + 8#64 = ab 0 + 0x48#64 ∧
        (ab 0 + 0x40#64) + 16#64 = ab 0 + 0x50#64 ∧
        (ab 0 + 0x58#64) + 8#64 = ab 0 + 0x60#64 ∧
        (ab 0 + 0x58#64) + 16#64 = ab 0 + 0x68#64 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [BitVec.add_assoc]
    rw [hsp_vec_offs.1, hsp_vec_offs.2.1, hsp_vec_offs.2.2.1, hsp_vec_offs.2.2.2]
    -- Split `ptsToUninit rb.x0 0x1c8` into `0x190` (for `send_ct2_encoder`) + `[16, 16, 16, 8]` at `+0x190..+0x1c8`.
    rw [ptsToUninit_split2 rb.x0 0x190 0x38 (by decide),
        ptsToUninit_split2 (rb.x0 + 0x190#64) 16 40 (by decide),
        ptsToUninit_split2 ((rb.x0 + 0x190#64) + 16#64) 16 24 (by decide),
        ptsToUninit_split2 (((rb.x0 + 0x190#64) + 16#64) + 16#64) 16 8 (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    prog_steps_block
    -- Fold `outPtr + 0x190..0x1c8` into `UnchunkedCt2SentOwn` and bundle the 11 dead stack slots once.
    have hout_uc2 :
        (ptsTo (rb.x0 + 400#64) .full (leBytes128 (word128OfBytesLE authBs 0)) ∗
          ptsTo (rb.x0 + 416#64) .full (leBytes128 (word128OfBytesLE authBs 16)) ∗
          ptsTo (rb.x0 + 432#64) .full (leBytes128 (word128OfBytesLE authBs 32)) ∗
          Hauth ∗
          ptsTo (rb.x0 + 448#64) .full (leBytes64 uc2.epoch)) ⊢
          UnchunkedCt2SentOwn m.Block (rb.x0 + 0x190#64) .full uc2 := by
      unfold UnchunkedCt2SentOwn ptsToU64
      have h1a0 : (rb.x0 + 0x190#64) + 0x10#64 = rb.x0 + 416#64 := by simp [BitVec.add_assoc]
      have h1b0 : (rb.x0 + 0x190#64) + 0x20#64 = rb.x0 + 432#64 := by simp [BitVec.add_assoc]
      have h1c0 : (rb.x0 + 0x190#64) + 0x30#64 = rb.x0 + 448#64 := by simp [BitVec.add_assoc]
      have hbnd_uc2 : (rb.x0 + 0x190#64).toNat + 0x38 ≤ 2 ^ 64 :=
        add_ofNat_bound (n1 := 0x190) (n2 := 0x38) (by omega)
      have hAuth48 := ptsTo_48_split3 (rb.x0 + 0x190#64) (by omega) hauth_len
      rw [h1a0, h1b0] at hAuth48
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo (rb.x0 + 0x190#64) .full (leBytes128 (word128OfBytesLE authBs 0)) ∗
          ptsTo (rb.x0 + 416#64) .full (leBytes128 (word128OfBytesLE authBs 16)) ∗
          ptsTo (rb.x0 + 432#64) .full (leBytes128 (word128OfBytesLE authBs 32))) ∗
        Hauth ∗ ptsTo (rb.x0 + 448#64) .full (leBytes64 uc2.epoch)) ?_
      rw [← hAuth48, ← h1c0, ← sepConj_assoc]
      exact Entails.trans (sepConj_mono_left _ (hauth_rec (rb.x0 + 0x190#64) (by omega)))
        (pure_intro_left hbnd_uc2)
    let stackSlots : SepProp :=
      ptsTo (ab 0) .full (leBytes64 rb.x2) ∗
      ptsTo (ab 0 + 8#64) .full (leBytes128 (word128OfBytesLE authBs 0)) ∗
      ptsTo (ab 0 + 24#64) .full (leBytes128 (word128OfBytesLE authBs 16)) ∗
      ptsTo (ab 0 + 40#64) .full (leBytes128 (word128OfBytesLE authBs 32)) ∗
      ptsToU64 (ab 0 + 56#64) .full uc2.epoch ∗
      ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 ct2Cap) ∗
      ptsToU64 (ab 0 + 72#64) .full ct2Buf ∗
      ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 ct2.length) ∗
      ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 macCap) ∗
      ptsToU64 (ab 0 + 96#64) .full macBuf ∗
      ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 mac.length)
    have hAllocaReclaim :
        stackSlots ⊢ |==> allocaRes spqrChunkedRecvCtAck1_l1.allocas ab := by
      have hA1 : spqrChunkedRecvCtAck1_l1.allocas = [{ size := 112, align := 16 }] := rfl
      rw [hA1, allocaRes_singleton, sepConj_emp]
      have hU : stackSlots ⊢ |==> ptsToUninit (ab 0) 112 := by
        dsimp only [stackSlots]
        rw [ptsToUninit_split2 (ab 0) 8 104 (by decide),
            ptsToUninit_split2 (ab 0 + 8#64) 16 88 (by decide),
            ptsToUninit_split2 ((ab 0 + 8#64) + 16#64) 16 72 (by decide),
            ptsToUninit_split2 (((ab 0 + 8#64) + 16#64) + 16#64) 16 56 (by decide),
            ptsToUninit_split2 ((((ab 0 + 8#64) + 16#64) + 16#64) + 16#64) 8 48 (by decide),
            ptsToUninit_split2 (((((ab 0 + 8#64) + 16#64) + 16#64) + 16#64) + 8#64) 8 40 (by decide),
            ptsToUninit_split2 ((((((ab 0 + 8#64) + 16#64) + 16#64) + 16#64) + 8#64) + 8#64) 8 32 (by decide),
            ptsToUninit_split2 (((((((ab 0 + 8#64) + 16#64) + 16#64) + 16#64) + 8#64) + 8#64) + 8#64) 8 24 (by decide),
            ptsToUninit_split2 ((((((((ab 0 + 8#64) + 16#64) + 16#64) + 16#64) + 8#64) + 8#64) + 8#64) + 8#64) 8 16 (by decide),
            ptsToUninit_split2 (((((((((ab 0 + 8#64) + 16#64) + 16#64) + 16#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) 8 8 (by decide)]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        sep_frame
      exact Entails.trans hU (AtomSep.bupd_mono (pure_intro_left hAbBnd))
    -- Invoke `send_ct2_encoder` (`sym = 1`, returns 1 unused `u64`).
    refine wpOps_call_mkV4GprSpec_ret64_erased (sym := 1) (cc := 2) (nArgs := 5)
      (argBvs := [rb.x0, ct2Buf, BitVec.ofNat 64 ct2.length, macBuf, BitVec.ofNat 64 mac.length])
      (F := stackSlots ∗ UnchunkedCt2SentOwn m.Block (rb.x0 + 0x190#64) .full uc2 ∗
            ByteVecTail m.Block ct2Cap ct2Buf ct2.length ∗
            ByteVecTail m.Block macCap macBuf mac.length ∗
            PolyEncoderOwn m.Block rb.x1 .full self.sending_ct1 ∗
            ptsToUninit (rb.x1 + 0x190#64) 0x80 ∗ LogFilterOff pl dqLog logVal)
      (Or.inr (Or.inl ⟨rfl, rfl, ct2Buf, macBuf, pa1, sa1, rfl⟩)) (by rfl) rfl
      (by
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hout_uc2) ?_)
        refine Entails.trans (by dsimp only [stackSlots]; sep_perm)
          (sepConj_mono_left _ (pure_intro_left ⟨rfl, by omega, by omega, by omega, by omega⟩)))
      fun _rv => ?_
    -- Unpack `send_ct2_encoder` postcondition (`pa2`, `sa2`).
    sep_rw [pull_sepExists_nat]
    rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro pa2
    rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro sa2
    rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hpa2, hsa2⟩
    let outRest : SepProp :=
      UnchunkedCt2SentOwn m.Block (rb.x0 + 0x190#64) .full uc2 ∗
      PolyEncoderOwn m.Block rb.x0 .full enc ∗
      ptsToUninit (rb.x1 + 0x190#64) 0x80 ∗
      LogFilterOff pl dqLog logVal
    -- Step to `macCap == 0` branch (false since `mac.length = 32 ≤ macCap < 2^63`).
    prog_steps_block
    have hmac_nz : macCap ≠ 0 := by omega
    have hmac_bv_ne : BitVec.ofNat 64 macCap ≠ 0#64 := fun h =>
      hmac_nz ((cap_ofNat64_eq_zero_iff hmac_cap).mp (beq_iff_eq.mpr h))
    prog_branch_false by simpa using hmac_bv_ne
    -- Block 2: free `macBuf` (`sym = 2`).
    prog_enter
    prog_steps_block
    refine wpOps_call_mkV4GprSpec_void_erased (sym := 2) (cc := 3) (nArgs := 3)
      (argBvs := [macBuf, BitVec.ofNat 64 macCap, 1#64])
      (F := stackSlots ∗ outRest ∗ ptsTo ct2Buf .full ct2 ∗
            ByteVecTail m.Block ct2Cap ct2Buf ct2.length ∗
            PolyEncoderOwn m.Block rb.x1 .full self.sending_ct1)
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, macBuf, macCap, pa2, sa2, rfl⟩))) (by rfl) rfl
      (by
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_intro_left ⟨rfl, hmac_ne⟩))
        refine Entails.trans ?_
          (sepConj_mono_left _ (sepConj_mono_left _ (byteVecTail_reclaim m hmac_nz hmac_le hmac_cap)))
        dsimp only [outRest]; sep_perm)
      ?_
    -- Jump to Block 3: `ct2Cap == 0` branch (false since `ct2.length = 128 ≤ ct2Cap < 2^63`).
    prog_steps_block
    have hct2_nz : ct2Cap ≠ 0 := by omega
    have hct2_bv_ne : BitVec.ofNat 64 ct2Cap ≠ 0#64 := fun h =>
      hct2_nz ((cap_ofNat64_eq_zero_iff hct2_cap).mp (beq_iff_eq.mpr h))
    prog_branch_false by simpa using hct2_bv_ne
    -- Block 4: free `ct2Buf` (`sym = 2`).
    prog_enter
    prog_steps_block
    refine wpOps_call_mkV4GprSpec_void_erased (sym := 2) (cc := 3) (nArgs := 3)
      (argBvs := [ct2Buf, BitVec.ofNat 64 ct2Cap, 1#64])
      (F := stackSlots ∗ outRest ∗ PolyEncoderOwn m.Block rb.x1 .full self.sending_ct1)
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ct2Buf, ct2Cap, pa2, sa2, rfl⟩))) (by rfl) rfl
      (by
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_intro_left ⟨rfl, hct2_ne⟩))
        refine Entails.trans ?_
          (sepConj_mono_left _ (sepConj_mono_left _ (byteVecTail_reclaim m hct2_nz hct2_le hct2_cap)))
        sep_perm)
      ?_
    -- Jump to Block 5: tail call `drop_glue<Poly; 16>` (`sym = 3`) while reclaiming `allocaRes`.
    prog_steps_block
    refine wpTerm_tailCall_withTailAlloca_gpr0 (sym := 3) (cc := 4) (nArgs := 1)
      (argBvs := [rb.x1 + 8#64]) (F := outRest)
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, pa2, sa2, rfl⟩))) (by rfl) rfl
      (by
        refine Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono_left _ hAllocaReclaim) (sepConj_mono_right _ ?_))
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_intro_left rfl))
        sep_perm)
      ?_
    -- Pack `postRes` from `drop_glue` postcondition + framed output state.
    rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro physAfter
    sep_rw [pull_pure_le_right physAfter]; apply pure_sepConj_elim_left; intro hpa_le
    have hout_res :
        (PolyEncoderOwn m.Block rb.x0 .full enc ∗
          UnchunkedCt2SentOwn m.Block (rb.x0 + 0x190#64) .full uc2) ⊢
          ChunkedCt2SampledOwn m.Block rb.x0 .full { uc := uc2, sending_ct2 := enc } := by
      unfold ChunkedCt2SampledOwn; exact pure_intro_left hout_bnd
    refine Entails.trans (by dsimp only [outRest]; sep_perm)
      (Entails.trans (sepConj_mono_left _ hout_res) (Entails.trans ?_ (AtomSep.bupd_intro _)))
    dsimp only [postRes]
    apply Entails.trans _ (sepExists_intro _ physAfter)
    apply Entails.trans _ (sepExists_intro _ sa2)
    refine Entails.trans ?_ (pure_intro_left ⟨by omega, by omega⟩)
    rw [ptsToUninit_split2 rb.x1 0x190 0x80 (by decide),
        ptsToUninit_split2 rb.x1 8 0x188 (by decide),
        ptsToUninit_split2 (rb.x1 + 8#64) 0x180 8 (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sep_perm
  · refine Entails.trans (sepConj_elim_left _ _) ?_
    refine sepConj_mono_right _ (sepExists_elim fun rb' => ?_)
    refine Entails.trans ?_ (sepExists_intro _ rb')
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    exact sepOr_elim Entails.rfl Entails.rfl

end LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidAck
