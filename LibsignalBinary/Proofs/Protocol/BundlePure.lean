/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhSessionModel
public import LibsignalBinary.Proofs.SignalSession.SessionCap.PqReachInv -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet4 -- proof-setup: allow-public-import

/-!
# Reachable-Session Pure Invariants for `Protocol` (`Protocol.BundlePure`)

Re-exports `ReachPqInvCli`, `reachPq_invCli`, and `encodeRecordX_length_le_pq_add_923135` from
`PqReachInv`, proves Curve25519 private-key clamping (`SenderChainClamped g.session.senderChain`)
for every `ReachablePqxdhSession W me x g`, and packages the pure session invariants consumed by
`Protocol` entry points in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.BundlePure

open VerifiedLibraries.Common (clampScalarBytes)
open CryptoGames.LibsignalSession (Crypto ShaCompress PublicKey KeyPair ChainKey SenderChain
  RatchetState TripleRatchet OutgoingTripleRatchet SessionState SignalProtocolError SignalMessage
  SignalMessageProtoCodec MessageType Spqr GhostState Params Mut liftE zoom
  initializeInitiatorSession initializeRecipientSession)
open CryptoGames.LibsignalSessionApi (Session)
open CryptoVerification.E2E (Bytes PEParams LocalIdentity RecordExtras ReachablePqxdhSession
  keyPairOf initiateState recvPrekeyState pqxdhSessionParams pqxdhSpqrSession)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (PrivateKeyClamped SenderChainClamped)
export LibsignalBinary.Proofs.SignalSession.SessionCap.PqReachInv (
  ReachPqInvCli reachPq_invCli encodeRecordX_length_le_pq_add_923135)

/-! ## 1. `Mut` Execution & Scalar-Clamping Base Lemmas -/

private theorem Mut_exec_bind {σ α β : Type} (m : Mut σ α) (f : α → Mut σ β) (s : σ) :
    Mut.exec (m >>= f) s =
      match Mut.exec m s with | (.ok a, s') => Mut.exec (f a) s' | (.error e, s') => (.error e, s') := by
  unfold Mut.exec
  simp only [ExceptT.run, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, Bind.bind, StateT.bind,
    Pure.pure, StateT.run]
  cases m s with | mk r s' => cases r <;> rfl

private theorem Mut_exec_pure {σ α : Type} (a : α) (s : σ) : Mut.exec (pure a : Mut σ α) s = (.ok a, s) := rfl
private theorem Mut_exec_throw {σ α : Type} (e : SignalProtocolError) (s : σ) :
    Mut.exec (throw e : Mut σ α) s = (.error e, s) := rfl
private theorem Mut_exec_get {σ : Type} (s : σ) : Mut.exec (get : Mut σ σ) s = (.ok s, s) := rfl
private theorem Mut_exec_set {σ : Type} (s' s : σ) : Mut.exec (set s' : Mut σ Unit) s = (.ok (), s') := rfl
private theorem Mut_exec_modify {σ : Type} (f : σ → σ) (s : σ) :
    Mut.exec (modify f : Mut σ Unit) s = (.ok (), f s) := rfl
private theorem Mut_exec_modifyGet {σ α : Type} (f : σ → α × σ) (s : σ) :
    Mut.exec (modifyGet f : Mut σ α) s = (.ok (f s).1, (f s).2) := rfl
private theorem Mut_exec_liftE {σ α : Type} (r : Except SignalProtocolError α) (s : σ) :
    Mut.exec (liftE r : Mut σ α) s = (r, s) := by cases r <;> rfl

private theorem Mut_bind_preserves {σ α β : Type} (P : σ → Prop)
    (m : Mut σ α) (f : α → Mut σ β) (s : σ)
    (hm : P (Mut.exec m s).2) (hf : ∀ a s1, P s1 → P (Mut.exec (f a) s1).2) :
    P (Mut.exec (m >>= f) s).2 := by
  rw [Mut_exec_bind]; cases h : Mut.exec m s with
  | mk r s' => rw [h] at hm; cases r with | error _ => exact hm | ok a => exact hf a s' hm

private theorem clamp_low_idemp : ∀ b : BitVec 8, (b &&& 248#8) &&& 248#8 = b &&& 248#8 := by decide
private theorem clamp_high_idemp :
    ∀ b : BitVec 8, (((b &&& 127#8) ||| 64#8) &&& 127#8) ||| 64#8 = (b &&& 127#8) ||| 64#8 := by decide

/-- Every scalar produced by `CryptoGames.Ratchet.clampScalar` satisfies `PrivateKeyClamped`. -/
theorem privateKeyClamped_clampScalar (v : List.Vector (BitVec 8) 32) :
    PrivateKeyClamped ⟨CryptoGames.Ratchet.clampScalar v⟩ := by
  rcases v with ⟨l, hl⟩
  rcases l with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> (try simp at hl)
  simp [PrivateKeyClamped, CryptoGames.Ratchet.clampScalar, List.Vector.toList,
    List.Vector.get, List.Vector.set, clampScalarBytes, clamp_low_idemp, clamp_high_idemp]

theorem privateKeyClamped_keyPairGenerate (C : Crypto) (coins : BitVec 256) :
    PrivateKeyClamped (KeyPair.generate C coins).privateKey := privateKeyClamped_clampScalar _
theorem privateKeyClamped_keyPairOf (C : Crypto) (sk : List.Vector (BitVec 8) 32) :
    PrivateKeyClamped (keyPairOf C sk).privateKey := privateKeyClamped_clampScalar _

/-! ## 2. `SenderChainClamped` Preservation Across Ratchet & Session Transitions -/

private theorem dhRatchetStep_clamped (C : Crypto) (their : PublicKey) (coins : BitVec 256)
    (r : RatchetState) (hr : SenderChainClamped r.senderChain) :
    SenderChainClamped (Mut.exec (RatchetState.dhRatchetStep C their coins) r).2.senderChain := by
  unfold RatchetState.dhRatchetStep RatchetState.takeRootKey; rw [Mut_exec_bind, Mut_exec_get]; dsimp only
  cases r.senderChain with
  | none => rw [Mut_exec_throw]; exact hr
  | some sc =>
    dsimp only; rw [Mut_exec_bind, Mut_exec_modifyGet]; dsimp only; rw [Mut_exec_bind, Mut_exec_liftE]
    cases CryptoGames.LibsignalSession.rootCreateChain C r.rootKey their sc.ratchetKey.privateKey with
    | error _ => exact hr
    | ok p1 =>
      dsimp only; rw [Mut_exec_bind, Mut_exec_liftE]
      cases CryptoGames.LibsignalSession.rootCreateChain C p1.1 their (KeyPair.generate C coins).privateKey with
      | error _ => exact hr
      | ok _ =>
        dsimp only; rw [Mut_exec_bind, Mut_exec_modify]; dsimp only; rw [Mut_exec_pure]
        intro sc' hsc'; injection hsc' with h_eq; subst h_eq; exact privateKeyClamped_keyPairGenerate C coins

private theorem ensureReceiverChain_clamped (C : Crypto) (their : PublicKey) (coins : BitVec 256)
    (r : RatchetState) (hr : SenderChainClamped r.senderChain) :
    SenderChainClamped (Mut.exec (RatchetState.ensureReceiverChain C their coins) r).2.senderChain := by
  unfold RatchetState.ensureReceiverChain; rw [Mut_exec_bind, Mut_exec_get]; dsimp only
  rw [Mut_exec_bind, Mut_exec_liftE]; cases r.findReceiverChainKey their with
  | error _ => exact hr
  | ok opt => cases opt with
    | some _ => exact hr
    | none => exact dhRatchetStep_clamped C their coins r hr

private theorem takeSkippedKey_sc (their : PublicKey) (counter : BitVec 32) (r : RatchetState) :
    (Mut.exec (RatchetState.takeSkippedKey their counter) r).2.senderChain = r.senderChain := by
  unfold RatchetState.takeSkippedKey; rw [Mut_exec_bind, Mut_exec_get]; dsimp only
  cases r.findReceiverChainIndex their with
  | none => rfl
  | some idx =>
    dsimp only; cases r.receiverChains[idx]? with
    | none => rfl
    | some c =>
      dsimp only; cases c.messageKeys.findIdx? (fun mk => mk.counter == counter) with
      | none => rfl
      | some pos =>
        dsimp only; cases c.messageKeys[pos]? with
        | none => rfl
        | some _ => dsimp only; rw [Mut_exec_bind, Mut_exec_set]; rfl

private theorem storeSkippedKey_sc (their : PublicKey)
    (key : CryptoGames.LibsignalSession.MessageKeyGenerator) (r : RatchetState) :
    (Mut.exec (RatchetState.storeSkippedKey their key) r).2.senderChain = r.senderChain := by
  unfold RatchetState.storeSkippedKey; rw [Mut_exec_bind, Mut_exec_get]; dsimp only
  cases r.findReceiverChainIndex their with
  | none => rfl
  | some idx =>
    dsimp only; cases r.receiverChains[idx]? with | none => rfl | some _ => dsimp only; rw [Mut_exec_set]

private theorem advanceChain_sc (F : ShaCompress) (their : PublicKey) (counter : BitVec 32) :
    ∀ (fuel : Nat) (ck : ChainKey) (r : RatchetState),
      (Mut.exec (RatchetState.advanceChain F their counter fuel ck) r).2.senderChain = r.senderChain
  | 0, _, _ => rfl
  | fuel + 1, ck, r => by
    unfold RatchetState.advanceChain; split_ifs
    · refine Mut_bind_preserves (fun s => s.senderChain = r.senderChain) _ _ r
        (storeSkippedKey_sc their _ r) (fun _ s1 hs1 => ?_)
      rw [Mut_exec_bind, Mut_exec_liftE]
      cases ck.nextChainKey F with
      | error _ => exact hs1
      | ok ck' => exact (advanceChain_sc F their counter fuel ck' s1).trans hs1
    · rfl

private theorem setReceiverChainKey_sc (their : PublicKey) (ck : ChainKey) (r : RatchetState) :
    (Mut.exec (RatchetState.setReceiverChainKey their ck) r).2.senderChain = r.senderChain := by
  unfold RatchetState.setReceiverChainKey; rw [Mut_exec_bind, Mut_exec_get]; dsimp only
  cases r.findReceiverChainIndex their with
  | none => rfl
  | some idx =>
    dsimp only; cases r.receiverChains[idx]? with | none => rfl | some _ => dsimp only; rw [Mut_exec_set]

private theorem consumeMessageKey_sc (F : ShaCompress) (their : PublicKey)
    (ck : ChainKey) (counter : BitVec 32) (msgType : MessageType) (r : RatchetState) :
    (Mut.exec (RatchetState.consumeMessageKey F their ck counter msgType) r).2.senderChain =
      r.senderChain := by
  unfold RatchetState.consumeMessageKey; dsimp only; split_ifs
  · refine Mut_bind_preserves (fun s => s.senderChain = r.senderChain) _ _ r
      (takeSkippedKey_sc their counter r) (fun opt s1 hs1 => ?_)
    cases opt <;> exact hs1
  · rw [Mut_exec_bind, Mut_exec_get]; dsimp only; split_ifs
    · rfl
    · refine Mut_bind_preserves (fun s => s.senderChain = r.senderChain) _ _ r
        (advanceChain_sc F their counter _ ck r) (fun ck1 s1 hs1 => ?_)
      rw [Mut_exec_bind, Mut_exec_liftE]
      cases ck1.nextChainKey F with
      | error _ => exact hs1
      | ok ck2 =>
        dsimp only; rw [Mut_exec_bind]
        cases hset : Mut.exec (RatchetState.setReceiverChainKey their ck2) s1 with
        | mk res s2 =>
          have hs2 : s2.senderChain = s1.senderChain := by
            have := setReceiverChainKey_sc their ck2 s1; rw [hset] at this; exact this
          cases res <;> exact hs2.trans hs1

private theorem onRatchet_snd_sc {PQ α : Type} (m : Mut RatchetState α) (t : TripleRatchet PQ) :
    (Mut.exec (TripleRatchet.onRatchet m) t).2.ratchet.senderChain =
      (Mut.exec m t.ratchet).2.senderChain := by
  unfold TripleRatchet.onRatchet zoom; rw [Mut_exec_bind, Mut_exec_get]; dsimp only
  rw [Mut_exec_bind, Mut_exec_set]; dsimp only; rw [Mut_exec_liftE]

private theorem decrypt_clamped {PQ PQC : Type} (C : Crypto) (spqr : Spqr PQ PQC)
    (expected : Option Bytes) (m : SignalMessage) (msgType : MessageType) (coins : BitVec 256)
    (t : TripleRatchet PQ) (ht : SenderChainClamped t.ratchet.senderChain) :
    SenderChainClamped
      (Mut.exec (TripleRatchet.decrypt C spqr expected m msgType coins) t).2.ratchet.senderChain := by
  unfold TripleRatchet.decrypt; dsimp only
  refine Mut_bind_preserves (fun s => SenderChainClamped s.ratchet.senderChain) _ _ t
    (by rw [onRatchet_snd_sc]; exact ensureReceiverChain_clamped C m.senderRatchetKey coins t.ratchet ht)
    (fun ck t1 ht1 => ?_)
  refine Mut_bind_preserves (fun s => SenderChainClamped s.ratchet.senderChain) _ _ t1
    (by rw [onRatchet_snd_sc, consumeMessageKey_sc C.F m.senderRatchetKey ck m.counter msgType t1.ratchet]; exact ht1)
    (fun mkg t2 ht2 => ?_)
  rw [Mut_exec_bind, Mut_exec_get]; dsimp only; split_ifs
  · rw [Mut_exec_bind, Mut_exec_throw]; exact ht2
  · cases spqr.recv t2.pqrState m.pqRatchet with
    | error b => cases b <;> (dsimp only; rw [Mut_exec_bind, Mut_exec_throw]; exact ht2)
    | ok pair =>
      dsimp only; rw [Mut_exec_bind, Mut_exec_pure]; dsimp only; split_ifs
      · rw [Mut_exec_bind, Mut_exec_throw]; exact ht2
      · cases CryptoGames.LibsignalSession.aesCbcDecrypt C.D
            (mkg.generateKeys C.F pair.2).cipherKey (mkg.generateKeys C.F pair.2).iv m.ciphertext with
        | none => rw [Mut_exec_throw]; exact ht2
        | some _ => dsimp only; rw [Mut_exec_bind, Mut_exec_modify]; exact ht2

private theorem tryDecryptFromRecord_clamped {PQ PQC : Type} [Inhabited PQ]
    (C : Crypto) (spqr : Spqr PQ PQC) (expected : Option Bytes) (m : SignalMessage)
    (msgType : MessageType) (coins : BitVec 256) (record : SessionState PQ)
    (hr : SenderChainClamped record.senderChain) :
    SenderChainClamped
      (SessionState.tryDecryptFromRecord C spqr expected m msgType coins record).2.senderChain := by
  unfold SessionState.tryDecryptFromRecord; split_ifs
  · exact hr
  · unfold SessionState.tryDecryptWithState TripleRatchet.fromSessionState
      SessionState.takeRatchetState SessionState.takePqRatchetState
    rw [Mut_exec_bind, Mut_exec_bind, Mut_exec_modifyGet]; dsimp only
    rw [Mut_exec_bind, Mut_exec_modifyGet]; dsimp only; rw [Mut_exec_bind, Mut_exec_get]; dsimp only
    cases record.remoteIdentity with
    | none => rw [Mut_exec_throw]; exact hr
    | some rem =>
      rw [Mut_exec_pure]; dsimp only
      set t0 : TripleRatchet PQ := ⟨⟨record.rootKey, record.senderChain, record.receiverChains,
        record.previousCounter, CryptoGames.LibsignalSession.maxForwardJumps⟩,
        record.pqRatchetState, record.localIdentity, rem⟩
      have hcl := decrypt_clamped C spqr expected m msgType coins t0 hr
      cases hdec : Mut.exec (TripleRatchet.decrypt C spqr expected m msgType coins) t0 with
      | mk rDec tFin =>
        rw [hdec] at hcl; cases rDec with
        | error _ => rw [Mut_exec_bind, Mut_exec_liftE]; exact hr
        | ok _ => rw [Mut_exec_bind, Mut_exec_liftE]; dsimp only; rw [Mut_exec_bind, Mut_exec_modify]; exact hcl

private theorem messageEncrypt_clamped {PQ PQC : Type} [Inhabited PQ]
    (C : Crypto) (codec : SignalMessageProtoCodec) (spqr : Spqr PQ PQC)
    (addrs : Option Bytes) (ptext : Bytes) (coins : PQC) (record : SessionState PQ)
    (hr : SenderChainClamped record.senderChain) :
    SenderChainClamped
      (SessionState.messageEncrypt C codec spqr addrs ptext coins record).2.senderChain := by
  unfold SessionState.messageEncrypt OutgoingTripleRatchet.fromSessionState SessionState.takePqRatchetState
  rw [Mut_exec_bind, Mut_exec_get]; dsimp only
  cases hsc : record.senderChain with
  | none => rw [Mut_exec_throw]; exact hr
  | some sc =>
    dsimp only; rw [Mut_exec_bind, Mut_exec_modifyGet]; dsimp only
    rw [Mut_exec_bind, Mut_exec_get]; dsimp only; split_ifs
    · rw [Mut_exec_bind, Mut_exec_throw]; exact hr
    · cases record.remoteIdentity with
      | none => rw [Mut_exec_throw]; exact hr
      | some rem =>
        rw [Mut_exec_pure]; dsimp only
        cases henc : Mut.exec (OutgoingTripleRatchet.encrypt C codec spqr ptext
            (record.encryptAddresses addrs) coins) _ with
        | mk rEnc oFin => cases rEnc with
          | error _ => exact hr
          | ok _ =>
            intro sc' hsc'
            simp only [OutgoingTripleRatchet.applyToSessionState, hsc, Option.map] at hsc'
            injection hsc' with h_eq; subst h_eq; exact hr sc hsc

/-! ## 3. Headline `reachPq_senderChainClamped` & Combined `reachPq_protocolInvs` -/

/-- Every reachable PQXDH session (`ReachablePqxdhSession W me x g`) has a clamped Curve25519
sender-chain private key (`SenderChainClamped g.session.senderChain`). -/
theorem reachPq_senderChainClamped
    {W : PEParams} {me : LocalIdentity} {x : RecordExtras} {g : GhostState Bytes}
    (hR : ReachablePqxdhSession W me x g) : SenderChainClamped g.session.senderChain := by
  induction hR with
  | initiate X P me0 b t x0 g0 hinit =>
    unfold initiateState at hinit
    cases hik : SignalPqxdh.Model.initiateKeys (CryptoVerification.E2E.modelPrims X W)
          (CryptoVerification.E2E.initiateInput W me0 b t) with
    | none => simp [hik] at hinit
    | some pair =>
      rcases pair with ⟨dk, hdr⟩; simp only [hik] at hinit
      cases his : initializeInitiatorSession W.C (pqxdhSpqrSession W)
            ⟨(keyPairOf W.C me0.idPriv).publicKey⟩ ⟨⟨b.idPub⟩⟩ ⟨b.spkPub⟩
            (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.rootKey))
            (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.chainKey))
            (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.pqrKey))
            (CryptoGames.HKDF.bytesToKey32 ((t.toList.drop 160).take 32)) with
      | error _ => simp [his] at hinit
      | ok st =>
        simp only [his, Option.some.injEq, Prod.mk.injEq] at hinit; rcases hinit with ⟨_, rfl⟩
        unfold initializeInitiatorSession at his; simp only [Bind.bind, Except.bind] at his
        cases hrc : CryptoGames.LibsignalSession.rootCreateChain W.C
              (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.rootKey)) ⟨b.spkPub⟩
              (KeyPair.generate W.C
                (CryptoGames.HKDF.bytesToKey32 ((t.toList.drop 160).take 32))).privateKey with
        | error _ => simp [hrc] at his
        | ok _ =>
          simp only [hrc, Pure.pure, Except.pure, Except.ok.injEq] at his; subst his; intro sc hsc
          simp only [SessionState.setUnacknowledgedPreKeyMessage, SessionState.setSenderChain,
            Option.some.injEq] at hsc; subst hsc; exact privateKeyClamped_keyPairGenerate W.C _
  | recvPrekey X P me0 k m rc x0 g0 pt hrecv =>
    unfold recvPrekeyState at hrecv
    cases hsm : SignalMessage.tryFrom protoSignalCodec m.inner with
    | error _ => simp [hsm] at hrecv
    | ok inner =>
      simp only [hsm] at hrecv; split_ifs at hrecv
      · simp at hrecv
      · cases hak : SignalPqxdh.Model.acceptKeys (CryptoVerification.E2E.modelPrims X W)
              (CryptoVerification.E2E.acceptInput W me0 k m) with
        | none => simp [hak] at hrecv
        | some dk =>
          simp only [hak] at hrecv
          set st0 := initializeRecipientSession (pqxdhSpqrSession W)
            ⟨(keyPairOf W.C me0.idPriv).publicKey⟩ ⟨⟨m.idPub⟩⟩ (keyPairOf W.C k.spkPriv)
            (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.rootKey))
            (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.chainKey))
            (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.pqrKey))
          have hcl0 : SenderChainClamped st0.senderChain := fun sc hsc => by
            simp only [st0, initializeRecipientSession, SessionState.setSenderChain,
              Option.some.injEq] at hsc; subst hsc; exact privateKeyClamped_keyPairOf W.C k.spkPriv
          have hcl1 := tryDecryptFromRecord_clamped W.C (pqxdhSpqrSession W)
            ((pqxdhSessionParams W).expectedAddrs P) inner .preKey rc st0 hcl0
          cases hdec : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
                ((pqxdhSessionParams W).expectedAddrs P) inner .preKey rc st0 with
          | mk res _ =>
            rw [hdec] at hcl1; cases res with
            | error e => cases e <;> simp [hdec] at hrecv
            | ok _ =>
              simp only [hdec, Option.some.injEq, Prod.mk.injEq] at hrecv
              rcases hrecv with ⟨_, rfl, _⟩; exact hcl1
  | @send me0 x0 g0 m r _ _ ih =>
    unfold Params.send
    have hcl := messageEncrypt_clamped (pqxdhSessionParams W).C (pqxdhSessionParams W).codec
      (pqxdhSessionParams W).spqr ((pqxdhSessionParams W).sendAddrs g0.party) m r g0.session ih
    cases h : SessionState.messageEncrypt (pqxdhSessionParams W).C (pqxdhSessionParams W).codec
          (pqxdhSessionParams W).spqr ((pqxdhSessionParams W).sendAddrs g0.party) m r g0.session with
    | mk res _ => rw [h] at hcl; cases res <;> [exact ih; exact hcl]
  | @recv me0 x0 g0 g' c rc r _ _ hrcv ih =>
    unfold Params.receive at hrcv
    cases hsm : SignalMessage.tryFrom (pqxdhSessionParams W).codec c with
    | error _ => simp [hsm] at hrcv
    | ok msg =>
      simp only [hsm] at hrcv
      have hcl := tryDecryptFromRecord_clamped (pqxdhSessionParams W).C
        (pqxdhSessionParams W).spqr ((pqxdhSessionParams W).expectedAddrs g0.party)
        msg .whisper rc g0.session ih
      cases hdec : SessionState.tryDecryptFromRecord (pqxdhSessionParams W).C
            (pqxdhSessionParams W).spqr ((pqxdhSessionParams W).expectedAddrs g0.party)
            msg .whisper rc g0.session with
      | mk res _ =>
        rw [hdec] at hcl; cases res with
        | error _ => simp [hdec] at hrcv
        | ok _ =>
          simp only [hdec, Option.some.injEq, Prod.mk.injEq] at hrcv; rcases hrcv with ⟨rfl, _⟩
          exact hcl

/-- Full `Session Bytes` assembled from `(x : RecordExtras)` and `(st : SessionState Bytes)`. -/
@[expose] def sessionOfExtras (x : RecordExtras) (st : SessionState Bytes) : Session Bytes :=
  { state := st, pendingPreKey := if st.pendingPreKey then some x.pending else none,
    pendingKyberPreKey := if st.pendingPreKey then x.kyber else none,
    localRegistrationId := x.localRegistrationId, remoteRegistrationId := x.remoteRegistrationId,
    aliceBaseKey := x.aliceBaseKey }

/-- Combined reachable-session pure invariants (`ReachPqInvCli`, `SenderChainClamped`, `< 2 ^ 63` ts). -/
theorem reachPq_protocolInvs
    {W : PEParams} {me : LocalIdentity} {x : RecordExtras} {g : GhostState Bytes}
    (hR : ReachablePqxdhSession W me x g) :
    ReachPqInvCli W me x g ∧ SenderChainClamped g.session.senderChain ∧
    x.pending.timestamp.toNat < 2 ^ 63 ∧
    (∀ p, (ProtoSessionData.ofSession (sessionOfExtras x g.session)).pendingPreKey = some p →
      p.timestamp.toNat < 2 ^ 63) := by
  have hinv := reachPq_invCli hR
  have hts0 : x.pending.timestamp.toNat < 2 ^ 63 := by rw [hinv.pending_timestamp_eq]; decide
  refine ⟨hinv, reachPq_senderChainClamped hR, hts0, fun p hp => ?_⟩
  simp only [ProtoSessionData.ofSession, sessionOfExtras] at hp
  split_ifs at hp <;> simp only [Option.map, Option.some.injEq, reduceCtorEq] at hp
  subst hp; exact hts0

end LibsignalBinary.Proofs.Protocol.BundlePure
