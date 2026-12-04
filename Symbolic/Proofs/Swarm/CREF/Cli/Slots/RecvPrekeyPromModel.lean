/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SessionPrimsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.TRREF.GrowthRecord.DRBound -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.PureCRel -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.SignalSession.Closure.Promote
public import LibsignalBinary.Proofs.TripleRatchetReprGhostDefs
public import LibsignalBinary.Proofs.Cli.AddressParamDefs

/-!
# Promote Pre-Key Receive Model and Session Closure

Proves `ReachablePqxdhSession` and `WireRecCanon` closure under matching-session promote pre-key
`recv` steps, and defines `BobPromDirInv`, `PromPureAcceptOut`, and `rpkPromMid`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.Cli
open Symbolic.Swarm.CREF.CliPure

open DY (Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli
open DY.Libsignal.HwEvents (MachineEvent)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.E2E CryptoVerification.E2E.RecordX
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession
open Proofs.libsignal.Hooks2 (cryptoOf')
open Proofs.libsignal.SR (AesW interpW)
open Symbolic.Swarm.CREF.CliPure (PureDecryptCoinsOk)
open Symbolic.Swarm.CREF.CliPure.RpkCli (pureCoinsOf pinCoins)
open Symbolic.Swarm.CREF.TR.Pure (PureRecordRepr slots_SessionScopeP slots_RecordInScopeP slots_NonEmptyV1Q slots_RecordScopeP slots_DeserializeScopeP_Q slots_RecordCanonical_Q WireRecCanon)
open LibsignalBinary.Proofs.Cli.AddressParamDefs
  (pqxdhSessionParamsFor ReachablePqxdhSessionFor PqxdhPartyInSpecDomainFor
   reachablePqxdhSessionFor_partyAddress_iff pqxdhPartyInSpecDomainFor_partyAddress_iff)

attribute [local simp] mut_exec_pure mut_exec_throw mut_exec_get mut_exec_set
  mut_exec_modify mut_exec_modifyGet mut_exec_liftE mut_exec_bind mut_exec_onRatchet

/-! ## Decrypt Success Inversion -/

theorem rpkProm_tryDecryptWithStateW_pendingPreKey_false {PQ PQC : Type} [Inhabited PQ]
    {C : Crypto} {W_aes : AesW} {spqr : Spqr PQ PQC}
    {expected : Option HwBytes} {msg : SignalMessage} {ty : MessageType} {coins : BitVec 256}
    {st s : SessionState PQ} {pt : HwBytes}
    (h : Mut.exec (Proofs.libsignal.SR.SessionState.tryDecryptWithStateW C W_aes spqr
      expected msg ty coins) st = (.ok pt, s)) :
    s.pendingPreKey = false := by
  unfold Proofs.libsignal.SR.SessionState.tryDecryptWithStateW at h
  simp only [mut_exec_bind] at h
  rcases hfrom : Mut.exec (TripleRatchet.fromSessionState (PQ := PQ)) st with ⟨e | tr0, taken⟩
  · rw [hfrom] at h; cases h
  · rw [hfrom] at h; dsimp only at h
    rcases hdec : Mut.exec (Proofs.libsignal.SR.TripleRatchet.decryptW C W_aes spqr
        expected msg ty coins) tr0 with ⟨e | pt', tr'⟩
    · simp [hdec] at h
    · simp only [hdec, mut_exec_liftE, mut_exec_modify, mut_exec_pure,
        Prod.mk.injEq, Except.ok.injEq] at h
      rcases h with ⟨_, rfl⟩
      rfl

theorem rpkProm_tryDecryptFromRecordW_ok_inv {PQ PQC : Type} [Inhabited PQ]
    {C : Crypto} {W_aes : AesW} {spqr : Spqr PQ PQC}
    {expected : Option HwBytes} {msg : SignalMessage} {ty : MessageType} {coins : BitVec 256}
    {st s : SessionState PQ} {pt : HwBytes}
    (h : Proofs.libsignal.SR.SessionState.tryDecryptFromRecordW C W_aes spqr
      expected msg ty coins st = (.ok pt, s)) :
    st.version.toNat = msg.messageVersion.toNat ∧
    Mut.exec (Proofs.libsignal.SR.SessionState.tryDecryptWithStateW C W_aes spqr
      expected msg ty coins) st = (.ok pt, s) ∧
    s.pendingPreKey = false := by
  unfold Proofs.libsignal.SR.SessionState.tryDecryptFromRecordW at h
  split_ifs at h with hv
  · cases h
  · rcases hex : Mut.exec (Proofs.libsignal.SR.SessionState.tryDecryptWithStateW C W_aes spqr
        expected msg ty coins) st with ⟨e | ptext, updated⟩
    · rw [hex] at h; cases h
    · rw [hex] at h
      simp only [Prod.mk.injEq, Except.ok.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨by omega, rfl, rpkProm_tryDecryptWithStateW_pendingPreKey_false hex⟩

/-! ## Promote Session Closure and Record Canonicality -/

theorem rpkProm_encodeRecordX_session_congr (x : RecordExtras) (g₀ g : GhostState HwBytes)
    (hs : g₀.session = g.session) :
    encodeRecordUnderExtras (fun _ => x) g₀ = encodeRecordUnderExtras (fun _ => x) g := by
  rw [encodeRecordX_eq_encodeRecord_pqSession, encodeRecordX_eq_encodeRecord_pqSession]
  apply congrArg (fun s => CryptoVerification.E2E.Record.encodeRecord ⟨some s⟩)
  simp [pqSession, hs]

private theorem consumeMessageKey_ok_msgType_rpk (F : ShaCompress) (their : PublicKey)
    (chainKey : ChainKey) (counter : BitVec 32) (msgType₁ msgType₂ : MessageType)
    (st st' : RatchetState) (mkg : MessageKeyGenerator)
    (h : Mut.exec (RatchetState.consumeMessageKey F their chainKey counter msgType₁) st =
      (.ok mkg, st')) :
    Mut.exec (RatchetState.consumeMessageKey F their chainKey counter msgType₂) st =
      (.ok mkg, st') := by
  unfold RatchetState.consumeMessageKey at h ⊢
  by_cases hlt : counter < chainKey.index
  · simp only [hlt, ↓reduceIte] at h ⊢; exact h
  · simp only [hlt, ↓reduceIte, mut_exec_bind, mut_exec_get] at h ⊢
    by_cases hj : st.maxForwardJumps < (counter - chainKey.index).toNat
    · simp only [hj, ↓reduceIte, mut_exec_bind, mut_exec_throw] at h; cases h
    · simp only [hj, ↓reduceIte, mut_exec_bind, mut_exec_pure] at h ⊢; exact h

private theorem decrypt_ok_msgType_rpk {PQ PQC : Type} (C : Crypto) (spqr : Spqr PQ PQC)
    (expected : Option (List (BitVec 8))) (ciphertext : SignalMessage)
    (msgType₁ msgType₂ : MessageType) (coins : BitVec 256)
    (session session' : TripleRatchet PQ) (pt : List (BitVec 8))
    (h : Mut.exec (TripleRatchet.decrypt C spqr expected ciphertext msgType₁ coins) session =
      (.ok pt, session')) :
    Mut.exec (TripleRatchet.decrypt C spqr expected ciphertext msgType₂ coins) session =
      (.ok pt, session') := by
  unfold TripleRatchet.decrypt at h ⊢
  simp only [mut_exec_bind, mut_exec_onRatchet] at h ⊢
  rcases hens : Mut.exec (RatchetState.ensureReceiverChain C ciphertext.senderRatchetKey coins)
      session.ratchet with ⟨r1, rat1⟩
  rw [hens] at h
  cases r1 with
  | error e => cases h
  | ok chainKey =>
    dsimp only at h ⊢
    rcases hcmk : Mut.exec
        (RatchetState.consumeMessageKey C.F ciphertext.senderRatchetKey chainKey ciphertext.counter msgType₁)
        rat1 with ⟨r2, rat2⟩
    rw [hcmk] at h
    cases r2 with
    | error e => cases h
    | ok messageKeyGen =>
      have hcmk₂ := consumeMessageKey_ok_msgType_rpk C.F ciphertext.senderRatchetKey chainKey
        ciphertext.counter msgType₁ msgType₂ rat1 rat2 messageKeyGen hcmk
      rw [hcmk₂]
      dsimp only at h ⊢
      simp only [mut_exec_get] at h ⊢
      cases hpan : spqr.recvPanics session.pqrState ciphertext.pqRatchet with
      | true => rw [hpan] at h; simp only [↓reduceIte, mut_exec_bind, mut_exec_throw] at h; cases h
      | false =>
        rw [hpan] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hspqr : spqr.recv session.pqrState ciphertext.pqRatchet with
        | error b => rw [hspqr] at h; cases b <;> simp only [mut_exec_bind, mut_exec_throw] at h <;> cases h
        | ok rp =>
          rw [hspqr] at h; rcases rp with ⟨newPqrState, pqrKey⟩
          simp only [mut_exec_bind, mut_exec_pure] at h ⊢
          cases hmac : ciphertext.verifyMacWithAddresses C.F expected session.remoteIdentityKey
              session.localIdentityKey (messageKeyGen.generateKeys C.F pqrKey).macKey with
          | false => rw [hmac] at h; simp only [Bool.not_false, ↓reduceIte, mut_exec_bind, mut_exec_throw] at h; cases h
          | true =>
            rw [hmac] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases haes : aesCbcDecrypt C.D (messageKeyGen.generateKeys C.F pqrKey).cipherKey
                (messageKeyGen.generateKeys C.F pqrKey).iv ciphertext.ciphertext with
            | none => rw [haes] at h; simp only [mut_exec_throw] at h; cases h
            | some ptext => rw [haes] at h; exact h

private theorem tryDecryptWithState_ok_msgType_rpk {PQ PQC : Type} [Inhabited PQ]
    (C : Crypto) (spqr : Spqr PQ PQC) (expected : Option (List (BitVec 8)))
    (ciphertext : SignalMessage) (msgType₁ msgType₂ : MessageType) (coins : BitVec 256)
    (record updated : SessionState PQ) (pt : List (BitVec 8))
    (h : Mut.exec (SessionState.tryDecryptWithState C spqr expected ciphertext msgType₁ coins) record =
      (.ok pt, updated)) :
    Mut.exec (SessionState.tryDecryptWithState C spqr expected ciphertext msgType₂ coins) record =
      (.ok pt, updated) := by
  unfold SessionState.tryDecryptWithState at h ⊢
  simp only [mut_exec_bind, mut_exec_liftE] at h ⊢
  rcases hfrom : Mut.exec TripleRatchet.fromSessionState record with ⟨rf, session⟩
  rw [hfrom] at h
  cases rf with
  | error e => cases h
  | ok tr =>
    dsimp only at h ⊢
    rcases hdec : Mut.exec (TripleRatchet.decrypt C spqr expected ciphertext msgType₁ coins) tr
      with ⟨rd, tr'⟩
    rw [hdec] at h
    cases rd with
    | error e => cases h
    | ok ptext =>
      rw [decrypt_ok_msgType_rpk C spqr expected ciphertext msgType₁ msgType₂ coins tr tr' ptext hdec]
      exact h

private theorem tryDecryptFromRecord_ok_msgType_rpk {PQ PQC : Type} [Inhabited PQ]
    (C : Crypto) (spqr : Spqr PQ PQC) (expected : Option (List (BitVec 8)))
    (ciphertext : SignalMessage) (msgType₁ msgType₂ : MessageType) (coins : BitVec 256)
    (record updated : SessionState PQ) (pt : List (BitVec 8))
    (h : SessionState.tryDecryptFromRecord C spqr expected ciphertext msgType₁ coins record =
      (.ok pt, updated)) :
    SessionState.tryDecryptFromRecord C spqr expected ciphertext msgType₂ coins record =
      (.ok pt, updated) := by
  unfold SessionState.tryDecryptFromRecord at h ⊢
  split at h
  · cases h
  · rename_i hver
    simp only [hver, ↓reduceIte]
    rcases hst : Mut.exec (SessionState.tryDecryptWithState C spqr expected ciphertext msgType₁ coins)
        record with ⟨r, upd⟩
    rw [hst] at h
    cases r with
    | error e => cases h
    | ok ptext =>
      cases h
      rw [tryDecryptWithState_ok_msgType_rpk C spqr expected ciphertext msgType₁ msgType₂
        coins record updated pt hst]

theorem rpkProm_reachPqFor_promote {W : PEParams} {aA aB : Address} {st : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes}
    {c : HwBytes} {inner : SignalMessage} {rc : BitVec 256}
    {pt : HwBytes} {s : SessionState HwBytes}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st) (hsess : st.session = some (x, g))
    (htry : SignalMessage.tryFrom protoSignalCodec c = .ok inner)
    (hdec : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
      ((pqxdhSessionParamsFor W aA aB).expectedAddrs g.party) inner .preKey rc g.session = (.ok pt, s)) :
    ∃ g₁ : GhostState HwBytes,
      ReachablePqxdhSessionFor W aA aB st.me x g₁ ∧ g₁.party = g.party ∧ g₁.session = s := by
  obtain ⟨⟨g₀, hrpq₀, hp₀, hs₀⟩, _, hlen31⟩ := hwf.1 x g hsess
  have hlen31_g0 : (encodeRecordUnderExtras (fun _ => x) g₀).length < 2 ^ 31 := by
    rwa [rpkProm_encodeRecordX_session_congr x g₀ g hs₀]
  have hdec_g0 : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
      ((pqxdhSessionParamsFor W aA aB).expectedAddrs g₀.party) inner .preKey rc g₀.session = (.ok pt, s) := by
    rwa [hp₀, hs₀]
  have hd_whisper :=
    tryDecryptFromRecord_ok_msgType_rpk
      W.C (pqxdhSpqrSession W) ((pqxdhSessionParamsFor W aA aB).expectedAddrs g₀.party)
      inner .preKey .whisper rc g₀.session s pt hdec_g0
  let idx := g₀.session.receiverChains.findIdx? (·.senderRatchetKey == inner.senderRatchetKey)
  let trip := match idx with
    | some i => (g₀.chainEpochs.getD i 0, g₀.chainEpochs, g₀.epoch)
    | none => (g₀.epoch + 1, g₀.chainEpochs ++ [g₀.epoch + 1], g₀.epoch + 1)
  let epochs := trip.2.1.drop (trip.2.1.length - s.receiverChains.length)
  let g₁ : GhostState HwBytes := { g₀ with session := s, epoch := trip.2.2, chainEpochs := epochs }
  have hrecv : (pqxdhSessionParamsFor W aA aB).receive g₀ c rc =
      some (g₁, trip.1, inner.counter.toNat + 1, pt) := by
    unfold Params.receive
    rw [show (pqxdhSessionParamsFor W aA aB).codec = protoSignalCodec from rfl, htry]
    dsimp only
    rw [show (pqxdhSessionParamsFor W aA aB).C = W.C from rfl,
        show (pqxdhSessionParamsFor W aA aB).spqr = pqxdhSpqrSession W from rfl, hd_whisper]
    rfl
  exact ⟨g₁, ReachablePqxdhSessionFor.recv hrpq₀ hlen31_g0 hrecv, hp₀, rfl⟩

theorem rpkProm_reachPq_promote {W : PEParams} {st : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes}
    {c : HwBytes} {inner : SignalMessage} {rc : BitVec 256}
    {pt : HwBytes} {s : SessionState HwBytes}
    (hwf : PqxdhPartyInSpecDomain W st) (hsess : st.session = some (x, g))
    (htry : SignalMessage.tryFrom protoSignalCodec c = .ok inner)
    (hdec : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
      ((pqxdhSessionParams W).expectedAddrs g.party) inner .preKey rc g.session = (.ok pt, s)) :
    ∃ g₁ : GhostState HwBytes,
      ReachablePqxdhSession W st.me x g₁ ∧ g₁.party = g.party ∧ g₁.session = s := by
  obtain ⟨g₁, hr, hp, hs⟩ := rpkProm_reachPqFor_promote
    (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hwf) hsess htry hdec
  exact ⟨g₁, reachablePqxdhSessionFor_partyAddress_iff.mp hr, hp, hs⟩

theorem rpkProm_drCaps_of_reachPqInv {W : PEParams} {me : LocalIdentity}
    {x : RecordExtras} {g₁ : GhostState HwBytes}
    (hinv : ReachPqInvPure W me x g₁) :
    Symbolic.Swarm.TRREF.GrowthRecord.DRCaps (pqSession x g₁) := by
  obtain ⟨_, hseeds, hrcLe, _, _, hrep, _, _, _, _, _⟩ := hinv
  exact ⟨hrcLe, fun c hc => ⟨hrep.1 c hc, hseeds c hc⟩⟩

theorem rpkProm_wireRecCanon_of_reachPqInv {W : PEParams} {me : LocalIdentity}
    {x : RecordExtras} {g₁ : GhostState HwBytes}
    (hinv : ReachPqInvPure W me x g₁)
    (hppk : g₁.session.pendingPreKey = false)
    (hlen32 : (encodeRecordUnderExtras (fun _ => x) g₁).length < 2 ^ 32) :
    WireRecCanon (encodeRecordUnderExtras (fun _ => x) g₁) := by
  obtain ⟨_, hseeds, hrcLe, _, ⟨rem, hrem⟩, hrep, _, hts, _, habk, hkyb⟩ := hinv
  let sx := pqSession x g₁
  have hpqBound : slots_RecordScopeP slots_NonEmptyV1Q ⟨some sx⟩ :=
    recordScopeP_of_encodeRecordX_length x g₁ hlen32
  have hinScope : slots_RecordInScopeP ⟨some sx⟩ := by
    intro s hs; injection hs with hs'; subst hs'
    refine ⟨hseeds, by dsimp [sx, pqSession]; unfold maxReceiverChains at hrcLe; omega, fun k hk => ?_⟩
    simp only [sx, pqSession_pendingKyberPreKey] at hk
    split at hk
    · have hklen := hkyb k hk; omega
    · cases hk
  have hrecRepr : PureRecordRepr ⟨some sx⟩ := by
    intro s hs; injection hs with hs'; subst hs'
    refine ⟨hrep.1, hrep.2, ?_, ?_⟩
    · dsimp [Session.Wf, sx, pqSession]; cases g₁.session.pendingPreKey <;> rfl
    · simp only [sx, pqSession_aliceBaseKey]; omega
  have hsessScopeP : slots_SessionScopeP sx := by
    refine ⟨hrcLe, fun p hp => ?_, fun k hk => ?_, ?_⟩
    · simp only [sx, pqSession_pendingPreKey] at hp
      split at hp
      · injection hp with hp'; subst hp'; exact hts
      · cases hp
    · simp only [sx, pqSession_pendingKyberPreKey] at hk
      split at hk
      · exact hkyb k hk
      · cases hk
    · simp only [sx, pqSession_aliceBaseKey]; exact Or.inr habk
  have hdeser : slots_DeserializeScopeP_Q slots_NonEmptyV1Q ⟨some sx⟩ :=
    ⟨⟨hinScope, hpqBound, hrecRepr⟩, sx, rfl, hsessScopeP⟩
  have henc := encodeRecordX_eq_encodeRecord_pqSession x g₁
  have hrcq : slots_RecordCanonical_Q slots_NonEmptyV1Q (encodeRecordUnderExtras (fun _ => x) g₁) sx :=
    ⟨henc, hdeser, pureBinCanonSession_of_deserializeScopeP_Q_any hdeser⟩
  have hrem_some : sx.state.remoteIdentity.isSome = true := by
    change g₁.session.remoteIdentity.isSome = true; rw [hrem]; rfl
  exact ⟨sx, hrcq, hinScope, hpqBound, hrem_some, by omega,
    pqSession_pendingPreKey_of_false x g₁ hppk⟩

/-! ## Directory Invariant and Promote Accept Witness -/

theorem rpkProm_pureCoinsOf_eq_bytesToKey32 {bs : HwBytes} (hlen : bs.length = 32) :
    pureCoinsOf bs = HKDF.bytesToKey32 bs := by
  unfold pureCoinsOf
  have h1 : (bs ++ List.replicate 32 0#8).take 32 = bs.take 32 :=
    List.take_append_of_le_length (by omega)
  have h2 : bs.take 32 = bs := List.take_of_length_le (by omega)
  rw [h1, h2]

theorem rpkProm_cliPureSpqrOf_eq (interp : ExternInterpretation) :
    pureSpqrOf interp = Symbolic.Swarm.CREF.CliPure.pureSpqrOf interp := rfl

theorem rpkProm_cliDrawsCoins_eq {PQ : Type} (C : Crypto) (st : SessionState PQ) (their : PublicKey) :
    drawsCoins C st their = Symbolic.Swarm.CREF.CliPure.pureDrawsCoins C st their := rfl

/-- Address-parametric directory-model invariant on Bob's `st : PqParty` for a matching-session
promote `recv` call over `(aA, aB)`. -/
structure BobPromDirInvFor (interp : ExternInterpretation) (W : PEParams) (aA aB : Address)
    (r : ProtocolSetup) (st : PqParty) (rec_ : HwBytes) : Prop where
  party  : st.party = .B
  peerId : ∃ kA : IdentityKey, st.peerId = some kA ∧
             kA.serialize = ecKey (pubBytes interp (secretBytes r 0))
  wfSt   : PqxdhPartyInSpecDomainFor W aA aB st
  sessEq : ∃ x g, st.session = some (x, g) ∧ rec_ = encodeRecordUnderExtras (fun _ => x) g

/-- Directory-model invariant on Bob's `st : PqParty` for a matching-session promote `recv` call. -/
structure BobPromDirInv (interp : ExternInterpretation) (W : PEParams)
    (r : ProtocolSetup) (st : PqParty) (rec_ : HwBytes) : Prop where
  party  : st.party = .B
  peerId : ∃ kA : IdentityKey, st.peerId = some kA ∧
             kA.serialize = ecKey (pubBytes interp (secretBytes r 0))
  wfSt   : PqxdhPartyInSpecDomain W st
  sessEq : ∃ x g, st.session = some (x, g) ∧ rec_ = encodeRecordUnderExtras (fun _ => x) g

theorem bobPromDirInvFor_partyAddress_iff {interp : ExternInterpretation} {W : PEParams}
    {r : ProtocolSetup} {st : PqParty} {rec_ : HwBytes} :
    BobPromDirInvFor interp W (partyAddress .A) (partyAddress .B) r st rec_ ↔
      BobPromDirInv interp W r st rec_ :=
  ⟨fun h => ⟨h.party, h.peerId, pqxdhPartyInSpecDomainFor_partyAddress_iff.mp h.wfSt, h.sessEq⟩,
   fun h => ⟨h.party, h.peerId, pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr h.wfSt, h.sessEq⟩⟩

theorem rpkProm_sess_pendingKyberPreKey_none_for {W : PEParams} {aA aB : Address} {r : ProtocolSetup}
    {records : Participant → Option HwBytes} {st : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes} {rec_ : HwBytes}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st) (hsess : st.session = some (x, g))
    (hrec_eq : rec_ = encodeRecordUnderExtras (fun _ => x) g)
    (hrec_bob : records r.bob = some rec_)
    (hbkn : Symbolic.Swarm.CREF.PureBobKyberNone r records) :
    (pqSession x g).pendingKyberPreKey = none := by
  let sx := pqSession x g
  have hlen31 : (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 31 :=
    (hwf.1 x g hsess).2.2
  have henc_sx := encodeRecordX_eq_encodeRecord_pqSession x g
  have hlt63 : (CryptoVerification.E2E.Record.encodeRecord ⟨some sx⟩).length < 2 ^ 63 := by
    rw [← henc_sx]; omega
  have hrb := recordBytes_sessionToRecordRecPending_of_encodeRecord_lt sx hlt63
  have hrec_rb : records r.bob =
      some (DY.Libsignal.Composed.Refinement.recordBytes (sessionToRecordRecPending sx)) := by
    rw [hrec_bob, hrec_eq, henc_sx, ← hrb]
  have hnone := hbkn (sessionToRecordRecPending sx) hrec_rb
  simp only [sessionToRecordRecPending, Option.map_eq_none_iff] at hnone
  exact hnone

theorem rpkProm_sess_pendingKyberPreKey_none {W : PEParams} {r : ProtocolSetup}
    {records : Participant → Option HwBytes} {st : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes} {rec_ : HwBytes}
    (hwf : PqxdhPartyInSpecDomain W st) (hsess : st.session = some (x, g))
    (hrec_eq : rec_ = encodeRecordUnderExtras (fun _ => x) g)
    (hrec_bob : records r.bob = some rec_)
    (hbkn : Symbolic.Swarm.CREF.PureBobKyberNone r records) :
    (pqSession x g).pendingKyberPreKey = none :=
  rpkProm_sess_pendingKyberPreKey_none_for (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hwf)
    hsess hrec_eq hrec_bob hbkn

/-- Pure witness of the promote-accept model evaluation. -/
structure PromPureAcceptOut (interp : ExternInterpretation) (r : ProtocolSetup)
    (rec_ b rec' : HwBytes) (mid : List MachineEvent) (pt : HwBytes)
    (pf : PreKeyFields) (sess sess' : Session HwBytes)
    (coins : BitVec 256) (expected : Option HwBytes) : Prop where
  hpf        : parsePreKeyWire b = some pf
  hcan_in    : slots_RecordCanonical_Q slots_NonEmptyV1Q rec_ sess
  hcoins     : (coins = 0#256 ∧ mid = []) ∨
               (∃ rb : HwBytes, mid = [.rng rb] ∧ rb.length = 32 ∧
                 coins = pinCoins (some rb) ∧
                 Symbolic.Swarm.CREF.CliPure.pureDrawsCoins (cryptoOf' interp) sess.state
                   pf.inner.senderRatchetKey = true)
  hdecOk     : PureDecryptCoinsOk (cryptoOf' interp) sess.state pf.inner.senderRatchetKey coins
  hexec      : Mut.exec (Proofs.libsignal.SR.SessionState.tryDecryptWithStateW
                 (cryptoOf' interp) (interpW interp) (Symbolic.Swarm.CREF.CliPure.pureSpqrOf interp)
                 expected pf.inner .preKey coins) sess.state = (.ok pt, sess'.state)
  halice     : sess'.aliceBaseKey = sess.aliceBaseKey
  hpend      : sess'.pendingPreKey = none
  hkyb       : sess'.pendingKyberPreKey = sess.pendingKyberPreKey
  hstate     : rec' = CryptoVerification.E2E.Record.encodeRecord ⟨some sess'⟩
  hlen_out   : rec'.length < 2 ^ 32
  hwrc       : WireRecCanon rec'
  hooo_out   : Symbolic.Swarm.CREF.SpqrOooBounded (Symbolic.Swarm.CREF.pqStateOf rec')
  hcanon_out : rec'.length < 2 ^ 32 - 2 ^ 20 → Symbolic.Swarm.CREF.TR.PureTRRecordCanon r r.bob rec'
  hver       : pf.inner.messageVersion = 4#8
  hnodraw    : mid = [] → Symbolic.Swarm.CREF.CliPure.pureDrawsCoins (cryptoOf' interp) sess.state
                 pf.inner.senderRatchetKey = false

/-- Deterministic `(who, ok)`-independent middle event list of a promote accept call. -/
@[expose] def rpkPromMid (interp : ExternInterpretation) (x : RecordExtras) (g : GhostState HwBytes)
    (inner : SignalMessage) (c_coins : HwBytes) : List MachineEvent :=
  if Symbolic.Swarm.CREF.CliPure.pureDrawsCoins (cryptoOf' interp) (pqSession x g).state
      inner.senderRatchetKey then
    [.rng c_coins]
  else
    []

end Symbolic.Swarm.CREF.Cli
