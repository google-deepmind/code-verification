/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Refinement.Statement.Traces

/-!
# Wire, Bundle, and Session-State Matching Predicates (`keygen`)

**Trusted: definitions used by the statement.** Part 4 of `Symbolic/Specifications/Refinement/Statement.lean`: ghost/semantics matching, pre-key bundle matching, faithful wire-message representations, and prefix/principal term sets.
-/

public section

set_option autoImplicit false

namespace DY.Libsignal.Composed.Refinement.Keygen

open DY DY.Comparse
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent EnvEvent)
open DY.Libsignal.Rust (RecordRec recordBytes KeyInRecord EligibleForSessionPromotion)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open DY.Libsignal.Refinement (slice x25519PublicKeySymbol ExternCryptoLawsHold)
open DY.Libsignal.PQXDH (PQXDHEvent HandshakeKeys pqxdhKdf pqxdhIkm agree errToOption serializedIk)
open DY.Libsignal.PQXDH.Refinement (
  PreKeyFields parsePreKeyWire preKeyWire preKeySpqrIndex decodeLe32
  bundleBlob parseBundleFiles preKeyBundleByteLength
  kyberEncapsSymbol kyberDecapsSymbol X25519TorsionShiftsRejected
)
open DY.Libsignal.TripleRatchet (
  messageVersion findRecvChain recvHalfStep consumeMessageKey skippedSeeds
  computeMac RecvChain createChain TRState TRSignalMsg parseTrSignalMsg trMsgKeys
)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement (
  Step StepClass VisEventKind VisByteLayout VisEntry
  OpaqueSymbolSemantics Ghost ConcretizedTerm clamp gamma gamma'
  randTerm newIndices newRandoms ecKey kyberKey pubBytes
  stepView runSteps StepsWF
)
open DY.Libsignal.Composed.Refinement.Cli (
  DirectorySnapshot emptyDir emptyDirs ValidCliAddress ValidAddressPair
  addrOfPair peerOfPair peerNameOfPair sessionPathOfPair serializeAddresses
)
open CryptoVerification.SignalSession (
  Address Cmd Inputs Outcome CliRun filesOf le32 stdioPaths partyDirs bundleDir coinsFile
  identityFile oneTimePreKeyFile oneTimeKyberPreKeyFile
)

/-! ## 5. Multi-Key Trace Explanation, Collision Excuses, and Security Queries -/

/-- Agreement between `(S, g)` and `KeygenSetup` `ks` on all `setupRandomsAtN ks` draws and on
`S.kemPk` / `S.kemDecap` for all `2 + nA + nB` Kyber seeds (using `seed64`-keyed `S.kemDecap`). -/
@[expose] def GhostAndSemMatchKeygenSetup (interp : ExternInterpretation)
    (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) : Prop :=
  (∀ p ∈ setupRandomsAtN ks, g.σ p.1 p.2 = ks.fresh p.1 p.2) ∧
  (∀ seed ∈ allKeygenKemSeeds ks,
    S.kemPk seed = (kemKeyGen seed).1 ∧
    ∀ ct, ct.length = 1568 →
      S.kemDecap seed ct = (interp kyberDecapsSymbol [(kemKeyGen seed).2, ct]).getD [])

abbrev BundlePreKeyIdsKg := Option (BitVec 32) × BitVec 32 × BitVec 32

@[expose] def bundlePreKeyIdsKg (b : HwBytes) : BundlePreKeyIdsKg :=
  (DY.Libsignal.PQXDH.Refinement.BundleBlob.opkId b, DY.Libsignal.PQXDH.Refinement.BundleBlob.spkId b, DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkId b)

@[expose] def BundleSignedKeysMatchKg (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (b : HwBytes) (spk spkSig pqpk pqpkSig : DY.Bytes) : Prop :=
  let γ := gamma interp S g
  b.length = preKeyBundleByteLength ∧ DY.Libsignal.PQXDH.Refinement.BundleBlob.spkPub b = ecKey (γ spk) ∧
    DY.Libsignal.PQXDH.Refinement.BundleBlob.spkSig b = γ spkSig ∧ DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub b = kyberKey (γ pqpk) ∧
    DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkSig b = γ pqpkSig

@[expose] def PreKeyBundleLayoutMatchesKg (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (b : HwBytes) : List DY.Bytes → Prop
  | [spk, spkSig, pqpk, pqpkSig] =>
    BundleSignedKeysMatchKg interp S g b spk spkSig pqpk pqpkSig ∧
      DY.Libsignal.PQXDH.Refinement.BundleBlob.hasOpkByte b = some 0#8
  | [spk, spkSig, pqpk, pqpkSig, opk] =>
    BundleSignedKeysMatchKg interp S g b spk spkSig pqpk pqpkSig ∧
      DY.Libsignal.PQXDH.Refinement.BundleBlob.hasOpkByte b = some 1#8 ∧
      DY.Libsignal.PQXDH.Refinement.BundleBlob.opkPub b = ecKey (gamma interp S g opk)
  | _ => False

/-- Alice's sent `PreKeySignalMessage` `b` matches `[ek, ct, msg]` under `initIds` and `ks`. -/
@[expose] def SendMatchesKeygen (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (initIds : Option BundlePreKeyIdsKg)
    (b : HwBytes) : List DY.Bytes → Prop
  | [ek, ct, msg] =>
    let γ := gamma interp S g
    ∃ preKeyId spkId kpkId,
      initIds = some (preKeyId, spkId, kpkId) ∧
      b = preKeyWire preKeyId spkId kpkId (keygenRegId ks.coinsA)
        (ecKey (pubBytes interp (keygenIkSec ks.coinsA))) (γ ek) (γ ct) (γ msg)
  | _ => False

/-- One-time pre-key header check for `0 ≤ nB ≤ 100`. -/
@[expose] def OpkNamedKeygen (ks : KeygenSetup) (b : HwBytes) (used : Bool) : Prop :=
  ∃ p, parsePreKeyWire b = some p ∧
    if used then ∃ id, p.preKeyId = some id ∧ 1 ≤ id.toNat ∧ id.toNat ≤ ks.nB
    else p.preKeyId = none

/-- Bob's received `PreKeySignalMessage` `b` matches `[ek, ct, msg]`, `spkId = 1`, and any of Bob's
`1 + nB` Kyber pre-keys (`kpkId ∈ 1..=nB+1`). -/
@[expose] def PreKeyRecvMatchesKeygen (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (b : HwBytes) : List DY.Bytes → Prop
  | [ek, ct, msg] =>
    let γ := gamma interp S g
    ∃ p, parsePreKeyWire b = some p ∧
      p.baseKey.take 33 = ecKey (γ ek) ∧
      p.kyberCiphertext = some (kyberKey (γ ct)) ∧
      p.message = γ msg ∧
      p.version = 4 ∧
      p.signedPreKeyId = 1#32 ∧
      (∃ kid, p.kyberPreKeyId = some kid ∧ 1 ≤ kid.toNat ∧ kid.toNat ≤ ks.nB + 1) ∧
      p.identityKey.take 33 = ecKey (pubBytes interp (keygenIkSec ks.coinsA)) ∧
      (∃ used, OpkNamedKeygen ks b used)
  | _ => False

@[expose] def PreKeyRecvOpkMatchesKeygen (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (b : HwBytes) : List DY.Bytes → Prop
  | [ek, ct, msg] =>
    PreKeyRecvMatchesKeygen interp ks S g b [ek, ct, msg] ∧ OpkNamedKeygen ks b false
  | [ek, ct, msg, opk] =>
    PreKeyRecvMatchesKeygen interp ks S g b [ek, ct, msg] ∧
    ∃ p id, parsePreKeyWire b = some p ∧ p.preKeyId = some id ∧
      1 ≤ id.toNat ∧ id.toNat ≤ ks.nB ∧
      gamma interp S g opk = pubBytes interp (keygenOpkSec ks.coinsB (id.toNat - 1))
  | _ => False

/-- Concrete bytes `b` of kind `k` match observable model entry `v` for multi-key `keygen` runs.
For `.leakPq true`, matches `kyberKey (kemKeyGen (γ t)).2` for the specific compromised Kyber key
term `t`; for `.leakPq false`, accepts both `γ t` and `clamp (γ t)`. -/
@[expose] def BytesMatchEntryKeygen (interp : ExternInterpretation)
    (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (k : VisEventKind) (b : HwBytes) (v : VisEntry)
    (initIds : Option BundlePreKeyIdsKg := none) : Prop :=
  k = v.kind ∧
    let γ := gamma interp S g
    match v.layout with
    | .single => v.terms.map γ = [b]
    | .whisper => ∃ t, v.terms = [t] ∧ b = wireWhisperTag :: γ t
    | .bundle => PreKeyBundleLayoutMatchesKg interp S g b v.terms
    | .preKeySend => SendMatchesKeygen interp ks S g initIds b v.terms
    | .preKeyRecv => PreKeyRecvOpkMatchesKeygen interp ks S g b v.terms
    | .preKeyInner eks =>
      ∃ t p, v.terms = [t] ∧ parsePreKeyWire b = some p ∧ p.version = 4 ∧
        p.identityKey.take 33 = ecKey (pubBytes interp (keygenIkSec ks.coinsA)) ∧
        (∃ ek ∈ eks, p.baseKey.take 33 = ecKey (γ ek)) ∧ p.message = γ t
    | .fresh n => b.length = n
    | .kyberCoin j =>
      b.length = 4 ∧ ∃ t, v.terms = [t] ∧ (γ t).length = 32 ∧ b.head? = (γ t)[j]?
    | .unconstrained => True
    | .leakPq pq =>
      if pq then ∃ t, v.terms = [t] ∧ b = kyberKey (kemKeyGen (γ t)).2
      else ∃ t, v.terms = [t] ∧ (b = γ t ∨ b = clamp (γ t))
    | .leakRecord =>
      ∃ t, v.terms = [t] ∧ (b = γ t ∨ b = clamp (γ t))

/-- Ghost well-formedness parameterized over arbitrary valid `(ks.aliceAddr, ks.bobAddr)`. -/
@[expose] def GhostWFKeygen (ks : KeygenSetup) (g : Ghost) (vis : List VisEntry) : Prop :=
  (∀ v ∈ vis, v.kind = .rng → ∀ ts n, n ≠ 0 → randTerm ts n ∈ v.terms → (g.σ ts n).length = n) ∧
  (∀ t, g.addr t = [] ∨ g.addr t = serializeAddresses ks.aliceAddr ks.bobAddr) ∧
  (∀ v ∈ vis, v.kind = .send →
    (v.layout = .preKeySend →
      ∀ ek ct msg pm, v.terms = [ek, ct, msg] → parseTrSignalMsg msg = some pm →
        g.addr pm.wire = serializeAddresses ks.aliceAddr ks.bobAddr) ∧
    (v.layout = .whisper →
      ∀ msg pm, v.terms = [msg] → parseTrSignalMsg msg = some pm →
        g.addr pm.wire = []))

@[expose] def spqrHeadedKg (t : DY.Bytes) : Bool :=
  (t.view? DY.Spqr.InitState.SubF).isSome || (t.view? DY.Spqr.SendState.SubF).isSome ||
    (t.view? DY.Spqr.SendKey.SubF).isSome || (t.view? DY.Spqr.SendMsg.SubF).isSome ||
    (t.view? DY.Spqr.RecvState.SubF).isSome || (t.view? DY.Spqr.RecvKey.SubF).isSome ||
    (t.view? DY.Spqr.ChainKey.SubF).isSome

abbrev FaithfulWireMacAndKg (γ : DY.Bytes → HwBytes) (msg : TRSignalMsg) (raw : HwBytes)
    (P : Prop) : Prop :=
  γ msg.wire = raw.take (raw.length - 8) ∧
  γ msg.mac = raw.drop (raw.length - 8) ∧
  spqrHeadedKg msg.mac = false ∧
  P

abbrev FaithfulDecodedSignalMsgKg (γ : DY.Bytes → HwBytes) (msg : TRSignalMsg)
    (m : CryptoGames.LibsignalSession.SignalMessage) : Prop :=
  γ msg.ciphertext = m.ciphertext ∧
  γ msg.ratchetKey = m.senderRatchetKey.bytes.toList ∧
  γ msg.pqRatchet = m.pqRatchet ∧
  msg.counter.toNat = m.counter.toNat ∧ msg.version.toNat = m.messageVersion.toNat

abbrev FaithfulSignalMsgFieldsKg (γ : DY.Bytes → HwBytes) (msg : TRSignalMsg)
    (raw : HwBytes) (m : CryptoGames.LibsignalSession.SignalMessage) : Prop :=
  FaithfulWireMacAndKg γ msg raw (FaithfulDecodedSignalMsgKg γ msg m)

@[expose] def recvRepresentationsOnKg (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (tr : ExecTrace) (b : HwBytes) : Set DY.Bytes :=
  let γ := gamma interp S g
  {t | t.AttackerKnows tr ∧ γ t = b ∧
    (parseTrSignalMsg t).isSome = true ∧
    ∀ msg, parseTrSignalMsg t = some msg →
      FaithfulWireMacAndKg γ msg b
        (∀ m : CryptoGames.LibsignalSession.SignalMessage,
          CryptoGames.LibsignalSession.SignalMessage.tryFrom protoSignalCodec b = .ok m →
          FaithfulDecodedSignalMsgKg γ msg m)}

structure PreKeyRepKg where
  ek : DY.Bytes
  ct : DY.Bytes
  msg : DY.Bytes

@[expose] def FaithfulInnerKg (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (t : DY.Bytes) (p : PreKeyFields) : Prop :=
  ∃ msg, parseTrSignalMsg t = some msg ∧
    FaithfulSignalMsgFieldsKg (gamma interp S g) msg p.message p.inner

@[expose] def preKeyRepresentationsOnKeygen (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) (b : HwBytes) : Set PreKeyRepKg :=
  {x | x.ek.AttackerKnows tr ∧ x.ct.AttackerKnows tr ∧ x.msg.AttackerKnows tr ∧
    PreKeyRecvMatchesKeygen interp ks S g b [x.ek, x.ct, x.msg] ∧
    ∃ p, parsePreKeyWire b = some p ∧ FaithfulInnerKg interp S g x.msg p}

@[expose] def bobDoneBaseKeysKg (tr : ExecTrace) : List DY.Bytes :=
  (List.range tr.length).filterMap fun i =>
    match tr.getEventAt PQXDHEvent i with
    | some (.BobDone _ _ _ _ _ _ _ ek _ _) => some ek
    | _ => none

@[expose] def bobDoneLrBaseKeysKg (tr : ExecTrace) : List DY.Bytes :=
  (List.range tr.length).filterMap fun i =>
    match tr.getEventAt PQXDHEvent i with
    | some (.BobDone _ _ _ _ _ pqpk _ ek _ _) =>
      if pqpk = DY.PQKem.kemPk (randTerm 16 64) then some ek else none
    | _ => none

@[expose] def bobDonePqPksKg (tr : ExecTrace) : List DY.Bytes :=
  (List.range tr.length).filterMap fun i =>
    match tr.getEventAt PQXDHEvent i with
    | some (.BobDone _ _ _ _ _ pqpk _ _ _ _) => some pqpk
    | _ => none

@[expose] def assumedInjectiveKg (t : DY.Bytes) : Bool :=
  ((t.view? DY.Random.Random).map (·.size != 0)).getD false ||
    (t.view? DY.DiffieHellman.DhPk.SubF).isSome || (t.view? DY.DiffieHellman.Dh.SubF).isSome ||
    (t.view? DY.KdfExtract.KdfExtract.SubF).isSome || (t.view? DY.SymEnc.Enc.SubF).isSome ||
    (t.view? DY.Trunc.Trunc8.SubF).isSome ||
    (t.view? DY.PQKem.Encap.SubF).isSome || (t.view? DY.PQKem.SharedSecret.SubF).isSome

@[expose] def honestKeysOfKg : ExecTrace → List Step → List DY.Bytes
  | _, [] => []
  | tr, s :: ss => (s.publishedSpqrKey? tr).toList ++ honestKeysOfKg (s.next tr) ss

@[expose] def honestSaltsOfKeygen (ks : KeygenSetup) (ss : List Step) : List DY.Bytes :=
  DY.Spqr.zeroKey :: honestKeysOfKg (setupTraceN ks) ss

@[expose] def availableStatesKeygen (ks : KeygenSetup) (tr : ExecTrace) : List TRState :=
  (storedStatesN ks tr).map (·.state)

@[expose] def ownKeysKeygen (ks : KeygenSetup) (tr : ExecTrace) (st : TRState)
    (msg : TRSignalMsg) : List DY.Bytes :=
  ((availableStatesKeygen ks tr).filter (·.initiator == st.initiator)).map fun st' =>
    ({st := st'.spqr, msg := msg.pqRatchet} : DY.Spqr.RecvKey.SubF DY.Bytes).pack

@[expose] def storedSecretsKg (tr : ExecTrace) : List DY.Bytes :=
  (List.range tr.length).filterMap fun i =>
    (tr.getLocalStateAt DY.Libsignal.PQXDH.PQXDHState i).map serialize

@[expose] def principalTermsKeygen (ks : KeygenSetup) (tr : ExecTrace) (vis : List VisEntry) :
    List DY.Bytes :=
  (vis.filter (·.kind == .send)).flatMap (·.terms) ++
    (storedStatesN ks tr).map (fun ls => serialize ls) ++ storedSecretsKg tr

@[expose] def plaintextTermsKg (vis : List VisEntry) : List DY.Bytes :=
  (vis.filter (·.kind == .pt)).flatMap (·.terms)

@[expose] def prefixTermsKeygen (ks : KeygenSetup) (tr : ExecTrace) (vis : List VisEntry) :
    List DY.Bytes :=
  principalTermsKeygen ks tr vis ++ plaintextTermsKg vis

end DY.Libsignal.Composed.Refinement.Keygen
