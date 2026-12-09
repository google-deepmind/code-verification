/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Refinement.Statement.Matching

/-!
# Cryptographic Collision Excuses and Trial Terms (`keygen`)

**Trusted: definitions used by the statement.** Part 5 of `Symbolic/Specifications/Refinement/Statement.lean`: memo/MAC/reselect/Kyber collision excuses and whisper/pre-key trial term sets.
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

@[expose] def MemoCollisionOnKeygen (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (known : DY.Bytes → Prop) (tr : ExecTrace)
    (vis : List VisEntry) (newTerms newPts : List DY.Bytes) : Prop :=
  let memo := fun t => (gamma' interp S g t).memo
  let new := newTerms.flatMap memo
  let terms := ((prefixTermsKeygen ks tr vis).flatMap memo) ++ new
  let pts := plaintextTermsKg vis ++ newPts
  ∃ x₁ ∈ new, ∃ x₂ ∈ terms,
    x₁.2.1 ≠ x₂.2.1 ∧
    (assumedInjectiveKg x₁.1 ∨ assumedInjectiveKg x₂.1) ∧
    (x₁.1 ∈ pts → x₂.1 ∉ pts ∧ assumedInjectiveKg x₂.1 ∧ ¬ known x₂.1) ∧
    (x₂.1 ∈ pts → x₁.1 ∉ pts ∧ assumedInjectiveKg x₁.1 ∧ ¬ known x₁.1) ∧
    x₁.2.2 = x₂.2.2

structure TrialCtxKg where
  peerIk : DY.Bytes
  myIk : DY.Bytes
  extra : List DY.Bytes
  ownSalts : List DY.Bytes
  seed? : Option DY.Bytes

@[expose] def whisperTrialsKeygen (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) (msg : TRSignalMsg) :
    List TrialCtxKg :=
  if msg.version = messageVersion then
    let γ := gamma interp S g
    (availableStatesKeygen ks tr).flatMap fun st =>
      let own := ownKeysKeygen ks tr st msg
      let chains :=
        (st.toDRState.recv.filter fun c => decide (γ c.ratchetKey = γ msg.ratchetKey)) ++
        match findRecvChain st.recv msg.ratchetKey, recvHalfStep st.toDRState msg.ratchetKey with
        | none, some (_, c) => [c]
        | _, _ => []
      (chains.map fun c =>
        match consumeMessageKey c msg.counter with
        | none =>
          { peerIk := st.peerIk, myIk := st.myIk, extra := [c.chainKey],
            ownSalts := [], seed? := none }
        | some (seed, c') =>
          { peerIk := st.peerIk, myIk := st.myIk,
            extra := [c.chainKey, c'.chainKey] ++ skippedSeeds c msg.counter,
            ownSalts := own, seed? := some seed }) ++
      (List.range tr.length).filterMap fun i =>
        match tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i with
        | some (.SkippedKeyStored s pk n seed _ _) =>
          if (DY.Libsignal.TripleRatchet.findRecvChain st.toDRState.recv pk).isSome ∧
              γ pk = γ msg.ratchetKey ∧ n = msg.counter then
            some { peerIk := st.peerIk, myIk := st.myIk, extra := [],
                   ownSalts := if st.sessionInfo s.me = s then own else [],
                   seed? := some seed }
          else none
        | _ => none
  else []

/-- Bob's initial decryption trial dispatching across all `nB` OPKs (`1..=nB`) and all `1 + nB`
Kyber pre-keys (`1` last-resort + `2..=nB+1` one-time). -/
@[expose] def bobTrialsKeygen (ks : KeygenSetup) (tr : ExecTrace) (p : PreKeyFields)
    (x : PreKeyRepKg) (msg : TRSignalMsg) : List TrialCtxKg :=
  let opk? : Option (Option DY.Bytes) :=
    match p.preKeyId with
    | none => some none
    | some id => (bobOpkTerm? ks id).map some
  let pqsk? : Option DY.Bytes :=
    p.kyberPreKeyId.bind (bobPqskTerm? ks)
  match opk?, pqsk? with
  | some opk, some pqsk =>
    let ekBytes := ((p.baseKey.take 33).drop 1).map BitVec.toNat
    let rkBytes := p.inner.senderRatchetKey.bytes.toList.map BitVec.toNat
    if !(decide (DY.X25519.leValue ekBytes < DY.X25519.p25519) &&
          !DY.X25519.isLowOrderKey ekBytes &&
          !DY.Libsignal.PQXDH.x25519LowOrder x.ek &&
          decide (msg.version = messageVersion) &&
          !DY.X25519.isLowOrderKey rkBytes &&
          !DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey &&
          opk.all fun s => !DY.Libsignal.PQXDH.opkUsedB tr ks.bob (DY.DiffieHellman.dhPk s)) then
      []
    else
      let ikA := DY.DiffieHellman.dhPk (randTerm 0 32)
      let ikB := randTerm 5 32
      let ikBPub := DY.DiffieHellman.dhPk ikB
      let spk := randTerm 10 32
      let ss := (errToOption (DY.PQKem.kemDecap pqsk x.ct)).getD
        (DY.PQKem.kemRejKey pqsk x.ct)
      let keys := pqxdhKdf (pqxdhIkm (agree ikA spk) (agree x.ek ikB)
        (agree x.ek spk) (opk.map (agree x.ek ·)) ss)
      let c : RecvChain :=
        { ratchetKey := msg.ratchetKey,
          chainKey := (createChain keys.rk msg.ratchetKey spk).2,
          index := 0, rIdx := 2 }
      let peerIk := serializedIk ikA
      let myIk := serializedIk ikBPub
      match consumeMessageKey c msg.counter with
      | none =>
        [{ peerIk, myIk, extra := [keys.rk, keys.ck, keys.pqr, c.chainKey],
           ownSalts := [], seed? := none }]
      | some (seed, c') =>
        let own := ((DY.Spqr.spqrRecv
          (DY.Spqr.spqrInit keys.pqr DY.Libsignal.TripleRatchet.spqrB2A)
          msg.pqRatchet (preKeySpqrIndex p)).map (·.2)).toList
        [{ peerIk, myIk,
           extra := [keys.rk, keys.ck, keys.pqr, c.chainKey, c'.chainKey] ++
             skippedSeeds c msg.counter,
           ownSalts := own, seed? := some seed }]
  | _, _ => []

@[expose] def trialTermsKg (salts : List DY.Bytes) (msg : TRSignalMsg) (ctx : TrialCtxKg) :
    List DY.Bytes :=
  ctx.extra ++
    match ctx.seed? with
    | none => []
    | some seed =>
      salts.flatMap fun salt =>
        let mk := trMsgKeys salt seed
        [mk.cipherKey, mk.macKey, mk.iv,
          computeMac mk.macKey ctx.peerIk ctx.myIk msg.wire] ++
        (DY.SymEnc.symDec mk.cipherKey mk.iv msg.ciphertext).toList

@[expose] def UnknownSeedMacGuessKg (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (known : DY.Bytes → Prop) (honest : List DY.Bytes) (msg : TRSignalMsg)
    (ctxs : List TrialCtxKg) : Prop :=
  let γ := gamma interp S g
  ∃ ctx ∈ ctxs, ∃ seed, ctx.seed? = some seed ∧ ∃ k ∈ ctx.ownSalts,
    let mk := trMsgKeys k seed
    γ (computeMac mk.macKey ctx.peerIk ctx.myIk msg.wire) = γ msg.mac ∧
    ¬ known seed ∧
    ∀ salt ∈ honest,
      let hmk := trMsgKeys salt seed
      (γ hmk.cipherKey, γ hmk.macKey, γ hmk.iv) ≠
        (γ mk.cipherKey, γ mk.macKey, γ mk.iv)

@[expose] def TruncatedMacSeedCollisionKg (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (honest : List DY.Bytes) (msg : TRSignalMsg)
    (ctxs : List TrialCtxKg) : Prop :=
  let γ := gamma interp S g
  ∃ ctx ∈ ctxs, ∃ seed, ctx.seed? = some seed ∧ ∃ k ∈ ctx.ownSalts,
    let mk := trMsgKeys k seed
    γ (computeMac mk.macKey ctx.peerIk ctx.myIk msg.wire) = γ msg.mac ∧
    ∃ ctx₀ ∈ ctxs, ∃ seed₀, ctx₀.seed? = some seed₀ ∧ γ seed ≠ γ seed₀ ∧
      ((∃ salt₀ ∈ ctx₀.ownSalts ++ honest,
          γ (computeMac (trMsgKeys salt₀ seed₀).macKey ctx₀.peerIk ctx₀.myIk msg.wire) =
            γ msg.mac) ∨
        ∃ peerIk₀ myIk₀ salt₀ w,
          msg.mac = computeMac (trMsgKeys salt₀ seed₀).macKey peerIk₀ myIk₀ w ∧
          γ w = γ msg.wire)

@[expose] def MacTagForgeryOrCollisionKg (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (known : DY.Bytes → Prop) (honest : List DY.Bytes)
    (msg : TRSignalMsg) (ctxs : List TrialCtxKg) : Prop :=
  UnknownSeedMacGuessKg interp S g known honest msg ctxs ∨
    TruncatedMacSeedCollisionKg interp S g honest msg ctxs

@[expose] def RecvCollisionOnKeygen (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) (vis : List VisEntry)
    (salts : List DY.Bytes) (t : DY.Bytes) : Prop :=
  let known := fun u : DY.Bytes => u.AttackerKnows tr
  match parseTrSignalMsg t with
  | none => MemoCollisionOnKeygen interp ks S g known tr vis [t] []
  | some msg =>
    let ctxs := whisperTrialsKeygen interp ks S g tr msg
    MemoCollisionOnKeygen interp ks S g known tr vis
        (t :: ctxs.flatMap (trialTermsKg salts msg)) [] ∨
      MacTagForgeryOrCollisionKg interp S g known salts msg ctxs

@[expose] def storedRatchetKeysKeygen (ks : KeygenSetup) (tr : ExecTrace) (msg : TRSignalMsg) :
    List DY.Bytes :=
  ((availableStatesKeygen ks tr).flatMap fun st => st.toDRState.recv.map (·.ratchetKey)) ++
    (List.range tr.length).filterMap fun i =>
      match tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i with
      | some (.SkippedKeyStored _ pk n _ _ _) =>
        if ((availableStatesKeygen ks tr).any fun st =>
            (DY.Libsignal.TripleRatchet.findRecvChain st.toDRState.recv pk).isSome) ∧
            n = msg.counter then some pk
        else none
      | _ => none

@[expose] def ReselectsToKg (msg msg' : TRSignalMsg) (rk : DY.Bytes) : Prop :=
  msg'.ratchetKey = rk ∧ msg'.version = msg.version ∧ msg'.counter = msg.counter ∧
    msg'.ciphertext = msg.ciphertext ∧ msg'.pqRatchet = msg.pqRatchet

@[expose] def ReselectCollisionOnKeygen (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) (vis : List VisEntry)
    (salts : List DY.Bytes) (t : DY.Bytes) : Prop :=
  let γ := gamma interp S g
  ∃ msg, parseTrSignalMsg t = some msg ∧
    ∃ rk ∈ storedRatchetKeysKeygen ks tr msg, γ rk = γ msg.ratchetKey ∧ rk ≠ msg.ratchetKey ∧
      (∃ t' ∈ recvRepresentationsOnKg interp S g tr (γ t),
        ∃ msg', parseTrSignalMsg t' = some msg' ∧ ReselectsToKg msg msg' rk) ∧
      ∀ t' ∈ recvRepresentationsOnKg interp S g tr (γ t),
        ∀ msg', parseTrSignalMsg t' = some msg' → ReselectsToKg msg msg' rk →
          RecvCollisionOnKeygen interp ks S g tr vis salts t'

/-- Representation-scoped Kyber-1024 correctness failure across all `1 + ks.nB` Bob Kyber keys
(`kpkId = 1` last-resort and `kpkId ∈ 2..=ks.nB+1` one-time). -/
@[expose] def KyberMismatchOnKeygen (interp : ExternInterpretation)
    (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (p : PreKeyFields) (x : PreKeyRepKg) : Prop :=
  ∃ kid pqskTerm seed eTerm ct ss,
    p.kyberPreKeyId = some kid ∧
    bobPqskTerm? ks kid = some pqskTerm ∧
    keygenKyberSeed? ks.coinsB ks.nB kid = some seed ∧
    x.ct = (DY.PQKem.kemEncap (DY.PQKem.kemPk pqskTerm) eTerm).1 ∧
    (gamma interp S g eTerm).length = 32 ∧
    p.kyberCiphertext = some (kyberKey ct) ∧
    (interp kyberEncapsSymbol [(kemKeyGen seed).1, gamma interp S g eTerm]).map
      (fun out => (out.take 1568, out.drop 1568)) = some (ct, ss) ∧
    interp kyberDecapsSymbol [(kemKeyGen seed).2, ct] ≠ some ss

@[expose] def BobSessionStartCollidesOrImplicitRejectsOnKeygen (interp : ExternInterpretation)
    (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (tr : ExecTrace) (vis : List VisEntry) (salts : List DY.Bytes)
    (p : PreKeyFields) (x : PreKeyRepKg) : Prop :=
  let known := fun u : DY.Bytes => u.AttackerKnows tr
  KyberMismatchOnKeygen interp kemKeyGen ks S g p x ∨
    match parseTrSignalMsg x.msg with
    | none => MemoCollisionOnKeygen interp ks S g known tr vis [x.ek, x.ct, x.msg] []
    | some msg =>
      let ctxs := bobTrialsKeygen ks tr p x msg
      MemoCollisionOnKeygen interp ks S g known tr vis
          ([x.ek, x.ct, x.msg] ++ ctxs.flatMap (trialTermsKg salts msg)) [] ∨
        MacTagForgeryOrCollisionKg interp S g known salts msg ctxs

@[expose] def KnownBaseKeyOnKg (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (tr : ExecTrace) (p : PreKeyFields) : Prop :=
  ∃ ek ∈ bobDoneBaseKeysKg tr, p.baseKey.take 33 = ecKey (gamma interp S g ek)

@[expose] def FreshKyberPreKeyOnKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) (p : PreKeyFields) : Prop :=
  match p.kyberPreKeyId with
  | some kid =>
    if kid = 1#32 then
      ∀ ek ∈ bobDoneLrBaseKeysKg tr, p.baseKey.take 33 ≠ ecKey (gamma interp S g ek)
    else
      match bobPqskTerm? ks kid with
      | some pqskTerm => DY.PQKem.kemPk pqskTerm ∉ bobDonePqPksKg tr
      | none => False
  | none => False

end DY.Libsignal.Composed.Refinement.Keygen
