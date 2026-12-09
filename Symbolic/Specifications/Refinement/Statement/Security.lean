/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Refinement.Statement.Collisions

/-!
# Trace Explanation and `CompRefinesCliKeygen` Refinement Statement

**Trusted: definitions used by the statement.** Part 6 of `Symbolic/Specifications/Refinement/Statement.lean`: `MatchesEventsAtKeygen`, `MatchesEventsKeygen`, `ExplainsKeygen`, `CollisionAfterExplainedPrefixKeygen`, and `CompRefinesCliKeygen`.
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

@[expose] def ptEntryAtKg (tr : ExecTrace) : VisEntry :=
  ⟨.pt, [randTerm tr.length 32], .single, none⟩

@[expose] def FitsCmdKg : Step → Cmd → Prop
  | .aliceStart .., .init _ _ => True
  | .messageEncrypt .., .send _ => True
  | .messageEncryptAbort .., .send _ => True
  | .bobStart .., .recv _ => True
  | .messageDecrypt .., .recv _ => True
  | .messageDecryptSkipped .., .recv _ => True
  | _, _ => False

@[expose] def MatchesSetupPeerKg (ks : KeygenSetup) : Step → Prop
  | .aliceStart _ b .. => b = ks.bob
  | .bobStart _ a .. => a = ks.alice
  | _ => True

@[expose] def runWrappedKg (ev : RunEvent) : Bool :=
  match ev.cmd, ev.exit with
  | .send _, some (_, out) => out.head? == some DY.Libsignal.PQXDH.Refinement.wirePrekeyTag
  | .send _, none => false
  | _, _ => ev.input.head? != some wireWhisperTag

@[expose] def inputKindKg (ev : RunEvent) : VisEventKind :=
  match ev.cmd with
  | .send _ => .pt
  | _ => .recv

@[expose] def ReadsFaithfullyKeygen (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) (v : VisEntry) (b : HwBytes) :
    Prop :=
  match v.layout, v.terms, b with
  | .whisper, [t], _ :: body => t ∈ recvRepresentationsOnKg interp S g tr body
  | .preKeyInner _, [t], b =>
    ∀ p, parsePreKeyWire b = some p → t ∈ recvRepresentationsOnKg interp S g tr p.message
  | .preKeyRecv, ek :: ct :: msg :: _, b =>
    ⟨ek, ct, msg⟩ ∈ preKeyRepresentationsOnKeygen interp ks S g tr b
  | _, _, _ => True

/-- Whether Bob's currently active on-disk session (not cleared since the last exit-0 Bob pre-key
`recv`) matches pre-key wire message `p` for session promotion (`session.rs:97-120`: version 4 and
`alice_base_key = p.baseKey.take 33`). -/
@[expose] def ActiveBobBaseKeyMatchesKg (bobBk : Option HwBytes) (p : PreKeyFields) : Prop :=
  bobBk = some (p.baseKey.take 33) ∧ p.version = 4

@[expose] def PathFaithfulAtKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) (bobBk : Option HwBytes)
    (s : Step) (b : HwBytes) : Prop :=
  ∀ p, parsePreKeyWire b = some p →
    let active := ActiveBobBaseKeyMatchesKg bobBk p
    let known := ∃ ek ∈ bobDoneBaseKeysKg tr, ecKey (gamma interp S g ek) = p.baseKey.take 33
    match s with
    | .messageDecrypt .. | .messageDecryptSkipped .. => active ∧ known
    | .bobStart _ _ kh _ _ _ _ =>
      ¬ active ∧ FreshKyberPreKeyOnKg interp ks S g tr p ∧
      (∀ kid pqskTerm, p.kyberPreKeyId = some kid → bobPqskTerm? ks kid = some pqskTerm →
        ((DY.Libsignal.PQXDH.getKey ks.bob kh.pqspk .pqPrekey).run tr).1 = some pqskTerm) ∧
      (∀ id opkTerm, p.preKeyId = some id → bobOpkTerm? ks id = some opkTerm →
        ∃ h, kh.opk = some h ∧
          ((DY.Libsignal.PQXDH.getKey ks.bob h .oneTimePrekey).run tr).1 = some opkTerm)
    | _ => True

@[expose] def DrawsMatchKeygen (interp : ExternInterpretation)
    (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (drs : List VisEntry) (coins : HwBytes) : Prop :=
  ∃ pieces : List HwBytes,
    (∀ p ∈ pieces, p ≠ []) ∧ pieces.flatten <+: coins ∧
    List.Forall₂ (fun p v => BytesMatchEntryKeygen interp kemKeyGen ks S g .rng p v) pieces drs

@[expose] def OutputsMatchKeygen (interp : ExternInterpretation)
    (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ev : RunEvent) (outs : List VisEntry)
    (initIds : Option BundlePreKeyIdsKg := none) : Prop :=
  match ev.exit, ev.cmd with
  | some (0, out), .send _ =>
    ∃ v, outs = [v] ∧ BytesMatchEntryKeygen interp kemKeyGen ks S g .send out v initIds
  | some (0, out), .recv _ =>
    ∃ v, outs = [v] ∧ BytesMatchEntryKeygen interp kemKeyGen ks S g .accept out v
  | _, _ => outs = []

@[expose] def RunMatchesKeygen (interp : ExternInterpretation)
    (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (tr : ExecTrace) (s : Step) (ev : RunEvent) (vis : List VisEntry)
    (initIds : Option BundlePreKeyIdsKg := none) (bobBk : Option HwBytes := none) : Prop :=
  s.cls = .party ∧ s.party? = some ev.party ∧ FitsCmdKg s ev.cmd ∧ MatchesSetupPeerKg ks s ∧
    s.ok tr = true ∧ (∃ out, ev.exit = some (0, out)) ∧
    vis = stepView s tr (runWrappedKg ev) ∧
    ∃ inp drs outs, vis = inp :: (drs ++ outs) ∧
      BytesMatchEntryKeygen interp kemKeyGen ks S g (inputKindKg ev) ev.input inp ∧
      DrawsMatchKeygen interp kemKeyGen ks S g drs ev.coins ∧
      OutputsMatchKeygen interp kemKeyGen ks S g ev outs initIds ∧
      ReadsFaithfullyKeygen interp ks S g tr inp ev.input ∧
      PathFaithfulAtKg interp ks S g tr bobBk s ev.input

@[expose] def RunRejectedKg (ev : RunEvent) : Prop := ∀ out, ev.exit ≠ some (0, out)

@[expose] def IsLeakKg : Step → Prop
  | .compromiseIK .. | .compromiseSPK .. | .compromisePQSPK .. | .compromiseOPK .. => True
  | .exposeKey .. | .exposeSpqr .. | .exposeSkipped .. => True
  | _ => False

@[expose] def invertEntryKg (s : Step) (tr : ExecTrace) (layout : VisByteLayout) :
    List VisEntry :=
  ((DY.Libsignal.Composed.Refinement.lastSent tr (s.next tr)).map fun sk =>
    (⟨.leak, [sk], layout, none⟩ : VisEntry)).toList

@[expose] def EnvMatchesKeygen (interp : ExternInterpretation)
    (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (tr : ExecTrace) (s : Step) (ev : EnvEvent) (vis : List VisEntry) : Prop :=
  match ev with
  | .leak p k =>
    s.cls = .env ∧ IsLeakKg s ∧ (∀ q, s.party? = some q → q = p) ∧
      vis = stepView s tr false ∧
      ∃ v, vis = [v] ∧ BytesMatchEntryKeygen interp kemKeyGen ks S g .leak k v
  | .breakDH => s = .breakDH ∧ vis = []
  | .breakKEM => s = .breakKEM ∧ vis = []
  | .invertDH pk sk =>
    ∃ h, s = .invertDH h ∧ s.ok tr = true ∧
      (tr.getMessageSentAt h).map (gamma interp S g) = some pk ∧
      vis = invertEntryKg s tr .leakRecord ∧
      ∃ v, vis = [v] ∧ BytesMatchEntryKeygen interp kemKeyGen ks S g .leak sk v
  | .invertKEM pk sk =>
    ∃ h, s = .invertKEM h ∧ s.ok tr = true ∧
      (tr.getMessageSentAt h).map (gamma interp S g) = some pk ∧
      vis = invertEntryKg s tr (.leakPq true) ∧
      ∃ v, vis = [v] ∧ BytesMatchEntryKeygen interp kemKeyGen ks S g .leak sk v
  | .registerCorrupt .. => False

@[expose] def nextBundleIdsKg (initIds : Option BundlePreKeyIdsKg) (ev : RunEvent) :
    Option BundlePreKeyIdsKg :=
  match ev.cmd with
  | .init _ _ => some (bundlePreKeyIdsKg ev.input)
  | _ => initIds

/-- Pure transition tracking Bob's active on-disk `current_session.alice_base_key` across
`CliEventKg` events (cleared to `none` on `.clear ks.bob`, set to `some (p.baseKey.take 33)` on
exit-0 Bob pre-key `recv`, unchanged on all other events). -/
@[expose] def nextBobBaseKeyKg (ks : KeygenSetup) (bobBk : Option HwBytes) :
    CliEventKg → Option HwBytes
  | .clear p => if p = ks.bob then none else bobBk
  | .env _ => bobBk
  | .run ev =>
    match ev.exit, ev.cmd with
    | some (0, _), .recv _ =>
      if ev.party = ks.bob then
        match parsePreKeyWire ev.input with
        | some p => some (p.baseKey.take 33)
        | none => bobBk
      else bobBk
    | _, _ => bobBk

/-- Bob's active on-disk `current_session.alice_base_key` after prefix `evs`. -/
@[expose] def activeBobBaseKeyKg (ks : KeygenSetup) (evs : List CliEventKg) : Option HwBytes :=
  evs.foldl (nextBobBaseKeyKg ks) none

inductive MatchesEventsAtKeygen (interp : ExternInterpretation)
    (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) : Option BundlePreKeyIdsKg → Option HwBytes → ExecTrace → List Step →
      List CliEventKg → List VisEntry → Prop
  | nil {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {tr : ExecTrace}
      {ss : List Step} :
      (∀ x ∈ ss, x.cls = .invisible) →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss [] []
  | run1 {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {tr : ExecTrace}
      {pre : List Step} {s : Step} {ss : List Step} {ev : RunEvent}
      {evs : List CliEventKg} {v vs : List VisEntry} :
      (∀ x ∈ pre, x.cls = .invisible) →
      RunMatchesKeygen interp kemKeyGen ks S g (runSteps pre tr) s ev v initIds bobBk →
      MatchesEventsAtKeygen interp kemKeyGen ks S g (nextBundleIdsKg initIds ev)
        (nextBobBaseKeyKg ks bobBk (.run ev)) (s.next (runSteps pre tr)) ss evs vs →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr (pre ++ s :: ss)
        (.run ev :: evs) (v ++ vs)
  | run0 {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {tr : ExecTrace}
      {pre ss : List Step} {ev : RunEvent} {evs : List CliEventKg} {vs : List VisEntry} :
      (∀ x ∈ pre, x.cls = .invisible) →
      RunRejectedKg ev →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk (runSteps pre tr) ss evs vs →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr (pre ++ ss)
        (.run ev :: evs) vs
  | env {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {tr : ExecTrace}
      {pre : List Step} {s : Step} {ss : List Step} {ev : EnvEvent}
      {evs : List CliEventKg} {v vs : List VisEntry} :
      (∀ x ∈ pre, x.cls = .invisible) →
      EnvMatchesKeygen interp kemKeyGen ks S g (runSteps pre tr) s ev v →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk
        (s.next (runSteps pre tr)) ss evs vs →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr (pre ++ s :: ss)
        (.env ev :: evs) (v ++ vs)
  | clear {initIds : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes} {tr : ExecTrace}
      {ss : List Step} {p : Participant} {evs : List CliEventKg} {vs : List VisEntry} :
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds
        (nextBobBaseKeyKg ks bobBk (.clear p)) tr ss evs vs →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss (.clear p :: evs) vs

abbrev MatchesEventsKeygen (interp : ExternInterpretation)
    (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) : ExecTrace → List Step → List CliEventKg → List VisEntry → Prop :=
  MatchesEventsAtKeygen interp kemKeyGen ks S g none none

/-- Whole-trace explanation for directory-opaque `keygen`-bootstrapped runs: requires both
`KeygenPublicMatches` on the `keygen` bootstrap directories and faithful event-by-event alignment
of all post-boot interactive events `evs`. -/
@[expose] def ExplainsKeygen {Rel : Inputs → Option Outcome → Prop}
    (interp : ExternInterpretation) (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup)
    (kb : KeygenBoot Rel ks) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ss : List Step) (vis : List VisEntry) (evs : List CliEventKg) : Prop :=
  KeygenPublicMatches interp ks S kb ∧
  GhostAndSemMatchKeygenSetup interp kemKeyGen ks S g ∧
  GhostWFKeygen ks g vis ∧
  ModelRunWFN ks ss ∧
  MatchesEventsKeygen interp kemKeyGen ks S g (setupTraceN ks) ss evs vis

@[expose] def RecvBodyKg (input b : HwBytes) : Prop :=
  match input with
  | tag :: body =>
    (tag = wireWhisperTag ∧ b = body) ∨ ∃ p, parsePreKeyWire (tag :: body) = some p ∧ b = p.message
  | [] => False

@[expose] def StepReadsCollisionOnKeygen (interp : ExternInterpretation)
    (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (tr : ExecTrace) (vis₁ : List VisEntry) (salts : List DY.Bytes)
    (input : HwBytes) : Step → Prop
  | .messageDecrypt _ _ msgIdx .. | .messageDecryptSkipped _ _ msgIdx .. =>
    ∃ (b : HwBytes) (t : DY.Bytes), RecvBodyKg input b ∧
      tr.getMessageSentAt msgIdx = some t ∧
      RecvCollisionOnKeygen interp ks S g tr vis₁ salts t
  | .bobStart _ _ _ _ mh .. =>
    ∃ (p : PreKeyFields) (ek ct msg : DY.Bytes),
      parsePreKeyWire input = some p ∧
      tr.getMessageSentAt mh.ek = some ek ∧
      tr.getMessageSentAt mh.ct = some ct ∧
      tr.getMessageSentAt mh.msg = some msg ∧
      KyberMismatchOnKeygen interp kemKeyGen ks S g p ⟨ek, ct, msg⟩
  | _ => False

@[expose] def ReadCollisionKeygen (interp : ExternInterpretation)
    (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ss : List Step) (evs : List CliEventKg) : Prop :=
  ∃ (evs₁ : List CliEventKg) (ev : RunEvent) (evs₂ : List CliEventKg) (ss₁ ss₂ : List Step) (m : Step)
    (vis₁ : List VisEntry) (out : HwBytes),
    evs = evs₁ ++ .run ev :: evs₂ ∧ ss = ss₁ ++ m :: ss₂ ∧
    (∃ peer, ev.cmd = .recv peer) ∧ ev.exit = some (0, out) ∧
    MatchesEventsKeygen interp kemKeyGen ks S g (setupTraceN ks) ss₁ evs₁ vis₁ ∧
    StepReadsCollisionOnKeygen interp kemKeyGen ks S g (runTraceN ks ss₁) vis₁
      (honestSaltsOfKeygen ks ss₁) ev.input m

@[expose] def ModelAcceptsTermAfterAttackerSendsKg {Rel : Inputs → Option Outcome → Prop}
    (interp : ExternInterpretation) (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup)
    (kb : KeygenBoot Rel ks) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ss : List Step) (evs₁ : List CliEventKg) (ev : RunEvent) (t : DY.Bytes) : Prop :=
  ∃ (ext : List DY.Bytes) (m : Step) (msgIdx : Nat) (g₁ : Ghost) (vis₁ : List VisEntry),
    (∀ x ∈ ext, x.AttackerKnows (runTraceN ks ss)) ∧
    m.decryptMsgIdx? = some msgIdx ∧
    g₁.addr = g.addr ∧ (∀ i, i < (runTraceN ks ss).length → g₁.σ i = g.σ i) ∧
    (runTraceN ks (ss ++ ext.map .network)).getMessageSentAt msgIdx = some t ∧
    ExplainsKeygen interp kemKeyGen ks kb S g₁ (ss ++ ext.map .network ++ [m]) vis₁
      (evs₁ ++ [.run ev])

@[expose] def RepresentationsCollideOrAcceptedCollideKg {Rel : Inputs → Option Outcome → Prop}
    (interp : ExternInterpretation) (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup)
    (kb : KeygenBoot Rel ks) (S : OpaqueSymbolSemantics) (evs₁ : List CliEventKg) (g' : Ghost)
    (ss' : List Step) (vis' : List VisEntry) (ev : RunEvent) (b : HwBytes) : Prop :=
  let tr := runTraceN ks ss'
  let salts := honestSaltsOfKeygen ks ss'
  let reps := recvRepresentationsOnKg interp S g' tr b
  let accepts := ModelAcceptsTermAfterAttackerSendsKg interp kemKeyGen ks kb S g' ss' evs₁ ev
  (∀ t ∈ reps, RecvCollisionOnKeygen interp ks S g' tr vis' salts t ∨
      ReselectCollisionOnKeygen interp ks S g' tr vis' salts t) ∨
    ((∃ t ∈ reps, accepts t) ∧
      ∀ t ∈ reps, accepts t → RecvCollisionOnKeygen interp ks S g' tr vis' salts t)

@[expose] def SignalMsgAcceptedOnlyViaCollisionKg {Rel : Inputs → Option Outcome → Prop}
    (interp : ExternInterpretation) (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup)
    (kb : KeygenBoot Rel ks) (S : OpaqueSymbolSemantics) (g : Ghost) (ss : List Step)
    (evs₁ : List CliEventKg) (ev : RunEvent) (b : HwBytes) : Prop :=
  (∃ t, t ∈ recvRepresentationsOnKg interp S g (runTraceN ks ss) b) ∧
    ∀ g' ss' vis', ExplainsKeygen interp kemKeyGen ks kb S g' ss' vis' evs₁ →
      ¬ ReadCollisionKeygen interp kemKeyGen ks S g' ss' evs₁ →
      RepresentationsCollideOrAcceptedCollideKg interp kemKeyGen ks kb S evs₁ g' ss' vis' ev b

@[expose] def PreKeyStartCollidesOrRejectsKg {Rel : Inputs → Option Outcome → Prop}
    (interp : ExternInterpretation) (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup)
    (kb : KeygenBoot Rel ks) (S : OpaqueSymbolSemantics) (g : Ghost) (ss : List Step)
    (evs₁ : List CliEventKg) (b : HwBytes) (p : PreKeyFields) : Prop :=
  (∃ x, x ∈ preKeyRepresentationsOnKeygen interp ks S g (runTraceN ks ss) b) ∧
    ∀ g' ss' vis', ExplainsKeygen interp kemKeyGen ks kb S g' ss' vis' evs₁ →
      ¬ ReadCollisionKeygen interp kemKeyGen ks S g' ss' evs₁ →
      ∀ x ∈ preKeyRepresentationsOnKeygen interp ks S g' (runTraceN ks ss') b,
        BobSessionStartCollidesOrImplicitRejectsOnKeygen interp kemKeyGen ks S g'
          (runTraceN ks ss') vis' (honestSaltsOfKeygen ks ss') p x

@[expose] def PrefixExplainingGhostsKg {Rel : Inputs → Option Outcome → Prop}
    (interp : ExternInterpretation) (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup)
    (kb : KeygenBoot Rel ks) (S : OpaqueSymbolSemantics) (g : Ghost) (ss : List Step)
    (evs₁ : List CliEventKg) : Set Ghost :=
  {g' | g'.σ = g.σ ∧ ∃ vis', ExplainsKeygen interp kemKeyGen ks kb S g' ss vis' evs₁}

@[expose] def NextEventCollidesKeygen {Rel : Inputs → Option Outcome → Prop}
    (interp : ExternInterpretation) (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup)
    (kb : KeygenBoot Rel ks) (S : OpaqueSymbolSemantics) (g : Ghost) (ss : List Step)
    (vis : List VisEntry) (evs₁ : List CliEventKg) (ev : RunEvent) : Prop :=
  let tr := runTraceN ks ss
  let bobBk := activeBobBaseKeyKg ks evs₁
  match ev.cmd with
  | .keygen _ _ => False
  | .recv _ =>
    (∃ out, ev.exit = some (0, out)) ∧
    match ev.input with
    | tag :: body =>
      (tag = wireWhisperTag ∧
        SignalMsgAcceptedOnlyViaCollisionKg interp kemKeyGen ks kb S g ss evs₁ ev body) ∨
      (∃ p, parsePreKeyWire (tag :: body) = some p ∧
        ((ActiveBobBaseKeyMatchesKg bobBk p ∧ KnownBaseKeyOnKg interp S g tr p ∧
            p.identityKey.take 33 = ecKey (pubBytes interp (keygenIkSec ks.coinsA)) ∧
            SignalMsgAcceptedOnlyViaCollisionKg interp kemKeyGen ks kb S g ss evs₁ ev p.message) ∨
         (¬ ActiveBobBaseKeyMatchesKg bobBk p ∧ FreshKyberPreKeyOnKg interp ks S g tr p ∧
            PreKeyStartCollidesOrRejectsKg interp kemKeyGen ks kb S g ss evs₁ (tag :: body) p)))
    | [] => False
  | .send _ =>
    let v := ptEntryAtKg tr
    BytesMatchEntryKeygen interp kemKeyGen ks S g .pt ev.input v ∧
      ∀ g' ∈ PrefixExplainingGhostsKg interp kemKeyGen ks kb S g ss evs₁,
        MemoCollisionOnKeygen interp ks S g' (fun u => u.AttackerKnows tr) tr vis v.terms v.terms
  | .init _ _ => False

@[expose] def CollisionAfterExplainedPrefixKeygen {Rel : Inputs → Option Outcome → Prop}
    (interp : ExternInterpretation) (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup)
    (kb : KeygenBoot Rel ks) (S : OpaqueSymbolSemantics) (evs : List CliEventKg) : Prop :=
  ∃ (evs₁ : List CliEventKg) (ev : RunEvent) (evs₂ : List CliEventKg) (g : Ghost) (ss : List Step)
    (vis : List VisEntry),
    evs = evs₁ ++ .run ev :: evs₂ ∧
    ExplainsKeygen interp kemKeyGen ks kb S g ss vis evs₁ ∧
    NextEventCollidesKeygen interp kemKeyGen ks kb S g ss vis evs₁ ev

/-- Machine-independent external crypto contracts for directory-opaque `keygen` statements:
`ExternCryptoLawsHold`, canonical X25519 public keys, and rejection of X25519 torsion shifts. -/
@[expose] def X25519PubCanonicalKg (interp : ExternInterpretation) : Prop :=
  ∀ s : HwBytes,
    DY.X25519.leValue (((interp x25519PublicKeySymbol [s]).getD []).map BitVec.toNat) <
      DY.X25519.p25519

@[expose] def ExternContractsHoldKeygen (interp : ExternInterpretation) : Prop :=
  ExternCryptoLawsHold interp ∧ X25519PubCanonicalKg interp ∧
    X25519TorsionShiftsRejected interp

/-- Generic closed-semantics directory-opaque CLI trace refinement over run relation `R` starting
from `emptyDirs` + `KeygenBoot` + `pinPeerIdentity` (zero existential `SetupSymbolSemantics`!). -/
@[expose] def CompRefinesCliKeygen
    (Agree : ExternInterpretation → Prop)
    (kemKeyGen : HwBytes → HwBytes × HwBytes)
    (semOf : ExternInterpretation → OpaqueSymbolSemantics)
    (R : Inputs → Option Outcome → Prop) : Prop :=
  ∀ interp : ExternInterpretation, ExternContractsHoldKeygen interp → Agree interp →
  ∀ ks : KeygenSetup, KeygenSetupWF ks →
  ∀ kb : KeygenBoot R ks,
    let S := semOf interp
    ∀ evs : List CliEventKg,
      CliTracesKeygen R kemKeyGen ks kb.rawDirB (CliTurnKg.init kb.initDirs) evs →
      InvertsGuardedKeygen interp kemKeyGen ks evs →
        (∃ g ss vis, ExplainsKeygen interp kemKeyGen ks kb S g ss vis evs) ∨
          CollisionAfterExplainedPrefixKeygen interp kemKeyGen ks kb S evs

@[expose] def runFnToRelationKg (run : CliRun) : Inputs → Option Outcome → Prop :=
  fun i o => run i = o

end DY.Libsignal.Composed.Refinement.Keygen
