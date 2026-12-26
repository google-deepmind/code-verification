/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.StatementPqKeygen.CliSteps

/-!
# `keygen`-Backed `KeyInd` Oracle and Freshness Bookkeeping

**Trusted: definitions used by the statement.** Part 3 of `StatementPqKeygen.lean`: guards, freshness bookkeeping, and the `KeyInd` oracle handler backed by `cliRun keygen`.
-/

set_option autoImplicit false

@[expose] public section

open scoped ENNReal
open OracleComp OracleSpec MeasureTheory

namespace CryptoVerification.E2E

open CryptoGames (Party SMSchemeR)
open CryptoGames.CBC (Plain)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (PublicKey SignalMessage)
open CryptoGames.Ratchet (padOrTruncatePlain)
open CryptoGames.SM (ConfigR GameState)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (coinBytes)
open CryptoVerification.LibsignalTripleRatchetRepr (utf8)
open CryptoVerification.SignalSession (
  Address CliRun Cmd Inputs Outcome addressFile baseKeysFile bundleDir coinsFile identityFile
  identityKeyPairFile lastResortKyberPreKeyFile msgTypePreKey msgTypeWhisper oneTimeKyberPreKeyFile
  oneTimePreKeyFile partyDirs publicIdentityKeyFile publicLastResortKyberPreKeyFile
  publicOneTimeKyberPreKeyFile publicOneTimePreKeyFile publicRegistrationIdFile
  publicSignedPreKeyFile registrationIdFile sessionFile signedPreKeyFile
)
open SignalPqxdh.Security.Abstract (SetupFits32)

/-! ## 5. Guards, freshness bookkeeping, and `KeyInd` oracle backed by `cliRun keygen` -/

/-- Whether `bnd.opkB?` matches a mirrored 1-based OPK (`id = o.val + 1`) of `(u, j)`. -/
def keygenBaseOpkOk {S : SignalPqxdh.Setup} (ds : ModelDriverBase S)
    (u : Fin S.N_id) (j : Fin S.N_recv) (bnd : SignalPqxdh.PreKeyBundleInput) : Bool :=
  match bnd.opkB? with
  | none => true
  | some (opkId, opkPk) =>
      ds.opks.any (fun ((u', j', o), pk) =>
        u' == u && j' == j && UInt32.ofNat (o.val + 1) == opkId &&
        o.val + 1 == opkId.toNat && pk == opkPk)

/-- Whether OPK `(u, j, o)` (1-based `opkId = o.val + 1`) is already allocated to a promoted
Double Ratchet instance (`DEV-C20`). -/
def keygenOpkRespPromoted {S : SignalPqxdh.Setup}
    (instMeta : List (ModelDriverInstanceMeta S))
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) : Bool :=
  instMeta.any (fun im =>
    im.respPrin == some u && im.respSpkIdx == some j &&
      match im.instOpkId? with | some opkId => opkId.toNat == o.val + 1 | none => false)

/-- Whether `bnd.opkB?` (if present, 1-based `opkId = o.val + 1`) has not yet been consumed by
either an already-promoted DR instance (`instMeta`) or a prior `acceptOPK` query (`consumedOpks`)
(`DEV-C20`). -/
def keygenOpkAvailable {S : SignalPqxdh.Setup}
    (instMeta : List (ModelDriverInstanceMeta S))
    (consumedOpks : List (Fin S.N_id × Fin S.N_recv × Fin S.N_opk))
    (u : Fin S.N_id) (j : Fin S.N_recv)
    (bnd : SignalPqxdh.PreKeyBundleInput) : Bool :=
  match bnd.opkB? with
  | none => true
  | some (opkId, _) =>
      !instMeta.any (fun im =>
          im.respPrin == some u && im.respSpkIdx == some j && im.instOpkId? == some opkId) &&
      !consumedOpks.any (fun (u', j', o) =>
          u' == u && j' == j && o.val + 1 == opkId.toNat)

/-- Session-promotion guard for `startDR sid` using 1-based `keygen` pre-key IDs
(`spkId = j.val + 1`, `pqspkId = j.val + 1`, `opkId = o.val + 1`). -/
def keygenDrvGuard {S : SignalPqxdh.Setup} {l : Nat}
    (ds : KeygenCliDriverState S l) (sid : SignalPqxdh.SessionId S) :
    Option (SignalPqxdh.HandshakeHdr × SignalPqxdh.PreKeyBundleInput ×
      (Fin S.N_id × Fin S.N_recv)) :=
  if ds.insts.any (fun bi => bi.sid == sid) then none
  else
    match ds.sends.find? (fun (s, _, _) => s == sid) with
    | none => none
    | some (_, bnd, hdr) =>
      if ds.insts.any (fun bi => bi.hdr.ekAPk == hdr.ekAPk) then none
      else
        match ds.bundles.find? (fun ((_, j), (spkB, pqspkB)) =>
            spkB == bnd.spkB && pqspkB == bnd.pqspkB &&
            hdr.spkId == UInt32.ofNat (j.val + 1) &&
            hdr.pqspkId == UInt32.ofNat (j.val + 1)) with
        | none => none
        | some ((u, j), _) =>
          if ds.prins.any (fun (u', pk) => u' == u && pk == bnd.ikB) &&
             keygenBaseOpkOk ds.toModelDriverBase u j bnd &&
             keygenOpkAvailable ds.instMeta ds.consumedOpks u j bnd &&
             (bnd.opkB?.isSome || !ds.corrPrins.contains u) then
            some (hdr, bnd, (u, j))
          else none

/-- Whether the initiator identity key of promoted instance `bi` belongs to a corrupted principal. -/
def keygenInstIkACorrupted {S : SignalPqxdh.Setup} {l : Nat}
    (ds : KeygenCliDriverState S l) (bi : KeygenCliInst S l) : Bool :=
  (match bhDrvSessionInitPrin? bi.sid with | some u => ds.corrPrins.contains u | none => true) ||
  ds.prins.any (fun (u, pk) => pk == bi.hdr.ikAPk && ds.corrPrins.contains u)

/-- Per-instance cleanliness check (`DEV-C17`): requires an initiator principal, uncorrupted `ikA`
at Bob's first accept, and no pre-accept adversarial `revealSpkSk` on `bi.respSlot` (post-accept
SPK reveals do not invalidate an already-accepted session). -/
def keygenDrvInstClean {S : SignalPqxdh.Setup} {l : Nat}
    (ds : KeygenCliDriverState S l) (i : Nat) : Bool :=
  match ds.insts[i]?, ds.instMeta[i]? with
  | some bi, some im =>
      (bhDrvSessionInitPrin? bi.sid).isSome && !im.ikACorrAtAccept &&
        (im.bobAccepted || !ds.revealedSpks.contains bi.respSlot)
  | _, _ => true

/-- Whether some promoted instance with challenge bit `b` recorded `gs.win = true`. -/
def keygenDriverSomeInstanceWon {S : SignalPqxdh.Setup} {l : Nat}
    (ds : KeygenCliDriverState S l) (b : Bool) : Bool :=
  ds.insts.any (fun bi => match bi.gs with | some gs => gs.b == b && gs.win | none => false)

/-- Update `bobAccepted` / `ikACorrAtAccept` on Bob's first accepted message (`DEV-C17`). -/
def keygenMetaAfterSM {S : SignalPqxdh.Setup} {l : Nat} {PQC : Type}
    (ds : KeygenCliDriverState S l) (bi : KeygenCliInst S l) (im : ModelDriverInstanceMeta S)
    (q : (cliGameSmSpec l PQC).Domain) (r : (cliGameSmSpec l PQC).Range q) :
    ModelDriverInstanceMeta S :=
  if !im.bobAccepted && bhIsBobAcceptSMResp q r then
    { im with bobAccepted := true, ikACorrAtAccept := keygenInstIkACorrupted ds bi }
  else im

/-- Record public `KeyInd` responses, corruptions, adversarial SPK reveals, and `acceptOPK`-consumed
OPK slots in `KeygenCliDriverState`. -/
def keygenDrvMirror {S : SignalPqxdh.Setup} {l : Nat}
    (ds : KeygenCliDriverState S l) (q : SignalPqxdh.KeyIndQuery S)
    (r : SignalPqxdh.KeyIndResponse) : KeygenCliDriverState S l :=
  let dsBase := bhBaseMirror ds.toModelDriverBase q r
  let corrPrins' :=
    match q, r with | .corruptIK u, .corrResp _ _ => u :: ds.corrPrins | _, _ => ds.corrPrins
  let revSpks' :=
    match q, r with
    | .revealSpkSk u j, .spkSkResp _ => (u, j) :: ds.revealedSpks
    | _, _ => ds.revealedSpks
  let consumedOpks' :=
    match q, r with
    | .acceptOPK k j o _, .acceptFreshResp => (k, j, o) :: ds.consumedOpks
    | .acceptOPK k j o _, .drKeyResp _ => (k, j, o) :: ds.consumedOpks
    | _, _ => ds.consumedOpks
  { ds with toModelDriverBase := dsBase, corrPrins := corrPrins', revealedSpks := revSpks',
            consumedOpks := consumedOpks' }

/-- Initiator handshake step inside `KeygenCliDrvMT`, mirroring `bhRunInitiate` (`useRo = false`). -/
def cliDrvKeygenInitiateM {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) {l : Nat} (P : SignalPqxdh.Primitives)
    (sid : SignalPqxdh.SessionId S) (u : Fin S.N_id) (bundle : SignalPqxdh.PreKeyBundleInput) :
    KeygenCliDrvMT S l M SignalPqxdh.KeyIndResponse := do
  let st ← StateT.lift get
  if st.sessions.any (fun e => e.sid == sid) then return .noneResp
  let some (_, uEntry) := st.principals.find? (fun (idx, _) => idx == u.val) | return .noneResp
  if !(match SignalPqxdh.findHonestPrincipal P st.principals bundle.ikB with
       | some (_, e) => e.ikAPk == bundle.ikB | none => true) then
    return .noneResp
  if !SignalPqxdh.koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle then
    return .noneResp
  let t_init ← StateT.lift (liftM ($ᵗ List.Vector (BitVec 8) 160))
  let ekASk := tapeEkASk t_init
  let kemCoins := tapeKemCoins t_init
  let sigPkB := SignalPqxdh.resolveSigPk P st.principals bundle.ikB
  if !(P.sigVerify sigPkB (SignalPqxdh.encodeEC bundle.spkB) bundle.spkSig &&
       P.sigVerify sigPkB (SignalPqxdh.encodeKEM bundle.pqspkB) bundle.pqspkSig) then
    return .noneResp
  let some (ss, kemCt) := P.kemEncaps bundle.pqspkB kemCoins | return .noneResp
  let ekAPk := P.x25519Base ekASk
  let dh1 := P.x25519 uEntry.secIKA0 bundle.spkB
  let dh2 := P.x25519 ekASk bundle.ikB
  let dh3 := P.x25519 ekASk bundle.spkB
  let dh4? := bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)
  let secrets := SignalPqxdh.buildSecrets dh1 dh2 dh3 dh4? ss
  let (drKeyReal, roCache') ←
    StateT.lift (liftM (SignalPqxdh.evalHkdfOrRo false P st.roCache secrets))
  let hdr : SignalPqxdh.HandshakeHdr :=
    { ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId,
      opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
  let honestPeer := SignalPqxdh.isHonestUncorruptedPeer P st.principals bundle.ikB
  let (spkHon, opkHon, pqspkHon) :=
    SignalPqxdh.checkBundleProvenance P st.principals st.spkBundles st.opkEntries bundle
  let sessEntry : SignalPqxdh.KeyIndInitiatorEntry S :=
    { sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
      peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB, spkHonest := spkHon,
      opkHonest := opkHon, pqspkHonest := pqspkHon, ekASk := ekASk, fresh := honestPeer.isSome,
      drKeyReal := drKeyReal, drKeyRand := drKeyReal, hdr := hdr, tested := false }
  let drKeyRand ← match SignalPqxdh.keyIndPartnerRandKey? P st.respSessions sessEntry with
    | some dk => pure dk
    | none => StateT.lift (liftM SignalPqxdh.sampleDRKey96)
  let entry := { sessEntry with drKeyRand := drKeyRand }
  StateT.lift (set { st with sessions := entry :: st.sessions, roCache := roCache' })
  modify fun ds => { ds with initTapes := (sid, u, bundle, t_init) :: ds.initTapes }
  match SignalPqxdh.findHonestPrincipal P st.principals bundle.ikB with
  | some _ => return .hdrResp hdr
  | none => return .initUnfreshResp drKeyReal hdr

/-- Responder `acceptOPK` step with 1-based `keygen` pre-key IDs (`j.val + 1`, `o.val + 1`). -/
def cliDrvKeygenAcceptOpkM {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) {l : Nat} (P : SignalPqxdh.Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (hdr : SignalPqxdh.HandshakeHdr) :
    KeygenCliDrvMT S l M SignalPqxdh.KeyIndResponse := do
  let st ← StateT.lift get
  if !(hdr.spkId == UInt32.ofNat (j.val + 1) &&
       hdr.pqspkId == UInt32.ofNat (j.val + 1) &&
       hdr.opkId? == some (UInt32.ofNat (o.val + 1)) &&
       hdr.ikAPk.length == 32 &&
       hdr.ekAPk.length == 32) then
    return .noneResp
  if st.usedRecvOPK.contains (k.val, j.val, o.val) then return .noneResp
  if !SignalPqxdh.koskSenderOk P st.principals st.advKeys hdr.ikAPk then return .noneResp
  let some (_, kEntry) := st.principals.find? (fun (idx, _) => idx == k.val) | return .noneResp
  let some (_, bEntry) := st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
    | return .noneResp
  let some (_, oEntry) := st.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val))
    | return .noneResp
  if oEntry.consumed then return .noneResp
  let (replayOk, usedTriples') :=
    SignalPqxdh.checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId
      hdr.ekAPk
  let accInp : SignalPqxdh.AcceptKeysInput :=
    { ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk, spkBSk := bEntry.spkSk,
      spkBPk := bEntry.spkPk, opkBSk? := some oEntry.opkSk, pqspkBSk := bEntry.pqspkSk,
      pqspkBPk := bEntry.pqspkPk, trustedPeer := true, replayOk := replayOk, hdr := hdr }
  let some _ := SignalPqxdh.Model.acceptKeys P accInp | return .noneResp
  let some ss := P.kemDecaps bEntry.pqspkSk hdr.kemCt | return .noneResp
  let dh1 := P.x25519 bEntry.spkSk hdr.ikAPk
  let dh2 := P.x25519 kEntry.secIKA0 hdr.ekAPk
  let dh3 := P.x25519 bEntry.spkSk hdr.ekAPk
  let dh4 := P.x25519 oEntry.opkSk hdr.ekAPk
  let secrets := SignalPqxdh.buildSecrets dh1 dh2 dh3 (some dh4) ss
  let (drKey, roCache') ←
    StateT.lift (liftM (SignalPqxdh.evalHkdfOrRo false P st.roCache secrets))
  let opkEntries' := st.opkEntries.map (fun (idx, e) =>
    if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
  StateT.lift (set { st with
    opkEntries := opkEntries'
    usedRecvOPK := (k.val, j.val, o.val) :: st.usedRecvOPK
    seenKyberBaseKeys := usedTriples'
    roCache := roCache' })
  let senderHonest := (SignalPqxdh.findHonestPrincipal P st.principals hdr.ikAPk).isSome
  StateT.lift (liftStateT (SignalPqxdh.recordKeyIndResp S P
    { sid := .recvOPK k j o, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
      opkPk? := some oEntry.opkPk, pqspkPk := bEntry.pqspkPk, hdr := hdr,
      senderHonest := senderHonest, drKeyReal := drKey, drKeyRand := drKey }))
  match SignalPqxdh.findHonestPrincipal P st.principals hdr.ikAPk with
  | some _ => return .acceptFreshResp
  | none => return .drKeyResp drKey

/-- Responder `acceptNoOPK` step with 1-based `keygen` pre-key IDs (`j.val + 1`). -/
def cliDrvKeygenAcceptNoOpkM {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) {l : Nat} (P : SignalPqxdh.Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (rIdx : Fin S.N_no_opk) (hdr : SignalPqxdh.HandshakeHdr) :
    KeygenCliDrvMT S l M SignalPqxdh.KeyIndResponse := do
  let st ← StateT.lift get
  if !(hdr.spkId == UInt32.ofNat (j.val + 1) &&
       hdr.pqspkId == UInt32.ofNat (j.val + 1) &&
       hdr.opkId? == none &&
       hdr.ikAPk.length == 32 &&
       hdr.ekAPk.length == 32) then
    return .noneResp
  if st.usedRecvNoOPK.contains (k.val, j.val, rIdx.val) then return .noneResp
  if !SignalPqxdh.koskSenderOk P st.principals st.advKeys hdr.ikAPk then return .noneResp
  let some (_, kEntry) := st.principals.find? (fun (idx, _) => idx == k.val) | return .noneResp
  let some (_, bEntry) := st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
    | return .noneResp
  let (replayOk, usedTriples') :=
    SignalPqxdh.checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId
      hdr.ekAPk
  let accInp : SignalPqxdh.AcceptKeysInput :=
    { ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk, spkBSk := bEntry.spkSk,
      spkBPk := bEntry.spkPk, opkBSk? := none, pqspkBSk := bEntry.pqspkSk,
      pqspkBPk := bEntry.pqspkPk, trustedPeer := true, replayOk := replayOk, hdr := hdr }
  let some _ := SignalPqxdh.Model.acceptKeys P accInp | return .noneResp
  let some ss := P.kemDecaps bEntry.pqspkSk hdr.kemCt | return .noneResp
  let dh1 := P.x25519 bEntry.spkSk hdr.ikAPk
  let dh2 := P.x25519 kEntry.secIKA0 hdr.ekAPk
  let dh3 := P.x25519 bEntry.spkSk hdr.ekAPk
  let secrets := SignalPqxdh.buildSecrets dh1 dh2 dh3 none ss
  let (drKey, roCache') ←
    StateT.lift (liftM (SignalPqxdh.evalHkdfOrRo false P st.roCache secrets))
  StateT.lift (set { st with
    usedRecvNoOPK := (k.val, j.val, rIdx.val) :: st.usedRecvNoOPK
    seenKyberBaseKeys := usedTriples'
    roCache := roCache' })
  let senderHonest := (SignalPqxdh.findHonestPrincipal P st.principals hdr.ikAPk).isSome
  StateT.lift (liftStateT (SignalPqxdh.recordKeyIndResp S P
    { sid := .recvNoOPK k j rIdx, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
      opkPk? := none, pqspkPk := bEntry.pqspkPk, hdr := hdr,
      senderHonest := senderHonest, drKeyReal := drKey, drKeyRand := drKey }))
  match SignalPqxdh.findHonestPrincipal P st.principals hdr.ikAPk with
  | some _ => return .acceptFreshResp
  | none => return .drKeyResp drKey

/-- `KeyInd` oracle handler backed by `cliRun keygen` on `.initPrin u`:
* `.initPrin u` draws `452 + 352 * S.N_opk` uniform coin bytes and executes `runM` on
  `Cmd.keygen (keygenPartyAddress .B) S.N_opk` from empty directories (`partyDirs`), caching `dir_u`.
* `.genSPK u j` and `.genOPK u j o` reveal the pre-keys already generated by `keygen` from `dir_u`
  (leaving `public/one-time-kyber-pre-keys/*` unexposed).
* `.corruptIK u` and `.revealSpkSk u j` leak the clamped 32-byte private scalars persisted on disk. -/
def cliDrvKeygenKiM {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) (l : Nat) (P : SignalPqxdh.Primitives)
    (runM : Inputs → M (Option Outcome)) :
    QueryImpl (SignalPqxdh.keyIndSpec S) (KeygenCliDrvMT S l M) := QueryImpl.mk fun q =>
  match q with
  | .testSession _ | .revealDhSecrets => return .noneResp
  | .initPrin u => do
      let st ← StateT.lift get
      if st.principals.any (fun (idx, _) => idx == u.val) then return .noneResp
      let tape ← StateT.lift (liftM ($ᵗ List.Vector (BitVec 8) (cliKeygenTapeLen S.N_opk)))
      let out ← StateT.lift (StateT.lift (runM (cliKeygenInputs (keygenPartyAddress .B) S.N_opk tape)))
      match out with
      | some (.exited 0 _ fs) =>
          let dir_u := cliKeygenReadBack (cliKeygenAllPaths S.N_opk) fs
          let some ikPk := keygenPubIdentityKey? dir_u | return .noneResp
          let some regId := keygenPubRegId? dir_u | return .noneResp
          let some ikSk := keygenPrivIdentitySk? dir_u | return .noneResp
          let entry : SignalPqxdh.PrincipalEntry :=
            { secIKA0 := ikSk, ikAPk := ikPk, secIKAsign := ikSk, ikSignPk := ikPk,
              corrupted := false }
          StateT.lift (set { st with principals := (u.val, entry) :: st.principals })
          modify fun ds =>
            { keygenDrvMirror ds (.initPrin u) (.initPrinResp ikPk ikPk) with
              prinDirs := (u, dir_u) :: ds.prinDirs
              prinRegIds := (u, regId) :: ds.prinRegIds }
          return .initPrinResp ikPk ikPk
      | _ => return .noneResp
  | .genSPK u j => do
      let st ← StateT.lift get
      if st.spkBundles.any (fun (k, _) => k == (u.val, j.val)) then return .noneResp
      let some (_, uEntry) := st.principals.find? (fun (idx, _) => idx == u.val) | return .noneResp
      let ds ← get
      let some (_, dir_u) := ds.prinDirs.find? (fun (u', _) => u' == u) | return .noneResp
      let some (spkId, spkPk, spkSig) := keygenPubSignedPreKey? dir_u | return .noneResp
      let some (pqspkId, pqspkPk, pqspkSig) := keygenPubLastResortKyber? dir_u | return .noneResp
      let some spkSk := keygenPrivSignedPreKeySk? dir_u | return .noneResp
      let some pqspkSk := keygenPrivLastResortKyberSk? dir_u | return .noneResp
      let bEntry : SignalPqxdh.SpkBundleEntry :=
        { spkSk := spkSk, spkPk := spkPk, spkSig := spkSig,
          pqspkSk := pqspkSk, pqspkPk := pqspkPk, pqspkSig := pqspkSig }
      StateT.lift (set { st with spkBundles := ((u.val, j.val), bEntry) :: st.spkBundles })
      let bnd : SignalPqxdh.PreKeyBundleInput :=
        { ikB := uEntry.ikAPk, spkId := spkId, spkB := spkPk, spkSig := spkSig,
          opkB? := none, pqspkId := pqspkId, pqspkB := pqspkPk, pqspkSig := pqspkSig }
      let r := SignalPqxdh.KeyIndResponse.bundleResp bnd
      modify (fun ds => keygenDrvMirror ds (.genSPK u j) r)
      return r
  | .genOPK u j o => do
      let st ← StateT.lift get
      if st.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) then return .noneResp
      let ds ← get
      let some (_, dir_u) := ds.prinDirs.find? (fun (u', _) => u' == u) | return .noneResp
      let some (_, opkPk) := keygenPubOneTimePreKey? dir_u (o.val + 1) | return .noneResp
      let some opkSk := keygenPrivOneTimePreKeySk? dir_u (o.val + 1) | return .noneResp
      let oEntry : SignalPqxdh.OpkEntry := { opkSk := opkSk, opkPk := opkPk, consumed := false }
      StateT.lift (set { st with opkEntries := ((u.val, j.val, o.val), oEntry) :: st.opkEntries })
      let r := SignalPqxdh.KeyIndResponse.pkResp opkPk
      modify (fun ds => keygenDrvMirror ds (.genOPK u j o) r)
      return r
  | .initiateOPK u i bnd => do
      let ds ← get
      if bnd.opkB?.isNone || !bhDrvInitiateIkOk P ds.toModelDriverBase bnd then return .noneResp
      let r ← cliDrvKeygenInitiateM S P (.sendOPK u i) u bnd
      modify (fun ds => keygenDrvMirror ds (.initiateOPK u i bnd) r)
      return r
  | .initiateNoOPK u i bnd => do
      let ds ← get
      if bnd.opkB?.isSome || !bhDrvInitiateIkOk P ds.toModelDriverBase bnd then return .noneResp
      let r ← cliDrvKeygenInitiateM S P (.sendNoOPK u i) u bnd
      modify (fun ds => keygenDrvMirror ds (.initiateNoOPK u i bnd) r)
      return r
  | .acceptOPK k j o hdr => do
      let ds ← get
      if !bhDrvAcceptIkOk ds.toModelDriverBase hdr || keygenOpkRespPromoted ds.instMeta k j o then
        return .noneResp
      let r ← cliDrvKeygenAcceptOpkM S P k j o hdr
      modify (fun ds => keygenDrvMirror ds (.acceptOPK k j o hdr) r)
      return r
  | .acceptNoOPK k j rIdx hdr => do
      let ds ← get
      if !bhDrvAcceptIkOk ds.toModelDriverBase hdr then return .noneResp
      let r ← cliDrvKeygenAcceptNoOpkM S P k j rIdx hdr
      modify (fun ds => keygenDrvMirror ds (.acceptNoOPK k j rIdx hdr) r)
      return r
  | .roQuery secrets => do
      let st ← StateT.lift get
      let (dk, roCache') ←
        StateT.lift (liftM (SignalPqxdh.evalHkdfOrRo false P st.roCache secrets))
      StateT.lift (set { st with roCache := roCache' })
      return .drKeyResp dk
  | .corruptIK u => do
      let ds ← get
      if bhNoOpkRespPromoted ds.instMeta u then return .noneResp
      let r ← StateT.lift (liftStateT (SignalPqxdh.pqxdhKeyIndImpl false S P (.corruptIK u)))
      modify (fun ds => keygenDrvMirror ds (.corruptIK u) r)
      return r
  | q => do
      let r ← StateT.lift (liftStateT (SignalPqxdh.pqxdhKeyIndImpl false S P q))
      modify (fun ds => keygenDrvMirror ds q r)
      return r

end CryptoVerification.E2E
