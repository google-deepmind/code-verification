/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.BinaryHarnessNative.WireRouting

/-!
# Composed CLI Game Oracle Signatures and Model Driver (DSL-Free)

**Trusted in part.** See `Computational/docs/TRUSTED_BASE.md`. Part 2 of `BinaryHarnessNative.lean`: composed game oracle signatures (`bhGameSpec`, `cliGameDrSpec`, `cliGameSmSpec`), driver state (`BHE2EDrvState`), and `KeyInd` handler (`bhDrvKeyInd`).
-/

@[expose] public section

set_option autoImplicit false
open OracleComp OracleSpec MeasureTheory ENNReal

namespace CryptoVerification.E2E

open CryptoGames CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  CryptoGames.LibsignalSessionApi HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme
  MACScheme WireAEAD FSAEAD CryptoGames.Ratchet.LibsignalSim CryptoGames.FSAEAD.Thm5
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.LibsignalSpqrV1
open CryptoVerification.SignalSession (stdinCapBytes)

/-! ## Oracle signatures, driver state, and `KeyInd` handler -/

/-- Session-promotion control query `startDR sid` (`DEV-C9`). -/
inductive BHDRCtlQuery (S : SignalPqxdh.Setup) where
  | startDR (sid : SignalPqxdh.SessionId S)
  deriving DecidableEq, Repr

/-- Control oracle returning the new instance index on promotion, or `none` if refused. -/
@[reducible] def bhDrCtlSpec (S : SignalPqxdh.Setup) : OracleSpec (BHDRCtlQuery S) :=
  fun _ => Option ℕ

/-- Single-instance secure-messaging oracle signature over wire-byte party state `BinState`. -/
abbrev cliGameSmSpec (ℓ : ℕ) (PQC : Type) := SM.spec BinState (Plain ℓ) PQC Bytes

/-- Indexed multi-instance secure-messaging oracle signature over wire-byte party state `BinState`. -/
@[reducible] def cliGameDrSpec (ℓ : ℕ) (PQC : Type) :
    OracleSpec (ℕ × (cliGameSmSpec ℓ PQC).Domain) :=
  fun x => (cliGameSmSpec ℓ PQC).Range x.2

/-- Full oracle interface of the composed adversary: coins, `KeyInd`, `startDR`, and indexed SM
oracles. -/
abbrev cliGameSpec (S : SignalPqxdh.Setup) (ℓ : ℕ) (PQC : Type) :=
  unifSpec + SignalPqxdh.keyIndSpec S + bhDrCtlSpec S + cliGameDrSpec ℓ PQC

/-- Adversary in the composed PQXDH + Double Ratchet game. -/
structure CliGameAdversary (S : SignalPqxdh.Setup) (ℓ : ℕ) (PQC : Type) where
  run : OracleComp (cliGameSpec S ℓ PQC) Bool

/-- Default `none` response for a missing or unclean SM instance. -/
def bhSmDefaultWithSpqr {ℓ : ℕ} {PQC : Type} :
    (x : (cliGameSmSpec ℓ PQC).Domain) → (cliGameSmSpec ℓ PQC).Range x
  | .inl (.inl (.inl (.inl _))) | .inl (.inl (.inl (.inr _))) | .inl (.inl (.inr _))
  | .inl (.inr _) | .inr _ => none

/-- Trivial SM query handler returning `bhSmDefaultWithSpqr` (`none`) for every query. -/
def bhNoExtWithSpqr {ℓ : ℕ} {PQC : Type} {M : Type → Type} [Monad M] :
    QueryImpl (cliGameSmSpec ℓ PQC) M := QueryImpl.mk fun q => pure (bhSmDefaultWithSpqr q)

/-- Packs a 32-byte `SignalPqxdh.Bytes` key into a 256-bit word via `HKDF.bytesToKey32`. -/
def bhBytesWord (bs : SignalPqxdh.Bytes) : BitVec 256 := HKDF.bytesToKey32 (ofU8 bs)

/-- Pack a 96-byte PQXDH `DRKey` and Alice's 32-byte ratchet seed into a `SampledSessionKey`. -/
def bhKeySOf (dk : SignalPqxdh.DRKey) (aliceCoins : BitVec 256) : SampledSessionKey :=
  ((bhBytesWord dk.rootKey, bhBytesWord dk.chainKey), (aliceCoins, bhBytesWord dk.pqrKey))

/-- Returns the initiator principal index `some u` for initiator session IDs (`none` for responder IDs). -/
def bhDrvSessionInitPrin? {S : SignalPqxdh.Setup} : SignalPqxdh.SessionId S → Option (Fin S.N_id)
  | .sendOPK u _ | .sendNoOPK u _ => some u
  | _ => none

/-- Registration ID `BitVec.ofNat 32 u.val` of an initiator session (`0#32` for responder IDs). -/
def bhInitRegId {S : SignalPqxdh.Setup} (sid : SignalPqxdh.SessionId S) : BitVec 32 :=
  match bhDrvSessionInitPrin? sid with | some u => BitVec.ofNat 32 u.val | none => 0#32

/-- Per-instance freshness and responder-slot metadata.

**DEV-C17 (formalization): initiator-identity freshness at Bob's first accept, and no pre-accept
adversary `revealSpkSk`.** In `KeyInd`, initiator freshness (`isKeyIndInitStillFresh`) inspects
only the responder's keys, whereas Bob's handshake binds `ikA` only via `DH(spkB_sk, ikA)`.
Corrupting `ikA` or revealing `spkB_sk` before Bob's first accept would let an adversary forge a
pre-key message under `ikA` while Alice's session remains `KeyInd`-fresh (`DEV-PQ24`). Each
promoted instance records whether Bob has accepted (`bobAccepted`), whether `ikA` was corrupted at
that first accept (`ikACorrAtAccept`), and its responder slot `(respPrin, respSpkIdx)`, while
`revealedSpks` logs adversarial `revealSpkSk` queries (excluding the driver's own reveal at
`startDR`, `DEV-C10`). Before Bob's first accept (`!im.bobAccepted`), revealing the instance's
responder SPK slot invalidates the instance (`bhDrvInstClean` / `bhE2EDrvInstClean` returns
`false`), preventing Bob from ever accepting; once Bob has accepted (`im.bobAccepted = true`,
with `!im.ikACorrAtAccept`), a subsequent `revealSpkSk` does not kill the session. Once
`bhDrvInstClean` (or `bhE2EDrvInstClean`) fails for instance `i`, SM queries on `i` return `none`
without affecting other instances. Effect: restricts the adversary. -/
structure ModelDriverInstanceMeta (S : SignalPqxdh.Setup) where
  bobAccepted : Bool := false
  ikACorrAtAccept : Bool := false
  respPrin : Option (Fin S.N_id) := none
  respSpkIdx : Option (Fin S.N_recv) := none
  instOpkId? : Option UInt32 := none
  deriving DecidableEq, Repr

/-- Per-instance keys, initial `BinState`s, and optional SM game state in `ModelDriverState`. -/
structure ModelDriverInstance (S : SignalPqxdh.Setup) (ℓ : ℕ) where
  sid : SignalPqxdh.SessionId S
  hdr : SignalPqxdh.HandshakeHdr
  idBBytes : SignalPqxdh.Bytes
  respSlot : Fin S.N_id × Fin S.N_recv
  meA : LocalIdentity
  meB : LocalIdentity
  keysB : ResponderPreKeySecrets
  stA0 : BinState
  stB0 : BinState
  gs : Option (SM.GameState BinState (Plain ℓ) Bytes)

/-- Mirrored public `KeyInd` transcript (`prins`, `bundles`, `opks`, `sends`). -/
structure ModelDriverBase (S : SignalPqxdh.Setup) where
  prins : List (Fin S.N_id × SignalPqxdh.Bytes) := []
  bundles : List ((Fin S.N_id × Fin S.N_recv) × (SignalPqxdh.Bytes × SignalPqxdh.Bytes)) := []
  opks : List ((Fin S.N_id × Fin S.N_recv × Fin S.N_opk) × SignalPqxdh.Bytes) := []
  sends : List (SignalPqxdh.SessionId S × SignalPqxdh.PreKeyBundleInput ×
    SignalPqxdh.HandshakeHdr) := []

/-- Driver state of the wire-byte composed game, extending `ModelDriverBase` with promoted
instances, initiator tapes, corrupted principals, adversarially revealed SPK slots, and
`acceptOPK`-consumed OPK slots. -/
structure ModelDriverState (S : SignalPqxdh.Setup) (ℓ : ℕ) extends ModelDriverBase S where
  bhInsts : List (ModelDriverInstance S ℓ) := []
  instMeta : List (ModelDriverInstanceMeta S) := []
  initTapes : List (SignalPqxdh.SessionId S × Fin S.N_id × SignalPqxdh.PreKeyBundleInput ×
    List.Vector (BitVec 8) 160) := []
  corrPrins : List (Fin S.N_id) := []
  revealedSpks : List (Fin S.N_id × Fin S.N_recv) := []
  consumedOpks : List (Fin S.N_id × Fin S.N_recv × Fin S.N_opk) := []

/-- Byte-exact `ikA` pin on responder accepts.

**DEV-C15 (formalization): byte-exact identity pins on `KeyInd` handshake queries, and no
`revealDhSecrets`.** `KeyInd` matches identity keys modulo the cofactor projection `P.pow8`, so an
8-torsion twin `ikA + T` of a mirrored honest principal's key passes `acceptOPK` / `acceptNoOPK`
and consumes the responder's pre-key slot and Kyber replay tuple. The driver forwards a responder
accept only if `hdr.ikAPk` is byte-equal to a mirrored principal key (`bhDrvAcceptIkOk`), and an
`initiateOPK` / `initiateNoOPK` only if no mirrored principal key is a distinct `pow8`-twin of
`bnd.ikB` (`bhDrvInitiateIkOk`); the signed pre-key is checked byte-for-byte at `startDR`
(`DEV-C9`). `bhDrvKiQueryOk` also refuses `revealDhSecrets` (`DEV-PQ19`, `DEV-PQ23`) and
`testSession` (`DEV-C12`). Effect: restricts the adversary. -/
def bhDrvAcceptIkOk {S : SignalPqxdh.Setup} (ds : ModelDriverBase S)
    (hdr : SignalPqxdh.HandshakeHdr) : Bool :=
  ds.prins.any (fun e => e.2 == hdr.ikAPk)

/-- Reject bundles whose `ikB` is a distinct `pow8`-twin of a mirrored honest principal key
(`DEV-C19`). -/
def bhDrvInitiateIkOk {S : SignalPqxdh.Setup} (P : SignalPqxdh.Primitives) (ds : ModelDriverBase S)
    (bnd : SignalPqxdh.PreKeyBundleInput) : Bool :=
  !ds.prins.any (fun (_, pk) => P.pow8 pk == P.pow8 bnd.ikB && pk != bnd.ikB)

/-- Admissibility filter on `KeyIndQuery` in the composed game (`DEV-C12`, `DEV-C15`, `DEV-C19`). -/
def bhDrvKiQueryOk {S : SignalPqxdh.Setup} (P : SignalPqxdh.Primitives) (ds : ModelDriverBase S) :
    SignalPqxdh.KeyIndQuery S → Bool
  | .testSession _ | .revealDhSecrets => false
  | .initiateOPK _ _ bnd => bnd.opkB?.isSome && bhDrvInitiateIkOk P ds bnd
  | .initiateNoOPK _ _ bnd => bnd.opkB?.isNone && bhDrvInitiateIkOk P ds bnd
  | .acceptOPK _ _ _ hdr | .acceptNoOPK _ _ _ hdr => bhDrvAcceptIkOk ds hdr
  | _ => true

/-- Whether `u` is the responder of a promoted no-OPK instance (`respPrin = some u` and
`instOpkId? = none`). Because `startDR` reveals the responder's signed pre-key (`DEV-C10`), a
subsequent `corruptIK u` on a no-OPK session would violate `isKeyIndInitStillFresh` and void the
entire run via `allTestedSessionsFresh`; the composed drivers therefore refuse `corruptIK u` once
this holds, complementing the `!corrPrins.contains u` check in `bhDrvGuard`. -/
def bhNoOpkRespPromoted {S : SignalPqxdh.Setup} (instMeta : List (ModelDriverInstanceMeta S))
    (u : Fin S.N_id) : Bool :=
  instMeta.any (fun im => im.respPrin == some u && im.instOpkId?.isNone)

/-- Whether OPK `(u, j, o)` has already been allocated to a promoted Double Ratchet instance
(`respPrin = some u`, `respSpkIdx = some j`, `instOpkId? = some opkId` with
`opkId.toNat == o.val`). Refused on subsequent `acceptOPK` queries so an OPK cannot be reused
between a promoted DR instance and `acceptOPK` (`DEV-C20`). -/
def bhOpkRespPromoted {S : SignalPqxdh.Setup} (instMeta : List (ModelDriverInstanceMeta S))
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) : Bool :=
  instMeta.any (fun im =>
    im.respPrin == some u && im.respSpkIdx == some j &&
      match im.instOpkId? with | some opkId => opkId.toNat == o.val | none => false)

/-- Whether `KeyInd` query `kq` is refused because of an already-promoted DR instance in
`instMeta`: refuses `corruptIK u` when `u` responds to a promoted no-OPK instance
(`bhNoOpkRespPromoted`), and refuses `acceptOPK u j o _` when `(u, j, o)` is already allocated to
a promoted instance (`bhOpkRespPromoted`). -/
def bhKiRefusedByInstMeta {S : SignalPqxdh.Setup} (instMeta : List (ModelDriverInstanceMeta S)) :
    SignalPqxdh.KeyIndQuery S → Bool
  | .corruptIK u => bhNoOpkRespPromoted instMeta u
  | .acceptOPK u j o _ => bhOpkRespPromoted instMeta u j o
  | _ => false

/-- Whether `bnd.opkB?` (if present) has not yet been consumed by either an already-promoted DR
instance (`instMeta`) or a prior `acceptOPK` query (`consumedOpks`) (`DEV-C20`). -/
def bhOpkAvailable {S : SignalPqxdh.Setup} (instMeta : List (ModelDriverInstanceMeta S))
    (consumedOpks : List (Fin S.N_id × Fin S.N_recv × Fin S.N_opk))
    (u : Fin S.N_id) (j : Fin S.N_recv)
    (bnd : SignalPqxdh.PreKeyBundleInput) : Bool :=
  match bnd.opkB? with
  | none => true
  | some (opkId, _) =>
    !instMeta.any (fun im =>
        im.respPrin == some u && im.respSpkIdx == some j && im.instOpkId? == some opkId) &&
    !consumedOpks.any (fun (u', j', o) =>
        u' == u && j' == j && o.val == opkId.toNat)

/-- Whether the initiator identity key `ikA` of `bi` belongs to a corrupted principal
(`DEV-C17`). -/
def bhInstIkACorrupted {S : SignalPqxdh.Setup} {ℓ : ℕ} (ds : ModelDriverState S ℓ)
    (bi : ModelDriverInstance S ℓ) : Bool :=
  (match bhDrvSessionInitPrin? bi.sid with | some u => ds.corrPrins.contains u | none => true) ||
  ds.prins.any (fun (u, pk) => pk == bi.hdr.ikAPk && ds.corrPrins.contains u)

/-- Per-instance cleanliness check on `ModelDriverState` (`DEV-C17`): requires an initiator
principal, uncorrupted `ikA` at Bob's first accept, and no pre-accept adversarial `revealSpkSk` on
`bi.respSlot` (post-accept SPK reveals do not invalidate an already-accepted session). -/
def bhDrvInstClean {S : SignalPqxdh.Setup} {ℓ : ℕ} (ds : ModelDriverState S ℓ) (i : ℕ) : Bool :=
  match ds.bhInsts[i]?, ds.instMeta[i]? with
  | some bi, some im =>
    (bhDrvSessionInitPrin? bi.sid).isSome && !im.ikACorrAtAccept &&
      (im.bobAccepted || !ds.revealedSpks.contains bi.respSlot)
  | _, _ => true

/-- End-of-game freshness predicate requiring every tested initiator and responder session in `st`
to remain fresh (`DEV-C10`). -/
def allTestedSessionsFresh {S : SignalPqxdh.Setup} (P : SignalPqxdh.Primitives)
    (st : SignalPqxdh.KeyIndState S) : Bool :=
  st.sessions.all (fun s =>
      !s.tested ||
        SignalPqxdh.isKeyIndInitStillFresh P true st.principals st.spkBundles st.respSessions s) &&
    st.respSessions.all (fun r =>
      !r.tested ||
        SignalPqxdh.isKeyIndRespStillFresh P true st.principals st.spkBundles st.sessions r)

/-- Whether some promoted instance in `ds` with challenge bit `b` has `gs.win = true`. -/
def driverSomeInstanceWon {S : SignalPqxdh.Setup} {ℓ : ℕ} (ds : ModelDriverState S ℓ) (b : Bool) : Bool :=
  ds.bhInsts.any (fun bi => match bi.gs with | some gs => gs.b == b && gs.win | none => false)

/-- Record public keys, bundles, OPKs, and initiator headers from a `KeyInd` step in
`ModelDriverBase`. -/
def bhBaseMirror {S : SignalPqxdh.Setup} (ds : ModelDriverBase S)
    (q : SignalPqxdh.KeyIndQuery S) (r : SignalPqxdh.KeyIndResponse) : ModelDriverBase S :=
  match q, r with
  | .initPrin u, .initPrinResp ikPk _ => { ds with prins := (u, ikPk) :: ds.prins }
  | .genSPK u j, .bundleResp bnd =>
    { ds with bundles := ((u, j), (bnd.spkB, bnd.pqspkB)) :: ds.bundles }
  | .genOPK u j o, .pkResp opkPk =>
    { ds with opks := ((u, j, o), opkPk) :: ds.opks }
  | .initiateOPK u i bnd, .hdrResp hdr =>
    { ds with sends := (.sendOPK u i, bnd, hdr) :: ds.sends }
  | .initiateNoOPK u i bnd, .hdrResp hdr =>
    { ds with sends := (.sendNoOPK u i, bnd, hdr) :: ds.sends }
  | _, _ => ds

/-- Extend `bhBaseMirror` on `ModelDriverState` with corrupted principals, adversarially revealed
SPK slots, and `acceptOPK`-consumed OPK slots. -/
def bhDrvMirror {S : SignalPqxdh.Setup} {ℓ : ℕ} (ds : ModelDriverState S ℓ)
    (q : SignalPqxdh.KeyIndQuery S) (r : SignalPqxdh.KeyIndResponse) : ModelDriverState S ℓ :=
  let dsBase := bhBaseMirror ds.toModelDriverBase q r
  let corrPrins' :=
    match q, r with | .corruptIK u, .corrResp _ _ => u :: ds.corrPrins | _, _ => ds.corrPrins
  let revSpks' := match q, r with
    | .revealSpkSk u j, .spkSkResp _ => (u, j) :: ds.revealedSpks
    | _, _ => ds.revealedSpks
  let consumedOpks' := match q, r with
    | .acceptOPK k j o _, .acceptFreshResp => (k, j, o) :: ds.consumedOpks
    | .acceptOPK k j o _, .drKeyResp _ => (k, j, o) :: ds.consumedOpks
    | _, _ => ds.consumedOpks
  { ds with toModelDriverBase := dsBase, corrPrins := corrPrins', revealedSpks := revSpks',
            consumedOpks := consumedOpks' }

/-- Whether `bnd.opkB?` matches a mirrored OPK of responder slot `(u, j)` (`DEV-C20`). -/
def bhBaseOpkOk {S : SignalPqxdh.Setup} (ds : ModelDriverBase S)
    (u : Fin S.N_id) (j : Fin S.N_recv)
    (bnd : SignalPqxdh.PreKeyBundleInput) : Bool :=
  match bnd.opkB? with
  | none => true
  | some (opkId, opkPk) =>
    ds.opks.any (fun ((u', j', o), pk) =>
      u' == u && j' == j && UInt32.ofNat o.val == opkId &&
      o.val == opkId.toNat && pk == opkPk)

/-- Session-promotion guard for `startDR sid` (`DEV-C9`, `DEV-C10`, `DEV-C20`): checks uniqueness of
`sid` and `ekAPk`, matches the bundle and optional OPK against mirrored honest keys of some slot
`(u, j)`, requires any referenced OPK to be unconsumed (`bhOpkAvailable`), and for no-OPK handshakes
requires `!ds.corrPrins.contains u`. -/
def bhDrvGuard {S : SignalPqxdh.Setup} {ℓ : ℕ} (ds : ModelDriverState S ℓ)
    (sid : SignalPqxdh.SessionId S) :
    Option (SignalPqxdh.HandshakeHdr × SignalPqxdh.PreKeyBundleInput ×
      (Fin S.N_id × Fin S.N_recv)) :=
  if ds.bhInsts.any (fun bi => bi.sid == sid) then none
  else
    match ds.sends.find? (fun (s, _, _) => s == sid) with
    | none => none
    | some (_, bnd, hdr) =>
      if ds.bhInsts.any (fun bi => bi.hdr.ekAPk == hdr.ekAPk) then none
      else
        match ds.bundles.find? (fun ((_, j), (spkB, pqspkB)) =>
            spkB == bnd.spkB && pqspkB == bnd.pqspkB &&
            hdr.spkId == UInt32.ofNat j.val &&
            hdr.pqspkId == UInt32.ofNat j.val) with
        | none => none
        | some ((u, j), _) =>
          if ds.prins.any (fun (u', pk) => u' == u && pk == bnd.ikB) &&
             bhBaseOpkOk ds.toModelDriverBase u j bnd &&
             bhOpkAvailable ds.instMeta ds.consumedOpks u j bnd &&
             (bnd.opkB?.isSome || !ds.corrPrins.contains u) then
            some (hdr, bnd, (u, j))
          else none

/-- Instance challenge-bit selector (`none` for an external SM instance, `some b` for bit `b`).
-/ abbrev BHDrvMode (S : SignalPqxdh.Setup) :=
  SignalPqxdh.SessionId S → (Fin S.N_id × Fin S.N_recv) →
    SignalPqxdh.Bytes → SignalPqxdh.Bytes → SignalPqxdh.Bytes → Option Bool

/-- Stateful probabilistic monad of the model-state binary-harness driver. -/
abbrev BHDrvM (S : SignalPqxdh.Setup) (ℓ : ℕ) :=
  StateT (ModelDriverState S ℓ) (StateT (SignalPqxdh.KeyIndState S) ProbComp)

/-- Execute a `KeyInd` initiator handshake from a uniform 160-byte tape `t_init` (using a lazy
random oracle when `useRo = true` and concrete HKDF when `useRo = false`), recording `t_init` in
`ds.initTapes`. -/
def bhRunInitiate (S : SignalPqxdh.Setup) {ℓ : ℕ} (P : SignalPqxdh.Primitives)
    (sid : SignalPqxdh.SessionId S) (u : Fin S.N_id) (bundle : SignalPqxdh.PreKeyBundleInput)
    (useRo : Bool := false) : BHDrvM S ℓ SignalPqxdh.KeyIndResponse := do
  let st ← StateT.lift get
  if st.sessions.any (fun e => e.sid == sid) then return .noneResp
  let some (_, uEntry) := st.principals.find? (fun (idx, _) => idx == u.val) | return .noneResp
  if !(match SignalPqxdh.findHonestPrincipal P st.principals bundle.ikB with
       | some (_, e) => e.ikAPk == bundle.ikB | none => true) then
    return .noneResp
  if !SignalPqxdh.koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle then
    return .noneResp
  let t_init ← StateT.lift (liftM ($ᵗ List.Vector (BitVec 8) 160))
  let ekASk := tapeEkASk t_init; let kemCoins := tapeKemCoins t_init
  let sigPkB := SignalPqxdh.resolveSigPk P st.principals bundle.ikB
  if !(P.sigVerify sigPkB (SignalPqxdh.encodeEC bundle.spkB) bundle.spkSig &&
       P.sigVerify sigPkB (SignalPqxdh.encodeKEM bundle.pqspkB) bundle.pqspkSig) then
    return .noneResp
  let some (ss, kemCt) := P.kemEncaps bundle.pqspkB kemCoins | return .noneResp
  let ekAPk := P.x25519Base ekASk
  let dh1 := P.x25519 uEntry.secIKA0 bundle.spkB; let dh2 := P.x25519 ekASk bundle.ikB
  let dh3 := P.x25519 ekASk bundle.spkB
  let dh4? := bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)
  let secrets := SignalPqxdh.buildSecrets dh1 dh2 dh3 dh4? ss
  let (drKeyReal, roCache') ←
    StateT.lift (liftM (SignalPqxdh.evalHkdfOrRo useRo P st.roCache secrets))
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
    | some dk => pure dk | none => StateT.lift (liftM SignalPqxdh.sampleDRKey96)
  let entry := { sessEntry with drKeyRand := drKeyRand }
  StateT.lift (set { st with sessions := entry :: st.sessions, roCache := roCache' })
  modify fun ds => { ds with initTapes := (sid, u, bundle, t_init) :: ds.initTapes }
  match SignalPqxdh.findHonestPrincipal P st.principals bundle.ikB with
  | some _ => return .hdrResp hdr | none => return .initUnfreshResp drKeyReal hdr

/-- `KeyInd` oracle handler for the composed driver (`DEV-C12`, `DEV-C15`, `DEV-C19`, `DEV-PQ6`,
`DEV-PQ13`): at `useRo = false`, `.initPrin u` samples a single scalar shared by X25519 and XEdDSA
(`secIKAsign := secIKA0`, matching libsignal's one-key identities, `DEV-PQ13`), and `.corruptIK u`
is refused while `bhNoOpkRespPromoted ds.instMeta u` holds. -/
def bhDrvKeyInd (S : SignalPqxdh.Setup) (ℓ : ℕ) (P : SignalPqxdh.Primitives)
    (useRo : Bool := false) : QueryImpl (SignalPqxdh.keyIndSpec S) (BHDrvM S ℓ) := QueryImpl.mk fun q =>
  match q with
  | .testSession _ | .revealDhSecrets => return .noneResp
  | .initPrin u => do
    let r ← if !useRo then
        StateT.lift (do
          let st ← get
          if st.principals.any (fun (idx, _) => idx == u.val) then
            return .noneResp
          let secIKA0 ← liftM SignalPqxdh.sampleScalar32
          let ikAPk := P.x25519Base secIKA0
          let entry : SignalPqxdh.PrincipalEntry :=
            { secIKA0 := secIKA0, ikAPk := ikAPk,
              secIKAsign := secIKA0, ikSignPk := ikAPk, corrupted := false }
          set { st with principals := (u.val, entry) :: st.principals }
          return .initPrinResp ikAPk ikAPk)
      else StateT.lift (SignalPqxdh.pqxdhKeyIndImpl useRo S P (.initPrin u))
    modify (fun ds => bhDrvMirror ds (.initPrin u) r); return r
  | .initiateOPK u i bnd => do
    let ds ← get
    if bnd.opkB?.isNone || !bhDrvInitiateIkOk P ds.toModelDriverBase bnd then return .noneResp
    let r ← bhRunInitiate S P (.sendOPK u i) u bnd useRo
    modify (fun ds => bhDrvMirror ds (.initiateOPK u i bnd) r); return r
  | .initiateNoOPK u i bnd => do
    let ds ← get
    if bnd.opkB?.isSome || !bhDrvInitiateIkOk P ds.toModelDriverBase bnd then return .noneResp
    let r ← bhRunInitiate S P (.sendNoOPK u i) u bnd useRo
    modify (fun ds => bhDrvMirror ds (.initiateNoOPK u i bnd) r); return r
  | .acceptOPK k j o hdr => do
    let ds ← get
    if !bhDrvAcceptIkOk ds.toModelDriverBase hdr || bhOpkRespPromoted ds.instMeta k j o then
      return .noneResp
    let r ← StateT.lift (SignalPqxdh.pqxdhKeyIndImpl useRo S P (.acceptOPK k j o hdr))
    modify (fun ds => bhDrvMirror ds (.acceptOPK k j o hdr) r); return r
  | .acceptNoOPK k j l hdr => do
    let ds ← get
    if !bhDrvAcceptIkOk ds.toModelDriverBase hdr then return .noneResp
    let r ← StateT.lift (SignalPqxdh.pqxdhKeyIndImpl useRo S P (.acceptNoOPK k j l hdr))
    modify (fun ds => bhDrvMirror ds (.acceptNoOPK k j l hdr) r); return r
  | .roQuery secrets => do
    let st ← StateT.lift get
    let (dk, roCache') ←
      StateT.lift (liftM (SignalPqxdh.evalHkdfOrRo useRo P st.roCache secrets))
    StateT.lift (set { st with roCache := roCache' })
    return .drKeyResp dk
  | .corruptIK u => do
    let ds ← get
    if bhNoOpkRespPromoted ds.instMeta u then return .noneResp
    let r ← StateT.lift (SignalPqxdh.pqxdhKeyIndImpl useRo S P (.corruptIK u))
    modify (fun ds => bhDrvMirror ds (.corruptIK u) r); return r
  | q => do
    let r ← StateT.lift (SignalPqxdh.pqxdhKeyIndImpl useRo S P q)
    modify (fun ds => bhDrvMirror ds q r); return r

/-- Whether an SM query is `deliver-B` or `inject-B`. -/
def bhIsBobRecvSMQuery {ℓ : ℕ} {PQC : Type} : (cliGameSmSpec ℓ PQC).Domain → Bool
  | .inl (.inl (.inr (.B, _))) | .inl (.inr (.B, _)) => true
  | _ => false

/-- Whether a `deliver-B` or `inject-B` query returned `some (.accepted ..)`. -/
def bhIsBobAcceptSMResp {St : Type} {ℓ : ℕ} {PQC : Type} :
    (q : (SM.spec St (Plain ℓ) PQC Bytes).Domain) → (SM.spec St (Plain ℓ) PQC Bytes).Range q → Bool
  | .inl (.inl (.inr (.B, _))), some (.accepted _ _ _) => true
  | .inl (.inr (.B, _)), some (.accepted _ _ _) => true
  | _, _ => false

/-- Record `bobAccepted` and `ikACorrAtAccept` on Bob's first accepted message (`DEV-C17`). -/
def bhMetaAfterSM {S : SignalPqxdh.Setup} {ℓ : ℕ} {PQC : Type}
    (ds : ModelDriverState S ℓ) (bi : ModelDriverInstance S ℓ) (im : ModelDriverInstanceMeta S)
    (q : (cliGameSmSpec ℓ PQC).Domain) (r : (cliGameSmSpec ℓ PQC).Range q) : ModelDriverInstanceMeta S :=
  if !im.bobAccepted && bhIsBobAcceptSMResp q r then
    { im with bobAccepted := true, ikACorrAtAccept := bhInstIkACorrupted ds bi }
  else im

end CryptoVerification.E2E
