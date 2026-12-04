/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.Pqxdh.Defs
public import Computational.Proofs.Hndl.Pqxdh.SamplingBase
public import Computational.Proofs.Hndl.Pqxdh.HybridsDefs
public import Computational.Proofs.Hndl.Pqxdh.Hop4Base
import VCVio.EvalDist.Monad.Basic

/-!
# Hop 4 Deferred State, Algebraic Partnering Equivalence, and Invariant Preservation

Defines the `secb`-independent deferred game `hndlDeferredImpl` and its randomized materialization
`fill (secb : Bool) (dst : DefState S) : ProbComp (HndlPrfState S)` via `fillList`, together with
the structural invariant `DefInv S P tbl dst` and the algebraic consequences needed in
`Hop4FinalZero.lean`:
- forward & backward partner-tag equivalence (`defInv_forward_partner_tag`,
  `defInv_backward_partner_tag`),
- initiator & responder tag injectivity (`defInv_init_tag_inj`, `defInv_resp_tag_inj`),
- 1-to-1 partnership matching (`defInv_init_partner_inj`, `defInv_resp_partner_inj`),
- exposed/tested tag disjointness & `randKnownFalse` lookup lemmas while `isDeadDef = false`,
- unconditional preservation of `DefInv` under every oracle step of `hndlDeferredImpl`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.Pqxdh.Hop4DefBase

open scoped ENNReal
open OracleComp OracleSpec
open SignalPqxdh (Bytes DRKey Setup Primitives PreKeyBundleInput HandshakeHdr AcceptKeysInput
  SessionId PrincipalEntry SpkBundleEntry OpkEntry KeyIndInitiatorEntry KeyIndRespEntry
  KeyIndState KeyIndQuery KeyIndResponse keyIndSpec
  sampleScalar32 sampleRandom64 sampleCoins32 sampleDRKey96
  encodeEC encodeKEM findHonestPrincipal resolveSigPk isHonestUncorruptedPeer
  checkBundleProvenance checkAndMarkKyberBaseKeySeen koskBundleOk koskSenderOk
  keyIndPartner keyIndPartnerRandKey? keyIndInitCorruptionClause
  isKeyIndInitStillFresh isKeyIndRespStillFresh isKeyIndSessionTestable registerAdvKey
  CryptoWellFormedPrimitivesδ)
open Computational.Proofs.Hndl.Pqxdh.Defs (allTestedCleanHndl buildDhPrefix
  spkFlatIdx spkFlatIdx_inj sendOpkFlatIdx sendNoOpkFlatIdx sendSlotIdx sendSlotIdx_inj
  pairFlatIdx pairFlatIdx_inj)
open Computational.Proofs.Hndl.Pqxdh.SamplingBase (length_of_mem_support_sampleScalar32)
open Computational.Proofs.Hndl.Pqxdh.HybridsDefs (HndlTables ValidHndlTables kemEncAt kemCtAt
  hasPkCollision hasPkCollision_eq_false_imp hasEkCollision hasEkCollision_eq_false_imp
  hasCtCollision acceptKeysPreChecks findHonestBundleIdx findHonestCtSlot
  findHonestCtSlot_eq_some_imp findHonestCtSlot_of_kemCtAt HndlPrfState evalPrfCache)
open Computational.Proofs.Hndl.Pqxdh.Hop4Base (fillList ridList buildDhPrefix_inj
  koskBundleOk_lens respBundleIdx respTagSlot? isDeadReal)

/-! ## 1. Deferred game state, materialization (`fill`), and `hndlDeferredImpl` -/

/-- Tag indexing an honest HKDF-PRF random-function entry: `(pairFlatIdx.val, dhPrefix)`. -/
abbrev Tag := Nat × Bytes

/-- Totalized association-list lookup returning `default` on missing keys. -/
@[expose] def lookupKey {α : Type} [BEq α] (m : List (α × DRKey)) (k : α) : DRKey :=
  ((m.find? (fun p => p.1 == k)).map Prod.snd).getD default

/-- Deferred initiator record replacing `drKeyReal` by `(detKeyReal, tag?)` and `drKeyRand` by
an integer equivalence-class ID `randId`. -/
structure DefInitEntry (S : Setup) where
  sid         : SessionId S
  honestPeer  : Option Nat
  peerIkPk    : Bytes
  peerSpkPk   : Bytes
  peerOpkPk?  : Option Bytes
  peerPqspkPk : Bytes
  spkHonest   : Bool
  opkHonest   : Bool
  pqspkHonest : Bool
  ekASk       : Bytes
  fresh       : Bool
  detKeyReal  : DRKey
  tag?        : Option Tag
  randId      : Nat
  hdr         : HandshakeHdr
  tested      : Bool := false
  revealed    : Bool := false
  deriving DecidableEq

/-- Deferred responder record replacing `drKeyReal` by `(detKeyReal, tag?)` and `drKeyRand` by
an integer equivalence-class ID `randId`. -/
structure DefRespEntry (S : Setup) where
  sid          : SessionId S
  respIkPk     : Bytes
  spkPk        : Bytes
  opkPk?       : Option Bytes
  pqspkPk      : Bytes
  hdr          : HandshakeHdr
  senderHonest : Bool
  detKeyReal   : DRKey
  tag?         : Option Tag
  randId       : Nat
  tested       : Bool := false
  revealed     : Bool := false
  deriving DecidableEq

/-- `secb`-independent deferred state for `F_M`. -/
structure DefState (S : Setup) where
  principals        : List (Nat × PrincipalEntry)
  spkBundles        : List ((Nat × Nat) × SpkBundleEntry)
  opkEntries        : List ((Nat × Nat × Nat) × OpkEntry)
  sessions          : List (DefInitEntry S)
  respSessions      : List (DefRespEntry S)
  usedRecvOPK       : List (Nat × Nat × Nat)
  usedRecvNoOPK     : List (Nat × Nat × Nat)
  seenKyberBaseKeys : List (Nat × UInt32 × UInt32 × Bytes)
  roCache           : List (Bytes × DRKey)
  advKeys           : List (Bytes × Bytes)
  nextRid           : Nat
  prfTags           : List Tag
  exposed           : List (Tag × DRKey)
  tested            : List (Tag × DRKey)

@[expose] def DefState.empty (S : Setup) : DefState S :=
  { principals        := []
    spkBundles        := []
    opkEntries        := []
    sessions          := []
    respSessions      := []
    usedRecvOPK       := []
    usedRecvNoOPK     := []
    seenKyberBaseKeys := []
    roCache           := []
    advKeys           := []
    nextRid           := 0
    prfTags           := []
    exposed           := []
    tested            := [] }

@[expose] def defPartner {S : Setup} (P : Primitives)
    (s : DefInitEntry S) (r : DefRespEntry S) : Bool :=
  P.pow8 s.hdr.ikAPk == P.pow8 r.hdr.ikAPk &&
  P.pow8 s.peerIkPk == P.pow8 r.respIkPk &&
  P.pow8 s.peerSpkPk == P.pow8 r.spkPk &&
  s.peerOpkPk?.map P.pow8 == r.opkPk?.map P.pow8 &&
  s.hdr.ekAPk == r.hdr.ekAPk &&
  s.peerPqspkPk == r.pqspkPk &&
  s.hdr.kemCt == r.hdr.kemCt

@[expose] def isDeadDef {S : Setup} (P : Primitives) (tbl : HndlTables S)
    (dst : DefState S) : Bool :=
  dst.sessions.any (fun s =>
    s.tested &&
      (!s.fresh || !s.pqspkHonest || s.revealed ||
       dst.respSessions.any (fun r => defPartner P s r && (!r.senderHonest || r.revealed)))) ||
  dst.respSessions.any (fun r =>
    r.tested &&
      (!r.senderHonest || r.revealed ||
       (respTagSlot? P tbl r.sid r.hdr.kemCt).isNone ||
       dst.sessions.any (fun s => defPartner P s r && (s.revealed || !s.fresh || !s.pqspkHonest)) ||
       dst.sessions.any (fun s =>
         (sendSlotIdx s.sid == respTagSlot? P tbl r.sid r.hdr.kemCt) && !s.pqspkHonest)))

@[expose] def isDefInitStillFresh {S : Setup} (P : Primitives)
    (respSessions : List (DefRespEntry S)) (s : DefInitEntry S) : Bool :=
  s.fresh && s.pqspkHonest && !s.revealed &&
  respSessions.all (fun r => !(defPartner P s r) || (r.senderHonest && !r.revealed))

@[expose] def isDefRespStillFresh {S : Setup} (P : Primitives)
    (sessions : List (DefInitEntry S)) (r : DefRespEntry S) : Bool :=
  !r.revealed && r.senderHonest &&
  (if sessions.any (fun s => defPartner P s r) then
     sessions.all (fun s => !(defPartner P s r) || (!s.revealed && s.fresh && s.pqspkHonest))
   else false)

@[expose] def allTestedCleanDef {S : Setup} (P : Primitives) (dst : DefState S) : Bool :=
  dst.sessions.all (fun s => !s.tested || isDefInitStillFresh P dst.respSessions s) &&
  dst.respSessions.all (fun r => !r.tested || isDefRespStillFresh P dst.sessions r)

@[expose] def isDefTestable {S : Setup} (dst : DefState S) (sid : SessionId S) : Bool :=
  match dst.sessions.find? (fun e => e.sid == sid) with
  | some e => e.fresh && !e.tested && !e.revealed
  | none =>
    match dst.respSessions.find? (fun r => r.sid == sid) with
    | some r => r.senderHonest && !r.tested && !r.revealed
    | none => false

@[expose] def assembleInit {S : Setup} (prfMap : List (Tag × DRKey))
    (randMap : List (Nat × DRKey)) (s : DefInitEntry S) : KeyIndInitiatorEntry S :=
  { sid         := s.sid
    honestPeer  := s.honestPeer
    peerIkPk    := s.peerIkPk
    peerSpkPk   := s.peerSpkPk
    peerOpkPk?  := s.peerOpkPk?
    peerPqspkPk := s.peerPqspkPk
    spkHonest   := s.spkHonest
    opkHonest   := s.opkHonest
    pqspkHonest := s.pqspkHonest
    ekASk       := s.ekASk
    fresh       := s.fresh
    drKeyReal   := match s.tag? with | some t => lookupKey prfMap t | none => s.detKeyReal
    drKeyRand   := lookupKey randMap s.randId
    hdr         := s.hdr
    tested      := s.tested
    revealed    := s.revealed }

@[expose] def assembleResp {S : Setup} (prfMap : List (Tag × DRKey))
    (randMap : List (Nat × DRKey)) (r : DefRespEntry S) : KeyIndRespEntry S :=
  { sid          := r.sid
    respIkPk     := r.respIkPk
    spkPk        := r.spkPk
    opkPk?       := r.opkPk?
    pqspkPk      := r.pqspkPk
    hdr          := r.hdr
    senderHonest := r.senderHonest
    drKeyReal    := match r.tag? with | some t => lookupKey prfMap t | none => r.detKeyReal
    drKeyRand    := lookupKey randMap r.randId
    tested       := r.tested
    revealed     := r.revealed }

@[expose] def assembleState {S : Setup} (secb : Bool) (dst : DefState S)
    (prfMap : List (Tag × DRKey)) (randMap : List (Nat × DRKey)) : HndlPrfState S :=
  { base :=
      { secb              := secb
        principals        := dst.principals
        spkBundles        := dst.spkBundles
        opkEntries        := dst.opkEntries
        sessions          := dst.sessions.map (assembleInit prfMap randMap)
        respSessions      := dst.respSessions.map (assembleResp prfMap randMap)
        usedRecvOPK       := dst.usedRecvOPK
        usedRecvNoOPK     := dst.usedRecvNoOPK
        seenKyberBaseKeys := dst.seenKyberBaseKeys
        roCache           := dst.roCache
        advKeys           := dst.advKeys }
    prfCache := prfMap }

@[expose] def prfKnown {S : Setup} (secb : Bool) (dst : DefState S) : List (Tag × DRKey) :=
  if secb then dst.exposed ++ dst.tested else dst.exposed

@[expose] def randKnownFalse {S : Setup} (dst : DefState S) : List (Nat × DRKey) :=
  (dst.sessions.filterMap fun s =>
    if s.tested then
      match s.tag? with
      | some t => (dst.tested.find? (fun p => p.1 == t)).map (fun p => (s.randId, p.2))
      | none => none
    else none) ++
  (dst.respSessions.filterMap fun r =>
    if r.tested then
      match r.tag? with
      | some t => (dst.tested.find? (fun p => p.1 == t)).map (fun p => (r.randId, p.2))
      | none => none
    else none)

@[expose] def randKnown {S : Setup} (secb : Bool) (dst : DefState S) : List (Nat × DRKey) :=
  if secb then [] else randKnownFalse dst

@[expose] def fill {S : Setup} (secb : Bool) (dst : DefState S) : ProbComp (HndlPrfState S) := do
  let prfMap ← fillList (prfKnown secb dst) dst.prfTags
  let randMap ← fillList (randKnown secb dst) (ridList dst.nextRid)
  return assembleState secb dst prfMap randMap

@[expose] def addTag (tags : List Tag) (t : Tag) : List Tag :=
  if t ∈ tags then tags else t :: tags

@[expose] def hndlDeferredInitiate (S : Setup) (P : Primitives) (tbl : HndlTables S)
    (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot)
    (bundle : PreKeyBundleInput) : StateT (DefState S) ProbComp KeyIndResponse := do
  let dst ← get
  if dst.sessions.any (fun e => e.sid == sid) then return .noneResp
  let some (_, uEntry) := dst.principals.find? (fun (idx, _) => idx == u.val)
    | return .noneResp
  if !koskBundleOk P dst.principals dst.spkBundles dst.opkEntries dst.advKeys bundle then
    return .noneResp
  let sigPkB := resolveSigPk P dst.principals bundle.ikB
  if !(P.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig &&
       P.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) then
    return .noneResp
  let ekASk := tbl.ekSks sSlot
  let ekAPk := P.x25519Base ekASk
  let dh1 := P.x25519 uEntry.secIKA0 bundle.spkB
  let dh2 := P.x25519 ekASk bundle.ikB
  let dh3 := P.x25519 ekASk bundle.spkB
  let dh4? := bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)
  let dhPfx := buildDhPrefix dh1 dh2 dh3 dh4?
  let (detKeyReal, tag?, kemCt, prfTags') ←
    match findHonestBundleIdx S dst.spkBundles bundle.pqspkB with
    | some b =>
      let idx := pairFlatIdx S b sSlot
      match P.kemEncaps bundle.pqspkB (tbl.kemCoins idx) with
      | none => return .noneResp
      | some (_, ct) =>
        let t : Tag := (idx.val, dhPfx)
        pure (default, some t, ct, addTag dst.prfTags t)
    | none =>
      let kemCoins ← liftM sampleCoins32
      match P.kemEncaps bundle.pqspkB kemCoins with
      | none => return .noneResp
      | some (ss0, ct) =>
        pure (P.hkdfDerive96 (dhPfx ++ ss0), none, ct, dst.prfTags)
  let hdr : HandshakeHdr := {
    ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId,
    opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
  let honestPeer := isHonestUncorruptedPeer P dst.principals bundle.ikB
  let (spkHon, opkHon, pqspkHon) :=
    checkBundleProvenance P dst.principals dst.spkBundles dst.opkEntries bundle
  let sess0 : DefInitEntry S := {
    sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
    peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
    spkHonest := spkHon, opkHonest := opkHon, pqspkHonest := pqspkHon, ekASk := ekASk,
    fresh := honestPeer.isSome, detKeyReal := detKeyReal, tag? := tag?, randId := 0,
    hdr := hdr, tested := false, revealed := false }
  let (rid, nextRid') :=
    match dst.respSessions.find? (fun r => defPartner P sess0 r) with
    | some r => (r.randId, dst.nextRid)
    | none => (dst.nextRid, dst.nextRid + 1)
  let sessEntry : DefInitEntry S := { sess0 with randId := rid }
  match findHonestPrincipal P dst.principals bundle.ikB with
  | some _ =>
    set { dst with
      sessions := sessEntry :: dst.sessions
      nextRid  := nextRid'
      prfTags  := prfTags' }
    return .hdrResp hdr
  | none =>
    let (dkOut, exposed') ←
      match tag? with
      | some t => liftM (evalPrfCache dst.exposed t)
      | none => pure (detKeyReal, dst.exposed)
    set { dst with
      sessions := sessEntry :: dst.sessions
      nextRid  := nextRid'
      prfTags  := prfTags'
      exposed  := exposed' }
    return .initUnfreshResp dkOut hdr

@[expose] def hndlDeferredImpl (S : Setup) (P : Primitives) (tbl : HndlTables S) :
    QueryImpl (keyIndSpec S) (StateT (DefState S) ProbComp) := fun q => do
  let dst ← get
  match q with
  | .initPrin u =>
    if dst.principals.any (fun (idx, _) => idx == u.val) then return .noneResp
    let secIKA0 ← liftM sampleScalar32
    let ikAPk := P.x25519Base secIKA0
    let entry : PrincipalEntry := {
      secIKA0 := secIKA0, ikAPk := ikAPk, secIKAsign := secIKA0, ikSignPk := ikAPk,
      corrupted := false }
    set { dst with principals := (u.val, entry) :: dst.principals }
    return .initPrinResp ikAPk ikAPk
  | .corruptIK u =>
    match dst.principals.find? (fun (idx, _) => idx == u.val) with
    | none => return .noneResp
    | some (_, entry) =>
      let principals' := dst.principals.map (fun (idx, e) =>
        if idx == u.val then (idx, { e with corrupted := true }) else (idx, e))
      set { dst with principals := principals' }
      return .corrResp entry.secIKA0 entry.secIKAsign
  | .genSPK u j =>
    if dst.spkBundles.any (fun (k, _) => k == (u.val, j.val)) then return .noneResp
    let some (_, uEntry) := dst.principals.find? (fun (idx, _) => idx == u.val)
      | return .noneResp
    let spkSk ← liftM sampleScalar32
    let spkPk := P.x25519Base spkSk
    let rSpk ← liftM sampleRandom64
    let spkSig := P.sigSign uEntry.secIKAsign (encodeEC spkPk) rSpk
    let (pqspkPk, pqspkSk) := tbl.kemKeys (spkFlatIdx S u j)
    let rPq ← liftM sampleRandom64
    let pqspkSig := P.sigSign uEntry.secIKAsign (encodeKEM pqspkPk) rPq
    let bEntry : SpkBundleEntry := {
      spkSk := spkSk, spkPk := spkPk, spkSig := spkSig,
      pqspkSk := pqspkSk, pqspkPk := pqspkPk, pqspkSig := pqspkSig }
    set { dst with spkBundles := ((u.val, j.val), bEntry) :: dst.spkBundles }
    return .bundleResp {
      ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk, spkSig := spkSig,
      opkB? := none, pqspkId := UInt32.ofNat j.val, pqspkB := pqspkPk, pqspkSig := pqspkSig }
  | .genOPK u j o =>
    if dst.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) then return .noneResp
    let opkSk ← liftM sampleScalar32
    let opkPk := P.x25519Base opkSk
    let oEntry : OpkEntry := { opkSk := opkSk, opkPk := opkPk, consumed := false }
    set { dst with opkEntries := ((u.val, j.val, o.val), oEntry) :: dst.opkEntries }
    return .pkResp opkPk
  | .initiateOPK u i bundle =>
    if bundle.opkB?.isNone then return .noneResp
    hndlDeferredInitiate S P tbl (.sendOPK u i) u (sendOpkFlatIdx S u i) bundle
  | .initiateNoOPK u i bundle =>
    if bundle.opkB?.isSome then return .noneResp
    hndlDeferredInitiate S P tbl (.sendNoOPK u i) u (sendNoOpkFlatIdx S u i) bundle
  | .acceptOPK kB j o hdr =>
    if !(hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
         hdr.opkId? == some (UInt32.ofNat o.val) && hdr.ikAPk.length == 32 &&
         hdr.ekAPk.length == 32) then
      return .noneResp
    if dst.usedRecvOPK.contains (kB.val, j.val, o.val) then return .noneResp
    if !koskSenderOk P dst.principals dst.advKeys hdr.ikAPk then return .noneResp
    let some (_, kEntry) := dst.principals.find? (fun (idx, _) => idx == kB.val)
      | return .noneResp
    let some (_, bEntry) := dst.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val))
      | return .noneResp
    let some (_, oEntry) := dst.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val))
      | return .noneResp
    if oEntry.consumed then return .noneResp
    let (replayOk, usedTriples') :=
      checkAndMarkKyberBaseKeySeen dst.seenKyberBaseKeys kB.val hdr.pqspkId hdr.spkId hdr.ekAPk
    let accInp : AcceptKeysInput := {
      ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk, spkBSk := bEntry.spkSk,
      spkBPk := bEntry.spkPk, opkBSk? := some oEntry.opkSk, pqspkBSk := bEntry.pqspkSk,
      pqspkBPk := bEntry.pqspkPk, trustedPeer := true, replayOk := replayOk, hdr := hdr }
    if !acceptKeysPreChecks P accInp then return .noneResp
    let bIdx := spkFlatIdx S kB j
    let dh1 := P.x25519 bEntry.spkSk hdr.ikAPk
    let dh2 := P.x25519 kEntry.secIKA0 hdr.ekAPk
    let dh3 := P.x25519 bEntry.spkSk hdr.ekAPk
    let dh4 := P.x25519 oEntry.opkSk hdr.ekAPk
    let dhPfx := buildDhPrefix dh1 dh2 dh3 (some dh4)
    let (detKeyReal, tag?, prfTags') ←
      match findHonestCtSlot S P tbl bIdx hdr.kemCt with
      | some s =>
        let t : Tag := ((pairFlatIdx S bIdx s).val, dhPfx)
        pure (default, some t, addTag dst.prfTags t)
      | none =>
        match P.kemDecaps bEntry.pqspkSk hdr.kemCt with
        | some ss => pure (P.hkdfDerive96 (dhPfx ++ ss), none, dst.prfTags)
        | none => return .noneResp
    let opkEntries' := dst.opkEntries.map (fun (idx, e) =>
      if idx == (kB.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
    let senderHonest := (findHonestPrincipal P dst.principals hdr.ikAPk).isSome
    let resp0 : DefRespEntry S := {
      sid := .recvOPK kB j o, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
      opkPk? := some oEntry.opkPk, pqspkPk := bEntry.pqspkPk, hdr := hdr,
      senderHonest := senderHonest, detKeyReal := detKeyReal, tag? := tag?, randId := 0,
      tested := false, revealed := false }
    let (rid, nextRid') :=
      match dst.sessions.find? (fun s => defPartner P s resp0) with
      | some s => (s.randId, dst.nextRid)
      | none => (dst.nextRid, dst.nextRid + 1)
    let respEntry : DefRespEntry S := { resp0 with randId := rid }
    match findHonestPrincipal P dst.principals hdr.ikAPk with
    | some _ =>
      set { dst with
        opkEntries        := opkEntries'
        usedRecvOPK       := (kB.val, j.val, o.val) :: dst.usedRecvOPK
        seenKyberBaseKeys := usedTriples'
        respSessions      := respEntry :: dst.respSessions
        nextRid           := nextRid'
        prfTags           := prfTags' }
      return .acceptFreshResp
    | none =>
      let (dkOut, exposed') ←
        match tag? with
        | some t => liftM (evalPrfCache dst.exposed t)
        | none => pure (detKeyReal, dst.exposed)
      set { dst with
        opkEntries        := opkEntries'
        usedRecvOPK       := (kB.val, j.val, o.val) :: dst.usedRecvOPK
        seenKyberBaseKeys := usedTriples'
        respSessions      := respEntry :: dst.respSessions
        nextRid           := nextRid'
        prfTags           := prfTags'
        exposed           := exposed' }
      return .drKeyResp dkOut
  | .acceptNoOPK kB j l hdr =>
    if !(hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
         hdr.opkId? == none && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32) then
      return .noneResp
    if dst.usedRecvNoOPK.contains (kB.val, j.val, l.val) then return .noneResp
    if !koskSenderOk P dst.principals dst.advKeys hdr.ikAPk then return .noneResp
    let some (_, kEntry) := dst.principals.find? (fun (idx, _) => idx == kB.val)
      | return .noneResp
    let some (_, bEntry) := dst.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val))
      | return .noneResp
    let (replayOk, usedTriples') :=
      checkAndMarkKyberBaseKeySeen dst.seenKyberBaseKeys kB.val hdr.pqspkId hdr.spkId hdr.ekAPk
    let accInp : AcceptKeysInput := {
      ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk, spkBSk := bEntry.spkSk,
      spkBPk := bEntry.spkPk, opkBSk? := none, pqspkBSk := bEntry.pqspkSk,
      pqspkBPk := bEntry.pqspkPk, trustedPeer := true, replayOk := replayOk, hdr := hdr }
    if !acceptKeysPreChecks P accInp then return .noneResp
    let bIdx := spkFlatIdx S kB j
    let dh1 := P.x25519 bEntry.spkSk hdr.ikAPk
    let dh2 := P.x25519 kEntry.secIKA0 hdr.ekAPk
    let dh3 := P.x25519 bEntry.spkSk hdr.ekAPk
    let dhPfx := buildDhPrefix dh1 dh2 dh3 none
    let (detKeyReal, tag?, prfTags') ←
      match findHonestCtSlot S P tbl bIdx hdr.kemCt with
      | some s =>
        let t : Tag := ((pairFlatIdx S bIdx s).val, dhPfx)
        pure (default, some t, addTag dst.prfTags t)
      | none =>
        match P.kemDecaps bEntry.pqspkSk hdr.kemCt with
        | some ss => pure (P.hkdfDerive96 (dhPfx ++ ss), none, dst.prfTags)
        | none => return .noneResp
    let senderHonest := (findHonestPrincipal P dst.principals hdr.ikAPk).isSome
    let resp0 : DefRespEntry S := {
      sid := .recvNoOPK kB j l, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
      opkPk? := none, pqspkPk := bEntry.pqspkPk, hdr := hdr,
      senderHonest := senderHonest, detKeyReal := detKeyReal, tag? := tag?, randId := 0,
      tested := false, revealed := false }
    let (rid, nextRid') :=
      match dst.sessions.find? (fun s => defPartner P s resp0) with
      | some s => (s.randId, dst.nextRid)
      | none => (dst.nextRid, dst.nextRid + 1)
    let respEntry : DefRespEntry S := { resp0 with randId := rid }
    match findHonestPrincipal P dst.principals hdr.ikAPk with
    | some _ =>
      set { dst with
        usedRecvNoOPK     := (kB.val, j.val, l.val) :: dst.usedRecvNoOPK
        seenKyberBaseKeys := usedTriples'
        respSessions      := respEntry :: dst.respSessions
        nextRid           := nextRid'
        prfTags           := prfTags' }
      return .acceptFreshResp
    | none =>
      let (dkOut, exposed') ←
        match tag? with
        | some t => liftM (evalPrfCache dst.exposed t)
        | none => pure (detKeyReal, dst.exposed)
      set { dst with
        usedRecvNoOPK     := (kB.val, j.val, l.val) :: dst.usedRecvNoOPK
        seenKyberBaseKeys := usedTriples'
        respSessions      := respEntry :: dst.respSessions
        nextRid           := nextRid'
        prfTags           := prfTags'
        exposed           := exposed' }
      return .drKeyResp dkOut
  | .testSession sid =>
    if !isDefTestable dst sid then return .noneResp
    match dst.sessions.find? (fun e => e.sid == sid) with
    | some e =>
      let sessions' := dst.sessions.map (fun s =>
        if s.sid == sid then { s with tested := true } else s)
      let (dkOut, tested') ←
        match e.tag? with
        | some t => liftM (evalPrfCache dst.tested t)
        | none => pure (e.detKeyReal, dst.tested)
      set { dst with sessions := sessions', tested := tested' }
      return .drKeyResp dkOut
    | none =>
      match dst.respSessions.find? (fun r => r.sid == sid) with
      | none => return .noneResp
      | some r =>
        let resp' := dst.respSessions.map (fun x =>
          if x.sid == sid then { x with tested := true } else x)
        let (dkOut, tested') ←
          match r.tag? with
          | some t => liftM (evalPrfCache dst.tested t)
          | none => pure (r.detKeyReal, dst.tested)
        set { dst with respSessions := resp', tested := tested' }
        return .drKeyResp dkOut
  | .revealSessionKey sid =>
    match dst.sessions.find? (fun e => e.sid == sid) with
    | some e =>
      if e.tested then return .noneResp
      let sessions' := dst.sessions.map (fun s =>
        if s.sid == sid then { s with revealed := true } else s)
      let (dkOut, exposed') ←
        match e.tag? with
        | some t => liftM (evalPrfCache dst.exposed t)
        | none => pure (e.detKeyReal, dst.exposed)
      set { dst with sessions := sessions', exposed := exposed' }
      return .drKeyResp dkOut
    | none =>
      match dst.respSessions.find? (fun r => r.sid == sid) with
      | none => return .noneResp
      | some r =>
        if r.tested then return .noneResp
        let resp' := dst.respSessions.map (fun x =>
          if x.sid == sid then { x with revealed := true } else x)
        let (dkOut, exposed') ←
          match r.tag? with
          | some t => liftM (evalPrfCache dst.exposed t)
          | none => pure (r.detKeyReal, dst.exposed)
        set { dst with respSessions := resp', exposed := exposed' }
        return .drKeyResp dkOut
  | .revealSpkSk u j =>
    match dst.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) with
    | none => return .noneResp
    | some (_, bEntry) =>
      let spkBundles' := dst.spkBundles.map (fun (idx, b) =>
        if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b))
      set { dst with spkBundles := spkBundles' }
      return .spkSkResp bEntry.spkSk
  | .registerKey sk =>
    match registerAdvKey P dst.advKeys sk with
    | none => return .noneResp
    | some (pk, advKeys') =>
      set { dst with advKeys := advKeys' }
      return .pkResp pk
  | .roQuery _ => return .noneResp
  | .revealDhSecrets =>
    let ikDhSks := dst.principals.map (fun (_, e) => e.secIKA0)
    let spkSks  := dst.spkBundles.map (fun (_, b) => b.spkSk)
    let opkSks  := dst.opkEntries.map (fun (_, o) => o.opkSk)
    let ekSks   := dst.sessions.map (fun s => s.ekASk)
    return .dhSecretsResp ikDhSks spkSks opkSks ekSks

@[expose] def simAbortDef (S : Setup) (P : Primitives) (tbl : HndlTables S)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (dst : DefState S) :
    ProbComp (Option Bool) :=
  match oa with
  | .pure b' =>
    if !allTestedCleanDef P dst then pure none else pure (some b')
  | .queryBind q k =>
    match q with
    | .inl uq =>
      liftM (OracleSpec.query (spec := unifSpec) uq) >>= fun u =>
        simAbortDef S P tbl (k u) dst
    | .inr gq =>
      (hndlDeferredImpl S P tbl gq).run dst >>= fun (out, dst') =>
        if isDeadDef P tbl dst' then pure none
        else simAbortDef S P tbl (k out) dst'

/-! ## 2. Projection lemmas between `DefState` and `assembleState` -/

theorem keyIndPartner_assemble {S : Setup} (P : Primitives)
    (prfMap : List (Tag × DRKey)) (randMap : List (Nat × DRKey))
    (s : DefInitEntry S) (r : DefRespEntry S) :
    keyIndPartner P (assembleInit prfMap randMap s) (assembleResp prfMap randMap r) =
      defPartner P s r := rfl

theorem isDeadReal_assemble {S : Setup} (P : Primitives) (tbl : HndlTables S)
    (secb : Bool) (dst : DefState S) (prfMap : List (Tag × DRKey)) (randMap : List (Nat × DRKey)) :
    isDeadReal P tbl (assembleState secb dst prfMap randMap).base = isDeadDef P tbl dst := by
  unfold isDeadReal isDeadDef assembleState
  simp only [List.any_map]
  rfl

theorem allTestedCleanHndl_assemble {S : Setup} (P : Primitives)
    (secb : Bool) (dst : DefState S) (prfMap : List (Tag × DRKey)) (randMap : List (Nat × DRKey)) :
    allTestedCleanHndl P (assembleState secb dst prfMap randMap).base = allTestedCleanDef P dst := by
  unfold allTestedCleanHndl allTestedCleanDef assembleState
  simp only [List.all_map]
  congr 1
  · congr 1; funext s
    simp only [Function.comp_apply, assembleInit, isKeyIndInitStillFresh, isDefInitStillFresh,
      keyIndInitCorruptionClause, Bool.false_eq_true, ↓reduceIte, List.all_map]
    rfl
  · congr 1; funext r
    simp only [Function.comp_apply, isKeyIndRespStillFresh, isDefRespStillFresh,
      List.any_map, List.all_map]
    have hAny : (dst.sessions.any ((fun s => keyIndPartner P s (assembleResp prfMap randMap r)) ∘
        assembleInit prfMap randMap)) = (dst.sessions.any fun x => defPartner P x r) := rfl
    have hAll : (dst.sessions.all ((fun s =>
        !keyIndPartner P s (assembleResp prfMap randMap r) ||
          !s.revealed &&
            keyIndInitCorruptionClause P false dst.principals dst.spkBundles s) ∘
        assembleInit prfMap randMap)) =
        (dst.sessions.all fun x =>
          !defPartner P x r || !x.revealed && x.fresh && x.pqspkHonest) := by
      congr 1; funext x
      rw [Function.comp_apply, keyIndPartner_assemble]
      simp only [keyIndInitCorruptionClause, assembleInit, Bool.false_eq_true, ↓reduceIte,
        Bool.and_assoc]
    rw [hAny, hAll]
    simp [assembleResp]

theorem find?_map_assembleInit {S : Setup} (prfMap : List (Tag × DRKey))
    (randMap : List (Nat × DRKey)) (L : List (DefInitEntry S)) (sid : SessionId S) :
    (L.map (assembleInit prfMap randMap)).find? (fun e => e.sid == sid) =
      (L.find? (fun e => e.sid == sid)).map (assembleInit prfMap randMap) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.find?_cons]
    have hSid : (assembleInit prfMap randMap x).sid = x.sid := rfl
    rw [hSid]
    cases x.sid == sid
    · exact ih
    · rfl

theorem find?_map_assembleResp {S : Setup} (prfMap : List (Tag × DRKey))
    (randMap : List (Nat × DRKey)) (L : List (DefRespEntry S)) (sid : SessionId S) :
    (L.map (assembleResp prfMap randMap)).find? (fun r => r.sid == sid) =
      (L.find? (fun r => r.sid == sid)).map (assembleResp prfMap randMap) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.find?_cons]
    have hSid : (assembleResp prfMap randMap x).sid = x.sid := rfl
    rw [hSid]
    cases x.sid == sid
    · exact ih
    · rfl

theorem isKeyIndSessionTestable_assemble {S : Setup} (secb : Bool) (dst : DefState S)
    (prfMap : List (Tag × DRKey)) (randMap : List (Nat × DRKey)) (sid : SessionId S) :
    isKeyIndSessionTestable (assembleState secb dst prfMap randMap).base sid =
      isDefTestable dst sid := by
  unfold isKeyIndSessionTestable isDefTestable assembleState
  dsimp only
  rw [find?_map_assembleInit, find?_map_assembleResp]
  cases dst.sessions.find? (fun e => e.sid == sid) with
  | some e => rfl
  | none =>
    cases dst.respSessions.find? (fun r => r.sid == sid) with
    | some r => rfl
    | none => rfl

theorem keyIndPartnerRandKey?_assemble {S : Setup} (P : Primitives)
    (prfMap : List (Tag × DRKey)) (randMap : List (Nat × DRKey))
    (L : List (DefRespEntry S)) (s : DefInitEntry S) :
    keyIndPartnerRandKey? P (L.map (assembleResp prfMap randMap)) (assembleInit prfMap randMap s) =
      (L.find? (fun r => defPartner P s r)).map (fun r => lookupKey randMap r.randId) := by
  unfold keyIndPartnerRandKey?
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.find?_cons, keyIndPartner_assemble]
    cases defPartner P s x
    · exact ih
    · rfl

theorem find?_partner_assembleInit {S : Setup} (P : Primitives)
    (prfMap : List (Tag × DRKey)) (randMap : List (Nat × DRKey))
    (L : List (DefInitEntry S)) (r : DefRespEntry S) :
    (L.map (assembleInit prfMap randMap)).find? (fun s =>
        keyIndPartner P s (assembleResp prfMap randMap r)) =
      (L.find? (fun s => defPartner P s r)).map (assembleInit prfMap randMap) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.find?_cons, keyIndPartner_assemble]
    cases defPartner P x r <;> simp [ih]

/-! ## 3. Structural invariant `DefInv` and algebraic partnering / uniqueness lemmas -/

/-- Replay tuple tracked by `seenKyberBaseKeys` for a responder record `r`. -/
@[expose] def respReplayTuple {S : Setup} (r : DefRespEntry S) :
    Nat × UInt32 × UInt32 × Bytes :=
  (match respBundleIdx r.sid with | some (kB, _) => kB.val | none => 0,
   r.hdr.pqspkId, r.hdr.spkId, r.hdr.ekAPk)

/-- Complete structural invariant on `DefState S` (preserved unconditionally by `hndlDeferredImpl`). -/
structure DefInv (S : Setup) (P : Primitives) (tbl : HndlTables S) (dst : DefState S) : Prop where
  prins_wf : ∀ p ∈ dst.principals, p.2.secIKA0.length = 32 ∧ p.2.ikAPk = P.x25519Base p.2.secIKA0
  prins_nodup : (dst.principals.map Prod.fst).Nodup
  spks_wf : ∀ x ∈ dst.spkBundles,
    x.2.spkSk.length = 32 ∧ x.2.spkPk = P.x25519Base x.2.spkSk ∧
    ∃ (hu : x.1.1 < S.N_id) (hj : x.1.2 < S.N_recv),
      x.2.pqspkPk = (tbl.kemKeys (spkFlatIdx S ⟨x.1.1, hu⟩ ⟨x.1.2, hj⟩)).1
  spks_nodup : (dst.spkBundles.map Prod.fst).Nodup
  opks_wf : ∀ x ∈ dst.opkEntries, x.2.opkSk.length = 32 ∧ x.2.opkPk = P.x25519Base x.2.opkSk
  adv_wf : ∀ x ∈ dst.advKeys, x.1.length = 32 ∧ x.2 = P.x25519Base x.1
  sess_nodup : (dst.sessions.map (·.sid)).Nodup
  init_wf : ∀ s ∈ dst.sessions,
    ∃ (sSlot : Fin S.N_send_tot) (ikASk : Bytes),
      sendSlotIdx s.sid = some sSlot ∧
      ikASk.length = 32 ∧
      s.hdr.ikAPk = P.x25519Base ikASk ∧
      s.ekASk = tbl.ekSks sSlot ∧
      s.hdr.ekAPk = P.x25519Base (tbl.ekSks sSlot) ∧
      s.peerIkPk.length = 32 ∧
      s.peerSpkPk.length = 32 ∧
      (∀ pk, s.peerOpkPk? = some pk → pk.length = 32) ∧
      (∀ t, s.tag? = some t →
        ∃ b : Fin S.N_spk_tot,
          s.peerPqspkPk = (tbl.kemKeys b).1 ∧
          kemCtAt P tbl b sSlot = some s.hdr.kemCt ∧
          t = ((pairFlatIdx S b sSlot).val,
            buildDhPrefix
              (P.x25519 ikASk s.peerSpkPk)
              (P.x25519 (tbl.ekSks sSlot) s.peerIkPk)
              (P.x25519 (tbl.ekSks sSlot) s.peerSpkPk)
              (s.peerOpkPk?.map (P.x25519 (tbl.ekSks sSlot))))) ∧
      (s.pqspkHonest = true →
        ∃ (k : Fin S.N_id) (j : Fin S.N_recv) (e : PrincipalEntry),
          (k.val, e) ∈ dst.principals ∧
          P.pow8 s.peerIkPk = P.pow8 e.ikAPk ∧
          s.peerPqspkPk = (tbl.kemKeys (spkFlatIdx S k j)).1 ∧
          s.tag?.isSome = true)
  resp_wf : ∀ r ∈ dst.respSessions,
    ∃ (kB : Fin S.N_id) (j : Fin S.N_recv) (kE : PrincipalEntry) (bE : SpkBundleEntry)
      (opkSk? : Option Bytes),
      respBundleIdx r.sid = some (kB, j) ∧
      (kB.val, kE) ∈ dst.principals ∧
      ((kB.val, j.val), bE) ∈ dst.spkBundles ∧
      r.respIkPk = kE.ikAPk ∧
      r.spkPk = bE.spkPk ∧
      r.pqspkPk = bE.pqspkPk ∧
      r.hdr.spkId = UInt32.ofNat j.val ∧
      r.hdr.pqspkId = UInt32.ofNat j.val ∧
      r.hdr.ikAPk.length = 32 ∧
      r.hdr.ekAPk.length = 32 ∧
      P.isCanonical r.hdr.ekAPk = true ∧
      (kB.val, r.hdr.pqspkId, r.hdr.spkId, r.hdr.ekAPk) ∈ dst.seenKyberBaseKeys ∧
      (match opkSk?, r.opkPk? with
       | none, none => True
       | some sk, some pk => sk.length = 32 ∧ pk = P.x25519Base sk
       | _, _ => False) ∧
      r.tag? = (findHonestCtSlot S P tbl (spkFlatIdx S kB j) r.hdr.kemCt).map (fun sSlot =>
        ((pairFlatIdx S (spkFlatIdx S kB j) sSlot).val,
          buildDhPrefix
            (P.x25519 bE.spkSk r.hdr.ikAPk)
            (P.x25519 kE.secIKA0 r.hdr.ekAPk)
            (P.x25519 bE.spkSk r.hdr.ekAPk)
            (opkSk?.map (fun sk => P.x25519 sk r.hdr.ekAPk))))
  resp_replay_nodup : (dst.respSessions.map respReplayTuple).Nodup
  resp_sid_nodup : (dst.respSessions.map (·.sid)).Nodup
  resp_used_opk : ∀ r ∈ dst.respSessions, ∀ kB j o,
    r.sid = .recvOPK kB j o → (kB.val, j.val, o.val) ∈ dst.usedRecvOPK
  resp_used_noopk : ∀ r ∈ dst.respSessions, ∀ kB j l,
    r.sid = .recvNoOPK kB j l → (kB.val, j.val, l.val) ∈ dst.usedRecvNoOPK
  prfTags_nodup : dst.prfTags.Nodup
  init_tag_mem : ∀ s ∈ dst.sessions, ∀ t, s.tag? = some t → t ∈ dst.prfTags
  resp_tag_mem : ∀ r ∈ dst.respSessions, ∀ t, r.tag? = some t → t ∈ dst.prfTags
  exposed_mem : ∀ p ∈ dst.exposed, p.1 ∈ dst.prfTags
  tested_mem : ∀ p ∈ dst.tested, p.1 ∈ dst.prfTags
  exposed_src : ∀ p ∈ dst.exposed,
    (∃ s ∈ dst.sessions, s.tag? = some p.1 ∧ (s.fresh = false ∨ s.revealed = true)) ∨
    (∃ r ∈ dst.respSessions, r.tag? = some p.1 ∧ (r.senderHonest = false ∨ r.revealed = true))
  tested_src : ∀ p ∈ dst.tested,
    (∃ s ∈ dst.sessions, s.tag? = some p.1 ∧ s.tested = true) ∨
    (∃ r ∈ dst.respSessions, r.tag? = some p.1 ∧ r.tested = true)
  init_tested_in : ∀ s ∈ dst.sessions, s.tested = true → ∀ t, s.tag? = some t →
    (dst.tested.find? (fun p => p.1 == t)).isSome = true
  resp_tested_in : ∀ r ∈ dst.respSessions, r.tested = true → ∀ t, r.tag? = some t →
    (dst.tested.find? (fun p => p.1 == t)).isSome = true
  init_rid_lt : ∀ s ∈ dst.sessions, s.randId < dst.nextRid
  resp_rid_lt : ∀ r ∈ dst.respSessions, r.randId < dst.nextRid
  init_rid_inj : ∀ s₁ ∈ dst.sessions, ∀ s₂ ∈ dst.sessions, s₁.randId = s₂.randId → s₁ = s₂
  resp_rid_inj : ∀ r₁ ∈ dst.respSessions, ∀ r₂ ∈ dst.respSessions, r₁.randId = r₂.randId → r₁ = r₂
  init_resp_rid_iff : ∀ s ∈ dst.sessions, ∀ r ∈ dst.respSessions,
    s.randId = r.randId ↔ defPartner P s r = true

theorem defInv_empty (S : Setup) (P : Primitives) (tbl : HndlTables S) :
    DefInv S P tbl (DefState.empty S) where
  prins_wf := fun _ h => absurd h List.not_mem_nil
  prins_nodup := List.nodup_nil
  spks_wf := fun _ h => absurd h List.not_mem_nil
  spks_nodup := List.nodup_nil
  opks_wf := fun _ h => absurd h List.not_mem_nil
  adv_wf := fun _ h => absurd h List.not_mem_nil
  sess_nodup := List.nodup_nil
  init_wf := fun _ h => absurd h List.not_mem_nil
  resp_wf := fun _ h => absurd h List.not_mem_nil
  resp_replay_nodup := List.nodup_nil
  resp_sid_nodup := List.nodup_nil
  resp_used_opk := fun _ h => absurd h List.not_mem_nil
  resp_used_noopk := fun _ h => absurd h List.not_mem_nil
  prfTags_nodup := List.nodup_nil
  init_tag_mem := fun _ h => absurd h List.not_mem_nil
  resp_tag_mem := fun _ h => absurd h List.not_mem_nil
  exposed_mem := fun _ h => absurd h List.not_mem_nil
  tested_mem := fun _ h => absurd h List.not_mem_nil
  exposed_src := fun _ h => absurd h List.not_mem_nil
  tested_src := fun _ h => absurd h List.not_mem_nil
  init_tested_in := fun _ h => absurd h List.not_mem_nil
  resp_tested_in := fun _ h => absurd h List.not_mem_nil
  init_rid_lt := fun _ h => absurd h List.not_mem_nil
  resp_rid_lt := fun _ h => absurd h List.not_mem_nil
  init_rid_inj := fun _ h => absurd h List.not_mem_nil
  resp_rid_inj := fun _ h => absurd h List.not_mem_nil
  init_resp_rid_iff := fun _ h => absurd h List.not_mem_nil

/-- Generic uniqueness from `(L.map f).Nodup`. -/
theorem eq_of_mem_nodup_map {α β : Type} {f : α → β} {L : List α}
    (hNd : (L.map f).Nodup) {x y : α} (hx : x ∈ L) (hy : y ∈ L) (hEq : f x = f y) :
    x = y := by
  induction L with
  | nil => exact absurd hx List.not_mem_nil
  | cons a as ih =>
    simp only [List.map_cons, List.nodup_cons] at hNd
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd (List.mem_map.mpr ⟨y, hy', hEq.symm⟩) hNd.1
    · exact absurd (List.mem_map.mpr ⟨x, hx', hEq⟩) hNd.1
    · exact ih hNd.2 hx' hy'

theorem defInv_prins_unique {S : Setup} {P : Primitives} {tbl : HndlTables S} {dst : DefState S}
    (hInv : DefInv S P tbl dst) {k : Nat} {e₁ e₂ : PrincipalEntry}
    (h1 : (k, e₁) ∈ dst.principals) (h2 : (k, e₂) ∈ dst.principals) : e₁ = e₂ :=
  congrArg Prod.snd (eq_of_mem_nodup_map hInv.prins_nodup h1 h2 rfl)

theorem defInv_spks_unique {S : Setup} {P : Primitives} {tbl : HndlTables S} {dst : DefState S}
    (hInv : DefInv S P tbl dst) {k : Nat × Nat} {b₁ b₂ : SpkBundleEntry}
    (h1 : (k, b₁) ∈ dst.spkBundles) (h2 : (k, b₂) ∈ dst.spkBundles) : b₁ = b₂ :=
  congrArg Prod.snd (eq_of_mem_nodup_map hInv.spks_nodup h1 h2 rfl)

theorem defInv_resp_pqspkPk {S : Setup} {P : Primitives} {tbl : HndlTables S} {dst : DefState S}
    (hInv : DefInv S P tbl dst) {r : DefRespEntry S} (_hr : r ∈ dst.respSessions)
    {kB : Fin S.N_id} {j : Fin S.N_recv} {bE : SpkBundleEntry}
    (hb : ((kB.val, j.val), bE) ∈ dst.spkBundles) (hPk : r.pqspkPk = bE.pqspkPk) :
    r.pqspkPk = (tbl.kemKeys (spkFlatIdx S kB j)).1 := by
  obtain ⟨_, _, _, _, hTable⟩ := hInv.spks_wf ((kB.val, j.val), bE) hb
  rw [hPk, hTable]

/-- Forward partner equivalence: an honest-PQSPK initiator and its partnered responder carry the
exact same HKDF-PRF tag. -/
theorem defInv_forward_partner_tag {S : Setup} {P : Primitives} {tbl : HndlTables S}
    {dst : DefState S} (hWf : CryptoWellFormedPrimitivesδ P)
    (hNoPk : hasPkCollision tbl = false) (hNoCt : hasCtCollision P tbl = false)
    (hInv : DefInv S P tbl dst)
    {s : DefInitEntry S} (hs : s ∈ dst.sessions)
    {r : DefRespEntry S} (hr : r ∈ dst.respSessions)
    (hPq : s.pqspkHonest = true) (hPart : defPartner P s r = true) :
    s.tag? = r.tag? := by
  obtain ⟨sSlot, ikASk, _, _, hIkAPk, _, hEkAPk, hPeerIkLen, hPeerSpkLen, hPeerOpkLen,
    hSTag, hSPq⟩ := hInv.init_wf s hs
  obtain ⟨kB, j, kE, bE, opkSk?, _, hkEMem, hbEMem, hRespIk, hRespSpk, hRespPq, _, _,
    hRIkLen, _, _, _, hOpkMatch, hRTag⟩ := hInv.resp_wf r hr
  obtain ⟨_, _, _, _, _, _, hSTagSome⟩ := hSPq hPq
  cases hT : s.tag? with
  | none => simp [hT] at hSTagSome
  | some t =>
    obtain ⟨b_s, hSPqPk, hSCt, hTEq⟩ := hSTag t hT
    unfold defPartner at hPart
    simp only [Bool.and_eq_true, beq_iff_eq] at hPart
    rcases hPart with ⟨⟨⟨⟨⟨⟨hP1, hP2⟩, hP3⟩, hP4⟩, hP5⟩, hP6⟩, hP7⟩
    have hRPqTable := defInv_resp_pqspkPk hInv hr hbEMem hRespPq
    have hbEq : b_s = spkFlatIdx S kB j := by
      apply hasPkCollision_eq_false_imp hNoPk
      rw [← hSPqPk, ← hRPqTable]; exact hP6
    subst hbEq
    have hCtR : kemCtAt P tbl (spkFlatIdx S kB j) sSlot = some r.hdr.kemCt := by
      rw [← hP7]; exact hSCt
    have hSlotR := findHonestCtSlot_of_kemCtAt hNoCt hCtR
    rw [hRTag, hSlotR, Option.map_some, hTEq]
    congr 1; congr 1
    obtain ⟨_, hIkBBase⟩ := hInv.prins_wf (kB.val, kE) hkEMem
    obtain ⟨_, hSpkBase, _, _, _⟩ := hInv.spks_wf ((kB.val, j.val), bE) hbEMem
    have hDh1 : P.x25519 ikASk s.peerSpkPk = P.x25519 bE.spkSk r.hdr.ikAPk := by
      rw [hWf.x25519_pow8_congr ikASk s.peerSpkPk r.spkPk hPeerSpkLen
            (by rw [hRespSpk, hSpkBase]; exact hWf.x25519Base_len _) hP3,
          hRespSpk, hSpkBase, hWf.x25519_comm, ← hIkAPk]
      exact hWf.x25519_pow8_congr bE.spkSk s.hdr.ikAPk r.hdr.ikAPk
        (by rw [hIkAPk]; exact hWf.x25519Base_len _) hRIkLen hP1
    have hDh2 : P.x25519 (tbl.ekSks sSlot) s.peerIkPk = P.x25519 kE.secIKA0 r.hdr.ekAPk := by
      rw [hWf.x25519_pow8_congr (tbl.ekSks sSlot) s.peerIkPk r.respIkPk hPeerIkLen
            (by rw [hRespIk, hIkBBase]; exact hWf.x25519Base_len _) hP2,
          hRespIk, hIkBBase, hWf.x25519_comm, ← hEkAPk, hP5]
    have hDh3 : P.x25519 (tbl.ekSks sSlot) s.peerSpkPk = P.x25519 bE.spkSk r.hdr.ekAPk := by
      rw [hWf.x25519_pow8_congr (tbl.ekSks sSlot) s.peerSpkPk r.spkPk hPeerSpkLen
            (by rw [hRespSpk, hSpkBase]; exact hWf.x25519Base_len _) hP3,
          hRespSpk, hSpkBase, hWf.x25519_comm, ← hEkAPk, hP5]
    have hDh4 : s.peerOpkPk?.map (P.x25519 (tbl.ekSks sSlot)) =
        opkSk?.map (fun sk => P.x25519 sk r.hdr.ekAPk) := by
      cases hOpkS : s.peerOpkPk? <;> cases hOpkR : r.opkPk? <;> cases hSkR : opkSk?
      · rfl
      · simp [hOpkR, hSkR] at hOpkMatch
      · simp [hOpkS, hOpkR] at hP4
      · simp [hOpkS, hOpkR] at hP4
      · simp [hOpkS, hOpkR] at hP4
      · simp [hOpkS, hOpkR] at hP4
      · simp [hOpkR, hSkR] at hOpkMatch
      · rename_i pkS pkR skR
        simp only [hOpkR, hSkR] at hOpkMatch
        simp only [hOpkS, hOpkR, Option.map_some, Option.some.injEq] at hP4
        simp only [Option.map_some, Option.some.injEq]
        rw [hWf.x25519_pow8_congr (tbl.ekSks sSlot) pkS pkR (hPeerOpkLen pkS hOpkS)
              (by rw [hOpkMatch.2]; exact hWf.x25519Base_len _) hP4,
            hOpkMatch.2, hWf.x25519_comm, ← hEkAPk, hP5]
    rw [hDh1, hDh2, hDh3, hDh4]

/-- Backward partner equivalence: if an honest-PQSPK initiator `s` and a responder `r` share the
same HKDF-PRF tag `t`, then `defPartner P s r = true`. -/
theorem defInv_backward_partner_tag {S : Setup} {P : Primitives} {tbl : HndlTables S}
    {dst : DefState S} (hWf : CryptoWellFormedPrimitivesδ P) (hVal : ValidHndlTables S tbl)
    (hNoPk : hasPkCollision tbl = false) (hInv : DefInv S P tbl dst)
    {s : DefInitEntry S} (hs : s ∈ dst.sessions)
    {r : DefRespEntry S} (hr : r ∈ dst.respSessions)
    (hPq : s.pqspkHonest = true) {t : Tag}
    (hSTag : s.tag? = some t) (hRTag : r.tag? = some t) :
    defPartner P s r = true := by
  obtain ⟨sSlot, ikASk, _, hIkALen, hIkAPk, _, hEkAPk, hPeerIkLen, hPeerSpkLen, hPeerOpkLen,
    hSWfTag, hSPq⟩ := hInv.init_wf s hs
  obtain ⟨kB, j, kE, bE, opkSk?, _, hkEMem, hbEMem, hRespIk, hRespSpk, hRespPq, _, _,
    hRIkLen, hREkLen, hRCan, _, hOpkMatch, hRWfTag⟩ := hInv.resp_wf r hr
  obtain ⟨b_s, hSPqPk, hSCt, hTEqS⟩ := hSWfTag t hSTag
  rw [hRWfTag] at hRTag
  cases hSlotR : findHonestCtSlot S P tbl (spkFlatIdx S kB j) r.hdr.kemCt with
  | none => simp [hSlotR] at hRTag
  | some sSlotR =>
    simp only [hSlotR, Option.map_some, Option.some.injEq] at hRTag
    have hPairEq : pairFlatIdx S b_s sSlot = pairFlatIdx S (spkFlatIdx S kB j) sSlotR := by
      apply Fin.ext
      have h1 := congrArg Prod.fst (hTEqS.symm.trans hRTag.symm)
      exact h1
    obtain ⟨hbEq, hsSlotEq⟩ := pairFlatIdx_inj S b_s (spkFlatIdx S kB j) sSlot sSlotR hPairEq
    subst hbEq; subst hsSlotEq
    have hDhPfxEq := congrArg Prod.snd (hTEqS.symm.trans hRTag.symm)
    obtain ⟨hDh1, hDh2, hDh3, hDh4⟩ := buildDhPrefix_inj
      (hWf.x25519_len _ _) (hWf.x25519_len _ _) (hWf.x25519_len _ _)
      (fun d hd => by
        cases hO : s.peerOpkPk? <;> simp [hO] at hd
        rw [← hd]; exact hWf.x25519_len _ _)
      (hWf.x25519_len _ _) (hWf.x25519_len _ _) (hWf.x25519_len _ _)
      (fun d hd => by
        cases hO : opkSk? <;> simp [hO] at hd
        rw [← hd]; exact hWf.x25519_len _ _)
      hDhPfxEq
    obtain ⟨hkBLen, hIkBBase⟩ := hInv.prins_wf (kB.val, kE) hkEMem
    obtain ⟨hSpkBLen, hSpkBase, _, _, _⟩ := hInv.spks_wf ((kB.val, j.val), bE) hbEMem
    have hEkSLen : (tbl.ekSks sSlot).length = 32 := hVal.2.1 sSlot
    -- 1. peerPqspkPk = pqspkPk
    have hP6 : s.peerPqspkPk = r.pqspkPk := by
      rw [hSPqPk, defInv_resp_pqspkPk hInv hr hbEMem hRespPq]
    -- 2. kemCt = kemCt
    have hP7 : s.hdr.kemCt = r.hdr.kemCt := by
      have hCtR := findHonestCtSlot_eq_some_imp hSlotR
      exact Option.some.inj (hSCt.symm.trans hCtR)
    -- 3. pow8 peerIkPk = pow8 respIkPk
    have hP2 : P.pow8 s.peerIkPk = P.pow8 r.respIkPk := by
      obtain ⟨k0, j0, e0, he0Mem, hPow0, hPq0, _⟩ := hSPq hPq
      have hIdxEq : spkFlatIdx S k0 j0 = spkFlatIdx S kB j :=
        hasPkCollision_eq_false_imp hNoPk (hPq0.symm.trans hSPqPk)
      obtain ⟨hkEq, _⟩ := spkFlatIdx_inj S k0 kB j0 j hIdxEq
      subst hkEq
      have heEq : e0 = kE := defInv_prins_unique hInv he0Mem hkEMem
      rw [hPow0, heEq, hRespIk]
    -- 4. ekAPk = r.hdr.ekAPk
    have hP5 : s.hdr.ekAPk = r.hdr.ekAPk := by
      have hDh2' : P.x25519 kE.secIKA0 s.hdr.ekAPk = P.x25519 kE.secIKA0 r.hdr.ekAPk := by
        rw [hEkAPk, ← hWf.x25519_comm, ← hIkBBase, ← hRespIk]
        rw [← hWf.x25519_pow8_congr (tbl.ekSks sSlot) s.peerIkPk r.respIkPk
              hPeerIkLen (by rw [hRespIk, hIkBBase]; exact hWf.x25519Base_len _) hP2]
        exact hDh2
      have hPowEk : P.pow8 s.hdr.ekAPk = P.pow8 r.hdr.ekAPk :=
        hWf.x25519_inj_pow8 kE.secIKA0 s.hdr.ekAPk r.hdr.ekAPk hkBLen
          (by rw [hEkAPk]; exact hWf.x25519Base_len _) hREkLen hDh2'
      exact hWf.canon_pow8_inj _ _ (by rw [hEkAPk]; exact hWf.canon_base _) hRCan hPowEk
    -- 5. pow8 peerSpkPk = pow8 r.spkPk
    have hP3 : P.pow8 s.peerSpkPk = P.pow8 r.spkPk := by
      have hDh3' : P.x25519 (tbl.ekSks sSlot) s.peerSpkPk =
          P.x25519 (tbl.ekSks sSlot) r.spkPk := by
        rw [hDh3, ← hP5, hEkAPk, hWf.x25519_comm, ← hSpkBase, ← hRespSpk]
      exact hWf.x25519_inj_pow8 (tbl.ekSks sSlot) s.peerSpkPk r.spkPk hEkSLen
        hPeerSpkLen (by rw [hRespSpk, hSpkBase]; exact hWf.x25519Base_len _) hDh3'
    -- 6. pow8 s.hdr.ikAPk = pow8 r.hdr.ikAPk
    have hP1 : P.pow8 s.hdr.ikAPk = P.pow8 r.hdr.ikAPk := by
      have hDh1' : P.x25519 bE.spkSk s.hdr.ikAPk = P.x25519 bE.spkSk r.hdr.ikAPk := by
        rw [hIkAPk, ← hWf.x25519_comm, ← hSpkBase, ← hRespSpk]
        rw [← hWf.x25519_pow8_congr ikASk s.peerSpkPk r.spkPk
              hPeerSpkLen (by rw [hRespSpk, hSpkBase]; exact hWf.x25519Base_len _) hP3]
        exact hDh1
      exact hWf.x25519_inj_pow8 bE.spkSk s.hdr.ikAPk r.hdr.ikAPk hSpkBLen
        (by rw [hIkAPk]; exact hWf.x25519Base_len _) hRIkLen hDh1'
    -- 7. peerOpkPk?.map pow8 = r.opkPk?.map pow8
    have hP4 : s.peerOpkPk?.map P.pow8 = r.opkPk?.map P.pow8 := by
      cases hOpkS : s.peerOpkPk? <;> cases hOpkR : r.opkPk? <;> cases hSkR : opkSk?
      · rfl
      · simp [hOpkR, hSkR] at hOpkMatch
      · simp [hOpkR, hSkR] at hOpkMatch
      · simp [hOpkS, hSkR] at hDh4
      · simp [hOpkS, hSkR] at hDh4
      · simp [hOpkR, hSkR] at hOpkMatch
      · simp [hOpkR, hSkR] at hOpkMatch
      · rename_i pkS pkR skR
        simp only [hOpkR, hSkR] at hOpkMatch
        simp only [hOpkS, hSkR, Option.map_some, Option.some.injEq] at hDh4
        simp only [Option.map_some, Option.some.injEq]
        have hDh4' : P.x25519 (tbl.ekSks sSlot) pkS = P.x25519 (tbl.ekSks sSlot) pkR := by
          rw [hDh4, ← hP5, hEkAPk, hWf.x25519_comm, ← hOpkMatch.2]
        exact hWf.x25519_inj_pow8 (tbl.ekSks sSlot) pkS pkR hEkSLen
          (hPeerOpkLen pkS hOpkS) (by rw [hOpkMatch.2]; exact hWf.x25519Base_len _) hDh4'
    unfold defPartner
    simp [hP1, hP2, hP3, hP4, hP5, hP6, hP7]

/-- Initiator tag injectivity: distinct initiators have distinct `sSlot`, hence distinct tags. -/
theorem defInv_init_tag_inj {S : Setup} {P : Primitives} {tbl : HndlTables S} {dst : DefState S}
    (hInv : DefInv S P tbl dst) {s₁ s₂ : DefInitEntry S}
    (h1 : s₁ ∈ dst.sessions) (h2 : s₂ ∈ dst.sessions) {t : Tag}
    (ht1 : s₁.tag? = some t) (ht2 : s₂.tag? = some t) : s₁ = s₂ := by
  obtain ⟨sSlot₁, _, hSlot₁, _, _, _, _, _, _, _, hTag₁, _⟩ := hInv.init_wf s₁ h1
  obtain ⟨sSlot₂, _, hSlot₂, _, _, _, _, _, _, _, hTag₂, _⟩ := hInv.init_wf s₂ h2
  obtain ⟨b₁, _, _, hEq₁⟩ := hTag₁ t ht1
  obtain ⟨b₂, _, _, hEq₂⟩ := hTag₂ t ht2
  have hPair : pairFlatIdx S b₁ sSlot₁ = pairFlatIdx S b₂ sSlot₂ :=
    Fin.ext (congrArg Prod.fst (hEq₁.symm.trans hEq₂))
  have hSlotEq : sSlot₁ = sSlot₂ := (pairFlatIdx_inj S b₁ b₂ sSlot₁ sSlot₂ hPair).2
  have hSidEq : s₁.sid = s₂.sid := sendSlotIdx_inj hSlot₁ (hSlotEq ▸ hSlot₂)
  exact eq_of_mem_nodup_map hInv.sess_nodup h1 h2 hSidEq

/-- Responder tag injectivity: distinct responders cannot produce the same HKDF-PRF tag (would
force equal `(kB, pqspkId, spkId, ekAPk)` contradicting `resp_replay_nodup`). -/
theorem defInv_resp_tag_inj {S : Setup} {P : Primitives} {tbl : HndlTables S} {dst : DefState S}
    (hWf : CryptoWellFormedPrimitivesδ P) (hInv : DefInv S P tbl dst)
    {r₁ r₂ : DefRespEntry S} (h1 : r₁ ∈ dst.respSessions) (h2 : r₂ ∈ dst.respSessions) {t : Tag}
    (ht1 : r₁.tag? = some t) (ht2 : r₂.tag? = some t) : r₁ = r₂ := by
  obtain ⟨kB₁, j₁, kE₁, _, opkSk₁?, hRB₁, hk₁, _, _, _, _, hSpkId₁, hPqId₁, _, hEkLen₁,
    hCan₁, _, _, hTag₁⟩ := hInv.resp_wf r₁ h1
  obtain ⟨kB₂, j₂, kE₂, _, opkSk₂?, hRB₂, hk₂, _, _, _, _, hSpkId₂, hPqId₂, _, hEkLen₂,
    hCan₂, _, _, hTag₂⟩ := hInv.resp_wf r₂ h2
  rw [hTag₁] at ht1; rw [hTag₂] at ht2
  cases hS₁ : findHonestCtSlot S P tbl (spkFlatIdx S kB₁ j₁) r₁.hdr.kemCt with
  | none => simp [hS₁] at ht1
  | some s₁ =>
    cases hS₂ : findHonestCtSlot S P tbl (spkFlatIdx S kB₂ j₂) r₂.hdr.kemCt with
    | none => simp [hS₂] at ht2
    | some s₂ =>
      simp only [hS₁, Option.map_some, Option.some.injEq] at ht1
      simp only [hS₂, Option.map_some, Option.some.injEq] at ht2
      have hPair : pairFlatIdx S (spkFlatIdx S kB₁ j₁) s₁ =
          pairFlatIdx S (spkFlatIdx S kB₂ j₂) s₂ :=
        Fin.ext (congrArg Prod.fst (ht1.trans ht2.symm))
      have hBIdx := (pairFlatIdx_inj S _ _ _ _ hPair).1
      obtain ⟨hkEq, hjEq⟩ := spkFlatIdx_inj S kB₁ kB₂ j₁ j₂ hBIdx
      subst hkEq; subst hjEq
      have hkEEq : kE₁ = kE₂ := defInv_prins_unique hInv hk₁ hk₂
      subst hkEEq
      have hDhEq := congrArg Prod.snd (ht1.trans ht2.symm)
      obtain ⟨_, hDh2, _, _⟩ := buildDhPrefix_inj
        (hWf.x25519_len _ _) (hWf.x25519_len _ _) (hWf.x25519_len _ _)
        (fun d hd => by cases hO : opkSk₁? <;> simp [hO] at hd; rw [← hd]; exact hWf.x25519_len _ _)
        (hWf.x25519_len _ _) (hWf.x25519_len _ _) (hWf.x25519_len _ _)
        (fun d hd => by cases hO : opkSk₂? <;> simp [hO] at hd; rw [← hd]; exact hWf.x25519_len _ _)
        hDhEq
      obtain ⟨hkLen, _⟩ := hInv.prins_wf (kB₁.val, kE₁) hk₁
      have hPowEk := hWf.x25519_inj_pow8 kE₁.secIKA0 r₁.hdr.ekAPk r₂.hdr.ekAPk
        hkLen hEkLen₁ hEkLen₂ hDh2
      have hEkEq := hWf.canon_pow8_inj _ _ hCan₁ hCan₂ hPowEk
      have hRepEq : respReplayTuple r₁ = respReplayTuple r₂ := by
        unfold respReplayTuple
        rw [hRB₁, hRB₂, hPqId₁, hPqId₂, hSpkId₁, hSpkId₂, hEkEq]
      exact eq_of_mem_nodup_map hInv.resp_replay_nodup h1 h2 hRepEq

/-- At most one initiator in `dst.sessions` can partner with a given responder `r`. -/
theorem defInv_init_partner_inj {S : Setup} {P : Primitives} {tbl : HndlTables S} {dst : DefState S}
    (hNoEk : hasEkCollision P tbl = false) (hInv : DefInv S P tbl dst)
    {s₁ s₂ : DefInitEntry S} {r : DefRespEntry S}
    (h1 : s₁ ∈ dst.sessions) (h2 : s₂ ∈ dst.sessions)
    (hp1 : defPartner P s₁ r = true) (hp2 : defPartner P s₂ r = true) : s₁ = s₂ := by
  obtain ⟨sSlot₁, _, hSlot₁, _, _, _, hEk₁, _, _, _, _, _⟩ := hInv.init_wf s₁ h1
  obtain ⟨sSlot₂, _, hSlot₂, _, _, _, hEk₂, _, _, _, _, _⟩ := hInv.init_wf s₂ h2
  unfold defPartner at hp1 hp2
  simp only [Bool.and_eq_true, beq_iff_eq] at hp1 hp2
  have hEkEq : P.x25519Base (tbl.ekSks sSlot₁) = P.x25519Base (tbl.ekSks sSlot₂) := by
    rw [← hEk₁, ← hEk₂, hp1.1.1.2, hp2.1.1.2]
  have hSlotEq := hasEkCollision_eq_false_imp hNoEk hEkEq
  have hSidEq := sendSlotIdx_inj hSlot₁ (hSlotEq ▸ hSlot₂)
  exact eq_of_mem_nodup_map hInv.sess_nodup h1 h2 hSidEq

/-- At most one responder in `dst.respSessions` can partner with a given initiator `s`. -/
theorem defInv_resp_partner_inj {S : Setup} {P : Primitives} {tbl : HndlTables S} {dst : DefState S}
    (hNoPk : hasPkCollision tbl = false) (hInv : DefInv S P tbl dst)
    {s : DefInitEntry S} {r₁ r₂ : DefRespEntry S}
    (h1 : r₁ ∈ dst.respSessions) (h2 : r₂ ∈ dst.respSessions)
    (hp1 : defPartner P s r₁ = true) (hp2 : defPartner P s r₂ = true) : r₁ = r₂ := by
  obtain ⟨kB₁, j₁, _, bE₁, _, hRB₁, _, hb₁, _, _, hPq₁, hSpkId₁, hPqId₁, _, _, _, _, _, _⟩ :=
    hInv.resp_wf r₁ h1
  obtain ⟨kB₂, j₂, _, bE₂, _, hRB₂, _, hb₂, _, _, hPq₂, hSpkId₂, hPqId₂, _, _, _, _, _, _⟩ :=
    hInv.resp_wf r₂ h2
  unfold defPartner at hp1 hp2
  simp only [Bool.and_eq_true, beq_iff_eq] at hp1 hp2
  have hPk1 := defInv_resp_pqspkPk hInv h1 hb₁ hPq₁
  have hPk2 := defInv_resp_pqspkPk hInv h2 hb₂ hPq₂
  have hBIdx : spkFlatIdx S kB₁ j₁ = spkFlatIdx S kB₂ j₂ :=
    hasPkCollision_eq_false_imp hNoPk (by rw [← hPk1, ← hPk2, ← hp1.1.2, ← hp2.1.2])
  obtain ⟨hkEq, hjEq⟩ := spkFlatIdx_inj S kB₁ kB₂ j₁ j₂ hBIdx
  subst hkEq; subst hjEq
  have hEkEq : r₁.hdr.ekAPk = r₂.hdr.ekAPk := hp1.1.1.2.symm.trans hp2.1.1.2
  have hRepEq : respReplayTuple r₁ = respReplayTuple r₂ := by
    unfold respReplayTuple
    rw [hRB₁, hRB₂, hPqId₁, hPqId₂, hSpkId₁, hSpkId₂, hEkEq]
  exact eq_of_mem_nodup_map hInv.resp_replay_nodup h1 h2 hRepEq

/-- While `isDeadDef = false`, any tag in `dst.exposed` is absent from `dst.tested`. -/
theorem defInv_exposed_tested_disjoint {S : Setup} {P : Primitives} {tbl : HndlTables S}
    {dst : DefState S} (hWf : CryptoWellFormedPrimitivesδ P) (hVal : ValidHndlTables S tbl)
    (hNoPk : hasPkCollision tbl = false) (hInv : DefInv S P tbl dst)
    (hAlive : isDeadDef P tbl dst = false) {t : Tag}
    (hExp : (dst.exposed.find? (fun p => p.1 == t)).isSome = true) :
    dst.tested.find? (fun p => p.1 == t) = none := by
  cases hTst : dst.tested.find? (fun p => p.1 == t) with
  | none => rfl
  | some pt =>
    exfalso
    cases hEx : dst.exposed.find? (fun p => p.1 == t) with
    | none => simp [hEx] at hExp
    | some pe =>
      have hpeMem := List.mem_of_find?_eq_some hEx
      have hpeKey : pe.1 = t := by simpa using List.find?_some hEx
      have hptMem := List.mem_of_find?_eq_some hTst
      have hptKey : pt.1 = t := by simpa using List.find?_some hTst
      have hNotDead : isDeadDef P tbl dst ≠ true := by rw [hAlive]; decide
      have hExpSrc := hInv.exposed_src pe hpeMem
      have hTstSrc := hInv.tested_src pt hptMem
      rw [hpeKey] at hExpSrc; rw [hptKey] at hTstSrc
      rcases hTstSrc with ⟨sT, hsTMem, hsTTag, hsTTest⟩ | ⟨rT, hrTMem, hrTTag, hrTTest⟩
      · have hsTDead : !sT.fresh = false ∧ !sT.pqspkHonest = false ∧ sT.revealed = false ∧
            ∀ r ∈ dst.respSessions, defPartner P sT r = true →
              r.senderHonest = true ∧ r.revealed = false := by
          unfold isDeadDef at hAlive
          simp only [Bool.or_eq_false_iff, List.any_eq_false, List.any_eq_true, Bool.and_eq_true,
            Bool.or_eq_true, Bool.not_eq_true'] at hAlive
          have hS := hAlive.1 sT hsTMem
          have h1 : ¬((sT.fresh = false ∨ sT.pqspkHonest = false ∨ sT.revealed = true) ∨
              ∃ r ∈ dst.respSessions, defPartner P sT r = true ∧
                (r.senderHonest = false ∨ r.revealed = true)) := by
            intro hBad; apply hS; exact ⟨hsTTest, by
              rcases hBad with (h1 | h2 | h3) | ⟨r, hr, hp, hb⟩
              · left; left; left; exact h1
              · left; left; right; exact h2
              · left; right; exact h3
              · right; exact ⟨r, hr, hp, hb⟩⟩
          refine ⟨?_, ?_, ?_, fun r hr hp => ?_⟩
          · cases hF : sT.fresh
            · exact absurd (Or.inl (Or.inl hF)) h1
            · rfl
          · cases hPq : sT.pqspkHonest
            · exact absurd (Or.inl (Or.inr (Or.inl hPq))) h1
            · rfl
          · cases hRev : sT.revealed
            · rfl
            · exact absurd (Or.inl (Or.inr (Or.inr hRev))) h1
          · constructor
            · cases hSH : r.senderHonest
              · exact absurd (Or.inr ⟨r, hr, hp, Or.inl hSH⟩) h1
              · rfl
            · cases hRR : r.revealed
              · rfl
              · exact absurd (Or.inr ⟨r, hr, hp, Or.inr hRR⟩) h1
        have hsTFresh : sT.fresh = true := by simpa using hsTDead.1
        have hsTPq : sT.pqspkHonest = true := by simpa using hsTDead.2.1
        have hsTNotRev : sT.revealed = false := hsTDead.2.2.1
        rcases hExpSrc with ⟨sE, hsEMem, hsETag, hsEBad⟩ | ⟨rE, hrEMem, hrETag, hrEBad⟩
        · have hEq := defInv_init_tag_inj hInv hsEMem hsTMem hsETag hsTTag
          subst hEq
          rcases hsEBad with hF | hR
          · exact absurd hsTFresh (by rw [hF]; decide)
          · exact absurd hsTNotRev (by rw [hR]; decide)
        · have hPart := defInv_backward_partner_tag hWf hVal hNoPk hInv hsTMem hrEMem
            hsTPq hsTTag hrETag
          have ⟨hSH, hNR⟩ := hsTDead.2.2.2 rE hrEMem hPart
          rcases hrEBad with hF | hR
          · exact absurd hSH (by rw [hF]; decide)
          · exact absurd hNR (by rw [hR]; decide)
      · unfold isDeadDef at hAlive
        simp only [Bool.or_eq_false_iff, List.any_eq_false, List.any_eq_true, Bool.and_eq_true,
          Bool.or_eq_true, Bool.not_eq_true'] at hAlive
        have hR := hAlive.2 rT hrTMem
        have hRNot : ¬((rT.senderHonest = false ∨ rT.revealed = true ∨
            (respTagSlot? P tbl rT.sid rT.hdr.kemCt).isNone = true) ∨
            (∃ s ∈ dst.sessions, defPartner P s rT = true ∧
              (s.revealed = true ∨ s.fresh = false ∨ s.pqspkHonest = false)) ∨
            (∃ s ∈ dst.sessions,
              (sendSlotIdx s.sid == respTagSlot? P tbl rT.sid rT.hdr.kemCt) = true ∧
              s.pqspkHonest = false)) := by
          intro hBad; apply hR; exact ⟨hrTTest, by
            rcases hBad with (h1 | h2 | h3) | ⟨s, hs, hp, hb⟩ | ⟨s, hs, hsl, hnp⟩
            · left; left; left; left; exact h1
            · left; left; left; right; exact h2
            · left; left; right; exact h3
            · left; right; exact ⟨s, hs, hp, by
                rcases hb with h1 | h2 | h3
                · left; left; exact h1
                · left; right; exact h2
                · right; exact h3⟩
            · right; exact ⟨s, hs, hsl, hnp⟩⟩
        rcases hExpSrc with ⟨sE, hsEMem, hsETag, hsEBad⟩ | ⟨rE, hrEMem, hrETag, hrEBad⟩
        · obtain ⟨sSlotE, _, hSlotE, _, _, _, _, _, _, _, hSTagE, _⟩ := hInv.init_wf sE hsEMem
          obtain ⟨bE, _, _, hTEqE⟩ := hSTagE t hsETag
          obtain ⟨kB, j, _, _, _, hRB, _, _, _, _, _, _, _, _, _, _, _, _, hRTagWf⟩ :=
            hInv.resp_wf rT hrTMem
          rw [hRTagWf] at hrTTag
          cases hSlotR : findHonestCtSlot S P tbl (spkFlatIdx S kB j) rT.hdr.kemCt with
          | none => simp [hSlotR] at hrTTag
          | some sSlotR =>
            simp only [hSlotR, Option.map_some, Option.some.injEq] at hrTTag
            have hPair : pairFlatIdx S bE sSlotE = pairFlatIdx S (spkFlatIdx S kB j) sSlotR :=
              Fin.ext (congrArg Prod.fst (hTEqE.symm.trans hrTTag.symm))
            have hSlotEq : sSlotE = sSlotR := (pairFlatIdx_inj S _ _ _ _ hPair).2
            have hRespSlot : respTagSlot? P tbl rT.sid rT.hdr.kemCt = some sSlotR := by
              unfold respTagSlot?; rw [hRB]; exact hSlotR
            have hsEPq : sE.pqspkHonest = true := by
              cases hP : sE.pqspkHonest
              · exfalso; apply hRNot; right; right
                refine ⟨sE, hsEMem, ?_, hP⟩
                rw [hSlotE, hRespSlot, hSlotEq]; simp
              · rfl
            have hPart := defInv_backward_partner_tag hWf hVal hNoPk hInv hsEMem hrTMem
              hsEPq hsETag (by rw [hRTagWf, hSlotR]; exact congrArg some hrTTag)
            apply hRNot; right; left
            refine ⟨sE, hsEMem, hPart, ?_⟩
            rcases hsEBad with hF | hRev
            · right; left; exact hF
            · left; exact hRev
        · have hEq := defInv_resp_tag_inj hWf hInv hrEMem hrTMem hrETag hrTTag
          subst hEq
          rcases hrEBad with hF | hRev
          · exact hRNot (Or.inl (Or.inl hF))
          · exact hRNot (Or.inl (Or.inr (Or.inl hRev)))

/-! ## 4. `randKnownFalse` lookup lemmas while `isDeadDef = false` -/

private theorem find?_filterMap_eq_none {α β : Type} {f : α → Option β} {p : β → Bool}
    {L : List α} (h : ∀ a ∈ L, ∀ b, f a = some b → p b = false) :
    (L.filterMap f).find? p = none := by
  rw [List.find?_eq_none]
  intro b hb
  rcases List.mem_filterMap.mp hb with ⟨a, ha, hfa⟩
  simp [h a ha b hfa]

private theorem find?_filterMap_eq_some_of_unique {α β : Type} {f : α → Option β} {p : β → Bool}
    {L : List α} {b₀ : β}
    (hMem : ∃ a ∈ L, f a = some b₀) (hp : p b₀ = true)
    (hUniq : ∀ a ∈ L, ∀ b, f a = some b → p b = true → b = b₀) :
    (L.filterMap f).find? p = some b₀ := by
  cases hF : (L.filterMap f).find? p with
  | none =>
    rw [List.find?_eq_none] at hF
    rcases hMem with ⟨a, ha, hfa⟩
    have hbMem : b₀ ∈ L.filterMap f := List.mem_filterMap.mpr ⟨a, ha, hfa⟩
    exact absurd hp (by simpa using hF b₀ hbMem)
  | some b =>
    have hbMem := List.mem_of_find?_eq_some hF
    have hpb := List.find?_some hF
    rcases List.mem_filterMap.mp hbMem with ⟨a, ha, hfa⟩
    rw [hUniq a ha b hfa hpb]

theorem randKnownFalse_find_of_tested_init {S : Setup} {P : Primitives} {tbl : HndlTables S}
    {dst : DefState S} (hInv : DefInv S P tbl dst)
    {s : DefInitEntry S} (hs : s ∈ dst.sessions) (hT : s.tested = true)
    {t : Tag} (hTag : s.tag? = some t) {dk : DRKey}
    (hFindT : dst.tested.find? (fun p => p.1 == t) = some (t, dk)) :
    (randKnownFalse dst).find? (fun p => p.1 == s.randId) = some (s.randId, dk) := by
  unfold randKnownFalse
  rw [List.find?_append]
  have hLeft : (dst.sessions.filterMap fun s' =>
      if s'.tested then
        match s'.tag? with
        | some t' => (dst.tested.find? (fun p => p.1 == t')).map (fun p => (s'.randId, p.2))
        | none => none
      else none).find? (fun p => p.1 == s.randId) = some (s.randId, dk) := by
    refine find?_filterMap_eq_some_of_unique
      ⟨s, hs, by simp [hT, hTag, hFindT]⟩ (by simp) ?_
    intro s' hs' b hfb hpb
    have hRidEq : b.1 = s.randId := beq_iff_eq.mp hpb
    by_cases hT' : s'.tested = true
    · simp only [hT', ↓reduceIte] at hfb
      cases hTag' : s'.tag? with
      | none => simp [hTag'] at hfb
      | some t' =>
        simp only [hTag', Option.map_eq_some_iff] at hfb
        rcases hfb with ⟨p, hp, rfl⟩
        have hsEq : s' = s := hInv.init_rid_inj s' hs' s hs hRidEq
        subst hsEq
        have htEq : t' = t := Option.some.inj (hTag'.symm.trans hTag)
        subst htEq
        rw [hFindT, Option.some.injEq] at hp
        rw [← hp]
    · simp [hT'] at hfb
  rw [hLeft]; rfl

theorem randKnownFalse_find_of_tested_resp {S : Setup} {P : Primitives} {tbl : HndlTables S}
    {dst : DefState S} (hWf : CryptoWellFormedPrimitivesδ P)
    (hNoPk : hasPkCollision tbl = false) (hNoCt : hasCtCollision P tbl = false)
    (hInv : DefInv S P tbl dst) (hAlive : isDeadDef P tbl dst = false)
    {r : DefRespEntry S} (hr : r ∈ dst.respSessions) (hT : r.tested = true)
    {t : Tag} (hTag : r.tag? = some t) {dk : DRKey}
    (hFindT : dst.tested.find? (fun p => p.1 == t) = some (t, dk)) :
    (randKnownFalse dst).find? (fun p => p.1 == r.randId) = some (r.randId, dk) := by
  unfold randKnownFalse
  rw [List.find?_append]
  cases hLeft : (dst.sessions.filterMap fun s' =>
      if s'.tested then
        match s'.tag? with
        | some t' => (dst.tested.find? (fun p => p.1 == t')).map (fun p => (s'.randId, p.2))
        | none => none
      else none).find? (fun p => p.1 == r.randId) with
  | some b =>
    have hbMem := List.mem_of_find?_eq_some hLeft
    have hpb := List.find?_some hLeft
    rcases List.mem_filterMap.mp hbMem with ⟨s', hs', hfb⟩
    by_cases hT' : s'.tested = true
    · simp only [hT', ↓reduceIte] at hfb
      cases hTag' : s'.tag? with
      | none => simp [hTag'] at hfb
      | some t' =>
        simp only [hTag', Option.map_eq_some_iff] at hfb
        rcases hfb with ⟨p, hp, rfl⟩
        have hRidEq : s'.randId = r.randId := beq_iff_eq.mp hpb
        have hPart : defPartner P s' r = true := (hInv.init_resp_rid_iff s' hs' r hr).mp hRidEq
        have hsPq : s'.pqspkHonest = true := by
          cases hPq : s'.pqspkHonest
          · exfalso
            unfold isDeadDef at hAlive
            simp only [Bool.or_eq_false_iff, List.any_eq_false, Bool.and_eq_true,
              Bool.or_eq_true, Bool.not_eq_true'] at hAlive
            exact hAlive.1 s' hs' ⟨hT', Or.inl (Or.inl (Or.inr hPq))⟩
          · rfl
        have hTagEq := defInv_forward_partner_tag hWf hNoPk hNoCt hInv hs' hr hsPq hPart
        have htEq : t' = t := Option.some.inj (hTag'.symm.trans (hTagEq.trans hTag))
        subst htEq
        rw [hFindT, Option.some.injEq] at hp
        rw [← hp, hRidEq]; rfl
    · simp [hT'] at hfb
  | none =>
    simp only [Option.none_or]
    refine find?_filterMap_eq_some_of_unique
      ⟨r, hr, by simp [hT, hTag, hFindT]⟩ (by simp) ?_
    intro r' hr' b hfb hpb
    have hRidEq : b.1 = r.randId := beq_iff_eq.mp hpb
    by_cases hT' : r'.tested = true
    · simp only [hT', ↓reduceIte] at hfb
      cases hTag' : r'.tag? with
      | none => simp [hTag'] at hfb
      | some t' =>
        simp only [hTag', Option.map_eq_some_iff] at hfb
        rcases hfb with ⟨p, hp, rfl⟩
        have hrEq : r' = r := hInv.resp_rid_inj r' hr' r hr hRidEq
        subst hrEq
        have htEq : t' = t := Option.some.inj (hTag'.symm.trans hTag)
        subst htEq
        rw [hFindT, Option.some.injEq] at hp
        rw [← hp]
    · simp [hT'] at hfb

theorem randKnownFalse_find_eq_none_of_no_tested {S : Setup} {dst : DefState S} {rid : Nat}
    (hInit : ∀ s ∈ dst.sessions, s.randId = rid → s.tested = false)
    (hResp : ∀ r ∈ dst.respSessions, r.randId = rid → r.tested = false) :
    (randKnownFalse dst).find? (fun p => p.1 == rid) = none := by
  unfold randKnownFalse
  rw [List.find?_append]
  have h1 : (dst.sessions.filterMap fun s =>
      if s.tested then
        match s.tag? with
        | some t => (dst.tested.find? (fun p => p.1 == t)).map (fun p => (s.randId, p.2))
        | none => none
      else none).find? (fun p => p.1 == rid) = none := by
    refine find?_filterMap_eq_none fun s hs b hfb => ?_
    by_cases hT : s.tested = true
    · simp only [hT, ↓reduceIte] at hfb
      cases hTag : s.tag? with
      | none => simp [hTag] at hfb
      | some t =>
        simp only [hTag, Option.map_eq_some_iff] at hfb
        rcases hfb with ⟨p, _, rfl⟩
        by_cases hEq : s.randId = rid
        · exact absurd (hInit s hs hEq) (by rw [hT]; decide)
        · exact beq_false_of_ne hEq
    · simp [hT] at hfb
  have h2 : (dst.respSessions.filterMap fun r =>
      if r.tested then
        match r.tag? with
        | some t => (dst.tested.find? (fun p => p.1 == t)).map (fun p => (r.randId, p.2))
        | none => none
      else none).find? (fun p => p.1 == rid) = none := by
    refine find?_filterMap_eq_none fun r hr b hfb => ?_
    by_cases hT : r.tested = true
    · simp only [hT, ↓reduceIte] at hfb
      cases hTag : r.tag? with
      | none => simp [hTag] at hfb
      | some t =>
        simp only [hTag, Option.map_eq_some_iff] at hfb
        rcases hfb with ⟨p, _, rfl⟩
        by_cases hEq : r.randId = rid
        · exact absurd (hResp r hr hEq) (by rw [hT]; decide)
        · exact beq_false_of_ne hEq
    · simp [hT] at hfb
  rw [h1, h2]; rfl

/-! ## 5. Unconditional preservation of `DefInv` under `hndlDeferredImpl` -/

private theorem addTag_nodup {tags : List Tag} (hNd : tags.Nodup) (t : Tag) :
    (addTag tags t).Nodup := by
  unfold addTag
  split_ifs with h
  · exact hNd
  · exact List.nodup_cons.mpr ⟨h, hNd⟩

private theorem mem_addTag_self (tags : List Tag) (t : Tag) : t ∈ addTag tags t := by
  unfold addTag; split_ifs with h
  · exact h
  · exact List.mem_cons_self

private theorem mem_addTag_of_mem {tags : List Tag} {x : Tag} (hx : x ∈ tags) (t : Tag) :
    x ∈ addTag tags t := by
  unfold addTag; split_ifs
  · exact hx
  · exact List.mem_cons_of_mem t hx

private theorem evalPrfCache_support_cases {cache : List (Tag × DRKey)} {t : Tag}
    {res : DRKey × List (Tag × DRKey)} (h : res ∈ support (evalPrfCache cache t)) :
    (res.2 = cache ∧ (cache.find? (fun p => p.1 == t)).isSome = true) ∨
    (res.2 = (t, res.1) :: cache ∧ cache.find? (fun p => p.1 == t) = none) := by
  unfold evalPrfCache at h
  cases hF : cache.find? (fun p => p.1 == t) with
  | some p =>
    simp only [hF, mem_support_pure_iff] at h
    left; rw [h]; exact ⟨rfl, by simp⟩
  | none =>
    simp only [hF, mem_support_bind_iff, mem_support_pure_iff] at h
    rcases h with ⟨dk, _, hEq⟩
    right; rw [hEq]; exact ⟨rfl, rfl⟩

private theorem evalPrfCache_find?_isSome {cache : List (Tag × DRKey)} {t : Tag}
    {res : DRKey × List (Tag × DRKey)} (h : res ∈ support (evalPrfCache cache t)) :
    (res.2.find? (fun p => p.1 == t)).isSome = true := by
  rcases evalPrfCache_support_cases h with ⟨hEq, hSome⟩ | ⟨hEq, _⟩
  · rw [hEq]; exact hSome
  · rw [hEq]; simp

private theorem evalPrfCache_find?_mono {cache : List (Tag × DRKey)} {t t' : Tag}
    {res : DRKey × List (Tag × DRKey)} (h : res ∈ support (evalPrfCache cache t))
    (hSome : (cache.find? (fun p => p.1 == t')).isSome = true) :
    (res.2.find? (fun p => p.1 == t')).isSome = true := by
  rcases evalPrfCache_support_cases h with ⟨hEq, _⟩ | ⟨hEq, _⟩
  · rw [hEq]; exact hSome
  · rw [hEq, List.find?_cons]
    cases (t == t') <;> simp [hSome]

private theorem hndlDeferredInitiate_preserves_defInv {S : Setup} (P : Primitives)
    (tbl : HndlTables S) (hWf : CryptoWellFormedPrimitivesδ P)
    (hNoPk : hasPkCollision tbl = false) (hNoEk : hasEkCollision P tbl = false)
    (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot)
    (hSlot : sendSlotIdx sid = some sSlot) (bundle : PreKeyBundleInput)
    (dst : DefState S) (hInv : DefInv S P tbl dst)
    {p : KeyIndResponse × DefState S}
    (hp : p ∈ support ((hndlDeferredInitiate S P tbl sid u sSlot bundle).run dst)) :
    DefInv S P tbl p.2 := by
  unfold hndlDeferredInitiate at hp
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
  cases hAny : dst.sessions.any (fun e => e.sid == sid)
  · simp only [hAny, Bool.false_eq_true, ↓reduceIte] at hp
    cases hP : dst.principals.find? (fun (idx, _) => idx == u.val) with
    | none => simp only [hP, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
    | some uP =>
      simp only [hP] at hp
      cases hKosk : koskBundleOk P dst.principals dst.spkBundles dst.opkEntries dst.advKeys bundle
      · simp only [hKosk, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp
        rw [hp]; exact hInv
      · simp only [hKosk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
        by_cases hSig : (P.sigVerify (resolveSigPk P dst.principals bundle.ikB)
            (encodeEC bundle.spkB) bundle.spkSig &&
            P.sigVerify (resolveSigPk P dst.principals bundle.ikB)
              (encodeKEM bundle.pqspkB) bundle.pqspkSig) = false
        · simp only [hSig, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp
          rw [hp]; exact hInv
        · have hSigT := Bool.eq_true_of_not_eq_false hSig
          simp only [hSigT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
          have huMem := List.mem_of_find?_eq_some hP
          obtain ⟨huLen, huPk⟩ := hInv.prins_wf uP huMem
          obtain ⟨hBIkLen, hBSpkLen, hBOpkLen⟩ := koskBundleOk_lens P hWf
            dst.principals dst.spkBundles dst.opkEntries dst.advKeys
            (fun x hx => (hInv.prins_wf x hx).2)
            (fun x hx => (hInv.spks_wf x hx).2.1)
            (fun x hx => (hInv.opks_wf x hx).2)
            (fun x hx => (hInv.adv_wf x hx).2) hKosk
          have hSidNotMem : sid ∉ dst.sessions.map (·.sid) := by
            intro hm
            rcases List.mem_map.mp hm with ⟨e, he, hEq⟩
            have hT : dst.sessions.any (fun e => e.sid == sid) = true :=
              List.any_eq_true.mpr ⟨e, he, beq_iff_eq.mpr hEq⟩
            rw [hAny] at hT; exact Bool.false_ne_true hT
          -- Common tail lemma once `(detKeyReal, tag?, kemCt, prfTags')` are determined.
          have hTail : ∀ (detKeyReal : DRKey) (tag? : Option Tag) (kemCt : Bytes)
              (prfTags' : List Tag),
              prfTags'.Nodup →
              (∀ t, t ∈ dst.prfTags → t ∈ prfTags') →
              (∀ t, tag? = some t → t ∈ prfTags') →
              (∀ t, tag? = some t →
                ∃ b : Fin S.N_spk_tot,
                  bundle.pqspkB = (tbl.kemKeys b).1 ∧
                  kemCtAt P tbl b sSlot = some kemCt ∧
                  t = ((pairFlatIdx S b sSlot).val,
                    buildDhPrefix
                      (P.x25519 uP.2.secIKA0 bundle.spkB)
                      (P.x25519 (tbl.ekSks sSlot) bundle.ikB)
                      (P.x25519 (tbl.ekSks sSlot) bundle.spkB)
                      ((bundle.opkB?.map Prod.snd).map (P.x25519 (tbl.ekSks sSlot))))) →
              ((checkBundleProvenance P dst.principals dst.spkBundles dst.opkEntries bundle).2.2 = true →
                ∃ (k : Fin S.N_id) (j : Fin S.N_recv) (e : PrincipalEntry),
                  (k.val, e) ∈ dst.principals ∧
                  P.pow8 bundle.ikB = P.pow8 e.ikAPk ∧
                  bundle.pqspkB = (tbl.kemKeys (spkFlatIdx S k j)).1 ∧
                  tag?.isSome = true) →
              ∀ (exposed' : List (Tag × DRKey)),
              (∀ q ∈ exposed', q.1 ∈ prfTags') →
              (∀ q ∈ exposed',
                (q ∈ dst.exposed) ∨
                (tag? = some q.1 ∧ (isHonestUncorruptedPeer P dst.principals bundle.ikB).isSome = false)) →
              let hdr : HandshakeHdr := {
                ikAPk := uP.2.ikAPk, ekAPk := P.x25519Base (tbl.ekSks sSlot),
                spkId := bundle.spkId, opkId? := bundle.opkB?.map Prod.fst,
                pqspkId := bundle.pqspkId, kemCt := kemCt }
              let honestPeer := isHonestUncorruptedPeer P dst.principals bundle.ikB
              let (spkHon, opkHon, pqspkHon) :=
                checkBundleProvenance P dst.principals dst.spkBundles dst.opkEntries bundle
              let sess0 : DefInitEntry S := {
                sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB,
                peerSpkPk := bundle.spkB, peerOpkPk? := bundle.opkB?.map Prod.snd,
                peerPqspkPk := bundle.pqspkB, spkHonest := spkHon, opkHonest := opkHon,
                pqspkHonest := pqspkHon, ekASk := tbl.ekSks sSlot, fresh := honestPeer.isSome,
                detKeyReal := detKeyReal, tag? := tag?, randId := 0,
                hdr := hdr, tested := false, revealed := false }
              let rn := match dst.respSessions.find? (fun r => defPartner P sess0 r) with
                | some r => (r.randId, dst.nextRid)
                | none => (dst.nextRid, dst.nextRid + 1)
              DefInv S P tbl { dst with
                sessions := { sess0 with randId := rn.1 } :: dst.sessions
                nextRid  := rn.2
                prfTags  := prfTags'
                exposed  := exposed' } := by
            intro detKeyReal tag? kemCt prfTags' hPTNd hPTMono hTagInPT hTagWf hPqWf
              exposed' hExpMem hExpSrc hdr honestPeer
            dsimp only
            set spkHon := (checkBundleProvenance P dst.principals dst.spkBundles dst.opkEntries bundle).1
            set opkHon := (checkBundleProvenance P dst.principals dst.spkBundles dst.opkEntries bundle).2.1
            set pqspkHon := (checkBundleProvenance P dst.principals dst.spkBundles dst.opkEntries bundle).2.2
            set sess0 : DefInitEntry S := {
              sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB,
              peerSpkPk := bundle.spkB, peerOpkPk? := bundle.opkB?.map Prod.snd,
              peerPqspkPk := bundle.pqspkB, spkHonest := spkHon, opkHonest := opkHon,
              pqspkHonest := pqspkHon, ekASk := tbl.ekSks sSlot, fresh := honestPeer.isSome,
              detKeyReal := detKeyReal, tag? := tag?, randId := 0,
              hdr := hdr, tested := false, revealed := false }
            set rn := match dst.respSessions.find? (fun r => defPartner P sess0 r) with
              | some r => (r.randId, dst.nextRid)
              | none => (dst.nextRid, dst.nextRid + 1)
            set sessNew : DefInitEntry S := { sess0 with randId := rn.1 }
            have hPartEq0 : ∀ r, defPartner P sessNew r = defPartner P sess0 r := fun _ => rfl
            have hNoEkNew : ∀ s' ∈ dst.sessions, ∀ r,
                defPartner P sess0 r = true → defPartner P s' r = true → False := by
              intro s' hs' r hp0 hp'
              obtain ⟨sSlot', _, hSlot', _, _, _, hEk', _, _, _, _, _⟩ := hInv.init_wf s' hs'
              unfold defPartner at hp0 hp'
              simp only [Bool.and_eq_true, beq_iff_eq] at hp0 hp'
              have hEkEq : P.x25519Base (tbl.ekSks sSlot) = P.x25519Base (tbl.ekSks sSlot') := by
                have h1 : hdr.ekAPk = r.hdr.ekAPk := hp0.1.1.2
                have h2 : s'.hdr.ekAPk = r.hdr.ekAPk := hp'.1.1.2
                rw [← hEk', h2, ← h1]
              have hSlotEq := hasEkCollision_eq_false_imp hNoEk hEkEq
              have hSidEq := sendSlotIdx_inj hSlot (hSlotEq ▸ hSlot')
              exact hSidNotMem (List.mem_map.mpr ⟨s', hs', hSidEq.symm⟩)
            have hRidProps :
                rn.1 < rn.2 ∧ dst.nextRid ≤ rn.2 ∧
                (∀ s' ∈ dst.sessions, s'.randId ≠ rn.1) ∧
                (∀ r ∈ dst.respSessions, rn.1 = r.randId ↔ defPartner P sess0 r = true) := by
              cases hF : dst.respSessions.find? (fun r => defPartner P sess0 r) with
              | none =>
                have hrn : rn = (dst.nextRid, dst.nextRid + 1) := by simp [rn, hF]
                rw [hrn]
                refine ⟨Nat.lt_succ_self _, Nat.le_succ _,
                  fun s' hs' hEq => Nat.ne_of_lt (hInv.init_rid_lt s' hs') hEq,
                  fun r hr => ?_⟩
                constructor
                · intro hEq; exact absurd hEq.symm (Nat.ne_of_lt (hInv.resp_rid_lt r hr))
                · intro hPart
                  rw [List.find?_eq_none] at hF
                  exact absurd hPart (by simpa using hF r hr)
              | some r₀ =>
                have hrn : rn = (r₀.randId, dst.nextRid) := by simp [rn, hF]
                rw [hrn]
                have hr₀Mem := List.mem_of_find?_eq_some hF
                have hr₀Part := List.find?_some hF
                refine ⟨hInv.resp_rid_lt r₀ hr₀Mem, Nat.le_refl _, ?_, fun r hr => ?_⟩
                · intro s' hs' hEq
                  have hPart' := (hInv.init_resp_rid_iff s' hs' r₀ hr₀Mem).mp hEq
                  exact hNoEkNew s' hs' r₀ hr₀Part hPart'
                · constructor
                  · intro hEq
                    have hrEq := hInv.resp_rid_inj r₀ hr₀Mem r hr hEq
                    rw [← hrEq]; exact hr₀Part
                  · intro hPart
                    have hrEq := defInv_resp_partner_inj hNoPk hInv hr₀Mem hr hr₀Part hPart
                    rw [hrEq]
            refine ⟨hInv.prins_wf, hInv.prins_nodup, hInv.spks_wf, hInv.spks_nodup,
              hInv.opks_wf, hInv.adv_wf, List.nodup_cons.mpr ⟨hSidNotMem, hInv.sess_nodup⟩,
              ?_, hInv.resp_wf, hInv.resp_replay_nodup, hInv.resp_sid_nodup,
              hInv.resp_used_opk, hInv.resp_used_noopk, hPTNd, ?_, ?_, hExpMem, ?_,
              ?_, ?_, ?_, hInv.resp_tested_in, ?_, ?_, ?_, hInv.resp_rid_inj, ?_⟩
            · intro s hs
              rcases List.mem_cons.mp hs with rfl | hs'
              · refine ⟨sSlot, uP.2.secIKA0, hSlot, huLen, huPk, rfl, rfl, hBIkLen, hBSpkLen,
                  ?_, hTagWf, hPqWf⟩
                intro pk hpk
                cases hO : bundle.opkB? with
                | none => simp [sessNew, sess0, hO] at hpk
                | some x =>
                  simp only [sessNew, sess0, hO, Option.map_some, Option.some.injEq] at hpk
                  rw [← hpk]; exact hBOpkLen x.1 x.2 hO
              · exact hInv.init_wf s hs'
            · intro s hs t ht
              rcases List.mem_cons.mp hs with rfl | hs'
              · exact hTagInPT t ht
              · exact hPTMono t (hInv.init_tag_mem s hs' t ht)
            · intro r hr t ht
              exact hPTMono t (hInv.resp_tag_mem r hr t ht)
            · intro q hq; exact hPTMono q.1 (hInv.tested_mem q hq)
            · intro q hq
              rcases hExpSrc q hq with hOld | ⟨hTagQ, hNotFresh⟩
              · rcases hInv.exposed_src q hOld with ⟨s, hs, hSt, hSb⟩ | ⟨r, hr, hRt, hRb⟩
                · left; exact ⟨s, List.mem_cons_of_mem _ hs, hSt, hSb⟩
                · right; exact ⟨r, hr, hRt, hRb⟩
              · left; exact ⟨sessNew, List.mem_cons_self, hTagQ, Or.inl hNotFresh⟩
            · intro q hq
              rcases hInv.tested_src q hq with ⟨s, hs, hSt, hSb⟩ | ⟨r, hr, hRt, hRb⟩
              · left; exact ⟨s, List.mem_cons_of_mem _ hs, hSt, hSb⟩
              · right; exact ⟨r, hr, hRt, hRb⟩
            · intro s hs hT t ht
              rcases List.mem_cons.mp hs with rfl | hs'
              · simp [sessNew, sess0] at hT
              · exact hInv.init_tested_in s hs' hT t ht
            · intro s hs
              rcases List.mem_cons.mp hs with rfl | hs'
              · exact hRidProps.1
              · exact Nat.lt_of_lt_of_le (hInv.init_rid_lt s hs') hRidProps.2.1
            · intro r hr
              exact Nat.lt_of_lt_of_le (hInv.resp_rid_lt r hr) hRidProps.2.1
            · intro s₁ hs₁ s₂ hs₂ hEq
              rcases List.mem_cons.mp hs₁ with rfl | hs₁' <;>
                rcases List.mem_cons.mp hs₂ with rfl | hs₂'
              · rfl
              · exact absurd hEq.symm (hRidProps.2.2.1 s₂ hs₂')
              · exact absurd hEq (hRidProps.2.2.1 s₁ hs₁')
              · exact hInv.init_rid_inj s₁ hs₁' s₂ hs₂' hEq
            · intro s hs r hr
              rcases List.mem_cons.mp hs with rfl | hs'
              · rw [hPartEq0]; exact hRidProps.2.2.2 r hr
              · exact hInv.init_resp_rid_iff s hs' r hr
          cases hHon : findHonestBundleIdx S dst.spkBundles bundle.pqspkB with
          | none =>
            simp only [hHon, StateT.run_bind, StateT.run_monadLift, monadLift_self,
              bind_assoc, pure_bind, mem_support_bind_iff] at hp
            rcases hp with ⟨coins, _, hp⟩
            cases hEnc : P.kemEncaps bundle.pqspkB coins with
            | none => simp only [hEnc, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
            | some res =>
              simp only [hEnc] at hp
              have hPqNone : (checkBundleProvenance P dst.principals dst.spkBundles dst.opkEntries bundle).2.2 = true →
                  ∃ (k : Fin S.N_id) (j : Fin S.N_recv) (e : PrincipalEntry),
                    (k.val, e) ∈ dst.principals ∧ P.pow8 bundle.ikB = P.pow8 e.ikAPk ∧
                    bundle.pqspkB = (tbl.kemKeys (spkFlatIdx S k j)).1 ∧
                    (none : Option Tag).isSome = true := by
                intro hPq; exfalso
                unfold checkBundleProvenance at hPq
                cases hFP : findHonestPrincipal P dst.principals bundle.ikB with
                | none => simp [hFP] at hPq
                | some kP =>
                  simp only [hFP, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hPq
                  rcases hPq with ⟨x, hxMem, _, hxPk⟩
                  unfold findHonestBundleIdx at hHon
                  cases hFind : dst.spkBundles.find? (fun (_, b) => b.pqspkPk == bundle.pqspkB) with
                  | none =>
                    rw [List.find?_eq_none] at hFind
                    have hF := hFind x hxMem; simp [hxPk] at hF
                  | some y =>
                    have hyMem := List.mem_of_find?_eq_some hFind
                    obtain ⟨_, _, hu, hj, _⟩ := hInv.spks_wf y hyMem
                    have hlt : y.1.1 < S.N_id ∧ y.1.2 < S.N_recv := ⟨hu, hj⟩
                    simp [hFind, hlt] at hHon
              cases hFP : findHonestPrincipal P dst.principals bundle.ikB <;>
                (simp only [hFP, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
                  mem_support_pure_iff] at hp;
                 rw [hp]; dsimp only;
                 exact hTail _ none res.2 dst.prfTags hInv.prfTags_nodup (fun _ h => h)
                   (fun _ h => by cases h) (fun _ h => by cases h)
                   hPqNone dst.exposed hInv.exposed_mem (fun _ h => Or.inl h))
          | some bIdx =>
            simp only [hHon] at hp
            cases hEnc : P.kemEncaps bundle.pqspkB (tbl.kemCoins (pairFlatIdx S bIdx sSlot)) with
            | none => simp only [hEnc, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
            | some res =>
              simp only [hEnc] at hp
              have hPkB : bundle.pqspkB = (tbl.kemKeys bIdx).1 := by
                unfold findHonestBundleIdx at hHon
                cases hFind : dst.spkBundles.find? (fun (_, b) => b.pqspkPk == bundle.pqspkB) with
                | none => simp [hFind] at hHon
                | some y =>
                  have hyMem := List.mem_of_find?_eq_some hFind
                  have hEqPk : y.2.pqspkPk = bundle.pqspkB := by simpa using List.find?_some hFind
                  obtain ⟨_, _, hu, hj, hTable⟩ := hInv.spks_wf y hyMem
                  have hlt : y.1.1 < S.N_id ∧ y.1.2 < S.N_recv := ⟨hu, hj⟩
                  simp only [hFind, dite_eq_left_of_eq_true (eq_true hlt), Option.some.injEq] at hHon
                  rw [← hEqPk, hTable, hHon]
              have hCtB : kemCtAt P tbl bIdx sSlot = some res.2 := by
                unfold kemCtAt kemEncAt; rw [← hPkB, hEnc]; rfl
              have hTagWfB : ∀ t,
                  some ((pairFlatIdx S bIdx sSlot).val,
                    buildDhPrefix (P.x25519 uP.2.secIKA0 bundle.spkB)
                      (P.x25519 (tbl.ekSks sSlot) bundle.ikB)
                      (P.x25519 (tbl.ekSks sSlot) bundle.spkB)
                      (Option.map (fun x => P.x25519 (tbl.ekSks sSlot) x.2) bundle.opkB?)) = some t →
                  ∃ b : Fin S.N_spk_tot,
                    bundle.pqspkB = (tbl.kemKeys b).1 ∧ kemCtAt P tbl b sSlot = some res.2 ∧
                    t = ((pairFlatIdx S b sSlot).val,
                      buildDhPrefix (P.x25519 uP.2.secIKA0 bundle.spkB)
                        (P.x25519 (tbl.ekSks sSlot) bundle.ikB)
                        (P.x25519 (tbl.ekSks sSlot) bundle.spkB)
                        ((bundle.opkB?.map Prod.snd).map (P.x25519 (tbl.ekSks sSlot)))) := by
                intro t ht
                refine ⟨bIdx, hPkB, hCtB, ?_⟩
                rw [← Option.some.inj ht, Option.map_map]; rfl
              have hPqWfB : (checkBundleProvenance P dst.principals dst.spkBundles dst.opkEntries bundle).2.2 = true →
                  ∃ (k : Fin S.N_id) (j : Fin S.N_recv) (e : PrincipalEntry),
                    (k.val, e) ∈ dst.principals ∧ P.pow8 bundle.ikB = P.pow8 e.ikAPk ∧
                    bundle.pqspkB = (tbl.kemKeys (spkFlatIdx S k j)).1 ∧
                    (some ((pairFlatIdx S bIdx sSlot).val,
                      buildDhPrefix (P.x25519 uP.2.secIKA0 bundle.spkB)
                        (P.x25519 (tbl.ekSks sSlot) bundle.ikB)
                        (P.x25519 (tbl.ekSks sSlot) bundle.spkB)
                        (Option.map (fun x => P.x25519 (tbl.ekSks sSlot) x.2) bundle.opkB?))).isSome = true := by
                intro hPq
                unfold checkBundleProvenance at hPq
                cases hFP : findHonestPrincipal P dst.principals bundle.ikB with
                | none => simp [hFP] at hPq
                | some kP =>
                  simp only [hFP, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hPq
                  rcases hPq with ⟨x, hxMem, hxU, hxPk⟩
                  obtain ⟨_, _, hu, hj, hTable⟩ := hInv.spks_wf x hxMem
                  unfold findHonestPrincipal at hFP
                  have hkPMem := List.mem_of_find?_eq_some hFP
                  have hkPPow : P.pow8 bundle.ikB = P.pow8 kP.2.ikAPk := by
                    simpa using List.find?_some hFP
                  have hkLt : kP.1 < S.N_id := hxU ▸ hu
                  refine ⟨⟨kP.1, hkLt⟩, ⟨x.1.2, hj⟩, kP.2, hkPMem, hkPPow, ?_, rfl⟩
                  rw [← hxPk, hTable]
                  have hFinEq : spkFlatIdx S ⟨x.1.1, hu⟩ ⟨x.1.2, hj⟩ =
                      spkFlatIdx S ⟨kP.1, hkLt⟩ ⟨x.1.2, hj⟩ := by
                    apply congrArg₂ (spkFlatIdx S) (Fin.ext hxU) rfl
                  rw [hFinEq]
              set tNew : Tag := ((pairFlatIdx S bIdx sSlot).val,
                buildDhPrefix (P.x25519 uP.2.secIKA0 bundle.spkB)
                  (P.x25519 (tbl.ekSks sSlot) bundle.ikB)
                  (P.x25519 (tbl.ekSks sSlot) bundle.spkB)
                  (Option.map (fun x => P.x25519 (tbl.ekSks sSlot) x.2) bundle.opkB?))
              cases hFP : findHonestPrincipal P dst.principals bundle.ikB with
              | some _ =>
                simp only [hFP, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
                  mem_support_pure_iff] at hp
                rw [hp]; dsimp only
                exact hTail default (some tNew) res.2 (addTag dst.prfTags tNew)
                  (addTag_nodup hInv.prfTags_nodup tNew)
                  (fun t ht => mem_addTag_of_mem ht tNew)
                  (fun t ht => Option.some.inj ht ▸ mem_addTag_self dst.prfTags tNew)
                  hTagWfB hPqWfB dst.exposed
                  (fun q hq => mem_addTag_of_mem (hInv.exposed_mem q hq) tNew)
                  (fun _ h => Or.inl h)
              | none =>
                simp only [hFP, StateT.run_bind, StateT.run_monadLift, monadLift_self,
                  StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
                  mem_support_bind_iff, mem_support_pure_iff] at hp
                rcases hp with ⟨resExp, hResExp, hEq⟩
                rw [hEq]; dsimp only
                have hNotFresh : (isHonestUncorruptedPeer P dst.principals bundle.ikB).isSome = false := by
                  unfold isHonestUncorruptedPeer; simp [hFP]
                refine hTail default (some tNew) res.2 (addTag dst.prfTags tNew)
                  (addTag_nodup hInv.prfTags_nodup tNew)
                  (fun t ht => mem_addTag_of_mem ht tNew)
                  (fun t ht => Option.some.inj ht ▸ mem_addTag_self dst.prfTags tNew)
                  hTagWfB hPqWfB resExp.2 ?_ ?_
                · intro q hq
                  rcases evalPrfCache_support_cases hResExp with ⟨h2, _⟩ | ⟨h2, _⟩
                  · rw [h2] at hq; exact mem_addTag_of_mem (hInv.exposed_mem q hq) tNew
                  · rw [h2] at hq
                    rcases List.mem_cons.mp hq with rfl | hq'
                    · exact mem_addTag_self dst.prfTags tNew
                    · exact mem_addTag_of_mem (hInv.exposed_mem q hq') tNew
                · intro q hq
                  rcases evalPrfCache_support_cases hResExp with ⟨h2, _⟩ | ⟨h2, _⟩
                  · rw [h2] at hq; exact Or.inl hq
                  · rw [h2] at hq
                    rcases List.mem_cons.mp hq with rfl | hq'
                    · exact Or.inr ⟨rfl, hNotFresh⟩
                    · exact Or.inl hq'
  · simp only [hAny, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv

/-- Shared responder post-step preservation helper for `acceptOPK` and `acceptNoOPK`. -/
private theorem acceptResp_preserves_defInv {S : Setup} (P : Primitives) (tbl : HndlTables S)
    (hNoPk : hasPkCollision tbl = false) (hNoEk : hasEkCollision P tbl = false)
    (dst : DefState S) (hInv : DefInv S P tbl dst)
    (kB : Fin S.N_id) (j : Fin S.N_recv) (sid : SessionId S) (hRB : respBundleIdx sid = some (kB, j))
    (kE : PrincipalEntry) (hkE : (kB.val, kE) ∈ dst.principals)
    (bE : SpkBundleEntry) (hbE : ((kB.val, j.val), bE) ∈ dst.spkBundles)
    (opkSk? : Option Bytes) (opkPk? : Option Bytes)
    (hOpkMatch : match opkSk?, opkPk? with
      | none, none => True
      | some sk, some pk => sk.length = 32 ∧ pk = P.x25519Base sk
      | _, _ => False)
    (hdr : HandshakeHdr)
    (hSpkId : hdr.spkId = UInt32.ofNat j.val) (hPqId : hdr.pqspkId = UInt32.ofNat j.val)
    (hIkLen : hdr.ikAPk.length = 32) (hEkLen : hdr.ekAPk.length = 32)
    (hCan : P.isCanonical hdr.ekAPk = true)
    (hNotRep : (kB.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) ∉ dst.seenKyberBaseKeys)
    (hSidNotMem : sid ∉ dst.respSessions.map (·.sid))
    (opkEntries' : List ((Nat × Nat × Nat) × OpkEntry))
    (hOpksWf' : ∀ x ∈ opkEntries', x.2.opkSk.length = 32 ∧ x.2.opkPk = P.x25519Base x.2.opkSk)
    (usedOpk' usedNoOpk' : List (Nat × Nat × Nat))
    (hUsedOpkMono : ∀ x ∈ dst.usedRecvOPK, x ∈ usedOpk')
    (hUsedNoOpkMono : ∀ x ∈ dst.usedRecvNoOPK, x ∈ usedNoOpk')
    (hNewUsedOpk : ∀ k' j' o', sid = .recvOPK k' j' o' → (k'.val, j'.val, o'.val) ∈ usedOpk')
    (hNewUsedNoOpk : ∀ k' j' l', sid = .recvNoOPK k' j' l' → (k'.val, j'.val, l'.val) ∈ usedNoOpk')
    (detKeyReal : DRKey) (tag? : Option Tag) (prfTags' : List Tag)
    (hPTNd : prfTags'.Nodup) (hPTMono : ∀ t ∈ dst.prfTags, t ∈ prfTags')
    (hTagInPT : ∀ t, tag? = some t → t ∈ prfTags')
    (hTagEq : tag? = (findHonestCtSlot S P tbl (spkFlatIdx S kB j) hdr.kemCt).map (fun sSlot =>
      ((pairFlatIdx S (spkFlatIdx S kB j) sSlot).val,
        buildDhPrefix (P.x25519 bE.spkSk hdr.ikAPk) (P.x25519 kE.secIKA0 hdr.ekAPk)
          (P.x25519 bE.spkSk hdr.ekAPk) (opkSk?.map (fun sk => P.x25519 sk hdr.ekAPk)))))
    (exposed' : List (Tag × DRKey))
    (hExpMem : ∀ q ∈ exposed', q.1 ∈ prfTags')
    (hExpSrc : ∀ q ∈ exposed',
      q ∈ dst.exposed ∨
      (tag? = some q.1 ∧ (findHonestPrincipal P dst.principals hdr.ikAPk).isSome = false)) :
    let resp0 : DefRespEntry S := {
      sid := sid, respIkPk := kE.ikAPk, spkPk := bE.spkPk, opkPk? := opkPk?,
      pqspkPk := bE.pqspkPk, hdr := hdr,
      senderHonest := (findHonestPrincipal P dst.principals hdr.ikAPk).isSome,
      detKeyReal := detKeyReal, tag? := tag?, randId := 0, tested := false, revealed := false }
    let rn := match dst.sessions.find? (fun s => defPartner P s resp0) with
      | some s => (s.randId, dst.nextRid)
      | none => (dst.nextRid, dst.nextRid + 1)
    DefInv S P tbl { dst with
      opkEntries        := opkEntries'
      usedRecvOPK       := usedOpk'
      usedRecvNoOPK     := usedNoOpk'
      seenKyberBaseKeys := (kB.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) :: dst.seenKyberBaseKeys
      respSessions      := { resp0 with randId := rn.1 } :: dst.respSessions
      nextRid           := rn.2
      prfTags           := prfTags'
      exposed           := exposed' } := by
  dsimp only
  set resp0 : DefRespEntry S := {
    sid := sid, respIkPk := kE.ikAPk, spkPk := bE.spkPk, opkPk? := opkPk?,
    pqspkPk := bE.pqspkPk, hdr := hdr,
    senderHonest := (findHonestPrincipal P dst.principals hdr.ikAPk).isSome,
    detKeyReal := detKeyReal, tag? := tag?, randId := 0, tested := false, revealed := false }
  set rn := match dst.sessions.find? (fun s => defPartner P s resp0) with
    | some s => (s.randId, dst.nextRid)
    | none => (dst.nextRid, dst.nextRid + 1)
  set respNew : DefRespEntry S := { resp0 with randId := rn.1 }
  have hPartEq0 : ∀ s, defPartner P s respNew = defPartner P s resp0 := fun _ => rfl
  have hRepNotMem : respReplayTuple respNew ∉ dst.respSessions.map respReplayTuple := by
    intro hm
    rcases List.mem_map.mp hm with ⟨r', hr', hEq⟩
    obtain ⟨kB', _, _, _, _, hRB', _, _, _, _, _, _, _, _, _, _, hSeen', _, _⟩ := hInv.resp_wf r' hr'
    have hTup : (kB'.val, r'.hdr.pqspkId, r'.hdr.spkId, r'.hdr.ekAPk) =
        (kB.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) := by
      simpa [respReplayTuple, hRB', hRB, respNew, resp0] using hEq
    exact hNotRep (hTup ▸ hSeen')
  have hNoPartnerDup : ∀ r' ∈ dst.respSessions, ∀ s ∈ dst.sessions,
      defPartner P s resp0 = true → defPartner P s r' = true → False := by
    intro r' hr' s _ hp0 hp'
    obtain ⟨kB', j', _, bE', _, _, _, hbE', _, _, hPq', hSpkId', hPqId', _, _, _, hSeen', _, _⟩ :=
      hInv.resp_wf r' hr'
    unfold defPartner at hp0 hp'
    simp only [Bool.and_eq_true, beq_iff_eq] at hp0 hp'
    obtain ⟨_, _, _, _, hTb0⟩ := hInv.spks_wf ((kB.val, j.val), bE) hbE
    have hTb' := defInv_resp_pqspkPk hInv hr' hbE' hPq'
    have hBIdx : spkFlatIdx S kB j = spkFlatIdx S kB' j' := by
      apply hasPkCollision_eq_false_imp hNoPk
      have h1 : s.peerPqspkPk = bE.pqspkPk := hp0.1.2
      have h2 : s.peerPqspkPk = r'.pqspkPk := hp'.1.2
      have hTb0' : bE.pqspkPk = (tbl.kemKeys (spkFlatIdx S kB j)).1 := hTb0
      rw [← hTb0', ← hTb', ← h1, h2]
    obtain ⟨hkEq, hjEq⟩ := spkFlatIdx_inj S kB kB' j j' hBIdx
    subst hkEq; subst hjEq
    have hEkEq : r'.hdr.ekAPk = hdr.ekAPk := hp'.1.1.2.symm.trans hp0.1.1.2
    rw [hPqId', hSpkId', hEkEq] at hSeen'
    rw [hPqId, hSpkId] at hNotRep
    exact hNotRep hSeen'
  have hRidProps :
      rn.1 < rn.2 ∧ dst.nextRid ≤ rn.2 ∧
      (∀ r' ∈ dst.respSessions, r'.randId ≠ rn.1) ∧
      (∀ s ∈ dst.sessions, s.randId = rn.1 ↔ defPartner P s resp0 = true) := by
    cases hF : dst.sessions.find? (fun s => defPartner P s resp0) with
    | none =>
      have hrn : rn = (dst.nextRid, dst.nextRid + 1) := by simp [rn, hF]
      rw [hrn]
      refine ⟨Nat.lt_succ_self _, Nat.le_succ _,
        fun r' hr' hEq => Nat.ne_of_lt (hInv.resp_rid_lt r' hr') hEq,
        fun s hs => ?_⟩
      constructor
      · intro hEq; exact absurd hEq (Nat.ne_of_lt (hInv.init_rid_lt s hs))
      · intro hPart
        rw [List.find?_eq_none] at hF
        exact absurd hPart (by simpa using hF s hs)
    | some s₀ =>
      have hrn : rn = (s₀.randId, dst.nextRid) := by simp [rn, hF]
      rw [hrn]
      have hs₀Mem := List.mem_of_find?_eq_some hF
      have hs₀Part := List.find?_some hF
      refine ⟨hInv.init_rid_lt s₀ hs₀Mem, Nat.le_refl _, ?_, fun s hs => ?_⟩
      · intro r' hr' hEq
        have hPart' := (hInv.init_resp_rid_iff s₀ hs₀Mem r' hr').mp hEq.symm
        exact hNoPartnerDup r' hr' s₀ hs₀Mem hs₀Part hPart'
      · constructor
        · intro hEq
          have hsEq := hInv.init_rid_inj s hs s₀ hs₀Mem hEq
          rw [hsEq]; exact hs₀Part
        · intro hPart
          have hsEq := defInv_init_partner_inj hNoEk hInv hs hs₀Mem hPart hs₀Part
          rw [hsEq]
  refine ⟨hInv.prins_wf, hInv.prins_nodup, hInv.spks_wf, hInv.spks_nodup,
    hOpksWf', hInv.adv_wf, hInv.sess_nodup, hInv.init_wf, ?_,
    List.nodup_cons.mpr ⟨hRepNotMem, hInv.resp_replay_nodup⟩,
    List.nodup_cons.mpr ⟨hSidNotMem, hInv.resp_sid_nodup⟩,
    ?_, ?_, hPTNd, ?_, ?_, hExpMem, ?_, ?_, ?_, hInv.init_tested_in, ?_,
    ?_, ?_, hInv.init_rid_inj, ?_, ?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact ⟨kB, j, kE, bE, opkSk?, hRB, hkE, hbE, rfl, rfl, rfl, hSpkId, hPqId, hIkLen, hEkLen,
        hCan, List.mem_cons_self, hOpkMatch, hTagEq⟩
    · obtain ⟨kB', j', kE', bE', opkSk'?, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
        hInv.resp_wf r hr'
      exact ⟨kB', j', kE', bE', opkSk'?, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
        List.mem_cons_of_mem _ h12, h13, h14⟩
  · intro r hr k' j' o' hSid
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hNewUsedOpk k' j' o' hSid
    · exact hUsedOpkMono _ (hInv.resp_used_opk r hr' k' j' o' hSid)
  · intro r hr k' j' l' hSid
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hNewUsedNoOpk k' j' l' hSid
    · exact hUsedNoOpkMono _ (hInv.resp_used_noopk r hr' k' j' l' hSid)
  · intro s hs t ht; exact hPTMono t (hInv.init_tag_mem s hs t ht)
  · intro r hr t ht
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hTagInPT t ht
    · exact hPTMono t (hInv.resp_tag_mem r hr' t ht)
  · intro q hq; exact hPTMono q.1 (hInv.tested_mem q hq)
  · intro q hq
    rcases hExpSrc q hq with hOld | ⟨hTagQ, hSH⟩
    · rcases hInv.exposed_src q hOld with ⟨s, hs, hSt, hSb⟩ | ⟨r, hr, hRt, hRb⟩
      · left; exact ⟨s, hs, hSt, hSb⟩
      · right; exact ⟨r, List.mem_cons_of_mem _ hr, hRt, hRb⟩
    · right; exact ⟨respNew, List.mem_cons_self, hTagQ, Or.inl hSH⟩
  · intro q hq
    rcases hInv.tested_src q hq with ⟨s, hs, hSt, hSb⟩ | ⟨r, hr, hRt, hRb⟩
    · left; exact ⟨s, hs, hSt, hSb⟩
    · right; exact ⟨r, List.mem_cons_of_mem _ hr, hRt, hRb⟩
  · intro r hr hT t ht
    rcases List.mem_cons.mp hr with rfl | hr'
    · simp [respNew, resp0] at hT
    · exact hInv.resp_tested_in r hr' hT t ht
  · intro s hs; exact Nat.lt_of_lt_of_le (hInv.init_rid_lt s hs) hRidProps.2.1
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hRidProps.1
    · exact Nat.lt_of_lt_of_le (hInv.resp_rid_lt r hr') hRidProps.2.1
  · intro r₁ hr₁ r₂ hr₂ hEq
    rcases List.mem_cons.mp hr₁ with rfl | hr₁' <;> rcases List.mem_cons.mp hr₂ with rfl | hr₂'
    · rfl
    · exact absurd hEq.symm (hRidProps.2.2.1 r₂ hr₂')
    · exact absurd hEq (hRidProps.2.2.1 r₁ hr₁')
    · exact hInv.resp_rid_inj r₁ hr₁' r₂ hr₂' hEq
  · intro s hs r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · rw [hPartEq0]; exact hRidProps.2.2.2 s hs
    · exact hInv.init_resp_rid_iff s hs r hr'

private theorem acceptKeysPreChecks_canon_and_replay {P : Primitives} {inp : AcceptKeysInput}
    (h : acceptKeysPreChecks P inp = true) :
    inp.replayOk = true ∧ P.isCanonical inp.hdr.ekAPk = true := by
  unfold acceptKeysPreChecks at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.2⟩

/-- `DefInv` is unconditionally preserved by every oracle step of `hndlDeferredImpl`. -/
theorem hndlDeferredImpl_preserves_defInv {S : Setup} (P : Primitives) (tbl : HndlTables S)
    (hWf : CryptoWellFormedPrimitivesδ P)
    (hNoPk : hasPkCollision tbl = false) (hNoEk : hasEkCollision P tbl = false)
    (q : KeyIndQuery S) (dst : DefState S) (hInv : DefInv S P tbl dst)
    {p : (keyIndSpec S).Range q × DefState S}
    (hp : p ∈ support ((hndlDeferredImpl S P tbl q).run dst)) :
    DefInv S P tbl p.2 := by
  cases q with
  | initPrin u =>
    dsimp only [hndlDeferredImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hA : dst.principals.any (fun (idx, _) => idx == u.val)
    · simp only [hA, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
        mem_support_bind_iff, mem_support_pure_iff] at hp
      rcases hp with ⟨sk, hSk, hEq⟩
      rw [hEq]; dsimp only
      have huNotMem : u.val ∉ dst.principals.map Prod.fst := by
        intro hm
        rcases List.mem_map.mp hm with ⟨x, hx, hxEq⟩
        have hT : dst.principals.any (fun (idx, _) => idx == u.val) = true :=
          List.any_eq_true.mpr ⟨x, hx, beq_iff_eq.mpr hxEq⟩
        rw [hA] at hT; exact Bool.false_ne_true hT
      refine ⟨?_, List.nodup_cons.mpr ⟨huNotMem, hInv.prins_nodup⟩, hInv.spks_wf, hInv.spks_nodup,
        hInv.opks_wf, hInv.adv_wf, hInv.sess_nodup, ?_, ?_, hInv.resp_replay_nodup,
        hInv.resp_sid_nodup, hInv.resp_used_opk, hInv.resp_used_noopk, hInv.prfTags_nodup,
        hInv.init_tag_mem, hInv.resp_tag_mem, hInv.exposed_mem, hInv.tested_mem,
        hInv.exposed_src, hInv.tested_src, hInv.init_tested_in, hInv.resp_tested_in,
        hInv.init_rid_lt, hInv.resp_rid_lt, hInv.init_rid_inj, hInv.resp_rid_inj,
        hInv.init_resp_rid_iff⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨length_of_mem_support_sampleScalar32 hSk, rfl⟩
        · exact hInv.prins_wf x hx'
      · intro s hs
        obtain ⟨a1, a2, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := hInv.init_wf s hs
        refine ⟨a1, a2, b1, b2, b3, b4, b5, b6, b7, b8, b9, fun hPq => ?_⟩
        obtain ⟨k, j, e, he, c1, c2, c3⟩ := b10 hPq
        exact ⟨k, j, e, List.mem_cons_of_mem _ he, c1, c2, c3⟩
      · intro r hr
        obtain ⟨kB, j, kE, bE, opkSk?, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ :=
          hInv.resp_wf r hr
        exact ⟨kB, j, kE, bE, opkSk?, c1, List.mem_cons_of_mem _ c2, c3, c4, c5, c6, c7, c8, c9,
          c10, c11, c12, c13, c14⟩
    · simp only [hA, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
  | corruptIK u =>
    dsimp only [hndlDeferredImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hF : dst.principals.find? (fun (idx, _) => idx == u.val) with
    | none => simp only [hF, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
    | some _ =>
      simp only [hF, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
        mem_support_pure_iff] at hp
      rw [hp]; dsimp only
      let upd : Nat × PrincipalEntry → Nat × PrincipalEntry := fun (idx, e) =>
        if idx == u.val then (idx, { e with corrupted := true }) else (idx, e)
      have hUpdFst : ∀ x, (upd x).1 = x.1 := fun x => by
        dsimp only [upd]; split_ifs <;> rfl
      have hUpdSec : ∀ x, (upd x).2.secIKA0 = x.2.secIKA0 ∧ (upd x).2.ikAPk = x.2.ikAPk :=
        fun x => by dsimp only [upd]; split_ifs <;> exact ⟨rfl, rfl⟩
      have hMapFst : (dst.principals.map upd).map Prod.fst = dst.principals.map Prod.fst := by
        rw [List.map_map]; exact List.map_congr_left fun x _ => hUpdFst x
      refine ⟨?_, by rw [hMapFst]; exact hInv.prins_nodup, hInv.spks_wf, hInv.spks_nodup,
        hInv.opks_wf, hInv.adv_wf, hInv.sess_nodup, ?_, ?_, hInv.resp_replay_nodup,
        hInv.resp_sid_nodup, hInv.resp_used_opk, hInv.resp_used_noopk, hInv.prfTags_nodup,
        hInv.init_tag_mem, hInv.resp_tag_mem, hInv.exposed_mem, hInv.tested_mem,
        hInv.exposed_src, hInv.tested_src, hInv.init_tested_in, hInv.resp_tested_in,
        hInv.init_rid_lt, hInv.resp_rid_lt, hInv.init_rid_inj, hInv.resp_rid_inj,
        hInv.init_resp_rid_iff⟩
      · intro x hx
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        rw [(hUpdSec y).1, (hUpdSec y).2]; exact hInv.prins_wf y hy
      · intro s hs
        obtain ⟨a1, a2, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := hInv.init_wf s hs
        refine ⟨a1, a2, b1, b2, b3, b4, b5, b6, b7, b8, b9, fun hPq => ?_⟩
        obtain ⟨k, j, e, he, c1, c2, c3⟩ := b10 hPq
        have hMem : upd (k.val, e) ∈ dst.principals.map upd := List.mem_map.mpr ⟨_, he, rfl⟩
        have hPair : (k.val, (upd (k.val, e)).2) = upd (k.val, e) :=
          Prod.ext (hUpdFst (k.val, e)).symm rfl
        refine ⟨k, j, (upd (k.val, e)).2, hPair ▸ hMem, ?_, c2, c3⟩
        rw [(hUpdSec (k.val, e)).2]; exact c1
      · intro r hr
        obtain ⟨kB, j, kE, bE, opkSk?, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ :=
          hInv.resp_wf r hr
        have hMem : upd (kB.val, kE) ∈ dst.principals.map upd := List.mem_map.mpr ⟨_, c2, rfl⟩
        have hPair : (kB.val, (upd (kB.val, kE)).2) = upd (kB.val, kE) :=
          Prod.ext (hUpdFst (kB.val, kE)).symm rfl
        refine ⟨kB, j, (upd (kB.val, kE)).2, bE, opkSk?, c1, hPair ▸ hMem, c3, ?_, c5, c6, c7, c8, c9,
          c10, c11, c12, c13, ?_⟩
        · rw [(hUpdSec (kB.val, kE)).2]; exact c4
        · rw [(hUpdSec (kB.val, kE)).1]; exact c14
  | genSPK u j =>
    dsimp only [hndlDeferredImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hA : dst.spkBundles.any (fun (k, _) => k == (u.val, j.val))
    · simp only [hA, Bool.false_eq_true, ↓reduceIte] at hp
      cases hP : dst.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp only [hP, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
      | some _ =>
        simp only [hP, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
        rcases hp with ⟨spkSk, hSk, _, _, _, _, hEq⟩
        rw [hEq]; dsimp only
        have hNotMem : (u.val, j.val) ∉ dst.spkBundles.map Prod.fst := by
          intro hm
          rcases List.mem_map.mp hm with ⟨x, hx, hxEq⟩
          have hT : dst.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = true :=
            List.any_eq_true.mpr ⟨x, hx, beq_iff_eq.mpr hxEq⟩
          rw [hA] at hT; exact Bool.false_ne_true hT
        refine ⟨hInv.prins_wf, hInv.prins_nodup, ?_,
          List.nodup_cons.mpr ⟨hNotMem, hInv.spks_nodup⟩,
          hInv.opks_wf, hInv.adv_wf, hInv.sess_nodup, hInv.init_wf, ?_,
          hInv.resp_replay_nodup, hInv.resp_sid_nodup, hInv.resp_used_opk, hInv.resp_used_noopk,
          hInv.prfTags_nodup, hInv.init_tag_mem, hInv.resp_tag_mem, hInv.exposed_mem,
          hInv.tested_mem, hInv.exposed_src, hInv.tested_src, hInv.init_tested_in,
          hInv.resp_tested_in, hInv.init_rid_lt, hInv.resp_rid_lt, hInv.init_rid_inj,
          hInv.resp_rid_inj, hInv.init_resp_rid_iff⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨length_of_mem_support_sampleScalar32 hSk, rfl, u.isLt, j.isLt, rfl⟩
          · exact hInv.spks_wf x hx'
        · intro r hr
          obtain ⟨kB, j', kE, bE, opkSk?, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ :=
            hInv.resp_wf r hr
          exact ⟨kB, j', kE, bE, opkSk?, c1, c2, List.mem_cons_of_mem _ c3, c4, c5, c6, c7, c8,
            c9, c10, c11, c12, c13, c14⟩
    · simp only [hA, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
  | genOPK u j o =>
    dsimp only [hndlDeferredImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hA : dst.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))
    · simp only [hA, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
        mem_support_bind_iff, mem_support_pure_iff] at hp
      rcases hp with ⟨opkSk, hSk, hEq⟩
      rw [hEq]; dsimp only
      refine ⟨hInv.prins_wf, hInv.prins_nodup, hInv.spks_wf, hInv.spks_nodup, ?_,
        hInv.adv_wf, hInv.sess_nodup, hInv.init_wf, hInv.resp_wf, hInv.resp_replay_nodup,
        hInv.resp_sid_nodup, hInv.resp_used_opk, hInv.resp_used_noopk, hInv.prfTags_nodup,
        hInv.init_tag_mem, hInv.resp_tag_mem, hInv.exposed_mem, hInv.tested_mem,
        hInv.exposed_src, hInv.tested_src, hInv.init_tested_in, hInv.resp_tested_in,
        hInv.init_rid_lt, hInv.resp_rid_lt, hInv.init_rid_inj, hInv.resp_rid_inj,
        hInv.init_resp_rid_iff⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨length_of_mem_support_sampleScalar32 hSk, rfl⟩
      · exact hInv.opks_wf x hx'
    · simp only [hA, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
  | initiateOPK u i bundle =>
    dsimp only [hndlDeferredImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hN : bundle.opkB?.isNone
    · simp only [hN, Bool.false_eq_true, ↓reduceIte] at hp
      exact hndlDeferredInitiate_preserves_defInv P tbl hWf hNoPk hNoEk
        (.sendOPK u i) u _ rfl bundle dst hInv hp
    · simp only [hN, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
  | initiateNoOPK u i bundle =>
    dsimp only [hndlDeferredImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hS : bundle.opkB?.isSome
    · simp only [hS, Bool.false_eq_true, ↓reduceIte] at hp
      exact hndlDeferredInitiate_preserves_defInv P tbl hWf hNoPk hNoEk
        (.sendNoOPK u i) u _ rfl bundle dst hInv hp
    · simp only [hS, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
  | acceptOPK kB j o hdr =>
    dsimp only [hndlDeferredImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases h1 : (hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
        hdr.opkId? == some (UInt32.ofNat o.val) && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32)
    · simp only [h1, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp
      rw [hp]; exact hInv
    · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
      cases h2 : dst.usedRecvOPK.contains (kB.val, j.val, o.val)
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hp
        cases h3 : koskSenderOk P dst.principals dst.advKeys hdr.ikAPk
        · simp only [h3, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp
          rw [hp]; exact hInv
        · simp only [h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
          cases hP : dst.principals.find? (fun (idx, _) => idx == kB.val) with
          | none => simp only [hP, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
          | some kP =>
            simp only [hP] at hp
            cases hB : dst.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
            | none => simp only [hB, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
            | some bP =>
              simp only [hB] at hp
              cases hO : dst.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val)) with
              | none => simp only [hO, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
              | some oP =>
                simp only [hO] at hp
                cases hC : oP.2.consumed
                · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hp
                  cases hPre : acceptKeysPreChecks P {
                      ikBSk := kP.2.secIKA0, ikBPk := kP.2.ikAPk, spkBSk := bP.2.spkSk,
                      spkBPk := bP.2.spkPk, opkBSk? := some oP.2.opkSk, pqspkBSk := bP.2.pqspkSk,
                      pqspkBPk := bP.2.pqspkPk, trustedPeer := true,
                      replayOk := (checkAndMarkKyberBaseKeySeen dst.seenKyberBaseKeys
                        kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).1, hdr := hdr }
                  · simp only [hPre, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp
                    rw [hp]; exact hInv
                  · simp only [hPre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
                    simp only [Bool.and_eq_true, beq_iff_eq] at h1
                    obtain ⟨hRepOk, hCan⟩ := acceptKeysPreChecks_canon_and_replay hPre
                    have hNotRep : (kB.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) ∉ dst.seenKyberBaseKeys := by
                      cases hCont : dst.seenKyberBaseKeys.contains (kB.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk)
                      · intro hm; exact Bool.false_ne_true (hCont ▸ List.contains_iff_mem.mpr hm)
                      · simp only [checkAndMarkKyberBaseKeySeen, hCont, ↓reduceIte] at hRepOk
                        exact absurd hRepOk (by decide)
                    have hSeenEq : (checkAndMarkKyberBaseKeySeen dst.seenKyberBaseKeys
                        kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).2 =
                        (kB.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) :: dst.seenKyberBaseKeys := by
                      have hCont : dst.seenKyberBaseKeys.contains
                          (kB.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) = false := by
                        cases hC' : dst.seenKyberBaseKeys.contains
                            (kB.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk)
                        · rfl
                        · exact absurd (List.contains_iff_mem.mp hC') hNotRep
                      simp only [checkAndMarkKyberBaseKeySeen, hCont, Bool.false_eq_true, ↓reduceIte]
                    have hkPMem : (kB.val, kP.2) ∈ dst.principals := by
                      have hEq : kP.1 = kB.val := by simpa using List.find?_some hP
                      simpa [← hEq] using List.mem_of_find?_eq_some hP
                    have hbPMem : ((kB.val, j.val), bP.2) ∈ dst.spkBundles := by
                      have hEq : bP.1 = (kB.val, j.val) := by simpa using List.find?_some hB
                      simpa [← hEq] using List.mem_of_find?_eq_some hB
                    have hoPMem := List.mem_of_find?_eq_some hO
                    have hOpkMatch : oP.2.opkSk.length = 32 ∧ oP.2.opkPk = P.x25519Base oP.2.opkSk :=
                      hInv.opks_wf oP hoPMem
                    have hSidNotMem : SessionId.recvOPK kB j o ∉ dst.respSessions.map (·.sid) := by
                      intro hm
                      rcases List.mem_map.mp hm with ⟨r', hr', hEq⟩
                      have hUsed := hInv.resp_used_opk r' hr' kB j o hEq
                      exact Bool.false_ne_true (h2 ▸ List.contains_iff_mem.mpr hUsed)
                    have hOpksWf' : ∀ x ∈ dst.opkEntries.map (fun (idx, e) =>
                        if idx == (kB.val, j.val, o.val) then (idx, { e with consumed := true })
                        else (idx, e)),
                        x.2.opkSk.length = 32 ∧ x.2.opkPk = P.x25519Base x.2.opkSk := by
                      intro x hx
                      rcases List.mem_map.mp hx with ⟨⟨idx, e⟩, hy, rfl⟩
                      dsimp only; split_ifs <;> exact hInv.opks_wf (idx, e) hy
                    cases hSlotF : findHonestCtSlot S P tbl (spkFlatIdx S kB j) hdr.kemCt with
                    | some s =>
                      set tNew : Tag := ((pairFlatIdx S (spkFlatIdx S kB j) s).val,
                        buildDhPrefix (P.x25519 bP.2.spkSk hdr.ikAPk)
                          (P.x25519 kP.2.secIKA0 hdr.ekAPk) (P.x25519 bP.2.spkSk hdr.ekAPk)
                          (some (P.x25519 oP.2.opkSk hdr.ekAPk)))
                      simp only [hSlotF] at hp
                      cases hFP : findHonestPrincipal P dst.principals hdr.ikAPk with
                      | some _ =>
                        simp only [hFP, StateT.run_bind, StateT.run_set, StateT.run_pure,
                          pure_bind, mem_support_pure_iff] at hp
                        rw [hp]; dsimp only; rw [hSeenEq]
                        simpa only [hFP] using acceptResp_preserves_defInv P tbl hNoPk hNoEk dst hInv kB j
                          (.recvOPK kB j o) rfl kP.2 hkPMem bP.2 hbPMem (some oP.2.opkSk)
                          (some oP.2.opkPk) hOpkMatch hdr h1.1.1.1.1 h1.1.1.1.2 h1.1.2 h1.2
                          hCan hNotRep hSidNotMem _ hOpksWf' _ _
                          (fun _ hx => List.mem_cons_of_mem _ hx) (fun _ hx => hx)
                          (fun k' j' o' he => by cases he; exact List.mem_cons_self)
                          (fun _ _ _ he => by cases he)
                          default (some tNew) (addTag dst.prfTags tNew)
                          (addTag_nodup hInv.prfTags_nodup tNew)
                          (fun t ht => mem_addTag_of_mem ht tNew)
                          (fun t ht => Option.some.inj ht ▸ mem_addTag_self dst.prfTags tNew)
                          (by simp [hSlotF, tNew])
                          dst.exposed (fun q hq => mem_addTag_of_mem (hInv.exposed_mem q hq) tNew)
                          (fun _ h => Or.inl h)
                      | none =>
                        simp only [hFP, StateT.run_bind, StateT.run_monadLift, monadLift_self,
                          StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
                          mem_support_bind_iff, mem_support_pure_iff] at hp
                        rcases hp with ⟨resExp, hResExp, hEq⟩
                        rw [hEq]; dsimp only; rw [hSeenEq]
                        have hGoal := acceptResp_preserves_defInv P tbl hNoPk hNoEk dst hInv kB j
                          (.recvOPK kB j o) rfl kP.2 hkPMem bP.2 hbPMem (some oP.2.opkSk)
                          (some oP.2.opkPk) hOpkMatch hdr h1.1.1.1.1 h1.1.1.1.2 h1.1.2 h1.2
                          hCan hNotRep hSidNotMem _ hOpksWf' _ _
                          (fun _ hx => List.mem_cons_of_mem _ hx) (fun _ hx => hx)
                          (fun k' j' o' he => by cases he; exact List.mem_cons_self)
                          (fun _ _ _ he => by cases he)
                          default (some tNew) (addTag dst.prfTags tNew)
                          (addTag_nodup hInv.prfTags_nodup tNew)
                          (fun t ht => mem_addTag_of_mem ht tNew)
                          (fun t ht => Option.some.inj ht ▸ mem_addTag_self dst.prfTags tNew)
                          (by simp [hSlotF, tNew])
                          resExp.2
                          (fun q hq => by
                            rcases evalPrfCache_support_cases hResExp with ⟨h2', _⟩ | ⟨h2', _⟩
                            · rw [h2'] at hq; exact mem_addTag_of_mem (hInv.exposed_mem q hq) tNew
                            · rw [h2'] at hq
                              rcases List.mem_cons.mp hq with rfl | hq'
                              · exact mem_addTag_self dst.prfTags tNew
                              · exact mem_addTag_of_mem (hInv.exposed_mem q hq') tNew)
                          (fun q hq => by
                            rcases evalPrfCache_support_cases hResExp with ⟨h2', _⟩ | ⟨h2', _⟩
                            · rw [h2'] at hq; exact Or.inl hq
                            · rw [h2'] at hq
                              rcases List.mem_cons.mp hq with rfl | hq'
                              · exact Or.inr ⟨rfl, by simp [hFP]⟩
                              · exact Or.inl hq')
                        simpa only [hFP] using hGoal
                    | none =>
                      simp only [hSlotF] at hp
                      cases hDec : P.kemDecaps bP.2.pqspkSk hdr.kemCt with
                      | none => simp only [hDec, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
                      | some ss =>
                        simp only [hDec] at hp
                        cases hFP : findHonestPrincipal P dst.principals hdr.ikAPk <;>
                          (simp only [hFP, StateT.run_bind, StateT.run_set, StateT.run_pure,
                            pure_bind, mem_support_pure_iff] at hp;
                           rw [hp]; dsimp only; rw [hSeenEq];
                           simpa only [hFP] using acceptResp_preserves_defInv P tbl hNoPk hNoEk dst hInv kB j
                             (.recvOPK kB j o) rfl kP.2 hkPMem bP.2 hbPMem (some oP.2.opkSk)
                             (some oP.2.opkPk) hOpkMatch hdr h1.1.1.1.1 h1.1.1.1.2 h1.1.2 h1.2
                             hCan hNotRep hSidNotMem _ hOpksWf' _ _
                             (fun _ hx => List.mem_cons_of_mem _ hx) (fun _ hx => hx)
                             (fun k' j' o' he => by cases he; exact List.mem_cons_self)
                             (fun _ _ _ he => by cases he)
                             _ none dst.prfTags hInv.prfTags_nodup (fun _ h => h)
                             (fun _ h => by cases h) (by simp [hSlotF])
                             dst.exposed hInv.exposed_mem (fun _ h => Or.inl h))
                · simp only [hC, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
      · simp only [h2, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
  | acceptNoOPK kB j l hdr =>
    dsimp only [hndlDeferredImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases h1 : (hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
        hdr.opkId? == none && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32)
    · simp only [h1, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp
      rw [hp]; exact hInv
    · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
      cases h2 : dst.usedRecvNoOPK.contains (kB.val, j.val, l.val)
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hp
        cases h3 : koskSenderOk P dst.principals dst.advKeys hdr.ikAPk
        · simp only [h3, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp
          rw [hp]; exact hInv
        · simp only [h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
          cases hP : dst.principals.find? (fun (idx, _) => idx == kB.val) with
          | none => simp only [hP, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
          | some kP =>
            simp only [hP] at hp
            cases hB : dst.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
            | none => simp only [hB, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
            | some bP =>
              simp only [hB] at hp
              cases hPre : acceptKeysPreChecks P {
                  ikBSk := kP.2.secIKA0, ikBPk := kP.2.ikAPk, spkBSk := bP.2.spkSk,
                  spkBPk := bP.2.spkPk, opkBSk? := none, pqspkBSk := bP.2.pqspkSk,
                  pqspkBPk := bP.2.pqspkPk, trustedPeer := true,
                  replayOk := (checkAndMarkKyberBaseKeySeen dst.seenKyberBaseKeys
                    kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).1, hdr := hdr }
              · simp only [hPre, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp
                rw [hp]; exact hInv
              · simp only [hPre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
                simp only [Bool.and_eq_true, beq_iff_eq] at h1
                obtain ⟨hRepOk, hCan⟩ := acceptKeysPreChecks_canon_and_replay hPre
                have hNotRep : (kB.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) ∉ dst.seenKyberBaseKeys := by
                  cases hCont : dst.seenKyberBaseKeys.contains (kB.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk)
                  · intro hm; exact Bool.false_ne_true (hCont ▸ List.contains_iff_mem.mpr hm)
                  · simp only [checkAndMarkKyberBaseKeySeen, hCont, ↓reduceIte] at hRepOk
                    exact absurd hRepOk (by decide)
                have hSeenEq : (checkAndMarkKyberBaseKeySeen dst.seenKyberBaseKeys
                    kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).2 =
                    (kB.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) :: dst.seenKyberBaseKeys := by
                  have hCont : dst.seenKyberBaseKeys.contains
                      (kB.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) = false := by
                    cases hC' : dst.seenKyberBaseKeys.contains
                        (kB.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk)
                    · rfl
                    · exact absurd (List.contains_iff_mem.mp hC') hNotRep
                  simp only [checkAndMarkKyberBaseKeySeen, hCont, Bool.false_eq_true, ↓reduceIte]
                have hkPMem : (kB.val, kP.2) ∈ dst.principals := by
                  have hEq : kP.1 = kB.val := by simpa using List.find?_some hP
                  simpa [← hEq] using List.mem_of_find?_eq_some hP
                have hbPMem : ((kB.val, j.val), bP.2) ∈ dst.spkBundles := by
                  have hEq : bP.1 = (kB.val, j.val) := by simpa using List.find?_some hB
                  simpa [← hEq] using List.mem_of_find?_eq_some hB
                have hSidNotMem : SessionId.recvNoOPK kB j l ∉ dst.respSessions.map (·.sid) := by
                  intro hm
                  rcases List.mem_map.mp hm with ⟨r', hr', hEq⟩
                  have hUsed := hInv.resp_used_noopk r' hr' kB j l hEq
                  exact Bool.false_ne_true (h2 ▸ List.contains_iff_mem.mpr hUsed)
                cases hSlotF : findHonestCtSlot S P tbl (spkFlatIdx S kB j) hdr.kemCt with
                | some s =>
                  set tNew : Tag := ((pairFlatIdx S (spkFlatIdx S kB j) s).val,
                    buildDhPrefix (P.x25519 bP.2.spkSk hdr.ikAPk)
                      (P.x25519 kP.2.secIKA0 hdr.ekAPk) (P.x25519 bP.2.spkSk hdr.ekAPk) none)
                  simp only [hSlotF] at hp
                  cases hFP : findHonestPrincipal P dst.principals hdr.ikAPk with
                  | some _ =>
                    simp only [hFP, StateT.run_bind, StateT.run_set, StateT.run_pure,
                      pure_bind, mem_support_pure_iff] at hp
                    rw [hp]; dsimp only; rw [hSeenEq]
                    simpa only [hFP] using acceptResp_preserves_defInv P tbl hNoPk hNoEk dst hInv kB j
                      (.recvNoOPK kB j l) rfl kP.2 hkPMem bP.2 hbPMem none none trivial
                      hdr h1.1.1.1.1 h1.1.1.1.2 h1.1.2 h1.2 hCan hNotRep hSidNotMem
                      dst.opkEntries hInv.opks_wf _ _ (fun _ hx => hx)
                      (fun _ hx => List.mem_cons_of_mem _ hx)
                      (fun _ _ _ he => by cases he)
                      (fun k' j' l' he => by cases he; exact List.mem_cons_self)
                      default (some tNew) (addTag dst.prfTags tNew)
                      (addTag_nodup hInv.prfTags_nodup tNew)
                      (fun t ht => mem_addTag_of_mem ht tNew)
                      (fun t ht => Option.some.inj ht ▸ mem_addTag_self dst.prfTags tNew)
                      (by simp [hSlotF, tNew])
                      dst.exposed (fun q hq => mem_addTag_of_mem (hInv.exposed_mem q hq) tNew)
                      (fun _ h => Or.inl h)
                  | none =>
                    simp only [hFP, StateT.run_bind, StateT.run_monadLift, monadLift_self,
                      StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
                      mem_support_bind_iff, mem_support_pure_iff] at hp
                    rcases hp with ⟨resExp, hResExp, hEq⟩
                    rw [hEq]; dsimp only; rw [hSeenEq]
                    have hGoal := acceptResp_preserves_defInv P tbl hNoPk hNoEk dst hInv kB j
                      (.recvNoOPK kB j l) rfl kP.2 hkPMem bP.2 hbPMem none none trivial
                      hdr h1.1.1.1.1 h1.1.1.1.2 h1.1.2 h1.2 hCan hNotRep hSidNotMem
                      dst.opkEntries hInv.opks_wf _ _ (fun _ hx => hx)
                      (fun _ hx => List.mem_cons_of_mem _ hx)
                      (fun _ _ _ he => by cases he)
                      (fun k' j' l' he => by cases he; exact List.mem_cons_self)
                      default (some tNew) (addTag dst.prfTags tNew)
                      (addTag_nodup hInv.prfTags_nodup tNew)
                      (fun t ht => mem_addTag_of_mem ht tNew)
                      (fun t ht => Option.some.inj ht ▸ mem_addTag_self dst.prfTags tNew)
                      (by simp [hSlotF, tNew])
                      resExp.2
                      (fun q hq => by
                        rcases evalPrfCache_support_cases hResExp with ⟨h2', _⟩ | ⟨h2', _⟩
                        · rw [h2'] at hq; exact mem_addTag_of_mem (hInv.exposed_mem q hq) tNew
                        · rw [h2'] at hq
                          rcases List.mem_cons.mp hq with rfl | hq'
                          · exact mem_addTag_self dst.prfTags tNew
                          · exact mem_addTag_of_mem (hInv.exposed_mem q hq') tNew)
                      (fun q hq => by
                        rcases evalPrfCache_support_cases hResExp with ⟨h2', _⟩ | ⟨h2', _⟩
                        · rw [h2'] at hq; exact Or.inl hq
                        · rw [h2'] at hq
                          rcases List.mem_cons.mp hq with rfl | hq'
                          · exact Or.inr ⟨rfl, by simp [hFP]⟩
                          · exact Or.inl hq')
                    simpa only [hFP] using hGoal
                | none =>
                  simp only [hSlotF] at hp
                  cases hDec : P.kemDecaps bP.2.pqspkSk hdr.kemCt with
                  | none => simp only [hDec, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
                  | some ss =>
                    simp only [hDec] at hp
                    cases hFP : findHonestPrincipal P dst.principals hdr.ikAPk <;>
                      (simp only [hFP, StateT.run_bind, StateT.run_set, StateT.run_pure,
                        pure_bind, mem_support_pure_iff] at hp;
                       rw [hp]; dsimp only; rw [hSeenEq];
                       simpa only [hFP] using acceptResp_preserves_defInv P tbl hNoPk hNoEk dst hInv kB j
                         (.recvNoOPK kB j l) rfl kP.2 hkPMem bP.2 hbPMem none none trivial
                         hdr h1.1.1.1.1 h1.1.1.1.2 h1.1.2 h1.2 hCan hNotRep hSidNotMem
                         dst.opkEntries hInv.opks_wf _ _ (fun _ hx => hx)
                         (fun _ hx => List.mem_cons_of_mem _ hx)
                         (fun _ _ _ he => by cases he)
                         (fun k' j' l' he => by cases he; exact List.mem_cons_self)
                         _ none dst.prfTags hInv.prfTags_nodup (fun _ h => h)
                         (fun _ h => by cases h) (by simp [hSlotF])
                         dst.exposed hInv.exposed_mem (fun _ h => Or.inl h))
      · simp only [h2, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
  | testSession sid =>
    dsimp only [hndlDeferredImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hTest : isDefTestable dst sid
    · simp only [hTest, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp
      rw [hp]; exact hInv
    · simp only [hTest, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
      cases h1 : dst.sessions.find? (fun e => e.sid == sid) with
      | some e =>
        simp only [h1] at hp
        have heMem := List.mem_of_find?_eq_some h1
        have heSid : e.sid = sid := by simpa using List.find?_some h1
        let upd : DefInitEntry S → DefInitEntry S := fun s =>
          if s.sid == sid then { s with tested := true } else s
        have hUpdSid : ∀ s, (upd s).sid = s.sid := fun s => by dsimp [upd]; split_ifs <;> rfl
        have hUpdRid : ∀ s, (upd s).randId = s.randId := fun s => by dsimp [upd]; split_ifs <;> rfl
        have hUpdTag : ∀ s, (upd s).tag? = s.tag? := fun s => by dsimp [upd]; split_ifs <;> rfl
        have hUpdPart : ∀ s r, defPartner P (upd s) r = defPartner P s r := fun s r => by
          dsimp [upd]; split_ifs <;> rfl
        have hMapSid : (dst.sessions.map upd).map (·.sid) = dst.sessions.map (·.sid) := by
          rw [List.map_map]; exact List.map_congr_left fun s _ => hUpdSid s
        have hUpdInj : ∀ s₁ ∈ dst.sessions, ∀ s₂ ∈ dst.sessions, upd s₁ = upd s₂ → s₁ = s₂ := by
          intro s₁ hs₁ s₂ hs₂ hEq
          have hS : s₁.sid = s₂.sid := by rw [← hUpdSid s₁, ← hUpdSid s₂, hEq]
          exact eq_of_mem_nodup_map hInv.sess_nodup hs₁ hs₂ hS
        have hFinishTestInit : ∀ (tested' : List (Tag × DRKey)),
            (∀ q ∈ tested', q.1 ∈ dst.prfTags) →
            (∀ q ∈ tested', q ∈ dst.tested ∨ e.tag? = some q.1) →
            (∀ t, e.tag? = some t → (tested'.find? (fun p => p.1 == t)).isSome = true) →
            (∀ t, (dst.tested.find? (fun p => p.1 == t)).isSome = true →
              (tested'.find? (fun p => p.1 == t)).isSome = true) →
            DefInv S P tbl { dst with sessions := dst.sessions.map upd, tested := tested' } := by
          intro tested' hTMem hTSrc hETIn hTMono
          refine ⟨hInv.prins_wf, hInv.prins_nodup, hInv.spks_wf, hInv.spks_nodup,
            hInv.opks_wf, hInv.adv_wf, by rw [hMapSid]; exact hInv.sess_nodup, ?_, hInv.resp_wf,
            hInv.resp_replay_nodup, hInv.resp_sid_nodup, hInv.resp_used_opk, hInv.resp_used_noopk,
            hInv.prfTags_nodup, ?_, hInv.resp_tag_mem, hInv.exposed_mem, hTMem, ?_, ?_, ?_,
            fun r hr hT t ht => hTMono t (hInv.resp_tested_in r hr hT t ht),
            ?_, hInv.resp_rid_lt, ?_, hInv.resp_rid_inj, ?_⟩
          · intro s hs
            rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
            dsimp only [upd]; split_ifs <;> exact hInv.init_wf s0 hs0
          · intro s hs t ht
            rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
            rw [hUpdTag] at ht; exact hInv.init_tag_mem s0 hs0 t ht
          · intro q hq
            rcases hInv.exposed_src q hq with ⟨s0, hs0, hSt, hSb⟩ | ⟨r, hr, hRt, hRb⟩
            · left; refine ⟨upd s0, List.mem_map.mpr ⟨s0, hs0, rfl⟩, by rw [hUpdTag]; exact hSt, ?_⟩
              dsimp only [upd]; split_ifs <;> exact hSb
            · right; exact ⟨r, hr, hRt, hRb⟩
          · intro q hq
            rcases hTSrc q hq with hOld | hETag
            · rcases hInv.tested_src q hOld with ⟨s0, hs0, hSt, hSb⟩ | ⟨r, hr, hRt, hRb⟩
              · left; refine ⟨upd s0, List.mem_map.mpr ⟨s0, hs0, rfl⟩, by rw [hUpdTag]; exact hSt, ?_⟩
                dsimp only [upd]; split_ifs
                · rfl
                · exact hSb
              · right; exact ⟨r, hr, hRt, hRb⟩
            · left; refine ⟨upd e, List.mem_map.mpr ⟨e, heMem, rfl⟩, by rw [hUpdTag]; exact hETag, ?_⟩
              simp [upd, heSid]
          · intro s hs hT t ht
            rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
            rw [hUpdTag] at ht
            by_cases hEqSid : s0.sid = sid
            · have hs0Eq : s0 = e := eq_of_mem_nodup_map hInv.sess_nodup hs0 heMem (hEqSid.trans heSid.symm)
              subst hs0Eq; exact hETIn t ht
            · have hBeq : (s0.sid == sid) = false := beq_false_of_ne hEqSid
              simp only [upd, hBeq, Bool.false_eq_true, ↓reduceIte] at hT
              exact hTMono t (hInv.init_tested_in s0 hs0 hT t ht)
          · intro s hs
            rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
            rw [hUpdRid]; exact hInv.init_rid_lt s0 hs0
          · intro s₁ hs₁ s₂ hs₂ hEq
            rcases List.mem_map.mp hs₁ with ⟨a, ha, rfl⟩
            rcases List.mem_map.mp hs₂ with ⟨b, hb, rfl⟩
            rw [hUpdRid, hUpdRid] at hEq
            rw [hInv.init_rid_inj a ha b hb hEq]
          · intro s hs r hr
            rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
            rw [hUpdRid, hUpdPart]; exact hInv.init_resp_rid_iff s0 hs0 r hr
        cases hET : e.tag? with
        | none =>
          simp only [hET, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            mem_support_pure_iff] at hp
          rw [hp]; dsimp only
          exact hFinishTestInit dst.tested hInv.tested_mem (fun _ h => Or.inl h)
            (fun _ h => by cases hET.symm.trans h) (fun _ h => h)
        | some t =>
          simp only [hET, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
            StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
          rcases hp with ⟨resT, hResT, hEq⟩
          rw [hEq]; dsimp only
          refine hFinishTestInit resT.2 ?_ ?_ ?_ (fun t' h' => evalPrfCache_find?_mono hResT h')
          · intro q hq
            rcases evalPrfCache_support_cases hResT with ⟨h2, _⟩ | ⟨h2, _⟩
            · rw [h2] at hq; exact hInv.tested_mem q hq
            · rw [h2] at hq
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact hInv.init_tag_mem e heMem t hET
              · exact hInv.tested_mem q hq'
          · intro q hq
            rcases evalPrfCache_support_cases hResT with ⟨h2, _⟩ | ⟨h2, _⟩
            · rw [h2] at hq; exact Or.inl hq
            · rw [h2] at hq
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact Or.inr hET
              · exact Or.inl hq'
          · intro t' ht'
            rw [← Option.some.inj (hET.symm.trans ht')]
            exact evalPrfCache_find?_isSome hResT
      | none =>
        simp only [h1] at hp
        cases h2 : dst.respSessions.find? (fun r => r.sid == sid) with
        | none => simp only [h2, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
        | some r =>
          simp only [h2] at hp
          have hrMem := List.mem_of_find?_eq_some h2
          have hrSid : r.sid = sid := by simpa using List.find?_some h2
          let upd : DefRespEntry S → DefRespEntry S := fun x =>
            if x.sid == sid then { x with tested := true } else x
          have hUpdSid : ∀ x, (upd x).sid = x.sid := fun x => by dsimp [upd]; split_ifs <;> rfl
          have hUpdRep : ∀ x, respReplayTuple (upd x) = respReplayTuple x := fun x => by
            dsimp [upd, respReplayTuple]; split_ifs <;> rfl
          have hUpdRid : ∀ x, (upd x).randId = x.randId := fun x => by dsimp [upd]; split_ifs <;> rfl
          have hUpdTag : ∀ x, (upd x).tag? = x.tag? := fun x => by dsimp [upd]; split_ifs <;> rfl
          have hUpdPart : ∀ s x, defPartner P s (upd x) = defPartner P s x := fun s x => by
            dsimp [upd]; split_ifs <;> rfl
          have hMapSid : (dst.respSessions.map upd).map (·.sid) = dst.respSessions.map (·.sid) := by
            rw [List.map_map]; exact List.map_congr_left fun x _ => hUpdSid x
          have hMapRep : (dst.respSessions.map upd).map respReplayTuple =
              dst.respSessions.map respReplayTuple := by
            rw [List.map_map]; exact List.map_congr_left fun x _ => hUpdRep x
          have hFinishTestResp : ∀ (tested' : List (Tag × DRKey)),
              (∀ q ∈ tested', q.1 ∈ dst.prfTags) →
              (∀ q ∈ tested', q ∈ dst.tested ∨ r.tag? = some q.1) →
              (∀ t, r.tag? = some t → (tested'.find? (fun p => p.1 == t)).isSome = true) →
              (∀ t, (dst.tested.find? (fun p => p.1 == t)).isSome = true →
                (tested'.find? (fun p => p.1 == t)).isSome = true) →
              DefInv S P tbl { dst with respSessions := dst.respSessions.map upd, tested := tested' } := by
            intro tested' hTMem hTSrc hRTIn hTMono
            refine ⟨hInv.prins_wf, hInv.prins_nodup, hInv.spks_wf, hInv.spks_nodup,
              hInv.opks_wf, hInv.adv_wf, hInv.sess_nodup, hInv.init_wf, ?_,
              by rw [hMapRep]; exact hInv.resp_replay_nodup,
              by rw [hMapSid]; exact hInv.resp_sid_nodup, ?_, ?_, hInv.prfTags_nodup,
              hInv.init_tag_mem, ?_, hInv.exposed_mem, hTMem, ?_, ?_,
              fun s hs hT t ht => hTMono t (hInv.init_tested_in s hs hT t ht), ?_,
              hInv.init_rid_lt, ?_, hInv.init_rid_inj, ?_, ?_⟩
            · intro x hx
              rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
              dsimp only [upd]; split_ifs <;> exact hInv.resp_wf x0 hx0
            · intro x hx k' j' o' hSid
              rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
              rw [hUpdSid] at hSid; exact hInv.resp_used_opk x0 hx0 k' j' o' hSid
            · intro x hx k' j' l' hSid
              rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
              rw [hUpdSid] at hSid; exact hInv.resp_used_noopk x0 hx0 k' j' l' hSid
            · intro x hx t ht
              rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
              rw [hUpdTag] at ht; exact hInv.resp_tag_mem x0 hx0 t ht
            · intro q hq
              rcases hInv.exposed_src q hq with ⟨s, hs, hSt, hSb⟩ | ⟨x0, hx0, hRt, hRb⟩
              · left; exact ⟨s, hs, hSt, hSb⟩
              · right; refine ⟨upd x0, List.mem_map.mpr ⟨x0, hx0, rfl⟩, by rw [hUpdTag]; exact hRt, ?_⟩
                dsimp only [upd]; split_ifs <;> exact hRb
            · intro q hq
              rcases hTSrc q hq with hOld | hRTag
              · rcases hInv.tested_src q hOld with ⟨s, hs, hSt, hSb⟩ | ⟨x0, hx0, hRt, hRb⟩
                · left; exact ⟨s, hs, hSt, hSb⟩
                · right; refine ⟨upd x0, List.mem_map.mpr ⟨x0, hx0, rfl⟩, by rw [hUpdTag]; exact hRt, ?_⟩
                  dsimp only [upd]; split_ifs
                  · rfl
                  · exact hRb
              · right; refine ⟨upd r, List.mem_map.mpr ⟨r, hrMem, rfl⟩, by rw [hUpdTag]; exact hRTag, ?_⟩
                simp [upd, hrSid]
            · intro x hx hT t ht
              rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
              rw [hUpdTag] at ht
              by_cases hEqSid : x0.sid = sid
              · have hx0Eq : x0 = r := eq_of_mem_nodup_map hInv.resp_sid_nodup hx0 hrMem (hEqSid.trans hrSid.symm)
                subst hx0Eq; exact hRTIn t ht
              · have hBeq : (x0.sid == sid) = false := beq_false_of_ne hEqSid
                simp only [upd, hBeq, Bool.false_eq_true, ↓reduceIte] at hT
                exact hTMono t (hInv.resp_tested_in x0 hx0 hT t ht)
            · intro x hx
              rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
              rw [hUpdRid]; exact hInv.resp_rid_lt x0 hx0
            · intro x₁ hx₁ x₂ hx₂ hEq
              rcases List.mem_map.mp hx₁ with ⟨a, ha, rfl⟩
              rcases List.mem_map.mp hx₂ with ⟨b, hb, rfl⟩
              rw [hUpdRid, hUpdRid] at hEq
              rw [hInv.resp_rid_inj a ha b hb hEq]
            · intro s hs x hx
              rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
              rw [hUpdRid, hUpdPart]; exact hInv.init_resp_rid_iff s hs x0 hx0
          cases hRT : r.tag? with
          | none =>
            simp only [hRT, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
              mem_support_pure_iff] at hp
            rw [hp]; dsimp only
            exact hFinishTestResp dst.tested hInv.tested_mem (fun _ h => Or.inl h)
              (fun _ h => by cases hRT.symm.trans h) (fun _ h => h)
          | some t =>
            simp only [hRT, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
              StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
            rcases hp with ⟨resT, hResT, hEq⟩
            rw [hEq]; dsimp only
            refine hFinishTestResp resT.2 ?_ ?_ ?_ (fun t' h' => evalPrfCache_find?_mono hResT h')
            · intro q hq
              rcases evalPrfCache_support_cases hResT with ⟨h2', _⟩ | ⟨h2', _⟩
              · rw [h2'] at hq; exact hInv.tested_mem q hq
              · rw [h2'] at hq
                rcases List.mem_cons.mp hq with rfl | hq'
                · exact hInv.resp_tag_mem r hrMem t hRT
                · exact hInv.tested_mem q hq'
            · intro q hq
              rcases evalPrfCache_support_cases hResT with ⟨h2', _⟩ | ⟨h2', _⟩
              · rw [h2'] at hq; exact Or.inl hq
              · rw [h2'] at hq
                rcases List.mem_cons.mp hq with rfl | hq'
                · exact Or.inr hRT
                · exact Or.inl hq'
            · intro t' ht'
              rw [← Option.some.inj (hRT.symm.trans ht')]
              exact evalPrfCache_find?_isSome hResT
  | revealSessionKey sid =>
    dsimp only [hndlDeferredImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases h1 : dst.sessions.find? (fun e => e.sid == sid) with
    | some e =>
      simp only [h1] at hp
      cases hT : e.tested
      · simp only [hT, Bool.false_eq_true, ↓reduceIte] at hp
        have heMem := List.mem_of_find?_eq_some h1
        have heSid : e.sid = sid := by simpa using List.find?_some h1
        let upd : DefInitEntry S → DefInitEntry S := fun s =>
          if s.sid == sid then { s with revealed := true } else s
        have hUpdSid : ∀ s, (upd s).sid = s.sid := fun s => by dsimp [upd]; split_ifs <;> rfl
        have hUpdRid : ∀ s, (upd s).randId = s.randId := fun s => by dsimp [upd]; split_ifs <;> rfl
        have hUpdTag : ∀ s, (upd s).tag? = s.tag? := fun s => by dsimp [upd]; split_ifs <;> rfl
        have hUpdTest : ∀ s, (upd s).tested = s.tested := fun s => by dsimp [upd]; split_ifs <;> rfl
        have hUpdPart : ∀ s r, defPartner P (upd s) r = defPartner P s r := fun s r => by
          dsimp [upd]; split_ifs <;> rfl
        have hMapSid : (dst.sessions.map upd).map (·.sid) = dst.sessions.map (·.sid) := by
          rw [List.map_map]; exact List.map_congr_left fun s _ => hUpdSid s
        have hFinishRevInit : ∀ (exposed' : List (Tag × DRKey)),
            (∀ q ∈ exposed', q.1 ∈ dst.prfTags) →
            (∀ q ∈ exposed', q ∈ dst.exposed ∨ e.tag? = some q.1) →
            DefInv S P tbl { dst with sessions := dst.sessions.map upd, exposed := exposed' } := by
          intro exposed' hEMem hESrc
          refine ⟨hInv.prins_wf, hInv.prins_nodup, hInv.spks_wf, hInv.spks_nodup,
            hInv.opks_wf, hInv.adv_wf, by rw [hMapSid]; exact hInv.sess_nodup, ?_, hInv.resp_wf,
            hInv.resp_replay_nodup, hInv.resp_sid_nodup, hInv.resp_used_opk, hInv.resp_used_noopk,
            hInv.prfTags_nodup, ?_, hInv.resp_tag_mem, hEMem, hInv.tested_mem, ?_, ?_, ?_,
            hInv.resp_tested_in, ?_, hInv.resp_rid_lt, ?_, hInv.resp_rid_inj, ?_⟩
          · intro s hs
            rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
            dsimp only [upd]; split_ifs <;> exact hInv.init_wf s0 hs0
          · intro s hs t ht
            rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
            rw [hUpdTag] at ht; exact hInv.init_tag_mem s0 hs0 t ht
          · intro q hq
            rcases hESrc q hq with hOld | hETag
            · rcases hInv.exposed_src q hOld with ⟨s0, hs0, hSt, hSb⟩ | ⟨r, hr, hRt, hRb⟩
              · left; refine ⟨upd s0, List.mem_map.mpr ⟨s0, hs0, rfl⟩, by rw [hUpdTag]; exact hSt, ?_⟩
                dsimp only [upd]; split_ifs
                · right; rfl
                · exact hSb
              · right; exact ⟨r, hr, hRt, hRb⟩
            · left; refine ⟨upd e, List.mem_map.mpr ⟨e, heMem, rfl⟩, by rw [hUpdTag]; exact hETag, ?_⟩
              right; simp [upd, heSid]
          · intro q hq
            rcases hInv.tested_src q hq with ⟨s0, hs0, hSt, hSb⟩ | ⟨r, hr, hRt, hRb⟩
            · left; exact ⟨upd s0, List.mem_map.mpr ⟨s0, hs0, rfl⟩, by rw [hUpdTag]; exact hSt,
                by rw [hUpdTest]; exact hSb⟩
            · right; exact ⟨r, hr, hRt, hRb⟩
          · intro s hs hTest' t ht
            rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
            rw [hUpdTest] at hTest'; rw [hUpdTag] at ht
            exact hInv.init_tested_in s0 hs0 hTest' t ht
          · intro s hs
            rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
            rw [hUpdRid]; exact hInv.init_rid_lt s0 hs0
          · intro s₁ hs₁ s₂ hs₂ hEq
            rcases List.mem_map.mp hs₁ with ⟨a, ha, rfl⟩
            rcases List.mem_map.mp hs₂ with ⟨b, hb, rfl⟩
            rw [hUpdRid, hUpdRid] at hEq
            rw [hInv.init_rid_inj a ha b hb hEq]
          · intro s hs r hr
            rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
            rw [hUpdRid, hUpdPart]; exact hInv.init_resp_rid_iff s0 hs0 r hr
        cases hET : e.tag? with
        | none =>
          simp only [hET, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            mem_support_pure_iff] at hp
          rw [hp]; dsimp only
          exact hFinishRevInit dst.exposed hInv.exposed_mem (fun _ h => Or.inl h)
        | some t =>
          simp only [hET, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
            StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
          rcases hp with ⟨resE, hResE, hEq⟩
          rw [hEq]; dsimp only
          refine hFinishRevInit resE.2 ?_ ?_
          · intro q hq
            rcases evalPrfCache_support_cases hResE with ⟨h2, _⟩ | ⟨h2, _⟩
            · rw [h2] at hq; exact hInv.exposed_mem q hq
            · rw [h2] at hq
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact hInv.init_tag_mem e heMem t hET
              · exact hInv.exposed_mem q hq'
          · intro q hq
            rcases evalPrfCache_support_cases hResE with ⟨h2, _⟩ | ⟨h2, _⟩
            · rw [h2] at hq; exact Or.inl hq
            · rw [h2] at hq
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact Or.inr hET
              · exact Or.inl hq'
      · simp only [hT, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
    | none =>
      simp only [h1] at hp
      cases h2 : dst.respSessions.find? (fun r => r.sid == sid) with
      | none => simp only [h2, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
      | some r =>
        simp only [h2] at hp
        cases hT : r.tested
        · simp only [hT, Bool.false_eq_true, ↓reduceIte] at hp
          have hrMem := List.mem_of_find?_eq_some h2
          have hrSid : r.sid = sid := by simpa using List.find?_some h2
          let upd : DefRespEntry S → DefRespEntry S := fun x =>
            if x.sid == sid then { x with revealed := true } else x
          have hUpdSid : ∀ x, (upd x).sid = x.sid := fun x => by dsimp [upd]; split_ifs <;> rfl
          have hUpdRep : ∀ x, respReplayTuple (upd x) = respReplayTuple x := fun x => by
            dsimp [upd, respReplayTuple]; split_ifs <;> rfl
          have hUpdRid : ∀ x, (upd x).randId = x.randId := fun x => by dsimp [upd]; split_ifs <;> rfl
          have hUpdTag : ∀ x, (upd x).tag? = x.tag? := fun x => by dsimp [upd]; split_ifs <;> rfl
          have hUpdTest : ∀ x, (upd x).tested = x.tested := fun x => by dsimp [upd]; split_ifs <;> rfl
          have hUpdPart : ∀ s x, defPartner P s (upd x) = defPartner P s x := fun s x => by
            dsimp [upd]; split_ifs <;> rfl
          have hMapSid : (dst.respSessions.map upd).map (·.sid) = dst.respSessions.map (·.sid) := by
            rw [List.map_map]; exact List.map_congr_left fun x _ => hUpdSid x
          have hMapRep : (dst.respSessions.map upd).map respReplayTuple =
              dst.respSessions.map respReplayTuple := by
            rw [List.map_map]; exact List.map_congr_left fun x _ => hUpdRep x
          have hFinishRevResp : ∀ (exposed' : List (Tag × DRKey)),
              (∀ q ∈ exposed', q.1 ∈ dst.prfTags) →
              (∀ q ∈ exposed', q ∈ dst.exposed ∨ r.tag? = some q.1) →
              DefInv S P tbl { dst with respSessions := dst.respSessions.map upd, exposed := exposed' } := by
            intro exposed' hEMem hESrc
            refine ⟨hInv.prins_wf, hInv.prins_nodup, hInv.spks_wf, hInv.spks_nodup,
              hInv.opks_wf, hInv.adv_wf, hInv.sess_nodup, hInv.init_wf, ?_,
              by rw [hMapRep]; exact hInv.resp_replay_nodup,
              by rw [hMapSid]; exact hInv.resp_sid_nodup, ?_, ?_, hInv.prfTags_nodup,
              hInv.init_tag_mem, ?_, hEMem, hInv.tested_mem, ?_, ?_, hInv.init_tested_in, ?_,
              hInv.init_rid_lt, ?_, hInv.init_rid_inj, ?_, ?_⟩
            · intro x hx
              rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
              dsimp only [upd]; split_ifs <;> exact hInv.resp_wf x0 hx0
            · intro x hx k' j' o' hSid
              rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
              rw [hUpdSid] at hSid; exact hInv.resp_used_opk x0 hx0 k' j' o' hSid
            · intro x hx k' j' l' hSid
              rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
              rw [hUpdSid] at hSid; exact hInv.resp_used_noopk x0 hx0 k' j' l' hSid
            · intro x hx t ht
              rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
              rw [hUpdTag] at ht; exact hInv.resp_tag_mem x0 hx0 t ht
            · intro q hq
              rcases hESrc q hq with hOld | hRTag
              · rcases hInv.exposed_src q hOld with ⟨s, hs, hSt, hSb⟩ | ⟨x0, hx0, hRt, hRb⟩
                · left; exact ⟨s, hs, hSt, hSb⟩
                · right; refine ⟨upd x0, List.mem_map.mpr ⟨x0, hx0, rfl⟩, by rw [hUpdTag]; exact hRt, ?_⟩
                  dsimp only [upd]; split_ifs
                  · right; rfl
                  · exact hRb
              · right; refine ⟨upd r, List.mem_map.mpr ⟨r, hrMem, rfl⟩, by rw [hUpdTag]; exact hRTag, ?_⟩
                right; simp [upd, hrSid]
            · intro q hq
              rcases hInv.tested_src q hq with ⟨s, hs, hSt, hSb⟩ | ⟨x0, hx0, hRt, hRb⟩
              · left; exact ⟨s, hs, hSt, hSb⟩
              · right; exact ⟨upd x0, List.mem_map.mpr ⟨x0, hx0, rfl⟩, by rw [hUpdTag]; exact hRt,
                  by rw [hUpdTest]; exact hRb⟩
            · intro x hx hTest' t ht
              rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
              rw [hUpdTest] at hTest'; rw [hUpdTag] at ht
              exact hInv.resp_tested_in x0 hx0 hTest' t ht
            · intro x hx
              rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
              rw [hUpdRid]; exact hInv.resp_rid_lt x0 hx0
            · intro x₁ hx₁ x₂ hx₂ hEq
              rcases List.mem_map.mp hx₁ with ⟨a, ha, rfl⟩
              rcases List.mem_map.mp hx₂ with ⟨b, hb, rfl⟩
              rw [hUpdRid, hUpdRid] at hEq
              rw [hInv.resp_rid_inj a ha b hb hEq]
            · intro s hs x hx
              rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
              rw [hUpdRid, hUpdPart]; exact hInv.init_resp_rid_iff s hs x0 hx0
          cases hRT : r.tag? with
          | none =>
            simp only [hRT, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
              mem_support_pure_iff] at hp
            rw [hp]; dsimp only
            exact hFinishRevResp dst.exposed hInv.exposed_mem (fun _ h => Or.inl h)
          | some t =>
            simp only [hRT, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
              StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
            rcases hp with ⟨resE, hResE, hEq⟩
            rw [hEq]; dsimp only
            refine hFinishRevResp resE.2 ?_ ?_
            · intro q hq
              rcases evalPrfCache_support_cases hResE with ⟨h2', _⟩ | ⟨h2', _⟩
              · rw [h2'] at hq; exact hInv.exposed_mem q hq
              · rw [h2'] at hq
                rcases List.mem_cons.mp hq with rfl | hq'
                · exact hInv.resp_tag_mem r hrMem t hRT
                · exact hInv.exposed_mem q hq'
            · intro q hq
              rcases evalPrfCache_support_cases hResE with ⟨h2', _⟩ | ⟨h2', _⟩
              · rw [h2'] at hq; exact Or.inl hq
              · rw [h2'] at hq
                rcases List.mem_cons.mp hq with rfl | hq'
                · exact Or.inr hRT
                · exact Or.inl hq'
        · simp only [hT, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
  | revealSpkSk u j =>
    dsimp only [hndlDeferredImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hF : dst.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) with
    | none => simp only [hF, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
    | some _ =>
      simp only [hF, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
        mem_support_pure_iff] at hp
      rw [hp]; dsimp only
      let upd : (Nat × Nat) × SpkBundleEntry → (Nat × Nat) × SpkBundleEntry := fun (idx, b) =>
        if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b)
      have hUpdFst : ∀ x, (upd x).1 = x.1 := fun x => by dsimp [upd]; split_ifs <;> rfl
      have hUpdFields : ∀ x,
          (upd x).2.spkSk = x.2.spkSk ∧ (upd x).2.spkPk = x.2.spkPk ∧
          (upd x).2.pqspkPk = x.2.pqspkPk := fun x => by
        dsimp [upd]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
      have hMapFst : (dst.spkBundles.map upd).map Prod.fst = dst.spkBundles.map Prod.fst := by
        rw [List.map_map]; exact List.map_congr_left fun x _ => hUpdFst x
      refine ⟨hInv.prins_wf, hInv.prins_nodup, ?_, by rw [hMapFst]; exact hInv.spks_nodup,
        hInv.opks_wf, hInv.adv_wf, hInv.sess_nodup, hInv.init_wf, ?_, hInv.resp_replay_nodup,
        hInv.resp_sid_nodup, hInv.resp_used_opk, hInv.resp_used_noopk, hInv.prfTags_nodup,
        hInv.init_tag_mem, hInv.resp_tag_mem, hInv.exposed_mem, hInv.tested_mem,
        hInv.exposed_src, hInv.tested_src, hInv.init_tested_in, hInv.resp_tested_in,
        hInv.init_rid_lt, hInv.resp_rid_lt, hInv.init_rid_inj, hInv.resp_rid_inj,
        hInv.init_resp_rid_iff⟩
      · intro x hx
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        obtain ⟨h1, h2, hu, hj, h3⟩ := hInv.spks_wf y hy
        refine ⟨by rw [(hUpdFields y).1]; exact h1,
          by rw [(hUpdFields y).1, (hUpdFields y).2.1]; exact h2,
          by rw [hUpdFst]; exact hu, by rw [hUpdFst]; exact hj, ?_⟩
        rw [(hUpdFields y).2.2]
        have hFinEq : spkFlatIdx S ⟨(upd y).1.1, by rw [hUpdFst]; exact hu⟩
            ⟨(upd y).1.2, by rw [hUpdFst]; exact hj⟩ =
            spkFlatIdx S ⟨y.1.1, hu⟩ ⟨y.1.2, hj⟩ := by
          apply congrArg₂ (spkFlatIdx S)
          · exact Fin.ext (congrArg Prod.fst (hUpdFst y))
          · exact Fin.ext (congrArg Prod.snd (hUpdFst y))
        rw [hFinEq]; exact h3
      · intro r hr
        obtain ⟨kB, j', kE, bE, opkSk?, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ :=
          hInv.resp_wf r hr
        have hMem : upd ((kB.val, j'.val), bE) ∈ dst.spkBundles.map upd :=
          List.mem_map.mpr ⟨_, c3, rfl⟩
        have hPair : ((kB.val, j'.val), (upd ((kB.val, j'.val), bE)).2) = upd ((kB.val, j'.val), bE) :=
          Prod.ext (hUpdFst ((kB.val, j'.val), bE)).symm rfl
        refine ⟨kB, j', kE, (upd ((kB.val, j'.val), bE)).2, opkSk?, c1, c2, hPair ▸ hMem, c4, ?_, ?_,
          c7, c8, c9, c10, c11, c12, c13, ?_⟩
        · rw [(hUpdFields ((kB.val, j'.val), bE)).2.1]; exact c5
        · rw [(hUpdFields ((kB.val, j'.val), bE)).2.2]; exact c6
        · rw [(hUpdFields ((kB.val, j'.val), bE)).1]; exact c14
  | registerKey sk =>
    dsimp only [hndlDeferredImpl, registerAdvKey] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hL : (sk.length != 32)
    · simp only [hL, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
        StateT.run_pure, pure_bind, mem_support_pure_iff] at hp
      rw [hp]; dsimp only
      have hSkLen : sk.length = 32 := by simpa using hL
      refine ⟨hInv.prins_wf, hInv.prins_nodup, hInv.spks_wf, hInv.spks_nodup, hInv.opks_wf,
        ?_, hInv.sess_nodup, hInv.init_wf, hInv.resp_wf, hInv.resp_replay_nodup,
        hInv.resp_sid_nodup, hInv.resp_used_opk, hInv.resp_used_noopk, hInv.prfTags_nodup,
        hInv.init_tag_mem, hInv.resp_tag_mem, hInv.exposed_mem, hInv.tested_mem,
        hInv.exposed_src, hInv.tested_src, hInv.init_tested_in, hInv.resp_tested_in,
        hInv.init_rid_lt, hInv.resp_rid_lt, hInv.init_rid_inj, hInv.resp_rid_inj,
        hInv.init_resp_rid_iff⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨hSkLen, rfl⟩
      · exact hInv.adv_wf x hx'
    · simp only [hL, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hInv
  | roQuery _ =>
    dsimp only [hndlDeferredImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
      mem_support_pure_iff] at hp
    rw [hp]; exact hInv
  | revealDhSecrets =>
    dsimp only [hndlDeferredImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
      mem_support_pure_iff] at hp
    rw [hp]; exact hInv

end Computational.Proofs.Hndl.Pqxdh.Hop4DefBase
