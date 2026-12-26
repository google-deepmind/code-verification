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
    QueryImpl (keyIndSpec S) (StateT (DefState S) ProbComp) := QueryImpl.mk fun q => do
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
  · congr 1
    funext s
    simp only [Function.comp_apply, assembleInit, isKeyIndInitStillFresh, isDefInitStillFresh,
      keyIndInitCorruptionClause, Bool.false_eq_true, ↓reduceIte, List.all_map]; rfl
  · congr 1
    funext r
    simp only [Function.comp_apply, isKeyIndRespStillFresh, isDefRespStillFresh,
      List.any_map, List.all_map, assembleResp]
    congr 1
    congr 1
    · congr 1
      congr 1
      funext x
      simp only [Function.comp_apply, keyIndInitCorruptionClause, assembleInit, Bool.false_eq_true,
        ↓reduceIte, Bool.and_assoc, keyIndPartner, defPartner]

private theorem find?_map_pred {α β : Type} (f : α → β) (p : β → Bool) (q : α → Bool)
    (h : ∀ x, p (f x) = q x) (L : List α) :
    (L.map f).find? p = (L.find? q).map f := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.find?_cons, h]
    cases q x <;> simp [ih]

theorem find?_map_assembleInit {S : Setup} (prfMap : List (Tag × DRKey))
    (randMap : List (Nat × DRKey)) (L : List (DefInitEntry S)) (sid : SessionId S) :
    (L.map (assembleInit prfMap randMap)).find? (fun e => e.sid == sid) =
      (L.find? (fun e => e.sid == sid)).map (assembleInit prfMap randMap) :=
  find?_map_pred _ _ _ (fun _ => rfl) L

theorem find?_map_assembleResp {S : Setup} (prfMap : List (Tag × DRKey))
    (randMap : List (Nat × DRKey)) (L : List (DefRespEntry S)) (sid : SessionId S) :
    (L.map (assembleResp prfMap randMap)).find? (fun r => r.sid == sid) =
      (L.find? (fun r => r.sid == sid)).map (assembleResp prfMap randMap) :=
  find?_map_pred _ _ _ (fun _ => rfl) L

theorem isKeyIndSessionTestable_assemble {S : Setup} (secb : Bool) (dst : DefState S)
    (prfMap : List (Tag × DRKey)) (randMap : List (Nat × DRKey)) (sid : SessionId S) :
    isKeyIndSessionTestable (assembleState secb dst prfMap randMap).base sid =
      isDefTestable dst sid := by
  unfold isKeyIndSessionTestable isDefTestable assembleState
  dsimp only
  rw [find?_map_assembleInit, find?_map_assembleResp]
  cases dst.sessions.find? (fun e => e.sid == sid) <;> try rfl
  cases dst.respSessions.find? (fun r => r.sid == sid) <;> rfl

theorem keyIndPartnerRandKey?_assemble {S : Setup} (P : Primitives)
    (prfMap : List (Tag × DRKey)) (randMap : List (Nat × DRKey))
    (L : List (DefRespEntry S)) (s : DefInitEntry S) :
    keyIndPartnerRandKey? P (L.map (assembleResp prfMap randMap)) (assembleInit prfMap randMap s) =
      (L.find? (fun r => defPartner P s r)).map (fun r => lookupKey randMap r.randId) := by
  unfold keyIndPartnerRandKey?
  rw [find?_map_pred (assembleResp prfMap randMap) _ (fun r => defPartner P s r) (fun _ => rfl) L,
    Option.map_map]; rfl

theorem find?_partner_assembleInit {S : Setup} (P : Primitives)
    (prfMap : List (Tag × DRKey)) (randMap : List (Nat × DRKey))
    (L : List (DefInitEntry S)) (r : DefRespEntry S) :
    (L.map (assembleInit prfMap randMap)).find? (fun s =>
        keyIndPartner P s (assembleResp prfMap randMap r)) =
      (L.find? (fun s => defPartner P s r)).map (assembleInit prfMap randMap) :=
  find?_map_pred _ _ _ (fun _ => rfl) L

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
    DefInv S P tbl (DefState.empty S) := by
  constructor <;> first | exact List.nodup_nil | exact fun _ h => absurd h List.not_mem_nil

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
  obtain ⟨_, _, _, _, hTable⟩ := hInv.spks_wf ((kB.val, j.val), bE) hb; rw [hPk, hTable]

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
    have hbEq : b_s = spkFlatIdx S kB j := hasPkCollision_eq_false_imp hNoPk
      (by rw [← hSPqPk, ← defInv_resp_pqspkPk hInv hr hbEMem hRespPq]; exact hP6)
    subst hbEq
    rw [hRTag, findHonestCtSlot_of_kemCtAt hNoCt (hP7 ▸ hSCt), Option.map_some, hTEq]
    congr 1
    congr 1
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
      cases hOpkS : s.peerOpkPk? <;> cases hOpkR : r.opkPk? <;> cases hSkR : opkSk? <;>
        try (simp [hOpkS, hOpkR, hSkR] at hOpkMatch hP4 ⊢; done)
      rename_i pkS pkR skR
      simp only [hOpkR, hSkR] at hOpkMatch
      simp only [hOpkS, hOpkR, Option.map_some, Option.some.injEq] at hP4
      rw [Option.map_some, Option.map_some, Option.some.injEq,
          hWf.x25519_pow8_congr (tbl.ekSks sSlot) pkS pkR (hPeerOpkLen pkS hOpkS)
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
  obtain ⟨sSlot, ikASk, _, _, hIkAPk, _, hEkAPk, hPeerIkLen, hPeerSpkLen, hPeerOpkLen,
    hSWfTag, hSPq⟩ := hInv.init_wf s hs
  obtain ⟨kB, j, kE, bE, opkSk?, _, hkEMem, hbEMem, hRespIk, hRespSpk, hRespPq, _, _,
    hRIkLen, hREkLen, hRCan, _, hOpkMatch, hRWfTag⟩ := hInv.resp_wf r hr
  obtain ⟨b_s, hSPqPk, hSCt, hTEqS⟩ := hSWfTag t hSTag
  rw [hRWfTag] at hRTag
  cases hSlotR : findHonestCtSlot S P tbl (spkFlatIdx S kB j) r.hdr.kemCt with
  | none => simp [hSlotR] at hRTag
  | some sSlotR =>
    simp only [hSlotR, Option.map_some, Option.some.injEq] at hRTag
    obtain ⟨rfl, rfl⟩ := pairFlatIdx_inj S b_s (spkFlatIdx S kB j) sSlot sSlotR
      (Fin.ext (congrArg Prod.fst (hTEqS.symm.trans hRTag.symm)))
    obtain ⟨hDh1, hDh2, hDh3, hDh4⟩ := buildDhPrefix_inj
      (hWf.x25519_len _ _) (hWf.x25519_len _ _) (hWf.x25519_len _ _)
      (fun d hd => by cases hO : s.peerOpkPk? <;> simp [hO] at hd; rw [← hd]; exact hWf.x25519_len _ _)
      (hWf.x25519_len _ _) (hWf.x25519_len _ _) (hWf.x25519_len _ _)
      (fun d hd => by cases hO : opkSk? <;> simp [hO] at hd; rw [← hd]; exact hWf.x25519_len _ _)
      (congrArg Prod.snd (hTEqS.symm.trans hRTag.symm))
    obtain ⟨hkBLen, hIkBBase⟩ := hInv.prins_wf (kB.val, kE) hkEMem
    obtain ⟨hSpkBLen, hSpkBase, _, _, _⟩ := hInv.spks_wf ((kB.val, j.val), bE) hbEMem
    have hEkSLen : (tbl.ekSks sSlot).length = 32 := hVal.2.1 sSlot
    have hP6 : s.peerPqspkPk = r.pqspkPk := by rw [hSPqPk, defInv_resp_pqspkPk hInv hr hbEMem hRespPq]
    have hP7 : s.hdr.kemCt = r.hdr.kemCt := Option.some.inj (hSCt.symm.trans (findHonestCtSlot_eq_some_imp hSlotR))
    have hP2 : P.pow8 s.peerIkPk = P.pow8 r.respIkPk := by
      obtain ⟨k0, j0, e0, he0Mem, hPow0, hPq0, _⟩ := hSPq hPq
      obtain ⟨rfl, _⟩ := spkFlatIdx_inj S k0 kB j0 j (hasPkCollision_eq_false_imp hNoPk (hPq0.symm.trans hSPqPk))
      rw [hPow0, defInv_prins_unique hInv he0Mem hkEMem, hRespIk]
    have hP5 : s.hdr.ekAPk = r.hdr.ekAPk := hWf.canon_pow8_inj _ _ (by rw [hEkAPk]; exact hWf.canon_base _) hRCan <|
      hWf.x25519_inj_pow8 kE.secIKA0 s.hdr.ekAPk r.hdr.ekAPk hkBLen
        (by rw [hEkAPk]; exact hWf.x25519Base_len _) hREkLen (by
        rw [hEkAPk, ← hWf.x25519_comm, ← hIkBBase, ← hRespIk,
            ← hWf.x25519_pow8_congr (tbl.ekSks sSlot) s.peerIkPk r.respIkPk hPeerIkLen
              (by rw [hRespIk, hIkBBase]; exact hWf.x25519Base_len _) hP2]; exact hDh2)
    have hP3 : P.pow8 s.peerSpkPk = P.pow8 r.spkPk :=
      hWf.x25519_inj_pow8 (tbl.ekSks sSlot) s.peerSpkPk r.spkPk hEkSLen hPeerSpkLen
        (by rw [hRespSpk, hSpkBase]; exact hWf.x25519Base_len _)
        (by rw [hDh3, ← hP5, hEkAPk, hWf.x25519_comm, ← hSpkBase, ← hRespSpk])
    have hP1 : P.pow8 s.hdr.ikAPk = P.pow8 r.hdr.ikAPk :=
      hWf.x25519_inj_pow8 bE.spkSk s.hdr.ikAPk r.hdr.ikAPk hSpkBLen
        (by rw [hIkAPk]; exact hWf.x25519Base_len _) hRIkLen (by
        rw [hIkAPk, ← hWf.x25519_comm, ← hSpkBase, ← hRespSpk,
            ← hWf.x25519_pow8_congr ikASk s.peerSpkPk r.spkPk hPeerSpkLen
              (by rw [hRespSpk, hSpkBase]; exact hWf.x25519Base_len _) hP3]; exact hDh1)
    have hP4 : s.peerOpkPk?.map P.pow8 = r.opkPk?.map P.pow8 := by
      cases hOpkS : s.peerOpkPk? <;> cases hOpkR : r.opkPk? <;> cases hSkR : opkSk? <;>
        try (simp [hOpkS, hOpkR, hSkR] at hOpkMatch hDh4 ⊢; done)
      rename_i pkS pkR skR
      simp only [hOpkR, hSkR] at hOpkMatch
      simp only [hOpkS, hSkR, Option.map_some, Option.some.injEq] at hDh4
      rw [Option.map_some, Option.map_some, Option.some.injEq]
      exact hWf.x25519_inj_pow8 (tbl.ekSks sSlot) pkS pkR hEkSLen (hPeerOpkLen pkS hOpkS)
        (by rw [hOpkMatch.2]; exact hWf.x25519Base_len _)
        (by rw [hDh4, ← hP5, hEkAPk, hWf.x25519_comm, ← hOpkMatch.2])
    simp [defPartner, hP1, hP2, hP3, hP4, hP5, hP6, hP7]

/-- Initiator tag injectivity: distinct initiators have distinct `sSlot`, hence distinct tags. -/
theorem defInv_init_tag_inj {S : Setup} {P : Primitives} {tbl : HndlTables S} {dst : DefState S}
    (hInv : DefInv S P tbl dst) {s₁ s₂ : DefInitEntry S}
    (h1 : s₁ ∈ dst.sessions) (h2 : s₂ ∈ dst.sessions) {t : Tag}
    (ht1 : s₁.tag? = some t) (ht2 : s₂.tag? = some t) : s₁ = s₂ := by
  obtain ⟨sSlot₁, _, hSlot₁, _, _, _, _, _, _, _, hTag₁, _⟩ := hInv.init_wf s₁ h1
  obtain ⟨sSlot₂, _, hSlot₂, _, _, _, _, _, _, _, hTag₂, _⟩ := hInv.init_wf s₂ h2
  obtain ⟨b₁, _, _, hEq₁⟩ := hTag₁ t ht1; obtain ⟨b₂, _, _, hEq₂⟩ := hTag₂ t ht2
  have hSlotEq := (pairFlatIdx_inj S b₁ b₂ sSlot₁ sSlot₂ (Fin.ext (congrArg Prod.fst (hEq₁.symm.trans hEq₂)))).2
  exact eq_of_mem_nodup_map hInv.sess_nodup h1 h2 (sendSlotIdx_inj hSlot₁ (hSlotEq ▸ hSlot₂))

/-- Responder tag injectivity: distinct responders cannot produce the same HKDF-PRF tag (would
force equal `(kB, pqspkId, spkId, ekAPk)` contradicting `resp_replay_nodup`). -/
theorem defInv_resp_tag_inj {S : Setup} {P : Primitives} {tbl : HndlTables S} {dst : DefState S}
    (hWf : CryptoWellFormedPrimitivesδ P) (hInv : DefInv S P tbl dst)
    {r₁ r₂ : DefRespEntry S} (h1 : r₁ ∈ dst.respSessions) (h2 : r₂ ∈ dst.respSessions) {t : Tag}
    (ht1 : r₁.tag? = some t) (ht2 : r₂.tag? = some t) : r₁ = r₂ := by
  obtain ⟨kB₁, j₁, kE₁, _, opkSk₁?, hRB₁, hk₁, _, _, _, _, hSpkId₁, hPqId₁, _, hEkLen₁, hCan₁, _, _, hTag₁⟩ :=
    hInv.resp_wf r₁ h1
  obtain ⟨kB₂, j₂, kE₂, _, opkSk₂?, hRB₂, hk₂, _, _, _, _, hSpkId₂, hPqId₂, _, hEkLen₂, hCan₂, _, _, hTag₂⟩ :=
    hInv.resp_wf r₂ h2
  rw [hTag₁] at ht1
  rw [hTag₂] at ht2
  cases hS₁ : findHonestCtSlot S P tbl (spkFlatIdx S kB₁ j₁) r₁.hdr.kemCt with
  | none => simp [hS₁] at ht1
  | some s₁ =>
    cases hS₂ : findHonestCtSlot S P tbl (spkFlatIdx S kB₂ j₂) r₂.hdr.kemCt with
    | none => simp [hS₂] at ht2
    | some s₂ =>
      simp only [hS₁, hS₂, Option.map_some, Option.some.injEq] at ht1 ht2
      obtain ⟨rfl, rfl⟩ := spkFlatIdx_inj S kB₁ kB₂ j₁ j₂
        (pairFlatIdx_inj S _ _ _ _ (Fin.ext (congrArg Prod.fst (ht1.trans ht2.symm)))).1
      have hkEEq : kE₁ = kE₂ := defInv_prins_unique hInv hk₁ hk₂
      subst hkEEq
      obtain ⟨_, hDh2, _, _⟩ := buildDhPrefix_inj
        (hWf.x25519_len _ _) (hWf.x25519_len _ _) (hWf.x25519_len _ _)
        (fun d hd => by cases hO : opkSk₁? <;> simp [hO] at hd; rw [← hd]; exact hWf.x25519_len _ _)
        (hWf.x25519_len _ _) (hWf.x25519_len _ _) (hWf.x25519_len _ _)
        (fun d hd => by cases hO : opkSk₂? <;> simp [hO] at hd; rw [← hd]; exact hWf.x25519_len _ _)
        (congrArg Prod.snd (ht1.trans ht2.symm))
      have hEkEq := hWf.canon_pow8_inj _ _ hCan₁ hCan₂ <|
        hWf.x25519_inj_pow8 kE₁.secIKA0 r₁.hdr.ekAPk r₂.hdr.ekAPk
          (hInv.prins_wf (kB₁.val, kE₁) hk₁).1 hEkLen₁ hEkLen₂ hDh2
      exact eq_of_mem_nodup_map hInv.resp_replay_nodup h1 h2 (by
        simp [respReplayTuple, hRB₁, hRB₂, hPqId₁, hPqId₂, hSpkId₁, hSpkId₂, hEkEq])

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
  exact eq_of_mem_nodup_map hInv.sess_nodup h1 h2 (sendSlotIdx_inj hSlot₁ (hSlotEq ▸ hSlot₂))

/-- At most one responder in `dst.respSessions` can partner with a given initiator `s`. -/
theorem defInv_resp_partner_inj {S : Setup} {P : Primitives} {tbl : HndlTables S} {dst : DefState S}
    (hNoPk : hasPkCollision tbl = false) (hInv : DefInv S P tbl dst)
    {s : DefInitEntry S} {r₁ r₂ : DefRespEntry S}
    (h1 : r₁ ∈ dst.respSessions) (h2 : r₂ ∈ dst.respSessions)
    (hp1 : defPartner P s r₁ = true) (hp2 : defPartner P s r₂ = true) : r₁ = r₂ := by
  obtain ⟨kB₁, j₁, _, bE₁, _, hRB₁, _, hb₁, _, _, hPq₁, hSpkId₁, hPqId₁, _, _, _, _, _, _⟩ := hInv.resp_wf r₁ h1
  obtain ⟨kB₂, j₂, _, bE₂, _, hRB₂, _, hb₂, _, _, hPq₂, hSpkId₂, hPqId₂, _, _, _, _, _, _⟩ := hInv.resp_wf r₂ h2
  unfold defPartner at hp1 hp2
  simp only [Bool.and_eq_true, beq_iff_eq] at hp1 hp2
  obtain ⟨rfl, rfl⟩ := spkFlatIdx_inj S kB₁ kB₂ j₁ j₂ <| hasPkCollision_eq_false_imp hNoPk (by
    rw [← defInv_resp_pqspkPk hInv h1 hb₁ hPq₁, ← defInv_resp_pqspkPk hInv h2 hb₂ hPq₂, ← hp1.1.2, ← hp2.1.2])
  exact eq_of_mem_nodup_map hInv.resp_replay_nodup h1 h2 (by
    simp [respReplayTuple, hRB₁, hRB₂, hPqId₁, hPqId₂, hSpkId₁, hSpkId₂, hp1.1.1.2.symm.trans hp2.1.1.2])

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
      have hExpSrc := hInv.exposed_src pe (List.mem_of_find?_eq_some hEx)
      have hTstSrc := hInv.tested_src pt (List.mem_of_find?_eq_some hTst)
      rw [show pe.1 = t by simpa using List.find?_some hEx] at hExpSrc
      rw [show pt.1 = t by simpa using List.find?_some hTst] at hTstSrc
      unfold isDeadDef at hAlive
      simp only [Bool.or_eq_false_iff, List.any_eq_false, List.any_eq_true, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_eq_true', not_and, not_or, not_exists, Bool.not_eq_false] at hAlive
      rcases hTstSrc with ⟨sT, hsTMem, hsTTag, hsTTest⟩ | ⟨rT, hrTMem, hrTTag, hrTTest⟩
      · have ⟨⟨⟨hsTFresh, hsTPq⟩, hsTRev⟩, hsTResp⟩ := hAlive.1 sT hsTMem hsTTest
        rcases hExpSrc with ⟨sE, hsEMem, hsETag, hsEBad⟩ | ⟨rE, hrEMem, hrETag, hrEBad⟩
        · have hEq := defInv_init_tag_inj hInv hsEMem hsTMem hsETag hsTTag
          subst hEq
          rcases hsEBad with h | h <;> simp [h] at hsTFresh hsTRev
        · have ⟨hSH, hNR⟩ :=
            hsTResp rE hrEMem (defInv_backward_partner_tag hWf hVal hNoPk hInv hsTMem hrEMem hsTPq hsTTag hrETag)
          rcases hrEBad with h | h <;> simp [h] at hSH hNR
      · have ⟨⟨⟨⟨hRSH, hRRev⟩, _⟩, hRPart⟩, hRSlot⟩ := hAlive.2 rT hrTMem hrTTest
        rcases hExpSrc with ⟨sE, hsEMem, hsETag, hsEBad⟩ | ⟨rE, hrEMem, hrETag, hrEBad⟩
        · obtain ⟨sSlotE, _, hSlotE, _, _, _, _, _, _, _, hSTagE, _⟩ := hInv.init_wf sE hsEMem
          obtain ⟨bE, _, _, hTEqE⟩ := hSTagE t hsETag
          obtain ⟨kB, j, _, _, _, hRB, _, _, _, _, _, _, _, _, _, _, _, _, hRTagWf⟩ := hInv.resp_wf rT hrTMem
          rw [hRTagWf] at hrTTag
          cases hSlotR : findHonestCtSlot S P tbl (spkFlatIdx S kB j) rT.hdr.kemCt with
          | none => simp [hSlotR] at hrTTag
          | some sSlotR =>
            simp only [hSlotR, Option.map_some, Option.some.injEq] at hrTTag
            have hSlotEq := (pairFlatIdx_inj S _ _ _ _ (Fin.ext (congrArg Prod.fst (hTEqE.symm.trans hrTTag.symm)))).2
            have hsEPq : sE.pqspkHonest = true :=
              hRSlot sE hsEMem (by simp [respTagSlot?, hRB, hSlotR, hSlotE, hSlotEq])
            have ⟨⟨h1, h2⟩, _⟩ := hRPart sE hsEMem <| defInv_backward_partner_tag hWf hVal hNoPk hInv hsEMem hrTMem
              hsEPq hsETag (by rw [hRTagWf, hSlotR]; exact congrArg some hrTTag)
            rcases hsEBad with h | h <;> simp [h] at h1 h2
        · have hEq := defInv_resp_tag_inj hWf hInv hrEMem hrTMem hrETag hrTTag
          subst hEq
          rcases hrEBad with h | h <;> simp [h] at hRSH hRRev

/-! ## 4. `randKnownFalse` lookup lemmas while `isDeadDef = false` -/

private theorem testedFilter_eq_some_iff {α : Type} {f : α → Bool} {g : α → Option Tag} {r : α → Nat}
    {tested : List (Tag × DRKey)} {x : α} {b : Nat × DRKey} :
    (if f x then match g x with
      | some t => (tested.find? (fun p => p.1 == t)).map (fun p => (r x, p.2))
      | none => none else none) = some b ↔
    f x = true ∧ ∃ t p, g x = some t ∧ tested.find? (fun q => q.1 == t) = some p ∧ b = (r x, p.2) := by
  constructor
  · intro h
    by_cases hfx : f x = true
    · simp only [hfx, ↓reduceIte] at h
      cases hgx : g x with
      | none => simp [hgx] at h
      | some t =>
        simp only [hgx, Option.map_eq_some_iff] at h
        rcases h with ⟨p, hp, rfl⟩; exact ⟨hfx, t, p, rfl, hp, rfl⟩
    · simp [hfx] at h
  · rintro ⟨hfx, t, p, hgx, hp, rfl⟩; simp [hfx, hgx, hp]

private theorem find?_testedFilter_eq_some {α : Type} {f : α → Bool} {g : α → Option Tag} {r : α → Nat}
    {tested : List (Tag × DRKey)} {L : List α} {x₀ : α} {t₀ : Tag} {dk : DRKey}
    (hx₀ : x₀ ∈ L) (hT : f x₀ = true) (hTag : g x₀ = some t₀)
    (hFindT : tested.find? (fun p => p.1 == t₀) = some (t₀, dk))
    (hInj : ∀ x ∈ L, r x = r x₀ → x = x₀) :
    (L.filterMap fun x => if f x then match g x with
      | some t => (tested.find? (fun p => p.1 == t)).map (fun p => (r x, p.2))
      | none => none else none).find? (fun p => p.1 == r x₀) = some (r x₀, dk) := by
  generalize hM : (L.filterMap fun x => if f x then match g x with
    | some t => (tested.find? (fun p => p.1 == t)).map (fun p => (r x, p.2))
    | none => none else none) = M
  cases hF : M.find? (fun p => p.1 == r x₀) with
  | none =>
    exact absurd (show ((r x₀, dk).1 == r x₀) = true by simp) (by
      simpa using List.find?_eq_none.mp hF (r x₀, dk)
        (hM ▸ List.mem_filterMap.mpr ⟨x₀, hx₀, testedFilter_eq_some_iff.mpr ⟨hT, t₀, (t₀, dk), hTag, hFindT, rfl⟩⟩))
  | some b =>
    rcases List.mem_filterMap.mp (hM ▸ List.mem_of_find?_eq_some hF) with ⟨x, hx, hfb⟩
    obtain ⟨_, t', p, hgx, hp, rfl⟩ := testedFilter_eq_some_iff.mp hfb
    have hxEq := hInj x hx (by simpa using List.find?_some hF)
    subst hxEq
    have htEq := Option.some.inj (hgx.symm.trans hTag)
    subst htEq
    rw [hFindT, Option.some.injEq] at hp
    rw [← hp]

private theorem find?_testedFilter_eq_none {α : Type} {f : α → Bool} {g : α → Option Tag} {r : α → Nat}
    {tested : List (Tag × DRKey)} {L : List α} {rid : Nat}
    (h : ∀ x ∈ L, r x = rid → f x = false) :
    (L.filterMap fun x => if f x then match g x with
      | some t => (tested.find? (fun p => p.1 == t)).map (fun p => (r x, p.2))
      | none => none else none).find? (fun p => p.1 == rid) = none := by
  rw [List.find?_eq_none]
  intro b hb
  rcases List.mem_filterMap.mp hb with ⟨x, hx, hfb⟩
  obtain ⟨hT, _, _, _, _, rfl⟩ := testedFilter_eq_some_iff.mp hfb
  intro hEq; have := h x hx (beq_iff_eq.mp hEq); simp [hT] at this

theorem randKnownFalse_find_of_tested_init {S : Setup} {P : Primitives} {tbl : HndlTables S}
    {dst : DefState S} (hInv : DefInv S P tbl dst)
    {s : DefInitEntry S} (hs : s ∈ dst.sessions) (hT : s.tested = true)
    {t : Tag} (hTag : s.tag? = some t) {dk : DRKey}
    (hFindT : dst.tested.find? (fun p => p.1 == t) = some (t, dk)) :
    (randKnownFalse dst).find? (fun p => p.1 == s.randId) = some (s.randId, dk) := by
  unfold randKnownFalse; rw [List.find?_append,
    find?_testedFilter_eq_some hs hT hTag hFindT (fun s' hs' hEq => hInv.init_rid_inj s' hs' s hs hEq)]; rfl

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
  generalize hM : (dst.sessions.filterMap fun s => if s.tested then match s.tag? with
    | some t => (dst.tested.find? (fun p => p.1 == t)).map (fun p => (s.randId, p.2))
    | none => none else none) = M
  cases hLeft : M.find? (fun p => p.1 == r.randId) with
  | some b =>
    rcases List.mem_filterMap.mp (hM ▸ List.mem_of_find?_eq_some hLeft) with ⟨s', hs', hfb⟩
    obtain ⟨hT', t', p, hTag', hp, rfl⟩ := testedFilter_eq_some_iff.mp hfb
    have hRidEq : s'.randId = r.randId := by simpa using List.find?_some hLeft
    have hsPq : s'.pqspkHonest = true := by
      cases hPq : s'.pqspkHonest
      · exfalso
        unfold isDeadDef at hAlive
        simp only [Bool.or_eq_false_iff, List.any_eq_false, Bool.and_eq_true,
          Bool.or_eq_true, Bool.not_eq_true'] at hAlive
        exact hAlive.1 s' hs' ⟨hT', Or.inl (Or.inl (Or.inr hPq))⟩
      · rfl
    have htEq := Option.some.inj (hTag'.symm.trans ((defInv_forward_partner_tag hWf hNoPk hNoCt hInv hs' hr hsPq
      ((hInv.init_resp_rid_iff s' hs' r hr).mp hRidEq)).trans hTag))
    subst htEq
    rw [hFindT, Option.some.injEq] at hp
    rw [← hp, hRidEq]
    rfl
  | none =>
    simp only [Option.none_or]
    exact find?_testedFilter_eq_some hr hT hTag hFindT (fun r' hr' hEq => hInv.resp_rid_inj r' hr' r hr hEq)

theorem randKnownFalse_find_eq_none_of_no_tested {S : Setup} {dst : DefState S} {rid : Nat}
    (hInit : ∀ s ∈ dst.sessions, s.randId = rid → s.tested = false)
    (hResp : ∀ r ∈ dst.respSessions, r.randId = rid → r.tested = false) :
    (randKnownFalse dst).find? (fun p => p.1 == rid) = none := by
  unfold randKnownFalse
  rw [List.find?_append, find?_testedFilter_eq_none hInit, find?_testedFilter_eq_none hResp]
  rfl

/-! ## 5. Unconditional preservation of `DefInv` under `hndlDeferredImpl` -/

private theorem addTag_nodup {tags : List Tag} (hNd : tags.Nodup) (t : Tag) :
    (addTag tags t).Nodup := by
  unfold addTag; split_ifs with h <;> [exact hNd; exact List.nodup_cons.mpr ⟨h, hNd⟩]

private theorem mem_addTag_self (tags : List Tag) (t : Tag) : t ∈ addTag tags t := by
  unfold addTag; split_ifs with h <;> [exact h; exact List.mem_cons_self]

private theorem mem_addTag_of_mem {tags : List Tag} {x : Tag} (hx : x ∈ tags) (t : Tag) :
    x ∈ addTag tags t := by
  unfold addTag
  split_ifs <;> [exact hx; exact List.mem_cons_of_mem t hx]

private theorem evalPrfCache_support_cases {cache : List (Tag × DRKey)} {t : Tag}
    {res : DRKey × List (Tag × DRKey)} (h : res ∈ support (evalPrfCache cache t)) :
    (res.2 = cache ∧ (cache.find? (fun p => p.1 == t)).isSome = true) ∨
    (res.2 = (t, res.1) :: cache ∧ cache.find? (fun p => p.1 == t) = none) := by
  unfold evalPrfCache at h
  cases hF : cache.find? (fun p => p.1 == t) with
  | some p =>
    simp only [hF, mem_support_pure_iff] at h
    exact Or.inl ⟨by rw [h], by simp⟩
  | none =>
    simp only [hF, mem_support_bind_iff, mem_support_pure_iff] at h
    rcases h with ⟨dk, _, hEq⟩; exact Or.inr ⟨by rw [hEq], rfl⟩

private theorem evalPrfCache_find?_isSome {cache : List (Tag × DRKey)} {t : Tag}
    {res : DRKey × List (Tag × DRKey)} (h : res ∈ support (evalPrfCache cache t)) :
    (res.2.find? (fun p => p.1 == t)).isSome = true := by
  rcases evalPrfCache_support_cases h with ⟨hEq, hSome⟩ | ⟨hEq, _⟩ <;> [exact hEq ▸ hSome; simp [hEq]]

private theorem evalPrfCache_find?_mono {cache : List (Tag × DRKey)} {t t' : Tag}
    {res : DRKey × List (Tag × DRKey)} (h : res ∈ support (evalPrfCache cache t))
    (hSome : (cache.find? (fun p => p.1 == t')).isSome = true) :
    (res.2.find? (fun p => p.1 == t')).isSome = true := by
  rcases evalPrfCache_support_cases h with ⟨hEq, _⟩ | ⟨hEq, _⟩
  · exact hEq ▸ hSome
  · rw [hEq, List.find?_cons]
    cases (t == t') <;> simp [hSome]

private theorem evalPrfCache_mem_or {cache : List (Tag × DRKey)} {t : Tag}
    {res : DRKey × List (Tag × DRKey)} (h : res ∈ support (evalPrfCache cache t))
    {q : Tag × DRKey} (hq : q ∈ res.2) : q ∈ cache ∨ q.1 = t := by
  rcases evalPrfCache_support_cases h with ⟨h2, _⟩ | ⟨h2, _⟩
  · exact Or.inl (h2 ▸ hq)
  · rcases List.mem_cons.mp (h2 ▸ hq) with rfl | hq' <;> [exact Or.inr rfl; exact Or.inl hq']

private theorem evalPrfCache_mem_tags {cache : List (Tag × DRKey)} {t : Tag}
    {tags : List Tag} {res : DRKey × List (Tag × DRKey)}
    (h : res ∈ support (evalPrfCache cache t))
    (ht : t ∈ tags) (hOld : ∀ q ∈ cache, q.1 ∈ tags) : ∀ q ∈ res.2, q.1 ∈ tags := fun q hq =>
  (evalPrfCache_mem_or h hq).elim (hOld q) (fun hEq => hEq ▸ ht)

private theorem not_mem_map_of_any_false {α β : Type} [BEq β] [LawfulBEq β]
    {L : List α} {f : α → β} {v : β} (h : L.any (fun x => f x == v) = false) :
    v ∉ L.map f := fun hm => by
  rcases List.mem_map.mp hm with ⟨x, hx, hEq⟩
  exact Bool.false_ne_true (h ▸ List.any_eq_true.mpr ⟨x, hx, beq_iff_eq.mpr hEq⟩)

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
    | none =>
      simp only [hP, StateT.run_pure, mem_support_pure_iff] at hp
      rw [hp]
      exact hInv
    | some uP =>
      simp only [hP] at hp
      cases hKosk : koskBundleOk P dst.principals dst.spkBundles dst.opkEntries dst.advKeys bundle
      · simp only [hKosk, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp
        rw [hp]
        exact hInv
      · simp only [hKosk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
        by_cases hSig : (P.sigVerify (resolveSigPk P dst.principals bundle.ikB)
            (encodeEC bundle.spkB) bundle.spkSig &&
            P.sigVerify (resolveSigPk P dst.principals bundle.ikB)
              (encodeKEM bundle.pqspkB) bundle.pqspkSig) = false
        · simp only [hSig, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp
          rw [hp]
          exact hInv
        · have hSigT := Bool.eq_true_of_not_eq_false hSig
          simp only [hSigT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
          obtain ⟨huLen, huPk⟩ := hInv.prins_wf uP (List.mem_of_find?_eq_some hP)
          obtain ⟨hBIkLen, hBSpkLen, hBOpkLen⟩ := koskBundleOk_lens P hWf
            dst.principals dst.spkBundles dst.opkEntries dst.advKeys
            (fun x hx => (hInv.prins_wf x hx).2) (fun x hx => (hInv.spks_wf x hx).2.1)
            (fun x hx => (hInv.opks_wf x hx).2) (fun x hx => (hInv.adv_wf x hx).2) hKosk
          have hSidNotMem : sid ∉ dst.sessions.map (·.sid) := not_mem_map_of_any_false hAny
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
                    buildDhPrefix (P.x25519 uP.2.secIKA0 bundle.spkB)
                      (P.x25519 (tbl.ekSks sSlot) bundle.ikB)
                      (P.x25519 (tbl.ekSks sSlot) bundle.spkB)
                      ((bundle.opkB?.map Prod.snd).map (P.x25519 (tbl.ekSks sSlot))))) →
              ((checkBundleProvenance P dst.principals dst.spkBundles dst.opkEntries bundle).2.2 = true →
                ∃ (k : Fin S.N_id) (j : Fin S.N_recv) (e : PrincipalEntry),
                  (k.val, e) ∈ dst.principals ∧ P.pow8 bundle.ikB = P.pow8 e.ikAPk ∧
                  bundle.pqspkB = (tbl.kemKeys (spkFlatIdx S k j)).1 ∧ tag?.isSome = true) →
              ∀ (exposed' : List (Tag × DRKey)),
              (∀ q ∈ exposed', q.1 ∈ prfTags') →
              (∀ q ∈ exposed', q ∈ dst.exposed ∨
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
                nextRid := rn.2, prfTags := prfTags', exposed := exposed' } := by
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
            have hNoEkNew : ∀ s' ∈ dst.sessions, ∀ r,
                defPartner P sess0 r = true → defPartner P s' r = true → False := by
              intro s' hs' r hp0 hp'
              obtain ⟨sSlot', _, hSlot', _, _, _, hEk', _, _, _, _, _⟩ := hInv.init_wf s' hs'
              unfold defPartner at hp0 hp'
              simp only [Bool.and_eq_true, beq_iff_eq] at hp0 hp'
              have hSlotEq := hasEkCollision_eq_false_imp hNoEk
                (show P.x25519Base (tbl.ekSks sSlot) = P.x25519Base (tbl.ekSks sSlot') by
                  rw [← hEk', hp'.1.1.2, ← hp0.1.1.2])
              exact hSidNotMem (List.mem_map.mpr ⟨s', hs', (sendSlotIdx_inj hSlot (hSlotEq ▸ hSlot')).symm⟩)
            have hRidProps :
                rn.1 < rn.2 ∧ dst.nextRid ≤ rn.2 ∧
                (∀ s' ∈ dst.sessions, s'.randId ≠ rn.1) ∧
                (∀ r ∈ dst.respSessions, rn.1 = r.randId ↔ defPartner P sess0 r = true) := by
              cases hF : dst.respSessions.find? (fun r => defPartner P sess0 r) with
              | none =>
                rw [show rn = (dst.nextRid, dst.nextRid + 1) by simp [rn, hF]]
                refine ⟨Nat.lt_succ_self _, Nat.le_succ _,
                  fun s' hs' hEq => Nat.ne_of_lt (hInv.init_rid_lt s' hs') hEq, fun r hr =>
                    ⟨fun hEq => absurd hEq.symm (Nat.ne_of_lt (hInv.resp_rid_lt r hr)),
                     fun hPart => absurd hPart (by simpa using (List.find?_eq_none.mp hF) r hr)⟩⟩
              | some r₀ =>
                rw [show rn = (r₀.randId, dst.nextRid) by simp [rn, hF]]
                have hr₀Mem := List.mem_of_find?_eq_some hF
                have hr₀Part := List.find?_some hF
                refine ⟨hInv.resp_rid_lt r₀ hr₀Mem, Nat.le_refl _,
                  fun s' hs' hEq => hNoEkNew s' hs' r₀ hr₀Part ((hInv.init_resp_rid_iff s' hs' r₀ hr₀Mem).mp hEq),
                  fun r hr => ⟨fun hEq => hInv.resp_rid_inj r₀ hr₀Mem r hr hEq ▸ hr₀Part,
                    fun hPart => by rw [defInv_resp_partner_inj hNoPk hInv hr₀Mem hr hr₀Part hPart]⟩⟩
            exact { hInv with
              sess_nodup := List.nodup_cons.mpr ⟨hSidNotMem, hInv.sess_nodup⟩
              init_wf := fun s hs => (List.mem_cons.mp hs).elim
                (by rintro rfl; exact ⟨sSlot, uP.2.secIKA0, hSlot, huLen, huPk, rfl, rfl, hBIkLen, hBSpkLen,
                  fun pk hpk => by
                    cases hO : bundle.opkB? with
                    | none => simp [sessNew, sess0, hO] at hpk
                    | some x =>
                      simp only [sessNew, sess0, hO, Option.map_some, Option.some.injEq] at hpk
                      exact hpk ▸ hBOpkLen x.1 x.2 hO, hTagWf, hPqWf⟩)
                (hInv.init_wf s)
              prfTags_nodup := hPTNd
              init_tag_mem := fun s hs t ht => (List.mem_cons.mp hs).elim
                (by rintro rfl; exact hTagInPT t ht) (fun hs' => hPTMono t (hInv.init_tag_mem s hs' t ht))
              resp_tag_mem := fun r hr t ht => hPTMono t (hInv.resp_tag_mem r hr t ht)
              exposed_mem := hExpMem
              tested_mem := fun q hq => hPTMono q.1 (hInv.tested_mem q hq)
              exposed_src := fun q hq => (hExpSrc q hq).elim
                (fun hOld => (hInv.exposed_src q hOld).elim
                  (fun ⟨s, hs, hSt, hSb⟩ => Or.inl ⟨s, List.mem_cons_of_mem _ hs, hSt, hSb⟩) Or.inr)
                (fun ⟨hTagQ, hNotFresh⟩ => Or.inl ⟨sessNew, List.mem_cons_self, hTagQ, Or.inl hNotFresh⟩)
              tested_src := fun q hq => (hInv.tested_src q hq).elim
                (fun ⟨s, hs, hSt, hSb⟩ => Or.inl ⟨s, List.mem_cons_of_mem _ hs, hSt, hSb⟩) Or.inr
              init_tested_in := fun s hs hT t ht => (List.mem_cons.mp hs).elim
                (fun h => by simp [h, sessNew, sess0] at hT) (fun hs' => hInv.init_tested_in s hs' hT t ht)
              init_rid_lt := fun s hs => (List.mem_cons.mp hs).elim
                (by rintro rfl; exact hRidProps.1)
                                (fun hs' => Nat.lt_of_lt_of_le (hInv.init_rid_lt s hs') hRidProps.2.1)
              resp_rid_lt := fun r hr => Nat.lt_of_lt_of_le (hInv.resp_rid_lt r hr) hRidProps.2.1
              init_rid_inj := fun s₁ hs₁ s₂ hs₂ hEq => by
                rcases List.mem_cons.mp hs₁ with rfl | hs₁' <;> rcases List.mem_cons.mp hs₂ with rfl | hs₂'
                · rfl
                · exact absurd hEq.symm (hRidProps.2.2.1 s₂ hs₂')
                · exact absurd hEq (hRidProps.2.2.1 s₁ hs₁')
                · exact hInv.init_rid_inj s₁ hs₁' s₂ hs₂' hEq
              init_resp_rid_iff := fun s hs r hr => (List.mem_cons.mp hs).elim
                (by rintro rfl; exact hRidProps.2.2.2 r hr) (fun hs' => hInv.init_resp_rid_iff s hs' r hr) }
          cases hHon : findHonestBundleIdx S dst.spkBundles bundle.pqspkB with
          | none =>
            simp only [hHon, StateT.run_bind, StateT.run_monadLift, monadLift_self,
              bind_assoc, pure_bind, mem_support_bind_iff] at hp
            rcases hp with ⟨coins, _, hp⟩
            cases hEnc : P.kemEncaps bundle.pqspkB coins with
            | none =>
              simp only [hEnc, StateT.run_pure, mem_support_pure_iff] at hp
              rw [hp]
              exact hInv
            | some res =>
              simp only [hEnc] at hp
              have hPqNone : (checkBundleProvenance P dst.principals dst.spkBundles dst.opkEntries bundle).2.2 = true →
                  ∃ (k : Fin S.N_id) (j : Fin S.N_recv) (e : PrincipalEntry),
                    (k.val, e) ∈ dst.principals ∧ P.pow8 bundle.ikB = P.pow8 e.ikAPk ∧
                    bundle.pqspkB = (tbl.kemKeys (spkFlatIdx S k j)).1 ∧
                    (none : Option Tag).isSome = true := by
                intro hPq
                exfalso
                unfold checkBundleProvenance at hPq
                cases hFP : findHonestPrincipal P dst.principals bundle.ikB with
                | none => simp [hFP] at hPq
                | some kP =>
                  simp only [hFP, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hPq
                  rcases hPq with ⟨x, hxMem, _, hxPk⟩
                  unfold findHonestBundleIdx at hHon
                  cases hFind : dst.spkBundles.find? (fun (_, b) => b.pqspkPk == bundle.pqspkB) with
                  | none =>
                    exact absurd (by simp [hxPk] : (fun (_, b) => b.pqspkPk == bundle.pqspkB) x = true)
                      (by simpa using (List.find?_eq_none.mp hFind) x hxMem)
                  | some y =>
                    obtain ⟨_, _, hu, hj, _⟩ := hInv.spks_wf y (List.mem_of_find?_eq_some hFind)
                    simp [hFind, hu, hj] at hHon
              cases hFP : findHonestPrincipal P dst.principals bundle.ikB <;>
                (simp only [hFP, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
                  mem_support_pure_iff] at hp; rw [hp]; dsimp only;
                 exact hTail _ none res.2 dst.prfTags hInv.prfTags_nodup (fun _ h => h)
                   (fun _ h => by cases h) (fun _ h => by cases h)
                   hPqNone dst.exposed hInv.exposed_mem (fun _ h => Or.inl h))
          | some bIdx =>
            simp only [hHon] at hp
            cases hEnc : P.kemEncaps bundle.pqspkB (tbl.kemCoins (pairFlatIdx S bIdx sSlot)) with
            | none =>
              simp only [hEnc, StateT.run_pure, mem_support_pure_iff] at hp
              rw [hp]
              exact hInv
            | some res =>
              simp only [hEnc] at hp
              have hPkB : bundle.pqspkB = (tbl.kemKeys bIdx).1 := by
                unfold findHonestBundleIdx at hHon
                cases hFind : dst.spkBundles.find? (fun (_, b) => b.pqspkPk == bundle.pqspkB) with
                | none => simp [hFind] at hHon
                | some y =>
                  have hEqPk : y.2.pqspkPk = bundle.pqspkB := by simpa using List.find?_some hFind
                  obtain ⟨_, _, hu, hj, hTable⟩ := hInv.spks_wf y (List.mem_of_find?_eq_some hFind)
                  simp only [hFind, dite_eq_left (And.intro hu hj), Option.some.injEq] at hHon
                  rw [← hEqPk, hTable, hHon]
              have hCtB : kemCtAt P tbl bIdx sSlot = some res.2 := by
                unfold kemCtAt kemEncAt
                rw [← hPkB, hEnc]
                rfl
              set tNew : Tag := ((pairFlatIdx S bIdx sSlot).val,
                buildDhPrefix (P.x25519 uP.2.secIKA0 bundle.spkB)
                  (P.x25519 (tbl.ekSks sSlot) bundle.ikB)
                  (P.x25519 (tbl.ekSks sSlot) bundle.spkB)
                  (Option.map (fun x => P.x25519 (tbl.ekSks sSlot) x.2) bundle.opkB?))
              have hTagWfB : ∀ t, some tNew = some t →
                  ∃ b : Fin S.N_spk_tot,
                    bundle.pqspkB = (tbl.kemKeys b).1 ∧ kemCtAt P tbl b sSlot = some res.2 ∧
                    t = ((pairFlatIdx S b sSlot).val,
                      buildDhPrefix (P.x25519 uP.2.secIKA0 bundle.spkB)
                        (P.x25519 (tbl.ekSks sSlot) bundle.ikB)
                        (P.x25519 (tbl.ekSks sSlot) bundle.spkB)
                        ((bundle.opkB?.map Prod.snd).map (P.x25519 (tbl.ekSks sSlot)))) := fun t ht =>
                ⟨bIdx, hPkB, hCtB, by rw [← Option.some.inj ht, Option.map_map]; rfl⟩
              have hPqWfB : (checkBundleProvenance P dst.principals dst.spkBundles dst.opkEntries bundle).2.2 = true →
                  ∃ (k : Fin S.N_id) (j : Fin S.N_recv) (e : PrincipalEntry),
                    (k.val, e) ∈ dst.principals ∧ P.pow8 bundle.ikB = P.pow8 e.ikAPk ∧
                    bundle.pqspkB = (tbl.kemKeys (spkFlatIdx S k j)).1 ∧ (some tNew).isSome = true := by
                intro hPq
                unfold checkBundleProvenance at hPq
                cases hFP : findHonestPrincipal P dst.principals bundle.ikB with
                | none => simp [hFP] at hPq
                | some kP =>
                  simp only [hFP, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hPq
                  rcases hPq with ⟨x, hxMem, hxU, hxPk⟩
                  obtain ⟨_, _, hu, hj, hTable⟩ := hInv.spks_wf x hxMem
                  unfold findHonestPrincipal at hFP
                  refine ⟨⟨kP.1, hxU ▸ hu⟩, ⟨x.1.2, hj⟩, kP.2, List.mem_of_find?_eq_some hFP,
                    by simpa using List.find?_some hFP, ?_, rfl⟩
                  rw [← hxPk, hTable, show spkFlatIdx S ⟨x.1.1, hu⟩ ⟨x.1.2, hj⟩ =
                        spkFlatIdx S ⟨kP.1, hxU ▸ hu⟩ ⟨x.1.2, hj⟩ by
                    congr 1; exact Fin.ext hxU]
              cases hFP : findHonestPrincipal P dst.principals bundle.ikB with
              | some _ =>
                simp only [hFP, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
                  mem_support_pure_iff] at hp; rw [hp]; dsimp only
                exact hTail default (some tNew) res.2 (addTag dst.prfTags tNew)
                  (addTag_nodup hInv.prfTags_nodup tNew) (fun t ht => mem_addTag_of_mem ht tNew)
                  (fun t ht => Option.some.inj ht ▸ mem_addTag_self dst.prfTags tNew)
                  hTagWfB hPqWfB dst.exposed
                  (fun q hq => mem_addTag_of_mem (hInv.exposed_mem q hq) tNew) (fun _ h => Or.inl h)
              | none =>
                simp only [hFP, StateT.run_bind, StateT.run_monadLift, monadLift_self,
                  StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
                  mem_support_bind_iff, mem_support_pure_iff] at hp
                rcases hp with ⟨resExp, hResExp, hEq⟩; rw [hEq]; dsimp only
                have hNotFresh : (isHonestUncorruptedPeer P dst.principals bundle.ikB).isSome = false := by
                  unfold isHonestUncorruptedPeer
                  simp [hFP]
                exact hTail default (some tNew) res.2 (addTag dst.prfTags tNew)
                  (addTag_nodup hInv.prfTags_nodup tNew) (fun t ht => mem_addTag_of_mem ht tNew)
                  (fun t ht => Option.some.inj ht ▸ mem_addTag_self dst.prfTags tNew)
                  hTagWfB hPqWfB resExp.2
                  (evalPrfCache_mem_tags hResExp (mem_addTag_self dst.prfTags tNew)
                    (fun q hq => mem_addTag_of_mem (hInv.exposed_mem q hq) tNew))
                  (fun q hq => (evalPrfCache_mem_or hResExp hq).elim Or.inl
                    (fun h => Or.inr ⟨h ▸ rfl, hNotFresh⟩))
  · simp only [hAny, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp
    rw [hp]
    exact hInv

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
      opkEntries := opkEntries', usedRecvOPK := usedOpk', usedRecvNoOPK := usedNoOpk',
      seenKyberBaseKeys := (kB.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) :: dst.seenKyberBaseKeys,
      respSessions := { resp0 with randId := rn.1 } :: dst.respSessions,
      nextRid := rn.2, prfTags := prfTags', exposed := exposed' } := by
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
  have hRepNotMem : respReplayTuple respNew ∉ dst.respSessions.map respReplayTuple := fun hm => by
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
    dsimp only [resp0] at hp0
    simp only [Bool.and_eq_true, beq_iff_eq] at hp0 hp'
    obtain ⟨_, _, _, _, hTb0⟩ := hInv.spks_wf ((kB.val, j.val), bE) hbE
    have hTb' := defInv_resp_pqspkPk hInv hr' hbE' hPq'
    have hBIdx := hasPkCollision_eq_false_imp hNoPk
      (show (tbl.kemKeys (spkFlatIdx S kB j)).1 = (tbl.kemKeys (spkFlatIdx S kB' j')).1 by
        rw [← hTb0, ← hTb', ← hp0.1.2, hp'.1.2])
    obtain ⟨hkEq, hjEq⟩ := spkFlatIdx_inj S kB kB' j j' hBIdx
    subst hkEq
    subst hjEq
    rw [hPqId', hSpkId', hp'.1.1.2.symm.trans hp0.1.1.2] at hSeen'
    rw [hPqId, hSpkId] at hNotRep
    exact hNotRep hSeen'
  have hRidProps :
      rn.1 < rn.2 ∧ dst.nextRid ≤ rn.2 ∧
      (∀ r' ∈ dst.respSessions, r'.randId ≠ rn.1) ∧
      (∀ s ∈ dst.sessions, s.randId = rn.1 ↔ defPartner P s resp0 = true) := by
    cases hF : dst.sessions.find? (fun s => defPartner P s resp0) with
    | none =>
      rw [show rn = (dst.nextRid, dst.nextRid + 1) by simp [rn, hF]]
      refine ⟨Nat.lt_succ_self _, Nat.le_succ _,
        fun r' hr' hEq => Nat.ne_of_lt (hInv.resp_rid_lt r' hr') hEq, fun s hs =>
          ⟨fun hEq => absurd hEq (Nat.ne_of_lt (hInv.init_rid_lt s hs)),
           fun hPart => absurd hPart (by simpa using (List.find?_eq_none.mp hF) s hs)⟩⟩
    | some s₀ =>
      rw [show rn = (s₀.randId, dst.nextRid) by simp [rn, hF]]
      have hs₀Mem := List.mem_of_find?_eq_some hF
      have hs₀Part := List.find?_some hF
      refine ⟨hInv.init_rid_lt s₀ hs₀Mem, Nat.le_refl _,
        fun r' hr' hEq =>
          hNoPartnerDup r' hr' s₀ hs₀Mem hs₀Part ((hInv.init_resp_rid_iff s₀ hs₀Mem r' hr').mp hEq.symm),
        fun s hs => ⟨fun hEq => hInv.init_rid_inj s hs s₀ hs₀Mem hEq ▸ hs₀Part,
          fun hPart => by rw [defInv_init_partner_inj hNoEk hInv hs hs₀Mem hPart hs₀Part]⟩⟩
  exact { hInv with
    opks_wf := hOpksWf'
    resp_wf := fun r hr => (List.mem_cons.mp hr).elim
      (by rintro rfl; exact ⟨kB, j, kE, bE, opkSk?, hRB, hkE, hbE, rfl, rfl, rfl, hSpkId, hPqId,
        hIkLen, hEkLen, hCan, List.mem_cons_self, hOpkMatch, hTagEq⟩)
      (fun hr' => by
        obtain ⟨kB', j', kE', bE', opkSk'?, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
          hInv.resp_wf r hr'
        exact ⟨kB', j', kE', bE', opkSk'?, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
          List.mem_cons_of_mem _ h12, h13, h14⟩)
    resp_replay_nodup := List.nodup_cons.mpr ⟨hRepNotMem, hInv.resp_replay_nodup⟩
    resp_sid_nodup := List.nodup_cons.mpr ⟨hSidNotMem, hInv.resp_sid_nodup⟩
    resp_used_opk := fun r hr k' j' o' hSid => (List.mem_cons.mp hr).elim
      (by rintro rfl; exact hNewUsedOpk k' j' o' hSid)
      (fun hr' => hUsedOpkMono _ (hInv.resp_used_opk r hr' k' j' o' hSid))
    resp_used_noopk := fun r hr k' j' l' hSid => (List.mem_cons.mp hr).elim
      (by rintro rfl; exact hNewUsedNoOpk k' j' l' hSid)
      (fun hr' => hUsedNoOpkMono _ (hInv.resp_used_noopk r hr' k' j' l' hSid))
    prfTags_nodup := hPTNd
    init_tag_mem := fun s hs t ht => hPTMono t (hInv.init_tag_mem s hs t ht)
    resp_tag_mem := fun r hr t ht => (List.mem_cons.mp hr).elim
      (by rintro rfl; exact hTagInPT t ht) (fun hr' => hPTMono t (hInv.resp_tag_mem r hr' t ht))
    exposed_mem := hExpMem
    tested_mem := fun q hq => hPTMono q.1 (hInv.tested_mem q hq)
    exposed_src := fun q hq => (hExpSrc q hq).elim
      (fun hOld => (hInv.exposed_src q hOld).elim Or.inl
        (fun ⟨r, hr, hRt, hRb⟩ => Or.inr ⟨r, List.mem_cons_of_mem _ hr, hRt, hRb⟩))
      (fun ⟨hTagQ, hSH⟩ => Or.inr ⟨respNew, List.mem_cons_self, hTagQ, Or.inl hSH⟩)
    tested_src := fun q hq => (hInv.tested_src q hq).elim Or.inl
      (fun ⟨r, hr, hRt, hRb⟩ => Or.inr ⟨r, List.mem_cons_of_mem _ hr, hRt, hRb⟩)
    resp_tested_in := fun r hr hT t ht => (List.mem_cons.mp hr).elim
      (fun h => by simp [h, respNew, resp0] at hT) (fun hr' => hInv.resp_tested_in r hr' hT t ht)
    init_rid_lt := fun s hs => Nat.lt_of_lt_of_le (hInv.init_rid_lt s hs) hRidProps.2.1
    resp_rid_lt := fun r hr => (List.mem_cons.mp hr).elim
      (by rintro rfl; exact hRidProps.1) (fun hr' => Nat.lt_of_lt_of_le (hInv.resp_rid_lt r hr') hRidProps.2.1)
    resp_rid_inj := fun r₁ hr₁ r₂ hr₂ hEq => by
      rcases List.mem_cons.mp hr₁ with rfl | hr₁' <;> rcases List.mem_cons.mp hr₂ with rfl | hr₂'
      · rfl
      · exact absurd hEq.symm (hRidProps.2.2.1 r₂ hr₂')
      · exact absurd hEq (hRidProps.2.2.1 r₁ hr₁')
      · exact hInv.resp_rid_inj r₁ hr₁' r₂ hr₂' hEq
    init_resp_rid_iff := fun s hs r hr => (List.mem_cons.mp hr).elim
      (by rintro rfl; exact hRidProps.2.2.2 s hs) (fun hr' => hInv.init_resp_rid_iff s hs r hr') }

private theorem acceptKeysPreChecks_canon_and_replay {P : Primitives} {inp : AcceptKeysInput}
    (h : acceptKeysPreChecks P inp = true) :
    inp.replayOk = true ∧ P.isCanonical inp.hdr.ekAPk = true := by
  unfold acceptKeysPreChecks at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.2⟩

private theorem seenKyber_of_replayOk {seen : List (Nat × UInt32 × UInt32 × Bytes)}
    {kB : Nat} {pqspkId spkId : UInt32} {ekAPk : Bytes}
    (hRep : (checkAndMarkKyberBaseKeySeen seen kB pqspkId spkId ekAPk).1 = true) :
    (kB, pqspkId, spkId, ekAPk) ∉ seen ∧
    (checkAndMarkKyberBaseKeySeen seen kB pqspkId spkId ekAPk).2 = (kB, pqspkId, spkId, ekAPk) :: seen := by
  unfold checkAndMarkKyberBaseKeySeen at hRep ⊢
  dsimp only at hRep ⊢
  by_cases hM : (kB, pqspkId, spkId, ekAPk) ∈ seen
  · simp [hM] at hRep
  · exact ⟨hM, by simp [hM]⟩

/-- Unified tail for `acceptOPK` and `acceptNoOPK` inside `hndlDeferredImpl_preserves_defInv`. -/
private theorem acceptResp_step_defInv {S : Setup} (P : Primitives) (tbl : HndlTables S)
    (hNoPk : hasPkCollision tbl = false) (hNoEk : hasEkCollision P tbl = false)
    (dst : DefState S) (hInv : DefInv S P tbl dst)
    (kB : Fin S.N_id) (j : Fin S.N_recv) (sid : SessionId S) (hRB : respBundleIdx sid = some (kB, j))
    (kE : PrincipalEntry) (hkE : (kB.val, kE) ∈ dst.principals)
    (bE : SpkBundleEntry) (hbE : ((kB.val, j.val), bE) ∈ dst.spkBundles)
    (opkSk? opkPk? : Option Bytes)
    (hOpkMatch : match opkSk?, opkPk? with
      | none, none => True
      | some sk, some pk => sk.length = 32 ∧ pk = P.x25519Base sk
      | _, _ => False)
    (hdr : HandshakeHdr)
    (hSpkId : hdr.spkId = UInt32.ofNat j.val) (hPqId : hdr.pqspkId = UInt32.ofNat j.val)
    (hIkLen : hdr.ikAPk.length = 32) (hEkLen : hdr.ekAPk.length = 32)
    (hCan : P.isCanonical hdr.ekAPk = true)
    (hNotRep : (kB.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) ∉ dst.seenKyberBaseKeys)
    (hSeenEq : (checkAndMarkKyberBaseKeySeen dst.seenKyberBaseKeys kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).2 =
      (kB.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) :: dst.seenKyberBaseKeys)
    (hSidNotMem : sid ∉ dst.respSessions.map (·.sid))
    (opkEntries' : List ((Nat × Nat × Nat) × OpkEntry))
    (hOpksWf' : ∀ x ∈ opkEntries', x.2.opkSk.length = 32 ∧ x.2.opkPk = P.x25519Base x.2.opkSk)
    (usedOpk' usedNoOpk' : List (Nat × Nat × Nat))
    (hUsedOpkMono : ∀ x ∈ dst.usedRecvOPK, x ∈ usedOpk')
    (hUsedNoOpkMono : ∀ x ∈ dst.usedRecvNoOPK, x ∈ usedNoOpk')
    (hNewUsedOpk : ∀ k' j' o', sid = .recvOPK k' j' o' → (k'.val, j'.val, o'.val) ∈ usedOpk')
    (hNewUsedNoOpk : ∀ k' j' l', sid = .recvNoOPK k' j' l' → (k'.val, j'.val, l'.val) ∈ usedNoOpk')
    {p : KeyIndResponse × DefState S}
    (hp : p ∈ support ((do
      let dhPfx := buildDhPrefix (P.x25519 bE.spkSk hdr.ikAPk) (P.x25519 kE.secIKA0 hdr.ekAPk)
        (P.x25519 bE.spkSk hdr.ekAPk) (opkSk?.map (fun sk => P.x25519 sk hdr.ekAPk))
      let (detKeyReal, tag?, prfTags') ←
        match findHonestCtSlot S P tbl (spkFlatIdx S kB j) hdr.kemCt with
        | some s =>
          let t : Tag := ((pairFlatIdx S (spkFlatIdx S kB j) s).val, dhPfx)
          pure (default, some t, addTag dst.prfTags t)
        | none =>
          match P.kemDecaps bE.pqspkSk hdr.kemCt with
          | some ss => pure (P.hkdfDerive96 (dhPfx ++ ss), none, dst.prfTags)
          | none => return .noneResp
      let resp0 : DefRespEntry S := {
        sid := sid, respIkPk := kE.ikAPk, spkPk := bE.spkPk, opkPk? := opkPk?,
        pqspkPk := bE.pqspkPk, hdr := hdr,
        senderHonest := (findHonestPrincipal P dst.principals hdr.ikAPk).isSome,
        detKeyReal := detKeyReal, tag? := tag?, randId := 0, tested := false, revealed := false }
      let (rid, nextRid') :=
        match dst.sessions.find? (fun s => defPartner P s resp0) with
        | some s => (s.randId, dst.nextRid)
        | none => (dst.nextRid, dst.nextRid + 1)
      let respEntry : DefRespEntry S := { resp0 with randId := rid }
      match findHonestPrincipal P dst.principals hdr.ikAPk with
      | some _ =>
        set { dst with
          opkEntries := opkEntries', usedRecvOPK := usedOpk', usedRecvNoOPK := usedNoOpk',
          seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen dst.seenKyberBaseKeys
            kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).2,
          respSessions := respEntry :: dst.respSessions, nextRid := nextRid', prfTags := prfTags' }
        return .acceptFreshResp
      | none =>
        let (dkOut, exposed') ←
          match tag? with
          | some t => liftM (evalPrfCache dst.exposed t)
          | none => pure (detKeyReal, dst.exposed)
        set { dst with
          opkEntries := opkEntries', usedRecvOPK := usedOpk', usedRecvNoOPK := usedNoOpk',
          seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen dst.seenKyberBaseKeys
            kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).2,
          respSessions := respEntry :: dst.respSessions, nextRid := nextRid',
          prfTags := prfTags', exposed := exposed' }
        return .drKeyResp dkOut : StateT (DefState S) ProbComp KeyIndResponse).run dst)) :
    DefInv S P tbl p.2 := by
  dsimp only at hp
  cases hSlotF : findHonestCtSlot S P tbl (spkFlatIdx S kB j) hdr.kemCt with
  | some s =>
    set tNew : Tag := ((pairFlatIdx S (spkFlatIdx S kB j) s).val,
      buildDhPrefix (P.x25519 bE.spkSk hdr.ikAPk) (P.x25519 kE.secIKA0 hdr.ekAPk)
        (P.x25519 bE.spkSk hdr.ekAPk) (opkSk?.map (fun sk => P.x25519 sk hdr.ekAPk)))
    simp only [hSlotF] at hp
    cases hFP : findHonestPrincipal P dst.principals hdr.ikAPk with
    | some _ =>
      simp only [hFP, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
        mem_support_pure_iff] at hp; rw [hp]; dsimp only; rw [hSeenEq]
      simpa only [hFP] using acceptResp_preserves_defInv P tbl hNoPk hNoEk dst hInv kB j sid hRB
        kE hkE bE hbE opkSk? opkPk? hOpkMatch hdr hSpkId hPqId hIkLen hEkLen hCan hNotRep
        hSidNotMem opkEntries' hOpksWf' usedOpk' usedNoOpk' hUsedOpkMono hUsedNoOpkMono
        hNewUsedOpk hNewUsedNoOpk default (some tNew) (addTag dst.prfTags tNew)
        (addTag_nodup hInv.prfTags_nodup tNew) (fun t ht => mem_addTag_of_mem ht tNew)
        (fun t ht => Option.some.inj ht ▸ mem_addTag_self dst.prfTags tNew) (by simp [hSlotF, tNew])
        dst.exposed (fun q hq => mem_addTag_of_mem (hInv.exposed_mem q hq) tNew) (fun _ h => Or.inl h)
    | none =>
      simp only [hFP, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
        StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
      rcases hp with ⟨resExp, hResExp, hEq⟩; rw [hEq]; dsimp only; rw [hSeenEq]
      simpa only [hFP] using acceptResp_preserves_defInv P tbl hNoPk hNoEk dst hInv kB j sid hRB
        kE hkE bE hbE opkSk? opkPk? hOpkMatch hdr hSpkId hPqId hIkLen hEkLen hCan hNotRep
        hSidNotMem opkEntries' hOpksWf' usedOpk' usedNoOpk' hUsedOpkMono hUsedNoOpkMono
        hNewUsedOpk hNewUsedNoOpk default (some tNew) (addTag dst.prfTags tNew)
        (addTag_nodup hInv.prfTags_nodup tNew) (fun t ht => mem_addTag_of_mem ht tNew)
        (fun t ht => Option.some.inj ht ▸ mem_addTag_self dst.prfTags tNew) (by simp [hSlotF, tNew])
        resExp.2
        (evalPrfCache_mem_tags hResExp (mem_addTag_self dst.prfTags tNew)
          (fun q hq => mem_addTag_of_mem (hInv.exposed_mem q hq) tNew))
        (fun q hq => (evalPrfCache_mem_or hResExp hq).elim Or.inl
          (fun h => Or.inr ⟨h ▸ rfl, by simp [hFP]⟩))
  | none =>
    simp only [hSlotF] at hp
    cases hDec : P.kemDecaps bE.pqspkSk hdr.kemCt with
    | none =>
      simp only [hDec, StateT.run_pure, mem_support_pure_iff] at hp
      rw [hp]
      exact hInv
    | some ss =>
      simp only [hDec] at hp
      cases hFP : findHonestPrincipal P dst.principals hdr.ikAPk <;>
        (simp only [hFP, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
          mem_support_pure_iff] at hp; rw [hp]; dsimp only; rw [hSeenEq];
         simpa only [hFP] using acceptResp_preserves_defInv P tbl hNoPk hNoEk dst hInv kB j sid hRB
           kE hkE bE hbE opkSk? opkPk? hOpkMatch hdr hSpkId hPqId hIkLen hEkLen hCan hNotRep
           hSidNotMem opkEntries' hOpksWf' usedOpk' usedNoOpk' hUsedOpkMono hUsedNoOpkMono
           hNewUsedOpk hNewUsedNoOpk _ none dst.prfTags hInv.prfTags_nodup (fun _ h => h)
           (fun _ h => by cases h) (by simp [hSlotF])
           dst.exposed hInv.exposed_mem (fun _ h => Or.inl h))

private theorem defInv_set_init_flag {S : Setup} {P : Primitives} {tbl : HndlTables S}
    {dst : DefState S} (hInv : DefInv S P tbl dst) {sid : SessionId S} {e : DefInitEntry S}
    (he : dst.sessions.find? (fun s => s.sid == sid) = some e)
    (isTest : Bool) (cache' : List (Tag × DRKey))
    (hMem : ∀ q ∈ cache', q.1 ∈ dst.prfTags)
    (hSrc : ∀ q ∈ cache', q ∈ (if isTest then dst.tested else dst.exposed) ∨ e.tag? = some q.1)
    (hTIn : isTest = true → ∀ t, e.tag? = some t → (cache'.find? (fun p => p.1 == t)).isSome = true)
    (hTMono : isTest = true → ∀ t, (dst.tested.find? (fun p => p.1 == t)).isSome = true →
      (cache'.find? (fun p => p.1 == t)).isSome = true) :
    DefInv S P tbl (if isTest then
      { dst with sessions := dst.sessions.map (fun s => if s.sid == sid then { s with tested := true } else s), tested := cache' }
    else
      { dst with sessions := dst.sessions.map (fun s => if s.sid == sid then { s with revealed := true } else s), exposed := cache' }) := by
  have heMem := List.mem_of_find?_eq_some he; have heSid : e.sid = sid := by simpa using List.find?_some he
  cases isTest <;> simp only [Bool.false_eq_true, ↓reduceIte] at hSrc ⊢
  · let upd : DefInitEntry S → DefInitEntry S := fun s => if s.sid == sid then { s with revealed := true } else s
    exact { hInv with
      sess_nodup := by
        rw [List.map_map]
        convert hInv.sess_nodup using 1
        exact List.map_congr_left fun s _ =>
          by dsimp; split_ifs <;> rfl
      init_wf := fun _ hs => by rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩; split_ifs <;> exact hInv.init_wf s0 hs0
      init_tag_mem := fun _ hs t ht => by
        rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
        exact hInv.init_tag_mem s0 hs0 t (by split_ifs at ht <;> exact ht)
      exposed_mem := hMem
      exposed_src := fun q hq => (hSrc q hq).elim
        (fun hOld => (hInv.exposed_src q hOld).elim
          (fun ⟨s0, hs0, hSt, hSb⟩ => Or.inl ⟨upd s0, List.mem_map.mpr ⟨s0, hs0, rfl⟩,
            by dsimp [upd]; split_ifs <;> exact hSt,
                            by dsimp [upd]; split_ifs <;> [exact Or.inr rfl; exact hSb]⟩) Or.inr)
        (fun hET =>
          Or.inl ⟨upd e, List.mem_map.mpr ⟨e, heMem, rfl⟩, by simp [upd, heSid, hET], Or.inr (by simp [upd, heSid])⟩)
      tested_src := fun q hq => (hInv.tested_src q hq).elim
        (fun ⟨s0, hs0, hSt, hSb⟩ => Or.inl ⟨upd s0, List.mem_map.mpr ⟨s0, hs0, rfl⟩,
          by dsimp [upd]; split_ifs <;> exact hSt, by dsimp [upd]; split_ifs <;> exact hSb⟩) Or.inr
      init_tested_in := fun _ hs hT t ht => by
        rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
        exact hInv.init_tested_in s0 hs0 (by split_ifs at hT <;> exact hT) t (by split_ifs at ht <;> exact ht)
      init_rid_lt :=
        fun _ hs => by rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩; split_ifs <;> exact hInv.init_rid_lt s0 hs0
      init_rid_inj := fun _ hs₁ _ hs₂ hEq => by
        rcases List.mem_map.mp hs₁ with ⟨a, ha, rfl⟩; rcases List.mem_map.mp hs₂ with ⟨b, hb, rfl⟩
        have hR : a.randId = b.randId := by split_ifs at hEq <;> exact hEq
        rw [hInv.init_rid_inj a ha b hb hR]
      init_resp_rid_iff := fun _ hs r hr => by
        rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩; split_ifs <;> exact hInv.init_resp_rid_iff s0 hs0 r hr }
  · let upd : DefInitEntry S → DefInitEntry S := fun s => if s.sid == sid then { s with tested := true } else s
    exact { hInv with
      sess_nodup := by
        rw [List.map_map]
        convert hInv.sess_nodup using 1
        exact List.map_congr_left fun s _ =>
          by dsimp; split_ifs <;> rfl
      init_wf := fun _ hs => by rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩; split_ifs <;> exact hInv.init_wf s0 hs0
      init_tag_mem := fun _ hs t ht => by
        rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
        exact hInv.init_tag_mem s0 hs0 t (by split_ifs at ht <;> exact ht)
      tested_mem := hMem
      exposed_src := fun q hq => (hInv.exposed_src q hq).elim
        (fun ⟨s0, hs0, hSt, hSb⟩ => Or.inl ⟨upd s0, List.mem_map.mpr ⟨s0, hs0, rfl⟩,
          by dsimp [upd]; split_ifs <;> exact hSt, by dsimp [upd]; split_ifs <;> exact hSb⟩) Or.inr
      tested_src := fun q hq => (hSrc q hq).elim
        (fun hOld => (hInv.tested_src q hOld).elim
          (fun ⟨s0, hs0, hSt, hSb⟩ => Or.inl ⟨upd s0, List.mem_map.mpr ⟨s0, hs0, rfl⟩,
            by dsimp [upd]; split_ifs <;> exact hSt, by dsimp [upd]; split_ifs <;> [rfl; exact hSb]⟩) Or.inr)
        (fun hET => Or.inl ⟨upd e, List.mem_map.mpr ⟨e, heMem, rfl⟩, by simp [upd, heSid, hET], by simp [upd, heSid]⟩)
      init_tested_in := fun _ hs hT t ht => by
        rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
        have ht0 : s0.tag? = some t := by split_ifs at ht <;> exact ht
        by_cases hEq : s0.sid = sid
        · exact hTIn rfl t (eq_of_mem_nodup_map hInv.sess_nodup hs0 heMem (hEq.trans heSid.symm) ▸ ht0)
        · have hB := beq_false_of_ne hEq
          simp only [hB, Bool.false_eq_true, ↓reduceIte] at hT
          exact hTMono rfl t (hInv.init_tested_in s0 hs0 hT t ht0)
      resp_tested_in := fun r hr hT t ht => hTMono rfl t (hInv.resp_tested_in r hr hT t ht)
      init_rid_lt :=
        fun _ hs => by rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩; split_ifs <;> exact hInv.init_rid_lt s0 hs0
      init_rid_inj := fun _ hs₁ _ hs₂ hEq => by
        rcases List.mem_map.mp hs₁ with ⟨a, ha, rfl⟩; rcases List.mem_map.mp hs₂ with ⟨b, hb, rfl⟩
        have hR : a.randId = b.randId := by split_ifs at hEq <;> exact hEq
        rw [hInv.init_rid_inj a ha b hb hR]
      init_resp_rid_iff := fun _ hs r hr => by
        rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩; split_ifs <;> exact hInv.init_resp_rid_iff s0 hs0 r hr }

private theorem defInv_set_resp_flag {S : Setup} {P : Primitives} {tbl : HndlTables S}
    {dst : DefState S} (hInv : DefInv S P tbl dst) {sid : SessionId S} {r : DefRespEntry S}
    (hr : dst.respSessions.find? (fun x => x.sid == sid) = some r)
    (isTest : Bool) (cache' : List (Tag × DRKey))
    (hMem : ∀ q ∈ cache', q.1 ∈ dst.prfTags)
    (hSrc : ∀ q ∈ cache', q ∈ (if isTest then dst.tested else dst.exposed) ∨ r.tag? = some q.1)
    (hTIn : isTest = true → ∀ t, r.tag? = some t → (cache'.find? (fun p => p.1 == t)).isSome = true)
    (hTMono : isTest = true → ∀ t, (dst.tested.find? (fun p => p.1 == t)).isSome = true →
      (cache'.find? (fun p => p.1 == t)).isSome = true) :
    DefInv S P tbl (if isTest then
      { dst with respSessions := dst.respSessions.map (fun x => if x.sid == sid then { x with tested := true } else x), tested := cache' }
    else
      { dst with respSessions := dst.respSessions.map (fun x => if x.sid == sid then { x with revealed := true } else x), exposed := cache' }) := by
  have hrMem := List.mem_of_find?_eq_some hr; have hrSid : r.sid = sid := by simpa using List.find?_some hr
  cases isTest <;> simp only [Bool.false_eq_true, ↓reduceIte] at hSrc ⊢
  · let upd : DefRespEntry S → DefRespEntry S := fun x => if x.sid == sid then { x with revealed := true } else x
    exact { hInv with
      resp_wf := fun _ hx => by rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩; split_ifs <;> exact hInv.resp_wf x0 hx0
      resp_replay_nodup := by
        rw [List.map_map]
        convert hInv.resp_replay_nodup using 1
        exact List.map_congr_left fun x _ =>
          by dsimp [respReplayTuple]; split_ifs <;> rfl
      resp_sid_nodup := by
        rw [List.map_map]
        convert hInv.resp_sid_nodup using 1
        exact List.map_congr_left fun x _ =>
          by dsimp; split_ifs <;> rfl
      resp_used_opk :=
        fun _ hx k' j' o' hSid =>
          by rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩; exact hInv.resp_used_opk x0 hx0 k' j' o'
                                                            (by split_ifs at hSid <;> exact hSid)
      resp_used_noopk :=
        fun _ hx k' j' l' hSid =>
          by rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩; exact hInv.resp_used_noopk x0 hx0 k' j' l'
                                                            (by split_ifs at hSid <;> exact hSid)
      resp_tag_mem :=
        fun _ hx t ht =>
          by rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩; exact hInv.resp_tag_mem x0 hx0 t
                                                            (by split_ifs at ht <;> exact ht)
      exposed_mem := hMem
      exposed_src := fun q hq => (hSrc q hq).elim
        (fun hOld => (hInv.exposed_src q hOld).elim Or.inl
          (fun ⟨x0, hx0, hRt, hRb⟩ => Or.inr ⟨upd x0, List.mem_map.mpr ⟨x0, hx0, rfl⟩,
            by dsimp [upd]; split_ifs <;> exact hRt, by dsimp [upd]; split_ifs <;> [exact Or.inr rfl; exact hRb]⟩))
        (fun hRT =>
          Or.inr ⟨upd r, List.mem_map.mpr ⟨r, hrMem, rfl⟩, by simp [upd, hrSid, hRT], Or.inr (by simp [upd, hrSid])⟩)
      tested_src := fun q hq => (hInv.tested_src q hq).elim Or.inl
        (fun ⟨x0, hx0, hRt, hRb⟩ => Or.inr ⟨upd x0, List.mem_map.mpr ⟨x0, hx0, rfl⟩,
          by dsimp [upd]; split_ifs <;> exact hRt, by dsimp [upd]; split_ifs <;> exact hRb⟩)
      resp_tested_in := fun _ hx hT t ht => by
        rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
        exact hInv.resp_tested_in x0 hx0 (by split_ifs at hT <;> exact hT) t (by split_ifs at ht <;> exact ht)
      resp_rid_lt :=
        fun _ hx => by rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩; split_ifs <;> exact hInv.resp_rid_lt x0 hx0
      resp_rid_inj := fun _ hx₁ _ hx₂ hEq => by
        rcases List.mem_map.mp hx₁ with ⟨a, ha, rfl⟩; rcases List.mem_map.mp hx₂ with ⟨b, hb, rfl⟩
        have hR : a.randId = b.randId := by split_ifs at hEq <;> exact hEq
        rw [hInv.resp_rid_inj a ha b hb hR]
      init_resp_rid_iff := fun s hs _ hx => by
        rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩; split_ifs <;> exact hInv.init_resp_rid_iff s hs x0 hx0 }
  · let upd : DefRespEntry S → DefRespEntry S := fun x => if x.sid == sid then { x with tested := true } else x
    exact { hInv with
      resp_wf := fun _ hx => by rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩; split_ifs <;> exact hInv.resp_wf x0 hx0
      resp_replay_nodup := by
        rw [List.map_map]
        convert hInv.resp_replay_nodup using 1
        exact List.map_congr_left fun x _ =>
          by dsimp [respReplayTuple]; split_ifs <;> rfl
      resp_sid_nodup := by
        rw [List.map_map]
        convert hInv.resp_sid_nodup using 1
        exact List.map_congr_left fun x _ =>
          by dsimp; split_ifs <;> rfl
      resp_used_opk :=
        fun _ hx k' j' o' hSid =>
          by rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩; exact hInv.resp_used_opk x0 hx0 k' j' o'
                                                            (by split_ifs at hSid <;> exact hSid)
      resp_used_noopk :=
        fun _ hx k' j' l' hSid =>
          by rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩; exact hInv.resp_used_noopk x0 hx0 k' j' l'
                                                            (by split_ifs at hSid <;> exact hSid)
      resp_tag_mem :=
        fun _ hx t ht =>
          by rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩; exact hInv.resp_tag_mem x0 hx0 t
                                                            (by split_ifs at ht <;> exact ht)
      tested_mem := hMem
      exposed_src := fun q hq => (hInv.exposed_src q hq).elim Or.inl
        (fun ⟨x0, hx0, hRt, hRb⟩ => Or.inr ⟨upd x0, List.mem_map.mpr ⟨x0, hx0, rfl⟩,
          by dsimp [upd]; split_ifs <;> exact hRt, by dsimp [upd]; split_ifs <;> exact hRb⟩)
      tested_src := fun q hq => (hSrc q hq).elim
        (fun hOld => (hInv.tested_src q hOld).elim Or.inl
          (fun ⟨x0, hx0, hRt, hRb⟩ => Or.inr ⟨upd x0, List.mem_map.mpr ⟨x0, hx0, rfl⟩,
            by dsimp [upd]; split_ifs <;> exact hRt, by dsimp [upd]; split_ifs <;> [rfl; exact hRb]⟩))
        (fun hRT => Or.inr ⟨upd r, List.mem_map.mpr ⟨r, hrMem, rfl⟩, by simp [upd, hrSid, hRT], by simp [upd, hrSid]⟩)
      init_tested_in := fun s hs hT t ht => hTMono rfl t (hInv.init_tested_in s hs hT t ht)
      resp_tested_in := fun _ hx hT t ht => by
        rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
        have ht0 : x0.tag? = some t := by split_ifs at ht <;> exact ht
        by_cases hEq : x0.sid = sid
        · exact hTIn rfl t (eq_of_mem_nodup_map hInv.resp_sid_nodup hx0 hrMem (hEq.trans hrSid.symm) ▸ ht0)
        · have hB := beq_false_of_ne hEq
          simp only [hB, Bool.false_eq_true, ↓reduceIte] at hT
          exact hTMono rfl t (hInv.resp_tested_in x0 hx0 hT t ht0)
      resp_rid_lt :=
        fun _ hx => by rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩; split_ifs <;> exact hInv.resp_rid_lt x0 hx0
      resp_rid_inj := fun _ hx₁ _ hx₂ hEq => by
        rcases List.mem_map.mp hx₁ with ⟨a, ha, rfl⟩; rcases List.mem_map.mp hx₂ with ⟨b, hb, rfl⟩
        have hR : a.randId = b.randId := by split_ifs at hEq <;> exact hEq
        rw [hInv.resp_rid_inj a ha b hb hR]
      init_resp_rid_iff := fun s hs _ hx => by
        rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩; split_ifs <;> exact hInv.init_resp_rid_iff s hs x0 hx0 }

/-- `DefInv` is unconditionally preserved by every oracle step of `hndlDeferredImpl`. -/
theorem hndlDeferredImpl_preserves_defInv {S : Setup} (P : Primitives) (tbl : HndlTables S)
    (hWf : CryptoWellFormedPrimitivesδ P)
    (hNoPk : hasPkCollision tbl = false) (hNoEk : hasEkCollision P tbl = false)
    (q : KeyIndQuery S) (dst : DefState S) (hInv : DefInv S P tbl dst)
    {p : (keyIndSpec S).Range q × DefState S}
    (hp : p ∈ support ((hndlDeferredImpl S P tbl q).run dst)) :
    DefInv S P tbl p.2 := by
  have hPure : ∀ r : KeyIndResponse, p ∈ support (pure (f := ProbComp) (r, dst)) → DefInv S P tbl p.2 := by
    intro _ h
    simp only [mem_support_pure_iff] at h
    rw [h]
    exact hInv
  cases q with
  | initPrin u =>
    dsimp only [hndlDeferredImpl] at hp; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hA : dst.principals.any (fun (idx, _) => idx == u.val)
    · simp only [hA, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
        StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
      rcases hp with ⟨sk, hSk, rfl⟩
      exact { hInv with
        prins_wf :=
          fun x hx =>
            (List.mem_cons.mp hx).elim (fun h => h ▸ ⟨length_of_mem_support_sampleScalar32 hSk, rfl⟩) (hInv.prins_wf x)
        prins_nodup := List.nodup_cons.mpr ⟨not_mem_map_of_any_false hA, hInv.prins_nodup⟩
        init_wf := fun s hs => by
          obtain ⟨a1, a2, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := hInv.init_wf s hs
          exact ⟨a1, a2, b1, b2, b3, b4, b5, b6, b7, b8, b9, fun hPq => by
            obtain ⟨k, j, e, he, c1, c2, c3⟩ := b10 hPq; exact ⟨k, j, e, List.mem_cons_of_mem _ he, c1, c2, c3⟩⟩
        resp_wf := fun r hr => by
          obtain ⟨kB, j, kE, bE, opkSk?, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ :=
            hInv.resp_wf r hr
          exact ⟨kB, j, kE, bE, opkSk?, c1, List.mem_cons_of_mem _ c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
            c12, c13, c14⟩ }
    · simp only [hA, ↓reduceIte, StateT.run_pure] at hp
      exact hPure _ hp
  | corruptIK u =>
    dsimp only [hndlDeferredImpl] at hp; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hF : dst.principals.find? (fun (idx, _) => idx == u.val) with
    | none =>
      simp only [hF, StateT.run_pure] at hp
      exact hPure _ hp
    | some _ =>
      simp only [hF, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, mem_support_pure_iff] at hp
      rw [hp]
      dsimp only
      let upd : Nat × PrincipalEntry → Nat × PrincipalEntry := fun (idx, e) =>
        if idx == u.val then (idx, { e with corrupted := true }) else (idx, e)
      have hUpd : ∀ x, (upd x).1 = x.1 ∧ (upd x).2.secIKA0 = x.2.secIKA0 ∧ (upd x).2.ikAPk = x.2.ikAPk :=
        fun x => by dsimp [upd]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
      exact { hInv with
        prins_wf :=
          fun _ hx =>
            by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; rw [(hUpd y).2.1, (hUpd y).2.2]; exact hInv.prins_wf y hy
        prins_nodup := by
          rw [List.map_map, show List.map (Prod.fst ∘ _) dst.principals = List.map Prod.fst dst.principals from
            List.map_congr_left fun x _ => (hUpd x).1]; exact hInv.prins_nodup
        init_wf := fun s hs => by
          obtain ⟨a1, a2, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := hInv.init_wf s hs
          exact ⟨a1, a2, b1, b2, b3, b4, b5, b6, b7, b8, b9, fun hPq => by
            obtain ⟨k, j, e, he, c1, c2, c3⟩ := b10 hPq
            exact ⟨k, j, (upd (k.val, e)).2, List.mem_map.mpr ⟨(k.val, e), he, Prod.ext (hUpd (k.val, e)).1 rfl⟩,
              (hUpd (k.val, e)).2.2 ▸ c1, c2, c3⟩⟩
        resp_wf := fun r hr => by
          obtain ⟨kB, j, kE, bE, opkSk?, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ :=
            hInv.resp_wf r hr
          exact ⟨kB, j, (upd (kB.val, kE)).2, bE, opkSk?, c1,
            List.mem_map.mpr ⟨(kB.val, kE), c2, Prod.ext (hUpd (kB.val, kE)).1 rfl⟩, c3,
            (hUpd (kB.val, kE)).2.2 ▸ c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, (hUpd (kB.val, kE)).2.1 ▸ c14⟩ }
  | genSPK u j =>
    dsimp only [hndlDeferredImpl] at hp; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hA : dst.spkBundles.any (fun (k, _) => k == (u.val, j.val))
    · simp only [hA, Bool.false_eq_true, ↓reduceIte] at hp
      cases hP : dst.principals.find? (fun (idx, _) => idx == u.val) with
      | none =>
        simp only [hP, StateT.run_pure] at hp
        exact hPure _ hp
      | some _ =>
        simp only [hP, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
        rcases hp with ⟨spkSk, hSk, _, _, _, _, rfl⟩
        exact { hInv with
          spks_wf := fun x hx => (List.mem_cons.mp hx).elim
            (fun h => h ▸ ⟨length_of_mem_support_sampleScalar32 hSk, rfl, u.isLt, j.isLt, rfl⟩) (hInv.spks_wf x)
          spks_nodup := List.nodup_cons.mpr ⟨not_mem_map_of_any_false hA, hInv.spks_nodup⟩
          resp_wf := fun r hr => by
            obtain ⟨kB, j', kE, bE, opkSk?, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ :=
              hInv.resp_wf r hr
            exact ⟨kB, j', kE, bE, opkSk?, c1, c2, List.mem_cons_of_mem _ c3, c4, c5, c6, c7, c8, c9, c10,
              c11, c12, c13, c14⟩ }
    · simp only [hA, ↓reduceIte, StateT.run_pure] at hp
      exact hPure _ hp
  | genOPK u j o =>
    dsimp only [hndlDeferredImpl] at hp; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hA : dst.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))
    · simp only [hA, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
        StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
      rcases hp with ⟨opkSk, hSk, rfl⟩
      exact { hInv with
        opks_wf := fun x hx => (List.mem_cons.mp hx).elim
          (fun h => h ▸ ⟨length_of_mem_support_sampleScalar32 hSk, rfl⟩) (hInv.opks_wf x) }
    · simp only [hA, ↓reduceIte, StateT.run_pure] at hp
      exact hPure _ hp
  | initiateOPK u i bundle =>
    dsimp only [hndlDeferredImpl] at hp; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hN : bundle.opkB?.isNone
    · simp only [hN, Bool.false_eq_true, ↓reduceIte] at hp
      exact hndlDeferredInitiate_preserves_defInv P tbl hWf hNoPk hNoEk (.sendOPK u i) u _ rfl bundle dst hInv hp
    · simp only [hN, ↓reduceIte, StateT.run_pure] at hp
      exact hPure _ hp
  | initiateNoOPK u i bundle =>
    dsimp only [hndlDeferredImpl] at hp; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hS : bundle.opkB?.isSome
    · simp only [hS, Bool.false_eq_true, ↓reduceIte] at hp
      exact hndlDeferredInitiate_preserves_defInv P tbl hWf hNoPk hNoEk (.sendNoOPK u i) u _ rfl bundle dst hInv hp
    · simp only [hS, ↓reduceIte, StateT.run_pure] at hp
      exact hPure _ hp
  | acceptOPK kB j o hdr =>
    dsimp only [hndlDeferredImpl] at hp; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases h1 : (hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
        hdr.opkId? == some (UInt32.ofNat o.val) && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32)
    · simp only [h1, Bool.not_false, ↓reduceIte, StateT.run_pure] at hp
      exact hPure _ hp
    · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
      cases h2 : dst.usedRecvOPK.contains (kB.val, j.val, o.val)
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hp
        cases h3 : koskSenderOk P dst.principals dst.advKeys hdr.ikAPk
        · simp only [h3, Bool.not_false, ↓reduceIte, StateT.run_pure] at hp
          exact hPure _ hp
        · simp only [h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
          cases hP : dst.principals.find? (fun (idx, _) => idx == kB.val) with
          | none =>
            simp only [hP, StateT.run_pure] at hp
            exact hPure _ hp
          | some kP =>
            simp only [hP] at hp
            cases hB : dst.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
            | none =>
              simp only [hB, StateT.run_pure] at hp
              exact hPure _ hp
            | some bP =>
              simp only [hB] at hp
              cases hO : dst.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val)) with
              | none =>
                simp only [hO, StateT.run_pure] at hp
                exact hPure _ hp
              | some oP =>
                simp only [hO] at hp
                cases hC : oP.2.consumed
                · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hp
                  cases hPre : acceptKeysPreChecks P {
                      ikBSk := kP.2.secIKA0, ikBPk := kP.2.ikAPk, spkBSk := bP.2.spkSk, spkBPk := bP.2.spkPk,
                      opkBSk? := some oP.2.opkSk, pqspkBSk := bP.2.pqspkSk, pqspkBPk :=
                        bP.2.pqspkPk, trustedPeer := true,
                      replayOk :=
                        (checkAndMarkKyberBaseKeySeen dst.seenKyberBaseKeys kB.val hdr.pqspkId hdr.spkId
                          hdr.ekAPk).1, hdr := hdr }
                  · simp only [hPre, Bool.not_false, ↓reduceIte, StateT.run_pure] at hp
                    exact hPure _ hp
                  · simp only [hPre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
                    simp only [Bool.and_eq_true, beq_iff_eq] at h1
                    obtain ⟨hRepOk, hCan⟩ := acceptKeysPreChecks_canon_and_replay hPre
                    obtain ⟨hNotRep, hSeenEq⟩ := seenKyber_of_replayOk hRepOk
                    exact acceptResp_step_defInv P tbl hNoPk hNoEk dst hInv kB j (.recvOPK kB j o) rfl
                      kP.2 (by simpa [← show kP.1 =
                                        kB.val by simpa using List.find?_some hP] using List.mem_of_find?_eq_some hP)
                      bP.2 (by simpa [← show bP.1 =
                                        (kB.val, j.val)
                                          by simpa using List.find?_some hB] using List.mem_of_find?_eq_some hB)
                      (some oP.2.opkSk) (some oP.2.opkPk) (hInv.opks_wf oP (List.mem_of_find?_eq_some hO))
                      hdr h1.1.1.1.1 h1.1.1.1.2 h1.1.2 h1.2 hCan hNotRep hSeenEq
                      (fun hm =>
                        by rcases List.mem_map.mp hm with ⟨r', hr', hEq⟩; exact Bool.false_ne_true
                                                                          (h2 ▸ List.contains_iff_mem.mpr
                                                                            (hInv.resp_used_opk r' hr' kB j o hEq)))
                      _ (fun _ hx =>
                          by rcases List.mem_map.mp hx with ⟨⟨idx, e⟩, hy,
                                                         rfl⟩; dsimp only; split_ifs <;> exact hInv.opks_wf (idx, e) hy)
                      _ _ (fun _ hx => List.mem_cons_of_mem _ hx) (fun _ hx => hx)
                      (fun _ _ _ he => by cases he; exact List.mem_cons_self) (fun _ _ _ he => by cases he) hp
                · simp only [hC, ↓reduceIte, StateT.run_pure] at hp
                  exact hPure _ hp
      · simp only [h2, ↓reduceIte, StateT.run_pure] at hp
        exact hPure _ hp
  | acceptNoOPK kB j l hdr =>
    dsimp only [hndlDeferredImpl] at hp; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases h1 : (hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
        hdr.opkId? == none && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32)
    · simp only [h1, Bool.not_false, ↓reduceIte, StateT.run_pure] at hp
      exact hPure _ hp
    · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
      cases h2 : dst.usedRecvNoOPK.contains (kB.val, j.val, l.val)
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hp
        cases h3 : koskSenderOk P dst.principals dst.advKeys hdr.ikAPk
        · simp only [h3, Bool.not_false, ↓reduceIte, StateT.run_pure] at hp
          exact hPure _ hp
        · simp only [h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
          cases hP : dst.principals.find? (fun (idx, _) => idx == kB.val) with
          | none =>
            simp only [hP, StateT.run_pure] at hp
            exact hPure _ hp
          | some kP =>
            simp only [hP] at hp
            cases hB : dst.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
            | none =>
              simp only [hB, StateT.run_pure] at hp
              exact hPure _ hp
            | some bP =>
              simp only [hB] at hp
              cases hPre : acceptKeysPreChecks P {
                  ikBSk := kP.2.secIKA0, ikBPk := kP.2.ikAPk, spkBSk := bP.2.spkSk, spkBPk := bP.2.spkPk,
                  opkBSk? := none, pqspkBSk := bP.2.pqspkSk, pqspkBPk := bP.2.pqspkPk, trustedPeer := true,
                  replayOk :=
                    (checkAndMarkKyberBaseKeySeen dst.seenKyberBaseKeys kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).1,
                      hdr := hdr }
              · simp only [hPre, Bool.not_false, ↓reduceIte, StateT.run_pure] at hp
                exact hPure _ hp
              · simp only [hPre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
                simp only [Bool.and_eq_true, beq_iff_eq] at h1
                obtain ⟨hRepOk, hCan⟩ := acceptKeysPreChecks_canon_and_replay hPre
                obtain ⟨hNotRep, hSeenEq⟩ := seenKyber_of_replayOk hRepOk
                exact acceptResp_step_defInv P tbl hNoPk hNoEk dst hInv kB j (.recvNoOPK kB j l) rfl
                  kP.2 (by simpa [← show kP.1 =
                                    kB.val by simpa using List.find?_some hP] using List.mem_of_find?_eq_some hP)
                  bP.2 (by simpa [← show bP.1 =
                                    (kB.val, j.val)
                                      by simpa using List.find?_some hB] using List.mem_of_find?_eq_some hB)
                  none none trivial hdr h1.1.1.1.1 h1.1.1.1.2 h1.1.2 h1.2 hCan hNotRep hSeenEq
                  (fun hm =>
                    by rcases List.mem_map.mp hm with ⟨r', hr', hEq⟩; exact Bool.false_ne_true
                                                                      (h2 ▸ List.contains_iff_mem.mpr
                                                                        (hInv.resp_used_noopk r' hr' kB j l hEq)))
                  dst.opkEntries hInv.opks_wf _ _ (fun _ hx => hx) (fun _ hx => List.mem_cons_of_mem _ hx)
                  (fun _ _ _ he => by cases he) (fun _ _ _ he => by cases he; exact List.mem_cons_self) hp
      · simp only [h2, ↓reduceIte, StateT.run_pure] at hp
        exact hPure _ hp
  | testSession sid =>
    dsimp only [hndlDeferredImpl] at hp; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hTest : isDefTestable dst sid
    · simp only [hTest, Bool.not_false, ↓reduceIte, StateT.run_pure] at hp
      exact hPure _ hp
    · simp only [hTest, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
      cases h1 : dst.sessions.find? (fun e => e.sid == sid) with
      | some e =>
        simp only [h1] at hp
        cases hET : e.tag? with
        | none =>
          simp only [hET, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            mem_support_pure_iff] at hp; rw [hp]
          exact defInv_set_init_flag hInv h1 true dst.tested hInv.tested_mem (fun _ h => Or.inl h)
            (fun _ _ h => by cases hET.symm.trans h) (fun _ _ h => h)
        | some t =>
          simp only [hET, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
            StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
          rcases hp with ⟨resT, hResT, rfl⟩
          exact defInv_set_init_flag hInv h1 true resT.2
            (evalPrfCache_mem_tags hResT (hInv.init_tag_mem e (List.mem_of_find?_eq_some h1) t hET) hInv.tested_mem)
            (fun q hq => (evalPrfCache_mem_or hResT hq).elim Or.inl (fun h => Or.inr (h ▸ hET)))
            (fun _ t' ht' => Option.some.inj (hET.symm.trans ht') ▸ evalPrfCache_find?_isSome hResT)
            (fun _ _ h' => evalPrfCache_find?_mono hResT h')
      | none =>
        simp only [h1] at hp
        cases h2 : dst.respSessions.find? (fun r => r.sid == sid) with
        | none =>
          simp only [h2, StateT.run_pure] at hp
          exact hPure _ hp
        | some r =>
          simp only [h2] at hp
          cases hRT : r.tag? with
          | none =>
            simp only [hRT, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
              mem_support_pure_iff] at hp; rw [hp]
            exact defInv_set_resp_flag hInv h2 true dst.tested hInv.tested_mem (fun _ h => Or.inl h)
              (fun _ _ h => by cases hRT.symm.trans h) (fun _ _ h => h)
          | some t =>
            simp only [hRT, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
              StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
            rcases hp with ⟨resT, hResT, rfl⟩
            exact defInv_set_resp_flag hInv h2 true resT.2
              (evalPrfCache_mem_tags hResT (hInv.resp_tag_mem r (List.mem_of_find?_eq_some h2) t hRT) hInv.tested_mem)
              (fun q hq => (evalPrfCache_mem_or hResT hq).elim Or.inl (fun h => Or.inr (h ▸ hRT)))
              (fun _ t' ht' => Option.some.inj (hRT.symm.trans ht') ▸ evalPrfCache_find?_isSome hResT)
              (fun _ _ h' => evalPrfCache_find?_mono hResT h')
  | revealSessionKey sid =>
    dsimp only [hndlDeferredImpl] at hp; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases h1 : dst.sessions.find? (fun e => e.sid == sid) with
    | some e =>
      simp only [h1] at hp
      cases hT : e.tested
      · simp only [hT, Bool.false_eq_true, ↓reduceIte] at hp
        cases hET : e.tag? with
        | none =>
          simp only [hET, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            mem_support_pure_iff] at hp; rw [hp]
          exact defInv_set_init_flag hInv h1 false dst.exposed hInv.exposed_mem (fun _ h => Or.inl h)
            (fun h => by cases h) (fun h => by cases h)
        | some t =>
          simp only [hET, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
            StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
          rcases hp with ⟨resE, hResE, rfl⟩
          exact defInv_set_init_flag hInv h1 false resE.2
            (evalPrfCache_mem_tags hResE (hInv.init_tag_mem e (List.mem_of_find?_eq_some h1) t hET) hInv.exposed_mem)
            (fun q hq => (evalPrfCache_mem_or hResE hq).elim Or.inl (fun h => Or.inr (h ▸ hET)))
            (fun h => by cases h) (fun h => by cases h)
      · simp only [hT, ↓reduceIte, StateT.run_pure] at hp
        exact hPure _ hp
    | none =>
      simp only [h1] at hp
      cases h2 : dst.respSessions.find? (fun r => r.sid == sid) with
      | none =>
        simp only [h2, StateT.run_pure] at hp
        exact hPure _ hp
      | some r =>
        simp only [h2] at hp
        cases hT : r.tested
        · simp only [hT, Bool.false_eq_true, ↓reduceIte] at hp
          cases hRT : r.tag? with
          | none =>
            simp only [hRT, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
              mem_support_pure_iff] at hp; rw [hp]
            exact defInv_set_resp_flag hInv h2 false dst.exposed hInv.exposed_mem (fun _ h => Or.inl h)
              (fun h => by cases h) (fun h => by cases h)
          | some t =>
            simp only [hRT, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
              StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
            rcases hp with ⟨resE, hResE, rfl⟩
            exact defInv_set_resp_flag hInv h2 false resE.2
              (evalPrfCache_mem_tags hResE (hInv.resp_tag_mem r (List.mem_of_find?_eq_some h2) t hRT) hInv.exposed_mem)
              (fun q hq => (evalPrfCache_mem_or hResE hq).elim Or.inl (fun h => Or.inr (h ▸ hRT)))
              (fun h => by cases h) (fun h => by cases h)
        · simp only [hT, ↓reduceIte, StateT.run_pure] at hp
          exact hPure _ hp
  | revealSpkSk u j =>
    dsimp only [hndlDeferredImpl] at hp; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hF : dst.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) with
    | none =>
      simp only [hF, StateT.run_pure] at hp
      exact hPure _ hp
    | some _ =>
      simp only [hF, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, mem_support_pure_iff] at hp
      rw [hp]
      dsimp only
      let upd : (Nat × Nat) × SpkBundleEntry → (Nat × Nat) × SpkBundleEntry := fun (idx, b) =>
        if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b)
      have hUpd : ∀ x, (upd x).1 = x.1 ∧ (upd x).2.spkSk = x.2.spkSk ∧ (upd x).2.spkPk =
        x.2.spkPk ∧ (upd x).2.pqspkPk = x.2.pqspkPk :=
        fun x => by dsimp [upd]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
      exact { hInv with
        spks_wf := fun _ hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; split_ifs <;> exact hInv.spks_wf y hy
        spks_nodup := by
          rw [List.map_map, show List.map (Prod.fst ∘ _) dst.spkBundles = List.map Prod.fst dst.spkBundles from
            List.map_congr_left fun x _ => (hUpd x).1]; exact hInv.spks_nodup
        resp_wf := fun r hr => by
          obtain ⟨kB, j', kE, bE, opkSk?, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ :=
            hInv.resp_wf r hr
          exact ⟨kB, j', kE, (upd ((kB.val, j'.val), bE)).2, opkSk?, c1, c2,
            List.mem_map.mpr ⟨((kB.val, j'.val), bE), c3, Prod.ext (hUpd ((kB.val, j'.val), bE)).1 rfl⟩, c4,
            (hUpd ((kB.val, j'.val), bE)).2.2.1.symm ▸ c5, (hUpd ((kB.val, j'.val), bE)).2.2.2.symm ▸ c6,
            c7, c8, c9, c10, c11, c12, c13, (hUpd ((kB.val, j'.val), bE)).2.1.symm ▸ c14⟩ }
  | registerKey sk =>
    dsimp only [hndlDeferredImpl, registerAdvKey] at hp; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hL : (sk.length != 32)
    · simp only [hL, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure,
        pure_bind, mem_support_pure_iff] at hp
      rw [hp]
      exact { hInv
        with adv_wf := fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ⟨by simpa using hL, rfl⟩) (hInv.adv_wf x) }
    · simp only [hL, ↓reduceIte, StateT.run_pure] at hp
      exact hPure _ hp
  | roQuery _ | revealDhSecrets =>
    dsimp only [hndlDeferredImpl] at hp; simp only [StateT.run_bind, StateT.run_get, StateT.run_pure,
      pure_bind] at hp; exact hPure _ hp

end Computational.Proofs.Hndl.Pqxdh.Hop4DefBase
