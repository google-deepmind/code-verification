/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.StatementPqKeygen.KeyIndOracle

/-!
# Directory-Opaque `startDR`, SM Oracles, and `cliPqExpWithKeygen`

**Trusted: definitions used by the statement.** Part 4 of `StatementPqKeygen.lean`: directory-opaque `startDR`, SM oracles, and the composed experiment `cliPqExpWithKeygen` / `CliPqxdhWithKeygenAdvantage`.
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

/-! ## 6. Directory-opaque `startDR`, SM oracles, and composed game `cliPqExpWithKeygen` -/

/-- Promote initiator session `sid` to a Double Ratchet CLI instance directly from the `keygen`
directories `dirA_raw`, `dirB_raw`:
* builds `"bundle/"` by verbatim `public/` copy (`copyPublicBundle`);
* pins peer identities by verbatim copy of `public/identity-key → identities/<peer>`;
* runs Alice's `init <Bob> bundle` via `cliKeygenInitM`;
* starts Bob directly at his `keygen` directory (no `encodeDir`, `PqParty`, or `RecordCodecs`). -/
def cliDrvKeygenStartM {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) (l : Nat) (P : SignalPqxdh.Primitives)
    (runM : Inputs → M (Option Outcome)) (mode : BHDrvMode S)
    (sid : SignalPqxdh.SessionId S) : KeygenCliDrvMT S l M (Option Nat) := do
  let ds ← get
  let some (hdr, bnd, (u_resp, j_resp)) := keygenDrvGuard ds sid | return none
  let st0 ← StateT.lift get
  let (.drKeyResp _, st1) ←
    StateT.lift (liftM ((SignalPqxdh.pqxdhKeyIndImpl false S P (.testSession sid)).run st0))
    | return none
  let (.spkSkResp spkSk, st) ←
    StateT.lift (liftM ((SignalPqxdh.pqxdhKeyIndImpl false S P (.revealSpkSk u_resp j_resp)).run st1))
    | return none
  let t_dr ← StateT.lift (liftM ($ᵗ List.Vector (BitVec 8) 32))
  let some (_, u_init, _, t_init) := ds.initTapes.find? (fun (s, _, _, _) => s == sid) | return none
  let some (_, dirA_raw) := ds.prinDirs.find? (fun (u', _) => u' == u_init) | return none
  let some (_, dirB_raw) := ds.prinDirs.find? (fun (u', _) => u' == u_resp) | return none
  let opkOk : Bool := match hdr.opkId? with
    | none => true
    | some opkId =>
        if opkId.toNat == 0 then false
        else
          match st.opkEntries.find? (fun (idx, _) =>
              idx == (u_resp.val, j_resp.val, opkId.toNat - 1)) with
          | some (_, oe) => !oe.consumed
          | none => false
  if !opkOk then return none
  let some (_, regIdA) := ds.prinRegIds.find? (fun (u', _) => u' == u_init) | return none
  let some (_, regIdB) := ds.prinRegIds.find? (fun (u', _) => u' == u_resp) | return none
  let some ikA_pubFile := keygenDirLookup dirA_raw publicIdentityKeyFile | return none
  let some ikB_pubFile := keygenDirLookup dirB_raw publicIdentityKeyFile | return none
  let some (_, spkPubU8, _) := keygenPubSignedPreKey? dirB_raw | return none
  let some bundleFiles := copyPublicBundle dirB_raw hdr.opkId? | return none
  let dirA_init : List (String × List (BitVec 8)) :=
    dirA_raw.filter (·.1 != addressFile) ++
      [(addressFile, utf8 (keygenPartyAddress .A).text),
       (identityFile (partyAddressName .B), ikB_pubFile)]
  let dirB_init : List (String × List (BitVec 8)) :=
    dirB_raw ++ [(identityFile (partyAddressName .A), ikA_pubFile)]
  let pathsA := cliKeygenPartyPaths .A S.N_opk
  let pathsB := cliKeygenPartyPaths .B S.N_opk
  let some stA0 ← StateT.lift (StateT.lift
    (cliKeygenInitM runM pathsA dirA_init bundleFiles (u8Vec 32 spkPubU8)
      (appendInitiateTape t_init t_dr)))
    | return none
  let stB0 : KeygenCliPartyState :=
    { bin := { party := .B, bytes := [], epochs := { epoch := 0, chains := [] } }
      paths := pathsB
      dir := dirB_init }
  let scheme := cliKeygenSchemeM runM l regIdA hdr stA0 stB0
  let gsDir : Option (GameState KeygenCliPartyState (Plain l) Bytes) :=
    (mode sid (u_resp, j_resp) hdr.ikAPk bnd.ikB spkSk).map (fun b => scheme.initState () b)
  let bi : KeygenCliInst S l :=
    { sid := sid, hdr := hdr, idBBytes := bnd.ikB, respSlot := (u_resp, j_resp),
      regIdA := regIdA, regIdB := regIdB, gs := gsDir }
  let im0 : ModelDriverInstanceMeta S :=
    { respPrin := some u_resp, respSpkIdx := some j_resp, instOpkId? := bnd.opkB?.map Prod.fst }
  let st' : SignalPqxdh.KeyIndState S := match hdr.opkId? with
    | none => st
    | some opkId =>
        if opkId.toNat == 0 then st
        else
          { st with opkEntries := st.opkEntries.map (fun (idx, (e : SignalPqxdh.OpkEntry)) =>
              if idx == (u_resp.val, j_resp.val, opkId.toNat - 1) then
                (idx, { e with consumed := true })
              else (idx, e)) }
  StateT.lift (set st')
  set { ds with insts := ds.insts ++ [bi], instMeta := ds.instMeta ++ [im0] }
  return some ds.insts.length

/-- Execute an admissible SM query `q` on promoted instance `i` via `cliOracleImplRM`. -/
def cliRunStdSMKeygenM {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (runM : Inputs → M (Option Outcome)) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ds : KeygenCliDriverState S l) (i : Nat) (bi : KeygenCliInst S l)
    (im : ModelDriverInstanceMeta S)
    (gs : GameState KeygenCliPartyState (Plain l) Bytes)
    (q : (cliGameSmSpec l (BitVec 512)).Domain) :
    KeygenCliDrvMT S l M ((cliGameSmSpec l (BitVec 512)).Range q) := do
  let scheme := cliKeygenSchemeM runM l bi.regIdA bi.hdr (gs.st .A) (gs.st .B)
  let cfg := cliKeygenConfigSpkS (Msg := Plain l) decT encT
  let gsIn : GameState KeygenCliPartyState (Plain l) Bytes := match q with
    | .inl (.inl (.inr (.B, c))) => bhAlignTransForBob im.bobAccepted bi.regIdA bi.hdr c gs
    | _ => gs
  let (r, gsOut) ←
    StateT.lift (StateT.lift
      ((cliOracleImplRM KeygenCliPartyState.bin scheme (2 + 1) qep cfg q).run gsIn))
  let gs' : GameState KeygenCliPartyState (Plain l) Bytes := match q, r with
    | .inl (.inl (.inr (.B, c))), some (.accepted _ _ _) =>
        match gsIn.inTransit .A c with
        | some rMatched =>
            { gsOut with trans := gs.trans.filter (fun rec => rec.pos != rMatched.pos) }
        | none => { gsOut with trans := gs.trans }
    | .inl (.inl (.inr (.B, _))), _ => { gsOut with trans := gs.trans }
    | _, _ => gsOut
  let im' := keygenMetaAfterSM ds bi im q r
  set { ds with insts := ds.insts.set i { bi with gs := some gs' },
                instMeta := ds.instMeta.set i im' }
  return r

/-- Pre-filter canonical pre-key wires to Alice and unpartnered or duplicate-in-transit wires to Bob
before calling `cliRunStdSMKeygenM`. -/
def cliStepLocalSMKeygenM {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (runM : Inputs → M (Option Outcome)) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ds : KeygenCliDriverState S l) (i : Nat) (bi : KeygenCliInst S l)
    (im : ModelDriverInstanceMeta S)
    (gs : GameState KeygenCliPartyState (Plain l) Bytes) :
    (q : (cliGameSmSpec l (BitVec 512)).Domain) →
      KeygenCliDrvMT S l M ((cliGameSmSpec l (BitVec 512)).Range q)
  | .inl (.inl (.inr (.A, c))) => do
      if (bhDecodePreKeyMsgE c).isSome then return none
      else cliRunStdSMKeygenM S l runM qep decT encT ds i bi im gs (.inl (.inl (.inr (.A, c))))
  | .inl (.inr (.A, c)) => do
      if c.head? == some msgTypePreKey then return none
      else cliRunStdSMKeygenM S l runM qep decT encT ds i bi im gs (.inl (.inr (.A, c)))
  | .inl (.inl (.inr (.B, c))) => do
      if (bhPartneredInnerBytes im.bobAccepted bi.regIdA bi.hdr c).isNone then return none
      else cliRunStdSMKeygenM S l runM qep decT encT ds i bi im gs (.inl (.inl (.inr (.B, c))))
  | .inl (.inr (.B, c)) => do
      if bhMalformedPreKeyForBob im.bobAccepted bi.hdr c then
        let r ← cliRunStdSMKeygenM S l runM qep decT encT ds i bi im gs (.inl (.inr (.B, c)))
        return match r with | some .rejected => none | _ => r
      else if !im.bobAccepted then return none
      else if (bhPartneredInnerBytes true bi.regIdA bi.hdr c).isNone ||
          bhPartneredInTransitA true bi.regIdA bi.hdr c gs then return none
      else cliRunStdSMKeygenM S l runM qep decT encT ds i bi im gs (.inl (.inr (.B, c)))
  | q => cliRunStdSMKeygenM S l runM qep decT encT ds i bi im gs q

/-- Per-instance SM oracle handler for `cliPqExpWithKeygen`. -/
def cliDrvSMKeygenM {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (runM : Inputs → M (Option Outcome)) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvMT S l M)) :
    QueryImpl (cliGameDrSpec l (BitVec 512)) (KeygenCliDrvMT S l M) := QueryImpl.mk fun ⟨i, q⟩ => do
  let ds ← get
  if !keygenDrvInstClean ds i then return bhSmDefaultWithSpqr q
  else
    match ds.insts[i]?, ds.instMeta[i]? with
    | some bi, some im =>
        if !im.bobAccepted && bhIsBobRecvSMQuery q && keygenInstIkACorrupted ds bi then
          let imCorr : ModelDriverInstanceMeta S :=
            { im with bobAccepted := true, ikACorrAtAccept := true }
          set { ds with instMeta := ds.instMeta.set i imCorr }
          return bhSmDefaultWithSpqr q
        else
          match bi.gs with
          | some gs => cliStepLocalSMKeygenM S l runM qep decT encT ds i bi im gs q
          | none =>
              let r ← ext q
              set { ds with instMeta := ds.instMeta.set i (keygenMetaAfterSM ds bi im q r) }
              return r
    | _, _ => return bhSmDefaultWithSpqr q

/-- Control oracle handler dispatching `startDR` to `cliDrvKeygenStartM`. -/
def cliDrvCtlKeygenM {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) (l : Nat) (P : SignalPqxdh.Primitives)
    (runM : Inputs → M (Option Outcome)) (mode : BHDrvMode S) :
    QueryImpl (bhDrCtlSpec S) (KeygenCliDrvMT S l M) where
  toFun
  | .startDR sid => cliDrvKeygenStartM S l P runM mode sid

/-- Full composed-game oracle handler for `cliPqExpWithKeygen` over monad `M`. -/
def cliDrvImplKeygenM {M : Type → Type} [Monad M] [MonadLiftT ProbComp M]
    (S : SignalPqxdh.Setup) (l : Nat) {Pt : Type}
    (P : SignalPqxdh.Primitives) (runM : Inputs → M (Option Outcome)) (qep : Nat)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ext : QueryImpl (cliGameSmSpec l (BitVec 512)) (KeygenCliDrvMT S l M)) (mode : BHDrvMode S) :
    QueryImpl (cliGameSpec S l (BitVec 512)) (KeygenCliDrvMT S l M) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (KeygenCliDrvMT S l M) +
    cliDrvKeygenKiM S l P runM +
    cliDrvCtlKeygenM S l P runM mode +
    cliDrvSMKeygenM S l runM qep decT encT ext

/-- Composed protocol interface `Σ_bin^keygen` for runner `run`, mathematical oracles `M`, and
`keygen`-extended binary primitives `W`. -/
def cliKeygenIface (S : SignalPqxdh.Setup) (run : CliRun) (M : MathPqxdhOracles)
    (W : PEParamsWithKeygen) (l qep : Nat) {Pt : Type} (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) : ComposedIface S l where
  St := BinState
  prims := modelPrimsWithKeygen M W
  Drv := KeygenCliDriverState S l
  init _ := {}
  impl b := cliDrvImplKeygenM S l (modelPrimsWithKeygen M W) (cliKeygenRunPure run) qep decT encT
    bhNoExtWithSpqr (fun _ _ _ _ _ => some b)
  won ds b := keygenDriverSomeInstanceWon ds b

/-- Directory-opaque multi-session CLI security experiment `G(Σ_bin^keygen)` starting from empty
directories and running `cliRun` on `keygen`, `init`, `send`, and `recv`. -/
def cliPqExpWithKeygen (S : SignalPqxdh.Setup) (run : CliRun) (M : MathPqxdhOracles)
    (W : PEParamsWithKeygen) (l qep : Nat) {Pt : Type} (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) (A : CliGameAdversary S l (BitVec 512)) : ProbComp Bool :=
  composedExp (cliKeygenIface S run M W l qep decT encT) A.run

/-- Distinguishing advantage `2 |Pr[cliPqExpWithKeygen … = true] - 1/2|` (`boolBias`). -/
noncomputable def CliPqxdhWithKeygenAdvantage (S : SignalPqxdh.Setup) (run : CliRun)
    (M : MathPqxdhOracles) (W : PEParamsWithKeygen) (l qep : Nat) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S l (BitVec 512)) : ℝ≥0∞ :=
  𝒟[cliPqExpWithKeygen S run M W l qep decT encT A].boolBias

end CryptoVerification.E2E
