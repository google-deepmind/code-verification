/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Cli.IoDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseConcat2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.SignalSession.Cli.Run.Proofs.PksmTryFrom.Model

/-!
# `libsignal_cli::run` Pure Domain, Evaluation, Budgets, & Leaf Deps (`Cli.MainRunDefs`)

Defines `cliRunDom`, `cliRunEval`, `cliRunPhys`, `cliRunSlots`, `cliRunStack`,
and `CliMainRunLeafDeps` for `libsignal_cli::run` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunDefs

open Arm64
open Arm64.Process (ProcessOutcome)
open AsmCore (S_IRUSR)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk
  ValidRelFilePath cStringOfBytes fsResolveTargetIno? fsTreePathHasMode
  emp ptsTo ptsToU64 ptsToUninit ptsTo_nil ptsTo_append
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (PublicKey SignalMessage SignalProtocolError)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (pksmParse)
open LibsignalBinary.Proofs.Runtime.Defs (utf8Validate)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord isSpeCopyTag
  SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn SignalProtocolErrorOwn
  ResultNeg2Own RustBoxSliceOwn RustVecU8Own
)
open LibsignalBinary.Proofs.Cli.IoDefs (
  FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS IO_CALL_PHYS IO_CALL_SLOTS
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  parseCliAddress CliOptAddressOwn PreKeyBundleData CiphertextMessageVal
  StoresState CliCallVal
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (decodeIdentityKey)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  readU32LE splitId splitSigned kemPublicKeyDecode pathBytes
)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  DirValidRead dirGetOpt regIdFileBytes
  PATH_PHYS PATH_SLOTS DIR_GET_PHYS DIR_GET_SLOTS dirGetSpec
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges HrmEval CliHrmModelOps)
open LibsignalBinary.Generated.Cli (
  rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom
  rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom
  rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE11deserializeCs1I412x8Eqqt_13libsignal_cliAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom
)

/-! ## 1. Static Filename Literals & Pure `read_bundle` / `run` Evaluation -/

/-- `"address"` (`7` B). -/
@[expose] def addressFileBytes : List (BitVec 8) :=
  [0x61#8, 0x64#8, 0x64#8, 0x72#8, 0x65#8, 0x73#8, 0x73#8]

/-- `"identity-key"` (`12` B). -/
@[expose] def idKeyFileBytes : List (BitVec 8) :=
  [0x69#8, 0x64#8, 0x65#8, 0x6e#8, 0x74#8, 0x69#8, 0x74#8, 0x79#8,
   0x2d#8, 0x6b#8, 0x65#8, 0x79#8]

/-- `"signed-pre-key"` (`14` B). -/
@[expose] def spkFileBytes : List (BitVec 8) :=
  [0x73#8, 0x69#8, 0x67#8, 0x6e#8, 0x65#8, 0x64#8, 0x2d#8, 0x70#8,
   0x72#8, 0x65#8, 0x2d#8, 0x6b#8, 0x65#8, 0x79#8]

/-- `"kyber-pre-key"` (`13` B). -/
@[expose] def kpkFileBytes : List (BitVec 8) :=
  [0x6b#8, 0x79#8, 0x62#8, 0x65#8, 0x72#8, 0x2d#8, 0x70#8, 0x72#8,
   0x65#8, 0x2d#8, 0x6b#8, 0x65#8, 0x79#8]

/-- `"one-time-pre-key"` (`16` B). -/
@[expose] def opkFileBytes : List (BitVec 8) :=
  [0x6f#8, 0x6e#8, 0x65#8, 0x2d#8, 0x74#8, 0x69#8, 0x6d#8, 0x65#8,
   0x2d#8, 0x70#8, 0x72#8, 0x65#8, 0x2d#8, 0x6b#8, 0x65#8, 0x79#8]

/-- `"malformed file"` (`14` B). -/
@[expose] def malformedFileBytes : List (BitVec 8) :=
  [0x6d#8, 0x61#8, 0x6c#8, 0x66#8, 0x6f#8, 0x72#8, 0x6d#8, 0x65#8,
   0x64#8, 0x20#8, 0x66#8, 0x69#8, 0x6c#8, 0x65#8]

/-- `"file could not be read"` (`22` B). -/
@[expose] def unreadableFileBytes : List (BitVec 8) :=
  [0x66#8, 0x69#8, 0x6c#8, 0x65#8, 0x20#8, 0x63#8, 0x6f#8, 0x75#8,
   0x6c#8, 0x64#8, 0x20#8, 0x6e#8, 0x6f#8, 0x74#8, 0x20#8, 0x62#8,
   0x65#8, 0x20#8, 0x72#8, 0x65#8, 0x61#8, 0x64#8]

/-- Pure evaluation of `address(&s.identity.address()?)` in `libsignal_cli::run`. -/
@[expose] def resolveOwnAddress? (entries : FsPath → Option FsEntry)
    (identityOwn : DirChanges) : Option (List (BitVec 8) × BitVec 8) :=
  match dirGetOpt entries [] identityOwn addressFileBytes with
  | none => none
  | some addrBs =>
    match utf8Validate addrBs with
    | none => parseCliAddress uuidTryParse addrBs
    | some _ => none

/-- Precondition ensuring `io::read_file(&path(bundleDir, nameBytes))` accesses a valid relative
non-directory path with no ancestor walk error. -/
@[expose] def BundleFileValidRead (tree : FsTree)
    (bundleDir nameBytes : List (BitVec 8)) : Prop :=
  let p := pathBytes bundleDir nameBytes
  let norm := normalizePath (cStringOfBytes p)
  bundleDir.length + 1 + nameBytes.length ≤ 8192 ∧
  p.length < 4096 ∧
  0#8 ∉ p ∧
  ValidRelFilePath (cStringOfBytes p) ∧
  match tree.entries norm with
  | none =>
    fsResolveTargetIno? (resolveAtPath ({ tree := tree } : FsState) AT_FDCWD_W32
      (cStringOfBytes p) (followLast := true)) = some none
  | some (.file _) =>
    fsResolveTargetIno? (resolveAtPath ({ tree := tree } : FsState) AT_FDCWD_W32
      (cStringOfBytes p) (followLast := true)) = some (tree.lookupName norm) ∧
    fsTreePathHasMode tree norm S_IRUSR = true
  | some .dir | some (.opaqueFile _) | some (.symlink _) | some (.opaqueSymlink _) => False

/-- Precondition ensuring all five files opened by `public::read_bundle` satisfy
`BundleFileValidRead`. -/
@[expose] def BundleAllValidRead (tree : FsTree)
    (bundleDir : List (BitVec 8)) : Prop :=
  BundleFileValidRead tree bundleDir idKeyFileBytes ∧
  BundleFileValidRead tree bundleDir regIdFileBytes ∧
  BundleFileValidRead tree bundleDir spkFileBytes ∧
  BundleFileValidRead tree bundleDir kpkFileBytes ∧
  BundleFileValidRead tree bundleDir opkFileBytes

/-- Pure file read `io::read_file(&path(bundleDir, nameBytes))` (`none` when `> FILE_CAP`). -/
@[expose] def bundleReadFileOpt (entries : FsPath → Option FsEntry)
    (bundleDir nameBytes : List (BitVec 8)) : Option (List (BitVec 8)) :=
  match entries (normalizePath (cStringOfBytes (pathBytes bundleDir nameBytes))) with
  | none => some []
  | some (.file content) => if content.length ≤ FILE_CAP then some content else none
  | some .dir | some (.opaqueFile _) | some (.symlink _) | some (.opaqueSymlink _) => none

/-- Pure evaluation of `public::read_bundle(bundleDir, rDev) -> Result<PreKeyBundle, SPE>`. -/
@[expose] def readBundleData? (entries : FsPath → Option FsEntry)
    (bundleDir : List (BitVec 8)) (rDev : BitVec 8) : Option PreKeyBundleData := do
  let idBs ← bundleReadFileOpt entries bundleDir idKeyFileBytes
  let ik ← (decodeIdentityKey idBs).toOption
  let regBs ← bundleReadFileOpt entries bundleDir regIdFileBytes
  let regId ← readU32LE regBs
  let spkFile ← bundleReadFileOpt entries bundleDir spkFileBytes
  let (spkId, spkKeyRaw, spkSig) ← splitSigned spkFile
  let kpkFile ← bundleReadFileOpt entries bundleDir kpkFileBytes
  let (kpkId, kpkKeyRaw, kpkSig) ← splitSigned kpkFile
  let opkFile ← bundleReadFileOpt entries bundleDir opkFileBytes
  let (preKeyId, preKeyPublic) ←
    if opkFile.isEmpty then some (none, none)
    else do
      let (opkId, opkKeyRaw) ← splitId opkFile
      let opkPk ← (PublicKey.deserialize opkKeyRaw).toOption
      some (some opkId, some opkPk)
  let spkPk ← (PublicKey.deserialize spkKeyRaw).toOption
  let kpkRaw ← (kemPublicKeyDecode kpkKeyRaw).toOption
  some {
    registrationId := regId
    deviceId := rDev
    preKeyId := preKeyId
    preKeyPublic := preKeyPublic
    signedPreKeyId := spkId
    signedPreKeyPublic := spkPk
    signedPreKeySig := spkSig
    kyberPreKeyId := kpkId
    kyberPreKeyPublicRaw := kpkRaw
    kyberPreKeySig := kpkSig
    identityKey := ik
  }

/-- Serialized byte length of a `CiphertextMessageVal`. -/
@[expose] def cmSerializedLen : CiphertextMessageVal → Nat
  | .signal sm _ => sm.serialized.length
  | .preKey pm _ => pm.serialized.length

/-- Wire-tagged output `[type_byte] ++ message.serialize()` returned by `Call::Send`. -/
@[expose] def encodeSendWire : CiphertextMessageVal → List (BitVec 8)
  | .signal sm _ => 2#8 :: sm.serialized
  | .preKey pm _ => 3#8 :: pm.serialized

/-- Precondition domain `cliRunDom hops` for `libsignal_cli::run` on live `init`/`send`/`recv`
variants (`call ≠ .keygen` jumps directly over all `1,343` `Keygen` instructions). -/
@[expose] def cliRunDom (hops : CliHrmModelOps)
    (tree : FsTree) (call : CliCallVal) (st : StoresState)
    (input tape : List (BitVec 8)) : Prop :=
  DirValidRead tree [] st.identityOwn addressFileBytes ∧
  match call with
  | .keygen _ _ _ => False
  | .init rName rDev bundleDir =>
    match resolveOwnAddress? tree.entries st.identityOwn with
    | none => True
    | some (lName, lDev) =>
      BundleAllValidRead tree bundleDir ∧
      (∀ b, readBundleData? tree.entries bundleDir rDev = some b →
        hops.initDom tree rName rDev lName lDev st.identityOwn st.identityPeers st.sessions b tape)
  | .send rName rDev =>
    match resolveOwnAddress? tree.entries st.identityOwn with
    | none => True
    | some (lName, lDev) =>
      hops.encDom tree input rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape ∧
      (∀ cm c1 c2 c3,
        hops.encEval tree.entries input rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape =
          .ok (cm, c1, c2, c3) →
        cmSerializedLen cm ≤ input.length + 65536)
  | .recv rName rDev =>
    match resolveOwnAddress? tree.entries st.identityOwn with
    | none => True
    | some (lName, lDev) =>
      match input with
      | 2#8 :: body =>
        ∀ sm, SignalMessage.tryFrom protoSignalCodec body = .ok sm →
          hops.decSignalDom tree sm rName rDev lName lDev
            st.identityOwn st.identityPeers st.sessions tape
      | 3#8 :: body =>
        ∀ pm, pksmParse body = some pm →
          hops.decPrekeyDom tree pm rName rDev lName lDev
            st.identityOwn st.identityPeers st.signed
            st.kyberOneTime st.kyberLastResort st.oneTime st.sessions tape
      | _ => True

/-- Pure evaluation `cliRunEval hops` for `libsignal_cli::run` across `init`, `send`, and `recv`. -/
@[expose] def cliRunEval (hops : CliHrmModelOps)
    (entries : FsPath → Option FsEntry) (call : CliCallVal) (st : StoresState)
    (input tape : List (BitVec 8)) : HrmEval (StoresState × List (BitVec 8)) :=
  match call with
  | .keygen _ _ _ => .err
  | .init rName rDev bundleDir =>
    match resolveOwnAddress? entries st.identityOwn with
    | none => .err
    | some (lName, lDev) =>
      match readBundleData? entries bundleDir rDev with
      | none => .err
      | some b =>
        match hops.initEval entries rName rDev lName lDev
            st.identityOwn st.identityPeers st.sessions b tape with
        | .panic => .panic
        | .err => .err
        | .ok (cIdOwn, cIdPeers, cSess) =>
          .ok ({ st with identityOwn := cIdOwn, identityPeers := cIdPeers, sessions := cSess }, [])
  | .send rName rDev =>
    match resolveOwnAddress? entries st.identityOwn with
    | none => .err
    | some (lName, lDev) =>
      match hops.encEval entries input rName rDev lName lDev
          st.identityOwn st.identityPeers st.sessions tape with
      | .panic => .panic
      | .err => .err
      | .ok (cm, cIdOwn, cIdPeers, cSess) =>
        .ok ({ st with identityOwn := cIdOwn, identityPeers := cIdPeers, sessions := cSess },
          encodeSendWire cm)
  | .recv rName rDev =>
    match resolveOwnAddress? entries st.identityOwn with
    | none => .err
    | some (lName, lDev) =>
      match input with
      | 2#8 :: body =>
        match SignalMessage.tryFrom protoSignalCodec body with
        | .error _ => .err
        | .ok sm =>
          match hops.decSignalEval entries sm rName rDev lName lDev
              st.identityOwn st.identityPeers st.sessions tape with
          | .panic => .panic
          | .err => .err
          | .ok (pt, cIdOwn, cIdPeers, cSess) =>
            .ok ({ st with identityOwn := cIdOwn, identityPeers := cIdPeers, sessions := cSess }, pt)
      | 3#8 :: body =>
        match pksmParse body with
        | none => .err
        | some pm =>
          match hops.decPrekeyEval entries pm rName rDev lName lDev
              st.identityOwn st.identityPeers st.signed
              st.kyberOneTime st.kyberLastResort st.oneTime st.sessions tape with
          | .panic => .panic
          | .err => .err
          | .ok (pt, cIdOwn, cIdPeers, cKpkOt, cKpkLr, cOpk, cSess) =>
            .ok ({ st with
              identityOwn := cIdOwn, identityPeers := cIdPeers,
              kyberOneTime := cKpkOt, kyberLastResort := cKpkLr,
              oneTime := cOpk, sessions := cSess }, pt)
      | _ => .err

/-- Precondition domain `cliRunDomWith ops hops` for `libsignal_cli::run`, parameterized by
`ops.signalMsgTryFromDom`, `ops.signalMsgTryFromEval`, and `ops.allowPksmTryFrom`.
Definitionally equal to `cliRunDom hops` on `.keygen`, `.init`, `.send`, and non-`2`/`3` inputs. -/
@[expose] def cliRunDomWith (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (tree : FsTree) (call : CliCallVal) (st : StoresState)
    (input tape : List (BitVec 8)) : Prop :=
  DirValidRead tree [] st.identityOwn addressFileBytes ∧
  match call with
  | .keygen _ _ _ => False
  | .init rName rDev bundleDir =>
    match resolveOwnAddress? tree.entries st.identityOwn with
    | none => True
    | some (lName, lDev) =>
      BundleAllValidRead tree bundleDir ∧
      (∀ b, readBundleData? tree.entries bundleDir rDev = some b →
        hops.initDom tree rName rDev lName lDev st.identityOwn st.identityPeers st.sessions b tape)
  | .send rName rDev =>
    match resolveOwnAddress? tree.entries st.identityOwn with
    | none => True
    | some (lName, lDev) =>
      hops.encDom tree input rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape ∧
      (∀ cm c1 c2 c3,
        hops.encEval tree.entries input rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape =
          .ok (cm, c1, c2, c3) →
        cmSerializedLen cm ≤ input.length + 65536)
  | .recv rName rDev =>
    match resolveOwnAddress? tree.entries st.identityOwn with
    | none => True
    | some (lName, lDev) =>
      match input with
      | 2#8 :: body =>
        ops.signalMsgTryFromDom body ∧
        ∀ sm, ops.signalMsgTryFromEval body = .ok sm →
          hops.decSignalDom tree sm rName rDev lName lDev
            st.identityOwn st.identityPeers st.sessions tape
      | 3#8 :: body =>
        ops.allowPksmTryFrom ∧
        ∀ pm, pksmParse body = some pm →
          hops.decPrekeyDom tree pm rName rDev lName lDev
            st.identityOwn st.identityPeers st.signed
            st.kyberOneTime st.kyberLastResort st.oneTime st.sessions tape
      | _ => True

/-- Pure evaluation `cliRunEvalWith ops hops` for `libsignal_cli::run`, parameterized by
`ops.signalMsgTryFromEval`. Definitionally equal to `cliRunEval hops` except on `2#8 :: body`. -/
@[expose] def cliRunEvalWith (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (entries : FsPath → Option FsEntry) (call : CliCallVal) (st : StoresState)
    (input tape : List (BitVec 8)) : HrmEval (StoresState × List (BitVec 8)) :=
  match call with
  | .keygen _ _ _ => .err
  | .init rName rDev bundleDir =>
    match resolveOwnAddress? entries st.identityOwn with
    | none => .err
    | some (lName, lDev) =>
      match readBundleData? entries bundleDir rDev with
      | none => .err
      | some b =>
        match hops.initEval entries rName rDev lName lDev
            st.identityOwn st.identityPeers st.sessions b tape with
        | .panic => .panic
        | .err => .err
        | .ok (cIdOwn, cIdPeers, cSess) =>
          .ok ({ st with identityOwn := cIdOwn, identityPeers := cIdPeers, sessions := cSess }, [])
  | .send rName rDev =>
    match resolveOwnAddress? entries st.identityOwn with
    | none => .err
    | some (lName, lDev) =>
      match hops.encEval entries input rName rDev lName lDev
          st.identityOwn st.identityPeers st.sessions tape with
      | .panic => .panic
      | .err => .err
      | .ok (cm, cIdOwn, cIdPeers, cSess) =>
        .ok ({ st with identityOwn := cIdOwn, identityPeers := cIdPeers, sessions := cSess },
          encodeSendWire cm)
  | .recv rName rDev =>
    match resolveOwnAddress? entries st.identityOwn with
    | none => .err
    | some (lName, lDev) =>
      match input with
      | 2#8 :: body =>
        match ops.signalMsgTryFromEval body with
        | .error _ => .err
        | .ok sm =>
          match hops.decSignalEval entries sm rName rDev lName lDev
              st.identityOwn st.identityPeers st.sessions tape with
          | .panic => .panic
          | .err => .err
          | .ok (pt, cIdOwn, cIdPeers, cSess) =>
            .ok ({ st with identityOwn := cIdOwn, identityPeers := cIdPeers, sessions := cSess }, pt)
      | 3#8 :: body =>
        match pksmParse body with
        | none => .err
        | some pm =>
          match hops.decPrekeyEval entries pm rName rDev lName lDev
              st.identityOwn st.identityPeers st.signed
              st.kyberOneTime st.kyberLastResort st.oneTime st.sessions tape with
          | .panic => .panic
          | .err => .err
          | .ok (pt, cIdOwn, cIdPeers, cKpkOt, cKpkLr, cOpk, cSess) =>
            .ok ({ st with
              identityOwn := cIdOwn, identityPeers := cIdPeers,
              kyberOneTime := cKpkOt, kyberLastResort := cKpkLr,
              oneTime := cOpk, sessions := cSess }, pt)
      | _ => .err

theorem cliRunDom_to_with {ops : CliProtocolModelOps} {hops : CliHrmModelOps}
    (htfDom : ∀ bs, ops.signalMsgTryFromDom bs)
    (htfEval : ops.signalMsgTryFromEval = SignalMessage.tryFrom protoSignalCodec)
    (hpksm : ops.allowPksmTryFrom)
    {tree : FsTree} {call : CliCallVal} {st : StoresState}
    {input tape : List (BitVec 8)}
    (h : cliRunDom hops tree call st input tape) :
    cliRunDomWith ops hops tree call st input tape := by
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  cases call with
  | keygen _ _ _ | init _ _ _ | send _ _ => exact h2
  | recv rName rDev =>
    dsimp only at h2 ⊢
    cases hme : resolveOwnAddress? tree.entries st.identityOwn with
    | none => exact trivial
    | some p =>
      rcases p with ⟨lName, lDev⟩
      rw [hme] at h2
      dsimp only at h2 ⊢
      split
      · rename_i body; refine ⟨htfDom body, ?_⟩; rw [htfEval]; exact h2
      · exact ⟨hpksm, h2⟩
      · exact trivial

theorem cliRunEvalWith_eq {ops : CliProtocolModelOps} {hops : CliHrmModelOps}
    (htfEval : ops.signalMsgTryFromEval = SignalMessage.tryFrom protoSignalCodec) :
    cliRunEvalWith ops hops = cliRunEval hops := by
  funext entries call st input tape
  cases call with
  | keygen _ _ _ | init _ _ _ | send _ _ => rfl
  | recv rName rDev =>
    dsimp only [cliRunEvalWith, cliRunEval]
    cases resolveOwnAddress? entries st.identityOwn with
    | none => rfl
    | some p =>
      cases input with
      | nil => rfl
      | cons b body =>
        dsimp only
        rw [htfEval]

theorem cliRunEvalWith_of_me_none (ops : CliProtocolModelOps) (hops : CliHrmModelOps)
    (entries : FsPath → Option FsEntry) (call : CliCallVal) (st : StoresState)
    (input tape : List (BitVec 8)) (hme : resolveOwnAddress? entries st.identityOwn = none) :
    cliRunEvalWith ops hops entries call st input tape = .err := by
  cases call <;> simp [cliRunEvalWith, hme]

/-! ## 2. Generous Heap & Stack Budgets (`spec-simplicity` Rule 6) -/

@[expose] def CLI_RUN_FIXED_PHYS : Nat :=
  DIR_GET_PHYS + 5 * (PATH_PHYS + IO_CALL_PHYS) + 20 * 1200000

@[expose] def CLI_RUN_FIXED_SLOTS : Nat :=
  DIR_GET_SLOTS + 5 * (PATH_SLOTS + IO_CALL_SLOTS) + 20 * 32

/-- Physical heap budget for the `Call::Init` branch of `libsignal_cli::run`. -/
@[expose] def cliRunInitPhys (hops : CliHrmModelOps) : Nat :=
  CLI_RUN_FIXED_PHYS + hops.initPhys

/-- VA-slot budget for the `Call::Init` branch of `libsignal_cli::run`. -/
@[expose] def cliRunInitSlots (hops : CliHrmModelOps) : Nat :=
  CLI_RUN_FIXED_SLOTS + hops.initSlots

/-- Physical heap budget for the `Call::Send` branch of `libsignal_cli::run` on input length `n`. -/
@[expose] def cliRunSendPhys (hops : CliHrmModelOps) (n : Nat) : Nat :=
  DIR_GET_PHYS + 6 * 1200000 + n + 65537 + hops.hrmPhys n

/-- Physical heap budget for the `Call::Recv` branch of `libsignal_cli::run` on input length `n`. -/
@[expose] def cliRunRecvPhys (ops : CliProtocolModelOps) (hops : CliHrmModelOps) (n : Nat) : Nat :=
  DIR_GET_PHYS + 6 * 1200000 + ops.tryFromPhys + hops.hrmPhys (n - 1)

/-- VA-slot budget for `Call::Send` / `Call::Recv` in `libsignal_cli::run` on input length `n`. -/
@[expose] def cliRunMsgSlots (ops : CliProtocolModelOps) (hops : CliHrmModelOps) (n : Nat) : Nat :=
  DIR_GET_SLOTS + 6 * 32 + ops.tryFromSlots + Nat.max (hops.hrmSlots (n - 1)) (hops.hrmSlots n)

/-- Physical heap budget for `libsignal_cli::run` on an input slice of length `n`. -/
@[expose] def cliRunPhys (ops : CliProtocolModelOps) (hops : CliHrmModelOps) (n : Nat) : Nat :=
  Nat.max (cliRunInitPhys hops) (Nat.max (cliRunSendPhys hops n) (cliRunRecvPhys ops hops n))

/-- VA-slot budget for `libsignal_cli::run` on an input slice of length `n`. -/
@[expose] def cliRunSlots (ops : CliProtocolModelOps) (hops : CliHrmModelOps) (n : Nat) : Nat :=
  Nat.max (cliRunInitSlots hops) (cliRunMsgSlots ops hops n)

/-- Hardware stack budget for `libsignal_cli::run` (`0x2a50 = 10832` B local frame + callees). -/
@[expose] def cliRunStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ops : CliProtocolModelOps) (hops : CliHrmModelOps) : Nat :=
  10832 + 16384 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed +
    ops.callStack + hops.hrmStack

theorem signalMessage_tryFrom_serialized_len {body : List (BitVec 8)} {sm : SignalMessage}
    (h : SignalMessage.tryFrom protoSignalCodec body = .ok sm) :
    sm.serialized.length = body.length := by
  have hser := CryptoVerification.SignalSession.Cli.RunProofs.Pksm.tryFrom_serialized h
  rw [hser]

theorem pksmParse_serialized_len {body : List (BitVec 8)} {pm : PreKeySignalMessage}
    (h : pksmParse body = some pm) :
    pm.serialized.length = body.length := by
  cases body with
  | nil => simp [pksmParse] at h
  | cons vb rest =>
    dsimp only [pksmParse] at h
    split_ifs at h with hv
    cases hdec : CryptoVerification.SignalSession.Cli.RunProofs.Pksm.decodeProto rest <;>
      simp [hdec] at h
    case some m =>
      cases hbk : m.baseKey <;> cases hik : m.identityKey <;>
        cases hmsg : m.message <;> cases hsid : m.signedPreKeyId <;>
        simp [hbk, hik, hmsg, hsid] at h
      case some.some.some.some bk ik msg sid =>
        rcases h with ⟨_, h⟩
        cases h1 : PublicKey.deserialize bk <;>
          cases h2 : PublicKey.deserialize ik <;>
          cases h3 : SignalMessage.tryFrom protoSignalCodec msg <;>
          simp [h1, h2, h3] at h
        subst h; rfl

theorem optAllocSlotsCost_le_32 (req : Nat) : optAllocSlotsCost req ≤ 32 := by
  unfold optAllocSlotsCost mallocSlotsCost
  split_ifs <;> omega

theorem optAllocPhysCost_le_bound {req bound : Nat} (hle : req ≤ bound) :
    optAllocPhysCost req ≤ 1200000 + bound := by
  unfold optAllocPhysCost mallocPhysCost
  split_ifs with h0 h1
  · omega
  · have hmin : Nat.min 1081344 (131072 + 48 * req) ≤ 1081344 := Nat.min_le_left _ _
    omega
  · unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize
    omega

/-! ## 3. `rfl`-Aligned Intra-Crate Leaf Specs & `CliMainRunLeafDeps` -/

/-- `libsignal_cli::stores::path` (`rfl`-aligned with `Cli.ParseFmt.storesPathSpec`). -/
@[expose] def storesPathSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr dirPtr namePtr : BitVec 64) (dqDir dqName : Dfrac)
    (dirBytes nameBytes : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 240 + Nat.max 64 (Nat.max m.mallocStackNeed m.reallocStackNeed)
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = dirPtr ∧ rb.x2 = BitVec.ofNat 64 dirBytes.length ∧
      rb.x3 = namePtr ∧ rb.x4 = BitVec.ofNat 64 nameBytes.length ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      dirPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧ namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
      dirBytes.length + 1 + nameBytes.length ≤ 8192 ∧
      PATH_PHYS ≤ physAvail ∧ PATH_SLOTS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    RustVecU8Own m.Block sretPtr .full (pathBytes dirBytes nameBytes) ∗
    ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
    m.Heap (physAvail - PATH_PHYS) (slotsAvail - PATH_SLOTS)

#derive_abi_frames storesPathSpec

/-- Allocation length for `libsignal_cli::address` (`rfl`-aligned with `Cli.ParseFmt.cliAddressAllocLen`). -/
@[expose] def cliAddressAllocLen (bs : List (BitVec 8)) : Nat :=
  match parseCliAddress uuidTryParse bs with
  | some (nameBs, _) => nameBs.length
  | none => 0

/-- `libsignal_cli::address` (`rfl`-aligned with `Cli.ParseFmt.cliAddressSpec`). -/
@[expose] def cliAddressSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr strPtr : BitVec 64) (dqStr : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 1200 + m.mallocStackNeed
  pre := fun rb =>
    let allocLen := cliAddressAllocLen bs
    ⌜rb.x0 = sretPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      bs.length < 2 ^ 63 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      optAllocPhysCost allocLen ≤ physAvail ∧ optAllocSlotsCost allocLen ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 32 ∗ ptsTo strPtr dqStr bs ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    let allocLen := cliAddressAllocLen bs
    CliOptAddressOwn m.Block sretPtr .full (parseCliAddress uuidTryParse bs) ∗
    ptsTo strPtr dqStr bs ∗
    m.Heap (physAvail - optAllocPhysCost allocLen) (slotsAvail - optAllocSlotsCost allocLen)

#derive_abi_frames cliAddressSpec

/-- `<kem::Key<Public>>::deserialize` (`rfl`-aligned with `Cli.ParseFmt1.kemPublicKeyDeserializeSpec`). -/
@[expose] def kemPublicKeyDeserializeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 48 + m.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = slicePtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      bs.length < 2 ^ 63 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      mallocPhysCost 1568 ≤ physAvail ∧ mallocSlotsCost 1568 ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ResultNeg2Own m.Block 16 (RustBoxSliceOwn m.Block) sretPtr .full (kemPublicKeyDecode bs) ∗
    ptsTo slicePtr dqSlice bs ∗
    m.Heap (physAvail - mallocPhysCost 1568) (slotsAvail - mallocSlotsCost 1568)

#derive_abi_frames kemPublicKeyDeserializeSpec

/-- Intra-crate `Parse` and `Stores` leaf contracts consumed by `Cli/MainRun.lean`
(`split_id`, `split_signed`, and `read_bundle::{closure#0}` are proved directly inside
`MainRunBundleLeaves.lean` so `Cli/Main.lean` instantiates `CliMainRunLeafDeps` in 4 fields). -/
structure CliMainRunLeafDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl) : Prop where
  dir_get_ok :
    ∀ sretPtr dirPtr pathPtr namePtr dqDir dqPath dqName dqFs entries dirBytes changed nameBytes pa sa,
      AbiCallOk onExit
        (pl.atomAddr rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id) ctx
        (dirGetSpec m sretPtr dirPtr pathPtr namePtr dqDir dqPath dqName dqFs
          entries dirBytes changed nameBytes pa sa)
  path_ok :
    ∀ sretPtr dirPtr namePtr dqDir dqName dirBytes nameBytes pa sa,
      AbiCallOk onExit
        (pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom.id) ctx
        (storesPathSpec m sretPtr dirPtr namePtr dqDir dqName dirBytes nameBytes pa sa)
  cli_address_ok :
    ∀ sretPtr strPtr dqStr bs pa sa,
      AbiCallOk onExit
        (pl.atomAddr rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom.id) ctx
        (cliAddressSpec m sretPtr strPtr dqStr bs pa sa)
  kem_pub_deserialize_ok :
    ∀ sretPtr slicePtr dqSlice bs pa sa,
      AbiCallOk onExit
        (pl.atomAddr rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE11deserializeCs1I412x8Eqqt_13libsignal_cliAtom.id) ctx
        (kemPublicKeyDeserializeSpec m sretPtr slicePtr dqSlice bs pa sa)

/-! ## 4. Slice-Borrowing & `SignalProtocolError` Packing Helpers -/

/-- Splits the leading 8 bytes of `ptsTo p .full bs` (`8 ≤ bs.length`) into `ptsToU64` + `bs.drop 8`. -/
theorem ptsTo_split_u64 {p : BitVec 64} {bs : List (BitVec 8)}
    (hbnd : p.toNat + bs.length ≤ 2 ^ 64) (h8 : 8 ≤ bs.length) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗ ptsTo (p + 8#64) .full (bs.drop 8)) := by
  have htake : leBytes64 (word64OfBytesLE bs 0) = bs.take 8 := by
    simpa using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) h8
  conv_lhs => rw [← List.take_append_drop 8 bs]
  have hlen : (bs.take 8).length + (bs.drop 8).length ≤ 2 ^ 64 := by
    rw [← List.length_append, List.take_append_drop]; omega
  rw [ptsTo_append hlen]
  have ht8 : (bs.take 8).length = 8 := by simp [Nat.min_eq_left h8]
  rw [ht8, ← htake]; rfl

/-- Heap tail of a `RustVecU8Own` independent of its 24-byte header pointer. -/
@[expose] def VecU8Tail (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (bufPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : SepProp :=
  if cap = 0 then emp
  else if dq = .full then
    ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
  else emp

theorem rustVecU8Own_open_slice (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    RustVecU8Own block hdrPtr dq bs ⊢
      ∃ₛ (cap : Nat) (bufPtr : BitVec 64),
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64 ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
        ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
        ptsTo bufPtr dq bs ∗
        VecU8Tail block cap bufPtr dq bs := by
  unfold RustVecU8Own VecU8Tail
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  apply pure_sepConj_elim_left; intro ⟨hhdr, hle, hc63, hne, hbnd⟩
  refine pure_sepConj_intro_left ⟨hhdr, hle, hc63, hne, hbnd, by omega⟩ ?_
  by_cases hc : cap = 0
  · subst hc; have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hbs0; simp only [↓reduceIte, ptsTo_nil]; sep_cancel
  · by_cases hdq : dq = .full <;> simp only [hc, hdq, ↓reduceIte] <;> sep_cancel

theorem rustVecU8Own_close_slice (block : BitVec 64 → Nat → SepProp)
    {hdrPtr bufPtr : BitVec 64} {cap : Nat} {dq : Dfrac} {bs : List (BitVec 8)}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cap) (hc63 : cap < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
      ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr dq bs ∗
      VecU8Tail block cap bufPtr dq bs) ⊢
      RustVecU8Own block hdrPtr dq bs := by
  unfold RustVecU8Own VecU8Tail
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hhdr, hle, hc63, hne, hbnd⟩ ?_
  by_cases hc : cap = 0
  · subst hc; have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hbs0; simp only [↓reduceIte, ptsTo_nil]; sep_cancel
  · by_cases hdq : dq = .full <;> simp only [hc, hdq, ↓reduceIte] <;> sep_cancel

theorem speOwn_to_any (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (err : SignalProtocolError) :
    SignalProtocolErrorOwn block ptr dq err ⊢ SignalProtocolErrorAnyOwn block ptr dq := by
  unfold SignalProtocolErrorOwn SignalProtocolErrorAnyOwn
  apply sepExists_elim; intro rv
  apply pure_sepConj_elim_left; intro _
  exact sepExists_intro _ rv

/-- Packs an `SPE::InvalidState(op, msg)` (`tag = 1` in `isSpeStringTag`) into `SignalProtocolErrorAnyOwn`. -/
theorem pack_spe_invalid_state (block : BitVec 64 → Nat → SepProp)
    {ptr : BitVec 64} {msgBs tail16 : List (BitVec 8)}
    (hp48 : ptr.toNat + 48 ≤ 2 ^ 64) (htail : tail16.length = 16) :
    (ptsToU64 ptr .full (speTagBaseWord + 1#64) ∗
      RustVecU8Own block (ptr + 8#64) .full msgBs ∗
      ptsTo (ptr + 32#64) .full tail16) ⊢
      SignalProtocolErrorAnyOwn block ptr .full := by
  unfold SignalProtocolErrorAnyOwn
  refine Entails.trans ?_ (sepExists_intro _ (.withString 1 msgBs tail16))
  dsimp only [SignalProtocolErrorValOwn]
  exact pure_sepConj_intro_left ⟨hp48, by decide, htail⟩ Entails.rfl

/-- Packs a copy-only `SPE` (`isSpeCopyTag tag = true`) into `SignalProtocolErrorAnyOwn`. -/
theorem pack_spe_copy_any (block : BitVec 64 → Nat → SepProp)
    {ptr : BitVec 64} {tag : Nat} {payload40 : List (BitVec 8)}
    (hp48 : ptr.toNat + 48 ≤ 2 ^ 64) (hcopy : isSpeCopyTag tag = true)
    (hlen : payload40.length = 40) :
    (ptsToU64 ptr .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
      ptsTo (ptr + 8#64) .full payload40) ⊢
      SignalProtocolErrorAnyOwn block ptr .full := by
  unfold SignalProtocolErrorAnyOwn
  refine Entails.trans ?_ (sepExists_intro _ (.copy tag payload40))
  dsimp only [SignalProtocolErrorValOwn]
  exact pure_sepConj_intro_left ⟨hp48, hcopy, hlen⟩ Entails.rfl

end LibsignalBinary.Proofs.Cli.MainRunDefs
