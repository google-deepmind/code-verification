/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.AddressParamDefs -- proof-setup: allow-public-import
public import Symbolic.Specifications.Refinement.ElfBinding
public import Symbolic.Proofs.Keygen.PqPartyInvN -- proof-setup: allow-public-import
public import Symbolic.Proofs.Keygen.SlotEnv -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.Composed.Cli.Model -- proof-setup: allow-public-import
import LibsignalBinary.Specifications.SignalSession.CliProcess
import LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap
import DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Actions.ProtocolEvent
import Symbolic.Proofs.Keygen.SlotRecvW
import Symbolic.Proofs.DyWP.FsBootEnv
import Symbolic.Proofs.DyWP.GhostFrame
import Symbolic.Proofs.Swarm.CREF.Cli.DirBridgeAux
import Symbolic.Proofs.Swarm.CREF.Cli.DirInvBridge
import Symbolic.Proofs.Swarm.CREF.Cli.HooksBridge
import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridgeAux
import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridge
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.OooRpkPure
import Symbolic.Proofs.Swarm.CREF.TR.RecordBytesInj

/-!
# Shared Direct-`ExplainsKeygen` Matching-Session Pre-Key Promote Slot (`SlotRecvProm`)

Proves the matching-session pre-key promote `recv` slot (`recv_prekey_prom_step_explained`) for
arbitrary `0 ≤ nA, nB ≤ 100` and arbitrary `ValidAddressPair ks.aliceAddr ks.bobAddr`:

1. Pure `parsePreKey` / `PqFieldsMatch` / `EligibleForSessionPromotion` / `PreKeyNoMatchKg` /
   `identityKey` / `tryDecryptFromRecord (.preKey → .whisper)` bridges.
2. Universal `InputsFsValid` and `FsReadEquiv` bridges from `InputsForKg` + `FilesVisibleKg` +
   `DirReadEquiv` + `RegularFileList` for non-`init` CLI calls (`c.bundle = []`).
3. Trace-extension monotonicity of `sessionBaseKeys` across `TRState` updates preserving
   `sessionInfo`.
4. `PartyInvFor` / `PqDirInvFor` promote transitions, isolated promote-vs-`.bobStart` exclusion,
   `PromoteAcceptBundle` / `promote_model_dispatch`, and full `recv_prekey_prom_step_explained`
   assembly over `SlotRecvW.try_extend_signalMsg_witness_kg` and
   `SlotRecvW.stepInvAtKg_of_signalMsg_decrypt_kg`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Keygen.SlotRecvProm

open Arm64.Process (initFsState)
open CryptoGames.LibsignalSession (
  ChainKey Crypto GhostState IdentityKey MessageKeyGenerator MessageType Mut PublicKey
  RatchetState SessionState ShaCompress SignalMessage Spqr TripleRatchet aesCbcDecrypt
)
open CryptoGames.MLKEM (toByteVec)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.E2E (PEParams RecordExtras encodeRecordUnderExtras pqxdhSpqrSession wirePrekey)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession (
  Address DirReadEquiv FsReadEquiv Inputs InputsFsValid Outcome OutcomeDirReadEquiv PqKyberKey
  PqParty addressFile baseKeysBytes baseKeysFile bundleDir cliProcessInputs coinsFile fileCapBytes
  filesOf identityFile identityKeyPairFile isBaseKeysPath isPublicPath kyberRecordBytes
  lastResortKyberPreKeyFile oneTimeKyberPreKeyFile oneTimePreKeyFile partyDirs realPEParams
  registrationIdFile sessionFile signedPreKeyFile stdioPaths stdinCapBytes
)
open DY (ExecTrace ExecTraceTypes Participant Trace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed (ComposedEvent)
open scoped DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement (
  Ghost OpaqueSymbolSemantics PreKeyFields Step VisEntry ecKey gamma parsePreKey parsePreKeyWire
  pubBytes runSteps sessionBaseKeys sessionHandshakeEvents vec32
)
open DY.Libsignal.Composed.Refinement.Cli (
  DirectorySnapshot PqFieldsMatch ValidCliAddress addrOfPair peerOfPair
)
open DY.Libsignal.HwEvents (EnvEvent RunEvent)
open DY.Libsignal.Composed.Refinement.Keygen (
  ActiveBobBaseKeyMatchesKg BytesMatchEntryKeygen CliCallKg CliEventKg CliTurnKg EnvMatchesKeygen
  ExplainsKeygen FilesBoundedKg FilesVisibleKg InputsForKg KeygenBoot KeygenSetup KeygenSetupWF
  KnownBaseKeyOnKg MatchesEventsAtKeygen MatchesEventsKeygen NextEventCollidesKeygen
  PathFaithfulAtKg PqFromHonestKg PreKeyNoMatchKg ReadCollisionKeygen ReadsFaithfullyKeygen
  RealPrimsMatchKg RecvBodyKg RecvCollisionOnKeygen RunRejectedKg
  SignalMsgAcceptedOnlyViaCollisionKg StepReadsCollisionOnKeygen ValidCallKeygen
  activeBobBaseKeyKg honestKeysOfKg honestSaltsOfKeygen keygenCoinsLen keygenIkSec
  nextBobBaseKeyKg realOpaqueSem recvRepresentationsOnKg runEventOfKg runTraceN runWrappedKg
  samePath scrubDir setupTraceN
)
open DY.Libsignal.PQXDH (PQXDHEvent)
open DY.Libsignal.PQXDH.Refinement (decodePreKey ecKeyParses wirePrekeyTag)
open DY.Libsignal.Rust (EligibleForSessionPromotion RecordRec recordBytes)
open DY.Libsignal.TripleRatchet (TRState)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor ReachablePqxdhSessionFor addrOfParty encodeDirFor pqInputsFor
  pqRecvInputsFor pqxdhExpectedOutcomeFor pqxdhSessionParamsFor
)
open Symbolic.Proofs.Keygen.PqPartyInvN (
  coinsOfParty dirReadEquiv_symm dirReadEquiv_trans encodeDirForAddrs
  isPublicPath_false_of_head_ne normalizePath_identityFile_of_valid
  normalizePath_sessionFile_of_valid not_isBaseKeysPath_of_head_ne
  partyPublicMatches_of_agree_public peerIkSecOf_bob validCliAddress_of_peerOfPair
)
open Symbolic.Proofs.Keygen.SlotEnv (
  BobRecordKyberNoneKg PartyInvFor PostBootCliCorrectFor PqBobInvFor PqDirInvFor SendsFitKg
  StepInvAtKg StepInvKg mem_bobDoneBaseKeysKg_of_sessionBaseKeys pqRecvMatchingFieldsModelFor
  records_of_partyInvFor sendsFitKg_snoc_run_nonSend sentBodiesKg sentBodiesKg_append
  stepInvKg_rejected_run wfPqFor_of_partyInvFor
)
open Symbolic.Swarm.CREF.Cli (
  RegularFileList cliTextBytes_eq_signalTextBytes encodeRecordX_eq_encodeRecord_pqSession
  filesOf_append_of_regular filesOf_eq_none_of_forall_ne filesOf_eq_optFold mem_of_filesOf_eq_some
  mut_exec_bind mut_exec_get mut_exec_liftE mut_exec_modify mut_exec_onRatchet mut_exec_pure
  mut_exec_throw normalizePath_dir_nat_suf pqSession pqSession_sessionVersion_of_wfPqFor
  recordBytes_sessionToRecordRecPending_of_encodeRecord_lt regularFile_root regularFile_two
  sessionToRecordRecPending topFileDirs
)
open Symbolic.Swarm.CREF.TR (normPending normPendingS recordBytes_injective)

open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.HMAC (keyToBytes32)
open CryptoVerification.E2E.Record (encodeRecord)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.SignalSession (observe)
open DY.Libsignal.Composed.Refinement (clamp)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (serializedAddressesFor)
open Swarm.Phase0WholeFunctionBridge (sessionToRecordRec)
open Symbolic.Swarm.CREF (SpqrOooBounded)
open Symbolic.Swarm.CREF.Cli (reachPqInvPure_of_wfPqFor)
open Symbolic.Swarm.CREF.TR.Pure (slots_NonEmptyV1Q)

/-! ## 1. Pure `parsePreKey`, `PqFieldsMatch`, `PreKeyNoMatchKg`, and `.preKey → .whisper` Bridges -/

/-- Field invariants extracted from `parsePreKey body = some q`. -/
theorem parsePreKey_props {body : HwBytes} {q : PreKeyFields} (hq : parsePreKey body = some q) :
    q.identityKey.head? = some 0x05#8 ∧ 33 ≤ q.identityKey.length ∧
    q.baseKey.head? = some 0x05#8 ∧ 33 ≤ q.baseKey.length ∧
    SignalMessage.tryFrom protoSignalCodec q.message = .ok q.inner ∧
    3 ≤ q.version ∧ q.version ≤ 4 ∧
    parsePreKeyWire (wirePrekeyTag :: body) = some q := by
  have hwire : parsePreKeyWire (wirePrekeyTag :: body) = some q := by
    unfold parsePreKeyWire
    simp only [↓reduceIte]
    exact hq
  unfold parsePreKey at hq
  rcases body with _ | ⟨vb, rest⟩
  · cases hq
  · dsimp only at hq
    by_cases hver : (vb >>> 4).toNat < 3 ∨ 4 < (vb >>> 4).toNat
    · simp only [hver, ↓reduceIte] at hq; cases hq
    · simp only [hver, ↓reduceIte] at hq
      cases hdec : decodePreKey rest with
      | none => simp [hdec] at hq
      | some m =>
        rw [hdec] at hq
        rcases hbk : m.baseKey with _ | bk <;>
        rcases hik : m.identityKey with _ | ik <;>
        rcases hmsg : m.message with _ | msg <;>
        rcases hsid : m.signedPreKeyId with _ | sid <;>
          simp only [hbk, hik, hmsg, hsid] at hq <;>
          try cases hq
        by_cases hcond : (((m.kyberPreKeyId.isSome && m.kyberCiphertext.isSome) ||
              (m.kyberPreKeyId.isNone && m.kyberCiphertext.isNone &&
                decide ((vb >>> 4).toNat ≤ 3))) &&
              ecKeyParses bk && ecKeyParses ik) = true
        · simp only [hcond, ↓reduceIte] at hq
          rcases htry : SignalMessage.tryFrom protoSignalCodec msg with err | inner
          · rw [htry] at hq; cases hq
          · rw [htry] at hq
            injection hq with hq_eq
            subst hq_eq
            simp only [Bool.and_eq_true, ecKeyParses, beq_iff_eq, decide_eq_true_eq] at hcond
            obtain ⟨⟨_, hbk_hd, hbk_len⟩, hik_hd, hik_len⟩ := hcond
            exact ⟨hik_hd, hik_len, hbk_hd, hbk_len, htry, by dsimp only; omega, by dsimp only; omega, hwire⟩
        · simp only [hcond] at hq; cases hq

/-- Equality of `wirePrekey` and `wirePrekeyTag` (`3#8`). -/
theorem wirePrekey_eq_wirePrekeyTag : wirePrekey = wirePrekeyTag := rfl

/-- If `q.identityKey` parses as a 33-byte `0x05`-prefixed EC key and `vec32 (q.identityKey.drop 1)`
equals `toByteVec 32 pub` for a 32-byte `pub`, then `q.identityKey.take 33 = ecKey pub`. -/
theorem identityKey_take33_eq_ecKey {ik pub : HwBytes}
    (hhd : ik.head? = some 0x05#8) (hlen : 33 ≤ ik.length) (hpub : pub.length = 32)
    (hvec : vec32 (ik.drop 1) = toByteVec 32 pub) :
    ik.take 33 = ecKey pub := by
  rcases ik with _ | ⟨b0, rest⟩
  · cases hhd
  · simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    simp only [List.length_cons] at hlen
    have htoList : (vec32 rest).toList = (toByteVec 32 pub).toList := congrArg List.Vector.toList hvec
    have hrest_take : (vec32 rest).toList = rest.take 32 := by
      unfold vec32
      simp only [List.Vector.toList_mk, List.take_append_of_le_length (by omega : 32 ≤ rest.length)]
    have hpub_eq : (toByteVec 32 pub).toList = pub := by
      unfold toByteVec
      apply List.ext_getElem (by simp [hpub])
      intro i hi _
      simp only [List.Vector.toList_mk, List.getElem_map, List.getElem_range]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < pub.length)]
    rw [hrest_take, hpub_eq] at htoList
    simp only [List.take_succ_cons, htoList]
    rfl

/-- `PqParty.trusts` on a pinned peer identity forces equality with that pinned `IdentityKey`. -/
theorem identityKey_eq_of_trusts_peerId {st : PqParty} {k0 k : IdentityKey}
    (hpeer : st.peerId = some k0) (htrust : st.trusts k = true) :
    k = k0 := by
  unfold CryptoVerification.SignalSession.PqParty.trusts at htrust
  rw [hpeer] at htrust
  dsimp only at htrust
  exact (of_decide_eq_true htrust).symm

/-- Any non-empty Bob session record matching `PqFieldsMatch x g_s q` is eligible for session
promotion and therefore satisfies `¬ PreKeyNoMatchKg ks t c`. -/
theorem not_preKeyNoMatchKg_of_pqFieldsMatch {ks : KeygenSetup} {t : CliTurnKg} {c : CliCallKg}
    {body rec_in : HwBytes} {x : RecordExtras} {g_s : GhostState HwBytes} {q : PreKeyFields}
    (hstdin : c.stdin = wirePrekeyTag :: body) (hq : parsePreKey body = some q)
    (hrec : t.records ks ks.bob = some rec_in) (hrec_eq : rec_in = encodeRecordUnderExtras (fun _ => x) g_s)
    (hlen31 : rec_in.length < 2 ^ 31) (hmatch : PqFieldsMatch x g_s q) :
    EligibleForSessionPromotion rec_in c.stdin ∧ ¬ PreKeyNoMatchKg ks t c := by
  let sx := pqSession x g_s
  have henc := encodeRecordX_eq_encodeRecord_pqSession x g_s
  have hlt63 : (encodeRecord ⟨some sx⟩).length < 2 ^ 63 := by
    rw [← henc, ← hrec_eq]; omega
  have hrb := recordBytes_sessionToRecordRecPending_of_encodeRecord_lt sx hlt63
  have helig : EligibleForSessionPromotion rec_in c.stdin := by
    refine ⟨sessionToRecordRecPending sx, q, ?_, rfl, ?_, ?_⟩
    · rw [hrec_eq, henc, ← hrb]
    · rw [hstdin]; exact (parsePreKey_props hq).2.2.2.2.2.2.2
    · exact hmatch.1
  refine ⟨helig, fun hnm => ?_⟩
  rcases hnm with ⟨_, _, _, rec', hrec', hnelig⟩
  rw [hrec] at hrec'
  injection hrec' with hEq
  subst hEq
  exact hnelig helig

/-- Because `¬ PreKeyNoMatchKg ks t c`, `(t.after ks c code out files).bobOff = t.bobOff`. -/
theorem after_bobOff_of_not_preKeyNoMatchKg {ks : KeygenSetup} {t : CliTurnKg} {c : CliCallKg}
    (hnm : ¬ PreKeyNoMatchKg ks t c) (code : Nat) (out : HwBytes) (files : DirectorySnapshot) :
    (t.after ks c code out files).bobOff = t.bobOff := by
  unfold CliTurnKg.after
  simp only [hnm, and_false, decide_false, Bool.or_false]

private theorem consumeMessageKey_ok_msgType_prom (F : ShaCompress) (their : PublicKey)
    (chainKey : ChainKey) (counter : BitVec 32) (msgType₁ msgType₂ : MessageType)
    (st st' : RatchetState) (mkg : MessageKeyGenerator)
    (h : Mut.exec (RatchetState.consumeMessageKey F their chainKey counter msgType₁) st = (.ok mkg, st')) :
    Mut.exec (RatchetState.consumeMessageKey F their chainKey counter msgType₂) st = (.ok mkg, st') := by
  unfold RatchetState.consumeMessageKey at h ⊢
  by_cases hlt : counter < chainKey.index
  · simp only [hlt, ↓reduceIte] at h ⊢; exact h
  · simp only [hlt, ↓reduceIte, mut_exec_bind, mut_exec_get] at h ⊢
    by_cases hj : st.maxForwardJumps < (counter - chainKey.index).toNat
    · simp only [hj, ↓reduceIte, mut_exec_bind, mut_exec_throw] at h; cases h
    · simp only [hj, ↓reduceIte, mut_exec_bind, mut_exec_pure] at h ⊢; exact h

private theorem decrypt_ok_msgType_prom {PQ PQC : Type} (C : Crypto) (spqr : Spqr PQ PQC)
    (expected : Option HwBytes) (ciphertext : SignalMessage) (msgType₁ msgType₂ : MessageType) (coins : BitVec 256)
    (session session' : TripleRatchet PQ) (pt : HwBytes)
    (h : Mut.exec (TripleRatchet.decrypt C spqr expected ciphertext msgType₁ coins) session = (.ok pt, session')) :
    Mut.exec (TripleRatchet.decrypt C spqr expected ciphertext msgType₂ coins) session = (.ok pt, session') := by
  unfold TripleRatchet.decrypt at h ⊢
  simp only [mut_exec_bind, mut_exec_onRatchet] at h ⊢
  rcases hens : Mut.exec (RatchetState.ensureReceiverChain C ciphertext.senderRatchetKey coins)
      session.ratchet with ⟨r1, rat1⟩
  rw [hens] at h
  cases r1 with
  | error _ => cases h
  | ok chainKey =>
    dsimp only at h ⊢
    rcases hcmk : Mut.exec
        (RatchetState.consumeMessageKey C.F ciphertext.senderRatchetKey chainKey ciphertext.counter msgType₁)
        rat1 with ⟨r2, rat2⟩
    rw [hcmk] at h
    cases r2 with
    | error _ => cases h
    | ok messageKeyGen =>
      rw [consumeMessageKey_ok_msgType_prom C.F ciphertext.senderRatchetKey chainKey
        ciphertext.counter msgType₁ msgType₂ rat1 rat2 messageKeyGen hcmk]
      dsimp only at h ⊢
      simp only [mut_exec_get] at h ⊢
      cases hpan : spqr.recvPanics session.pqrState ciphertext.pqRatchet with
      | true => rw [hpan] at h; simp only [↓reduceIte, mut_exec_bind, mut_exec_throw] at h; cases h
      | false =>
        rw [hpan] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hspqr : spqr.recv session.pqrState ciphertext.pqRatchet with
        | error b =>
          rw [hspqr] at h; cases b <;> simp only [mut_exec_bind, mut_exec_throw] at h <;> cases h
        | ok rp =>
          rw [hspqr] at h; rcases rp with ⟨newPqrState, pqrKey⟩
          simp only [mut_exec_bind, mut_exec_pure] at h ⊢
          cases hmac : ciphertext.verifyMacWithAddresses C.F expected session.remoteIdentityKey
              session.localIdentityKey (messageKeyGen.generateKeys C.F pqrKey).macKey with
          | false =>
            rw [hmac] at h
            simp only [Bool.not_false, ↓reduceIte, mut_exec_bind, mut_exec_throw] at h
            cases h
          | true =>
            rw [hmac] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases haes : aesCbcDecrypt C.D (messageKeyGen.generateKeys C.F pqrKey).cipherKey
                (messageKeyGen.generateKeys C.F pqrKey).iv ciphertext.ciphertext with
            | none => rw [haes] at h; simp only [mut_exec_throw] at h; cases h
            | some ptext => rw [haes] at h; exact h

/-- Successful `SessionState.tryDecryptFromRecord` is independent of `MessageType`
(`.preKey` ↔ `.whisper`), letting promote calls reuse the whisper TR decrypt engine directly. -/
theorem tryDecryptFromRecord_ok_msgType_prom {PQ PQC : Type} [Inhabited PQ]
    (C : Crypto) (spqr : Spqr PQ PQC) (expected : Option HwBytes)
    (ciphertext : SignalMessage) (msgType₁ msgType₂ : MessageType) (coins : BitVec 256)
    (record updated : SessionState PQ) (pt : HwBytes)
    (h : SessionState.tryDecryptFromRecord C spqr expected ciphertext msgType₁ coins record = (.ok pt, updated)) :
    SessionState.tryDecryptFromRecord C spqr expected ciphertext msgType₂ coins record = (.ok pt, updated) := by
  unfold SessionState.tryDecryptFromRecord at h ⊢
  split at h
  · cases h
  · rename_i hver
    simp only [hver, ↓reduceIte]
    rcases hst : Mut.exec (SessionState.tryDecryptWithState C spqr expected ciphertext msgType₁ coins)
        record with ⟨r, upd⟩
    rw [hst] at h
    cases r with
    | error _ => cases h
    | ok ptext =>
      cases h
      have hst2 : Mut.exec (SessionState.tryDecryptWithState C spqr expected ciphertext msgType₂ coins)
            record = (.ok pt, updated) := by
        unfold SessionState.tryDecryptWithState at hst ⊢
        simp only [mut_exec_bind, mut_exec_liftE] at hst ⊢
        rcases hfrom : Mut.exec TripleRatchet.fromSessionState record with ⟨rf, session⟩
        rw [hfrom] at hst
        cases rf with
        | error _ => cases hst
        | ok tr =>
          dsimp only at hst ⊢
          rcases hdec : Mut.exec (TripleRatchet.decrypt C spqr expected ciphertext msgType₁ coins) tr with ⟨rd, tr'⟩
          rw [hdec] at hst
          cases rd with
          | error _ => cases hst
          | ok ptext' =>
            rw [decrypt_ok_msgType_prom C spqr expected ciphertext msgType₁ msgType₂ coins tr tr' ptext' hdec]
            exact hst
      rw [hst2]

/-! ## 2. `InputsFsValid` and `FsReadEquiv` Bridge from `InputsForKg` + `DirReadEquiv` -/

/-- `InputsFsValid i` follows directly from `InputsForKg c d i` for any non-`init` call
(`c.cmd = .recv peer` or `.send peer`). -/
theorem inputsFsValid_of_inputsForKg_nonInit {c : CliCallKg} {d : DirectorySnapshot} {i : Inputs}
    (hin : InputsForKg c d i) (hdirs : i.dirs = partyDirs) :
    InputsFsValid i := by
  refine ⟨by rw [hdirs]; decide, ?_⟩
  rw [List.any_eq_false]
  intro f hf
  obtain ⟨_, _, hsl, hdd, hsz⟩ := hin.2.2.2.2 f hf
  simp [hsl, hdd, hsz]

/-! ## 3. `sessionBaseKeys` Transfer Across `sessionInfo`-Preserving Trace Extensions -/

/-! ## 4. Address-Parametric `encodeDirFor` / `FsReadEquiv` / `scrubDir` / `ReachablePqxdhSessionFor` Bridges -/

/-- For a single last-resort Kyber pre-key (`st.kyberLastResort = [(1#32, k, seen)]`),
`encodeDirFor W aA aB st` and `encodeDirForAddrs W myAddr peerAddr st` are `DirReadEquiv`. -/
theorem dirReadEquiv_encodeDirFor_encodeDirForAddrs_single_lr (W : PEParams) (aA aB : Address)
    (st : PqParty) (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other))
    {k : PqKyberKey} {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hklr : st.kyberLastResort = [(1#32, k, seen)]) :
    DirReadEquiv (filesOf (encodeDirFor W aA aB st)) (filesOf (encodeDirForAddrs W (addrOfParty aA aB st.party)
        (addrOfParty aA aB st.party.other) st)) :=
  Symbolic.Proofs.DyWP.FsBootEnv.dirReadEquiv_encodeDirFor_encodeDirForAddrs W aA aB st hpeer hklr

/-- Full `DirReadEquiv` + `FsReadEquiv` bridge for `pqRecvInputsFor` against any `InputsForKg` call
with `c.bundle = []` and single last-resort Kyber pre-key `st.kyberLastResort = [(1#32, k, seen)]`. -/
theorem fsReadEquiv_pqRecvInputsFor_of_inputsForKg (W : PEParams) (aA aB : Address)
    {st : PqParty} {d : DirectorySnapshot} {c : CliCallKg} {i : Inputs} {stdin : HwBytes} {rc : BitVec 256}
    {k : PqKyberKey} {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other)) (hklr : st.kyberLastResort = [(1#32, k, seen)])
    (hdeq_d : DirReadEquiv d (filesOf (encodeDirForAddrs W (addrOfParty aA aB st.party)
        (addrOfParty aA aB st.party.other) st)))
    (hin : InputsForKg c d i) (hdirs : i.dirs = partyDirs)
    (hbundle : c.bundle = []) (hcoins : keyToBytes32 rc = c.coins) :
    let ref := pqRecvInputsFor W aA aB st stdin rc
    DirReadEquiv (filesOf ref.files) (filesOf i.files) ∧
    FsReadEquiv (initFsState (cliProcessInputs ref)) (initFsState (cliProcessInputs i)) := by
  intro ref
  have href_dirs : ref.dirs = partyDirs := by simp [ref, pqRecvInputsFor, pqInputsFor]
  have href_files : ref.files = encodeDirFor W aA aB st ++ [(coinsFile, c.coins)] := by
    simp [ref, pqRecvInputsFor, pqInputsFor, hcoins]
  obtain ⟨hreg_ed, hpref_ed⟩ := Symbolic.Proofs.DyWP.FsBootEnv.regularFileList_encodeDirFor W aA aB st hpeer
  obtain ⟨hreg_c, hpref_c⟩ := Symbolic.Proofs.DyWP.FsBootEnv.regularFileList_coins c.coins
  have hreg_ref : RegularFileList ref.files := by rw [href_files]; exact hreg_ed.append hreg_c
  have hpref_ref : ∀ f ∈ ref.files, ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ∈ partyDirs.map Arm64.normalizePath := by
    rw [href_files]; intro f hf
    rcases List.mem_append.mp hf with h1 | h2
    · exact hpref_ed f h1
    · exact hpref_c f h2
  have hdeq_ed : DirReadEquiv (filesOf (encodeDirFor W aA aB st)) d :=
    dirReadEquiv_trans (dirReadEquiv_encodeDirFor_encodeDirForAddrs_single_lr W aA aB st hpeer hklr)
      (dirReadEquiv_symm hdeq_d)
  have hcext : c.extra = [(coinsFile, c.coins)] := by simp [CliCallKg.extra, hbundle]
  have hdeq_files : DirReadEquiv (filesOf ref.files) (filesOf i.files) := by
    constructor
    · intro p hnpub hnbk
      by_cases hstd : p ∈ stdioPaths
      · simp [filesOf, CryptoVerification.SignalSession.fsView, List.mem_map_of_mem hstd]
      · rw [href_files, filesOf_append_of_regular hreg_ed hreg_c p, hin.2.2.2.1 p hstd, hcext, hdeq_ed.1 p hnpub hnbk]
    · intro id
      have hstd : baseKeysFile id ∉ stdioPaths := by
        intro hm
        have h1 : ∀ q ∈ stdioPaths.map Arm64.normalizePath, q.length = 1 := by decide
        have := h1 _ (List.mem_map_of_mem hm)
        rw [Symbolic.Proofs.DyWP.FsBootEnv.norm_baseKeysFile] at this; simp at this
      have hns := Symbolic.Proofs.DyWP.FsBootEnv.samePath_baseKeysFile_coinsFile id
      rw [href_files, filesOf_append_of_regular hreg_ed hreg_c (baseKeysFile id),
          hin.2.2.2.1 (baseKeysFile id) hstd, hcext,
          Symbolic.Proofs.DyWP.FsBootEnv.filesOf_eq_none_of_not_samePath_coins hns,
          Option.none_or, Option.none_or]
      exact hdeq_ed.2 id
  exact ⟨hdeq_files, Symbolic.Proofs.DyWP.FsBootEnv.fsReadEquiv_of_dirReadEquiv_dirs (Or.inl rfl)
      href_dirs hdirs hreg_ref hpref_ref hin.2.2.2.2 hdeq_files⟩

/-- Preserves `DirReadEquiv` and `public/*` agreement across `scrubDir` after any rejected
`pqRecvInputsFor` call. -/
theorem scrubDir_after_recv_reject (W : PEParams) (aA aB : Address)
    {st : PqParty} {d files : DirectorySnapshot} {c : CliCallKg} {i : Inputs}
    {stdin : HwBytes} {rc : BitVec 256} {c₁ code : Nat} {out : HwBytes}
    {k : PqKyberKey} {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other)) (hklr : st.kyberLastResort = [(1#32, k, seen)])
    (hdeq_d : DirReadEquiv d (filesOf (encodeDirForAddrs W (addrOfParty aA aB st.party)
        (addrOfParty aA aB st.party.other) st)))
    (hin : InputsForKg c d i) (hbundle : c.bundle = []) (_hcoins : keyToBytes32 rc = c.coins)
    (hodeq : OutcomeDirReadEquiv (filesOf (pqRecvInputsFor W aA aB st stdin rc).files) (filesOf i.files)
      (.exited c₁ [] (filesOf (pqRecvInputsFor W aA aB st stdin rc).files))
      (.exited code out files)) :
    code = c₁ ∧ out = [] ∧
    DirReadEquiv (scrubDir files) d ∧
    ∀ path, isPublicPath path = true → scrubDir files path = d path := by
  have h := Symbolic.Proofs.DyWP.FsBootEnv.scrubDir_after_reject W aA aB
    (st := st) (cmd := .recv (addrOfParty aA aB st.party.other)) (refExtra := [])
    (coins := keyToBytes32 rc) (stdin := stdin) (c₁ := c₁) (code := code) (out := out)
    hpeer hklr hdeq_d hin (fun _ hf => by cases hf) (fun _ hf => by cases hf)
    (by rw [hbundle]; exact fun _ hf => by cases hf) (by rw [hbundle]; exact fun _ hf => by cases hf)
    hodeq
  exact ⟨h.1, hodeq.2.1.symm, h.2.1, h.2.2⟩

/-- Preserves `DirReadEquiv` and `public/*` agreement across `scrubDir` after a matching-session
promote accept updating only `st.session` (with `st.session = some (x, g)` and
`st' = { st with peerId := st.peerId, session := some (x, g') }`). -/
theorem scrubDir_after_promote_accept (W : PEParams) (aA aB : Address)
    {st : PqParty} {x : RecordExtras} {g g' : GhostState HwBytes}
    {d files : DirectorySnapshot} {c : CliCallKg} {i : Inputs}
    {stdin pt : HwBytes} {rc : BitVec 256} {code : Nat} {out : HwBytes}
    {k : PqKyberKey} {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other)) (_hsess : st.session = some (x, g))
    (hklr : st.kyberLastResort = [(1#32, k, seen)]) (hin : InputsForKg c d i) (hbundle : c.bundle = [])
    (_hcoins : keyToBytes32 rc = c.coins) (hodeq :
      let st' := { st with session := some (x, g') }
      OutcomeDirReadEquiv (filesOf (pqRecvInputsFor W aA aB st stdin rc).files) (filesOf i.files)
        (.exited 0 pt (filesOf ((pqRecvInputsFor W aA aB st stdin rc).files ++ encodeDirFor W aA aB st')))
        (.exited code out files)) :
    let st' := { st with session := some (x, g') }
    code = 0 ∧ out = pt ∧
    DirReadEquiv (scrubDir files) (filesOf (encodeDirForAddrs W (addrOfParty aA aB st'.party)
        (addrOfParty aA aB st'.party.other) st')) ∧
    ∀ path, isPublicPath path = true → scrubDir files path = d path :=
  Symbolic.Proofs.DyWP.FsBootEnv.scrubDir_after_ok W aA aB (st := st) (st' := { st with session := some (x, g') })
    (cmd := .recv (addrOfParty aA aB st.party.other)) (refExtra := [])
    (coins := keyToBytes32 rc) (stdin := stdin) (expOut := pt) (code := code) (out := out) hpeer rfl hklr
    (Symbolic.Proofs.DyWP.FsBootEnv.same_paths_of_session_update W aA aB st _ rfl rfl (Or.inr rfl) rfl rfl rfl rfl)
    hin (fun _ hf => by cases hf) (fun _ hf => by cases hf)
    (by rw [hbundle]; exact fun _ hf => by cases hf) (by rw [hbundle]; exact fun _ hf => by cases hf)
    hodeq

/-- Address-parametric `ReachablePqxdhSessionFor` closure across a matching-session promote
`tryDecryptFromRecord` step. -/
theorem reachPqFor_promote_prom {W : PEParams} {aA aB : Address} {st : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes} {c : HwBytes} {inner : SignalMessage} {rc : BitVec 256}
    {pt : HwBytes} {s : SessionState HwBytes}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st) (hsess : st.session = some (x, g))
    (htry : SignalMessage.tryFrom protoSignalCodec c = .ok inner)
    (hdec : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
      ((pqxdhSessionParamsFor W aA aB).expectedAddrs g.party) inner .preKey rc g.session = (.ok pt, s)) :
    ∃ g₁ : GhostState HwBytes, ReachablePqxdhSessionFor W aA aB st.me x g₁ ∧ g₁.party = g.party ∧ g₁.session = s := by
  obtain ⟨⟨g₀, hrpq₀, hp₀, hs₀⟩, _, hlen31⟩ := hwf.1 x g hsess
  have hlen31_g0 : (encodeRecordUnderExtras (fun _ => x) g₀).length < 2 ^ 31 := by
    have heq : encodeRecordUnderExtras (fun _ => x) g₀ = encodeRecordUnderExtras (fun _ => x) g := by
      rw [encodeRecordX_eq_encodeRecord_pqSession, encodeRecordX_eq_encodeRecord_pqSession]
      apply congrArg (fun sess => encodeRecord ⟨some sess⟩)
      simp [pqSession, hs₀]
    rwa [heq]
  have hdec_g0 : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
      ((pqxdhSessionParamsFor W aA aB).expectedAddrs g₀.party) inner .preKey rc g₀.session =
      (.ok pt, s) := by
    rwa [hp₀, hs₀]
  have hd_whisper :=
    tryDecryptFromRecord_ok_msgType_prom
      W.C (pqxdhSpqrSession W) ((pqxdhSessionParamsFor W aA aB).expectedAddrs g₀.party)
      inner .preKey .whisper rc g₀.session s pt hdec_g0
  let idx := g₀.session.receiverChains.findIdx? (·.senderRatchetKey == inner.senderRatchetKey)
  let trip := match idx with
    | some i => (g₀.chainEpochs.getD i 0, g₀.chainEpochs, g₀.epoch)
    | none => (g₀.epoch + 1, g₀.chainEpochs ++ [g₀.epoch + 1], g₀.epoch + 1)
  let epochs := trip.2.1.drop (trip.2.1.length - s.receiverChains.length)
  let g₁ : GhostState HwBytes := { g₀ with session := s, epoch := trip.2.2, chainEpochs := epochs }
  have hrecv : (pqxdhSessionParamsFor W aA aB).receive g₀ c rc = some (g₁, trip.1, inner.counter.toNat + 1, pt) := by
    unfold CryptoGames.LibsignalSession.Params.receive
    rw [show (pqxdhSessionParamsFor W aA aB).codec = protoSignalCodec from rfl, htry]
    dsimp only
    rw [show (pqxdhSessionParamsFor W aA aB).C = W.C from rfl,
        show (pqxdhSessionParamsFor W aA aB).spqr = pqxdhSpqrSession W from rfl, hd_whisper]
    rfl
  exact ⟨g₁, ReachablePqxdhSessionFor.recv hrpq₀ hlen31_g0 hrecv, hp₀, rfl⟩

/-- Any successful `SessionState.tryDecryptFromRecord` clears `pendingPreKey` to `false`. -/
theorem tryDecryptFromRecord_pendingPreKey_false {PQ PQC : Type} [Inhabited PQ]
    (C : Crypto) (spqr : Spqr PQ PQC) (expected : Option HwBytes)
    (ciphertext : SignalMessage) (msgType : MessageType) (coins : BitVec 256)
    (record updated : SessionState PQ) (pt : HwBytes)
    (h : SessionState.tryDecryptFromRecord C spqr expected ciphertext msgType coins record = (.ok pt, updated)) :
    updated.pendingPreKey = false := by
  unfold SessionState.tryDecryptFromRecord at h
  split at h
  · cases h
  · rcases hst : Mut.exec (SessionState.tryDecryptWithState C spqr expected ciphertext msgType coins)
        record with ⟨r, upd⟩
    rw [hst] at h
    cases r with
    | error _ => cases h
    | ok ptext =>
      cases h
      unfold SessionState.tryDecryptWithState at hst
      simp only [mut_exec_bind] at hst
      rcases hfrom : Mut.exec TripleRatchet.fromSessionState record with ⟨rf, session⟩
      rw [hfrom] at hst
      cases rf with
      | error _ => cases hst
      | ok tr =>
        dsimp only at hst
        rcases hdec : Mut.exec (TripleRatchet.decrypt C spqr expected ciphertext msgType coins) tr with ⟨rd, tr'⟩
        rw [hdec] at hst
        cases rd with
        | error _ => cases hst
        | ok ptext' =>
          simp only [mut_exec_liftE, mut_exec_modify, mut_exec_pure, Prod.mk.injEq, Except.ok.injEq] at hst
          rcases hst with ⟨_, rfl⟩
          rfl

/-- Any `RecordRec` encoding `encodeRecordUnderExtras (fun _ => x) g` with
`g.session.pendingPreKey = false` and length `< 2 ^ 63` preserves `aliceBaseKey = x.aliceBaseKey`,
`pendingKyberPreKey = none`, and `previous = []`. -/
theorem recordRec_props_of_encodeRecord_pendingFalse {x : RecordExtras} {g : GhostState HwBytes}
    {rr : DY.Libsignal.Rust.RecordRec} (hppk : g.session.pendingPreKey = false)
    (hlen63 : (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 63)
    (hrr : DY.Libsignal.Rust.recordBytes rr = encodeRecordUnderExtras (fun _ => x) g) :
    rr.current.aliceBaseKey = x.aliceBaseKey ∧
    rr.current.pendingKyberPreKey = none ∧
    rr.previous = [] := by
  let sx := pqSession x g
  have henc := encodeRecordX_eq_encodeRecord_pqSession x g
  have hlt63 : (encodeRecord ⟨some sx⟩).length < 2 ^ 63 := by
    rwa [← henc]
  have hrb := recordBytes_sessionToRecordRecPending_of_encodeRecord_lt sx hlt63
  have heq_rb : DY.Libsignal.Rust.recordBytes rr = DY.Libsignal.Rust.recordBytes (sessionToRecordRecPending sx) := by
    rw [hrr, henc, ← hrb]
  have hnorm := recordBytes_injective heq_rb
  have hcurr_eq : normPendingS rr.current = normPendingS (sessionToRecordRecPending sx).current :=
    congrArg DY.Libsignal.Rust.RecordRec.current hnorm
  have hprev_eq : rr.previous = [] :=
    congrArg DY.Libsignal.Rust.RecordRec.previous hnorm
  have habk : rr.current.aliceBaseKey = x.aliceBaseKey :=
    congrArg DY.Libsignal.Rust.SessionRec.aliceBaseKey hcurr_eq
  have hkyb : rr.current.pendingKyberPreKey = none := by
    have h1 := congrArg DY.Libsignal.Rust.SessionRec.pendingKyberPreKey hcurr_eq
    have hsx_none : (sessionToRecordRecPending sx).current.pendingKyberPreKey = none := by
      simp [sessionToRecordRecPending, sx, pqSession, hppk]
    simp only [normPendingS, hsx_none, Option.map_none] at h1
    exact Option.map_eq_none_iff.mp h1
  exact ⟨habk, hkyb, hprev_eq⟩

/-! ## 5. Pure `StatementKeygen` Promote-Path, Visibility, Collision, and Coin Bridges -/

private theorem extractLsb'_zero_bytesToKey32_cons_prom (b : BitVec 8) (acc : BitVec 256) :
    ((acc <<< 8) ||| b.zeroExtend 256).extractLsb' 0 8 = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have h256 : i < 256 := by omega
  simp [hi, h256]

private theorem extractLsb'_succ_bytesToKey32_cons_prom (b : BitVec 8) (acc : BitVec 256)
    (j : Nat) (hj : j + 1 < 32) :
    ((acc <<< 8) ||| b.zeroExtend 256).extractLsb' (8 * (j + 1)) 8 = acc.extractLsb' (8 * j) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have h1 : ¬ (8 * (j + 1) + i < 8) := by omega
  have h2 : 8 * (j + 1) + i < 256 := by omega
  have h3 : 8 * (j + 1) + i - 8 = 8 * j + i := by omega
  have hb : b.getLsbD (8 * (j + 1) + i) = false := by
    unfold BitVec.getLsbD
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
  simp [h1, h2, h3, hb]

private theorem extractLsb'_bytesToKey32_prom (bs : HwBytes) (j : Nat) (hj : j < bs.length) (h32 : j < 32) :
    (bytesToKey32 bs).extractLsb' (8 * j) 8 = bs[j] := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons b rest ih =>
    cases j with
    | zero =>
      simpa [bytesToKey32] using extractLsb'_zero_bytesToKey32_cons_prom b (bytesToKey32 rest)
    | succ j =>
      have hcons : bytesToKey32 (b :: rest) = (bytesToKey32 rest <<< 8) ||| b.zeroExtend 256 := rfl
      rw [hcons, extractLsb'_succ_bytesToKey32_cons_prom b (bytesToKey32 rest) j h32, List.getElem_cons_succ]
      exact ih j (by simpa using hj) (by omega)

/-- Any 32-byte `HwBytes` round-trips through `HKDF.bytesToKey32` and `HMAC.keyToBytes32`. -/
theorem keyToBytes32_bytesToKey32_of_len {bs : HwBytes} (hlen : bs.length = 32) :
    keyToBytes32 (bytesToKey32 bs) = bs := by
  refine List.ext_getElem (by simp [keyToBytes32, hlen]) fun i hi _ => ?_
  have hi32 : i < 32 := by simpa [keyToBytes32] using hi
  simp only [keyToBytes32, List.getElem_ofFn]
  exact extractLsb'_bytesToKey32_prom bs i (by omega) hi32

/-- Appending an exit-0 Bob pre-key `recv` event updates `activeBobBaseKeyKg` to
`some (q.baseKey.take 33)`. -/
theorem activeBobBaseKeyKg_snoc_promote {ks : KeygenSetup} {evs₁ : List CliEventKg}
    {ev : RunEvent} {peer : Address} {out body : HwBytes} {q : PreKeyFields} (hparty : ev.party = ks.bob)
    (hcmd : ev.cmd = .recv peer) (hexit : ev.exit = some (0, out)) (hinput : ev.input = wirePrekeyTag :: body)
    (hq : parsePreKey body = some q) :
    activeBobBaseKeyKg ks (evs₁ ++ [.run ev]) = some (q.baseKey.take 33) := by
  unfold activeBobBaseKeyKg
  rw [List.foldl_append]
  simp [nextBobBaseKeyKg, hparty, hcmd, hexit, hinput, (parsePreKey_props hq).2.2.2.2.2.2.2]

/-- Appending invisible (`.network`) steps leaves `honestSaltsOfKeygen` unchanged. -/
theorem honestSaltsOfKeygen_append_invisible (ks : KeygenSetup) (ss pre : List Step)
    (hpre : ∀ x ∈ pre, x.cls = .invisible) :
    honestSaltsOfKeygen ks (ss ++ pre) = honestSaltsOfKeygen ks ss :=
  Symbolic.Proofs.DyWP.GhostFrame.honestSaltsOfKeygen_append_invisible ks ss pre hpre

private theorem clamp_length_prom (bs : HwBytes) : (clamp bs).length = bs.length := by
  unfold clamp
  split <;> simp

/-- Under `RealPrimsMatchKg interp`, `pubBytes interp sk` has length `32` for any 32-byte secret
`sk`. -/
theorem pubBytes_length_of_realPrimsMatch {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp) {sk : HwBytes} (hlen : sk.length = 32) :
    (pubBytes interp sk).length = 32 := by
  let v : List.Vector (BitVec 8) 32 := ⟨clamp sk, (clamp_length_prom sk).trans hlen⟩
  have hpub := hmatch.2.2.2.2.1 v
  unfold pubBytes
  change ((interp DY.Libsignal.Refinement.x25519PublicKeySymbol [v.toList]).getD []).length = 32
  rw [hpub, Option.getD_some]
  exact (realPEParams.C.pubKey v).2

/-- `keygenIkSec coins` has length `32` whenever `32 ≤ coins.length`. -/
theorem keygenIkSec_length_of_ge {coins : HwBytes} (hle : 32 ≤ coins.length) : (keygenIkSec coins).length = 32 := by
  unfold keygenIkSec DY.Libsignal.Composed.Refinement.slice
  rw [clamp_length_prom, List.length_take, List.length_drop]
  omega

/-- Any reachable session `(x, g_s)` in `PqxdhPartyInSpecDomainFor` matching `PqFieldsMatch x g_s q`
forces `q.version = 4`. -/
theorem pqFieldsMatch_version_eq_four {W : PEParams} {aA aB : Address} {st : PqParty}
    {x : RecordExtras} {g_s : GhostState HwBytes} {q : PreKeyFields}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st) (hsess : st.session = some (x, g_s))
    (hmatch_q : PqFieldsMatch x g_s q) :
    q.version = 4 := by
  have hver4 : g_s.session.sessionVersion = 4#32 := pqSession_sessionVersion_of_wfPqFor hwf hsess
  have hqver := hmatch_q.2
  rw [hver4] at hqver
  exact hqver.symm

/-- When Bob's pinned `stB.peerId` equals Alice's `keygen` identity key and Bob trusts the
identity key parsed from `q`, `q.identityKey.take 33 = ecKey (pubBytes interp (keygenIkSec ks.coinsA))`. -/
theorem identityKey_take33_of_trusts_bob {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp) {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {stB : PqParty} {body : HwBytes} {q : PreKeyFields}
    (hpeer : stB.peerId = some ⟨⟨toByteVec 32 (pubBytes interp (keygenIkSec ks.coinsA))⟩⟩)
    (hq : parsePreKey body = some q) (htrust : stB.trusts ⟨⟨vec32 (q.identityKey.drop 1)⟩⟩ = true) :
    q.identityKey.take 33 = ecKey (pubBytes interp (keygenIkSec ks.coinsA)) := by
  have hprops := parsePreKey_props hq
  have hid_eq := identityKey_eq_of_trusts_peerId hpeer htrust
  have hvec : vec32 (q.identityKey.drop 1) = toByteVec 32 (pubBytes interp (keygenIkSec ks.coinsA)) := by
    injection hid_eq with hpk
    exact congrArg PublicKey.bytes hpk
  have hik_len : (keygenIkSec ks.coinsA).length = 32 := by
    apply keygenIkSec_length_of_ge
    have hca := hwf.2.2.2.2.1
    unfold keygenCoinsLen at hca
    omega
  exact identityKey_take33_eq_ecKey hprops.1 hprops.2.1 (pubBytes_length_of_realPrimsMatch hmatch hik_len) hvec

private abbrev reachablePqxdhSessionWithAddrs_of_for_prom :=
  @Symbolic.Proofs.DyWP.FsBootEnv.reachablePqxdhSessionWithAddrs_of_for
private abbrev validCliAddress_text_len_le_fileCapBytes :=
  @Symbolic.Proofs.DyWP.FsBootEnv.textBytes_validCliAddress_le_fileCap

/-- Every non-`baseKeysFile` entry of `encodeDirForAddrs` for a party with reachable sessions and a
valid CLI address has length `≤ fileCapBytes`. -/
theorem encodeDirForAddrs_nonBaseKeys_length_le_fileCapBytes_prom {W : PEParams}
    {aA aB myAddr peerAddr : Address} {st : PqParty} (hmy : ValidCliAddress myAddr)
    (hsess : ∀ x g, st.session = some (x, g) →
      ∃ g₀, ReachablePqxdhSessionFor W aA aB st.me x g₀ ∧ g₀.session = g.session) :
    ∀ f ∈ encodeDirForAddrs W myAddr peerAddr st, (∀ i, f.1 ≠ baseKeysFile i) → f.2.length ≤ fileCapBytes := by
  have hcap :=
    LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap.encodeDirWithAddrs_nonBaseKeys_length_le_fileCapBytes_of_textLen
      W myAddr peerAddr (validCliAddress_text_len_le_fileCapBytes hmy)
      (serializedAddressesFor uuidTryParse aA aB)
      (serializedAddressesFor uuidTryParse aB aA) st
      (fun x g hs => by
        obtain ⟨g₀, hR₀, hs₀⟩ := hsess x g hs
        exact ⟨g₀, reachablePqxdhSessionWithAddrs_of_for_prom hR₀, hs₀⟩)
  intro f hf hnbk
  have hmem : f ∈ LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap.encodeDirWithAddrs
      W myAddr peerAddr st := by
    unfold encodeDirForAddrs at hf
    unfold LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap.encodeDirWithAddrs
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_flatten, or_assoc] at hf ⊢
    rcases hf with rfl | rfl | rfl | h1 | h1 | h1 | h1 | h1 | h1
    · left; simp [cliTextBytes_eq_signalTextBytes]
    · right; left; rfl
    · right; right; left; rfl
    · right; right; right; left; exact h1
    · right; right; right; right; left; exact h1
    · right; right; right; right; right; left; exact h1
    · right; right; right; right; right; right; left; exact h1
    · right; right; right; right; right; right; right; left; exact h1
    · right; right; right; right; right; right; right; right
      rcases h1 with ⟨l, ⟨⟨i, k, seen⟩, hklr, rfl⟩, hfl⟩
      rcases List.mem_cons.mp hfl with rfl | htail
      · exact ⟨_, ⟨(i, k, seen), hklr, rfl⟩, List.mem_cons_self ..⟩
      · split at htail
        · cases htail
        · rw [List.mem_singleton] at htail
          exact False.elim (hnbk i (congrArg Prod.fst htail))
  exact hcap f hmem hnbk

/-! ## 6. `SlotEnv` Promote-Path Invariants, Reject/Over-Cap Dispatch, and Accept Bundle -/

/-- Derives `PqxdhPartyInSpecDomainFor` from `PartyInvFor` and `FilesBoundedKg` without an
explicit `fileCapBytes` side-condition. -/
theorem wfPqFor_of_partyInvFor_bounded {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {p : Participant}
    {st : PqParty} {d : DirectorySnapshot} (h : PartyInvFor interp P ks accepted p st d) (hbnd : FilesBoundedKg d) :
    PqxdhPartyInSpecDomainFor P ks.aliceAddr ks.bobAddr st := by
  have hmy : ValidCliAddress (addrOfPair ks.alice ks.aliceAddr ks.bobAddr p) := by
    unfold addrOfPair
    by_cases hpa : p = ks.alice
    · simp only [hpa, ↓reduceIte]; exact hwf.2.1.1
    · simp only [hpa, ↓reduceIte]; exact hwf.2.1.2.1
  exact wfPqFor_of_partyInvFor hwf h hbnd <|
    encodeDirForAddrs_nonBaseKeys_length_le_fileCapBytes_prom hmy fun x g hs => by
      obtain ⟨⟨g₀, hR₀, -, hs₀⟩, -⟩ := h.session_reach x g hs
      exact ⟨g₀, hR₀, hs₀⟩

private theorem addrOfParty_bob_eq {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {stB : PqParty}
    (hparty : stB.party = Symbolic.Proofs.Keygen.PqPartyInvN.partyTagOf ks ks.bob) :
    addrOfParty ks.aliceAddr ks.bobAddr stB.party = ks.bobAddr ∧
    addrOfParty ks.aliceAddr ks.bobAddr stB.party.other = ks.aliceAddr := by
  have hB : stB.party = .B := by
    rw [hparty]
    unfold Symbolic.Proofs.Keygen.PqPartyInvN.partyTagOf
    simp [hwf.1.symm]
  rw [hB]
  exact ⟨rfl, rfl⟩

/-- Preserves `PartyInvFor` for Bob across a matching-session promote accept updating `stB.session`
from `(x, g_s)` to `(x, { g_s with session := s })`. -/
theorem partyInvFor_of_promote_accept {interp : ExternInterpretation} {ks : KeygenSetup}
    (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {t : CliTurnKg} {c : CliCallKg}
    {i : Inputs} {code : Nat} {out pt body : HwBytes} {files : DirectorySnapshot}
    {stB : PqParty} {x : RecordExtras} {g_s : GhostState HwBytes} {s : SessionState HwBytes} {q : PreKeyFields}
    (hB : PartyInvFor interp realPEParams ks accepted ks.bob stB (t.dirs ks.bob))
    (hsess : stB.session = some (x, g_s)) (hbnd : FilesBoundedKg (t.dirs ks.bob)) (hbundle : c.bundle = [])
    (hcoins : c.coins.length = 32) (hin : InputsForKg c (t.dirs ks.bob) i) (hq : parsePreKey body = some q)
    (htrust : stB.trusts ⟨⟨vec32 (q.identityKey.drop 1)⟩⟩ = true)
    (hdec : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).expectedAddrs g_s.party)
      q.inner .preKey (bytesToKey32 c.coins) g_s.session = (.ok pt, s))
    (hodeq :
      let rc := bytesToKey32 c.coins
      let idA : IdentityKey := ⟨⟨vec32 (q.identityKey.drop 1)⟩⟩
      let st' : PqParty := { stB with peerId := some idA, session := some (x, { g_s with session := s }) }
      OutcomeDirReadEquiv
        (filesOf (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB (wirePrekeyTag :: body) rc).files)
        (filesOf i.files)
        (pqxdhExpectedOutcomeFor realPEParams ks.aliceAddr ks.bobAddr
          (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB (wirePrekeyTag :: body) rc)
          (some (some (st', pt))))
        (.exited code out files)) :
    let st' : PqParty := { stB with session := some (x, { g_s with session := s }) }
    code = 0 ∧ out = pt ∧
    PartyInvFor interp realPEParams ks accepted ks.bob st' (scrubDir files) := by
  have hpeer_eq : stB.peerId = some ⟨⟨vec32 (q.identityKey.drop 1)⟩⟩ := by
    have hp := hB.peerId_eq
    have hid := identityKey_eq_of_trusts_peerId hp htrust
    rw [hid, hp]
  have hst'_eq :
      ({ stB with peerId := some ⟨⟨vec32 (q.identityKey.drop 1)⟩⟩,
                  session := some (x, { g_s with session := s }) } : PqParty) =
      { stB with session := some (x, { g_s with session := s }) } := by
    cases stB
    dsimp only at hpeer_eq ⊢
    rw [hpeer_eq]
  have hodeq' :
      let rc := bytesToKey32 c.coins
      let st' : PqParty := { stB with session := some (x, { g_s with session := s }) }
      OutcomeDirReadEquiv
        (filesOf (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB (wirePrekeyTag :: body) rc).files)
        (filesOf i.files)
        (.exited 0 pt
          (filesOf ((pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB (wirePrekeyTag :: body) rc).files ++
            encodeDirFor realPEParams ks.aliceAddr ks.bobAddr st')))
        (.exited code out files) := by
    simpa only [hst'_eq, pqxdhExpectedOutcomeFor, Option.map_some, observe] using hodeq
  obtain ⟨hmy_bob, hpeer_bob⟩ := addrOfParty_bob_eq hwf hB.party_eq
  have hpeer_valid : ValidCliAddress (addrOfParty ks.aliceAddr ks.bobAddr stB.party.other) := by
    rw [hpeer_bob]; exact hwf.2.1.1
  obtain ⟨seen, hklr, _, _⟩ := hB.kyberLastResort_inv
  obtain ⟨hcode, hout, hdeq_scrub, hpub_scrub⟩ :=
    scrubDir_after_promote_accept realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hsess hklr hin
      hbundle (keyToBytes32_bytesToKey32_of_len hcoins) hodeq'
  have hmy_pair : addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob = ks.bobAddr := by
    simp [addrOfPair, hwf.1.symm]
  have hpeer_pair : peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob = ks.aliceAddr := by
    simp [peerOfPair, hwf.1.symm]
  have hdeq_pair : DirReadEquiv (scrubDir files) (filesOf (encodeDirForAddrs realPEParams
        (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
        (peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
        { stB with session := some (x, { g_s with session := s }) })) := by
    simpa only [hmy_pair, hpeer_pair, hmy_bob, hpeer_bob] using hdeq_scrub
  have hpub_pair :
      let (coins, n) := coinsOfParty ks ks.bob
      DY.Libsignal.Composed.Refinement.Keygen.PartyPublicMatches interp (realOpaqueSem interp)
        coins n (scrubDir files) := by
    rcases hc : coinsOfParty ks ks.bob with ⟨coins, n⟩
    have hpm := hB.public_matches
    rw [hc] at hpm
    exact (partyPublicMatches_of_agree_public hpub_scrub).mpr hpm
  have hreach_new : (∃ g₁, ReachablePqxdhSessionFor realPEParams ks.aliceAddr ks.bobAddr stB.me x g₁ ∧
        g₁.party = g_s.party ∧ g₁.session = s) ∧
      g_s.party = stB.party := by
    have hwfSt := wfPqFor_of_partyInvFor_bounded hwf hB hbnd
    exact ⟨reachPqFor_promote_prom hwfSt hsess (parsePreKey_props hq).2.2.2.2.1 hdec,
      (hB.session_reach x g_s hsess).2⟩
  refine ⟨hcode, hout, ?_⟩
  exact
    { party_eq := hB.party_eq
      me_eq := hB.me_eq
      peerId_eq := hB.peerId_eq
      signed_eq := hB.signed_eq
      oneTime_len := hB.oneTime_len
      oneTime_entries := hB.oneTime_entries
      kyberOneTime_len := hB.kyberOneTime_len
      kyberOneTime_entries := hB.kyberOneTime_entries
      kyberLastResort_inv := hB.kyberLastResort_inv
      session_reach := fun x' g' hs' => by
        injection hs' with hpair
        injection hpair with hx' hg'
        subst hx'
        subst hg'
        exact hreach_new
      dir_read_equiv := hdeq_pair
      public_matches := hpub_pair }

/-- Updates `PqDirInvFor` and projects `t'.records` across a Bob matching-session promote accept. -/
theorem pqDirInvFor_of_promote_accept {interp : ExternInterpretation} {ks : KeygenSetup}
    (hwf : KeygenSetupWF ks) {accepted : List HwBytes} {t : CliTurnKg} {c : CliCallKg}
    {pt : HwBytes} {files : DirectorySnapshot}
    {stB : PqParty} {x : RecordExtras} {g_s : GhostState HwBytes} {s : SessionState HwBytes}
    (hdir : PqDirInvFor interp realPEParams ks t accepted) (hbob : c.party = ks.bob) (hbo_f : t.bobOff = false)
    (hnot_nm : ¬ PreKeyNoMatchKg ks t c) (hB' : PartyInvFor interp realPEParams ks accepted ks.bob
      { stB with session := some (x, { g_s with session := s }) } (scrubDir files)) :
    let t' := t.after ks c 0 pt files
    PqDirInvFor interp realPEParams ks t' accepted ∧
    t'.bobOff = false ∧
    t'.records ks ks.bob = some (encodeRecordUnderExtras (fun _ => x) { g_s with session := s }) ∧
    ∀ p, p ≠ ks.bob → t'.records ks p = t.records ks p := by
  obtain ⟨⟨stA, hA⟩, _, hother⟩ := hdir
  have hbo' : (t.after ks c 0 pt files).bobOff = false := by
    rw [after_bobOff_of_not_preKeyNoMatchKg hnot_nm, hbo_f]
  have hB'_turn : PartyInvFor interp realPEParams ks accepted ks.bob
      { stB with session := some (x, { g_s with session := s }) }
      ((t.after ks c 0 pt files).dirs ks.bob) := by
    simpa [CliTurnKg.after, hbob] using hB'
  have hrecB' : (t.after ks c 0 pt files).records ks ks.bob =
      some (encodeRecordUnderExtras (fun _ => x) { g_s with session := s }) := by
    simpa using records_of_partyInvFor hwf hB'_turn
  refine ⟨⟨⟨stA, by simpa [CliTurnKg.after, hbob, hwf.1] using hA⟩,
    ⟨{ stB with session := some (x, { g_s with session := s }) }, by rw [hbo']; simpa [PqBobInvFor] using hB'_turn⟩,
    fun q hqa hqb => by simp [CliTurnKg.after, hbob, hqb, hother q hqa hqb]⟩,
    hbo', hrecB', fun p hp => by unfold CliTurnKg.records CliTurnKg.after; simp [hbob, hp]⟩

/-- Post-promote `BobRecordKyberNoneKg` and `StepInvKg.bobActiveBk` from `s.pendingPreKey = false`
and `x.aliceBaseKey = q.baseKey.take 33`. -/
theorem bobKyberNone_and_activeBk_of_promote_accept {ks : KeygenSetup} {t' : CliTurnKg}
    {evs₁ : List CliEventKg} {ev : RunEvent} {peer : Address} {out body : HwBytes}
    {x : RecordExtras} {g_s : GhostState HwBytes} {s : SessionState HwBytes} {q : PreKeyFields}
    (hrecB' : t'.records ks ks.bob = some (encodeRecordUnderExtras (fun _ => x) { g_s with session := s }))
    (hppk : s.pendingPreKey = false)
    (hlen63 : (encodeRecordUnderExtras (fun _ => x) { g_s with session := s }).length < 2 ^ 63)
    (hbk_eq : x.aliceBaseKey = q.baseKey.take 33) (hparty : ev.party = ks.bob) (hcmd : ev.cmd = .recv peer)
    (hexit : ev.exit = some (0, out)) (hinput : ev.input = wirePrekeyTag :: body) (hq : parsePreKey body = some q) :
    BobRecordKyberNoneKg ks t' ∧
    ((t'.records ks ks.bob = none → activeBobBaseKeyKg ks (evs₁ ++ [.run ev]) = none) ∧
      (∀ rr : RecordRec, t'.records ks ks.bob = some (recordBytes rr) →
        activeBobBaseKeyKg ks (evs₁ ++ [.run ev]) = some rr.current.aliceBaseKey)) := by
  have hact' := activeBobBaseKeyKg_snoc_promote (evs₁ := evs₁) hparty hcmd hexit hinput hq
  refine ⟨fun rr hrr => ?_, ⟨fun hnone => (by rw [hrecB'] at hnone; cases hnone), fun rr hrr => ?_⟩⟩
  · rw [hrecB'] at hrr
    injection hrr with hrb
    exact (recordRec_props_of_encodeRecord_pendingFalse hppk hlen63 hrb.symm).2.1
  · rw [hrecB'] at hrr
    injection hrr with hrb
    have habk := (recordRec_props_of_encodeRecord_pendingFalse hppk hlen63 hrb.symm).1
    rw [hact', habk, hbk_eq]

/-- Extracts `ActiveBobBaseKeyMatchesKg`, `sessionBaseKeys` membership for every current Bob
snapshot, and `KnownBaseKeyOnKg` from `StepInvKg` and `StepInvAtKg` on a promote call. -/
theorem knownBaseKeyOnKg_and_activeBk_of_promote {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {t : CliTurnKg} {evs₁ : List CliEventKg} {accepted : List HwBytes}
    {stB : PqParty} {x : RecordExtras} {g_s : GhostState HwBytes} {q : PreKeyFields} (hwf : KeygenSetupWF ks)
    (hinv : StepInvKg interp ks kb t evs₁ accepted)
    (hB : PartyInvFor interp realPEParams ks accepted ks.bob stB (t.dirs ks.bob))
    (hsess : stB.session = some (x, g_s)) (hbnd : FilesBoundedKg (t.dirs ks.bob)) (hmatch_q : PqFieldsMatch x g_s q) :
    ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg ks evs₁) q ∧
    ∀ {g : Ghost} {ss : List Step}, StepInvAtKg interp ks (realOpaqueSem interp) g ss t evs₁ accepted →
      KnownBaseKeyOnKg interp (realOpaqueSem interp) g (runTraceN ks ss) q ∧
      ∀ (stateIdx : Nat) (st : TRState),
        ((DY.PersistentLocalState.getLocalState ks.bob stateIdx : DY.Traceful TRState).run
          (runTraceN ks ss)).1 = some st →
        DY.Libsignal.TripleRatchet.isCurrentSnapshot (runTraceN ks ss) stateIdx = true →
        ∃ ek ∈ sessionBaseKeys (runTraceN ks ss) stateIdx,
          q.baseKey.take 33 = ecKey (gamma interp (realOpaqueSem interp) g ek) := by
  have hwfSt := wfPqFor_of_partyInvFor_bounded hwf hB hbnd
  have hver4 : q.version = 4 := pqFieldsMatch_version_eq_four hwfSt hsess hmatch_q
  have hrecB : t.records ks ks.bob = some (encodeRecordUnderExtras (fun _ => x) g_s) := by
    simpa [hsess] using records_of_partyInvFor hwf hB
  have hdir_sess : t.dirs ks.bob
      (DY.Libsignal.Composed.Refinement.Cli.sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) =
      some (encodeRecordUnderExtras (fun _ => x) g_s) := by
    simpa [hsess] using Symbolic.Proofs.Keygen.SlotEnv.dir_sessionPathOfPair_of_partyInvFor hwf hB
  have hlen31 : (encodeRecordUnderExtras (fun _ => x) g_s).length < 2 ^ 31 := hbnd _ _ hdir_sess
  let sx := pqSession x g_s
  let rr : RecordRec := sessionToRecordRecPending sx
  have henc := encodeRecordX_eq_encodeRecord_pqSession x g_s
  have hlt63 : (encodeRecord ⟨some sx⟩).length < 2 ^ 63 := by
    rw [← henc]; omega
  have hrb : recordBytes rr = encodeRecordUnderExtras (fun _ => x) g_s := by
    rw [henc]
    exact recordBytes_sessionToRecordRecPending_of_encodeRecord_lt sx hlt63
  have hrec_rr : t.records ks ks.bob = some (recordBytes rr) := by
    rw [hrecB, hrb]
  have habk_rr : rr.current.aliceBaseKey = x.aliceBaseKey := rfl
  have hactive : ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg ks evs₁) q := by
    refine ⟨?_, hver4⟩
    rw [hinv.bobActiveBk.2 rr hrec_rr, habk_rr, hmatch_q.1]
  refine ⟨hactive, fun {g ss} hi => ?_⟩
  have hper_snap : ∀ (stateIdx : Nat) (st : TRState),
      ((DY.PersistentLocalState.getLocalState ks.bob stateIdx : DY.Traceful TRState).run
        (runTraceN ks ss)).1 = some st →
      DY.Libsignal.TripleRatchet.isCurrentSnapshot (runTraceN ks ss) stateIdx = true →
      ∃ ek ∈ sessionBaseKeys (runTraceN ks ss) stateIdx,
        q.baseKey.take 33 = ecKey (gamma interp (realOpaqueSem interp) g ek) := by
    intro stateIdx st hget hcurr
    obtain ⟨ek, hek_mem, hek_eq⟩ := hi.bobBaseKey rr hrec_rr stateIdx st hget hcurr
    rw [habk_rr, hmatch_q.1] at hek_eq
    exact ⟨ek, hek_mem, hek_eq⟩
  obtain ⟨_, ⟨_, st₀, idx₀, _, hget₀, hcurr₀, _⟩⟩ := hi.recInv ks.bob _ hrecB
  obtain ⟨ek₀, hek₀_mem, hek₀_eq⟩ := hper_snap idx₀ st₀ hget₀ hcurr₀
  exact ⟨⟨ek₀, mem_bobDoneBaseKeysKg_of_sessionBaseKeys hek₀_mem, hek₀_eq⟩, hper_snap⟩

/-- Packaged post-model facts extracted when a matching-session promote `recv` call succeeds
(`code = 0`) with updated session state `s`. -/
structure PromoteAcceptBundle {Rel : Inputs → Option Outcome → Prop}
    (interp : ExternInterpretation) (ks : KeygenSetup) (kb : KeygenBoot Rel ks)
    (t : CliTurnKg) (evs₁ : List CliEventKg) (accepted : List HwBytes)
    (c : CliCallKg) (code : Nat) (out : HwBytes) (files : DirectorySnapshot)
    (stB : PqParty) (x : RecordExtras) (g_s : GhostState HwBytes) (q : PreKeyFields)
    (s : SessionState HwBytes) : Prop where
  code_zero : code = 0
  dec_whisper : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).expectedAddrs g_s.party)
      q.inner .whisper (bytesToKey32 c.coins) g_s.session = (.ok out, s)
  ppk_false : s.pendingPreKey = false
  dirInv' : PqDirInvFor interp realPEParams ks (t.after ks c code out files) accepted
  bobOff_false' : (t.after ks c code out files).bobOff = false
  recB' : (t.after ks c code out files).records ks ks.bob =
    some (encodeRecordUnderExtras (fun _ => x) { g_s with session := s })
  rec_other : ∀ p, p ≠ ks.bob → (t.after ks c code out files).records ks p = t.records ks p
  ver4 : q.version = 4
  ik_eq : q.identityKey.take 33 = ecKey (pubBytes interp (keygenIkSec ks.coinsA))
  activeBk : ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg ks evs₁) q
  sendsFit' : SendsFitKg (evs₁ ++ [.run (runEventOfKg c (some (code, out)))])
  sentMatch' : (t.after ks c code out files).sent = sentBodiesKg (evs₁ ++ [.run (runEventOfKg c (some (code, out)))])
  pqHonest : PqFromHonestKg t.sent q.message
  not_noMatch : ¬ PreKeyNoMatchKg ks t c
  deq_bob : DirReadEquiv (scrubDir files) (filesOf (encodeDirForAddrs realPEParams
      (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
      (peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
      { stB with session := some (x, { g_s with session := s }) }))

/-- Complete model dispatch for a matching-session promote `recv` call: closes the over-cap and
rejected branches directly via `SlotEnv.stepInvKg_rejected_run`, rules out `.panic` (`none`), and
returns `∃ s, PromoteAcceptBundle ... s` on accept (`code = 0`). -/
theorem promote_model_dispatch {Rel : Inputs → Option Outcome → Prop}
    (interp : ExternInterpretation) (hmatch : RealPrimsMatchKg interp) (hpost : PostBootCliCorrectFor Rel)
    (ks : KeygenSetup) (hwf : KeygenSetupWF ks) (kb : KeygenBoot Rel ks)
    {t : CliTurnKg} {evs₁ : List CliEventKg} {accepted : List HwBytes} (hinv : StepInvKg interp ks kb t evs₁ accepted)
    {c : CliCallKg} {i : Inputs} {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    (hvc : ValidCallKeygen ks kb.rawDirB t c) (hin : InputsForKg c (t.dirs c.party) i)
    (hrun : Rel i (some (.exited code out files))) (hbob : c.party = ks.bob) (hcmd : ∃ peer, c.cmd = .recv peer)
    {body : HwBytes} (hstdin : c.stdin = wirePrekeyTag :: body)
    {stB : PqParty} {x : RecordExtras} {g_s : GhostState HwBytes}
    (hB : PartyInvFor interp realPEParams ks accepted ks.bob stB (t.dirs ks.bob))
    (hsess : stB.session = some (x, g_s)) {q : PreKeyFields} (hq : parsePreKey body = some q)
    (hmatch_q : PqFieldsMatch x g_s q) :
    StepInvKg interp ks kb (t.after ks c code out files)
      (evs₁ ++ [.run (runEventOfKg c (some (code, out)))]) accepted ∨
    ∃ s, PromoteAcceptBundle interp ks kb t evs₁ accepted c code out files stB x g_s q s := by
  obtain ⟨peer, hcmd_eq⟩ := hcmd
  have hvc_rest := hvc.2.2.2.2
  rw [hcmd_eq] at hvc_rest
  obtain ⟨_, hpeer_eq, hbundle, hvc_recv⟩ := hvc_rest
  have hcoins : c.coins.length = 32 := by
    have h1 := hvc.1
    rw [hcmd_eq] at h1
    exact h1
  have hbnd : FilesBoundedKg (t.dirs ks.bob) := hbob ▸ hvc.2.2.1
  have hbo_f : t.bobOff = false := by
    cases h : t.bobOff
    · rfl
    · exact absurd hbob (hvc.2.2.2.1 h)
  have hin_bob : InputsForKg c (t.dirs ks.bob) i := hbob ▸ hin
  have hdirs_i : i.dirs = partyDirs := by
    have hd := hin_bob.2.1
    rw [hcmd_eq] at hd
    simpa using hd
  have hwfSt : PqxdhPartyInSpecDomainFor realPEParams ks.aliceAddr ks.bobAddr stB :=
    wfPqFor_of_partyInvFor_bounded hwf hB hbnd
  have hin_valid : InputsFsValid i := inputsFsValid_of_inputsForKg_nonInit hin_bob hdirs_i
  obtain ⟨hmy_bob, hpeer_bob⟩ := addrOfParty_bob_eq hwf hB.party_eq
  have hpeer_valid : ValidCliAddress (addrOfParty ks.aliceAddr ks.bobAddr stB.party.other) := by
    rw [hpeer_bob]; exact hwf.2.1.1
  have hpeer_addr : peer = addrOfParty ks.aliceAddr ks.bobAddr stB.party.other := by
    rw [hpeer_eq, hbob, hpeer_bob]
    simp [peerOfPair, hwf.1.symm]
  have hmy_pair : addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob = ks.bobAddr := by
    simp [addrOfPair, hwf.1.symm]
  have hpeer_pair : peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob = ks.aliceAddr := by
    simp [peerOfPair, hwf.1.symm]
  have hdeq_d : DirReadEquiv (t.dirs ks.bob) (filesOf (encodeDirForAddrs realPEParams
        (addrOfParty ks.aliceAddr ks.bobAddr stB.party)
        (addrOfParty ks.aliceAddr ks.bobAddr stB.party.other) stB)) := by
    have h1 : addrOfParty ks.aliceAddr ks.bobAddr stB.party =
        addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob := hmy_bob.trans hmy_pair.symm
    have h2 : addrOfParty ks.aliceAddr ks.bobAddr stB.party.other =
        peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob := hpeer_bob.trans hpeer_pair.symm
    rw [h1, h2]
    exact hB.dir_read_equiv
  obtain ⟨seen, hklr, _, _⟩ := hB.kyberLastResort_inv
  let rc : BitVec 256 := bytesToKey32 c.coins
  have hrc_eq : keyToBytes32 rc = c.coins := keyToBytes32_bytesToKey32_of_len hcoins
  have hfs : FsReadEquiv (initFsState (cliProcessInputs
        (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB (wirePrekey :: body) rc)))
      (initFsState (cliProcessInputs i)) := by
    rw [wirePrekey_eq_wirePrekeyTag]
    exact (fsReadEquiv_pqRecvInputsFor_of_inputsForKg realPEParams ks.aliceAddr ks.bobAddr
      hpeer_valid hklr hdeq_d hin_bob hdirs_i hbundle hrc_eq).2
  have hargv : i.argv = (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB (wirePrekey :: body) rc).argv := by
    rw [hin_bob.1, hcmd_eq, hpeer_addr]; rfl
  have hstdin_eq : i.stdin = (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB
      (wirePrekey :: body) rc).stdin := by
    rw [hin_bob.2.2.1, hstdin, wirePrekey_eq_wirePrekeyTag]; rfl
  have hlen_stdin : (wirePrekey :: body).length < 2 ^ 32 := by
    have hsb := hvc.2.1
    unfold DY.Libsignal.Composed.Refinement.Keygen.StdinBoundedKg at hsb
    rw [hcmd_eq] at hsb
    have hlt := hsb.2.1 (by rw [hstdin]; simp [wirePrekeyTag, wireWhisperTag])
    simpa only [hstdin, wirePrekey_eq_wirePrekeyTag] using hlt
  have hlen_body : body.length < 2 ^ 32 := by
    simp only [List.length_cons] at hlen_stdin; omega
  have hvalid_pair : LibsignalBinary.Proofs.Cli.AddressParamDefs.ValidAddressPair ks.aliceAddr ks.bobAddr :=
    ⟨⟨hwf.2.1.1.1, hwf.2.1.1.2.1, hwf.2.1.1.2.2⟩, ⟨hwf.2.1.2.1.1, hwf.2.1.2.1.2.1, hwf.2.1.2.1.2.2⟩, hwf.2.1.2.2⟩
  by_cases hover : (wirePrekey :: body).length > stdinCapBytes
  · left
    have hodeq := hpost.recvOverStdinCap ks.aliceAddr ks.bobAddr hvalid_pair stB body rc
      i code out files hwfSt hlen_stdin hover hin_valid hargv hstdin_eq hfs hrun
    obtain ⟨hcode, _, hdeq_rej, hpub_rej⟩ :=
      scrubDir_after_recv_reject realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr hdeq_d
        hin_bob hbundle hrc_eq hodeq
    exact stepInvKg_rejected_run hwf (by omega) (Or.inr hbob) hvc.2.2.2.1
      (hbob.symm ▸ hdeq_rej) (hbob.symm ▸ hpub_rej) hinv
  · have hle_cap : (wirePrekey :: body).length ≤ stdinCapBytes := Nat.le_of_not_lt hover
    have hodeq := hpost.recvPrekeyMatching ks.aliceAddr ks.bobAddr hvalid_pair stB x g_s body q rc
      i code out files hwfSt hsess hlen_body hle_cap hq hmatch_q hin_valid hargv hstdin_eq hfs hrun
    unfold pqRecvMatchingFieldsModelFor at hodeq
    dsimp only at hodeq
    by_cases htrust : stB.trusts ⟨⟨vec32 (q.identityKey.drop 1)⟩⟩ = true
    · simp only [htrust, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hodeq
      by_cases hrem : g_s.session.remoteIdentity = some ⟨⟨vec32 (q.identityKey.drop 1)⟩⟩
      · simp only [hrem, ne_eq, not_true_eq_false, ↓reduceIte] at hodeq
        cases hdec : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
            ((pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).expectedAddrs g_s.party)
            q.inner .preKey rc g_s.session with
        | mk res s =>
          rw [hdec] at hodeq
          cases res with
          | error e =>
            cases e with
            | panic =>
              simp only [pqxdhExpectedOutcomeFor, Option.map_none, observe, OutcomeDirReadEquiv] at hodeq
            | _ =>
              left
              simp only [pqxdhExpectedOutcomeFor, Option.map_some, Option.map_none, observe] at hodeq
              obtain ⟨hcode, _, hdeq_rej, hpub_rej⟩ :=
                scrubDir_after_recv_reject realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr
                  hdeq_d hin_bob hbundle hrc_eq hodeq
              exact stepInvKg_rejected_run hwf (by omega) (Or.inr hbob) hvc.2.2.2.1
                (hbob.symm ▸ hdeq_rej) (hbob.symm ▸ hpub_rej) hinv
          | ok pt =>
            right
            have hodeq_tag :
                let st' : PqParty :=
                  { stB with peerId := some ⟨⟨vec32 (q.identityKey.drop 1)⟩⟩,
                             session := some (x, { g_s with session := s }) }
                OutcomeDirReadEquiv (filesOf (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB
                    (wirePrekeyTag :: body) rc).files)
                  (filesOf i.files)
                  (pqxdhExpectedOutcomeFor realPEParams ks.aliceAddr ks.bobAddr
                    (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB (wirePrekeyTag :: body) rc)
                    (some (some (st', pt))))
                  (.exited code out files) := by
              simpa only [wirePrekey_eq_wirePrekeyTag] using hodeq
            obtain ⟨hcode0, hout_pt, hB'⟩ :=
              partyInvFor_of_promote_accept hwf hB hsess hbnd hbundle hcoins hin_bob hq htrust hdec hodeq_tag
            subst hcode0
            subst hout_pt
            have hrecB : t.records ks ks.bob = some (encodeRecordUnderExtras (fun _ => x) g_s) := by
              simpa [hsess] using records_of_partyInvFor hwf hB
            have hdir_sess : t.dirs ks.bob
                (DY.Libsignal.Composed.Refinement.Cli.sessionPathOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) =
                some (encodeRecordUnderExtras (fun _ => x) g_s) := by
              simpa [hsess] using Symbolic.Proofs.Keygen.SlotEnv.dir_sessionPathOfPair_of_partyInvFor hwf hB
            have hlen31 : (encodeRecordUnderExtras (fun _ => x) g_s).length < 2 ^ 31 := hbnd _ _ hdir_sess
            have hnot_nm : ¬ PreKeyNoMatchKg ks t c :=
              (not_preKeyNoMatchKg_of_pqFieldsMatch hstdin hq hrecB rfl hlen31 hmatch_q).2
            obtain ⟨hdir', hbo', hrecB', hrec_other⟩ :=
              pqDirInvFor_of_promote_accept hwf hinv.dirInv hbob hbo_f hnot_nm hB'
            have hpeer_bob_ik : stB.peerId = some ⟨⟨toByteVec 32 (pubBytes interp (keygenIkSec ks.coinsA))⟩⟩ := by
              have hp := hB.peerId_eq
              rw [peerIkSecOf_bob hwf.1] at hp
              exact hp
            have hpqh : PqFromHonestKg t.sent q.message := by
              rcases hvc_recv with ⟨_, body', hwh, _⟩ | ⟨_, _, hfor⟩
              · rw [hstdin] at hwh
                exact absurd (List.cons.inj hwh).1 (by decide)
              · exact hfor q (by rw [hstdin]; exact (parsePreKey_props hq).2.2.2.2.2.2.2)
            have hsent' : (t.after ks c 0 out files).sent =
                sentBodiesKg (evs₁ ++ [.run (runEventOfKg c (some (0, out)))]) := by
              rw [sentBodiesKg_append, ← hinv.sentMatch]
              simp [CliTurnKg.after, sentBodiesKg, runEventOfKg, hcmd_eq]
            exact ⟨s,
              { code_zero := rfl
                dec_whisper := tryDecryptFromRecord_ok_msgType_prom _ _ _ _ _ _ _ _ _ _ hdec
                ppk_false := tryDecryptFromRecord_pendingPreKey_false _ _ _ _ _ _ _ _ _ hdec
                dirInv' := hdir'
                bobOff_false' := hbo'
                recB' := hrecB'
                rec_other := hrec_other
                ver4 := pqFieldsMatch_version_eq_four hwfSt hsess hmatch_q
                ik_eq := identityKey_take33_of_trusts_bob hmatch hwf hpeer_bob_ik hq htrust
                activeBk := (knownBaseKeyOnKg_and_activeBk_of_promote hwf hinv hB hsess hbnd hmatch_q).1
                sendsFit' := sendsFitKg_snoc_run_nonSend
                  (fun p h => by simp [runEventOfKg, hcmd_eq] at h) hinv.sendsFit
                sentMatch' := hsent'
                pqHonest := hpqh
                not_noMatch := hnot_nm
                deq_bob := hB'.dir_read_equiv }⟩
      · left
        simp only [hrem, ne_eq, not_false_eq_true, ↓reduceIte, pqxdhExpectedOutcomeFor,
          Option.map_some, Option.map_none, observe] at hodeq
        obtain ⟨hcode, _, hdeq_rej, hpub_rej⟩ :=
          scrubDir_after_recv_reject realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr hdeq_d
            hin_bob hbundle hrc_eq hodeq
        exact stepInvKg_rejected_run hwf (by omega) (Or.inr hbob) hvc.2.2.2.1
          (hbob.symm ▸ hdeq_rej) (hbob.symm ▸ hpub_rej) hinv
    · left
      have htf : stB.trusts ⟨⟨vec32 (q.identityKey.drop 1)⟩⟩ = false := Bool.eq_false_iff.mpr htrust
      simp only [htf, Bool.not_false, ↓reduceIte, pqxdhExpectedOutcomeFor,
        Option.map_some, Option.map_none, observe] at hodeq
      obtain ⟨hcode, _, hdeq_rej, hpub_rej⟩ :=
        scrubDir_after_recv_reject realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr hdeq_d
          hin_bob hbundle hrc_eq hodeq
      exact stepInvKg_rejected_run hwf (by omega) (Or.inr hbob) hvc.2.2.2.1
        (hbob.symm ▸ hdeq_rej) (hbob.symm ▸ hpub_rej) hinv

private theorem wfPqFor_of_promote_decrypt {W : PEParams} {aA aB : Address}
    (hv : LibsignalBinary.Proofs.Cli.AddressParamDefs.ValidAddressPair aA aB)
    {st : PqParty} {x : RecordExtras} {g : GhostState HwBytes} {body : HwBytes} {q : PreKeyFields} {rc : BitVec 256}
    {pt : HwBytes} {s' : SessionState HwBytes}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st) (hsess : st.session = some (x, g)) (hq : parsePreKey body = some q)
    (hdec : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
      ((pqxdhSessionParamsFor W aA aB).expectedAddrs g.party) q.inner .whisper rc g.session =
      (.ok pt, s')) :
    PqxdhPartyInSpecDomainFor W aA aB { st with session := some (x, { g with session := s' }) } := by
  let st' : PqParty := { st with session := some (x, { g with session := s' }) }
  have hdec_pk := tryDecryptFromRecord_ok_msgType_prom _ _ _ _ _ .preKey _ _ _ _ hdec
  obtain ⟨g₁, hR₁, hp₁, hs₁⟩ := reachPqFor_promote_prom hwf hsess (parsePreKey_props hq).2.2.2.2.1 hdec_pk
  have hgp : g.party = st.party := (hwf.1 x g hsess).2.1
  have hmy_valid : ValidCliAddress (addrOfParty aA aB st'.party) := by
    cases st.party
    · exact hv.1
    · exact hv.2.1
  have hpeer_valid : ValidCliAddress (addrOfParty aA aB st.party.other) := by
    cases st.party
    · exact hv.2.1
    · exact hv.1
  have hcap' :=
    LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap.encodeDirWithAddrs_nonBaseKeys_length_le_fileCapBytes_of_textLen
      W (addrOfParty aA aB st'.party) (addrOfParty aA aB st'.party.other)
      (validCliAddress_text_len_le_fileCapBytes hmy_valid)
      (serializedAddressesFor uuidTryParse aA aB)
      (serializedAddressesFor uuidTryParse aB aA) st'
      (fun x₁ g₁' hs₁' => by
        simp only [st', Option.some.injEq, Prod.mk.injEq] at hs₁'
        rcases hs₁' with ⟨rfl, rfl⟩
        exact ⟨g₁, reachablePqxdhSessionWithAddrs_of_for_prom hR₁, hs₁⟩)
  have hfiles' : ∀ f ∈ encodeDirFor W aA aB st',
      f.2.length < 2 ^ 31 ∧ ((∀ idx, f.1 ≠ baseKeysFile idx) → f.2.length ≤ fileCapBytes) := by
    intro f hf
    have hnbk_le : (∀ idx, f.1 ≠ baseKeysFile idx) → f.2.length ≤ fileCapBytes := hcap' f hf
    refine ⟨?_, hnbk_le⟩
    by_cases hbk : ∀ idx, f.1 ≠ baseKeysFile idx
    · have hle := hnbk_le hbk
      unfold fileCapBytes at hle
      omega
    · have hmem_st : f ∈ encodeDirFor W aA aB st := by
        unfold encodeDirFor at hf ⊢
        simp only [st', hsess, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hf ⊢
        rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · rw [h] at hbk
          exfalso
          apply hbk
          intro idx heq
          have hnp1 := normalizePath_sessionFile_of_valid hpeer_valid
          have hnp2 : Arm64.normalizePath (baseKeysFile idx) =
              ["last-resort-kyber-pre-keys", toString idx.toNat ++ ".base-keys"] := by
            simpa [baseKeysFile] using normalizePath_dir_nat_suf
              (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") idx.toNat
              (by decide) (by decide) (by decide) (by decide)
          have hcon := congrArg Arm64.normalizePath heq
          rw [hnp1, hnp2] at hcon
          simp at hcon
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
      exact (hwf.2.1 f hmem_st).1
  refine ⟨fun x₁ g₁' hs₁' => ?_, hfiles', hwf.2.2⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hs₁'
  rcases hs₁' with ⟨rfl, rfl⟩
  have hmem_s : (sessionFile (addrOfParty aA aB st'.party.other),
      encodeRecordUnderExtras (fun _ => x) { g with session := s' }) ∈ encodeDirFor W aA aB st' := by
    unfold encodeDirFor
    simp [st']
  exact ⟨⟨g₁, hR₁, hp₁, hs₁⟩, hgp, (hfiles' _ hmem_s).1⟩

private theorem recordScopeP_of_wfPqFor_prom {W : PEParams} {aA aB : Address} {st : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st) (hsess : st.session = some (x, g)) :
    Symbolic.Swarm.CREF.TR.Pure.slots_RecordScopeP slots_NonEmptyV1Q ⟨some (pqSession x g)⟩ :=
  Symbolic.Swarm.CREF.Cli.recordScopeP_of_encodeRecordX_length x g
    (by have := (reachPqInvPure_of_wfPqFor hwf hsess).2.2; omega)

private theorem recordInScopeP_of_wfPqFor_prom {W : PEParams} {aA aB : Address} {st : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st) (hsess : st.session = some (x, g)) :
    Symbolic.Swarm.CREF.TR.Pure.slots_RecordInScopeP ⟨some (pqSession x g)⟩ := by
  obtain ⟨⟨_, hseeds, hrcLe, _, _, _, _, _, _, _, hkyb⟩, _, _⟩ := reachPqInvPure_of_wfPqFor hwf hsess
  intro s hs; injection hs with hs'; subst hs'
  refine ⟨hseeds, by dsimp [pqSession]; unfold CryptoGames.LibsignalSession.maxReceiverChains at hrcLe; omega,
    fun k hk => ?_⟩
  simp only [Symbolic.Swarm.CREF.Cli.pqSession_pendingKyberPreKey] at hk
  split at hk
  · have := hkyb k hk; omega
  · cases hk

private theorem recordCanonical_Q_of_wfPqFor_prom {W : PEParams} {aA aB : Address} {st : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st) (hsess : st.session = some (x, g)) :
    Symbolic.Swarm.CREF.TR.Pure.slots_RecordCanonical_Q slots_NonEmptyV1Q
      (encodeRecordUnderExtras (fun _ => x) g) (pqSession x g) := by
  obtain ⟨⟨_, _, hrcLe, _, _, hrep, _, hts, _, habk, hkyb⟩, _, _⟩ := reachPqInvPure_of_wfPqFor hwf hsess
  let sx := pqSession x g
  have hrecRepr : Symbolic.Swarm.CREF.TR.Pure.PureRecordRepr ⟨some sx⟩ := by
    intro s hs; injection hs with hs'; subst hs'
    refine ⟨hrep.1, hrep.2, ?_, by simp only [sx, Symbolic.Swarm.CREF.Cli.pqSession_aliceBaseKey]; omega⟩
    dsimp [CryptoGames.LibsignalSessionApi.Session.Wf, sx, pqSession]
    cases g.session.pendingPreKey <;> rfl
  have hsessScopeP : Symbolic.Swarm.CREF.TR.Pure.slots_SessionScopeP sx := by
    refine ⟨hrcLe, fun p hp => ?_, fun k hk => ?_,
      Or.inr (by simpa only [sx, Symbolic.Swarm.CREF.Cli.pqSession_aliceBaseKey] using habk)⟩
    · simp only [sx, Symbolic.Swarm.CREF.Cli.pqSession_pendingPreKey] at hp
      split at hp
      · injection hp with hp'; subst hp'; exact hts
      · cases hp
    · simp only [sx, Symbolic.Swarm.CREF.Cli.pqSession_pendingKyberPreKey] at hk
      split at hk
      · exact hkyb k hk
      · cases hk
  have hdeser : Symbolic.Swarm.CREF.TR.Pure.slots_DeserializeScopeP_Q slots_NonEmptyV1Q ⟨some sx⟩ :=
    ⟨⟨recordInScopeP_of_wfPqFor_prom hwf hsess, recordScopeP_of_wfPqFor_prom hwf hsess, hrecRepr⟩,
      sx, rfl, hsessScopeP⟩
  exact ⟨encodeRecordX_eq_encodeRecord_pqSession x g, hdeser,
    Symbolic.Swarm.CREF.Cli.pureBinCanonSession_of_deserializeScopeP_Q_any hdeser⟩

private theorem spqrOooBounded_of_tryDecrypt_realPEParams_prom {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp) {expected : Option HwBytes} {parsed : SignalMessage} {msgType : MessageType}
    {rc : BitVec 256} {st st' : SessionState HwBytes} {pt : HwBytes}
    (hdec : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      expected parsed msgType rc st = (.ok pt, st'))
    (hooo : SpqrOooBounded st.pqRatchetState) (hlen : st.pqRatchetState.length < 2 ^ 32) :
    SpqrOooBounded st'.pqRatchetState := by
  let i' := Symbolic.Swarm.CREF.Cli.interpOfParams interp realPEParams
  have hbr : Symbolic.Swarm.CREF.Cli.ModelHookBridge i' realPEParams :=
    Symbolic.Swarm.CREF.Cli.modelHookBridge_interpOfParams hmatch
  have hdecW : Proofs.libsignal.SR.SessionState.tryDecryptFromRecordW
      (Proofs.libsignal.Hooks2.cryptoOf' i') (Proofs.libsignal.SR.interpW i')
      (Symbolic.Swarm.CREF.Cli.pureSpqrOf i') expected parsed msgType rc st = (.ok pt, st') := by
    rwa [← Symbolic.Swarm.CREF.Cli.tryDecryptFromRecord_eq_tryDecryptFromRecordW_of_bridge hbr]
  unfold Proofs.libsignal.SR.SessionState.tryDecryptFromRecordW at hdecW
  split at hdecW
  · cases hdecW
  · rcases hst : Mut.exec (Proofs.libsignal.SR.SessionState.tryDecryptWithStateW
          (Proofs.libsignal.Hooks2.cryptoOf' i') (Proofs.libsignal.SR.interpW i')
          (Symbolic.Swarm.CREF.Cli.pureSpqrOf i') expected parsed msgType rc) st with ⟨r, upd⟩
    rw [hst] at hdecW
    cases r with
    | error _ => cases hdecW
    | ok ptext =>
      injection hdecW with _ hupd
      subst hupd
      exact (Symbolic.Swarm.CREF.CliPure.RpkCli.spqrOooBounded_tryDecryptWithStateW_pureSpqrOf
        (Proofs.libsignal.Hooks2.cryptoOf' i') (Proofs.libsignal.SR.interpW i') i'
        expected parsed msgType rc st upd ptext hst hooo hlen).1

/-- Derives the post-promote `recordBytes` encodings, `COooAll`, `SteadyRecordCanonKg`,
`BobRecordKyberNoneKg`, `bobActiveBk`, and `DirReadEquiv` facts from `PromoteAcceptBundle`. -/
private theorem promote_accept_steady_and_ooo {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} (hmatch : RealPrimsMatchKg interp)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {kb : KeygenBoot Rel ks}
    {t : CliTurnKg} {evs₁ : List CliEventKg} {accepted : List HwBytes} (hinv : StepInvKg interp ks kb t evs₁ accepted)
    {c : CliCallKg} {peer : Address} {out body : HwBytes} {files : DirectorySnapshot}
    {stB : PqParty} {x : RecordExtras} {g_s : GhostState HwBytes} {q : PreKeyFields} {s : SessionState HwBytes}
    (hbob : c.party = ks.bob) (hcmd : c.cmd = .recv peer) (hstdin : c.stdin = wirePrekeyTag :: body)
    (hB : PartyInvFor interp realPEParams ks accepted ks.bob stB (t.dirs ks.bob))
    (hsess : stB.session = some (x, g_s)) (hbnd : FilesBoundedKg (t.dirs ks.bob)) (hq : parsePreKey body = some q)
    (hmatch_q : PqFieldsMatch x g_s q)
    (b : PromoteAcceptBundle interp ks kb t evs₁ accepted c 0 out files stB x g_s q s) :
    let s_new : CryptoGames.LibsignalSessionApi.Session HwBytes :=
      { pqSession x g_s with state := s, pendingPreKey := none, pendingKyberPreKey := none }
    let t' := t.after ks c 0 out files
    let ev := runEventOfKg c (some (0, out))
    t.records ks ks.bob = some (recordBytes (sessionToRecordRecPending (pqSession x g_s))) ∧
    t'.records ks ks.bob = some (recordBytes (sessionToRecordRec s_new)) ∧
    Symbolic.Swarm.CREF.COooAll (t'.records ks) ∧
    ((recordBytes (sessionToRecordRec s_new)).length < 2 ^ 32 - 2 ^ 20 →
      Symbolic.Proofs.Keygen.SlotEnv.SteadyRecordCanonKg (recordBytes (sessionToRecordRec s_new))) ∧
    BobRecordKyberNoneKg ks t' ∧
    ((t'.records ks ks.bob = none → activeBobBaseKeyKg ks (evs₁ ++ [.run ev]) = none) ∧
      (∀ rr : RecordRec, t'.records ks ks.bob = some (recordBytes rr) →
        activeBobBaseKeyKg ks (evs₁ ++ [.run ev]) = some rr.current.aliceBaseKey)) ∧
    DirReadEquiv (scrubDir files) (filesOf (encodeDirForAddrs realPEParams
        (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
        (peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
        { stB with session := some (x, { g_s with session := s }) })) := by
  intro s_new t' ev
  have hwfSt := wfPqFor_of_partyInvFor_bounded hwf hB hbnd
  let g' : GhostState HwBytes := { g_s with session := s }
  let st' : PqParty := { stB with session := some (x, g') }
  have hwfSt' : PqxdhPartyInSpecDomainFor realPEParams ks.aliceAddr ks.bobAddr st' :=
    wfPqFor_of_promote_decrypt hwf.2.1 hwfSt hsess hq b.dec_whisper
  have hrec₀_raw : t.records ks ks.bob = some (encodeRecordUnderExtras (fun _ => x) g_s) := by
    simpa [hsess] using records_of_partyInvFor hwf hB
  have hlen₀_31 : (encodeRecordUnderExtras (fun _ => x) g_s).length < 2 ^ 31 :=
    (reachPqInvPure_of_wfPqFor hwfSt hsess).2.2
  have hlen₁_31 : (encodeRecordUnderExtras (fun _ => x) g').length < 2 ^ 31 :=
    (reachPqInvPure_of_wfPqFor hwfSt' rfl).2.2
  have hrec₀_rb : encodeRecordUnderExtras (fun _ => x) g_s =
      recordBytes (sessionToRecordRecPending (pqSession x g_s)) := by
    have henc := encodeRecordX_eq_encodeRecord_pqSession x g_s
    have hlt63 : (encodeRecord ⟨some (pqSession x g_s)⟩).length < 2 ^ 63 := by
      rw [← henc]; omega
    rw [henc, recordBytes_sessionToRecordRecPending_of_encodeRecord_lt _ hlt63]
  have hs_new_eq : pqSession x g' = s_new := by
    simp [pqSession, s_new, g', b.ppk_false]
  have hrec₁_rb : encodeRecordUnderExtras (fun _ => x) g' = recordBytes (sessionToRecordRec s_new) := by
    have henc := encodeRecordX_eq_encodeRecord_pqSession x g'
    have hlt63 : (encodeRecord ⟨some (pqSession x g')⟩).length < 2 ^ 63 := by
      rw [← henc]; omega
    have hrb := recordBytes_sessionToRecordRecPending_of_encodeRecord_lt (pqSession x g') hlt63
    rw [henc, ← hrb, hs_new_eq, Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending_eq_sessionToRecordRec s_new rfl rfl]
  have hrec_old : t.records ks ks.bob = some (recordBytes (sessionToRecordRecPending (pqSession x g_s))) := by
    rwa [← hrec₀_rb]
  have hrec_new : t'.records ks ks.bob = some (recordBytes (sessionToRecordRec s_new)) := by
    have h1 := b.recB'
    rwa [← hrec₁_rb]
  have hooo₀ : SpqrOooBounded g_s.session.pqRatchetState := by
    have h0 := hinv.oooAll ks.bob _ hrec₀_raw
    rw [hrec₀_rb, Symbolic.Swarm.CREF.CliPure.RpkCli.pqStateOf_recordBytes] at h0
    simpa only [sessionToRecordRecPending, Swarm.Phase0WholeFunctionBridge.sessionToSessionRec, pqSession] using h0
  have hpq₀_lt : g_s.session.pqRatchetState.length < 2 ^ 32 := (recordScopeP_of_wfPqFor_prom hwfSt hsess) _ rfl
  have hooo₁ : SpqrOooBounded s.pqRatchetState :=
    spqrOooBounded_of_tryDecrypt_realPEParams_prom hmatch b.dec_whisper hooo₀ hpq₀_lt
  have hoooAll' : Symbolic.Swarm.CREF.COooAll (t'.records ks) := by
    intro p rec hp
    by_cases hpb : p = ks.bob
    · subst hpb
      rw [hrec_new] at hp
      injection hp with hp'; subst hp'
      rw [Symbolic.Swarm.CREF.CliPure.RpkCli.pqStateOf_recordBytes]
      simpa only [sessionToRecordRec, Swarm.Phase0WholeFunctionBridge.sessionToSessionRec, s_new] using hooo₁
    · rw [b.rec_other p hpb] at hp
      exact hinv.oooAll p rec hp
  have hrem_isSome : s_new.state.remoteIdentity.isSome = true := by
    have h1 := (Symbolic.Swarm.CREF.Cli.pqSession_version_and_remote_of_wfPqFor hwfSt' rfl).2
    simpa [hs_new_eq] using h1
  have hsteady_new : (recordBytes (sessionToRecordRec s_new)).length < 2 ^ 32 - 2 ^ 20 →
      Symbolic.Proofs.Keygen.SlotEnv.SteadyRecordCanonKg (recordBytes (sessionToRecordRec s_new)) := by
    intro hlt32
    rw [← hrec₁_rb] at hlt32 ⊢
    refine ⟨s_new, ?_, ?_, ?_, hrem_isSome, by omega, rfl, hlt32, hooo₁⟩
    · rw [← hs_new_eq]; exact recordCanonical_Q_of_wfPqFor_prom hwfSt' rfl
    · rw [← hs_new_eq]; exact recordInScopeP_of_wfPqFor_prom hwfSt' rfl
    · rw [← hs_new_eq]; exact recordScopeP_of_wfPqFor_prom hwfSt' rfl
  have hkyb_and_bk := bobKyberNone_and_activeBk_of_promote_accept (evs₁ := evs₁) (ev := ev)
    (peer := peer) (out := out) (body := body)
    b.recB' b.ppk_false (by change (encodeRecordUnderExtras (fun _ => x) g').length < 2 ^ 63; omega)
    hmatch_q.1
    (by simp [ev, runEventOfKg, hbob]) (by simp [ev, runEventOfKg, hcmd]) (by simp [ev, runEventOfKg])
    (by simp [ev, runEventOfKg, DY.Libsignal.Composed.Refinement.Keygen.runInputKg, hcmd, hstdin]) hq
  exact ⟨hrec_old, hrec_new, hoooAll', hsteady_new, hkyb_and_bk.1, hkyb_and_bk.2, b.deq_bob⟩

/-- Shared direct-`ExplainsKeygen` post-boot matching-session pre-key promote `recv` slot for
arbitrary `0 ≤ nA, nB ≤ 100` and arbitrary `ValidAddressPair ks.aliceAddr ks.bobAddr`. -/
theorem recv_prekey_prom_step_explained {Rel : Inputs → Option Outcome → Prop} {interp : ExternInterpretation}
    (hcontracts : DY.Libsignal.Composed.Refinement.Keygen.ExternContractsHoldKeygen interp)
    (hmatch : RealPrimsMatchKg interp) (hpost : PostBootCliCorrectFor Rel)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {kb : KeygenBoot Rel ks}
    {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes}
    {c : CliCallKg} {peer : Address} {body : HwBytes} {i : Inputs}
    {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    {stB : PqParty} {x : RecordExtras} {g_s : GhostState HwBytes} {q : PreKeyFields}
    (hstep : StepInvKg interp ks kb t evs accepted) (hvc : ValidCallKeygen ks kb.rawDirB t c)
    (hbob : c.party = ks.bob) (hcmd : c.cmd = .recv peer) (hstdin : c.stdin = wirePrekeyTag :: body)
    (hin : InputsForKg c (t.dirs c.party) i) (hrun : Rel i (some (.exited code out files)))
    (hB : PartyInvFor interp realPEParams ks accepted ks.bob stB (t.dirs ks.bob))
    (hsess : stB.session = some (x, g_s)) (hq : parsePreKey body = some q) (hmatch_q : PqFieldsMatch x g_s q) :
    StepInvKg interp ks kb (t.after ks c code out files)
      (evs ++ [.run (runEventOfKg c (some (code, out)))]) accepted ∨
    ∃ g ss vis, ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs ∧
      NextEventCollidesKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb (realOpaqueSem interp)
        g ss vis evs (runEventOfKg c (some (code, out))) := by
  rcases promote_model_dispatch interp hmatch hpost ks hwf kb hstep hvc hin hrun hbob ⟨peer, hcmd⟩
      hstdin hB hsess hq hmatch_q with hstep' | ⟨s, b⟩
  · exact Or.inl hstep'
  · cases b.code_zero
    have hbnd : FilesBoundedKg (t.dirs ks.bob) := hbob ▸ hvc.2.2.1
    have hcoins : c.coins.length = 32 := by
      have h1 := hvc.1
      rw [hcmd] at h1
      exact h1
    obtain ⟨hrec_old, hrec_new, hoooAll', hsteady_new, hkyb', hbobActiveBk', hdeq_bob⟩ :=
      promote_accept_steady_and_ooo hmatch hwf hstep hbob hcmd hstdin hB hsess hbnd hq hmatch_q b
    let ev := runEventOfKg c (some (0, out))
    have hwrap : Symbolic.Proofs.Keygen.SlotRecvW.SignalMsgWrapSpecKg interp ks evs ev q.message true := by
      refine Or.inr ⟨rfl, ?_, q, ?_, rfl, b.activeBk, b.ik_eq⟩
      · simp [ev, runEventOfKg, hbob]
      · simp only [ev, runEventOfKg, DY.Libsignal.Composed.Refinement.Keygen.runInputKg, hcmd, hstdin]
        exact (parsePreKey_props hq).2.2.2.2.2.2.2
    have hTryFrom : SignalMessage.tryFrom protoSignalCodec q.message = .ok q.inner := (parsePreKey_props hq).2.2.2.2.1
    have hrec_old_c : t.records ks ev.party = some (recordBytes (sessionToRecordRecPending (pqSession x g_s))) := by
      simpa [ev, runEventOfKg, hbob] using hrec_old
    rcases Symbolic.Proofs.Keygen.SlotRecvW.try_extend_signalMsg_witness_kg (peer := peer) (out := out)
        hmatch hcontracts.1 hstep
        (by simp [ev, runEventOfKg, hcmd]) (by simp [ev, runEventOfKg])
        (by simpa [ev, runEventOfKg] using hcoins)
        hwrap b.pqHonest hrec_old_c hTryFrom b.dec_whisper with hwit | hcol
    · left
      refine
        { dirInv := b.dirInv'
          oooAll := hoooAll'
          bobKyberNone := hkyb'
          bobActiveBk := hbobActiveBk'
          sendsFit := b.sendsFit'
          sentMatch := b.sentMatch'
          witness := hwit
          clean := fun g ss vis hE hnrc =>
            Symbolic.Proofs.Keygen.SlotRecvW.stepInvAtKg_of_signalMsg_decrypt_kg
              (stB_pre := stB) (peerId' := stB.peerId) (x := x) (g' := { g_s with session := s })
              hmatch hcontracts.1 hwf hstep hcmd hcoins hvc.2.2.2.1 b.not_noMatch
              (fun _ => hB) (fun _ => hdeq_bob) hwrap
              (hbob.symm ▸ hrec_old) (hbob.symm ▸ hrec_new)
              (fun p hp => b.rec_other p (hbob ▸ hp))
              hsteady_new rfl hTryFrom b.dec_whisper hE hnrc }
    · exact Or.inr hcol

end Symbolic.Proofs.Keygen.SlotRecvProm
