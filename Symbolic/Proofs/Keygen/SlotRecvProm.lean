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

/-! ## 1. Pure `parsePreKey`, `PqFieldsMatch`, `PreKeyNoMatchKg`, and `.preKey → .whisper` Bridges -/

/-- Field invariants extracted from `parsePreKey body = some q`. -/
theorem parsePreKey_props {body : HwBytes} {q : PreKeyFields}
    (hq : parsePreKey body = some q) :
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
        by_cases hcond :
            (((m.kyberPreKeyId.isSome && m.kyberCiphertext.isSome) ||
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
    (hstdin : c.stdin = wirePrekeyTag :: body)
    (hq : parsePreKey body = some q)
    (hrec : t.records ks ks.bob = some rec_in)
    (hrec_eq : rec_in = encodeRecordUnderExtras (fun _ => x) g_s)
    (hlen31 : rec_in.length < 2 ^ 31)
    (hmatch : PqFieldsMatch x g_s q) :
    EligibleForSessionPromotion rec_in c.stdin ∧ ¬ PreKeyNoMatchKg ks t c := by
  let sx := pqSession x g_s
  have henc := encodeRecordX_eq_encodeRecord_pqSession x g_s
  have hlt63 : (CryptoVerification.E2E.Record.encodeRecord ⟨some sx⟩).length < 2 ^ 63 := by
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
    (h : Mut.exec (RatchetState.consumeMessageKey F their chainKey counter msgType₁) st =
      (.ok mkg, st')) :
    Mut.exec (RatchetState.consumeMessageKey F their chainKey counter msgType₂) st =
      (.ok mkg, st') := by
  unfold RatchetState.consumeMessageKey at h ⊢
  by_cases hlt : counter < chainKey.index
  · simp only [hlt, ↓reduceIte] at h ⊢; exact h
  · simp only [hlt, ↓reduceIte, mut_exec_bind, mut_exec_get] at h ⊢
    by_cases hj : st.maxForwardJumps < (counter - chainKey.index).toNat
    · simp only [hj, ↓reduceIte, mut_exec_bind, mut_exec_throw] at h; cases h
    · simp only [hj, ↓reduceIte, mut_exec_bind, mut_exec_pure] at h ⊢; exact h

private theorem decrypt_ok_msgType_prom {PQ PQC : Type} (C : Crypto) (spqr : Spqr PQ PQC)
    (expected : Option HwBytes) (ciphertext : SignalMessage)
    (msgType₁ msgType₂ : MessageType) (coins : BitVec 256)
    (session session' : TripleRatchet PQ) (pt : HwBytes)
    (h : Mut.exec (TripleRatchet.decrypt C spqr expected ciphertext msgType₁ coins) session =
      (.ok pt, session')) :
    Mut.exec (TripleRatchet.decrypt C spqr expected ciphertext msgType₂ coins) session =
      (.ok pt, session') := by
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
    (h : SessionState.tryDecryptFromRecord C spqr expected ciphertext msgType₁ coins record =
      (.ok pt, updated)) :
    SessionState.tryDecryptFromRecord C spqr expected ciphertext msgType₂ coins record =
      (.ok pt, updated) := by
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
      have hst2 :
          Mut.exec (SessionState.tryDecryptWithState C spqr expected ciphertext msgType₂ coins)
            record = (.ok pt, updated) := by
        unfold SessionState.tryDecryptWithState at hst ⊢
        simp only [mut_exec_bind, mut_exec_liftE] at hst ⊢
        rcases hfrom : Mut.exec TripleRatchet.fromSessionState record with ⟨rf, session⟩
        rw [hfrom] at hst
        cases rf with
        | error _ => cases hst
        | ok tr =>
          dsimp only at hst ⊢
          rcases hdec : Mut.exec (TripleRatchet.decrypt C spqr expected ciphertext msgType₁ coins) tr
            with ⟨rd, tr'⟩
          rw [hdec] at hst
          cases rd with
          | error _ => cases hst
          | ok ptext' =>
            rw [decrypt_ok_msgType_prom C spqr expected ciphertext msgType₁ msgType₂ coins tr tr' ptext' hdec]
            exact hst
      rw [hst2]

/-! ## 2. `InputsFsValid` and `FsReadEquiv` Bridge from `InputsForKg` + `DirReadEquiv` -/

private def dirsFold_prom (dirs : List String) (a : Arm64.FsState) : Arm64.FsState :=
  dirs.foldl (fun fs d => (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d)).foldl
    (fun acc pref => acc.setEntry pref (some .dir)) fs) a

private def filesFold_prom (files : List (String × HwBytes)) (a : Arm64.FsState) : Arm64.FsState :=
  files.foldl (fun fs (p, bs) =>
    (((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) fs).setFile p (some (.file bs))) a

private theorem dirsFold_prom_cons (d : String) (ds : List String) (a : Arm64.FsState) :
    dirsFold_prom (d :: ds) a =
      dirsFold_prom ds ((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d)).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) a) := rfl

private theorem filesFold_prom_cons (p : String) (bs : HwBytes) (rest : List (String × HwBytes))
    (a : Arm64.FsState) :
    filesFold_prom ((p, bs) :: rest) a =
      filesFold_prom rest
        ((((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
          (fun acc pref => acc.setEntry pref (some .dir)) a).setFile p (some (.file bs))) := rfl

private theorem initFsState_cliProcessInputs_files_prom (i : Inputs) (p : String) :
    (initFsState (cliProcessInputs i)).files p =
      if (Arm64.normalizePath p).isEmpty then some .dir
      else (filesFold_prom i.files (dirsFold_prom i.dirs {})).entries (Arm64.normalizePath p) :=
  rfl

private theorem dropLast_map_prom {α β : Type} (f : α → β) :
    ∀ l : List α, (l.map f).dropLast = l.dropLast.map f
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
    simp only [List.map_cons, List.dropLast_cons_of_ne_nil (by simp : y :: rest ≠ [])]
    rw [List.dropLast_cons_of_ne_nil (by simp : (f y :: List.map f rest) ≠ [])]
    exact congrArg (f x :: ·) (dropLast_map_prom f (y :: rest))

private theorem nonEmptyPrefixes_dropLast_props : ∀ (p q : Arm64.FsPath),
    q ∈ (Arm64.FsPath.nonEmptyPrefixes p).dropLast → q ≠ [] ∧ q <+: p ∧ q.length < p.length
  | [], _, h => by simp [Arm64.FsPath.nonEmptyPrefixes] at h
  | [_], _, h => by simp [Arm64.FsPath.nonEmptyPrefixes] at h
  | s :: t :: rest, q, h => by
    have hmap_ne : ((Arm64.FsPath.nonEmptyPrefixes (t :: rest)).map (s :: ·)) ≠ [] := by
      simp [Arm64.FsPath.nonEmptyPrefixes]
    unfold Arm64.FsPath.nonEmptyPrefixes at h
    rw [List.dropLast_cons_of_ne_nil hmap_ne, dropLast_map_prom] at h
    simp only [List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨q', hq', rfl⟩
    · exact ⟨by simp, ⟨t :: rest, rfl⟩, by simp⟩
    · obtain ⟨_, hpre, hlt⟩ := nonEmptyPrefixes_dropLast_props (t :: rest) q' hq'
      rcases hpre with ⟨suf, hsuf⟩
      exact ⟨by simp, ⟨suf, by simp [← hsuf]⟩, by simp only [List.length_cons] at hlt ⊢; omega⟩

private theorem mem_nonEmptyPrefixes_dropLast_of_prefix : ∀ (p q : Arm64.FsPath),
    q ≠ [] → q <+: p → q.length < p.length →
    q ∈ (Arm64.FsPath.nonEmptyPrefixes p).dropLast
  | [], _, _, _, hlt => by simp at hlt
  | [_], q, hq, _, hlt => by
    rcases q with _ | ⟨_, _⟩
    · exact absurd rfl hq
    · simp at hlt
  | s :: t :: rest, q, hq, hpre, hlt => by
    have hmap_ne : ((Arm64.FsPath.nonEmptyPrefixes (t :: rest)).map (s :: ·)) ≠ [] := by
      simp [Arm64.FsPath.nonEmptyPrefixes]
    unfold Arm64.FsPath.nonEmptyPrefixes
    rw [List.dropLast_cons_of_ne_nil hmap_ne, dropLast_map_prom]
    simp only [List.mem_cons, List.mem_map]
    rcases q with _ | ⟨x, xs⟩
    · exact absurd rfl hq
    · rcases hpre with ⟨suf, hsuf⟩
      simp only [List.cons_append, List.cons.injEq] at hsuf
      rcases hsuf with ⟨rfl, hsuf'⟩
      cases xs with
      | nil => exact Or.inl rfl
      | cons y ys =>
        refine Or.inr ⟨y :: ys, mem_nonEmptyPrefixes_dropLast_of_prefix (t :: rest) (y :: ys)
          (by simp) ⟨suf, hsuf'⟩ (by simp at hlt ⊢; omega), rfl⟩

private theorem setEntry_dir_foldl_eq (ps : List Arm64.FsPath) (a : Arm64.FsState) (q : Arm64.FsPath) :
    (ps.foldl (fun acc pref => acc.setEntry pref (some .dir)) a).entries q =
      if q ∈ ps then some .dir else a.entries q := by
  induction ps generalizing a with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih]
    by_cases hmem : q ∈ ps
    · simp [hmem]
    · simp only [hmem, ↓reduceIte, List.mem_cons, or_false, Arm64.FsState.setEntry]
      by_cases hqp : q = p
      · subst hqp; simp
      · simp [hqp]

private theorem filesFold_prom_step_entries (p : String) (bs : HwBytes) (a : Arm64.FsState)
    (q : Arm64.FsPath) :
    ((((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) a).setFile p (some (.file bs))).entries q =
      if q = Arm64.normalizePath p then some (.file bs)
      else if q ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast then some .dir
      else a.entries q := by
  change (if q == Arm64.normalizePath p then some (.file bs)
    else (((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) a).entries q) = _
  rw [setEntry_dir_foldl_eq]
  by_cases hq : q = Arm64.normalizePath p
  · simp [hq]
  · simp [hq]

private theorem empty_fs_entries_ne_nil (q : Arm64.FsPath) (hq : q ≠ []) :
    ({} : Arm64.FsState).entries q = none := by
  show (if q.isEmpty then some (Arm64.FsEntry.dir) else none) = none
  have : q.isEmpty = false := List.isEmpty_eq_false_iff.mpr hq
  simp [this]

private theorem filesFold_prom_entries_vs_empty (files : List (String × HwBytes)) (q : Arm64.FsPath)
    (hq : q ≠ []) :
    ∀ a : Arm64.FsState,
      (filesFold_prom files a).entries q =
        match (filesFold_prom files {}).entries q with
        | some e => some e
        | none => a.entries q := by
  induction files with
  | nil =>
    intro a
    simp only [filesFold_prom, List.foldl_nil, empty_fs_entries_ne_nil q hq]
  | cons kv rest ih =>
    rcases kv with ⟨p, bs⟩
    intro a
    rw [filesFold_prom_cons, filesFold_prom_cons]
    have ih1 := ih ((((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) a).setFile p (some (.file bs)))
    have ih0 := ih ((((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
      (fun acc pref => acc.setEntry pref (some .dir)) ({} : Arm64.FsState)).setFile p (some (.file bs)))
    rw [ih1, ih0]
    cases hrest : (filesFold_prom rest {}).entries q with
    | some e => rfl
    | none =>
      rw [filesFold_prom_step_entries, filesFold_prom_step_entries, empty_fs_entries_ne_nil q hq]
      split_ifs <;> rfl

private theorem filesFold_prom_dir_exists_strict_ext (files : List (String × HwBytes))
    {q : Arm64.FsPath} (hq : q ≠ [])
    (hdir : (filesFold_prom files {}).entries q = some .dir) :
    ∃ f ∈ files, q <+: Arm64.normalizePath f.1 ∧ q.length < (Arm64.normalizePath f.1).length := by
  have hgen : ∀ (l : List (String × HwBytes)) (a : Arm64.FsState),
      a.entries q ≠ some .dir →
      (filesFold_prom l a).entries q = some .dir →
      ∃ f ∈ l, q <+: Arm64.normalizePath f.1 ∧ q.length < (Arm64.normalizePath f.1).length := by
    intro l
    induction l with
    | nil =>
      intro a ha h
      exact absurd h ha
    | cons kv rest ih =>
      rcases kv with ⟨p, bs⟩
      intro a ha h
      rw [filesFold_prom_cons] at h
      let step := (((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) a).setFile p (some (.file bs))
      by_cases hstep : step.entries q = some .dir
      · rw [filesFold_prom_step_entries] at hstep
        split_ifs at hstep with h1 h2
        · cases hstep
        · obtain ⟨_, hpre, hlt⟩ := nonEmptyPrefixes_dropLast_props (Arm64.normalizePath p) q h2
          exact ⟨(p, bs), List.mem_cons_self .., hpre, hlt⟩
        · exact absurd hstep ha
      · obtain ⟨f, hf, hpre, hlt⟩ := ih step hstep h
        exact ⟨f, List.mem_cons_of_mem _ hf, hpre, hlt⟩
  exact hgen files {} (by rw [empty_fs_entries_ne_nil q hq]; simp) hdir

private theorem filesFold_prom_maximal_is_file (files : List (String × HwBytes))
    {q : Arm64.FsPath}
    (hmem : ∃ f ∈ files, Arm64.normalizePath f.1 = q)
    (hnoext : ∀ g ∈ files, q ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast) :
    ∃ bs, (filesFold_prom files {}).entries q = some (.file bs) := by
  have hgen : ∀ (l : List (String × HwBytes)) (a : Arm64.FsState),
      ((∃ bs, a.entries q = some (.file bs)) ∨ ∃ f ∈ l, Arm64.normalizePath f.1 = q) →
      (∀ g ∈ l, q ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast) →
      ∃ bs, (filesFold_prom l a).entries q = some (.file bs) := by
    intro l
    induction l with
    | nil =>
      intro a ha _
      rcases ha with h | ⟨f, hf, _⟩
      · exact h
      · cases hf
    | cons kv rest ih =>
      rcases kv with ⟨p, bs⟩
      intro a ha hno
      rw [filesFold_prom_cons]
      have hnp : q ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast :=
        hno (p, bs) (List.mem_cons_self ..)
      have hno_rest : ∀ g ∈ rest,
          q ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast :=
        fun g hg => hno g (List.mem_cons_of_mem _ hg)
      let step := (((Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath p)).dropLast).foldl
        (fun acc pref => acc.setEntry pref (some .dir)) a).setFile p (some (.file bs))
      have hstep_e : step.entries q =
          if q = Arm64.normalizePath p then some (.file bs) else a.entries q := by
        rw [filesFold_prom_step_entries]
        simp [hnp]
      by_cases hqp : q = Arm64.normalizePath p
      · exact ih step (Or.inl ⟨bs, by rw [hstep_e]; simp [hqp]⟩) hno_rest
      · apply ih step _ hno_rest
        rcases ha with ⟨bs0, hbs0⟩ | ⟨f, hf, hfq⟩
        · exact Or.inl ⟨bs0, by rw [hstep_e]; simp [hqp, hbs0]⟩
        · rcases List.mem_cons.mp hf with rfl | hf'
          · exact absurd hfq.symm hqp
          · exact Or.inr ⟨f, hf', hfq⟩
  exact hgen files {} (Or.inr hmem) hnoext

private theorem exists_filesOf_below_of_entries_dir {files : List (String × HwBytes)}
    (hvis : FilesVisibleKg files) {q : Arm64.FsPath} (hq : q ≠ [])
    (hdir : (filesFold_prom files {}).entries q = some .dir) :
    ∃ p' bs, q <+: Arm64.normalizePath p' ∧ q.length < (Arm64.normalizePath p').length ∧
      filesOf files p' = some bs := by
  obtain ⟨f0, hf0, hpre0, hlt0⟩ := filesFold_prom_dir_exists_strict_ext files hq hdir
  have hmax : ∀ (S : List (String × HwBytes)),
      (∃ f ∈ S, q <+: Arm64.normalizePath f.1 ∧ q.length < (Arm64.normalizePath f.1).length) →
      ∃ fm ∈ S, q <+: Arm64.normalizePath fm.1 ∧ q.length < (Arm64.normalizePath fm.1).length ∧
        ∀ g ∈ S, q <+: Arm64.normalizePath g.1 →
          (Arm64.normalizePath g.1).length ≤ (Arm64.normalizePath fm.1).length := by
    intro S
    induction S with
    | nil => rintro ⟨_, h, _⟩; cases h
    | cons x xs ih =>
      intro hex
      by_cases hxs : ∃ f ∈ xs, q <+: Arm64.normalizePath f.1 ∧
          q.length < (Arm64.normalizePath f.1).length
      · obtain ⟨fm, hfm_mem, hfm_pre, hfm_lt, hfm_max⟩ := ih hxs
        by_cases hx_ok : q <+: Arm64.normalizePath x.1 ∧
            (Arm64.normalizePath fm.1).length < (Arm64.normalizePath x.1).length
        · refine ⟨x, List.mem_cons_self .., hx_ok.1, by omega, fun g hg hgp => ?_⟩
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact Nat.le_refl _
          · exact Nat.le_trans (hfm_max g hg' hgp) (Nat.le_of_lt hx_ok.2)
        · refine ⟨fm, List.mem_cons_of_mem _ hfm_mem, hfm_pre, hfm_lt, fun g hg hgp => ?_⟩
          rcases List.mem_cons.mp hg with rfl | hg'
          · by_contra hgt
            exact hx_ok ⟨hgp, by omega⟩
          · exact hfm_max g hg' hgp
      · obtain ⟨f, hf, hpre, hlt⟩ := hex
        rcases List.mem_cons.mp hf with rfl | hf'
        · refine ⟨f, List.mem_cons_self .., hpre, hlt, fun g hg hgp => ?_⟩
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact Nat.le_refl _
          · by_cases hltg : q.length < (Arm64.normalizePath g.1).length
            · exact absurd ⟨g, hg', hgp, hltg⟩ hxs
            · omega
        · exact absurd ⟨f, hf', hpre, hlt⟩ hxs
  obtain ⟨fm, hfm_mem, hfm_pre, hfm_lt, hfm_max⟩ := hmax files ⟨f0, hf0, hpre0, hlt0⟩
  have hnoext : ∀ g ∈ files,
      Arm64.normalizePath fm.1 ∉ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath g.1)).dropLast := by
    intro g hg hdrop
    obtain ⟨_, hpg, hltg⟩ := nonEmptyPrefixes_dropLast_props (Arm64.normalizePath g.1) _ hdrop
    have hqg : q <+: Arm64.normalizePath g.1 := List.IsPrefix.trans hfm_pre hpg
    have hle := hfm_max g hg hqg
    omega
  obtain ⟨bs, hbs⟩ := filesFold_prom_maximal_is_file files ⟨fm, hfm_mem, rfl⟩ hnoext
  have hfm_vis := hvis fm hfm_mem
  refine ⟨fm.1, bs, hfm_pre, hfm_lt, ?_⟩
  unfold filesOf CryptoVerification.SignalSession.fsView
  simp only [hfm_vis.2.1, ↓reduceIte, Arm64.FsState.files, Arm64.FsState.getEntry]
  have hne : (Arm64.normalizePath fm.1).isEmpty = false := List.isEmpty_eq_false_iff.mpr hfm_vis.1
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  change (match (filesFold_prom files {}).entries (Arm64.normalizePath fm.1) with
    | some (.file bs) => some bs | _ => none) = some bs
  rw [hbs]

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

private theorem dirsFold_partyDirs_entries (q : Arm64.FsPath) :
    (dirsFold_prom partyDirs {}).entries q =
      if q = [] ∨ q ∈ partyDirs.map Arm64.normalizePath then some .dir else none := by
  have hp : ∀ d ∈ partyDirs,
      ∀ pref ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d),
        pref ∈ partyDirs.map Arm64.normalizePath := by decide
  have hmem_self : ∀ d ∈ partyDirs,
      Arm64.normalizePath d ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d) := by decide
  have hfold : ∀ (ds : List String) (a : Arm64.FsState),
      (dirsFold_prom ds a).entries q =
        if ∃ d ∈ ds, q ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d) then some .dir
        else a.entries q := by
    intro ds
    induction ds with
    | nil => intro a; simp [dirsFold_prom]
    | cons d ds ih =>
      intro a
      rw [dirsFold_prom_cons, ih, setEntry_dir_foldl_eq]
      by_cases h1 : ∃ d' ∈ ds, q ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d')
      · simp [h1]
      · by_cases h0 : q ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d)
        · simp [h1, h0]
        · simp [h1, h0]
  rw [hfold]
  have hiff : (∃ d ∈ partyDirs, q ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d)) ↔
      q ∈ partyDirs.map Arm64.normalizePath := by
    constructor
    · rintro ⟨d, hd, hq'⟩; exact hp d hd q hq'
    · intro hq'
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hq'
      exact ⟨d, hd, hmem_self d hd⟩
  by_cases hm : q ∈ partyDirs.map Arm64.normalizePath
  · simp only [hiff.mpr hm, hm, or_true, ↓reduceIte]
  · have hnm : ¬ ∃ d ∈ partyDirs, q ∈ Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath d) :=
      fun h => hm (hiff.mp h)
    simp only [hnm, hm, or_false, ↓reduceIte]
    show (if q.isEmpty then some (Arm64.FsEntry.dir) else none) =
      if q = [] then some (Arm64.FsEntry.dir) else none
    cases q with
    | nil => rfl
    | cons _ _ => rfl

private theorem topFileDirs_ne_bundle_in_partyDirs {d : String} (hd : d ∈ topFileDirs)
    (hnb : d ≠ "bundle") :
    [d] ∈ partyDirs.map Arm64.normalizePath := by
  have : d = "identities" ∨ d = "sessions" ∨ d = "signed-pre-keys" ∨ d = "one-time-pre-keys" ∨
      d = "one-time-kyber-pre-keys" ∨ d = "last-resort-kyber-pre-keys" := by
    simp only [topFileDirs, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · exact absurd rfl hnb
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem filesFold_prom_ref_entries_not_dir_outside_partyDirs
    {refFiles : List (String × HwBytes)} (hreg : RegularFileList refFiles)
    (hnob : ∀ f ∈ refFiles, ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
      pref ≠ ["bundle"])
    {q : Arm64.FsPath} (hq : q ≠ []) (hnd : q ∉ partyDirs.map Arm64.normalizePath) :
    (filesFold_prom refFiles {}).entries q ≠ some .dir := by
  intro hdir
  obtain ⟨f, hf, hpre, hlt⟩ := filesFold_prom_dir_exists_strict_ext refFiles hq hdir
  have hmem_dl : q ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast :=
    mem_nonEmptyPrefixes_dropLast_of_prefix (Arm64.normalizePath f.1) q hq hpre hlt
  obtain ⟨d, hd, rfl⟩ := (hreg f hf).2.2.2 q hmem_dl
  have hnb : d ≠ "bundle" := fun heq => hnob f hf [d] hmem_dl (by rw [heq])
  exact hnd (topFileDirs_ne_bundle_in_partyDirs hd hnb)

private theorem isBaseKeysPath_normalize_eq {p : String} (h : isBaseKeysPath p) :
    ∃ id : BitVec 32, Arm64.normalizePath p =
      ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
  rcases h with ⟨id, heq⟩
  refine ⟨id, heq.trans ?_⟩
  unfold baseKeysFile
  exact normalizePath_dir_nat_suf
    (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") id.toNat
    (by decide) (by decide) (by decide) (by decide)

private theorem filesOf_eq_fileOfEntry_filesFold (files : List (String × HwBytes)) (p : String)
    (hnstd : Arm64.normalizePath p ∉ stdioPaths.map Arm64.normalizePath)
    (hne : Arm64.normalizePath p ≠ []) :
    filesOf files p =
      match (filesFold_prom files {}).entries (Arm64.normalizePath p) with
      | some (.file bs) => some bs
      | _ => none := by
  unfold filesOf CryptoVerification.SignalSession.fsView
  simp only [hnstd, ↓reduceIte, Arm64.FsState.files, Arm64.FsState.getEntry]
  have hne' : (Arm64.normalizePath p).isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  simp only [hne', Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem filesFold_prom_not_file_of_forall_ne (l : List (String × HwBytes)) (q : Arm64.FsPath)
    (hne_l : ∀ f ∈ l, Arm64.normalizePath f.1 ≠ q) :
    ∀ bs, (filesFold_prom l {}).entries q ≠ some (.file bs) := by
  have hgen : ∀ l : List (String × HwBytes), (∀ f ∈ l, Arm64.normalizePath f.1 ≠ q) →
      ∀ a : Arm64.FsState, (∀ bs0, a.entries q ≠ some (.file bs0)) →
        ∀ bs1, (filesFold_prom l a).entries q ≠ some (.file bs1) := by
    intro l
    induction l with
    | nil => intro _ a ha bs1; exact ha bs1
    | cons kv rest ih =>
      intro hne' a ha
      apply ih (fun x hx => hne' x (List.mem_cons_of_mem _ hx))
      intro bs0
      rw [filesFold_prom_step_entries]
      have hne_kv : q ≠ Arm64.normalizePath kv.1 := (hne' kv (List.mem_cons_self ..)).symm
      simp only [hne_kv, ↓reduceIte]
      split_ifs
      · intro hc; cases hc
      · exact ha bs0
  refine hgen l hne_l {} fun bs0 => ?_
  show (if q.isEmpty then some (Arm64.FsEntry.dir) else none) ≠ some (Arm64.FsEntry.file bs0)
  split <;> simp

private theorem fsReadEquiv_of_dirReadEquiv_partyDirs {ref i : Inputs}
    (href_dirs : ref.dirs = partyDirs) (hi_dirs : i.dirs = partyDirs)
    (hreg : RegularFileList ref.files)
    (hnob : ∀ f ∈ ref.files, ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
      pref ≠ ["bundle"])
    (hvis : FilesVisibleKg i.files)
    (hdeq : DirReadEquiv (filesOf ref.files) (filesOf i.files)) :
    FsReadEquiv (initFsState (cliProcessInputs ref)) (initFsState (cliProcessInputs i)) := by
  have hno_extra_dir_i : ∀ q : Arm64.FsPath, q ≠ [] →
      q ∉ partyDirs.map Arm64.normalizePath →
      q.head? ≠ some "public" →
      (filesFold_prom i.files {}).entries q ≠ some .dir := by
    intro q hq hnd hnpub hdir
    obtain ⟨p', bs', hpre', hlt', hfo_i⟩ := exists_filesOf_below_of_entries_dir hvis hq hdir
    have hnpub' : isPublicPath p' = false := by
      unfold isPublicPath
      rcases q with _ | ⟨q0, qs⟩
      · exact absurd rfl hq
      · rcases hpre' with ⟨suf, hsuf⟩
        rw [← hsuf]
        have hq0 : q0 ≠ "public" := fun h => hnpub (by simp [h])
        simp [hq0]
    have hnbk' : ¬ isBaseKeysPath p' := by
      intro hbk
      obtain ⟨id, hnp⟩ := isBaseKeysPath_normalize_eq hbk
      rw [hnp] at hpre' hlt'
      rcases q with _ | ⟨q0, qs⟩
      · exact absurd rfl hq
      · rcases qs with _ | ⟨q1, qs'⟩
        · rcases hpre' with ⟨suf, hsuf⟩
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsuf
          have hq0 : q0 = "last-resort-kyber-pre-keys" := hsuf.1
          subst hq0
          exact hnd (by decide)
        · simp at hlt'
    have hfo_ref : filesOf ref.files p' = some bs' := by
      rw [hdeq.1 p' hnpub' hnbk']; exact hfo_i
    obtain ⟨f, hf, hfp, _⟩ := mem_of_filesOf_eq_some hreg hfo_ref
    have hq_dl : q ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast := by
      rw [hfp]
      exact mem_nonEmptyPrefixes_dropLast_of_prefix (Arm64.normalizePath p') q hq hpre' hlt'
    obtain ⟨d, hd, rfl⟩ := (hreg f hf).2.2.2 q hq_dl
    have hnb : d ≠ "bundle" := fun heq => hnob f hf [d] hq_dl (by rw [heq])
    exact hnd (topFileDirs_ne_bundle_in_partyDirs hd hnb)
  constructor
  · intro p hnpub hnbk
    rw [initFsState_cliProcessInputs_files_prom, initFsState_cliProcessInputs_files_prom,
        href_dirs, hi_dirs]
    by_cases hemp : (Arm64.normalizePath p).isEmpty = true
    · simp [hemp]
    · have hne : Arm64.normalizePath p ≠ [] := fun h => hemp (by simp [h])
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rw [filesFold_prom_entries_vs_empty ref.files (Arm64.normalizePath p) hne,
          filesFold_prom_entries_vs_empty i.files (Arm64.normalizePath p) hne]
      have hnpub_hd : (Arm64.normalizePath p).head? ≠ some "public" := by
        unfold isPublicPath at hnpub
        cases hnp : Arm64.normalizePath p with
        | nil => simp
        | cons x xs =>
          rw [hnp] at hnpub
          simp only [List.head?_cons]
          intro hx; injection hx with hx'; subst hx'; simp at hnpub
      by_cases hstd : Arm64.normalizePath p ∈ stdioPaths.map Arm64.normalizePath
      · have hnotdir_party : Arm64.normalizePath p ∉ partyDirs.map Arm64.normalizePath := by
          intro hpd
          have : ∀ q ∈ stdioPaths.map Arm64.normalizePath, q ∉ partyDirs.map Arm64.normalizePath := by
            decide
          exact this _ hstd hpd
        have hnone_ref : (filesFold_prom ref.files {}).entries (Arm64.normalizePath p) = none := by
          cases h : (filesFold_prom ref.files {}).entries (Arm64.normalizePath p) with
          | none => rfl
          | some e =>
            cases e with
            | dir =>
              exact absurd h (filesFold_prom_ref_entries_not_dir_outside_partyDirs hreg hnob hne hnotdir_party)
            | file bs =>
              exact absurd h (filesFold_prom_not_file_of_forall_ne ref.files _
                (fun f hf he => (hreg f hf).2.1 (he ▸ hstd)) bs)
        have hnone_i : (filesFold_prom i.files {}).entries (Arm64.normalizePath p) = none := by
          cases h : (filesFold_prom i.files {}).entries (Arm64.normalizePath p) with
          | none => rfl
          | some e =>
            cases e with
            | dir => exact absurd h (hno_extra_dir_i _ hne hnotdir_party hnpub_hd)
            | file bs =>
              exact absurd h (filesFold_prom_not_file_of_forall_ne i.files _
                (fun f hf he => (hvis f hf).2.1 (he ▸ hstd)) bs)
        rw [hnone_ref, hnone_i]
      · have hfo_eq : filesOf ref.files p = filesOf i.files p := hdeq.1 p hnpub hnbk
        rw [filesOf_eq_fileOfEntry_filesFold ref.files p hstd hne,
            filesOf_eq_fileOfEntry_filesFold i.files p hstd hne] at hfo_eq
        cases href_e : (filesFold_prom ref.files {}).entries (Arm64.normalizePath p) with
        | some e1 =>
          cases e1 with
          | file bs1 =>
            rw [href_e] at hfo_eq
            cases hi_e : (filesFold_prom i.files {}).entries (Arm64.normalizePath p) with
            | none => rw [hi_e] at hfo_eq; cases hfo_eq
            | some e2 =>
              cases e2 with
              | dir => rw [hi_e] at hfo_eq; cases hfo_eq
              | file bs2 =>
                rw [hi_e] at hfo_eq; injection hfo_eq with hbs; subst hbs; rfl
          | dir =>
            rw [href_e] at hfo_eq
            have hpd : Arm64.normalizePath p ∈ partyDirs.map Arm64.normalizePath := by
              by_contra hnd
              exact filesFold_prom_ref_entries_not_dir_outside_partyDirs hreg hnob hne hnd href_e
            cases hi_e : (filesFold_prom i.files {}).entries (Arm64.normalizePath p) with
            | none =>
              rw [dirsFold_partyDirs_entries]
              simp [hpd]
            | some e2 =>
              cases e2 with
              | dir => rfl
              | file bs2 => rw [hi_e] at hfo_eq; cases hfo_eq
        | none =>
          rw [href_e] at hfo_eq
          cases hi_e : (filesFold_prom i.files {}).entries (Arm64.normalizePath p) with
          | none => rfl
          | some e2 =>
            cases e2 with
            | file bs2 => rw [hi_e] at hfo_eq; cases hfo_eq
            | dir =>
              have hpd : Arm64.normalizePath p ∈ partyDirs.map Arm64.normalizePath := by
                by_contra hnd
                exact hno_extra_dir_i _ hne hnd hnpub_hd hi_e
              rw [dirsFold_partyDirs_entries]
              simp [hpd]
  · intro id
    have hbk_norm : Arm64.normalizePath (baseKeysFile id) =
        ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
      unfold baseKeysFile
      exact normalizePath_dir_nat_suf
        (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") id.toNat
        (by decide) (by decide) (by decide) (by decide)
    have hne : Arm64.normalizePath (baseKeysFile id) ≠ [] := by rw [hbk_norm]; simp
    have hnd : Arm64.normalizePath (baseKeysFile id) ∉ partyDirs.map Arm64.normalizePath := by
      rw [hbk_norm]
      intro hm
      have : ∀ q ∈ partyDirs.map Arm64.normalizePath,
          q.length = 1 ∨ q.head? = some "public" := by decide
      rcases this _ hm with h1 | h2
      · simp at h1
      · simp at h2
    have hnpub_hd : (Arm64.normalizePath (baseKeysFile id)).head? ≠ some "public" := by
      rw [hbk_norm]; simp
    have hstd : Arm64.normalizePath (baseKeysFile id) ∉ stdioPaths.map Arm64.normalizePath := by
      rw [hbk_norm]
      intro hm
      have : ∀ q ∈ stdioPaths.map Arm64.normalizePath, q.length = 1 := by decide
      have h1 := this _ hm
      simp at h1
    rw [initFsState_cliProcessInputs_files_prom, initFsState_cliProcessInputs_files_prom,
        href_dirs, hi_dirs]
    have hemp : (Arm64.normalizePath (baseKeysFile id)).isEmpty = false :=
      List.isEmpty_eq_false_iff.mpr hne
    simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [filesFold_prom_entries_vs_empty ref.files _ hne,
        filesFold_prom_entries_vs_empty i.files _ hne,
        dirsFold_partyDirs_entries]
    simp only [hne, hnd, or_self, ↓reduceIte]
    have hget := hdeq.2 id
    rw [filesOf_eq_fileOfEntry_filesFold ref.files _ hstd hne,
        filesOf_eq_fileOfEntry_filesFold i.files _ hstd hne] at hget
    cases href_e : (filesFold_prom ref.files {}).entries (Arm64.normalizePath (baseKeysFile id)) with
    | none =>
      rw [href_e] at hget
      cases hi_e : (filesFold_prom i.files {}).entries (Arm64.normalizePath (baseKeysFile id)) with
      | none => exact Or.inl rfl
      | some e2 =>
        cases e2 with
        | dir => exact absurd hi_e (hno_extra_dir_i _ hne hnd hnpub_hd)
        | file bs2 =>
          rw [hi_e] at hget; dsimp only [Option.getD] at hget
          exact Or.inr ⟨Or.inl rfl, Or.inr (by rw [← hget])⟩
    | some e1 =>
      cases e1 with
      | dir =>
        exact absurd href_e (filesFold_prom_ref_entries_not_dir_outside_partyDirs hreg hnob hne hnd)
      | file bs1 =>
        rw [href_e] at hget
        cases hi_e : (filesFold_prom i.files {}).entries (Arm64.normalizePath (baseKeysFile id)) with
        | none =>
          rw [hi_e] at hget; dsimp only [Option.getD] at hget
          exact Or.inr ⟨Or.inr (by rw [hget]), Or.inl rfl⟩
        | some e2 =>
          cases e2 with
          | dir => exact absurd hi_e (hno_extra_dir_i _ hne hnd hnpub_hd)
          | file bs2 =>
            rw [hi_e] at hget; dsimp only [Option.getD] at hget
            exact Or.inl (by rw [hget])

/-! ## 3. `sessionBaseKeys` Transfer Across `sessionInfo`-Preserving Trace Extensions -/

private theorem at?_some_of_le_prom {E : Type} [ExecTraceTypes.Has E] {t T : ExecTrace}
    (hle : t ≤ T) {j : Nat} {x : E} (h : (t.at? j : Option E) = some x) :
    (T.at? j : Option E) = some x := by
  have h' := Trace.at?_le (EntryT := E) t T j hle
  rwa [h] at h'

/-- Any `ek ∈ sessionBaseKeys t stateIdx` transfers to `sessionBaseKeys t' stateIdx'` whenever
`t ≤ t'` and `stateIdx'` stores a `TRState` for the same participant with identical `sessionInfo`. -/
theorem mem_sessionBaseKeys_of_le_sessionInfo_eq {t t' : ExecTrace} (hle : t ≤ t')
    {p : Participant} {st st' : TRState} {stateIdx stateIdx' : Nat} {ek : DY.Bytes}
    (h1 : (t.at? stateIdx :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))) = some ⟨⟨p, st⟩⟩)
    (h2 : (t'.at? stateIdx' :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))) = some ⟨⟨p, st'⟩⟩)
    (hinfo : st'.sessionInfo p = st.sessionInfo p)
    (hek : ek ∈ sessionBaseKeys t stateIdx) :
    ek ∈ sessionBaseKeys t' stateIdx' := by
  unfold sessionBaseKeys DY.ExecTrace.getLocalStateAt at hek ⊢
  rw [h1] at hek
  rw [h2]
  simp only [Option.map_some] at hek ⊢
  rw [hinfo]
  obtain ⟨ev, hev_mem, hev_eq⟩ := List.mem_filterMap.mp hek
  refine List.mem_filterMap.mpr ⟨ev, ?_, hev_eq⟩
  unfold sessionHandshakeEvents at hev_mem ⊢
  obtain ⟨i, hi_mem, hi_eq⟩ := List.mem_filterMap.mp hev_mem
  have hi := List.mem_range.mp hi_mem
  refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr (Nat.lt_of_lt_of_le hi (Trace.length_le t t' hle)), ?_⟩
  rw [DY.Trace.getEventAt_eq_1] at hi_eq ⊢
  cases hc : (t.at? i : Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)) with
  | none => rw [hc] at hi_eq; cases hi_eq
  | some ce =>
    rw [hc] at hi_eq
    rw [at?_some_of_le_prom hle hc]
    dsimp only at hi_eq ⊢
    split at hi_eq
    · rename_i heqs
      simp only [heqs, ↓reduceIte]
      rw [DY.Trace.getEventAt_eq_1] at hi_eq ⊢
      cases hpq : (t.at? ce.1.2 : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
      | none => rw [hpq] at hi_eq; cases hi_eq
      | some pe =>
        rw [hpq] at hi_eq
        rw [at?_some_of_le_prom hle hpq]
        exact hi_eq
    · cases hi_eq

/-! ## 4. Address-Parametric `encodeDirFor` / `FsReadEquiv` / `scrubDir` / `ReachablePqxdhSessionFor` Bridges -/

private theorem regularFileList_encodeDirFor_and_no_bundle (W : PEParams) (aA aB : Address)
    (st : PqParty) (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other)) :
    RegularFileList (encodeDirFor W aA aB st) ∧
    ∀ f ∈ encodeDirFor W aA aB st,
      ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ≠ ["bundle"] := by
  have h1 : ∀ f ∈ encodeDirFor W aA aB st,
      (Arm64.normalizePath f.1 ≠ [] ∧
       Arm64.normalizePath f.1 ∉ stdioPaths.map Arm64.normalizePath ∧
       (∀ d ∈ topFileDirs, Arm64.normalizePath f.1 ≠ [d]) ∧
       (∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
         ∃ d ∈ topFileDirs, pref = [d])) ∧
      (∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ≠ ["bundle"]) := by
    intro f hf
    unfold encodeDirFor at hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_flatten, or_assoc] at hf
    rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
    · refine ⟨regularFile_root (by decide) (by decide) (by decide) (by decide) _
        (List.mem_singleton.mpr rfl), fun pref hp => by simp [addressFile, Arm64.normalizePath,
          Arm64.splitSlash, Arm64.splitSlash.go, Arm64.FsPath.nonEmptyPrefixes] at hp⟩
    · refine ⟨regularFile_root (by decide) (by decide) (by decide) (by decide) _
        (List.mem_singleton.mpr rfl), fun pref hp => by simp [identityKeyPairFile, Arm64.normalizePath,
          Arm64.splitSlash, Arm64.splitSlash.go, Arm64.FsPath.nonEmptyPrefixes] at hp⟩
    · refine ⟨regularFile_root (by decide) (by decide) (by decide) (by decide) _
        (List.mem_singleton.mpr rfl), fun pref hp => by simp [registrationIdFile, Arm64.normalizePath,
          Arm64.splitSlash, Arm64.splitSlash.go, Arm64.FsPath.nonEmptyPrefixes] at hp⟩
    · cases hp : st.peerId with
      | none => simp [hp] at h
      | some _ =>
        simp only [hp, List.mem_singleton] at h; subst h
        have hnp := normalizePath_identityFile_of_valid hpeer
        refine ⟨regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
        rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; subst hpr; decide
    · cases hs : st.session with
      | none => simp [hs] at h
      | some _ =>
        simp only [hs, List.mem_singleton] at h; subst h
        have hnp := normalizePath_sessionFile_of_valid hpeer
        refine ⟨regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
        rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; subst hpr; decide
    · rcases h with ⟨⟨i, _⟩, _, rfl⟩
      have hnp : Arm64.normalizePath (signedPreKeyFile i) = ["signed-pre-keys", toString i.toNat] := by
        simpa [signedPreKeyFile] using normalizePath_dir_nat_suf (d := "signed-pre-keys") (suf := "")
          i.toNat (by decide) (by decide) (by decide) (by decide)
      refine ⟨regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
      rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; subst hpr; decide
    · rcases h with ⟨⟨i, _⟩, _, rfl⟩
      have hnp : Arm64.normalizePath (oneTimePreKeyFile i) = ["one-time-pre-keys", toString i.toNat] := by
        simpa [oneTimePreKeyFile] using normalizePath_dir_nat_suf (d := "one-time-pre-keys") (suf := "")
          i.toNat (by decide) (by decide) (by decide) (by decide)
      refine ⟨regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
      rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; subst hpr; decide
    · rcases h with ⟨⟨i, _⟩, _, rfl⟩
      have hnp : Arm64.normalizePath (oneTimeKyberPreKeyFile i) =
          ["one-time-kyber-pre-keys", toString i.toNat] := by
        simpa [oneTimeKyberPreKeyFile] using normalizePath_dir_nat_suf
          (d := "one-time-kyber-pre-keys") (suf := "") i.toNat
          (by decide) (by decide) (by decide) (by decide)
      refine ⟨regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
      rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; subst hpr; decide
    · rcases h with ⟨l, ⟨⟨i, _, _⟩, _, rfl⟩, hl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · have hnp : Arm64.normalizePath (lastResortKyberPreKeyFile i) =
            ["last-resort-kyber-pre-keys", toString i.toNat] := by
          simpa [lastResortKyberPreKeyFile] using normalizePath_dir_nat_suf
            (d := "last-resort-kyber-pre-keys") (suf := "") i.toNat
            (by decide) (by decide) (by decide) (by decide)
        refine ⟨regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
        rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; subst hpr; decide
      · have hnp : Arm64.normalizePath (baseKeysFile i) =
            ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] := by
          simpa [baseKeysFile] using normalizePath_dir_nat_suf
            (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") i.toNat
            (by decide) (by decide) (by decide) (by decide)
        refine ⟨regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl), fun pref hpr => ?_⟩
        rw [hnp] at hpr; simp [Arm64.FsPath.nonEmptyPrefixes] at hpr; subst hpr; decide
  exact ⟨fun f hf => (h1 f hf).1, fun f hf => (h1 f hf).2⟩

private theorem regularFileList_coins_and_no_bundle (bs : HwBytes) :
    RegularFileList [(coinsFile, bs)] ∧
    ∀ f ∈ [(coinsFile, bs)],
      ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ≠ ["bundle"] := by
  refine ⟨regularFile_root (by decide) (by decide) (by decide) (by decide), ?_⟩
  intro f hf pref hp
  rw [List.mem_singleton.mp hf] at hp
  simp [coinsFile, Arm64.normalizePath, Arm64.splitSlash, Arm64.splitSlash.go,
    Arm64.FsPath.nonEmptyPrefixes] at hp

private theorem regularFileList_single_baseKeys (i : BitVec 32) (bs : HwBytes) :
    RegularFileList [(baseKeysFile i, bs)] := by
  have hnp : Arm64.normalizePath (baseKeysFile i) =
      ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] := by
    simpa [baseKeysFile] using normalizePath_dir_nat_suf
      (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") i.toNat
      (by decide) (by decide) (by decide) (by decide)
  exact regularFile_two hnp (by decide)

private theorem regularFileList_encodeDirForAddrs_prom (W : PEParams) (myAddr : Address)
    {peerAddr : Address} (hpeer : ValidCliAddress peerAddr) (st : PqParty) :
    RegularFileList (encodeDirForAddrs W myAddr peerAddr st) := by
  intro f hf
  unfold encodeDirForAddrs at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, or_assoc] at hf
  rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
  · exact regularFile_root (by decide) (by decide) (by decide) (by decide) _ (List.mem_singleton.mpr rfl)
  · exact regularFile_root (by decide) (by decide) (by decide) (by decide) _ (List.mem_singleton.mpr rfl)
  · exact regularFile_root (by decide) (by decide) (by decide) (by decide) _ (List.mem_singleton.mpr rfl)
  · cases hp : st.peerId with
    | none => simp [hp] at h
    | some _ =>
      simp only [hp, List.mem_singleton] at h; subst h
      exact regularFile_two (normalizePath_identityFile_of_valid hpeer) (by decide) _
        (List.mem_singleton.mpr rfl)
  · cases hs : st.session with
    | none => simp [hs] at h
    | some _ =>
      simp only [hs, List.mem_singleton] at h; subst h
      exact regularFile_two (normalizePath_sessionFile_of_valid hpeer) (by decide) _
        (List.mem_singleton.mpr rfl)
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (signedPreKeyFile i) = ["signed-pre-keys", toString i.toNat] := by
      simpa [signedPreKeyFile] using normalizePath_dir_nat_suf (d := "signed-pre-keys") (suf := "")
        i.toNat (by decide) (by decide) (by decide) (by decide)
    exact regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl)
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (oneTimePreKeyFile i) = ["one-time-pre-keys", toString i.toNat] := by
      simpa [oneTimePreKeyFile] using normalizePath_dir_nat_suf (d := "one-time-pre-keys") (suf := "")
        i.toNat (by decide) (by decide) (by decide) (by decide)
    exact regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl)
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (oneTimeKyberPreKeyFile i) =
        ["one-time-kyber-pre-keys", toString i.toNat] := by
      simpa [oneTimeKyberPreKeyFile] using normalizePath_dir_nat_suf
        (d := "one-time-kyber-pre-keys") (suf := "") i.toNat
        (by decide) (by decide) (by decide) (by decide)
    exact regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl)
  · rcases h with ⟨l, ⟨⟨i, _, seen⟩, _, rfl⟩, hl⟩
    rcases List.mem_cons.mp hl with rfl | hl'
    · have hnp : Arm64.normalizePath (lastResortKyberPreKeyFile i) =
          ["last-resort-kyber-pre-keys", toString i.toNat] := by
        simpa [lastResortKyberPreKeyFile] using normalizePath_dir_nat_suf
          (d := "last-resort-kyber-pre-keys") (suf := "") i.toNat
          (by decide) (by decide) (by decide) (by decide)
      exact regularFile_two hnp (by decide) _ (List.mem_singleton.mpr rfl)
    · split_ifs at hl'
      · cases hl'
      · rw [List.mem_singleton.mp hl']
        exact regularFileList_single_baseKeys i _ _ (List.mem_singleton.mpr rfl)

/-- For a single last-resort Kyber pre-key (`st.kyberLastResort = [(1#32, k, seen)]`),
`encodeDirFor W aA aB st` and `encodeDirForAddrs W myAddr peerAddr st` are `DirReadEquiv`. -/
theorem dirReadEquiv_encodeDirFor_encodeDirForAddrs_single_lr (W : PEParams) (aA aB : Address)
    (st : PqParty) (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other))
    {k : PqKyberKey} {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hklr : st.kyberLastResort = [(1#32, k, seen)]) :
    DirReadEquiv
      (filesOf (encodeDirFor W aA aB st))
      (filesOf (encodeDirForAddrs W (addrOfParty aA aB st.party)
        (addrOfParty aA aB st.party.other) st)) := by
  have hreg1 := (regularFileList_encodeDirFor_and_no_bundle W aA aB st hpeer).1
  have hreg2 := regularFileList_encodeDirForAddrs_prom W (addrOfParty aA aB st.party) hpeer st
  cases hseen : seen with
  | cons hd tl =>
    have heq : encodeDirFor W aA aB st =
        encodeDirForAddrs W (addrOfParty aA aB st.party) (addrOfParty aA aB st.party.other) st := by
      unfold encodeDirFor encodeDirForAddrs
      rw [hklr, hseen, cliTextBytes_eq_signalTextBytes]
      rfl
    rw [heq]
    exact ⟨fun _ _ _ => rfl, fun _ => rfl⟩
  | nil =>
    have heq : encodeDirFor W aA aB st =
        encodeDirForAddrs W (addrOfParty aA aB st.party) (addrOfParty aA aB st.party.other) st ++
          [(baseKeysFile 1#32, [])] := by
      unfold encodeDirFor encodeDirForAddrs
      rw [hklr, hseen, cliTextBytes_eq_signalTextBytes]
      simp [baseKeysBytes, List.append_assoc]
      rfl
    have hreg_bk := regularFileList_single_baseKeys 1#32 []
    rw [heq]
    constructor
    · intro p _ hnbk
      rw [filesOf_append_of_regular hreg2 hreg_bk p]
      have hnone : filesOf [(baseKeysFile 1#32, [])] p = none := by
        apply filesOf_eq_none_of_forall_ne hreg_bk
        intro f hf heq_p
        rw [List.mem_singleton.mp hf] at heq_p
        exact hnbk ⟨1#32, heq_p⟩
      rw [hnone, Option.none_or]
    · intro i
      rw [filesOf_append_of_regular hreg2 hreg_bk (baseKeysFile i)]
      have hnone2 : filesOf (encodeDirForAddrs W (addrOfParty aA aB st.party)
          (addrOfParty aA aB st.party.other) st) (baseKeysFile i) = none := by
        have hnp_i : Arm64.normalizePath (baseKeysFile i) =
            ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] := by
          simpa [baseKeysFile] using normalizePath_dir_nat_suf
            (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") i.toNat
            (by decide) (by decide) (by decide) (by decide)
        apply filesOf_eq_none_of_forall_ne hreg2
        intro f hf heq_p
        rw [hnp_i] at heq_p
        unfold encodeDirForAddrs at hf
        rw [hklr, hseen] at hf
        simp only [List.isEmpty_nil, ↓reduceIte, List.map_cons, List.map_nil, List.flatten_cons,
          List.flatten_nil, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, List.mem_map, or_assoc] at hf
        rcases hf with rfl | rfl | rfl | h | h | h | h | h | rfl
        · dsimp only at heq_p; rw [show Arm64.normalizePath addressFile = ["address"] by decide] at heq_p; simp at heq_p
        · dsimp only at heq_p; rw [show Arm64.normalizePath identityKeyPairFile = ["identity-key-pair"] by decide] at heq_p; simp at heq_p
        · dsimp only at heq_p; rw [show Arm64.normalizePath registrationIdFile = ["registration-id"] by decide] at heq_p; simp at heq_p
        · cases hp' : st.peerId with
          | none => simp [hp'] at h
          | some _ =>
            simp only [hp', List.mem_singleton] at h; subst h
            rw [normalizePath_identityFile_of_valid hpeer] at heq_p; simp at heq_p
        · cases hs : st.session with
          | none => simp [hs] at h
          | some _ =>
            simp only [hs, List.mem_singleton] at h; subst h
            rw [normalizePath_sessionFile_of_valid hpeer] at heq_p; simp at heq_p
        · rcases h with ⟨⟨j, _⟩, _, rfl⟩
          have hnp : Arm64.normalizePath (signedPreKeyFile j) = ["signed-pre-keys", toString j.toNat] := by
            simpa [signedPreKeyFile] using normalizePath_dir_nat_suf (d := "signed-pre-keys") (suf := "")
              j.toNat (by decide) (by decide) (by decide) (by decide)
          rw [hnp] at heq_p; simp at heq_p
        · rcases h with ⟨⟨j, _⟩, _, rfl⟩
          have hnp : Arm64.normalizePath (oneTimePreKeyFile j) = ["one-time-pre-keys", toString j.toNat] := by
            simpa [oneTimePreKeyFile] using normalizePath_dir_nat_suf (d := "one-time-pre-keys") (suf := "")
              j.toNat (by decide) (by decide) (by decide) (by decide)
          rw [hnp] at heq_p; simp at heq_p
        · rcases h with ⟨⟨j, _⟩, _, rfl⟩
          have hnp : Arm64.normalizePath (oneTimeKyberPreKeyFile j) =
              ["one-time-kyber-pre-keys", toString j.toNat] := by
            simpa [oneTimeKyberPreKeyFile] using normalizePath_dir_nat_suf
              (d := "one-time-kyber-pre-keys") (suf := "") j.toNat
              (by decide) (by decide) (by decide) (by decide)
          rw [hnp] at heq_p; simp at heq_p
        · have hne_lr := Symbolic.Swarm.CREF.Cli.baseKeysFile_norm_ne_lr 1#32 i
          rw [hnp_i] at hne_lr
          exact hne_lr heq_p.symm
      rw [hnone2]
      by_cases hi : Arm64.normalizePath (baseKeysFile i) = Arm64.normalizePath (baseKeysFile 1#32)
      · rw [filesOf_eq_optFold hreg_bk]
        simp [hi]
      · have hnone_bk : filesOf [(baseKeysFile 1#32, [])] (baseKeysFile i) = none := by
          apply filesOf_eq_none_of_forall_ne hreg_bk
          intro f hf heq_p
          rw [List.mem_singleton.mp hf] at heq_p
          exact hi heq_p
        rw [hnone_bk]; rfl

private theorem filesOf_encodeDirFor_coins_none (W : PEParams) (aA aB : Address) (st : PqParty)
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other))
    {p : String} (hp : samePath p coinsFile = true) :
    filesOf (encodeDirFor W aA aB st) p = none := by
  have hreg := (regularFileList_encodeDirFor_and_no_bundle W aA aB st hpeer).1
  have hpc : Arm64.normalizePath p = ["coins"] := by
    have := beq_iff_eq.mp hp
    exact this.trans (by decide)
  apply filesOf_eq_none_of_forall_ne hreg
  intro f hf heq
  rw [hpc] at heq
  unfold encodeDirFor at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, or_assoc] at hf
  rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
  · dsimp only at heq; exact absurd heq (by decide)
  · dsimp only at heq; exact absurd heq (by decide)
  · dsimp only at heq; exact absurd heq (by decide)
  · cases hp' : st.peerId with
    | none => simp [hp'] at h
    | some _ =>
      simp only [hp', List.mem_singleton] at h; subst h
      rw [normalizePath_identityFile_of_valid hpeer] at heq; simp at heq
  · cases hs : st.session with
    | none => simp [hs] at h
    | some _ =>
      simp only [hs, List.mem_singleton] at h; subst h
      rw [normalizePath_sessionFile_of_valid hpeer] at heq; simp at heq
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (signedPreKeyFile i) = ["signed-pre-keys", toString i.toNat] := by
      simpa [signedPreKeyFile] using normalizePath_dir_nat_suf (d := "signed-pre-keys") (suf := "")
        i.toNat (by decide) (by decide) (by decide) (by decide)
    rw [hnp] at heq; simp at heq
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (oneTimePreKeyFile i) = ["one-time-pre-keys", toString i.toNat] := by
      simpa [oneTimePreKeyFile] using normalizePath_dir_nat_suf (d := "one-time-pre-keys") (suf := "")
        i.toNat (by decide) (by decide) (by decide) (by decide)
    rw [hnp] at heq; simp at heq
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (oneTimeKyberPreKeyFile i) =
        ["one-time-kyber-pre-keys", toString i.toNat] := by
      simpa [oneTimeKyberPreKeyFile] using normalizePath_dir_nat_suf
        (d := "one-time-kyber-pre-keys") (suf := "") i.toNat
        (by decide) (by decide) (by decide) (by decide)
    rw [hnp] at heq; simp at heq
  · rcases h with ⟨l, ⟨⟨i, _, _⟩, _, rfl⟩, hl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · have hnp : Arm64.normalizePath (lastResortKyberPreKeyFile i) =
          ["last-resort-kyber-pre-keys", toString i.toNat] := by
        simpa [lastResortKyberPreKeyFile] using normalizePath_dir_nat_suf
          (d := "last-resort-kyber-pre-keys") (suf := "") i.toNat
          (by decide) (by decide) (by decide) (by decide)
      rw [hnp] at heq; simp at heq
    · have hnp : Arm64.normalizePath (baseKeysFile i) =
          ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] := by
        simpa [baseKeysFile] using normalizePath_dir_nat_suf
          (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") i.toNat
          (by decide) (by decide) (by decide) (by decide)
      rw [hnp] at heq; simp at heq

private theorem filesOf_encodeDirFor_bundle_none (W : PEParams) (aA aB : Address) (st : PqParty)
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other))
    {p : String} (hp : (Arm64.normalizePath p).head? = some bundleDir) :
    filesOf (encodeDirFor W aA aB st) p = none := by
  have hreg := (regularFileList_encodeDirFor_and_no_bundle W aA aB st hpeer).1
  apply filesOf_eq_none_of_forall_ne hreg
  intro f hf heq
  have hhd : (Arm64.normalizePath f.1).head? = some "bundle" := heq ▸ hp
  unfold encodeDirFor at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_flatten, or_assoc] at hf
  rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
  · dsimp only at hhd; exact absurd hhd (by decide)
  · dsimp only at hhd; exact absurd hhd (by decide)
  · dsimp only at hhd; exact absurd hhd (by decide)
  · cases hp' : st.peerId with
    | none => simp [hp'] at h
    | some _ =>
      simp only [hp', List.mem_singleton] at h; subst h
      rw [normalizePath_identityFile_of_valid hpeer] at hhd; simp at hhd
  · cases hs : st.session with
    | none => simp [hs] at h
    | some _ =>
      simp only [hs, List.mem_singleton] at h; subst h
      rw [normalizePath_sessionFile_of_valid hpeer] at hhd; simp at hhd
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (signedPreKeyFile i) = ["signed-pre-keys", toString i.toNat] := by
      simpa [signedPreKeyFile] using normalizePath_dir_nat_suf (d := "signed-pre-keys") (suf := "")
        i.toNat (by decide) (by decide) (by decide) (by decide)
    rw [hnp] at hhd; simp at hhd
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (oneTimePreKeyFile i) = ["one-time-pre-keys", toString i.toNat] := by
      simpa [oneTimePreKeyFile] using normalizePath_dir_nat_suf (d := "one-time-pre-keys") (suf := "")
        i.toNat (by decide) (by decide) (by decide) (by decide)
    rw [hnp] at hhd; simp at hhd
  · rcases h with ⟨⟨i, _⟩, _, rfl⟩
    have hnp : Arm64.normalizePath (oneTimeKyberPreKeyFile i) =
        ["one-time-kyber-pre-keys", toString i.toNat] := by
      simpa [oneTimeKyberPreKeyFile] using normalizePath_dir_nat_suf
        (d := "one-time-kyber-pre-keys") (suf := "") i.toNat
        (by decide) (by decide) (by decide) (by decide)
    rw [hnp] at hhd; simp at hhd
  · rcases h with ⟨l, ⟨⟨i, _, _⟩, _, rfl⟩, hl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · have hnp : Arm64.normalizePath (lastResortKyberPreKeyFile i) =
          ["last-resort-kyber-pre-keys", toString i.toNat] := by
        simpa [lastResortKyberPreKeyFile] using normalizePath_dir_nat_suf
          (d := "last-resort-kyber-pre-keys") (suf := "") i.toNat
          (by decide) (by decide) (by decide) (by decide)
      rw [hnp] at hhd; simp at hhd
    · have hnp : Arm64.normalizePath (baseKeysFile i) =
          ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] := by
        simpa [baseKeysFile] using normalizePath_dir_nat_suf
          (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") i.toNat
          (by decide) (by decide) (by decide) (by decide)
      rw [hnp] at hhd; simp at hhd

private theorem filesOf_coins_eq_none_of_not_samePath {bs : HwBytes} {p : String}
    (h : samePath p coinsFile = false) :
    filesOf [(coinsFile, bs)] p = none := by
  have hreg := (regularFileList_coins_and_no_bundle bs).1
  apply filesOf_eq_none_of_forall_ne hreg
  intro f hf heq
  rw [List.mem_singleton.mp hf] at heq
  exact absurd (beq_iff_eq.mpr heq) (by simpa [samePath] using h)

/-- Full `DirReadEquiv` + `FsReadEquiv` bridge for `pqRecvInputsFor` against any `InputsForKg` call
with `c.bundle = []` and single last-resort Kyber pre-key `st.kyberLastResort = [(1#32, k, seen)]`. -/
theorem fsReadEquiv_pqRecvInputsFor_of_inputsForKg (W : PEParams) (aA aB : Address)
    {st : PqParty} {d : DirectorySnapshot} {c : CliCallKg} {i : Inputs}
    {stdin : HwBytes} {rc : BitVec 256}
    {k : PqKyberKey} {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other))
    (hklr : st.kyberLastResort = [(1#32, k, seen)])
    (hdeq_d : DirReadEquiv d
      (filesOf (encodeDirForAddrs W (addrOfParty aA aB st.party)
        (addrOfParty aA aB st.party.other) st)))
    (hin : InputsForKg c d i) (hdirs : i.dirs = partyDirs)
    (hbundle : c.bundle = []) (hcoins : CryptoGames.HMAC.keyToBytes32 rc = c.coins) :
    let ref := pqRecvInputsFor W aA aB st stdin rc
    DirReadEquiv (filesOf ref.files) (filesOf i.files) ∧
    FsReadEquiv (initFsState (cliProcessInputs ref)) (initFsState (cliProcessInputs i)) := by
  intro ref
  have href_dirs : ref.dirs = partyDirs := by
    simp [ref, pqRecvInputsFor, pqInputsFor]
  have href_files : ref.files = encodeDirFor W aA aB st ++ [(coinsFile, c.coins)] := by
    simp [ref, pqRecvInputsFor, pqInputsFor, hcoins]
  obtain ⟨hreg_ed, hnob_ed⟩ := regularFileList_encodeDirFor_and_no_bundle W aA aB st hpeer
  obtain ⟨hreg_c, hnob_c⟩ := regularFileList_coins_and_no_bundle c.coins
  have hreg_ref : RegularFileList ref.files := by
    rw [href_files]; exact hreg_ed.append hreg_c
  have hnob_ref : ∀ f ∈ ref.files,
      ∀ pref ∈ (Arm64.FsPath.nonEmptyPrefixes (Arm64.normalizePath f.1)).dropLast,
        pref ≠ ["bundle"] := by
    rw [href_files]
    intro f hf
    rcases List.mem_append.mp hf with h1 | h2
    · exact hnob_ed f h1
    · exact hnob_c f h2
  have hdeq_ed : DirReadEquiv (filesOf (encodeDirFor W aA aB st)) d :=
    dirReadEquiv_trans
      (dirReadEquiv_encodeDirFor_encodeDirForAddrs_single_lr W aA aB st hpeer hklr)
      (dirReadEquiv_symm hdeq_d)
  have hcext : c.extra = [(coinsFile, c.coins)] := by
    simp [CliCallKg.extra, hbundle]
  have hdeq_files : DirReadEquiv (filesOf ref.files) (filesOf i.files) := by
    constructor
    · intro p hnpub hnbk
      by_cases hstd : p ∈ stdioPaths
      · have hstd_m : Arm64.normalizePath p ∈ stdioPaths.map Arm64.normalizePath :=
          List.mem_map_of_mem hstd
        simp [filesOf, CryptoVerification.SignalSession.fsView, hstd_m]
      · rw [href_files, filesOf_append_of_regular hreg_ed hreg_c p, hin.2.2.2.1 p hstd, hcext,
            hdeq_ed.1 p hnpub hnbk]
    · intro id
      have hstd : baseKeysFile id ∉ stdioPaths := by
        intro hm
        have hnp : Arm64.normalizePath (baseKeysFile id) =
            ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
          simpa [baseKeysFile] using normalizePath_dir_nat_suf
            (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") id.toNat
            (by decide) (by decide) (by decide) (by decide)
        have h1 : ∀ q ∈ stdioPaths.map Arm64.normalizePath, q.length = 1 := by decide
        have := h1 _ (List.mem_map_of_mem hm)
        rw [hnp] at this; simp at this
      have hns : samePath (baseKeysFile id) coinsFile = false := by
        unfold samePath
        have hnp : Arm64.normalizePath (baseKeysFile id) =
            ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
          simpa [baseKeysFile] using normalizePath_dir_nat_suf
            (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") id.toNat
            (by decide) (by decide) (by decide) (by decide)
        rw [hnp, show Arm64.normalizePath coinsFile = ["coins"] by decide]; rfl
      rw [href_files, filesOf_append_of_regular hreg_ed hreg_c (baseKeysFile id),
          hin.2.2.2.1 (baseKeysFile id) hstd, hcext,
          filesOf_coins_eq_none_of_not_samePath hns, Option.none_or, Option.none_or]
      exact hdeq_ed.2 id
  exact ⟨hdeq_files,
    fsReadEquiv_of_dirReadEquiv_partyDirs href_dirs hdirs hreg_ref hnob_ref hin.2.2.2.2 hdeq_files⟩

/-- Preserves `DirReadEquiv` and `public/*` agreement across `scrubDir` after any rejected
`pqRecvInputsFor` call. -/
theorem scrubDir_after_recv_reject (W : PEParams) (aA aB : Address)
    {st : PqParty} {d files : DirectorySnapshot} {c : CliCallKg} {i : Inputs}
    {stdin : HwBytes} {rc : BitVec 256} {c₁ code : Nat} {out : HwBytes}
    {k : PqKyberKey} {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other))
    (hklr : st.kyberLastResort = [(1#32, k, seen)])
    (hdeq_d : DirReadEquiv d
      (filesOf (encodeDirForAddrs W (addrOfParty aA aB st.party)
        (addrOfParty aA aB st.party.other) st)))
    (hin : InputsForKg c d i) (hbundle : c.bundle = [])
    (hcoins : CryptoGames.HMAC.keyToBytes32 rc = c.coins)
    (hodeq : OutcomeDirReadEquiv
      (filesOf (pqRecvInputsFor W aA aB st stdin rc).files) (filesOf i.files)
      (.exited c₁ [] (filesOf (pqRecvInputsFor W aA aB st stdin rc).files))
      (.exited code out files)) :
    code = c₁ ∧ out = [] ∧
    DirReadEquiv (scrubDir files) d ∧
    ∀ path, isPublicPath path = true → scrubDir files path = d path := by
  obtain ⟨hcode, hout, hdeq_out, hpub_out⟩ := hodeq
  have href_files : (pqRecvInputsFor W aA aB st stdin rc).files =
      encodeDirFor W aA aB st ++ [(coinsFile, c.coins)] := by
    simp [pqRecvInputsFor, pqInputsFor, hcoins]
  obtain ⟨hreg_ed, _⟩ := regularFileList_encodeDirFor_and_no_bundle W aA aB st hpeer
  obtain ⟨hreg_c, _⟩ := regularFileList_coins_and_no_bundle c.coins
  have hdeq_ed : DirReadEquiv (filesOf (encodeDirFor W aA aB st)) d :=
    dirReadEquiv_trans
      (dirReadEquiv_encodeDirFor_encodeDirForAddrs_single_lr W aA aB st hpeer hklr)
      (dirReadEquiv_symm hdeq_d)
  refine ⟨hcode.symm, hout.symm, ?_, ?_⟩
  · constructor
    · intro p hnpub hnbk
      unfold scrubDir
      by_cases hsc : samePath p coinsFile = true
      · simp only [hsc, Bool.true_or, ↓reduceIte]
        rw [← hdeq_ed.1 p hnpub hnbk, filesOf_encodeDirFor_coins_none W aA aB st hpeer hsc]
      · by_cases hsb : (Arm64.normalizePath p).head? == some bundleDir
        · simp only [hsc, hsb, Bool.false_or, ↓reduceIte]
          rw [← hdeq_ed.1 p hnpub hnbk,
              filesOf_encodeDirFor_bundle_none W aA aB st hpeer (beq_iff_eq.mp hsb)]
        · simp only [hsc, hsb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
          rw [← hdeq_out.1 p hnpub hnbk, href_files, filesOf_append_of_regular hreg_ed hreg_c p,
              filesOf_coins_eq_none_of_not_samePath (Bool.eq_false_iff.mpr hsc), Option.none_or,
              hdeq_ed.1 p hnpub hnbk]
    · intro id
      have hnp : Arm64.normalizePath (baseKeysFile id) =
          ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
        simpa [baseKeysFile] using normalizePath_dir_nat_suf
          (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") id.toNat
          (by decide) (by decide) (by decide) (by decide)
      have hsc : samePath (baseKeysFile id) coinsFile = false := by
        unfold samePath; rw [hnp, show Arm64.normalizePath coinsFile = ["coins"] by decide]; rfl
      have hsb : ((Arm64.normalizePath (baseKeysFile id)).head? == some bundleDir) = false := by
        rw [hnp]; rfl
      unfold scrubDir
      simp only [hsc, hsb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      rw [← hdeq_out.2 id, href_files, filesOf_append_of_regular hreg_ed hreg_c (baseKeysFile id),
          filesOf_coins_eq_none_of_not_samePath hsc, Option.none_or, hdeq_ed.2 id]
  · intro path hpub
    have hhd : (Arm64.normalizePath path).head? = some "public" := by
      unfold isPublicPath at hpub
      split at hpub
      · rename_i heq; rw [heq]; rfl
      · cases hpub
    have hsc : samePath path coinsFile = false := by
      unfold samePath
      rw [show Arm64.normalizePath coinsFile = ["coins"] by decide]
      cases h : Arm64.normalizePath path with
      | nil => rw [h] at hhd; cases hhd
      | cons x xs =>
        rw [h] at hhd; injection hhd with hx; subst hx; rfl
    have hsb : ((Arm64.normalizePath path).head? == some bundleDir) = false := by
      rw [hhd]; rfl
    have hstd : path ∉ stdioPaths := by
      intro hm
      have h1 : ∀ q ∈ stdioPaths.map Arm64.normalizePath, q.head? ≠ some "public" := by decide
      exact h1 _ (List.mem_map_of_mem hm) hhd
    unfold scrubDir
    simp only [hsc, hsb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [(hpub_out path hpub).2, hin.2.2.2.1 path hstd]
    have hcext : c.extra = [(coinsFile, c.coins)] := by simp [CliCallKg.extra, hbundle]
    rw [hcext, filesOf_coins_eq_none_of_not_samePath hsc, Option.none_or]

private theorem filesOf_eq_none_of_same_paths {l₁ l₂ : List (String × HwBytes)}
    (hreg₁ : RegularFileList l₁) (hreg₂ : RegularFileList l₂)
    (hpaths : ∀ f ∈ l₁, ∃ g ∈ l₂, Arm64.normalizePath f.1 = Arm64.normalizePath g.1)
    {p : String} (hnone : filesOf l₂ p = none) :
    filesOf l₁ p = none := by
  by_cases hstd : Arm64.normalizePath p ∈ stdioPaths.map Arm64.normalizePath
  · simp [filesOf, CryptoVerification.SignalSession.fsView, hstd]
  · apply filesOf_eq_none_of_forall_ne hreg₁
    intro f hf heq
    obtain ⟨g, hg, hfg⟩ := hpaths f hf
    have hmem_fold : ∀ (init : Option HwBytes) (l : List (String × HwBytes)),
        (∃ x ∈ l, Arm64.normalizePath p = Arm64.normalizePath x.1) →
        (l.foldl (fun acc x =>
          if Arm64.normalizePath p == Arm64.normalizePath x.1 then some x.2 else acc) init).isSome = true := by
      intro init l
      induction l generalizing init with
      | nil => rintro ⟨_, h, _⟩; cases h
      | cons hd tl ih =>
        rintro ⟨x, hx, hxp⟩
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hx with rfl | hxt
        · simp only [beq_iff_eq.mpr hxp, ↓reduceIte]
          have hsome : ∀ (l' : List (String × HwBytes)) (v : HwBytes),
              (l'.foldl (fun acc x =>
                if Arm64.normalizePath p == Arm64.normalizePath x.1 then some x.2 else acc) (some v)).isSome = true := by
            intro l'
            induction l' with
            | nil => intro v; rfl
            | cons a as ih2 =>
              intro v; simp only [List.foldl_cons]
              split_ifs <;> [exact ih2 a.2; exact ih2 v]
          exact hsome tl x.2
        · exact ih _ ⟨x, hxt, hxp⟩
    have hsome := hmem_fold none l₂ ⟨g, hg, heq.trans hfg⟩
    rw [← filesOf_eq_optFold hreg₂ p, hnone] at hsome
    cases hsome

/-- Preserves `DirReadEquiv` and `public/*` agreement across `scrubDir` after a matching-session
promote accept updating only `st.session` (with `st.session = some (x, g)` and
`st' = { st with peerId := st.peerId, session := some (x, g') }`). -/
theorem scrubDir_after_promote_accept (W : PEParams) (aA aB : Address)
    {st : PqParty} {x : RecordExtras} {g g' : GhostState HwBytes}
    {d files : DirectorySnapshot} {c : CliCallKg} {i : Inputs}
    {stdin pt : HwBytes} {rc : BitVec 256} {code : Nat} {out : HwBytes}
    {k : PqKyberKey} {seen : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hpeer : ValidCliAddress (addrOfParty aA aB st.party.other))
    (hsess : st.session = some (x, g))
    (hklr : st.kyberLastResort = [(1#32, k, seen)])
    (hin : InputsForKg c d i) (hbundle : c.bundle = [])
    (hcoins : CryptoGames.HMAC.keyToBytes32 rc = c.coins)
    (hodeq :
      let st' := { st with session := some (x, g') }
      OutcomeDirReadEquiv
        (filesOf (pqRecvInputsFor W aA aB st stdin rc).files) (filesOf i.files)
        (.exited 0 pt (filesOf ((pqRecvInputsFor W aA aB st stdin rc).files ++ encodeDirFor W aA aB st')))
        (.exited code out files)) :
    let st' := { st with session := some (x, g') }
    code = 0 ∧ out = pt ∧
    DirReadEquiv (scrubDir files)
      (filesOf (encodeDirForAddrs W (addrOfParty aA aB st'.party)
        (addrOfParty aA aB st'.party.other) st')) ∧
    ∀ path, isPublicPath path = true → scrubDir files path = d path := by
  intro st'
  obtain ⟨hcode, hout, hdeq_out, hpub_out⟩ := hodeq
  have href_files : (pqRecvInputsFor W aA aB st stdin rc).files =
      encodeDirFor W aA aB st ++ [(coinsFile, c.coins)] := by
    simp [pqRecvInputsFor, pqInputsFor, hcoins]
  obtain ⟨hreg_ed, _⟩ := regularFileList_encodeDirFor_and_no_bundle W aA aB st hpeer
  obtain ⟨hreg_ed', _⟩ := regularFileList_encodeDirFor_and_no_bundle W aA aB st' hpeer
  obtain ⟨hreg_c, _⟩ := regularFileList_coins_and_no_bundle c.coins
  have hsame_paths : ∀ f ∈ encodeDirFor W aA aB st,
      ∃ f' ∈ encodeDirFor W aA aB st', Arm64.normalizePath f.1 = Arm64.normalizePath f'.1 := by
    intro f hf
    unfold encodeDirFor at hf ⊢
    simp only [hsess, st', List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      or_assoc] at hf ⊢
    rcases hf with rfl | rfl | rfl | h | h | h | h | h | h
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨f, Or.inr (Or.inr (Or.inr (Or.inl h))), rfl⟩
    · rw [h]
      exact ⟨(sessionFile (addrOfParty aA aB st.party.other),
          encodeRecordUnderExtras (fun _ => x) g'),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩
    · exact ⟨f, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))), rfl⟩
    · exact ⟨f, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))), rfl⟩
    · exact ⟨f, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))), rfl⟩
    · exact ⟨f, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))), rfl⟩
  have hmerge_noncoins : ∀ p, samePath p coinsFile = false →
      filesOf ((pqRecvInputsFor W aA aB st stdin rc).files ++ encodeDirFor W aA aB st') p =
        filesOf (encodeDirFor W aA aB st') p := by
    intro p hsc
    rw [href_files, filesOf_append_of_regular (hreg_ed.append hreg_c) hreg_ed' p,
        filesOf_append_of_regular hreg_ed hreg_c p,
        filesOf_coins_eq_none_of_not_samePath hsc, Option.none_or]
    cases h' : filesOf (encodeDirFor W aA aB st') p with
    | some v => rfl
    | none =>
      rw [filesOf_eq_none_of_same_paths hreg_ed hreg_ed' hsame_paths h']
      rfl
  have hdeq_scrub_ed' : DirReadEquiv (scrubDir files) (filesOf (encodeDirFor W aA aB st')) := by
    constructor
    · intro p hnpub hnbk
      unfold scrubDir
      by_cases hsc : samePath p coinsFile = true
      · simp only [hsc, Bool.true_or, ↓reduceIte]
        rw [filesOf_encodeDirFor_coins_none W aA aB st' hpeer hsc]
      · by_cases hsb : (Arm64.normalizePath p).head? == some bundleDir
        · simp only [hsc, hsb, Bool.false_or, ↓reduceIte]
          rw [filesOf_encodeDirFor_bundle_none W aA aB st' hpeer (beq_iff_eq.mp hsb)]
        · simp only [hsc, hsb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
          rw [← hdeq_out.1 p hnpub hnbk, hmerge_noncoins p (Bool.eq_false_iff.mpr hsc)]
    · intro id
      have hnp : Arm64.normalizePath (baseKeysFile id) =
          ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
        simpa [baseKeysFile] using normalizePath_dir_nat_suf
          (d := "last-resort-kyber-pre-keys") (suf := ".base-keys") id.toNat
          (by decide) (by decide) (by decide) (by decide)
      have hsc : samePath (baseKeysFile id) coinsFile = false := by
        unfold samePath; rw [hnp, show Arm64.normalizePath coinsFile = ["coins"] by decide]; rfl
      have hsb : ((Arm64.normalizePath (baseKeysFile id)).head? == some bundleDir) = false := by
        rw [hnp]; rfl
      unfold scrubDir
      simp only [hsc, hsb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      rw [← hdeq_out.2 id, hmerge_noncoins (baseKeysFile id) hsc]
  refine ⟨hcode.symm, hout.symm,
    dirReadEquiv_trans hdeq_scrub_ed'
      (dirReadEquiv_encodeDirFor_encodeDirForAddrs_single_lr W aA aB st' hpeer hklr),
    fun path hpub => ?_⟩
  have hhd : (Arm64.normalizePath path).head? = some "public" := by
    unfold isPublicPath at hpub
    split at hpub
    · rename_i heq; rw [heq]; rfl
    · cases hpub
  have hsc : samePath path coinsFile = false := by
    unfold samePath
    rw [show Arm64.normalizePath coinsFile = ["coins"] by decide]
    cases h : Arm64.normalizePath path with
    | nil => rw [h] at hhd; cases hhd
    | cons x xs =>
      rw [h] at hhd; injection hhd with hx; subst hx; rfl
  have hsb : ((Arm64.normalizePath path).head? == some bundleDir) = false := by
    rw [hhd]; rfl
  have hstd : path ∉ stdioPaths := by
    intro hm
    have h1 : ∀ q ∈ stdioPaths.map Arm64.normalizePath, q.head? ≠ some "public" := by decide
    exact h1 _ (List.mem_map_of_mem hm) hhd
  unfold scrubDir
  simp only [hsc, hsb, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [(hpub_out path hpub).2, hin.2.2.2.1 path hstd]
  have hcext : c.extra = [(coinsFile, c.coins)] := by simp [CliCallKg.extra, hbundle]
  rw [hcext, filesOf_coins_eq_none_of_not_samePath hsc, Option.none_or]

/-- Address-parametric `ReachablePqxdhSessionFor` closure across a matching-session promote
`tryDecryptFromRecord` step. -/
theorem reachPqFor_promote_prom {W : PEParams} {aA aB : Address} {st : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes}
    {c : HwBytes} {inner : SignalMessage} {rc : BitVec 256}
    {pt : HwBytes} {s : SessionState HwBytes}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st) (hsess : st.session = some (x, g))
    (htry : SignalMessage.tryFrom protoSignalCodec c = .ok inner)
    (hdec : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
      ((pqxdhSessionParamsFor W aA aB).expectedAddrs g.party) inner .preKey rc g.session = (.ok pt, s)) :
    ∃ g₁ : GhostState HwBytes,
      ReachablePqxdhSessionFor W aA aB st.me x g₁ ∧ g₁.party = g.party ∧ g₁.session = s := by
  obtain ⟨⟨g₀, hrpq₀, hp₀, hs₀⟩, _, hlen31⟩ := hwf.1 x g hsess
  have hlen31_g0 : (encodeRecordUnderExtras (fun _ => x) g₀).length < 2 ^ 31 := by
    have heq : encodeRecordUnderExtras (fun _ => x) g₀ = encodeRecordUnderExtras (fun _ => x) g := by
      rw [encodeRecordX_eq_encodeRecord_pqSession, encodeRecordX_eq_encodeRecord_pqSession]
      apply congrArg (fun sess => CryptoVerification.E2E.Record.encodeRecord ⟨some sess⟩)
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
  have hrecv : (pqxdhSessionParamsFor W aA aB).receive g₀ c rc =
      some (g₁, trip.1, inner.counter.toNat + 1, pt) := by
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
    (h : SessionState.tryDecryptFromRecord C spqr expected ciphertext msgType coins record =
      (.ok pt, updated)) :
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
        rcases hdec : Mut.exec (TripleRatchet.decrypt C spqr expected ciphertext msgType coins) tr
          with ⟨rd, tr'⟩
        rw [hdec] at hst
        cases rd with
        | error _ => cases hst
        | ok ptext' =>
          simp only [mut_exec_liftE, mut_exec_modify, mut_exec_pure,
            Prod.mk.injEq, Except.ok.injEq] at hst
          rcases hst with ⟨_, rfl⟩
          rfl

/-- Any `RecordRec` encoding `encodeRecordUnderExtras (fun _ => x) g` with
`g.session.pendingPreKey = false` and length `< 2 ^ 63` preserves `aliceBaseKey = x.aliceBaseKey`,
`pendingKyberPreKey = none`, and `previous = []`. -/
theorem recordRec_props_of_encodeRecord_pendingFalse {x : RecordExtras} {g : GhostState HwBytes}
    {rr : DY.Libsignal.Rust.RecordRec}
    (hppk : g.session.pendingPreKey = false)
    (hlen63 : (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 63)
    (hrr : DY.Libsignal.Rust.recordBytes rr = encodeRecordUnderExtras (fun _ => x) g) :
    rr.current.aliceBaseKey = x.aliceBaseKey ∧
    rr.current.pendingKyberPreKey = none ∧
    rr.previous = [] := by
  let sx := pqSession x g
  have henc := encodeRecordX_eq_encodeRecord_pqSession x g
  have hlt63 : (CryptoVerification.E2E.Record.encodeRecord ⟨some sx⟩).length < 2 ^ 63 := by
    rwa [← henc]
  have hrb := recordBytes_sessionToRecordRecPending_of_encodeRecord_lt sx hlt63
  have heq_rb : DY.Libsignal.Rust.recordBytes rr =
      DY.Libsignal.Rust.recordBytes (sessionToRecordRecPending sx) := by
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
    ((acc <<< 8) ||| b.zeroExtend 256).extractLsb' (8 * (j + 1)) 8 =
      acc.extractLsb' (8 * j) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have h1 : ¬ (8 * (j + 1) + i < 8) := by omega
  have h2 : 8 * (j + 1) + i < 256 := by omega
  have h3 : 8 * (j + 1) + i - 8 = 8 * j + i := by omega
  have hb : b.getLsbD (8 * (j + 1) + i) = false := by
    unfold BitVec.getLsbD
    exact Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
  simp [h1, h2, h3, hb]

private theorem extractLsb'_bytesToKey32_prom (bs : HwBytes) (j : Nat)
    (hj : j < bs.length) (h32 : j < 32) :
    (CryptoGames.HKDF.bytesToKey32 bs).extractLsb' (8 * j) 8 = bs[j] := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons b rest ih =>
    cases j with
    | zero =>
      simpa [CryptoGames.HKDF.bytesToKey32] using
        extractLsb'_zero_bytesToKey32_cons_prom b (CryptoGames.HKDF.bytesToKey32 rest)
    | succ j =>
      have hcons : CryptoGames.HKDF.bytesToKey32 (b :: rest) =
          (CryptoGames.HKDF.bytesToKey32 rest <<< 8) ||| b.zeroExtend 256 := rfl
      rw [hcons, extractLsb'_succ_bytesToKey32_cons_prom b (CryptoGames.HKDF.bytesToKey32 rest) j h32,
        List.getElem_cons_succ]
      exact ih j (by simpa using hj) (by omega)

/-- Any 32-byte `HwBytes` round-trips through `HKDF.bytesToKey32` and `HMAC.keyToBytes32`. -/
theorem keyToBytes32_bytesToKey32_of_len {bs : HwBytes} (hlen : bs.length = 32) :
    CryptoGames.HMAC.keyToBytes32 (CryptoGames.HKDF.bytesToKey32 bs) = bs := by
  refine List.ext_getElem (by simp [CryptoGames.HMAC.keyToBytes32, hlen]) fun i hi _ => ?_
  have hi32 : i < 32 := by simpa [CryptoGames.HMAC.keyToBytes32] using hi
  simp only [CryptoGames.HMAC.keyToBytes32, List.getElem_ofFn]
  exact extractLsb'_bytesToKey32_prom bs i (by omega) hi32

/-- A `.recv` event with `0x03 :: body` input has `runWrappedKg ev = true`. -/
theorem runWrappedKg_of_preKey {ev : RunEvent} {peer : Address} {body : HwBytes}
    (hcmd : ev.cmd = .recv peer) (hinput : ev.input = wirePrekeyTag :: body) :
    runWrappedKg ev = true := by
  unfold runWrappedKg
  rw [hcmd, hinput]
  simp [wirePrekeyTag, wireWhisperTag]

/-- For a valid pre-key wire input `wirePrekeyTag :: body`, `RecvBodyKg` uniquely selects
`q.message`. -/
theorem recvBodyKg_preKey_eq {body : HwBytes} {q : PreKeyFields} {b : HwBytes}
    (hq : parsePreKey body = some q) (hbody : RecvBodyKg (wirePrekeyTag :: body) b) :
    b = q.message := by
  rcases hbody with ⟨htag, _⟩ | ⟨p, hp, rfl⟩
  · exact absurd htag (by decide)
  · rw [(parsePreKey_props hq).2.2.2.2.2.2.2] at hp
    cases hp
    rfl

/-- `RecvBodyKg (wirePrekeyTag :: body) q.message` holds whenever `parsePreKey body = some q`. -/
theorem recvBodyKg_of_parsePreKey {body : HwBytes} {q : PreKeyFields}
    (hq : parsePreKey body = some q) :
    RecvBodyKg (wirePrekeyTag :: body) q.message :=
  Or.inr ⟨q, (parsePreKey_props hq).2.2.2.2.2.2.2, rfl⟩

/-- `BytesMatchEntryKeygen` for a `.preKeyInner eks` receive entry on a promote pre-key wire. -/
theorem bytesMatchEntryKeygen_preKeyInner_of_props
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {eks : List DY.Bytes} {t : DY.Bytes} {body : HwBytes} {q : PreKeyFields} {ek : DY.Bytes}
    (hq : parsePreKey body = some q)
    (hver : q.version = 4)
    (hik : q.identityKey.take 33 = ecKey (pubBytes interp (keygenIkSec ks.coinsA)))
    (hek_mem : ek ∈ eks)
    (hbk : q.baseKey.take 33 = ecKey (gamma interp S g ek))
    (hmsg : q.message = gamma interp S g t) :
    BytesMatchEntryKeygen interp kemKeyGen ks S g .recv (wirePrekeyTag :: body)
      ⟨.recv, [t], .preKeyInner eks, none⟩ :=
  ⟨rfl, t, q, rfl, (parsePreKey_props hq).2.2.2.2.2.2.2, hver, hik, ⟨ek, hek_mem, hbk⟩, hmsg⟩

/-- `ReadsFaithfullyKeygen` for a `.preKeyInner eks` receive entry from membership in
`recvRepresentationsOnKg` for `q.message`. -/
theorem readsFaithfullyKeygen_preKeyInner_of_mem
    {interp : ExternInterpretation} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {tr : ExecTrace} {eks : List DY.Bytes} {t : DY.Bytes}
    {body : HwBytes} {q : PreKeyFields}
    (hq : parsePreKey body = some q)
    (ht : t ∈ recvRepresentationsOnKg interp S g tr q.message) :
    ReadsFaithfullyKeygen interp ks S g tr ⟨.recv, [t], .preKeyInner eks, none⟩
      (wirePrekeyTag :: body) := by
  intro p hp
  rw [(parsePreKey_props hq).2.2.2.2.2.2.2] at hp
  cases hp
  exact ht

/-- `PathFaithfulAtKg` holds for a promote decrypt step (`.messageDecrypt` or
`.messageDecryptSkipped`) whenever `ActiveBobBaseKeyMatchesKg` and `KnownBaseKeyOnKg` hold for
`q`. -/
theorem pathFaithfulAtKg_decrypt_of_known
    {interp : ExternInterpretation} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {tr : ExecTrace} {bobBk : Option HwBytes} {s : Step} {body : HwBytes}
    {q : PreKeyFields}
    (hdec : (∃ p stIdx msgIdx pqIdx rc, s = .messageDecrypt p stIdx msgIdx pqIdx rc) ∨
            (∃ p stIdx msgIdx skIdx pqIdx rc, s = .messageDecryptSkipped p stIdx msgIdx skIdx pqIdx rc))
    (hq : parsePreKey body = some q)
    (hactive : ActiveBobBaseKeyMatchesKg bobBk q)
    (hknown : KnownBaseKeyOnKg interp S g tr q) :
    PathFaithfulAtKg interp ks S g tr bobBk s (wirePrekeyTag :: body) := by
  intro p hp
  rw [(parsePreKey_props hq).2.2.2.2.2.2.2] at hp
  cases hp
  obtain ⟨ek, hek_mem, hek_eq⟩ := hknown
  rcases hdec with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
  · exact ⟨hactive, ek, hek_mem, hek_eq.symm⟩
  · exact ⟨hactive, ek, hek_mem, hek_eq.symm⟩

/-- Under Mode-B Amendment #3, `PathFaithfulAtKg` rules out `.bobStart` whenever
`ActiveBobBaseKeyMatchesKg bobBk q` holds (`0 ≤ nA, nB ≤ 100`). -/
theorem not_bobStart_of_pathFaithfulAtKg_promote
    {interp : ExternInterpretation} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {tr : ExecTrace} {bobBk : Option HwBytes} {body : HwBytes} {q : PreKeyFields}
    {b a : Participant} {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regIdxA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hq : parsePreKey body = some q)
    (hactive : ActiveBobBaseKeyMatchesKg bobBk q)
    (hpf : PathFaithfulAtKg interp ks S g tr bobBk
      (.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx) (wirePrekeyTag :: body)) :
    False :=
  (hpf q (parsePreKey_props hq).2.2.2.2.2.2.2).1 hactive

/-- Appending an exit-0 Bob pre-key `recv` event updates `activeBobBaseKeyKg` to
`some (q.baseKey.take 33)`. -/
theorem activeBobBaseKeyKg_snoc_promote {ks : KeygenSetup} {evs₁ : List CliEventKg}
    {ev : RunEvent} {peer : Address} {out body : HwBytes} {q : PreKeyFields}
    (hparty : ev.party = ks.bob)
    (hcmd : ev.cmd = .recv peer)
    (hexit : ev.exit = some (0, out))
    (hinput : ev.input = wirePrekeyTag :: body)
    (hq : parsePreKey body = some q) :
    activeBobBaseKeyKg ks (evs₁ ++ [.run ev]) = some (q.baseKey.take 33) := by
  unfold activeBobBaseKeyKg
  rw [List.foldl_append]
  simp [nextBobBaseKeyKg, hparty, hcmd, hexit, hinput, (parsePreKey_props hq).2.2.2.2.2.2.2]

/-- Lifts `SignalMsgAcceptedOnlyViaCollisionKg` on `q.message` to `NextEventCollidesKeygen` for a
promote pre-key `recv` event. -/
theorem nextEventCollidesKeygen_promote_of_signalMsg {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry}
    {evs₁ : List CliEventKg} {ev : RunEvent} {peer : Address} {out : HwBytes}
    {body : HwBytes} {q : PreKeyFields}
    (hcmd : ev.cmd = .recv peer)
    (hexit : ev.exit = some (0, out))
    (hinput : ev.input = wirePrekeyTag :: body)
    (hq : parsePreKey body = some q)
    (hactive : ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg ks evs₁) q)
    (hknown : KnownBaseKeyOnKg interp S g (runTraceN ks ss) q)
    (hik : q.identityKey.take 33 = ecKey (pubBytes interp (keygenIkSec ks.coinsA)))
    (hsig : SignalMsgAcceptedOnlyViaCollisionKg interp kemKeyGen ks kb S g ss evs₁ ev q.message) :
    NextEventCollidesKeygen interp kemKeyGen ks kb S g ss vis evs₁ ev := by
  unfold NextEventCollidesKeygen
  rw [hcmd, hinput]
  exact ⟨⟨out, hexit⟩,
    Or.inr ⟨q, (parsePreKey_props hq).2.2.2.2.2.2.2, Or.inl ⟨hactive, hknown, hik, hsig⟩⟩⟩

/-- For a promote decrypt step on `wirePrekeyTag :: body`, `StepReadsCollisionOnKeygen` reduces
directly to `RecvCollisionOnKeygen` on the message sent at `msgIdx`. -/
theorem stepReadsCollisionOnKeygen_promote_decrypt_iff
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {vis₁ : List VisEntry} {salts : List DY.Bytes}
    {body : HwBytes} {q : PreKeyFields} {m : Step} {msgIdx : Nat}
    (hq : parsePreKey body = some q)
    (hm : (∃ p stIdx pqIdx rc, m = .messageDecrypt p stIdx msgIdx pqIdx rc) ∨
          (∃ p stIdx skIdx pqIdx rc, m = .messageDecryptSkipped p stIdx msgIdx skIdx pqIdx rc)) :
    StepReadsCollisionOnKeygen interp kemKeyGen ks S g tr vis₁ salts (wirePrekeyTag :: body) m ↔
      ∃ t : DY.Bytes,
        tr.getMessageSentAt msgIdx = some t ∧
        RecvCollisionOnKeygen interp ks S g tr vis₁ salts t := by
  rcases hm with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
  · constructor
    · rintro ⟨_, t, _, hmsg, hcol⟩; exact ⟨t, hmsg, hcol⟩
    · rintro ⟨t, hmsg, hcol⟩; exact ⟨q.message, t, recvBodyKg_of_parsePreKey hq, hmsg, hcol⟩
  · constructor
    · rintro ⟨_, t, _, hmsg, hcol⟩; exact ⟨t, hmsg, hcol⟩
    · rintro ⟨t, hmsg, hcol⟩; exact ⟨q.message, t, recvBodyKg_of_parsePreKey hq, hmsg, hcol⟩

private theorem runSteps_append_prom : ∀ (xs ys : List Step) (tr : ExecTrace),
    runSteps (xs ++ ys) tr = runSteps ys (runSteps xs tr)
  | [], _, _ => rfl
  | s :: xs, ys, tr => runSteps_append_prom xs ys (s.next tr)

private theorem honestKeysOfKg_append : ∀ (xs ys : List Step) (tr : ExecTrace),
    honestKeysOfKg tr (xs ++ ys) =
      honestKeysOfKg tr xs ++ honestKeysOfKg (runSteps xs tr) ys
  | [], _, _ => rfl
  | s :: xs, ys, tr => by
    simp only [List.cons_append, honestKeysOfKg, runSteps, List.append_assoc]
    rw [honestKeysOfKg_append xs ys (s.next tr)]

private theorem honestKeysOfKg_all_invisible : ∀ (xs : List Step) (tr : ExecTrace),
    (∀ x ∈ xs, x.cls = .invisible) → honestKeysOfKg tr xs = []
  | [], _, _ => rfl
  | s :: xs, tr, hinv => by
    have hs : s.cls = .invisible := hinv s (List.mem_cons_self ..)
    have hnone : s.publishedSpqrKey? tr = none := by
      cases s <;> simp [Step.cls] at hs
      rfl
    unfold honestKeysOfKg
    rw [hnone]
    exact honestKeysOfKg_all_invisible xs (s.next tr) (fun x hx => hinv x (List.mem_cons_of_mem _ hx))

/-- Appending invisible (`.network`) steps leaves `honestSaltsOfKeygen` unchanged. -/
theorem honestSaltsOfKeygen_append_invisible (ks : KeygenSetup) (ss pre : List Step)
    (hpre : ∀ x ∈ pre, x.cls = .invisible) :
    honestSaltsOfKeygen ks (ss ++ pre) = honestSaltsOfKeygen ks ss := by
  unfold honestSaltsOfKeygen
  rw [honestKeysOfKg_append, honestKeysOfKg_all_invisible pre _ hpre, List.append_nil]

private def visibleStepsProm (ss : List Step) : List Step :=
  ss.filter fun s => decide (s.cls ≠ .invisible)

private def expectedVisibleCountProm : List CliEventKg → Nat
  | [] => 0
  | .env _ :: rest => 1 + expectedVisibleCountProm rest
  | .run ev :: rest =>
    (match ev.exit with | some (0, _) => 1 | _ => 0) + expectedVisibleCountProm rest
  | .clear _ :: rest => expectedVisibleCountProm rest

private theorem expectedVisibleCountProm_append (a b : List CliEventKg) :
    expectedVisibleCountProm (a ++ b) =
      expectedVisibleCountProm a + expectedVisibleCountProm b := by
  induction a with
  | nil => simp [expectedVisibleCountProm]
  | cons e rest ih =>
    cases e with
    | env _ => simp [expectedVisibleCountProm, ih, Nat.add_assoc]
    | run ev => simp [expectedVisibleCountProm, ih, Nat.add_assoc]
    | clear _ => simp [expectedVisibleCountProm, ih]

private theorem visibleStepsProm_eq_nil_of_invisible {xs : List Step}
    (h : ∀ x ∈ xs, x.cls = .invisible) : visibleStepsProm xs = [] := by
  unfold visibleStepsProm
  exact List.filter_eq_nil_iff.mpr fun x hx => by simp [h x hx]

private theorem envMatchesKeygen_cls_eq_env {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {tr : ExecTrace} {s : Step} {e : EnvEvent} {v : List VisEntry}
    (h : EnvMatchesKeygen interp kemKeyGen ks S g tr s e v) :
    s.cls = .env := by
  cases e with
  | leak _ _ => exact h.1
  | breakDH => rcases h with ⟨rfl, _⟩; rfl
  | breakKEM => rcases h with ⟨rfl, _⟩; rfl
  | invertDH _ _ => rcases h with ⟨_, rfl, _⟩; rfl
  | invertKEM _ _ => rcases h with ⟨_, rfl, _⟩; rfl
  | registerCorrupt _ _ => exact False.elim h

private theorem envMatchesKeygen_vis_unique {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {tr : ExecTrace} {s : Step} {e : EnvEvent} {v₁ v₂ : List VisEntry}
    (h₁ : EnvMatchesKeygen interp kemKeyGen ks S g tr s e v₁)
    (h₂ : EnvMatchesKeygen interp kemKeyGen ks S g tr s e v₂) :
    v₁ = v₂ := by
  cases e with
  | leak _ _ => exact h₁.2.2.2.1.trans h₂.2.2.2.1.symm
  | breakDH => exact h₁.2.trans h₂.2.symm
  | breakKEM => exact h₁.2.trans h₂.2.symm
  | invertDH _ _ =>
    obtain ⟨_, _, _, _, hv₁, _⟩ := h₁
    obtain ⟨_, _, _, _, hv₂, _⟩ := h₂
    exact hv₁.trans hv₂.symm
  | invertKEM _ _ =>
    obtain ⟨_, _, _, _, hv₁, _⟩ := h₁
    obtain ⟨_, _, _, _, hv₂, _⟩ := h₂
    exact hv₁.trans hv₂.symm
  | registerCorrupt _ _ => exact False.elim h₁

private theorem visibleStepsProm_length_of_matchesEventsAtKeygen
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg}
    {bobBk : Option HwBytes}
    {tr : ExecTrace} {ss : List Step} {evs : List CliEventKg} {vis : List VisEntry}
    (hm : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis) :
    (visibleStepsProm ss).length = expectedVisibleCountProm evs := by
  induction hm with
  | nil hinv =>
    rw [visibleStepsProm_eq_nil_of_invisible hinv]
    rfl
  | @run1 initIds bobBk tr pre s ss ev evs v vs hpre hrm _ ih =>
    obtain ⟨out, hex⟩ := hrm.2.2.2.2.2.1
    have hsne : s.cls ≠ .invisible := by rw [hrm.1]; decide
    unfold visibleStepsProm
    rw [List.filter_append, List.filter_eq_nil_iff.mpr (fun x hx => by simp [hpre x hx]),
      List.nil_append, List.filter_cons_of_pos (by simp [hsne])]
    simp only [List.length_cons, expectedVisibleCountProm, hex]
    unfold visibleStepsProm at ih
    omega
  | @run0 initIds bobBk tr pre ss ev evs vs hpre hrej _ ih =>
    have hzero : (match ev.exit with | some (0, _) => 1 | _ => 0) = 0 := by
      cases hex : ev.exit with
      | none => rfl
      | some p =>
        rcases p with ⟨code, out⟩
        cases code with
        | zero => exact False.elim (hrej out hex)
        | succ _ => rfl
    unfold visibleStepsProm
    rw [List.filter_append, List.filter_eq_nil_iff.mpr (fun x hx => by simp [hpre x hx]),
      List.nil_append]
    simp only [expectedVisibleCountProm, hzero, Nat.zero_add]
    exact ih
  | @env initIds bobBk tr pre s ss ev evs v vs hpre hem _ ih =>
    have hsne : s.cls ≠ .invisible := by rw [envMatchesKeygen_cls_eq_env hem]; decide
    unfold visibleStepsProm
    rw [List.filter_append, List.filter_eq_nil_iff.mpr (fun x hx => by simp [hpre x hx]),
      List.nil_append, List.filter_cons_of_pos (by simp [hsne])]
    simp only [List.length_cons, expectedVisibleCountProm]
    unfold visibleStepsProm at ih
    omega
  | clear _ ih => exact ih

private theorem split_invisible_prefix_eq {pre₁ pre₂ ss₁ ss₂ : List Step} {s₁ s₂ : Step}
    (heq : pre₁ ++ s₁ :: ss₁ = pre₂ ++ s₂ :: ss₂)
    (hpre₁ : ∀ x ∈ pre₁, x.cls = .invisible) (hpre₂ : ∀ x ∈ pre₂, x.cls = .invisible)
    (hs₁ : s₁.cls ≠ .invisible) (hs₂ : s₂.cls ≠ .invisible) :
    pre₁ = pre₂ ∧ s₁ = s₂ ∧ ss₁ = ss₂ := by
  induction pre₁ generalizing pre₂ with
  | nil =>
    cases pre₂ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      exact ⟨rfl, heq.1, heq.2⟩
    | cons y rest =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact False.elim (hs₁ (heq.1 ▸ hpre₂ y (List.mem_cons_self ..)))
  | cons x rest ih =>
    cases pre₂ with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact False.elim (hs₂ (heq.1.symm ▸ hpre₁ x (List.mem_cons_self ..)))
    | cons y rest' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, htail⟩ := heq
      obtain ⟨hpre, hs, hss⟩ := ih htail
        (fun z hz => hpre₁ z (List.mem_cons_of_mem _ hz))
        (fun z hz => hpre₂ z (List.mem_cons_of_mem _ hz))
      exact ⟨congrArg (x :: ·) hpre, hs, hss⟩

private theorem invisible_prefix_of_split {p rest pre ss : List Step} {s : Step}
    (heq : p ++ rest = pre ++ s :: ss)
    (hp : ∀ x ∈ p, x.cls = .invisible) (hs : s.cls ≠ .invisible) :
    ∃ pre', pre = p ++ pre' ∧ rest = pre' ++ s :: ss := by
  induction p generalizing pre with
  | nil => exact ⟨pre, rfl, heq⟩
  | cons x xs ih =>
    cases pre with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact False.elim (hs (heq.1.symm ▸ hp x (List.mem_cons_self ..)))
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, htail⟩ := heq
      obtain ⟨pre', hys, hrest⟩ := ih htail (fun z hz => hp z (List.mem_cons_of_mem _ hz))
      exact ⟨pre', congrArg (x :: ·) hys, hrest⟩

private theorem list_append_split_cases {α : Type} {a b c d : List α} (h : a ++ b = c ++ d) :
    (∃ mid, c = a ++ mid ∧ b = mid ++ d) ∨ (∃ mid, a = c ++ mid ∧ d = mid ++ b) := by
  induction a generalizing c with
  | nil => exact Or.inl ⟨c, rfl, by simpa using h⟩
  | cons x xs ih =>
    cases c with
    | nil => exact Or.inr ⟨x :: xs, rfl, by simpa using h.symm⟩
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, htail⟩ := h
      rcases ih htail with ⟨mid, rfl, hb⟩ | ⟨mid, rfl, hd⟩
      · exact Or.inl ⟨mid, rfl, hb⟩
      · exact Or.inr ⟨mid, rfl, hd⟩

private theorem vis_eq_nil_of_all_invisible
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg}
    {bobBk : Option HwBytes}
    {tr : ExecTrace} {ss : List Step} {evs : List CliEventKg} {vis : List VisEntry}
    (hm : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis)
    (hinv : ∀ x ∈ ss, x.cls = .invisible) :
    vis = [] := by
  induction hm with
  | nil _ => rfl
  | @run1 _ _ _ pre s _ _ _ _ _ _ hrm _ _ =>
    have hs : s.cls = .invisible := hinv s (List.mem_append_right pre (List.mem_cons_self ..))
    rw [hrm.1] at hs; cases hs
  | @run0 _ _ _ pre ss _ _ _ _ _ _ ih =>
    exact ih (fun x hx => hinv x (List.mem_append_right pre hx))
  | @env _ _ _ pre s _ _ _ _ _ _ hem _ _ =>
    have hs : s.cls = .invisible := hinv s (List.mem_append_right pre (List.mem_cons_self ..))
    rw [envMatchesKeygen_cls_eq_env hem] at hs; cases hs
  | clear _ ih => exact ih hinv

private theorem matchesEventsAtKeygen_shift_invisible
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg}
    {bobBk : Option HwBytes}
    {tr : ExecTrace} {ss : List Step} {evs : List CliEventKg} {vis : List VisEntry}
    (hm : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis) :
    ∀ {p rest : List Step}, ss = p ++ rest → (∀ x ∈ p, x.cls = .invisible) →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk (runSteps p tr) rest evs vis := by
  induction hm with
  | nil hinv =>
    intro p rest hss _
    subst hss
    exact .nil (fun x hx => hinv x (List.mem_append_right p hx))
  | @run1 initIds bobBk tr pre s ss ev evs v vs hpre hrm htail _ =>
    intro p rest hss hp
    have hsne : s.cls ≠ .invisible := by rw [hrm.1]; decide
    obtain ⟨pre', hpre_eq, rfl⟩ := invisible_prefix_of_split hss.symm hp hsne
    have hpre' : ∀ x ∈ pre', x.cls = .invisible :=
      fun x hx => hpre x (hpre_eq ▸ List.mem_append_right p hx)
    have htr_eq : runSteps pre' (runSteps p tr) = runSteps pre tr := by
      rw [← runSteps_append_prom, ← hpre_eq]
    rw [← htr_eq] at hrm htail
    exact .run1 hpre' hrm htail
  | @run0 initIds bobBk tr pre ss ev evs vs hpre hrej htail ih =>
    intro p rest hss hp
    rcases list_append_split_cases hss.symm with ⟨mid, hpre_eq, rfl⟩ | ⟨mid, hp_eq, hss_eq⟩
    · have hmid : ∀ x ∈ mid, x.cls = .invisible :=
        fun x hx => hpre x (hpre_eq ▸ List.mem_append_right p hx)
      have htr_eq : runSteps mid (runSteps p tr) = runSteps pre tr := by
        rw [← runSteps_append_prom, ← hpre_eq]
      rw [← htr_eq] at htail
      exact .run0 hmid hrej htail
    · have hmid : ∀ x ∈ mid, x.cls = .invisible :=
        fun x hx => hp x (hp_eq ▸ List.mem_append_right pre hx)
      have hsub := ih hss_eq hmid
      rw [← runSteps_append_prom, ← hp_eq] at hsub
      exact .run0 (pre := []) (fun _ h => by cases h) hrej hsub
  | @env initIds bobBk tr pre s ss ev evs v vs hpre hem htail _ =>
    intro p rest hss hp
    have hsne : s.cls ≠ .invisible := by rw [envMatchesKeygen_cls_eq_env hem]; decide
    obtain ⟨pre', hpre_eq, rfl⟩ := invisible_prefix_of_split hss.symm hp hsne
    have hpre' : ∀ x ∈ pre', x.cls = .invisible :=
      fun x hx => hpre x (hpre_eq ▸ List.mem_append_right p hx)
    have htr_eq : runSteps pre' (runSteps p tr) = runSteps pre tr := by
      rw [← runSteps_append_prom, ← hpre_eq]
    rw [← htr_eq] at hem htail
    exact .env hpre' hem htail
  | clear _ ih =>
    intro p rest hss hp
    exact .clear (ih hss hp)

private theorem matchesEventsAtKeygen_prepend_invisible
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg}
    {bobBk : Option HwBytes}
    {tr : ExecTrace} {p rest : List Step} {evs : List CliEventKg} {vis : List VisEntry}
    (hp : ∀ x ∈ p, x.cls = .invisible)
    (hm : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk (runSteps p tr) rest evs vis) :
    MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr (p ++ rest) evs vis := by
  generalize htr₀ : runSteps p tr = tr₀ at hm
  induction hm generalizing tr with
  | nil hinv =>
    refine .nil fun x hx => ?_
    rcases List.mem_append.mp hx with hx | hx
    · exact hp x hx
    · exact hinv x hx
  | @run1 _ _ _ pre s ss ev evs v vs hpre hrm htail _ =>
    subst htr₀
    have htr : runSteps (p ++ pre) tr = runSteps pre (runSteps p tr) := runSteps_append_prom p pre tr
    have hppre : ∀ x ∈ p ++ pre, x.cls = .invisible := fun x hx =>
      (List.mem_append.mp hx).elim (hp x) (hpre x)
    rw [← htr] at hrm htail
    simpa [List.append_assoc] using
      MatchesEventsAtKeygen.run1 (pre := p ++ pre) hppre hrm htail
  | @run0 _ _ _ pre ss ev evs vs hpre hrej htail _ =>
    subst htr₀
    have htr : runSteps (p ++ pre) tr = runSteps pre (runSteps p tr) := runSteps_append_prom p pre tr
    have hppre : ∀ x ∈ p ++ pre, x.cls = .invisible := fun x hx =>
      (List.mem_append.mp hx).elim (hp x) (hpre x)
    rw [← htr] at htail
    simpa [List.append_assoc] using
      MatchesEventsAtKeygen.run0 (pre := p ++ pre) hppre hrej htail
  | @env _ _ _ pre s ss ev evs v vs hpre hem htail _ =>
    subst htr₀
    have htr : runSteps (p ++ pre) tr = runSteps pre (runSteps p tr) := runSteps_append_prom p pre tr
    have hppre : ∀ x ∈ p ++ pre, x.cls = .invisible := fun x hx =>
      (List.mem_append.mp hx).elim (hp x) (hpre x)
    rw [← htr] at hem htail
    simpa [List.append_assoc] using
      MatchesEventsAtKeygen.env (pre := p ++ pre) hppre hem htail
  | clear _ ih =>
    exact .clear (ih htr₀)

private theorem matchesEventsAtKeygen_vis_eq_of_append_invisible
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option DY.Libsignal.Composed.Refinement.Keygen.BundlePreKeyIdsKg}
    {bobBk : Option HwBytes}
    {tr : ExecTrace} {ss : List Step} {evs : List CliEventKg} {vis : List VisEntry}
    (hm₁ : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss evs vis) :
    ∀ {tail : List Step} {vis' : List VisEntry},
      (∀ x ∈ tail, x.cls = .invisible) →
      MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr (ss ++ tail) evs vis' →
      vis' = vis := by
  induction hm₁ with
  | @nil _ _ _ ss₀ _ =>
    intro tail vis' _ hm₂
    generalize hss' : ss₀ ++ tail = ss' at hm₂
    cases hm₂
    rfl
  | @run1 initIds bobBk tr pre₁ s₁ ss₁ ev evs v₁ vs₁ hpre₁ hrm₁ htail₁ ih =>
    intro tail vis' htail_inv hm₂
    generalize hss' : (pre₁ ++ s₁ :: ss₁) ++ tail = ss' at hm₂
    cases hm₂ with
    | @run1 _ _ _ pre₂ s₂ ss₂ _ _ v₂ vs₂ hpre₂ hrm₂ htail₂ =>
      have hs₁ : s₁.cls ≠ .invisible := by rw [hrm₁.1]; decide
      have hs₂ : s₂.cls ≠ .invisible := by rw [hrm₂.1]; decide
      have heq_list : pre₁ ++ s₁ :: (ss₁ ++ tail) = pre₂ ++ s₂ :: ss₂ := by
        simpa [List.append_assoc] using hss'
      obtain ⟨rfl, rfl, hss₂⟩ := split_invisible_prefix_eq heq_list hpre₁ hpre₂ hs₁ hs₂
      have hv_eq : v₂ = v₁ := hrm₂.2.2.2.2.2.2.1.trans hrm₁.2.2.2.2.2.2.1.symm
      have hvs_eq : vs₂ = vs₁ := ih htail_inv (hss₂ ▸ htail₂)
      rw [hv_eq, hvs_eq]
    | @run0 _ _ _ _ _ _ _ _ _ hrej _ =>
      obtain ⟨out, hex⟩ := hrm₁.2.2.2.2.2.1
      exact False.elim (hrej out hex)
  | @run0 initIds bobBk tr pre₁ ss₁ ev evs vs₁ hpre₁ hrej₁ htail₁ ih =>
    intro tail vis' htail_inv hm₂
    generalize hss' : (pre₁ ++ ss₁) ++ tail = ss' at hm₂
    cases hm₂ with
    | @run1 _ _ _ _ _ _ _ _ _ _ _ hrm₂ _ =>
      obtain ⟨out, hex⟩ := hrm₂.2.2.2.2.2.1
      exact False.elim (hrej₁ out hex)
    | @run0 _ _ _ pre₂ ss₂ _ _ vs₂ hpre₂ _ htail₂ =>
      have hlist : pre₁ ++ (ss₁ ++ tail) = pre₂ ++ ss₂ := by
        simpa [List.append_assoc] using hss'
      rcases list_append_split_cases hlist with ⟨mid, rfl, hmid_eq⟩ | ⟨mid, rfl, hss₂_eq⟩
      · have hmid_inv : ∀ x ∈ mid, x.cls = .invisible :=
          fun x hx => hpre₂ x (List.mem_append_right pre₁ hx)
        rcases list_append_split_cases hmid_eq with ⟨mid₂, rfl, htail_split⟩ | ⟨rest, rfl, hss₂_eq⟩
        · have hss₁_inv : ∀ x ∈ ss₁, x.cls = .invisible :=
            fun x hx => hmid_inv x (List.mem_append_left mid₂ hx)
          have hss₂_inv : ∀ x ∈ ss₂, x.cls = .invisible :=
            fun x hx => htail_inv x (htail_split ▸ List.mem_append_right mid₂ hx)
          rw [vis_eq_nil_of_all_invisible htail₂ hss₂_inv,
              vis_eq_nil_of_all_invisible htail₁ hss₁_inv]
        · have htr : runSteps mid (runSteps pre₁ tr) = runSteps (pre₁ ++ mid) tr :=
            (runSteps_append_prom pre₁ mid tr).symm
          rw [← htr] at htail₂
          have hprep := matchesEventsAtKeygen_prepend_invisible hmid_inv htail₂
          have hss_eq' : mid ++ ss₂ = (mid ++ rest) ++ tail := by
            simpa [List.append_assoc] using congrArg (mid ++ ·) hss₂_eq
          rw [hss_eq'] at hprep
          exact ih htail_inv hprep
      · have hmid_inv : ∀ x ∈ mid, x.cls = .invisible :=
          fun x hx => hpre₁ x (List.mem_append_right pre₂ hx)
        have hss₂_eq' : ss₂ = mid ++ (ss₁ ++ tail) := by
          simpa [List.append_assoc] using hss₂_eq
        have hshift := matchesEventsAtKeygen_shift_invisible htail₂ hss₂_eq' hmid_inv
        rw [← runSteps_append_prom] at hshift
        exact ih htail_inv hshift
  | @env initIds bobBk tr pre₁ s₁ ss₁ ev evs v₁ vs₁ hpre₁ hem₁ htail₁ ih =>
    intro tail vis' htail_inv hm₂
    generalize hss' : (pre₁ ++ s₁ :: ss₁) ++ tail = ss' at hm₂
    cases hm₂ with
    | @env _ _ _ pre₂ s₂ ss₂ _ _ v₂ vs₂ hpre₂ hem₂ htail₂ =>
      have hs₁ : s₁.cls ≠ .invisible := by rw [envMatchesKeygen_cls_eq_env hem₁]; decide
      have hs₂ : s₂.cls ≠ .invisible := by rw [envMatchesKeygen_cls_eq_env hem₂]; decide
      have heq_list : pre₁ ++ s₁ :: (ss₁ ++ tail) = pre₂ ++ s₂ :: ss₂ := by
        simpa [List.append_assoc] using hss'
      obtain ⟨rfl, rfl, hss₂⟩ := split_invisible_prefix_eq heq_list hpre₁ hpre₂ hs₁ hs₂
      have hv_eq : v₂ = v₁ := envMatchesKeygen_vis_unique hem₂ hem₁
      have hvs_eq : vs₂ = vs₁ := ih htail_inv (hss₂ ▸ htail₂)
      rw [hv_eq, hvs_eq]
  | @clear _ _ _ ss₀ _ _ _ _ ih =>
    intro tail vis' htail_inv hm₂
    generalize hss' : ss₀ ++ tail = ss' at hm₂
    cases hm₂ with
    | clear htail₂ => exact ih htail_inv (hss' ▸ htail₂)

private theorem stepReadsCollisionOnKeygen_cls_ne_invisible
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {vis₁ : List VisEntry} {salts : List DY.Bytes} {inp : HwBytes} {m : Step}
    (h : StepReadsCollisionOnKeygen interp kemKeyGen ks S g tr vis₁ salts inp m) :
    m.cls ≠ .invisible := by
  cases m <;> first | exact False.elim h | simp [Step.cls]

/-- Appending an invisible prefix `pre` and a non-colliding promote decrypt step `m` to a clean
explanation `(ss, evs₁, vis)` preserves `¬ ReadCollisionKeygen`. -/
theorem not_readCollisionKeygen_snoc_promote_decrypt
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss pre : List Step} {evs₁ : List CliEventKg} {vis : List VisEntry}
    {ev : RunEvent} {body : HwBytes} {q : PreKeyFields} {m : Step} {msgIdx : Nat}
    (hm_evs : MatchesEventsKeygen interp kemKeyGen ks S g (setupTraceN ks) ss evs₁ vis)
    (hnrc : ¬ ReadCollisionKeygen interp kemKeyGen ks S g ss evs₁)
    (hpre : ∀ x ∈ pre, x.cls = .invisible)
    (hinput : ev.input = wirePrekeyTag :: body)
    (hq : parsePreKey body = some q)
    (hm : (∃ p stIdx pqIdx rc, m = .messageDecrypt p stIdx msgIdx pqIdx rc) ∨
          (∃ p stIdx skIdx pqIdx rc, m = .messageDecryptSkipped p stIdx msgIdx skIdx pqIdx rc))
    (hno_col : ∀ t : DY.Bytes,
      (runTraceN ks (ss ++ pre)).getMessageSentAt msgIdx = some t →
      ¬ RecvCollisionOnKeygen interp ks S g (runTraceN ks (ss ++ pre)) vis
          (honestSaltsOfKeygen ks ss) t) :
    ¬ ReadCollisionKeygen interp kemKeyGen ks S g (ss ++ pre ++ [m]) (evs₁ ++ [.run ev]) := by
  intro hrc
  obtain ⟨evs₁', ev', evs₂', ss₁', ss₂', m', vis₁', out', hevs_eq, hss_eq, hcmd', hex', hm₁', hstep⟩ :=
    hrc
  have hm_vis : m.cls ≠ .invisible := by
    rcases hm with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> simp [Step.cls]
  have hm'_vis : m'.cls ≠ .invisible := stepReadsCollisionOnKeygen_cls_ne_invisible hstep
  have hvis_ss : (visibleStepsProm ss).length = expectedVisibleCountProm evs₁ :=
    visibleStepsProm_length_of_matchesEventsAtKeygen hm_evs
  have hvis_ss₁' : (visibleStepsProm ss₁').length = expectedVisibleCountProm evs₁' :=
    visibleStepsProm_length_of_matchesEventsAtKeygen hm₁'
  cases hrev : evs₂'.reverse with
  | nil =>
    have hevs₂'_nil : evs₂' = [] := List.reverse_eq_nil_iff.mp hrev
    subst hevs₂'_nil
    have hsnoc : evs₁ ++ [.run ev] = evs₁' ++ [.run ev'] := by simpa using hevs_eq
    have hevs₁_eq : evs₁ = evs₁' := List.append_inj_left' hsnoc rfl
    have hev_eq : [CliEventKg.run ev] = [CliEventKg.run ev'] := List.append_inj_right' hsnoc rfl
    subst hevs₁_eq
    have hev' : ev' = ev := (CliEventKg.run.inj (List.cons.inj hev_eq).1).symm
    subst hev'
    have hcnt_eq : (visibleStepsProm ss₁').length = (visibleStepsProm ss).length := by
      rw [hvis_ss₁', hvis_ss]
    have hvis_lhs : (visibleStepsProm (ss ++ pre ++ [m])).length = (visibleStepsProm ss).length + 1 := by
      have hpre_nil : List.filter (fun s => decide (s.cls ≠ .invisible)) pre = [] :=
        List.filter_eq_nil_iff.mpr fun x hx => by simp [hpre x hx]
      unfold visibleStepsProm
      rw [List.filter_append, List.filter_append, hpre_nil,
        List.filter_cons_of_pos (by simp [hm_vis]), List.filter_nil]
      simp
    have hvis_rhs : (visibleStepsProm (ss₁' ++ m' :: ss₂')).length =
        (visibleStepsProm ss₁').length + 1 + (visibleStepsProm ss₂').length := by
      unfold visibleStepsProm
      rw [List.filter_append, List.filter_cons_of_pos (by simp [hm'_vis])]
      simp only [List.length_append, List.length_cons]
      omega
    have hss₂'_vis0 : (visibleStepsProm ss₂').length = 0 := by
      have := congrArg (fun l => (visibleStepsProm l).length) hss_eq
      rw [hvis_lhs, hvis_rhs, hcnt_eq] at this
      omega
    have hss₂'_nil : ss₂' = [] := by
      cases hss₂_rev : ss₂'.reverse with
      | nil => exact List.reverse_eq_nil_iff.mp hss₂_rev
      | cons last rest =>
        have hss₂_snoc : ss₂' = rest.reverse ++ [last] := by
          simpa using congrArg List.reverse hss₂_rev
        have hlast_eq : last = m := by
          have h1 : (ss ++ pre) ++ [m] = (ss₁' ++ m' :: rest.reverse) ++ [last] := by
            simpa [hss₂_snoc, List.append_assoc] using hss_eq
          exact (List.cons.inj (List.append_inj_right' h1 rfl)).1.symm
        subst hlast_eq
        have hge1 : 1 ≤ (visibleStepsProm ss₂').length := by
          rw [hss₂_snoc]
          unfold visibleStepsProm
          rw [List.filter_append, List.filter_cons_of_pos (by simp [hm_vis])]
          simp
        omega
    subst hss₂'_nil
    have hss_snoc : (ss ++ pre) ++ [m] = ss₁' ++ [m'] := by simpa [List.append_assoc] using hss_eq
    have hss₁'_eq : ss ++ pre = ss₁' := List.append_inj_left' hss_snoc rfl
    have hm_eq : [m] = [m'] := List.append_inj_right' hss_snoc rfl
    have hm'_eq : m' = m := (List.cons.inj hm_eq).1.symm
    subst hm'_eq
    subst hss₁'_eq
    have hvis₁'_eq : vis₁' = vis :=
      matchesEventsAtKeygen_vis_eq_of_append_invisible hm_evs hpre hm₁'
    rw [hvis₁'_eq, honestSaltsOfKeygen_append_invisible ks ss pre hpre, hinput] at hstep
    obtain ⟨t, ht_msg, ht_col⟩ :=
      (stepReadsCollisionOnKeygen_promote_decrypt_iff hq hm).mp hstep
    exact hno_col t ht_msg ht_col
  | cons last rest =>
    have hevs₂'_snoc : evs₂' = rest.reverse ++ [last] := by
      simpa using congrArg List.reverse hrev
    have hevs₁_split : evs₁ = evs₁' ++ .run ev' :: rest.reverse := by
      have h1 : evs₁ ++ [.run ev] = (evs₁' ++ .run ev' :: rest.reverse) ++ [last] := by
        simpa [hevs₂'_snoc, List.append_assoc] using hevs_eq
      exact List.append_inj_left' h1 rfl
    have hvis_lt : (visibleStepsProm ss₁').length + 1 ≤ (visibleStepsProm ss).length := by
      rw [hvis_ss₁', hvis_ss, hevs₁_split, expectedVisibleCountProm_append]
      simp only [expectedVisibleCountProm, hex']
      omega
    have hlen_lt : ss₁'.length < ss.length := by
      by_contra hge
      have hle : ss.length ≤ ss₁'.length := Nat.le_of_not_lt hge
      have hpref : ss₁'.take ss.length = ss := by
        have ht := congrArg (List.take ss.length) hss_eq
        rw [List.append_assoc, List.take_left, List.take_append_of_le_length hle] at ht
        exact ht.symm
      have hss₁'_split : ss₁' = ss ++ ss₁'.drop ss.length := by
        conv_lhs => rw [← List.take_append_drop ss.length ss₁', hpref]
      have hge_vis : (visibleStepsProm ss).length ≤ (visibleStepsProm ss₁').length := by
        rw [hss₁'_split]
        unfold visibleStepsProm
        rw [List.filter_append, List.length_append]
        omega
      omega
    have hss_take : ss.take ss₁'.length = ss₁' := by
      have ht := congrArg (List.take ss₁'.length) hss_eq
      rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_lt hlen_lt),
        List.take_left] at ht
      exact ht
    have hss_elem : ss[ss₁'.length]'hlen_lt = m' := by
      have hi1 : ss₁'.length < (ss ++ (pre ++ [m])).length := by
        simp; omega
      have hi2 : ss₁'.length < (ss₁' ++ m' :: ss₂').length := by
        simp
      have he : (ss ++ (pre ++ [m]))[ss₁'.length]'hi1 = (ss₁' ++ m' :: ss₂')[ss₁'.length]'hi2 := by
        have hss_eq' : ss ++ (pre ++ [m]) = ss₁' ++ m' :: ss₂' := by
          simpa [List.append_assoc] using hss_eq
        simp [hss_eq']
      rw [List.getElem_append_left hlen_lt, List.getElem_append_right (Nat.le_refl _)] at he
      simpa using he
    have hss_split : ss = ss₁' ++ m' :: ss.drop (ss₁'.length + 1) := by
      have hdrop : ss.drop ss₁'.length = ss[ss₁'.length]'hlen_lt :: ss.drop (ss₁'.length + 1) :=
        List.drop_eq_getElem_cons hlen_lt
      conv_lhs => rw [← List.take_append_drop ss₁'.length ss, hss_take, hdrop, hss_elem]
    exact hnrc ⟨evs₁', ev', rest.reverse, ss₁', ss.drop (ss₁'.length + 1), m', vis₁', out',
      hevs₁_split, hss_split, hcmd', hex', hm₁', hstep⟩

private theorem clamp_length_prom (bs : HwBytes) :
    (DY.Libsignal.Composed.Refinement.clamp bs).length = bs.length := by
  unfold DY.Libsignal.Composed.Refinement.clamp
  split <;> simp

/-- Under `RealPrimsMatchKg interp`, `pubBytes interp sk` has length `32` for any 32-byte secret
`sk`. -/
theorem pubBytes_length_of_realPrimsMatch {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp) {sk : HwBytes} (hlen : sk.length = 32) :
    (pubBytes interp sk).length = 32 := by
  let v : List.Vector (BitVec 8) 32 :=
    ⟨DY.Libsignal.Composed.Refinement.clamp sk, (clamp_length_prom sk).trans hlen⟩
  have hpub := hmatch.2.2.2.2.1 v
  unfold pubBytes
  change ((interp DY.Libsignal.Refinement.x25519PublicKeySymbol [v.toList]).getD []).length = 32
  rw [hpub, Option.getD_some]
  exact (realPEParams.C.pubKey v).2

/-- `keygenIkSec coins` has length `32` whenever `32 ≤ coins.length`. -/
theorem keygenIkSec_length_of_ge {coins : HwBytes} (hle : 32 ≤ coins.length) :
    (keygenIkSec coins).length = 32 := by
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
  have hver4 : g_s.session.sessionVersion = 4#32 :=
    pqSession_sessionVersion_of_wfPqFor hwf hsess
  have hqver := hmatch_q.2
  rw [hver4] at hqver
  exact hqver.symm

/-- When Bob's pinned `stB.peerId` equals Alice's `keygen` identity key and Bob trusts the
identity key parsed from `q`, `q.identityKey.take 33 = ecKey (pubBytes interp (keygenIkSec ks.coinsA))`. -/
theorem identityKey_take33_of_trusts_bob {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp) {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {stB : PqParty} {body : HwBytes} {q : PreKeyFields}
    (hpeer : stB.peerId = some ⟨⟨toByteVec 32 (pubBytes interp (keygenIkSec ks.coinsA))⟩⟩)
    (hq : parsePreKey body = some q)
    (htrust : stB.trusts ⟨⟨vec32 (q.identityKey.drop 1)⟩⟩ = true) :
    q.identityKey.take 33 = ecKey (pubBytes interp (keygenIkSec ks.coinsA)) := by
  have hprops := parsePreKey_props hq
  have hid_eq := identityKey_eq_of_trusts_peerId hpeer htrust
  have hvec : vec32 (q.identityKey.drop 1) =
      toByteVec 32 (pubBytes interp (keygenIkSec ks.coinsA)) := by
    injection hid_eq with hpk
    exact congrArg PublicKey.bytes hpk
  have hik_len : (keygenIkSec ks.coinsA).length = 32 := by
    apply keygenIkSec_length_of_ge
    have hca := hwf.2.2.2.2.1
    unfold keygenCoinsLen at hca
    omega
  exact identityKey_take33_eq_ecKey hprops.1 hprops.2.1
    (pubBytes_length_of_realPrimsMatch hmatch hik_len) hvec

private theorem reachablePqxdhSessionWithAddrs_of_for_prom {W : PEParams} {aA aB : Address}
    {me : CryptoVerification.E2E.LocalIdentity} {x : RecordExtras} {g : GhostState HwBytes}
    (h : ReachablePqxdhSessionFor W aA aB me x g) :
    LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap.ReachablePqxdhSessionWithAddrs W
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse aA aB)
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse aB aA) me x g := by
  induction h with
  | initiate X P me b t x g hi => exact .initiate X P me b t x g hi
  | recvPrekey X P me k m rc x g pt hr => exact .recvPrekey X P me k m rc x g pt hr
  | send m r _ hlen ih => exact .send m r ih hlen
  | recv _ hlen hrec ih => exact .recv ih hlen hrec

private theorem validCliAddress_text_len_le_fileCapBytes {a : Address}
    (ha : ValidCliAddress a) :
    (CryptoVerification.SignalSession.textBytes a.text).length ≤ fileCapBytes := by
  have ha' : LibsignalBinary.Proofs.Cli.AddressParamDefs.ValidCliAddress a := ⟨ha.1, ha.2.1, ha.2.2⟩
  rw [LibsignalBinary.Proofs.Cli.AddressParamDefs.textBytes_validCliAddress ha']
  have hlen : (Arm64.Process.bytesOfString a.text).length = a.text.length := by
    simp [Arm64.Process.bytesOfString, String.length_toList]
  have hle := (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_text_length ha').2
  unfold fileCapBytes
  omega

/-- Every non-`baseKeysFile` entry of `encodeDirForAddrs` for a party with reachable sessions and a
valid CLI address has length `≤ fileCapBytes`. -/
theorem encodeDirForAddrs_nonBaseKeys_length_le_fileCapBytes_prom {W : PEParams}
    {aA aB myAddr peerAddr : Address} {st : PqParty}
    (hmy : ValidCliAddress myAddr)
    (hsess : ∀ x g, st.session = some (x, g) →
      ∃ g₀, ReachablePqxdhSessionFor W aA aB st.me x g₀ ∧ g₀.session = g.session) :
    ∀ f ∈ encodeDirForAddrs W myAddr peerAddr st,
      (∀ i, f.1 ≠ baseKeysFile i) → f.2.length ≤ fileCapBytes := by
  have hcap :=
    LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap.encodeDirWithAddrs_nonBaseKeys_length_le_fileCapBytes_of_textLen
      W myAddr peerAddr (validCliAddress_text_len_le_fileCapBytes hmy)
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse aA aB)
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse aB aA) st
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
    {st : PqParty} {d : DirectorySnapshot}
    (h : PartyInvFor interp P ks accepted p st d) (hbnd : FilesBoundedKg d) :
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
    {stB : PqParty} {x : RecordExtras} {g_s : GhostState HwBytes}
    {s : SessionState HwBytes} {q : PreKeyFields}
    (hB : PartyInvFor interp realPEParams ks accepted ks.bob stB (t.dirs ks.bob))
    (hsess : stB.session = some (x, g_s))
    (hbnd : FilesBoundedKg (t.dirs ks.bob))
    (hbundle : c.bundle = [])
    (hcoins : c.coins.length = 32)
    (hin : InputsForKg c (t.dirs ks.bob) i)
    (hq : parsePreKey body = some q)
    (htrust : stB.trusts ⟨⟨vec32 (q.identityKey.drop 1)⟩⟩ = true)
    (hdec : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).expectedAddrs g_s.party)
      q.inner .preKey (CryptoGames.HKDF.bytesToKey32 c.coins) g_s.session = (.ok pt, s))
    (hodeq :
      let rc := CryptoGames.HKDF.bytesToKey32 c.coins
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
      let rc := CryptoGames.HKDF.bytesToKey32 c.coins
      let st' : PqParty := { stB with session := some (x, { g_s with session := s }) }
      OutcomeDirReadEquiv
        (filesOf (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB (wirePrekeyTag :: body) rc).files)
        (filesOf i.files)
        (.exited 0 pt
          (filesOf ((pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB (wirePrekeyTag :: body) rc).files ++
            encodeDirFor realPEParams ks.aliceAddr ks.bobAddr st')))
        (.exited code out files) := by
    simpa only [hst'_eq, pqxdhExpectedOutcomeFor, Option.map_some,
      CryptoVerification.SignalSession.observe] using hodeq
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
  have hdeq_pair : DirReadEquiv (scrubDir files)
      (filesOf (encodeDirForAddrs realPEParams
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
  have hreach_new :
      (∃ g₁, ReachablePqxdhSessionFor realPEParams ks.aliceAddr ks.bobAddr stB.me x g₁ ∧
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
    (hdir : PqDirInvFor interp realPEParams ks t accepted)
    (hbob : c.party = ks.bob)
    (hbo_f : t.bobOff = false)
    (hnot_nm : ¬ PreKeyNoMatchKg ks t c)
    (hB' : PartyInvFor interp realPEParams ks accepted ks.bob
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
    ⟨{ stB with session := some (x, { g_s with session := s }) },
      by rw [hbo']; simpa [PqBobInvFor] using hB'_turn⟩,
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
    (hbk_eq : x.aliceBaseKey = q.baseKey.take 33)
    (hparty : ev.party = ks.bob)
    (hcmd : ev.cmd = .recv peer)
    (hexit : ev.exit = some (0, out))
    (hinput : ev.input = wirePrekeyTag :: body)
    (hq : parsePreKey body = some q) :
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
    {stB : PqParty} {x : RecordExtras} {g_s : GhostState HwBytes} {q : PreKeyFields}
    (hwf : KeygenSetupWF ks)
    (hinv : StepInvKg interp ks kb t evs₁ accepted)
    (hB : PartyInvFor interp realPEParams ks accepted ks.bob stB (t.dirs ks.bob))
    (hsess : stB.session = some (x, g_s))
    (hbnd : FilesBoundedKg (t.dirs ks.bob))
    (hmatch_q : PqFieldsMatch x g_s q) :
    ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg ks evs₁) q ∧
    ∀ {g : Ghost} {ss : List Step},
      StepInvAtKg interp ks (realOpaqueSem interp) g ss t evs₁ accepted →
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
  have hlen31 : (encodeRecordUnderExtras (fun _ => x) g_s).length < 2 ^ 31 :=
    hbnd _ _ hdir_sess
  let sx := pqSession x g_s
  let rr : RecordRec := sessionToRecordRecPending sx
  have henc := encodeRecordX_eq_encodeRecord_pqSession x g_s
  have hlt63 : (CryptoVerification.E2E.Record.encodeRecord ⟨some sx⟩).length < 2 ^ 63 := by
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
  dec_whisper :
    SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParamsFor realPEParams ks.aliceAddr ks.bobAddr).expectedAddrs g_s.party)
      q.inner .whisper (CryptoGames.HKDF.bytesToKey32 c.coins) g_s.session = (.ok out, s)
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
  sentMatch' : (t.after ks c code out files).sent =
    sentBodiesKg (evs₁ ++ [.run (runEventOfKg c (some (code, out)))])
  pqHonest : PqFromHonestKg t.sent q.message
  not_noMatch : ¬ PreKeyNoMatchKg ks t c
  deq_bob : DirReadEquiv (scrubDir files)
    (filesOf (encodeDirForAddrs realPEParams
      (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
      (peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
      { stB with session := some (x, { g_s with session := s }) }))

/-- Complete model dispatch for a matching-session promote `recv` call: closes the over-cap and
rejected branches directly via `SlotEnv.stepInvKg_rejected_run`, rules out `.panic` (`none`), and
returns `∃ s, PromoteAcceptBundle ... s` on accept (`code = 0`). -/
theorem promote_model_dispatch {Rel : Inputs → Option Outcome → Prop}
    (interp : ExternInterpretation) (hmatch : RealPrimsMatchKg interp)
    (hpost : PostBootCliCorrectFor Rel)
    (ks : KeygenSetup) (hwf : KeygenSetupWF ks) (kb : KeygenBoot Rel ks)
    {t : CliTurnKg} {evs₁ : List CliEventKg} {accepted : List HwBytes}
    (hinv : StepInvKg interp ks kb t evs₁ accepted)
    {c : CliCallKg} {i : Inputs} {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    (hvc : ValidCallKeygen ks kb.rawDirB t c)
    (hin : InputsForKg c (t.dirs c.party) i)
    (hrun : Rel i (some (.exited code out files)))
    (hbob : c.party = ks.bob)
    (hcmd : ∃ peer, c.cmd = .recv peer)
    {body : HwBytes} (hstdin : c.stdin = wirePrekeyTag :: body)
    {stB : PqParty} {x : RecordExtras} {g_s : GhostState HwBytes}
    (hB : PartyInvFor interp realPEParams ks accepted ks.bob stB (t.dirs ks.bob))
    (hsess : stB.session = some (x, g_s))
    {q : PreKeyFields} (hq : parsePreKey body = some q)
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
  have hin_valid : InputsFsValid i :=
    inputsFsValid_of_inputsForKg_nonInit hin_bob hdirs_i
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
  have hdeq_d : DirReadEquiv (t.dirs ks.bob)
      (filesOf (encodeDirForAddrs realPEParams
        (addrOfParty ks.aliceAddr ks.bobAddr stB.party)
        (addrOfParty ks.aliceAddr ks.bobAddr stB.party.other) stB)) := by
    have h1 : addrOfParty ks.aliceAddr ks.bobAddr stB.party =
        addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob := hmy_bob.trans hmy_pair.symm
    have h2 : addrOfParty ks.aliceAddr ks.bobAddr stB.party.other =
        peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob := hpeer_bob.trans hpeer_pair.symm
    rw [h1, h2]
    exact hB.dir_read_equiv
  obtain ⟨seen, hklr, _, _⟩ := hB.kyberLastResort_inv
  let rc : BitVec 256 := CryptoGames.HKDF.bytesToKey32 c.coins
  have hrc_eq : CryptoGames.HMAC.keyToBytes32 rc = c.coins :=
    keyToBytes32_bytesToKey32_of_len hcoins
  have hfs : FsReadEquiv
      (initFsState (cliProcessInputs
        (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB (wirePrekey :: body) rc)))
      (initFsState (cliProcessInputs i)) := by
    rw [wirePrekey_eq_wirePrekeyTag]
    exact (fsReadEquiv_pqRecvInputsFor_of_inputsForKg realPEParams ks.aliceAddr ks.bobAddr
      hpeer_valid hklr hdeq_d hin_bob hdirs_i hbundle hrc_eq).2
  have hargv : i.argv = (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB
      (wirePrekey :: body) rc).argv := by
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
  have hvalid_pair : LibsignalBinary.Proofs.Cli.AddressParamDefs.ValidAddressPair
      ks.aliceAddr ks.bobAddr :=
    ⟨⟨hwf.2.1.1.1, hwf.2.1.1.2.1, hwf.2.1.1.2.2⟩,
     ⟨hwf.2.1.2.1.1, hwf.2.1.2.1.2.1, hwf.2.1.2.1.2.2⟩, hwf.2.1.2.2⟩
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
              simp only [pqxdhExpectedOutcomeFor, Option.map_none,
                CryptoVerification.SignalSession.observe, OutcomeDirReadEquiv] at hodeq
            | _ =>
              left
              simp only [pqxdhExpectedOutcomeFor, Option.map_some, Option.map_none,
                CryptoVerification.SignalSession.observe] at hodeq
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
                OutcomeDirReadEquiv
                  (filesOf (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB
                    (wirePrekeyTag :: body) rc).files)
                  (filesOf i.files)
                  (pqxdhExpectedOutcomeFor realPEParams ks.aliceAddr ks.bobAddr
                    (pqRecvInputsFor realPEParams ks.aliceAddr ks.bobAddr stB
                      (wirePrekeyTag :: body) rc)
                    (some (some (st', pt))))
                  (.exited code out files) := by
              simpa only [wirePrekey_eq_wirePrekeyTag] using hodeq
            obtain ⟨hcode0, hout_pt, hB'⟩ :=
              partyInvFor_of_promote_accept hwf hB hsess hbnd hbundle hcoins hin_bob hq htrust
                hdec hodeq_tag
            subst hcode0
            subst hout_pt
            have hrecB : t.records ks ks.bob = some (encodeRecordUnderExtras (fun _ => x) g_s) := by
              simpa [hsess] using records_of_partyInvFor hwf hB
            have hdir_sess : t.dirs ks.bob
                (DY.Libsignal.Composed.Refinement.Cli.sessionPathOfPair ks.alice ks.aliceAddr
                  ks.bobAddr ks.bob) =
                some (encodeRecordUnderExtras (fun _ => x) g_s) := by
              simpa [hsess] using
                Symbolic.Proofs.Keygen.SlotEnv.dir_sessionPathOfPair_of_partyInvFor hwf hB
            have hlen31 : (encodeRecordUnderExtras (fun _ => x) g_s).length < 2 ^ 31 :=
              hbnd _ _ hdir_sess
            have hnot_nm : ¬ PreKeyNoMatchKg ks t c :=
              (not_preKeyNoMatchKg_of_pqFieldsMatch hstdin hq hrecB rfl hlen31 hmatch_q).2
            obtain ⟨hdir', hbo', hrecB', hrec_other⟩ :=
              pqDirInvFor_of_promote_accept hwf hinv.dirInv hbob hbo_f hnot_nm hB'
            have hpeer_bob_ik : stB.peerId =
                some ⟨⟨toByteVec 32 (pubBytes interp (keygenIkSec ks.coinsA))⟩⟩ := by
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
          Option.map_some, Option.map_none, CryptoVerification.SignalSession.observe] at hodeq
        obtain ⟨hcode, _, hdeq_rej, hpub_rej⟩ :=
          scrubDir_after_recv_reject realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr hdeq_d
            hin_bob hbundle hrc_eq hodeq
        exact stepInvKg_rejected_run hwf (by omega) (Or.inr hbob) hvc.2.2.2.1
          (hbob.symm ▸ hdeq_rej) (hbob.symm ▸ hpub_rej) hinv
    · left
      have htf : stB.trusts ⟨⟨vec32 (q.identityKey.drop 1)⟩⟩ = false := Bool.eq_false_iff.mpr htrust
      simp only [htf, Bool.not_false, ↓reduceIte, pqxdhExpectedOutcomeFor,
        Option.map_some, Option.map_none, CryptoVerification.SignalSession.observe] at hodeq
      obtain ⟨hcode, _, hdeq_rej, hpub_rej⟩ :=
        scrubDir_after_recv_reject realPEParams ks.aliceAddr ks.bobAddr hpeer_valid hklr hdeq_d
          hin_bob hbundle hrc_eq hodeq
      exact stepInvKg_rejected_run hwf (by omega) (Or.inr hbob) hvc.2.2.2.1
        (hbob.symm ▸ hdeq_rej) (hbob.symm ▸ hpub_rej) hinv

private theorem wfPqFor_of_promote_decrypt {W : PEParams} {aA aB : Address}
    (hv : LibsignalBinary.Proofs.Cli.AddressParamDefs.ValidAddressPair aA aB)
    {st : PqParty} {x : RecordExtras} {g : GhostState HwBytes}
    {body : HwBytes} {q : PreKeyFields} {rc : BitVec 256}
    {pt : HwBytes} {s' : SessionState HwBytes}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st) (hsess : st.session = some (x, g))
    (hq : parsePreKey body = some q)
    (hdec : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
      ((pqxdhSessionParamsFor W aA aB).expectedAddrs g.party) q.inner .whisper rc g.session =
      (.ok pt, s')) :
    PqxdhPartyInSpecDomainFor W aA aB { st with session := some (x, { g with session := s' }) } := by
  let st' : PqParty := { st with session := some (x, { g with session := s' }) }
  have hdec_pk := tryDecryptFromRecord_ok_msgType_prom _ _ _ _ _ .preKey _ _ _ _ hdec
  obtain ⟨g₁, hR₁, hp₁, hs₁⟩ :=
    reachPqFor_promote_prom hwf hsess (parsePreKey_props hq).2.2.2.2.1 hdec_pk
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
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse aA aB)
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse aB aA) st'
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
        simp only [st', hsess, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          or_assoc] at hf ⊢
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
    Symbolic.Swarm.CREF.TR.Pure.slots_RecordScopeP
      Symbolic.Swarm.CREF.TR.Pure.slots_NonEmptyV1Q ⟨some (pqSession x g)⟩ :=
  Symbolic.Swarm.CREF.Cli.recordScopeP_of_encodeRecordX_length x g
    (by have := (Symbolic.Swarm.CREF.Cli.reachPqInvPure_of_wfPqFor hwf hsess).2.2; omega)

private theorem recordInScopeP_of_wfPqFor_prom {W : PEParams} {aA aB : Address} {st : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st) (hsess : st.session = some (x, g)) :
    Symbolic.Swarm.CREF.TR.Pure.slots_RecordInScopeP ⟨some (pqSession x g)⟩ := by
  obtain ⟨⟨_, hseeds, hrcLe, _, _, _, _, _, _, _, hkyb⟩, _, _⟩ :=
    Symbolic.Swarm.CREF.Cli.reachPqInvPure_of_wfPqFor hwf hsess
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
    Symbolic.Swarm.CREF.TR.Pure.slots_RecordCanonical_Q
      Symbolic.Swarm.CREF.TR.Pure.slots_NonEmptyV1Q
      (encodeRecordUnderExtras (fun _ => x) g) (pqSession x g) := by
  obtain ⟨⟨_, _, hrcLe, _, _, hrep, _, hts, _, habk, hkyb⟩, _, _⟩ :=
    Symbolic.Swarm.CREF.Cli.reachPqInvPure_of_wfPqFor hwf hsess
  let sx := pqSession x g
  have hrecRepr : Symbolic.Swarm.CREF.TR.Pure.PureRecordRepr ⟨some sx⟩ := by
    intro s hs; injection hs with hs'; subst hs'
    refine ⟨hrep.1, hrep.2, ?_,
      by simp only [sx, Symbolic.Swarm.CREF.Cli.pqSession_aliceBaseKey]; omega⟩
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
  have hdeser : Symbolic.Swarm.CREF.TR.Pure.slots_DeserializeScopeP_Q
      Symbolic.Swarm.CREF.TR.Pure.slots_NonEmptyV1Q ⟨some sx⟩ :=
    ⟨⟨recordInScopeP_of_wfPqFor_prom hwf hsess, recordScopeP_of_wfPqFor_prom hwf hsess, hrecRepr⟩,
      sx, rfl, hsessScopeP⟩
  exact ⟨encodeRecordX_eq_encodeRecord_pqSession x g, hdeser,
    Symbolic.Swarm.CREF.Cli.pureBinCanonSession_of_deserializeScopeP_Q_any hdeser⟩

private theorem spqrOooBounded_of_tryDecrypt_realPEParams_prom {interp : ExternInterpretation}
    (hmatch : RealPrimsMatchKg interp)
    {expected : Option HwBytes} {parsed : SignalMessage} {msgType : MessageType}
    {rc : BitVec 256} {st st' : SessionState HwBytes} {pt : HwBytes}
    (hdec : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      expected parsed msgType rc st = (.ok pt, st'))
    (hooo : Symbolic.Swarm.CREF.SpqrOooBounded st.pqRatchetState)
    (hlen : st.pqRatchetState.length < 2 ^ 32) :
    Symbolic.Swarm.CREF.SpqrOooBounded st'.pqRatchetState := by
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
  · rcases hst : Mut.exec
        (Proofs.libsignal.SR.SessionState.tryDecryptWithStateW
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
    {t : CliTurnKg} {evs₁ : List CliEventKg} {accepted : List HwBytes}
    (hinv : StepInvKg interp ks kb t evs₁ accepted)
    {c : CliCallKg} {peer : Address} {out body : HwBytes} {files : DirectorySnapshot}
    {stB : PqParty} {x : RecordExtras} {g_s : GhostState HwBytes}
    {q : PreKeyFields} {s : SessionState HwBytes}
    (hbob : c.party = ks.bob) (hcmd : c.cmd = .recv peer) (hstdin : c.stdin = wirePrekeyTag :: body)
    (hB : PartyInvFor interp realPEParams ks accepted ks.bob stB (t.dirs ks.bob))
    (hsess : stB.session = some (x, g_s))
    (hbnd : FilesBoundedKg (t.dirs ks.bob))
    (hq : parsePreKey body = some q)
    (hmatch_q : PqFieldsMatch x g_s q)
    (b : PromoteAcceptBundle interp ks kb t evs₁ accepted c 0 out files stB x g_s q s) :
    let s_new : CryptoGames.LibsignalSessionApi.Session HwBytes :=
      { pqSession x g_s with state := s, pendingPreKey := none, pendingKyberPreKey := none }
    let t' := t.after ks c 0 out files
    let ev := runEventOfKg c (some (0, out))
    t.records ks ks.bob = some (recordBytes (sessionToRecordRecPending (pqSession x g_s))) ∧
    t'.records ks ks.bob = some (recordBytes (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec s_new)) ∧
    Symbolic.Swarm.CREF.COooAll (t'.records ks) ∧
    ((recordBytes (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec s_new)).length < 2 ^ 32 - 2 ^ 20 →
      Symbolic.Proofs.Keygen.SlotEnv.SteadyRecordCanonKg
        (recordBytes (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec s_new))) ∧
    BobRecordKyberNoneKg ks t' ∧
    ((t'.records ks ks.bob = none → activeBobBaseKeyKg ks (evs₁ ++ [.run ev]) = none) ∧
      (∀ rr : RecordRec, t'.records ks ks.bob = some (recordBytes rr) →
        activeBobBaseKeyKg ks (evs₁ ++ [.run ev]) = some rr.current.aliceBaseKey)) ∧
    DirReadEquiv (scrubDir files)
      (filesOf (encodeDirForAddrs realPEParams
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
    (Symbolic.Swarm.CREF.Cli.reachPqInvPure_of_wfPqFor hwfSt hsess).2.2
  have hlen₁_31 : (encodeRecordUnderExtras (fun _ => x) g').length < 2 ^ 31 :=
    (Symbolic.Swarm.CREF.Cli.reachPqInvPure_of_wfPqFor hwfSt' rfl).2.2
  have hrec₀_rb : encodeRecordUnderExtras (fun _ => x) g_s =
      recordBytes (sessionToRecordRecPending (pqSession x g_s)) := by
    have henc := encodeRecordX_eq_encodeRecord_pqSession x g_s
    have hlt63 : (CryptoVerification.E2E.Record.encodeRecord ⟨some (pqSession x g_s)⟩).length < 2 ^ 63 := by
      rw [← henc]; omega
    rw [henc, recordBytes_sessionToRecordRecPending_of_encodeRecord_lt _ hlt63]
  have hs_new_eq : pqSession x g' = s_new := by
    simp [pqSession, s_new, g', b.ppk_false]
  have hrec₁_rb : encodeRecordUnderExtras (fun _ => x) g' =
      recordBytes (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec s_new) := by
    have henc := encodeRecordX_eq_encodeRecord_pqSession x g'
    have hlt63 : (CryptoVerification.E2E.Record.encodeRecord ⟨some (pqSession x g')⟩).length < 2 ^ 63 := by
      rw [← henc]; omega
    have hrb := recordBytes_sessionToRecordRecPending_of_encodeRecord_lt (pqSession x g') hlt63
    rw [henc, ← hrb, hs_new_eq,
      Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending_eq_sessionToRecordRec s_new rfl rfl]
  have hrec_old : t.records ks ks.bob =
      some (recordBytes (sessionToRecordRecPending (pqSession x g_s))) := by
    rwa [← hrec₀_rb]
  have hrec_new : t'.records ks ks.bob =
      some (recordBytes (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec s_new)) := by
    have h1 := b.recB'
    rwa [← hrec₁_rb]
  have hooo₀ : Symbolic.Swarm.CREF.SpqrOooBounded g_s.session.pqRatchetState := by
    have h0 := hinv.oooAll ks.bob _ hrec₀_raw
    rw [hrec₀_rb, Symbolic.Swarm.CREF.CliPure.RpkCli.pqStateOf_recordBytes] at h0
    simpa only [sessionToRecordRecPending, Swarm.Phase0WholeFunctionBridge.sessionToSessionRec,
      pqSession] using h0
  have hpq₀_lt : g_s.session.pqRatchetState.length < 2 ^ 32 :=
    (recordScopeP_of_wfPqFor_prom hwfSt hsess) _ rfl
  have hooo₁ : Symbolic.Swarm.CREF.SpqrOooBounded s.pqRatchetState :=
    spqrOooBounded_of_tryDecrypt_realPEParams_prom hmatch b.dec_whisper hooo₀ hpq₀_lt
  have hoooAll' : Symbolic.Swarm.CREF.COooAll (t'.records ks) := by
    intro p rec hp
    by_cases hpb : p = ks.bob
    · subst hpb
      rw [hrec_new] at hp
      injection hp with hp'; subst hp'
      rw [Symbolic.Swarm.CREF.CliPure.RpkCli.pqStateOf_recordBytes]
      simpa only [Swarm.Phase0WholeFunctionBridge.sessionToRecordRec,
        Swarm.Phase0WholeFunctionBridge.sessionToSessionRec, s_new] using hooo₁
    · rw [b.rec_other p hpb] at hp
      exact hinv.oooAll p rec hp
  have hrem_isSome : s_new.state.remoteIdentity.isSome = true := by
    have h1 := (Symbolic.Swarm.CREF.Cli.pqSession_version_and_remote_of_wfPqFor hwfSt' rfl).2
    simpa [hs_new_eq] using h1
  have hsteady_new :
      (recordBytes (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec s_new)).length < 2 ^ 32 - 2 ^ 20 →
      Symbolic.Proofs.Keygen.SlotEnv.SteadyRecordCanonKg
        (recordBytes (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec s_new)) := by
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
    (by simp [ev, runEventOfKg, hbob]) (by simp [ev, runEventOfKg, hcmd])
    (by simp [ev, runEventOfKg])
    (by simp [ev, runEventOfKg, DY.Libsignal.Composed.Refinement.Keygen.runInputKg, hcmd, hstdin]) hq
  exact ⟨hrec_old, hrec_new, hoooAll', hsteady_new, hkyb_and_bk.1, hkyb_and_bk.2, b.deq_bob⟩

/-- Shared direct-`ExplainsKeygen` post-boot matching-session pre-key promote `recv` slot for
arbitrary `0 ≤ nA, nB ≤ 100` and arbitrary `ValidAddressPair ks.aliceAddr ks.bobAddr`. -/
theorem recv_prekey_prom_step_explained {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation}
    (hcontracts : DY.Libsignal.Composed.Refinement.Keygen.ExternContractsHoldKeygen interp)
    (hmatch : RealPrimsMatchKg interp)
    (hpost : PostBootCliCorrectFor Rel)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {kb : KeygenBoot Rel ks}
    {t : CliTurnKg} {evs : List CliEventKg} {accepted : List HwBytes}
    {c : CliCallKg} {peer : Address} {body : HwBytes} {i : Inputs}
    {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
    {stB : PqParty} {x : RecordExtras} {g_s : GhostState HwBytes} {q : PreKeyFields}
    (hstep : StepInvKg interp ks kb t evs accepted)
    (hvc : ValidCallKeygen ks kb.rawDirB t c)
    (hbob : c.party = ks.bob)
    (hcmd : c.cmd = .recv peer)
    (hstdin : c.stdin = wirePrekeyTag :: body)
    (hin : InputsForKg c (t.dirs c.party) i)
    (hrun : Rel i (some (.exited code out files)))
    (hB : PartyInvFor interp realPEParams ks accepted ks.bob stB (t.dirs ks.bob))
    (hsess : stB.session = some (x, g_s))
    (hq : parsePreKey body = some q)
    (hmatch_q : PqFieldsMatch x g_s q) :
    StepInvKg interp ks kb (t.after ks c code out files)
      (evs ++ [.run (runEventOfKg c (some (code, out)))]) accepted ∨
    ∃ g ss vis,
      ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs ∧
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
    have hTryFrom : SignalMessage.tryFrom protoSignalCodec q.message = .ok q.inner :=
      (parsePreKey_props hq).2.2.2.2.1
    have hrec_old_c : t.records ks ev.party =
        some (recordBytes (sessionToRecordRecPending (pqSession x g_s))) := by
      simpa [ev, runEventOfKg, hbob] using hrec_old
    rcases Symbolic.Proofs.Keygen.SlotRecvW.try_extend_signalMsg_witness_kg
        (peer := peer) (out := out)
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
