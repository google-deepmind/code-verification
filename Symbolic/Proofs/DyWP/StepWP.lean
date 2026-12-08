/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.AddressParamDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Spec -- proof-setup: allow-public-import
public import Symbolic.Specifications.Refinement.ElfBinding
public import Symbolic.Proofs.DyWP.FsBootEnv -- proof-setup: allow-public-import
public import Symbolic.Proofs.DyWP.TraceWP -- proof-setup: allow-public-import
public import Symbolic.Proofs.Keygen.PqPartyInvN -- proof-setup: allow-public-import
public import Symbolic.Proofs.Keygen.SlotEnv -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecordBytesInj -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepCommonPure
import Symbolic.Proofs.Swarm.CREF.StateFaithfulMoves

/-!
# Shared CLI Slot & `StepInvAtKg` Transition Combinators (`DyWP.StepWP`)

Compact continuation-style transition lemmas shared across `RefinementKeygen`, `SlotInit`,
`SlotSend`, `SlotRecvW`, `SlotRecvProm`, and `SlotRecvNo`:
1. `caller_ctx_of_pqDirInvFor` / `pqDirInvFor_update_party` / `pqDirInvFor_after_reject_odeq`:
   single-call caller extraction, directory update, and reject closure.
2. `reachablePqxdhSessionFor_of_send` / `reachablePqxdhSessionFor_of_recv`:
   `ReachablePqxdhSessionFor` lifts across `SessionState.messageEncrypt` and `tryDecryptFromRecord`.
3. `markKyberUsed_removeOpk_partyInvFor`: unified Bob `markKyberUsed` + `removeOpk` transition
   (shared by `RefinementKeygen` and `SlotRecvNo`).
4. `recInv_extract_stateRel` / `not_isCurrentSnapshot_of_step_stateLoad_true`:
   trace-level `StepInvAtKg` record-coupling and snapshot-linearity bridges.
-/

set_option autoImplicit false

public section

namespace Symbolic.Proofs.DyWP.StepWP

open scoped DY.Libsignal.Composed
open CryptoGames.LibsignalSession (GhostState IdentityKey Params SessionState SignalMessage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.E2E (
  PEParams PreKeyMessageFields RecordExtras djbKey encodeRecordUnderExtras pqxdhSpqrSession
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession (
  Address Cmd DirReadEquiv Inputs Outcome OutcomeDirReadEquiv PqKyberKey PqParty bundleDir
  filesOf isPublicPath markKyberUsed realPEParams removeOpk
)
open DY (ExecTrace Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (Ghost OpaqueSymbolSemantics Step gamma)
open DY.Libsignal.Composed.Refinement.Cli (DirectorySnapshot ValidCliAddress addrOfPair peerOfPair)
open DY.Libsignal.Composed.Refinement.Keygen (
  BobCallAllowedKg CliCallKg CliTurnKg FilesBoundedKg InputsForKg KeygenSetup KeygenSetupWF
  keygenIkSec keygenLrKyberNonce keygenLrKyberSeed keygenOpkSec keygenOtKyberNonce
  keygenOtKyberSeed realOpaqueSem scrubDir
)
open DY.Libsignal.Rust (RecordRec recordBytes)
open DY.Libsignal.TripleRatchet (TRState)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor ReachablePqxdhSessionFor addrOfParty encodeDirFor pqInputsFor
  pqxdhSessionParamsFor
)
open Symbolic.Proofs.Keygen.PqPartyInvN (
  coinsOfParty coinsOfParty_bob encodeDirForAddrs expectedKyberKey
  partyPublicMatches_of_agree_public validCliAddress_of_peerOfPair
)
open Symbolic.Proofs.Keygen.SlotEnv (
  PartyInvFor PqBobInvFor PqDirInvFor pqDirInvFor_after_reject
)

/-! ## 1. Caller Context, Reject Closure, & `PqDirInvFor` Update -/

theorem caller_ctx_of_pqDirInvFor {interp : ExternInterpretation} {ks : KeygenSetup}
    (hwf : KeygenSetupWF ks) {t : CliTurnKg} {accepted : List HwBytes}
    (hdir : PqDirInvFor interp realPEParams ks t accepted)
    {c : CliCallKg} (hbnd : FilesBoundedKg (t.dirs c.party))
    (hbo : BobCallAllowedKg ks t c) (hparty : c.party = ks.alice ∨ c.party = ks.bob) :
    ∃ st : PqParty,
      PartyInvFor interp realPEParams ks accepted c.party st (t.dirs c.party) ∧
      addrOfParty ks.aliceAddr ks.bobAddr st.party = addrOfPair ks.alice ks.aliceAddr ks.bobAddr c.party ∧
      addrOfParty ks.aliceAddr ks.bobAddr st.party.other = peerOfPair ks.alice ks.aliceAddr ks.bobAddr c.party ∧
      ValidCliAddress (addrOfParty ks.aliceAddr ks.bobAddr st.party.other) ∧
      PqxdhPartyInSpecDomainFor realPEParams ks.aliceAddr ks.bobAddr st ∧
      (∃ k_lr seen_lr, st.kyberLastResort = [(1#32, k_lr, seen_lr)]) ∧
      DirReadEquiv (t.dirs c.party)
        (filesOf (encodeDirForAddrs realPEParams
          (addrOfParty ks.aliceAddr ks.bobAddr st.party)
          (addrOfParty ks.aliceAddr ks.bobAddr st.party.other) st)) := by
  have hP_ex : ∃ st, PartyInvFor interp realPEParams ks accepted c.party st (t.dirs c.party) := by
    rcases hparty with hca | hcb
    · rw [hca]; exact hdir.1
    · have hboF : t.bobOff = false := by
        cases h : t.bobOff
        · rfl
        · exact absurd hcb (hbo h)
      obtain ⟨stB, hB⟩ := hdir.2.1
      rw [hboF] at hB; unfold PqBobInvFor at hB
      simp only [Bool.false_eq_true, ↓reduceIte] at hB
      exact ⟨stB, hcb ▸ hB⟩
  obtain ⟨st, hP⟩ := hP_ex
  obtain ⟨hmy_eq, hpr_eq⟩ := Symbolic.Proofs.DyWP.FsBootEnv.addrOfParty_eq_addrOfPair hP.party_eq
  have hpeer_valid : ValidCliAddress (addrOfParty ks.aliceAddr ks.bobAddr st.party.other) := by
    rw [hpr_eq]; exact validCliAddress_of_peerOfPair hwf c.party
  have hklr_ex : ∃ k_lr seen_lr, st.kyberLastResort = [(1#32, k_lr, seen_lr)] := by
    have hklr := hP.kyberLastResort_inv
    rcases coinsOfParty ks c.party with ⟨_, _⟩
    obtain ⟨seen, hklr_eq, _⟩ := hklr; exact ⟨_, seen, hklr_eq⟩
  exact ⟨st, hP, hmy_eq, hpr_eq, hpeer_valid,
    Symbolic.Proofs.DyWP.FsBootEnv.wfPqFor_of_partyInvFor_cap hwf hP hbnd, hklr_ex,
    by rw [hmy_eq, hpr_eq]; exact hP.dir_read_equiv⟩

theorem partyInvFor_alice_accepted_mono {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted accepted' : List HwBytes}
    {stA : PqParty} {d : DirectorySnapshot}
    (hA : PartyInvFor interp P ks accepted ks.alice stA d) :
    PartyInvFor interp P ks accepted' ks.alice stA d :=
  { party_eq := hA.party_eq, me_eq := hA.me_eq, peerId_eq := hA.peerId_eq,
    signed_eq := hA.signed_eq, oneTime_len := hA.oneTime_len,
    oneTime_entries := hA.oneTime_entries, kyberOneTime_len := hA.kyberOneTime_len,
    kyberOneTime_entries := hA.kyberOneTime_entries,
    kyberLastResort_inv := by
      obtain ⟨seen, h1, h2, _⟩ := hA.kyberLastResort_inv
      exact ⟨seen, h1, h2, fun h => absurd h hwf.1⟩,
    session_reach := hA.session_reach, dir_read_equiv := hA.dir_read_equiv,
    public_matches := hA.public_matches }

theorem pqDirInvFor_update_party {interp : ExternInterpretation} {P : PEParams}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {t : CliTurnKg} {accepted accepted' : List HwBytes} {c : CliCallKg}
    {code : Nat} {out : HwBytes} {files : DirectorySnapshot} {st' : PqParty}
    (hdir : PqDirInvFor interp P ks t accepted)
    (hbo : BobCallAllowedKg ks t c) (hparty : c.party = ks.alice ∨ c.party = ks.bob)
    (hbo_eq : (t.after ks c code out files).bobOff = t.bobOff)
    (hP' : PartyInvFor interp P ks accepted' c.party st' (scrubDir files))
    (haccA : c.party = ks.alice → accepted' = accepted) :
    PqDirInvFor interp P ks (t.after ks c code out files) accepted' := by
  rcases hparty with hca | hcb
  · have hacc_eq := haccA hca; subst hacc_eq
    refine ⟨⟨st', by simpa [CliTurnKg.after, hca] using hP'⟩, ?_, fun q hqa hqb => by
        simpa [CliTurnKg.after, hca, hqa] using hdir.2.2 q hqa hqb⟩
    rw [hbo_eq]; simpa [CliTurnKg.after, hca, hwf.1.symm] using hdir.2.1
  · have hboF : t.bobOff = false := by
      cases h : t.bobOff
      · rfl
      · exact absurd hcb (hbo h)
    refine ⟨?_, ⟨st', ?_⟩, fun q hqa hqb => by
        simpa [CliTurnKg.after, hcb, hqb] using hdir.2.2 q hqa hqb⟩
    · obtain ⟨stA, hA⟩ := hdir.1
      exact ⟨stA, by simpa [CliTurnKg.after, hcb, hwf.1] using partyInvFor_alice_accepted_mono hwf hA⟩
    · unfold PqBobInvFor; rw [hbo_eq, hboF]; simpa [CliTurnKg.after, hcb] using hP'

theorem pqDirInvFor_after_reject_odeq {interp : ExternInterpretation}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks)
    {t : CliTurnKg} {accepted : List HwBytes} {c : CliCallKg} {i : Inputs}
    {st : PqParty} {cmd : Cmd} {refExtra : List (String × HwBytes)}
    {coins stdin out : HwBytes} {c₁ code : Nat} {files : DirectorySnapshot}
    {k_lr : PqKyberKey} {seen_lr : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (hdir : PqDirInvFor interp realPEParams ks t accepted)
    (hbo : BobCallAllowedKg ks t c) (hparty : c.party = ks.alice ∨ c.party = ks.bob)
    (hpeer : ValidCliAddress (addrOfParty ks.aliceAddr ks.bobAddr st.party.other))
    (hklr : st.kyberLastResort = [(1#32, k_lr, seen_lr)])
    (hdeq_d : DirReadEquiv (t.dirs c.party)
      (filesOf (encodeDirForAddrs realPEParams
        (addrOfParty ks.aliceAddr ks.bobAddr st.party)
        (addrOfParty ks.aliceAddr ks.bobAddr st.party.other) st)))
    (hin : InputsForKg c (t.dirs c.party) i)
    (hreg_re : Symbolic.Swarm.CREF.Cli.RegularFileList refExtra)
    (hhead_re : ∀ f ∈ refExtra, (Arm64.normalizePath f.1).head? = some bundleDir)
    (hreg_cb : Symbolic.Swarm.CREF.Cli.RegularFileList c.bundle)
    (hhead_cb : ∀ f ∈ c.bundle, (Arm64.normalizePath f.1).head? = some bundleDir)
    (hc₁ : c₁ ≠ 0)
    (hodeq : OutcomeDirReadEquiv
      (filesOf (pqInputsFor realPEParams ks.aliceAddr ks.bobAddr st cmd refExtra coins stdin).files)
      (filesOf i.files)
      (.exited c₁ [] (filesOf (pqInputsFor realPEParams ks.aliceAddr ks.bobAddr st cmd refExtra coins stdin).files))
      (.exited code out files)) :
    ∃ accepted', PqDirInvFor interp realPEParams ks (t.after ks c code out files) accepted' := by
  obtain ⟨hcode, hdeq_r, hpub_r⟩ := Symbolic.Proofs.DyWP.FsBootEnv.scrubDir_after_reject
    realPEParams ks.aliceAddr ks.bobAddr hpeer hklr hdeq_d hin hreg_re hhead_re hreg_cb hhead_cb hodeq
  exact ⟨accepted, pqDirInvFor_after_reject hwf (hcode ▸ hc₁) hparty hdir hbo hdeq_r hpub_r⟩

/-! ## 2. `ReachablePqxdhSessionFor` Lifts Across `send` and `recv` -/

private theorem encodeRecordUnderExtras_eq_of_session_eq {x : RecordExtras}
    {g₀ g_s : GhostState HwBytes} (hs : g₀.session = g_s.session) :
    encodeRecordUnderExtras (fun _ => x) g₀ = encodeRecordUnderExtras (fun _ => x) g_s := by
  rw [Symbolic.Swarm.CREF.Cli.encodeRecordX_eq_encodeRecord_pqSession,
      Symbolic.Swarm.CREF.Cli.encodeRecordX_eq_encodeRecord_pqSession]
  apply congrArg (fun sess => CryptoVerification.E2E.Record.encodeRecord ⟨some sess⟩)
  simp [Symbolic.Swarm.CREF.Cli.pqSession, hs]

theorem reachablePqxdhSessionFor_of_send {aA aB : Address} {st : PqParty}
    {x : RecordExtras} {g_s : GhostState HwBytes} {pt coins : HwBytes}
    {inner : SignalMessage} {s' : CryptoGames.LibsignalSession.SessionState HwBytes}
    (hwf_st : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    (hsess : st.session = some (x, g_s))
    (hsp : SessionState.messageEncrypt realPEParams.C protoSignalCodec
      (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParamsFor realPEParams aA aB).sendAddrs g_s.party)
      pt coins g_s.session = (.ok inner, s')) :
    (∃ g₁, ReachablePqxdhSessionFor realPEParams aA aB st.me x g₁ ∧
      g₁.party = g_s.party ∧ g₁.session = s') ∧ g_s.party = st.party := by
  obtain ⟨⟨g₀, hR₀, hp₀, hs₀⟩, hgp, hlen31⟩ := hwf_st.1 x g_s hsess
  have hlen31_g0 : (encodeRecordUnderExtras (fun _ => x) g₀).length < 2 ^ 31 := by
    rwa [encodeRecordUnderExtras_eq_of_session_eq hs₀]
  have hsp₀ : SessionState.messageEncrypt realPEParams.C protoSignalCodec
      (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParamsFor realPEParams aA aB).sendAddrs g₀.party)
      pt coins g₀.session = (.ok inner, s') := by rwa [hp₀, hs₀]
  have hC : (pqxdhSessionParamsFor realPEParams aA aB).C = realPEParams.C := rfl
  have hcodec : (pqxdhSessionParamsFor realPEParams aA aB).codec = protoSignalCodec := rfl
  have hspqr : (pqxdhSessionParamsFor realPEParams aA aB).spqr = pqxdhSpqrSession realPEParams := rfl
  refine ⟨⟨((pqxdhSessionParamsFor realPEParams aA aB).send g₀ pt coins).1,
    .send pt coins hR₀ hlen31_g0, ?_, ?_⟩, hgp⟩
  · unfold Params.send; rw [hC, hcodec, hspqr, hsp₀]; exact hp₀
  · unfold Params.send; rw [hC, hcodec, hspqr, hsp₀]

theorem reachablePqxdhSessionFor_of_recv {aA aB : Address} {st : PqParty}
    {x : RecordExtras} {g_s : GhostState HwBytes} {body pt : HwBytes} {rc : BitVec 256}
    {msg : SignalMessage} {s' : CryptoGames.LibsignalSession.SessionState HwBytes}
    (hwf_st : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    (hsess : st.session = some (x, g_s))
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok msg)
    (hdec : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParamsFor realPEParams aA aB).expectedAddrs g_s.party)
      msg .whisper rc g_s.session = (.ok pt, s')) :
    (∃ g₁, ReachablePqxdhSessionFor realPEParams aA aB st.me x g₁ ∧
      g₁.party = g_s.party ∧ g₁.session = s') ∧ g_s.party = st.party := by
  obtain ⟨⟨g₀, hR₀, hp₀, hs₀⟩, hgp, hlen31⟩ := hwf_st.1 x g_s hsess
  have hlen31_g0 : (encodeRecordUnderExtras (fun _ => x) g₀).length < 2 ^ 31 := by
    rwa [encodeRecordUnderExtras_eq_of_session_eq hs₀]
  have hdec₀ : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParamsFor realPEParams aA aB).expectedAddrs g₀.party)
      msg .whisper rc g₀.session = (.ok pt, s') := by rwa [hp₀, hs₀]
  let idx := g₀.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)
  let trip := match idx with
    | some j => (g₀.chainEpochs.getD j 0, g₀.chainEpochs, g₀.epoch)
    | none => (g₀.epoch + 1, g₀.chainEpochs ++ [g₀.epoch + 1], g₀.epoch + 1)
  let g₁ : GhostState HwBytes :=
    { g₀ with
        session := s',
        epoch := trip.2.2,
        chainEpochs := trip.2.1.drop (trip.2.1.length - s'.receiverChains.length) }
  have hrecv : (pqxdhSessionParamsFor realPEParams aA aB).receive g₀ body rc =
      some (g₁, trip.1, msg.counter.toNat + 1, pt) := by
    unfold Params.receive
    rw [show (pqxdhSessionParamsFor realPEParams aA aB).codec = protoSignalCodec from rfl, htry]
    dsimp only
    rw [show (pqxdhSessionParamsFor realPEParams aA aB).C = realPEParams.C from rfl,
        show (pqxdhSessionParamsFor realPEParams aA aB).spqr = pqxdhSpqrSession realPEParams from rfl,
        hdec₀]
    rfl
  exact ⟨⟨g₁, .recv hR₀ hlen31_g0 hrecv, hp₀, rfl⟩, hgp⟩

/-! ## 3. Unified Bob `markKyberUsed` + `removeOpk` Invariant Preservation -/

private theorem mem_of_lookup_eq_some_wp {α : Type} {l : List (BitVec 32 × α)} {id : BitVec 32}
    {v : α} (h : List.lookup id l = some v) : (id, v) ∈ l := by
  induction l with
  | nil => cases h
  | cons hd tl ih =>
    simp only [List.lookup] at h
    cases hbeq : (id == hd.1) with
    | true =>
      rw [hbeq] at h; cases Option.some.inj h
      have heq : id = hd.1 := eq_of_beq hbeq
      exact heq ▸ List.mem_cons_self
    | false =>
      rw [hbeq] at h; exact List.mem_cons_of_mem _ (ih h)

private theorem nodup_map_fst_of_entries {α : Type} {l : List (BitVec 32 × α)} {n : Nat} (base : Nat)
    (hlen : l.length = n) (hn : n ≤ 100) (_hbase : base ≤ 2)
    (hent : ∀ k < n, ∃ v, l[k]? = some (BitVec.ofNat 32 (k + base), v)) :
    (l.map Prod.fst).Nodup := by
  rw [List.nodup_iff_getElem?_ne_getElem?]
  intro i j hij hj heq
  have hj' : j < n := by simpa [List.length_map, hlen] using hj
  obtain ⟨_, hi_e⟩ := hent i (Nat.lt_trans hij hj')
  obtain ⟨_, hj_e⟩ := hent j hj'
  rw [List.getElem?_map, List.getElem?_map, hi_e, hj_e] at heq
  have hbv : BitVec.ofNat 32 (i + base) = BitVec.ofNat 32 (j + base) := Option.some.inj heq
  have htn := congrArg BitVec.toNat hbv
  simp only [BitVec.toNat_ofNat] at htn; omega

theorem markKyberUsed_removeOpk_partyInvFor {interp : ExternInterpretation}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {accepted : List HwBytes}
    {stB st1 : PqParty} {m : PreKeyMessageFields}
    {x' : RecordExtras} {g' : GhostState HwBytes} {d : DirectorySnapshot}
    (hB : PartyInvFor interp realPEParams ks accepted ks.bob stB d)
    (hspk : m.spkId = 1#32) (htrust : stB.trusts ⟨⟨m.idPub⟩⟩ = true)
    (hmk : markKyberUsed stB m = some st1)
    (hreach' : ReachablePqxdhSessionFor realPEParams ks.aliceAddr ks.bobAddr stB.me x' g')
    (hg'_party : g'.party = stB.party) :
    let st' : PqParty := { removeOpk st1 m with peerId := some ⟨⟨m.idPub⟩⟩, session := some (x', g') }
    let accepted' : List HwBytes := if m.kpkId = 1#32 then accepted ++ [djbKey m.baseKey] else accepted
    st'.party = stB.party ∧
    (∃ seen', st'.kyberLastResort = [(1#32, expectedKyberKey (keygenIkSec ks.coinsB)
      (keygenLrKyberSeed ks.coinsB) (keygenLrKyberNonce ks.coinsB), seen')]) ∧
    ((st'.signed.map Prod.fst).Nodup ∧ (st'.oneTime.map Prod.fst).Nodup ∧
      (st'.kyberOneTime.map Prod.fst).Nodup ∧ (st'.kyberLastResort.map Prod.fst).Nodup) ∧
    (∀ f ∈ encodeDirFor realPEParams ks.aliceAddr ks.bobAddr stB,
      ∃ g ∈ encodeDirFor realPEParams ks.aliceAddr ks.bobAddr st',
        Arm64.normalizePath f.1 = Arm64.normalizePath g.1) ∧
    (∀ kidx < ks.nB,
      (∃ ky, st'.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky)) →
      (∃ ky₀, stB.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky₀)) ∧
        BitVec.ofNat 32 (kidx + 2) ≠ m.kpkId) ∧
    (∀ oidx < ks.nB,
      (∃ sk, st'.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk)) →
      (∃ sk₀, stB.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk₀)) ∧
        m.opkId ≠ some (BitVec.ofNat 32 (oidx + 1))) ∧
    (∀ d₀ : DirectorySnapshot,
      DirReadEquiv d₀
        (filesOf (encodeDirForAddrs realPEParams
          (addrOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob)
          (peerOfPair ks.alice ks.aliceAddr ks.bobAddr ks.bob) st')) →
      (∀ path, isPublicPath path = true → d₀ path = d path) →
      PartyInvFor interp realPEParams ks accepted' ks.bob st' d₀) := by
  intro st' accepted'
  have hcoinsB := coinsOfParty_bob hwf.1
  have hpeer_eq : some (⟨⟨m.idPub⟩⟩ : IdentityKey) = stB.peerId := by
    rw [hB.peerId_eq, Symbolic.Proofs.DyWP.FsBootEnv.peerId_eq_of_trusts hB.peerId_eq htrust]
  obtain ⟨seen₀, hklr₀, hspk₀, hacc₀⟩ := by
    have h1 := hB.kyberLastResort_inv; rw [hcoinsB] at h1; exact h1
  have hkot_len₀ : stB.kyberOneTime.length = ks.nB := by have h1 := hB.kyberOneTime_len; rwa [hcoinsB] at h1
  have hkot_ent₀ := by have h1 := hB.kyberOneTime_entries; rw [hcoinsB] at h1; exact h1
  have hot_len₀ : stB.oneTime.length = ks.nB := by have h1 := hB.oneTime_len; rwa [hcoinsB] at h1
  have hot_ent₀ := by have h1 := hB.oneTime_entries; rw [hcoinsB] at h1; exact h1
  have hlr_branch :
      (match List.lookup m.kpkId stB.kyberLastResort with
       | none => none
       | some (_, seen) =>
         if 37 * seen.length > CryptoVerification.SignalSession.fileCapBytes ∨ (m.spkId, m.baseKey) ∈ seen then none
         else some { stB with kyberLastResort := stB.kyberLastResort.map fun x =>
           if x.1 = m.kpkId then (x.1, x.2.1, x.2.2 ++ [(m.spkId, m.baseKey)]) else (x.1, x.2.1, x.2.2) }) = some st1 →
      m.kpkId = 1#32 ∧
      st1 = { stB with kyberLastResort := [(1#32, expectedKyberKey (keygenIkSec ks.coinsB)
        (keygenLrKyberSeed ks.coinsB) (keygenLrKyberNonce ks.coinsB), seen₀ ++ [(1#32, m.baseKey)])] } := by
    intro h
    rw [hklr₀] at h; simp only [List.lookup] at h
    cases h1 : m.kpkId == 1#32
    · simp [h1] at h
    · have hk1 : m.kpkId = 1#32 := eq_of_beq h1
      simp only [h1, hspk] at h; split_ifs at h
      injection h with hst1; exact ⟨hk1, by rw [← hst1]; simp [hk1]⟩
  have hst1_cases :
      (m.kpkId ≠ 1#32 ∧
        st1 = { stB with kyberOneTime := stB.kyberOneTime.map fun (i, k) =>
          if i = m.kpkId then (i, none) else (i, k) }) ∨
      (m.kpkId = 1#32 ∧
        st1 = { stB with kyberLastResort := [(1#32, expectedKyberKey (keygenIkSec ks.coinsB)
          (keygenLrKyberSeed ks.coinsB) (keygenLrKyberNonce ks.coinsB), seen₀ ++ [(1#32, m.baseKey)])] }) := by
    unfold markKyberUsed at hmk
    cases hlk : List.lookup m.kpkId stB.kyberOneTime with
    | none => simp only [hlk] at hmk; exact Or.inr (hlr_branch hmk)
    | some opt =>
      cases opt with
      | none => simp only [hlk] at hmk; exact Or.inr (hlr_branch hmk)
      | some ky =>
        rw [hlk] at hmk; simp only [Option.some.injEq] at hmk
        obtain ⟨kidx, hkidx_len, hkidx_eq⟩ := List.getElem_of_mem (mem_of_lookup_eq_some_wp hlk)
        have hkidx : kidx < ks.nB := hkot_len₀ ▸ hkidx_len
        have hget : stB.kyberOneTime[kidx]? = some (m.kpkId, some ky) := by
          rw [List.getElem?_eq_getElem hkidx_len, hkidx_eq]
        have hk_id : m.kpkId = BitVec.ofNat 32 (kidx + 2) := by
          rcases hkot_ent₀ kidx hkidx with hs | hn <;> rw [hget] at *
          · exact (Prod.mk.inj (Option.some.inj hs)).1
          · cases (Prod.mk.inj (Option.some.inj hn)).2
        refine Or.inl ⟨fun heq => ?_, hmk.symm⟩
        rw [hk_id] at heq
        have hnB : ks.nB ≤ 100 := hwf.2.2.2.1
        have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
  have hrem_f : ∀ s0 : PqParty, (removeOpk s0 m).party = s0.party ∧ (removeOpk s0 m).me = s0.me ∧
      (removeOpk s0 m).signed = s0.signed ∧ (removeOpk s0 m).kyberOneTime = s0.kyberOneTime ∧
      (removeOpk s0 m).kyberLastResort = s0.kyberLastResort ∧
      (removeOpk s0 m).oneTime = match m.opkId with
        | none => s0.oneTime
        | some j => s0.oneTime.map fun (i, k) => if i = j then (i, none) else (i, k) := fun s0 => by
    unfold removeOpk; cases m.opkId <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hrp, hrme, hrsig, hrkot, hrklr, hrot⟩ := hrem_f st1
  have hst'_party : st'.party = stB.party := hrp.trans (by rcases hst1_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
  have hst'_me : st'.me = stB.me := hrme.trans (by rcases hst1_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
  have hst'_signed : st'.signed = stB.signed := hrsig.trans (by rcases hst1_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
  have hst'_ot : st'.oneTime = match m.opkId with
      | none => stB.oneTime
      | some j => stB.oneTime.map fun (i, k) => if i = j then (i, none) else (i, k) := by
    change (removeOpk st1 m).oneTime = _
    rw [hrot]; rcases hst1_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have hst'_kot : st'.kyberOneTime =
      if m.kpkId = 1#32 then stB.kyberOneTime
      else stB.kyberOneTime.map fun (i, k) => if i = m.kpkId then (i, none) else (i, k) := by
    change (removeOpk st1 m).kyberOneTime = _
    rw [hrkot]
    rcases hst1_cases with ⟨hne, rfl⟩ | ⟨heq, rfl⟩
    · simp [hne]
    · simp [heq]
  let seen' := if m.kpkId = 1#32 then seen₀ ++ [(1#32, m.baseKey)] else seen₀
  have hklr' : st'.kyberLastResort = [(1#32, expectedKyberKey (keygenIkSec ks.coinsB)
      (keygenLrKyberSeed ks.coinsB) (keygenLrKyberNonce ks.coinsB), seen')] := by
    change (removeOpk st1 m).kyberLastResort = _
    rw [hrklr]; rcases hst1_cases with ⟨hne, rfl⟩ | ⟨heq, rfl⟩
    · simp [seen', hne, hklr₀]
    · simp [seen', heq]
  have hot_len' : st'.oneTime.length = ks.nB := by
    rw [hst'_ot]; cases m.opkId <;> simp [hot_len₀]
  have hot_ent' : ∀ k < ks.nB,
      st'.oneTime[k]? = some (BitVec.ofNat 32 (k + 1),
        some (CryptoGames.MLKEM.toByteVec 32 (keygenOpkSec ks.coinsB k))) ∨
      st'.oneTime[k]? = some (BitVec.ofNat 32 (k + 1), none) := by
    intro k hk; rw [hst'_ot]
    cases m.opkId with
    | none => exact hot_ent₀ k hk
    | some j =>
      rw [List.getElem?_map]
      rcases hot_ent₀ k hk with hs | hn
      · rw [hs]; simp only [Option.map_some]; split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
      · rw [hn]; simp only [Option.map_some]; split_ifs <;> exact Or.inr rfl
  have hkot_len' : st'.kyberOneTime.length = ks.nB := by
    rw [hst'_kot]; split_ifs <;> simp [hkot_len₀]
  have hkot_ent' : ∀ k < ks.nB,
      st'.kyberOneTime[k]? = some (BitVec.ofNat 32 (k + 2),
        some (expectedKyberKey (keygenIkSec ks.coinsB)
          (keygenOtKyberSeed ks.coinsB k) (keygenOtKyberNonce ks.coinsB k))) ∨
      st'.kyberOneTime[k]? = some (BitVec.ofNat 32 (k + 2), none) := by
    intro k hk; rw [hst'_kot]
    split_ifs
    · exact hkot_ent₀ k hk
    · rw [List.getElem?_map]
      rcases hkot_ent₀ k hk with hs | hn
      · rw [hs]; simp only [Option.map_some]; split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
      · rw [hn]; simp only [Option.map_some]; split_ifs <;> exact Or.inr rfl
  have hot_fst : st'.oneTime.map Prod.fst = stB.oneTime.map Prod.fst := by
    rw [hst'_ot]; cases m.opkId with
    | none => rfl
    | some j => rw [List.map_map]; apply List.map_congr_left; rintro ⟨a, b⟩ _; simp only [Function.comp_def]; split_ifs <;> rfl
  have hkot_fst : st'.kyberOneTime.map Prod.fst = stB.kyberOneTime.map Prod.fst := by
    rw [hst'_kot]; split_ifs
    · rfl
    · rw [List.map_map]; apply List.map_congr_left; rintro ⟨a, b⟩ _; simp only [Function.comp_def]; split_ifs <;> rfl
  have hklr_fst : st'.kyberLastResort.map Prod.fst = stB.kyberLastResort.map Prod.fst := by
    rw [hklr', hklr₀]; rfl
  have hnd' : (st'.signed.map Prod.fst).Nodup ∧ (st'.oneTime.map Prod.fst).Nodup ∧
      (st'.kyberOneTime.map Prod.fst).Nodup ∧ (st'.kyberLastResort.map Prod.fst).Nodup := by
    refine ⟨?_, ?_, ?_, by rw [hklr']; simp⟩
    · have hsig := hB.signed_eq; rw [hcoinsB] at hsig; rw [hst'_signed, hsig]; simp
    · exact nodup_map_fst_of_entries 1 hot_len' hwf.2.2.2.1 (by omega) fun k hk => by
        rcases hot_ent' k hk with h | h <;> exact ⟨_, h⟩
    · exact nodup_map_fst_of_entries 2 hkot_len' hwf.2.2.2.1 (by omega) fun k hk => by
        rcases hkot_ent' k hk with h | h <;> exact ⟨_, h⟩
  have hpaths := Symbolic.Proofs.DyWP.FsBootEnv.same_paths_of_session_update realPEParams ks.aliceAddr ks.bobAddr
    stB st' hst'_party hpeer_eq (Or.inr rfl) (by rw [hst'_signed]) hot_fst hkot_fst hklr_fst
  have hkot_pres : ∀ kidx < ks.nB,
      (∃ ky, st'.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky)) →
      (∃ ky₀, stB.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky₀)) ∧
        BitVec.ofNat 32 (kidx + 2) ≠ m.kpkId := by
    intro kidx hkidx ⟨ky, hget⟩
    have hnB : ks.nB ≤ 100 := hwf.2.2.2.1
    rw [hst'_kot] at hget
    by_cases h1 : m.kpkId = 1#32
    · simp only [h1, ↓reduceIte] at hget
      exact ⟨⟨ky, hget⟩, fun heq => by rw [h1] at heq; have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega⟩
    · simp only [h1, ↓reduceIte, List.getElem?_map] at hget
      rcases hkot_ent₀ kidx hkidx with hs | hn
      · rw [hs, Option.map_some] at hget; dsimp only at hget
        split_ifs at hget with heq
        · cases (Prod.mk.inj (Option.some.inj hget)).2
        · exact ⟨⟨_, hs⟩, heq⟩
      · rw [hn, Option.map_some] at hget; dsimp only at hget
        split_ifs at hget <;> cases (Prod.mk.inj (Option.some.inj hget)).2
  have hot_pres : ∀ oidx < ks.nB,
      (∃ sk, st'.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk)) →
      (∃ sk₀, stB.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk₀)) ∧
        m.opkId ≠ some (BitVec.ofNat 32 (oidx + 1)) := by
    intro oidx hoidx ⟨sk, hget⟩; rw [hst'_ot] at hget
    cases hop : m.opkId with
    | none => rw [hop] at hget; exact ⟨⟨sk, hget⟩, by simp⟩
    | some j =>
      rw [hop, List.getElem?_map] at hget
      rcases hot_ent₀ oidx hoidx with hs | hn
      · rw [hs, Option.map_some] at hget; dsimp only at hget
        split_ifs at hget with heq
        · cases (Prod.mk.inj (Option.some.inj hget)).2
        · exact ⟨⟨_, hs⟩, fun h => heq (Option.some.inj h).symm⟩
      · rw [hn, Option.map_some] at hget; dsimp only at hget
        split_ifs at hget <;> cases (Prod.mk.inj (Option.some.inj hget)).2
  refine ⟨hst'_party, ⟨seen', hklr'⟩, hnd', hpaths, hkot_pres, hot_pres, fun d₀ hdeq_d0 hpub_d0 => ?_⟩
  refine
    { party_eq := hst'_party.trans hB.party_eq
      me_eq := hst'_me.trans hB.me_eq
      peerId_eq := hpeer_eq.trans hB.peerId_eq
      signed_eq := hst'_signed.trans hB.signed_eq
      oneTime_len := by rw [hcoinsB]; exact hot_len'
      oneTime_entries := by rw [hcoinsB]; exact hot_ent'
      kyberOneTime_len := by rw [hcoinsB]; exact hkot_len'
      kyberOneTime_entries := by rw [hcoinsB]; exact hkot_ent'
      kyberLastResort_inv := by
        rw [hcoinsB]; refine ⟨seen', hklr', ?_, fun _ bk => ?_⟩
        · intro q hq; dsimp only [seen'] at hq; split_ifs at hq
          · rcases List.mem_append.mp hq with h1 | h2
            · exact hspk₀ q h1
            · rw [List.mem_singleton.mp h2]
          · exact hspk₀ q hq
        · dsimp only [accepted', seen']; split_ifs
          · simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, true_and]
            constructor
            · rintro (hmem | rfl)
              · obtain ⟨v, rfl, hv⟩ := (hacc₀ rfl bk).mp hmem; exact ⟨v, rfl, Or.inl hv⟩
              · exact ⟨m.baseKey, rfl, Or.inr rfl⟩
            · rintro ⟨v, rfl, hv | rfl⟩
              · exact Or.inl ((hacc₀ rfl _).mpr ⟨v, rfl, hv⟩)
              · exact Or.inr rfl
          · exact hacc₀ rfl bk
      session_reach := fun x0 g0 hs0 => by
        injection hs0 with hp0; injection hp0 with hx0 hg0; subst hx0; subst hg0
        rw [hst'_me, hst'_party]; exact ⟨⟨g', hreach', rfl, rfl⟩, hg'_party⟩
      dir_read_equiv := hdeq_d0
      public_matches := by
        have hpm := hB.public_matches; rw [hcoinsB] at hpm ⊢
        exact (partyPublicMatches_of_agree_public hpub_d0).mpr hpm }

/-! ## 4. Trace-Level `StepInvAtKg` Record & Snapshot Helpers -/

theorem recInv_extract_stateRel {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {st₀ : TRState} {rr : RecordRec}
    {s_old : CryptoGames.LibsignalSessionApi.Session HwBytes}
    (hrr_or : recordBytes rr = recordBytes (Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending s_old) ∨
      ∃ rr₁, recordBytes rr₁ = recordBytes (Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending s_old) ∧
        rr = { rr₁ with previous := [] })
    (hrel_rr : Symbolic.Swarm.CREF.TR.StateRel interp S g st₀ rr) :
    Symbolic.Swarm.CREF.TR.StateRel interp S g st₀
      (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec s_old) ∧
    rr.current.receiverChains =
      (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec s_old).current.receiverChains := by
  have hcur_norm : Symbolic.Swarm.CREF.TR.normPendingS rr.current =
      Symbolic.Swarm.CREF.TR.normPendingS (Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending s_old).current := by
    rcases hrr_or with h | ⟨_, h, rfl⟩ <;>
      exact congrArg RecordRec.current (Symbolic.Swarm.CREF.TR.recordBytes_injective h)
  have hrel_pend : Symbolic.Swarm.CREF.TR.StateRel interp S g st₀
      (Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending s_old) := by
    refine ⟨rfl, ?_⟩
    have heq_er : Symbolic.Swarm.CREF.TR.eraseSkipped (Symbolic.Swarm.CREF.TR.eraseUnmodelled rr.current) =
        Symbolic.Swarm.CREF.TR.eraseSkipped (Symbolic.Swarm.CREF.TR.eraseUnmodelled
          (Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending s_old).current) := by
      have hcur' := congrArg (fun x => Symbolic.Swarm.CREF.TR.eraseSkipped
        (Symbolic.Swarm.CREF.TR.eraseUnmodelled x)) hcur_norm
      simpa [Symbolic.Swarm.CREF.TR.normPendingS, Symbolic.Swarm.CREF.TR.eraseUnmodelled] using hcur'
    rw [← heq_er]; exact hrel_rr.2
  refine ⟨(Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.stateRel_sessionToRecordRecPending_iff
      interp S g st₀ s_old).mp hrel_pend, ?_⟩
  simpa [Symbolic.Swarm.CREF.TR.normPendingS, Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending,
    Swarm.Phase0WholeFunctionBridge.sessionToRecordRec,
    Swarm.Phase0WholeFunctionBridge.sessionToSessionRec] using
    congrArg DY.Libsignal.Rust.SessionRec.receiverChains hcur_norm

private theorem isSome_run_bind_pure_eq {α : Type} (m : DY.Traceful α) (tr : ExecTrace) :
    ((do let _ ← m; pure () : DY.Traceful Unit).run tr).1.isSome = (m.run tr).1.isSome := by
  change ((m >>= fun _ => Pure.pure ()).run tr).1.isSome = _
  rw [Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.run_bind_fst]
  cases h : (m.run tr).1 <;> simp [DY.Traceful.run_pure]

theorem not_isCurrentSnapshot_of_step_stateLoad_true {s : Step} {p : Participant} {k : Nat}
    {tr₀ tr₁ : ExecTrace} (hload : s.stateLoad? = some (p, k, true))
    (hok : s.ok tr₀ = true) (hle : s.next tr₀ ≤ tr₁) :
    DY.Libsignal.TripleRatchet.isCurrentSnapshot tr₁ k = false := by
  have hmv : ∃ mv, Symbolic.Proofs.DyWP.TraceWP.stepToMove? s = some mv ∧
      mv.stateLoad? = some (p, k, true) ∧ (mv.act.run tr₀).1.isSome = true := by
    cases s <;> simp only [Step.stateLoad?] at hload <;> try cases hload
    · refine ⟨_, rfl, by simp [DY.Libsignal.Composed.Refinement.Move.stateLoad?], ?_⟩
      unfold DY.Libsignal.Composed.Refinement.Move.act; rw [isSome_run_bind_pure_eq]
      exact (Symbolic.Proofs.Keygen.SlotEnv.stepIn_ok DY.Libsignal.TripleRatchet.messageEncrypt.reachability _ tr₀).symm.trans hok
    · refine ⟨_, rfl, by simp [DY.Libsignal.Composed.Refinement.Move.stateLoad?], ?_⟩
      unfold DY.Libsignal.Composed.Refinement.Move.act; rw [isSome_run_bind_pure_eq]
      exact (Symbolic.Proofs.Keygen.SlotEnv.stepIn_ok DY.Libsignal.TripleRatchet.messageDecrypt.reachability _ tr₀).symm.trans hok
    · refine ⟨_, rfl, by simp [DY.Libsignal.Composed.Refinement.Move.stateLoad?], ?_⟩
      unfold DY.Libsignal.Composed.Refinement.Move.act; rw [isSome_run_bind_pure_eq]
      exact (Symbolic.Proofs.Keygen.SlotEnv.stepIn_ok DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability _ tr₀).symm.trans hok
  obtain ⟨mv, hsm, hm_load, hm_ok⟩ := hmv
  have hm_le : mv.next tr₀ ≤ tr₁ := by
    rwa [← Symbolic.Proofs.DyWP.TraceWP.step_next_eq_move_next hsm]
  exact Symbolic.Swarm.CREF.not_isCurrentSnapshot_of_stateLoad_true_ok hm_load hm_ok hm_le

end Symbolic.Proofs.DyWP.StepWP
