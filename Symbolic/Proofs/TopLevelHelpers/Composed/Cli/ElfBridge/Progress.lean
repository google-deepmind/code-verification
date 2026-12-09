/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.Spec -- proof-setup: allow-public-import
public import Symbolic.Proofs.LegacyFromInit.ElfBinding
public import Symbolic.Proofs.SpecLemmas.ElfBindingProofDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.SignalSession.Cli.Parity.FilesExtParity
import LibsignalBinary.Proofs.SignalSession.Cli.Run.Proofs.PksmTryFrom.Model
import Symbolic.Proofs.Refinement.Composed.Cli.ElfRealGuardBridge
import Symbolic.Proofs.Refinement.Composed.Cli.ElfShaGuardBridge
import Symbolic.Proofs.Refinement.Composed.Cli.Model
import Symbolic.Proofs.Refinement.Composed.Cli.ModelB2
import Symbolic.Proofs.Refinement.Composed.Cli.ParD3ModelV2SlotsBase
import Symbolic.Proofs.Refinement.Composed.Cli.ParD3PureGates
import Symbolic.Proofs.Refinement.Composed.Cli.ParD3RpkSlot
import Symbolic.Proofs.Refinement.Composed.Cli.PksmParseEquiv
import Symbolic.Proofs.Swarm.CREF.Cli.DirCodecBridge
import Symbolic.Proofs.Swarm.CREF.Cli.DirInvBridge
import Symbolic.Proofs.Swarm.CREF.Cli.DirStepBridge
import Symbolic.Proofs.Swarm.CREF.Cli.HooksBridge
import Symbolic.Proofs.Swarm.CREF.Cli.ModelRel
import Symbolic.Proofs.Swarm.UA.Assembly
import Symbolic.Proofs.Swarm.UA.SlotInit
import Symbolic.Proofs.Swarm.UA.SlotRecvW
import Symbolic.Proofs.Swarm.UA.SlotRpkNO
import Symbolic.Proofs.Swarm.UA.SlotRpkProm
import Symbolic.Proofs.Swarm.UA.SlotSend
import Symbolic.Proofs.Swarm.UA.Top
import Symbolic.Proofs.Swarm.UA.XlateInv
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.PostB2

/-!
# Whole-Process `CliElfProgressLegacy` Proof (`ElfBridge.Progress`)

Establishes `CliElfProgressLegacy elf` from `CliExtendedElfCorrect elf` by maintaining `PqTurnSim1A`
along reachable `elfRel elf` turns and discharging every `ValidCall` command (`init`, `send`,
and `recv` whisper / pre-key / other) via `OutcomeOrExcusedAbort`.
-/

set_option autoImplicit false

public section

namespace Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Progress

open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.E2E (PEParams initiateTapeLen wirePrekey wireWhisper)
open CryptoVerification.SignalSession (
  CliHooks PqSessionMatches bundleDir encodeDir filesOf partyAddress pqRecvInputs pqSendInputs
  publicBundleOf realPEParams
)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (pksmParse)
open DY.Libsignal.Composed.Refinement (ProtocolSetup ProtocolSetupWF parsePreKeyWire)
open DY.Libsignal.Composed.Refinement.Cli (
  CliElfProgressGuarded CliReachable CliTurn ExternContractsHoldCli FilesVisible HooksMatchPlaced
  InputsEquiv InputsFor ModelAgree PqFieldsMatch PqModelPost PqModelPostB2 PqModelRel
  PqModelRel.of_post StdinBounded ValidCall coinsLen elfRelGuarded initDirs parseBundleFiles peerOf
  pqInitInputsF preKeyOfBody? realCliHooks
)
open DY.Libsignal.Composed.Refinement.Cli.ParD3 (
  PqTurnSim1A bundleTyped_of_parseBundleFiles parsePreKeyWire_wirePrekey_cons
  pqFieldsMatch_iff_pqSessionMatches pqTurnSim1A_clearSession pqTurnSim1A_init
  preKeyOfBody?_some_inv regularFileList_of_bundleFilesFlat wireWhisper_eq_wireWhisperTag
)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open LibsignalBinary.Proofs.Cli.Spec (
  BundleReadWithinCap CliExtendedElfCorrect SessMatchesPm parseBundleDir pkToE? pqInitInputsFRaw
  pqSessionOf
)
open LibsignalBinary.Proofs.SignalSession.Cli.Parity (FilesVisibleRaw LoadableFile)
open Symbolic.Proofs.Refinement.Composed.Cli (pksmParse_parsePreKey_cases)
open Symbolic.Proofs.Refinement.Composed.Cli.ElfRealGuardBridge (
  pqModelPostB2_of_dirs_and_model_guard
)
open Symbolic.Proofs.Refinement.Composed.Cli.ElfShaGuardBridge (
  CallWithinCap aboveCap_after_eq_self caller_st_of_validCall pqModelPost_of_b2_withinCap
)
open Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Helpers (
  defaultExtras filesVisibleRaw_of_filesVisible filesVisibleRaw_pqRecvInputs
  filesVisibleRaw_pqSendInputs loadableFiles_of_filesVisible parseBundleFiles_eq_parseBundleDir
  pqFieldsMatch_iff_sessMatchesPm preKeyOfBody?_eq_pksmParse_bind_pkToE?
  progress_of_outcomeOrExcusedAbort progress_of_outcomeOrExcusedAbort_self
)
open Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.PostB2 (
  pqModelPostB2_of_extendedCorrect
)
open Symbolic.Swarm.CREF.Cli (
  bundleTyped_iff_exists_bundleE initDirs_interpOfParams inputsEquiv_pqInputs
  inputsEquiv_pqRecvInputs inputsEquiv_pqSendInputs interpOfParams keyToBytes32_bytesToKey32
  modelAgree_interpOfParams peerOf_eq_addrE_other records_of_pqPartyInv
)

private theorem reachable_pqTurnSim1A {elf : ElfImage}
    (hextElf : CliExtendedElfCorrect elf)
    {interp : ExternInterpretation} (hext : ExternContractsHoldCli interp)
    {W : CliHooks} (hAgreePlaced : HooksMatchPlaced interp W)
    {r : ProtocolSetup} (hr : ProtocolSetupWF r) {t : CliTurn}
    (ht : CliReachable (elfRelGuarded elf interp W) interp r
      (CliTurn.init (initDirs interp r)) t) :
    ∃ t_clean accepted,
      PqTurnSim1A (interpOfParams interp ⟨W.C, W.Q⟩) ⟨W.C, W.Q⟩ r t t_clean accepted := by
  obtain ⟨hAgree, _, _⟩ := hAgreePlaced
  let P : PEParams := ⟨W.C, W.Q⟩
  have hMA : ModelAgree interp P := hAgree
  induction ht with
  | init =>
    have hdirs_eq : initDirs interp r = initDirs (interpOfParams interp P) r :=
      congrFun (initDirs_interpOfParams interp P).symm r
    rw [hdirs_eq]
    exact ⟨_, [], pqTurnSim1A_init hr ((modelAgree_interpOfParams interp P).mpr hMA)⟩
  | clear p _ ih =>
    obtain ⟨t_clean, accepted, hsim⟩ := ih
    exact ⟨_, _, pqTurnSim1A_clearSession p hr hsim⟩
  | @step t c i code out files _ hval hin hRel ih =>
    obtain ⟨t_clean, accepted, hsim⟩ := ih
    have hpost₀ : PqModelPostB2 interp realPEParams i (.exited code out files) :=
      pqModelPostB2_of_extendedCorrect hextElf interp hin.2.2.2.2 hRel.1
    have hpost : PqModelPostB2 interp P i (.exited code out files) :=
      pqModelPostB2_of_dirs_and_model_guard hRel.2.1 hRel.2.2 hpost₀
    by_cases hcap : CallWithinCap c
    · obtain ⟨_, st₀, hst₀, _⟩ := caller_st_of_validCall hr hsim hval
      have hpost1 : PqModelPost interp P i (.exited code out files) :=
        pqModelPost_of_b2_withinCap hval hin hst₀.dir_eq hcap hpost
      have hRel1 : PqModelRel interp P i (some (.exited code out files)) :=
        PqModelRel.of_post hpost1
      obtain ⟨t_clean', accepted', hsim', _⟩ :=
        Symbolic.Proofs.Swarm.UA.Assembly.uaSlot_dispatch
          Symbolic.Proofs.Swarm.UA.SlotInit.slot_init_ua
          Symbolic.Proofs.Swarm.UA.SlotSend.slot_send_ua
          (Symbolic.Proofs.Swarm.UA.SlotRecvW.slot_recvw_ua_of
            Symbolic.Proofs.Swarm.UA.XlateInv.xlate_inv
            Symbolic.Proofs.Swarm.UA.Top.xlate_exc_w)
          Symbolic.Proofs.Swarm.UA.SlotRpkNO.slot_rpk_no_ua
          (Symbolic.Proofs.Swarm.UA.SlotRpkProm.slot_rpk_prom_ua_of_exc_w
            Symbolic.Proofs.Swarm.UA.Top.xlate_exc_w)
          interp P r hext hMA hr (evs_pre := []) hsim hval hin hRel1
      exact ⟨t_clean', accepted', hsim'⟩
    · have hafter : t.after r c code out files = t :=
        aboveCap_after_eq_self hr hsim hval hin hcap hpost
      exact ⟨t_clean, accepted, hafter.symm ▸ hsim⟩

/-- Proves `CliElfProgressGuarded elf` from `CliExtendedElfCorrect elf`. -/
theorem cliElfProgress_of_extendedCorrect {elf : ElfImage}
    (hextElf : CliExtendedElfCorrect elf) :
    CliElfProgressGuarded elf := by
  intro interp hext W hAgreePlaced r hr t hreach c i hval hin hreal
  let P : PEParams := ⟨W.C, W.Q⟩
  have hP₀ : ({ C := realCliHooks.C, Q := realCliHooks.Q } : PEParams) = realPEParams := rfl
  obtain ⟨t_clean, accepted, hsim⟩ := reachable_pqTurnSim1A hextElf hext hAgreePlaced hr hreach
  obtain ⟨_, st, hinv, hwf⟩ := caller_st_of_validCall hr hsim hval
  obtain ⟨hcoins, hsb, _, _, hguard⟩ := hval
  have hvis : FilesVisible i.files := hin.2.2.2.2
  cases hm : c.cmd with
  | keygen _ _ => rw [hm] at hguard; exact hguard.elim
  | init peer dir =>
    rw [hm] at hcoins hguard
    obtain ⟨halice, rfl, rfl, hstdin, hrec_none, hflat, _⟩ := hguard
    have hsess_none : st.session = none := by
      have hrec_eq : t.records r r.alice = _ := halice ▸ records_of_pqPartyInv hinv
      rw [hrec_none] at hrec_eq
      cases hs : st.session with
      | none => rfl
      | some _ => rw [hs] at hrec_eq; cases hrec_eq
    let tape : List.Vector (BitVec 8) initiateTapeLen := ⟨c.coins, hcoins⟩
    have hpeer' : peerOf r r.alice = partyAddress st.party.other := by
      rw [← halice, peerOf_eq_addrE_other, ← hinv.party_eq]
    have hcmd_st : c.cmd = .init (partyAddress st.party.other) bundleDir := hpeer' ▸ hm
    have hi_enc : InputsFor c (filesOf (encodeDir P st)) i := by rwa [hinv.dir_eq] at hin
    have heq_f : InputsEquiv i (pqInitInputsF P st c.bundle tape) := by
      have heq0 := inputsEquiv_pqInputs hi_enc (regularFileList_of_bundleFilesFlat hflat) rfl
      unfold pqInitInputsF
      rwa [hcmd_st, hstdin] at heq0
    obtain ⟨henc, hwf₀⟩ := hreal.1 st (.init _ bundleDir) _ _ _ hwf ⟨rfl, hflat⟩ heq_f
    have hinp_f :
        pqInitInputsF P st c.bundle tape =
          pqInitInputsFRaw realPEParams st c.bundle tape := by
      unfold pqInitInputsF pqInitInputsFRaw CryptoVerification.SignalSession.pqInputs
      rw [henc, hP₀]
    have heq_f₀ : InputsEquiv i (pqInitInputsFRaw realPEParams st c.bundle tape) := hinp_f ▸ heq_f
    have hvisRaw : FilesVisibleRaw i.files := filesVisibleRaw_of_filesVisible hvis
    have hload : ∀ f ∈ i.files, LoadableFile f := loadableFiles_of_filesVisible hvis
    cases hp : parseBundleFiles (filesOf c.bundle) with
    | none =>
      have hp_dir : parseBundleDir (filesOf c.bundle) bundleDir = none :=
        (parseBundleFiles_eq_parseBundleDir (filesOf c.bundle)).symm.trans hp
      exact progress_of_outcomeOrExcusedAbort_self
        (hextElf.initReject st c.bundle tape i heq_f₀ hvisRaw hload hwf₀ hsess_none hflat hp_dir)
    | some pb =>
      obtain ⟨b, rfl⟩ := (bundleTyped_iff_exists_bundleE pb).mp (bundleTyped_of_parseBundleFiles hp)
      have hp_dir : parseBundleDir (filesOf c.bundle) bundleDir = some (publicBundleOf b) :=
        (parseBundleFiles_eq_parseBundleDir (filesOf c.bundle)).symm.trans hp
      by_cases hcap : BundleReadWithinCap (filesOf c.bundle) bundleDir
      · exact progress_of_outcomeOrExcusedAbort_self
          (hextElf.initFiles defaultExtras st c.bundle b tape i heq_f₀ hvisRaw hload hwf₀
            hsess_none hflat hcap hp_dir)
      · exact progress_of_outcomeOrExcusedAbort_self
          (hextElf.initOverFileCap st c.bundle tape i heq_f₀ hvisRaw hload hwf₀
            hsess_none hflat hcap)
  | send peer =>
    have hsb' : c.stdin.length < 2 ^ 32 := by simpa [StdinBounded, hm] using hsb
    rw [hm] at hcoins hguard
    obtain ⟨_, rfl, hbun, _, _⟩ := hguard
    let coins : List.Vector (BitVec 8) 64 := ⟨c.coins, hcoins⟩
    have hpeer' : peerOf r c.party = partyAddress st.party.other := by
      rw [peerOf_eq_addrE_other, ← hinv.party_eq]
    have hcmd_st : c.cmd = .send (partyAddress st.party.other) := hpeer' ▸ hm
    have hi_enc : InputsFor c (filesOf (encodeDir P st)) i := by rwa [hinv.dir_eq] at hin
    have heq : InputsEquiv i (pqSendInputs P st c.stdin coins) :=
      inputsEquiv_pqSendInputs (coins := coins) hi_enc hcmd_st hbun rfl
    obtain ⟨henc, hwf₀⟩ := hreal.1 st _ _ _ _ hwf rfl heq
    have hinp_s : pqSendInputs P st c.stdin coins = pqSendInputs realPEParams st c.stdin coins := by
      unfold pqSendInputs CryptoVerification.SignalSession.pqInputs
      rw [henc, hP₀]
    have heq₀ : InputsEquiv i (pqSendInputs realPEParams st c.stdin coins) := hinp_s ▸ heq
    exact progress_of_outcomeOrExcusedAbort
      (((hextElf.pqxdh_correct defaultExtras).1 st hwf₀).2.1 c.stdin coins hsb')
      heq₀ hvis (filesVisibleRaw_pqSendInputs realPEParams st c.stdin coins)
  | recv peer =>
    have hcoins' : c.coins.length = 32 := by simpa [coinsLen, hm] using hcoins
    have hguard' := hguard
    rw [hm] at hguard'
    obtain ⟨_, rfl, hbun, _⟩ := hguard'
    let rc : BitVec 256 := CryptoGames.HKDF.bytesToKey32 c.coins
    have hcoins_rc : c.coins = CryptoGames.HMAC.keyToBytes32 rc :=
      (keyToBytes32_bytesToKey32 hcoins').symm
    have hpeer' : peerOf r c.party = partyAddress st.party.other := by
      rw [peerOf_eq_addrE_other, ← hinv.party_eq]
    have hcmd_st : c.cmd = .recv (partyAddress st.party.other) := hpeer' ▸ hm
    have hi_enc : InputsFor c (filesOf (encodeDir P st)) i := by rwa [hinv.dir_eq] at hin
    have heq_recv : InputsEquiv i (pqRecvInputs P st c.stdin rc) :=
      inputsEquiv_pqRecvInputs hi_enc hcmd_st hbun hcoins_rc
    obtain ⟨henc, hwf₀⟩ := hreal.1 st _ _ _ _ hwf rfl heq_recv
    have hinp_r : ∀ s, pqRecvInputs P st s rc = pqRecvInputs realPEParams st s rc := fun _ => by
      unfold pqRecvInputs CryptoVerification.SignalSession.pqInputs
      rw [henc, hP₀]
    have heq_recv₀ : InputsEquiv i (pqRecvInputs realPEParams st c.stdin rc) :=
      hinp_r c.stdin ▸ heq_recv
    unfold StdinBounded at hsb; rw [hm] at hsb
    by_cases hw : ∃ body, c.stdin = wireWhisperTag :: body
    · obtain ⟨body, hstdin⟩ := hw
      have hbody_lt : body.length < 2 ^ 32 := hsb.1 body hstdin
      have hstdin_w : c.stdin = wireWhisper :: body := by rwa [wireWhisper_eq_wireWhisperTag]
      exact progress_of_outcomeOrExcusedAbort
        (((hextElf.pqxdh_correct defaultExtras).1 st hwf₀).2.2.1 body rc hbody_lt)
        (hstdin_w ▸ heq_recv₀) hvis
        (filesVisibleRaw_pqRecvInputs realPEParams st (wireWhisper :: body) rc)
    · have hnw_tag : c.stdin.head? ≠ some wireWhisperTag := by
        intro hh; cases hcs : c.stdin with
        | nil => simp [hcs] at hh
        | cons b tl =>
          simp only [hcs, List.head?_cons, Option.some.injEq] at hh
          exact hw ⟨tl, hh ▸ hcs⟩
      have hlen_lt : c.stdin.length < 2 ^ 32 := hsb.2.1 hnw_tag
      by_cases hpk : ∃ body, c.stdin = wirePrekey :: body
      · obtain ⟨body, hstdin⟩ := hpk
        have hbody_lt : body.length < 2 ^ 32 := by rw [hstdin, List.length_cons] at hlen_lt; omega
        have heq_body₀ : InputsEquiv i (pqRecvInputs realPEParams st (wirePrekey :: body) rc) :=
          hstdin ▸ heq_recv₀
        have hvis_body₀ := filesVisibleRaw_pqRecvInputs realPEParams st (wirePrekey :: body) rc
        rcases pksmParse_parsePreKey_cases body with ⟨hpnone, _⟩ | ⟨pm, q, hpm, hq, _⟩
        · exact progress_of_outcomeOrExcusedAbort
            (hextElf.pksmParseNone st hwf₀ body rc hbody_lt hpnone)
            heq_body₀ hvis hvis_body₀
        · by_cases hsm_ex : ∃ x g, st.session = some (x, g) ∧ SessMatchesPm (pqSessionOf x g) pm
          · obtain ⟨x, g, hsess, hsm⟩ := hsm_ex
            exact progress_of_outcomeOrExcusedAbort
              (hextElf.matchingPathB st x g body pm rc hwf₀ hsess hbody_lt hpm hsm)
              heq_body₀ hvis hvis_body₀
          · have hnsm : ∀ x g, st.session = some (x, g) → ¬ SessMatchesPm (pqSessionOf x g) pm :=
              fun x g hs hsm => hsm_ex ⟨x, g, hs, hsm⟩
            cases hm_pk : pkToE? pm with
            | none =>
              exact progress_of_outcomeOrExcusedAbort
                (hextElf.untypedReject st hwf₀ body pm rc hbody_lt hpm hm_pk hnsm)
                heq_body₀ hvis hvis_body₀
            | some m =>
              have hpre : preKeyOfBody? body = some m := by
                rw [preKeyOfBody?_eq_pksmParse_bind_pkToE?, hpm]; exact hm_pk
              obtain ⟨q₁, hq₁, _, hminner, _, _, _, _, _, _, _⟩ := preKeyOfBody?_some_inv hpre
              cases Option.some.inj (hq.symm.trans hq₁)
              have hp_b : parsePreKeyWire (wirePrekey :: body) = some q := by
                rw [parsePreKeyWire_wirePrekey_cons]; exact hq
              have hmlt : m.inner.length + 2048 < 2 ^ 32 :=
                hminner ▸ hsb.2.2.1 q (hstdin ▸ hp_b)
              cases hsess : st.session with
              | none =>
                exact progress_of_outcomeOrExcusedAbort
                  (hextElf.validMatch defaultExtras st hwf₀ body pm m rc hbody_lt hpm hm_pk hmlt
                    (fun _ _ hs => by rw [hsess] at hs; cases hs))
                  heq_body₀ hvis hvis_body₀
              | some xg =>
                rcases xg with ⟨x, g⟩
                have hno_fm : ¬ PqFieldsMatch x g q :=
                  fun hfm => hnsm x g hsess ((pqFieldsMatch_iff_sessMatchesPm x g hq hpm).mp hfm)
                have hnomatch : ¬ PqSessionMatches x g m :=
                  fun hsm => hno_fm ((pqFieldsMatch_iff_pqSessionMatches x g hq hpre).mpr hsm)
                exact progress_of_outcomeOrExcusedAbort
                  (hextElf.validOver defaultExtras st hwf₀ x g hsess body pm m rc hbody_lt hpm
                    hm_pk hmlt hnomatch)
                  heq_body₀ hvis hvis_body₀
      · have hnw : c.stdin.head? ≠ some wireWhisper := by
          rwa [wireWhisper_eq_wireWhisperTag]
        have hnp : c.stdin.head? ≠ some wirePrekey := by
          intro hh; cases hcs : c.stdin with
          | nil => simp [hcs] at hh
          | cons b tl =>
            simp only [hcs, List.head?_cons, Option.some.injEq] at hh
            exact hpk ⟨tl, hh ▸ hcs⟩
        exact progress_of_outcomeOrExcusedAbort
          (((hextElf.pqxdh_correct defaultExtras).1 st hwf₀).2.2.2.2.1 c.stdin rc hlen_lt hnw hnp)
          heq_recv₀ hvis (filesVisibleRaw_pqRecvInputs realPEParams st c.stdin rc)

end Symbolic.Proofs.TopLevelHelpers.Composed.Cli.ElfBridge.Progress
