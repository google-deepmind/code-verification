/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.SyntheticPrekeyStartV3Accept.Defs
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
meta import LibsignalBinary.Proofs.Common.RflKernel
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.PartyStates
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ShaGuard
import BugInjection.Proofs.Spec.Common.CompHooks0Eq
import BugInjection.Proofs.Spec.CliExec.CompHooks0Guard
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealGuard

/-!
# Direct-ELF 3-Call CLI Implementation Trace Builder for `PrekeyStartV3AcceptCli`

Reduces `(cliCompShapeElf addrs).ImplHalf` at
`CliSetupMatchesPinned Witnesses.PrekeyStartV3AcceptCli.setup` on any `H : Arm64.Process.ElfImage`
to three `cliRunElf H addrs` call outcomes (`v3Inp0`, `v3Inp1`, `v3Inp2` → `v3Out0`, `v3Out1`,
`v3Out2`) validated by `ValidCall0Files`.

Unlike `Cheval26SmallSubgroupHighBitComp443.ImplTracePlaced.ss_impl_half_pinned_of_three_calls_elf`,
this builder does **not** require `checkCanonicalPreKey v3C2Msg = true`: the Call 2 wire `wireMut`
carries outer version byte `0x33` (v3) rather than `0x44` (v4). `ValidCall` requires only
`v3C2Msg.head? ≠ some wireWhisperTag` (true since `0x03 ≠ 0x02`), `StdinBounded`, and
`PqFromHonest` on `parsePreKeyWire v3C2Msg`. Moreover, `RealHooksAgreeOnInput compHooks0 v3Inp2`
discharges `ModelAgreesOnInput` vacuously: `preKeyOfBody? v3Body2 = none`, `v3Body2` starts with
`0x33 ≠ 0x44` (so `v3Body2 ≠ m.bytes` for every `m : PreKeyMessageFields`), and `hbBob0.session = none`.

Status: done. Falsification: Call 2 wire `0x03 ‖ 0x33 ...` checked by `decide +kernel` / `rfl_kernel`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept.ImplTrace

open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (SignalMessage)
open CryptoVerification.E2E (PreKeyMessageFields wirePrekey)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession (CliElfAddrs Inputs Outcome cliRunElf filesOf pqRecvInputs)
open DY (Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent)
open DY.Libsignal.Composed.Refinement (PqFromHonest parsePreKeyWire sentBody)
open DY.Libsignal.Composed.Refinement.Cli
  (BobCallAllowed CliCall CliTraces CliTurn DirectorySnapshot FilesBounded HonestBundleDir
   InputsEquiv InputsFor PreKeyNoMatch RealHooksAgreeOnInput StdinBounded ValidCall aliceUuid
   bobUuid bundleBlob initDirs runEventOf runInput scrub)
open DY.Libsignal.Composed.Refinement.Cli.ElfGuard (ModelAgreesOnInput preKeyOfBody?)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open Symbolic.BugInjection (PQXDHSpqrSetup cliCompShapeElf)
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (compI0)
open Symbolic.BugInjection.Proofs.Common.CompFitsSatisfiable
  (CliSetupMatchesPinned compHooks0 compRecordsI0)
open Symbolic.BugInjection.Proofs.Common.CompHooks0Eq (compHooks0_eq)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (cliCoins0 cliCoins0_length)
open Symbolic.BugInjection.Proofs.Common443.CompI0Laws (compI0_cryptoEquationsHold)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38
  (bunBytes bunBytes_eq bunBytes_eq_hex cB_eq_hex ptB_eq_hex sentWireBytes_eq_hex)
open Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace
  (bundleFast sentWireBytes sentWireBytes_eq sentWireFast)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (acceptMsg40 acceptMsg40_eq_hex evInit evRecv evSend nil_eq_hexBytes rngMsg39 rngMsg39_eq_hex)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (ValidCall0Files ValidCall1Files acceptMsg40_eq_ssC2Out bobFiles_eq_ssBobBaseFiles
   cB_eq_ssC1Coins checkRecvStdinBounded cliCoins0_eq_ssC0Coins
   cliSetupMatchesPinned_compI0_of_plausible commonFiles_alice_eq_ssAliceBaseFiles
   compRecordsI0_wf_of_plausible hbInp0 hbInp1 honestPublicBundle_eq_ssBundle
   invertsGuarded_of_noInverts mkInp mkTurn ptB_eq_ssC1Pt rngMsg39_eq_ssC2Coins scrubList
   scrub_filesOf_eq_filesOf_scrubList sentWirePlant_eq_ssC1Out sentWireSS_eq_ssC1Out
   ssAliceBaseFiles ssBobBaseFiles ssBundle ssC0Coins ssC1Coins ssC1Out ssC1Pt ssC2Coins ssC2Out
   ssCall0 ssCall1 ssCall2 ssInp0 ssInp1 ssInp2 ssOut0 ssOut1 ssOut2 stdinBounded_recv_of_check
   validCall0Files_alice_records_ne_none validCall0Files_cliFilePath
   validCall0Files_scrub_bounded validCall0Files_scrub_cliFilePath)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.PartyStates (hbBob0)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ShaGuard
  (realHooksAgreeOnInput_hbInp0 realHooksAgreeOnInput_hbInp1)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard
  (checkPartyWF compP0 extract_pqRecvPrekey_args inputsEquiv_symm inputsEquiv_trans
   pqPartyEquiv_of_checkPartyWF pqRecvInputsFast pqRecvInputs_eq_fast)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealGuard
  (dirsAgreeOnInput_of_pqRecvPrekey_none realP0)
open Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept
  (wireMut wireMutFast wireMutFast_head? wireMut_eq_fast)
open Symbolic.Proofs.Tests.Refinement.Cli
  (CliFilePath bobPreKeyFiles_bounded bobPreKeyFiles_cliFilePath bundleFiles_cliFilePath
   commonFiles_alice_bounded commonFiles_alice_cliFilePath commonFiles_bob_bounded
   commonFiles_bob_cliFilePath filesBounded_of_cliFilePaths honestBundleDir_honestPublicBundle
   honestBundleDir_to_flat_and_honest initDirs_alice_no_session inputsFor_of_cliFilePaths
   parseBundleFiles_of_honestBundleDir)

public section

set_option autoImplicit false
set_option maxRecDepth 200000

@[expose] def v3C2Msg : HwBytes := wireMutFast

@[expose] def v3Inp0 : Inputs :=
  ssInp0 Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli.setup
@[expose] def v3Inp1 (files0 : List (String × HwBytes)) : Inputs := ssInp1 files0
@[expose] def v3Inp2 : Inputs :=
  ssInp2 Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli.setup v3C2Msg ssC2Coins

@[expose] def v3Out0 (files0 : List (String × HwBytes)) : Outcome := ssOut0 files0
@[expose] def v3Out1 (files1 : List (String × HwBytes)) : Outcome := ssOut1 files1
@[expose] def v3Out2 (files2 : List (String × HwBytes)) : Outcome := ssOut2 ssC2Out files2

private theorem nat_repr_one : Nat.repr 1 = "1" := by
  rw [Nat.repr_of_lt (by omega), Nat.digitChar_eq_one.mpr rfl]; rfl

private theorem ssInp0_eq_mkInp (w : PQXDHSpqrSetup) :
    ssInp0 w = mkInp (ssCall0 w) (ssAliceBaseFiles w) := by
  simp [ssInp0, mkInp, ssCall0, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem ssInp1_eq_mkInp (files0 : List (String × HwBytes)) :
    ssInp1 files0 = mkInp ssCall1 (scrubList files0) := by
  simp [ssInp1, mkInp, ssCall1, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem ssInp2_eq_mkInp (w : PQXDHSpqrSetup) (c2Msg c2Coins : HwBytes) :
    ssInp2 w c2Msg c2Coins = mkInp (ssCall2 c2Msg c2Coins) (ssBobBaseFiles w) := by
  simp [ssInp2, mkInp, ssCall2, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem cliTurn_mk_eq {d1 d2 : Participant → DirectorySnapshot}
    {s1 s2 : List HwBytes} {b1 b2 : Bool}
    (hd : d1 = d2) (hs : s1 = s2) (hb : b1 = b2) :
    CliTurn.mk d1 s1 b1 = CliTurn.mk d2 s2 b2 := by
  subst hd hs hb; rfl

private theorem initTurn_eq_mkTurn (w : PQXDHSpqrSetup)
    (hSpk : w.spkId = 7) (hKpk : w.kpkId = 9) :
    CliTurn.init (initDirs compI0 (compRecordsI0 w)) =
      mkTurn (filesOf (ssAliceBaseFiles w)) (filesOf (ssBobBaseFiles w)) [] false := by
  unfold CliTurn.init mkTurn
  refine cliTurn_mk_eq (funext fun p => ?_) rfl rfl
  simp only [initDirs,
    show (compRecordsI0 w).alice = "alice" from rfl,
    show (compRecordsI0 w).bob = "bob" from rfl]
  by_cases hpa : p = "alice"
  · subst hpa
    simp [commonFiles_alice_eq_ssAliceBaseFiles w]
  · by_cases hpb : p = "bob"
    · subst hpb
      simp [hpa, bobFiles_eq_ssBobBaseFiles w hSpk hKpk]
    · simp [hpa, hpb]

open Classical in
private theorem after_alice_mkTurn {w : PQXDHSpqrSetup} {aDir bDir outDir : DirectorySnapshot}
    {sent : List HwBytes} {c : CliCall} {out : HwBytes} (hp : c.party = "alice") :
    (mkTurn aDir bDir sent false).after (compRecordsI0 w) c 0 out outDir =
      mkTurn (scrub outDir) bDir
        (sent ++ (match c.cmd with | .send _ => (sentBody out).toList | _ => [])) false := by
  have hnm : ¬ (0 = 0 ∧ PreKeyNoMatch (compRecordsI0 w) (mkTurn aDir bDir sent false) c) := by
    rintro ⟨_, hbob, _⟩
    have hab : ("alice" : String) = "bob" := hp.symm.trans hbob
    exact absurd hab (by decide)
  have hbob : ((mkTurn aDir bDir sent false).bobOff ||
      decide (0 = 0 ∧ PreKeyNoMatch (compRecordsI0 w) (mkTurn aDir bDir sent false) c)) = false := by
    rw [show (mkTurn aDir bDir sent false).bobOff = false from rfl, Bool.false_or]
    exact decide_eq_false hnm
  unfold CliTurn.after; rw [hbob]; simp only [hp]; unfold mkTurn
  refine cliTurn_mk_eq (funext fun q => ?_) (by cases c.cmd <;> rfl) rfl
  by_cases hqa : q = "alice" <;> simp [hqa]

private theorem v3Bundle_blob_eq :
    bundleBlob (ssBundle Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli.setup) =
      bundleFast := by
  decide +kernel

private theorem v3C2Msg_head_ne_whisper : v3C2Msg.head? ≠ some wireWhisperTag := by
  change wireMutFast.head? ≠ some wireWhisperTag
  rw [wireMutFast_head?]
  decide

private def v3PqRatchetMatches : Bool :=
  match sentBody sentWireFast, parsePreKeyWire v3C2Msg with
  | some b0, some q =>
    match SignalMessage.tryFrom protoSignalCodec b0,
          SignalMessage.tryFrom protoSignalCodec q.message with
    | .ok m0, .ok m1 => decide (m0.pqRatchet = m1.pqRatchet)
    | _, _ => false
  | _, _ => false

private theorem v3PqRatchetMatches_ok : v3PqRatchetMatches = true := by
  decide +kernel

private theorem v3_pqFromHonest :
    ∀ q, parsePreKeyWire v3C2Msg = some q →
      PqFromHonest (sentBody sentWireBytes).toList q.message := by
  intro q hq
  have hok := v3PqRatchetMatches_ok
  unfold v3PqRatchetMatches at hok
  rw [hq] at hok
  cases hsb : sentBody sentWireFast with
  | none => rw [hsb] at hok; nomatch hok
  | some b0 =>
    rw [hsb] at hok
    dsimp only at hok
    cases hm0 : SignalMessage.tryFrom protoSignalCodec b0 with
    | error _ => rw [hm0] at hok; nomatch hok
    | ok m0 =>
      rw [hm0] at hok
      cases hm1 : SignalMessage.tryFrom protoSignalCodec q.message with
      | error _ => rw [hm1] at hok; nomatch hok
      | ok m1 =>
        rw [hm1] at hok
        have hpq : m0.pqRatchet = m1.pqRatchet := of_decide_eq_true hok
        intro m hm
        rw [hm1] at hm
        injection hm with hm_eq
        subst hm_eq
        refine ⟨b0, ?_, m0, hm0, hpq⟩
        rw [sentWireBytes_eq]
        change b0 ∈ (sentBody sentWireFast).toList
        rw [hsb]
        exact List.mem_singleton_self b0

private theorem inputsEquiv_of_eq {i j j' : Inputs}
    (hj : j = j') (h : InputsEquiv i j') : InputsEquiv i j :=
  ⟨h.1.trans (congrArg Inputs.argv hj.symm),
   h.2.1.trans (congrArg Inputs.dirs hj.symm),
   h.2.2.1.trans (congrArg Inputs.stdin hj.symm),
   fun p => (h.2.2.2 p).trans
     (congrArg (fun x => filesOf x.files p) hj.symm)⟩

private def v3Body2 : HwBytes := v3C2Msg.drop 1

private def v3Rc2 : BitVec 256 := bytesToKey32 ssC2Coins

private theorem v3Body2_head? : v3Body2.head? = some 0x33#8 := by
  rfl_kernel

private theorem v3Body2_preKeyOfBody?_none : preKeyOfBody? v3Body2 = none := by
  rfl_kernel

private theorem modelAgreesOnInput_v3Inp2
    (heq₀ : InputsEquiv v3Inp2 (pqRecvInputs compP0 hbBob0 (wirePrekey :: v3Body2) v3Rc2)) :
    ModelAgreesOnInput compP0 realP0 v3Inp2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ heq
    have h := inputsEquiv_trans (inputsEquiv_symm heq₀) heq
    have h0 : (some "recv" : Option String) = some "init" := congrArg List.head? h.1
    nomatch h0
  · intro _ _ _ _ _ heq
    have h := inputsEquiv_trans (inputsEquiv_symm heq₀) heq
    have h0 : (some "recv" : Option String) = some "send" := congrArg List.head? h.1
    nomatch h0
  · intro _ _ _ _ _ heq
    have h := inputsEquiv_trans (inputsEquiv_symm heq₀) heq
    exact absurd (List.cons.inj h.2.2.1).1 (by decide)
  · intro _ _ body m _ _ _ hbody heq
    obtain ⟨hb_eq, _, _⟩ := extract_pqRecvPrekey_args (inputsEquiv_trans (inputsEquiv_symm heq₀) heq)
    subst hb_eq
    exfalso
    rcases hbody with hbytes | ⟨_, hm⟩
    · have hh : v3Body2.head? = m.bytes.head? := congrArg List.head? hbytes
      rw [v3Body2_head?] at hh
      have hmb : m.bytes.head? = some 0x44#8 := rfl
      rw [hmb] at hh
      exact absurd hh (by decide)
    · rw [v3Body2_preKeyOfBody?_none] at hm
      cases hm
  · intro _ _ _ _ _ _ hwf hs _ _ _ heq
    obtain ⟨_, _, hfiles⟩ := extract_pqRecvPrekey_args (inputsEquiv_trans (inputsEquiv_symm heq₀) heq)
    have hrel :=
      (pqPartyEquiv_of_checkPartyWF hwf (by rfl_kernel : checkPartyWF compP0 hbBob0 = true)
        (fun p => (hfiles p).symm)).session_rel
    rw [hs] at hrel
    have hb0 : hbBob0.session = none := rfl
    rw [hb0] at hrel
    cases hrel

/-- Per-call primitive agreement guard for Call 2 (`v3Inp2`): `DirsAgreeOnInput` holds via
`dirsAgreeOnInput_of_pqRecvPrekey_none`, and `ModelAgreesOnInput` is vacuously satisfied because
`v3Body2` begins with `0x33` (version 3 ≠ 4), `preKeyOfBody? v3Body2 = none`, and `hbBob0.session = none`. -/
theorem realHooksAgreeOnInput_v3Inp2 : RealHooksAgreeOnInput compHooks0 v3Inp2 := by
  rw [← compHooks0_eq]
  have heq : InputsEquiv v3Inp2 (pqRecvInputs compP0 hbBob0 (wirePrekey :: v3Body2) v3Rc2) :=
    inputsEquiv_of_eq (pqRecvInputs_eq_fast compP0 hbBob0 (wirePrekey :: v3Body2) v3Rc2)
      ⟨by rfl_kernel, by rfl_kernel, by rfl_kernel,
       fun p => congrArg (fun fs => filesOf fs p)
         (by rfl_kernel : v3Inp2.files =
           (pqRecvInputsFast compP0 hbBob0 (wirePrekey :: v3Body2) v3Rc2).files)⟩
  exact ⟨dirsAgreeOnInput_of_pqRecvPrekey_none
      (st₀ := hbBob0) (body₀ := v3Body2) (rc₀ := v3Rc2)
      (by rfl_kernel) rfl (by rfl_kernel) heq,
    modelAgreesOnInput_v3Inp2 heq⟩

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
private theorem v3_ev2_eq :
    runEventOf (ssCall2 v3C2Msg ssC2Coins) (some (0, ssC2Out)) = evRecv wireMut := by
  unfold runEventOf runInput ssCall2 evRecv v3C2Msg
  rw [← wireMut_eq_fast, rngMsg39_eq_ssC2Coins, acceptMsg40_eq_ssC2Out]
  rfl

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
private theorem v3_cliEvents_eq :
    [CliEvent.run evInit, .run evSend, .run (evRecv wireMut)] =
      Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli.trace := by
  unfold evInit evSend evRecv cliCoins0 wireMut
    Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept.ev2
    Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli.trace
  rw [bunBytes_eq_hex, ptB_eq_hex, cB_eq_hex, sentWireBytes_eq_hex,
    rngMsg39_eq_hex, acceptMsg40_eq_hex, nil_eq_hexBytes]

private theorem v3_ssInp0_eq_hbInp0 : v3Inp0 = hbInp0 := by
  rfl_kernel

private theorem v3_ssInp1_eq_hbInp1 (files0 : List (String × HwBytes)) :
    v3Inp1 files0 = hbInp1 files0 := rfl

/-- Direct-ELF pinned `ImplHalf` for `PrekeyStartV3AcceptCli` from three concrete CLI runs. -/
theorem impl_half_pinned_of_three_calls_elf
    (H : Arm64.Process.ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 : List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (_hValid1 : ValidCall1Files files1 = true)
    (hRun0 : cliRunElf H addrs v3Inp0 = some (v3Out0 files0))
    (hRun1 : cliRunElf H addrs (v3Inp1 files0) = some (v3Out1 files1))
    (hRun2 : cliRunElf H addrs v3Inp2 = some (v3Out2 files2)) :
    (cliCompShapeElf addrs).ImplHalf
      (CliSetupMatchesPinned Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli.setup)
      H Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli.trace := by
  let w := Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli.setup
  have hPlaus : w.Plausible := by decide +kernel
  have hTor : Symbolic.BugInjection.TorsionShiftsRecorded compI0 w.torsionShifts :=
    fun _ h => nomatch h
  have hSpkId : w.spkId = 7 := rfl
  have hKpkId : w.kpkId = 9 := rfl
  have hStdin2 : checkRecvStdinBounded v3C2Msg = true := by decide +kernel
  have hFits := cliSetupMatchesPinned_compI0_of_plausible w hPlaus hTor rfl
  have hwf := compRecordsI0_wf_of_plausible w hPlaus rfl
  have hSha0 : RealHooksAgreeOnInput compHooks0 (ssInp0 w) := by
    change RealHooksAgreeOnInput compHooks0 v3Inp0
    rw [v3_ssInp0_eq_hbInp0]
    exact realHooksAgreeOnInput_hbInp0
  have hSha1 : RealHooksAgreeOnInput compHooks0 (ssInp1 files0) :=
    realHooksAgreeOnInput_hbInp1 hValid0
  refine ⟨(compI0, compHooks0), compRecordsI0 w, hFits, ⟨hFits.2.1, hFits.2.2, rfl, rfl⟩, ?_, ?_⟩
  · rw [← v3_cliEvents_eq]
    have hHonBun : HonestBundleDir compI0 (compRecordsI0 w) (ssBundle w) := by
      rw [← honestPublicBundle_eq_ssBundle w]
      exact honestBundleDir_honestPublicBundle compI0_cryptoEquationsHold hwf
    have hAliceFp : ∀ x ∈ ssAliceBaseFiles w, CliFilePath x.1 := by
      rw [← commonFiles_alice_eq_ssAliceBaseFiles w]
      exact commonFiles_alice_cliFilePath compI0 (compRecordsI0 w)
    have hBobFp : ∀ x ∈ ssBobBaseFiles w, CliFilePath x.1 := by
      rw [← bobFiles_eq_ssBobBaseFiles w hSpkId hKpkId]
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact commonFiles_bob_cliFilePath hwf.1 x h1
      · exact bobPreKeyFiles_cliFilePath rfl hSpkId hKpkId x h2
    have hAliceBd : FilesBounded (filesOf (ssAliceBaseFiles w)) := by
      rw [← commonFiles_alice_eq_ssAliceBaseFiles w]
      exact filesBounded_of_cliFilePaths (commonFiles_alice_cliFilePath compI0 (compRecordsI0 w))
        (commonFiles_alice_bounded compI0_cryptoEquationsHold hwf)
    have hBobBd : FilesBounded (filesOf (ssBobBaseFiles w)) := by
      rw [← bobFiles_eq_ssBobBaseFiles w hSpkId hKpkId]
      apply filesBounded_of_cliFilePaths
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact commonFiles_bob_cliFilePath hwf.1 x h1
        · exact bobPreKeyFiles_cliFilePath rfl hSpkId hKpkId x h2
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact commonFiles_bob_bounded compI0_cryptoEquationsHold hwf x h1
        · exact bobPreKeyFiles_bounded compI0_cryptoEquationsHold hwf rfl x h2
    let t0 := mkTurn (filesOf (ssAliceBaseFiles w)) (filesOf (ssBobBaseFiles w)) [] false
    rw [initTurn_eq_mkTurn w hSpkId hKpkId]
    have hVal0 : ValidCall compI0 (compRecordsI0 w) t0 (ssCall0 w) := by
      have hNoSess0 : t0.records (compRecordsI0 w) "alice" = none := by
        dsimp only [t0]
        rw [← initTurn_eq_mkTurn w hSpkId hKpkId]
        exact initDirs_alice_no_session compI0 (compRecordsI0 w)
      have hc0Len : ssC0Coins.length = 192 := cliCoins0_length
      dsimp only [ValidCall, StdinBounded, BobCallAllowed, ssCall0, t0]
      exact ⟨hc0Len, trivial, by simpa [mkTurn] using hAliceBd, (fun h => nomatch h),
        rfl, rfl, rfl, rfl, hNoSess0, honestBundleDir_to_flat_and_honest hHonBun⟩
    have hInp0 : InputsFor (ssCall0 w) (t0.dirs "alice") (ssInp0 w) := by
      rw [ssInp0_eq_mkInp]
      exact inputsFor_of_cliFilePaths (ssCall0 w) (ssAliceBaseFiles w) hAliceFp
        (bundleFiles_cliFilePath (ssBundle w))
        (by rw [← commonFiles_alice_eq_ssAliceBaseFiles w]
            exact commonFiles_alice_bounded compI0_cryptoEquationsHold hwf)
        (fun x hx => ((honestBundleDir_to_flat_and_honest hHonBun).1 x hx).2)
        (by have hc0Len : ssC0Coins.length = 192 := cliCoins0_length; dsimp only [ssCall0]; omega)
    have hEv0 : runEventOf (ssCall0 w) (some (0, [])) = evInit := by
      have hpbf := parseBundleFiles_of_honestBundleDir hHonBun
      have hbunEq : bunBytes = bundleFast := by
        rw [bunBytes_eq]; rfl
      unfold runEventOf runInput ssCall0 evInit
      dsimp only
      rw [hpbf, Option.map_some, Option.getD_some, v3Bundle_blob_eq, ← hbunEq, cliCoins0_eq_ssC0Coins]
      rfl
    let t1 := mkTurn (filesOf (scrubList files0)) (filesOf (ssBobBaseFiles w)) [] false
    have hAfter0 : t0.after (compRecordsI0 w) (ssCall0 w) 0 [] (filesOf files0) = t1 := by
      rw [after_alice_mkTurn (w := w) rfl,
        scrub_filesOf_eq_filesOf_scrubList (validCall0Files_cliFilePath hValid0)]
      rfl
    have hVal1 : ValidCall compI0 (compRecordsI0 w) t1 ssCall1 := by
      have hc1Len : ssC1Coins.length = 64 := by decide +kernel
      have hptLen : ssC1Pt.length < 2 ^ 32 := by decide +kernel
      dsimp only [ValidCall, StdinBounded, BobCallAllowed, ssCall1, t1, mkTurn]
      exact ⟨hc1Len, hptLen,
        validCall0Files_scrub_bounded hValid0,
        (fun h => nomatch h), Or.inl rfl, rfl, rfl, by decide,
        validCall0Files_alice_records_ne_none hValid0 rfl (filesOf (ssBobBaseFiles w)) [] false⟩
    have hInp1 : InputsFor ssCall1 (t1.dirs "alice") (ssInp1 files0) := by
      rw [ssInp1_eq_mkInp]
      exact inputsFor_of_cliFilePaths ssCall1 (scrubList files0)
        (validCall0Files_scrub_cliFilePath hValid0) (fun _ h => nomatch h)
        (fun x hx => by
          have hv := hValid0; unfold ValidCall0Files at hv; simp only [Bool.and_eq_true] at hv
          exact of_decide_eq_true (List.all_eq_true.mp hv.1.2 x hx))
        (fun _ h => nomatch h)
        (by change ssC1Coins.length < 2 ^ 31; decide +kernel)
    have hEv1 : runEventOf ssCall1 (some (0, ssC1Out)) = evSend := by
      unfold runEventOf runInput ssCall1 evSend
      rw [ptB_eq_ssC1Pt, cB_eq_ssC1Coins, sentWirePlant_eq_ssC1Out]
      rfl
    let t2 := mkTurn (scrub (filesOf files1)) (filesOf (ssBobBaseFiles w))
      (sentBody ssC1Out).toList false
    have hAfter1 : t1.after (compRecordsI0 w) ssCall1 0 ssC1Out (filesOf files1) = t2 :=
      after_alice_mkTurn (w := w) rfl
    have hVal2 : ValidCall compI0 (compRecordsI0 w) t2 (ssCall2 v3C2Msg ssC2Coins) := by
      have hba : ("bob" : String) ≠ "alice" := by decide
      have hc2Len : ssC2Coins.length = 32 := by decide +kernel
      dsimp only [ValidCall, BobCallAllowed, ssCall2, t2]
      refine ⟨hc2Len, stdinBounded_recv_of_check hStdin2,
        by simpa [mkTurn, hba] using hBobBd, (fun h => nomatch h),
        Or.inr rfl, rfl, rfl, Or.inr ⟨rfl, Or.inl v3C2Msg_head_ne_whisper, ?_⟩⟩
      intro q hq
      have hPq2' := v3_pqFromHonest q hq
      rw [sentWireSS_eq_ssC1Out] at hPq2'
      exact hPq2'
    have hba : ("bob" : String) ≠ "alice" := by decide
    have hInp2 : InputsFor (ssCall2 v3C2Msg ssC2Coins) (t2.dirs "bob")
        (ssInp2 w v3C2Msg ssC2Coins) := by
      dsimp only [t2, mkTurn]
      simp only [hba, ↓reduceIte]
      rw [ssInp2_eq_mkInp]
      exact inputsFor_of_cliFilePaths (ssCall2 v3C2Msg ssC2Coins) (ssBobBaseFiles w) hBobFp
        (fun _ h => nomatch h)
        (by rw [← bobFiles_eq_ssBobBaseFiles w hSpkId hKpkId]
            intro x hx
            exact (List.mem_append.mp hx).elim
              (commonFiles_bob_bounded compI0_cryptoEquationsHold hwf x)
              (bobPreKeyFiles_bounded compI0_cryptoEquationsHold hwf rfl x))
        (fun _ h => nomatch h)
        (by change ssC2Coins.length < 2 ^ 31; decide +kernel)
    rw [← hEv0, ← hEv1, ← v3_ev2_eq]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal0 hInp0 ⟨hRun0, hSha0⟩ ?_
    rw [hAfter0]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal1 hInp1 ⟨hRun1, hSha1⟩ ?_
    rw [hAfter1]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal2 hInp2
      ⟨hRun2, realHooksAgreeOnInput_v3Inp2⟩ ?_
    exact CliTraces.done _
  · rw [← v3_cliEvents_eq]
    exact invertsGuarded_of_noInverts rfl

end

end Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept.ImplTrace
