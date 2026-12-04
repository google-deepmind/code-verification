/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Synthetic.Bug08.Witness
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.DefsI0 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.ImplTraceCalls -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.ImplTraceValid -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Common.RflKernel
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.I0Laws
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.TraceEvents
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.EvChainUnreach
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealGuardCore
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.ImplTraceStep
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealGuard0_2
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealGuard3
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealGuard4_5
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealGuard6_7
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealGuard8_9
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealGuard10_11
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealGuard12_13
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealGuard14_15
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealGuard16_17
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealGuard18_19
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealGuard20_21
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RealGuard22_23

/-!
# Direct-ELF 25-Call CLI Implementation Trace Builder for `EvictedChainSkippedKeyCli`

Reduces `(cliCompShapeElf addrs).ImplHalf evictedCompFitsPinned H trace` on any
`H : Arm64.Process.ElfImage` to 25 concrete `cliRunElf H addrs` call outcomes (`evInp0..24` →
`evOut0..24`) validated by `ValidCall0Files..ValidCall21Files` and `ValidCall23Files`:

- Calls `0..21` and `23`: guarded by the 12 parallel `RealGuard*` shards (`evAlice0..11`,
  `evBob0..10`) proving exact agreement between `evictedHooks0` and real libsignal hooks.
- Call `22` (`alice send "a5"`): input `evFiles21` is Alice's mutated 6-chain session record,
  discharged vacuously via `EvChainUnreach.realHooksAgreeOnInput_of_nonInit_sixRecvChains_alice`.
- Call `24` (`bob recv "skip-0"`): input `evFiles23` is Bob's mutated 6-chain session record,
  discharged vacuously via `EvChainUnreach.realHooksAgreeOnInput_of_nonInit_sixRecvChains`.
- Re-exports `evInp0..24`, `evOut0..24`, `evC1Out..evC24Out`, `ValidCall0Files..ValidCall21Files`,
  and `ValidCall23Files` into this namespace for `Call0..24.lean` and `ImplPlaced.lean`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.ImplTrace

open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoVerification.E2E (wireWhisper)
open CryptoVerification.SignalSession (CliElfAddrs Inputs Outcome cliRunElf filesOf pqRecvInputs pqSendInputs)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.Composed.Refinement (ProtocolSetupWF sentBody)
open DY.Libsignal.Composed.Refinement.Cli (
  BobCallAllowed CliCall CliTraces CliTurn DirectorySnapshot FilesBounded HonestBundleDir InputsFor
  PreKeyNoMatch RealHooksAgreeOnInput StdinBounded ValidCall aliceUuid bobUuid elfRelGuarded runEventOf
  runInput scrub
)
open DY.Libsignal.Composed.Refinement.Cli.ElfGuard (InputsEquiv)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open Symbolic.BugInjection (cliCompShapeElf)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace (
  checkRecvStdinBounded invertsGuarded_of_noInverts mkInp mkTurn scrubList
  scrub_filesOf_eq_filesOf_scrubList stdinBounded_recv_of_check
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsI0 (
  evictedCompFitsPinned evictedHooks0 evictedI0 evictedRecordsI0
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.I0Laws (
  evictedI0_cryptoEquationsHold evictedI0_externContractsHoldCli evictedI0_hooksAgreePlaced
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.EvChainUnreach (evP0)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuardCore (
  evAlice1 evAlice2 evAlice3 evAlice4 evAlice5 evAlice6 evAlice7 evAlice8 evAlice9 evAlice10 evAlice11
  evBob1 evBob2 evBob3 evBob4 evBob5 evBob6 evBob7 evBob8 evBob9 evBob10
  evCoins1Vec evCoins2Vec evCoins4Vec evCoins6Vec evCoins8Vec evCoins10Vec evCoins12Vec
  evCoins14Vec evCoins16Vec evCoins18Vec evCoins20Vec
  evRc5 evRc7 evRc9 evRc11 evRc13 evRc15 evRc17 evRc19 evRc21 evRc23
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.TraceEvents (
  body4Bytes body6Bytes body8Bytes body10Bytes body12Bytes body14Bytes body16Bytes body18Bytes
  body20Bytes body22Bytes
  bun0Raw_eq out0Raw_eq
  coins0Raw_eq coins1Raw_eq coins2Raw_eq coins3Raw_eq coins4Raw_eq coins5Raw_eq coins6Raw_eq
  coins7Raw_eq coins8Raw_eq coins9Raw_eq coins10Raw_eq coins11Raw_eq coins12Raw_eq coins13Raw_eq
  coins14Raw_eq coins15Raw_eq coins16Raw_eq coins17Raw_eq coins18Raw_eq coins19Raw_eq coins20Raw_eq
  coins21Raw_eq coins22Raw_eq coins23Raw_eq coins24Raw_eq
  ev0 ev1 ev2 ev3 ev4 ev5 ev6 ev7 ev8 ev9 ev10 ev11 ev12 ev13 ev14 ev15 ev16 ev17 ev18 ev19 ev20
  ev21 ev22 ev23 ev24 evEvents evEvents_eq
  out1Bytes out2Bytes
  out1Raw_eq out2Raw_eq out4Raw_eq out6Raw_eq out8Raw_eq out10Raw_eq out12Raw_eq out14Raw_eq
  out16Raw_eq out18Raw_eq out20Raw_eq out22Raw_eq
  out4_split_eq out6_split_eq out8_split_eq out10_split_eq out12_split_eq out14_split_eq
  out16_split_eq out18_split_eq out20_split_eq out22_split_eq
  out4_eq_whisper out6_eq_whisper out8_eq_whisper out10_eq_whisper out12_eq_whisper
  out14_eq_whisper out16_eq_whisper out18_eq_whisper out20_eq_whisper out22_eq_whisper
  pt1Bytes pt2Bytes pt4Bytes pt6Bytes pt8Bytes pt10Bytes pt12Bytes pt14Bytes pt16Bytes pt18Bytes
  pt20Bytes
  pt1Raw_eq pt2Raw_eq pt4Raw_eq pt6Raw_eq pt8Raw_eq pt10Raw_eq pt12Raw_eq pt14Raw_eq pt16Raw_eq
  pt18Raw_eq pt20Raw_eq pt22Raw_eq
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.ImplTraceCalls (
  evAliceBaseFiles evBobBaseFiles evBundle evSetup
  evC0Coins evC1Out evC2Out evC3Msg evC3Coins evC3Out evC4Out evC5Out evC6Out evC7Out evC8Out
  evC9Out evC10Out evC11Out evC12Out evC13Out evC14Out evC15Out evC16Out evC17Out evC18Out evC19Out
  evC20Out evC21Out evC22Out evC23Out evC24Msg evC24Coins evC24Out
  evCall0 evCall1 evCall2 evCall3 evCall4 evCall5 evCall6 evCall7 evCall8 evCall9 evCall10 evCall11
  evCall12 evCall13 evCall14 evCall15 evCall16 evCall17 evCall18 evCall19 evCall20 evCall21 evCall22
  evCall23 evCall24
  evInp0 evInp1 evInp2 evInp3 evInp4 evInp5 evInp6 evInp7 evInp8 evInp9 evInp10 evInp11 evInp12
  evInp13 evInp14 evInp15 evInp16 evInp17 evInp18 evInp19 evInp20 evInp21 evInp22 evInp23 evInp24
  evOut0 evOut1 evOut2 evOut3 evOut4 evOut5 evOut6 evOut7 evOut8 evOut9 evOut10 evOut11 evOut12
  evOut13 evOut14 evOut15 evOut16 evOut17 evOut18 evOut19 evOut20 evOut21 evOut22 evOut23 evOut24
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.ImplTraceValid (
  ValidCall0Files ValidCall1Files ValidCall2Files ValidCall3Files ValidCall4Files ValidCall5Files
  ValidCall6Files ValidCall7Files ValidCall8Files ValidCall9Files ValidCall10Files ValidCall11Files
  ValidCall12Files ValidCall13Files ValidCall14Files ValidCall15Files ValidCall16Files
  ValidCall17Files ValidCall18Files ValidCall19Files ValidCall20Files ValidCall21Files
  ValidCall23Files
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.ImplTraceStep (
  after_alice_mkTurn after_bob_mkTurn bobBaseFiles_no_session bobFiles_eq_evBobBaseFiles
  commonFiles_alice_eq_evAliceBaseFiles evAlice1Files_cliFilePath evAlice2Files_cliFilePath
  evAlice3Files_cliFilePath evAlice4Files_cliFilePath evAlice5Files_cliFilePath
  evAlice6Files_cliFilePath evAlice7Files_cliFilePath evAlice8Files_cliFilePath
  evAlice9Files_cliFilePath evAlice10Files_cliFilePath evAlice11Files_cliFilePath
  evBob1Files_cliFilePath evBob2Files_cliFilePath evBob3Files_cliFilePath evBob4Files_cliFilePath
  evBob5Files_cliFilePath evBob6Files_cliFilePath evBob7Files_cliFilePath evBob8Files_cliFilePath
  evBob9Files_cliFilePath evBob10Files_cliFilePath
  evBundle_blob_eq evCompFitsPinned_evHooks evInp0_inputsEquiv evInp3_inputsEquiv
  honestPublicBundle_eq_evBundle initTurn_eq_mkTurn inputsEquiv_recvWhisper_of_validSame
  inputsEquiv_send_of_validSame mem_append_left_of_forall mem_sentBody_append_right
  mem_sentBody_toList nat_repr_one not_preKeyNoMatch_of_send not_preKeyNoMatch_of_whisper
  out1_head_ne_whisper out2_head_ne_whisper pqFromHonest_of_mem pqFromHonest_of_prekey_mem
  realHooksAgreeOnInput_of_validSixChain_alice realHooksAgreeOnInput_of_validSixChain_bob
  sentBody_toList_length_le_one validSameFiles_alice_records_ne_none
  validSameFiles_bob_records_ne_none validSameFiles_cliFilePath validSameFiles_scrub_cliFilePath
  validSameFiles_scrub_len validSixChainFiles_alice_records_ne_none validSixChainFiles_cliFilePath
  validSixChainFiles_scrub_bounded validSixChainFiles_scrub_cliFilePath
  validSixChainFiles_scrub_len
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard0_2 (
  reachAlice_ev3 realHooksAgreeOnInput_ev0 realHooksAgreeOnInput_ev1 realHooksAgreeOnInput_ev2
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard3 (
  reachBob_ev1 realHooksAgreeOnInput_ev3
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard4_5 (
  realHooksAgreeOnInput_ev4 realHooksAgreeOnInput_ev5 stepAlice_ev4 stepBob_ev2
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard6_7 (
  realHooksAgreeOnInput_ev6 realHooksAgreeOnInput_ev7 stepAlice_ev5 stepBob_ev3
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard8_9 (
  realHooksAgreeOnInput_ev8 realHooksAgreeOnInput_ev9 stepAlice_ev6 stepBob_ev4
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard10_11 (
  realHooksAgreeOnInput_ev10 realHooksAgreeOnInput_ev11 stepAlice_ev7 stepBob_ev5
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard12_13 (
  realHooksAgreeOnInput_ev12 realHooksAgreeOnInput_ev13 stepAlice_ev8 stepBob_ev6
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard14_15 (
  realHooksAgreeOnInput_ev14 realHooksAgreeOnInput_ev15 stepAlice_ev9 stepBob_ev7
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard16_17 (
  realHooksAgreeOnInput_ev16 realHooksAgreeOnInput_ev17 stepAlice_ev10 stepBob_ev8
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard18_19 (
  realHooksAgreeOnInput_ev18 realHooksAgreeOnInput_ev19 stepAlice_ev11 stepBob_ev9
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard20_21 (
  realHooksAgreeOnInput_ev20 realHooksAgreeOnInput_ev21 stepBob_ev10
)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RealGuard22_23 (
  realHooksAgreeOnInput_ev23
)
open Symbolic.Proofs.Tests.Refinement.Cli (
  CliFilePath bobPreKeyFiles_bounded bobPreKeyFiles_cliFilePath bundleFiles_cliFilePath
  commonFiles_alice_bounded commonFiles_alice_cliFilePath commonFiles_bob_bounded
  commonFiles_bob_cliFilePath filesBounded_of_cliFilePaths honestBundleDir_honestPublicBundle
  honestBundleDir_to_flat_and_honest initDirs_alice_no_session inputsFor_of_cliFilePaths
  parseBundleFiles_of_honestBundleDir
)

public section
set_option autoImplicit false
set_option maxRecDepth 200000

export Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.ImplTraceCalls (
  evInp0 evInp1 evInp2 evInp3 evInp4 evInp5 evInp6 evInp7
  evInp8 evInp9 evInp10 evInp11 evInp12 evInp13 evInp14 evInp15
  evInp16 evInp17 evInp18 evInp19 evInp20 evInp21 evInp22 evInp23
  evInp24 evOut0 evOut1 evOut2 evOut3 evOut4 evOut5 evOut6
  evOut7 evOut8 evOut9 evOut10 evOut11 evOut12 evOut13 evOut14
  evOut15 evOut16 evOut17 evOut18 evOut19 evOut20 evOut21 evOut22
  evOut23 evOut24 evC1Out evC2Out evC3Out evC4Out evC5Out evC6Out
  evC7Out evC8Out evC9Out evC10Out evC11Out evC12Out evC13Out evC14Out
  evC15Out evC16Out evC17Out evC18Out evC19Out evC20Out evC21Out evC22Out
  evC23Out evC24Out
)

export Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.ImplTraceValid (
  ValidCall0Files ValidCall1Files ValidCall2Files ValidCall3Files ValidCall4Files ValidCall5Files ValidCall6Files ValidCall7Files
  ValidCall8Files ValidCall9Files ValidCall10Files ValidCall11Files ValidCall12Files ValidCall13Files ValidCall14Files ValidCall15Files
  ValidCall16Files ValidCall17Files ValidCall18Files ValidCall19Files ValidCall20Files ValidCall21Files ValidCall23Files
)

/-! ## Generic Single-Step `CliTraces.step` Combinators -/

private theorem aliceSendStep
    {H : Arm64.Process.ElfImage} {addrs : CliElfAddrs}
    {bDir : DirectorySnapshot} {sent : List HwBytes}
    {prevFiles outFiles : List (String × HwBytes)}
    {c : CliCall} {inp : Inputs} {out : HwBytes} {ev : RunEvent}
    {evs : List DY.Libsignal.HwEvents.CliEvent}
    (hparty : c.party = "alice")
    (hcmd : c.cmd = .send ⟨bobUuid, 1⟩)
    (hbundle : c.bundle = [])
    (hcoinsLen : c.coins.length = 64)
    (hptLen : c.stdin.length < 2 ^ 32)
    (hsentLen : sent.length < 2 ^ 32 - 1)
    (hPrevFp : ∀ x ∈ scrubList prevFiles, CliFilePath x.1)
    (hPrevLen : ∀ x ∈ scrubList prevFiles, x.2.length < 2 ^ 31)
    (hRecNe : (mkTurn (filesOf (scrubList prevFiles)) bDir sent false).records
        (evictedRecordsI0 evSetup) "alice" ≠ none)
    (hInpEq : inp = mkInp c (scrubList prevFiles))
    (hRun : cliRunElf H addrs inp = some (.exited 0 out (filesOf outFiles)))
    (hGuard : RealHooksAgreeOnInput evictedHooks0 inp)
    (hEv : runEventOf c (some (0, out)) = ev)
    (hCont : CliTraces (elfRelGuarded H evictedI0 evictedHooks0) evictedI0 (evictedRecordsI0 evSetup)
      (mkTurn (scrub (filesOf outFiles)) bDir (sent ++ (sentBody out).toList) false) evs) :
    CliTraces (elfRelGuarded H evictedI0 evictedHooks0) evictedI0 (evictedRecordsI0 evSetup)
      (mkTurn (filesOf (scrubList prevFiles)) bDir sent false) (.run ev :: evs) := by
  have hVal : ValidCall evictedI0 (evictedRecordsI0 evSetup)
      (mkTurn (filesOf (scrubList prevFiles)) bDir sent false) c := by
    unfold ValidCall StdinBounded BobCallAllowed
    rw [hcmd, hparty]
    refine ⟨?_, hptLen, by simpa [mkTurn] using filesBounded_of_cliFilePaths hPrevFp hPrevLen,
      (fun h => nomatch h), Or.inl rfl, rfl, hbundle, hsentLen, ?_⟩
    · simpa [DY.Libsignal.Composed.Refinement.Cli.coinsLen] using hcoinsLen
    · exact hRecNe
  have hInp : InputsFor c ((mkTurn (filesOf (scrubList prevFiles)) bDir sent false).dirs c.party) inp := by
    rw [hparty, hInpEq]
    dsimp only [mkTurn]
    simp only [↓reduceIte]
    exact inputsFor_of_cliFilePaths c (scrubList prevFiles) hPrevFp
      (fun x hx => by rw [hbundle] at hx; nomatch hx)
      hPrevLen (fun x hx => by rw [hbundle] at hx; nomatch hx) (by omega)
  have hAfter :
      (mkTurn (filesOf (scrubList prevFiles)) bDir sent false).after
        (evictedRecordsI0 evSetup) c 0 out (filesOf outFiles) =
      mkTurn (scrub (filesOf outFiles)) bDir (sent ++ (sentBody out).toList) false := by
    rw [after_alice_mkTurn hparty, hcmd]
  rw [← hEv]
  refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal hInp ⟨hRun, hGuard⟩ ?_
  rw [hAfter]
  exact hCont

private theorem bobSendStep
    {H : Arm64.Process.ElfImage} {addrs : CliElfAddrs}
    {aDir : DirectorySnapshot} {sent : List HwBytes}
    {prevFiles outFiles : List (String × HwBytes)}
    {c : CliCall} {inp : Inputs} {out : HwBytes} {ev : RunEvent}
    {evs : List DY.Libsignal.HwEvents.CliEvent}
    (hparty : c.party = "bob")
    (hcmd : c.cmd = .send ⟨aliceUuid, 1⟩)
    (hbundle : c.bundle = [])
    (hcoinsLen : c.coins.length = 64)
    (hptLen : c.stdin.length < 2 ^ 32)
    (hsentLen : sent.length < 2 ^ 32 - 1)
    (hPrevFp : ∀ x ∈ scrubList prevFiles, CliFilePath x.1)
    (hPrevLen : ∀ x ∈ scrubList prevFiles, x.2.length < 2 ^ 31)
    (hRecNe : (mkTurn aDir (filesOf (scrubList prevFiles)) sent false).records
        (evictedRecordsI0 evSetup) "bob" ≠ none)
    (hInpEq : inp = mkInp c (scrubList prevFiles))
    (hRun : cliRunElf H addrs inp = some (.exited 0 out (filesOf outFiles)))
    (hGuard : RealHooksAgreeOnInput evictedHooks0 inp)
    (hEv : runEventOf c (some (0, out)) = ev)
    (hCont : CliTraces (elfRelGuarded H evictedI0 evictedHooks0) evictedI0 (evictedRecordsI0 evSetup)
      (mkTurn aDir (scrub (filesOf outFiles)) (sent ++ (sentBody out).toList) false) evs) :
    CliTraces (elfRelGuarded H evictedI0 evictedHooks0) evictedI0 (evictedRecordsI0 evSetup)
      (mkTurn aDir (filesOf (scrubList prevFiles)) sent false) (.run ev :: evs) := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hVal : ValidCall evictedI0 (evictedRecordsI0 evSetup)
      (mkTurn aDir (filesOf (scrubList prevFiles)) sent false) c := by
    unfold ValidCall StdinBounded BobCallAllowed
    rw [hcmd, hparty]
    refine ⟨?_, hptLen, by simpa [mkTurn, hba] using filesBounded_of_cliFilePaths hPrevFp hPrevLen,
      (fun h => nomatch h), Or.inr rfl, ?_, hbundle, hsentLen, ?_⟩
    · simpa [DY.Libsignal.Composed.Refinement.Cli.coinsLen] using hcoinsLen
    · rfl
    · exact hRecNe
  have hInp : InputsFor c ((mkTurn aDir (filesOf (scrubList prevFiles)) sent false).dirs c.party) inp := by
    rw [hparty, hInpEq]
    dsimp only [mkTurn]
    simp only [hba, ↓reduceIte]
    exact inputsFor_of_cliFilePaths c (scrubList prevFiles) hPrevFp
      (fun x hx => by rw [hbundle] at hx; nomatch hx)
      hPrevLen (fun x hx => by rw [hbundle] at hx; nomatch hx) (by omega)
  have hAfter :
      (mkTurn aDir (filesOf (scrubList prevFiles)) sent false).after
        (evictedRecordsI0 evSetup) c 0 out (filesOf outFiles) =
      mkTurn aDir (scrub (filesOf outFiles)) (sent ++ (sentBody out).toList) false := by
    rw [after_bob_mkTurn hparty (not_preKeyNoMatch_of_send hcmd), hcmd]
  rw [← hEv]
  refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal hInp ⟨hRun, hGuard⟩ ?_
  rw [hAfter]
  exact hCont

private theorem aliceRecvWhisperStep
    {H : Arm64.Process.ElfImage} {addrs : CliElfAddrs}
    {bDir : DirectorySnapshot} {sent : List HwBytes}
    {prevFiles outFiles : List (String × HwBytes)}
    {c : CliCall} {inp : Inputs} {out body : HwBytes} {ev : RunEvent}
    {evs : List DY.Libsignal.HwEvents.CliEvent}
    (hparty : c.party = "alice")
    (hcmd : c.cmd = .recv ⟨bobUuid, 1⟩)
    (hbundle : c.bundle = [])
    (hcoinsLen : c.coins.length = 32)
    (hStdin : checkRecvStdinBounded c.stdin = true)
    (hSplit : c.stdin = wireWhisperTag :: body)
    (hMem : body ∈ sent)
    (hPrevFp : ∀ x ∈ scrubList prevFiles, CliFilePath x.1)
    (hPrevLen : ∀ x ∈ scrubList prevFiles, x.2.length < 2 ^ 31)
    (hRecNe : (mkTurn (filesOf (scrubList prevFiles)) bDir sent false).records
        (evictedRecordsI0 evSetup) "alice" ≠ none)
    (hInpEq : inp = mkInp c (scrubList prevFiles))
    (hRun : cliRunElf H addrs inp = some (.exited 0 out (filesOf outFiles)))
    (hGuard : RealHooksAgreeOnInput evictedHooks0 inp)
    (hEv : runEventOf c (some (0, out)) = ev)
    (hCont : CliTraces (elfRelGuarded H evictedI0 evictedHooks0) evictedI0 (evictedRecordsI0 evSetup)
      (mkTurn (scrub (filesOf outFiles)) bDir sent false) evs) :
    CliTraces (elfRelGuarded H evictedI0 evictedHooks0) evictedI0 (evictedRecordsI0 evSetup)
      (mkTurn (filesOf (scrubList prevFiles)) bDir sent false) (.run ev :: evs) := by
  have hVal : ValidCall evictedI0 (evictedRecordsI0 evSetup)
      (mkTurn (filesOf (scrubList prevFiles)) bDir sent false) c := by
    unfold ValidCall BobCallAllowed
    have hsb : StdinBounded c := by
      have hce : c = { party := c.party, cmd := .recv ⟨bobUuid, 1⟩, bundle := [],
                       stdin := c.stdin, coins := c.coins } := by
        cases c; cases hcmd; cases hbundle; rfl
      rw [hce]; exact stdinBounded_recv_of_check hStdin
    rw [hcmd, hparty]
    refine ⟨?_, hsb,
      by simpa [mkTurn] using filesBounded_of_cliFilePaths hPrevFp hPrevLen,
      (fun h => nomatch h), Or.inl rfl, rfl, hbundle,
      Or.inl ⟨hRecNe, body, hSplit, pqFromHonest_of_mem hMem⟩⟩
    simpa [DY.Libsignal.Composed.Refinement.Cli.coinsLen] using hcoinsLen
  have hInp : InputsFor c ((mkTurn (filesOf (scrubList prevFiles)) bDir sent false).dirs c.party) inp := by
    rw [hparty, hInpEq]
    dsimp only [mkTurn]
    simp only [↓reduceIte]
    exact inputsFor_of_cliFilePaths c (scrubList prevFiles) hPrevFp
      (fun x hx => by rw [hbundle] at hx; nomatch hx)
      hPrevLen (fun x hx => by rw [hbundle] at hx; nomatch hx) (by omega)
  have hAfter :
      (mkTurn (filesOf (scrubList prevFiles)) bDir sent false).after
        (evictedRecordsI0 evSetup) c 0 out (filesOf outFiles) =
      mkTurn (scrub (filesOf outFiles)) bDir sent false := by
    rw [after_alice_mkTurn hparty, hcmd]; simp
  rw [← hEv]
  refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal hInp ⟨hRun, hGuard⟩ ?_
  rw [hAfter]
  exact hCont

private theorem bobRecvWhisperStep
    {H : Arm64.Process.ElfImage} {addrs : CliElfAddrs}
    {aDir : DirectorySnapshot} {sent : List HwBytes}
    {prevFiles outFiles : List (String × HwBytes)}
    {c : CliCall} {inp : Inputs} {out body : HwBytes} {ev : RunEvent}
    {evs : List DY.Libsignal.HwEvents.CliEvent}
    (hparty : c.party = "bob")
    (hcmd : c.cmd = .recv ⟨aliceUuid, 1⟩)
    (hbundle : c.bundle = [])
    (hcoinsLen : c.coins.length = 32)
    (hStdin : checkRecvStdinBounded c.stdin = true)
    (hSplit : c.stdin = wireWhisperTag :: body)
    (hMem : body ∈ sent)
    (hPrevFp : ∀ x ∈ scrubList prevFiles, CliFilePath x.1)
    (hPrevLen : ∀ x ∈ scrubList prevFiles, x.2.length < 2 ^ 31)
    (hRecNe : (mkTurn aDir (filesOf (scrubList prevFiles)) sent false).records
        (evictedRecordsI0 evSetup) "bob" ≠ none)
    (hInpEq : inp = mkInp c (scrubList prevFiles))
    (hRun : cliRunElf H addrs inp = some (.exited 0 out (filesOf outFiles)))
    (hGuard : RealHooksAgreeOnInput evictedHooks0 inp)
    (hEv : runEventOf c (some (0, out)) = ev)
    (hCont : CliTraces (elfRelGuarded H evictedI0 evictedHooks0) evictedI0 (evictedRecordsI0 evSetup)
      (mkTurn aDir (scrub (filesOf outFiles)) sent false) evs) :
    CliTraces (elfRelGuarded H evictedI0 evictedHooks0) evictedI0 (evictedRecordsI0 evSetup)
      (mkTurn aDir (filesOf (scrubList prevFiles)) sent false) (.run ev :: evs) := by
  have hba : ("bob" : String) ≠ "alice" := by decide
  have hVal : ValidCall evictedI0 (evictedRecordsI0 evSetup)
      (mkTurn aDir (filesOf (scrubList prevFiles)) sent false) c := by
    unfold ValidCall BobCallAllowed
    have hsb : StdinBounded c := by
      have hce : c = { party := c.party, cmd := .recv ⟨aliceUuid, 1⟩, bundle := [],
                       stdin := c.stdin, coins := c.coins } := by
        cases c; cases hcmd; cases hbundle; rfl
      rw [hce]; exact stdinBounded_recv_of_check hStdin
    rw [hcmd, hparty]
    refine ⟨?_, hsb,
      by simpa [mkTurn, hba] using filesBounded_of_cliFilePaths hPrevFp hPrevLen,
      (fun h => nomatch h), Or.inr rfl, rfl, hbundle,
      Or.inl ⟨hRecNe, body, hSplit, pqFromHonest_of_mem hMem⟩⟩
    simpa [DY.Libsignal.Composed.Refinement.Cli.coinsLen] using hcoinsLen
  have hInp : InputsFor c ((mkTurn aDir (filesOf (scrubList prevFiles)) sent false).dirs c.party) inp := by
    rw [hparty, hInpEq]
    dsimp only [mkTurn]
    simp only [hba, ↓reduceIte]
    exact inputsFor_of_cliFilePaths c (scrubList prevFiles) hPrevFp
      (fun x hx => by rw [hbundle] at hx; nomatch hx)
      hPrevLen (fun x hx => by rw [hbundle] at hx; nomatch hx) (by omega)
  have hAfter :
      (mkTurn aDir (filesOf (scrubList prevFiles)) sent false).after
        (evictedRecordsI0 evSetup) c 0 out (filesOf outFiles) =
      mkTurn aDir (scrub (filesOf outFiles)) sent false := by
    rw [after_bob_mkTurn hparty (not_preKeyNoMatch_of_whisper hSplit), hcmd]; simp
  rw [← hEv]
  refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal hInp ⟨hRun, hGuard⟩ ?_
  rw [hAfter]
  exact hCont

/-! ## Per-Call `InputsEquiv`, `mkInp`, and `runEventOf` Bridges -/

private theorem evInp1_inputsEquiv {files0 : List (String × HwBytes)}
    (hValid : ValidCall0Files files0 = true) :
    InputsEquiv (evInp1 files0) (pqSendInputs evP0 evAlice1 pt1Bytes evCoins1Vec) :=
  inputsEquiv_send_of_validSame hValid evAlice1Files_cliFilePath
    (by rfl_kernel) rfl rfl
    (congrArg (scrubList files0 ++ ·) (by rfl_kernel))

private theorem evInp2_inputsEquiv {files1 : List (String × HwBytes)}
    (hValid : ValidCall1Files files1 = true) :
    InputsEquiv (evInp2 files1) (pqSendInputs evP0 evAlice2 pt2Bytes evCoins2Vec) :=
  inputsEquiv_send_of_validSame hValid evAlice2Files_cliFilePath
    (by rfl_kernel) rfl rfl
    (congrArg (scrubList files1 ++ ·) (by rfl_kernel))

private theorem evInp4_inputsEquiv {files3 : List (String × HwBytes)}
    (hValid : ValidCall3Files files3 = true) :
    InputsEquiv (evInp4 files3) (pqSendInputs evP0 evBob1 pt4Bytes evCoins4Vec) :=
  inputsEquiv_send_of_validSame hValid evBob1Files_cliFilePath
    (by rfl_kernel) rfl rfl
    (congrArg (scrubList files3 ++ ·) (by rfl_kernel))

private theorem evInp6_inputsEquiv {files5 : List (String × HwBytes)}
    (hValid : ValidCall5Files files5 = true) :
    InputsEquiv (evInp6 files5) (pqSendInputs evP0 evAlice4 pt6Bytes evCoins6Vec) :=
  inputsEquiv_send_of_validSame hValid evAlice4Files_cliFilePath
    (by rfl_kernel) rfl rfl
    (congrArg (scrubList files5 ++ ·) (by rfl_kernel))

private theorem evInp8_inputsEquiv {files7 : List (String × HwBytes)}
    (hValid : ValidCall7Files files7 = true) :
    InputsEquiv (evInp8 files7) (pqSendInputs evP0 evBob3 pt8Bytes evCoins8Vec) :=
  inputsEquiv_send_of_validSame hValid evBob3Files_cliFilePath
    (by rfl_kernel) rfl rfl
    (congrArg (scrubList files7 ++ ·) (by rfl_kernel))

private theorem evInp10_inputsEquiv {files9 : List (String × HwBytes)}
    (hValid : ValidCall9Files files9 = true) :
    InputsEquiv (evInp10 files9) (pqSendInputs evP0 evAlice6 pt10Bytes evCoins10Vec) :=
  inputsEquiv_send_of_validSame hValid evAlice6Files_cliFilePath
    (by rfl_kernel) rfl rfl
    (congrArg (scrubList files9 ++ ·) (by rfl_kernel))

private theorem evInp12_inputsEquiv {files11 : List (String × HwBytes)}
    (hValid : ValidCall11Files files11 = true) :
    InputsEquiv (evInp12 files11) (pqSendInputs evP0 evBob5 pt12Bytes evCoins12Vec) :=
  inputsEquiv_send_of_validSame hValid evBob5Files_cliFilePath
    (by rfl_kernel) rfl rfl
    (congrArg (scrubList files11 ++ ·) (by rfl_kernel))

private theorem evInp14_inputsEquiv {files13 : List (String × HwBytes)}
    (hValid : ValidCall13Files files13 = true) :
    InputsEquiv (evInp14 files13) (pqSendInputs evP0 evAlice8 pt14Bytes evCoins14Vec) :=
  inputsEquiv_send_of_validSame hValid evAlice8Files_cliFilePath
    (by rfl_kernel) rfl rfl
    (congrArg (scrubList files13 ++ ·) (by rfl_kernel))

private theorem evInp16_inputsEquiv {files15 : List (String × HwBytes)}
    (hValid : ValidCall15Files files15 = true) :
    InputsEquiv (evInp16 files15) (pqSendInputs evP0 evBob7 pt16Bytes evCoins16Vec) :=
  inputsEquiv_send_of_validSame hValid evBob7Files_cliFilePath
    (by rfl_kernel) rfl rfl
    (congrArg (scrubList files15 ++ ·) (by rfl_kernel))

private theorem evInp18_inputsEquiv {files17 : List (String × HwBytes)}
    (hValid : ValidCall17Files files17 = true) :
    InputsEquiv (evInp18 files17) (pqSendInputs evP0 evAlice10 pt18Bytes evCoins18Vec) :=
  inputsEquiv_send_of_validSame hValid evAlice10Files_cliFilePath
    (by rfl_kernel) rfl rfl
    (congrArg (scrubList files17 ++ ·) (by rfl_kernel))

private theorem evInp20_inputsEquiv {files19 : List (String × HwBytes)}
    (hValid : ValidCall19Files files19 = true) :
    InputsEquiv (evInp20 files19) (pqSendInputs evP0 evBob9 pt20Bytes evCoins20Vec) :=
  inputsEquiv_send_of_validSame hValid evBob9Files_cliFilePath
    (by rfl_kernel) rfl rfl
    (congrArg (scrubList files19 ++ ·) (by rfl_kernel))

private theorem evInp5_inputsEquiv {files2 : List (String × HwBytes)}
    (hValid : ValidCall2Files files2 = true) :
    InputsEquiv (evInp5 files2) (pqRecvInputs evP0 evAlice3 (wireWhisper :: body4Bytes) evRc5) :=
  inputsEquiv_recvWhisper_of_validSame hValid evAlice3Files_cliFilePath
    (by rfl_kernel) rfl out4_eq_whisper
    (congrArg (scrubList files2 ++ ·) (by rfl_kernel))

private theorem evInp7_inputsEquiv {files4 : List (String × HwBytes)}
    (hValid : ValidCall4Files files4 = true) :
    InputsEquiv (evInp7 files4) (pqRecvInputs evP0 evBob2 (wireWhisper :: body6Bytes) evRc7) :=
  inputsEquiv_recvWhisper_of_validSame hValid evBob2Files_cliFilePath
    (by rfl_kernel) rfl out6_eq_whisper
    (congrArg (scrubList files4 ++ ·) (by rfl_kernel))

private theorem evInp9_inputsEquiv {files6 : List (String × HwBytes)}
    (hValid : ValidCall6Files files6 = true) :
    InputsEquiv (evInp9 files6) (pqRecvInputs evP0 evAlice5 (wireWhisper :: body8Bytes) evRc9) :=
  inputsEquiv_recvWhisper_of_validSame hValid evAlice5Files_cliFilePath
    (by rfl_kernel) rfl out8_eq_whisper
    (congrArg (scrubList files6 ++ ·) (by rfl_kernel))

private theorem evInp11_inputsEquiv {files8 : List (String × HwBytes)}
    (hValid : ValidCall8Files files8 = true) :
    InputsEquiv (evInp11 files8) (pqRecvInputs evP0 evBob4 (wireWhisper :: body10Bytes) evRc11) :=
  inputsEquiv_recvWhisper_of_validSame hValid evBob4Files_cliFilePath
    (by rfl_kernel) rfl out10_eq_whisper
    (congrArg (scrubList files8 ++ ·) (by rfl_kernel))

private theorem evInp13_inputsEquiv {files10 : List (String × HwBytes)}
    (hValid : ValidCall10Files files10 = true) :
    InputsEquiv (evInp13 files10) (pqRecvInputs evP0 evAlice7 (wireWhisper :: body12Bytes) evRc13) :=
  inputsEquiv_recvWhisper_of_validSame hValid evAlice7Files_cliFilePath
    (by rfl_kernel) rfl out12_eq_whisper
    (congrArg (scrubList files10 ++ ·) (by rfl_kernel))

private theorem evInp15_inputsEquiv {files12 : List (String × HwBytes)}
    (hValid : ValidCall12Files files12 = true) :
    InputsEquiv (evInp15 files12) (pqRecvInputs evP0 evBob6 (wireWhisper :: body14Bytes) evRc15) :=
  inputsEquiv_recvWhisper_of_validSame hValid evBob6Files_cliFilePath
    (by rfl_kernel) rfl out14_eq_whisper
    (congrArg (scrubList files12 ++ ·) (by rfl_kernel))

private theorem evInp17_inputsEquiv {files14 : List (String × HwBytes)}
    (hValid : ValidCall14Files files14 = true) :
    InputsEquiv (evInp17 files14) (pqRecvInputs evP0 evAlice9 (wireWhisper :: body16Bytes) evRc17) :=
  inputsEquiv_recvWhisper_of_validSame hValid evAlice9Files_cliFilePath
    (by rfl_kernel) rfl out16_eq_whisper
    (congrArg (scrubList files14 ++ ·) (by rfl_kernel))

private theorem evInp19_inputsEquiv {files16 : List (String × HwBytes)}
    (hValid : ValidCall16Files files16 = true) :
    InputsEquiv (evInp19 files16) (pqRecvInputs evP0 evBob8 (wireWhisper :: body18Bytes) evRc19) :=
  inputsEquiv_recvWhisper_of_validSame hValid evBob8Files_cliFilePath
    (by rfl_kernel) rfl out18_eq_whisper
    (congrArg (scrubList files16 ++ ·) (by rfl_kernel))

private theorem evInp21_inputsEquiv {files18 : List (String × HwBytes)}
    (hValid : ValidCall18Files files18 = true) :
    InputsEquiv (evInp21 files18) (pqRecvInputs evP0 evAlice11 (wireWhisper :: body20Bytes) evRc21) :=
  inputsEquiv_recvWhisper_of_validSame hValid evAlice11Files_cliFilePath
    (by rfl_kernel) rfl out20_eq_whisper
    (congrArg (scrubList files18 ++ ·) (by rfl_kernel))

private theorem evInp23_inputsEquiv {files20 : List (String × HwBytes)}
    (hValid : ValidCall20Files files20 = true) :
    InputsEquiv (evInp23 files20) (pqRecvInputs evP0 evBob10 (wireWhisper :: body22Bytes) evRc23) :=
  inputsEquiv_recvWhisper_of_validSame hValid evBob10Files_cliFilePath
    (by rfl_kernel) rfl out22_eq_whisper
    (congrArg (scrubList files20 ++ ·) (by rfl_kernel))

private theorem evInp0_eq_mkInp :
    evInp0 = mkInp evCall0 (evAliceBaseFiles evSetup) := by
  simp [evInp0, mkInp, evCall0, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem evInp3_eq_mkInp :
    evInp3 = mkInp evCall3 (evBobBaseFiles evSetup) := by
  simp [evInp3, mkInp, evCall3, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem evInp1_eq_mkInp (files0 : List (String × HwBytes)) :
    evInp1 files0 = mkInp evCall1 (scrubList files0) := by
  simp [evInp1, mkInp, evCall1, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem evInp2_eq_mkInp (files1 : List (String × HwBytes)) :
    evInp2 files1 = mkInp evCall2 (scrubList files1) := by
  simp [evInp2, mkInp, evCall2, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem evInp4_eq_mkInp (files3 : List (String × HwBytes)) :
    evInp4 files3 = mkInp evCall4 (scrubList files3) := by
  simp [evInp4, mkInp, evCall4, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem evInp5_eq_mkInp (files2 : List (String × HwBytes)) :
    evInp5 files2 = mkInp evCall5 (scrubList files2) := by
  simp [evInp5, mkInp, evCall5, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem evInp6_eq_mkInp (files5 : List (String × HwBytes)) :
    evInp6 files5 = mkInp evCall6 (scrubList files5) := by
  simp [evInp6, mkInp, evCall6, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem evInp7_eq_mkInp (files4 : List (String × HwBytes)) :
    evInp7 files4 = mkInp evCall7 (scrubList files4) := by
  simp [evInp7, mkInp, evCall7, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem evInp8_eq_mkInp (files7 : List (String × HwBytes)) :
    evInp8 files7 = mkInp evCall8 (scrubList files7) := by
  simp [evInp8, mkInp, evCall8, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem evInp9_eq_mkInp (files6 : List (String × HwBytes)) :
    evInp9 files6 = mkInp evCall9 (scrubList files6) := by
  simp [evInp9, mkInp, evCall9, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem evInp10_eq_mkInp (files9 : List (String × HwBytes)) :
    evInp10 files9 = mkInp evCall10 (scrubList files9) := by
  simp [evInp10, mkInp, evCall10, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem evInp11_eq_mkInp (files8 : List (String × HwBytes)) :
    evInp11 files8 = mkInp evCall11 (scrubList files8) := by
  simp [evInp11, mkInp, evCall11, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem evInp12_eq_mkInp (files11 : List (String × HwBytes)) :
    evInp12 files11 = mkInp evCall12 (scrubList files11) := by
  simp [evInp12, mkInp, evCall12, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem evInp13_eq_mkInp (files10 : List (String × HwBytes)) :
    evInp13 files10 = mkInp evCall13 (scrubList files10) := by
  simp [evInp13, mkInp, evCall13, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem evInp14_eq_mkInp (files13 : List (String × HwBytes)) :
    evInp14 files13 = mkInp evCall14 (scrubList files13) := by
  simp [evInp14, mkInp, evCall14, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem evInp15_eq_mkInp (files12 : List (String × HwBytes)) :
    evInp15 files12 = mkInp evCall15 (scrubList files12) := by
  simp [evInp15, mkInp, evCall15, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem evInp16_eq_mkInp (files15 : List (String × HwBytes)) :
    evInp16 files15 = mkInp evCall16 (scrubList files15) := by
  simp [evInp16, mkInp, evCall16, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem evInp17_eq_mkInp (files14 : List (String × HwBytes)) :
    evInp17 files14 = mkInp evCall17 (scrubList files14) := by
  simp [evInp17, mkInp, evCall17, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem evInp18_eq_mkInp (files17 : List (String × HwBytes)) :
    evInp18 files17 = mkInp evCall18 (scrubList files17) := by
  simp [evInp18, mkInp, evCall18, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem evInp19_eq_mkInp (files16 : List (String × HwBytes)) :
    evInp19 files16 = mkInp evCall19 (scrubList files16) := by
  simp [evInp19, mkInp, evCall19, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem evInp20_eq_mkInp (files19 : List (String × HwBytes)) :
    evInp20 files19 = mkInp evCall20 (scrubList files19) := by
  simp [evInp20, mkInp, evCall20, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem evInp21_eq_mkInp (files18 : List (String × HwBytes)) :
    evInp21 files18 = mkInp evCall21 (scrubList files18) := by
  simp [evInp21, mkInp, evCall21, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem evInp22_eq_mkInp (files21 : List (String × HwBytes)) :
    evInp22 files21 = mkInp evCall22 (scrubList files21) := by
  simp [evInp22, mkInp, evCall22, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem evInp23_eq_mkInp (files20 : List (String × HwBytes)) :
    evInp23 files20 = mkInp evCall23 (scrubList files20) := by
  simp [evInp23, mkInp, evCall23, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem evInp24_eq_mkInp (files23 : List (String × HwBytes)) :
    evInp24 files23 = mkInp evCall24 (scrubList files23) := by
  simp [evInp24, mkInp, evCall24, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem ev1_run_eq : runEventOf evCall1 (some (0, evC1Out)) = ev1 := by
  unfold runEventOf runInput evCall1 ev1; rw [pt1Raw_eq, coins1Raw_eq, out1Raw_eq]; rfl

private theorem ev2_run_eq : runEventOf evCall2 (some (0, evC2Out)) = ev2 := by
  unfold runEventOf runInput evCall2 ev2; rw [pt2Raw_eq, coins2Raw_eq, out2Raw_eq]; rfl

private theorem ev4_run_eq : runEventOf evCall4 (some (0, evC4Out)) = ev4 := by
  unfold runEventOf runInput evCall4 ev4; rw [pt4Raw_eq, coins4Raw_eq, out4Raw_eq]; rfl

private theorem ev6_run_eq : runEventOf evCall6 (some (0, evC6Out)) = ev6 := by
  unfold runEventOf runInput evCall6 ev6; rw [pt6Raw_eq, coins6Raw_eq, out6Raw_eq]; rfl

private theorem ev8_run_eq : runEventOf evCall8 (some (0, evC8Out)) = ev8 := by
  unfold runEventOf runInput evCall8 ev8; rw [pt8Raw_eq, coins8Raw_eq, out8Raw_eq]; rfl

private theorem ev10_run_eq : runEventOf evCall10 (some (0, evC10Out)) = ev10 := by
  unfold runEventOf runInput evCall10 ev10; rw [pt10Raw_eq, coins10Raw_eq, out10Raw_eq]; rfl

private theorem ev12_run_eq : runEventOf evCall12 (some (0, evC12Out)) = ev12 := by
  unfold runEventOf runInput evCall12 ev12; rw [pt12Raw_eq, coins12Raw_eq, out12Raw_eq]; rfl

private theorem ev14_run_eq : runEventOf evCall14 (some (0, evC14Out)) = ev14 := by
  unfold runEventOf runInput evCall14 ev14; rw [pt14Raw_eq, coins14Raw_eq, out14Raw_eq]; rfl

private theorem ev16_run_eq : runEventOf evCall16 (some (0, evC16Out)) = ev16 := by
  unfold runEventOf runInput evCall16 ev16; rw [pt16Raw_eq, coins16Raw_eq, out16Raw_eq]; rfl

private theorem ev18_run_eq : runEventOf evCall18 (some (0, evC18Out)) = ev18 := by
  unfold runEventOf runInput evCall18 ev18; rw [pt18Raw_eq, coins18Raw_eq, out18Raw_eq]; rfl

private theorem ev20_run_eq : runEventOf evCall20 (some (0, evC20Out)) = ev20 := by
  unfold runEventOf runInput evCall20 ev20; rw [pt20Raw_eq, coins20Raw_eq, out20Raw_eq]; rfl

private theorem ev22_run_eq : runEventOf evCall22 (some (0, evC22Out)) = ev22 := by
  unfold runEventOf runInput evCall22 ev22; rw [pt22Raw_eq, coins22Raw_eq, out22Raw_eq]; rfl

private theorem ev3_run_eq : runEventOf evCall3 (some (0, evC3Out)) = ev3 := by
  unfold runEventOf runInput evCall3 ev3; rw [out2Raw_eq, coins3Raw_eq, pt2Raw_eq]; rfl

private theorem ev5_run_eq : runEventOf evCall5 (some (0, evC5Out)) = ev5 := by
  unfold runEventOf runInput evCall5 ev5; rw [out4Raw_eq, coins5Raw_eq, pt4Raw_eq]; rfl

private theorem ev7_run_eq : runEventOf evCall7 (some (0, evC7Out)) = ev7 := by
  unfold runEventOf runInput evCall7 ev7; rw [out6Raw_eq, coins7Raw_eq, pt6Raw_eq]; rfl

private theorem ev9_run_eq : runEventOf evCall9 (some (0, evC9Out)) = ev9 := by
  unfold runEventOf runInput evCall9 ev9; rw [out8Raw_eq, coins9Raw_eq, pt8Raw_eq]; rfl

private theorem ev11_run_eq : runEventOf evCall11 (some (0, evC11Out)) = ev11 := by
  unfold runEventOf runInput evCall11 ev11; rw [out10Raw_eq, coins11Raw_eq, pt10Raw_eq]; rfl

private theorem ev13_run_eq : runEventOf evCall13 (some (0, evC13Out)) = ev13 := by
  unfold runEventOf runInput evCall13 ev13; rw [out12Raw_eq, coins13Raw_eq, pt12Raw_eq]; rfl

private theorem ev15_run_eq : runEventOf evCall15 (some (0, evC15Out)) = ev15 := by
  unfold runEventOf runInput evCall15 ev15; rw [out14Raw_eq, coins15Raw_eq, pt14Raw_eq]; rfl

private theorem ev17_run_eq : runEventOf evCall17 (some (0, evC17Out)) = ev17 := by
  unfold runEventOf runInput evCall17 ev17; rw [out16Raw_eq, coins17Raw_eq, pt16Raw_eq]; rfl

private theorem ev19_run_eq : runEventOf evCall19 (some (0, evC19Out)) = ev19 := by
  unfold runEventOf runInput evCall19 ev19; rw [out18Raw_eq, coins19Raw_eq, pt18Raw_eq]; rfl

private theorem ev21_run_eq : runEventOf evCall21 (some (0, evC21Out)) = ev21 := by
  unfold runEventOf runInput evCall21 ev21; rw [out20Raw_eq, coins21Raw_eq, pt20Raw_eq]; rfl

private theorem ev23_run_eq : runEventOf evCall23 (some (0, evC23Out)) = ev23 := by
  unfold runEventOf runInput evCall23 ev23; rw [out22Raw_eq, coins23Raw_eq, pt22Raw_eq]; rfl

private theorem ev24_run_eq : runEventOf evCall24 (some (0, evC24Out)) = ev24 := by
  unfold runEventOf runInput evCall24 ev24; rw [out1Raw_eq, coins24Raw_eq, pt1Raw_eq]; rfl

/-! ## Top-Level Direct-ELF 25-Call `ImplHalf` Theorem -/

/-- Direct-ELF pinned `ImplHalf` for `EvictedChainSkippedKeyCli` (`25` calls, zero leaks)
from 25 concrete `cliRunElf` runs. -/
theorem impl_half_pinned_of_25_calls_elf
    (H : Arm64.Process.ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 files3 files4 files5 files6 files7 files8
     files9 files10 files11 files12 files13 files14 files15 files16
     files17 files18 files19 files20 files21 files22 files23 files24 :
     List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (hValid1 : ValidCall1Files files1 = true)
    (hValid2 : ValidCall2Files files2 = true)
    (hValid3 : ValidCall3Files files3 = true)
    (hValid4 : ValidCall4Files files4 = true)
    (hValid5 : ValidCall5Files files5 = true)
    (hValid6 : ValidCall6Files files6 = true)
    (hValid7 : ValidCall7Files files7 = true)
    (hValid8 : ValidCall8Files files8 = true)
    (hValid9 : ValidCall9Files files9 = true)
    (hValid10 : ValidCall10Files files10 = true)
    (hValid11 : ValidCall11Files files11 = true)
    (hValid12 : ValidCall12Files files12 = true)
    (hValid13 : ValidCall13Files files13 = true)
    (hValid14 : ValidCall14Files files14 = true)
    (hValid15 : ValidCall15Files files15 = true)
    (hValid16 : ValidCall16Files files16 = true)
    (hValid17 : ValidCall17Files files17 = true)
    (hValid18 : ValidCall18Files files18 = true)
    (hValid19 : ValidCall19Files files19 = true)
    (hValid20 : ValidCall20Files files20 = true)
    (hValid21 : ValidCall21Files files21 = true)
    (hValid23 : ValidCall23Files files23 = true)
    (hRun0 : cliRunElf H addrs evInp0 = some (evOut0 files0))
    (hRun1 : cliRunElf H addrs (evInp1 files0) = some (evOut1 files1))
    (hRun2 : cliRunElf H addrs (evInp2 files1) = some (evOut2 files2))
    (hRun3 : cliRunElf H addrs evInp3 = some (evOut3 files3))
    (hRun4 : cliRunElf H addrs (evInp4 files3) = some (evOut4 files4))
    (hRun5 : cliRunElf H addrs (evInp5 files2) = some (evOut5 files5))
    (hRun6 : cliRunElf H addrs (evInp6 files5) = some (evOut6 files6))
    (hRun7 : cliRunElf H addrs (evInp7 files4) = some (evOut7 files7))
    (hRun8 : cliRunElf H addrs (evInp8 files7) = some (evOut8 files8))
    (hRun9 : cliRunElf H addrs (evInp9 files6) = some (evOut9 files9))
    (hRun10 : cliRunElf H addrs (evInp10 files9) = some (evOut10 files10))
    (hRun11 : cliRunElf H addrs (evInp11 files8) = some (evOut11 files11))
    (hRun12 : cliRunElf H addrs (evInp12 files11) = some (evOut12 files12))
    (hRun13 : cliRunElf H addrs (evInp13 files10) = some (evOut13 files13))
    (hRun14 : cliRunElf H addrs (evInp14 files13) = some (evOut14 files14))
    (hRun15 : cliRunElf H addrs (evInp15 files12) = some (evOut15 files15))
    (hRun16 : cliRunElf H addrs (evInp16 files15) = some (evOut16 files16))
    (hRun17 : cliRunElf H addrs (evInp17 files14) = some (evOut17 files17))
    (hRun18 : cliRunElf H addrs (evInp18 files17) = some (evOut18 files18))
    (hRun19 : cliRunElf H addrs (evInp19 files16) = some (evOut19 files19))
    (hRun20 : cliRunElf H addrs (evInp20 files19) = some (evOut20 files20))
    (hRun21 : cliRunElf H addrs (evInp21 files18) = some (evOut21 files21))
    (hRun22 : cliRunElf H addrs (evInp22 files21) = some (evOut22 files22))
    (hRun23 : cliRunElf H addrs (evInp23 files20) = some (evOut23 files23))
    (hRun24 : cliRunElf H addrs (evInp24 files23) = some (evOut24 files24)) :
    (cliCompShapeElf addrs).ImplHalf
      evictedCompFitsPinned
      H Symbolic.BugInjection.Synthetic.Witnesses.EvictedChainSkippedKeyCli.trace := by
  have hFits := evCompFitsPinned_evHooks
  have hwf : ProtocolSetupWF (evictedRecordsI0 evSetup) := hFits.1.1.1
  refine ⟨(evictedI0, evictedHooks0), evictedRecordsI0 evSetup, hFits,
    ⟨evictedI0_externContractsHoldCli, evictedI0_hooksAgreePlaced⟩, ?_, ?_⟩
  · rw [← evEvents_eq]
    have hHonBun : HonestBundleDir evictedI0 (evictedRecordsI0 evSetup) (evBundle evSetup) := by
      rw [← honestPublicBundle_eq_evBundle evSetup]
      exact honestBundleDir_honestPublicBundle evictedI0_cryptoEquationsHold hwf
    have hAliceFp : ∀ x ∈ evAliceBaseFiles evSetup, CliFilePath x.1 := by
      rw [← commonFiles_alice_eq_evAliceBaseFiles evSetup]
      exact commonFiles_alice_cliFilePath evictedI0 (evictedRecordsI0 evSetup)
    have hBobFp : ∀ x ∈ evBobBaseFiles evSetup, CliFilePath x.1 := by
      rw [← bobFiles_eq_evBobBaseFiles evSetup rfl rfl]
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact commonFiles_bob_cliFilePath hwf.1 x h1
      · exact bobPreKeyFiles_cliFilePath rfl rfl rfl x h2
    have hAliceBd : FilesBounded (filesOf (evAliceBaseFiles evSetup)) := by
      rw [← commonFiles_alice_eq_evAliceBaseFiles evSetup]
      exact filesBounded_of_cliFilePaths
        (commonFiles_alice_cliFilePath evictedI0 (evictedRecordsI0 evSetup))
        (commonFiles_alice_bounded evictedI0_cryptoEquationsHold hwf)
    have hBobBd : FilesBounded (filesOf (evBobBaseFiles evSetup)) := by
      rw [← bobFiles_eq_evBobBaseFiles evSetup rfl rfl]
      apply filesBounded_of_cliFilePaths
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact commonFiles_bob_cliFilePath hwf.1 x h1
        · exact bobPreKeyFiles_cliFilePath rfl rfl rfl x h2
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact commonFiles_bob_bounded evictedI0_cryptoEquationsHold hwf x h1
        · exact bobPreKeyFiles_bounded evictedI0_cryptoEquationsHold hwf rfl x h2
    -- Reachability chain across the 12 parallel `RealGuard*` shards
    have hA3 := reachAlice_ev3
    have hB1 := reachBob_ev1
    have hB2 := stepBob_ev2 hB1
    have hA4 := stepAlice_ev4 hA3
    have hA5 := stepAlice_ev5 hA4
    have hB3 := stepBob_ev3 hB2
    have hB4 := stepBob_ev4 hB3
    have hA6 := stepAlice_ev6 hA5
    have hA7 := stepAlice_ev7 hA6
    have hB5 := stepBob_ev5 hB4
    have hB6 := stepBob_ev6 hB5
    have hA8 := stepAlice_ev8 hA7
    have hA9 := stepAlice_ev9 hA8
    have hB7 := stepBob_ev7 hB6
    have hB8 := stepBob_ev8 hB7
    have hA10 := stepAlice_ev10 hA9
    have hA11 := stepAlice_ev11 hA10
    have hB9 := stepBob_ev9 hB8
    have hB10 := stepBob_ev10 hB9
    have hba : ("bob" : String) ≠ "alice" := by decide
    rw [initTurn_eq_mkTurn]
    unfold evEvents
    -- Call 0: alice init
    have hVal0 : ValidCall evictedI0 (evictedRecordsI0 evSetup)
        (mkTurn (filesOf (evAliceBaseFiles evSetup)) (filesOf (evBobBaseFiles evSetup)) [] false)
        evCall0 := by
      have hNoSess0 :
          (mkTurn (filesOf (evAliceBaseFiles evSetup)) (filesOf (evBobBaseFiles evSetup)) [] false).records
            (evictedRecordsI0 evSetup) "alice" = none := by
        rw [← initTurn_eq_mkTurn]
        exact initDirs_alice_no_session evictedI0 (evictedRecordsI0 evSetup)
      have hc0Len : evC0Coins.length = 192 := by decide +kernel
      dsimp only [ValidCall, StdinBounded, BobCallAllowed, evCall0]
      exact ⟨hc0Len, trivial, by simpa [mkTurn] using hAliceBd, (fun h => nomatch h),
        rfl, rfl, rfl, rfl, hNoSess0, honestBundleDir_to_flat_and_honest hHonBun⟩
    have hInp0 : InputsFor evCall0
        ((mkTurn (filesOf (evAliceBaseFiles evSetup)) (filesOf (evBobBaseFiles evSetup)) [] false).dirs "alice")
        evInp0 := by
      rw [evInp0_eq_mkInp]
      exact inputsFor_of_cliFilePaths evCall0 (evAliceBaseFiles evSetup) hAliceFp
        (bundleFiles_cliFilePath (evBundle evSetup))
        (by rw [← commonFiles_alice_eq_evAliceBaseFiles evSetup]
            exact commonFiles_alice_bounded evictedI0_cryptoEquationsHold hwf)
        (fun x hx => ((honestBundleDir_to_flat_and_honest hHonBun).1 x hx).2)
        (by change evC0Coins.length < 2 ^ 31; decide +kernel)
    have hEv0 : runEventOf evCall0 (some (0, [])) = ev0 := by
      have hpbf := parseBundleFiles_of_honestBundleDir hHonBun
      unfold runEventOf runInput evCall0 ev0
      dsimp only
      rw [hpbf, Option.map_some, Option.getD_some, evBundle_blob_eq, bun0Raw_eq, coins0Raw_eq,
        out0Raw_eq]
      rfl
    have hAfter0 :
        (mkTurn (filesOf (evAliceBaseFiles evSetup)) (filesOf (evBobBaseFiles evSetup)) [] false).after
          (evictedRecordsI0 evSetup) evCall0 0 [] (filesOf files0) =
        mkTurn (filesOf (scrubList files0)) (filesOf (evBobBaseFiles evSetup)) [] false := by
      rw [after_alice_mkTurn rfl,
        scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid0)]
      rfl
    rw [← hEv0]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal0 hInp0
      ⟨hRun0, realHooksAgreeOnInput_ev0 evInp0_inputsEquiv⟩ ?_
    rw [hAfter0]
    -- Call 1: alice send "skip-0"
    refine aliceSendStep (c := evCall1) (out := evC1Out) (ev := ev1)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide)
      (validSameFiles_scrub_cliFilePath hValid0) (validSameFiles_scrub_len hValid0)
      (validSameFiles_alice_records_ne_none hValid0 _ _ false) (evInp1_eq_mkInp files0)
      hRun1 (realHooksAgreeOnInput_ev1 (evInp1_inputsEquiv hValid0)) ev1_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid1)]
    set s1 := ([] : List HwBytes) ++ (sentBody evC1Out).toList
    have hLen1 : s1.length ≤ 1 := by
      have := sentBody_toList_length_le_one evC1Out
      simp only [s1, List.nil_append]; omega
    have hMem1_1 : ∀ m, sentBody out1Bytes = some m → m ∈ s1 :=
      fun _ hm => mem_sentBody_toList hm
    -- Call 2: alice send "init-1"
    refine aliceSendStep (c := evCall2) (out := evC2Out) (ev := ev2)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) (by omega)
      (validSameFiles_scrub_cliFilePath hValid1) (validSameFiles_scrub_len hValid1)
      (validSameFiles_alice_records_ne_none hValid1 _ _ false) (evInp2_eq_mkInp files1)
      hRun2 (realHooksAgreeOnInput_ev2 (evInp2_inputsEquiv hValid1)) ev2_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid2)]
    set s2 := s1 ++ (sentBody evC2Out).toList
    have hLen2 : s2.length ≤ 2 := by
      have := sentBody_toList_length_le_one evC2Out
      simp only [s2, List.length_append]; omega
    have hMem1_2 : ∀ m, sentBody out1Bytes = some m → m ∈ s2 :=
      mem_append_left_of_forall hMem1_1
    have hMem2_2 : ∀ m, sentBody out2Bytes = some m → m ∈ s2 :=
      fun _ hm => List.mem_append_right s1 (mem_sentBody_toList hm)
    -- Call 3: bob recv prekey "init-1"
    have hVal3 : ValidCall evictedI0 (evictedRecordsI0 evSetup)
        (mkTurn (filesOf (scrubList files2)) (filesOf (evBobBaseFiles evSetup)) s2 false)
        evCall3 := by
      have hc3Len : evC3Coins.length = 32 := by decide +kernel
      have hStdin3 : checkRecvStdinBounded evC3Msg = true := by decide +kernel
      dsimp only [ValidCall, BobCallAllowed, evCall3]
      exact ⟨hc3Len, stdinBounded_recv_of_check hStdin3,
        by simpa [mkTurn, hba] using hBobBd, (fun h => nomatch h),
        Or.inr rfl, rfl, rfl,
        Or.inr ⟨rfl, Or.inl out2_head_ne_whisper,
          pqFromHonest_of_prekey_mem out2_head_ne_whisper hMem2_2⟩⟩
    have hInp3 : InputsFor evCall3
        ((mkTurn (filesOf (scrubList files2)) (filesOf (evBobBaseFiles evSetup)) s2 false).dirs "bob")
        evInp3 := by
      dsimp only [mkTurn]; simp only [hba, ↓reduceIte]
      rw [evInp3_eq_mkInp]
      exact inputsFor_of_cliFilePaths evCall3 (evBobBaseFiles evSetup) hBobFp
        (fun _ h => nomatch h)
        (by rw [← bobFiles_eq_evBobBaseFiles evSetup rfl rfl]
            intro x hx
            exact (List.mem_append.mp hx).elim
              (commonFiles_bob_bounded evictedI0_cryptoEquationsHold hwf x)
              (bobPreKeyFiles_bounded evictedI0_cryptoEquationsHold hwf rfl x))
        (fun _ h => nomatch h)
        (by change evC3Coins.length < 2 ^ 31; decide +kernel)
    have hNoMatch3 : ¬ PreKeyNoMatch (evictedRecordsI0 evSetup)
        (mkTurn (filesOf (scrubList files2)) (filesOf (evBobBaseFiles evSetup)) s2 false)
        evCall3 := by
      rintro ⟨_, _, _, rec_, hrec, _⟩
      nomatch ((bobBaseFiles_no_session (filesOf (scrubList files2)) s2 false).symm.trans hrec)
    have hAfter3 :
        (mkTurn (filesOf (scrubList files2)) (filesOf (evBobBaseFiles evSetup)) s2 false).after
          (evictedRecordsI0 evSetup) evCall3 0 evC3Out (filesOf files3) =
        mkTurn (filesOf (scrubList files2)) (filesOf (scrubList files3)) s2 false := by
      rw [after_bob_mkTurn rfl hNoMatch3,
        scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid3)]
      simp [evCall3]
    rw [← ev3_run_eq]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal3 hInp3
      ⟨hRun3, realHooksAgreeOnInput_ev3 evInp3_inputsEquiv⟩ ?_
    rw [hAfter3]
    -- Call 4: bob send
    refine bobSendStep (c := evCall4) (out := evC4Out) (ev := ev4)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) (by omega)
      (validSameFiles_scrub_cliFilePath hValid3) (validSameFiles_scrub_len hValid3)
      (validSameFiles_bob_records_ne_none hValid3 _ _ false) (evInp4_eq_mkInp files3)
      hRun4 (realHooksAgreeOnInput_ev4 hB1 (evInp4_inputsEquiv hValid3)) ev4_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid4)]
    set s4 := s2 ++ (sentBody evC4Out).toList
    have hLen4 : s4.length ≤ 3 := by
      have := sentBody_toList_length_le_one evC4Out
      simp only [s4, List.length_append]; omega
    have hMem1_4 : ∀ m, sentBody out1Bytes = some m → m ∈ s4 :=
      mem_append_left_of_forall hMem1_2
    have hMem4 : body4Bytes ∈ s4 := mem_sentBody_append_right out4_split_eq
    -- Call 5: alice recv whisper
    refine aliceRecvWhisperStep (c := evCall5) (out := evC5Out) (body := body4Bytes) (ev := ev5)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) out4_split_eq hMem4
      (validSameFiles_scrub_cliFilePath hValid2) (validSameFiles_scrub_len hValid2)
      (validSameFiles_alice_records_ne_none hValid2 _ _ false) (evInp5_eq_mkInp files2)
      hRun5 (realHooksAgreeOnInput_ev5 hA3 (evInp5_inputsEquiv hValid2)) ev5_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid5)]
    -- Call 6: alice send
    refine aliceSendStep (c := evCall6) (out := evC6Out) (ev := ev6)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) (by omega)
      (validSameFiles_scrub_cliFilePath hValid5) (validSameFiles_scrub_len hValid5)
      (validSameFiles_alice_records_ne_none hValid5 _ _ false) (evInp6_eq_mkInp files5)
      hRun6 (realHooksAgreeOnInput_ev6 hA4 (evInp6_inputsEquiv hValid5)) ev6_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid6)]
    set s6 := s4 ++ (sentBody evC6Out).toList
    have hLen6 : s6.length ≤ 4 := by
      have := sentBody_toList_length_le_one evC6Out
      simp only [s6, List.length_append]; omega
    have hMem1_6 : ∀ m, sentBody out1Bytes = some m → m ∈ s6 :=
      mem_append_left_of_forall hMem1_4
    have hMem6 : body6Bytes ∈ s6 := mem_sentBody_append_right out6_split_eq
    -- Call 7: bob recv whisper
    refine bobRecvWhisperStep (c := evCall7) (out := evC7Out) (body := body6Bytes) (ev := ev7)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) out6_split_eq hMem6
      (validSameFiles_scrub_cliFilePath hValid4) (validSameFiles_scrub_len hValid4)
      (validSameFiles_bob_records_ne_none hValid4 _ _ false) (evInp7_eq_mkInp files4)
      hRun7 (realHooksAgreeOnInput_ev7 hB2 (evInp7_inputsEquiv hValid4)) ev7_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid7)]
    -- Call 8: bob send
    refine bobSendStep (c := evCall8) (out := evC8Out) (ev := ev8)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) (by omega)
      (validSameFiles_scrub_cliFilePath hValid7) (validSameFiles_scrub_len hValid7)
      (validSameFiles_bob_records_ne_none hValid7 _ _ false) (evInp8_eq_mkInp files7)
      hRun8 (realHooksAgreeOnInput_ev8 hB3 (evInp8_inputsEquiv hValid7)) ev8_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid8)]
    set s8 := s6 ++ (sentBody evC8Out).toList
    have hLen8 : s8.length ≤ 5 := by
      have := sentBody_toList_length_le_one evC8Out
      simp only [s8, List.length_append]; omega
    have hMem1_8 : ∀ m, sentBody out1Bytes = some m → m ∈ s8 :=
      mem_append_left_of_forall hMem1_6
    have hMem8 : body8Bytes ∈ s8 := mem_sentBody_append_right out8_split_eq
    -- Call 9: alice recv whisper
    refine aliceRecvWhisperStep (c := evCall9) (out := evC9Out) (body := body8Bytes) (ev := ev9)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) out8_split_eq hMem8
      (validSameFiles_scrub_cliFilePath hValid6) (validSameFiles_scrub_len hValid6)
      (validSameFiles_alice_records_ne_none hValid6 _ _ false) (evInp9_eq_mkInp files6)
      hRun9 (realHooksAgreeOnInput_ev9 hA5 (evInp9_inputsEquiv hValid6)) ev9_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid9)]
    -- Call 10: alice send
    refine aliceSendStep (c := evCall10) (out := evC10Out) (ev := ev10)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) (by omega)
      (validSameFiles_scrub_cliFilePath hValid9) (validSameFiles_scrub_len hValid9)
      (validSameFiles_alice_records_ne_none hValid9 _ _ false) (evInp10_eq_mkInp files9)
      hRun10 (realHooksAgreeOnInput_ev10 hA6 (evInp10_inputsEquiv hValid9)) ev10_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid10)]
    set s10 := s8 ++ (sentBody evC10Out).toList
    have hLen10 : s10.length ≤ 6 := by
      have := sentBody_toList_length_le_one evC10Out
      simp only [s10, List.length_append]; omega
    have hMem1_10 : ∀ m, sentBody out1Bytes = some m → m ∈ s10 :=
      mem_append_left_of_forall hMem1_8
    have hMem10 : body10Bytes ∈ s10 := mem_sentBody_append_right out10_split_eq
    -- Call 11: bob recv whisper
    refine bobRecvWhisperStep (c := evCall11) (out := evC11Out) (body := body10Bytes) (ev := ev11)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) out10_split_eq hMem10
      (validSameFiles_scrub_cliFilePath hValid8) (validSameFiles_scrub_len hValid8)
      (validSameFiles_bob_records_ne_none hValid8 _ _ false) (evInp11_eq_mkInp files8)
      hRun11 (realHooksAgreeOnInput_ev11 hB4 (evInp11_inputsEquiv hValid8)) ev11_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid11)]
    -- Call 12: bob send
    refine bobSendStep (c := evCall12) (out := evC12Out) (ev := ev12)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) (by omega)
      (validSameFiles_scrub_cliFilePath hValid11) (validSameFiles_scrub_len hValid11)
      (validSameFiles_bob_records_ne_none hValid11 _ _ false) (evInp12_eq_mkInp files11)
      hRun12 (realHooksAgreeOnInput_ev12 hB5 (evInp12_inputsEquiv hValid11)) ev12_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid12)]
    set s12 := s10 ++ (sentBody evC12Out).toList
    have hLen12 : s12.length ≤ 7 := by
      have := sentBody_toList_length_le_one evC12Out
      simp only [s12, List.length_append]; omega
    have hMem1_12 : ∀ m, sentBody out1Bytes = some m → m ∈ s12 :=
      mem_append_left_of_forall hMem1_10
    have hMem12 : body12Bytes ∈ s12 := mem_sentBody_append_right out12_split_eq
    -- Call 13: alice recv whisper
    refine aliceRecvWhisperStep (c := evCall13) (out := evC13Out) (body := body12Bytes) (ev := ev13)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) out12_split_eq hMem12
      (validSameFiles_scrub_cliFilePath hValid10) (validSameFiles_scrub_len hValid10)
      (validSameFiles_alice_records_ne_none hValid10 _ _ false) (evInp13_eq_mkInp files10)
      hRun13 (realHooksAgreeOnInput_ev13 hA7 (evInp13_inputsEquiv hValid10)) ev13_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid13)]
    -- Call 14: alice send
    refine aliceSendStep (c := evCall14) (out := evC14Out) (ev := ev14)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) (by omega)
      (validSameFiles_scrub_cliFilePath hValid13) (validSameFiles_scrub_len hValid13)
      (validSameFiles_alice_records_ne_none hValid13 _ _ false) (evInp14_eq_mkInp files13)
      hRun14 (realHooksAgreeOnInput_ev14 hA8 (evInp14_inputsEquiv hValid13)) ev14_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid14)]
    set s14 := s12 ++ (sentBody evC14Out).toList
    have hLen14 : s14.length ≤ 8 := by
      have := sentBody_toList_length_le_one evC14Out
      simp only [s14, List.length_append]; omega
    have hMem1_14 : ∀ m, sentBody out1Bytes = some m → m ∈ s14 :=
      mem_append_left_of_forall hMem1_12
    have hMem14 : body14Bytes ∈ s14 := mem_sentBody_append_right out14_split_eq
    -- Call 15: bob recv whisper
    refine bobRecvWhisperStep (c := evCall15) (out := evC15Out) (body := body14Bytes) (ev := ev15)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) out14_split_eq hMem14
      (validSameFiles_scrub_cliFilePath hValid12) (validSameFiles_scrub_len hValid12)
      (validSameFiles_bob_records_ne_none hValid12 _ _ false) (evInp15_eq_mkInp files12)
      hRun15 (realHooksAgreeOnInput_ev15 hB6 (evInp15_inputsEquiv hValid12)) ev15_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid15)]
    -- Call 16: bob send
    refine bobSendStep (c := evCall16) (out := evC16Out) (ev := ev16)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) (by omega)
      (validSameFiles_scrub_cliFilePath hValid15) (validSameFiles_scrub_len hValid15)
      (validSameFiles_bob_records_ne_none hValid15 _ _ false) (evInp16_eq_mkInp files15)
      hRun16 (realHooksAgreeOnInput_ev16 hB7 (evInp16_inputsEquiv hValid15)) ev16_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid16)]
    set s16 := s14 ++ (sentBody evC16Out).toList
    have hLen16 : s16.length ≤ 9 := by
      have := sentBody_toList_length_le_one evC16Out
      simp only [s16, List.length_append]; omega
    have hMem1_16 : ∀ m, sentBody out1Bytes = some m → m ∈ s16 :=
      mem_append_left_of_forall hMem1_14
    have hMem16 : body16Bytes ∈ s16 := mem_sentBody_append_right out16_split_eq
    -- Call 17: alice recv whisper
    refine aliceRecvWhisperStep (c := evCall17) (out := evC17Out) (body := body16Bytes) (ev := ev17)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) out16_split_eq hMem16
      (validSameFiles_scrub_cliFilePath hValid14) (validSameFiles_scrub_len hValid14)
      (validSameFiles_alice_records_ne_none hValid14 _ _ false) (evInp17_eq_mkInp files14)
      hRun17 (realHooksAgreeOnInput_ev17 hA9 (evInp17_inputsEquiv hValid14)) ev17_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid17)]
    -- Call 18: alice send
    refine aliceSendStep (c := evCall18) (out := evC18Out) (ev := ev18)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) (by omega)
      (validSameFiles_scrub_cliFilePath hValid17) (validSameFiles_scrub_len hValid17)
      (validSameFiles_alice_records_ne_none hValid17 _ _ false) (evInp18_eq_mkInp files17)
      hRun18 (realHooksAgreeOnInput_ev18 hA10 (evInp18_inputsEquiv hValid17)) ev18_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid18)]
    set s18 := s16 ++ (sentBody evC18Out).toList
    have hLen18 : s18.length ≤ 10 := by
      have := sentBody_toList_length_le_one evC18Out
      simp only [s18, List.length_append]; omega
    have hMem1_18 : ∀ m, sentBody out1Bytes = some m → m ∈ s18 :=
      mem_append_left_of_forall hMem1_16
    have hMem18 : body18Bytes ∈ s18 := mem_sentBody_append_right out18_split_eq
    -- Call 19: bob recv whisper
    refine bobRecvWhisperStep (c := evCall19) (out := evC19Out) (body := body18Bytes) (ev := ev19)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) out18_split_eq hMem18
      (validSameFiles_scrub_cliFilePath hValid16) (validSameFiles_scrub_len hValid16)
      (validSameFiles_bob_records_ne_none hValid16 _ _ false) (evInp19_eq_mkInp files16)
      hRun19 (realHooksAgreeOnInput_ev19 hB8 (evInp19_inputsEquiv hValid16)) ev19_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid19)]
    -- Call 20: bob send
    refine bobSendStep (c := evCall20) (out := evC20Out) (ev := ev20)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) (by omega)
      (validSameFiles_scrub_cliFilePath hValid19) (validSameFiles_scrub_len hValid19)
      (validSameFiles_bob_records_ne_none hValid19 _ _ false) (evInp20_eq_mkInp files19)
      hRun20 (realHooksAgreeOnInput_ev20 hB9 (evInp20_inputsEquiv hValid19)) ev20_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSameFiles_cliFilePath hValid20)]
    set s20 := s18 ++ (sentBody evC20Out).toList
    have hLen20 : s20.length ≤ 11 := by
      have := sentBody_toList_length_le_one evC20Out
      simp only [s20, List.length_append]; omega
    have hMem1_20 : ∀ m, sentBody out1Bytes = some m → m ∈ s20 :=
      mem_append_left_of_forall hMem1_18
    have hMem20 : body20Bytes ∈ s20 := mem_sentBody_append_right out20_split_eq
    -- Call 21: alice recv whisper
    refine aliceRecvWhisperStep (c := evCall21) (out := evC21Out) (body := body20Bytes) (ev := ev21)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) out20_split_eq hMem20
      (validSameFiles_scrub_cliFilePath hValid18) (validSameFiles_scrub_len hValid18)
      (validSameFiles_alice_records_ne_none hValid18 _ _ false) (evInp21_eq_mkInp files18)
      hRun21 (realHooksAgreeOnInput_ev21 hA11 (evInp21_inputsEquiv hValid18)) ev21_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSixChainFiles_cliFilePath hValid21)]
    -- Call 22: alice send "a5" (vacuously guarded via 6-chain `evFiles21` + `EvChainUnreach`)
    have hGuard22 : RealHooksAgreeOnInput evictedHooks0 (evInp22 files21) :=
      realHooksAgreeOnInput_of_validSixChain_alice hValid21
        (by change (["send", "5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6.1"] : List String).head? ≠ some "init"; decide)
        rfl
    refine aliceSendStep (c := evCall22) (out := evC22Out) (ev := ev22)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) (by omega)
      (validSixChainFiles_scrub_cliFilePath hValid21) (validSixChainFiles_scrub_len hValid21)
      (validSixChainFiles_alice_records_ne_none hValid21 _ _ false) (evInp22_eq_mkInp files21)
      hRun22 hGuard22 ev22_run_eq ?_
    set s22 := s20 ++ (sentBody evC22Out).toList
    have hMem1_22 : ∀ m, sentBody out1Bytes = some m → m ∈ s22 :=
      mem_append_left_of_forall hMem1_20
    have hMem22 : body22Bytes ∈ s22 := mem_sentBody_append_right out22_split_eq
    -- Call 23: bob recv whisper "a5" (honest 5-chain input `evFiles20`; output `evFiles23` has 6 chains)
    refine bobRecvWhisperStep (c := evCall23) (out := evC23Out) (body := body22Bytes) (ev := ev23)
      rfl rfl rfl (by decide +kernel) (by decide +kernel) out22_split_eq hMem22
      (validSameFiles_scrub_cliFilePath hValid20) (validSameFiles_scrub_len hValid20)
      (validSameFiles_bob_records_ne_none hValid20 _ _ false) (evInp23_eq_mkInp files20)
      hRun23 (realHooksAgreeOnInput_ev23 hB10 (evInp23_inputsEquiv hValid20)) ev23_run_eq ?_
    rw [scrub_filesOf_eq_filesOf_scrubList (validSixChainFiles_cliFilePath hValid23)]
    -- Call 24: bob recv prekey "skip-0" (vacuously guarded via 6-chain `evFiles23` + `EvChainUnreach`)
    have hGuard24 : RealHooksAgreeOnInput evictedHooks0 (evInp24 files23) :=
      realHooksAgreeOnInput_of_validSixChain_bob hValid23
        (by change (["recv", "8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b.1"] : List String).head? ≠ some "init"; decide)
        rfl
    have hVal24 : ValidCall evictedI0 (evictedRecordsI0 evSetup)
        (mkTurn (scrub (filesOf files22)) (filesOf (scrubList files23)) s22 false)
        evCall24 := by
      have hc24Len : evC24Coins.length = 32 := by decide +kernel
      have hStdin24 : checkRecvStdinBounded evC24Msg = true := by decide +kernel
      dsimp only [ValidCall, BobCallAllowed, evCall24]
      exact ⟨hc24Len, stdinBounded_recv_of_check hStdin24,
        by simpa [mkTurn, hba] using validSixChainFiles_scrub_bounded hValid23,
        (fun h => nomatch h), Or.inr rfl, rfl, rfl,
        Or.inr ⟨rfl, Or.inl out1_head_ne_whisper,
          pqFromHonest_of_prekey_mem out1_head_ne_whisper hMem1_22⟩⟩
    have hInp24 : InputsFor evCall24
        ((mkTurn (scrub (filesOf files22)) (filesOf (scrubList files23)) s22 false).dirs "bob")
        (evInp24 files23) := by
      dsimp only [mkTurn]; simp only [hba, ↓reduceIte]
      rw [evInp24_eq_mkInp]
      exact inputsFor_of_cliFilePaths evCall24 (scrubList files23)
        (validSixChainFiles_scrub_cliFilePath hValid23) (fun _ h => nomatch h)
        (validSixChainFiles_scrub_len hValid23) (fun _ h => nomatch h)
        (by change evC24Coins.length < 2 ^ 31; decide +kernel)
    rw [← ev24_run_eq]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal24 hInp24
      ⟨hRun24, hGuard24⟩ ?_
    exact CliTraces.done _
  · rw [← evEvents_eq]
    exact invertsGuarded_of_noInverts rfl

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.ImplTrace
