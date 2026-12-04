/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Framework.CliSatisfiable
public import BugInjection.Proofs.Spec.SyntheticPrekeyStartV3Accept.ImplTrace
import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.Common443.CompSmallSubgroupTrace

/-!
# Real-Primitive Direct-ELF 3-Call CLI Implementation Trace Builder for `PrekeyStartV3AcceptCli`

Defines `CliSetupMatchesRealPinned` (`CliSetupMatchesReal` conjoined with `compFitsPinned`'s two
unrecorded setup pins) and reduces `(cliCompShapeReal addrs).ImplHalf` at
`CliSetupMatchesRealPinned Witnesses.PrekeyStartV3AcceptCli.setup` on any `H : Arm64.Process.ElfImage`
to three `cliRunElf H addrs` call outcomes (`v3Inp0`, `v3Inp1`, `v3Inp2` → `v3Out0`, `v3Out1`,
`v3Out2`) validated by `ValidCall0Files`, over `elfRel` (with no `RealHooksAgreeOnInput`
side-condition).
-/

namespace Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept.ImplTraceReal

open Arm64.Process (ElfImage)
open CryptoGames.LibsignalSession (SignalMessage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession (CliElfAddrs CliHooks Inputs cliRunElf filesOf)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent)
open DY.Libsignal.Composed.Refinement (PqFromHonest ProtocolSetup parsePreKeyWire secretBytes sentBody)
open DY.Libsignal.Composed.Refinement.Cli
  (BobCallAllowed CliTraces ExternContractsHoldCli FilesBounded HonestBundleDir InputsFor
   RealPrimsMatch StdinBounded ValidCall aliceUuid bobUuid bundleBlob elfRel initDirs
   realCliHooks runEventOf runInput scrub)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open Symbolic.BugInjection (CliSetupMatchesReal PQXDHSpqrSetup cliCompShapeReal fillFresh)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (RealPubKeysMatchTable ValidRealCall0Files after_alice_mkTurn_real bobFiles_real_eq
   cliSetupMatchesReal_of_plausible cliSetupMatchesReal_satisfiable commonFiles_alice_real_eq
   compRecordsReal compRecordsReal_randomsAt compRecordsReal_wf_of_plausible
   honestPublicBundle_real_eq initTurn_real_eq_ssMkTurn realAliceBaseFiles_eq_ssAliceBaseFiles
   realBobBaseFiles_eq_ssBobBaseFiles realBundle_eq_ssBundle realPubKeysMatchTable_hb
   ssInp0_eq_mkInp validRealCall0Files_alice_records_ne_none validRealCall0Files_cliFilePath
   validRealCall0Files_of_validCall0Files validRealCall0Files_scrub_bounded
   validRealCall0Files_scrub_cliFilePath)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (cliCoins0 cliCoins0_length)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38
  (bunBytes bunBytes_eq bunBytes_eq_hex cB_eq_hex ptB_eq_hex sentWireBytes_eq_hex)
open Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace
  (bundleFast sentWireBytes sentWireBytes_eq sentWireFast)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (acceptMsg40 acceptMsg40_eq_hex evInit evRecv evSend nil_eq_hexBytes rngMsg39 rngMsg39_eq_hex)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (ValidCall0Files ValidCall1Files acceptMsg40_eq_ssC2Out cB_eq_ssC1Coins checkRecvStdinBounded
   cliCoins0_eq_ssC0Coins invertsGuarded_of_noInverts mkInp mkTurn ptB_eq_ssC1Pt
   rngMsg39_eq_ssC2Coins scrubList scrub_filesOf_eq_filesOf_scrubList sentWirePlant_eq_ssC1Out
   sentWireSS_eq_ssC1Out ssAliceBaseFiles ssBobBaseFiles ssBundle ssC0Coins ssC1Coins ssC1Out
   ssC1Pt ssC2Coins ssC2Out ssCall0 ssCall1 ssCall2 ssInp0 ssInp1 ssInp2
   stdinBounded_recv_of_check)
open Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept
  (setup_eq_hb wireMut wireMutFast_head? wireMut_eq_fast)
open Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept.ImplTrace
  (v3C2Msg v3Inp0 v3Inp1 v3Inp2 v3Out0 v3Out1 v3Out2)
open Symbolic.Proofs.Tests.Refinement.Cli
  (CliFilePath bobPreKeyFiles_bounded bobPreKeyFiles_cliFilePath bundleFiles_cliFilePath
   commonFiles_alice_bounded commonFiles_alice_cliFilePath commonFiles_bob_bounded
   commonFiles_bob_cliFilePath filesBounded_of_cliFilePaths honestBundleDir_honestPublicBundle
   honestBundleDir_to_flat_and_honest initDirs_alice_no_session inputsFor_of_cliFilePaths
   parseBundleFiles_of_honestBundleDir)

public section

set_option autoImplicit false
set_option maxRecDepth 200000

/-- Real-primitive witness compatibility predicate with `compFitsPinned`'s unrecorded setup pins
(`secretBytes r 3..5 = fillFresh 11/16/17 64` and `r.alice = "alice" ∧ r.bob = "bob"`). -/
@[expose] def CliSetupMatchesRealPinned (w : PQXDHSpqrSetup)
    (iw : ExternInterpretation × CliHooks) (r : ProtocolSetup) : Prop :=
  CliSetupMatchesReal w iw r ∧
    (secretBytes r 3 = fillFresh 11 64 ∧
     secretBytes r 4 = fillFresh 16 64 ∧
     secretBytes r 5 = fillFresh 17 64) ∧
    (r.alice = "alice" ∧ r.bob = "bob")

private theorem compRecordsReal_freshPins (interp : ExternInterpretation) (w : PQXDHSpqrSetup) :
    secretBytes (compRecordsReal interp w) 3 = fillFresh 11 64 ∧
    secretBytes (compRecordsReal interp w) 4 = fillFresh 16 64 ∧
    secretBytes (compRecordsReal interp w) 5 = fillFresh 17 64 := by
  unfold secretBytes
  rw [compRecordsReal_randomsAt]
  exact ⟨rfl, rfl, rfl⟩

private theorem cliSetupMatchesRealPinned_of_plausible {interp : ExternInterpretation} (w : PQXDHSpqrSetup)
    (h : w.Plausible) (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp) :
    CliSetupMatchesRealPinned w (interp, realCliHooks) (compRecordsReal interp w) :=
  ⟨cliSetupMatchesReal_of_plausible w h hc hReal,
   compRecordsReal_freshPins interp w,
   ⟨rfl, rfl⟩⟩

theorem cliSetupMatchesRealPinned_satisfiable (w : PQXDHSpqrSetup) (h : w.Plausible) :
    ∃ iw r, CliSetupMatchesRealPinned w iw r := by
  obtain ⟨⟨interp, _⟩, _, _, hc, hReal⟩ := cliSetupMatchesReal_satisfiable w h
  exact ⟨(interp, realCliHooks), compRecordsReal interp w,
    cliSetupMatchesRealPinned_of_plausible w h hc hReal⟩

private theorem nat_repr_one : Nat.repr 1 = "1" := by
  rw [Nat.repr_of_lt (by omega), Nat.digitChar_eq_one.mpr rfl]; rfl

private theorem ssInp1_eq_mkInp (files0 : List (String × HwBytes)) :
    ssInp1 files0 = mkInp ssCall1 (scrubList files0) := by
  simp [ssInp1, mkInp, ssCall1, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem ssInp2_eq_mkInp (w : PQXDHSpqrSetup) (c2Msg c2Coins : HwBytes) :
    ssInp2 w c2Msg c2Coins = mkInp (ssCall2 c2Msg c2Coins) (ssBobBaseFiles w) := by
  simp [ssInp2, mkInp, ssCall2, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem v3Bundle_blob_eq :
    bundleBlob (ssBundle Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli.setup) =
      bundleFast := by
  decide +kernel

private theorem v3C2Msg_head_ne_whisper : v3C2Msg.head? ≠ some wireWhisperTag := by
  unfold v3C2Msg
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

/-- Real-primitive direct-ELF `ImplHalf` for `PrekeyStartV3AcceptCli` from three concrete CLI runs. -/
theorem impl_half_real_of_three_calls_elf
    (H : ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 : List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (_hValid1 : ValidCall1Files files1 = true)
    (hRun0 : cliRunElf H addrs v3Inp0 = some (v3Out0 files0))
    (hRun1 : cliRunElf H addrs (v3Inp1 files0) = some (v3Out1 files1))
    (hRun2 : cliRunElf H addrs v3Inp2 = some (v3Out2 files2)) :
    (cliCompShapeReal addrs).ImplHalf
      (CliSetupMatchesRealPinned Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli.setup)
      H Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli.trace := by
  let w := Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli.setup
  have hPlaus : w.Plausible := by decide +kernel
  have hPub : RealPubKeysMatchTable w := by
    rw [show w = Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.setup from setup_eq_hb]
    exact realPubKeysMatchTable_hb
  have hSpkId : w.spkId = 7 := rfl
  have hKpkId : w.kpkId = 9 := rfl
  have hwOpk : w.withOpk = false := rfl
  have hValidR0 : ValidRealCall0Files files0 = true :=
    validRealCall0Files_of_validCall0Files hValid0
  have hStdin2 : checkRecvStdinBounded v3C2Msg = true := by decide +kernel
  obtain ⟨⟨interp, _⟩, _, _, hc, hReal⟩ := cliSetupMatchesReal_satisfiable w hPlaus
  let r := compRecordsReal interp w
  have hFits : CliSetupMatchesRealPinned w (interp, realCliHooks) r :=
    cliSetupMatchesRealPinned_of_plausible w hPlaus hc hReal
  have hwf := compRecordsReal_wf_of_plausible interp w hPlaus
  refine ⟨(interp, realCliHooks), r, hFits, ⟨hc, hReal⟩, ?_, ?_⟩
  · rw [← v3_cliEvents_eq]
    have hHonBun : HonestBundleDir interp r (ssBundle w) := by
      rw [← realBundle_eq_ssBundle hPub, ← honestPublicBundle_real_eq hPlaus hReal]
      exact honestBundleDir_honestPublicBundle hc.1 hwf
    have hAliceFp : ∀ x ∈ ssAliceBaseFiles w, CliFilePath x.1 := by
      rw [← realAliceBaseFiles_eq_ssAliceBaseFiles hPub, ← commonFiles_alice_real_eq hPlaus hReal]
      exact commonFiles_alice_cliFilePath interp r
    have hBobFp : ∀ x ∈ ssBobBaseFiles w, CliFilePath x.1 := by
      rw [← realBobBaseFiles_eq_ssBobBaseFiles hPub,
        ← bobFiles_real_eq hPlaus hReal hSpkId hKpkId hwOpk]
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact commonFiles_bob_cliFilePath hwf.1 x h1
      · exact bobPreKeyFiles_cliFilePath hwOpk hSpkId hKpkId x h2
    have hAliceBd : FilesBounded (filesOf (ssAliceBaseFiles w)) := by
      rw [← realAliceBaseFiles_eq_ssAliceBaseFiles hPub, ← commonFiles_alice_real_eq hPlaus hReal]
      exact filesBounded_of_cliFilePaths (commonFiles_alice_cliFilePath interp r)
        (commonFiles_alice_bounded hc.1 hwf)
    have hBobBd : FilesBounded (filesOf (ssBobBaseFiles w)) := by
      rw [← realBobBaseFiles_eq_ssBobBaseFiles hPub,
        ← bobFiles_real_eq hPlaus hReal hSpkId hKpkId hwOpk]
      apply filesBounded_of_cliFilePaths
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact commonFiles_bob_cliFilePath hwf.1 x h1
        · exact bobPreKeyFiles_cliFilePath hwOpk hSpkId hKpkId x h2
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact commonFiles_bob_bounded hc.1 hwf x h1
        · exact bobPreKeyFiles_bounded hc.1 hwf hwOpk x h2
    let t0 := mkTurn (filesOf (ssAliceBaseFiles w)) (filesOf (ssBobBaseFiles w)) [] false
    rw [initTurn_real_eq_ssMkTurn hPlaus hReal hPub hSpkId hKpkId hwOpk]
    have hVal0 : ValidCall interp r t0 (ssCall0 w) := by
      have hNoSess0 : t0.records r "alice" = none := by
        dsimp only [t0]
        rw [← initTurn_real_eq_ssMkTurn hPlaus hReal hPub hSpkId hKpkId hwOpk]
        exact initDirs_alice_no_session interp r
      have hc0Len : ssC0Coins.length = 192 := cliCoins0_length
      dsimp only [ValidCall, StdinBounded, BobCallAllowed, ssCall0, t0]
      exact ⟨hc0Len, trivial, by simpa [mkTurn] using hAliceBd, (fun h => nomatch h),
        rfl, rfl, rfl, rfl, hNoSess0, honestBundleDir_to_flat_and_honest hHonBun⟩
    have hInp0 : InputsFor (ssCall0 w) (t0.dirs "alice") (ssInp0 w) := by
      rw [ssInp0_eq_mkInp]
      exact inputsFor_of_cliFilePaths (ssCall0 w) (ssAliceBaseFiles w) hAliceFp
        (bundleFiles_cliFilePath (ssBundle w))
        (by rw [← realAliceBaseFiles_eq_ssAliceBaseFiles hPub,
              ← commonFiles_alice_real_eq hPlaus hReal]
            exact commonFiles_alice_bounded hc.1 hwf)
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
    have hAfter0 : t0.after r (ssCall0 w) 0 [] (filesOf files0) = t1 := by
      rw [after_alice_mkTurn_real (r := r) rfl rfl,
        scrub_filesOf_eq_filesOf_scrubList (validRealCall0Files_cliFilePath hValidR0)]
      rfl
    have hVal1 : ValidCall interp r t1 ssCall1 := by
      have hc1Len : ssC1Coins.length = 64 := by decide +kernel
      have hptLen : ssC1Pt.length < 2 ^ 32 := by decide +kernel
      dsimp only [ValidCall, StdinBounded, BobCallAllowed, ssCall1, t1, mkTurn]
      exact ⟨hc1Len, hptLen,
        validRealCall0Files_scrub_bounded hValidR0,
        (fun h => nomatch h), Or.inl rfl, rfl, rfl, by decide,
        validRealCall0Files_alice_records_ne_none hValidR0 rfl (filesOf (ssBobBaseFiles w)) [] false⟩
    have hInp1 : InputsFor ssCall1 (t1.dirs "alice") (ssInp1 files0) := by
      rw [ssInp1_eq_mkInp]
      exact inputsFor_of_cliFilePaths ssCall1 (scrubList files0)
        (validRealCall0Files_scrub_cliFilePath hValidR0) (fun _ h => nomatch h)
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
    have hAfter1 : t1.after r ssCall1 0 ssC1Out (filesOf files1) = t2 :=
      after_alice_mkTurn_real (r := r) rfl rfl
    have hVal2 : ValidCall interp r t2 (ssCall2 v3C2Msg ssC2Coins) := by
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
        (by rw [← realBobBaseFiles_eq_ssBobBaseFiles hPub,
              ← bobFiles_real_eq hPlaus hReal hSpkId hKpkId hwOpk]
            intro x hx
            exact (List.mem_append.mp hx).elim
              (commonFiles_bob_bounded hc.1 hwf x)
              (bobPreKeyFiles_bounded hc.1 hwf hwOpk x))
        (fun _ h => nomatch h)
        (by change ssC2Coins.length < 2 ^ 31; decide +kernel)
    rw [← hEv0, ← hEv1, ← v3_ev2_eq]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal0 hInp0 hRun0 ?_
    rw [hAfter0]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal1 hInp1 hRun1 ?_
    rw [hAfter1]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal2 hInp2 hRun2 ?_
    exact CliTraces.done _
  · rw [← v3_cliEvents_eq]
    exact invertsGuarded_of_noInverts rfl

end

end Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept.ImplTraceReal
