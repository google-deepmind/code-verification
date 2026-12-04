/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Natural.Bug08.Witness
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
public import BugInjection.Proofs.Spec.SyntheticPrekeyStartV3Accept.Defs
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.Common443.CompSmallSubgroupTrace

/-!
# Real-Primitive Direct-ELF 3-Call CLI Implementation Trace Builder for `N08PrekeyVersionLtBoundCli`

Reduces `(cliCompShapeReal addrs).ImplHalf` at
`CliSetupMatchesRealPinned NaturalMutants.Witnesses.N08PrekeyVersionLtBoundCli.setup` on any
`H : Arm64.Process.ElfImage` to three `cliRunElf H addrs` call outcomes (`n08Inp0`, `n08Inp1`,
`n08Inp2` → `n08Out0`, `n08Out1`, `n08Out2`) validated by `ValidRealCall0Files` (or
`ValidCall0Files`), over `elfRel` with zero `RealHooksAgreeOnInput` side-conditions.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Natural08PrekeyVersionLtBound.ImplTraceReal

open Arm64.Process (ElfImage)
open CryptoGames.LibsignalSession (SignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession (CliElfAddrs Inputs Outcome cliRunElf filesOf)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent)
open DY.Libsignal.Composed.Refinement (PqFromHonest parsePreKeyWire sentBody)
open DY.Libsignal.Composed.Refinement.Cli
  (BobCallAllowed CliTraces FilesBounded HonestBundleDir InputsFor StdinBounded ValidCall
   bundleBlob initDirs realCliHooks runEventOf runInput scrub)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open Symbolic.BugInjection (cliCompShapeReal)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N08PrekeyVersionLtBoundCli
  (setup trace)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned RealPubKeysMatchTable ValidRealCall0Files after_alice_mkTurn_real
   bobFiles_real_eq cliSetupMatchesRealPinned_of_plausible cliSetupMatchesReal_satisfiable
   commonFiles_alice_real_eq compRecordsReal compRecordsReal_wf_of_plausible
   honestPublicBundle_real_eq initTurn_real_eq_ssMkTurn realAliceBaseFiles_eq_ssAliceBaseFiles
   realBobBaseFiles_eq_ssBobBaseFiles realBundle_eq_ssBundle realPubKeysMatchTable_hb
   ssInp0_eq_mkInp ssInp1_eq_mkInp ssInp2_eq_mkInp validRealCall0Files_alice_records_ne_none
   validRealCall0Files_cliFilePath validRealCall0Files_of_validCall0Files
   validRealCall0Files_scrub_bounded validRealCall0Files_scrub_cliFilePath)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (cliCoins0 cliCoins0_length)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38
  (bunBytes bunBytes_eq bunBytes_eq_hex cB_eq_hex ptB_eq_hex sentWireBytes_eq_hex)
open Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace
  (bundleFast sentWireBytes sentWireBytes_eq sentWireFast)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (acceptMsg40 acceptMsg40_eq_hex evInit evRecv evSend nil_eq_hexBytes rngMsg39 rngMsg39_eq_hex)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (ValidCall0Files ValidCall1Files acceptMsg40_eq_ssC2Out cB_eq_ssC1Coins checkRecvStdinBounded
   cliCoins0_eq_ssC0Coins invertsGuarded_of_noInverts mkTurn ptB_eq_ssC1Pt
   rngMsg39_eq_ssC2Coins scrubList scrub_filesOf_eq_filesOf_scrubList sentWirePlant_eq_ssC1Out
   sentWireSS_eq_ssC1Out ssAliceBaseFiles ssBobBaseFiles ssBundle ssC0Coins ssC1Coins ssC1Out
   ssC1Pt ssC2Coins ssC2Out ssCall0 ssCall1 ssCall2 ssInp0 ssInp1 ssInp2 ssOut0 ssOut1 ssOut2
   stdinBounded_recv_of_check)
open Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept
  (wireMut wireMutFast wireMutFast_head? wireMut_eq_fast)
open Symbolic.Proofs.Tests.Refinement.Cli
  (CliFilePath bobPreKeyFiles_bounded bobPreKeyFiles_cliFilePath bundleFiles_cliFilePath
   commonFiles_alice_bounded commonFiles_alice_cliFilePath commonFiles_bob_bounded
   commonFiles_bob_cliFilePath filesBounded_of_cliFilePaths honestBundleDir_honestPublicBundle
   honestBundleDir_to_flat_and_honest initDirs_alice_no_session inputsFor_of_cliFilePaths
   parseBundleFiles_of_honestBundleDir)

@[expose] def n08C2Msg : HwBytes := wireMutFast

@[expose] def n08Inp0 : Inputs := ssInp0 setup
@[expose] def n08Inp1 (files0 : List (String × HwBytes)) : Inputs := ssInp1 files0
@[expose] def n08Inp2 : Inputs := ssInp2 setup n08C2Msg ssC2Coins

@[expose] def n08Out0 (files0 : List (String × HwBytes)) : Outcome := ssOut0 files0
@[expose] def n08Out1 (files1 : List (String × HwBytes)) : Outcome := ssOut1 files1
@[expose] def n08Out2 (files2 : List (String × HwBytes)) : Outcome := ssOut2 ssC2Out files2

attribute [local irreducible] Symbolic.BugInjection.natBytes in
theorem setup_eq_hb :
    setup = Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.setup :=
  rfl

attribute [local irreducible] Symbolic.BugInjection.natBytes in
theorem setup_eq_v3 :
    setup = Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli.setup :=
  rfl

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
theorem trace_eq_v3 :
    trace = Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli.trace :=
  rfl

private theorem n08Bundle_blob_eq : bundleBlob (ssBundle setup) = bundleFast := by
  decide +kernel

private theorem n08C2Msg_head_ne_whisper : n08C2Msg.head? ≠ some wireWhisperTag := by
  unfold n08C2Msg
  rw [wireMutFast_head?]
  decide

private def n08PqRatchetMatches : Bool :=
  match sentBody sentWireFast, parsePreKeyWire n08C2Msg with
  | some b0, some q =>
    match SignalMessage.tryFrom protoSignalCodec b0,
          SignalMessage.tryFrom protoSignalCodec q.message with
    | .ok m0, .ok m1 => decide (m0.pqRatchet = m1.pqRatchet)
    | _, _ => false
  | _, _ => false

private theorem n08PqRatchetMatches_ok : n08PqRatchetMatches = true := by
  decide +kernel

private theorem n08_pqFromHonest :
    ∀ q, parsePreKeyWire n08C2Msg = some q →
      PqFromHonest (sentBody sentWireBytes).toList q.message := by
  intro q hq
  have hok := n08PqRatchetMatches_ok
  unfold n08PqRatchetMatches at hok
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
private theorem n08_ev2_eq :
    runEventOf (ssCall2 n08C2Msg ssC2Coins) (some (0, ssC2Out)) = evRecv wireMut := by
  unfold runEventOf runInput ssCall2 evRecv n08C2Msg
  rw [← wireMut_eq_fast, rngMsg39_eq_ssC2Coins, acceptMsg40_eq_ssC2Out]
  rfl

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
private theorem n08_cliEvents_eq :
    [CliEvent.run evInit, .run evSend, .run (evRecv wireMut)] = trace := by
  rw [trace_eq_v3]
  unfold evInit evSend evRecv cliCoins0 wireMut
    Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept.ev2
    Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli.trace
  rw [bunBytes_eq_hex, ptB_eq_hex, cB_eq_hex, sentWireBytes_eq_hex,
    rngMsg39_eq_hex, acceptMsg40_eq_hex, nil_eq_hexBytes]

/-- Real-primitive direct-ELF `ImplHalf` for `N08PrekeyVersionLtBoundCli` from `ValidRealCall0Files`
and three concrete CLI runs. -/
theorem impl_half_real_of_three_calls_validReal
    (H : ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 : List (String × HwBytes))
    (hValidR0 : ValidRealCall0Files files0 = true)
    (hRun0 : cliRunElf H addrs n08Inp0 = some (n08Out0 files0))
    (hRun1 : cliRunElf H addrs (n08Inp1 files0) = some (n08Out1 files1))
    (hRun2 : cliRunElf H addrs n08Inp2 = some (n08Out2 files2)) :
    (cliCompShapeReal addrs).ImplHalf
      (CliSetupMatchesRealPinned setup) H trace := by
  have hPlaus : setup.Plausible := by decide +kernel
  have hPub : RealPubKeysMatchTable setup := by
    rw [setup_eq_hb]
    exact realPubKeysMatchTable_hb
  have hSpkId : setup.spkId = 7 := rfl
  have hKpkId : setup.kpkId = 9 := rfl
  have hwOpk : setup.withOpk = false := rfl
  have hStdin2 : checkRecvStdinBounded n08C2Msg = true := by decide +kernel
  obtain ⟨⟨interp, _⟩, _, _, hc, hReal⟩ := cliSetupMatchesReal_satisfiable setup hPlaus
  let r := compRecordsReal interp setup
  have hFits : CliSetupMatchesRealPinned setup (interp, realCliHooks) r :=
    cliSetupMatchesRealPinned_of_plausible setup hPlaus hc hReal
  have hwf := compRecordsReal_wf_of_plausible interp setup hPlaus
  refine ⟨(interp, realCliHooks), r, hFits, ⟨hc, hReal⟩, ?_, ?_⟩
  · rw [← n08_cliEvents_eq]
    have hHonBun : HonestBundleDir interp r (ssBundle setup) := by
      rw [← realBundle_eq_ssBundle hPub, ← honestPublicBundle_real_eq hPlaus hReal]
      exact honestBundleDir_honestPublicBundle hc.1 hwf
    have hAliceFp : ∀ x ∈ ssAliceBaseFiles setup, CliFilePath x.1 := by
      rw [← realAliceBaseFiles_eq_ssAliceBaseFiles hPub, ← commonFiles_alice_real_eq hPlaus hReal]
      exact commonFiles_alice_cliFilePath interp r
    have hBobFp : ∀ x ∈ ssBobBaseFiles setup, CliFilePath x.1 := by
      rw [← realBobBaseFiles_eq_ssBobBaseFiles hPub,
        ← bobFiles_real_eq hPlaus hReal hSpkId hKpkId hwOpk]
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact commonFiles_bob_cliFilePath hwf.1 x h1
      · exact bobPreKeyFiles_cliFilePath hwOpk hSpkId hKpkId x h2
    have hAliceBd : FilesBounded (filesOf (ssAliceBaseFiles setup)) := by
      rw [← realAliceBaseFiles_eq_ssAliceBaseFiles hPub, ← commonFiles_alice_real_eq hPlaus hReal]
      exact filesBounded_of_cliFilePaths (commonFiles_alice_cliFilePath interp r)
        (commonFiles_alice_bounded hc.1 hwf)
    have hBobBd : FilesBounded (filesOf (ssBobBaseFiles setup)) := by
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
    let t0 := mkTurn (filesOf (ssAliceBaseFiles setup)) (filesOf (ssBobBaseFiles setup)) [] false
    rw [initTurn_real_eq_ssMkTurn hPlaus hReal hPub hSpkId hKpkId hwOpk]
    have hVal0 : ValidCall interp r t0 (ssCall0 setup) := by
      have hNoSess0 : t0.records r "alice" = none := by
        dsimp only [t0]
        rw [← initTurn_real_eq_ssMkTurn hPlaus hReal hPub hSpkId hKpkId hwOpk]
        exact initDirs_alice_no_session interp r
      have hc0Len : ssC0Coins.length = 192 := cliCoins0_length
      dsimp only [ValidCall, StdinBounded, BobCallAllowed, ssCall0, t0]
      exact ⟨hc0Len, trivial, by simpa [mkTurn] using hAliceBd, (fun h => nomatch h),
        rfl, rfl, rfl, rfl, hNoSess0, honestBundleDir_to_flat_and_honest hHonBun⟩
    have hInp0 : InputsFor (ssCall0 setup) (t0.dirs "alice") (ssInp0 setup) := by
      rw [ssInp0_eq_mkInp]
      exact inputsFor_of_cliFilePaths (ssCall0 setup) (ssAliceBaseFiles setup) hAliceFp
        (bundleFiles_cliFilePath (ssBundle setup))
        (by rw [← realAliceBaseFiles_eq_ssAliceBaseFiles hPub,
              ← commonFiles_alice_real_eq hPlaus hReal]
            exact commonFiles_alice_bounded hc.1 hwf)
        (fun x hx => ((honestBundleDir_to_flat_and_honest hHonBun).1 x hx).2)
        (by have hc0Len : ssC0Coins.length = 192 := cliCoins0_length; dsimp only [ssCall0]; omega)
    have hEv0 : runEventOf (ssCall0 setup) (some (0, [])) = evInit := by
      have hpbf := parseBundleFiles_of_honestBundleDir hHonBun
      have hbunEq : bunBytes = bundleFast := by rw [bunBytes_eq]; rfl
      unfold runEventOf runInput ssCall0 evInit
      dsimp only
      rw [hpbf, Option.map_some, Option.getD_some, n08Bundle_blob_eq, ← hbunEq, cliCoins0_eq_ssC0Coins]
      rfl
    let t1 := mkTurn (filesOf (scrubList files0)) (filesOf (ssBobBaseFiles setup)) [] false
    have hAfter0 : t0.after r (ssCall0 setup) 0 [] (filesOf files0) = t1 := by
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
        validRealCall0Files_alice_records_ne_none hValidR0 rfl (filesOf (ssBobBaseFiles setup)) [] false⟩
    have hInp1 : InputsFor ssCall1 (t1.dirs "alice") (ssInp1 files0) := by
      rw [ssInp1_eq_mkInp]
      exact inputsFor_of_cliFilePaths ssCall1 (scrubList files0)
        (validRealCall0Files_scrub_cliFilePath hValidR0) (fun _ h => nomatch h)
        (fun x hx => by
          have hv := hValidR0
          unfold ValidRealCall0Files at hv
          simp only [Bool.and_eq_true] at hv
          exact of_decide_eq_true (List.all_eq_true.mp hv.1.2 x hx))
        (fun _ h => nomatch h)
        (by change ssC1Coins.length < 2 ^ 31; decide +kernel)
    have hEv1 : runEventOf ssCall1 (some (0, ssC1Out)) = evSend := by
      unfold runEventOf runInput ssCall1 evSend
      rw [ptB_eq_ssC1Pt, cB_eq_ssC1Coins, sentWirePlant_eq_ssC1Out]
      rfl
    let t2 := mkTurn (scrub (filesOf files1)) (filesOf (ssBobBaseFiles setup))
      (sentBody ssC1Out).toList false
    have hAfter1 : t1.after r ssCall1 0 ssC1Out (filesOf files1) = t2 :=
      after_alice_mkTurn_real (r := r) rfl rfl
    have hVal2 : ValidCall interp r t2 (ssCall2 n08C2Msg ssC2Coins) := by
      have hba : ("bob" : String) ≠ "alice" := by decide
      have hc2Len : ssC2Coins.length = 32 := by decide +kernel
      dsimp only [ValidCall, BobCallAllowed, ssCall2, t2]
      refine ⟨hc2Len, stdinBounded_recv_of_check hStdin2,
        by simpa [mkTurn, hba] using hBobBd, (fun h => nomatch h),
        Or.inr rfl, rfl, rfl, Or.inr ⟨rfl, Or.inl n08C2Msg_head_ne_whisper, ?_⟩⟩
      intro q hq
      have hPq2' := n08_pqFromHonest q hq
      rw [sentWireSS_eq_ssC1Out] at hPq2'
      exact hPq2'
    have hba : ("bob" : String) ≠ "alice" := by decide
    have hInp2 : InputsFor (ssCall2 n08C2Msg ssC2Coins) (t2.dirs "bob")
        (ssInp2 setup n08C2Msg ssC2Coins) := by
      dsimp only [t2, mkTurn]
      simp only [hba, ↓reduceIte]
      rw [ssInp2_eq_mkInp]
      exact inputsFor_of_cliFilePaths (ssCall2 n08C2Msg ssC2Coins) (ssBobBaseFiles setup) hBobFp
        (fun _ h => nomatch h)
        (by rw [← realBobBaseFiles_eq_ssBobBaseFiles hPub,
              ← bobFiles_real_eq hPlaus hReal hSpkId hKpkId hwOpk]
            intro x hx
            exact (List.mem_append.mp hx).elim
              (commonFiles_bob_bounded hc.1 hwf x)
              (bobPreKeyFiles_bounded hc.1 hwf hwOpk x))
        (fun _ h => nomatch h)
        (by change ssC2Coins.length < 2 ^ 31; decide +kernel)
    rw [← hEv0, ← hEv1, ← n08_ev2_eq]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal0 hInp0 hRun0 ?_
    rw [hAfter0]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal1 hInp1 hRun1 ?_
    rw [hAfter1]
    refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal2 hInp2 hRun2 ?_
    exact CliTraces.done _
  · rw [← n08_cliEvents_eq]
    exact invertsGuarded_of_noInverts rfl

/-- Real-primitive direct-ELF `ImplHalf` for `N08PrekeyVersionLtBoundCli` from `ValidCall0Files`
and three concrete CLI runs (drop-in signature matching Stage 4 `ImplTrace`). -/
theorem impl_half_real_of_three_calls_elf
    (H : ElfImage) (addrs : CliElfAddrs)
    (files0 files1 files2 : List (String × HwBytes))
    (hValid0 : ValidCall0Files files0 = true)
    (_hValid1 : ValidCall1Files files1 = true)
    (hRun0 : cliRunElf H addrs n08Inp0 = some (n08Out0 files0))
    (hRun1 : cliRunElf H addrs (n08Inp1 files0) = some (n08Out1 files1))
    (hRun2 : cliRunElf H addrs n08Inp2 = some (n08Out2 files2)) :
    (cliCompShapeReal addrs).ImplHalf
      (CliSetupMatchesRealPinned setup) H trace :=
  impl_half_real_of_three_calls_validReal H addrs files0 files1 files2
    (validRealCall0Files_of_validCall0Files hValid0) hRun0 hRun1 hRun2

end Symbolic.BugInjection.Proofs.Natural08PrekeyVersionLtBound.ImplTraceReal
