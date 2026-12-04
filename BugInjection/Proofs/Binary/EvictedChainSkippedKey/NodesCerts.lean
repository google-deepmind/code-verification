/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Lean
meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Synthetic.Bug08.Witness
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.Files
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.NfeParse
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagData
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoPinsEv0
import BugInjection.Mutants.Synthetic.Bug08.NonVacuity
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunParse
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoStateSafe
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag

/-!
# Ground Kernel Certificates for `EvictedChainSkippedKey` (`keygen` Migration)

Provides all finite kernel-checked facts needed by `NodesSend`, `NodesShiftOk`, `NodesMemoCol`, and `Nodes`:
1. `coinsFresh_keygen`, `keygenSetupWF_ev`, `ev_keygenCompat`;
2. `ev_events_compat` (via WHNF `hexBytes.go` rewrite of legacy `trace`) and its uniform prefix
   corollary `ev_events_compat_take` (`k ≤ 25`);
3. `ev_bobBk_consistent` and `ev_bobBk_take`;
4. Indexed `evKg` accessors and wire/PreKey/Whisper facts for Calls `0..24`;
5. Extra-setup leaf disjointness against all 6720 `dagBytesReal` nodes (`ev_extraLeaves_self_ok`,
   `ev_extraLeaves_dag_disjoint`), `ev_sendPtBytes_props`, and `allDhTs`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.NodesCerts

open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields parsePreKeyWire wirePrekeyTag)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement.Keygen
  (ActiveBobBaseKeyMatchesKg CliEventKg CoinsFreshKeygen KeygenSetup KeygenSetupWF
   activeBobBaseKeyKg keygenLrKyberSeed keygenSpkSec)
open Symbolic.BugInjection (hexBytes)
open Symbolic.BugInjection.Synthetic.Witnesses.EvictedChainSkippedKeyCli
  (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Files (evKgFilesA evKgFilesB)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse
  (ev hexBytes_ofList hexDigit trace_eq_evs)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagData (dagOp dagSize)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData (dagBytesReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoStateSafe (endsWith0100)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoPinsEv0 (sendPtBytes)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (suffix_drop_eq)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy checkEventsCompat checkEventsCompatAt checkEventsCompatAt_split
   checkKeygenCompatLegacy keygenCompatLegacy_of_check)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
  (checkBobBaseKeyConsistent checkBobBaseKeyConsistent_prefix)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (shiftExtraLeavesKg shiftPqxdhSerNameBytes)

/-! ## 1. Witness Non-Vacuity & Setup Compatibility -/

theorem keygenSetupWF_ev : KeygenSetupWF keygenSetup :=
  BugInjection.Mutants.Synthetic.Bug08.NonVacuity.nonvacuous.1

theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg :=
  BugInjection.Mutants.Synthetic.Bug08.NonVacuity.nonvacuous.2.1

private theorem ev_compat_check :
    checkKeygenCompatLegacy keygenSetup setup (filesOf evKgFilesA) (filesOf evKgFilesB) = true := by
  rfl_kernel

theorem ev_keygenCompat :
    KeygenCompatLegacy keygenSetup setup (filesOf evKgFilesA) (filesOf evKgFilesB) :=
  keygenCompatLegacy_of_check ev_compat_check

/-! ## 2. Indexed `evKg` Accessors & Fast Legacy `trace` Rewrite -/

@[expose] def evKg (k : Nat) : RunEvent :=
  match traceKg[k]? with
  | some (.run e) => e
  | _ => { party := "", cmd := .init ⟨"", 0⟩ "", input := [], coins := [], exit := none }

theorem traceKg_eq_evKg :
    traceKg = [
      .run (evKg 0), .run (evKg 1), .run (evKg 2), .run (evKg 3), .run (evKg 4),
      .run (evKg 5), .run (evKg 6), .run (evKg 7), .run (evKg 8), .run (evKg 9),
      .run (evKg 10), .run (evKg 11), .run (evKg 12), .run (evKg 13), .run (evKg 14),
      .run (evKg 15), .run (evKg 16), .run (evKg 17), .run (evKg 18), .run (evKg 19),
      .run (evKg 20), .run (evKg 21), .run (evKg 22), .run (evKg 23), .run (evKg 24)
    ] := rfl

theorem traceKg_length : traceKg.length = 25 := rfl

theorem trace_length : trace.length = 25 := by
  change Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse.cliTrace.length = 25
  rw [trace_eq_evs]; rfl

theorem traceKg_getElem?_eq_evKg {k : Nat} (hk : k < 25) :
    traceKg[k]? = some (.run (evKg k)) := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12
  | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 => rfl
  | n + 25 => omega

theorem traceKg_take_succ {k : Nat} (hk : k < 25) :
    traceKg.take (k + 1) = traceKg.take k ++ [.run (evKg k)] := by
  rw [List.take_add_one, traceKg_getElem?_eq_evKg hk]; rfl

theorem traceKg_take_25 : traceKg.take 25 = traceKg :=
  List.take_of_length_le (by rw [traceKg_length])

theorem traceKg_split_idx {δ evs₂ : List CliEventKg} {evCur : RunEvent}
    (h : traceKg = δ ++ .run evCur :: evs₂) :
    δ.length < 25 ∧ δ = traceKg.take δ.length ∧ evCur = evKg δ.length := by
  have hlen : δ.length < 25 := by
    have := congrArg List.length h
    rw [traceKg_length, List.length_append, List.length_cons] at this
    omega
  have htake : δ = traceKg.take δ.length := by
    have ht := congrArg (List.take δ.length) h
    rw [List.take_left] at ht
    exact ht.symm
  have hget : traceKg[δ.length]? = some (.run evCur) := by
    rw [h, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  rw [traceKg_getElem?_eq_evKg hlen] at hget
  injection hget with hrun
  injection hrun with hev
  exact ⟨hlen, htake, hev.symm⟩

section FastHexTrace
attribute [local irreducible] Symbolic.BugInjection.hexBytes

local elab "ev_exit_str" k:term : term => do
  let e ← Lean.Elab.Term.elabTerm (← `(RunEvent.exit (ev $k))) none
  let someVal ← Lean.Meta.whnf e
  let prodVal ← Lean.Meta.whnf someVal.getAppArgs[1]!
  let sndVal ← Lean.Meta.whnf prodVal.getAppArgs[3]!
  Lean.Meta.whnf sndVal.getAppArgs[0]!

local elab "ev_exit_chars" k:term : term => do
  let e ← Lean.Elab.Term.elabTerm (← `(RunEvent.exit (ev $k))) none
  let someVal ← Lean.Meta.whnf e
  let prodVal ← Lean.Meta.whnf someVal.getAppArgs[1]!
  let sndVal ← Lean.Meta.whnf prodVal.getAppArgs[3]!
  let sLit ← Lean.Meta.whnf sndVal.getAppArgs[0]!
  match sLit with
  | .lit (.strVal s) => return Lean.toExpr s.toList
  | _ => throwError "not strVal: {sLit}"

local macro "mk_ev_fast" k:term : term =>
  `({ party := (ev $k).party
      cmd := (ev $k).cmd
      input := hexBytes.go hexDigit (nfe_chars_of_hex (ev $k).input)
      coins := hexBytes.go hexDigit (nfe_chars_of_hex (ev $k).coins)
      exit := some (0, hexBytes.go hexDigit (ev_exit_chars $k)) : RunEvent })

local macro "prove_ev_fast" k:term : tactic =>
  `(tactic| (
    have hin : (ev $k).input = hexBytes.go hexDigit (nfe_chars_of_hex (ev $k).input) := by
      have h1 : (ev $k).input = hexBytes (nfe_str_of_hex (ev $k).input) := rfl
      have h2 : (nfe_str_of_hex (ev $k).input) = String.ofList (nfe_chars_of_hex (ev $k).input) := rfl
      rw [h1, h2, hexBytes_ofList]
    have hco : (ev $k).coins = hexBytes.go hexDigit (nfe_chars_of_hex (ev $k).coins) := by
      have h1 : (ev $k).coins = hexBytes (nfe_str_of_hex (ev $k).coins) := rfl
      have h2 : (nfe_str_of_hex (ev $k).coins) = String.ofList (nfe_chars_of_hex (ev $k).coins) := rfl
      rw [h1, h2, hexBytes_ofList]
    have hex : (ev $k).exit = some (0, hexBytes.go hexDigit (ev_exit_chars $k)) := by
      have h1 : (ev $k).exit = some (0, hexBytes (ev_exit_str $k)) := rfl
      have h2 : (ev_exit_str $k) = String.ofList (ev_exit_chars $k) := rfl
      rw [h1, h2, hexBytes_ofList]
    cases h : ev $k with
    | mk p c inp co ex =>
      rw [h] at hin hco hex
      dsimp only at hin hco hex
      rw [hin, hco, hex]))

private def evFast0 : RunEvent := mk_ev_fast 0
private def evFast1 : RunEvent := mk_ev_fast 1
private def evFast2 : RunEvent := mk_ev_fast 2
private def evFast3 : RunEvent := mk_ev_fast 3
private def evFast4 : RunEvent := mk_ev_fast 4
private def evFast5 : RunEvent := mk_ev_fast 5
private def evFast6 : RunEvent := mk_ev_fast 6
private def evFast7 : RunEvent := mk_ev_fast 7
private def evFast8 : RunEvent := mk_ev_fast 8
private def evFast9 : RunEvent := mk_ev_fast 9
private def evFast10 : RunEvent := mk_ev_fast 10
private def evFast11 : RunEvent := mk_ev_fast 11
private def evFast12 : RunEvent := mk_ev_fast 12
private def evFast13 : RunEvent := mk_ev_fast 13
private def evFast14 : RunEvent := mk_ev_fast 14
private def evFast15 : RunEvent := mk_ev_fast 15
private def evFast16 : RunEvent := mk_ev_fast 16
private def evFast17 : RunEvent := mk_ev_fast 17
private def evFast18 : RunEvent := mk_ev_fast 18
private def evFast19 : RunEvent := mk_ev_fast 19
private def evFast20 : RunEvent := mk_ev_fast 20
private def evFast21 : RunEvent := mk_ev_fast 21
private def evFast22 : RunEvent := mk_ev_fast 22
private def evFast23 : RunEvent := mk_ev_fast 23
private def evFast24 : RunEvent := mk_ev_fast 24

private theorem ev0_eq_fast : ev 0 = evFast0 := by unfold evFast0; prove_ev_fast 0
private theorem ev1_eq_fast : ev 1 = evFast1 := by unfold evFast1; prove_ev_fast 1
private theorem ev2_eq_fast : ev 2 = evFast2 := by unfold evFast2; prove_ev_fast 2
private theorem ev3_eq_fast : ev 3 = evFast3 := by unfold evFast3; prove_ev_fast 3
private theorem ev4_eq_fast : ev 4 = evFast4 := by unfold evFast4; prove_ev_fast 4
private theorem ev5_eq_fast : ev 5 = evFast5 := by unfold evFast5; prove_ev_fast 5
private theorem ev6_eq_fast : ev 6 = evFast6 := by unfold evFast6; prove_ev_fast 6
private theorem ev7_eq_fast : ev 7 = evFast7 := by unfold evFast7; prove_ev_fast 7
private theorem ev8_eq_fast : ev 8 = evFast8 := by unfold evFast8; prove_ev_fast 8
private theorem ev9_eq_fast : ev 9 = evFast9 := by unfold evFast9; prove_ev_fast 9
private theorem ev10_eq_fast : ev 10 = evFast10 := by unfold evFast10; prove_ev_fast 10
private theorem ev11_eq_fast : ev 11 = evFast11 := by unfold evFast11; prove_ev_fast 11
private theorem ev12_eq_fast : ev 12 = evFast12 := by unfold evFast12; prove_ev_fast 12
private theorem ev13_eq_fast : ev 13 = evFast13 := by unfold evFast13; prove_ev_fast 13
private theorem ev14_eq_fast : ev 14 = evFast14 := by unfold evFast14; prove_ev_fast 14
private theorem ev15_eq_fast : ev 15 = evFast15 := by unfold evFast15; prove_ev_fast 15
private theorem ev16_eq_fast : ev 16 = evFast16 := by unfold evFast16; prove_ev_fast 16
private theorem ev17_eq_fast : ev 17 = evFast17 := by unfold evFast17; prove_ev_fast 17
private theorem ev18_eq_fast : ev 18 = evFast18 := by unfold evFast18; prove_ev_fast 18
private theorem ev19_eq_fast : ev 19 = evFast19 := by unfold evFast19; prove_ev_fast 19
private theorem ev20_eq_fast : ev 20 = evFast20 := by unfold evFast20; prove_ev_fast 20
private theorem ev21_eq_fast : ev 21 = evFast21 := by unfold evFast21; prove_ev_fast 21
private theorem ev22_eq_fast : ev 22 = evFast22 := by unfold evFast22; prove_ev_fast 22
private theorem ev23_eq_fast : ev 23 = evFast23 := by unfold evFast23; prove_ev_fast 23
private theorem ev24_eq_fast : ev 24 = evFast24 := by unfold evFast24; prove_ev_fast 24

private def traceFast : List CliEvent := [
  .run evFast0, .run evFast1, .run evFast2, .run evFast3, .run evFast4,
  .run evFast5, .run evFast6, .run evFast7, .run evFast8, .run evFast9,
  .run evFast10, .run evFast11, .run evFast12, .run evFast13, .run evFast14,
  .run evFast15, .run evFast16, .run evFast17, .run evFast18, .run evFast19,
  .run evFast20, .run evFast21, .run evFast22, .run evFast23, .run evFast24
]

private theorem trace_eq_traceFast : trace = traceFast := by
  change Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse.cliTrace = traceFast
  rw [trace_eq_evs]
  unfold traceFast
  rw [ev0_eq_fast, ev1_eq_fast, ev2_eq_fast, ev3_eq_fast, ev4_eq_fast,
      ev5_eq_fast, ev6_eq_fast, ev7_eq_fast, ev8_eq_fast, ev9_eq_fast,
      ev10_eq_fast, ev11_eq_fast, ev12_eq_fast, ev13_eq_fast, ev14_eq_fast,
      ev15_eq_fast, ev16_eq_fast, ev17_eq_fast, ev18_eq_fast, ev19_eq_fast,
      ev20_eq_fast, ev21_eq_fast, ev22_eq_fast, ev23_eq_fast, ev24_eq_fast]

private theorem ev_events_compat_fast :
    checkEventsCompat keygenSetup setup traceKg traceFast = true := by
  rfl_kernel

theorem ev_events_compat :
    checkEventsCompat keygenSetup setup traceKg trace = true := by
  rw [trace_eq_traceFast]; exact ev_events_compat_fast

private theorem ev_bobBk_consistent_check :
    checkBobBaseKeyConsistent keygenSetup traceKg = true := by
  rfl_kernel

theorem ev_bobBk_consistent :
    checkBobBaseKeyConsistent keygenSetup traceKg = true :=
  ev_bobBk_consistent_check

theorem ev_bobBk_take (k : Nat) :
    checkBobBaseKeyConsistent keygenSetup (traceKg.take k) = true := by
  have h := ev_bobBk_consistent
  rw [← List.take_append_drop k traceKg] at h
  exact checkBobBaseKeyConsistent_prefix h

private theorem checkEventsCompatAt_len_eq_of_no_clear (ks : KeygenSetup) :
    ∀ {idsKg ids0} {evsKg : List CliEventKg} {evs0 : List CliEvent},
      (∀ e ∈ evsKg, ∀ p, e ≠ .clear p) →
      checkEventsCompatAt ks setup idsKg ids0 evsKg evs0 = true →
      evsKg.length = evs0.length
  | _, _, [], [], _, _ => rfl
  | _, _, [], _ :: _, _, h => by simp [checkEventsCompatAt] at h
  | _, _, .clear p :: _, _, hnc, _ => absurd rfl (hnc (.clear p) List.mem_cons_self p)
  | _, _, .env _ :: _, [], _, h => by simp [checkEventsCompatAt] at h
  | _, _, .env _ :: _, .run _ :: _, _, h => by simp [checkEventsCompatAt] at h
  | _, _, .env _ :: restKg, .env _ :: rest0, hnc, h => by
    simp only [checkEventsCompatAt, Bool.and_eq_true] at h
    exact congrArg Nat.succ (checkEventsCompatAt_len_eq_of_no_clear ks
      (fun e he => hnc e (List.mem_cons_of_mem _ he)) h.2)
  | _, _, .run _ :: _, [], _, h => by simp [checkEventsCompatAt] at h
  | _, _, .run _ :: _, .env _ :: _, _, h => by simp [checkEventsCompatAt] at h
  | _, _, .run _ :: restKg, .run _ :: rest0, hnc, h => by
    simp only [checkEventsCompatAt, Bool.and_eq_true] at h
    exact congrArg Nat.succ (checkEventsCompatAt_len_eq_of_no_clear ks
      (fun e he => hnc e (List.mem_cons_of_mem _ he)) h.2)

private theorem traceKg_no_clear : ∀ e ∈ traceKg, ∀ p, e ≠ .clear p := by
  intro e he p
  rw [traceKg_eq_evKg] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    intro h <;> cases h

theorem ev_events_compat_take {k : Nat} (hk : k ≤ 25) :
    checkEventsCompat keygenSetup setup (traceKg.take k) (trace.take k) = true := by
  have hfull := ev_events_compat
  rw [← List.take_append_drop k traceKg] at hfull
  obtain ⟨evs₁0, tail0, _, _, hsplit, hpre, _⟩ :=
    checkEventsCompatAt_split keygenSetup setup (traceKg.take k) (traceKg.drop k) trace none none hfull
  have hlen : (traceKg.take k).length = evs₁0.length :=
    checkEventsCompatAt_len_eq_of_no_clear keygenSetup
      (fun e he => traceKg_no_clear e (List.mem_of_mem_take he)) hpre
  have hk_eq : evs₁0.length = k := by
    rw [← hlen, List.length_take, traceKg_length]; omega
  have heq : evs₁0 = trace.take k := by
    rw [hsplit, ← hk_eq, List.take_left]
  rwa [← heq]

/-! ## 3. Per-Call `evKg` Wire, Command, PreKey, and Whisper Facts -/

private theorem evKg3_prekey_check :
    (match parsePreKeyWire (evKg 3).input, parsePreKeyWire evFast3.input with
     | some pKg, some p0 =>
       ((evKg 3).input.head? == some wirePrekeyTag) &&
       (pKg.baseKey == p0.baseKey) &&
       (pKg.kyberCiphertext == p0.kyberCiphertext) &&
       (pKg.message == p0.message) &&
       (pKg.version == p0.version) &&
       (pKg.version == 4) &&
       (pKg.identityKey == p0.identityKey) &&
       (pKg.inner == p0.inner) &&
       (pKg.signedPreKeyId == 1#32) &&
       (pKg.kyberPreKeyId == some 1#32) &&
       (pKg.preKeyId == none) &&
       (p0.preKeyId == none) &&
       (activeBobBaseKeyKg keygenSetup (traceKg.take 3) == none)
     | _, _ => false) = true := by
  rfl_kernel

theorem evKg3_prekey_facts :
    (evKg 3).cmd = .recv keygenSetup.aliceAddr ∧
    ∃ body pKg p0,
      (evKg 3).input = wirePrekeyTag :: body ∧
      parsePreKeyWire (evKg 3).input = some pKg ∧
      parsePreKeyWire (ev 3).input = some p0 ∧
      pKg.baseKey = p0.baseKey ∧
      pKg.kyberCiphertext = p0.kyberCiphertext ∧
      pKg.message = p0.message ∧
      pKg.version = p0.version ∧
      pKg.version = 4 ∧
      pKg.identityKey = p0.identityKey ∧
      pKg.inner = p0.inner ∧
      pKg.signedPreKeyId = 1#32 ∧
      pKg.kyberPreKeyId = some 1#32 ∧
      pKg.preKeyId = none ∧
      p0.preKeyId = none ∧
      ¬ ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg keygenSetup (traceKg.take 3)) pKg := by
  have h := evKg3_prekey_check
  cases hpKg : parsePreKeyWire (evKg 3).input with
  | none => rw [hpKg] at h; cases h
  | some pKg =>
    cases hp0 : parsePreKeyWire evFast3.input with
    | none => rw [hpKg, hp0] at h; cases h
    | some p0 =>
      rw [hpKg, hp0] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hhead, hbk⟩, hct⟩, hmsg⟩, hver⟩, hv4⟩, hik⟩, hinner⟩, hspk⟩, hkpk⟩,
        hpkKg⟩, hpk0⟩, hact⟩ := h
      cases hin : (evKg 3).input with
      | nil => rw [hin] at hhead; cases hhead
      | cons tag body =>
        rw [hin] at hhead
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        refine ⟨rfl, body, pKg, p0, rfl, rfl, ev3_eq_fast.symm ▸ hp0,
          hbk, hct, hmsg, hver, hv4, hik, hinner, hspk, hkpk, hpkKg, hpk0, ?_⟩
        intro hAct
        rw [hact] at hAct
        cases hAct.1

private theorem evKg24_prekey_check :
    (match parsePreKeyWire (evKg 24).input, parsePreKeyWire evFast24.input with
     | some pKg, some p0 =>
       ((evKg 24).input.head? == some wirePrekeyTag) &&
       (pKg.message == p0.message) &&
       (pKg.version == 4) &&
       (activeBobBaseKeyKg keygenSetup (traceKg.take 24) == some (pKg.baseKey.take 33))
     | _, _ => false) = true := by
  rfl_kernel

theorem evKg24_prekey_facts :
    (evKg 24).cmd = .recv keygenSetup.aliceAddr ∧
    ∃ body pKg p0,
      (evKg 24).input = wirePrekeyTag :: body ∧
      parsePreKeyWire (evKg 24).input = some pKg ∧
      parsePreKeyWire (ev 24).input = some p0 ∧
      pKg.message = p0.message ∧
      ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg keygenSetup (traceKg.take 24)) pKg := by
  have h := evKg24_prekey_check
  cases hpKg : parsePreKeyWire (evKg 24).input with
  | none => rw [hpKg] at h; cases h
  | some pKg =>
    cases hp0 : parsePreKeyWire evFast24.input with
    | none => rw [hpKg, hp0] at h; cases h
    | some p0 =>
      rw [hpKg, hp0] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨hhead, hmsg⟩, hv4⟩, hact⟩ := h
      cases hin : (evKg 24).input with
      | nil => rw [hin] at hhead; cases hhead
      | cons tag body =>
        rw [hin] at hhead
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        exact ⟨rfl, body, pKg, p0, rfl, rfl, ev24_eq_fast.symm ▸ hp0, hmsg, hact, hv4⟩

private theorem evKg_whisper_inputs_check :
    ((evKg 5).input == evFast5.input) &&
    ((evKg 7).input == evFast7.input) &&
    ((evKg 9).input == evFast9.input) &&
    ((evKg 11).input == evFast11.input) &&
    ((evKg 13).input == evFast13.input) &&
    ((evKg 15).input == evFast15.input) &&
    ((evKg 17).input == evFast17.input) &&
    ((evKg 19).input == evFast19.input) &&
    ((evKg 21).input == evFast21.input) &&
    ((evKg 23).input == evFast23.input) &&
    ((evKg 5).input.head? == some wireWhisperTag) &&
    ((evKg 7).input.head? == some wireWhisperTag) &&
    ((evKg 9).input.head? == some wireWhisperTag) &&
    ((evKg 11).input.head? == some wireWhisperTag) &&
    ((evKg 13).input.head? == some wireWhisperTag) &&
    ((evKg 15).input.head? == some wireWhisperTag) &&
    ((evKg 17).input.head? == some wireWhisperTag) &&
    ((evKg 19).input.head? == some wireWhisperTag) &&
    ((evKg 21).input.head? == some wireWhisperTag) &&
    ((evKg 23).input.head? == some wireWhisperTag) = true := by
  rfl_kernel

theorem evKg_whisper_facts {h : Nat} (hh : h < 10) :
    (∃ peer, (evKg (5 + 2 * h)).cmd = .recv peer) ∧
    (evKg (5 + 2 * h)).input = (ev (5 + 2 * h)).input ∧
    ∃ body,
      (evKg (5 + 2 * h)).input = wireWhisperTag :: body ∧
      parsePreKeyWire (wireWhisperTag :: body) = none := by
  have hc := evKg_whisper_inputs_check
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  have hne_tag : wireWhisperTag ≠ wirePrekeyTag := by decide
  have hparse_none : ∀ body, parsePreKeyWire (wireWhisperTag :: body) = none := by
    intro body; unfold parsePreKeyWire; simp [hne_tag]
  have mk : ∀ {k : Nat} (evF : RunEvent),
      ev k = evF →
      (∃ peer, (evKg k).cmd = .recv peer) →
      (evKg k).input = evF.input →
      (evKg k).input.head? = some wireWhisperTag →
      (∃ peer, (evKg k).cmd = .recv peer) ∧
      (evKg k).input = (ev k).input ∧
      ∃ body, (evKg k).input = wireWhisperTag :: body ∧
        parsePreKeyWire (wireWhisperTag :: body) = none := by
    intro k evF hF hcmd hin hhead
    cases hl : (evKg k).input with
    | nil => rw [hl] at hhead; cases hhead
    | cons tag body =>
      rw [hl] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact ⟨hcmd, hl.symm.trans (hin.trans (congrArg RunEvent.input hF).symm), body, rfl, hparse_none body⟩
  rcases (show h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 ∨ h = 9 by
      omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mk evFast5 ev5_eq_fast ⟨_, rfl⟩ hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 hc.1.1.1.1.1.1.1.1.1.2
  · exact mk evFast7 ev7_eq_fast ⟨_, rfl⟩ hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 hc.1.1.1.1.1.1.1.1.2
  · exact mk evFast9 ev9_eq_fast ⟨_, rfl⟩ hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 hc.1.1.1.1.1.1.1.2
  · exact mk evFast11 ev11_eq_fast ⟨_, rfl⟩ hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 hc.1.1.1.1.1.1.2
  · exact mk evFast13 ev13_eq_fast ⟨_, rfl⟩ hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 hc.1.1.1.1.1.2
  · exact mk evFast15 ev15_eq_fast ⟨_, rfl⟩ hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 hc.1.1.1.1.2
  · exact mk evFast17 ev17_eq_fast ⟨_, rfl⟩ hc.1.1.1.1.1.1.1.1.1.1.1.1.1.2 hc.1.1.1.2
  · exact mk evFast19 ev19_eq_fast ⟨_, rfl⟩ hc.1.1.1.1.1.1.1.1.1.1.1.1.2 hc.1.1.2
  · exact mk evFast21 ev21_eq_fast ⟨_, rfl⟩ hc.1.1.1.1.1.1.1.1.1.1.1.2 hc.1.2
  · exact mk evFast23 ev23_eq_fast ⟨_, rfl⟩ hc.1.1.1.1.1.1.1.1.1.1.2 hc.2

private theorem evKg_send_inputs_check :
    ((evKg 1).input == evFast1.input) &&
    ((evKg 2).input == evFast2.input) &&
    ((evKg 4).input == evFast4.input) &&
    ((evKg 6).input == evFast6.input) &&
    ((evKg 8).input == evFast8.input) &&
    ((evKg 10).input == evFast10.input) &&
    ((evKg 12).input == evFast12.input) &&
    ((evKg 14).input == evFast14.input) &&
    ((evKg 16).input == evFast16.input) &&
    ((evKg 18).input == evFast18.input) &&
    ((evKg 20).input == evFast20.input) &&
    ((evKg 22).input == evFast22.input) &&
    ((evKg 1).input.length == 6) &&
    ((evKg 2).input.length == 6) &&
    ((evKg 4).input.length == 2) &&
    ((evKg 6).input.length == 2) &&
    ((evKg 8).input.length == 2) &&
    ((evKg 10).input.length == 2) &&
    ((evKg 12).input.length == 2) &&
    ((evKg 14).input.length == 2) &&
    ((evKg 16).input.length == 2) &&
    ((evKg 18).input.length == 2) &&
    ((evKg 20).input.length == 2) &&
    ((evKg 22).input.length == 2) = true := by
  rfl_kernel

@[expose] def sendCallIndices : List Nat := [1, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22]

theorem evKg_send_facts {k : Nat} (hk : k ∈ sendCallIndices) :
    (∃ peer, (evKg k).cmd = .send peer ∧ (ev k).cmd = .send peer) ∧
    (evKg k).input = (ev k).input ∧
    (evKg k).input.length ≠ 32 ∧
    (evKg k).input.length ≠ 64 := by
  have hc := evKg_send_inputs_check
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  have mk : ∀ {k : Nat} (evF : RunEvent) (n : Nat),
      ev k = evF →
      (∃ peer, (evKg k).cmd = .send peer ∧ (ev k).cmd = .send peer) →
      (evKg k).input = evF.input →
      (evKg k).input.length = n →
      n ≠ 32 → n ≠ 64 →
      (∃ peer, (evKg k).cmd = .send peer ∧ (ev k).cmd = .send peer) ∧
      (evKg k).input = (ev k).input ∧
      (evKg k).input.length ≠ 32 ∧
      (evKg k).input.length ≠ 64 := by
    intro k evF n hF hcmd hin hlen h32 h64
    exact ⟨hcmd, hin.trans (congrArg RunEvent.input hF).symm, hlen ▸ h32, hlen ▸ h64⟩
  simp only [sendCallIndices, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mk evFast1 6 ev1_eq_fast ⟨_, rfl, rfl⟩
      hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
      hc.1.1.1.1.1.1.1.1.1.1.1.2 (by decide) (by decide)
  · exact mk evFast2 6 ev2_eq_fast ⟨_, rfl, rfl⟩
      hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      hc.1.1.1.1.1.1.1.1.1.1.2 (by decide) (by decide)
  · exact mk evFast4 2 ev4_eq_fast ⟨_, rfl, rfl⟩
      hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      hc.1.1.1.1.1.1.1.1.1.2 (by decide) (by decide)
  · exact mk evFast6 2 ev6_eq_fast ⟨_, rfl, rfl⟩
      hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      hc.1.1.1.1.1.1.1.1.2 (by decide) (by decide)
  · exact mk evFast8 2 ev8_eq_fast ⟨_, rfl, rfl⟩
      hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      hc.1.1.1.1.1.1.1.2 (by decide) (by decide)
  · exact mk evFast10 2 ev10_eq_fast ⟨_, rfl, rfl⟩
      hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      hc.1.1.1.1.1.1.2 (by decide) (by decide)
  · exact mk evFast12 2 ev12_eq_fast ⟨_, rfl, rfl⟩
      hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      hc.1.1.1.1.1.2 (by decide) (by decide)
  · exact mk evFast14 2 ev14_eq_fast ⟨_, rfl, rfl⟩
      hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      hc.1.1.1.1.2 (by decide) (by decide)
  · exact mk evFast16 2 ev16_eq_fast ⟨_, rfl, rfl⟩
      hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      hc.1.1.1.2 (by decide) (by decide)
  · exact mk evFast18 2 ev18_eq_fast ⟨_, rfl, rfl⟩
      hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      hc.1.1.2 (by decide) (by decide)
  · exact mk evFast20 2 ev20_eq_fast ⟨_, rfl, rfl⟩
      hc.1.1.1.1.1.1.1.1.1.1.1.1.1.2
      hc.1.2 (by decide) (by decide)
  · exact mk evFast22 2 ev22_eq_fast ⟨_, rfl, rfl⟩
      hc.1.1.1.1.1.1.1.1.1.1.1.1.2
      hc.2 (by decide) (by decide)

theorem evKg0_init : ∃ peer dir, (evKg 0).cmd = .init peer dir :=
  ⟨_, _, rfl⟩

end FastHexTrace

/-! ## 4. Extra-Setup Leaf vs 6720-Node DAG Disjointness Certificates -/

@[expose] def isSuffixBool (sfx xs : HwBytes) : Bool :=
  decide (sfx.length ≤ xs.length) && (xs.drop (xs.length - sfx.length) == sfx)

private theorem not_isSuffix_of_bool_false {sfx xs : HwBytes} (h : isSuffixBool sfx xs = false) :
    ¬ List.IsSuffix sfx xs := by
  intro hsub
  obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
  unfold isSuffixBool at h
  rw [decide_eq_true hlen, Bool.true_and, beq_eq_false_iff_ne] at h
  exact h hdrop

private def withForcedExtraLeaves {α : Type} (f : List (Nat × Nat × HwBytes) → α) : α :=
  forceListBV8 keygenSetup.coinsA fun cA =>
  forceListBV8 keygenSetup.coinsB fun cB =>
  forceListBV8 (keygenLrKyberSeed cB) fun l0 =>
  forceListBV8 (keygenSpkSec cA) fun l1 =>
  forceListBV8 (keygenLrKyberSeed cA) fun l2 =>
  f [(16, 64, l0), (22, 32, l1), (28, 64, l2)]

private theorem withForcedExtraLeaves_eq {α : Type} (f : List (Nat × Nat × HwBytes) → α) :
    withForcedExtraLeaves f = f (shiftExtraLeavesKg keygenSetup false) := by
  unfold withForcedExtraLeaves shiftExtraLeavesKg
  simp only [forceListBV8_eq, Bool.false_eq_true, ↓reduceIte]

private def checkExtraSelf (ex : List (Nat × Nat × HwBytes)) : Bool :=
  (ex.all fun e =>
    decide (8 ≤ e.2.2.length) && !endsWith0100 e.2.2) &&
  (ex.all fun e₁ =>
    ex.all fun e₂ =>
      (decide (e₁.1 = e₂.1) && decide (e₁.2.1 = e₂.2.1) && (e₁.2.2 == e₂.2.2)) ||
        !isSuffixBool e₂.2.2 e₁.2.2)

private theorem ev_extra_self_check :
    withForcedExtraLeaves checkExtraSelf = true := by
  rfl_kernel

private theorem not_suffix_0100_of_endsWith0100_false {bs : HwBytes}
    (h : endsWith0100 bs = false) : ¬ ([0x01#8, 0x00#8] <:+ bs) := by
  rintro ⟨pfx, heq⟩
  have h2 : 2 ≤ bs.length := by rw [← heq, List.length_append]; simp
  have hd : bs.drop (bs.length - 2) = [0x01#8, 0x00#8] := by
    rw [← heq]
    have hsub : (pfx ++ [0x01#8, 0x00#8]).length - 2 = pfx.length := by
      rw [List.length_append]; simp
    rw [hsub, List.drop_append, List.drop_eq_nil_of_le (Nat.le_refl pfx.length),
      List.nil_append, Nat.sub_self, List.drop_zero]
  unfold endsWith0100 at h
  simp [h2, hd] at h

theorem ev_extraLeaves_self_ok :
    (∀ e ∈ shiftExtraLeavesKg keygenSetup false,
      8 ≤ e.2.2.length ∧ ¬ ([0x01#8, 0x00#8] <:+ e.2.2)) ∧
    (∀ e₁ ∈ shiftExtraLeavesKg keygenSetup false,
     ∀ e₂ ∈ shiftExtraLeavesKg keygenSetup false,
      List.IsSuffix e₂.2.2 e₁.2.2 → e₁.1 = e₂.1 ∧ e₁.2.1 = e₂.2.1 ∧ e₁.2.2 = e₂.2.2) := by
  have h := ev_extra_self_check
  rw [withForcedExtraLeaves_eq] at h
  unfold checkExtraSelf at h
  simp only [Bool.and_eq_true] at h
  refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hsuf => ?_⟩
  · have h1 := List.all_eq_true.mp h.1 e he
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
    exact ⟨h1.1, not_suffix_0100_of_endsWith0100_false h1.2⟩
  · have h2 := List.all_eq_true.mp (List.all_eq_true.mp h.2 e₁ he₁) e₂ he₂
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      Bool.not_eq_true'] at h2
    rcases h2 with ⟨⟨h1, h2⟩, h3⟩ | hns
    · exact ⟨h1, h2, h3⟩
    · exact absurd hsuf (not_isSuffix_of_bool_false hns)

private def checkDagExtraSlice (start count : Nat) (ex : List (Nat × Nat × HwBytes)) : Bool :=
  (List.range count).all fun i =>
    let id := start + i
    let bs := dagBytesReal id
    let ai := (dagOp id).isAI
    ex.all fun e =>
      (e.2.2 != bs) && (!ai || !isSuffixBool e.2.2 bs)

private theorem ev_dag_extra_0 : withForcedExtraLeaves (checkDagExtraSlice 0 1680) = true := by
  rfl_kernel
private theorem ev_dag_extra_1 : withForcedExtraLeaves (checkDagExtraSlice 1680 1680) = true := by
  rfl_kernel
private theorem ev_dag_extra_2 : withForcedExtraLeaves (checkDagExtraSlice 3360 1680) = true := by
  rfl_kernel
private theorem ev_dag_extra_3 : withForcedExtraLeaves (checkDagExtraSlice 5040 1680) = true := by
  rfl_kernel

theorem ev_extraLeaves_dag_disjoint {id : Nat} (hid : id < dagSize) :
    ∀ e ∈ shiftExtraLeavesKg keygenSetup false,
      e.2.2 ≠ dagBytesReal id ∧
      ((dagOp id).isAI = true → ¬ List.IsSuffix e.2.2 (dagBytesReal id)) := by
  have hsz : dagSize = 6720 := rfl
  have h0 := ev_dag_extra_0; rw [withForcedExtraLeaves_eq] at h0
  have h1 := ev_dag_extra_1; rw [withForcedExtraLeaves_eq] at h1
  have h2 := ev_dag_extra_2; rw [withForcedExtraLeaves_eq] at h2
  have h3 := ev_dag_extra_3; rw [withForcedExtraLeaves_eq] at h3
  have hall : (shiftExtraLeavesKg keygenSetup false).all (fun e =>
      (e.2.2 != dagBytesReal id) &&
        (!(dagOp id).isAI || !isSuffixBool e.2.2 (dagBytesReal id))) = true := by
    by_cases c1 : id < 1680
    · simpa [Nat.zero_add] using List.all_eq_true.mp h0 id (List.mem_range.mpr c1)
    · by_cases c2 : id < 3360
      · have := List.all_eq_true.mp h1 (id - 1680) (List.mem_range.mpr (by omega))
        simpa [Nat.add_sub_of_le (by omega : 1680 ≤ id)] using this
      · by_cases c3 : id < 5040
        · have := List.all_eq_true.mp h2 (id - 3360) (List.mem_range.mpr (by omega))
          simpa [Nat.add_sub_of_le (by omega : 3360 ≤ id)] using this
        · have := List.all_eq_true.mp h3 (id - 5040) (List.mem_range.mpr (by omega))
          simpa [Nat.add_sub_of_le (by omega : 5040 ≤ id)] using this
  intro e he
  have hchk := List.all_eq_true.mp hall e he
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, Bool.not_eq_true'] at hchk
  refine ⟨hchk.1, fun hai => ?_⟩
  rcases hchk.2 with hna | hns
  · rw [hai] at hna; cases hna
  · exact not_isSuffix_of_bool_false hns

private theorem sendPtBytes_props_check :
    (List.range 12).all (fun j =>
      let b := sendPtBytes j
      decide (b.length < 8) &&
      (b.length != 1) &&
      !endsWith0100 b &&
      (shiftPqxdhSerNameBytes.all fun lb => b != lb)) = true := by
  decide +kernel

theorem ev_sendPtBytes_props {j : Nat} (hj : j < 12) :
    (sendPtBytes j).length < 8 ∧
    (sendPtBytes j).length ≠ 1 ∧
    ¬ ([0x01#8, 0x00#8] <:+ sendPtBytes j) ∧
    ∀ lb ∈ shiftPqxdhSerNameBytes, sendPtBytes j ≠ lb := by
  have h := List.all_eq_true.mp sendPtBytes_props_check j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1, h.1.1.2, not_suffix_0100_of_endsWith0100_false h.1.2,
    fun lb hlb => bne_iff_ne.mp (List.all_eq_true.mp h.2 lb hlb)⟩

theorem shiftPqxdhSerNameBytes_len_lt8 :
    ∀ lb ∈ shiftPqxdhSerNameBytes, lb.length < 8 := by
  intro lb hlb
  simp only [shiftPqxdhSerNameBytes, List.mem_cons, List.not_mem_nil, or_false] at hlb
  rcases hlb with rfl | rfl <;> decide

/-! ## 5. DH Ratchet Timestamps List -/

/-- All 16 DH private-key timestamps appearing in handshake + 10 ping-pong half-rounds. -/
@[expose] def allDhTs : List Nat :=
  [0, 5, 10, 22, 24, 45, 62, 76, 90, 104, 118, 132, 146, 160, 174, 188]

end Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.NodesCerts
