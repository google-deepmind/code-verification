/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Lean
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoPinsEv0

/-!
# Concrete `RunEvent` Byte Facts for Calls `2..23`

Kernel-checked input, coin-draw, and stdout byte facts for the clean prefix calls `ev 2 .. ev 23`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoPinsEv

open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.Composed.Refinement
  (bundlePreKeyIds nextBundleIds preKeyWire ecKey pubBytes runWrapped)
open Symbolic.BugInjection (hexBytes)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsI0 (evictedI0)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSetup (w0)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse
  (ev hexDigit hexBytes_ofList)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagData (dagBytes)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoPinsEv0
  (w0_aliceId_eq ev0InF ev0In_eq)

export Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoPinsEv0
  (w0_aliceId_eq aliceBobAddrBytes serializeAddresses_alice_bob_eq sendPtTs sendPtBytes
   sendC32Id sendC64Id sendWmacId recvDhsTs recvSkId sendPtBytes_len_lt8 ev1_preKeySend_facts)

attribute [local irreducible] Symbolic.BugInjection.hexBytes

local elab "nfe_exit_str" k:term : term => do
  let e ← Lean.Elab.Term.elabTerm (← `(RunEvent.exit (ev $k))) none
  let someVal ← Lean.Meta.whnf e
  let prodVal ← Lean.Meta.whnf someVal.getAppArgs[1]!
  let sndVal ← Lean.Meta.whnf prodVal.getAppArgs[3]!
  Lean.Meta.whnf sndVal.getAppArgs[0]!

local elab "nfe_exit_chars" k:term : term => do
  let e ← Lean.Elab.Term.elabTerm (← `(RunEvent.exit (ev $k))) none
  let someVal ← Lean.Meta.whnf e
  let prodVal ← Lean.Meta.whnf someVal.getAppArgs[1]!
  let sndVal ← Lean.Meta.whnf prodVal.getAppArgs[3]!
  let sLit ← Lean.Meta.whnf sndVal.getAppArgs[0]!
  match sLit with
  | .lit (.strVal s) => return Lean.toExpr s.toList
  | _ => throwError "not strVal: {sLit}"

local macro "prove_hex_fast " e:term : tactic =>
  `(tactic| (
    have h1 : $e = hexBytes (nfe_str_of_hex $e) := rfl
    have h2 : (nfe_str_of_hex $e) = String.ofList (nfe_chars_of_hex $e) := rfl
    rw [h1, h2, hexBytes_ofList]; rfl))

local macro "prove_exit_fast " k:term : tactic =>
  `(tactic| (
    have h1 : (ev $k).exit = some (0, hexBytes (nfe_exit_str $k)) := rfl
    have h2 : (nfe_exit_str $k) = String.ofList (nfe_exit_chars $k) := rfl
    rw [h1, h2, hexBytes_ofList]; rfl))

private def sendInFast : Nat → HwBytes
  | 0 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 2).input)
  | 1 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 4).input)
  | 2 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 6).input)
  | 3 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 8).input)
  | 4 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 10).input)
  | 5 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 12).input)
  | 6 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 14).input)
  | 7 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 16).input)
  | 8 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 18).input)
  | 9 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 20).input)
  | _ => hexBytes.go hexDigit (nfe_chars_of_hex (ev 22).input)

private def sendCoinsFast : Nat → HwBytes
  | 0 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 2).coins)
  | 1 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 4).coins)
  | 2 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 6).coins)
  | 3 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 8).coins)
  | 4 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 10).coins)
  | 5 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 12).coins)
  | 6 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 14).coins)
  | 7 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 16).coins)
  | 8 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 18).coins)
  | 9 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 20).coins)
  | _ => hexBytes.go hexDigit (nfe_chars_of_hex (ev 22).coins)

def ev2OutF : HwBytes := hexBytes.go hexDigit (nfe_exit_chars 2)

def evWhisperOutF : Nat → HwBytes
  | 0 => hexBytes.go hexDigit (nfe_exit_chars 4)
  | 1 => hexBytes.go hexDigit (nfe_exit_chars 6)
  | 2 => hexBytes.go hexDigit (nfe_exit_chars 8)
  | 3 => hexBytes.go hexDigit (nfe_exit_chars 10)
  | 4 => hexBytes.go hexDigit (nfe_exit_chars 12)
  | 5 => hexBytes.go hexDigit (nfe_exit_chars 14)
  | 6 => hexBytes.go hexDigit (nfe_exit_chars 16)
  | 7 => hexBytes.go hexDigit (nfe_exit_chars 18)
  | 8 => hexBytes.go hexDigit (nfe_exit_chars 20)
  | _ => hexBytes.go hexDigit (nfe_exit_chars 22)

private def recvCoinsFast : Nat → HwBytes
  | 0 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 3).coins)
  | 1 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 5).coins)
  | 2 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 7).coins)
  | 3 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 9).coins)
  | 4 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 11).coins)
  | 5 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 13).coins)
  | 6 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 15).coins)
  | 7 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 17).coins)
  | 8 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 19).coins)
  | 9 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 21).coins)
  | _ => hexBytes.go hexDigit (nfe_chars_of_hex (ev 23).coins)

private theorem ev2_fast_ok :
    (ev2OutF.head? == some DY.Libsignal.PQXDH.Refinement.wirePrekeyTag) = true ∧
    (let (pkId, spkId, kpkId) := bundlePreKeyIds ev0InF
     ev2OutF = preKeyWire pkId spkId kpkId w0.regIdA
       (ecKey (pubBytes evictedI0 (dagBytes 21))) (dagBytes 68) (dagBytes 73) (dagBytes 138) ∧
     ev2OutF.length < 2048) ∧
    sendInFast 0 = sendPtBytes 1 ∧
    (sendCoinsFast 0).take 32 = dagBytes 122 ∧
    (sendCoinsFast 0).take 64 = dagBytes 123 := by
  decide +kernel

theorem ev2_preKeySend_facts :
    (∃ p, (ev 2).cmd = .send p) ∧
    (ev 2).exit = some (0, ev2OutF) ∧
    runWrapped (ev 2) = true ∧
    (let (pkId, spkId, kpkId) := bundlePreKeyIds (ev 0).input
     ev2OutF = preKeyWire pkId spkId kpkId w0.regIdA
       (ecKey (pubBytes evictedI0 w0.aliceId)) (dagBytes 68) (dagBytes 73) (dagBytes 138) ∧
     ev2OutF.length < 2048) ∧
    (ev 2).input = sendPtBytes 1 ∧
    (ev 2).coins.take 32 = dagBytes 122 ∧
    (ev 2).coins.take 64 = dagBytes 123 ∧
    nextBundleIds (some (bundlePreKeyIds (ev 0).input)) (ev 2) =
      some (bundlePreKeyIds (ev 0).input) := by
  obtain ⟨hw, hwire, hin, hc32, hc64⟩ := ev2_fast_ok
  have hp : ∃ p, (ev 2).cmd = .send p := ⟨_, rfl⟩
  have hexit : (ev 2).exit = some (0, ev2OutF) := by prove_exit_fast 2
  have hinE : (ev 2).input = sendInFast 0 := by prove_hex_fast (ev 2).input
  have hcoE : (ev 2).coins = sendCoinsFast 0 := by prove_hex_fast (ev 2).coins
  refine ⟨hp, hexit, ?_, ?_, by rw [hinE]; exact hin, by rw [hcoE]; exact hc32,
    by rw [hcoE]; exact hc64, ?_⟩
  · obtain ⟨p, hpc⟩ := hp; unfold runWrapped; rw [hpc, hexit]; exact hw
  · rw [ev0In_eq, w0_aliceId_eq]; exact hwire
  · obtain ⟨p, hpc⟩ := hp; unfold nextBundleIds; rw [hpc]

private theorem ev_whisper_all_fast_ok :
    (List.range 10).all (fun h =>
      let j := 2 + h
      !((evWhisperOutF h).head? == some DY.Libsignal.PQXDH.Refinement.wirePrekeyTag) &&
      ((evWhisperOutF h).tail == dagBytes (sendWmacId j)) &&
      (sendInFast (h + 1) == sendPtBytes j) &&
      ((sendCoinsFast (h + 1)).take 32 == dagBytes (sendC32Id j)) &&
      ((sendCoinsFast (h + 1)).take 64 == dagBytes (sendC64Id j))) = true := by
  decide +kernel

theorem ev_whisperSend_facts {h : Nat} (hh : h < 10) :
    let k := 4 + 2 * h
    let j := 2 + h
    (∃ p, (ev k).cmd = .send p) ∧
    (ev k).exit = some (0, evWhisperOutF h) ∧
    runWrapped (ev k) = false ∧
    (evWhisperOutF h).tail = dagBytes (sendWmacId j) ∧
    (ev k).input = sendPtBytes j ∧
    (ev k).coins.take 32 = dagBytes (sendC32Id j) ∧
    (ev k).coins.take 64 = dagBytes (sendC64Id j) ∧
    ∀ ids, nextBundleIds ids (ev k) = ids := by
  have hall := List.all_eq_true.mp ev_whisper_all_fast_ok h (List.mem_range.mpr hh)
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hall
  obtain ⟨⟨⟨⟨hw, htl⟩, hin⟩, hc32⟩, hc64⟩ := hall
  have hcase : (∃ p, (ev (4 + 2 * h)).cmd = .send p) ∧
      (ev (4 + 2 * h)).exit = some (0, evWhisperOutF h) ∧
      (ev (4 + 2 * h)).input = sendInFast (h + 1) ∧
      (ev (4 + 2 * h)).coins = sendCoinsFast (h + 1) := by
    match h, hh with
    | 0, _ => exact ⟨⟨_, rfl⟩, by prove_exit_fast 4, by prove_hex_fast (ev 4).input, by prove_hex_fast (ev 4).coins⟩
    | 1, _ => exact ⟨⟨_, rfl⟩, by prove_exit_fast 6, by prove_hex_fast (ev 6).input, by prove_hex_fast (ev 6).coins⟩
    | 2, _ => exact ⟨⟨_, rfl⟩, by prove_exit_fast 8, by prove_hex_fast (ev 8).input, by prove_hex_fast (ev 8).coins⟩
    | 3, _ => exact ⟨⟨_, rfl⟩, by prove_exit_fast 10, by prove_hex_fast (ev 10).input, by prove_hex_fast (ev 10).coins⟩
    | 4, _ => exact ⟨⟨_, rfl⟩, by prove_exit_fast 12, by prove_hex_fast (ev 12).input, by prove_hex_fast (ev 12).coins⟩
    | 5, _ => exact ⟨⟨_, rfl⟩, by prove_exit_fast 14, by prove_hex_fast (ev 14).input, by prove_hex_fast (ev 14).coins⟩
    | 6, _ => exact ⟨⟨_, rfl⟩, by prove_exit_fast 16, by prove_hex_fast (ev 16).input, by prove_hex_fast (ev 16).coins⟩
    | 7, _ => exact ⟨⟨_, rfl⟩, by prove_exit_fast 18, by prove_hex_fast (ev 18).input, by prove_hex_fast (ev 18).coins⟩
    | 8, _ => exact ⟨⟨_, rfl⟩, by prove_exit_fast 20, by prove_hex_fast (ev 20).input, by prove_hex_fast (ev 20).coins⟩
    | 9, _ => exact ⟨⟨_, rfl⟩, by prove_exit_fast 22, by prove_hex_fast (ev 22).input, by prove_hex_fast (ev 22).coins⟩
  obtain ⟨hp, hexit, hinE, hcoE⟩ := hcase
  refine ⟨hp, hexit, ?_, htl, by rw [hinE]; exact hin, by rw [hcoE]; exact hc32,
    by rw [hcoE]; exact hc64, ?_⟩
  · obtain ⟨p, hpc⟩ := hp; unfold runWrapped; rw [hpc, hexit]; exact hw
  · intro ids; obtain ⟨p, hpc⟩ := hp; unfold nextBundleIds; rw [hpc]

private theorem ev_recv_all_fast_ok :
    (List.range 11).all (fun m => (recvCoinsFast m).take 32 == dagBytes (recvSkId m)) = true := by
  decide +kernel

theorem ev_recv_facts {m : Nat} (hm : m < 11) :
    let k := 3 + 2 * m
    (∃ p, (ev k).cmd = .recv p) ∧
    (ev k).coins.take 32 = dagBytes (recvSkId m) ∧
    ∀ ids, nextBundleIds ids (ev k) = ids := by
  have hc := beq_iff_eq.mp (List.all_eq_true.mp ev_recv_all_fast_ok m (List.mem_range.mpr hm))
  have hcase : (∃ p, (ev (3 + 2 * m)).cmd = .recv p) ∧ (ev (3 + 2 * m)).coins = recvCoinsFast m := by
    match m, hm with
    | 0, _ => exact ⟨⟨_, rfl⟩, by prove_hex_fast (ev 3).coins⟩
    | 1, _ => exact ⟨⟨_, rfl⟩, by prove_hex_fast (ev 5).coins⟩
    | 2, _ => exact ⟨⟨_, rfl⟩, by prove_hex_fast (ev 7).coins⟩
    | 3, _ => exact ⟨⟨_, rfl⟩, by prove_hex_fast (ev 9).coins⟩
    | 4, _ => exact ⟨⟨_, rfl⟩, by prove_hex_fast (ev 11).coins⟩
    | 5, _ => exact ⟨⟨_, rfl⟩, by prove_hex_fast (ev 13).coins⟩
    | 6, _ => exact ⟨⟨_, rfl⟩, by prove_hex_fast (ev 15).coins⟩
    | 7, _ => exact ⟨⟨_, rfl⟩, by prove_hex_fast (ev 17).coins⟩
    | 8, _ => exact ⟨⟨_, rfl⟩, by prove_hex_fast (ev 19).coins⟩
    | 9, _ => exact ⟨⟨_, rfl⟩, by prove_hex_fast (ev 21).coins⟩
    | 10, _ => exact ⟨⟨_, rfl⟩, by prove_hex_fast (ev 23).coins⟩
  obtain ⟨hp, hcoE⟩ := hcase
  refine ⟨hp, by rw [hcoE]; exact hc, ?_⟩
  intro ids; obtain ⟨p, hpc⟩ := hp; unfold nextBundleIds; rw [hpc]

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoPinsEv
