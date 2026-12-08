/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunTrace
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunParse

/-!
# Whisper Half-Round Schedule Indexing Helpers

Defines the per-half-round party, state-handle, timestamp, identity-key, and secret-index tables
(`hrSender`, `hrReceiver`, `hrStHSend`, `hrStHRecv`, `hrTsSend`, `hrIkSend`, `hrIkRecv`, ...) and
their lookup lemmas against `cleanCallSteps` and `ev`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunPrefix

open scoped DY.Libsignal.Composed
open DY (Bytes Participant)
open DY.DiffieHellman (dhPk)
open DY.Libsignal.Composed.Refinement (Step)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (ikA ikB)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsI0 (evictedPubOfIdx)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDefs
  (whisperOrReplayIndices cleanCallSteps)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse
  (ev WhisperInputSpec ev7_whisper ev11_whisper ev15_whisper ev19_whisper ev23_whisper)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunParse
  (sendCallOf ev5_whisper ev9_whisper ev13_whisper ev17_whisper ev21_whisper)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunTraceBase
  (cleanSpqrIdxs ratchetKeyTimestamps)

attribute [local irreducible] Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse.ev

def hrSender (h : Nat) : Participant := if h % 2 = 0 then "bob" else "alice"
def hrReceiver (h : Nat) : Participant := if h % 2 = 0 then "alice" else "bob"
def hrSendInit (h : Nat) : Bool := decide (h % 2 = 1)
def hrRecvInit (h : Nat) : Bool := decide (h % 2 = 0)
def hrStHSend (h : Nat) : Nat := 54 + 14 * h
def hrStHRecv (h : Nat) : Nat := if h = 0 then 43 else 46 + 14 * h
def hrTsSend (h : Nat) : Nat := if h = 0 then 45 else 48 + 14 * h

def hrIkSend (h : Nat) : Bytes :=
  if h % 2 = 0 then DY.Libsignal.PQXDH.serializedIk (dhPk ikB)
  else DY.Libsignal.PQXDH.serializedIk (dhPk ikA)

def hrIkRecv (h : Nat) : Bytes :=
  if h % 2 = 0 then DY.Libsignal.PQXDH.serializedIk (dhPk ikA)
  else DY.Libsignal.PQXDH.serializedIk (dhPk ikB)

def hrSendSk (h : Nat) : Fin 16 := ⟨(5 + h) % 16, Nat.mod_lt _ (by decide)⟩
def hrRecvSk (h : Nat) : Fin 16 := ⟨(4 + h) % 16, Nat.mod_lt _ (by decide)⟩

theorem evictedPubOfIdx_len (idx : Fin 16) : (evictedPubOfIdx idx).length = 32 := by
  revert idx; decide

theorem hr_send_party_cmd {h : Nat} (hh : h < 10) :
    (ev (4 + 2 * h)).party = hrSender h ∧ ∃ peer, (ev (4 + 2 * h)).cmd = .send peer := by
  unfold ev; revert hh; match h with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => intro _; exact ⟨rfl, _, rfl⟩
  | n + 10 => intro h; omega

theorem hr_recv_party_cmd {h : Nat} (hh : h < 10) :
    (ev (5 + 2 * h)).party = hrReceiver h ∧ ∃ peer, (ev (5 + 2 * h)).cmd = .recv peer := by
  unfold ev; revert hh; match h with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => intro _; exact ⟨rfl, _, rfl⟩
  | n + 10 => intro h; omega

theorem hr_whisper_spec {h : Nat} (hh : h < 10) :
    WhisperInputSpec (ev (5 + 2 * h)) (hrSendSk h) := by
  revert hh; match h with
  | 0 => intro _; exact ev5_whisper
  | 1 => intro _; exact ev7_whisper
  | 2 => intro _; exact ev9_whisper
  | 3 => intro _; exact ev11_whisper
  | 4 => intro _; exact ev13_whisper
  | 5 => intro _; exact ev15_whisper
  | 6 => intro _; exact ev17_whisper
  | 7 => intro _; exact ev19_whisper
  | 8 => intro _; exact ev21_whisper
  | 9 => intro _; exact ev23_whisper
  | n + 10 => intro h; omega

theorem hr_swap_eqs {h : Nat} (hh : h < 10) :
    hrReceiver h = hrSender (h + 1) ∧
    hrSender h = hrReceiver (h + 1) ∧
    hrRecvInit h = hrSendInit (h + 1) ∧
    hrSendInit h = hrRecvInit (h + 1) ∧
    hrSendSk h = hrRecvSk (h + 1) ∧
    hrIkRecv h = hrIkSend (h + 1) ∧
    hrIkSend h = hrIkRecv (h + 1) := by
  revert hh; match h with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
    intro _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | n + 10 => intro h; omega

theorem hr_next_ts_mem {h : Nat} (hh : h < 10) :
    55 + 14 * h + 7 ∈ ratchetKeyTimestamps := by
  revert hh; match h with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => intro _; decide
  | n + 10 => intro h; omega

theorem hr_mem_whisper {h : Nat} (hh : h < 10) :
    5 + 2 * h ∈ whisperOrReplayIndices := by
  revert hh; match h with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => intro _; decide
  | n + 10 => intro h; omega

theorem ccs_get_send (cls : Nat → Nat) {h : Nat} (hh : h < 10) :
    (cleanCallSteps cls cleanSpqrIdxs)[4 + 2 * h]? =
      some (Step.messageEncrypt (hrSender h) (hrStHSend h) (cls (2 + h)) (55 + 14 * h + 2)) := by
  revert hh; match h with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => intro _; rfl
  | n + 10 => intro h; omega

theorem ccs_get_recv (cls : Nat → Nat) {h : Nat} (hh : h < 10) :
    (cleanCallSteps cls cleanSpqrIdxs)[5 + 2 * h]? =
      some (Step.messageDecrypt (hrReceiver h) (hrStHRecv h)
        (55 + 14 * h + 6) (55 + 14 * h + 2) 1) := by
  revert hh; match h with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => intro _; rfl
  | n + 10 => intro h; omega

theorem sendCallOf_whisper {h : Nat} (hh : h < 10) :
    sendCallOf (2 + h) = 4 + 2 * h := by
  revert hh; match h with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => intro _; rfl
  | n + 10 => intro h; omega

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunPrefix
