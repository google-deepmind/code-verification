/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import LibsignalBinary.Specifications.LibsignalE2E.State
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import Symbolic.Specifications.Concrete.MachineEvents
public import Symbolic.Proofs.LegacyFromInit.CliSetup
public import Symbolic.Proofs.SpecLemmas.CliPureBytes -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredStatement -- proof-setup: allow-public-import

/-!
# High-Level Shared Swarm Proof Helpers

Hoists frequently duplicated CLI/E2E-record lemmas across `Symbolic/Proofs/Swarm/` (E2E record
length bounds, `SignalMessage.tryFrom` serialization, and `CoinSplit`/`OutcomeFaithfulCli`/
`RngLengthsFaithfulCli` prefix lemmas). For `sym_zeta_simp` alone use `SharedTactics`; for
low-level `DY`/protobuf/list helpers use `SharedLowHelpers`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.SharedHelpers

open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (MachineEvent)
open _root_.DY.Libsignal.Composed.Refinement (ProtocolSetup OpaqueSymbolSemantics Ghost Move
  OutcomeFaithful)
open _root_.DY.Libsignal.Composed.Refinement.Cli (CoinSplit OutcomeFaithfulCli RngLengthsFaithfulCli)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoGames.LibsignalSession (SignalMessage ReceiverChain MessageKeyGenerator)
open CryptoGames.LibsignalSessionApi (Session)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)

/-! ## E2E Record Length Bounds and `SignalMessage.tryFrom` -/

theorem lenField_payload_le (tag : Nat) (b : HwBytes) :
    b.length ≤ (CryptoVerification.E2E.Record.lenField tag b).length := by
  unfold CryptoVerification.E2E.Record.lenField
  simp only [List.length_append]
  omega

theorem record_bytesField_payload_le (tag : Nat) (b : HwBytes) :
    b.length ≤ (CryptoVerification.E2E.Record.bytesField tag b).length := by
  unfold CryptoVerification.E2E.Record.bytesField
  split_ifs with hb
  · simp [hb]
  · exact lenField_payload_le tag b

theorem flatten_map_lenField_ge {α : Type} (tag : Nat) (f : α → HwBytes)
    (l : List α) (x : α) (hx : x ∈ l) :
    (f x).length ≤ (l.map fun c => CryptoVerification.E2E.Record.lenField tag (f c)).flatten.length := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append]
    rcases List.mem_cons.mp hx with rfl | hmem
    · have := lenField_payload_le tag (f x); omega
    · have := ih hmem; omega

theorem encReceiverChain_le_encSession (s : Session HwBytes)
    (rc : ReceiverChain) (hrc : rc ∈ s.state.receiverChains) :
    (CryptoVerification.E2E.Record.encReceiverChain rc).length ≤
      (CryptoVerification.E2E.Record.encSession s).length := by
  have h1 := flatten_map_lenField_ge 7 CryptoVerification.E2E.Record.encReceiverChain
    s.state.receiverChains rc hrc
  unfold CryptoVerification.E2E.Record.encSession; simp only [List.length_append]; omega

theorem seed_le_encReceiverChain (rc : ReceiverChain)
    (mk : MessageKeyGenerator) (hmk : mk ∈ rc.messageKeys) :
    mk.seed.length ≤ (CryptoVerification.E2E.Record.encReceiverChain rc).length := by
  have h1 := flatten_map_lenField_ge 4 CryptoVerification.E2E.Record.encMessageKey
    rc.messageKeys mk hmk
  have h2 := record_bytesField_payload_le 5 mk.seed
  have h3 : (CryptoVerification.E2E.Record.bytesField 5 mk.seed).length ≤
      (CryptoVerification.E2E.Record.encMessageKey mk).length := by
    unfold CryptoVerification.E2E.Record.encMessageKey; simp only [List.length_append]; omega
  unfold CryptoVerification.E2E.Record.encReceiverChain; simp only [List.length_append]; omega

theorem encSession_le_encodeRecord (s : Session HwBytes) :
    (CryptoVerification.E2E.Record.encSession s).length ≤
      (CryptoVerification.E2E.Record.encodeRecord ⟨some s⟩).length := by
  unfold CryptoVerification.E2E.Record.encodeRecord CryptoVerification.E2E.Record.msgField
    CryptoVerification.E2E.Record.lenField
  simp only [Option.map_some, List.length_append]; omega

theorem tryFrom_serialized_eq {body : HwBytes} {m : SignalMessage}
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m) : m.serialized = body := by
  simp only [SignalMessage.tryFrom, bind, Except.bind, Pure.pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at htry
  split at htry; · cases htry
  split at htry; · cases htry
  split at htry; · cases htry
  split at htry <;> try cases htry
  split at htry <;> try cases htry
  split at htry <;> try cases htry
  split at htry <;> try cases htry
  split at htry <;> try cases htry
  rfl

/-! ## CLI `CoinSplit` and Prefix Helpers -/

theorem coinSplit_append_inv {σ₁ σ₂ τ : List MachineEvent}
    (hcs : CoinSplit (σ₁ ++ σ₂) τ) :
    ∃ τ₁ τ₂, τ = τ₁ ++ τ₂ ∧ CoinSplit σ₁ τ₁ ∧ CoinSplit σ₂ τ₂ := by
  induction σ₁ generalizing τ with
  | nil => exact ⟨[], τ, rfl, .nil, hcs⟩
  | cons x xs ih =>
    cases hcs with
    | keep hnx hcs_xs =>
      obtain ⟨τ₁, τ₂, rfl, h₁, h₂⟩ := ih hcs_xs
      exact ⟨x :: τ₁, τ₂, rfl, .keep hnx h₁, h₂⟩
    | split hne hpref hcs_xs =>
      obtain ⟨τ₁, τ₂, rfl, h₁, h₂⟩ := ih hcs_xs
      exact ⟨_, τ₂, (List.append_assoc _ _ _).symm, .split hne hpref h₁, h₂⟩

theorem outcomeFaithfulCli_prefix {r : ProtocolSetup} {ok : Nat → Bool} {ms₁ ms₂ : List Move}
    (h : OutcomeFaithfulCli r ok (ms₁ ++ ms₂))
    (hof₁ : OutcomeFaithful r ok ms₁) :
    OutcomeFaithfulCli r ok ms₁ := by
  refine ⟨hof₁, fun i m hi => ?_⟩
  have hi_lt : i < ms₁.length := (List.getElem?_eq_some_iff.mp hi).1
  have hi_app : (ms₁ ++ ms₂)[i]? = some m := by
    rw [List.getElem?_append_left hi_lt]; exact hi
  have htake : (ms₁ ++ ms₂).take i = ms₁.take i :=
    List.take_append_of_le_length (Nat.le_of_lt hi_lt)
  have hstep := h.2 i m hi_app
  rwa [htake] at hstep

theorem rngLengthsFaithfulCli_prefix {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms₁ ms₂ : List Move}
    (h : RngLengthsFaithfulCli interp r S g (ms₁ ++ ms₂)) :
    RngLengthsFaithfulCli interp r S g ms₁ := by
  intro i m hi
  have hi_lt : i < ms₁.length := (List.getElem?_eq_some_iff.mp hi).1
  have hi_app : (ms₁ ++ ms₂)[i]? = some m := by
    rw [List.getElem?_append_left hi_lt]; exact hi
  have htake : (ms₁ ++ ms₂).take i = ms₁.take i :=
    List.take_append_of_le_length (Nat.le_of_lt hi_lt)
  have hstep := h i m hi_app
  rwa [htake] at hstep

end Symbolic.Proofs.Swarm.SharedHelpers
