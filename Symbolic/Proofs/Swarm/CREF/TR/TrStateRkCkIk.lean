/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.SpecLemmas.ModelProofDefs
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredModelTraces -- proof-setup: allow-public-import
import DY.ALaCarte.Basic
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
public import Symbolic.Proofs.LegacyFromInit.TraceExplanation
import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
import Symbolic.Proofs.DyWP.MoveEntryWP
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.OpkSent
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# Identity-Key Provenance and 32-Byte Key Lengths on Stored States

Defines `TrStateRkCkIk` and proves `trStateRkCkIk_of_getLocalState`: on any `ModelRun r₀ ms`, every
stored `TRState` has `myIk` and `peerIk` equal to one of the two setup identity public keys and has
32-byte concretized root and receiver-chain keys.
-/

public section

cref_hide_foreign_instances

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.TR

cref_open

open DY DY.Comparse DY.Libsignal
open DY.DiffieHellman
open DY.Libsignal.TripleRatchet
open DY.Libsignal.TripleRatchet
  (SessionInfo DRState KeyComponent KeyDir RecvChain findRecvChain setRecvChain
   recvChainFor consumeMessageKey chainKeyAt kdfCk kdfRk createChain x25519LowOrder messageVersion)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Proofs.DyWP.MoveEntryWP (EntrySpec TracefulAt MoveHooks)
open Symbolic.Swarm.COMPOSED.CompTrace (run_bind_fst run_bind_snd)

namespace RecvDecStep

/-! ## Key-Length and Identity-Key Trace Predicates -/

def IsKey32 (u : DY.Bytes) : Prop :=
  ∀ (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost),
    (gamma interpretation S g u).length = 32

private theorem isKey32_pqxdhKdf_rk (ikm : DY.Bytes) :
    IsKey32 (DY.Libsignal.PQXDH.pqxdhKdf ikm).rk := fun interpretation S g => by
  rw [(gamma_pqxdhKdf interpretation S g ikm).1]
  exact CryptoVerification.LibsignalSpqrV1.length_hmacWith _ _ _

private theorem isKey32_pqxdhKdf_ck (ikm : DY.Bytes) :
    IsKey32 (DY.Libsignal.PQXDH.pqxdhKdf ikm).ck := fun interpretation S g => by
  rw [(gamma_pqxdhKdf interpretation S g ikm).2.1]
  exact CryptoVerification.LibsignalSpqrV1.length_hmacWith _ _ _

private theorem isKey32_createChain_fst (rk pk sk : DY.Bytes) :
    IsKey32 (createChain rk pk sk).1 := fun interpretation S g => by
  change (gamma interpretation S g (hkdfBlock1 (hmac rk (DY.Libsignal.PQXDH.agree pk sk))
    (lit "WhisperRatchet"))).length = 32
  rw [gamma_hkdfBlock1]
  exact CryptoVerification.LibsignalSpqrV1.length_hmacWith _ _ _

private theorem isKey32_createChain_snd (rk pk sk : DY.Bytes) :
    IsKey32 (createChain rk pk sk).2 := fun interpretation S g => by
  change (gamma interpretation S g (hkdfBlock2 (hmac rk (DY.Libsignal.PQXDH.agree pk sk))
    (lit "WhisperRatchet"))).length = 32
  rw [gamma_hkdfBlock2]
  exact CryptoVerification.LibsignalSpqrV1.length_hmacWith _ _ _

private theorem isKey32_kdfCk_fst (ck : DY.Bytes) : IsKey32 (kdfCk ck).1 := fun interpretation S g => by
  rw [gamma_kdfCk_fst]
  exact CryptoVerification.LibsignalSpqrV1.length_hmacWith _ _ _

private theorem isKey32_chainKeyAt {ck : DY.Bytes} (h : IsKey32 ck) : ∀ n : Nat, IsKey32 (chainKeyAt ck n)
  | 0 => h
  | n + 1 => isKey32_chainKeyAt (isKey32_kdfCk_fst ck) n

private theorem isKey32_consumeMessageKey {c c' : RecvChain} {ctr : UInt32} {seed : DY.Bytes}
    (hcm : consumeMessageKey c ctr = some (seed, c')) :
    IsKey32 c'.chainKey := by
  unfold consumeMessageKey at hcm
  split at hcm; · cases hcm
  split at hcm; · cases hcm
  split at hcm; · cases hcm
  cases hcm; exact isKey32_kdfCk_fst _

private theorem isKey32_setRecvChain {recv : List RecvChain} {c' : RecvChain}
    (hr : ∀ c ∈ recv, IsKey32 c.chainKey) (hc' : IsKey32 c'.chainKey) :
    ∀ c ∈ setRecvChain recv c', IsKey32 c.chainKey := by
  intro c hc; unfold setRecvChain at hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  by_cases h : (x.ratchetKey == c'.ratchetKey) = true
  · simp [h]; exact hc'
  · simp [h]; exact hr x hx

def IkPkIsInit (pk : DY.Bytes) : Prop := pk = dhPk (randTerm 0 32) ∨ pk = dhPk (randTerm 5 32)

def TrStateIkInit (st : TRState) : Prop :=
  (st.myIk = DY.Libsignal.PQXDH.serializedIk (dhPk (randTerm 0 32)) ∨
   st.myIk = DY.Libsignal.PQXDH.serializedIk (dhPk (randTerm 5 32))) ∧
  (st.peerIk = DY.Libsignal.PQXDH.serializedIk (dhPk (randTerm 0 32)) ∨
   st.peerIk = DY.Libsignal.PQXDH.serializedIk (dhPk (randTerm 5 32))) ∧
  IsKey32 st.rk ∧
  (∀ c ∈ st.recv, IsKey32 c.chainKey)

def PQStateIkInit (st : DY.Libsignal.PQXDH.PQXDHState) : Prop := st.kind = .identity → IkPkIsInit (dhPk st.sk)

def PQEventIkInit (ev : DY.Libsignal.PQXDH.PQXDHEvent) : Prop :=
  ∀ (p : Participant) (ikPk vkPk : DY.Bytes) (honest : Bool),
    ev = .IdentityRegistered p ikPk vkPk honest → IkPkIsInit ikPk

private def ikiSpec : EntrySpec where
  Bound _ := True
  PTR _ _ _ st := TrStateIkInit st
  PPQ _ _ _ st := PQStateIkInit st
  PEv _ _ ev := PQEventIkInit ev
  bound_le _ h := h
  ptr_mono {_ _} _ {_ _ _} h := h
  ppq_mono {_ _} _ {_ _ _} h := h
  pev_mono {_ _} _ {_ _} h := h

def TraceIkInit (tr : ExecTrace) : Prop := ikiSpec.TraceOk tr

private theorem ik_ser_or {pk : DY.Bytes} (h : IkPkIsInit pk) :
    DY.Libsignal.PQXDH.serializedIk pk = DY.Libsignal.PQXDH.serializedIk (dhPk (randTerm 0 32)) ∨
    DY.Libsignal.PQXDH.serializedIk pk = DY.Libsignal.PQXDH.serializedIk (dhPk (randTerm 5 32)) :=
  h.imp (congrArg DY.Libsignal.PQXDH.serializedIk) (congrArg DY.Libsignal.PQXDH.serializedIk)

private theorem ikiHooks : MoveHooks ikiSpec :=
  { nonReg := fun _ _ hne _ p ik vk h heq => (hne p ik vk h heq).elim
    aliceStart := fun _ a b idStateIdx regIdxB bh =>
      TracefulAt.aliceStart_of (fun _ _ hne _ p ik vk h heq => (hne p ik vk h heq).elim) a b idStateIdx regIdxB bh
        fun _ _ _ o _ _ _ hppq _ hpev _ _ _ hikA _ hag _ _ _ _ _ => by
          have hck : IsKey32 o.keys.ck := by
            unfold DY.Libsignal.PQXDH.aliceAgreement at hag
            simp only [Prod.mk.injEq] at hag
            rw [← hag.2]; exact isKey32_pqxdhKdf_ck _
          refine ⟨ik_ser_or (hikA ▸ hppq rfl), ik_ser_or (hpev _ _ _ _ rfl),
            isKey32_createChain_fst _ _ _, fun c hc => ?_⟩
          simp only [initAliceState, List.mem_singleton] at hc; subst hc; exact hck
    bobStart := fun _ b a kh regIdxA mh pqIdx spqrMsgIdx =>
      TracefulAt.bobStart_of (fun _ _ hne _ p ik vk h heq => (hne p ik vk h heq).elim)
        b a kh regIdxA mh pqIdx spqrMsgIdx
        fun _ _ _ _ _ _ _ _ c _ _ _ _ _ _ _ hppq_ik _ _ _ _ _ _ hpev _ _ _ hikB _ _ _ _ hhalf hcm _ _ _ _ _ => by
          have hcc : IsKey32 c.chainKey := by
            unfold recvHalfStep at hhalf; split at hhalf; · cases hhalf
            cases hhalf; exact isKey32_createChain_snd _ _ _
          refine ⟨ik_ser_or (hikB ▸ hppq_ik rfl), ik_ser_or (hpev _ _ _ _ rfl),
            isKey32_createChain_fst _ _ _, isKey32_setRecvChain (fun x hx => ?_) (isKey32_consumeMessageKey hcm)⟩
          have hx' := List.mem_of_mem_drop hx; simp at hx'; subst hx'; exact hcc
    encrypt := fun _ _ _ _ _ _ _ hst _ _ => hst
    noRatchet := fun _ _ _ _ _ _ _ _ _ _ _ _ _ hst _ _ _ hcm _ _ =>
      ⟨hst.1, hst.2.1, hst.2.2.1, isKey32_setRecvChain hst.2.2.2 (isKey32_consumeMessageKey hcm)⟩
    ratchet := fun _ _ _ _ _ _ _ c _ _ _ _ _ _ hst _ _ _ hhalf hcm _ _ => by
      have hcc : IsKey32 c.chainKey := by
        unfold recvHalfStep at hhalf; split at hhalf; · cases hhalf
        cases hhalf; exact isKey32_createChain_snd _ _ _
      refine ⟨hst.1, hst.2.1, isKey32_createChain_fst _ _ _, isKey32_setRecvChain (fun x hx => ?_)
        (isKey32_consumeMessageKey hcm)⟩
      have hx' := List.mem_of_mem_drop hx
      rcases List.mem_append.mp hx' with h1 | h2
      · exact hst.2.2.2 x h1
      · simp at h2; subst h2; exact hcc
    decryptSkipped := fun _ _ _ _ _ _ _ _ _ _ hst _ _ _ => hst }

private theorem traceIkInit_registerIdentity_at {tr : ExecTrace} (p : Participant)
    (htr : TraceIkInit tr) (hlen : tr.length = 0 ∨ tr.length = 5) :
    TraceIkInit ((DY.Libsignal.PQXDH.registerIdentity p).run tr).2.val :=
  (TracefulAt.registerIdentity_of (S := ikiSpec) p (fun _ _ _ _ _ _ _ h => by
      injection h with _ hik; subst hik
      exact hlen.imp (congrArg fun k => dhPk (randTerm k 32)) (congrArg fun k => dhPk (randTerm k 32)))
    (fun _ _ _ _ => hlen.imp (congrArg fun k => dhPk (randTerm k 32)) (congrArg fun k => dhPk (randTerm k 32)))
    htr trivial).1

private theorem traceIkInit_setupTrace (r₀ : ProtocolSetup) (hNe : r₀.alice ≠ r₀.bob) :
    TraceIkInit (setupTrace r₀) := by
  have htr1 : TraceIkInit (setupTr1 r₀.alice) := by
    have h := traceIkInit_registerIdentity_at r₀.alice (EntrySpec.TraceOk.nil ikiSpec) (Or.inl DY.Trace.length_eq_1)
    rwa [(runs_registerIdentity_a r₀.alice).2] at h
  have htr2 : TraceIkInit (setupTr2 r₀.alice r₀.bob) := by
    have h := traceIkInit_registerIdentity_at r₀.bob htr1
      (Or.inr (by simp [setupTr1, DY.Trace.append_eq_1, DY.Trace.length_eq_2, DY.Trace.length_eq_1]))
    rwa [(runs_registerIdentity_b hNe).2] at h
  have htr3 : TraceIkInit (setupTr3 r₀.alice r₀.bob) := by
    have h := (TracefulAt.genSignedPrekey_of (S := ikiSpec) r₀.bob 9
      (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) htr2 trivial).1
    rwa [(runs_genSignedPrekey r₀.alice r₀.bob).2] at h
  have htr4 : TraceIkInit (setupTr4 r₀.alice r₀.bob) := by
    have h := (TracefulAt.genPQPrekey_of (S := ikiSpec) r₀.bob 9
      (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) htr3 trivial).1
    rwa [(runs_genPQPrekey r₀.alice r₀.bob).2] at h
  have htr5 : TraceIkInit (setupTr5 r₀.alice r₀.bob) := by
    have h := (TracefulAt.genOneTimePrekey_of (S := ikiSpec) r₀.bob
      (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) htr4 trivial).1
    rwa [(runs_genOneTimePrekey r₀.alice r₀.bob).2] at h
  rw [setupTrace_eq r₀ hNe]; cases r₀.withOpk <;> assumption

private theorem alice_ne_bob_of_modelRun {r₀ : ProtocolSetup} {ms : List Move} (hrun : ModelRun r₀ ms) :
    r₀.alice ≠ r₀.bob := by
  intro hEq
  have hlen := hrun.1
  have hregB : (!DY.Libsignal.PQXDH.isRegisteredB (setupTr1 r₀.alice) r₀.alice) = false := by
    have hbeq : (r₀.alice == r₀.alice) = true := beq_self_eq_true _
    have hlen1 : (setupTr1 r₀.alice).length = 5 := by
      simp [setupTr1, DY.Trace.append_eq_1, DY.Trace.length_eq_2, DY.Trace.length_eq_1]
    have hrng : List.range 5 = [0, 1, 2, 3, 4] := rfl
    unfold DY.Libsignal.PQXDH.isRegisteredB
    rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?, hlen1, hrng]
    simp only [List.any_cons, List.any_nil, Bool.or_false, setupTr1_at?_ev_0, setupTr1_at?_ev_1, setupTr1_at?_ev_2,
      setupTr1_at?_ev_3, setupTr1_at?_ev_4, hbeq]; rfl
  have hreg1 : ((DY.Libsignal.PQXDH.registerIdentity r₀.alice).run (setupTr1 r₀.alice)).1 = none := by
    unfold DY.Libsignal.PQXDH.registerIdentity DY.Libsignal.PQXDH.guardTrace
    rw [run_bind_fst]; simp only [Traceful.run_mk, hregB, Bool.false_eq_true, ↓reduceIte]
  have hreg2 : ((DY.Libsignal.PQXDH.registerIdentity r₀.alice).run (setupTr1 r₀.alice)).2.val =
      setupTr1 r₀.alice := by
    unfold DY.Libsignal.PQXDH.registerIdentity DY.Libsignal.PQXDH.guardTrace
    rw [run_bind_snd]; simp only [Traceful.run_mk, hregB, Bool.false_eq_true, ↓reduceIte]
  have htr : setupTrace r₀ = setupTr1 r₀.alice := by
    unfold setupTrace setupAct
    rw [← hEq, run_bind_snd, (runs_registerIdentity_a r₀.alice).1, (runs_registerIdentity_a r₀.alice).2]
    dsimp only; rw [run_bind_snd, hreg1, hreg2]
  have hrnd : setupRandoms r₀ = [randTerm 0 32] := by
    unfold setupRandoms; rw [htr, newRandoms_setupTr1]; rfl
  rw [hrnd] at hlen; rcases h : r₀.withOpk <;> simp [h] at hlen

/-! ## Stored-State Theorem -/

/-- Identity-key provenance and 32-byte root/receiver-chain key lengths for a stored `TRState`. -/
structure TrStateRkCkIk (r₀ : ProtocolSetup) (st : TRState) : Prop where
  myIk : st.myIk = DY.Libsignal.PQXDH.serializedIk (setupPublic r₀ 0) ∨
    st.myIk = DY.Libsignal.PQXDH.serializedIk (setupPublic r₀ 2)
  peerIk : st.peerIk = DY.Libsignal.PQXDH.serializedIk (setupPublic r₀ 0) ∨
    st.peerIk = DY.Libsignal.PQXDH.serializedIk (setupPublic r₀ 2)
  rk_len : ∀ (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost),
    ProtocolSetupWF r₀ → GhostAndSemMatchSetup interpretation r₀ S g → (gamma interpretation S g st.rk).length = 32
  recv_ck_len : ∀ (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost),
    ProtocolSetupWF r₀ → GhostAndSemMatchSetup interpretation r₀ S g → ∀ c ∈ st.recv, (gamma interpretation S g c.chainKey).length = 32

theorem trStateRkCkIk_of_getLocalState {r₀ : ProtocolSetup} {ms : List Move}
    {p : Participant} {stateIdx : Nat} {st : TRState} (hrun : ModelRun r₀ ms)
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run (runTraceMoves r₀ ms)).1 = some st) :
    TrStateRkCkIk r₀ st := by
  have hNe : r₀.alice ≠ r₀.bob := alice_ne_bob_of_modelRun hrun
  have htr_ik : TraceIkInit (runTraceMoves r₀ ms) := by
    rw [runTraceMoves, runMoves, setupMove_next_nil]
    exact ikiSpec.runMoves_nonSetup_of (fun _ _ hm h _ => ikiHooks.move_next_nonSetup hm h trivial)
      ms (setupTrace r₀) hrun.2.1 (traceIkInit_setupTrace r₀ hNe) trivial
  have hik : TrStateIkInit st := ((TracefulAt.getLocalState_tr (S := ikiSpec) p stateIdx htr_ik trivial).2 st hst).2.2
  have hpub0 : setupPublic r₀ 0 = dhPk (randTerm 0 32) := by
    rw [(setupPublic_eq r₀ hNe).1, (setupSecret_eq r₀ hNe).1]
  have hpub2 : setupPublic r₀ 2 = dhPk (randTerm 5 32) := by
    rw [(setupPublic_eq r₀ hNe).2.1, (setupSecret_eq r₀ hNe).2.1]
  exact ⟨by rw [hpub0, hpub2]; exact hik.1, by rw [hpub0, hpub2]; exact hik.2.1,
    fun interpretation S g _ _ => hik.2.2.1 interpretation S g,
    fun interpretation S g _ _ c hc => hik.2.2.2 c hc interpretation S g⟩

end RecvDecStep

end Symbolic.Swarm.CREF.TR
