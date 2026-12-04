/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.SpecLemmas.ModelProofDefs
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Actions.PersistentGlobalState
public import Symbolic.Specifications.Refinement.ModelTraces
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil

/-!
# Composed Setup-Trace Stepping

Defines the intermediate setup traces `setupTr1`..`setupTr5` for `Composed.Refinement.setupTrace`
and characterizes `setupTrace` when `r.alice = r.bob`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.CliPure

open DY DY.Comparse
open DY.Libsignal

private def Runs {α : Type} [DY.ExecTraceTypes] (x : DY.Traceful α) (tr : DY.ExecTrace) (a : α)
    (tr' : DY.ExecTrace) : Prop :=
  (x.run tr).1 = some a ∧ (x.run tr).2.val = tr'

private def Fails {α : Type} [DY.ExecTraceTypes] (x : DY.Traceful α) (tr tr' : DY.ExecTrace) :
    Prop :=
  (x.run tr).1 = none ∧ (x.run tr).2.val = tr'

private theorem Runs.bind {α β : Type} [DY.ExecTraceTypes] {x : DY.Traceful α}
    {f : α → DY.Traceful β} {tr tr1 tr2 : DY.ExecTrace} {a : α} {b : β}
    (h1 : Runs x tr a tr1) (h2 : Runs (f a) tr1 b tr2) :
    Runs (x >>= f) tr b tr2 := by
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  rcases hx : x.run tr with ⟨o, t, ht⟩
  rw [hx] at h1a h1b; cases h1a; cases h1b
  rcases hf : (f a).run t with ⟨o', t', ht'⟩
  rw [hf] at h2a h2b; cases h2a; cases h2b
  refine ⟨?_, ?_⟩ <;> rw [DY.Traceful.run_bind, hx] <;> dsimp only <;> rw [hf]

private theorem Fails.bind_left {α β : Type} [DY.ExecTraceTypes] {x : DY.Traceful α}
    (f : α → DY.Traceful β) {tr tr1 : DY.ExecTrace} (h1 : Fails x tr tr1) :
    Fails (x >>= f) tr tr1 := by
  obtain ⟨h1a, h1b⟩ := h1
  rcases hx : x.run tr with ⟨o, t, ht⟩
  rw [hx] at h1a h1b; cases h1a; cases h1b
  refine ⟨?_, ?_⟩ <;> rw [DY.Traceful.run_bind, hx]

private theorem Fails.bind_right {α β : Type} [DY.ExecTraceTypes] {x : DY.Traceful α}
    {f : α → DY.Traceful β} {tr tr1 tr2 : DY.ExecTrace} {a : α}
    (h1 : Runs x tr a tr1) (h2 : Fails (f a) tr1 tr2) :
    Fails (x >>= f) tr tr2 := by
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  rcases hx : x.run tr with ⟨o, t, ht⟩
  rw [hx] at h1a h1b; cases h1a; cases h1b
  rcases hf : (f a).run t with ⟨o', t', ht'⟩
  rw [hf] at h2a h2b; cases h2a; cases h2b
  refine ⟨?_, ?_⟩ <;> rw [DY.Traceful.run_bind, hx] <;> dsimp only <;> rw [hf]

section SetupStepping

open scoped DY.Libsignal.Composed
attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecTrace
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instBytesFunctor_symbolic
  DY.Libsignal.Composed.instExecTraceTypes_symbolic

attribute [local irreducible] Bind.bind

 abbrev EvE (ev : DY.Libsignal.PQXDH.PQXDHEvent) :
    DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent :=
  DY.ProtocolEvent.ExecEntryT.mk ev

 abbrev NetE (b : DY.Bytes) : DY.Network.ExecEntryT :=
  DY.Network.ExecEntryT.mk b

 abbrev StE (me : DY.Participant) (st : DY.Libsignal.PQXDH.PQXDHState) :=
  DY.PersistentGlobalState.State.ExecEntryT.mk
    ({ participant := me, state := st } :
      DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState)

 abbrev RndE (n : Nat) : DY.Random.ExecEntryT :=
  DY.Random.ExecEntryT.mk n

private theorem Runs.requireTracePredicate {p : DY.ExecTrace → Bool} {tr : DY.ExecTrace} (h : p tr = true) :
    Runs (DY.Libsignal.PQXDH.guardTrace p) tr () tr := by
  unfold Runs DY.Libsignal.PQXDH.guardTrace
  simp only [DY.Traceful.run_mk, h, ↓reduceIte]
  exact ⟨trivial, trivial⟩

private theorem Fails.requireTracePredicate {p : DY.ExecTrace → Bool} {tr : DY.ExecTrace} (h : p tr = false) :
    Fails (DY.Libsignal.PQXDH.guardTrace p) tr tr := by
  unfold Fails DY.Libsignal.PQXDH.guardTrace
  simp only [DY.Traceful.run_mk, h]
  exact ⟨rfl, trivial⟩

open DY.Libsignal.Composed.Refinement (randTerm)

@[expose] def setupTr1 (a : DY.Participant) : DY.ExecTrace :=
  ((((Trace.nil.append (RndE 32)).append
    (EvE (.IdentityRegistered a (DY.DiffieHellman.dhPk (randTerm 0 32))
      (DY.Signature.vk (randTerm 0 32)) true))).append
    (NetE (DY.DiffieHellman.dhPk (randTerm 0 32)))).append
    (NetE (DY.Signature.vk (randTerm 0 32)))).append
    (StE a { kind := .identity, sk := randTerm 0 32 })

def setupTr2 (a b : DY.Participant) : DY.ExecTrace :=
  (((((setupTr1 a).append (RndE 32)).append
    (EvE (.IdentityRegistered b (DY.DiffieHellman.dhPk (randTerm 5 32))
      (DY.Signature.vk (randTerm 5 32)) true))).append
    (NetE (DY.DiffieHellman.dhPk (randTerm 5 32)))).append
    (NetE (DY.Signature.vk (randTerm 5 32)))).append
    (StE b { kind := .identity, sk := randTerm 5 32 })

def setupTr3 (a b : DY.Participant) : DY.ExecTrace :=
  ((((((setupTr2 a b).append (RndE 32)).append (RndE 64)).append
    (EvE (.SignedPrekeyPublished b (DY.DiffieHellman.dhPk (randTerm 10 32))))).append
    (StE b { kind := .signedPrekey, sk := randTerm 10 32 })).append
    (NetE (DY.DiffieHellman.dhPk (randTerm 10 32)))).append
    (NetE (DY.Signature.sign (randTerm 5 32) (randTerm 11 64)
      (DY.Libsignal.PQXDH.encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32)))))

def setupTr4 (a b : DY.Participant) : DY.ExecTrace :=
  ((((((setupTr3 a b).append (RndE 64)).append (RndE 64)).append
    (EvE (.PQPrekeyPublished b (DY.PQKem.kemPk (randTerm 16 64))))).append
    (StE b { kind := .pqPrekey, sk := randTerm 16 64 })).append
    (NetE (DY.PQKem.kemPk (randTerm 16 64)))).append
    (NetE (DY.Signature.sign (randTerm 5 32) (randTerm 17 64)
      (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk (randTerm 16 64)))))

def setupTr5 (a b : DY.Participant) : DY.ExecTrace :=
  ((((setupTr4 a b).append (RndE 32)).append
    (EvE (.OneTimePrekeyPublished b (DY.DiffieHellman.dhPk (randTerm 22 32))))).append
    (StE b { kind := .oneTimePrekey, sk := randTerm 22 32 })).append
    (NetE (DY.DiffieHellman.dhPk (randTerm 22 32)))

private theorem runs_registerIdentity_a (a : DY.Participant) :
    Runs (DY.Libsignal.PQXDH.registerIdentity a) Trace.nil 4 (setupTr1 a) :=
  _root_.Symbolic.Swarm.CREF.TR.runs_registerIdentity_a a

private theorem not_isRegisteredB_setupTr1_self (a : DY.Participant) :
    (!DY.Libsignal.PQXDH.isRegisteredB (setupTr1 a) a) = false := by
  unfold DY.Libsignal.PQXDH.isRegisteredB setupTr1; rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?]
  simp [List.range_succ, Trace.at?,
    DY.Trace.append_eq_1,
    DY.Trace.length_eq_1,
    DY.Trace.length_eq_2,
    DY.Trace.at_eq_2]
  intro _ h _ _
  exfalso
  revert h
  change (a == a) = false → False
  simp

private theorem fails_registerIdentity_self (a : DY.Participant) :
    Fails (DY.Libsignal.PQXDH.registerIdentity a) (setupTr1 a) (setupTr1 a) := by
  unfold DY.Libsignal.PQXDH.registerIdentity
  exact Fails.bind_left _ (Fails.requireTracePredicate (not_isRegisteredB_setupTr1_self a))

theorem setupTrace_eq_self (r : Composed.Refinement.ProtocolSetup)
    (hEq : r.alice = r.bob) :
    Composed.Refinement.setupTrace r = setupTr1 r.alice := by
  unfold Composed.Refinement.setupTrace
  have h : Fails (Composed.Refinement.setupAct r.alice r.bob r.withOpk) Trace.nil
      (setupTr1 r.alice) := by
    unfold Composed.Refinement.setupAct
    rw [← hEq]
    refine Fails.bind_right (runs_registerIdentity_a r.alice) ?_
    exact Fails.bind_left _ (fails_registerIdentity_self r.alice)
  exact h.2

end SetupStepping

end Symbolic.Swarm.CREF.CliPure
