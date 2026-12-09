/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSpine -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.RkHole -- proof-setup: allow-public-import
import DY.ALaCarte.Basic
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import Symbolic.Proofs.Swarm.CREF.Prelude
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
public import Symbolic.Proofs.Swarm.CREF.TR.G1.ShapeModKem -- proof-setup: allow-public-import

/-!
# Position-Indexed Honest Spine Core

Defines the position-indexed honest-spine invariant `SpStateRk` over the role- and parity-indexed
hole predicates of `RkHole`, together with positional PQXDH draw-role tags (`IkAt`, `SpkAt`,
`OpkAt`, `EkAt`), `TraceOkR`, and Double Ratchet / positional-tag helper lemmas.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1.Spine

cref_open
open DY.DiffieHellman
open DY.Libsignal.TripleRatchet (RecvChain findRecvChain setRecvChain recvChainFor
  consumeMessageKey kdfCk kdfRk createChain)
open DY.Libsignal.TripleRatchet
open DY.Libsignal.PQXDH (pqxdhIkm pqxdhKdf)
open Symbolic.Swarm.CREF.TR.G1.ShapeModKem (KemLeaf)
open Symbolic.Swarm.CREF.TR.G1.Ik (IkStEntry IkPQStEntry IkPQEvEntry)

/-! ## Positional role tags -/

/-- A PQXDH event is logged at position `j` of `T`. -/
@[expose] def PQEvAt (T : ExecTrace) (j : Nat) : Prop := ∃ e : IkPQEvEntry, (T.at? j : Option IkPQEvEntry) = some e

/-- Identity secret drawn at `t` (`registerIdentity`: the next entry is a PQXDH event). -/
@[expose] def IkAt (T : ExecTrace) (t : Nat) : Prop := PQEvAt T (t + 1)

/-- Signed-prekey secret drawn at `t` (`genSignedPrekey`: a nonce draw, then a PQXDH event). -/
@[expose] def SpkAt (T : ExecTrace) (t : Nat) : Prop := ¬ PQEvAt T (t + 1) ∧ PQEvAt T (t + 2)

/-- One-time-prekey secret drawn at `t` (`genOneTimePrekey`: the next entry is a PQXDH event). -/
@[expose] def OpkAt (T : ExecTrace) (t : Nat) : Prop := PQEvAt T (t + 1)

/-- Alice's base secret drawn at `t` (`aliceHandshake`/`aliceStart`: two more draws). -/
@[expose] def EkAt (T : ExecTrace) (t : Nat) : Prop := ¬ PQEvAt T (t + 1) ∧ ¬ PQEvAt T (t + 2)

theorem ikAt_spkAt_false (T : ExecTrace) : ∀ t, IkAt T t → SpkAt T t → False := fun _ hi hs => hs.1 hi

theorem ekAt_ikAt_false (T : ExecTrace) : ∀ t, EkAt T t → IkAt T t → False := fun _ he hi => he.1 hi

theorem ekAt_spkAt_false (T : ExecTrace) : ∀ t, EkAt T t → SpkAt T t → False := fun _ he hs => he.2 hs.2

theorem ekAt_opkAt_false (T : ExecTrace) : ∀ t, EkAt T t → OpkAt T t → False := fun _ he ho => he.1 ho

/-! ## Hole helpers -/

theorem rkHole_true_intro {rk pk' pk₀' : DY.Bytes} {t : Nat} (h : TopDhSecret rk pk₀' t) :
    RkHole true rk (dh pk' (randTerm t 32)) := ⟨pk', pk₀', t, rfl, h⟩

theorem rkHole_false_intro {rk pk' : DY.Bytes} {t₀ t₁ : Nat} (h : TopDhSecret rk pk' t₀)
    (hne : t₀ ≠ t₁) : RkHole false rk (dh pk' (randTerm t₁ 32)) := ⟨pk', t₀, t₁, rfl, h, hne⟩

theorem topDhSecret_kdfRk {r₀ pk' : DY.Bytes} {t : Nat} :
    TopDhSecret (kdfRk r₀ (dh pk' (randTerm t 32))).1 pk' t := Or.inl ⟨r₀, rfl⟩

theorem topDhSecret_pqxdh {pk' dh2 dh3 ss : DY.Bytes} {dh4 : Option DY.Bytes} {t : Nat} :
    TopDhSecret (pqxdhKdf (pqxdhIkm (dh pk' (randTerm t 32)) dh2 dh3 dh4 ss)).rk pk' t :=
  Or.inr ⟨dh2, dh3, dh4, ss, rfl⟩

/-! ## Logged handshake IKMs -/

/-- `ikm` is the PQXDH input key material of `keys`, paired with `ct`, with role-`c` DH holes. -/
@[expose] def CtKeysIkmR (T : ExecTrace) (c : Bool) (ct : DY.Bytes)
    (keys : DY.Libsignal.PQXDH.HandshakeKeys) (ikm : DY.Bytes) : Prop :=
  match c with
  | false =>
    ∃ (pk e a b e' : DY.Bytes) (d : Option DY.Bytes),
      ct = (DY.PQKem.kemEncap pk e).1 ∧ ikm = pqxdhIkm a b e' d (DY.PQKem.kemEncap pk e).2 ∧
      keys = pqxdhKdf ikm ∧ IkmRoleHoles (IkAt T) (SpkAt T) (OpkAt T) (EkAt T) false a b e' d
  | true =>
    ∃ (ss a b e' : DY.Bytes) (d : Option DY.Bytes), KemLeaf ss ∧ ikm = pqxdhIkm a b e' d ss ∧
      keys = pqxdhKdf ikm ∧ IkmRoleHoles (IkAt T) (SpkAt T) (OpkAt T) (EkAt T) true a b e' d

/-- `ikm` is an input key material of a role-`c` handshake-completion event. -/
@[expose] def DoneIkmRk (T : ExecTrace) (c : Bool) (ev : DY.Libsignal.PQXDH.PQXDHEvent) (ikm : DY.Bytes) : Prop :=
  match c, ev with
  | false, .AliceDone _ _ _ _ _ _ _ _ ct keys => CtKeysIkmR T false ct keys ikm
  | true, .BobDone _ _ _ _ _ _ _ _ ct keys => CtKeysIkmR T true ct keys ikm
  | _, _ => False

/-- Role-indexed input key materials of handshake-completion events logged in `T`. -/
@[expose] def LoggedIkmRk (T : ExecTrace) (c : Bool) (ikm : DY.Bytes) : Prop :=
  ∃ ev, LoggedPQEv T ev ∧ DoneIkmRk T c ev ikm

theorem roleHoles_of_ctKeysIkmR {T : ExecTrace} {c : Bool} {ct m : DY.Bytes}
    {keys : DY.Libsignal.PQXDH.HandshakeKeys} (h : CtKeysIkmR T c ct keys m) :
    ∃ (a b e : DY.Bytes) (d : Option DY.Bytes) (ss : DY.Bytes),
      m = pqxdhIkm a b e d ss ∧ IkmRoleHoles (IkAt T) (SpkAt T) (OpkAt T) (EkAt T) c a b e d ∧
      KemLeaf ss := by
  cases c
  · obtain ⟨pk, e, a, b, e', d, _, hm, _, hr⟩ := h
    exact ⟨a, b, e', d, _, hm, hr, .inl ⟨pk, e, rfl⟩⟩
  · obtain ⟨ss, a, b, e', d, hss, hm, _, hr⟩ := h
    exact ⟨a, b, e', d, ss, hm, hr, hss⟩

theorem loggedIkmRk_roleHoles {T : ExecTrace} {c : Bool} {m : DY.Bytes} (h : LoggedIkmRk T c m) :
    ∃ (a b e : DY.Bytes) (d : Option DY.Bytes) (ss : DY.Bytes),
      m = pqxdhIkm a b e d ss ∧ IkmRoleHoles (IkAt T) (SpkAt T) (OpkAt T) (EkAt T) c a b e d ∧
      KemLeaf ss := by
  obtain ⟨ev, _, hd⟩ := h
  cases c <;> cases ev <;> simp only [DoneIkmRk] at hd <;>
    first | exact hd.elim | exact roleHoles_of_ctKeysIkmR hd

/-! ## Entry invariants -/

/-- Honest-spine invariant of a session state stored at trace position `j`. -/
structure SpStateRk (B : Bool → DY.Bytes → Prop) (j : Nat) (st : TRState) : Prop where
  rk : SpineRk B true st.rk
  cks : SpineRk B true st.cks
  recv : ∀ c ∈ st.recv, SpineRk B false c.chainKey
  dhs : ∃ (t : Nat) (pk' : DY.Bytes), t < j ∧ st.dhs = randTerm t 32 ∧ TopDhSecret st.rk pk' t

theorem SpStateRk.mono_idx {B : Bool → DY.Bytes → Prop} {j j' : Nat} {st : TRState}
    (h : SpStateRk B j st) (hj : j ≤ j') : SpStateRk B j' st :=
  let ⟨t, pk', ht, h1, h2⟩ := h.dhs
  ⟨h.rk, h.cks, h.recv, ⟨t, pk', by omega, h1, h2⟩⟩

theorem SpStateRk.mono {B B' : Bool → DY.Bytes → Prop} {j : Nat} {st : TRState}
    (h : SpStateRk B j st) (hB : ∀ c m, B c m → B' c m) : SpStateRk B' j st :=
  ⟨SpineRk.mono hB h.rk, SpineRk.mono hB h.cks, fun c hc => SpineRk.mono hB (h.recv c hc), h.dhs⟩

/-- Stored PQXDH secrets (stored at position `j`): DH secrets are 32-byte draws at a position
`t < j` carrying the role tag of their kind. -/
@[expose] def PQSkAt (T : ExecTrace) (j : Nat) (st : DY.Libsignal.PQXDH.PQXDHState) : Prop :=
  match st.kind with
  | .identity => ∃ t, t < j ∧ st.sk = randTerm t 32 ∧ IkAt T t
  | .signedPrekey => ∃ t, t < j ∧ st.sk = randTerm t 32 ∧ SpkAt T t
  | .oneTimePrekey => ∃ t, t < j ∧ st.sk = randTerm t 32 ∧ OpkAt T t
  | .pqPrekey => True

theorem PQSkAt.mono {T : ExecTrace} {j j' : Nat} {st : DY.Libsignal.PQXDH.PQXDHState}
    (h : PQSkAt T j st) (hj : j ≤ j') : PQSkAt T j' st := by
  rcases st with ⟨kind, sk⟩
  cases kind <;> simp only [PQSkAt] at h ⊢
  all_goals first
    | trivial
    | (obtain ⟨t, ht, hsk, hr⟩ := h; exact ⟨t, by omega, hsk, hr⟩)

/-- Per-entry invariant at position `j`, relative to the final trace `T`. -/
@[expose] def SpEntryOkR (T : ExecTrace) (j : Nat) (ent : ExecTrace.Entry) : Prop :=
  (∀ e : IkStEntry, TraceEntryHas.proj ent = some e → SpStateRk (LoggedIkmRk T) j e.st.state) ∧
  (∀ e : IkPQStEntry, TraceEntryHas.proj ent = some e → PQSkAt T j e.st.state)

@[expose] def TraceOkR (T tr : ExecTrace) : Prop := ∀ j (hj : j < tr.length), SpEntryOkR T j (tr.at j hj)

theorem traceOkR_nil (T : ExecTrace) : TraceOkR T (DY.Trace.nil : ExecTrace) :=
  fun _ hj => by simp [DY.Trace.length_eq_1] at hj

theorem append_length_rk {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    (tr.append e).length = tr.length + 1 := by
  simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

theorem not_pqEvAt_of_append {E : Type} [ExecTraceTypes.Has E] {tr T : ExecTrace} {e : E}
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option IkPQEvEntry) = none)
    (hT : tr.append e ≤ T) : ¬ PQEvAt T tr.length := by
  rintro ⟨ev, hev⟩
  have hlt : tr.length < (tr.append e).length := by rw [append_length_rk]; omega
  unfold DY.Trace.at? at hev
  split at hev
  · rw [← DY.Trace.at_le (tr.append e) T tr.length hlt hT] at hev
    have hat : (tr.append e).at tr.length hlt = TraceEntryHas.inj e := by
      simp [DY.Trace.append_eq_1, DY.Trace.at_eq_2]
    rw [hat, hnone] at hev; cases hev
  · cases hev

theorem pqEvAt_of_append_le {tr T : ExecTrace} {ev : DY.Libsignal.PQXDH.PQXDHEvent}
    (hT : tr.append ({ ev := ev } : IkPQEvEntry) ≤ T) : PQEvAt T tr.length :=
  ⟨_, at?_of_le hT (at?_append_self tr ({ ev := ev } : IkPQEvEntry))⟩

theorem ekAt_of_rnd3_le {tr T : ExecTrace}
    (hT : ((tr.append (⟨32⟩ : DY.Random.ExecEntryT)).append (⟨32⟩ : DY.Random.ExecEntryT)).append
      (⟨32⟩ : DY.Random.ExecEntryT) ≤ T) : EkAt T tr.length := by
  have h1 := DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) hT
  have hl1 : (tr.append (⟨32⟩ : DY.Random.ExecEntryT)).length = tr.length + 1 := append_length_rk _ _
  have hl2 : ((tr.append (⟨32⟩ : DY.Random.ExecEntryT)).append (⟨32⟩ : DY.Random.ExecEntryT)).length =
      tr.length + 2 := by rw [append_length_rk, hl1]
  exact ⟨hl1 ▸ not_pqEvAt_of_append (e := (⟨32⟩ : DY.Random.ExecEntryT)) rfl h1,
         hl2 ▸ not_pqEvAt_of_append (e := (⟨32⟩ : DY.Random.ExecEntryT)) rfl hT⟩

/-! ## Floor combinator (minimal API for `TraceWP`) -/

@[expose] def TracefulR {α : Type} (T : ExecTrace) (n : Nat) (Q : α → Nat → Prop) (x : Traceful α) : Prop :=
  ∀ tr : ExecTrace, tr.length = n → (x.run tr).2.val ≤ T → TraceOkR T tr →
    TraceOkR T (x.run tr).2.val ∧ ∀ a, (x.run tr).1 = some a → Q a (x.run tr).2.val.length

@[expose] def TracefulF {α : Type} (T : ExecTrace) (k : Nat) (Q : α → Nat → Prop) (x : Traceful α) : Prop :=
  ∀ n, k ≤ n → TracefulR T n Q x

theorem TracefulF.pure {T : ExecTrace} {α : Type} {k : Nat} {Q : α → Nat → Prop} {a : α}
    (ha : ∀ n, k ≤ n → Q a n) : TracefulF T k Q (Pure.pure a) :=
  fun _ hn tr hlen _ htr => by
    rw [DY.Traceful.run_pure]; refine ⟨htr, fun b hb => ?_⟩; cases hb; exact ha tr.length (hlen ▸ hn)

theorem TracefulF.bind {T : ExecTrace} {α β : Type} {k : Nat} {Q₁ : α → Nat → Prop}
    {Q₂ : β → Nat → Prop} {x : Traceful α} {f : α → Traceful β} (hx : TracefulF T k Q₁ x)
    (hf : ∀ (a : α) (m : Nat), k ≤ m → Q₁ a m → TracefulF T k Q₂ (f a)) :
    TracefulF T k Q₂ (x >>= f) := by
  intro n hn tr hlen hT htr
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd] at hT ⊢
  rw [Symbolic.Swarm.COMPOSED.CompTrace.run_bind_fst]
  cases hres : (x.run tr).1 with
  | none =>
    rw [hres] at hT; exact ⟨(hx n hn tr hlen hT htr).1, fun _ hb => by cases hb⟩
  | some a =>
    rw [hres] at hT
    have hT1 : (x.run tr).2.val ≤ T := DY.Trace.le_trans _ _ _ ((f a).run (x.run tr).2.val).2.property hT
    have h1 := hx n hn tr hlen hT1 htr
    have hle : k ≤ (x.run tr).2.val.length := Nat.le_trans hn (hlen ▸ DY.Trace.length_le _ _ (x.run tr).2.property)
    exact hf a _ hle (h1.2 a hres) _ hle _ rfl hT h1.1

/-! ## Double Ratchet key schedule -/

section DR

variable {B : Bool → DY.Bytes → Prop}

theorem spineRk_recvChainFor {j : Nat} {st : TRState} {pk : DY.Bytes} {c : RecvChain} {b : Bool}
    (hst : SpStateRk B j st) (hrc : recvChainFor st.toDRState pk = some (c, b)) :
    SpineRk B false c.chainKey := by
  unfold recvChainFor at hrc
  rcases hfind : findRecvChain st.toDRState.recv pk with _ | c₀
  · rw [hfind] at hrc; dsimp only at hrc; split at hrc
    · cases hrc
    · injection hrc with hrc; rcases Prod.mk.inj hrc with ⟨rfl, _⟩
      obtain ⟨t, pk₀', _, hdhs, htop⟩ := hst.dhs
      exact SpineRk.rkStep2 hst.rk (hdhs ▸ rkHole_true_intro htop)
  · rw [hfind] at hrc; injection hrc with hrc; rcases Prod.mk.inj hrc with ⟨rfl, _⟩
    exact hst.recv _ (List.mem_of_find?_eq_some hfind)

theorem spineRk_consumeMessageKey {b : Bool} {c c' : RecvChain} {counter : UInt32}
    {seed : DY.Bytes} (hc : SpineRk B b c.chainKey) (hcm : consumeMessageKey c counter = some (seed, c')) :
    SpineRk B b seed ∧ SpineRk B b c'.chainKey := by
  unfold consumeMessageKey at hcm
  split at hcm; · cases hcm
  split at hcm; · cases hcm
  split at hcm; · cases hcm
  cases hcm
  have hck := spineRk_chainKeyAt hc (counter.toNat - c.index.toNat)
  exact ⟨.ckStep2 hck, .ckStep1 hck⟩

theorem spStateRk_setRecv {j : Nat} {st : TRState} {c' : RecvChain} (hst : SpStateRk B j st)
    (hc' : SpineRk B false c'.chainKey) (spqr : DY.Bytes) :
    SpStateRk B j { st with recv := setRecvChain st.recv c', spqr := spqr } := by
  refine ⟨hst.rk, hst.cks, fun c hc => ?_, hst.dhs⟩
  unfold setRecvChain at hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  by_cases h : (c₀.ratchetKey == c'.ratchetKey) = true
  · simp [h]; exact hc'
  · simp [h]; exact hst.recv c₀ hc₀

theorem spineRk_of_recvSeed {j : Nat} {st : TRState} {msg : TRSignalMsg} {seed : DY.Bytes}
    (hst : SpStateRk B j st) (hseed : recvSeed st msg = some seed) : SpineRk B false seed := by
  unfold recvSeed at hseed; split at hseed
  · rcases hrc : recvChainFor st.toDRState msg.ratchetKey with _ | ⟨c, b⟩
    · rw [hrc] at hseed; cases hseed
    · rw [hrc] at hseed; dsimp only at hseed
      rcases hcm : consumeMessageKey c msg.counter with _ | ⟨s, c'⟩
      · rw [hcm] at hseed; cases hseed
      · rw [hcm] at hseed; injection hseed with hseed; subst hseed
        exact (spineRk_consumeMessageKey (spineRk_recvChainFor hst hrc) hcm).1
  · cases hseed

end DR

end Symbolic.Swarm.CREF.TR.G1.Spine
