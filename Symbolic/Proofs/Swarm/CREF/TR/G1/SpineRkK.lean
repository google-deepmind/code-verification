/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.SpineRkKDefs
import DY.ALaCarte.Basic
import DY.Trace.Basic
import DY.Trace.BaseAttackerKnowledge
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import Symbolic.Specifications.Model.EquationalTheory.X25519
public import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSpineRkCore -- proof-setup: allow-public-import
import Symbolic.Proofs.DyWP.MoveEntryWP
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.StoredRk
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation

/-!
# Known-Peer-Key Seed Spine Invariant

Proves via `MoveEntryWP` that every entry and available `TRState` along `runTraceMoves r₀ ms`
satisfies the known-peer-key honest-spine invariant `SpStateRkK (·.AttackerKnows T) (LoggedIkmRk T)`,
recording attacker knowledge of the peer public key at every PQXDH base DH hole (`IkmHolesK`) and
every `kdfRk` step (`DhHoleK`).
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1.Spine

open DY.Libsignal.PQXDH (errToOption)
open Symbolic.Swarm.COMPOSED.CompTrace (RndE)

cref_open
open DY.DiffieHellman
open DY.Libsignal.TripleRatchet (RecvChain findRecvChain setRecvChain recvChainFor
  consumeMessageKey kdfCk createChain recvHalfStep)
open DY.Libsignal.TripleRatchet
open DY.Libsignal.PQXDH (pqxdhIkm pqxdhKdf agree)
open Symbolic.Swarm.CREF.TR (attackerKnows_of_at?_network)
open Symbolic.Swarm.CREF.TR.G1.Ik (IkStEntry IkPQStEntry IkPQEvEntry)
open Symbolic.Swarm.CREF.TR.G1.ShapeModKem (KemLeaf)
open Symbolic.Proofs.DyWP.MoveEntryWP (EntrySpec TracefulAt MoveHooks)

/-! ## Known-Key DH Hole Helpers -/

theorem attackerKnows_x25519Key {T : ExecTrace} {pk : DY.Bytes}
    (h : pk.AttackerKnows T) : (DY.X25519.normalizeX25519Key pk).AttackerKnows T := by
  unfold DY.X25519.normalizeX25519Key; have hpack := DY.Bytes.pack_view? DY.X25519.Variant.SubF pk
  rcases hv : pk.view? DY.X25519.Variant.SubF with _ | v; · exact h
  rw [hv] at hpack; dsimp only at hpack; rw [← hpack] at h
  exact DY.Bytes.AttackerKnows.prove DY.X25519.normalizeX25519Key.attackerKnowledge _ T ⟨v, h, rfl⟩

theorem dhHoleK_agree {T : ExecTrace} {pk : DY.Bytes} (t : Nat) (hpk : pk.AttackerKnows T) :
    DhHoleK (·.AttackerKnows T) (agree pk (randTerm t 32)) :=
  ⟨DY.X25519.normalizeX25519Key pk, t, rfl, attackerKnows_x25519Key hpk⟩

theorem dhHoleK_dh_x25519Key {T : ExecTrace} {pk : DY.Bytes} (t : Nat) (hpk : pk.AttackerKnows T) :
    DhHoleK (·.AttackerKnows T) (dh (DY.X25519.normalizeX25519Key pk) (randTerm t 32)) :=
  ⟨DY.X25519.normalizeX25519Key pk, t, rfl, attackerKnows_x25519Key hpk⟩

/-! ## Entry Invariants -/

/-- The known-peer-key honest-spine invariant of a session state stored at position `j`. -/
structure SpStateRkK (K : DY.Bytes → Prop) (B : Bool → DY.Bytes → Prop) (j : Nat) (st : TRState) : Prop where
  rk : SpineRkK K B true st.rk
  cks : SpineRkK K B true st.cks
  recv : ∀ c ∈ st.recv, SpineRkK K B false c.chainKey
  dhs : ∃ (t : Nat) (pk' : DY.Bytes), t < j ∧ st.dhs = randTerm t 32 ∧ TopDhSecret st.rk pk' t

theorem SpStateRkK.mono_idx {K : DY.Bytes → Prop} {B : Bool → DY.Bytes → Prop} {j j' : Nat}
    {st : TRState} (h : SpStateRkK K B j st) (hj : j ≤ j') : SpStateRkK K B j' st :=
  let ⟨t, pk', ht, h1, h2⟩ := h.dhs
  ⟨h.rk, h.cks, h.recv, ⟨t, pk', by omega, h1, h2⟩⟩

theorem SpStateRkK.mono {K K' : DY.Bytes → Prop} {B B' : Bool → DY.Bytes → Prop} {j : Nat}
    {st : TRState} (h : SpStateRkK K B j st) (hK : ∀ x, K x → K' x)
    (hB : ∀ c m, B c m → B' c m) : SpStateRkK K' B' j st :=
  ⟨h.rk.mono hK hB, h.cks.mono hK hB, fun c hc => (h.recv c hc).mono hK hB, h.dhs⟩

def PQEventKnown (T : ExecTrace) (ev : DY.Libsignal.PQXDH.PQXDHEvent) : Prop :=
  ∀ (p : Participant) (ikPk vkPk : DY.Bytes) (honest : Bool),
    ev = .IdentityRegistered p ikPk vkPk honest → ikPk.AttackerKnows T

def SpEntryOkRK (T : ExecTrace) (j : Nat) (ent : ExecTrace.Entry) : Prop :=
  (∀ e : IkStEntry, TraceEntryHas.proj ent = some e → SpStateRkK (·.AttackerKnows T) (LoggedIkmRk T) j e.st.state) ∧
  (∀ e : IkPQStEntry, TraceEntryHas.proj ent = some e → PQSkAt T j e.st.state) ∧
  (∀ e : IkPQEvEntry, TraceEntryHas.proj ent = some e → PQEventKnown T e.ev)

def TraceOkRK (T tr : ExecTrace) : Prop := ∀ j (hj : j < tr.length), SpEntryOkRK T j (tr.at j hj)

theorem traceOkRK_nil (T : ExecTrace) : TraceOkRK T (DY.Trace.nil : ExecTrace) :=
  fun _ hj => by simp [DY.Trace.length_eq_1] at hj

/-! ## Floor combinator (minimal API for `TraceWP`) -/

def TracefulRK {α : Type} (T : ExecTrace) (n : Nat) (Q : α → Nat → Prop) (x : Traceful α) : Prop :=
  ∀ tr : ExecTrace, tr.length = n → (x.run tr).2.val ≤ T → TraceOkRK T tr →
    TraceOkRK T (x.run tr).2.val ∧ ∀ a, (x.run tr).1 = some a → Q a (x.run tr).2.val.length

def TracefulFK {α : Type} (T : ExecTrace) (k : Nat) (Q : α → Nat → Prop) (x : Traceful α) : Prop :=
  ∀ n, k ≤ n → TracefulRK T n Q x

theorem TracefulFK.pure {T : ExecTrace} {α : Type} {k : Nat} {Q : α → Nat → Prop} {a : α}
    (ha : ∀ n, k ≤ n → Q a n) : TracefulFK T k Q (Pure.pure a) :=
  fun _ hn tr hlen _ htr => by
    rw [DY.Traceful.run_pure]; refine ⟨htr, fun b hb => ?_⟩; cases hb; exact ha tr.length (hlen ▸ hn)

theorem TracefulFK.bind {T : ExecTrace} {α β : Type} {k : Nat} {Q₁ : α → Nat → Prop}
    {Q₂ : β → Nat → Prop} {x : Traceful α} {f : α → Traceful β} (hx : TracefulFK T k Q₁ x)
    (hf : ∀ (a : α) (m : Nat), k ≤ m → Q₁ a m → TracefulFK T k Q₂ (f a)) :
    TracefulFK T k Q₂ (x >>= f) := by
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

/-! ## Double Ratchet Key Schedule -/

section DR

variable {K : DY.Bytes → Prop} {B : Bool → DY.Bytes → Prop}

theorem spineRkK_recvChainFor {j : Nat} {st : TRState} {pk : DY.Bytes} {c : RecvChain} {b : Bool}
    (hst : SpStateRkK K B j st) (hpk : K (DY.X25519.normalizeX25519Key pk))
    (hrc : recvChainFor st.toDRState pk = some (c, b)) :
    SpineRkK K B false c.chainKey := by
  unfold recvChainFor at hrc
  rcases hfind : findRecvChain st.toDRState.recv pk with _ | c₀
  · rw [hfind] at hrc; dsimp only at hrc; split at hrc
    · cases hrc
    · injection hrc with hrc; rcases Prod.mk.inj hrc with ⟨rfl, _⟩
      obtain ⟨t, pk₀', _, hdhs, htop⟩ := hst.dhs
      exact SpineRkK.rkStep2 hst.rk (hdhs ▸ rkHole_true_intro htop)
        (hdhs ▸ ⟨DY.X25519.normalizeX25519Key pk, t, rfl, hpk⟩)
  · rw [hfind] at hrc; injection hrc with hrc; rcases Prod.mk.inj hrc with ⟨rfl, _⟩
    exact hst.recv _ (List.mem_of_find?_eq_some hfind)

theorem spineRkK_consumeMessageKey {b : Bool} {c c' : RecvChain} {counter : UInt32}
    {seed : DY.Bytes} (hc : SpineRkK K B b c.chainKey) (hcm : consumeMessageKey c counter = some (seed, c')) :
    SpineRkK K B b seed ∧ SpineRkK K B b c'.chainKey := by
  unfold consumeMessageKey at hcm
  split at hcm; · cases hcm
  split at hcm; · cases hcm
  split at hcm; · cases hcm
  cases hcm
  have hck := spineRkK_chainKeyAt hc (counter.toNat - c.index.toNat)
  exact ⟨.ckStep2 hck, .ckStep1 hck⟩

theorem spStateRkK_setRecv {j : Nat} {st : TRState} {c' : RecvChain} (hst : SpStateRkK K B j st)
    (hc' : SpineRkK K B false c'.chainKey) (spqr : DY.Bytes) :
    SpStateRkK K B j { st with recv := setRecvChain st.recv c', spqr := spqr } := by
  refine ⟨hst.rk, hst.cks, fun c hc => ?_, hst.dhs⟩
  unfold setRecvChain at hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  by_cases h : (c₀.ratchetKey == c'.ratchetKey) = true
  · simp [h]; exact hc'
  · simp [h]; exact hst.recv c₀ hc₀

theorem spineRkK_of_recvSeed {j : Nat} {st : TRState} {msg : TRSignalMsg} {seed : DY.Bytes}
    (hst : SpStateRkK K B j st) (hpk : K (DY.X25519.normalizeX25519Key msg.ratchetKey))
    (hseed : recvSeed st msg = some seed) : SpineRkK K B false seed := by
  unfold recvSeed at hseed; split at hseed
  · rcases hrc : recvChainFor st.toDRState msg.ratchetKey with _ | ⟨c, b⟩
    · rw [hrc] at hseed; cases hseed
    · rw [hrc] at hseed; dsimp only at hseed
      rcases hcm : consumeMessageKey c msg.counter with _ | ⟨s, c'⟩
      · rw [hcm] at hseed; cases hseed
      · rw [hcm] at hseed; injection hseed with hseed; subst hseed
        exact (spineRkK_consumeMessageKey (spineRkK_recvChainFor hst hpk hrc) hcm).1
  · cases hseed

end DR

/-! ## `MoveEntryWP` Instantiation -/

private def spSpecRK (T : ExecTrace) : EntrySpec where
  Bound tr := tr ≤ T
  PTR _ j _ st := SpStateRkK (·.AttackerKnows T) (LoggedIkmRk T) j st
  PPQ _ j _ st := PQSkAt T j st
  PEv _ _ ev := PQEventKnown T ev
  bound_le hle hT := DY.Trace.le_trans _ _ _ hle hT
  ptr_mono {_ _} _ {_ _ _} h := h
  ppq_mono {_ _} _ {_ _ _} h := h
  pev_mono {_ _} _ {_ _} h := h

private theorem tracefulFK_of_tracefulAt {T : ExecTrace} {k : Nat} {α : Type} {x : Traceful α}
    (hx : ∀ tr : ExecTrace, TracefulAt (spSpecRK T) tr (fun _ _ => True) x) :
    TracefulFK T k (fun _ _ => True) x :=
  fun _ _ tr _ hT htr => ⟨(hx tr htr hT).1, fun _ _ => trivial⟩

private theorem tfAt_regRK {T : ExecTrace} (tr : ExecTrace) (p : Participant) :
    TracefulAt (spSpecRK T) tr (fun _ _ => True) (DY.Libsignal.PQXDH.registerIdentity p) :=
  TracefulAt.registerIdentity_of_final p (fun hB _ _ _ _ heq => by
      injection heq with _ hik; subst hik
      have hle3 : ((tr.append _).append _).append (Symbolic.Swarm.COMPOSED.CompTrace.NetE _) ≤ T :=
        DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) hB)
      exact attackerKnows_of_at?_network (at?_of_le hle3 (at?_append_self _ _)))
    (fun hB => by
      have hle2 : (tr.append _).append (Symbolic.Swarm.COMPOSED.CompTrace.PQEvE _) ≤ T :=
        DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
            (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) hB))
      have hl1 : (tr.append (RndE 32)).length = tr.length + 1 := append_length_rk _ _
      exact ⟨tr.length, by simp only [append_length_rk]; omega, rfl,
        show PQEvAt T (tr.length + 1) from hl1 ▸ pqEvAt_of_append_le hle2⟩)

private theorem tfAt_spkRK {T : ExecTrace} (tr : ExecTrace) (b : Participant) (j : Nat) :
    TracefulAt (spSpecRK T) tr (fun _ _ => True) (DY.Libsignal.PQXDH.genSignedPrekey b j) :=
  TracefulAt.genSignedPrekey_of b j (fun _ _ _ _ _ _ _ h => by cases h) fun tr₃ h3 hB => by
    subst h3
    have hle3 : ((tr.append _).append _).append (Symbolic.Swarm.COMPOSED.CompTrace.PQEvE _) ≤ T :=
      DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) hB
    have hle2 := DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) hle3
    have hl1 : (tr.append (RndE 32)).length = tr.length + 1 := append_length_rk _ _
    have hl2 : ((tr.append (RndE 32)).append (RndE 64)).length = tr.length + 2 := by
      rw [append_length_rk, hl1]
    exact ⟨tr.length, by simp only [append_length_rk]; omega, rfl,
      hl1 ▸ not_pqEvAt_of_append (e := RndE 64) rfl hle2,
      hl2 ▸ pqEvAt_of_append_le hle3⟩

private theorem tfAt_pqRK {T : ExecTrace} (tr : ExecTrace) (b : Participant) (j : Nat) :
    TracefulAt (spSpecRK T) tr (fun _ _ => True) (DY.Libsignal.PQXDH.genPQPrekey b j) :=
  TracefulAt.genPQPrekey_of b j (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ => trivial)

private theorem tfAt_opkRK {T : ExecTrace} (tr : ExecTrace) (b : Participant) :
    TracefulAt (spSpecRK T) tr (fun _ _ => True) (DY.Libsignal.PQXDH.genOneTimePrekey b) :=
  TracefulAt.genOneTimePrekey_of b (fun _ _ _ _ _ _ _ h => by cases h) fun tr₂ h2 hB => by
    subst h2
    have hle2 := DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) hB
    have hl1 : (tr.append (RndE 32)).length = tr.length + 1 := append_length_rk _ _
    exact ⟨tr.length, by simp only [append_length_rk]; omega, rfl,
      show PQEvAt T (tr.length + 1) from hl1 ▸ pqEvAt_of_append_le hle2⟩

theorem tracefulFK_registerIdentity {T : ExecTrace} {k : Nat} (p : Participant) :
    TracefulFK T k (fun _ _ => True) (DY.Libsignal.PQXDH.registerIdentity p) :=
  tracefulFK_of_tracefulAt (fun tr => tfAt_regRK tr p)

theorem tracefulFK_genSignedPrekey {T : ExecTrace} {k : Nat} (b : Participant) (j : Nat) :
    TracefulFK T k (fun _ _ => True) (DY.Libsignal.PQXDH.genSignedPrekey b j) :=
  tracefulFK_of_tracefulAt (fun tr => tfAt_spkRK tr b j)

theorem tracefulFK_genPQPrekey {T : ExecTrace} {k : Nat} (b : Participant) (j : Nat) :
    TracefulFK T k (fun _ _ => True) (DY.Libsignal.PQXDH.genPQPrekey b j) :=
  tracefulFK_of_tracefulAt (fun tr => tfAt_pqRK tr b j)

theorem tracefulFK_genOneTimePrekey {T : ExecTrace} {k : Nat} (b : Participant) :
    TracefulFK T k (fun _ _ => True) (DY.Libsignal.PQXDH.genOneTimePrekey b) :=
  tracefulFK_of_tracefulAt (fun tr => tfAt_opkRK tr b)

theorem tracefulFK_run_snd {T : ExecTrace} {α : Type} {Q : α → Nat → Prop} {x : Traceful α}
    (hx : TracefulFK T 0 Q x) {tr : ExecTrace}
    (hT : ((x >>= fun _ => Pure.pure ()).run tr).2.val ≤ T) (htr : TraceOkRK T tr) :
    TraceOkRK T ((x >>= fun _ => Pure.pure ()).run tr).2.val :=
  (TracefulFK.bind hx (fun _ _ _ _ => TracefulFK.pure (Q := fun _ _ => True) fun _ _ => trivial)
    tr.length (Nat.zero_le _) tr rfl hT htr).1

private theorem spHooksRK (T : ExecTrace) : MoveHooks (spSpecRK T) :=
  { nonReg := fun _ _ hne _ p ik vk h heq => (hne p ik vk h heq).elim
    aliceStart := fun tr a b idStateIdx regIdxB bh =>
      TracefulAt.aliceStart_of_full (fun _ _ hne _ p ik vk h heq => (hne p ik vk h heq).elim)
        a b idStateIdx regIdxB bh
        fun ikA _ _ o tr₆ tr₈ hid hppq _ hpev hspk _ hopk _ _ hag hle36 hle68 hat6 hl8 hB => by
          obtain ⟨tᵢ, htᵢ, hikA, hik⟩ := hppq
          dsimp only at hikA; subst hikA
          have hle6T : tr₆ ≤ T := DY.Trace.le_trans _ _ _ hle68 (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) hB)
          have hle0T : tr ≤ T := DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
            (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
              (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.le_trans _ _ _ hle36 hle6T)))
          have hspkT : o.spk.AttackerKnows T := DY.Bytes.AttackerKnows_le _ _ _ hle0T hspk
          have hikBT : o.ikB.AttackerKnows T := hpev _ _ _ _ rfl
          have hlog : LoggedPQEv T (.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys) :=
            ⟨_, _, at?_of_le hle6T hat6, rfl⟩
          have hek : EkAt T tr.length := ekAt_of_rnd3_le (DY.Trace.le_trans _ _ _ hle36 hle6T)
          unfold DY.Libsignal.PQXDH.aliceAgreement at hag
          rcases hke : DY.PQKem.kemEncap o.pqpk (randTerm (tr.length + 1) 32) with ⟨ct₀, ss₀⟩
          simp only [hke, Prod.mk.injEq] at hag
          rcases hag with ⟨hct, hkeys⟩
          have hikm : CtKeysIkmR T false o.ct o.keys
              (pqxdhIkm (agree o.spk (randTerm tᵢ 32)) (agree o.ikB (randTerm tr.length 32))
                (agree o.spk (randTerm tr.length 32)) (o.opk.map (agree · (randTerm tr.length 32))) ss₀) := by
            refine ⟨o.pqpk, randTerm (tr.length + 1) 32, agree o.spk (randTerm tᵢ 32),
              agree o.ikB (randTerm tr.length 32), agree o.spk (randTerm tr.length 32),
              o.opk.map (agree · (randTerm tr.length 32)), by rw [hke, hct], by rw [hke], hkeys.symm,
              ⟨DY.X25519.normalizeX25519Key o.spk, tᵢ, rfl, hik⟩,
              ⟨DY.X25519.normalizeX25519Key o.ikB, tr.length, rfl, hek⟩,
              ⟨DY.X25519.normalizeX25519Key o.spk, tr.length, rfl, hek⟩, fun v hv => ?_⟩
            obtain ⟨o', _, rfl⟩ := Option.map_eq_some_iff.mp hv
            exact ⟨DY.X25519.normalizeX25519Key o', tr.length, rfl, hek⟩
          have hI : IkmHolesK (·.AttackerKnows T)
              (pqxdhIkm (agree o.spk (randTerm tᵢ 32)) (agree o.ikB (randTerm tr.length 32))
                (agree o.spk (randTerm tr.length 32)) (o.opk.map (agree · (randTerm tr.length 32))) ss₀) := by
            refine ⟨_, _, _, _, _, rfl, dhHoleK_agree tᵢ hspkT, dhHoleK_agree tr.length hikBT,
              dhHoleK_agree tr.length hspkT, fun v hv => ?_⟩
            rcases hop : o.opk with _ | o'
            · rw [hop] at hv; cases hv
            · rw [hop] at hv; injection hv with hv; subst hv
              exact dhHoleK_agree tr.length (DY.Bytes.AttackerKnows_le _ _ _ hle0T (hopk o' hop))
          have hB' : LoggedIkmRk T false _ := ⟨_, hlog, hikm⟩
          have hrk0 : SpineRkK (·.AttackerKnows T) (LoggedIkmRk T) false o.keys.rk := hkeys ▸ .hsRk hB' hI
          have hck0 : SpineRkK (·.AttackerKnows T) (LoggedIkmRk T) false o.keys.ck := hkeys ▸ .hsCk hB' hI
          have htop0 : TopDhSecret o.keys.rk (DY.X25519.normalizeX25519Key o.spk) tᵢ := hkeys ▸ topDhSecret_pqxdh
          have hh := rkHole_false_intro (t₁ := tr.length + 2) htop0 (by omega)
          have hdhk := dhHoleK_dh_x25519Key (tr.length + 2) hspkT
          refine ⟨.rkStep1 hrk0 hh hdhk, .rkStep2 hrk0 hh hdhk, fun c hc => ?_,
            ⟨tr.length + 2, _, by omega, rfl, topDhSecret_kdfRk⟩⟩
          simp only [initAliceState, List.mem_singleton] at hc; subst hc; exact hck0
    bobStart := fun tr b a kh regIdxA mh pqIdx spqrMsgIdx =>
      TracefulAt.bobStart_of (fun _ _ hne _ p ik vk h heq => (hne p ik vk h heq).elim)
        b a kh regIdxA mh pqIdx spqrMsgIdx
        fun ikB pqsk opkSk _ _ o msg _ c _ _ spqr' _ tr_bd tr_st _ hppq_ik hspk_lt hppq_spk _ _ hopk_ppq
            _ hpev hek _ hpk _ _ _ _ hba hhalf hcm _ hle_r hle_bd ⟨j_bd, hat_bd⟩ hB => by
          obtain ⟨tᵢ, _, hikB, hik⟩ := hppq_ik; dsimp only at hikB; subst hikB
          obtain ⟨tₛ, htₛ, hspkSk, hspk⟩ := hppq_spk; dsimp only at hspkSk; rw [hspkSk] at hba hhalf ⊢
          have hle_bdT : tr_bd ≤ T := DY.Trace.le_trans _ _ _ hle_bd (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) hB)
          have hle0T : tr ≤ T := DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.le_trans _ _ _ hle_r hle_bdT)
          have hikAT : o.ikA.AttackerKnows T := hpev _ _ _ _ rfl
          have hekT : o.ek.AttackerKnows T := DY.Bytes.AttackerKnows_le _ _ _ hle0T hek
          have hpkT : msg.ratchetKey.AttackerKnows T := DY.Bytes.AttackerKnows_le _ _ _ hle0T hpk
          have hlog : LoggedPQEv T (.BobDone b a o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys) :=
            ⟨j_bd, _, at?_of_le hle_bdT hat_bd, rfl⟩
          dsimp only [DY.Libsignal.PQXDH.bobAgreement, Option.pure_def] at hba
          injection hba with hkeys
          have hkem : KemLeaf ((errToOption (DY.PQKem.kemDecap pqsk o.ct)).getD (DY.PQKem.kemRejKey pqsk o.ct)) := by
            rcases hdec : errToOption (DY.PQKem.kemDecap pqsk o.ct) with _ | s
            · exact .inr ⟨pqsk, o.ct, rfl⟩
            · obtain ⟨e, _, rfl⟩ := Symbolic.Swarm.CREF.TR.kemDecap_eq_some_iff pqsk o.ct s hdec
              exact .inl ⟨_, e, rfl⟩
          let ikm := pqxdhIkm (agree o.ikA (randTerm tₛ 32)) (agree o.ek (randTerm tᵢ 32))
            (agree o.ek (randTerm tₛ 32)) (opkSk.map (agree o.ek ·))
            ((errToOption (DY.PQKem.kemDecap pqsk o.ct)).getD (DY.PQKem.kemRejKey pqsk o.ct))
          have hck : CtKeysIkmR T true o.ct o.keys ikm := by
            refine ⟨_, _, _, _, _, hkem, rfl, hkeys.symm, ⟨DY.X25519.normalizeX25519Key o.ikA, tₛ, rfl, hspk⟩,
              ⟨DY.X25519.normalizeX25519Key o.ek, tᵢ, rfl, hik⟩,
              ⟨DY.X25519.normalizeX25519Key o.ek, tₛ, rfl, hspk⟩, fun v hv => ?_⟩
            rcases opkSk with _ | op
            · cases hv
            · injection hv with hv; subst hv
              obtain ⟨_, _, _, t_o, _, hop, ho⟩ := hopk_ppq op rfl
              dsimp only at hop; exact ⟨DY.X25519.normalizeX25519Key o.ek, t_o, by rw [hop]; rfl, ho⟩
          have hI : IkmHolesK (·.AttackerKnows T) ikm := by
            refine ⟨_, _, _, _, _, rfl, dhHoleK_agree tₛ hikAT, dhHoleK_agree tᵢ hekT,
              dhHoleK_agree tₛ hekT, fun v hv => ?_⟩
            rcases opkSk with _ | op
            · cases hv
            · injection hv with hv; subst hv
              obtain ⟨_, _, _, t_o, _, hop, _⟩ := hopk_ppq op rfl
              dsimp only at hop; exact hop ▸ dhHoleK_agree t_o hekT
          have hB' : LoggedIkmRk T true _ := ⟨_, hlog, hck⟩
          have hrk0 : SpineRkK (·.AttackerKnows T) (LoggedIkmRk T) true o.keys.rk := hkeys ▸ .hsRk hB' hI
          have htop0 : TopDhSecret o.keys.rk (DY.X25519.normalizeX25519Key o.ikA) tₛ := hkeys ▸ topDhSecret_pqxdh
          unfold recvHalfStep at hhalf; split at hhalf; · cases hhalf
          cases hhalf
          have hh1 := rkHole_true_intro (pk' := DY.X25519.normalizeX25519Key msg.ratchetKey) htop0
          have hdhk1 := dhHoleK_dh_x25519Key tₛ hpkT
          have hrk1 : SpineRkK (·.AttackerKnows T) (LoggedIkmRk T) false
              (createChain o.keys.rk msg.ratchetKey (randTerm tₛ 32)).1 := .rkStep1 hrk0 hh1 hdhk1
          have hckr : SpineRkK (·.AttackerKnows T) (LoggedIkmRk T) false
              (createChain o.keys.rk msg.ratchetKey (randTerm tₛ 32)).2 := .rkStep2 hrk0 hh1 hdhk1
          have hh2 := rkHole_false_intro (t₁ := tr.length) (topDhSecret_kdfRk (r₀ := o.keys.rk)
            (pk' := DY.X25519.normalizeX25519Key msg.ratchetKey) (t := tₛ)) (by omega)
          have hdhk2 := dhHoleK_dh_x25519Key tr.length hpkT
          have hlen_lt : tr.length < tr_st.length := by
            have := DY.Trace.length_le _ _ (DY.Trace.le_trans _ _ _ hle_r hle_bd)
            rw [append_length_rk] at this; omega
          refine spStateRkK_setRecv ⟨.rkStep1 hrk1 hh2 hdhk2, .rkStep2 hrk1 hh2 hdhk2, fun x hx => ?_,
              ⟨tr.length, _, hlen_lt, rfl, topDhSecret_kdfRk⟩⟩
            (spineRkK_consumeMessageKey hckr hcm).2 spqr'
          have hx' := List.mem_of_mem_drop hx; simp at hx'; subst hx'; exact hckr
    encrypt := fun _ _ _ _ _ _ hj hst hle _ =>
      let hlt := Nat.lt_of_lt_of_le hj (DY.Trace.length_le _ _ hle)
      let hst' := hst.mono_idx (Nat.le_of_lt hlt)
      ⟨hst'.rk, .ckStep1 hst'.cks, hst'.recv, hst'.dhs⟩
    noRatchet := fun _ _ _ _ _ _ _ _ _ spqr' _ _ hj hst hle _ hfind hcm _ _ =>
      let hlt := Nat.lt_of_lt_of_le hj (DY.Trace.length_le _ _ hle)
      spStateRkK_setRecv (hst.mono_idx (Nat.le_of_lt hlt))
        (spineRkK_consumeMessageKey (hst.recv _ (List.mem_of_find?_eq_some hfind)) hcm).2 spqr'
    ratchet := fun tr₀ tr₁ _ _ st msg _ c _ _ spqr' _ _ hj hst hle hpk _ hhalf hcm _ hB => by
      obtain ⟨t, pk₀', ht, hdhs, htop⟩ := hst.dhs
      have hle0T : tr₀ ≤ T := DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
        (DY.Trace.le_trans _ _ _ hle (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) hB))
      have hpkT : msg.ratchetKey.AttackerKnows T := DY.Bytes.AttackerKnows_le _ _ _ hle0T hpk
      unfold recvHalfStep at hhalf; split at hhalf; · cases hhalf
      cases hhalf
      have hh1 : RkHole true st.rk (dh (DY.X25519.normalizeX25519Key msg.ratchetKey) st.dhs) :=
        hdhs ▸ rkHole_true_intro htop
      have hdhk1 : DhHoleK (·.AttackerKnows T) (dh (DY.X25519.normalizeX25519Key msg.ratchetKey) st.dhs) :=
        hdhs ▸ dhHoleK_dh_x25519Key t hpkT
      have hrk1 : SpineRkK (·.AttackerKnows T) (LoggedIkmRk T) false
          (createChain st.rk msg.ratchetKey st.dhs).1 := .rkStep1 hst.rk hh1 hdhk1
      have hckr : SpineRkK (·.AttackerKnows T) (LoggedIkmRk T) false
          (createChain st.rk msg.ratchetKey st.dhs).2 := .rkStep2 hst.rk hh1 hdhk1
      have htop1 : TopDhSecret (createChain st.rk msg.ratchetKey st.dhs).1
          (DY.X25519.normalizeX25519Key msg.ratchetKey) t := hdhs ▸ topDhSecret_kdfRk
      have hh2 := rkHole_false_intro (t₁ := tr₀.length) htop1 (by omega)
      have hdhk2 := dhHoleK_dh_x25519Key tr₀.length hpkT
      have hlen_lt : tr₀.length < tr₁.length := by
        have := DY.Trace.length_le _ _ hle; rw [append_length_rk] at this; omega
      refine spStateRkK_setRecv ⟨.rkStep1 hrk1 hh2 hdhk2, .rkStep2 hrk1 hh2 hdhk2, fun x hx => ?_,
          ⟨tr₀.length, _, hlen_lt, rfl, topDhSecret_kdfRk⟩⟩
        (spineRkK_consumeMessageKey hckr hcm).2 spqr'
      rcases List.mem_append.mp (List.mem_of_mem_drop hx) with h1 | h2
      · exact hst.recv x h1
      · simp at h2; subst h2; exact hckr
    decryptSkipped := fun _ _ _ _ _ _ _ _ _ hj hst hle _ _ =>
      let hlt := Nat.lt_of_lt_of_le hj (DY.Trace.length_le _ _ hle)
      let hst' := hst.mono_idx (Nat.le_of_lt hlt)
      ⟨hst'.rk, hst'.cks, hst'.recv, hst'.dhs⟩ }

theorem traceOkRK_move_next {T tr : ExecTrace} {m : Move} (hT : m.next tr ≤ T)
    (htr : TraceOkRK T tr) : TraceOkRK T (m.next tr) :=
  (spHooksRK T).move_next
    (fun _ a b withOpk => TracefulAt.setupAct_of tfAt_regRK tfAt_spkRK tfAt_pqRK tfAt_opkRK a b withOpk)
    htr hT

theorem traceOkRK_runMoves {T : ExecTrace} : ∀ (L : List Move) (tr : ExecTrace), (runMoves L tr).1 ≤ T →
      TraceOkRK T tr → TraceOkRK T (runMoves L tr).1 :=
  fun L tr hT htr => (spSpecRK T).runMoves_of (fun _ _ h hle => traceOkRK_move_next hle h) L tr htr hT

theorem traceOkRK_runTrace (r₀ : ProtocolSetup) (ms : List Move) :
    TraceOkRK (runTraceMoves r₀ ms) (runTraceMoves r₀ ms) :=
  traceOkRK_runMoves (r₀.setupMove :: ms) DY.Trace.nil (DY.Trace.le_refl _) (traceOkRK_nil _)

theorem spStateRkK_of_mem_availableStates {r₀ : ProtocolSetup} {T tr : ExecTrace} (htr : TraceOkRK T tr)
    {st : TRState} (hst : st ∈ availableStates r₀ tr) :
    SpStateRkK (·.AttackerKnows T) (LoggedIkmRk T) tr.length st := by
  obtain ⟨j, _, hj, hP⟩ := EntrySpec.TraceOk.of_mem_availableStates (S := spSpecRK T) htr hst
  exact hP.mono_idx (Nat.le_of_lt hj)

theorem spStateRkK_runTrace {r₀ : ProtocolSetup} {ms : List Move} {st : TRState}
    (hst : st ∈ availableStates r₀ (runTraceMoves r₀ ms)) :
    SpStateRkK (·.AttackerKnows (runTraceMoves r₀ ms)) (LoggedIkmRk (runTraceMoves r₀ ms))
      (runTraceMoves r₀ ms).length st :=
  spStateRkK_of_mem_availableStates (traceOkRK_runTrace r₀ ms) hst

theorem spineRkK_recvChain_runTrace {r₀ : ProtocolSetup} {ms : List Move} {st : TRState}
    {c : RecvChain} (hst : st ∈ availableStates r₀ (runTraceMoves r₀ ms)) (hc : c ∈ st.recv) :
    SpineRkK (·.AttackerKnows (runTraceMoves r₀ ms)) (LoggedIkmRk (runTraceMoves r₀ ms)) false c.chainKey :=
  (spStateRkK_runTrace hst).recv c hc

theorem spineRkK_recvSeed_runTrace {r₀ : ProtocolSetup} {ms : List Move} {st : TRState}
    {msg : TRSignalMsg} {seed : DY.Bytes} (hst : st ∈ availableStates r₀ (runTraceMoves r₀ ms))
    (hpk : msg.ratchetKey.AttackerKnows (runTraceMoves r₀ ms)) (hseed : recvSeed st msg = some seed) :
    SpineRkK (·.AttackerKnows (runTraceMoves r₀ ms)) (LoggedIkmRk (runTraceMoves r₀ ms)) false seed :=
  spineRkK_of_recvSeed (spStateRkK_runTrace hst) (attackerKnows_x25519Key hpk) hseed

end Symbolic.Swarm.CREF.TR.G1.Spine
