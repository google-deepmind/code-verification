/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.IkShapeId -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.SpineIkm -- proof-setup: allow-public-import
import DY.ALaCarte.Basic
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import Symbolic.Proofs.DyWP.MoveEntryWP
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.OpkSent
public import Symbolic.Proofs.Swarm.CREF.ModelMono -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.G1.ShapeIdInv
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
public import Symbolic.Proofs.Swarm.CREF.TR.G1.ShapeModKem -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# Role-Indexed Honest-Spine Invariant

Proves that every stored `TRState` along a composed run satisfies `SpState (LoggedIkmR T)`, placing
stored root and sending chain keys at parity `true` and receiving chain keys and seeds at parity
`false` over `LoggedIkmR T` with `ShapeId` DH secrets (`spState_runTrace`), via `MoveEntryWP`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1.Spine

open DY.Libsignal.PQXDH (HandshakeKeys PQXDHEvent aliceAgreement)

cref_open
open DY.DiffieHellman
open DY.Libsignal.TripleRatchet (SessionInfo KeyComponent KeyDir RecvChain findRecvChain
  setRecvChain recvChainFor consumeMessageKey kdfCk createChain)
open DY.Libsignal.TripleRatchet
open DY.Libsignal.PQXDH (pqxdhIkm pqxdhKdf agree)
open Symbolic.Swarm.CREF.TR.G1 (ShapeId shapeId_dhPk shapeId_randTerm32 shape_randTerm_of_ne_zero)
open Symbolic.Swarm.CREF.TR.G1.ShapeModKem (KemLeaf)
open Symbolic.Swarm.CREF.TR.G1.SpineIkm (SpineR spineR_chainKeyAt DhHole dhHole_agree)
open Symbolic.Swarm.CREF.TR.G1.Ik (IkStEntry IkPQStEntry IkPQEvEntry proj_inj_ik)
open Symbolic.Proofs.DyWP.MoveEntryWP (EntrySpec TracefulAt MoveHooks)
open CryptoProofLib.Refinement (ExternInterpretation)

/-! ## Grammar helpers -/

abbrev Sp (B : Bool → DY.Bytes → Prop) : Bool → DY.Bytes → Prop := SpineR DhHole B

theorem sp_mono {B B' : Bool → DY.Bytes → Prop} (h : ∀ c m, B c m → B' c m) {b : Bool}
    {u : DY.Bytes} (hu : Sp B b u) : Sp B' b u :=
  SpineIkm.SpineR.mono (fun _ hm => hm) h hu

theorem dhHole_createChain {pk sk : DY.Bytes} (hsk : ShapeId sk) : DhHole (dh (DY.X25519.normalizeX25519Key pk) sk) :=
  ⟨pk, sk, rfl, hsk⟩

theorem sp_createChain_fst {B : Bool → DY.Bytes → Prop} {b : Bool} {rk pk sk : DY.Bytes}
    (hrk : Sp B b rk) (hsk : ShapeId sk) : Sp B (!b) (createChain rk pk sk).1 :=
  SpineR.rkStep1 hrk (dhHole_createChain hsk)

theorem sp_createChain_snd {B : Bool → DY.Bytes → Prop} {b : Bool} {rk pk sk : DY.Bytes}
    (hrk : Sp B b rk) (hsk : ShapeId sk) : Sp B (!b) (createChain rk pk sk).2 :=
  SpineR.rkStep2 hrk (dhHole_createChain hsk)

/-! ## Logged handshake IKMs -/

def HsKeysOk (ct : DY.Bytes) (keys : HandshakeKeys) : Prop :=
  ∃ (ss d1 d2 d3 : DY.Bytes) (d4 : Option DY.Bytes),
    ((∃ pk e : DY.Bytes, ct = (DY.PQKem.kemEncap pk e).1 ∧ ss = (DY.PQKem.kemEncap pk e).2) ∨
      (∃ sk : DY.Bytes, ss = DY.PQKem.kemRejKey sk ct)) ∧
    keys = pqxdhKdf (pqxdhIkm d1 d2 d3 d4 ss) ∧
    DhHole d1 ∧ DhHole d2 ∧ DhHole d3 ∧ (∀ d, d4 = some d → DhHole d)

@[expose] def CtKeysIkm (ct : DY.Bytes) (keys : HandshakeKeys) (ikm : DY.Bytes) :
    Prop :=
  ∃ (ss d1 d2 d3 : DY.Bytes) (d4 : Option DY.Bytes),
    ((∃ pk e : DY.Bytes, ct = (DY.PQKem.kemEncap pk e).1 ∧ ss = (DY.PQKem.kemEncap pk e).2) ∨
      (∃ sk : DY.Bytes, ss = DY.PQKem.kemRejKey sk ct)) ∧
    ikm = pqxdhIkm d1 d2 d3 d4 ss ∧
    keys = pqxdhKdf ikm ∧
    DhHole d1 ∧ DhHole d2 ∧ DhHole d3 ∧ (∀ d, d4 = some d → DhHole d)

@[expose] def DoneIkmR (c : Bool) (ev : PQXDHEvent) (ikm : DY.Bytes) : Prop :=
  match c, ev with
  | false, .AliceDone _ _ _ _ _ _ _ _ ct keys => CtKeysIkm ct keys ikm
  | true, .BobDone _ _ _ _ _ _ _ _ ct keys => CtKeysIkm ct keys ikm
  | _, _ => False

@[expose] def LoggedPQEv (T : ExecTrace) (ev : PQXDHEvent) : Prop :=
  ∃ (j : Nat) (e : IkPQEvEntry), (T.at? j : Option IkPQEvEntry) = some e ∧ e.ev = ev

@[expose] def LoggedIkmR (T : ExecTrace) (c : Bool) (ikm : DY.Bytes) : Prop :=
  ∃ ev, LoggedPQEv T ev ∧ DoneIkmR c ev ikm

@[expose] def IkmH (ikm : DY.Bytes) : Prop :=
  ∃ (dh1 dh2 dh3 : DY.Bytes) (dh4 : Option DY.Bytes) (ss : DY.Bytes),
    ikm = pqxdhIkm dh1 dh2 dh3 dh4 ss ∧ DhHole dh1 ∧ DhHole dh2 ∧ DhHole dh3 ∧
    (∀ d, dh4 = some d → DhHole d) ∧ KemLeaf ss

theorem ikmH_of_ctKeysIkm {ct ikm : DY.Bytes} {keys : HandshakeKeys} (h : CtKeysIkm ct keys ikm) : IkmH ikm := by
  obtain ⟨ss, d1, d2, d3, d4, hkem, hikm, _, h1, h2, h3, h4⟩ := h
  refine ⟨d1, d2, d3, d4, ss, hikm, h1, h2, h3, h4, ?_⟩
  rcases hkem with ⟨pk, e, _, rfl⟩ | ⟨sk, rfl⟩
  · exact .inl ⟨pk, e, rfl⟩
  · exact .inr ⟨sk, ct, rfl⟩

theorem ikmH_of_doneIkmR {c : Bool} {ev : PQXDHEvent} {ikm : DY.Bytes} (h : DoneIkmR c ev ikm) : IkmH ikm := by
  cases c <;> cases ev <;> simp only [DoneIkmR] at h <;>
    first | exact h.elim | exact ikmH_of_ctKeysIkm h

theorem ikmH_of_loggedIkmR {T : ExecTrace} {c : Bool} {ikm : DY.Bytes} (h : LoggedIkmR T c ikm) : IkmH ikm :=
  let ⟨_, _, hd⟩ := h; ikmH_of_doneIkmR hd

theorem sp_of_hsKeysOk {B : Bool → DY.Bytes → Prop} {c : Bool} {ct : DY.Bytes}
    {keys : HandshakeKeys} (hk : HsKeysOk ct keys) (hB : ∀ ikm, CtKeysIkm ct keys ikm → B c ikm) :
    Sp B c keys.rk ∧ Sp B c keys.ck := by
  obtain ⟨ss, d1, d2, d3, d4, hkem, hkeys, h1, h2, h3, h4⟩ := hk
  have hikm : B c (pqxdhIkm d1 d2 d3 d4 ss) := hB _ ⟨ss, d1, d2, d3, d4, hkem, rfl, hkeys, h1, h2, h3, h4⟩
  rw [hkeys]; exact ⟨.hsRk hikm, .hsCk hikm⟩

/-! ## Entry predicate & trace-index helpers -/

structure SpState (B : Bool → DY.Bytes → Prop) (st : TRState) : Prop where
  rk : Sp B true st.rk
  cks : Sp B true st.cks
  dhs : ShapeId st.dhs
  recv : ∀ c ∈ st.recv, Sp B false c.chainKey

theorem SpState.mono {B B' : Bool → DY.Bytes → Prop} {st : TRState} (hst : SpState B st)
    (h : ∀ c m, B c m → B' c m) : SpState B' st :=
  ⟨sp_mono h hst.rk, sp_mono h hst.cks, hst.dhs, fun c hc => sp_mono h (hst.recv c hc)⟩

def PQSkOk (st : DY.Libsignal.PQXDH.PQXDHState) : Prop := ShapeId st.sk

def PQEvOk (ev : PQXDHEvent) : Prop :=
  ∀ (p : Participant) (ikPk vkPk : DY.Bytes) (honest : Bool),
    ev = .IdentityRegistered p ikPk vkPk honest → ShapeId ikPk

theorem at?_of_le {E : Type} [ExecTraceTypes.Has E] {tr T : ExecTrace} (hle : tr ≤ T) {j : Nat}
    {e : E} (hat : (tr.at? j : Option E) = some e) : (T.at? j : Option E) = some e := by
  unfold DY.Trace.at? at hat ⊢
  split at hat
  · next hj =>
    have hjT : j < T.length := Nat.lt_of_lt_of_le hj (DY.Trace.length_le tr T hle)
    simp only [hjT, ↓reduceDIte]
    rw [← DY.Trace.at_le tr T j hj hle]; exact hat
  · cases hat

theorem at?_append_self {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    ((tr.append e).at? tr.length : Option E) = some e := by
  unfold DY.Trace.at?
  have hlt : tr.length < (tr.append e).length := by
    simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
  simp only [hlt, ↓reduceDIte]
  simpa [DY.Trace.append_eq_1, DY.Trace.snoc, DY.Trace.at_eq_2,
    DY.Trace.nil_length_not_lt, DY.Trace.length_eq_1, DY.Trace.length_eq_2] using proj_inj_ik e

/-! ## Double Ratchet & Handshake helpers -/

theorem sp_recvChainFor {B : Bool → DY.Bytes → Prop} {st : TRState} {pk : DY.Bytes} {c : RecvChain}
    {b : Bool} (hst : SpState B st) (hrc : recvChainFor st.toDRState pk = some (c, b)) :
    Sp B false c.chainKey := by
  unfold recvChainFor at hrc
  rcases hfind : findRecvChain st.toDRState.recv pk with _ | c₀
  · rw [hfind] at hrc; dsimp only at hrc
    split at hrc
    · cases hrc
    · injection hrc with hrc; rcases Prod.mk.inj hrc with ⟨rfl, _⟩
      exact sp_createChain_snd (b := true) hst.rk hst.dhs
  · rw [hfind] at hrc; injection hrc with hrc; rcases Prod.mk.inj hrc with ⟨rfl, _⟩
    exact hst.recv _ (List.mem_of_find?_eq_some hfind)

theorem sp_consumeMessageKey {B : Bool → DY.Bytes → Prop} {b : Bool} {c c' : RecvChain}
    {counter : UInt32} {seed : DY.Bytes} (hc : Sp B b c.chainKey)
    (hcm : consumeMessageKey c counter = some (seed, c')) :
    Sp B b seed ∧ Sp B b c'.chainKey := by
  unfold consumeMessageKey at hcm
  split at hcm; · cases hcm
  split at hcm; · cases hcm
  split at hcm; · cases hcm
  cases hcm
  have hck := spineR_chainKeyAt hc (counter.toNat - c.index.toNat)
  exact ⟨.ckStep2 hck, .ckStep1 hck⟩

theorem spState_setRecv {B : Bool → DY.Bytes → Prop} {st : TRState} {c' : RecvChain}
    (hst : SpState B st) (hc' : Sp B false c'.chainKey) (spqr : DY.Bytes) :
    SpState B { st with recv := setRecvChain st.recv c', spqr := spqr } := by
  refine ⟨hst.rk, hst.cks, hst.dhs, fun c hc => ?_⟩
  unfold setRecvChain at hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  by_cases h : (c₀.ratchetKey == c'.ratchetKey) = true
  · simp [h]; exact hc'
  · simp [h]; exact hst.recv c₀ hc₀

theorem sp_of_recvSeed {B : Bool → DY.Bytes → Prop} {st : TRState} {msg : TRSignalMsg}
    {seed : DY.Bytes} (hst : SpState B st) (hseed : recvSeed st msg = some seed) :
    Sp B false seed := by
  unfold recvSeed at hseed
  split at hseed
  · rcases hrc : recvChainFor st.toDRState msg.ratchetKey with _ | ⟨c, b⟩
    · rw [hrc] at hseed; cases hseed
    · rw [hrc] at hseed; dsimp only at hseed
      rcases hcm : consumeMessageKey c msg.counter with _ | ⟨s, c'⟩
      · rw [hcm] at hseed; cases hseed
      · rw [hcm] at hseed; injection hseed with hseed; subst hseed
        exact (sp_consumeMessageKey (sp_recvChainFor hst hrc) hcm).1
  · cases hseed

theorem hsKeysOk_aliceAgreement {ikA ek ikB spk pqpk entropy : DY.Bytes} {opk : Option DY.Bytes}
    (hikA : ShapeId ikA) (hek : ShapeId ek) :
    HsKeysOk (aliceAgreement ikA ek ikB spk pqpk opk entropy).1
      (aliceAgreement ikA ek ikB spk pqpk opk entropy).2 := by
  unfold aliceAgreement
  refine ⟨_, _, _, _, opk.map (agree · ek), .inl ⟨pqpk, entropy, rfl, rfl⟩, rfl, dhHole_agree hikA,
    dhHole_agree hek, dhHole_agree hek, fun d hd => ?_⟩
  rcases opk with _ | o
  · cases hd
  · injection hd with hd; subst hd; exact dhHole_agree hek

theorem hsKeysOk_of_bobAgreement {ikB spk pqsk ikA ek ct : DY.Bytes} {opk : Option DY.Bytes}
    {keys : HandshakeKeys} (hikB : ShapeId ikB) (hspk : ShapeId spk) (hopk : ∀ o, opk = some o → ShapeId o)
    (h : DY.Libsignal.PQXDH.bobAgreement ikB spk pqsk opk ikA ek ct = some keys) :
    HsKeysOk ct keys := by
  dsimp only [DY.Libsignal.PQXDH.bobAgreement, Option.pure_def] at h
  injection h with hkeys; subst hkeys
  refine ⟨_, _, _, _, opk.map (agree ek ·), ?_, rfl, dhHole_agree hspk,
    dhHole_agree hikB, dhHole_agree hspk, fun d hd => ?_⟩
  · rcases hdec : DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap pqsk ct) with _ | ss
    · exact .inr ⟨pqsk, rfl⟩
    · obtain ⟨e, hct, rfl⟩ := Symbolic.Swarm.CREF.TR.kemDecap_eq_some_iff pqsk ct ss hdec
      exact .inl ⟨_, e, hct, rfl⟩
  · rcases opk with _ | o
    · cases hd
    · injection hd with hd; subst hd; exact dhHole_agree (hopk o rfl)

/-! ## `MoveEntryWP` Instantiation -/

private def spSpec (T : ExecTrace) : EntrySpec where
  Bound tr := tr ≤ T
  PTR _ _ _ st := SpState (LoggedIkmR T) st
  PPQ _ _ _ st := PQSkOk st
  PEv _ _ ev := PQEvOk ev
  bound_le hle hT := DY.Trace.le_trans _ _ _ hle hT
  ptr_mono {_ _} _ {_ _ _} h := h
  ppq_mono {_ _} _ {_ _ _} h := h
  pev_mono {_ _} _ {_ _} h := h

def TraceSpOk (T tr : ExecTrace) : Prop := (spSpec T).TraceOk tr

private theorem spHooks (T : ExecTrace) : MoveHooks (spSpec T) :=
  { nonReg := fun _ _ hne _ p ik vk h heq => (hne p ik vk h heq).elim
    aliceStart := fun tr a b idStateIdx regIdxB bh =>
      TracefulAt.aliceStart_of (fun _ _ hne _ p ik vk h heq => (hne p ik vk h heq).elim) a b idStateIdx regIdxB bh
        fun ikA _ _ o tr₆ _ _ hppq _ _ _ _ _ _ _ hag _ hle68 hat6 _ hB => by
          have hlog : LoggedPQEv T (.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys) :=
            ⟨_, _, at?_of_le (DY.Trace.le_trans _ _ _ hle68 (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) hB)) hat6, rfl⟩
          have ho : HsKeysOk o.ct o.keys := by
            have := hsKeysOk_aliceAgreement (ikB := o.ikB) (spk := o.spk) (pqpk := o.pqpk)
              (opk := o.opk) (entropy := randTerm (tr.length + 1) 32) hppq (shapeId_randTerm32 tr.length)
            rw [hag] at this; exact this
          have hsp := sp_of_hsKeysOk (B := LoggedIkmR T) (c := false) ho fun _ hss => ⟨_, hlog, hss⟩
          have hdhs := shapeId_randTerm32 (tr.length + 2)
          refine ⟨sp_createChain_fst hsp.1 hdhs, sp_createChain_snd hsp.1 hdhs, hdhs, fun c hc => ?_⟩
          simp only [initAliceState, List.mem_singleton] at hc; subst hc; exact hsp.2
    bobStart := fun tr b a kh regIdxA mh pqIdx spqrMsgIdx =>
      TracefulAt.bobStart_of (fun _ _ hne _ p ik vk h heq => (hne p ik vk h heq).elim)
        b a kh regIdxA mh pqIdx spqrMsgIdx
        fun ikB _ opkSk _ _ o msg _ c _ _ spqr' _ tr_bd _ _ hppq_ik _ hppq_spk _ _ hopk_ppq
            _ _ _ _ _ _ _ _ _ hba hhalf hcm _ _ hle_bd ⟨j_bd, hat_bd⟩ hB => by
          have hlog : LoggedPQEv T (.BobDone b a o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys) :=
            ⟨j_bd, _, at?_of_le (DY.Trace.le_trans _ _ _ hle_bd (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) hB)) hat_bd, rfl⟩
          have hhs := hsKeysOk_of_bobAgreement hppq_ik hppq_spk
            (fun op hop => let ⟨_, _, _, hp⟩ := hopk_ppq op hop; hp) hba
          have hsp := sp_of_hsKeysOk (B := LoggedIkmR T) (c := true) hhs fun _ hss => ⟨_, hlog, hss⟩
          unfold recvHalfStep at hhalf; split at hhalf; · cases hhalf
          cases hhalf
          have hrk1 : Sp (LoggedIkmR T) false (createChain o.keys.rk msg.ratchetKey o.spkSk).1 :=
            sp_createChain_fst (b := true) hsp.1 hppq_spk
          have hckr : Sp (LoggedIkmR T) false (createChain o.keys.rk msg.ratchetKey o.spkSk).2 :=
            sp_createChain_snd (b := true) hsp.1 hppq_spk
          have hdhs := shapeId_randTerm32 tr.length
          refine spState_setRecv
            ⟨sp_createChain_fst (b := false) hrk1 hdhs, sp_createChain_snd (b := false) hrk1 hdhs,
              hdhs, fun x hx => ?_⟩ (sp_consumeMessageKey hckr hcm).2 spqr'
          have hx' := List.mem_of_mem_drop hx; simp at hx'; subst hx'; exact hckr
    encrypt := fun _ _ _ _ _ _ _ hst _ _ => ⟨hst.rk, .ckStep1 hst.cks, hst.dhs, hst.recv⟩
    noRatchet := fun _ _ _ _ _ _ _ _ _ spqr' _ _ _ hst _ _ hfind hcm _ _ =>
      spState_setRecv hst (sp_consumeMessageKey (hst.recv _ (List.mem_of_find?_eq_some hfind)) hcm).2 spqr'
    ratchet := fun tr₀ _ _ _ st msg _ c _ _ spqr' _ _ _ hst _ _ _ hhalf hcm _ _ => by
      unfold recvHalfStep at hhalf; split at hhalf; · cases hhalf
      cases hhalf
      have hrk1 := sp_createChain_fst (b := true) (pk := msg.ratchetKey) hst.rk hst.dhs
      have hckr := sp_createChain_snd (b := true) (pk := msg.ratchetKey) hst.rk hst.dhs
      have hdhs := shapeId_randTerm32 tr₀.length
      refine spState_setRecv ⟨sp_createChain_fst (b := false) hrk1 hdhs, sp_createChain_snd (b := false) hrk1 hdhs,
          hdhs, fun x hx => ?_⟩ (sp_consumeMessageKey hckr hcm).2 spqr'
      rcases List.mem_append.mp (List.mem_of_mem_drop hx) with h1 | h2
      · exact hst.recv x h1
      · simp at h2; subst h2; exact hckr
    decryptSkipped := fun _ _ _ _ _ _ _ _ _ _ hst _ _ _ => ⟨hst.rk, hst.cks, hst.dhs, hst.recv⟩ }

theorem traceSpOk_move_next {T tr : ExecTrace} {m : Move} (hT : m.next tr ≤ T)
    (htr : TraceSpOk T tr) : TraceSpOk T (m.next tr) :=
  (spHooks T).move_next (fun _ a b withOpk =>
    TracefulAt.setupAct_of (S := spSpec T) (fun _ p => TracefulAt.registerIdentity_of p
        (fun _ _ _ _ _ _ _ h => by injection h with _ hik; subst hik; exact shapeId_dhPk (shapeId_randTerm32 _))
        (fun _ _ _ => shapeId_randTerm32 _))
      (fun _ b j => TracefulAt.genSignedPrekey_of b j
        (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ => shapeId_randTerm32 _))
      (fun _ b j => TracefulAt.genPQPrekey_of b j (fun _ _ _ _ _ _ _ h => by cases h)
        (fun _ _ _ i S g => shape_randTerm_of_ne_zero i S g _ 64 (by decide)))
      (fun _ b => TracefulAt.genOneTimePrekey_of b
        (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ => shapeId_randTerm32 _))
      a b withOpk) htr hT

theorem traceSpOk_runTrace (r₀ : ProtocolSetup) (ms : List Move) :
    TraceSpOk (runTraceMoves r₀ ms) (runTraceMoves r₀ ms) :=
  (spSpec (runTraceMoves r₀ ms)).runMoves_of (fun _ _ h hT => traceSpOk_move_next hT h)
    (r₀.setupMove :: ms) DY.Trace.nil (EntrySpec.TraceOk.nil _) (DY.Trace.le_refl _)

theorem spState_runTrace {r₀ : ProtocolSetup} {ms : List Move} {st : TRState}
    (hst : st ∈ availableStates r₀ (runTraceMoves r₀ ms)) :
    SpState (LoggedIkmR (runTraceMoves r₀ ms)) st :=
  let ⟨_, _, _, hP⟩ := EntrySpec.TraceOk.of_mem_availableStates (S := spSpec _) (traceSpOk_runTrace r₀ ms) hst; hP

/-! ## Seed uniqueness from peel-local injectivity -/

@[expose] def HonestSkelUniqRk (interpretation : ExternInterpretation) (r₀ : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move) : Prop :=
  ∀ st_s ∈ availableStates r₀ (runTraceMoves r₀ ms), ∀ st₀ ∈ availableStates r₀ (runTraceMoves r₀ ms),
    ∀ (msg₀ : TRSignalMsg) (mkSeed : DY.Bytes),
      (findRecvChain st₀.recv msg₀.ratchetKey = none → ShapeId msg₀.ratchetKey) →
      recvSeed st₀ msg₀ = some mkSeed →
      (gamma' interpretation S g (kdfCk st_s.cks).2).shape = (gamma' interpretation S g mkSeed).shape →
      (kdfCk st_s.cks).2 = mkSeed

open SpineIkm (Peel eq_of_shape_eq_of_spineR_peel) in
theorem seed_eq_of_shape_eq_peel (interpretation : ExternInterpretation) (r₀ : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move) {st_s st₀ : TRState}
    (hst_s : st_s ∈ availableStates r₀ (runTraceMoves r₀ ms))
    (hst₀ : st₀ ∈ availableStates r₀ (runTraceMoves r₀ ms)) {msg₀ : TRSignalMsg} {mkSeed : DY.Bytes}
    (hseed : recvSeed st₀ msg₀ = some mkSeed)
    (hhole : ∀ d₁ d₂ : DY.Bytes, Peel (kdfCk st_s.cks).2 mkSeed d₁ d₂ → DhHole d₁ → DhHole d₂ →
      (gamma' interpretation S g d₁).shape = (gamma' interpretation S g d₂).shape → d₁ = d₂)
    (hbase : ∀ (c c' : Bool) (m₁ m₂ : DY.Bytes), SpineIkm.PeelKdf (kdfCk st_s.cks).2 mkSeed m₁ m₂ →
      LoggedIkmR (runTraceMoves r₀ ms) c m₁ → LoggedIkmR (runTraceMoves r₀ ms) c' m₂ → (c ^^ c') = true →
      (gamma' interpretation S g m₁).shape = (gamma' interpretation S g m₂).shape → m₁ = m₂)
    (hshape : (gamma' interpretation S g (kdfCk st_s.cks).2).shape = (gamma' interpretation S g mkSeed).shape) :
    (kdfCk st_s.cks).2 = mkSeed :=
  eq_of_shape_eq_of_spineR_peel hhole hbase (.ckStep2 (spState_runTrace hst_s).cks)
    (sp_of_recvSeed (spState_runTrace hst₀) hseed) .refl hshape rfl

end Symbolic.Swarm.CREF.TR.G1.Spine
