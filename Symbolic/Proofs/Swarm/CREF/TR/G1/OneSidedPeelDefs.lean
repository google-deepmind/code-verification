/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Symbolic.Proofs.Swarm.CREF.Stage1Kyber -- shake: keep
import DY.Bytes.Basic
import DY.Bytes.AttackerKnowledge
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
import DY.EquationalTheory.Literal
import DY.EquationalTheory.Concat
import DY.EquationalTheory.KdfExtract
import DY.EquationalTheory.DiffieHellman
import DY.EquationalTheory.Sign
import Symbolic.Specifications.Model.EquationalTheory.Kem
import Symbolic.Specifications.Model.EquationalTheory.Spqr
import Symbolic.Specifications.Model.EquationalTheory.SymEnc
import Symbolic.Specifications.Model.EquationalTheory.Trunc
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
import Symbolic.Specifications.Model.EquationalTheory.X25519
public import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTR -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp
import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.DyWP.CompStepWP
import Symbolic.Proofs.Swarm.CREF.GammaBridge
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepMac
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import Symbolic.Proofs.Swarm.SharedLowHelpers
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# Shape Inversions and KEM Ciphertext Closure

Proves `gamma'`-shape inversion for `Concat`- and `Dh`-headed terms (`concat_shape_eq_inv`,
`dhPack_shape_eq_inv`) together with the `CtClosed` invariant for attacker-known KEM ciphertexts,
shared secrets, and implicit-rejection keys on reachable composed traces.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1.Spine

open Symbolic.Proofs.DyWP.CompStepWP (preserves_logEvent_tr)

cref_open
open DY.DiffieHellman
open CryptoProofLib.Refinement (ExternInterpretation)

/-! ## `Concat`- and `Dh`-headed shape inversions -/

@[expose] def ConcatViewMotive (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (sh_l sh_r : DY.Bytes)
    (u : DY.Bytes) : Prop :=
  DY.Bytes.view? (gamma' i S g u).shape DY.Concat.Concat.SubF = some { lhs := sh_l, rhs := sh_r } →
    ∃ l r : DY.Bytes, u = Concat.concat l r ∧ (gamma' i S g l).shape = sh_l ∧ (gamma' i S g r).shape = sh_r

@[expose] def DhViewMotive (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (sh_pk sh_sk : DY.Bytes)
    (u : DY.Bytes) : Prop :=
  DY.Bytes.view? (gamma' i S g u).shape DY.DiffieHellman.Dh.SubF = some { pk := sh_pk, sk := sh_sk } →
    ∃ pk₀ sk₀ : DY.Bytes, u = (({ pk := pk₀, sk := sk₀ } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack) ∧
      (gamma' i S g pk₀).shape = sh_pk ∧ (gamma' i S g sk₀).shape = sh_sk

theorem view?_concat_shape_eq_some_inv (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (u sh_l sh_r : DY.Bytes) : ConcatViewMotive i S g sh_l sh_r u :=
  Symbolic.Swarm.CREF.gamma'_view?_concat_shape_inv i S g u sh_l sh_r

/-- If `u` has the shape of `concat l₁ r₁`, then `u = concat l₀ r₀` with matching child shapes. -/
theorem concat_shape_eq_inv (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) {u l₁ r₁ : DY.Bytes}
    (hsh : (gamma' i S g u).shape = (gamma' i S g (Concat.concat l₁ r₁)).shape) :
    ∃ l₀ r₀ : DY.Bytes, u = Concat.concat l₀ r₀ ∧ (gamma' i S g l₀).shape = (gamma' i S g l₁).shape ∧
      (gamma' i S g r₀).shape = (gamma' i S g r₁).shape := by
  have hview : DY.Bytes.view? (gamma' i S g u).shape DY.Concat.Concat.SubF =
      some { lhs := (gamma' i S g l₁).shape, rhs := (gamma' i S g r₁).shape } := by
    rw [hsh, Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr]
    exact DY.BytesView.view_pack (SubF := DY.Concat.Concat.SubF) _
  exact view?_concat_shape_eq_some_inv i S g u _ _ hview

theorem view?_dhPack_shape_eq_some_inv_c (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (u sh_pk sh_sk : DY.Bytes) : DhViewMotive i S g sh_pk sh_sk u :=
  Symbolic.Swarm.CREF.gamma'_view?_dh_shape_inv i S g u sh_pk sh_sk

theorem shape_dhPack_c (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (p s : DY.Bytes) :
    (gamma' i S g (({ pk := p, sk := s } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack)).shape =
      ({ pk := (gamma' i S g p).shape, sk := (gamma' i S g s).shape } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by
  unfold gamma'; show ((({ pk := p, sk := s } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack).rec (concretizeAll i S g)).shape = _
  rw [DY.Bytes.rec_eq (concretizeDh i) (concretizeAll i S g)]; rfl

/-- If `u` has the shape of the `Dh` pack `{p₁, s₁}`, then `u` is a `Dh` pack with matching child
shapes. -/
theorem dhPack_shape_eq_inv (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) {u p₁ s₁ : DY.Bytes}
    (hsh : (gamma' i S g u).shape =
      (gamma' i S g (({ pk := p₁, sk := s₁ } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack)).shape) :
    ∃ pk₀ sk₀ : DY.Bytes, u = (({ pk := pk₀, sk := sk₀ } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack) ∧
      (gamma' i S g pk₀).shape = (gamma' i S g p₁).shape ∧
      (gamma' i S g sk₀).shape = (gamma' i S g s₁).shape := by
  have hview : DY.Bytes.view? (gamma' i S g u).shape DY.DiffieHellman.Dh.SubF =
      some { pk := (gamma' i S g p₁).shape, sk := (gamma' i S g s₁).shape } := by
    rw [hsh, shape_dhPack_c]
    exact DY.BytesView.view_pack (SubF := DY.DiffieHellman.Dh.SubF) _
  exact view?_dhPack_shape_eq_some_inv_c i S g u _ _ hview

/-! ## KEM ciphertext and shared-secret provenance (`CtClosed`) -/

section Stage1CtClosed

open DY DY.Comparse
open DY.Libsignal.TripleRatchet (TRState TREvent TRSignalMsg RecvChain SessionInfo KeyDir
  KeyComponent computeMac findRecvChain setRecvChain recvChainFor consumeMessageKey kdfCk)
open DY.Libsignal.PQXDH (PQXDHState PQXDHEvent HandshakeKeys BundleHandles BobKeyHandles
  PreKeyMsgHandles opkUsedB registerIdentity registerCorruptIdentity genSignedPrekey
  genPQPrekey genOneTimePrekey compromiseIK compromiseSPK compromisePQSPK compromiseOPK invertDH
  invertKEM)
open Symbolic.Swarm.COMPOSED
open Symbolic.Swarm.COMPOSED.CompInv
open Symbolic.Swarm.COMPOSED.CompPresPQXDH
open Symbolic.Swarm.CREF.Stage1Kyber
open Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

/-- Specification for `CtClosed`: tracks provenance of `PQKem.Encap`, `PQKem.SharedSecret`, and
`PQKem.RejKey` nodes reachable through destructible wrappers. -/
abbrev ctClosedSpec : SafeSpec where
  PEncap T x :=
    x.entropy.AttackerKnows T ∨ ∃ t a b ikA ikB spk pqpk opk ek ct keys,
      T.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) (t + 5) ∧
      x.pk = pqpk ∧ x.entropy = randTerm (t + 1) 32
  PKemSS T x :=
    x.entropy.AttackerKnows T ∨ ∃ t a b ikA ikB spk pqpk opk ek ct keys,
      T.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) (t + 5) ∧
      x.pk = pqpk ∧ x.entropy = randTerm (t + 1) 32
  PRejKey T sk ct := sk.AttackerKnows T ∧ ct.AttackerKnows T
  encap_mono hle h := h.elim (fun ha => .inl (DY.Bytes.AttackerKnows_le _ _ _ hle ha))
    (fun ⟨t, a, b, ikA, ikB, spk, pqpk, opk, ek, ct, keys, hev, hpk, he⟩ =>
      .inr ⟨t, a, b, ikA, ikB, spk, pqpk, opk, ek, ct, keys, evAt_mono hle hev, hpk, he⟩)
  kemSS_mono hle h := h.elim (fun ha => .inl (DY.Bytes.AttackerKnows_le _ _ _ hle ha))
    (fun ⟨t, a, b, ikA, ikB, spk, pqpk, opk, ek, ct, keys, hev, hpk, he⟩ =>
      .inr ⟨t, a, b, ikA, ikB, spk, pqpk, opk, ek, ct, keys, evAt_mono hle hev, hpk, he⟩)
  rejKey_mono hle h := ⟨DY.Bytes.AttackerKnows_le _ _ _ hle h.1, DY.Bytes.AttackerKnows_le _ _ _ hle h.2⟩
  encap_ak _ he := .inl he
  kemSS_ak _ he := .inl he
  kemDecap_ok h := h
  rejKey_ak hsk hct := ⟨hsk, hct⟩

/-- Provenance of `PQKem.Encap`, `PQKem.SharedSecret`, and `PQKem.RejKey` nodes reachable through
destructible wrappers in `AttackerKnows T`. -/
abbrev CtClosed : ExecTrace → DY.Bytes → Prop := SafeTerm ctClosedSpec

theorem CtClosed.mono {T T' : ExecTrace} (hle : T ≤ T') {b : DY.Bytes} (h : CtClosed T b) : CtClosed T' b :=
  SafeTerm.mono h hle

private theorem ctClosedReachSpec : SafeReachSpec ctClosedSpec :=
  SafeReachSpec.ofTrueKdf (hkdf_all := fun _ _ _ => trivial) (hencrypt_mac := fun _ _ _ _ _ _ _ _ hmac _ => by
      rw [hmac, computeMac]; exact .trunc8 trivial)
    (halice_ct := fun {tr _ a b ikA ikB spk pqpk opk ek ct keys} had6 hct => by
      rw [hct]
      exact .encap { pk := pqpk, entropy := randTerm (tr.length + 1) 32 }
        (.inr ⟨tr.length, a, b, ikA, ikB, spk, pqpk, opk, ek, ct, keys, had6, rfl, rfl⟩))

private structure BobDoneAkInv (tr : ExecTrace) : Prop where
  pqSkPkAk : ∀ b sk idx, CompTrace.PQXDHStoredAt tr b { kind := .pqPrekey, sk := sk } idx →
    (DY.PQKem.kemPk sk).AttackerKnows tr
  bobDoneAk : ∀ b a ikB ikA spk pqpk opk ek ct keys i,
    tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i →
      ct.AttackerKnows tr ∧ pqpk.AttackerKnows tr

private theorem BobDoneAkInv.append_other {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace}
    (hc : BobDoneAkInv tr) (e : E)
    (hpq : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option CompTrace.PQXDHStEntry) = none)
    (hev : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = none) :
    BobDoneAkInv (tr.append e) :=
  let hle := Trace.append_le tr e
  ⟨fun b sk idx hst => DY.Bytes.AttackerKnows_le _ _ _ hle (hc.pqSkPkAk b sk idx (CompTrace.pqxdhStoredAt_append_other hpq hst)),
   fun b a ikB ikA spk pqpk opk ek ct keys i h =>
     let ⟨h1, h2⟩ := hc.bobDoneAk b a ikB ikA spk pqpk opk ek ct keys i (eventLoggedAt_append_other h hev)
     ⟨DY.Bytes.AttackerKnows_le _ _ _ hle h1, DY.Bytes.AttackerKnows_le _ _ _ hle h2⟩⟩

private theorem BobDoneAkInv.append_st_nonPq {tr : ExecTrace} (hc : BobDoneAkInv tr)
    (me : Participant) (st : PQXDHState) (hnp : st.kind ≠ .pqPrekey) :
    BobDoneAkInv (tr.append (StE me st)) := by
  have hle : tr ≤ tr.append (StE me st) := Trace.append_le tr _
  refine ⟨fun b sk idx hst => ?_, fun b a ikB ikA spk pqpk opk ek ct keys i h =>
    let ⟨h1, h2⟩ := hc.bobDoneAk b a ikB ikA spk pqpk opk ek ct keys i (eventLoggedAt_append_other h rfl)
    ⟨DY.Bytes.AttackerKnows_le _ _ _ hle h1, DY.Bytes.AttackerKnows_le _ _ _ hle h2⟩⟩
  rcases CompTrace.pqxdhStoredAt_append_same hst with ⟨_, hst'⟩ | ⟨_, _, hEq⟩
  · exact DY.Bytes.AttackerKnows_le _ _ _ hle (hc.pqSkPkAk b sk idx hst')
  · subst hEq; exact absurd rfl hnp

private theorem BobDoneAkInv.append_ev_nonBob {tr : ExecTrace} (hc : BobDoneAkInv tr)
    (ev : PQXDHEvent) (hnb : ∀ b a ikB ikA spk pqpk opk ek ct keys, ev ≠ .BobDone b a ikB ikA spk pqpk opk ek ct keys) :
    BobDoneAkInv (tr.append (EvE ev)) := by
  have hle : tr ≤ tr.append (EvE ev) := Trace.append_le tr _
  refine ⟨fun b sk idx hst => DY.Bytes.AttackerKnows_le _ _ _ hle (hc.pqSkPkAk b sk idx (CompTrace.pqxdhStoredAt_append_other rfl hst)),
    fun b a ikB ikA spk pqpk opk ek ct keys i hev => ?_⟩
  rcases eventLoggedAt_append_ev_iff.mp hev with ⟨_, hev'⟩ | ⟨_, hEq⟩
  · obtain ⟨h1, h2⟩ := hc.bobDoneAk b a ikB ikA spk pqpk opk ek ct keys i hev'
    exact ⟨DY.Bytes.AttackerKnows_le _ _ _ hle h1, DY.Bytes.AttackerKnows_le _ _ _ hle h2⟩
  · exact absurd hEq (hnb b a ikB ikA spk pqpk opk ek ct keys)

private theorem BobDoneAkInv.append_ev_bobDone {tr : ExecTrace} (hc : BobDoneAkInv tr)
    (b a : Participant) (ikB ikA spk pqpk : DY.Bytes) (opk : Option DY.Bytes)
    (ek ct : DY.Bytes) (keys : HandshakeKeys) (hct : ct.AttackerKnows tr) (hpq : pqpk.AttackerKnows tr) :
    BobDoneAkInv (tr.append (EvE (.BobDone b a ikB ikA spk pqpk opk ek ct keys))) := by
  have hle : tr ≤ tr.append (EvE (.BobDone b a ikB ikA spk pqpk opk ek ct keys)) := Trace.append_le tr _
  refine ⟨fun p sk idx hst => DY.Bytes.AttackerKnows_le _ _ _ hle (hc.pqSkPkAk p sk idx (CompTrace.pqxdhStoredAt_append_other rfl hst)),
    fun b' a' ikB' ikA' spk' pqpk' opk' ek' ct' keys' i hev => ?_⟩
  rcases eventLoggedAt_append_ev_iff.mp hev with ⟨_, hev'⟩ | ⟨_, hEq⟩
  · obtain ⟨h1, h2⟩ := hc.bobDoneAk b' a' ikB' ikA' spk' pqpk' opk' ek' ct' keys' i hev'
    exact ⟨DY.Bytes.AttackerKnows_le _ _ _ hle h1, DY.Bytes.AttackerKnows_le _ _ _ hle h2⟩
  · injection hEq with _ _ _ _ _ hpqEq _ _ hctEq _; subst hpqEq hctEq
    exact ⟨DY.Bytes.AttackerKnows_le _ _ _ hle hct, DY.Bytes.AttackerKnows_le _ _ _ hle hpq⟩

private theorem pres_with_le {Inv : ExecTrace → Prop} {α : Type} {x : Traceful α}
    (hx : CompTrace.Preserves Inv x) (tr0 : ExecTrace) :
    CompTrace.Preserves (fun t => Inv t ∧ tr0 ≤ t) x :=
  fun t ⟨hI, hle⟩ => ⟨hx t hI, Trace.le_trans tr0 t _ hle (x.run t).2.property⟩

private theorem bobDoneAkInv_of_reachable {tr : ExecTrace} (hr : ReachableTrace tr) : BobDoneAkInv tr := by
  induction hr with
  | Base =>
    exact ⟨fun _ _ _ h => by unfold CompTrace.PQXDHStoredAt at h; rw [Trace.at?_eq_some] at h; exact False.elim (DY.Trace.nil_length_not_lt _ h.1),
           fun _ _ _ _ _ _ _ _ _ _ _ h => by rw [DY.Trace.EventLoggedAt_eq_1, Trace.at?_eq_some] at h; exact False.elim (DY.Trace.nil_length_not_lt _ h.1)⟩
  | Step input hPre _ hc =>
    have hNet : ∀ t m, BobDoneAkInv t → BobDoneAkInv (t.append (NetE m)) := fun _ m h => h.append_other (NetE m) rfl rfl
    have hRnd : ∀ t n, BobDoneAkInv t → BobDoneAkInv (t.append (RndE n)) := fun _ n h => h.append_other (RndE n) rfl rfl
    have hTrEv : ∀ t e, BobDoneAkInv t → BobDoneAkInv (t.append (TREvE e)) := fun _ e h => h.append_other (TREvE e) rfl rfl
    have hCEv : ∀ t e, BobDoneAkInv t → BobDoneAkInv (t.append (CEvE e)) := fun _ e h => h.append_other (CEvE e) rfl rfl
    have hTrSt : ∀ t p s, BobDoneAkInv t → BobDoneAkInv (t.append (TRStE p s)) := fun _ p s h => h.append_other (TRStE p s) rfl rfl
    have hPqEv : ∀ {e}, (∀ b a ikB ikA spk pqpk opk ek ct keys, e ≠ .BobDone b a ikB ikA spk pqpk opk ek ct keys) →
        ∀ t, BobDoneAkInv t → BobDoneAkInv (t.append (CompTrace.PQEvE e)) := fun hnb _ h => h.append_ev_nonBob _ hnb
    have hPqSt : ∀ {s : PQXDHState}, s.kind ≠ .pqPrekey →
        ∀ t p, BobDoneAkInv t → BobDoneAkInv (t.append (CompTrace.PQStE p s)) := fun hnp _ p h => h.append_st_nonPq p _ hnp
    refine CompTrace.Preserves.composed_step (hNet := fun m _ _ h => hNet _ m h)
      (hRegId := Symbolic.Proofs.DyWP.CompStepWP.preserves_registerIdentity hNet hRnd
        (fun _ _ _ _ => hPqEv (by intros; rintro ⟨⟩) _) (fun _ p _ => hPqSt (fun h => by cases h) _ p))
      (hRegCorrupt := Symbolic.Proofs.DyWP.CompStepWP.preserves_registerCorruptIdentity
        (fun _ _ _ _ => hPqEv (by intros; rintro ⟨⟩) _) (fun _ _ _ => hPqEv (by intros; rintro ⟨⟩) _))
      (hGenSpk := Symbolic.Proofs.DyWP.CompStepWP.preserves_genSignedPrekey hNet hRnd
        (fun _ _ _ => hPqEv (by intros; rintro ⟨⟩) _) (fun _ b _ => hPqSt (fun h => by cases h) _ b))
      (hGenPq := fun b idIdx tr h => by
        unfold genPQPrekey; refine bind_getKey_at b idIdx .identity tr h fun ikSk _ => ?_
        have hst_bind : ∀ {S α : Type} [ExecTraceTypes.Has (PersistentLocalState.State.ExecEntryT S)]
            (p : Participant) (s : S) (k : Nat → Traceful α) (t : ExecTrace),
            ((PersistentLocalState.storeLocalState p s >>= k).run t).2.val =
              ((k t.length).run (t.append (⟨⟨p, s⟩⟩ : PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState S)))).2.val :=
          fun p s k t => by
            simp only [DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1]
            rw [CompTrace.run_bind_snd, Traceful.run_mk]
        rw [CompTrace.run_genRand_bind_snd, CompTrace.run_genRand_bind_snd, CompPresTRExp.run_logEvent_bind_snd,
          hst_bind, CompPresTRExp.run_sendMessage_bind_snd, CompPresTRExp.run_sendMessage_bind_snd, Traceful.run_pure]
        let sk := Symbolic.Swarm.COMPOSED.CompKeyInversion.rnd tr.length 64
        let pk := DY.PQKem.kemPk sk
        let tr3 := ((tr.append (RndE 64)).append (RndE 64)).append (EvE (.PQPrekeyPublished b pk))
        let tr4 := tr3.append (StE b { kind := .pqPrekey, sk := sk }); let tr5 := tr4.append (NetE pk)
        have hc3 : BobDoneAkInv tr3 := ((h.append_other (RndE 64) rfl rfl).append_other (RndE 64) rfl rfl).append_ev_nonBob _ (by intros; rintro ⟨⟩)
        have hle35 : tr3 ≤ tr5 := Trace.le_trans tr3 tr4 tr5 (Trace.append_le tr3 _) (Trace.append_le tr4 _)
        have hpk5 : pk.AttackerKnows tr5 :=
          DY.Bytes.AttackerKnows.prove_from_base pk tr5 ((CompTrace.baseAttackerKnows_append_net tr4 pk pk).mpr (.inl rfl))
        have hc5 : BobDoneAkInv tr5 :=
          ⟨fun p sk' idx hst => by
            rcases CompTrace.pqxdhStoredAt_append_same (CompTrace.pqxdhStoredAt_append_other rfl hst) with ⟨_, hst3⟩ | ⟨_, _, hEq⟩
            · exact DY.Bytes.AttackerKnows_le _ _ _ hle35 (hc3.pqSkPkAk p sk' idx hst3)
            · injection hEq with _ hsk; subst hsk; exact hpk5,
           fun b' a' ikB' ikA' spk' pqpk' opk' ek' ct' keys' i hev =>
            let ⟨h1, h2⟩ := hc3.bobDoneAk b' a' ikB' ikA' spk' pqpk' opk' ek' ct' keys' i (eventLoggedAt_append_other (eventLoggedAt_append_other hev rfl) rfl)
            ⟨DY.Bytes.AttackerKnows_le _ _ _ hle35 h1, DY.Bytes.AttackerKnows_le _ _ _ hle35 h2⟩⟩
        exact hc5.append_other (NetE _) rfl rfl)
      (hGenOpk := Symbolic.Proofs.DyWP.CompStepWP.preserves_genOneTimePrekey hNet hRnd
        (fun _ _ _ => hPqEv (by intros; rintro ⟨⟩) _) (fun _ b _ => hPqSt (fun h => by cases h) _ b))
      (hAliceStart := Symbolic.Proofs.DyWP.CompStepWP.preserves_aliceStart hNet hRnd
        (fun _ _ _ _ _ _ _ _ _ _ _ => hPqEv (by intros; rintro ⟨⟩) _) hTrEv hCEv hTrSt)
      (hBobStart := fun b a kh regIdxA mh pqIdx spqrMsgIdx tr h => by
        unfold bobStart
        refine CompTrace.bind_bobHandshake_at b a kh regIdxA mh.ek mh.ct tr h
          fun sB sS sQ o ikA _ ek ct _ keys _ _ hstQ _ _ _ hctNet _ _ => ?_
        dsimp only
        have hctAk0 : ct.AttackerKnows tr := DY.Bytes.AttackerKnows.prove_from_base ct tr hctNet.baseAttackerKnows
        have hpqAk0 : (DY.PQKem.kemPk sQ).AttackerKnows tr := h.pqSkPkAk b sQ kh.pqspk hstQ
        suffices hStep : CompTrace.Preserves (fun t => BobDoneAkInv t ∧ tr ≤ t) _ from (hStep tr ⟨h, Trace.le_refl tr⟩).1
        have hDec : ∀ st0 msg, CompTrace.Preserves BobDoneAkInv (DY.Libsignal.TripleRatchet.decryptInMemory st0 msg pqIdx spqrMsgIdx) := fun st0 msg => by
          unfold DY.Libsignal.TripleRatchet.decryptInMemory
          refine CompTrace.Preserves.bind (Symbolic.Proofs.DyWP.CompStepWP.preserves_ensureReceiverChain hRnd _ _) fun ⟨_, _, _⟩ => ?_
          dsimp only; split
          · split
            · exact CompTrace.Preserves.bind (Symbolic.Proofs.DyWP.CompStepWP.preserves_sendMessage hNet _) fun _ =>
                CompTrace.Preserves.bind (CompTrace.Preserves.receiveMessage pqIdx) fun _ =>
                CompTrace.Preserves.bind (CompTrace.Preserves.verifyMacAndDecrypt _ _ _ _) fun _ => CompTrace.Preserves.pure _
            · exact CompTrace.Preserves.failure
          · exact CompTrace.Preserves.failure
        refine CompTrace.Preserves.bind (pres_with_le (CompTrace.Preserves.receiveSignalMsg mh.msg) tr) fun msg =>
          CompTrace.Preserves.bind (pres_with_le (hDec _ msg) tr) fun pending => ?_
        have hLR : CompTrace.Preserves BobDoneAkInv (pending.logRatchet b) := by
          unfold DY.Libsignal.TripleRatchet.PendingDecrypt.logRatchet; split
          · exact CompTrace.Preserves.bind (preserves_logEvent_tr (hTrEv · _)) fun _ =>
              preserves_logEvent_tr (hTrEv · _)
          · exact CompTrace.Preserves.pure ()
        have hCm : CompTrace.Preserves BobDoneAkInv (pending.commit b none) := by
          unfold DY.Libsignal.TripleRatchet.PendingDecrypt.commit
          exact CompTrace.Preserves.bind CompTrace.Preserves.traceLength fun _ =>
            CompTrace.Preserves.bind (Symbolic.Proofs.DyWP.CompStepWP.preserves_logSkippedKeys hTrEv _ _ _ _ _ _ _) fun _ =>
            CompTrace.Preserves.bind (preserves_logEvent_tr (hTrEv · _)) fun _ =>
            Symbolic.Proofs.DyWP.CompStepWP.preserves_logMessageKeyAndStore hTrEv hTrSt _ _ _ _ _ _ _ _ _
        have htail : ∀ (opkOpt : Option DY.Bytes), CompTrace.Preserves (fun t => BobDoneAkInv t ∧ tr ≤ t) (do
            let doneIdx ← DY.Libsignal.TripleRatchet.traceLength
            ProtocolEvent.logEvent (PQXDHEvent.BobDone b a (DiffieHellman.dhPk sB) ikA (DiffieHellman.dhPk sS) (DY.PQKem.kemPk sQ) opkOpt ek ct keys)
            pending.logRatchet b
            ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (pending.st.sessionInfo b) doneIdx)
            pending.commit b) := fun _ =>
          CompTrace.Preserves.bind (pres_with_le CompTrace.Preserves.traceLength tr) fun _ =>
          CompTrace.Preserves.bind (Symbolic.Proofs.DyWP.CompStepWP.preserves_logEvent_pq fun t ⟨ht, hle⟩ =>
            ⟨ht.append_ev_bobDone b a _ ikA _ _ _ ek ct keys
              (DY.Bytes.AttackerKnows_le _ _ _ hle hctAk0) (DY.Bytes.AttackerKnows_le _ _ _ hle hpqAk0),
             Trace.le_trans tr t _ hle (Trace.append_le t _)⟩) fun _ =>
          CompTrace.Preserves.bind (pres_with_le hLR tr) fun _ =>
          CompTrace.Preserves.bind (pres_with_le (Symbolic.Proofs.DyWP.CompStepWP.preserves_logEvent_c (hCEv · _)) tr) fun _ =>
          pres_with_le hCm tr
        cases o.map DiffieHellman.dhPk with
        | none => exact htail none
        | some opk =>
          exact CompTrace.Preserves.bind (pres_with_le (CompTrace.Preserves.guardTrace _) tr) fun _ =>
            CompTrace.Preserves.bind (pres_with_le (Symbolic.Proofs.DyWP.CompStepWP.preserves_logEvent_pq (hPqEv (by intros; rintro ⟨⟩))) tr) fun _ => htail (some opk))
      (hMsgEnc := Symbolic.Proofs.DyWP.CompStepWP.preserves_messageEncrypt hNet hRnd hTrEv hTrSt)
      (hMsgEncAbort := Symbolic.Proofs.DyWP.CompStepWP.preserves_messageEncryptAbort hRnd)
      (hMsgDec := Symbolic.Proofs.DyWP.CompStepWP.preserves_messageDecrypt hNet hRnd hTrEv hTrSt)
      (hMsgDecSkip := Symbolic.Proofs.DyWP.CompStepWP.preserves_messageDecryptSkipped hNet hTrEv hTrSt)
      (hExpKey := Symbolic.Proofs.DyWP.CompStepWP.preserves_exposeKey hNet hTrEv)
      (hExpSpqr := Symbolic.Proofs.DyWP.CompStepWP.preserves_exposeSpqr hNet hTrEv)
      (hExpSkip := Symbolic.Proofs.DyWP.CompStepWP.preserves_exposeSkipped hNet hTrEv)
      (hCompIk := Symbolic.Proofs.DyWP.CompStepWP.preserves_compromiseIK hNet (fun _ _ _ => hPqEv (by intros; rintro ⟨⟩) _))
      (hCompSpk := Symbolic.Proofs.DyWP.CompStepWP.preserves_compromiseSPK hNet (fun _ _ _ => hPqEv (by intros; rintro ⟨⟩) _))
      (hCompPq := Symbolic.Proofs.DyWP.CompStepWP.preserves_compromisePQSPK hNet (fun _ _ _ => hPqEv (by intros; rintro ⟨⟩) _))
      (hCompOpk := Symbolic.Proofs.DyWP.CompStepWP.preserves_compromiseOPK hNet (fun _ _ _ => hPqEv (by intros; rintro ⟨⟩) _))
      (hBreakDh := Symbolic.Proofs.DyWP.CompStepWP.preserves_breakDH (hPqEv (by intros; rintro ⟨⟩)))
      (hBreakKem := Symbolic.Proofs.DyWP.CompStepWP.preserves_breakKEM (hPqEv (by intros; rintro ⟨⟩)))
      (hInvDh := Symbolic.Proofs.DyWP.CompStepWP.preserves_invertDH hNet)
      (hInvKem := Symbolic.Proofs.DyWP.CompStepWP.preserves_invertKEM hNet)
      input _ hPre hc

structure CtClosedCoreInv (tr : ExecTrace) : Prop where
  baseClosed : ∀ b, tr.BaseAttackerKnows b → CtClosed tr b
  spqrClosed : ∀ me st idx, TRStoredAt tr me st idx → CtClosed tr st.spqr
  pqSkPkAk : ∀ b sk idx, CompTrace.PQXDHStoredAt tr b { kind := .pqPrekey, sk := sk } idx →
    (DY.PQKem.kemPk sk).AttackerKnows tr
  bobDoneAk : ∀ b a ikB ikA spk pqpk opk ek ct keys i,
    tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i →
      ct.AttackerKnows tr ∧ pqpk.AttackerKnows tr

theorem ctClosedCoreInv_of_reachable {tr : ExecTrace} (hr : ReachableTrace tr) : CtClosedCoreInv tr :=
  let hs := safeInv_of_reachable ctClosedReachSpec hr
  let hb := bobDoneAkInv_of_reachable hr
  ⟨hs.baseSafe, hs.spqrSafe, hb.pqSkPkAk, hb.bobDoneAk⟩

/-- On any reachable composed trace `T`, every attacker-known term satisfies `CtClosed T`. -/
theorem ctClosed_of_attackerKnows_reachable {T : ExecTrace} (hT : ReachableTrace T)
    {b : DY.Bytes} (hAK : b.AttackerKnows T) : CtClosed T b :=
  safeTerm_of_attackerKnows_reachable ctClosedReachSpec hT hAK

/-- Every `BobDone` event on a reachable trace `T` carries an attacker-known `ct` and `pqpk`. -/
theorem bobDone_ct_pqpk_attackerKnows_of_reachable {T : ExecTrace} (hT : ReachableTrace T)
    {b a : Participant} {ikB ikA spk pqpk : DY.Bytes} {opk : Option DY.Bytes}
    {ek ct : DY.Bytes} {keys : HandshakeKeys} {idx : Nat}
    (hev : T.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) idx) :
    ct.AttackerKnows T ∧ pqpk.AttackerKnows T :=
  (bobDoneAkInv_of_reachable hT).bobDoneAk b a ikB ikA spk pqpk opk ek ct keys idx hev

theorem kemEncap_fst_attackerKnows_inv {T : ExecTrace} (hT : ReachableTrace T)
    {pk e : DY.Bytes} (hk : (DY.PQKem.kemEncap pk e).1.AttackerKnows T) :
    e.AttackerKnows T ∨ ∃ t a b ikA ikB spk pqpk opk ek ct keys,
        T.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) (t + 5) ∧
        pk = pqpk ∧ e = randTerm (t + 1) 32 := by
  have hc := ctClosed_of_attackerKnows_reachable hT hk
  rw [show (DY.PQKem.kemEncap pk e).1 = ({ pk := pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack from rfl] at hc
  exact (safeTerm_encap_iff (S := ctClosedSpec) { pk := pk, entropy := e }).mp hc

theorem kemEncap_snd_attackerKnows_inv {T : ExecTrace} (hT : ReachableTrace T)
    {pk e : DY.Bytes} (hk : (DY.PQKem.kemEncap pk e).2.AttackerKnows T) :
    e.AttackerKnows T ∨ ∃ t a b ikA ikB spk pqpk opk ek ct keys,
        T.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) (t + 5) ∧
        pk = pqpk ∧ e = randTerm (t + 1) 32 := by
  have hc := ctClosed_of_attackerKnows_reachable hT hk
  rw [show (DY.PQKem.kemEncap pk e).2 = ({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack from rfl] at hc
  exact (safeTerm_kemSS_iff (S := ctClosedSpec) { pk := pk, entropy := e }).mp hc

theorem kemRejKey_attackerKnows_iff_of_reachable {T : ExecTrace} (hreach : ReachableTrace T) (sk ct : DY.Bytes) :
    (DY.PQKem.kemRejKey sk ct).AttackerKnows T ↔ sk.AttackerKnows T ∧ ct.AttackerKnows T :=
  ⟨fun hk => (safeTerm_rejKey_iff (S := ctClosedSpec) sk ct).mp (ctClosed_of_attackerKnows_reachable hreach hk),
   fun ⟨hsk, hct⟩ => DY.Bytes.AttackerKnows.prove DY.PQKem.kemRejKey.attackerKnowledge _ T ⟨sk, ct, rfl, hsk, hct⟩⟩

end Stage1CtClosed

end Symbolic.Swarm.CREF.TR.G1.Spine
