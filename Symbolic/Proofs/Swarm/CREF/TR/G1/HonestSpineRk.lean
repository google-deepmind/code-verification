/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSpineRkCore -- proof-setup: allow-public-import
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
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation

/-!
# Provenance-Indexed Honest-Spine Invariant

Proves preservation of `TraceOkR` across PQXDH key management, handshakes, session starts, and
composed moves via `MoveEntryWP`, yielding `traceOkR_move_next`, `traceOkR_runTrace`,
`spStateRk_runTrace`, `spineRk_send_runTrace`, and `spineRk_recvSeed_runTrace`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1.Spine

open DY.Libsignal.PQXDH (errToOption)
open Symbolic.Swarm.COMPOSED.CompTrace (RndE)

cref_open
open DY.DiffieHellman
open DY.Libsignal.TripleRatchet (setRecvChain kdfCk createChain recvHalfStep)
open DY.Libsignal.TripleRatchet
open DY.Libsignal.PQXDH (pqxdhIkm pqxdhKdf agree)
open Symbolic.Swarm.CREF.TR.G1.ShapeModKem (KemLeaf)
open Symbolic.Proofs.DyWP.MoveEntryWP (EntrySpec TracefulAt MoveHooks)

private def spSpecR (T : ExecTrace) : EntrySpec where
  Bound tr := tr ≤ T
  PTR _ j _ st := SpStateRk (LoggedIkmRk T) j st
  PPQ _ j _ st := PQSkAt T j st
  PEv _ _ _ := True
  bound_le hle hT := DY.Trace.le_trans _ _ _ hle hT
  ptr_mono {_ _} _ {_ _ _} h := h
  ppq_mono {_ _} _ {_ _ _} h := h
  pev_mono {_ _} _ {_ _} h := h

private theorem traceOkR_to_spec {T tr : ExecTrace} (h : TraceOkR T tr) :
    (spSpecR T).TraceOk tr := fun j hj => ⟨(h j hj).1, (h j hj).2, fun _ _ => trivial⟩

private theorem traceOkR_of_spec {T tr : ExecTrace} (h : (spSpecR T).TraceOk tr) :
    TraceOkR T tr := fun j hj => ⟨(h j hj).1, (h j hj).2.1⟩

private theorem tracefulF_of_tracefulAt {T : ExecTrace} {k : Nat} {α : Type} {x : Traceful α}
    (hx : ∀ tr : ExecTrace, TracefulAt (spSpecR T) tr (fun _ _ => True) x) :
    TracefulF T k (fun _ _ => True) x :=
  fun _ _ tr _ hT htr => ⟨traceOkR_of_spec (hx tr (traceOkR_to_spec htr) hT).1, fun _ _ => trivial⟩

private theorem tfAt_regR {T : ExecTrace} (tr : ExecTrace) (p : Participant) :
    TracefulAt (spSpecR T) tr (fun _ _ => True) (DY.Libsignal.PQXDH.registerIdentity p) :=
  TracefulAt.registerIdentity_of p (fun _ _ _ => trivial) fun tr₄ h4 hB => by
    subst h4
    have hle2 : (tr.append _).append (Symbolic.Swarm.COMPOSED.CompTrace.PQEvE _) ≤ T :=
      DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
          (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) hB))
    have hl1 : (tr.append (RndE 32)).length = tr.length + 1 := append_length_rk _ _
    exact ⟨tr.length, by simp only [append_length_rk]; omega, rfl,
      show PQEvAt T (tr.length + 1) from hl1 ▸ pqEvAt_of_append_le hle2⟩

private theorem tfAt_spkR {T : ExecTrace} (tr : ExecTrace) (b : Participant) (j : Nat) :
    TracefulAt (spSpecR T) tr (fun _ _ => True) (DY.Libsignal.PQXDH.genSignedPrekey b j) :=
  TracefulAt.genSignedPrekey_of b j (fun _ _ _ => trivial) fun tr₃ h3 hB => by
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

private theorem tfAt_pqR {T : ExecTrace} (tr : ExecTrace) (b : Participant) (j : Nat) :
    TracefulAt (spSpecR T) tr (fun _ _ => True) (DY.Libsignal.PQXDH.genPQPrekey b j) :=
  TracefulAt.genPQPrekey_of b j (fun _ _ _ => trivial) (fun _ _ _ => trivial)

private theorem tfAt_opkR {T : ExecTrace} (tr : ExecTrace) (b : Participant) :
    TracefulAt (spSpecR T) tr (fun _ _ => True) (DY.Libsignal.PQXDH.genOneTimePrekey b) :=
  TracefulAt.genOneTimePrekey_of b (fun _ _ _ => trivial) fun tr₂ h2 hB => by
    subst h2
    have hle2 := DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) hB
    have hl1 : (tr.append (RndE 32)).length = tr.length + 1 := append_length_rk _ _
    exact ⟨tr.length, by simp only [append_length_rk]; omega, rfl,
      show PQEvAt T (tr.length + 1) from hl1 ▸ pqEvAt_of_append_le hle2⟩

theorem tracefulF_registerIdentity {T : ExecTrace} {k : Nat} (p : Participant) :
    TracefulF T k (fun _ _ => True) (DY.Libsignal.PQXDH.registerIdentity p) :=
  tracefulF_of_tracefulAt (fun tr => tfAt_regR tr p)

theorem tracefulF_genSignedPrekey {T : ExecTrace} {k : Nat} (b : Participant) (j : Nat) :
    TracefulF T k (fun _ _ => True) (DY.Libsignal.PQXDH.genSignedPrekey b j) :=
  tracefulF_of_tracefulAt (fun tr => tfAt_spkR tr b j)

theorem tracefulF_genPQPrekey {T : ExecTrace} {k : Nat} (b : Participant) (j : Nat) :
    TracefulF T k (fun _ _ => True) (DY.Libsignal.PQXDH.genPQPrekey b j) :=
  tracefulF_of_tracefulAt (fun tr => tfAt_pqR tr b j)

theorem tracefulF_genOneTimePrekey {T : ExecTrace} {k : Nat} (b : Participant) :
    TracefulF T k (fun _ _ => True) (DY.Libsignal.PQXDH.genOneTimePrekey b) :=
  tracefulF_of_tracefulAt (fun tr => tfAt_opkR tr b)

theorem tracefulF_run_snd {T : ExecTrace} {α : Type} {Q : α → Nat → Prop} {x : Traceful α}
    (hx : TracefulF T 0 Q x) {tr : ExecTrace}
    (hT : ((x >>= fun _ => Pure.pure ()).run tr).2.val ≤ T) (htr : TraceOkR T tr) :
    TraceOkR T ((x >>= fun _ => Pure.pure ()).run tr).2.val :=
  (TracefulF.bind hx (fun _ _ _ _ => TracefulF.pure (Q := fun _ _ => True) fun _ _ => trivial)
    tr.length (Nat.zero_le _) tr rfl hT htr).1

private theorem spHooksR (T : ExecTrace) : MoveHooks (spSpecR T) :=
  { nonReg := fun _ _ _ _ => trivial
    aliceStart := fun tr a b idStateIdx regIdxB bh =>
      TracefulAt.aliceStart_of_full (fun _ _ _ _ => trivial) a b idStateIdx regIdxB bh
        fun ikA _ _ o tr₆ tr₈ hid hppq _ _ _ _ _ _ _ hag hle36 hle68 hat6 hl8 hB => by
          obtain ⟨tᵢ, htᵢ, hikA, hik⟩ := hppq
          dsimp only at hikA; subst hikA
          have hle6T : tr₆ ≤ T := DY.Trace.le_trans _ _ _ hle68 (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) hB)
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
          have hB' : LoggedIkmRk T false _ := ⟨_, hlog, hikm⟩
          have hrk0 : SpineRk (LoggedIkmRk T) false o.keys.rk := hkeys ▸ .hsRk hB'
          have hck0 : SpineRk (LoggedIkmRk T) false o.keys.ck := hkeys ▸ .hsCk hB'
          have htop0 : TopDhSecret o.keys.rk (DY.X25519.normalizeX25519Key o.spk) tᵢ := hkeys ▸ topDhSecret_pqxdh
          have hh := rkHole_false_intro (t₁ := tr.length + 2) htop0 (by omega)
          refine ⟨.rkStep1 hrk0 hh, .rkStep2 hrk0 hh, fun c hc => ?_,
            ⟨tr.length + 2, _, by omega, rfl, topDhSecret_kdfRk⟩⟩
          simp only [initAliceState, List.mem_singleton] at hc; subst hc; exact hck0
    bobStart := fun tr b a kh regIdxA mh pqIdx spqrMsgIdx =>
      TracefulAt.bobStart_of (fun _ _ _ _ => trivial) b a kh regIdxA mh pqIdx spqrMsgIdx
        fun ikB pqsk opkSk _ _ o msg _ c _ _ spqr' _ tr_bd tr_st _ hppq_ik hspk_lt hppq_spk _ _ hopk_ppq
            _ _ _ _ _ _ _ _ _ hba hhalf hcm _ hle_r hle_bd ⟨j_bd, hat_bd⟩ hB => by
          obtain ⟨tᵢ, _, hikB, hik⟩ := hppq_ik; dsimp only at hikB; subst hikB
          obtain ⟨tₛ, htₛ, hspkSk, hspk⟩ := hppq_spk; dsimp only at hspkSk; rw [hspkSk] at hba hhalf ⊢
          have hlog : LoggedPQEv T (.BobDone b a o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys) :=
            ⟨j_bd, _, at?_of_le (DY.Trace.le_trans _ _ _ hle_bd (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) hB)) hat_bd, rfl⟩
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
          have hB' : LoggedIkmRk T true _ := ⟨_, hlog, hck⟩
          have hrk0 : SpineRk (LoggedIkmRk T) true o.keys.rk := hkeys ▸ .hsRk hB'
          have htop0 : TopDhSecret o.keys.rk (DY.X25519.normalizeX25519Key o.ikA) tₛ := hkeys ▸ topDhSecret_pqxdh
          unfold recvHalfStep at hhalf; split at hhalf; · cases hhalf
          cases hhalf
          have hh1 := rkHole_true_intro (pk' := DY.X25519.normalizeX25519Key msg.ratchetKey) htop0
          have hrk1 : SpineRk (LoggedIkmRk T) false (createChain o.keys.rk msg.ratchetKey (randTerm tₛ 32)).1 :=
            .rkStep1 hrk0 hh1
          have hckr : SpineRk (LoggedIkmRk T) false (createChain o.keys.rk msg.ratchetKey (randTerm tₛ 32)).2 :=
            .rkStep2 hrk0 hh1
          have hh2 := rkHole_false_intro (t₁ := tr.length) (topDhSecret_kdfRk (r₀ := o.keys.rk)
            (pk' := DY.X25519.normalizeX25519Key msg.ratchetKey) (t := tₛ)) (by omega)
          have hlen_lt : tr.length < tr_st.length := by
            have := DY.Trace.length_le _ _ (DY.Trace.le_trans _ _ _ hle_r hle_bd)
            rw [append_length_rk] at this; omega
          refine spStateRk_setRecv ⟨.rkStep1 hrk1 hh2, .rkStep2 hrk1 hh2, fun x hx => ?_,
              ⟨tr.length, _, hlen_lt, rfl, topDhSecret_kdfRk⟩⟩
            (spineRk_consumeMessageKey hckr hcm).2 spqr'
          have hx' := List.mem_of_mem_drop hx; simp at hx'; subst hx'; exact hckr
    encrypt := fun _ _ _ _ _ _ hj hst hle _ =>
      let hlt := Nat.lt_of_lt_of_le hj (DY.Trace.length_le _ _ hle)
      let hst' := hst.mono_idx (Nat.le_of_lt hlt)
      ⟨hst'.rk, .ckStep1 hst'.cks, hst'.recv, hst'.dhs⟩
    noRatchet := fun _ _ _ _ _ _ _ _ _ spqr' _ _ hj hst hle _ hfind hcm _ _ =>
      let hlt := Nat.lt_of_lt_of_le hj (DY.Trace.length_le _ _ hle)
      spStateRk_setRecv (hst.mono_idx (Nat.le_of_lt hlt))
        (spineRk_consumeMessageKey (hst.recv _ (List.mem_of_find?_eq_some hfind)) hcm).2 spqr'
    ratchet := fun tr₀ tr₁ _ _ st msg _ c _ _ spqr' _ _ hj hst hle _ _ hhalf hcm _ _ => by
      obtain ⟨t, pk₀', ht, hdhs, htop⟩ := hst.dhs
      unfold recvHalfStep at hhalf; split at hhalf; · cases hhalf
      cases hhalf
      have hh1 : RkHole true st.rk (dh (DY.X25519.normalizeX25519Key msg.ratchetKey) st.dhs) :=
        hdhs ▸ rkHole_true_intro htop
      have hrk1 : SpineRk (LoggedIkmRk T) false (createChain st.rk msg.ratchetKey st.dhs).1 := .rkStep1 hst.rk hh1
      have hckr : SpineRk (LoggedIkmRk T) false (createChain st.rk msg.ratchetKey st.dhs).2 := .rkStep2 hst.rk hh1
      have htop1 : TopDhSecret (createChain st.rk msg.ratchetKey st.dhs).1
          (DY.X25519.normalizeX25519Key msg.ratchetKey) t := hdhs ▸ topDhSecret_kdfRk
      have hh2 := rkHole_false_intro (t₁ := tr₀.length) htop1 (by omega)
      have hlen_lt : tr₀.length < tr₁.length := by
        have := DY.Trace.length_le _ _ hle; rw [append_length_rk] at this; omega
      refine spStateRk_setRecv ⟨.rkStep1 hrk1 hh2, .rkStep2 hrk1 hh2, fun x hx => ?_,
          ⟨tr₀.length, _, hlen_lt, rfl, topDhSecret_kdfRk⟩⟩
        (spineRk_consumeMessageKey hckr hcm).2 spqr'
      rcases List.mem_append.mp (List.mem_of_mem_drop hx) with h1 | h2
      · exact hst.recv x h1
      · simp at h2; subst h2; exact hckr
    decryptSkipped := fun _ _ _ _ _ _ _ _ _ hj hst hle _ _ =>
      let hlt := Nat.lt_of_lt_of_le hj (DY.Trace.length_le _ _ hle)
      let hst' := hst.mono_idx (Nat.le_of_lt hlt)
      ⟨hst'.rk, hst'.cks, hst'.recv, hst'.dhs⟩ }

theorem traceOkR_move_next {T tr : ExecTrace} {m : Move} (hT : m.next tr ≤ T)
    (htr : TraceOkR T tr) : TraceOkR T (m.next tr) :=
  traceOkR_of_spec ((spHooksR T).move_next
    (fun _ a b withOpk => TracefulAt.setupAct_of tfAt_regR tfAt_spkR tfAt_pqR tfAt_opkR a b withOpk)
    (traceOkR_to_spec htr) hT)

theorem traceOkR_runMoves {T : ExecTrace} : ∀ (L : List Move) (tr : ExecTrace), (runMoves L tr).1 ≤ T →
      TraceOkR T tr → TraceOkR T (runMoves L tr).1 := fun L tr hT htr =>
  traceOkR_of_spec ((spSpecR T).runMoves_of
    (fun _ _ h hle => traceOkR_to_spec (traceOkR_move_next hle (traceOkR_of_spec h)))
    L tr (traceOkR_to_spec htr) hT)

theorem traceOkR_runTrace (r₀ : ProtocolSetup) (ms : List Move) :
    TraceOkR (runTraceMoves r₀ ms) (runTraceMoves r₀ ms) :=
  traceOkR_runMoves (r₀.setupMove :: ms) DY.Trace.nil (DY.Trace.le_refl _) (traceOkR_nil _)

theorem spStateRk_of_mem_availableStates {r₀ : ProtocolSetup} {T tr : ExecTrace} (htr : TraceOkR T tr)
    {st : TRState} (hst : st ∈ availableStates r₀ tr) : SpStateRk (LoggedIkmRk T) tr.length st := by
  obtain ⟨j, _, hj, hP⟩ := EntrySpec.TraceOk.of_mem_availableStates (S := spSpecR T) (traceOkR_to_spec htr) hst
  exact hP.mono_idx (Nat.le_of_lt hj)

theorem spStateRk_runTrace {r₀ : ProtocolSetup} {ms : List Move} {st : TRState}
    (hst : st ∈ availableStates r₀ (runTraceMoves r₀ ms)) :
    SpStateRk (LoggedIkmRk (runTraceMoves r₀ ms)) (runTraceMoves r₀ ms).length st :=
  spStateRk_of_mem_availableStates (traceOkR_runTrace r₀ ms) hst

theorem spineRk_send_runTrace {r₀ : ProtocolSetup} {ms : List Move} {st : TRState}
    (hst : st ∈ availableStates r₀ (runTraceMoves r₀ ms)) :
    SpineRk (LoggedIkmRk (runTraceMoves r₀ ms)) true (kdfCk st.cks).2 :=
  .ckStep2 (spStateRk_runTrace hst).cks

theorem spineRk_recvSeed_runTrace {r₀ : ProtocolSetup} {ms : List Move} {st : TRState}
    {msg : TRSignalMsg} {seed : DY.Bytes} (hst : st ∈ availableStates r₀ (runTraceMoves r₀ ms))
    (hseed : recvSeed st msg = some seed) :
    SpineRk (LoggedIkmRk (runTraceMoves r₀ ms)) false seed :=
  spineRk_of_recvSeed (spStateRk_runTrace hst) hseed

end Symbolic.Swarm.CREF.TR.G1.Spine
