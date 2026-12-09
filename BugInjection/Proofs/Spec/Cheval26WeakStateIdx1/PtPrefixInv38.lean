/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.PtPrefixSteps
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.Wire80
public import BugInjection.Proofs.Spec.Common443.CompRX0Decomp
public import BugInjection.Proofs.Spec.Common443.CompRX0Join
public import BugInjection.Proofs.Spec.Common443.CompRX0NBSC38
public import BugInjection.Proofs.Spec.Common443.CompPrefixInvFresh
public import BugInjection.Proofs.Spec.Common443.CompRVariantFree38

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 200000
cref_hide_foreign_instances
namespace Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtPrefixInv38
open CryptoProofLib.Refinement (ExternInterpretation)
open DY DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent)
open Symbolic.BugInjection Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 Symbolic.BugInjection.Proofs.Common443 Symbolic.BugInjection.Proofs.Common443.CompI0Laws Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt
open Symbolic.BugInjection.Proofs.Common443.CompRMemoKnown hiding bytes_rec_gAll
open Symbolic.BugInjection.Proofs.Common443.CompSetupSecrecy Symbolic.BugInjection.Proofs.Common443.CompPrefixInvStruct Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc Symbolic.BugInjection.Proofs.Common443.CompPrefixInvFresh Symbolic.BugInjection.Proofs.Common443.CompRX0Decomp Symbolic.BugInjection.Proofs.Common443.CompRX0Join Symbolic.BugInjection.Proofs.Common443.CompRX0NBSC38 Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.Wire80
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.SpecTop hiding compI0
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtDead35 Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtDead38 Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtPrefixInv35 Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtPrefixReach Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtPrefixSteps Symbolic.BugInjection.Witnesses.Cheval26WeakStateIdx1 Symbolic.Swarm.CREF Symbolic.Swarm.COMPOSED Symbolic.Swarm.COMPOSED.CompTrace
theorem trStateStoredAt_encNextTr (tr₂ : ExecTrace) (me : Participant) (sIdx : Nat) (stA : DY.Libsignal.TripleRatchet.TRState) (cl pq : Nat) : ((encNextTr tr₂ me sIdx stA cl pq).at? (tr₂.length + 5) : Option TRStEntry) = some (TRStE me (encSt tr₂ stA cl)) :=
  CompRVariantFree38.trStateStoredAt_encNextTr tr₂ me sIdx stA cl pq
theorem at?_trSt_encNextTr (tr₂ : ExecTrace) (me : Participant) (sIdx : Nat) (stA : DY.Libsignal.TripleRatchet.TRState) (cl pq j : Nat) : ((encNextTr tr₂ me sIdx stA cl pq).at? j : Option TRStEntry) = if j = tr₂.length + 5 then some (TRStE me (encSt tr₂ stA cl)) else (tr₂.at? j : Option TRStEntry) :=
  CompRVariantFree38.at?_trSt_encNextTr tr₂ me sIdx stA cl pq j
theorem encrypt_next_split38_eq_gen {r : Records} {a : Participant} {tr₁ tr₂ : ExecTrace} {m₀ : Move} {mid : List Move} {o : DY.Libsignal.PQXDH.AliceHandshakeOut} {cl : Nat} (wrap : Option (Nat × Nat)) (hm₀ : m₀.next tr₁ = iniAliceStartTr tr₁ a r.bob o) (hmid : MovesFrom InvisibleNoEffect (m₀.next tr₁) mid) (htr₂ : tr₂ = (runMoves mid (m₀.next tr₁)).1) : (Move.encrypt a (tr₁.length + 8) cl (tr₂.length + 2) wrap).next tr₂ = encNextTr tr₂ a (tr₁.length + 8) (iniAliceStartState tr₁ r.bob o) cl (tr₂.length + 2) := by
  have hst : (tr₂.at? (tr₁.length + 8) : Option TRStEntry) = some (TRStE a (iniAliceStartState tr₁ r.bob o)) := by
    rw [htr₂, at?_trSt_of_movesFrom_invisibleNoEffect hmid, hm₀]; exact trStateStoredAt_iniAliceStartTr tr₁ a r.bob o
  exact encrypt_next_eq_encNextTr_of_ownSalt hst (iniAliceStartState_ns_ne_u32Max tr₁ r.bob o) rfl
theorem storedStates_split38_cases_gen
    {r : Records} {a : Participant} {idS : Nat} {pre mid post : List Move}
    {hb : DY.Libsignal.PQXDH.BundleHandles} {shown cl : Nat} {wrap : Option (Nat × Nat)} {o : DY.Libsignal.PQXDH.AliceHandshakeOut}
    (hpre : MovesFrom InvisibleNoEffect (setupTrace r) pre)
    (hmid : MovesFrom InvisibleNoEffect ((Move.aliceStart a r.bob idS 6 hb shown).next (runMoves pre (setupTrace r)).1) mid)
    (hpost : MovesFrom InvisibleNoEffect ((Move.encrypt a ((runMoves pre (setupTrace r)).1.length + 8) cl
      ((runMoves mid ((Move.aliceStart a r.bob idS 6 hb shown).next (runMoves pre (setupTrace r)).1)).1.length + 2) wrap).next
      (runMoves mid ((Move.aliceStart a r.bob idS 6 hb shown).next (runMoves pre (setupTrace r)).1)).1) post)
    (hm₀ : (Move.aliceStart a r.bob idS 6 hb shown).next (runMoves pre (setupTrace r)).1 =
      iniAliceStartTr (runMoves pre (setupTrace r)).1 a r.bob o)
    {ls : DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState}
    (hls : ls ∈ storedStates r (runTraceMoves r (pre ++ Move.aliceStart a r.bob idS 6 hb shown :: mid ++ Move.encrypt a ((runMoves pre (setupTrace r)).1.length + 8) cl
        ((runMoves mid ((Move.aliceStart a r.bob idS 6 hb shown).next (runMoves pre (setupTrace r)).1)).1.length + 2) wrap :: post))) :
    let tr₁ := (runMoves pre (setupTrace r)).1
    let m₀ := Move.aliceStart a r.bob idS 6 hb shown
    let tr₂ := (runMoves mid (m₀.next tr₁)).1
    let stA := iniAliceStartState tr₁ r.bob o
    ls = ⟨a, stA⟩ ∨ ls = ⟨a, encSt tr₂ stA cl⟩ := by
  let tr₁ := (runMoves pre (setupTrace r)).1
  let m₀ := Move.aliceStart a r.bob idS 6 hb shown
  let tr₂ := (runMoves mid (m₀.next tr₁)).1
  let stA := iniAliceStartState tr₁ r.bob o
  let m₁ := Move.encrypt a (tr₁.length + 8) cl (tr₂.length + 2) wrap
  have henc : m₁.next tr₂ = encNextTr tr₂ a (tr₁.length + 8) stA cl (tr₂.length + 2) := encrypt_next_split38_eq_gen wrap hm₀ hmid rfl
  have htr : runTraceMoves r (pre ++ m₀ :: mid ++ m₁ :: post) = (runMoves post (m₁.next tr₂)).1 := by rw [xpl_runTrace_eq]; simp only [runMoves_append_fst, runMoves]; rfl
  rw [htr] at hls; obtain ⟨j, _, _, hat⟩ := mem_storedStates_iff.mp hls
  rw [at?_trSt_of_movesFrom_invisibleNoEffect hpost j, henc, at?_trSt_encNextTr, at?_trSt_of_movesFrom_invisibleNoEffect hmid j, hm₀, at?_trSt_iniAliceStartTr_of_noTRState (noTRState_of_movesFrom_invisibleNoEffect (noTRState_setupTrace r) hpre)] at hat
  split_ifs at hat with hj₂ hj₁
  · cases hat; exact Or.inr rfl
  · cases hat; exact Or.inl rfl
theorem runMoves_snd_of_movesFrom_invisibleNoEffect {tr : ExecTrace} {δ : List Move} (hδ : MovesFrom InvisibleNoEffect tr δ) : (runMoves δ tr).2 = [] := by induction δ generalizing tr with | nil => rfl | cons _ _ ih => simp only [runMoves, hδ.1.1, ih hδ.2, List.append_nil]
theorem setupMove_vis_nil {r : Records} (hNe : r.alice ≠ r.bob) : r.setupMove.vis Trace.nil = [] :=
  CompRVariantFree38.setupMove_vis_nil hNe
theorem runVis_split38_eq_gen
    {r : Records} (hNe : r.alice ≠ r.bob) {a : Participant} {idS : Nat} {pre mid post : List Move}
    {hb : DY.Libsignal.PQXDH.BundleHandles} {shown cl : Nat} {wrap : Option (Nat × Nat)}
    (hpre : MovesFrom InvisibleNoEffect (setupTrace r) pre)
    (hmid : MovesFrom InvisibleNoEffect ((Move.aliceStart a r.bob idS 6 hb shown).next (runMoves pre (setupTrace r)).1) mid)
    (hpost : MovesFrom InvisibleNoEffect ((Move.encrypt a ((runMoves pre (setupTrace r)).1.length + 8) cl
      ((runMoves mid ((Move.aliceStart a r.bob idS 6 hb shown).next (runMoves pre (setupTrace r)).1)).1.length + 2) wrap).next
      (runMoves mid ((Move.aliceStart a r.bob idS 6 hb shown).next (runMoves pre (setupTrace r)).1)).1) post) :
    let tr₁ := (runMoves pre (setupTrace r)).1
    let m₀ := Move.aliceStart a r.bob idS 6 hb shown
    let tr₂ := (runMoves mid (m₀.next tr₁)).1
    let m₁ := Move.encrypt a (tr₁.length + 8) cl (tr₂.length + 2) wrap
    runVis r (pre ++ m₀ :: mid ++ m₁ :: post) = m₀.vis tr₁ ++ m₁.vis tr₂ := by
  dsimp only
  let tr₁ := (runMoves pre (setupTrace r)).1
  let m₀ := Move.aliceStart a r.bob idS 6 hb shown
  let tr₂ := (runMoves mid (m₀.next tr₁)).1
  let m₁ := Move.encrypt a (tr₁.length + 8) cl (tr₂.length + 2) wrap
  have h1 := runMoves_snd_of_movesFrom_invisibleNoEffect hpre; have h2 := runMoves_snd_of_movesFrom_invisibleNoEffect hmid; have h3 := runMoves_snd_of_movesFrom_invisibleNoEffect hpost; change r.setupMove.vis Trace.nil ++ (runMoves ((pre ++ m₀ :: mid) ++ m₁ :: post) (setupTrace r)).2 = m₀.vis tr₁ ++ m₁.vis tr₂; rw [setupMove_vis_nil hNe, List.nil_append, runMoves_append_snd, runMoves_append_fst, runMoves_append_snd, runMoves, runMoves]
  dsimp only [tr₁, tr₂, m₀, m₁] at h1 h2 h3 ⊢; rw [h1, h2, h3, List.nil_append, List.append_nil, List.append_nil]
theorem aliceStart_vis_eq (tr₁ : ExecTrace) (a b : Participant) (spkIdx pqpkIdx : Nat) (hb : DY.Libsignal.PQXDH.BundleHandles) (shown : Nat) : (Move.aliceStart a b spkIdx pqpkIdx hb shown).vis tr₁ = (aliceVis tr₁ ((Move.aliceStart a b spkIdx pqpkIdx hb shown).next tr₁) hb).take shown := by
  have hexp := exposures_nil_of_not_leakKind (tr := tr₁) (m := Move.aliceStart a b spkIdx pqpkIdx hb shown) rfl (fun h => nomatch h)
  unfold Move.vis; dsimp only; rw [hexp, List.append_nil]
theorem encrypt_vis_eq (tr₂ : ExecTrace) (me : Participant) (sIdx cl pq : Nat) (wrap : Option (Nat × Nat)) : (Move.encrypt me sIdx cl pq wrap).vis tr₂ = encVis tr₂ ((Move.encrypt me sIdx cl pq wrap).next tr₂) wrap true := by
  have hexp := exposures_nil_of_not_leakKind (tr := tr₂) (m := Move.encrypt me sIdx cl pq wrap) rfl (fun h => nomatch h)
  unfold Move.vis; dsimp only; rw [hexp, List.append_nil]
theorem vis_kind_ne_leak_split38_gen {r : Records} (hNe : r.alice ≠ r.bob) {a : Participant} {idS : Nat} {pre mid post : List Move} {hb : DY.Libsignal.PQXDH.BundleHandles} {shown cl : Nat} {wrap : Option (Nat × Nat)} (hpre : MovesFrom InvisibleNoEffect (setupTrace r) pre) (hmid : MovesFrom InvisibleNoEffect ((Move.aliceStart a r.bob idS 6 hb shown).next (runMoves pre (setupTrace r)).1) mid) (hpost : MovesFrom InvisibleNoEffect ((Move.encrypt a ((runMoves pre (setupTrace r)).1.length + 8) cl ((runMoves mid ((Move.aliceStart a r.bob idS 6 hb shown).next (runMoves pre (setupTrace r)).1)).1.length + 2) wrap).next (runMoves mid ((Move.aliceStart a r.bob idS 6 hb shown).next (runMoves pre (setupTrace r)).1)).1) post) : ∀ v ∈ runVis r (pre ++ Move.aliceStart a r.bob idS 6 hb shown :: mid ++ Move.encrypt a ((runMoves pre (setupTrace r)).1.length + 8) cl ((runMoves mid ((Move.aliceStart a r.bob idS 6 hb shown).next (runMoves pre (setupTrace r)).1)).1.length + 2) wrap :: post), v.kind ≠ .leak := by
  rw [runVis_split38_eq_gen hNe hpre hmid hpost, aliceStart_vis_eq, encrypt_vis_eq]
  intro v hv; rw [List.mem_append] at hv; rcases hv with hv₀ | hv₁
  · rcases xpl_aliceVis_kind (List.mem_of_mem_take hv₀) with hk | hk <;> rw [hk] <;> decide
  · rcases xpl_encVis_kind hv₁ with hk | hk | ⟨_, hk⟩ <;> rw [hk] <;> decide
theorem mem_encDraws_encNextTr {tr₂ : ExecTrace} {me : Participant} {sIdx : Nat} {stA : DY.Libsignal.TripleRatchet.TRState} {cl pq : Nat} {v : VisEntry} (hv : v ∈ encDraws (newRandoms tr₂ (encNextTr tr₂ me sIdx stA cl pq))) : v = ⟨.pt, [randTerm tr₂.length 32], .single, none⟩ ∨ v = rngEntry (randTerm (tr₂.length + 1) cl) := by
  rw [CompPrefixInvFresh.newRandoms_encNextTr] at hv
  by_cases hcl : (cl != 0) = true
  · simp only [encDraws, List.filter_cons, hcl, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
    exact hv
  · have hcl' : (cl != 0) = false := Bool.eq_false_iff.mpr hcl
    simp only [encDraws, List.filter_cons, hcl', Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hv; exact Or.inl hv
theorem mem_encSend_encNextTr_none {tr₂ : ExecTrace} {me : Participant} {sIdx : Nat} {stA : DY.Libsignal.TripleRatchet.TRState} {cl pq : Nat} {v : VisEntry} (hv : v ∈ encSend tr₂ (encNextTr tr₂ me sIdx stA cl pq) none) : v = ⟨.send, [encOut tr₂ stA cl pq], .whisper, none⟩ := by unfold encSend at hv; rw [lastSent_encNextTr] at hv; exact List.mem_singleton.mp hv
theorem mem_encSend_encNextTr_some {tr₂ : ExecTrace} {me : Participant} {sIdx : Nat} {stA : DY.Libsignal.TripleRatchet.TRState} {cl pq e c : Nat} {v : VisEntry} (hv : v ∈ encSend tr₂ (encNextTr tr₂ me sIdx stA cl pq) (some (e, c))) : v = ⟨.send, received tr₂ [e, c] ++ [encOut tr₂ stA cl pq], .preKeySend, none⟩ := by unfold encSend at hv; rw [lastSent_encNextTr] at hv; exact List.mem_singleton.mp hv
theorem send_terms_split38_mem_wrap_gen
    {r : Records} (hNe : r.alice ≠ r.bob) {a : Participant} {idS : Nat} {pre mid post : List Move}
    {hb : DY.Libsignal.PQXDH.BundleHandles} {shown cl e c' : Nat} {o : DY.Libsignal.PQXDH.AliceHandshakeOut}
    (hpre : MovesFrom InvisibleNoEffect (setupTrace r) pre)
    (hmid : MovesFrom InvisibleNoEffect ((Move.aliceStart a r.bob idS 6 hb shown).next (runMoves pre (setupTrace r)).1) mid)
    (hpost : MovesFrom InvisibleNoEffect ((Move.encrypt a ((runMoves pre (setupTrace r)).1.length + 8) cl
      ((runMoves mid ((Move.aliceStart a r.bob idS 6 hb shown).next (runMoves pre (setupTrace r)).1)).1.length + 2) (some (e, c'))).next
      (runMoves mid ((Move.aliceStart a r.bob idS 6 hb shown).next (runMoves pre (setupTrace r)).1)).1) post)
    (hm₀ : (Move.aliceStart a r.bob idS 6 hb shown).next (runMoves pre (setupTrace r)).1 =
      iniAliceStartTr (runMoves pre (setupTrace r)).1 a r.bob o)
    {v : VisEntry}
    (hv : v ∈ runVis r (pre ++ Move.aliceStart a r.bob idS 6 hb shown :: mid ++ Move.encrypt a ((runMoves pre (setupTrace r)).1.length + 8) cl
        ((runMoves mid ((Move.aliceStart a r.bob idS 6 hb shown).next (runMoves pre (setupTrace r)).1)).1.length + 2) (some (e, c')) :: post))
    (hkind : v.kind = .send) {u : DY.Bytes} (hu : u ∈ v.terms) :
    let tr₁ := (runMoves pre (setupTrace r)).1
    let m₀ := Move.aliceStart a r.bob idS 6 hb shown
    let tr₂ := (runMoves mid (m₀.next tr₁)).1
    let stA := iniAliceStartState tr₁ r.bob o
    u ∈ received tr₂ [e, c'] ∨ u = encOut tr₂ stA cl (tr₂.length + 2) := by
  dsimp only
  let tr₁ := (runMoves pre (setupTrace r)).1
  let m₀ := Move.aliceStart a r.bob idS 6 hb shown
  let tr₂ := (runMoves mid (m₀.next tr₁)).1
  let stA := iniAliceStartState tr₁ r.bob o
  let wrap := some (e, c')
  let m₁ := Move.encrypt a (tr₁.length + 8) cl (tr₂.length + 2) wrap
  have henc := encrypt_next_split38_eq_gen (cl := cl) wrap hm₀ hmid rfl; rw [runVis_split38_eq_gen hNe hpre hmid hpost, aliceStart_vis_eq, encrypt_vis_eq, henc, List.mem_append] at hv
  rcases hv with hv₀ | hv₁
  · rcases xpl_aliceVis_kind (List.mem_of_mem_take hv₀) with hk | hk <;> (rw [hkind] at hk; cases hk)
  · unfold encVis at hv₁; rw [List.mem_append] at hv₁; rcases hv₁ with hv_draws | hv_send
    · rcases mem_encDraws_encNextTr hv_draws with rfl | rfl <;> cases hkind
    · rw [mem_encSend_encNextTr_some hv_send] at hu; dsimp only at hu; rw [List.mem_append, List.mem_singleton] at hu; exact hu
theorem pt_terms_split38_mem_gen {r : Records} (hNe : r.alice ≠ r.bob) {a : Participant} {idS : Nat} {pre mid post : List Move} {hb : DY.Libsignal.PQXDH.BundleHandles} {shown cl : Nat} {wrap : Option (Nat × Nat)} {o : DY.Libsignal.PQXDH.AliceHandshakeOut} (hpre : MovesFrom InvisibleNoEffect (setupTrace r) pre) (hmid : MovesFrom InvisibleNoEffect ((Move.aliceStart a r.bob idS 6 hb shown).next (runMoves pre (setupTrace r)).1) mid) (hpost : MovesFrom InvisibleNoEffect ((Move.encrypt a ((runMoves pre (setupTrace r)).1.length + 8) cl ((runMoves mid ((Move.aliceStart a r.bob idS 6 hb shown).next (runMoves pre (setupTrace r)).1)).1.length + 2) wrap).next (runMoves mid ((Move.aliceStart a r.bob idS 6 hb shown).next (runMoves pre (setupTrace r)).1)).1) post) (hm₀ : (Move.aliceStart a r.bob idS 6 hb shown).next (runMoves pre (setupTrace r)).1 = iniAliceStartTr (runMoves pre (setupTrace r)).1 a r.bob o) {v : VisEntry} (hv : v ∈ runVis r (pre ++ Move.aliceStart a r.bob idS 6 hb shown :: mid ++ Move.encrypt a ((runMoves pre (setupTrace r)).1.length + 8) cl ((runMoves mid ((Move.aliceStart a r.bob idS 6 hb shown).next (runMoves pre (setupTrace r)).1)).1.length + 2) wrap :: post)) (hkind : v.kind = .pt) {u : DY.Bytes} (hu : u ∈ v.terms) : u = randTerm ((runMoves mid ((Move.aliceStart a r.bob idS 6 hb shown).next (runMoves pre (setupTrace r)).1)).1).length 32 := by
  let tr₁ := (runMoves pre (setupTrace r)).1
  let m₀ := Move.aliceStart a r.bob idS 6 hb shown
  let tr₂ := (runMoves mid (m₀.next tr₁)).1
  let stA := iniAliceStartState tr₁ r.bob o
  let m₁ := Move.encrypt a (tr₁.length + 8) cl (tr₂.length + 2) wrap
  have henc := encrypt_next_split38_eq_gen (cl := cl) wrap hm₀ hmid rfl; rw [runVis_split38_eq_gen hNe hpre hmid hpost, aliceStart_vis_eq, encrypt_vis_eq, henc, List.mem_append] at hv
  rcases hv with hv₀ | hv₁
  · rcases xpl_aliceVis_kind (List.mem_of_mem_take hv₀) with hk | hk <;> (rw [hkind] at hk; cases hk)
  · unfold encVis at hv₁; rw [List.mem_append] at hv₁; rcases hv₁ with hv_draws | hv_send
    · rcases mem_encDraws_encNextTr hv_draws with rfl | rfl
      · exact List.mem_singleton.mp hu
      · cases hkind
    · cases wrap with
      | none => rw [mem_encSend_encNextTr_none hv_send] at hkind; cases hkind
      | some ec => rcases ec with ⟨e, c⟩; rw [mem_encSend_encNextTr_some hv_send] at hkind; cases hkind
theorem tr₂_le_runTrace_split38 (r : Records) (pre mid post : List Move) (m₀ m₁ : Move) : (runMoves mid (m₀.next (runMoves pre (setupTrace r)).1)).1 ≤ runTraceMoves r (pre ++ m₀ :: mid ++ m₁ :: post) := by
  have htr : runTraceMoves r (pre ++ m₀ :: mid ++ m₁ :: post) =
      (runMoves post (m₁.next (runMoves mid (m₀.next (runMoves pre (setupTrace r)).1)).1)).1 := by
    rw [xpl_runTrace_eq]; simp only [runMoves_append_fst, runMoves]
  rw [htr]; exact Trace.le_trans _ _ _ (m₁.le_next _) (Symbolic.Swarm.CREF.runMoves_le post _)
theorem attackerKnows_of_mem_received {tr tr' : ExecTrace} {hs : List Nat} {u : DY.Bytes} (hle : tr ≤ tr') (hu : u ∈ received tr hs) : u.AttackerKnows tr' := by
  unfold received at hu; obtain ⟨idx, -, hidx⟩ := List.mem_filterMap.mp hu
  have hnet : NetMsgAt u idx tr := by
    unfold NetMsgAt; rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.getMessageSentAt_eq_at?] at hidx
    rcases hat : (tr.at? idx : Option DY.Network.ExecEntryT) with _ | ⟨m⟩ <;> rw [hat] at hidx
    · cases hidx
    · injection hidx with h; subst h; rfl
  exact (hnet.mono hle).attackerKnows
theorem forall2_append_inv' {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {r₁ r₂ : List β}, l₁.length = r₁.length → List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) → List.Forall₂ R l₁ r₁ ∧ List.Forall₂ R l₂ r₂
  | [], _, [], _, _, h => ⟨List.Forall₂.nil, h⟩
  | _ :: _, _, [], _, hlen, _ => by simp at hlen
  | [], _, _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, _, _ :: _, _, hlen, List.Forall₂.cons hab hrest => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen; obtain ⟨h1, h2⟩ := forall2_append_inv' hlen hrest; exact ⟨List.Forall₂.cons hab h1, h2⟩
theorem encVis_encNextTr_length_le_three' (tr₂ : ExecTrace) (me : Participant) (sIdx : Nat) (stA : DY.Libsignal.TripleRatchet.TRState) (cl pq : Nat) (wrap : Option (Nat × Nat)) : (encVis tr₂ (encNextTr tr₂ me sIdx stA cl pq) wrap true).length ≤ 3 := by
  unfold encVis encDraws encSend; rw [CompPrefixInvFresh.newRandoms_encNextTr, lastSent_encNextTr]
  cases wrap <;> by_cases hcl : (cl != 0) = true <;> simp [hcl]
theorem gamma_of_single {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost} {ev : MachineEvent} {v : VisEntry} {t : DY.Bytes} (hl : v.layout = .single) (ht : v.terms = [t]) (hem : EventMatchesEntry i r S g ev v) : gamma i S g t = eventBytes ev := by
  obtain ⟨_, hmap⟩ := hem; rcases v with ⟨k, ts, lay, anc⟩; dsimp only at hl ht hmap; subst hl ht
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap; exact hmap
theorem newRandoms_nil_of_vis_nil {m : Move} {tr : ExecTrace} (hs : m.isSetup = false) (ha : m.Anchored tr) (hv : m.vis tr = []) : newRandoms tr (m.next tr) = [] := by
  rcases CompPrefixInvBundle.next_of_isSetup_false_vis_nil hs ha hv with h | ⟨t, h⟩ | ⟨ev, h⟩
  · rw [h]; exact XplSteps.xpl_newRandoms_self tr
  · rw [h]
    have hlen : (tr.append (⟨t⟩ : Network.ExecEntryT)).length - tr.length = 1 := by
      rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.length_append_entry_eq]; omega
    unfold newRandoms newIndices; rw [hlen]; simp only [List.range'_one, List.filterMap_cons, List.filterMap_nil, Symbolic.Swarm.CREF.at?_append_length]; rfl
  · rw [h]
    have hlen : (tr.append (⟨ev⟩ : ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent)).length - tr.length = 1 := by
      rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.length_append_entry_eq]; omega
    unfold newRandoms newIndices; rw [hlen]; simp only [List.range'_one, List.filterMap_cons, List.filterMap_nil, Symbolic.Swarm.CREF.at?_append_length]; rfl
theorem mem_newRandoms_of_randAt {tr t : ExecTrace} {j n : Nat} (h : RandAt t j n) (hj : tr.length ≤ j) : (randTerm j n, n) ∈ newRandoms tr t := by
  have hlt : j < t.length := XplSteps.xlt_of_at?_some h
  unfold newRandoms newIndices; refine List.mem_filterMap.mpr ⟨j, ?_, ?_⟩
  · rw [List.mem_range'_1]; omega
  · unfold RandAt at h; rw [h]; rfl
theorem randAt_or_mem_newRandoms {tr t : ExecTrace} (hle : tr ≤ t) {j n : Nat} (h : RandAt t j n) : RandAt tr j n ∨ (randTerm j n, n) ∈ newRandoms tr t := by
  by_cases hj : j < tr.length
  · left; have hlt : j < t.length := XplSteps.xlt_of_at?_some h; unfold RandAt at h ⊢; rw [← at?_eq_of_le_of_lt hle hj hlt]; exact h
  · exact Or.inr (mem_newRandoms_of_randAt h (by omega))
theorem randAt_of_next {m : Move} {tr : ExecTrace} (hs : m.isSetup = false) (ha : m.Anchored tr) (hv : m.vis tr = []) {j n : Nat} (h : RandAt (m.next tr) j n) : RandAt tr j n := by
  rcases randAt_or_mem_newRandoms (XplSteps.xrun_le m.act tr) h with h' | h'
  · exact h'
  · have h0 := newRandoms_nil_of_vis_nil hs ha hv
    change (randTerm j n, n) ∈ newRandoms tr (m.next tr) at h'; rw [h0] at h'; cases h'
theorem randAt_of_runMoves :
    ∀ (δ : List Move) (tr : ExecTrace), MovesFrom InvisibleNoEffect tr δ → MovesAnchored δ tr → (∀ m ∈ δ, m.isSetup = false) → ∀ {j n : Nat}, RandAt (runMoves δ tr).1 j n → RandAt tr j n
  | [], _, _, _, _, _, _, h => h
  | m :: δ, tr, ⟨hm, hδ⟩, ⟨ha, haδ⟩, hs, _, _, h =>
    randAt_of_next (hs m (List.mem_cons_self ..)) ha hm.1
      (randAt_of_runMoves δ (m.next tr) hδ haδ (fun m' hm' => hs m' (List.mem_cons_of_mem _ hm')) h)
private theorem gamma_randTerm_eq_σ {i : ExternInterpretation} {S : Sem} {g : Ghost} (idx sz : Nat) (hsz : sz ≠ 0) : gamma i S g (randTerm idx sz) = g.σ idx sz := by unfold gamma; rw [gamma'_randTerm i S g idx sz hsz]
theorem aesSafe_of_mem_newRandoms {i : ExternInterpretation} {S : Sem} {g : Ghost} {b : HwBytes} {tr t : ExecTrace} (hall : ∀ p ∈ newRandoms tr t, p.2 ≠ 0 → AesSafe b (gamma i S g p.1)) {j n : Nat} (hmem : (randTerm j n, n) ∈ newRandoms tr t) (hn : n ≠ 0) : AesSafe b (g.σ j n) := by
  have := hall _ hmem hn; rwa [gamma_randTerm_eq_σ j n hn] at this
theorem aesSafe_setup {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost} {b : HwBytes} (hc : Compat i r S g) (hwf : RecordsWF r) (hb6 : b.length ≤ 6) {j n : Nat} (hj : RandAt (setupTrace r) j n) (hn : n ≠ 0) : AesSafe b (g.σ j n) := by
  have hmem : randTerm j n ∈ setupRandoms r := List.mem_map.mpr ⟨_, mem_newRandoms_of_randAt (tr := Trace.nil) hj (by rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.length_nil_eq]; exact Nat.zero_le _), rfl⟩
  have key : ∀ ts sz : Nat, (ts, sz) ∈ setupRandomsAt r → (sz = 32 ∨ sz = 64) → randTerm j n = randTerm ts sz → AesSafe b (g.σ j n) := by
    intro ts sz hp hsz heq; have hsz0 : sz ≠ 0 := by omega
    have hγ : g.σ j n = g.σ ts sz := by rw [← gamma_randTerm_eq_σ (i := i) (S := S) j n hn, ← gamma_randTerm_eq_σ (i := i) (S := S) ts sz hsz0, heq]
    rw [hγ, hc.1 _ hp]; show AesSafe b (r.fresh ts sz); have hl : (r.fresh ts sz).length = sz := hwf.2.1 _ hp
    exact aesSafe_of_len hb6 (by rcases hsz with h | h <;> omega) (by rcases hsz with h | h <;> omega)
  rw [Symbolic.Swarm.CREF.TR.setupRandoms_eq r hwf.1] at hmem
  have hA : ∀ p ∈ ([(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] : List (Nat × Nat)),
      p ∈ setupRandomsAt r := fun p hp => by
    rw [Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r hwf.1]; exact List.mem_append_left _ hp
  split at hmem
  · have hopk : ((22 : Nat), (32 : Nat)) ∈ setupRandomsAt r := by
      rw [Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r hwf.1]; simp [*]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h
    · exact key 0 32 (hA _ (by simp)) (.inl rfl) h
    · exact key 5 32 (hA _ (by simp)) (.inl rfl) h
    · exact key 10 32 (hA _ (by simp)) (.inl rfl) h
    · exact key 11 64 (hA _ (by simp)) (.inr rfl) h
    · exact key 16 64 (hA _ (by simp)) (.inr rfl) h
    · exact key 17 64 (hA _ (by simp)) (.inr rfl) h
    · exact key 22 32 hopk (.inl rfl) h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h
    · exact key 0 32 (hA _ (by simp)) (.inl rfl) h
    · exact key 5 32 (hA _ (by simp)) (.inl rfl) h
    · exact key 10 32 (hA _ (by simp)) (.inl rfl) h
    · exact key 11 64 (hA _ (by simp)) (.inr rfl) h
    · exact key 16 64 (hA _ (by simp)) (.inr rfl) h
    · exact key 17 64 (hA _ (by simp)) (.inr rfl) h
theorem forall2_exists_left' {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (h : List.Forall₂ R as bs) {y : β} (hy : y ∈ bs) : ∃ x ∈ as, R x y := by
  induction h with
  | nil => cases hy
  | cons hhead _ ih =>
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact ⟨_, List.mem_cons_self .., hhead⟩
    · obtain ⟨x, hx, hr⟩ := ih hmem; exact ⟨x, List.mem_cons_of_mem _ hx, hr⟩
theorem forall2_append_drop_exists_left' {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys zs : List β}, List.Forall₂ R xs (ys ++ zs) → ∀ z ∈ zs, ∃ x ∈ xs.drop ys.length, R x z
  | _, [], _, h, _, hz => forall2_exists_left' h hz
  | _ :: _, _ :: _, _, .cons _ h, _, hz => forall2_append_drop_exists_left' h _ hz
theorem aliceDraws_aesSafe {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost} {tr₁ : ExecTrace} {a pB : Participant} {o : DY.Libsignal.PQXDH.AliceHandshakeOut} {hb_h : DY.Libsignal.PQXDH.BundleHandles} {bun : HwBytes} {rs : List MachineEvent} {b : HwBytes} (hb6 : b.length ≤ 6) (hm₀ : List.Forall₂ (EventMatchesEntry i r S g) (.recv bun :: rs) (aliceVis tr₁ (CompPrefixInvAlice.iniAliceStartTr tr₁ a pB o) hb_h)) (hrs_ek : ∀ ev ∈ rs.take 1, AesSafe b (eventBytes ev)) (hrs_dhs : ∀ ev ∈ rs.drop 33, AesSafe b (eventBytes ev)) : ∀ p ∈ newRandoms tr₁ (CompPrefixInvAlice.iniAliceStartTr tr₁ a pB o), p.2 ≠ 0 → AesSafe b (gamma i S g p.1) := by
  rw [CompPrefixInvAlice.aliceVis_iniAliceStartTr] at hm₀; rw [CompPrefixInvAlice.newRandoms_iniAliceStartTr]
  cases hm₀ with
  | cons _ hm₁ =>
    cases hm₁ with
    | cons hem_ek hm_rest =>
      rename_i ev_ek rs_tail; intro p hp _; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · rw [gamma_of_single rfl rfl hem_ek]; exact hrs_ek ev_ek (by simp)
      · have hmem_ent : ({ kind := .rng, terms := [randTerm (tr₁.length + 1) 32], layout := .kyberCoin 0, anchor := none } : VisEntry) ∈
            kyberCoinEntries (randTerm (tr₁.length + 1) 32) ++ [{ rngEntry (randTerm (tr₁.length + 2) 32) with anchor := some (tr₁.length + 5) }] := by
          refine List.mem_append_left _ ?_; unfold kyberCoinEntries; exact List.mem_map.mpr ⟨0, by decide, rfl⟩
        obtain ⟨_, _, _, _, t, ht, hlen, _⟩ := forall2_exists_left' hm_rest hmem_ent
        injection ht with ht_eq; subst ht_eq; show AesSafe b (gamma i S g (randTerm (tr₁.length + 1) 32))
        have hlen' : (gamma i S g (randTerm (tr₁.length + 1) 32)).length = 32 := hlen
        exact aesSafe_of_len hb6 (by omega) (by omega)
      · obtain ⟨ev_dhs, hev_dhs_mem, hem_dhs⟩ := forall2_append_drop_exists_left' hm_rest
          ({ rngEntry (randTerm (tr₁.length + 2) 32) with anchor := some (tr₁.length + 5) } : VisEntry) (List.mem_singleton_self _)
        have hkl : (kyberCoinEntries (randTerm (tr₁.length + 1) 32)).length = 32 := by unfold kyberCoinEntries; simp
        rw [hkl] at hev_dhs_mem; rw [gamma_of_single rfl rfl hem_dhs]; exact hrs_dhs ev_dhs (by simpa using hev_dhs_mem)
theorem movesAnchored_append' :
    ∀ (ms₁ ms₂ : List Move) (tr : ExecTrace), MovesAnchored (ms₁ ++ ms₂) tr → MovesAnchored ms₁ tr ∧ MovesAnchored ms₂ (runMoves ms₁ tr).1
  | [], _, _, h => ⟨trivial, h⟩
  | m :: ms₁, ms₂, tr, ⟨ha, h⟩ => by obtain ⟨h1, h2⟩ := movesAnchored_append' ms₁ ms₂ (m.next tr) h; exact ⟨⟨ha, h1⟩, h2⟩
theorem randAt_or_mem_next {m : Move} {tr : ExecTrace} {j n : Nat} (h : RandAt (m.next tr) j n) : RandAt tr j n ∨ (randTerm j n, n) ∈ newRandoms tr (m.next tr) := randAt_or_mem_newRandoms (XplSteps.xrun_le m.act tr) h
attribute [local irreducible] Symbolic.BugInjection.hexBytes
theorem trace_take_38_eq : (Witnesses.Cheval26WeakStateIdx1.trace).take 38 = (.recv bundle0 :: call0Rng) ++ [.pt (ptAt 35), .rng (rngAt 36), .send (sendAt 37)] := rfl
def wire37Chars : List Char := chars_of_hex (sendAt 37)
theorem sendAt37_eq_hex : sendAt 37 = hexBytes (str_of_hex (sendAt 37)) := rfl
set_option maxRecDepth 200000 in theorem wire37Str_eq : (str_of_hex (sendAt 37)) = String.ofList wire37Chars := rfl
def wire37Fast : HwBytes := hexBytes.go hexDigit wire37Chars
theorem sendAt37_eq_fast : sendAt 37 = wire37Fast := by change sendAt 37 = hexBytes.go hexDigit wire37Chars; rw [sendAt37_eq_hex, wire37Str_eq, hexBytes_ofList]
set_option maxRecDepth 200000 in theorem wire37Fast_head? : wire37Fast.head? = some 0x03#8 := by decide +kernel
theorem sendAt37_head_ne_whisper : (sendAt 37).head? ≠ some DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag := by rw [sendAt37_eq_fast, wire37Fast_head?]; decide
theorem call0Rng_take_1_ne_16 : ∀ e ∈ call0Rng.take 1, (eventBytes e).length ≠ 16 := by
  intro e he; rw [call0Rng_take_1_eq, List.mem_singleton] at he; subst he; show (rngAt 1).length ≠ 16; rw [rngAt1_length]; decide
theorem call0Rng_drop_33_ne_16 : ∀ e ∈ call0Rng.drop 33, (eventBytes e).length ≠ 16 := by
  intro e he; rw [call0Rng_drop_33_eq, List.mem_singleton] at he; subst he; show (rngAt 34).length ≠ 16; rw [rngAt34_length]; decide
theorem eventBytes_eq_census443 (e : MachineEvent) : eventBytes e = Census443Defs.eventBytes e := by cases e <;> rfl
attribute [local irreducible] bundle0 call0Rng ptAt rngAt sendAt setupPublic setupSecret
theorem invert_send_rs_move_opt {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost} {tr : ExecTrace} {m : Move} {pt w : HwBytes} {rs₁ : List MachineEvent} (hm : List.Forall₂ (EventMatchesEntry i r S g) (.pt pt :: (rs₁ ++ [.send w])) (m.vis tr)) : ∃ me sIdx cl pq wrap, m = .encrypt me sIdx cl pq wrap ∧ lastSent tr (m.next tr) ≠ none ∧ (wrap = none → w.head? = some DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag) ∧ List.Forall₂ (EventMatchesEntry i r S g) (.pt pt :: (rs₁ ++ [.send w])) (encVis tr (m.next tr) wrap true) := by
  obtain ⟨v_s, hv_s, hev_s⟩ := xpl_forall₂_mem_left hm (.send w) (by simp); have hvk_s : v_s.kind = .send := xpl_kind_of_matches hev_s
  obtain ⟨me, sIdx, cl, pq, wrap, rfl⟩ : ∃ me sIdx cl pq wrap, m = .encrypt me sIdx cl pq wrap := by
    rcases xpl_vis_kind m tr hv_s with h | ⟨_, h | h | ⟨_, h⟩⟩ | ⟨_, h | h | h⟩ <;>
      first | exact h | (rw [hvk_s] at h; cases h)
  have hvis : (Move.encrypt me sIdx cl pq wrap).vis tr =
      encVis tr ((Move.encrypt me sIdx cl pq wrap).next tr) wrap true := by
    rw [xpl_vis_eq, exposures_nil_of_not_leakKind (m := .encrypt me sIdx cl pq wrap) rfl (fun h => nomatch h), List.append_nil]; rfl
  rw [hvis] at hm hv_s
  have hls : lastSent tr ((Move.encrypt me sIdx cl pq wrap).next tr) ≠ none ∧
      (wrap = none → w.head? = some DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag) := by
    unfold encVis at hv_s; simp only [↓reduceIte, List.mem_append] at hv_s
    rcases hv_s with hd | hsnd
    · rcases encDraws_kind _ hd with hk | hk <;> (rw [hvk_s] at hk; cases hk)
    · unfold encSend at hsnd
      rcases hls_eq : lastSent tr ((Move.encrypt me sIdx cl pq wrap).next tr) with _ | wt
      · rw [hls_eq] at hsnd; cases hsnd
      · refine ⟨by simp, fun hw_none => ?_⟩; rw [hls_eq, hw_none, List.mem_singleton] at hsnd; subst hsnd; obtain ⟨_, t, _, hw_eq⟩ := hev_s; change w = _ at hw_eq; rw [hw_eq]; rfl
  exact ⟨me, sIdx, cl, pq, wrap, rfl, hls.1, hls.2, hm⟩
open CompPrefixInvStruct CompPrefixInvAlice CompPrefixInvBundle CompPrefixInvEnc in
theorem encVis_rs_cases {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost} {tr₂ : ExecTrace} {me : Participant} {sIdx : Nat} {stA : DY.Libsignal.TripleRatchet.TRState} {cl pq : Nat} {wrap : Option (Nat × Nat)} {pt w : HwBytes} {rs₁ : List MachineEvent} (hrs₁_kind : ∀ e ∈ rs₁, eventKind e = .rng) (hm₁ : List.Forall₂ (EventMatchesEntry i r S g) (.pt pt :: (rs₁ ++ [.send w])) (encVis tr₂ (encNextTr tr₂ me sIdx stA cl pq) wrap true)) : gamma i S g (randTerm tr₂.length 32) = pt ∧ ((cl = 0 ∧ rs₁ = []) ∨ (cl ≠ 0 ∧ ∃ c : HwBytes, rs₁ = [.rng c] ∧ [gamma i S g (randTerm (tr₂.length + 1) cl)] = [c])) := by
  unfold encVis encDraws encSend at hm₁; rw [CompPrefixInvFresh.newRandoms_encNextTr, lastSent_encNextTr] at hm₁
  obtain ⟨hem_pt, hm_rest⟩ := List.forall₂_cons.mp hm₁
  refine ⟨gamma_of_single rfl rfl hem_pt, ?_⟩
  by_cases hcl : (cl != 0) = true
  · simp only [List.filter_cons, hcl, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil] at hm_rest
    have hlen := hm_rest.length_eq
    rcases rs₁ with _ | ⟨ev_c, _ | ⟨ev2, _⟩⟩
    · exfalso; cases wrap <;> simp at hlen
    · obtain ⟨hc, _⟩ := List.forall₂_cons.mp hm_rest
      have hk : eventKind ev_c = .rng := hrs₁_kind ev_c (List.mem_singleton_self _)
      cases ev_c <;> try cases hk
      rename_i c
      exact Or.inr ⟨bne_iff_ne.mp hcl, c, rfl, hc.2⟩
    · exfalso; cases wrap <;> simp at hlen
  · have hcl' : (cl != 0) = false := Bool.eq_false_iff.mpr hcl
    have hcl0 : cl = 0 := by rcases Nat.eq_zero_or_pos cl with rfl | hpos; rfl; exfalso; apply hcl; simp [Nat.ne_of_gt hpos]
    simp only [List.filter_cons, hcl', Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_nil] at hm_rest
    have hlen := hm_rest.length_eq
    have hrs₁_nil : rs₁ = [] := by cases wrap <;> simp at hlen <;> exact hlen
    exact Or.inl ⟨hcl0, hrs₁_nil⟩
theorem encDraws_aesSafe_rs {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost} {tr₂ : ExecTrace} {me : Participant} {sIdx : Nat} {stA : DY.Libsignal.TripleRatchet.TRState} {cl pq : Nat} {wrap : Option (Nat × Nat)} {pt w b : HwBytes} {rs₁ : List MachineEvent} (hrs₁_kind : ∀ e ∈ rs₁, eventKind e = .rng) (hm₁ : List.Forall₂ (EventMatchesEntry i r S g) (.pt pt :: (rs₁ ++ [.send w])) (encVis tr₂ (encNextTr tr₂ me sIdx stA cl pq) wrap true)) (hpt : AesSafe b pt) (hc_safe : ∀ c, .rng c ∈ rs₁ → AesSafe b c) : ∀ p ∈ newRandoms tr₂ (encNextTr tr₂ me sIdx stA cl pq), p.2 ≠ 0 → AesSafe b (gamma i S g p.1) := by
  obtain ⟨hptγ, ⟨hcl0, _⟩ | ⟨_, c, hrs₁_eq, hcpin⟩⟩ := encVis_rs_cases hrs₁_kind hm₁ <;>
    (rw [CompPrefixInvFresh.newRandoms_encNextTr]; intro p hp hn0; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl)
  · rw [hptγ]; exact hpt
  · exact absurd hcl0 hn0
  · rw [hptγ]; exact hpt
  · rw [(List.cons.inj hcpin).1]; exact hc_safe c (by rw [hrs₁_eq]; simp)
end Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtPrefixInv38
