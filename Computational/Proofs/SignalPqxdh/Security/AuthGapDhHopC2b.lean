/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC2 -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.FgGapDhE
import VCVio.EvalDist.Monad.Basic
public import Computational.Proofs.SignalPqxdh.Security.CollisionsC -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Collisions -- proof-setup: allow-public-import

/-!
# `Auth` hop `G3 → G3.5`: trace monotonicity and hybrid run invariant

Establishes trace-sublist monotonicity (`AuthHybridTraceSub`) and the inductive run invariant
`ValidAuthHybridRunInv` across `pqxdhAuthHybridKoskImpl` and `pqxdhAuthAdvStageImpl`.
-/

public section
set_option autoImplicit false
open SignalPqxdh SignalPqxdh.Security
open OracleSpec OracleComp
open scoped ENNReal
open Proofs.SignalPqxdh.Security.FgGapDh
namespace Proofs.SignalPqxdh.Security

/-! ## Trace monotonicity -/

/-- Trace-sublist monotonicity relation on `AuthState S` along `pqxdhAuthHybridKoskImpl`. -/
structure AuthBaseTraceSub {S : Setup} (st1 st2 : AuthState S) : Prop where
  prin_keys_sub :
    (st1.principals.map (fun (idx, e) => (idx, e.secIKA0, e.ikAPk))).Sublist
      (st2.principals.map (fun (idx, e) => (idx, e.secIKA0, e.ikAPk)))
  spkBundles_sub : st1.spkBundles.Sublist st2.spkBundles
  opk_keys_sub :
    (st1.opkEntries.map (fun (idx, o) => (idx, o.opkSk, o.opkPk))).Sublist
      (st2.opkEntries.map (fun (idx, o) => (idx, o.opkSk, o.opkPk)))
  advKeys_sub : st1.advKeys.Sublist st2.advKeys
  sessions_sub : st1.sessions.Sublist st2.sessions

theorem AuthBaseTraceSub.refl {S : Setup} (st : AuthState S) :
    AuthBaseTraceSub st st :=
  ⟨List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _,
   List.Sublist.refl _, List.Sublist.refl _⟩

theorem AuthBaseTraceSub.trans {S : Setup} {st1 st2 st3 : AuthState S}
    (h12 : AuthBaseTraceSub st1 st2) (h23 : AuthBaseTraceSub st2 st3) :
    AuthBaseTraceSub st1 st3 :=
  ⟨h12.prin_keys_sub.trans h23.prin_keys_sub,
   h12.spkBundles_sub.trans h23.spkBundles_sub,
   h12.opk_keys_sub.trans h23.opk_keys_sub,
   h12.advKeys_sub.trans h23.advKeys_sub,
   h12.sessions_sub.trans h23.sessions_sub⟩

theorem AuthBaseTraceSub.exists_prin {S : Setup} {st1 st2 : AuthState S}
    (hSub : AuthBaseTraceSub st1 st2) {u : Nat} {e1 : PrincipalEntry}
    (hMem1 : (u, e1) ∈ st1.principals) :
    ∃ e2 : PrincipalEntry,
      (u, e2) ∈ st2.principals ∧ e2.secIKA0 = e1.secIKA0 ∧ e2.ikAPk = e1.ikAPk := by
  have hMap2 := hSub.prin_keys_sub.subset
    (List.mem_map_of_mem (f := fun (idx, e) => (idx, e.secIKA0, e.ikAPk)) hMem1)
  rcases List.mem_map.mp hMap2 with ⟨⟨u2, e2⟩, hMem2, hEq⟩
  injection hEq with hu hRest; injection hRest with hSec hIk
  subst hu; exact ⟨e2, hMem2, hSec, hIk⟩

theorem AuthBaseTraceSub.subPrin {S : Setup} {st1 st2 : AuthState S}
    (hSub : AuthBaseTraceSub st1 st2) :
    ∀ x ∈ st1.principals,
      (x.1, x.2.ikAPk) ∈ st2.principals.map (fun (idx, e) => (idx, e.ikAPk)) := by
  intro ⟨u, e1⟩ hMem1
  rcases hSub.exists_prin hMem1 with ⟨e2, hMem2, _, hIk⟩
  rw [← hIk]; exact List.mem_map_of_mem hMem2

theorem AuthBaseTraceSub.subSpk {S : Setup} (P : Primitives) {st1 st2 : AuthState S}
    (hSub : AuthBaseTraceSub st1 st2) :
    ∀ x ∈ st1.spkBundles,
      (x.1, P.pow8 x.2.spkPk) ∈ st2.spkBundles.map (fun (idx, b) => (idx, P.pow8 b.spkPk)) :=
  fun ⟨_, _⟩ hMem1 => List.mem_map_of_mem (hSub.spkBundles_sub.subset hMem1)

theorem AuthBaseTraceSub.subAdv {S : Setup} {st1 st2 : AuthState S}
    (hSub : AuthBaseTraceSub st1 st2) :
    ∀ x ∈ st1.advKeys, x ∈ st2.advKeys :=
  fun _ hx => hSub.advKeys_sub.subset hx

structure AuthHybridTraceSub {S : Setup} (hst1 hst2 : AuthHybridState S) : Prop where
  base_sub          : AuthBaseTraceSub hst1.base hst2.base
  initRecs_sub      : hst1.initKemRecs.Sublist hst2.initKemRecs
  recvRecs_sub      : hst1.recvKemRecs.Sublist hst2.recvKemRecs
  idealSessions_sub : hst1.idealSessions.Sublist hst2.idealSessions

theorem AuthHybridTraceSub.refl {S : Setup} (hst : AuthHybridState S) :
    AuthHybridTraceSub hst hst :=
  ⟨AuthBaseTraceSub.refl hst.base, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩

private theorem map_prin_keys_corrupt (u : ℕ) (principals : List (Nat × PrincipalEntry)) :
    (principals.map (fun (idx, e) =>
      if idx == u then (idx, { e with corrupted := true }) else (idx, e))).map
        (fun (idx, e) => (idx, e.secIKA0, e.ikAPk)) =
    principals.map (fun (idx, e) => (idx, e.secIKA0, e.ikAPk)) := by
  rw [List.map_map]; congr 1; funext ⟨idx, e⟩; dsimp only [Function.comp_apply]; split_ifs <;> rfl

private theorem map_opk_keys_consume (key : Nat × Nat × Nat)
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry)) :
    (opkEntries.map (fun (idx, e) =>
      if idx == key then (idx, { e with consumed := true }) else (idx, e))).map
        (fun (idx, o) => (idx, o.opkSk, o.opkPk)) =
    opkEntries.map (fun (idx, o) => (idx, o.opkSk, o.opkPk)) := by
  rw [List.map_map]; congr 1; funext ⟨idx, e⟩; dsimp only [Function.comp_apply]; split_ifs <;> rfl

private theorem sublist_ite_cons_self_c2b {α : Type} (c : Prop) [Decidable c] (a : α) (l : List α) :
    l.Sublist (if c then a :: l else l) := by
  split_ifs; · exact List.sublist_cons_self a l
  · exact List.Sublist.refl l

/-! ## Generic support eliminators for `runAuthHybridSendKosk` and `pqxdhAuthHybridKoskImpl` -/

private theorem state_eq_of_liftM_c2b {σ α : Type} (mx : ProbComp α) (s : σ) :
    ∀ p ∈ support ((liftM mx : StateT σ ProbComp α).run s), p.2 = s := by
  intro p hp
  simp only [StateT.run_monadLift, monadLift_self, support_bind, Set.mem_iUnion,
    mem_support_pure_iff] at hp
  rcases hp with ⟨_, _, rfl⟩; rfl

private theorem state_eq_of_pure_c2b {σ α : Type} (a : α) (s : σ) :
    ∀ p ∈ support ((pure a : StateT σ ProbComp α).run s), p.2 = s := by
  intro p hp; simp only [StateT.run_pure, mem_support_pure_iff] at hp; rcases hp with ⟨_, rfl⟩; rfl

private theorem prop_bind_state_eq_c2b {σ α β : Type} {Q : σ → Prop}
    {m1 : StateT σ ProbComp α} {f : α → StateT σ ProbComp β} (s : σ)
    {y : β × σ} (hy : y ∈ support ((m1 >>= f).run s))
    (h1 : ∀ p ∈ support (m1.run s), p.2 = s)
    (h2 : ∀ a, y ∈ support ((f a).run s) → Q y.2) : Q y.2 := by
  simp only [StateT.run_bind, support_bind, Set.mem_iUnion] at hy
  rcases hy with ⟨⟨a, s'⟩, hp, hy'⟩; rw [h1 (a, s') hp] at hy'; exact h2 a hy'

private theorem prop_pure_noneResp_c2b {S : Setup} {Q : AuthHybridState S → Prop}
    (hst : AuthHybridState S) (hRefl : Q hst) {y : AuthResponse × AuthHybridState S}
    (hy : y ∈ support ((pure AuthResponse.noneResp : StateT (AuthHybridState S) ProbComp
      AuthResponse).run hst)) : Q y.2 := by
  rw [StateT.run_pure, mem_support_pure_iff] at hy; rcases hy with ⟨_, rfl⟩; exact hRefl

private theorem prop_if_noneResp_c2b {S : Setup} {Q : AuthHybridState S → Prop}
    (c : Prop) [Decidable c]
    (m : StateT (AuthHybridState S) ProbComp AuthResponse) (hst : AuthHybridState S)
    (hRefl : Q hst) {y : AuthResponse × AuthHybridState S}
    (h : ¬c → y ∈ support (m.run hst) → Q y.2)
    (hy : y ∈ support ((if c then pure AuthResponse.noneResp else m).run hst)) : Q y.2 := by
  split_ifs at hy with hc
  · exact prop_pure_noneResp_c2b hst hRefl hy
  · exact h hc hy

private theorem prop_set_bind_c2b {σ α : Type} {Q : σ → Prop}
    (s1 s0 : σ) {f : PUnit → StateT σ ProbComp α} {y : α × σ}
    (hy : y ∈ support ((set s1 >>= f).run s0))
    (hk : y ∈ support ((f PUnit.unit).run s1) → Q y.2) : Q y.2 := by
  rw [StateT.run_bind, StateT.run_set, pure_bind] at hy; exact hk hy

private theorem prop_set_pure_c2b {σ α : Type} {Q : σ → Prop}
    (s1 s0 : σ) (a : α) {y : α × σ} (h1 : Q s1)
    (hy : y ∈ support ((set s1 >>= fun _ => pure a : StateT σ ProbComp α).run s0)) : Q y.2 := by
  rw [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure, mem_support_pure_iff] at hy
  rcases hy with ⟨_, rfl⟩; exact h1

private theorem prop_set_ite_pure_c2b {σ α : Type} {Q : σ → Prop}
    (s1 s0 : σ) (c : Prop) [Decidable c] (a1 a2 : α) {y : α × σ} (h1 : Q s1)
    (hy : y ∈ support ((set s1 >>= fun _ => if c then pure a1 else pure a2 : StateT σ ProbComp α).run s0)) : Q y.2 := by
  rw [StateT.run_bind, StateT.run_set, pure_bind] at hy
  split_ifs at hy <;> (rw [StateT.run_pure, mem_support_pure_iff] at hy; rcases hy with ⟨_, rfl⟩; exact h1)

private theorem prop_bind_liftM_mem_c2b {σ α β : Type} {Q : σ → Prop}
    {d : ProbComp α} {f : α → StateT σ ProbComp β} (s : σ)
    {y : β × σ} (hy : y ∈ support ((liftM d >>= f).run s))
    (hk : ∀ a ∈ support d, y ∈ support ((f a).run s) → Q y.2) : Q y.2 := by
  simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
    support_bind, Set.mem_iUnion, mem_support_pure_iff] at hy
  rcases hy with ⟨⟨a, s'⟩, ⟨a', ha', hEq⟩, hy'⟩
  injection hEq with h1 h2; subst h1; subst h2; exact hk a ha' hy'

private theorem prop_ite_bind1_c2b {σ α β : Type} {Q : σ → Prop}
    {c : Prop} [Decidable c] {m1 m2 : StateT σ ProbComp α} {f : α → StateT σ ProbComp β}
    (s : σ) {y : β × σ}
    (hy : y ∈ support ((if c then m1 >>= f else m2 >>= f).run s))
    (h1 : ∀ p ∈ support (m1.run s), p.2 = s) (h2 : ∀ p ∈ support (m2.run s), p.2 = s)
    (hk : ∀ a, y ∈ support ((f a).run s) → Q y.2) : Q y.2 := by
  split_ifs at hy
  · exact prop_bind_state_eq_c2b s hy h1 hk
  · exact prop_bind_state_eq_c2b s hy h2 hk

private theorem prop_ite_bind2_c2b {σ α β γ : Type} {Q : σ → Prop}
    {c : Prop} [Decidable c] {m1 : ProbComp α} {g : α → β} {m2 : ProbComp β} {f : β → StateT σ ProbComp γ}
    (s : σ) {y : γ × σ}
    (hy : y ∈ support ((if c then (liftM m1 >>= fun a => pure (g a) >>= f) else (liftM m2 >>= f)).run s))
    (hk : ∀ b, y ∈ support ((f b).run s) → Q y.2) : Q y.2 := by
  split_ifs at hy
  · exact prop_bind_state_eq_c2b s hy (state_eq_of_liftM_c2b _ s) fun _ hy =>
      prop_bind_state_eq_c2b s hy (state_eq_of_pure_c2b _ s) hk
  · exact prop_bind_state_eq_c2b s hy (state_eq_of_liftM_c2b _ s) hk

private theorem prop_ite_bind3_c2b {σ α₁ α₂ β γ : Type} {Q : σ → Prop}
    {c : Prop} [Decidable c] {m1 : ProbComp α₁} {m2 : ProbComp α₂} {g : α₁ → α₂ → β}
    {mElse : StateT σ ProbComp β} {f : β → StateT σ ProbComp γ}
    (s : σ) {y : γ × σ}
    (hy : y ∈ support ((if c then (liftM m1 >>= fun a1 => liftM m2 >>= fun a2 => pure (g a1 a2) >>= f)
      else (mElse >>= f)).run s))
    (hElse : ∀ p ∈ support (mElse.run s), p.2 = s)
    (hk : ∀ b, y ∈ support ((f b).run s) → Q y.2) : Q y.2 := by
  split_ifs at hy
  · exact prop_bind_state_eq_c2b s hy (state_eq_of_liftM_c2b _ s) fun _ hy =>
      prop_bind_state_eq_c2b s hy (state_eq_of_liftM_c2b _ s) fun _ hy =>
        prop_bind_state_eq_c2b s hy (state_eq_of_pure_c2b _ s) hk
  · exact prop_bind_state_eq_c2b s hy hElse hk

private theorem mem_support_runAuthHybridSendKosk_elim {S : Setup} (stage : AuthHybridStage)
    (useRo : Bool) (P : Primitives) (sid : SessionId S) (u : Fin S.N_id)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes) (hst : AuthHybridState S)
    {y : AuthResponse × AuthHybridState S}
    (hy : y ∈ support ((runAuthHybridSendKosk stage useRo S P sid u bundle m0 m1).run hst))
    {Q : AuthHybridState S → Prop}
    (hUnch : Q hst)
    (hCacheOnly : ∀ roCache' rootRoCache',
      Q { hst with base := { hst.base with roCache := roCache', rootRoCache := rootRoCache' } })
    (hDone : ∀ (uEntry : PrincipalEntry)
      (_hNotUsed : hst.base.usedSendSessions.contains sid = false)
      (_hF : hst.base.principals.find? (fun (idx, _) => idx == u.val) = some (u.val, uEntry))
      (_hKosk : koskBundleOk P hst.base.principals hst.base.spkBundles hst.base.opkEntries
        hst.base.advKeys bundle = true)
      (ekASk kemCoins ephASk _spqrCoins ss kemCt : Bytes)
      (_hekLen : ekASk.length = 32)
      (_hKem : P.kemEncaps bundle.pqspkB kemCoins = some (ss, kemCt))
      (drKey : DRKey) (roCache' : List (Bytes × DRKey))
      (rk1 ck1_0 : Bytes) (rootRoCache' : List ((Bytes × Bytes) × Bytes × Bytes))
      (mkSeed ck1_1 : Bytes) (spqrSalt? : Option Bytes) (pqRatchetMsg : Bytes)
      (deriveMessageKeys : MessageKeys),
      let st := hst.base
      let ekAPk := P.x25519Base ekASk
      let ephAPk := P.x25519Base ephASk
      let peerPrincipal? := findHonestPrincipal P st.principals bundle.ikB
      let isFreshPeer : Bool := match peerPrincipal? with | some (_, pEntry) => !pEntry.corrupted | none => false
      let msgPlain := if isFreshPeer then (if stage.idealFreshAead then m0 else if st.secb then m1 else m0) else m0
      let (spkHon, opkHon, pqspkHon) := checkBundleProvenanceExact P st.principals st.spkBundles st.opkEntries bundle
      let spkHonIdeal := checkBundleSpkHonIdeal P st.principals st.spkBundles bundle
      let isIdealSend : Bool := isFreshPeer || (peerPrincipal?.isSome && spkHonIdeal && pqspkHon)
      let ad := firstMsgAD uEntry.ikAPk bundle.ikB ephAPk pqRatchetMsg
      let aeadCt := P.aeadEnc deriveMessageKeys ad msgPlain
      let sessEntry : AuthInitiatorEntry S := {
        sid := sid, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
        peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
        spkHonest := spkHon, opkHonest := opkHon, pqspkHonest := pqspkHon,
        ekASk := ekASk, ephASk := ephASk, fresh := isFreshPeer,
        challenged := isFreshPeer && (m0 != m1) }
      let (sentOPK', sentNoOPK') : List SentOPKEvent × List SentNoOPKEvent :=
        match peerPrincipal?, bundle.opkB? with
        | some (_, pEntry), some (_, opkPk) =>
          ({ a0 := uEntry.ikAPk, b0 := pEntry.ikAPk, sb := bundle.spkB, ob := opkPk,
             a1 := ekAPk, pk1 := bundle.pqspkB, ct := kemCt, m := msgPlain, matched := false } :: st.sentOPKEvents,
           st.sentNoOPKEvents)
        | some (_, pEntry), none =>
          (st.sentOPKEvents,
           { a0 := uEntry.ikAPk, b0 := pEntry.ikAPk, sb := bundle.spkB,
             a1 := ekAPk, pk1 := bundle.pqspkB, ct := kemCt, m := msgPlain, matched := false } :: st.sentNoOPKEvents)
        | none, _ => (st.sentOPKEvents, st.sentNoOPKEvents)
      let initRec : _root_.SignalPqxdh.Security.InitKemRecord S :=
        { sid := sid, pqspkPk := bundle.pqspkB, kemCt := kemCt, kemSs := ss }
      let idealEntry : IdealAuthSession S := {
        sid := sid, ikAPk := uEntry.ikAPk, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
        peerOpkPk? := bundle.opkB?.map Prod.snd, ekAPk := ekAPk, peerPqspkPk := bundle.pqspkB,
        kemCt := kemCt, ephAPk := ephAPk, spqrSalt? := spqrSalt?, pqRatchetMsg := pqRatchetMsg,
        ad := ad, aeadCt := aeadCt, msgPlain := msgPlain, drKey := drKey, rk1 := rk1,
        ck1_0 := ck1_0, mkSeed := mkSeed, ck1_1 := ck1_1, deriveMessageKeys := deriveMessageKeys }
      let idealSessions' := if isIdealSend then idealEntry :: hst.idealSessions else hst.idealSessions
      Q { hst with
        base := { st with
          sessions := sessEntry :: st.sessions,
          usedSendSessions := sid :: st.usedSendSessions,
          sentOPKEvents := sentOPK', sentNoOPKEvents := sentNoOPK',
          roCache := roCache', rootRoCache := rootRoCache' },
        initKemRecs := initRec :: hst.initKemRecs, idealSessions := idealSessions' }) :
    Q y.2 := by
  unfold runAuthHybridSendKosk at hy; rw [StateT.run_bind, StateT.run_get, pure_bind] at hy
  dsimp only at hy
  refine prop_if_noneResp_c2b _ _ hst hUnch (fun _ hy => ?_) hy
  refine prop_if_noneResp_c2b _ _ hst hUnch (fun hNotUsed hy => ?_) hy
  have hNotUsedF : hst.base.usedSendSessions.contains sid = false := Bool.eq_false_iff.mpr hNotUsed
  cases hF : hst.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => rw [hF] at hy; exact prop_pure_noneResp_c2b hst hUnch hy
  | some ue =>
    rcases ue with ⟨u0, uEntry⟩; rw [hF] at hy; dsimp only at hy
    have hu0Eq : u0 = u.val :=
      beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == u.val) hF)
    subst hu0Eq
    refine prop_if_noneResp_c2b _ _ hst hUnch (fun _ hy => ?_) hy
    refine prop_if_noneResp_c2b _ _ hst hUnch (fun hNotKosk hy => ?_) hy
    have hKosk : koskBundleOk P hst.base.principals hst.base.spkBundles hst.base.opkEntries
        hst.base.advKeys bundle = true := of_not_not_eq_true hNotKosk
    refine prop_bind_liftM_mem_c2b hst hy (fun ekASk hek hy => ?_)
    have hekLen : ekASk.length = 32 := length_of_mem_support_sampleScalar32 hek
    refine prop_bind_state_eq_c2b hst hy (state_eq_of_liftM_c2b _ hst) (fun kemCoins hy => ?_)
    refine prop_bind_state_eq_c2b hst hy (state_eq_of_liftM_c2b _ hst) (fun ephASk hy => ?_)
    refine prop_bind_state_eq_c2b hst hy (state_eq_of_liftM_c2b _ hst) (fun spqrCoins hy => ?_)
    refine prop_if_noneResp_c2b _ _ hst hUnch (fun _ hy => ?_) hy
    cases hKem : P.kemEncaps bundle.pqspkB kemCoins with
    | none => rw [hKem] at hy; exact prop_pure_noneResp_c2b hst hUnch hy
    | some ssCt =>
      rcases ssCt with ⟨ss, kemCt⟩; rw [hKem] at hy; dsimp only at hy
      refine prop_ite_bind2_c2b hst hy (fun ⟨drKey, roCache'⟩ hy => ?_)
      refine prop_ite_bind3_c2b hst hy (state_eq_of_liftM_c2b _ hst) (fun ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩ hy => ?_)
      refine prop_set_bind_c2b _ hst hy (fun hy => ?_)
      let hstC : AuthHybridState S :=
        { hst with base := { hst.base with roCache := roCache', rootRoCache := rootRoCache' } }
      refine prop_ite_bind3_c2b hstC hy (state_eq_of_pure_c2b _ hstC) (fun ⟨mkSeed, ck1_1⟩ hy => ?_)
      cases hSpqr : P.spqrInitSend drKey.pqrKey spqrCoins with
      | none => rw [hSpqr] at hy; exact prop_pure_noneResp_c2b hstC (hCacheOnly roCache' rootRoCache') hy
      | some spqrOut =>
        rcases spqrOut with ⟨_, spqrSalt?, pqRatchetMsg⟩; rw [hSpqr] at hy; dsimp only at hy
        refine prop_ite_bind1_c2b hstC hy
          (state_eq_of_liftM_c2b _ hstC) (state_eq_of_pure_c2b _ hstC) (fun deriveMessageKeys hy => ?_)
        exact prop_set_ite_pure_c2b _ hstC _ _ _
          (hDone uEntry hNotUsedF hF hKosk ekASk kemCoins ephASk spqrCoins ss kemCt hekLen hKem
            drKey roCache' rk1 ck1_0 rootRoCache' mkSeed ck1_1 spqrSalt? pqRatchetMsg deriveMessageKeys) hy

private theorem mem_support_pqxdhAuthHybridKoskImpl_recvOPK_elim {S : Setup}
    (stage : AuthHybridStage) (useRo checkAuth : Bool) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (hst : AuthHybridState S) {y : AuthResponse × AuthHybridState S}
    (hy : y ∈ support ((pqxdhAuthHybridKoskImpl stage useRo checkAuth S P (.recvOPK k j o msg)).run hst))
    {Q : AuthHybridState S → Prop}
    (hUnch : Q hst)
    (hDecOnly : ∀ (rRec : _root_.SignalPqxdh.Security.RecvKemRecord) roCache' rootRoCache',
      Q { hst with base := { hst.base with roCache := roCache', rootRoCache := rootRoCache' },
                   recvKemRecs := rRec :: hst.recvKemRecs })
    (hDone : ∀ (rRec : _root_.SignalPqxdh.Security.RecvKemRecord) roCache' rootRoCache' usedTriples'
      (wonAuth' : Bool) (sentOPK' : List SentOPKEvent) (recvdOPK' : List RecvdOPKEvent),
      (sentOPK' = hst.base.sentOPKEvents ∨
        ∃ recvEv, sentOPK' = (consumeMatchingSentOPK P recvEv hst.base.sentOPKEvents).2) →
      let opkEntries' := hst.base.opkEntries.map (fun (idx, e) =>
        if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
      Q { hst with
        base := { hst.base with
          hasWonAuth := wonAuth', opkEntries := opkEntries',
          usedRecvOPK := (k.val, j.val, o.val) :: hst.base.usedRecvOPK,
          seenKyberBaseKeys := usedTriples', sentOPKEvents := sentOPK',
          recvdOPKEvents := recvdOPK', roCache := roCache', rootRoCache := rootRoCache' },
        recvKemRecs := rRec :: hst.recvKemRecs }) :
    Q y.2 := by
  unfold pqxdhAuthHybridKoskImpl at hy; rw [StateT.run_bind, StateT.run_get, pure_bind] at hy
  dsimp only at hy
  refine prop_if_noneResp_c2b _ _ hst hUnch (fun _ hy => ?_) hy
  refine prop_if_noneResp_c2b _ _ hst hUnch (fun _ hy => ?_) hy
  refine prop_if_noneResp_c2b _ _ hst hUnch (fun _ hy => ?_) hy
  refine prop_if_noneResp_c2b _ _ hst hUnch (fun _ hy => ?_) hy
  cases hFk : hst.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none => rw [hFk] at hy; exact prop_pure_noneResp_c2b hst hUnch hy
  | some ke =>
    rcases ke with ⟨_, kEntry⟩; rw [hFk] at hy; dsimp only at hy
    cases hFb : hst.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => rw [hFb] at hy; exact prop_pure_noneResp_c2b hst hUnch hy
    | some kb =>
      rcases kb with ⟨_, bEntry⟩; rw [hFb] at hy; dsimp only at hy
      cases hFo : hst.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
      | none => rw [hFo] at hy; exact prop_pure_noneResp_c2b hst hUnch hy
      | some oo =>
        rcases oo with ⟨_, oEntry⟩; rw [hFo] at hy; dsimp only at hy
        refine prop_if_noneResp_c2b _ _ hst hUnch (fun _ hy => ?_) hy
        refine prop_if_noneResp_c2b _ _ hst hUnch (fun _ hy => ?_) hy
        cases hDec : P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
        | none => rw [hDec] at hy; exact prop_pure_noneResp_c2b hst hUnch hy
        | some ss =>
          rw [hDec] at hy; dsimp only at hy
          refine prop_set_bind_c2b _ hst hy (fun hy => ?_)
          refine prop_bind_state_eq_c2b _ hy (state_eq_of_liftM_c2b _ _)
            (fun ⟨res?, roCache', rootRoCache'⟩ hy => ?_)
          dsimp only at hy
          refine prop_set_bind_c2b _ _ hy (fun hy => ?_)
          cases res? with
          | none => dsimp only at hy; exact prop_pure_noneResp_c2b _ (hDecOnly _ roCache' rootRoCache') hy
          | some out =>
            rcases out with ⟨_, _, _, _⟩; dsimp only at hy
            cases hFS : findHonestPrincipal P hst.base.principals msg.hdr.ikAPk with
            | none =>
              rw [hFS] at hy; dsimp only at hy
              exact prop_set_pure_c2b _ _ _ (hDone _ roCache' rootRoCache' _ _ _ _ (Or.inl rfl)) hy
            | some se =>
              rcases se with ⟨_, senderEntry⟩; rw [hFS] at hy; dsimp only at hy
              split_ifs at hy
              · exact prop_set_pure_c2b _ _ _ (hDone _ roCache' rootRoCache' _ _ _ _ (Or.inr ⟨_, rfl⟩)) hy
              · exact prop_set_pure_c2b _ _ _ (hDone _ roCache' rootRoCache' _ _ _ _ (Or.inl rfl)) hy

private theorem mem_support_pqxdhAuthHybridKoskImpl_recvNoOPK_elim {S : Setup}
    (stage : AuthHybridStage) (useRo checkAuth : Bool) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (hst : AuthHybridState S) {y : AuthResponse × AuthHybridState S}
    (hy : y ∈ support ((pqxdhAuthHybridKoskImpl stage useRo checkAuth S P (.recvNoOPK k j l msg)).run hst))
    {Q : AuthHybridState S → Prop}
    (hUnch : Q hst)
    (hDecOnly : ∀ (rRec : _root_.SignalPqxdh.Security.RecvKemRecord) roCache' rootRoCache',
      Q { hst with base := { hst.base with roCache := roCache', rootRoCache := rootRoCache' },
                   recvKemRecs := rRec :: hst.recvKemRecs })
    (hDone : ∀ (rRec : _root_.SignalPqxdh.Security.RecvKemRecord) roCache' rootRoCache' usedTriples'
      (wonAuth' : Bool) (sentNoOPK' : List SentNoOPKEvent) (recvdNoOPK' : List RecvdNoOPKEvent),
      (sentNoOPK' = hst.base.sentNoOPKEvents ∨
        ∃ recvEv, sentNoOPK' = (consumeMatchingSentNoOPK P recvEv hst.base.sentNoOPKEvents).2) →
      Q { hst with
        base := { hst.base with
          hasWonAuth := wonAuth', usedRecvNoOPK := (k.val, j.val, l.val) :: hst.base.usedRecvNoOPK,
          seenKyberBaseKeys := usedTriples', sentNoOPKEvents := sentNoOPK',
          recvdNoOPKEvents := recvdNoOPK', roCache := roCache', rootRoCache := rootRoCache' },
        recvKemRecs := rRec :: hst.recvKemRecs }) :
    Q y.2 := by
  unfold pqxdhAuthHybridKoskImpl at hy; rw [StateT.run_bind, StateT.run_get, pure_bind] at hy
  dsimp only at hy
  refine prop_if_noneResp_c2b _ _ hst hUnch (fun _ hy => ?_) hy
  refine prop_if_noneResp_c2b _ _ hst hUnch (fun _ hy => ?_) hy
  refine prop_if_noneResp_c2b _ _ hst hUnch (fun _ hy => ?_) hy
  refine prop_if_noneResp_c2b _ _ hst hUnch (fun _ hy => ?_) hy
  cases hFk : hst.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none => rw [hFk] at hy; exact prop_pure_noneResp_c2b hst hUnch hy
  | some ke =>
    rcases ke with ⟨_, kEntry⟩; rw [hFk] at hy; dsimp only at hy
    cases hFb : hst.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => rw [hFb] at hy; exact prop_pure_noneResp_c2b hst hUnch hy
    | some kb =>
      rcases kb with ⟨_, bEntry⟩; rw [hFb] at hy; dsimp only at hy
      refine prop_if_noneResp_c2b _ _ hst hUnch (fun _ hy => ?_) hy
      cases hDec : P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
      | none => rw [hDec] at hy; exact prop_pure_noneResp_c2b hst hUnch hy
      | some ss =>
        rw [hDec] at hy; dsimp only at hy
        refine prop_set_bind_c2b _ hst hy (fun hy => ?_)
        refine prop_bind_state_eq_c2b _ hy (state_eq_of_liftM_c2b _ _)
          (fun ⟨res?, roCache', rootRoCache'⟩ hy => ?_)
        dsimp only at hy
        refine prop_set_bind_c2b _ _ hy (fun hy => ?_)
        cases res? with
        | none => dsimp only at hy; exact prop_pure_noneResp_c2b _ (hDecOnly _ roCache' rootRoCache') hy
        | some out =>
          rcases out with ⟨_, _, _, _⟩; dsimp only at hy
          cases hFS : findHonestPrincipal P hst.base.principals msg.hdr.ikAPk with
          | none =>
            rw [hFS] at hy; dsimp only at hy
            exact prop_set_pure_c2b _ _ _ (hDone _ roCache' rootRoCache' _ _ _ _ (Or.inl rfl)) hy
          | some se =>
            rcases se with ⟨_, senderEntry⟩; rw [hFS] at hy; dsimp only at hy
            split_ifs at hy
            · exact prop_set_pure_c2b _ _ _ (hDone _ roCache' rootRoCache' _ _ _ _ (Or.inr ⟨_, rfl⟩)) hy
            · exact prop_set_pure_c2b _ _ _ (hDone _ roCache' rootRoCache' _ _ _ _ (Or.inl rfl)) hy

private theorem prop_of_liftAuthBase_c2b {S : Setup} {Q : AuthHybridState S → Prop}
    (m : StateT (AuthState S) ProbComp AuthResponse) (hst : AuthHybridState S)
    (h : ∀ p ∈ support (m.run hst.base), Q { hst with base := p.2 })
    {y : AuthResponse × AuthHybridState S}
    (hy : y ∈ support ((liftAuthBase m).run hst)) : Q y.2 := by
  unfold liftAuthBase at hy
  simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
    StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
    support_bind, Set.mem_iUnion, mem_support_pure_iff] at hy
  rcases hy with ⟨⟨resp, base'⟩, hp, _, rfl⟩; exact h (resp, base') hp

private theorem mem_support_pqxdhAuthImpl_nonSendRecv_elim {S : Setup}
    (useRo checkAuth : Bool) (P : Primitives) (q : AuthQuery S)
    (hNotSR : match q with | .sendOPK _ _ _ _ _ | .sendNoOPK _ _ _ _ _ | .recvOPK _ _ _ _ | .recvNoOPK _ _ _ _ => False | _ => True)
    (st : AuthState S) {p : AuthResponse × AuthState S}
    (hp : p ∈ support ((pqxdhAuthImpl useRo checkAuth S P q).run st))
    {Q : AuthState S → Prop}
    (hUnch : Q st)
    (hInitPrin : ∀ (u : Fin S.N_id) (entry : PrincipalEntry),
      st.principals.any (fun (idx, _) => idx == u.val) = false →
      entry.secIKA0.length = 32 → entry.ikAPk = P.x25519Base entry.secIKA0 →
      Q { st with principals := (u.val, entry) :: st.principals })
    (hCorruptIK : ∀ (u : Fin S.N_id),
      Q { st with principals := st.principals.map (fun (idx, e) =>
        if idx == u.val then (idx, { e with corrupted := true }) else (idx, e)) })
    (hGenSPK : ∀ (u : Fin S.N_id) (j : Fin S.N_recv) (uEntry : PrincipalEntry) (bEntry : SpkBundleEntry),
      st.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = false →
      (u.val, uEntry) ∈ st.principals →
      bEntry.spkSk.length = 32 → bEntry.spkPk = P.x25519Base bEntry.spkSk →
      (∃ kpCoins, (P.kemKeyGen kpCoins).1 = bEntry.pqspkPk ∧ (P.kemKeyGen kpCoins).2 = bEntry.pqspkSk) →
      Q { st with spkBundles := ((u.val, j.val), bEntry) :: st.spkBundles })
    (hGenOPK : ∀ (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (oEntry : OpkEntry),
      st.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) = false →
      oEntry.opkSk.length = 32 → oEntry.opkPk = P.x25519Base oEntry.opkSk →
      Q { st with opkEntries := ((u.val, j.val, o.val), oEntry) :: st.opkEntries })
    (hRegisterKey : ∀ (sk : Bytes), sk.length = 32 →
      Q { st with advKeys := (sk, P.x25519Base sk) :: st.advKeys })
    (hRoOnly : ∀ roCache' rootRoCache', Q { st with roCache := roCache', rootRoCache := rootRoCache' }) :
    Q p.2 := by
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact hNotSR.elim
  | initPrin u =>
    unfold pqxdhAuthImpl at hp; rw [StateT.run_bind, StateT.run_get, pure_bind] at hp; dsimp only at hp
    cases hFresh : st.principals.any (fun (idx, _) => idx == u.val)
    · simp only [hFresh, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
        support_bind, Set.mem_iUnion, mem_support_pure_iff] at hp
      rcases hp with ⟨sec0, hSec0, secSign, _, _, rfl⟩
      exact hInitPrin u _ hFresh (length_of_mem_support_sampleScalar32 hSec0) rfl
    · simp only [hFresh, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp
      rcases hp with ⟨_, rfl⟩; exact hUnch
  | corruptIK u =>
    unfold pqxdhAuthImpl at hp; rw [StateT.run_bind, StateT.run_get, pure_bind] at hp; dsimp only at hp
    cases hF : st.principals.find? (fun (idx, _) => idx == u.val) with
    | none =>
      rw [hF] at hp; simp only [StateT.run_pure, mem_support_pure_iff] at hp; rcases hp with ⟨_, rfl⟩; exact hUnch
    | some ue =>
      rw [hF] at hp; simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
        mem_support_pure_iff] at hp; rcases hp with ⟨_, rfl⟩; exact hCorruptIK u
  | genSPK u j =>
    unfold pqxdhAuthImpl at hp; rw [StateT.run_bind, StateT.run_get, pure_bind] at hp; dsimp only at hp
    cases hFresh : st.spkBundles.any (fun (k, _) => k == (u.val, j.val))
    · simp only [hFresh, Bool.false_eq_true, ↓reduceIte] at hp
      cases hF : st.principals.find? (fun (idx, _) => idx == u.val) with
      | none =>
        rw [hF] at hp; simp only [StateT.run_pure, mem_support_pure_iff] at hp; rcases hp with ⟨_, rfl⟩; exact hUnch
      | some ue =>
        rcases ue with ⟨u0, uEntry⟩; rw [hF] at hp; dsimp only at hp
        have hu0Mem := List.mem_of_find?_eq_some hF
        have hu0Eq : u0 = u.val :=
          beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == u.val) hF)
        subst hu0Eq
        simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, bind_assoc, pure_bind, support_bind, Set.mem_iUnion, mem_support_pure_iff] at hp
        rcases hp with ⟨spkSk, hSpkSk, rSpk, _, ⟨pqPk, pqSk⟩, hPq, rPq, _, _, rfl⟩
        have hKemSeed : ∃ kpCoins, (P.kemKeyGen kpCoins).1 = pqPk ∧ (P.kemKeyGen kpCoins).2 = pqSk := by
          unfold sampleKemKeyGen at hPq
          simp only [support_bind, Set.mem_iUnion, mem_support_pure_iff] at hPq
          rcases hPq with ⟨seed, _, hEq⟩
          exact ⟨seed, congrArg Prod.fst hEq.symm, congrArg Prod.snd hEq.symm⟩
        exact hGenSPK u j uEntry _ hFresh hu0Mem (length_of_mem_support_sampleScalar32 hSpkSk) rfl hKemSeed
    · simp only [hFresh, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp
      rcases hp with ⟨_, rfl⟩; exact hUnch
  | genOPK u j o =>
    unfold pqxdhAuthImpl at hp; rw [StateT.run_bind, StateT.run_get, pure_bind] at hp; dsimp only at hp
    cases hFresh : st.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))
    · simp only [hFresh, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
        support_bind, Set.mem_iUnion, mem_support_pure_iff] at hp
      rcases hp with ⟨opkSk, hOpkSk, _, rfl⟩
      exact hGenOPK u j o _ hFresh (length_of_mem_support_sampleScalar32 hOpkSk) rfl
    · simp only [hFresh, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp
      rcases hp with ⟨_, rfl⟩; exact hUnch
  | registerKey sk =>
    unfold pqxdhAuthImpl at hp; rw [StateT.run_bind, StateT.run_get, pure_bind] at hp; dsimp only at hp
    cases hReg : registerAdvKey P st.advKeys sk with
    | none =>
      rw [hReg] at hp; simp only [StateT.run_pure, mem_support_pure_iff] at hp; rcases hp with ⟨_, rfl⟩; exact hUnch
    | some pa =>
      rcases pa with ⟨pk, advKeys'⟩; rw [hReg] at hp
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, mem_support_pure_iff] at hp
      rcases hp with ⟨_, rfl⟩; unfold registerAdvKey at hReg
      cases hLenNe : (sk.length != 32)
      · rw [hLenNe] at hReg; simp only [Bool.false_eq_true, ↓reduceIte] at hReg
        injection hReg with hPair; injection hPair with hPk hAdv'
        subst hPk; subst hAdv'
        exact hRegisterKey sk (by revert hLenNe; simp)
      · rw [hLenNe] at hReg; nomatch hReg
  | roQuery _ | roRootQuery _ _ =>
    unfold pqxdhAuthImpl at hp; rw [StateT.run_bind, StateT.run_get, pure_bind] at hp; dsimp only at hp
    split_ifs at hp
    · rw [StateT.run_pure, mem_support_pure_iff] at hp; rcases hp with ⟨_, rfl⟩; exact hUnch
    · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
        StateT.run_pure, bind_assoc, pure_bind, support_bind, Set.mem_iUnion, mem_support_pure_iff] at hp
      rcases hp with ⟨⟨_, _⟩, _, _, rfl⟩; exact hRoOnly _ _
  | revealDhSecrets =>
    unfold pqxdhAuthImpl at hp; rw [StateT.run_bind, StateT.run_get, pure_bind] at hp; dsimp only at hp
    split_ifs at hp <;> (rw [StateT.run_pure, mem_support_pure_iff] at hp; rcases hp with ⟨_, rfl⟩; exact hUnch)

theorem authHybridTraceSub_runAuthHybridSendKosk {S : Setup} (stage : AuthHybridStage)
    (useRo : Bool) (P : Primitives) (sid : SessionId S) (u : Fin S.N_id)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes) (hst : AuthHybridState S)
    {y : AuthResponse × AuthHybridState S}
    (hy : y ∈ support ((runAuthHybridSendKosk stage useRo S P sid u bundle m0 m1).run hst)) :
    AuthHybridTraceSub hst y.2 := by
  refine mem_support_runAuthHybridSendKosk_elim stage useRo P sid u bundle m0 m1 hst hy
    (AuthHybridTraceSub.refl hst)
    (fun _ _ => ⟨⟨.refl _, .refl _, .refl _, .refl _, .refl _⟩, .refl _, .refl _, .refl _⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      ⟨⟨.refl _, .refl _, .refl _, .refl _, List.sublist_cons_self _ _⟩,
        List.sublist_cons_self _ _, .refl _, sublist_ite_cons_self_c2b _ _ _⟩)

theorem authHybridTraceSub_pqxdhAuthHybridKoskImpl {S : Setup} (stage : AuthHybridStage)
    (useRo checkAuth : Bool) (P : Primitives) (q : AuthQuery S) (hst : AuthHybridState S)
    {y : AuthResponse × AuthHybridState S}
    (hy : y ∈ support ((pqxdhAuthHybridKoskImpl stage useRo checkAuth S P q).run hst)) :
    AuthHybridTraceSub hst y.2 := by
  have hRefl := AuthHybridTraceSub.refl hst
  cases q with
  | sendOPK u i bundle m0 m1 =>
    unfold pqxdhAuthHybridKoskImpl at hy; rw [StateT.run_bind, StateT.run_get, pure_bind] at hy; dsimp only at hy
    refine prop_if_noneResp_c2b _ _ hst hRefl (fun _ hy => prop_if_noneResp_c2b _ _ hst hRefl
      (fun _ hy => authHybridTraceSub_runAuthHybridSendKosk stage useRo P (.sendOPK u i) u bundle m0 m1 hst hy) hy) hy
  | sendNoOPK u i bundle m0 m1 =>
    unfold pqxdhAuthHybridKoskImpl at hy; rw [StateT.run_bind, StateT.run_get, pure_bind] at hy; dsimp only at hy
    refine prop_if_noneResp_c2b _ _ hst hRefl (fun _ hy => prop_if_noneResp_c2b _ _ hst hRefl
      (fun _ hy => authHybridTraceSub_runAuthHybridSendKosk stage useRo P (.sendNoOPK u i) u bundle m0 m1 hst hy) hy) hy
  | recvOPK k j o msg =>
    refine mem_support_pqxdhAuthHybridKoskImpl_recvOPK_elim stage useRo checkAuth P k j o msg hst hy hRefl
      (fun _ _ _ => ⟨⟨.refl _, .refl _, .refl _, .refl _, .refl _⟩, .refl _, List.sublist_cons_self _ _, .refl _⟩)
      (fun _ _ _ _ _ _ _ _ =>
        ⟨⟨.refl _, .refl _, by rw [map_opk_keys_consume], .refl _, .refl _⟩,
          .refl _, List.sublist_cons_self _ _, .refl _⟩)
  | recvNoOPK k j l msg =>
    refine mem_support_pqxdhAuthHybridKoskImpl_recvNoOPK_elim stage useRo checkAuth P k j l msg hst hy hRefl
      (fun _ _ _ => ⟨⟨.refl _, .refl _, .refl _, .refl _, .refl _⟩, .refl _, List.sublist_cons_self _ _, .refl _⟩)
      (fun _ _ _ _ _ _ _ _ =>
        ⟨⟨.refl _, .refl _, .refl _, .refl _, .refl _⟩, .refl _, List.sublist_cons_self _ _, .refl _⟩)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    unfold pqxdhAuthHybridKoskImpl at hy; rw [StateT.run_bind, StateT.run_get, pure_bind] at hy; dsimp only at hy
    refine prop_if_noneResp_c2b _ _ hst hRefl (fun _ hy => prop_of_liftAuthBase_c2b _ hst (fun p hp => ?_) hy) hy
    refine mem_support_pqxdhAuthImpl_nonSendRecv_elim
      (Q := fun st => AuthHybridTraceSub hst { hst with base := st })
      useRo checkAuth P _ trivial hst.base hp hRefl
      (fun _ _ _ _ _ => ⟨⟨List.sublist_cons_self _ _, .refl _, .refl _, .refl _, .refl _⟩, .refl _, .refl _, .refl _⟩)
      (fun u => ⟨⟨by dsimp only; rw [map_prin_keys_corrupt], .refl _, .refl _, .refl _, .refl _⟩, .refl _, .refl _,
          .refl _⟩)
      (fun _ _ _ _ _ _ _ _ _ => ⟨⟨.refl _, List.sublist_cons_self _ _, .refl _, .refl _, .refl _⟩, .refl _, .refl _,
          .refl _⟩)
      (fun _ _ _ _ _ _ _ => ⟨⟨.refl _, .refl _, List.sublist_cons_self _ _, .refl _, .refl _⟩, .refl _, .refl _,
          .refl _⟩)
      (fun _ _ => ⟨⟨.refl _, .refl _, .refl _, List.sublist_cons_self _ _, .refl _⟩, .refl _, .refl _, .refl _⟩)
      (fun _ _ => ⟨⟨.refl _, .refl _, .refl _, .refl _, .refl _⟩, .refl _, .refl _, .refl _⟩)

/-! ## Key-store invariant -/

/-- Key-store invariant combining `ValidAuthKeyStores` and `ValidSessionIds`. -/
@[expose] def ValidAuthKeyStoresFull (S : Setup) (P : Primitives) (st : AuthState S) : Prop :=
  ValidAuthKeyStores S P st ∧
  ValidSessionIds S ((sessPksAuth S P st).map Prod.fst) ∧
  st.usedSendSessions = (sessPksAuth S P st).map Prod.fst

theorem validAuthKeyStoresFull_empty (S : Setup) (P : Primitives) (secb : Bool) :
    ValidAuthKeyStoresFull S P (AuthState.empty S secb) :=
  ⟨validAuthKeyStores_empty S P secb, (validEcLists_nil S).2.2.2, rfl⟩

theorem validAuthKeyStoresFull_lengths_le (S : Setup) (P : Primitives) (st : AuthState S)
    (hV : ValidAuthKeyStoresFull S P st) :
    st.principals.length ≤ S.N_dh ∧
    st.spkBundles.length ≤ S.N_dh ∧
    st.opkEntries.length ≤ S.N_dh ∧
    st.sessions.length ≤ S.N_dh := by
  have hLen := validTaggedPks_length_le_fg (validTaggedPks_ecTaggedFromLists S P
    st.principals st.spkBundles st.opkEntries (sessPksAuth S P st)
    ⟨hV.1.1, hV.1.2.1, hV.1.2.2.1, hV.2.1⟩)
  unfold ecTaggedFromLists sessPksAuth at hLen
  simp only [List.length_append, List.length_map] at hLen
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem validAuthKeyStores_of_fields_eq {S : Setup} {P : Primitives} {st1 st2 : AuthState S}
    (hV : ValidAuthKeyStores S P st1)
    (hPrin : st2.principals = st1.principals := by rfl)
    (hSpk : st2.spkBundles = st1.spkBundles := by rfl)
    (hOpk : st2.opkEntries = st1.opkEntries := by rfl)
    (hAdv : st2.advKeys = st1.advKeys := by rfl) :
    ValidAuthKeyStores S P st2 := by
  rcases hV with ⟨hVP, hVS, hVO, hPrins, hSpks, hOpks, hAdvs⟩
  exact ⟨hPrin ▸ hVP, hSpk ▸ hVS, hOpk ▸ hVO, hPrin ▸ hPrins, by rw [hSpk, hPrin]; exact hSpks,
    hOpk ▸ hOpks, hAdv ▸ hAdvs⟩

theorem validAuthKeyStoresFull_of_fields_eq {S : Setup} {P : Primitives} {st1 st2 : AuthState S}
    (hV : ValidAuthKeyStoresFull S P st1)
    (hPrin : st2.principals = st1.principals := by rfl)
    (hSpk : st2.spkBundles = st1.spkBundles := by rfl)
    (hOpk : st2.opkEntries = st1.opkEntries := by rfl)
    (hAdv : st2.advKeys = st1.advKeys := by rfl)
    (hSess : st2.sessions = st1.sessions := by rfl)
    (hUsed : st2.usedSendSessions = st1.usedSendSessions := by rfl) :
    ValidAuthKeyStoresFull S P st2 :=
  ⟨validAuthKeyStores_of_fields_eq hV.1 hPrin hSpk hOpk hAdv,
   by unfold sessPksAuth; rw [hSess]; exact hV.2.1,
   by unfold sessPksAuth; rw [hUsed, hSess]; exact hV.2.2⟩

theorem validAuthKeyStoresFull_runAuthHybridSendKosk {S : Setup} (stage : AuthHybridStage)
    (useRo : Bool) (P : Primitives) (sid : SessionId S) (hSend : IsSendSessionId S sid)
    (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (hst : AuthHybridState S) (hV : ValidAuthKeyStoresFull S P hst.base)
    {y : AuthResponse × AuthHybridState S}
    (hy : y ∈ support ((runAuthHybridSendKosk stage useRo S P sid u bundle m0 m1).run hst)) :
    ValidAuthKeyStoresFull S P y.2.base := by
  refine mem_support_runAuthHybridSendKosk_elim (Q := fun s => ValidAuthKeyStoresFull S P s.base)
    stage useRo P sid u bundle m0 m1 hst hy hV
    (fun _ _ => validAuthKeyStoresFull_of_fields_eq hV)
    (fun _ hNotUsed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
  have hFresh' : ((sessPksAuth S P hst.base).map Prod.fst).any (fun s => s == sid) = false := by
    rw [← hV.2.2]; revert hNotUsed; simp; rintro h x hx rfl; exact h hx
  exact ⟨validAuthKeyStores_of_fields_eq hV.1,
    (validSessionIds_cons S sid ((sessPksAuth S P hst.base).map Prod.fst) hSend hV.2.1 hFresh').1,
    by rw [hV.2.2]; rfl⟩

theorem validAuthKeyStoresFull_pqxdhAuthHybridKoskImpl {S : Setup} (stage : AuthHybridStage)
    (useRo checkAuth : Bool) (P : Primitives) (q : AuthQuery S)
    (hst : AuthHybridState S) (hV : ValidAuthKeyStoresFull S P hst.base)
    {y : AuthResponse × AuthHybridState S}
    (hy : y ∈ support ((pqxdhAuthHybridKoskImpl stage useRo checkAuth S P q).run hst)) :
    ValidAuthKeyStoresFull S P y.2.base := by
  rcases hV with ⟨⟨hVP, hVS, hVO, hPrins, hSpks, hOpks, hAdvs⟩, hVSess, hUsed⟩
  have hV : ValidAuthKeyStoresFull S P hst.base := ⟨⟨hVP, hVS, hVO, hPrins, hSpks, hOpks, hAdvs⟩, hVSess, hUsed⟩
  cases q with
  | sendOPK u i bundle m0 m1 =>
    unfold pqxdhAuthHybridKoskImpl at hy; rw [StateT.run_bind, StateT.run_get, pure_bind] at hy; dsimp only at hy
    refine prop_if_noneResp_c2b (Q := fun s => ValidAuthKeyStoresFull S P s.base) _ _ hst hV
      (fun _ hy => prop_if_noneResp_c2b (Q := fun s => ValidAuthKeyStoresFull S P s.base) _ _ hst hV
        (fun _ hy => validAuthKeyStoresFull_runAuthHybridSendKosk stage useRo P
            (.sendOPK u i) trivial u bundle m0 m1 hst hV hy) hy) hy
  | sendNoOPK u i bundle m0 m1 =>
    unfold pqxdhAuthHybridKoskImpl at hy; rw [StateT.run_bind, StateT.run_get, pure_bind] at hy; dsimp only at hy
    refine prop_if_noneResp_c2b (Q := fun s => ValidAuthKeyStoresFull S P s.base) _ _ hst hV
      (fun _ hy => prop_if_noneResp_c2b (Q := fun s => ValidAuthKeyStoresFull S P s.base) _ _ hst hV
        (fun _ hy => validAuthKeyStoresFull_runAuthHybridSendKosk stage useRo P
            (.sendNoOPK u i) trivial u bundle m0 m1 hst hV hy) hy) hy
  | recvOPK k j o msg =>
    refine mem_support_pqxdhAuthHybridKoskImpl_recvOPK_elim (Q := fun s => ValidAuthKeyStoresFull S P s.base)
      stage useRo checkAuth P k j o msg hst hy hV
      (fun _ _ _ => validAuthKeyStoresFull_of_fields_eq hV)
      (fun _ _ _ _ _ _ _ _ => ⟨⟨hVP, hVS,
        (validOpkEntries_map_consumed S P (k.val, j.val, o.val) hst.base.opkEntries hVO).1,
        hPrins, hSpks, fun kv hkv => by
          rcases List.mem_map.mp hkv with ⟨⟨idx, e⟩, heMem, hEq⟩
          have hO := hOpks (idx, e) heMem; dsimp only at hEq; split_ifs at hEq <;> (subst hEq; exact hO),
        hAdvs⟩, hVSess, hUsed⟩)
  | recvNoOPK k j l msg =>
    refine mem_support_pqxdhAuthHybridKoskImpl_recvNoOPK_elim (Q := fun s => ValidAuthKeyStoresFull S P s.base)
      stage useRo checkAuth P k j l msg hst hy hV
      (fun _ _ _ => validAuthKeyStoresFull_of_fields_eq hV)
      (fun _ _ _ _ _ _ _ _ => validAuthKeyStoresFull_of_fields_eq hV)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    unfold pqxdhAuthHybridKoskImpl at hy; rw [StateT.run_bind, StateT.run_get, pure_bind] at hy; dsimp only at hy
    refine prop_if_noneResp_c2b (Q := fun s => ValidAuthKeyStoresFull S P s.base) _ _ hst hV
      (fun _ hy => prop_of_liftAuthBase_c2b (Q := fun s => ValidAuthKeyStoresFull S P s.base) _ hst
          (fun p hp => ?_) hy) hy
    refine mem_support_pqxdhAuthImpl_nonSendRecv_elim useRo checkAuth P _ trivial hst.base hp hV
      (fun u entry hFresh hLen hPk =>
        ⟨⟨(validPrincipals_cons S u entry hst.base.principals hVP hFresh).1, hVS, hVO,
          fun kv hkv => by rcases List.mem_cons.mp hkv with rfl | hM; exact ⟨hLen, hPk⟩; exact hPrins kv hM,
          fun kv hkv => by rcases hSpks kv hkv with ⟨h1, h2, ⟨uE, huE⟩, h4⟩; exact ⟨h1, h2, ⟨uE, List.mem_cons_of_mem _ huE⟩, h4⟩,
          hOpks, hAdvs⟩, hVSess, hUsed⟩)
      (fun u =>
        ⟨⟨(validPrincipals_map_corrupted S P u.val hst.base.principals hVP).1, hVS, hVO,
          fun kv hkv => by
            rcases List.mem_map.mp hkv with ⟨⟨idx, e⟩, heMem, hEq⟩
            have hP0 := hPrins (idx, e) heMem; dsimp only at hEq; split_ifs at hEq <;> (subst hEq; exact hP0),
          fun kv hkv => by
            rcases hSpks kv hkv with ⟨h1, h2, ⟨uE, huE⟩, h4⟩
            refine ⟨h1, h2, ⟨if kv.1.1 == u.val then { uE with corrupted := true } else uE, ?_⟩, h4⟩
            have hMap := List.mem_map_of_mem (f := fun ((idx, e) : Nat × PrincipalEntry) =>
              if idx == u.val then (idx, { e with corrupted := true }) else (idx, e)) huE
            dsimp only at hMap; split_ifs at hMap ⊢ <;> exact hMap,
          hOpks, hAdvs⟩, hVSess, hUsed⟩)
      (fun u j uEntry bEntry hFresh huMem hLen hPk hKem =>
        ⟨⟨hVP, (validSpkBundles_cons S u j bEntry hst.base.spkBundles hVS hFresh).1, hVO, hPrins,
          fun kv hkv => by rcases List.mem_cons.mp hkv with rfl | hM; exact ⟨hLen, hPk, ⟨uEntry, huMem⟩, hKem⟩; exact hSpks kv hM,
          hOpks, hAdvs⟩, hVSess, hUsed⟩)
      (fun u j o oEntry hFresh hLen hPk =>
        ⟨⟨hVP, hVS, (validOpkEntries_cons S u j o oEntry hst.base.opkEntries hVO hFresh).1, hPrins, hSpks,
          fun kv hkv => by rcases List.mem_cons.mp hkv with rfl | hM; exact ⟨hLen, hPk⟩; exact hOpks kv hM,
          hAdvs⟩, hVSess, hUsed⟩)
      (fun sk hLen =>
        ⟨⟨hVP, hVS, hVO, hPrins, hSpks, hOpks,
          fun kv hkv => by rcases List.mem_cons.mp hkv with rfl | hM; exact ⟨hLen, rfl⟩; exact hAdvs kv hM⟩,
          hVSess, hUsed⟩)
      (fun _ _ => validAuthKeyStoresFull_of_fields_eq hV)

/-! ## Ideal-session and responder handshake invariants -/

theorem koskBundleOk_imp_validPeerKeys {S : Setup} (P : Primitives) (st : AuthState S)
    (hKS : ValidAuthKeyStores S P st) (bundle : PreKeyBundleInput)
    (hKosk : koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle = true) :
    (∃ skB, skB.length = 32 ∧ P.pow8 bundle.ikB = P.pow8 (P.x25519Base skB)) ∧
    (∃ skSpk, skSpk.length = 32 ∧ P.pow8 bundle.spkB = P.pow8 (P.x25519Base skSpk)) ∧
    (∀ opkPk, bundle.opkB?.map Prod.snd = some opkPk →
      ∃ skOpk, skOpk.length = 32 ∧ P.pow8 opkPk = P.pow8 (P.x25519Base skOpk)) := by
  rcases hKS with ⟨_, _, _, hPrins, hSpks, hOpks, hAdvs⟩; unfold koskBundleOk at hKosk
  rcases Bool.and_eq_true_iff.mp hKosk with ⟨hKosk12, hKosk3⟩
  rcases Bool.and_eq_true_iff.mp hKosk12 with ⟨hKosk1, hKosk2⟩
  have hOfAdv : ∀ pk, isAdvRegistered P st.advKeys pk = true →
      ∃ sk, sk.length = 32 ∧ P.pow8 pk = P.pow8 (P.x25519Base sk) := fun pk hA => by
    rcases List.any_eq_true.mp hA with ⟨⟨sk, pk'⟩, hMem, hPow⟩
    rcases hAdvs (sk, pk') hMem with ⟨hLen, hPk⟩
    dsimp only at hPow hLen hPk
    exact ⟨sk, hLen, by rw [beq_iff_eq.mp hPow, hPk]⟩
  refine ⟨?_, ?_, ?_⟩
  · rcases Bool.or_eq_true_iff.mp hKosk1 with hId | hAdv
    · unfold isGameIdKey findHonestPrincipal at hId
      cases hF : st.principals.find? (fun (_, e) => P.pow8 bundle.ikB == P.pow8 e.ikAPk) with
      | none => rw [hF] at hId; nomatch hId
      | some ke =>
        rcases ke with ⟨k, e⟩; rcases hPrins (k, e) (List.mem_of_find?_eq_some hF) with ⟨hLen, hPk⟩
        have hPow : P.pow8 bundle.ikB = P.pow8 e.ikAPk :=
          beq_iff_eq.mp (List.find?_some (p := fun
              (x : Nat × PrincipalEntry) => P.pow8 bundle.ikB == P.pow8 x.2.ikAPk) hF)
        exact ⟨e.secIKA0, hLen, by rw [hPow, hPk]⟩
    · exact hOfAdv _ hAdv
  · rcases Bool.or_eq_true_iff.mp hKosk2 with hSpk | hAdv
    · rcases List.any_eq_true.mp hSpk with ⟨⟨idx, b⟩, hMem, hPow⟩
      rcases hSpks (idx, b) hMem with ⟨hLen, hPk, _, _⟩
      exact ⟨b.spkSk, hLen, by rw [← beq_iff_eq.mp hPow, hPk]⟩
    · exact hOfAdv _ hAdv
  · intro opkPk hMap
    cases hOpk : bundle.opkB? with
    | none => rw [hOpk] at hMap; nomatch hMap
    | some idPk =>
      rcases idPk with ⟨_, opkPk0⟩; rw [hOpk, Option.map_some, Option.some.injEq] at hMap
      subst hMap; rw [hOpk] at hKosk3; dsimp only at hKosk3
      rcases Bool.or_eq_true_iff.mp hKosk3 with hOpkG | hAdv
      · rcases List.any_eq_true.mp hOpkG with ⟨⟨idx, o⟩, hMem, hPow⟩
        rcases hOpks (idx, o) hMem with ⟨hLen, hPk⟩
        exact ⟨o.opkSk, hLen, by rw [← beq_iff_eq.mp hPow, hPk]⟩
      · exact hOfAdv _ hAdv

theorem isGameSpk_or_isAdvRegistered_mono_of_traceSub {S : Setup} (P : Primitives)
    {st1 st2 : AuthState S} (hSub : AuthBaseTraceSub st1 st2) (pk : Bytes)
    (h : (isGameSpk P st1.spkBundles pk || isAdvRegistered P st1.advKeys pk) = true) :
    (isGameSpk P st2.spkBundles pk || isAdvRegistered P st2.advKeys pk) = true := by
  rcases Bool.or_eq_true_iff.mp h with hG | hA
  · exact Bool.or_eq_true_iff.mpr (Or.inl (let ⟨x, hx, hp⟩ := List.any_eq_true.mp hG
      List.any_eq_true.mpr ⟨x, hSub.spkBundles_sub.subset hx, hp⟩))
  · exact Bool.or_eq_true_iff.mpr (Or.inr (let ⟨x, hx, hp⟩ := List.any_eq_true.mp hA
      List.any_eq_true.mpr ⟨x, hSub.advKeys_sub.subset hx, hp⟩))

theorem validIdealAuthSession_of_traceSub {S : Setup} (P : Primitives)
    {hst1 hst2 : AuthHybridState S} (hSub : AuthHybridTraceSub hst1 hst2)
    {s : IdealAuthSession S} {sessEntry : AuthInitiatorEntry S}
    {u : Nat} {uEntry1 : PrincipalEntry} {kemCoins ss_s : Bytes}
    {initRec : _root_.SignalPqxdh.Security.InitKemRecord S}
    (hV : ValidIdealAuthSession S P hst1 s sessEntry u uEntry1 kemCoins ss_s initRec) :
    ∃ uEntry2 : PrincipalEntry,
      uEntry2.secIKA0 = uEntry1.secIKA0 ∧
      uEntry2.ikAPk = uEntry1.ikAPk ∧
      ValidIdealAuthSession S P hst2 s sessEntry u uEntry2 kemCoins ss_s initRec := by
  rcases hV with ⟨h1, h2, h3, h4, h5, h6, h7, h8, huMem1, h10, h11, h12, hiMem1, h14, h15, h16, h17, h18, h19⟩
  rcases hSub.base_sub.exists_prin huMem1 with ⟨uEntry2, huMem2, hSecEq, hIkEq⟩
  exact ⟨uEntry2, hSecEq, hIkEq, hSub.base_sub.sessions_sub.subset h1, h2, h3, h4, h5, h6, h7, h8,
    huMem2, h10, by rw [hIkEq, h11], h12, hSub.initRecs_sub.subset hiMem1, h14, h15, h16, h17, h18, h19⟩

@[expose] def ValidAllIdealAuthSessions (S : Setup) (P : Primitives) (hst : AuthHybridState S) : Prop :=
  ∀ s ∈ hst.idealSessions,
    ∃ (sessEntry : AuthInitiatorEntry S) (u : Nat) (uEntry : PrincipalEntry)
      (kemCoins ss_s : Bytes) (initRec : _root_.SignalPqxdh.Security.InitKemRecord S),
      ValidIdealAuthSession S P hst s sessEntry u uEntry kemCoins ss_s initRec ∧
      (isGameSpk P hst.base.spkBundles sessEntry.peerSpkPk ||
       isAdvRegistered P hst.base.advKeys sessEntry.peerSpkPk) = true

theorem validAllIdealAuthSessions_empty (S : Setup) (P : Primitives) (secb : Bool) :
    ValidAllIdealAuthSessions S P (AuthHybridState.empty S secb) := fun _ h => nomatch h

theorem validAllIdealAuthSessions_of_traceSub {S : Setup} (P : Primitives)
    {hst1 hst2 : AuthHybridState S} (hSub : AuthHybridTraceSub hst1 hst2)
    (hIdEq : hst2.idealSessions = hst1.idealSessions)
    (hV : ValidAllIdealAuthSessions S P hst1) :
    ValidAllIdealAuthSessions S P hst2 := by
  intro s hs2; rw [hIdEq] at hs2
  rcases hV s hs2 with ⟨sessEntry, u, uEntry1, kemCoins, ss_s, initRec, hVi1, hSpk1⟩
  rcases validIdealAuthSession_of_traceSub P hSub hVi1 with ⟨uEntry2, _, _, hVi2⟩
  exact ⟨sessEntry, u, uEntry2, kemCoins, ss_s, initRec, hVi2,
    isGameSpk_or_isAdvRegistered_mono_of_traceSub P hSub.base_sub _ hSpk1⟩

private theorem mem_ite_cons_c2b {α : Type} (c : Prop) [Decidable c] (a : α) (l : List α) {x : α}
    (h : x ∈ if c then a :: l else l) : x = a ∨ x ∈ l := by
  split_ifs at h; · exact List.mem_cons.mp h
  · exact Or.inr h

theorem validAllIdealAuthSessions_runAuthHybridSendKosk {S : Setup} (stage : AuthHybridStage)
    (useRo : Bool) (P : Primitives) (sid : SessionId S) (u : Fin S.N_id)
    (hSender : sessionSenderIdx sid = u.val)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (hst : AuthHybridState S) (hKS : ValidAuthKeyStores S P hst.base)
    (hV : ValidAllIdealAuthSessions S P hst)
    {y : AuthResponse × AuthHybridState S}
    (hy : y ∈ support ((runAuthHybridSendKosk stage useRo S P sid u bundle m0 m1).run hst)) :
    ValidAllIdealAuthSessions S P y.2 := by
  refine mem_support_runAuthHybridSendKosk_elim (Q := ValidAllIdealAuthSessions S P)
    stage useRo P sid u bundle m0 m1 hst hy hV
    (fun _ _ => validAllIdealAuthSessions_of_traceSub P
      ⟨⟨.refl _, .refl _, .refl _, .refl _, .refl _⟩, .refl _, .refl _, .refl _⟩ rfl hV)
    (fun uEntry _ hF hKosk ekASk kemCoins ephASk spqrCoins ss kemCt hekLen hKem
      drKey roCache' rk1 ck1_0 rootRoCache' mkSeed ck1_1 spqrSalt? pqRatchetMsg deriveMessageKeys => ?_)
  have hu0Mem := List.mem_of_find?_eq_some hF
  have hPeerKeys := koskBundleOk_imp_validPeerKeys P hst.base hKS bundle hKosk
  have hSpkReg : (isGameSpk P hst.base.spkBundles bundle.spkB ||
      isAdvRegistered P hst.base.advKeys bundle.spkB) = true := by
    unfold koskBundleOk at hKosk
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hKosk).1).2
  dsimp only; intro s hs
  rcases mem_ite_cons_c2b _ _ _ hs with rfl | hsOld
  · exact ⟨_, u.val, uEntry, kemCoins, ss, _,
      ⟨List.mem_cons_self, rfl, hekLen, rfl, rfl, rfl, rfl, rfl,
       hu0Mem, hSender, rfl, hKem, List.mem_cons_self, rfl, rfl, rfl,
       hPeerKeys.1, hPeerKeys.2.1, hPeerKeys.2.2⟩, hSpkReg⟩
  · rcases hV s hsOld with ⟨sessEntry, u1, uEntry1, kc1, ss1, ir1, hVi1, hSpk1⟩
    refine Exists.elim (validIdealAuthSession_of_traceSub P ?_ hVi1) fun uEntry2 h =>
      ⟨sessEntry, u1, uEntry2, kc1, ss1, ir1, h.2.2,
        isGameSpk_or_isAdvRegistered_mono_of_traceSub P ?_ _ hSpk1⟩
    · exact ⟨⟨.refl _, .refl _, .refl _, .refl _, List.sublist_cons_self _ _⟩,
        List.sublist_cons_self _ _, .refl _, sublist_ite_cons_self_c2b _ _ _⟩
    · exact ⟨.refl _, .refl _, .refl _, .refl _, List.sublist_cons_self _ _⟩

theorem validAllIdealAuthSessions_pqxdhAuthHybridKoskImpl {S : Setup} (stage : AuthHybridStage)
    (useRo checkAuth : Bool) (P : Primitives) (q : AuthQuery S)
    (hst : AuthHybridState S) (hKS : ValidAuthKeyStores S P hst.base)
    (hV : ValidAllIdealAuthSessions S P hst)
    {y : AuthResponse × AuthHybridState S}
    (hy : y ∈ support ((pqxdhAuthHybridKoskImpl stage useRo checkAuth S P q).run hst)) :
    ValidAllIdealAuthSessions S P y.2 := by
  have hSub := authHybridTraceSub_pqxdhAuthHybridKoskImpl stage useRo checkAuth P q hst hy
  cases q with
  | sendOPK u i bundle m0 m1 =>
    unfold pqxdhAuthHybridKoskImpl at hy; rw [StateT.run_bind, StateT.run_get, pure_bind] at hy; dsimp only at hy
    refine prop_if_noneResp_c2b (Q := ValidAllIdealAuthSessions S P) _ _ hst hV
      (fun _ hy => prop_if_noneResp_c2b (Q := ValidAllIdealAuthSessions S P) _ _ hst hV
        (fun _ hy => validAllIdealAuthSessions_runAuthHybridSendKosk stage useRo P
            (.sendOPK u i) u rfl bundle m0 m1 hst hKS hV hy) hy) hy
  | sendNoOPK u i bundle m0 m1 =>
    unfold pqxdhAuthHybridKoskImpl at hy; rw [StateT.run_bind, StateT.run_get, pure_bind] at hy; dsimp only at hy
    refine prop_if_noneResp_c2b (Q := ValidAllIdealAuthSessions S P) _ _ hst hV
      (fun _ hy => prop_if_noneResp_c2b (Q := ValidAllIdealAuthSessions S P) _ _ hst hV
        (fun _ hy => validAllIdealAuthSessions_runAuthHybridSendKosk stage useRo P
            (.sendNoOPK u i) u rfl bundle m0 m1 hst hKS hV hy) hy) hy
  | recvOPK k j o msg =>
    refine validAllIdealAuthSessions_of_traceSub P hSub
      (mem_support_pqxdhAuthHybridKoskImpl_recvOPK_elim (Q := fun s => s.idealSessions = hst.idealSessions)
        stage useRo checkAuth P k j o msg hst hy rfl (fun _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl)) hV
  | recvNoOPK k j l msg =>
    refine validAllIdealAuthSessions_of_traceSub P hSub
      (mem_support_pqxdhAuthHybridKoskImpl_recvNoOPK_elim (Q := fun s => s.idealSessions = hst.idealSessions)
        stage useRo checkAuth P k j l msg hst hy rfl (fun _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ => rfl)) hV
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    unfold pqxdhAuthHybridKoskImpl at hy; rw [StateT.run_bind, StateT.run_get, pure_bind] at hy; dsimp only at hy
    refine validAllIdealAuthSessions_of_traceSub P hSub
      (prop_if_noneResp_c2b (Q := fun s => s.idealSessions = hst.idealSessions) _ _ hst rfl
        (fun _ hy => prop_of_liftAuthBase_c2b (Q := fun s => s.idealSessions = hst.idealSessions) _ hst
            (fun _ _ => rfl) hy) hy) hV

/-! ## Sent-event and combined run invariants -/

@[expose] def ValidSentOPKEvent (S : Setup) (P : Primitives) (hst : AuthHybridState S)
    (s_ev : SentOPKEvent) : Prop :=
  ∃ (st0 : AuthState S) (u : Fin S.N_id) (uEntry0 pEntry0 : PrincipalEntry)
    (k_s : Nat) (bundle : PreKeyBundleInput) (opkId : KeyId)
    (opkPk ekAPk kemCt msgPlain : Bytes)
    (sessEntry : AuthInitiatorEntry S) (idealEntry : IdealAuthSession S),
    AuthBaseTraceSub st0 hst.base ∧
    st0.principals.find? (fun (idx, _) => idx == u.val) = some (u.val, uEntry0) ∧
    findHonestPrincipal P st0.principals bundle.ikB = some (k_s, pEntry0) ∧
    bundle.opkB? = some (opkId, opkPk) ∧
    (isGameSpk P st0.spkBundles bundle.spkB || isAdvRegistered P st0.advKeys bundle.spkB) = true ∧
    sessEntry ∈ hst.base.sessions ∧
    sessionSenderIdx sessEntry.sid = u.val ∧
    sessEntry.peerSpkPk = bundle.spkB ∧
    (s_ev.a0 = uEntry0.ikAPk ∧ s_ev.b0 = pEntry0.ikAPk ∧ s_ev.sb = bundle.spkB ∧
     s_ev.ob = opkPk ∧ s_ev.a1 = ekAPk ∧ s_ev.pk1 = bundle.pqspkB ∧
     s_ev.ct = kemCt ∧ s_ev.m = msgPlain) ∧
    (idealEntry.ikAPk = uEntry0.ikAPk ∧ idealEntry.peerIkPk = bundle.ikB ∧
     idealEntry.peerSpkPk = bundle.spkB ∧ idealEntry.peerOpkPk? = some opkPk ∧
     idealEntry.ekAPk = ekAPk ∧ idealEntry.peerPqspkPk = bundle.pqspkB ∧
     idealEntry.kemCt = kemCt) ∧
    ((!pEntry0.corrupted ||
      (checkBundleSpkHonIdeal P st0.principals st0.spkBundles bundle &&
       (checkBundleProvenanceExact P st0.principals st0.spkBundles st0.opkEntries bundle).2.2)) = true →
     idealEntry ∈ hst.idealSessions)

@[expose] def ValidSentNoOPKEvent (S : Setup) (P : Primitives) (hst : AuthHybridState S)
    (s_ev : SentNoOPKEvent) : Prop :=
  ∃ (st0 : AuthState S) (u : Fin S.N_id) (uEntry0 pEntry0 : PrincipalEntry)
    (k_s : Nat) (bundle : PreKeyBundleInput)
    (ekAPk kemCt msgPlain : Bytes)
    (sessEntry : AuthInitiatorEntry S) (idealEntry : IdealAuthSession S),
    AuthBaseTraceSub st0 hst.base ∧
    st0.principals.find? (fun (idx, _) => idx == u.val) = some (u.val, uEntry0) ∧
    findHonestPrincipal P st0.principals bundle.ikB = some (k_s, pEntry0) ∧
    bundle.opkB? = none ∧
    (isGameSpk P st0.spkBundles bundle.spkB || isAdvRegistered P st0.advKeys bundle.spkB) = true ∧
    sessEntry ∈ hst.base.sessions ∧
    sessionSenderIdx sessEntry.sid = u.val ∧
    sessEntry.peerSpkPk = bundle.spkB ∧
    (s_ev.a0 = uEntry0.ikAPk ∧ s_ev.b0 = pEntry0.ikAPk ∧ s_ev.sb = bundle.spkB ∧
     s_ev.a1 = ekAPk ∧ s_ev.pk1 = bundle.pqspkB ∧
     s_ev.ct = kemCt ∧ s_ev.m = msgPlain) ∧
    (idealEntry.ikAPk = uEntry0.ikAPk ∧ idealEntry.peerIkPk = bundle.ikB ∧
     idealEntry.peerSpkPk = bundle.spkB ∧ idealEntry.peerOpkPk? = none ∧
     idealEntry.ekAPk = ekAPk ∧ idealEntry.peerPqspkPk = bundle.pqspkB ∧
     idealEntry.kemCt = kemCt) ∧
    ((!pEntry0.corrupted ||
      (checkBundleSpkHonIdeal P st0.principals st0.spkBundles bundle &&
       (checkBundleProvenanceExact P st0.principals st0.spkBundles st0.opkEntries bundle).2.2)) = true →
     idealEntry ∈ hst.idealSessions)

theorem validSentOPKEvent_of_traceSub {S : Setup} (P : Primitives)
    {hst1 hst2 : AuthHybridState S} (hSub : AuthHybridTraceSub hst1 hst2)
    {s_ev : SentOPKEvent} (hV : ValidSentOPKEvent S P hst1 s_ev) :
    ValidSentOPKEvent S P hst2 s_ev := by
  rcases hV with ⟨st0, u, uEntry0, pEntry0, k_s, bundle, opkId, opkPk, ekAPk, kemCt, msgPlain,
    sessEntry, idealEntry, hSub0, hFU, hFP, hOpk, hKosk, hSess, hSend, hSpk, hsEv, hIdeal, hMemId⟩
  exact ⟨st0, u, uEntry0, pEntry0, k_s, bundle, opkId, opkPk, ekAPk, kemCt, msgPlain,
    sessEntry, idealEntry, hSub0.trans hSub.base_sub, hFU, hFP, hOpk, hKosk,
    hSub.base_sub.sessions_sub.subset hSess, hSend, hSpk, hsEv, hIdeal,
    fun hCond => hSub.idealSessions_sub.subset (hMemId hCond)⟩

theorem validSentNoOPKEvent_of_traceSub {S : Setup} (P : Primitives)
    {hst1 hst2 : AuthHybridState S} (hSub : AuthHybridTraceSub hst1 hst2)
    {s_ev : SentNoOPKEvent} (hV : ValidSentNoOPKEvent S P hst1 s_ev) :
    ValidSentNoOPKEvent S P hst2 s_ev := by
  rcases hV with ⟨st0, u, uEntry0, pEntry0, k_s, bundle, ekAPk, kemCt, msgPlain,
    sessEntry, idealEntry, hSub0, hFU, hFP, hOpk, hKosk, hSess, hSend, hSpk, hsEv, hIdeal, hMemId⟩
  exact ⟨st0, u, uEntry0, pEntry0, k_s, bundle, ekAPk, kemCt, msgPlain,
    sessEntry, idealEntry, hSub0.trans hSub.base_sub, hFU, hFP, hOpk, hKosk,
    hSub.base_sub.sessions_sub.subset hSess, hSend, hSpk, hsEv, hIdeal,
    fun hCond => hSub.idealSessions_sub.subset (hMemId hCond)⟩

theorem validSentOPKEvent_with_matched {S : Setup} (P : Primitives) (hst : AuthHybridState S)
    {s_ev : SentOPKEvent} (m : Bool) (hV : ValidSentOPKEvent S P hst s_ev) :
    ValidSentOPKEvent S P hst { s_ev with matched := m } := by
  simpa [ValidSentOPKEvent] using hV

theorem validSentNoOPKEvent_with_matched {S : Setup} (P : Primitives) (hst : AuthHybridState S)
    {s_ev : SentNoOPKEvent} (m : Bool) (hV : ValidSentNoOPKEvent S P hst s_ev) :
    ValidSentNoOPKEvent S P hst { s_ev with matched := m } := by
  simpa [ValidSentNoOPKEvent] using hV

theorem mem_consumeMatchingSentOPK_snd (P : Primitives) (r : RecvdOPKEvent) :
    ∀ (l : List SentOPKEvent) {s' : SentOPKEvent},
      s' ∈ (consumeMatchingSentOPK P r l).2 →
      ∃ s ∈ l, s' = s ∨ s' = { s with matched := true }
  | [], _, hs' => nomatch hs'
  | s :: rest, s', hs' => by
    unfold consumeMatchingSentOPK at hs'; split_ifs at hs'
    · rcases List.mem_cons.mp hs' with hEq | hMem
      · exact ⟨s, List.mem_cons_self, Or.inr hEq⟩
      · exact ⟨s', List.mem_cons_of_mem _ hMem, Or.inl rfl⟩
    · rcases List.mem_cons.mp hs' with hEq | hMem
      · exact ⟨s, List.mem_cons_self, Or.inl hEq⟩
      · rcases mem_consumeMatchingSentOPK_snd P r rest hMem with ⟨s0, hs0, hEq⟩
        exact ⟨s0, List.mem_cons_of_mem _ hs0, hEq⟩

theorem mem_consumeMatchingSentNoOPK_snd (P : Primitives) (r : RecvdNoOPKEvent) :
    ∀ (l : List SentNoOPKEvent) {s' : SentNoOPKEvent},
      s' ∈ (consumeMatchingSentNoOPK P r l).2 →
      ∃ s ∈ l, s' = s ∨ s' = { s with matched := true }
  | [], _, hs' => nomatch hs'
  | s :: rest, s', hs' => by
    unfold consumeMatchingSentNoOPK at hs'; split_ifs at hs'
    · rcases List.mem_cons.mp hs' with hEq | hMem
      · exact ⟨s, List.mem_cons_self, Or.inr hEq⟩
      · exact ⟨s', List.mem_cons_of_mem _ hMem, Or.inl rfl⟩
    · rcases List.mem_cons.mp hs' with hEq | hMem
      · exact ⟨s, List.mem_cons_self, Or.inl hEq⟩
      · rcases mem_consumeMatchingSentNoOPK_snd P r rest hMem with ⟨s0, hs0, hEq⟩
        exact ⟨s0, List.mem_cons_of_mem _ hs0, hEq⟩

@[expose] def ValidSentEvents (S : Setup) (P : Primitives) (hst : AuthHybridState S) : Prop :=
  (∀ s_ev ∈ hst.base.sentOPKEvents, ValidSentOPKEvent S P hst s_ev) ∧
  (∀ s_ev ∈ hst.base.sentNoOPKEvents, ValidSentNoOPKEvent S P hst s_ev)

theorem validSentEvents_empty (S : Setup) (P : Primitives) (secb : Bool) :
    ValidSentEvents S P (AuthHybridState.empty S secb) :=
  ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩

theorem validSentEvents_of_traceSub_and_eq {S : Setup} (P : Primitives)
    {hst1 hst2 : AuthHybridState S} (hSub : AuthHybridTraceSub hst1 hst2)
    (hOPK : hst2.base.sentOPKEvents = hst1.base.sentOPKEvents)
    (hNoOPK : hst2.base.sentNoOPKEvents = hst1.base.sentNoOPKEvents)
    (hV : ValidSentEvents S P hst1) :
    ValidSentEvents S P hst2 :=
  ⟨fun s hs => validSentOPKEvent_of_traceSub P hSub (hV.1 s (hOPK ▸ hs)),
   fun s hs => validSentNoOPKEvent_of_traceSub P hSub (hV.2 s (hNoOPK ▸ hs))⟩

theorem validSentEvents_runAuthHybridSendKosk {S : Setup} (stage : AuthHybridStage)
    (useRo : Bool) (P : Primitives) (sid : SessionId S) (u : Fin S.N_id)
    (hSender : sessionSenderIdx sid = u.val)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (hst : AuthHybridState S) (hV : ValidSentEvents S P hst)
    {y : AuthResponse × AuthHybridState S}
    (hy : y ∈ support ((runAuthHybridSendKosk stage useRo S P sid u bundle m0 m1).run hst)) :
    ValidSentEvents S P y.2 := by
  refine mem_support_runAuthHybridSendKosk_elim (Q := ValidSentEvents S P)
    stage useRo P sid u bundle m0 m1 hst hy hV
    (fun _ _ => validSentEvents_of_traceSub_and_eq P (hst1 := hst)
      ⟨⟨.refl _, .refl _, .refl _, .refl _, .refl _⟩, .refl _, .refl _, .refl _⟩ rfl rfl hV)
    (fun uEntry _ hF hKosk ekASk kemCoins ephASk spqrCoins ss kemCt _ _
      drKey roCache' rk1 ck1_0 rootRoCache' mkSeed ck1_1 spqrSalt? pqRatchetMsg deriveMessageKeys => ?_)
  dsimp only
  have hSpkReg : (isGameSpk P hst.base.spkBundles bundle.spkB ||
      isAdvRegistered P hst.base.advKeys bundle.spkB) = true := by
    unfold koskBundleOk at hKosk; exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hKosk).1).2
  have hSub : ∀ (sess : AuthInitiatorEntry S) (sO : List SentOPKEvent) (sN : List SentNoOPKEvent)
      (ir : _root_.SignalPqxdh.Security.InitKemRecord S) (c : Bool) (ie : IdealAuthSession S),
      AuthHybridTraceSub hst
        { hst with
          base := { hst.base with
            sessions := sess :: hst.base.sessions, usedSendSessions := sid :: hst.base.usedSendSessions,
            sentOPKEvents := sO, sentNoOPKEvents := sN, roCache := roCache', rootRoCache := rootRoCache' },
          initKemRecs := ir :: hst.initKemRecs,
          idealSessions := if c then ie :: hst.idealSessions else hst.idealSessions } :=
    fun _ _ _ _ _ _ => ⟨⟨.refl _, .refl _, .refl _, .refl _, List.sublist_cons_self _ _⟩,
      List.sublist_cons_self _ _, .refl _, sublist_ite_cons_self_c2b _ _ _⟩
  let ekAPk := P.x25519Base ekASk
  let ephAPk := P.x25519Base ephASk
  let peerPrincipal? := findHonestPrincipal P hst.base.principals bundle.ikB
  let isFreshPeer : Bool := match peerPrincipal? with | some (_, pEntry) => !pEntry.corrupted | none => false
  let msgPlain := if isFreshPeer then (if stage.idealFreshAead then m0 else if hst.base.secb then m1 else m0) else m0
  let ad := firstMsgAD uEntry.ikAPk bundle.ikB ephAPk pqRatchetMsg
  let idealEntry : IdealAuthSession S := {
    sid := sid, ikAPk := uEntry.ikAPk, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
    peerOpkPk? := bundle.opkB?.map Prod.snd, ekAPk := ekAPk, peerPqspkPk := bundle.pqspkB,
    kemCt := kemCt, ephAPk := ephAPk, spqrSalt? := spqrSalt?, pqRatchetMsg := pqRatchetMsg,
    ad := ad, aeadCt := P.aeadEnc deriveMessageKeys ad msgPlain, msgPlain := msgPlain,
    drKey := drKey, rk1 := rk1, ck1_0 := ck1_0, mkSeed := mkSeed, ck1_1 := ck1_1,
    deriveMessageKeys := deriveMessageKeys }
  refine ⟨fun s_ev hs => ?_, fun s_ev hs => ?_⟩
  · cases hFP : findHonestPrincipal P hst.base.principals bundle.ikB with
    | none => simp only [hFP] at hs; exact validSentOPKEvent_of_traceSub P (hSub _ _ _ _ _ _) (hV.1 s_ev hs)
    | some kp =>
      rcases kp with ⟨k_s, pEntry0⟩
      cases hOpk : bundle.opkB? with
      | none => simp only [hFP, hOpk] at hs; exact validSentOPKEvent_of_traceSub P (hSub _ _ _ _ _ _) (hV.1 s_ev hs)
      | some idPk =>
        rcases idPk with ⟨opkId, opkPk⟩; simp only [hFP, hOpk] at hs
        rcases List.mem_cons.mp hs with rfl | hsOld
        · refine ⟨hst.base, u, uEntry, pEntry0, k_s, bundle, opkId, opkPk,
            ekAPk, kemCt, msgPlain, _, idealEntry, (hSub _ _ _ _ _ _).base_sub, hF, hFP, hOpk, hSpkReg,
            List.mem_cons_self, hSender, rfl,
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [msgPlain, isFreshPeer, peerPrincipal?, hFP]⟩,
            ⟨rfl, rfl, rfl, by simp [idealEntry, hOpk], rfl, rfl, rfl⟩, fun hCond => ?_⟩
          simp only [Option.isSome, Bool.true_and, hCond, ↓reduceIte, idealEntry, msgPlain, isFreshPeer,
              peerPrincipal?, hFP, hOpk]
          exact List.mem_cons_self
        · exact validSentOPKEvent_of_traceSub P (hSub _ _ _ _ _ _) (hV.1 s_ev hsOld)
  · cases hFP : findHonestPrincipal P hst.base.principals bundle.ikB with
    | none => simp only [hFP] at hs; exact validSentNoOPKEvent_of_traceSub P (hSub _ _ _ _ _ _) (hV.2 s_ev hs)
    | some kp =>
      rcases kp with ⟨k_s, pEntry0⟩
      cases hOpk : bundle.opkB? with
      | some idPk =>
        simp only [hFP, hOpk] at hs; exact validSentNoOPKEvent_of_traceSub P (hSub _ _ _ _ _ _) (hV.2 s_ev hs)
      | none =>
        simp only [hFP, hOpk] at hs
        rcases List.mem_cons.mp hs with rfl | hsOld
        · refine ⟨hst.base, u, uEntry, pEntry0, k_s, bundle,
            ekAPk, kemCt, msgPlain, _, idealEntry, (hSub _ _ _ _ _ _).base_sub, hF, hFP, hOpk, hSpkReg,
            List.mem_cons_self, hSender, rfl,
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [msgPlain, isFreshPeer, peerPrincipal?, hFP]⟩,
            ⟨rfl, rfl, rfl, by simp [idealEntry, hOpk], rfl, rfl, rfl⟩, fun hCond => ?_⟩
          simp only [Option.isSome, Bool.true_and, hCond, ↓reduceIte, idealEntry, msgPlain, isFreshPeer,
              peerPrincipal?, hFP, hOpk]
          exact List.mem_cons_self
        · exact validSentNoOPKEvent_of_traceSub P (hSub _ _ _ _ _ _) (hV.2 s_ev hsOld)

theorem validSentEvents_pqxdhAuthHybridKoskImpl {S : Setup} (stage : AuthHybridStage)
    (useRo checkAuth : Bool) (P : Primitives) (q : AuthQuery S)
    (hst : AuthHybridState S) (hV : ValidSentEvents S P hst)
    {y : AuthResponse × AuthHybridState S}
    (hy : y ∈ support ((pqxdhAuthHybridKoskImpl stage useRo checkAuth S P q).run hst)) :
    ValidSentEvents S P y.2 := by
  have hSub := authHybridTraceSub_pqxdhAuthHybridKoskImpl stage useRo checkAuth P q hst hy
  cases q with
  | sendOPK u i bundle m0 m1 =>
    unfold pqxdhAuthHybridKoskImpl at hy; rw [StateT.run_bind, StateT.run_get, pure_bind] at hy; dsimp only at hy
    refine prop_if_noneResp_c2b (Q := ValidSentEvents S P) _ _ hst hV
      (fun _ hy => prop_if_noneResp_c2b (Q := ValidSentEvents S P) _ _ hst hV
        (fun _ hy => validSentEvents_runAuthHybridSendKosk stage useRo P
            (.sendOPK u i) u rfl bundle m0 m1 hst hV hy) hy) hy
  | sendNoOPK u i bundle m0 m1 =>
    unfold pqxdhAuthHybridKoskImpl at hy; rw [StateT.run_bind, StateT.run_get, pure_bind] at hy; dsimp only at hy
    refine prop_if_noneResp_c2b (Q := ValidSentEvents S P) _ _ hst hV
      (fun _ hy => prop_if_noneResp_c2b (Q := ValidSentEvents S P) _ _ hst hV
        (fun _ hy => validSentEvents_runAuthHybridSendKosk stage useRo P
            (.sendNoOPK u i) u rfl bundle m0 m1 hst hV hy) hy) hy
  | recvOPK k j o msg =>
    refine mem_support_pqxdhAuthHybridKoskImpl_recvOPK_elim (Q := fun s => s = y.2 → ValidSentEvents S P y.2)
      stage useRo checkAuth P k j o msg hst hy (fun hEq => hEq ▸ hV)
      (fun _ _ _ hEq => validSentEvents_of_traceSub_and_eq P hSub (by rw [← hEq]) (by rw [← hEq]) hV)
      (fun _ _ _ _ _ sentOPK' _ hSent hEq => ?_) rfl
    rcases hSent with rfl | ⟨recvEv, rfl⟩
    · exact validSentEvents_of_traceSub_and_eq P hSub (by rw [← hEq]) (by rw [← hEq]) hV
    · refine ⟨fun s' hs' => ?_, fun s' hs' => ?_⟩
      · rw [← hEq] at hs'; dsimp only at hs'
        rcases mem_consumeMatchingSentOPK_snd P recvEv hst.base.sentOPKEvents hs' with ⟨s0, hs0, rfl | rfl⟩
        · exact validSentOPKEvent_of_traceSub P hSub (hV.1 s' hs0)
        · exact validSentOPKEvent_with_matched P y.2 true (validSentOPKEvent_of_traceSub P hSub (hV.1 s0 hs0))
      · rw [← hEq] at hs'; exact validSentNoOPKEvent_of_traceSub P hSub (hV.2 s' hs')
  | recvNoOPK k j l msg =>
    refine mem_support_pqxdhAuthHybridKoskImpl_recvNoOPK_elim (Q := fun s => s = y.2 → ValidSentEvents S P y.2)
      stage useRo checkAuth P k j l msg hst hy (fun hEq => hEq ▸ hV)
      (fun _ _ _ hEq => validSentEvents_of_traceSub_and_eq P hSub (by rw [← hEq]) (by rw [← hEq]) hV)
      (fun _ _ _ _ _ sentNoOPK' _ hSent hEq => ?_) rfl
    rcases hSent with rfl | ⟨recvEv, rfl⟩
    · exact validSentEvents_of_traceSub_and_eq P hSub (by rw [← hEq]) (by rw [← hEq]) hV
    · refine ⟨fun s' hs' => ?_, fun s' hs' => ?_⟩
      · rw [← hEq] at hs'; exact validSentOPKEvent_of_traceSub P hSub (hV.1 s' hs')
      · rw [← hEq] at hs'; dsimp only at hs'
        rcases mem_consumeMatchingSentNoOPK_snd P recvEv hst.base.sentNoOPKEvents hs' with ⟨s0, hs0, rfl | rfl⟩
        · exact validSentNoOPKEvent_of_traceSub P hSub (hV.2 s' hs0)
        · exact validSentNoOPKEvent_with_matched P y.2 true (validSentNoOPKEvent_of_traceSub P hSub (hV.2 s0 hs0))
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    unfold pqxdhAuthHybridKoskImpl at hy; rw [StateT.run_bind, StateT.run_get, pure_bind] at hy; dsimp only at hy
    have hSentEq : y.2.base.sentOPKEvents = hst.base.sentOPKEvents ∧ y.2.base.sentNoOPKEvents = hst.base.sentNoOPKEvents := by
      refine prop_if_noneResp_c2b (Q := fun s => s.base.sentOPKEvents = hst.base.sentOPKEvents ∧
        s.base.sentNoOPKEvents = hst.base.sentNoOPKEvents)
        _ _ hst ⟨rfl, rfl⟩
        (fun _ hy => prop_of_liftAuthBase_c2b (Q := fun s => s.base.sentOPKEvents = hst.base.sentOPKEvents ∧
          s.base.sentNoOPKEvents = hst.base.sentNoOPKEvents)
          _ hst (fun p hp => ?_) hy) hy
      exact mem_support_pqxdhAuthImpl_nonSendRecv_elim
        (Q := fun st => st.sentOPKEvents = hst.base.sentOPKEvents ∧ st.sentNoOPKEvents = hst.base.sentNoOPKEvents)
        useRo checkAuth P _ trivial hst.base hp ⟨rfl, rfl⟩
        (fun _ _ _ _ _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩)
        (fun _ _ _ _ _ _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩)
    exact validSentEvents_of_traceSub_and_eq P hSub hSentEq.1 hSentEq.2 hV

/-- Combined inductive run invariant of `pqxdhAuthHybridKoskImpl` and `pqxdhAuthAdvStageImpl`. -/
@[expose] def ValidAuthHybridRunInv (S : Setup) (P : Primitives) (hst : AuthHybridState S) : Prop :=
  ValidAuthKeyStoresFull S P hst.base ∧
  ValidAllIdealAuthSessions S P hst ∧
  ValidSentEvents S P hst

theorem validAuthHybridRunInv_empty (S : Setup) (P : Primitives) (secb : Bool) :
    ValidAuthHybridRunInv S P (AuthHybridState.empty S secb) :=
  ⟨validAuthKeyStoresFull_empty S P secb,
   validAllIdealAuthSessions_empty S P secb,
   validSentEvents_empty S P secb⟩

theorem validAuthHybridRunInv_pqxdhAuthHybridKoskImpl {S : Setup} (stage : AuthHybridStage)
    (useRo checkAuth : Bool) (P : Primitives) (q : AuthQuery S)
    (hst : AuthHybridState S) (hInv : ValidAuthHybridRunInv S P hst)
    {y : AuthResponse × AuthHybridState S}
    (hy : y ∈ support ((pqxdhAuthHybridKoskImpl stage useRo checkAuth S P q).run hst)) :
    ValidAuthHybridRunInv S P y.2 :=
  ⟨validAuthKeyStoresFull_pqxdhAuthHybridKoskImpl stage useRo checkAuth P q hst hInv.1 hy,
   validAllIdealAuthSessions_pqxdhAuthHybridKoskImpl stage useRo checkAuth P q hst hInv.1.1 hInv.2.1 hy,
   validSentEvents_pqxdhAuthHybridKoskImpl stage useRo checkAuth P q hst hInv.2.2 hy⟩

theorem validAuthHybridRunInv_pqxdhAuthAdvStageImpl {S : Setup} (stage : AuthHybridStage)
    (P : Primitives) (q : AuthQuery S) (s : AuthAdvCutoffState S)
    (hInv : ValidAuthHybridRunInv S P s.hyb)
    {y : AuthResponse × AuthAdvCutoffState S}
    (hy : y ∈ support ((pqxdhAuthAdvStageImpl stage S P q).run s)) :
    ValidAuthHybridRunInv S P y.2.hyb := by
  cases q <;> {
    simp only [pqxdhAuthAdvStageImpl, StateT.run_mk, support_bind, Set.mem_iUnion,
      mem_support_pure_iff] at hy
    rcases hy with ⟨⟨resp, hyb'⟩, hHyb, rfl⟩
    exact validAuthHybridRunInv_pqxdhAuthHybridKoskImpl stage true true P _ s.hyb hInv hHyb
  }

end Proofs.SignalPqxdh.Security
