/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5Base -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5Prim -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5CkSend -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.RoKemHopA
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# Audit M5 one-key `Auth` `G4_fn → G5` (`AeadIndCpa`) and `authM5Adv .g5 = 0`

1. Proves `AuthCleanSessionInvM5` for any `stage` with `stage.forcedNone = true` (`.g4_fn` and
   `.g5`): absent `hasBadSigAuth ∨ hasKemPkCollisionAuth`, every accepted receive on an uncorrupted
   honest sender matches a unique unconsumed `SentOPKEvent` / `SentNoOPKEvent`, keeping
   `hasWonAuth = false`. Consequently `𝒟[authM5ExpWith stage true] = 𝒟[authM5ExpWith stage false]`
   and `authM5Adv .g5 S P A.1 = 0`.
2. Defines the one-key pause-and-resume IND-CPA reduction `aeadCpaReductionAuthM5_1Key` with
   `q_prim := primQueryBudget S b`, proves `aeadCpaReductionAuthM5_1Key_bounded`, and proves
   `authM5_hop_G4_G5_le`.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open OracleSpec OracleComp MeasureTheory
open SignalPqxdh SignalPqxdh.Security
open SignalPqxdh.Security.AuthSubHops1to3
open SignalPqxdh.Security.FgGapDh

namespace Proofs.SignalPqxdh.Security

/-! ## Part 1: Clean-session invariant and `checkAuth` elimination at `forcedNone = true` -/

private theorem consumeMatchingSentOPK_fst_eq_true_of_mem_m5 (P : Primitives) (r : RecvdOPKEvent) :
    ∀ (xs : List SentOPKEvent) (ev : SentOPKEvent),
      ev ∈ xs → matchSentOPK P r ev = true →
      (consumeMatchingSentOPK P r xs).1 = true
  | [], _, hmem, _ => False.elim (List.not_mem_nil hmem)
  | x :: rest, ev, hmem, hmatch => by
    unfold consumeMatchingSentOPK
    by_cases hx : matchSentOPK P r x = true
    · simp [hx]
    · rcases List.mem_cons.mp hmem with rfl | hrest
      · exact False.elim (hx hmatch)
      · have ih := consumeMatchingSentOPK_fst_eq_true_of_mem_m5 P r rest ev hrest hmatch
        simp [hx, ih]

private theorem mem_consumeMatchingSentOPK_or_match_m5 (P : Primitives) (r : RecvdOPKEvent) :
    ∀ (xs : List SentOPKEvent) (ev : SentOPKEvent),
      ev ∈ xs →
      matchSentOPK P r ev = true ∨ ev ∈ (consumeMatchingSentOPK P r xs).2
  | [], _, hmem => False.elim (List.not_mem_nil hmem)
  | x :: rest, ev, hmem => by
    unfold consumeMatchingSentOPK
    by_cases hx : matchSentOPK P r x = true
    · rcases List.mem_cons.mp hmem with rfl | hrest
      · exact Or.inl hx
      · simp [hx, hrest]
    · rcases List.mem_cons.mp hmem with rfl | hrest
      · simp [hx]
      · rcases mem_consumeMatchingSentOPK_or_match_m5 P r rest ev hrest with hm | hmem'
        · exact Or.inl hm
        · right; simp [hx, hmem']

private theorem consumeMatchingSentNoOPK_fst_eq_true_of_mem_m5 (P : Primitives)
    (r : RecvdNoOPKEvent) :
    ∀ (xs : List SentNoOPKEvent) (ev : SentNoOPKEvent),
      ev ∈ xs → matchSentNoOPK P r ev = true →
      (consumeMatchingSentNoOPK P r xs).1 = true
  | [], _, hmem, _ => False.elim (List.not_mem_nil hmem)
  | x :: rest, ev, hmem, hmatch => by
    unfold consumeMatchingSentNoOPK
    by_cases hx : matchSentNoOPK P r x = true
    · simp [hx]
    · rcases List.mem_cons.mp hmem with rfl | hrest
      · exact False.elim (hx hmatch)
      · have ih := consumeMatchingSentNoOPK_fst_eq_true_of_mem_m5 P r rest ev hrest hmatch
        simp [hx, ih]

private theorem mem_consumeMatchingSentNoOPK_or_match_m5 (P : Primitives)
    (r : RecvdNoOPKEvent) :
    ∀ (xs : List SentNoOPKEvent) (ev : SentNoOPKEvent),
      ev ∈ xs →
      matchSentNoOPK P r ev = true ∨ ev ∈ (consumeMatchingSentNoOPK P r xs).2
  | [], _, hmem => False.elim (List.not_mem_nil hmem)
  | x :: rest, ev, hmem => by
    unfold consumeMatchingSentNoOPK
    by_cases hx : matchSentNoOPK P r x = true
    · rcases List.mem_cons.mp hmem with rfl | hrest
      · exact Or.inl hx
      · simp [hx, hrest]
    · rcases List.mem_cons.mp hmem with rfl | hrest
      · simp [hx]
      · rcases mem_consumeMatchingSentNoOPK_or_match_m5 P r rest ev hrest with hm | hmem'
        · exact Or.inl hm
        · right; simp [hx, hmem']

private theorem spkBundles_fst_eq_of_pqspkPk_eq_m5 :
    ∀ (xs : List ((Nat × Nat) × SpkBundleEntry)),
      (xs.map Prod.fst).Nodup →
      hasDuplicateBytes (xs.map (fun (_, b) => b.pqspkPk)) = false →
      ∀ kj1 b1 kj2 b2,
        (kj1, b1) ∈ xs → (kj2, b2) ∈ xs →
        b1.pqspkPk = b2.pqspkPk → kj1 = kj2
  | [], _, _, _, _, _, _, h1, _, _ => False.elim (List.not_mem_nil h1)
  | (kj0, b0) :: tl, hnodup, hdup, kj1, b1, kj2, b2, h1, h2, hpk => by
    rw [List.map_cons, List.nodup_cons] at hnodup
    simp only [List.map_cons, hasDuplicateBytes, Bool.or_eq_false_iff] at hdup
    rcases List.mem_cons.mp h1 with h10 | h1tl <;> rcases List.mem_cons.mp h2 with h20 | h2tl
    · cases h10; cases h20; rfl
    · cases h10
      exfalso
      have hmem : b0.pqspkPk ∈ tl.map (fun (_, b) => b.pqspkPk) := by
        rw [hpk, List.mem_map]; exact ⟨(kj2, b2), h2tl, rfl⟩
      have hcont : (tl.map (fun (_, b) => b.pqspkPk)).contains b0.pqspkPk = true :=
        List.contains_iff_mem.mpr hmem
      rw [hdup.1] at hcont; cases hcont
    · cases h20
      exfalso
      have hmem : b0.pqspkPk ∈ tl.map (fun (_, b) => b.pqspkPk) := by
        rw [← hpk, List.mem_map]; exact ⟨(kj1, b1), h1tl, rfl⟩
      have hcont : (tl.map (fun (_, b) => b.pqspkPk)).contains b0.pqspkPk = true :=
        List.contains_iff_mem.mpr hmem
      rw [hdup.1] at hcont; cases hcont
    · exact spkBundles_fst_eq_of_pqspkPk_eq_m5 tl hnodup.2 hdup.2 kj1 b1 kj2 b2 h1tl h2tl hpk

private theorem snd_eq_of_nodup_fst {α β : Type} :
    ∀ {xs : List (α × β)}, (xs.map Prod.fst).Nodup →
      ∀ {k : α} {v1 v2 : β}, (k, v1) ∈ xs → (k, v2) ∈ xs → v1 = v2
  | [], _, _, _, _, h1, _ => False.elim (List.not_mem_nil h1)
  | (k0, v0) :: tl, hnd, k, v1, v2, h1, h2 => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h1 with h10 | h1tl <;> rcases List.mem_cons.mp h2 with h20 | h2tl
    · cases h10; cases h20; rfl
    · cases h10
      exact False.elim (hnd.1 (List.mem_map.mpr ⟨(k0, v2), h2tl, rfl⟩))
    · cases h20
      exact False.elim (hnd.1 (List.mem_map.mpr ⟨(k0, v1), h1tl, rfl⟩))
    · exact snd_eq_of_nodup_fst hnd.2 h1tl h2tl

private theorem spkHonest_of_hasBadSigAuth_eq_false_m5 {S : Setup} (hst : AuthHybridState S)
    (hBad : hasBadSigAuth hst = false)
    (e : AuthInitiatorEntry S) (he : e ∈ hst.base.sessions) (hFresh : e.fresh = true) :
    e.spkHonest = true := by
  unfold hasBadSigAuth HasAuthState.toAuthState at hBad
  rw [List.any_eq_false] at hBad
  have h := hBad e he
  simp [hFresh] at h
  exact h.1

private theorem exists_spkBundle_of_checkBundleProvenanceExact_fst_m5 (P : Primitives)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry))
    (bundle : PreKeyBundleInput)
    (h : (checkBundleProvenanceExact P principals spkBundles opkEntries bundle).1 = true) :
    ∃ kj b, (kj, b) ∈ spkBundles ∧ b.spkPk = bundle.spkB := by
  unfold checkBundleProvenanceExact at h
  cases hfp : findHonestPrincipal P principals bundle.ikB with
  | none => simp [hfp] at h
  | some kp =>
    rcases kp with ⟨k, _⟩
    simp only [hfp, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Prod.exists] at h
    rcases h with ⟨u, j, b, hmem, _, hspk⟩
    exact ⟨(u, j), b, hmem, hspk⟩

private theorem hasDuplicateBytes_cons_false {x : Bytes} {xs : List Bytes}
    (h : hasDuplicateBytes (x :: xs) = false) : hasDuplicateBytes xs = false := by
  simp only [hasDuplicateBytes, Bool.or_eq_false_iff] at h
  exact h.2

private theorem hasBadSigAuth_mono_subset {S : Setup} {hst hst' : AuthHybridState S}
    (hSub : hst.base.sessions ⊆ hst'.base.sessions)
    (hBad : hasBadSigAuth hst = true) : hasBadSigAuth hst' = true := by
  unfold hasBadSigAuth HasAuthState.toAuthState at hBad ⊢
  rw [List.any_eq_true] at hBad ⊢
  rcases hBad with ⟨e, he, hp⟩
  exact ⟨e, hSub he, hp⟩

private theorem hasKemPkCollisionAuth_mono_cons {S : Setup} {hst hst' : AuthHybridState S}
    (hEq : hst'.base.spkBundles = hst.base.spkBundles ∨
      ∃ x, hst'.base.spkBundles = x :: hst.base.spkBundles)
    (hCol : hasKemPkCollisionAuth hst = true) : hasKemPkCollisionAuth hst' = true := by
  change hasDuplicateBytes (hst.base.spkBundles.map (fun (_, b) => b.pqspkPk)) = true at hCol
  change hasDuplicateBytes (hst'.base.spkBundles.map (fun (_, b) => b.pqspkPk)) = true
  rcases hEq with hEq | ⟨x, hCons⟩
  · rw [hEq]; exact hCol
  · rw [hCons, List.map_cons]; simp [hasDuplicateBytes, hCol]

private theorem mem_support_evalAuthM5RecvSchedule_forcedNone_honest {S : Setup}
    (stage : AuthM5Stage) (hFn : stage.forcedNone = true) (P : Primitives)
    (mst : AuthM5State S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg)
    (drKey : DRKey) (rk1 ck1_1 pt : Bytes)
    (roCache' : List (Bytes × DRKey))
    (rootRoCache' : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (irc' : List ((SessionId S × Bytes) × (Bytes × Bytes)))
    (mkc' : List ((SessionId S × List.Vector UInt8 32) × MessageKeys))
    (sIdx : Nat) (sEntry : PrincipalEntry)
    (hFp : findHonestPrincipal P mst.hyb.base.principals msg.hdr.ikAPk = some (sIdx, sEntry))
    (hCorr : sEntry.corrupted = false)
    (hMem : (some (drKey, rk1, ck1_1, pt), roCache', rootRoCache', irc', mkc') ∈
      support (evalAuthM5RecvSchedule stage P mst kEntry bEntry opkPk? secrets msg)) :
    ∃ s ∈ mst.hyb.idealSessions,
      matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr s = true ∧
      pt = s.msgPlain := by
  unfold evalAuthM5RecvSchedule at hMem
  dsimp only at hMem
  rw [hFn, hFp] at hMem
  cases hM : mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | none =>
    rw [hM] at hMem
    simp only [hCorr, Bool.not_false, Bool.true_and, ↓reduceIte, MonadAttach.mem_support_bind,
      support_pure, Set.mem_singleton_iff] at hMem
    rcases hMem with ⟨_, _, _, _, hEq⟩
    cases (Prod.mk.inj hEq).1
  | some s =>
    rw [hM] at hMem
    dsimp only at hMem
    cases hEph : (P.pow8 msg.ephAPk == P.pow8 s.ephAPk)
    · rw [hEph] at hMem
      cases hRk : stage.idealRkSend <;> rw [hRk] at hMem
      · simp only [Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind, support_pure,
          Set.mem_singleton_iff, pure_bind] at hMem
        rcases hMem with ⟨_, _, hEq⟩; cases (Prod.mk.inj hEq).1
      · simp only [↓reduceIte, Bool.false_eq_true, MonadAttach.mem_support_bind, support_pure,
          Set.mem_singleton_iff] at hMem
        rcases hMem with ⟨_, _, _, _, hEq⟩; cases (Prod.mk.inj hEq).1
    · rw [hEph] at hMem
      cases hRk : stage.idealRkSend <;> rw [hRk] at hMem
      · simp only [Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind] at hMem
        rcases hMem with ⟨_, _, hRest⟩
        cases hSp : P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
        | none =>
          rw [hSp] at hRest; simp only [support_pure, Set.mem_singleton_iff] at hRest
          cases (Prod.mk.inj hRest).1
        | some sp =>
          rw [hSp] at hRest; rcases sp with ⟨_, spqrSalt?⟩; dsimp only at hRest
          by_cases hOk : (sameSaltKey spqrSalt? s.spqrSalt? &&
              firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg == s.ad &&
              msg.aeadCt == s.aeadCt) = true
          · simp only [hOk, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hRest
            have hTup := Option.some.inj (Prod.mk.inj hRest).1
            exact ⟨s, List.mem_of_find?_eq_some hM, (List.find?_eq_some_iff_append.mp hM).1,
              congrArg (fun t => t.2.2.2) hTup⟩
          · simp only [hOk, Bool.false_eq_true, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hRest
            cases (Prod.mk.inj hRest).1
      · simp only [↓reduceIte, pure_bind] at hMem
        cases hSp : P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
        | none =>
          rw [hSp] at hMem; simp only [support_pure, Set.mem_singleton_iff] at hMem
          cases (Prod.mk.inj hMem).1
        | some sp =>
          rw [hSp] at hMem; rcases sp with ⟨_, spqrSalt?⟩; dsimp only at hMem
          by_cases hOk : (sameSaltKey spqrSalt? s.spqrSalt? &&
              firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg == s.ad &&
              msg.aeadCt == s.aeadCt) = true
          · simp only [hOk, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hMem
            have hTup := Option.some.inj (Prod.mk.inj hMem).1
            exact ⟨s, List.mem_of_find?_eq_some hM, (List.find?_eq_some_iff_append.mp hM).1,
              congrArg (fun t => t.2.2.2) hTup⟩
          · simp only [hOk, Bool.false_eq_true, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hMem
            cases (Prod.mk.inj hMem).1

/-- Clean-session correspondence invariant for a recorded ideal session `s ∈ hst.idealSessions`. -/
structure IdealSessionCleanM5 (P : Primitives) (S : Setup)
    (hst : AuthHybridState S) (s : IdealAuthSession S) : Prop where
  canon_ek : P.isCanonical s.ekAPk = true
  has_sess_entry :
    (∃ e ∈ hst.base.sessions,
      (e.fresh = true ∨ e.spkHonest = true) ∧ e.peerSpkPk = s.peerSpkPk ∧
      (e.spkHonest = true → ∃ kj b, (kj, b) ∈ hst.base.spkBundles ∧ b.spkPk = s.peerSpkPk)) ∨
    (∃ kj b pE, (kj, b) ∈ hst.base.spkBundles ∧ b.pqspkPk = s.peerPqspkPk ∧
      (kj.1, pE) ∈ hst.base.principals ∧ pE.corrupted = true)
  event_or_replayed :
    (∃ kj b, (kj, b) ∈ hst.base.spkBundles ∧ b.pqspkPk = s.peerPqspkPk ∧
      (kj.1, UInt32.ofNat kj.2, UInt32.ofNat kj.2, s.ekAPk) ∈ hst.base.seenKyberBaseKeys) ∨
    (match s.peerOpkPk? with
     | some sOpk =>
       ∃ ev ∈ hst.base.sentOPKEvents,
         ev.matched = false ∧ ev.a0 = s.ikAPk ∧ P.pow8 ev.b0 = P.pow8 s.peerIkPk ∧
         ev.sb = s.peerSpkPk ∧ ev.ob = sOpk ∧ ev.a1 = s.ekAPk ∧
         ev.pk1 = s.peerPqspkPk ∧ ev.ct = s.kemCt ∧ ev.m = s.msgPlain
     | none =>
       ∃ ev ∈ hst.base.sentNoOPKEvents,
         ev.matched = false ∧ ev.a0 = s.ikAPk ∧ P.pow8 ev.b0 = P.pow8 s.peerIkPk ∧
         ev.sb = s.peerSpkPk ∧ ev.a1 = s.ekAPk ∧
         ev.pk1 = s.peerPqspkPk ∧ ev.ct = s.kemCt ∧ ev.m = s.msgPlain)

private theorem IdealSessionCleanM5.mono {P : Primitives} {S : Setup}
    {hst hst' : AuthHybridState S} {s : IdealAuthSession S}
    (hs : IdealSessionCleanM5 P S hst s)
    (hBundles : hst.base.spkBundles ⊆ hst'.base.spkBundles)
    (hSessions : hst.base.sessions ⊆ hst'.base.sessions)
    (hTriples : hst.base.seenKyberBaseKeys ⊆ hst'.base.seenKyberBaseKeys)
    (hSentOPK : hst.base.sentOPKEvents ⊆ hst'.base.sentOPKEvents)
    (hSentNoOPK : hst.base.sentNoOPKEvents ⊆ hst'.base.sentNoOPKEvents)
    (hPrinc : ∀ k pE, (k, pE) ∈ hst.base.principals → pE.corrupted = true →
      ∃ pE', (k, pE') ∈ hst'.base.principals ∧ pE'.corrupted = true) :
    IdealSessionCleanM5 P S hst' s where
  canon_ek := hs.canon_ek
  has_sess_entry := by
    rcases hs.has_sess_entry with ⟨e, he, hf, hspk, hhon⟩ | ⟨kj, b, pE, hmb, hpq, hmp, hcorr⟩
    · left; refine ⟨e, hSessions he, hf, hspk, fun hh => ?_⟩
      rcases hhon hh with ⟨kj, b, hmem, hpk⟩; exact ⟨kj, b, hBundles hmem, hpk⟩
    · right; rcases hPrinc kj.1 pE hmp hcorr with ⟨pE', hmp', hcorr'⟩
      exact ⟨kj, b, pE', hBundles hmb, hpq, hmp', hcorr'⟩
  event_or_replayed := by
    rcases hs.event_or_replayed with ⟨kj, b, hmem, hpk, htr⟩ | hev
    · exact Or.inl ⟨kj, b, hBundles hmem, hpk, hTriples htr⟩
    · right
      cases hopk : s.peerOpkPk? with
      | some sOpk =>
        rw [hopk] at hev; rcases hev with ⟨ev, hm, hrest⟩; exact ⟨ev, hSentOPK hm, hrest⟩
      | none =>
        rw [hopk] at hev; rcases hev with ⟨ev, hm, hrest⟩; exact ⟨ev, hSentNoOPK hm, hrest⟩

/-- Clean-session state invariant for M5 stages with `stage.forcedNone = true`. -/
structure AuthCleanSessionInvM5 (P : Primitives) (S : Setup) (mst : AuthM5State S) : Prop where
  bundles_canon    : ∀ kj b, (kj, b) ∈ mst.hyb.base.spkBundles → P.isCanonical b.spkPk = true
  bundles_nodup    : (mst.hyb.base.spkBundles.map Prod.fst).Nodup
  principals_nodup : (mst.hyb.base.principals.map Prod.fst).Nodup
  sessions_inv     : ∀ s ∈ mst.hyb.idealSessions, IdealSessionCleanM5 P S mst.hyb s
  no_false_win     : hasBadSigAuth mst.hyb = false → hasKemPkCollisionAuth mst.hyb = false →
                       mst.hyb.base.hasWonAuth = false

theorem authCleanSessionInvM5_empty (P : Primitives) (S : Setup) (secb : Bool) :
    AuthCleanSessionInvM5 P S (AuthM5State.empty S secb) where
  bundles_canon    := fun _ _ h => False.elim (List.not_mem_nil h)
  bundles_nodup    := List.nodup_nil
  principals_nodup := List.nodup_nil
  sessions_inv     := fun _ h => False.elim (List.not_mem_nil h)
  no_false_win     := fun _ _ => rfl

private theorem mem_support_authM5SendStep_cases (stage : AuthM5Stage) (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (mst : AuthM5State S) (x : AuthResponse × AuthM5State S)
    (hx : x ∈ support (authM5SendStep stage S P sid u bundle m0 m1 mst)) :
    x = (.noneResp, mst) ∨
    (∃ rc rrc, x = (.noneResp, { mst with hyb := { mst.hyb with base :=
      { mst.hyb.base with roCache := rc, rootRoCache := rrc } } })) ∨
    (∃ uIdx uEntry ekASk ss kemCt ephASk drKey rk1 ck1_0 mkSeed ck1_1
        spqrSalt? pqRatchetMsg mk rc rrc,
      mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) = some (uIdx, uEntry) ∧
      let peerPrincipal? := findHonestPrincipal P mst.hyb.base.principals bundle.ikB
      let isFreshPeer := match peerPrincipal? with | some (_, pEntry) => !pEntry.corrupted | none => false
      let (spkHon, opkHon, pqspkHon) :=
        checkBundleProvenanceExact P mst.hyb.base.principals mst.hyb.base.spkBundles
          mst.hyb.base.opkEntries bundle
      let spkHonIdeal := checkBundleSpkHonIdeal P mst.hyb.base.principals mst.hyb.base.spkBundles bundle
      let isIdealSend := isFreshPeer || (peerPrincipal?.isSome && spkHonIdeal && pqspkHon)
      let msgPlain :=
        if isFreshPeer then
          if stage.idealFreshAead then m0 else (if mst.hyb.base.secb then m1 else m0)
        else m0
      let ad := firstMsgAD uEntry.ikAPk bundle.ikB (P.x25519Base ephASk) pqRatchetMsg
      let aeadCt := P.aeadEnc mk ad msgPlain
      x = finishAuthM5Send P sid uEntry peerPrincipal? isFreshPeer isIdealSend bundle m0 m1
        ekASk (P.x25519Base ekASk) ss kemCt ephASk (P.x25519Base ephASk) spkHon opkHon pqspkHon
        drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt msgPlain rc rrc mst) := by
  have hIf : ∀ {α : Type} (c : Bool) (t e : ProbComp α) (y : α),
      y ∈ support (if c = true then t else e) → y ∈ support t ∨ y ∈ support e := fun {_} c _ _ _ hy => by
    cases c <;> simp at hy <;> [exact Or.inr hy; exact Or.inl hy]
  unfold authM5SendStep at hx; dsimp only at hx
  rcases hIf _ _ _ _ hx with hx | hx; · left; simp at hx; exact hx
  rcases hIf _ _ _ _ hx with hx | hx; · left; simp at hx; exact hx
  cases hU : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => rw [hU] at hx; left; simp at hx; exact hx
  | some pu =>
    rw [hU] at hx; rcases pu with ⟨uIdx, uEntry⟩; dsimp only at hx
    rcases hIf _ _ _ _ hx with hx | hx; · left; simp at hx; exact hx
    rcases hIf _ _ _ _ hx with hx | hx; · left; simp at hx; exact hx
    simp only [MonadAttach.mem_support_bind] at hx
    rcases hx with ⟨ekASk, _, kemCoins, _, ephASk, _, spqrCoins, _, hx⟩
    rcases hIf _ _ _ _ hx with hx | hx; · left; simp at hx; exact hx
    cases hEnc : P.kemEncaps bundle.pqspkB kemCoins with
    | none => rw [hEnc] at hx; left; simp at hx; exact hx
    | some km =>
      rw [hEnc] at hx; rcases km with ⟨ss, kemCt⟩; dsimp only at hx
      let peerPrincipal? := findHonestPrincipal P mst.hyb.base.principals bundle.ikB
      let isFreshPeer := match peerPrincipal? with | some (_, pEntry) => !pEntry.corrupted | none => false
      let prov := checkBundleProvenanceExact P mst.hyb.base.principals mst.hyb.base.spkBundles mst.hyb.base.opkEntries bundle
      let isIdealSend := isFreshPeer || (peerPrincipal?.isSome && checkBundleSpkHonIdeal P mst.hyb.base.principals mst.hyb.base.spkBundles bundle && prov.2.2)
      let msgPlain := if isFreshPeer then (if stage.idealFreshAead then m0 else (if mst.hyb.base.secb then m1 else m0)) else m0
      have hAfterSp : ∀ (drPair : DRKey × List (Bytes × DRKey))
          (rkPair : (Bytes × Bytes) × List ((Bytes × Bytes) × Bytes × Bytes))
          (ckPair : Bytes × Bytes) (spqrSalt? : Option Bytes) (pqRatchetMsg : Bytes),
          x ∈ support (if isIdealSend && stage.idealMkSend then
              sampleMessageKeys80 >>= fun mk =>
                pure (finishAuthM5Send P sid uEntry peerPrincipal? isFreshPeer isIdealSend bundle m0 m1
                  ekASk (P.x25519Base ekASk) ss kemCt ephASk (P.x25519Base ephASk) prov.1 prov.2.1 prov.2.2
                  drPair.1 rkPair.1.1 rkPair.1.2 ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg mk
                  (firstMsgAD uEntry.ikAPk bundle.ikB (P.x25519Base ephASk) pqRatchetMsg)
                  (P.aeadEnc mk (firstMsgAD uEntry.ikAPk bundle.ikB (P.x25519Base ephASk) pqRatchetMsg) msgPlain)
                  msgPlain drPair.2 rkPair.2 mst)
            else
              pure (finishAuthM5Send P sid uEntry peerPrincipal? isFreshPeer isIdealSend bundle m0 m1
                ekASk (P.x25519Base ekASk) ss kemCt ephASk (P.x25519Base ephASk) prov.1 prov.2.1 prov.2.2
                drPair.1 rkPair.1.1 rkPair.1.2 ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg
                (P.deriveMsgKeys ckPair.1 spqrSalt?)
                (firstMsgAD uEntry.ikAPk bundle.ikB (P.x25519Base ephASk) pqRatchetMsg)
                (P.aeadEnc (P.deriveMsgKeys ckPair.1 spqrSalt?)
                  (firstMsgAD uEntry.ikAPk bundle.ikB (P.x25519Base ephASk) pqRatchetMsg) msgPlain)
                msgPlain drPair.2 rkPair.2 mst)) →
          (∃ rc rrc, x = (.noneResp, { mst with hyb := { mst.hyb with base :=
            { mst.hyb.base with roCache := rc, rootRoCache := rrc } } })) ∨
          (∃ uIdx_1 uEntry_1 ekASk ss kemCt ephASk drKey rk1 ck1_0 mkSeed ck1_1
              spqrSalt? pqRatchetMsg mk rc rrc,
            some (uIdx, uEntry) = some (uIdx_1, uEntry_1) ∧
            x = finishAuthM5Send P sid uEntry_1 peerPrincipal? isFreshPeer isIdealSend bundle m0 m1
              ekASk (P.x25519Base ekASk) ss kemCt ephASk (P.x25519Base ephASk) prov.1 prov.2.1 prov.2.2
              drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg mk
              (firstMsgAD uEntry_1.ikAPk bundle.ikB (P.x25519Base ephASk) pqRatchetMsg)
              (P.aeadEnc mk (firstMsgAD uEntry_1.ikAPk bundle.ikB (P.x25519Base ephASk) pqRatchetMsg) msgPlain)
              msgPlain rc rrc mst) := by
        intro drPair rkPair ckPair s? pq hTail
        rcases hIf _ _ _ _ hTail with hTail | hTail
        · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hTail
          rcases hTail with ⟨mk, _, hEq⟩
          exact Or.inr ⟨uIdx, uEntry, ekASk, ss, kemCt, ephASk, drPair.1, rkPair.1.1, rkPair.1.2,
            ckPair.1, ckPair.2, s?, pq, mk, drPair.2, rkPair.2, rfl, hEq⟩
        · simp only [support_pure, Set.mem_singleton_iff] at hTail
          exact Or.inr ⟨uIdx, uEntry, ekASk, ss, kemCt, ephASk, drPair.1, rkPair.1.1, rkPair.1.2,
            ckPair.1, ckPair.2, s?, pq, P.deriveMsgKeys ckPair.1 s?, drPair.2, rkPair.2, rfl, hTail⟩
      right
      simp only [pure_bind] at hx
      rcases hIf _ _ _ _ hx with h1 | h1 <;> (
        simp only [MonadAttach.mem_support_bind] at h1
        first
        | (rcases h1 with ⟨dk, _, h2⟩; rcases hIf _ _ _ _ h2 with h2 | h2 <;> (
            simp only [MonadAttach.mem_support_bind] at h2
            first
            | (rcases h2 with ⟨r, _, c, _, h3⟩; rcases hIf _ _ _ _ h3 with h3 | h3 <;> (
                first
                | (simp only [MonadAttach.mem_support_bind] at h3; rcases h3 with ⟨ms, _, cn, _, hTail⟩;
                   cases hSp : P.spqrInitSend dk.pqrKey spqrCoins with
                   | none => rw [hSp] at hTail; simp only [support_pure, Set.mem_singleton_iff] at hTail; exact Or.inl ⟨_, _, hTail⟩
                   | some sp => rw [hSp] at hTail; rcases sp with ⟨_, s?, pq⟩; exact hAfterSp (dk, mst.hyb.base.roCache) ((r, c), mst.hyb.base.rootRoCache) (ms, cn) s? pq hTail)
                | (cases hSp : P.spqrInitSend dk.pqrKey spqrCoins with
                   | none => rw [hSp] at h3; simp only [support_pure, Set.mem_singleton_iff] at h3; exact Or.inl ⟨_, _, h3⟩
                   | some sp => rw [hSp] at h3; rcases sp with ⟨_, s?, pq⟩; exact hAfterSp (dk, mst.hyb.base.roCache) ((r, c), mst.hyb.base.rootRoCache) (P.chainKdfSeed c, P.chainKdfNext c) s? pq h3)))
            | (rcases h2 with ⟨rkPair, _, h3⟩; rcases hIf _ _ _ _ h3 with h3 | h3 <;> (
                first
                | (simp only [MonadAttach.mem_support_bind] at h3; rcases h3 with ⟨ms, _, cn, _, hTail⟩;
                   cases hSp : P.spqrInitSend dk.pqrKey spqrCoins with
                   | none => rw [hSp] at hTail; simp only [support_pure, Set.mem_singleton_iff] at hTail; exact Or.inl ⟨_, _, hTail⟩
                   | some sp => rw [hSp] at hTail; rcases sp with ⟨_, s?, pq⟩; exact hAfterSp (dk, mst.hyb.base.roCache) rkPair (ms, cn) s? pq hTail)
                | (cases hSp : P.spqrInitSend dk.pqrKey spqrCoins with
                   | none => rw [hSp] at h3; simp only [support_pure, Set.mem_singleton_iff] at h3; exact Or.inl ⟨_, _, h3⟩
                   | some sp => rw [hSp] at h3; rcases sp with ⟨_, s?, pq⟩; exact hAfterSp (dk, mst.hyb.base.roCache) rkPair (P.chainKdfSeed rkPair.1.2, P.chainKdfNext rkPair.1.2) s? pq h3)))))
        | (rcases h1 with ⟨drPair, _, h2⟩; rcases hIf _ _ _ _ h2 with h2 | h2 <;> (
            simp only [MonadAttach.mem_support_bind] at h2
            first
            | (rcases h2 with ⟨r, _, c, _, h3⟩; rcases hIf _ _ _ _ h3 with h3 | h3 <;> (
                first
                | (simp only [MonadAttach.mem_support_bind] at h3; rcases h3 with ⟨ms, _, cn, _, hTail⟩;
                   cases hSp : P.spqrInitSend drPair.1.pqrKey spqrCoins with
                   | none => rw [hSp] at hTail; simp only [support_pure, Set.mem_singleton_iff] at hTail; exact Or.inl ⟨_, _, hTail⟩
                   | some sp => rw [hSp] at hTail; rcases sp with ⟨_, s?, pq⟩; exact hAfterSp drPair ((r, c), mst.hyb.base.rootRoCache) (ms, cn) s? pq hTail)
                | (cases hSp : P.spqrInitSend drPair.1.pqrKey spqrCoins with
                   | none => rw [hSp] at h3; simp only [support_pure, Set.mem_singleton_iff] at h3; exact Or.inl ⟨_, _, h3⟩
                   | some sp => rw [hSp] at h3; rcases sp with ⟨_, s?, pq⟩; exact hAfterSp drPair ((r, c), mst.hyb.base.rootRoCache) (P.chainKdfSeed c, P.chainKdfNext c) s? pq h3)))
            | (rcases h2 with ⟨rkPair, _, h3⟩; rcases hIf _ _ _ _ h3 with h3 | h3 <;> (
                first
                | (simp only [MonadAttach.mem_support_bind] at h3; rcases h3 with ⟨ms, _, cn, _, hTail⟩;
                   cases hSp : P.spqrInitSend drPair.1.pqrKey spqrCoins with
                   | none => rw [hSp] at hTail; simp only [support_pure, Set.mem_singleton_iff] at hTail; exact Or.inl ⟨_, _, hTail⟩
                   | some sp => rw [hSp] at hTail; rcases sp with ⟨_, s?, pq⟩; exact hAfterSp drPair rkPair (ms, cn) s? pq hTail)
                | (cases hSp : P.spqrInitSend drPair.1.pqrKey spqrCoins with
                   | none => rw [hSp] at h3; simp only [support_pure, Set.mem_singleton_iff] at h3; exact Or.inl ⟨_, _, h3⟩
                   | some sp => rw [hSp] at h3; rcases sp with ⟨_, s?, pq⟩; exact hAfterSp drPair rkPair (P.chainKdfSeed rkPair.1.2, P.chainKdfNext rkPair.1.2) s? pq h3))))))

private theorem authM5SendStep_preserves_cleanInv (stage : AuthM5Stage) (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (mst : AuthM5State S) (hInv : AuthCleanSessionInvM5 P S mst) :
    ∀ x ∈ support (authM5SendStep stage S P sid u bundle m0 m1 mst),
      AuthCleanSessionInvM5 P S x.2 := by
  intro x hx
  rcases mem_support_authM5SendStep_cases stage S P sid u bundle m0 m1 mst x hx with
    rfl | ⟨rc, rrc, rfl⟩ | ⟨uIdx, uEntry, ekASk, ss, kemCt, ephASk, drKey, rk1, ck1_0, mkSeed, ck1_1,
      spqrSalt?, pqRatchetMsg, mk, rc, rrc, hU, rfl⟩
  · exact hInv
  · exact ⟨hInv.bundles_canon, hInv.bundles_nodup, hInv.principals_nodup,
      fun s hs => (hInv.sessions_inv s hs).mono (List.Subset.refl _) (List.Subset.refl _) (List.Subset.refl _)
        (List.Subset.refl _) (List.Subset.refl _) (fun _ pE hm hc => ⟨pE, hm, hc⟩),
      hInv.no_false_win⟩
  · unfold finishAuthM5Send; dsimp only
    have hCanonEk : P.isCanonical (P.x25519Base ekASk) = true :=
      hP.toWellFormedPrimitivesδ.canon_base ekASk
    have hOut : ∀ (mst' : AuthM5State S),
        mst'.hyb.base.spkBundles = mst.hyb.base.spkBundles →
        mst'.hyb.base.principals = mst.hyb.base.principals →
        mst'.hyb.base.hasWonAuth = mst.hyb.base.hasWonAuth →
        mst.hyb.base.sessions ⊆ mst'.hyb.base.sessions →
        mst.hyb.base.seenKyberBaseKeys ⊆ mst'.hyb.base.seenKyberBaseKeys →
        mst.hyb.base.sentOPKEvents ⊆ mst'.hyb.base.sentOPKEvents →
        mst.hyb.base.sentNoOPKEvents ⊆ mst'.hyb.base.sentNoOPKEvents →
        (∀ s ∈ mst'.hyb.idealSessions, s ∈ mst.hyb.idealSessions ∨ IdealSessionCleanM5 P S mst'.hyb s) →
        AuthCleanSessionInvM5 P S mst' := by
      intro mst' hSpk hPrin hWon hSess hSeen hOPK hNoOPK hId
      refine ⟨by rw [hSpk]; exact hInv.bundles_canon,
        by rw [hSpk]; exact hInv.bundles_nodup,
        by rw [hPrin]; exact hInv.principals_nodup, ?_, ?_⟩
      · intro s hs
        rcases hId s hs with hOld | hNew
        · exact (hInv.sessions_inv s hOld).mono (by rw [hSpk]) hSess hSeen hOPK hNoOPK
            (fun _ pE hm hc => ⟨pE, by rw [hPrin]; exact hm, hc⟩)
        · exact hNew
      · intro hBad' hCol'
        rw [hWon]
        have hBad : hasBadSigAuth mst.hyb = false := by
          cases hB : hasBadSigAuth mst.hyb
          · rfl
          · exact absurd (hasBadSigAuth_mono_subset hSess hB) (by simp [hBad'])
        have hCol : hasKemPkCollisionAuth mst.hyb = false := by
          change hasDuplicateBytes (mst.hyb.base.spkBundles.map (fun (_, b) => b.pqspkPk)) = false
          change hasDuplicateBytes (mst'.hyb.base.spkBundles.map (fun (_, b) => b.pqspkPk)) = false at hCol'
          rw [hSpk] at hCol'; exact hCol'
        exact hInv.no_false_win hBad hCol
    cases hPeer : findHonestPrincipal P mst.hyb.base.principals bundle.ikB with
    | none =>
      simp only [Option.isSome_none, Bool.false_and, Bool.false_or, Bool.false_eq_true,
        ↓reduceIte]
      exact hOut _ rfl rfl rfl (List.subset_cons_self _ _) (List.Subset.refl _)
        (List.Subset.refl _) (List.Subset.refl _) (fun s hs => Or.inl hs)
    | some pe =>
      rcases pe with ⟨kPeer, pEntry⟩
      have hPeerMem : (kPeer, pEntry) ∈ mst.hyb.base.principals :=
        List.mem_of_find?_eq_some hPeer
      have hPeerPow8 : P.pow8 pEntry.ikAPk = P.pow8 bundle.ikB := by
        have hf := (List.find?_eq_some_iff_append.mp hPeer).1
        exact (beq_iff_eq.mp hf).symm
      simp only [Option.isSome_some, Bool.true_and, ↓reduceIte]
      by_cases hIsId : ((!pEntry.corrupted) ||
          (checkBundleSpkHonIdeal P mst.hyb.base.principals mst.hyb.base.spkBundles bundle &&
           (mst.hyb.base.spkBundles.any fun x => x.1.1 == kPeer && x.2.pqspkPk == bundle.pqspkB))) = true
      · simp only [hIsId, ↓reduceIte]
        refine hOut _ rfl rfl rfl (List.subset_cons_self _ _) (List.Subset.refl _)
          (by cases bundle.opkB? <;> [exact List.Subset.refl _; exact List.subset_cons_self _ _])
          (by cases bundle.opkB? <;> [exact List.subset_cons_self _ _; exact List.Subset.refl _]) ?_
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hOld
        · right
          refine ⟨hCanonEk, ?_, Or.inr ?_⟩
          · by_cases hCorr : pEntry.corrupted = false
            · left
              refine ⟨_, List.mem_cons_self, Or.inl (by simp [hCorr]), rfl, fun hSpk => ?_⟩
              simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Prod.exists] at hSpk
              rcases hSpk with ⟨u0, j0, b0, hmb0, hu0, hspk0⟩
              rw [hu0] at hmb0
              exact ⟨(kPeer, j0), b0, hmb0, hspk0⟩
            · have hCorrT : pEntry.corrupted = true := Bool.eq_true_of_not_eq_false hCorr
              simp only [hCorrT, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hIsId
              right
              have hPq := hIsId.2
              simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Prod.exists] at hPq
              rcases hPq with ⟨u0, j0, b0, hmb0, hu0, hpq0⟩
              rw [hu0] at hmb0
              exact ⟨(kPeer, j0), b0, pEntry, hmb0, hpq0, hPeerMem, hCorrT⟩
          · cases hOpk : bundle.opkB? with
            | none =>
              simp only [Option.map_none]
              refine ⟨_, List.mem_cons_self, rfl, rfl, hPeerPow8, rfl, rfl, rfl, rfl, rfl⟩
            | some op =>
              rcases op with ⟨_, opkPk⟩
              simp only [Option.map_some]
              refine ⟨_, List.mem_cons_self, rfl, rfl, hPeerPow8, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact Or.inl hOld
      · simp only [hIsId, Bool.false_eq_true, ↓reduceIte]
        exact hOut _ rfl rfl rfl (List.subset_cons_self _ _) (List.Subset.refl _)
          (by cases bundle.opkB? <;> [exact List.Subset.refl _; exact List.subset_cons_self _ _])
          (by cases bundle.opkB? <;> [exact List.subset_cons_self _ _; exact List.Subset.refl _])
          (fun s hs => Or.inl hs)

private theorem authCleanInv_of_base_eq {S : Setup} {P : Primitives}
    {mst : AuthM5State S} (hInv : AuthCleanSessionInvM5 P S mst)
    {hstDec : AuthHybridState S} (hHstIdeal : hstDec.idealSessions = mst.hyb.idealSessions)
    (st' : AuthState S) (irc'' : List ((SessionId S × Bytes) × (Bytes × Bytes)))
    (mkc'' : List ((SessionId S × List.Vector UInt8 32) × MessageKeys))
    (hSpk : st'.spkBundles = mst.hyb.base.spkBundles)
    (hPrin : st'.principals = mst.hyb.base.principals)
    (hSess : st'.sessions = mst.hyb.base.sessions)
    (hWon : st'.hasWonAuth = mst.hyb.base.hasWonAuth)
    (hSeen : mst.hyb.base.seenKyberBaseKeys ⊆ st'.seenKyberBaseKeys)
    (hOPK : mst.hyb.base.sentOPKEvents ⊆ st'.sentOPKEvents)
    (hNoOPK : mst.hyb.base.sentNoOPKEvents ⊆ st'.sentNoOPKEvents) :
    AuthCleanSessionInvM5 P S
      { hyb := { hstDec with base := st' }, idealRootCache := irc'', mkSaltCache := mkc'' } := by
  refine ⟨by rw [hSpk]; exact hInv.bundles_canon, by rw [hSpk]; exact hInv.bundles_nodup,
    by rw [hPrin]; exact hInv.principals_nodup, ?_, ?_⟩
  · intro s hs; rw [hHstIdeal] at hs
    exact (hInv.sessions_inv s hs).mono (by rw [hSpk]) (by rw [hSess]) hSeen hOPK hNoOPK
      (fun _ pE hm hc => ⟨pE, by rw [hPrin]; exact hm, hc⟩)
  · intro hBad hCol; rw [hWon]
    have hBad0 : hasBadSigAuth mst.hyb = false := by
      change mst.hyb.base.sessions.any _ = false; change st'.sessions.any _ = false at hBad; rw [hSess] at hBad; exact hBad
    have hCol0 : hasKemPkCollisionAuth mst.hyb = false := by
      change hasDuplicateBytes (mst.hyb.base.spkBundles.map (fun (_, b) => b.pqspkPk)) = false
      change hasDuplicateBytes (st'.spkBundles.map (fun (_, b) => b.pqspkPk)) = false at hCol; rw [hSpk] at hCol; exact hCol
    exact hInv.no_false_win hBad0 hCol0

private theorem authCleanInv_recv_helpers {S : Setup} {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {k : Fin S.N_id} {j : Fin S.N_recv} {msg : PreKeyMsg} {mst : AuthM5State S}
    (hInv : AuthCleanSessionInvM5 P S mst)
    {kEntry : PrincipalEntry} {bEntry : SpkBundleEntry}
    (hkMem : (k.val, kEntry) ∈ mst.hyb.base.principals)
    (hbMem : ((k.val, j.val), bEntry) ∈ mst.hyb.base.spkBundles)
    (hSpkId : msg.hdr.spkId = UInt32.ofNat j.val) (hPqId : msg.hdr.pqspkId = UInt32.ofNat j.val)
    (hNotSeen : (k.val, msg.hdr.pqspkId, msg.hdr.spkId, msg.hdr.ekAPk) ∉ mst.hyb.base.seenKyberBaseKeys)
    (hCanonEk : P.isCanonical msg.hdr.ekAPk = true)
    {s : IdealAuthSession S} (hsMem : s ∈ mst.hyb.idealSessions)
    (hSpkPow8 : P.pow8 bEntry.spkPk = P.pow8 s.peerSpkPk)
    (hEkPow8 : P.pow8 msg.hdr.ekAPk = P.pow8 s.ekAPk)
    (hPqEq : bEntry.pqspkPk = s.peerPqspkPk)
    (hBad : hasBadSigAuth mst.hyb = false) (hCol : hasKemPkCollisionAuth mst.hyb = false) :
    (¬ ∃ kj b, (kj, b) ∈ mst.hyb.base.spkBundles ∧ b.pqspkPk = s.peerPqspkPk ∧
      (kj.1, UInt32.ofNat kj.2, UInt32.ofNat kj.2, s.ekAPk) ∈ mst.hyb.base.seenKyberBaseKeys) ∧
    (kEntry.corrupted || bEntry.spkPk == s.peerSpkPk) = true := by
  have hCleanS := hInv.sessions_inv s hsMem
  have hEkEq : msg.hdr.ekAPk = s.ekAPk :=
    hP.toWellFormedPrimitivesδ.canon_pow8_inj _ _ hCanonEk hCleanS.canon_ek hEkPow8
  refine ⟨?_, ?_⟩
  · rintro ⟨kj, b, hmb, hpq, htr⟩
    have hkj : kj = (k.val, j.val) :=
      spkBundles_fst_eq_of_pqspkPk_eq_m5 mst.hyb.base.spkBundles
        hInv.bundles_nodup hCol kj b (k.val, j.val) bEntry hmb hbMem (hpq.trans hPqEq.symm)
    subst hkj; rw [hSpkId, hPqId, hEkEq] at hNotSeen; exact hNotSeen htr
  · rcases hCleanS.has_sess_entry with ⟨e, he, hf, _, hhon⟩ | ⟨kj, b, pE, hmb, hpq, hmp, hc⟩
    · have hSpkHon : e.spkHonest = true := hf.elim (spkHonest_of_hasBadSigAuth_eq_false_m5 mst.hyb hBad e he) id
      obtain ⟨kj0, b0, hmb0, hb0pk⟩ := hhon hSpkHon
      have hEqSb : bEntry.spkPk = s.peerSpkPk :=
        hP.toWellFormedPrimitivesδ.canon_pow8_inj _ _ (hInv.bundles_canon _ _ hbMem)
          (hb0pk ▸ hInv.bundles_canon _ _ hmb0) hSpkPow8
      simp [hEqSb]
    · have hkj : kj = (k.val, j.val) :=
        spkBundles_fst_eq_of_pqspkPk_eq_m5 mst.hyb.base.spkBundles
          hInv.bundles_nodup hCol kj b (k.val, j.val) bEntry hmb hbMem (hpq.trans hPqEq.symm)
      rw [congrArg Prod.fst hkj] at hmp
      rw [← snd_eq_of_nodup_fst hInv.principals_nodup hmp hkMem, hc]; rfl

private theorem authCleanInv_recv_won_false {S : Setup} {P : Primitives} (checkAuth : Bool)
    {mst : AuthM5State S} (hInv : AuthCleanSessionInvM5 P S mst)
    {hstDec : AuthHybridState S} (hHstBase : hstDec.base = mst.hyb.base)
    {matched : Bool} (hMt : hasBadSigAuth mst.hyb = false → hasKemPkCollisionAuth mst.hyb = false → matched = true)
    (hBad' : hstDec.base.sessions.any (fun s => s.fresh && (!s.spkHonest || !s.pqspkHonest)) = false)
    (hCol' : hasDuplicateBytes (hstDec.base.spkBundles.map (fun (_, b) => b.pqspkPk)) = false) :
    (hstDec.base.hasWonAuth || (checkAuth && !matched)) = false := by
  have hBad : hasBadSigAuth mst.hyb = false := by
    change mst.hyb.base.sessions.any _ = false; rw [hHstBase] at hBad'; exact hBad'
  have hCol : hasKemPkCollisionAuth mst.hyb = false := by
    change hasDuplicateBytes (mst.hyb.base.spkBundles.map (fun (_, b) => b.pqspkPk)) = false; rw [hHstBase] at hCol'; exact hCol'
  rw [hHstBase, hInv.no_false_win hBad hCol, hMt hBad hCol]; simp

theorem authM5RecvOPK_preserves_cleanInv (stage : AuthM5Stage)
    (hFn : stage.forcedNone = true) (checkAuth : Bool) (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) (hInv : AuthCleanSessionInvM5 P S mst)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry : OpkEntry)
    (hkMem : (k.val, kEntry) ∈ mst.hyb.base.principals)
    (hbMem : ((k.val, j.val), bEntry) ∈ mst.hyb.base.spkBundles)
    (hSpkId : msg.hdr.spkId = UInt32.ofNat j.val)
    (hPqId : msg.hdr.pqspkId = UInt32.ofNat j.val)
    (hNotSeen : (k.val, msg.hdr.pqspkId, msg.hdr.spkId, msg.hdr.ekAPk) ∉ mst.hyb.base.seenKyberBaseKeys)
    (hCanonEk : P.isCanonical msg.hdr.ekAPk = true)
    (hstDec : AuthHybridState S)
    (hHstBase : hstDec.base = mst.hyb.base)
    (hHstIdeal : hstDec.idealSessions = mst.hyb.idealSessions)
    (secrets : Bytes) :
    let usedTriples' := (k.val, msg.hdr.pqspkId, msg.hdr.spkId, msg.hdr.ekAPk) :: mst.hyb.base.seenKyberBaseKeys
    ∀ r ∈ support (evalAuthM5RecvSchedule stage P { mst with hyb := hstDec } kEntry bEntry
      (some oEntry.opkPk) secrets msg),
      let res := finishAuthM5RecvOPK checkAuth P k j o kEntry bEntry oEntry usedTriples' msg hstDec r
      AuthCleanSessionInvM5 P S res.2 ∧
      (hasBadSigAuth mst.hyb = false → hasKemPkCollisionAuth mst.hyb = false →
        mst.hyb.base.hasWonAuth = false →
        finishAuthM5RecvOPK true P k j o kEntry bEntry oEntry usedTriples' msg hstDec r =
        finishAuthM5RecvOPK false P k j o kEntry bEntry oEntry usedTriples' msg hstDec r) := by
  intro usedTriples' r hr
  rcases r with ⟨res?, rc', rrc', irc', mkc'⟩
  unfold finishAuthM5RecvOPK; dsimp only
  cases res? with
  | none =>
    exact ⟨authCleanInv_of_base_eq hInv hHstIdeal _ _ _ (by rw [hHstBase]) (by rw [hHstBase]) (by rw [hHstBase]) (by rw [hHstBase])
      (by rw [hHstBase]) (by rw [hHstBase]) (by rw [hHstBase]), fun _ _ _ => rfl⟩
  | some tup =>
    rcases tup with ⟨drKey, rk1, ck1_1, pt⟩; dsimp only
    cases hFp : findHonestPrincipal P hstDec.base.principals msg.hdr.ikAPk with
    | none =>
      exact ⟨authCleanInv_of_base_eq hInv hHstIdeal _ _ _ (by rw [hHstBase]) (by rw [hHstBase]) (by rw [hHstBase]) (by rw [hHstBase])
        (List.subset_cons_self _ _) (by rw [hHstBase]) (by rw [hHstBase]), fun _ _ _ => rfl⟩
    | some ps =>
      rcases ps with ⟨sIdx, senderEntry⟩; dsimp only
      cases hCorrS : senderEntry.corrupted with
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨authCleanInv_of_base_eq hInv hHstIdeal _ _ _ (by rw [hHstBase]) (by rw [hHstBase]) (by rw [hHstBase]) (by rw [hHstBase])
          (List.subset_cons_self _ _) (by rw [hHstBase]) (by rw [hHstBase]), fun _ _ _ => trivial⟩
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        obtain ⟨s, hsMem, hsMatch, hsPt⟩ :=
          mem_support_evalAuthM5RecvSchedule_forcedNone_honest stage hFn P
            { mst with hyb := hstDec } kEntry bEntry (some oEntry.opkPk) secrets msg
            drKey rk1 ck1_1 pt rc' rrc' irc' mkc' sIdx senderEntry hFp hCorrS hr
        rw [hHstIdeal] at hsMem
        unfold matchIdealAuthHandshake at hsMatch; simp only [Bool.and_eq_true, beq_iff_eq] at hsMatch
        rcases hsMatch with ⟨⟨⟨⟨⟨⟨hIkA, hIkB⟩, hSpkPow8⟩, hOpkMatch⟩, hEkPow8⟩, hPqEq⟩, hCtEq⟩
        let recvEv : RecvdOPKEvent := {
          bCorr := kEntry.corrupted, a0 := msg.hdr.ikAPk, b0 := kEntry.ikAPk,
          sb := bEntry.spkPk, ob := oEntry.opkPk, a1 := msg.hdr.ekAPk,
          pk1 := bEntry.pqspkPk, ct := msg.hdr.kemCt, m := pt }
        have hMatchedTrue : hasBadSigAuth mst.hyb = false → hasKemPkCollisionAuth mst.hyb = false →
            (consumeMatchingSentOPK P recvEv hstDec.base.sentOPKEvents).1 = true := by
          intro hBad hCol
          obtain ⟨hNotRep, hSbClause⟩ := authCleanInv_recv_helpers hP hInv hkMem hbMem hSpkId hPqId
            hNotSeen hCanonEk hsMem hSpkPow8 hEkPow8 hPqEq hBad hCol
          rcases (hInv.sessions_inv s hsMem).event_or_replayed with hRep | hEv
          · exact False.elim (hNotRep hRep)
          · cases hOpkS : s.peerOpkPk? with
            | none => rw [hOpkS] at hOpkMatch; simp at hOpkMatch
            | some sOpk =>
              rw [hOpkS] at hOpkMatch hEv; simp only [beq_iff_eq] at hOpkMatch
              rcases hEv with ⟨ev, hevMem, hUnm, ha0, hb0, hsb, hob, ha1, hpk1, hct, hm⟩
              rw [hHstBase]
              exact consumeMatchingSentOPK_fst_eq_true_of_mem_m5 P recvEv _ ev hevMem (by
                unfold matchSentOPK; dsimp only [recvEv]
                rw [hUnm, ha0, hb0, hsb, hob, ha1, hpk1, hct, hm, hsPt]
                simp [hIkA, hIkB, hOpkMatch, hEkPow8, hSpkPow8, hSbClause, hPqEq, hCtEq])
        refine ⟨⟨by rw [hHstBase]; exact hInv.bundles_canon, by rw [hHstBase]; exact hInv.bundles_nodup,
            by rw [hHstBase]; exact hInv.principals_nodup, ?_,
            fun hBad' hCol' => authCleanInv_recv_won_false checkAuth hInv hHstBase hMatchedTrue hBad' hCol'⟩,
          fun hBad hCol _ => by rw [hMatchedTrue hBad hCol]; simp⟩
        intro s' hs'; rw [hHstIdeal] at hs'; have hCS' := hInv.sessions_inv s' hs'
        refine ⟨hCS'.canon_ek, ?_, ?_⟩
        · rcases hCS'.has_sess_entry with ⟨e, he, hf, hspk, hhon⟩ | ⟨kj, b, pE, hmb, hpq, hmp, hc⟩
          · exact Or.inl ⟨e, by rw [hHstBase]; exact he, hf, hspk, fun hh => by
              rcases hhon hh with ⟨kj, b, hm, hp⟩; exact ⟨kj, b, by rw [hHstBase]; exact hm, hp⟩⟩
          · exact Or.inr ⟨kj, b, pE, by rw [hHstBase]; exact hmb, hpq, by rw [hHstBase]; exact hmp, hc⟩
        · rcases hCS'.event_or_replayed with ⟨kj, b, hmb, hpq, htr⟩ | hEv'
          · exact Or.inl ⟨kj, b, by rw [hHstBase]; exact hmb, hpq, List.mem_cons_of_mem _ htr⟩
          · cases hOpkS' : s'.peerOpkPk? with
            | none => rw [hOpkS'] at hEv'; exact Or.inr (by rw [hHstBase]; exact hEv')
            | some _ =>
              rw [hOpkS'] at hEv'; rcases hEv' with ⟨ev', hev', hUnm', ha0', hb0', hsb', hob', ha1', hpk1', hct', hm'⟩
              rcases mem_consumeMatchingSentOPK_or_match_m5 P recvEv hstDec.base.sentOPKEvents ev'
                  (by rw [hHstBase]; exact hev') with hMatch' | hStill
              · unfold matchSentOPK at hMatch'; dsimp only [recvEv] at hMatch'; simp only [Bool.and_eq_true, beq_iff_eq] at hMatch'
                have hEk' : msg.hdr.ekAPk = s'.ekAPk := by
                  rw [← ha1']; exact hP.toWellFormedPrimitivesδ.canon_pow8_inj _ _ hCanonEk (ha1' ▸ hCS'.canon_ek) hMatch'.1.1.1.1.1.2
                exact Or.inl ⟨(k.val, j.val), bEntry, by rw [hHstBase]; exact hbMem, hMatch'.1.1.2.trans hpk1',
                  by dsimp only [usedTriples']; rw [hSpkId, hPqId, hEk']; exact List.mem_cons_self⟩
              · exact Or.inr ⟨ev', hStill, hUnm', ha0', hb0', hsb', hob', ha1', hpk1', hct', hm'⟩

theorem authM5RecvNoOPK_preserves_cleanInv (stage : AuthM5Stage)
    (hFn : stage.forcedNone = true) (checkAuth : Bool) (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) (hInv : AuthCleanSessionInvM5 P S mst)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (hkMem : (k.val, kEntry) ∈ mst.hyb.base.principals)
    (hbMem : ((k.val, j.val), bEntry) ∈ mst.hyb.base.spkBundles)
    (hSpkId : msg.hdr.spkId = UInt32.ofNat j.val)
    (hPqId : msg.hdr.pqspkId = UInt32.ofNat j.val)
    (hNotSeen : (k.val, msg.hdr.pqspkId, msg.hdr.spkId, msg.hdr.ekAPk) ∉ mst.hyb.base.seenKyberBaseKeys)
    (hCanonEk : P.isCanonical msg.hdr.ekAPk = true)
    (hstDec : AuthHybridState S)
    (hHstBase : hstDec.base = mst.hyb.base)
    (hHstIdeal : hstDec.idealSessions = mst.hyb.idealSessions)
    (secrets : Bytes) :
    let usedTriples' := (k.val, msg.hdr.pqspkId, msg.hdr.spkId, msg.hdr.ekAPk) :: mst.hyb.base.seenKyberBaseKeys
    ∀ r ∈ support (evalAuthM5RecvSchedule stage P { mst with hyb := hstDec } kEntry bEntry
      none secrets msg),
      let res := finishAuthM5RecvNoOPK checkAuth P k j l kEntry bEntry usedTriples' msg hstDec r
      AuthCleanSessionInvM5 P S res.2 ∧
      (hasBadSigAuth mst.hyb = false → hasKemPkCollisionAuth mst.hyb = false →
        mst.hyb.base.hasWonAuth = false →
        finishAuthM5RecvNoOPK true P k j l kEntry bEntry usedTriples' msg hstDec r =
        finishAuthM5RecvNoOPK false P k j l kEntry bEntry usedTriples' msg hstDec r) := by
  intro usedTriples' r hr
  rcases r with ⟨res?, rc', rrc', irc', mkc'⟩
  unfold finishAuthM5RecvNoOPK; dsimp only
  cases res? with
  | none =>
    exact ⟨authCleanInv_of_base_eq hInv hHstIdeal _ _ _ (by rw [hHstBase]) (by rw [hHstBase]) (by rw [hHstBase]) (by rw [hHstBase])
      (by rw [hHstBase]) (by rw [hHstBase]) (by rw [hHstBase]), fun _ _ _ => rfl⟩
  | some tup =>
    rcases tup with ⟨drKey, rk1, ck1_1, pt⟩; dsimp only
    cases hFp : findHonestPrincipal P hstDec.base.principals msg.hdr.ikAPk with
    | none =>
      exact ⟨authCleanInv_of_base_eq hInv hHstIdeal _ _ _ (by rw [hHstBase]) (by rw [hHstBase]) (by rw [hHstBase]) (by rw [hHstBase])
        (List.subset_cons_self _ _) (by rw [hHstBase]) (by rw [hHstBase]), fun _ _ _ => rfl⟩
    | some ps =>
      rcases ps with ⟨sIdx, senderEntry⟩; dsimp only
      cases hCorrS : senderEntry.corrupted with
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨authCleanInv_of_base_eq hInv hHstIdeal _ _ _ (by rw [hHstBase]) (by rw [hHstBase]) (by rw [hHstBase]) (by rw [hHstBase])
          (List.subset_cons_self _ _) (by rw [hHstBase]) (by rw [hHstBase]), fun _ _ _ => trivial⟩
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        obtain ⟨s, hsMem, hsMatch, hsPt⟩ :=
          mem_support_evalAuthM5RecvSchedule_forcedNone_honest stage hFn P
            { mst with hyb := hstDec } kEntry bEntry none secrets msg
            drKey rk1 ck1_1 pt rc' rrc' irc' mkc' sIdx senderEntry hFp hCorrS hr
        rw [hHstIdeal] at hsMem
        unfold matchIdealAuthHandshake at hsMatch; simp only [Bool.and_eq_true, beq_iff_eq] at hsMatch
        rcases hsMatch with ⟨⟨⟨⟨⟨⟨hIkA, hIkB⟩, hSpkPow8⟩, hOpkMatch⟩, hEkPow8⟩, hPqEq⟩, hCtEq⟩
        let recvEv : RecvdNoOPKEvent := {
          bCorr := kEntry.corrupted, a0 := msg.hdr.ikAPk, b0 := kEntry.ikAPk,
          sb := bEntry.spkPk, a1 := msg.hdr.ekAPk,
          pk1 := bEntry.pqspkPk, ct := msg.hdr.kemCt, m := pt }
        have hMatchedTrue : hasBadSigAuth mst.hyb = false → hasKemPkCollisionAuth mst.hyb = false →
            (consumeMatchingSentNoOPK P recvEv hstDec.base.sentNoOPKEvents).1 = true := by
          intro hBad hCol
          obtain ⟨hNotRep, hSbClause⟩ := authCleanInv_recv_helpers hP hInv hkMem hbMem hSpkId hPqId
            hNotSeen hCanonEk hsMem hSpkPow8 hEkPow8 hPqEq hBad hCol
          rcases (hInv.sessions_inv s hsMem).event_or_replayed with hRep | hEv
          · exact False.elim (hNotRep hRep)
          · cases hOpkS : s.peerOpkPk? with
            | some _ => rw [hOpkS] at hOpkMatch; simp at hOpkMatch
            | none =>
              rw [hOpkS] at hEv
              rcases hEv with ⟨ev, hevMem, hUnm, ha0, hb0, hsb, ha1, hpk1, hct, hm⟩
              rw [hHstBase]
              exact consumeMatchingSentNoOPK_fst_eq_true_of_mem_m5 P recvEv _ ev hevMem (by
                unfold matchSentNoOPK; dsimp only [recvEv]
                rw [hUnm, ha0, hb0, hsb, ha1, hpk1, hct, hm, hsPt]
                simp [hIkA, hIkB, hEkPow8, hSpkPow8, hSbClause, hPqEq, hCtEq])
        refine ⟨⟨by rw [hHstBase]; exact hInv.bundles_canon, by rw [hHstBase]; exact hInv.bundles_nodup,
            by rw [hHstBase]; exact hInv.principals_nodup, ?_,
            fun hBad' hCol' => authCleanInv_recv_won_false checkAuth hInv hHstBase hMatchedTrue hBad' hCol'⟩,
          fun hBad hCol _ => by rw [hMatchedTrue hBad hCol]; simp⟩
        intro s' hs'; rw [hHstIdeal] at hs'; have hCS' := hInv.sessions_inv s' hs'
        refine ⟨hCS'.canon_ek, ?_, ?_⟩
        · rcases hCS'.has_sess_entry with ⟨e, he, hf, hspk, hhon⟩ | ⟨kj, b, pE, hmb, hpq, hmp, hc⟩
          · exact Or.inl ⟨e, by rw [hHstBase]; exact he, hf, hspk, fun hh => by
              rcases hhon hh with ⟨kj, b, hm, hp⟩; exact ⟨kj, b, by rw [hHstBase]; exact hm, hp⟩⟩
          · exact Or.inr ⟨kj, b, pE, by rw [hHstBase]; exact hmb, hpq, by rw [hHstBase]; exact hmp, hc⟩
        · rcases hCS'.event_or_replayed with ⟨kj, b, hmb, hpq, htr⟩ | hEv'
          · exact Or.inl ⟨kj, b, by rw [hHstBase]; exact hmb, hpq, List.mem_cons_of_mem _ htr⟩
          · cases hOpkS' : s'.peerOpkPk? with
            | some _ => rw [hOpkS'] at hEv'; exact Or.inr (by rw [hHstBase]; exact hEv')
            | none =>
              rw [hOpkS'] at hEv'; rcases hEv' with ⟨ev', hev', hUnm', ha0', hb0', hsb', ha1', hpk1', hct', hm'⟩
              rcases mem_consumeMatchingSentNoOPK_or_match_m5 P recvEv hstDec.base.sentNoOPKEvents ev'
                  (by rw [hHstBase]; exact hev') with hMatch' | hStill
              · unfold matchSentNoOPK at hMatch'; dsimp only [recvEv] at hMatch'; simp only [Bool.and_eq_true, beq_iff_eq] at hMatch'
                have hEk' : msg.hdr.ekAPk = s'.ekAPk := by
                  rw [← ha1']; exact hP.toWellFormedPrimitivesδ.canon_pow8_inj _ _ hCanonEk (ha1' ▸ hCS'.canon_ek) hMatch'.1.1.1.1.1.2
                exact Or.inl ⟨(k.val, j.val), bEntry, by rw [hHstBase]; exact hbMem, hMatch'.1.1.2.trans hpk1',
                  by dsimp only [usedTriples']; rw [hSpkId, hPqId, hEk']; exact List.mem_cons_self⟩
              · exact Or.inr ⟨ev', hStill, hUnm', ha0', hb0', hsb', ha1', hpk1', hct', hm'⟩

private theorem authM5SendStep_mono_sessions_spk (stage : AuthM5Stage) (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (mst : AuthM5State S) :
    ∀ x ∈ support (authM5SendStep stage S P sid u bundle m0 m1 mst),
      mst.hyb.base.sessions ⊆ x.2.hyb.base.sessions ∧
      (x.2.hyb.base.spkBundles = mst.hyb.base.spkBundles ∨
        ∃ e, x.2.hyb.base.spkBundles = e :: mst.hyb.base.spkBundles) := by
  intro x hx
  rcases mem_support_authM5SendStep_cases stage S P sid u bundle m0 m1 mst x hx with
    rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  · exact ⟨List.Subset.refl _, Or.inl rfl⟩
  · exact ⟨List.Subset.refl _, Or.inl rfl⟩
  · unfold finishAuthM5Send; dsimp only
    cases (findHonestPrincipal P mst.hyb.base.principals bundle.ikB).isSome <;>
      exact ⟨List.subset_cons_self _ _, Or.inl rfl⟩

private theorem authM5Step_forcedNone_mono_abort (stage : AuthM5Stage) (checkAuth : Bool)
    (S : Setup) (P : Primitives) (q : AuthQuery S) (mst : AuthM5State S)
    (hAb : (hasBadSigAuth mst.hyb || hasKemPkCollisionAuth mst.hyb) = true) :
    ∀ x ∈ support (authM5Step stage checkAuth S P q mst),
      (hasBadSigAuth x.2.hyb || hasKemPkCollisionAuth x.2.hyb) = true := by
  have hSub : ∀ x ∈ support (authM5Step stage checkAuth S P q mst),
      mst.hyb.base.sessions ⊆ x.2.hyb.base.sessions ∧
      (x.2.hyb.base.spkBundles = mst.hyb.base.spkBundles ∨
        ∃ e, x.2.hyb.base.spkBundles = e :: mst.hyb.base.spkBundles) := by
    unfold authM5Step
    intro x hx
    dsimp only at hx
    cases hW : (checkAuth && mst.hyb.base.hasWonAuth)
    · rw [hW] at hx; simp only [Bool.false_eq_true, ↓reduceIte] at hx
      cases q with
      | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
        dsimp only at hx
        split at hx
        · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨List.Subset.refl _, Or.inl rfl⟩
        · exact authM5SendStep_mono_sessions_spk stage S P _ _ _ _ _ mst x hx
      | recvOPK k j o msg =>
        dsimp only at hx
        repeat (split at hx; · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨List.Subset.refl _, Or.inl rfl⟩)
        cases h1 : mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) <;> rw [h1] at hx
        · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨List.Subset.refl _, Or.inl rfl⟩
        cases h2 : mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) <;> rw [h2] at hx
        · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨List.Subset.refl _, Or.inl rfl⟩
        cases h3 : mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) <;> rw [h3] at hx
        · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨List.Subset.refl _, Or.inl rfl⟩
        dsimp only at hx
        repeat (split at hx; · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨List.Subset.refl _, Or.inl rfl⟩)
        cases h4 : P.kemDecaps _ _ <;> rw [h4] at hx
        · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨List.Subset.refl _, Or.inl rfl⟩
        simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨⟨res?, _, _, _, _⟩, _, rfl⟩
        unfold finishAuthM5RecvOPK; dsimp only
        cases res? with
        | none => exact ⟨List.Subset.refl _, Or.inl rfl⟩
        | some _ => cases findHonestPrincipal P mst.hyb.base.principals msg.hdr.ikAPk with
          | none => exact ⟨List.Subset.refl _, Or.inl rfl⟩
          | some _ => dsimp only; split <;> exact ⟨List.Subset.refl _, Or.inl rfl⟩
      | recvNoOPK k j l msg =>
        dsimp only at hx
        repeat (split at hx; · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨List.Subset.refl _, Or.inl rfl⟩)
        cases h1 : mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) <;> rw [h1] at hx
        · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨List.Subset.refl _, Or.inl rfl⟩
        cases h2 : mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) <;> rw [h2] at hx
        · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨List.Subset.refl _, Or.inl rfl⟩
        dsimp only at hx
        split at hx; · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨List.Subset.refl _, Or.inl rfl⟩
        cases h4 : P.kemDecaps _ _ <;> rw [h4] at hx
        · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨List.Subset.refl _, Or.inl rfl⟩
        simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨⟨res?, _, _, _, _⟩, _, rfl⟩
        unfold finishAuthM5RecvNoOPK; dsimp only
        cases res? with
        | none => exact ⟨List.Subset.refl _, Or.inl rfl⟩
        | some _ => cases findHonestPrincipal P mst.hyb.base.principals msg.hdr.ikAPk with
          | none => exact ⟨List.Subset.refl _, Or.inl rfl⟩
          | some _ => dsimp only; split <;> exact ⟨List.Subset.refl _, Or.inl rfl⟩
      | initPrin u =>
        simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨⟨_, st'⟩, hq, rfl⟩
        unfold pqxdhAuthImpl1KeyG at hq; rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
        by_cases hA : (mst.hyb.base.principals.any (fun (idx, _) => idx == u.val)) = true
        · simp only [hA, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq; rw [(Prod.mk.inj hq).2]; exact ⟨List.Subset.refl _, Or.inl rfl⟩
        · simp only [Bool.eq_false_iff.mpr hA, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
              monadLift_self, StateT.run_set, StateT.run_pure, pure_bind, MonadAttach.mem_support_bind, support_pure,
              Set.mem_singleton_iff] at hq
          rcases hq with ⟨_, _, hEq⟩; rw [(Prod.mk.inj hEq).2]; exact ⟨List.Subset.refl _, Or.inl rfl⟩
      | genOPK u j o =>
        simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨⟨_, st'⟩, hq, rfl⟩
        unfold pqxdhAuthImpl1KeyG at hq; rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
        by_cases hA : (mst.hyb.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))) = true
        · simp only [hA, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq; rw [(Prod.mk.inj hq).2]; exact ⟨List.Subset.refl _, Or.inl rfl⟩
        · simp only [Bool.eq_false_iff.mpr hA, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
              monadLift_self, StateT.run_set, StateT.run_pure, pure_bind, MonadAttach.mem_support_bind, support_pure,
              Set.mem_singleton_iff] at hq
          rcases hq with ⟨_, _, hEq⟩; rw [(Prod.mk.inj hEq).2]; exact ⟨List.Subset.refl _, Or.inl rfl⟩
      | corruptIK u =>
        simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨⟨_, st'⟩, hq, rfl⟩
        unfold pqxdhAuthImpl1KeyG at hq; rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
        cases hF : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
        | none => simp only [hF, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq; rw [(Prod.mk.inj hq).2]; exact ⟨List.Subset.refl _, Or.inl rfl⟩
        | some _ => simp only [hF, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hq; rw [(Prod.mk.inj hq).2]; exact ⟨List.Subset.refl _, Or.inl rfl⟩
      | genSPK u j =>
        simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨⟨_, st'⟩, hq, rfl⟩
        unfold pqxdhAuthImpl1KeyG at hq; rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
        by_cases hA : (mst.hyb.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))) = true
        · simp only [hA, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq; rw [(Prod.mk.inj hq).2]; exact ⟨List.Subset.refl _, Or.inl rfl⟩
        · simp only [Bool.eq_false_iff.mpr hA, Bool.false_eq_true, ↓reduceIte] at hq
          cases hF : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
          | none => simp only [hF, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq; rw [(Prod.mk.inj hq).2]; exact ⟨List.Subset.refl _, Or.inl rfl⟩
          | some _ =>
            simp only [hF, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
              StateT.run_pure, pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hq
            rcases hq with ⟨_, _, _, _, _, _, _, _, hEq⟩
            rw [(Prod.mk.inj hEq).2]; exact ⟨List.Subset.refl _, Or.inr ⟨_, rfl⟩⟩
      | registerKey sk =>
        simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨⟨_, st'⟩, hq, rfl⟩
        unfold pqxdhAuthImpl1KeyG at hq; rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
        cases hR : registerAdvKey P mst.hyb.base.advKeys sk with
        | none => simp only [hR, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq; rw [(Prod.mk.inj hq).2]; exact ⟨List.Subset.refl _, Or.inl rfl⟩
        | some _ => simp only [hR, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hq; rw [(Prod.mk.inj hq).2]; exact ⟨List.Subset.refl _, Or.inl rfl⟩
      | roQuery _ | roRootQuery _ _ =>
        simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨⟨_, st'⟩, hq, rfl⟩
        unfold pqxdhAuthImpl1KeyG at hq
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
          StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, pure_bind,
          MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hq
        rcases hq with ⟨_, _, hEq⟩; rw [(Prod.mk.inj hEq).2]; exact ⟨List.Subset.refl _, Or.inl rfl⟩
      | revealDhSecrets =>
        simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨⟨_, st'⟩, hq, rfl⟩
        unfold pqxdhAuthImpl1KeyG at hq
        simp only [↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
          support_pure, Set.mem_singleton_iff] at hq
        rw [(Prod.mk.inj hq).2]; exact ⟨List.Subset.refl _, Or.inl rfl⟩
    · rw [hW] at hx; simp only [↓reduceIte, support_pure, Set.mem_singleton_iff] at hx
      subst hx; exact ⟨List.Subset.refl _, Or.inl rfl⟩
  intro x hx
  obtain ⟨hS, hB⟩ := hSub x hx
  rw [Bool.or_eq_true] at hAb ⊢
  rcases hAb with hBad | hCol
  · exact Or.inl (hasBadSigAuth_mono_subset hS hBad)
  · exact Or.inr (hasKemPkCollisionAuth_mono_cons hB hCol)

theorem authM5Step_forcedNone_clean_and_eq (stage : AuthM5Stage)
    (hFn : stage.forcedNone = true) (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (q : AuthQuery S) (mst : AuthM5State S)
    (hInv : AuthCleanSessionInvM5 P S mst)
    (hBad : hasBadSigAuth mst.hyb = false)
    (hCol : hasKemPkCollisionAuth mst.hyb = false) :
    authM5Step stage true S P q mst = authM5Step stage false S P q mst ∧
    ∀ x ∈ support (authM5Step stage false S P q mst), AuthCleanSessionInvM5 P S x.2 := by
  have hWon0 : mst.hyb.base.hasWonAuth = false := hInv.no_false_win hBad hCol
  have hUnchInv : AuthCleanSessionInvM5 P S mst := hInv
  have hBaseUnch : ∀ (st' : AuthState S), st'.spkBundles = mst.hyb.base.spkBundles →
      st'.principals = mst.hyb.base.principals → st'.sessions = mst.hyb.base.sessions →
      st'.hasWonAuth = mst.hyb.base.hasWonAuth → st'.seenKyberBaseKeys = mst.hyb.base.seenKyberBaseKeys →
      st'.sentOPKEvents = mst.hyb.base.sentOPKEvents → st'.sentNoOPKEvents = mst.hyb.base.sentNoOPKEvents →
      AuthCleanSessionInvM5 P S { mst with hyb := { mst.hyb with base := st' } } :=
    fun st' h1 h2 h3 h4 h5 h6 h7 => authCleanInv_of_base_eq hInv rfl st' _ _ h1 h2 h3 h4 (by rw [h5]) (by rw [h6]) (by rw [h7])
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
    unfold authM5Step; simp only [hWon0, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    split
    · intro x hx; simp at hx; subst hx; exact hInv
    · exact authM5SendStep_preserves_cleanInv stage S P hP _ _ _ _ _ mst hInv
  | recvOPK k j o msg =>
    unfold authM5Step; simp only [hWon0, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hG1 : (!(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
        msg.hdr.opkId? == some (UInt32.ofNat o.val) && msg.hdr.ikAPk.length == 32 &&
        msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)) = true
    · simp only [hG1, ↓reduceIte]; exact ⟨trivial, fun x hx => by simp at hx; subst hx; exact hInv⟩
    simp only [hG1, Bool.false_eq_true, ↓reduceIte]
    have hG1T : (msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
        msg.hdr.opkId? == some (UInt32.ofNat o.val) && msg.hdr.ikAPk.length == 32 &&
        msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32) = true := by simpa using Bool.eq_false_iff.mpr hG1
    simp only [Bool.and_eq_true, beq_iff_eq] at hG1T
    by_cases hG2 : mst.hyb.base.usedRecvOPK.contains (k.val, j.val, o.val) = true
    · simp only [hG2, ↓reduceIte]; exact ⟨trivial, fun x hx => by simp at hx; subst hx; exact hInv⟩
    simp only [hG2, Bool.false_eq_true, ↓reduceIte]
    by_cases hG3 : (!koskSenderOk P mst.hyb.base.principals mst.hyb.base.advKeys msg.hdr.ikAPk) = true
    · simp only [hG3, ↓reduceIte]; exact ⟨trivial, fun x hx => by simp at hx; subst hx; exact hInv⟩
    simp only [hG3, Bool.false_eq_true, ↓reduceIte]
    cases hPk : mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
    | none => exact ⟨rfl, fun x hx => by simp at hx; subst hx; exact hInv⟩
    | some pk =>
      rcases pk with ⟨kIdx, kEntry⟩
      have hkMem : (k.val, kEntry) ∈ mst.hyb.base.principals :=
        (beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hPk).1) ▸ List.mem_of_find?_eq_some hPk
      cases hPb : mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => exact ⟨rfl, fun x hx => by simp at hx; subst hx; exact hInv⟩
      | some pb =>
        rcases pb with ⟨kjIdx, bEntry⟩
        have hbMem : ((k.val, j.val), bEntry) ∈ mst.hyb.base.spkBundles :=
          (beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hPb).1) ▸ List.mem_of_find?_eq_some hPb
        cases hPo : mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
        | none => exact ⟨rfl, fun x hx => by simp at hx; subst hx; exact hInv⟩
        | some po =>
          rcases po with ⟨_, oEntry⟩; dsimp only
          by_cases hCons : oEntry.consumed = true
          · simp only [hCons, ↓reduceIte]; exact ⟨trivial, fun x hx => by simp at hx; subst hx; exact hInv⟩
          simp only [hCons, Bool.false_eq_true, ↓reduceIte]
          by_cases hRep : (!(checkAndMarkKyberBaseKeySeen mst.hyb.base.seenKyberBaseKeys k.val
              msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
              !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk) = true
          · simp only [hRep, ↓reduceIte]; exact ⟨trivial, fun x hx => by simp at hx; subst hx; exact hInv⟩
          simp only [hRep, Bool.false_eq_true, ↓reduceIte]
          have hNotSeen : (k.val, msg.hdr.pqspkId, msg.hdr.spkId, msg.hdr.ekAPk) ∉ mst.hyb.base.seenKyberBaseKeys :=
            fun hMemSeen => hRep (by simp [checkAndMarkKyberBaseKeySeen, hMemSeen])
          have hCanonEk : P.isCanonical msg.hdr.ekAPk = true := by
            cases hC : P.isCanonical msg.hdr.ekAPk
            · exact False.elim (hRep (by simp [hC]))
            · rfl
          cases hDec : P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
          | none => exact ⟨rfl, fun x hx => by simp at hx; subst hx; exact hInv⟩
          | some ss =>
            dsimp only; rw [show (checkAndMarkKyberBaseKeySeen mst.hyb.base.seenKyberBaseKeys k.val
              msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).2 =
              (k.val, msg.hdr.pqspkId, msg.hdr.spkId, msg.hdr.ekAPk) :: mst.hyb.base.seenKyberBaseKeys by
              simp [checkAndMarkKyberBaseKeySeen, hNotSeen]]
            have hMain := authM5RecvOPK_preserves_cleanInv stage hFn false S P hP k j o msg mst hInv
              kEntry bEntry oEntry hkMem hbMem hG1T.1.1.1.1.1 hG1T.1.1.1.1.2 hNotSeen hCanonEk
              { mst.hyb with recvKemRecs :=
                  (_root_.SignalPqxdh.Security.RecvKemRecord.mk k.val j.val bEntry.pqspkPk bEntry.pqspkSk msg.hdr.kemCt ss) :: mst.hyb.recvKemRecs }
              rfl rfl (buildSecrets (P.x25519 bEntry.spkSk msg.hdr.ikAPk)
                (P.x25519 kEntry.secIKA0 msg.hdr.ekAPk) (P.x25519 bEntry.spkSk msg.hdr.ekAPk)
                (some (P.x25519 oEntry.opkSk msg.hdr.ekAPk)) ss)
            exact ⟨bind_congr_of_support _ _ _ (fun r hr => congrArg pure ((hMain r hr).2 hBad hCol hWon0)),
              fun x hx => by simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
                             rcases hx with ⟨r, hr, rfl⟩; exact (hMain r hr).1⟩
  | recvNoOPK k j l msg =>
    unfold authM5Step; simp only [hWon0, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hG1 : (!(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
        msg.hdr.opkId? == none && msg.hdr.ikAPk.length == 32 &&
        msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)) = true
    · simp only [hG1, ↓reduceIte]; exact ⟨trivial, fun x hx => by simp at hx; subst hx; exact hInv⟩
    simp only [hG1, Bool.false_eq_true, ↓reduceIte]
    have hG1T : (msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
        msg.hdr.opkId? == none && msg.hdr.ikAPk.length == 32 &&
        msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32) = true := by simpa using Bool.eq_false_iff.mpr hG1
    simp only [Bool.and_eq_true, beq_iff_eq] at hG1T
    by_cases hG2 : mst.hyb.base.usedRecvNoOPK.contains (k.val, j.val, l.val) = true
    · simp only [hG2, ↓reduceIte]; exact ⟨trivial, fun x hx => by simp at hx; subst hx; exact hInv⟩
    simp only [hG2, Bool.false_eq_true, ↓reduceIte]
    by_cases hG3 : (!koskSenderOk P mst.hyb.base.principals mst.hyb.base.advKeys msg.hdr.ikAPk) = true
    · simp only [hG3, ↓reduceIte]; exact ⟨trivial, fun x hx => by simp at hx; subst hx; exact hInv⟩
    simp only [hG3, Bool.false_eq_true, ↓reduceIte]
    cases hPk : mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
    | none => exact ⟨rfl, fun x hx => by simp at hx; subst hx; exact hInv⟩
    | some pk =>
      rcases pk with ⟨kIdx, kEntry⟩
      have hkMem : (k.val, kEntry) ∈ mst.hyb.base.principals :=
        (beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hPk).1) ▸ List.mem_of_find?_eq_some hPk
      cases hPb : mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => exact ⟨rfl, fun x hx => by simp at hx; subst hx; exact hInv⟩
      | some pb =>
        rcases pb with ⟨kjIdx, bEntry⟩
        have hbMem : ((k.val, j.val), bEntry) ∈ mst.hyb.base.spkBundles :=
          (beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hPb).1) ▸ List.mem_of_find?_eq_some hPb
        dsimp only
        by_cases hRep : (!(checkAndMarkKyberBaseKeySeen mst.hyb.base.seenKyberBaseKeys k.val
            msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
            !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk) = true
        · simp only [hRep, ↓reduceIte]; exact ⟨trivial, fun x hx => by simp at hx; subst hx; exact hInv⟩
        simp only [hRep, Bool.false_eq_true, ↓reduceIte]
        have hNotSeen : (k.val, msg.hdr.pqspkId, msg.hdr.spkId, msg.hdr.ekAPk) ∉ mst.hyb.base.seenKyberBaseKeys :=
          fun hMemSeen => hRep (by simp [checkAndMarkKyberBaseKeySeen, hMemSeen])
        have hCanonEk : P.isCanonical msg.hdr.ekAPk = true := by
          cases hC : P.isCanonical msg.hdr.ekAPk
          · exact False.elim (hRep (by simp [hC]))
          · rfl
        cases hDec : P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
        | none => exact ⟨rfl, fun x hx => by simp at hx; subst hx; exact hInv⟩
        | some ss =>
          dsimp only; rw [show (checkAndMarkKyberBaseKeySeen mst.hyb.base.seenKyberBaseKeys k.val
            msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).2 =
            (k.val, msg.hdr.pqspkId, msg.hdr.spkId, msg.hdr.ekAPk) :: mst.hyb.base.seenKyberBaseKeys by
            simp [checkAndMarkKyberBaseKeySeen, hNotSeen]]
          have hMain := authM5RecvNoOPK_preserves_cleanInv stage hFn false S P hP k j l msg mst hInv
            kEntry bEntry hkMem hbMem hG1T.1.1.1.1.1 hG1T.1.1.1.1.2 hNotSeen hCanonEk
            { mst.hyb with recvKemRecs :=
                (_root_.SignalPqxdh.Security.RecvKemRecord.mk k.val j.val bEntry.pqspkPk bEntry.pqspkSk msg.hdr.kemCt ss) :: mst.hyb.recvKemRecs }
            rfl rfl (buildSecrets (P.x25519 bEntry.spkSk msg.hdr.ikAPk)
              (P.x25519 kEntry.secIKA0 msg.hdr.ekAPk) (P.x25519 bEntry.spkSk msg.hdr.ekAPk) none ss)
          exact ⟨bind_congr_of_support _ _ _ (fun r hr => congrArg pure ((hMain r hr).2 hBad hCol hWon0)),
            fun x hx => by simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
                           rcases hx with ⟨r, hr, rfl⟩; exact (hMain r hr).1⟩
  | initPrin u =>
    unfold authM5Step; simp only [hWon0, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by unfold pqxdhAuthImpl1KeyG; rfl, fun x hx => ?_⟩
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨_, st'⟩, hq, rfl⟩
    unfold pqxdhAuthImpl1KeyG at hq; rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
    by_cases hA : (mst.hyb.base.principals.any (fun (idx, _) => idx == u.val)) = true
    · simp only [hA, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq; rw [(Prod.mk.inj hq).2]; exact hInv
    · simp only [Bool.eq_false_iff.mpr hA, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, pure_bind, MonadAttach.mem_support_bind, support_pure,
        Set.mem_singleton_iff] at hq
      rcases hq with ⟨_, _, hEq⟩; rw [(Prod.mk.inj hEq).2]
      have hNotMem : u.val ∉ mst.hyb.base.principals.map Prod.fst := fun hm => by
        rcases List.mem_map.mp hm with ⟨⟨k0, e0⟩, hm0, hEq0⟩
        exact hA (List.any_eq_true.mpr ⟨(k0, e0), hm0, beq_iff_eq.mpr hEq0⟩)
      exact ⟨hInv.bundles_canon, hInv.bundles_nodup, List.nodup_cons.mpr ⟨hNotMem, hInv.principals_nodup⟩,
        fun s hs => (hInv.sessions_inv s hs).mono (List.Subset.refl _) (List.Subset.refl _) (List.Subset.refl _)
          (List.Subset.refl _) (List.Subset.refl _) (fun _ pE hm hc => ⟨pE, List.mem_cons_of_mem _ hm, hc⟩),
        hInv.no_false_win⟩
  | corruptIK u =>
    unfold authM5Step; simp only [hWon0, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by unfold pqxdhAuthImpl1KeyG; rfl, fun x hx => ?_⟩
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨_, st'⟩, hq, rfl⟩
    unfold pqxdhAuthImpl1KeyG at hq; rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
    cases hF : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => simp only [hF, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq; rw [(Prod.mk.inj hq).2]; exact hInv
    | some _ =>
      simp only [hF, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hq
      rw [(Prod.mk.inj hq).2]
      have hFstEq : (mst.hyb.base.principals.map (fun (idx, e) =>
          if idx == u.val then (idx, { e with corrupted := true }) else (idx, e))).map Prod.fst =
          mst.hyb.base.principals.map Prod.fst := by
        rw [List.map_map]; exact List.map_congr_left fun ⟨idx, e⟩ _ => by dsimp only [Function.comp_def]; split_ifs <;> rfl
      exact ⟨hInv.bundles_canon, hInv.bundles_nodup, by rw [hFstEq]; exact hInv.principals_nodup,
        fun s hs => (hInv.sessions_inv s hs).mono (List.Subset.refl _) (List.Subset.refl _) (List.Subset.refl _)
          (List.Subset.refl _) (List.Subset.refl _) (fun k0 pE hm hc =>
            ⟨if k0 == u.val then { pE with corrupted := true } else pE,
             List.mem_map.mpr ⟨(k0, pE), hm, by dsimp only; split_ifs <;> rfl⟩, by split_ifs <;> simp [hc]⟩),
        hInv.no_false_win⟩
  | genSPK u j =>
    unfold authM5Step; simp only [hWon0, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by unfold pqxdhAuthImpl1KeyG; rfl, fun x hx => ?_⟩
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨_, st'⟩, hq, rfl⟩
    unfold pqxdhAuthImpl1KeyG at hq; rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
    by_cases hA : (mst.hyb.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))) = true
    · simp only [hA, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq; rw [(Prod.mk.inj hq).2]; exact hInv
    · simp only [Bool.eq_false_iff.mpr hA, Bool.false_eq_true, ↓reduceIte] at hq
      cases hF : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp only [hF, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq; rw [(Prod.mk.inj hq).2]; exact hInv
      | some _ =>
        simp only [hF, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
          pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hq
        rcases hq with ⟨_, ⟨spkSk, _, rfl⟩, _, _, _, _, _, _, hEq⟩; rw [(Prod.mk.inj hEq).2]
        have hNotMem : (u.val, j.val) ∉ mst.hyb.base.spkBundles.map Prod.fst := fun hm => by
          rcases List.mem_map.mp hm with ⟨⟨k0, b0⟩, hm0, hEq0⟩
          exact hA (List.any_eq_true.mpr ⟨(k0, b0), hm0, beq_iff_eq.mpr hEq0⟩)
        exact ⟨fun kj b hm => (List.mem_cons.mp hm).elim (fun h => by cases h; exact hP.toWellFormedPrimitivesδ.canon_base spkSk)
            (hInv.bundles_canon kj b),
          List.nodup_cons.mpr ⟨hNotMem, hInv.bundles_nodup⟩, hInv.principals_nodup,
          fun s hs => (hInv.sessions_inv s hs).mono (List.subset_cons_self _ _) (List.Subset.refl _) (List.Subset.refl _)
            (List.Subset.refl _) (List.Subset.refl _) (fun _ pE hm hc => ⟨pE, hm, hc⟩),
          fun _ _ => hWon0⟩
  | genOPK u j o =>
    unfold authM5Step; simp only [hWon0, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by unfold pqxdhAuthImpl1KeyG; rfl, fun x hx => ?_⟩
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨_, st'⟩, hq, rfl⟩
    unfold pqxdhAuthImpl1KeyG at hq; rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
    by_cases hA : (mst.hyb.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))) = true
    · simp only [hA, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq; rw [(Prod.mk.inj hq).2]; exact hInv
    · simp only [Bool.eq_false_iff.mpr hA, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
        StateT.run_pure, pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hq
      rcases hq with ⟨_, _, hEq⟩; rw [(Prod.mk.inj hEq).2]; exact hBaseUnch _ rfl rfl rfl rfl rfl rfl rfl
  | registerKey sk =>
    unfold authM5Step; simp only [hWon0, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by unfold pqxdhAuthImpl1KeyG; rfl, fun x hx => ?_⟩
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨_, st'⟩, hq, rfl⟩
    unfold pqxdhAuthImpl1KeyG at hq; rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
    cases hR : registerAdvKey P mst.hyb.base.advKeys sk with
    | none => simp only [hR, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq; rw [(Prod.mk.inj hq).2]; exact hInv
    | some _ => simp only [hR, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hq; rw [(Prod.mk.inj hq).2]; exact hBaseUnch _ rfl rfl rfl rfl rfl rfl rfl
  | roQuery _ | roRootQuery _ _ =>
    unfold authM5Step; simp only [hWon0, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by unfold pqxdhAuthImpl1KeyG; rfl, fun x hx => ?_⟩
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨_, st'⟩, hq, rfl⟩
    unfold pqxdhAuthImpl1KeyG at hq
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, pure_bind,
      MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hq
    rcases hq with ⟨_, _, hEq⟩; rw [(Prod.mk.inj hEq).2]; exact hBaseUnch _ rfl rfl rfl rfl rfl rfl rfl
  | revealDhSecrets =>
    unfold authM5Step; simp only [hWon0, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by unfold pqxdhAuthImpl1KeyG; rfl, fun x hx => ?_⟩
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨_, st'⟩, hq, rfl⟩
    unfold pqxdhAuthImpl1KeyG at hq
    simp only [↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
      support_pure, Set.mem_singleton_iff] at hq
    rw [(Prod.mk.inj hq).2]; exact hInv

private theorem evalDist_simulateQ_forcedNone_abort_eq_coin (stage : AuthM5Stage)
    (checkAuth : Bool) (S : Setup) (P : Primitives) (secb : Bool)
    (oa : OracleComp (unifSpec + authSpec S) Bool) :
    let full := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5State S) ProbComp) +
      pqxdhAuthM5Impl1Key stage checkAuth S P
    ∀ mst, (hasBadSigAuth mst.hyb || hasKemPkCollisionAuth mst.hyb) = true →
      𝒟[(simulateQ full oa).run mst >>= fun x => finalizeAuthM5 S P checkAuth secb x.1 x.2] =
        𝒟[$ᵗ Bool] := by
  intro full
  induction oa using OracleComp.inductionOn with
  | pure b' =>
    intro mst hAb
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    unfold finalizeAuthM5
    rw [Bool.or_eq_true] at hAb
    rcases hAb with hBad | hCol
    · simp [hBad]
    · simp [hCol]
  | query_bind q mx ih =>
    intro mst hAb
    rcases q with uq | gq
    · simp only [full, simulateQ_bind, StateT.run_bind, bind_assoc]
      simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
        OracleQuery.cont_mk, OracleQuery.input_mk, id_map, QueryImpl.liftTarget_apply,
        StateT.run_monadLift, monadLift_self, QueryImpl.ofLift_apply, bind_assoc, pure_bind]
      calc 𝒟[liftM (OracleSpec.query (spec := unifSpec) uq) >>= fun u =>
            (simulateQ full (mx u)).run mst >>= fun x => finalizeAuthM5 S P checkAuth secb x.1 x.2]
          = 𝒟[liftM (OracleSpec.query (spec := unifSpec) uq) >>= fun _ => ($ᵗ Bool)] := by
            apply OracleComp.evalDist_bind_congr_of_support; intro u _; exact ih u mst hAb
        _ = 𝒟[$ᵗ Bool] := OracleComp.evalDist_bind_const _ _
    · simp only [full, simulateQ_bind, StateT.run_bind, bind_assoc]
      simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
        OracleQuery.cont_mk, OracleQuery.input_mk, id_map]
      have hRun : (pqxdhAuthM5Impl1Key stage checkAuth S P gq).run mst =
          authM5Step stage checkAuth S P gq mst := rfl
      rw [hRun]
      calc 𝒟[authM5Step stage checkAuth S P gq mst >>= fun x =>
            (simulateQ full (mx x.1)).run x.2 >>= fun y => finalizeAuthM5 S P checkAuth secb y.1 y.2]
          = 𝒟[authM5Step stage checkAuth S P gq mst >>= fun _ => ($ᵗ Bool)] := by
            apply OracleComp.evalDist_bind_congr_of_support; intro x hx
            exact ih x.1 x.2 (authM5Step_forcedNone_mono_abort stage checkAuth S P gq mst hAb x hx)
        _ = 𝒟[$ᵗ Bool] := OracleComp.evalDist_bind_const _ _

/-- At any M5 stage with `stage.forcedNone = true` (`.g4_fn` or `.g5`), `checkAuth = true` and
    `checkAuth = false` have identical output distributions. -/
theorem evalDist_authM5ExpWith_forcedNone_checkAuth (stage : AuthM5Stage)
    (hFn : stage.forcedNone = true) (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (A : AuthAdversary S) :
    𝒟[authM5ExpWith stage true S P A] = 𝒟[authM5ExpWith stage false S P A] := by
  unfold authM5ExpWith
  apply OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool)
  intro secb _
  let fullT := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5State S) ProbComp) +
    pqxdhAuthM5Impl1Key stage true S P
  let fullF := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5State S) ProbComp) +
    pqxdhAuthM5Impl1Key stage false S P
  have hMain : ∀ (oa : OracleComp (unifSpec + authSpec S) Bool) (mst : AuthM5State S),
      AuthCleanSessionInvM5 P S mst →
      𝒟[(simulateQ fullT oa).run mst >>= fun x => finalizeAuthM5 S P true secb x.1 x.2] =
        𝒟[(simulateQ fullF oa).run mst >>= fun x => finalizeAuthM5 S P false secb x.1 x.2] := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure b' =>
      intro mst hInv
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      unfold finalizeAuthM5
      by_cases hAb : (hasBadSigAuth mst.hyb || hasKemPkCollisionAuth mst.hyb) = true
      · rw [Bool.or_eq_true] at hAb
        rcases hAb with hBad | hCol
        · simp [hBad]
        · simp [hCol]
      · rw [Bool.not_eq_true, Bool.or_eq_false_iff] at hAb
        have hWon := hInv.no_false_win hAb.1 hAb.2
        simp [hWon]
    | query_bind q mx ih =>
      intro mst hInv
      by_cases hAb : (hasBadSigAuth mst.hyb || hasKemPkCollisionAuth mst.hyb) = true
      · rw [evalDist_simulateQ_forcedNone_abort_eq_coin stage true S P secb _ mst hAb,
          evalDist_simulateQ_forcedNone_abort_eq_coin stage false S P secb _ mst hAb]
      · rw [Bool.not_eq_true, Bool.or_eq_false_iff] at hAb
        rcases q with uq | gq
        · simp only [fullT, fullF, simulateQ_bind, StateT.run_bind, bind_assoc]
          simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
            OracleQuery.cont_mk, OracleQuery.input_mk, id_map, QueryImpl.liftTarget_apply,
            StateT.run_monadLift, monadLift_self, QueryImpl.ofLift_apply, bind_assoc, pure_bind]
          apply OracleComp.evalDist_bind_congr_of_support; intro u _; exact ih u mst hInv
        · obtain ⟨hStepEq, hStepInv⟩ :=
            authM5Step_forcedNone_clean_and_eq stage hFn S P hP gq mst hInv hAb.1 hAb.2
          simp only [fullT, fullF, simulateQ_bind, StateT.run_bind, bind_assoc]
          simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
            OracleQuery.cont_mk, OracleQuery.input_mk, id_map]
          have hRunT : (pqxdhAuthM5Impl1Key stage true S P gq).run mst =
              authM5Step stage true S P gq mst := rfl
          have hRunF : (pqxdhAuthM5Impl1Key stage false S P gq).run mst =
              authM5Step stage false S P gq mst := rfl
          rw [hRunT, hRunF, hStepEq]
          apply OracleComp.evalDist_bind_congr_of_support; intro x hx
          exact ih x.1 x.2 (hStepInv x hx)
  exact hMain A.run (AuthM5State.empty S secb) (authCleanSessionInvM5_empty P S secb)

/-- In M5 stage `.g5`, the adversary has zero `Auth` advantage. -/
theorem authM5Adv_g5_eq_zero (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (A : AuthAdversary S) :
    authM5Adv .g5 S P A = 0 := by
  unfold authM5Adv authM5Exp
  rw [evalDist_authM5ExpWith_forcedNone_checkAuth .g5 rfl S P hP A]
  exact authM5Adv_g5_noAuth_eq_zero S P A

/-! ## Part 2: `G4_fn → G5` (`AeadIndCpa`) reduction and hop bound -/

/-- State for the M5 `G4_fn → G5` IND-CPA hybrid sequence (counts all `send*` queries). -/
structure AuthM5CpaState (S : Setup) where
  mst       : AuthM5State S
  sendCount : Nat := 0

@[expose] def AuthM5CpaState.empty (S : Setup) (secb : Bool) : AuthM5CpaState S :=
  { mst := AuthM5State.empty S secb, sendCount := 0 }

/-- Erases `hasWonAuth`, auth event logs, `msgPlain`, and `deriveMessageKeys` on ideal sessions,
    and normalizes `advKeys` `pow8` caches. -/
@[expose] def eraseCpaStateM5 {S : Setup} (P : Primitives) (mst : AuthM5State S) : AuthM5State S :=
  let c := cacheAuthAdvKeysM5 P mst
  { c with
    hyb := { c.hyb with
      base := { c.hyb.base with
        hasWonAuth       := false
        sentOPKEvents    := []
        sentNoOPKEvents  := []
        recvdOPKEvents   := []
        recvdNoOPKEvents := [] }
      idealSessions := c.hyb.idealSessions.map (fun s =>
        { s with msgPlain := [], deriveMessageKeys := default }) } }

private theorem advKeys_map_eq_self_cpa (P : Primitives) (advKeys : List (Bytes × Bytes))
    (hAdv : ValidAdvKeysPow8 P advKeys) :
    advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) = advKeys := by
  induction advKeys with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨p8, pk⟩
    have hHead : p8 = P.pow8 pk := hAdv (p8, pk) List.mem_cons_self
    simp only [List.map_cons, hHead, ih (fun x hx => hAdv x (List.mem_cons_of_mem _ hx))]

private theorem cacheAuthAdvKeysM5_eq_self_cpa {S : Setup} (P : Primitives) (mst : AuthM5State S)
    (hAdv : ValidAdvKeysPow8 P mst.hyb.base.advKeys) :
    cacheAuthAdvKeysM5 P mst = mst := by
  unfold cacheAuthAdvKeysM5
  rw [advKeys_map_eq_self_cpa P mst.hyb.base.advKeys hAdv]

private theorem eraseCpaStateM5_idem {S : Setup} (P : Primitives) (mst : AuthM5State S) :
    eraseCpaStateM5 P (eraseCpaStateM5 P mst) = eraseCpaStateM5 P mst := by
  unfold eraseCpaStateM5
  have hAdv' : ValidAdvKeysPow8 P (cacheAuthAdvKeysM5 P mst).hyb.base.advKeys :=
    validAdvKeysPow8_cacheAuthAdvKeysM5 P mst
  have hMap := advKeys_map_eq_self_cpa P _ hAdv'
  dsimp only [cacheAuthAdvKeysM5] at hMap ⊢
  simp only [List.map_map, Function.comp_def, hMap]

private theorem finalizeAuthM5_false_eraseCpa {S : Setup} (P : Primitives) (secb b' : Bool)
    (mst : AuthM5State S) :
    finalizeAuthM5 S P false secb b' (eraseCpaStateM5 P mst) =
      finalizeAuthM5 S P false secb b' mst := rfl

/-- `PrimBaseSpec` version of `evalAuthM5RecvSchedule` for `stage.forcedNone = true` (`.g4_fn`/`.g5`). -/
@[expose] def evalAuthM5RecvScheduleForcedNonePrim {S : Setup}
    (mst : AuthM5State S) (p : PreparedAuthM5Recv S) :
    OracleComp PrimBaseSpec (AuthM5RecvScheduleRes S) :=
  let st := mst.hyb.base
  match p.matchedSess? with
  | some s =>
    if p.sameEph then
      primQ (.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg) >>= fun sp? =>
        match sp? with
        | none => pure (none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache)
        | some (_, spqrSalt?) =>
          if sameSaltKey spqrSalt? s.spqrSalt? && p.ad == s.ad && p.msg.aeadCt == s.aeadCt then
            pure (some (s.drKey, s.rk1, s.ck1_1, s.msgPlain),
              st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache)
          else
            pure (none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache)
    else
      embedUnif (evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet) >>= fun rIrc =>
        pure (none, st.roCache, st.rootRoCache, rIrc.2, mst.mkSaltCache)
  | none =>
    embedUnif (AuthSubHops1to3.evalHkdfRoPure st.roCache p.secrets) >>= fun rDr =>
      embedUnif (AuthSubHops1to3.evalRootKdfRoPure st.rootRoCache rDr.1.rootKey p.dhRatchet) >>= fun rRk =>
        if p.isUncorruptedHonestSender then
          pure (none, rDr.2, rRk.2, mst.idealRootCache, mst.mkSaltCache)
        else
          primQ (.chainKdfSeed rRk.1.2) >>= fun mkSeed =>
            primQ (.chainKdfNext rRk.1.2) >>= fun ck1_1 =>
              finishRecvScheduleG3_7TailPrim rDr.1 rRk.1.1 mkSeed ck1_1 p.ad p.msg.pqRatchetMsg
                p.msg.aeadCt rDr.2 rRk.2 mst.idealRootCache mst.mkSaltCache

theorem primBounded_evalAuthM5RecvScheduleForcedNonePrim {S : Setup}
    (mst : AuthM5State S) (p : PreparedAuthM5Recv S) :
    PrimBounded (evalAuthM5RecvScheduleForcedNonePrim mst p) 5 := by
  unfold evalAuthM5RecvScheduleForcedNonePrim; dsimp only
  cases p.matchedSess? with
  | some s =>
    cases p.sameEph
    · exact primBounded_bind_le 0 (primBounded_embedUnif _ 0) (fun _ => primBounded_pure') (by omega)
    · refine primBounded_bind_le 0 (primBounded_primQ _) (fun sp => ?_) (by omega)
      cases sp with
      | none => exact primBounded_pure'
      | some sp =>
        dsimp only
        cases (sameSaltKey sp.2 s.spqrSalt? && p.ad == s.ad && p.msg.aeadCt == s.aeadCt) <;>
          exact primBounded_pure'
  | none =>
    refine primBounded_bind_le 5 (primBounded_embedUnif _ 0) (fun _ => ?_) (by omega)
    refine primBounded_bind_le 5 (primBounded_embedUnif _ 0) (fun _ => ?_) (by omega)
    cases p.isUncorruptedHonestSender
    · refine primBounded_bind_le 4 (primBounded_primQ _) (fun _ => ?_) (by omega)
      refine primBounded_bind_le 3 (primBounded_primQ _) (fun _ => ?_) (by omega)
      exact primBounded_finishRecvScheduleG3_7TailPrim _ _ _ _ _ _ _ _ _ _ _
    · exact primBounded_pure'

theorem simulateQ_evalAuthM5RecvScheduleForcedNonePrim {S : Setup} (stage : AuthM5Stage)
    (hRk : stage.idealRkSend = true) (hCk : stage.idealCkSend = true)
    (hFn : stage.forcedNone = true) (P : Primitives)
    (mst : AuthM5State S) (p : PreparedAuthM5Recv S)
    (hUnc : p.isUncorruptedHonestSender = match findHonestPrincipal P mst.hyb.base.principals p.msg.hdr.ikAPk with
      | some (_, sEntry) => !sEntry.corrupted | none => false)
    (hMatch : p.matchedSess? = mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P p.kEntry.ikAPk p.bEntry.spkPk p.opkPk? p.bEntry.pqspkPk p.msg.hdr))
    (hSameEph : p.sameEph = match p.matchedSess? with
      | some s => P.pow8 p.msg.ephAPk == P.pow8 s.ephAPk | none => false)
    (hDhR : p.dhRatchet = P.x25519 p.bEntry.spkSk p.msg.ephAPk)
    (hAd : p.ad = firstMsgAD p.msg.hdr.ikAPk p.kEntry.ikAPk p.msg.ephAPk p.msg.pqRatchetMsg) :
    simulateQ (primBaseImpl P) (evalAuthM5RecvScheduleForcedNonePrim mst p) =
      evalAuthM5RecvSchedule stage P mst p.kEntry p.bEntry p.opkPk? p.secrets p.msg := by
  unfold evalAuthM5RecvScheduleForcedNonePrim evalAuthM5RecvSchedule
  dsimp only
  rw [hRk, hCk, hFn, ← hMatch, ← hDhR, ← hAd]
  cases hm : p.matchedSess? with
  | some s =>
    rw [hm] at hSameEph; dsimp only at hSameEph; rw [hSameEph]; clear hSameEph
    cases hEph : (P.pow8 p.msg.ephAPk == P.pow8 s.ephAPk)
    · simp only [hEph, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, simulateQ_embedUnif,
        simulateQ_pure, pure_bind]
    · simp only [hEph, ↓reduceIte, pure_bind]
      rw [simulateQ_bind, simulateQ_primQ_spqrInitRecv_m5, pure_bind]
      cases hSp : P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
      | none => rw [simulateQ_pure]
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩; dsimp only
        cases hOk : (sameSaltKey spqrSalt? s.spqrSalt? && p.ad == s.ad && p.msg.aeadCt == s.aeadCt) <;>
          simp only [↓reduceIte, Bool.false_eq_true, simulateQ_pure]
  | none =>
    rw [simulateQ_bind, simulateQ_embedUnif]
    have h1 : AuthSubHops1to3.evalHkdfRoPure mst.hyb.base.roCache p.secrets =
        evalHkdfOrRo true P mst.hyb.base.roCache p.secrets := by
      unfold AuthSubHops1to3.evalHkdfRoPure evalHkdfOrRo
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
    rw [h1]; refine bind_congr fun rDr => ?_
    rw [simulateQ_bind, simulateQ_embedUnif]
    have h2 : AuthSubHops1to3.evalRootKdfRoPure mst.hyb.base.rootRoCache rDr.1.rootKey p.dhRatchet =
        evalRootKdfOrRo true P mst.hyb.base.rootRoCache rDr.1.rootKey p.dhRatchet := by
      unfold AuthSubHops1to3.evalRootKdfRoPure evalRootKdfOrRo
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
    rw [h2]; refine bind_congr fun rRk => ?_
    cases hFp : findHonestPrincipal P mst.hyb.base.principals p.msg.hdr.ikAPk with
    | none =>
      rw [hFp] at hUnc; dsimp only at hUnc; rw [hUnc]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [simulateQ_bind, simulateQ_primQ_chainKdfSeed_m5, pure_bind,
        simulateQ_bind, simulateQ_primQ_chainKdfNext_m5, pure_bind,
        simulateQ_finishRecvScheduleG3_7TailPrim]; rfl
    | some ps =>
      rw [hFp] at hUnc; rcases ps with ⟨_, sEntry⟩; dsimp only at hUnc; rw [hUnc]
      cases hC : sEntry.corrupted
      · simp only [hC, Bool.not_false, Bool.true_and, ↓reduceIte]; rw [simulateQ_pure]
      · simp only [hC, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [simulateQ_bind, simulateQ_primQ_chainKdfSeed_m5, pure_bind,
          simulateQ_bind, simulateQ_primQ_chainKdfNext_m5, pure_bind,
          simulateQ_finishRecvScheduleG3_7TailPrim]; rfl

@[expose] def sampleCkCpaPrim (isIdeal : Bool) (ck1_0 : Bytes) :
    OracleComp PrimBaseSpec (Bytes × Bytes) :=
  if isIdeal then
    embedUnif sampleBytes32 >>= fun ms => embedUnif sampleBytes32 >>= fun cn => pure (ms, cn)
  else
    primQ (.chainKdfSeed ck1_0) >>= fun ms => primQ (.chainKdfNext ck1_0) >>= fun cn => pure (ms, cn)

@[expose] def sampleCkCpaPure (P : Primitives) (isIdeal : Bool) (ck1_0 : Bytes) :
    ProbComp (Bytes × Bytes) :=
  if isIdeal then
    sampleBytes32 >>= fun ms => sampleBytes32 >>= fun cn => pure (ms, cn)
  else
    pure (P.chainKdfSeed ck1_0, P.chainKdfNext ck1_0)

private theorem primBounded_sampleCkCpaPrim (isIdeal : Bool) (ck1_0 : Bytes) :
    PrimBounded (sampleCkCpaPrim isIdeal ck1_0) 2 := by
  unfold sampleCkCpaPrim
  cases isIdeal
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine primBounded_bind_le 1 (primBounded_primQ _) (fun _ => ?_) (by omega)
    exact primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure') (by omega)
  · simp only [↓reduceIte]
    refine primBounded_bind_le 0 (primBounded_embedUnif _ 0) (fun _ => ?_) (by omega)
    exact primBounded_bind_le 0 (primBounded_embedUnif _ 0) (fun _ => primBounded_pure') (by omega)

private theorem simulateQ_sampleCkCpaPrim (P : Primitives) (isIdeal : Bool) (ck1_0 : Bytes) :
    simulateQ (primBaseImpl P) (sampleCkCpaPrim isIdeal ck1_0) =
      sampleCkCpaPure P isIdeal ck1_0 := by
  unfold sampleCkCpaPrim sampleCkCpaPure
  cases isIdeal
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [simulateQ_bind, simulateQ_primQ_chainKdfSeed_m5, pure_bind,
      simulateQ_bind, simulateQ_primQ_chainKdfNext_m5, pure_bind, simulateQ_pure]
  · simp only [↓reduceIte, simulateQ_bind, simulateQ_embedUnif, simulateQ_pure]

@[expose] def authM5WithCaches {S : Setup} (mst : AuthM5State S)
    (rc : List (Bytes × DRKey)) (rrc : List ((Bytes × Bytes) × (Bytes × Bytes))) : AuthM5State S :=
  { mst with hyb := { mst.hyb with base := { mst.hyb.base with roCache := rc, rootRoCache := rrc } } }

@[expose] def authM5EraseEvents {S : Setup} (mst : AuthM5State S) : AuthM5State S :=
  { mst with hyb := { mst.hyb with base :=
      { mst.hyb.base with
        hasWonAuth := false, sentOPKEvents := [], sentNoOPKEvents := [],
        recvdOPKEvents := [], recvdNoOPKEvents := [] } } }

/-- Completes a prepared send at `stage.idealCkSend = true, stage.idealMkSend = true`,
    using `msgPlain := []` and `deriveMessageKeys := default` in `idealSessions` (erased). -/
@[expose] def finishPreparedSendCpaNormalPrim {S : Setup}
    (p : PreparedAuthM5Send S) (s : AuthM5CpaState S) :
    OracleComp PrimBaseSpec (AuthResponse × AuthM5CpaState S) :=
  sampleCkCpaPrim p.isIdealSend p.ck1_0 >>= fun ckPair =>
    primQ (.spqrInitSend p.drKey.pqrKey p.spqrCoins) >>= fun sp? =>
      match sp? with
      | none =>
        pure (.noneResp, { mst := authM5WithCaches s.mst p.roCache' p.rootRoCache', sendCount := s.sendCount + 1 })
      | some (_, spqrSalt?, pqRatchetMsg) =>
        (if p.isIdealSend then embedUnif sampleMessageKeys80
         else primQ (.deriveMsgKeys ckPair.1 spqrSalt?)) >>= fun mk =>
          let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
          primQ (.aeadEnc mk ad p.msgPlain) >>= fun aeadCt =>
            let (resp, mst') :=
              finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer p.isIdealSend
                p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
                p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 ckPair.1 ckPair.2
                spqrSalt? pqRatchetMsg default ad aeadCt [] p.roCache' p.rootRoCache' s.mst
            pure (resp, { mst := authM5EraseEvents mst', sendCount := s.sendCount + 1 })

private theorem primBounded_finishPreparedSendCpaNormalPrim {S : Setup}
    (p : PreparedAuthM5Send S) (s : AuthM5CpaState S) :
    PrimBounded (finishPreparedSendCpaNormalPrim p s) 5 := by
  unfold finishPreparedSendCpaNormalPrim
  refine primBounded_bind_le 3 (primBounded_sampleCkCpaPrim p.isIdealSend p.ck1_0)
    (fun ckPair => ?_) (by omega)
  refine primBounded_bind_le 2 (primBounded_primQ _) (fun sp => ?_) (by omega)
  cases sp with
  | none => exact primBounded_pure'
  | some sp =>
    have hMk : PrimBounded
        (if p.isIdealSend then embedUnif sampleMessageKeys80 else primQ (.deriveMsgKeys ckPair.1 sp.2.1)) 1 := by
      cases p.isIdealSend
      · exact primBounded_primQ _
      · exact primBounded_embedUnif _ 1
    refine primBounded_bind_le 1 hMk (fun _ => ?_) (by omega)
    exact primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure') (by omega)

/-- Normal (non-pausing) step for `aeadCpaReductionAuthM5_1Key` at cutoff `idx`. -/
@[expose] def cpaNormalStepPrim (S : Setup) (idx : Nat) (q : AuthQuery S)
    (s : AuthM5CpaState S) : OracleComp PrimBaseSpec (AuthResponse × AuthM5CpaState S) :=
  match q with
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then
      pure (.noneResp, { s with sendCount := s.sendCount + 1 })
    else
      prepareAuthM5SendPrim false (decide (s.sendCount < idx)) S (.sendOPK u i) u bundle m0 m1 s.mst >>= fun p? =>
        match p? with
        | none => pure (.noneResp, { s with sendCount := s.sendCount + 1 })
        | some p => finishPreparedSendCpaNormalPrim p s
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then
      pure (.noneResp, { s with sendCount := s.sendCount + 1 })
    else
      prepareAuthM5SendPrim false (decide (s.sendCount < idx)) S (.sendNoOPK u i) u bundle m0 m1 s.mst >>= fun p? =>
        match p? with
        | none => pure (.noneResp, { s with sendCount := s.sendCount + 1 })
        | some p => finishPreparedSendCpaNormalPrim p s
  | .recvOPK k j o msg =>
    prepareAuthM5RecvOPKPrim false S k j o msg s.mst >>= fun prep? =>
      match prep? with
      | none => pure (.noneResp, s)
      | some prep =>
        evalAuthM5RecvScheduleForcedNonePrim { s.mst with hyb := prep.hstDec } prep >>= fun schedRes =>
          prep.tag.finishPrim false schedRes >>= fun res =>
            pure (res.1, { s with mst := authM5EraseEvents res.2 })
  | .recvNoOPK k j l msg =>
    prepareAuthM5RecvNoOPKPrim false S k j l msg s.mst >>= fun prep? =>
      match prep? with
      | none => pure (.noneResp, s)
      | some prep =>
        evalAuthM5RecvScheduleForcedNonePrim { s.mst with hyb := prep.hstDec } prep >>= fun schedRes =>
          prep.tag.finishPrim false schedRes >>= fun res =>
            pure (res.1, { s with mst := authM5EraseEvents res.2 })
  | qOther =>
    stepAuthM5OtherPrim false S qOther s.mst >>= fun res =>
      pure (res.1, { s with mst := res.2 })

private theorem primBounded_cpaNormalStepPrim (S : Setup) (idx : Nat) (q : AuthQuery S)
    (s : AuthM5CpaState S) :
    PrimBounded (cpaNormalStepPrim S idx q s) (S.N_dh * 26 + 18) := by
  unfold cpaNormalStepPrim
  cases q with
  | sendOPK u i bundle m0 m1 =>
    dsimp only
    cases bundle.opkB?.isNone
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine primBounded_bind_le 5
        (primBounded_prepareAuthM5SendPrim false (decide (s.sendCount < idx)) S (.sendOPK u i) u bundle m0 m1 s.mst)
        (fun p? => ?_) (by omega)
      cases p? with
      | none => exact primBounded_pure'
      | some p => exact primBounded_finishPreparedSendCpaNormalPrim p s
    · simp only [↓reduceIte]; exact primBounded_pure'
  | sendNoOPK u i bundle m0 m1 =>
    dsimp only
    cases bundle.opkB?.isSome
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine primBounded_bind_le 5
        (primBounded_prepareAuthM5SendPrim false (decide (s.sendCount < idx)) S (.sendNoOPK u i) u bundle m0 m1 s.mst)
        (fun p? => ?_) (by omega)
      cases p? with
      | none => exact primBounded_pure'
      | some p => exact primBounded_finishPreparedSendCpaNormalPrim p s
    · simp only [↓reduceIte]; exact primBounded_pure'
  | recvOPK k j o msg =>
    refine primBounded_bind_le (S.N_dh * 12 + 5)
      (primBounded_prepareAuthM5RecvOPKPrim false S k j o msg s.mst) (fun prep? => ?_) (by omega)
    cases prep? with
    | none => exact primBounded_pure'
    | some prep =>
      refine primBounded_bind_le (S.N_dh * 12)
        (primBounded_evalAuthM5RecvScheduleForcedNonePrim { s.mst with hyb := prep.hstDec } prep)
        (fun sr => ?_) (by omega)
      exact primBounded_bind_le 0 (primBounded_authM5RecvTag_finishPrim false prep.tag sr)
        (fun _ => primBounded_pure') (by omega)
  | recvNoOPK k j l msg =>
    refine primBounded_bind_le (S.N_dh * 12 + 5)
      (primBounded_prepareAuthM5RecvNoOPKPrim false S k j l msg s.mst) (fun prep? => ?_) (by omega)
    cases prep? with
    | none => exact primBounded_pure'
    | some prep =>
      refine primBounded_bind_le (S.N_dh * 12)
        (primBounded_evalAuthM5RecvScheduleForcedNonePrim { s.mst with hyb := prep.hstDec } prep)
        (fun sr => ?_) (by omega)
      exact primBounded_bind_le 0 (primBounded_authM5RecvTag_finishPrim false prep.tag sr)
        (fun _ => primBounded_pure') (by omega)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    exact primBounded_bind_le 0 (primBounded_stepAuthM5OtherPrim false S _ s.mst)
      (fun _ => primBounded_pure') (by omega)

/-- Paused payload carried across the `AeadIndCpaAdv` two-stage interface. -/
structure AuthM5CpaPauseData (S : Setup) where
  p            : PreparedAuthM5Send S
  mkSeed       : Bytes
  ck1_1        : Bytes
  spqrSalt?    : Option Bytes
  pqRatchetMsg : Bytes
  ad           : Bytes

/-- State passed from `choose` to `dist` in `aeadCpaReductionAuthM5_1Key`. -/
inductive AuthM5CpaAdvState (S : Setup) (qTot : Nat) where
  | done (secb b' : Bool) (mst : AuthM5State S)
  | paused (secb : Bool) (idx : Nat) (pd : AuthM5CpaPauseData S) (s : AuthM5CpaState S)
      (cont : AuthResponse → OracleComp (unifSpec + authSpec S) Bool)
      (hCont : ∀ r, OracleComp.IsQueryBoundP (cont r) (fun q => isGameQuery q = true) qTot)

/-- Attempts to pause on a send query at `s.sendCount == idx` when `isFreshPeer = true` and
    `spqrInitSend` succeeds; otherwise completes the send normally. -/
@[expose] def tryPauseSendCpaPrim (S : Setup) (idx : Nat) (sid : SessionId S) (u : Fin S.N_id)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes) (s : AuthM5CpaState S) :
    OracleComp PrimBaseSpec
      (Sum (AuthResponse × AuthM5CpaState S) (Bytes × Bytes × Bytes × AuthM5CpaPauseData S)) :=
  prepareAuthM5SendPrim false false S sid u bundle m0 m1 s.mst >>= fun p? =>
    match p? with
    | none => pure (.inl (.noneResp, { s with sendCount := s.sendCount + 1 }))
    | some p =>
      sampleCkCpaPrim p.isIdealSend p.ck1_0 >>= fun ckPair =>
        primQ (.spqrInitSend p.drKey.pqrKey p.spqrCoins) >>= fun sp? =>
          match sp? with
          | none =>
            pure (.inl (.noneResp, { mst := authM5WithCaches s.mst p.roCache' p.rootRoCache', sendCount := s.sendCount + 1 }))
          | some (_, spqrSalt?, pqRatchetMsg) =>
            let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
            if p.isFreshPeer && s.sendCount == idx then
              pure (.inr (ad, p.m0, p.msgPlain,
                { p := p, mkSeed := ckPair.1, ck1_1 := ckPair.2,
                  spqrSalt? := spqrSalt?, pqRatchetMsg := pqRatchetMsg, ad := ad }))
            else
              (if p.isIdealSend then embedUnif sampleMessageKeys80
               else primQ (.deriveMsgKeys ckPair.1 spqrSalt?)) >>= fun mk =>
                primQ (.aeadEnc mk ad p.msgPlain) >>= fun aeadCt =>
                  let (resp, mst') :=
                    finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer p.isIdealSend
                      p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
                      p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 ckPair.1 ckPair.2
                      spqrSalt? pqRatchetMsg default ad aeadCt [] p.roCache' p.rootRoCache' s.mst
                  pure (.inl (resp, { mst := authM5EraseEvents mst', sendCount := s.sendCount + 1 }))

private theorem primBounded_tryPauseSendCpaPrim (S : Setup) (idx : Nat) (sid : SessionId S)
    (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes) (s : AuthM5CpaState S) :
    PrimBounded (tryPauseSendCpaPrim S idx sid u bundle m0 m1 s) (S.N_dh * 26 + 18) := by
  unfold tryPauseSendCpaPrim
  refine primBounded_bind_le 5
    (primBounded_prepareAuthM5SendPrim false false S sid u bundle m0 m1 s.mst)
    (fun p? => ?_) (by omega)
  cases p? with
  | none => exact primBounded_pure'
  | some p =>
    refine primBounded_bind_le 3 (primBounded_sampleCkCpaPrim p.isIdealSend p.ck1_0)
      (fun ckPair => ?_) (by omega)
    refine primBounded_bind_le 2 (primBounded_primQ _) (fun sp => ?_) (by omega)
    cases sp with
    | none => exact primBounded_pure'
    | some sp =>
      cases (p.isFreshPeer && s.sendCount == idx)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hMk : PrimBounded
            (if p.isIdealSend then embedUnif sampleMessageKeys80 else primQ (.deriveMsgKeys ckPair.1 sp.2.1)) 1 := by
          cases p.isIdealSend
          · exact primBounded_primQ _
          · exact primBounded_embedUnif _ 1
        refine primBounded_bind_le 1 hMk (fun _ => ?_) (by omega)
        exact primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure') (by omega)
      · simp only [↓reduceIte]; exact primBounded_pure'

/-- Step for the `choose` stage: pauses on the target fresh send `s.sendCount == idx`. -/
@[expose] def cpaChooseStepPrim (S : Setup) (idx : Nat) (q : AuthQuery S) (s : AuthM5CpaState S) :
    OracleComp PrimBaseSpec
      (Sum (AuthResponse × AuthM5CpaState S) (Bytes × Bytes × Bytes × AuthM5CpaPauseData S)) :=
  match q with
  | .sendOPK u i bundle m0 m1 =>
    if s.sendCount == idx then
      if bundle.opkB?.isNone then pure (.inl (.noneResp, { s with sendCount := s.sendCount + 1 }))
      else tryPauseSendCpaPrim S idx (.sendOPK u i) u bundle m0 m1 s
    else Sum.inl <$> cpaNormalStepPrim S idx (.sendOPK u i bundle m0 m1) s
  | .sendNoOPK u i bundle m0 m1 =>
    if s.sendCount == idx then
      if bundle.opkB?.isSome then pure (.inl (.noneResp, { s with sendCount := s.sendCount + 1 }))
      else tryPauseSendCpaPrim S idx (.sendNoOPK u i) u bundle m0 m1 s
    else Sum.inl <$> cpaNormalStepPrim S idx (.sendNoOPK u i bundle m0 m1) s
  | qOther => Sum.inl <$> cpaNormalStepPrim S idx qOther s

private theorem primBounded_cpaChooseStepPrim (S : Setup) (idx : Nat) (q : AuthQuery S)
    (s : AuthM5CpaState S) :
    PrimBounded (cpaChooseStepPrim S idx q s) (S.N_dh * 26 + 18) := by
  have hMap : ∀ {α β : Type} (f : α → β) (mx : OracleComp PrimBaseSpec α) (k : Nat),
      PrimBounded mx k → PrimBounded (f <$> mx) k := fun f mx k h => by
    rw [map_eq_bind_pure_comp]
    exact primBounded_bind_le 0 h (fun _ => primBounded_pure') (by omega)
  unfold cpaChooseStepPrim
  cases q with
  | sendOPK u i bundle m0 m1 =>
    dsimp only
    cases (s.sendCount == idx)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hMap _ _ _ (primBounded_cpaNormalStepPrim S idx _ s)
    · simp only [↓reduceIte]
      cases bundle.opkB?.isNone
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact primBounded_tryPauseSendCpaPrim S idx (.sendOPK u i) u bundle m0 m1 s
      · simp only [↓reduceIte]; exact primBounded_pure'
  | sendNoOPK u i bundle m0 m1 =>
    dsimp only
    cases (s.sendCount == idx)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hMap _ _ _ (primBounded_cpaNormalStepPrim S idx _ s)
    · simp only [↓reduceIte]
      cases bundle.opkB?.isSome
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact primBounded_tryPauseSendCpaPrim S idx (.sendNoOPK u i) u bundle m0 m1 s
      · simp only [↓reduceIte]; exact primBounded_pure'
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _
  | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    exact hMap _ _ _ (primBounded_cpaNormalStepPrim S idx _ s)

/-- Runs `oa` in the `choose` stage, pausing at the first fresh send with `sendCount == idx`. -/
@[expose] def runCpaChooseM5 (S : Setup) (qTot idx : Nat) (secb : Bool)
    (oa : OracleComp (unifSpec + authSpec S) Bool) :
    ∀ (n : Nat), n ≤ qTot →
      OracleComp.IsQueryBoundP oa (fun q => isGameQuery q = true) n →
      AuthM5CpaState S →
      OracleComp PrimBaseSpec (Bytes × Bytes × Bytes × AuthM5CpaAdvState S qTot) :=
  OracleComp.construct
    (C := fun oa => ∀ n, n ≤ qTot →
      OracleComp.IsQueryBoundP oa (fun q => isGameQuery q = true) n →
      AuthM5CpaState S →
      OracleComp PrimBaseSpec (Bytes × Bytes × Bytes × AuthM5CpaAdvState S qTot))
    (fun b' _ _ _ s => pure ([], [], [], .done secb b' s.mst))
    (fun q oa r n hn hB s =>
      match q with
      | Sum.inl uq => do
        let u ← embedUnif (liftM (OracleSpec.query (spec := unifSpec) uq))
        r u n hn (by
          rw [isQueryBoundP_query_bind_iff] at hB
          have h := hB.2 u
          simp only [isGameQuery, Bool.false_eq_true, ↓reduceIte] at h; exact h) s
      | Sum.inr gq => do
        have hCont : ∀ u, OracleComp.IsQueryBoundP (oa u) (fun q => isGameQuery q = true) (n - 1) := by
          intro u; rw [isQueryBoundP_query_bind_iff] at hB
          have h := hB.2 u
          simp only [isGameQuery, ↓reduceIte] at h; exact h
        match ← cpaChooseStepPrim S idx gq s with
        | .inl (resp, s') => r resp (n - 1) (by omega) (hCont resp) s'
        | .inr (ad, m0, m1, pd) =>
          pure (ad, m0, m1, .paused secb idx pd s oa (fun u => (hCont u).mono (by omega))))
    oa

private theorem primBounded_runCpaChooseM5 (S : Setup) (qTot idx : Nat) (secb : Bool)
    (oa : OracleComp (unifSpec + authSpec S) Bool) :
    ∀ (n : Nat) (hn : n ≤ qTot) (hB : OracleComp.IsQueryBoundP oa (fun q => isGameQuery q = true) n)
      (s : AuthM5CpaState S),
      PrimBounded (runCpaChooseM5 S qTot idx secb oa n hn hB s) (n * (S.N_dh * 26 + 18)) := by
  induction oa using OracleComp.inductionOn with
  | pure b' =>
    intro n _ _ _; exact primBounded_pure'
  | query_bind q mx ih =>
    intro n hn hB s
    have hB' := hB; rw [isQueryBoundP_query_bind_iff] at hB'
    rcases q with uq | gq
    · change PrimBounded (embedUnif _ >>= fun u => runCpaChooseM5 S qTot idx secb (mx u) n hn _ s) _
      exact primBounded_bind_le (n * (S.N_dh * 26 + 18)) (primBounded_embedUnif _ 0)
        (fun u => ih u n hn _ s) (by omega)
    · have hPos : 0 < n := hB'.1.elim (fun h => False.elim (h rfl)) id
      have hMul : (S.N_dh * 26 + 18) + (n - 1) * (S.N_dh * 26 + 18) ≤ n * (S.N_dh * 26 + 18) := by
        have hEq : (n - 1) + 1 = n := Nat.sub_add_cancel hPos
        have hC : (S.N_dh * 26 + 18) + (n - 1) * (S.N_dh * 26 + 18) =
            ((n - 1) + 1) * (S.N_dh * 26 + 18) := by ring
        rw [hC, hEq]
      change PrimBounded (cpaChooseStepPrim S idx gq s >>= fun res => _) _
      refine primBounded_bind_le ((n - 1) * (S.N_dh * 26 + 18))
        (primBounded_cpaChooseStepPrim S idx gq s) (fun res => ?_) hMul
      cases res with
      | inl p => exact ih p.1 (n - 1) (by omega) _ p.2
      | inr _ => exact primBounded_pure'

/-- Completes a paused `aeadCpaReductionAuthM5_1Key` state given the challenge ciphertext `ct?`. -/
@[expose] def cpaDistM5Prim (S : Setup) (qTot : Nat)
    (st : AuthM5CpaAdvState S qTot) (ct? : Option Bytes) : OracleComp PrimBaseSpec Bool :=
  match st with
  | .done secb b' mst => finalizeAuthM5Prim S false secb b' mst
  | .paused secb idx pd s cont _ =>
    let aeadCt := ct?.getD []
    let p := pd.p
    let (resp, mst') :=
      finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer p.isIdealSend
        p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
        p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 pd.mkSeed pd.ck1_1
        pd.spqrSalt? pd.pqRatchetMsg default pd.ad aeadCt [] p.roCache' p.rootRoCache' s.mst
    let s' : AuthM5CpaState S := { mst := authM5EraseEvents mst', sendCount := s.sendCount + 1 }
    runWithPrimStepM5 (cpaNormalStepPrim S idx) (cont resp) s' >>= fun r =>
      finalizeAuthM5Prim S false secb r.1 r.2.mst

/-- One-key M5 `AeadIndCpa` reduction for the `G4_fn → G5` hop. -/
@[expose] def aeadCpaReductionAuthM5_1Key (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : AeadIndCpaAdv where
  State  := AuthM5CpaAdvState S b.q_total
  choose := do
    let idx ← embedUnif (sampleIndexRange S.N_send_tot)
    let secb ← embedUnif ($ᵗ Bool)
    runCpaChooseM5 S b.q_total idx secb A.1.run b.q_total le_rfl A.2.2.2.2.2.1
      (AuthM5CpaState.empty S secb)
  dist   := cpaDistM5Prim S b.q_total
  q_prim := primQueryBudget S b

theorem aeadCpaReductionAuthM5_1Key_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    (aeadCpaReductionAuthM5_1Key S b A).Bounded := by
  constructor
  · change PrimBounded (aeadCpaReductionAuthM5_1Key S b A).choose (primQueryBudget S b)
    unfold aeadCpaReductionAuthM5_1Key; dsimp only
    refine primBounded_bind_le (primQueryBudget S b) (primBounded_embedUnif _ 0) (fun idx => ?_) (by omega)
    refine primBounded_bind_le (primQueryBudget S b) (primBounded_embedUnif _ 0) (fun secb => ?_) (by omega)
    exact (primBounded_runCpaChooseM5 S b.q_total idx secb A.1.run b.q_total le_rfl
      A.2.2.2.2.2.1 _).mono (le_trans (Nat.le_add_right _ _) (primQueryBudget_ge_m5 S b))
  · intro st ct?
    change PrimBounded (cpaDistM5Prim S b.q_total st ct?) (primQueryBudget S b)
    cases st with
    | done secb b' mst =>
      exact (primBounded_finalizeAuthM5Prim S false secb b' mst).mono
        (le_trans (Nat.le_add_left _ _) (primQueryBudget_ge_m5 S b))
    | paused secb idx pd s cont hCont =>
      unfold cpaDistM5Prim; dsimp only
      exact primBounded_bind_le (S.N_dh * 5)
        (primBounded_runWithPrimStepM5 (cpaNormalStepPrim S idx) (S.N_dh * 26 + 18)
          (primBounded_cpaNormalStepPrim S idx) (cont _) b.q_total (hCont _) _)
        (fun x => primBounded_finalizeAuthM5Prim S false secb x.1 x.2.mst)
        (primQueryBudget_ge_m5 S b)

/-! ### Single-pass pure CPA hybrid and equivalence -/

/-- Pure `ProbComp` single-pass CPA send step (explicit `>>=` to avoid `do` join points). -/
@[expose] def authM5CpaSendPure (S : Setup) (P : Primitives) (idx : Nat) (bChal : Bool)
    (mkChal? : Option MessageKeys) (sid : SessionId S) (u : Fin S.N_id)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes) (s : AuthM5CpaState S) :
    ProbComp (AuthResponse × AuthM5CpaState S) :=
  let idealAead : Bool :=
    if s.sendCount < idx then true
    else if s.sendCount == idx then !bChal
    else false
  prepareAuthM5SendPure false idealAead P sid u bundle m0 m1 s.mst >>= fun p? =>
    match p? with
    | none => pure (.noneResp, { s with sendCount := s.sendCount + 1 })
    | some p =>
      sampleCkCpaPure P p.isIdealSend p.ck1_0 >>= fun ckPair =>
        match P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
        | none =>
          pure (.noneResp, { mst := authM5WithCaches s.mst p.roCache' p.rootRoCache', sendCount := s.sendCount + 1 })
        | some (_, spqrSalt?, pqRatchetMsg) =>
          (if p.isFreshPeer && s.sendCount == idx then
             match mkChal? with
             | some mkC => pure mkC
             | none => sampleMessageKeys80
           else if p.isIdealSend then sampleMessageKeys80
           else pure (P.deriveMsgKeys ckPair.1 spqrSalt?)) >>= fun mk =>
            let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
            let aeadCt := P.aeadEnc mk ad p.msgPlain
            let (resp, mst') :=
              finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer p.isIdealSend
                p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
                p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 ckPair.1 ckPair.2
                spqrSalt? pqRatchetMsg default ad aeadCt [] p.roCache' p.rootRoCache' s.mst
            pure (resp, { mst := authM5EraseEvents mst', sendCount := s.sendCount + 1 })

/-- Pure `ProbComp` single-pass CPA cutoff step at `cut : Nat`. -/
@[expose] def authM5CpaStep (S : Setup) (P : Primitives) (idx : Nat) (bChal : Bool)
    (mkChal? : Option MessageKeys) (q : AuthQuery S) (s : AuthM5CpaState S) :
    ProbComp (AuthResponse × AuthM5CpaState S) :=
  match q with
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then pure (.noneResp, { s with sendCount := s.sendCount + 1 })
    else authM5CpaSendPure S P idx bChal mkChal? (.sendOPK u i) u bundle m0 m1 s
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then pure (.noneResp, { s with sendCount := s.sendCount + 1 })
    else authM5CpaSendPure S P idx bChal mkChal? (.sendNoOPK u i) u bundle m0 m1 s
  | .recvOPK k j o msg =>
    match prepareAuthM5RecvOPKPure false P k j o msg s.mst with
    | none => pure (.noneResp, s)
    | some prep =>
      evalAuthM5RecvSchedule .g4_fn P { s.mst with hyb := prep.hstDec }
        prep.kEntry prep.bEntry prep.opkPk? prep.secrets prep.msg >>= fun schedRes =>
        let (resp, mst') := prep.tag.finishPure false P schedRes
        pure (resp, { s with mst := authM5EraseEvents mst' })
  | .recvNoOPK k j l msg =>
    match prepareAuthM5RecvNoOPKPure false P k j l msg s.mst with
    | none => pure (.noneResp, s)
    | some prep =>
      evalAuthM5RecvSchedule .g4_fn P { s.mst with hyb := prep.hstDec }
        prep.kEntry prep.bEntry prep.opkPk? prep.secrets prep.msg >>= fun schedRes =>
        let (resp, mst') := prep.tag.finishPure false P schedRes
        pure (resp, { s with mst := authM5EraseEvents mst' })
  | qOther =>
    (pqxdhAuthImpl1KeyG true false S P qOther).run s.mst.hyb.base >>= fun r =>
      pure (r.1, { s with mst := cacheAuthAdvKeysM5 P { s.mst with hyb := { s.mst.hyb with base := r.2 } } })

/-- Pure cutoff CPA hybrid at `cut : Nat`: uses `.g5` (`m0`) on fresh sends `< cut` and
    `.g4_fn` (`if secb then m1 else m0`) on fresh sends `≥ cut`. -/
@[expose] def authM5CpaCutExp (S : Setup) (P : Primitives) (cut : Nat) (A : AuthAdversary S) :
    ProbComp Bool := do
  let secb ← $ᵗ Bool
  let impl : QueryImpl (authSpec S) (StateT (AuthM5CpaState S) ProbComp) :=
    fun q => StateT.mk (authM5CpaStep S P cut true none q)
  let full := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5CpaState S) ProbComp) + impl
  let (b', sFin) ← (simulateQ full A.run).run (AuthM5CpaState.empty S secb)
  finalizeAuthM5 S P false secb b' sFin.mst

private theorem validAuthM5_eraseCpaFields {S : Setup} {P : Primitives} {mst : AuthM5State S}
    (hV : ValidAuthM5 S P mst) : ValidAuthM5 S P (authM5EraseEvents mst) :=
  ⟨hV.validEc, hV.sess_le, hV.ideal_le, by simp [authM5EraseEvents], by simp [authM5EraseEvents], hV.validKem⟩

private theorem validAuthM5_eraseCpaStateM5 {S : Setup} {P : Primitives} {mst : AuthM5State S}
    (hV : ValidAuthM5 S P mst) : ValidAuthM5 S P (eraseCpaStateM5 P mst) :=
  ⟨hV.validEc, hV.sess_le, by simpa [eraseCpaStateM5, cacheAuthAdvKeysM5] using hV.ideal_le,
    by simp [eraseCpaStateM5], by simp [eraseCpaStateM5], hV.validKem⟩

private theorem authM5CpaSendPure_preserves_valid (S : Setup) (P : Primitives)
    (idx : Nat) (bChal : Bool) (mkChal? : Option MessageKeys)
    (sid : SessionId S) (hSid : IsSendSessionId S sid) (u : Fin S.N_id)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes) (s : AuthM5CpaState S)
    (hV : ValidAuthM5 S P s.mst) (hAdv : ValidAdvKeysPow8 P s.mst.hyb.base.advKeys) :
    ∀ x ∈ support (authM5CpaSendPure S P idx bChal mkChal? sid u bundle m0 m1 s),
      ValidAuthM5 S P x.2.mst ∧ ValidAdvKeysPow8 P x.2.mst.hyb.base.advKeys ∧
      x.2.sendCount = s.sendCount + 1 := by
  intro x hx
  unfold authM5CpaSendPure at hx
  dsimp only at hx
  simp only [MonadAttach.mem_support_bind] at hx
  rcases hx with ⟨p?, hp?, hx⟩
  cases p? with
  | none =>
    simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx
    exact ⟨hV, hAdv, rfl⟩
  | some p =>
    obtain ⟨hPSid, hNotUsed⟩ := prepareAuthM5SendPure_notUsed false _ P sid u bundle m0 m1 s.mst hp?
    simp only [MonadAttach.mem_support_bind] at hx
    rcases hx with ⟨ckPair, _, hx⟩
    cases hSp : P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
    | none =>
      rw [hSp] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx
      exact ⟨hV.withCaches _ _ _ _, hAdv, rfl⟩
    | some sp =>
      rw [hSp] at hx; rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only at hx
      simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨mk, _, rfl⟩
      have hVf : ValidAuthM5 S P
          (finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer p.isIdealSend
            p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
            p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 ckPair.1 ckPair.2
            spqrSalt? pqRatchetMsg default
            (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg)
            (P.aeadEnc mk (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg) p.msgPlain)
            [] p.roCache' p.rootRoCache' s.mst).2 := by
        rw [finishAuthM5SendNoP_eq P]
        apply ValidAuthM5.finishSend hV p.sid (hPSid ▸ hSid) (hPSid ▸ hNotUsed)
      have hAdv' : ValidAdvKeysPow8 P
          (finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer p.isIdealSend
            p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
            p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 ckPair.1 ckPair.2
            spqrSalt? pqRatchetMsg default
            (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg)
            (P.aeadEnc mk (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg) p.msgPlain)
            [] p.roCache' p.rootRoCache' s.mst).2.hyb.base.advKeys := by
        unfold finishAuthM5SendNoP; dsimp only; cases p.peerPrincipal?.isSome <;> exact hAdv
      exact ⟨validAuthM5_eraseCpaFields hVf, hAdv', rfl⟩

private theorem authM5RecvTag_finishPure_advKeys_eq {S : Setup} (P : Primitives)
    (tag : AuthM5RecvTag S) (sr : AuthM5RecvScheduleRes S) :
    (tag.finishPure false P sr).2.hyb.base.advKeys = tag.hstDec.base.advKeys := by
  rcases sr with ⟨res?, _, _, _, _⟩
  cases tag with
  | opk _ _ _ _ _ _ _ msg hstDec =>
    unfold AuthM5RecvTag.finishPure finishAuthM5RecvOPK; dsimp only
    cases res? with
    | none => rfl
    | some _ => cases findHonestPrincipal P hstDec.base.principals msg.hdr.ikAPk with
      | none => rfl | some _ => dsimp only; split <;> rfl
  | noOpk _ _ _ _ _ _ msg hstDec =>
    unfold AuthM5RecvTag.finishPure finishAuthM5RecvNoOPK; dsimp only
    cases res? with
    | none => rfl
    | some _ => cases findHonestPrincipal P hstDec.base.principals msg.hdr.ikAPk with
      | none => rfl | some _ => dsimp only; split <;> rfl

private theorem prepareAuthM5RecvOPKPure_cpa_fields {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) {prep : PreparedAuthM5Recv S}
    (hP' : prepareAuthM5RecvOPKPure false P k j o msg mst = some prep) :
    prep.isUncorruptedHonestSender = (match findHonestPrincipal P prep.hstDec.base.principals prep.msg.hdr.ikAPk with
      | some (_, sEntry) => !sEntry.corrupted | none => false) ∧
    prep.matchedSess? = prep.hstDec.idealSessions.find?
      (matchIdealAuthHandshake P prep.kEntry.ikAPk prep.bEntry.spkPk prep.opkPk? prep.bEntry.pqspkPk prep.msg.hdr) ∧
    prep.sameEph = (match prep.matchedSess? with
      | some s0 => P.pow8 prep.msg.ephAPk == P.pow8 s0.ephAPk | none => false) ∧
    prep.dhRatchet = P.x25519 prep.bEntry.spkSk prep.msg.ephAPk ∧
    prep.ad = firstMsgAD prep.msg.hdr.ikAPk prep.kEntry.ikAPk prep.msg.ephAPk prep.msg.pqRatchetMsg ∧
    prep.tag.hstDec = prep.hstDec ∧ prep.tag.hstDec.base = mst.hyb.base := by
  unfold prepareAuthM5RecvOPKPure at hP'; dsimp only at hP'
  repeat (split at hP'; · cases hP')
  cases h1 : mst.hyb.base.principals.find? _ <;> rw [h1] at hP'; · cases hP'
  cases h2 : mst.hyb.base.spkBundles.find? _ <;> rw [h2] at hP'; · cases hP'
  cases h3 : mst.hyb.base.opkEntries.find? _ <;> rw [h3] at hP'; · cases hP'
  dsimp only at hP'; repeat (split at hP'; · cases hP')
  cases Option.some.inj hP'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem prepareAuthM5RecvNoOPKPure_cpa_fields {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) {prep : PreparedAuthM5Recv S}
    (hP' : prepareAuthM5RecvNoOPKPure false P k j l msg mst = some prep) :
    prep.isUncorruptedHonestSender = (match findHonestPrincipal P prep.hstDec.base.principals prep.msg.hdr.ikAPk with
      | some (_, sEntry) => !sEntry.corrupted | none => false) ∧
    prep.matchedSess? = prep.hstDec.idealSessions.find?
      (matchIdealAuthHandshake P prep.kEntry.ikAPk prep.bEntry.spkPk prep.opkPk? prep.bEntry.pqspkPk prep.msg.hdr) ∧
    prep.sameEph = (match prep.matchedSess? with
      | some s0 => P.pow8 prep.msg.ephAPk == P.pow8 s0.ephAPk | none => false) ∧
    prep.dhRatchet = P.x25519 prep.bEntry.spkSk prep.msg.ephAPk ∧
    prep.ad = firstMsgAD prep.msg.hdr.ikAPk prep.kEntry.ikAPk prep.msg.ephAPk prep.msg.pqRatchetMsg ∧
    prep.tag.hstDec = prep.hstDec ∧ prep.tag.hstDec.base = mst.hyb.base := by
  unfold prepareAuthM5RecvNoOPKPure at hP'; dsimp only at hP'
  repeat (split at hP'; · cases hP')
  cases h1 : mst.hyb.base.principals.find? _ <;> rw [h1] at hP'; · cases hP'
  cases h2 : mst.hyb.base.spkBundles.find? _ <;> rw [h2] at hP'; · cases hP'
  dsimp only at hP'; split at hP'; · cases hP'
  cases h4 : P.kemDecaps _ _ <;> rw [h4] at hP'; · cases hP'
  cases Option.some.inj hP'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem authM5CpaStep_preserves_valid (S : Setup) (P : Primitives)
    (idx : Nat) (bChal : Bool) (mkChal? : Option MessageKeys) (q : AuthQuery S)
    (s : AuthM5CpaState S) (hV : ValidAuthM5 S P s.mst) (hAdv : ValidAdvKeysPow8 P s.mst.hyb.base.advKeys) :
    ∀ x ∈ support (authM5CpaStep S P idx bChal mkChal? q s),
      ValidAuthM5 S P x.2.mst ∧
      ValidAdvKeysPow8 P x.2.mst.hyb.base.advKeys ∧
      x.2.sendCount = s.sendCount + (if isAuthSendQuery (.inr q) then 1 else 0) := by
  have hOtherCase : ∀ (qO : AuthQuery S),
      ¬ isAuthSendQuery (.inr qO) → ¬ isAuthRecvQuery (.inr qO) →
      ∀ x ∈ support ((pqxdhAuthImpl1KeyG true false S P qO).run s.mst.hyb.base >>= fun r =>
        pure (r.1, { s with mst := cacheAuthAdvKeysM5 P { s.mst with hyb := { s.mst.hyb with base := r.2 } } })),
        ValidAuthM5 S P x.2.mst ∧ ValidAdvKeysPow8 P x.2.mst.hyb.base.advKeys ∧
        x.2.sendCount = s.sendCount + (if isAuthSendQuery (.inr qO) then 1 else 0) := by
    intro qO hNS hNR x hx
    simp only [hNS, ↓reduceIte, Nat.add_zero, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx ⊢
    rcases hx with ⟨⟨resp, st'⟩, hq, rfl⟩
    have hV' : ValidAuthM5 S P { s.mst with hyb := { s.mst.hyb with base := st' } } := by
      refine authM5Step_other_preserves_valid .g4_fn false P qO s.mst ⟨hNS, hNR⟩ hV
        (resp, { s.mst with hyb := { s.mst.hyb with base := st' } }) ?_
      unfold authM5Step; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      cases qO with
      | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hNS trivial)
      | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hNR trivial)
      | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
      | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
        simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff]; exact ⟨(resp, st'), hq, rfl⟩
    rcases hV' with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6⟩, validAdvKeysPow8_cacheAuthAdvKeysM5 P _, rfl⟩
  have hRecvValid : ∀ (prep : PreparedAuthM5Recv S),
      prep.tag.hstDec = prep.hstDec → ValidAuthM5 S P { hyb := prep.hstDec } → prep.tag.hstDec.base = s.mst.hyb.base →
      ∀ x ∈ support (evalAuthM5RecvSchedule .g4_fn P { s.mst with hyb := prep.hstDec }
          prep.kEntry prep.bEntry prep.opkPk? prep.secrets prep.msg >>= fun sr =>
          let (resp, mst') := prep.tag.finishPure false P sr
          pure (resp, { s with mst := authM5EraseEvents mst' })),
        ValidAuthM5 S P x.2.mst ∧ ValidAdvKeysPow8 P x.2.mst.hyb.base.advKeys ∧ x.2.sendCount = s.sendCount := by
    intro prep hTag hVP hBase x hx
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨sr, _, rfl⟩
    exact ⟨validAuthM5_eraseCpaFields (authM5RecvTag_finishPure_preserves_valid false P prep.tag sr (hTag ▸ hVP)),
      by rw [show (authM5EraseEvents (prep.tag.finishPure false P sr).2).hyb.base.advKeys =
        (prep.tag.finishPure false P sr).2.hyb.base.advKeys from rfl,
        authM5RecvTag_finishPure_advKeys_eq P prep.tag sr, hBase]; exact hAdv, rfl⟩
  unfold authM5CpaStep
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only [isAuthSendQuery]; simp only [↓reduceIte]; split
    · intro x hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hV, hAdv, rfl⟩
    · refine authM5CpaSendPure_preserves_valid S P idx bChal mkChal? _ ?_ u bundle m0 m1 s hV hAdv; trivial
  | recvOPK k j o msg =>
    dsimp only [isAuthSendQuery]; simp only [↓reduceIte, Nat.add_zero]
    cases hP' : prepareAuthM5RecvOPKPure false P k j o msg s.mst with
    | none => intro x hx; simp at hx; subst hx; exact ⟨hV, hAdv, rfl⟩
    | some prep =>
      have hVP := prepareAuthM5RecvOPKPure_valid false P k j o msg s.mst hV hP'
      have hF := prepareAuthM5RecvOPKPure_cpa_fields P k j o msg s.mst hP'
      exact hRecvValid prep hVP.1 hVP.2 hF.2.2.2.2.2.2
  | recvNoOPK k j l msg =>
    dsimp only [isAuthSendQuery]; simp only [↓reduceIte, Nat.add_zero]
    cases hP' : prepareAuthM5RecvNoOPKPure false P k j l msg s.mst with
    | none => intro x hx; simp at hx; subst hx; exact ⟨hV, hAdv, rfl⟩
    | some prep =>
      have hVP := prepareAuthM5RecvNoOPKPure_valid false P k j l msg s.mst hV hP'
      have hF := prepareAuthM5RecvNoOPKPure_cpa_fields P k j l msg s.mst hP'
      exact hRecvValid prep hVP.1 hVP.2 hF.2.2.2.2.2.2
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    exact hOtherCase _ (by simp [isAuthSendQuery]) (by simp [isAuthRecvQuery])

private theorem simulateQ_cpaNormalStepPrim (S : Setup) (P : Primitives) (idx : Nat)
    (bChal : Bool) (mkChal? : Option MessageKeys) (q : AuthQuery S) (s : AuthM5CpaState S)
    (hV : ValidAuthM5 S P s.mst) (hAdv : ValidAdvKeysPow8 P s.mst.hyb.base.advKeys)
    (hNe : isAuthSendQuery (.inr q) → s.sendCount ≠ idx) :
    simulateQ (primBaseImpl P) (cpaNormalStepPrim S idx q s) =
      authM5CpaStep S P idx bChal mkChal? q s := by
  have hCacheSelf : cacheAuthAdvKeysM5 P s.mst = s.mst :=
    cacheAuthAdvKeysM5_eq_self_cpa P s.mst hAdv
  have hSend : ∀ (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
      (hNe' : s.sendCount ≠ idx),
      simulateQ (primBaseImpl P)
        (prepareAuthM5SendPrim false (decide (s.sendCount < idx)) S sid u bundle m0 m1 s.mst >>= fun p? =>
          match p? with
          | none => pure (.noneResp, { s with sendCount := s.sendCount + 1 })
          | some p => finishPreparedSendCpaNormalPrim p s) =
      authM5CpaSendPure S P idx bChal mkChal? sid u bundle m0 m1 s := by
    intro sid u bundle m0 m1 hNe'
    unfold authM5CpaSendPure; dsimp only
    have hBeqF : (s.sendCount == idx) = false := beq_false_of_ne hNe'
    have hIdEq : decide (s.sendCount < idx) =
        (if s.sendCount < idx then true else if s.sendCount == idx then !bChal else false) := by
      rw [hBeqF]; by_cases h : s.sendCount < idx <;> simp [h]
    rw [← hIdEq, simulateQ_bind,
      simulateQ_prepareAuthM5SendPrim false (decide (s.sendCount < idx)) S P sid u bundle m0 m1 s.mst hV hAdv]
    refine bind_congr fun p? => ?_
    cases p? with
    | none => simp [simulateQ_pure]
    | some p =>
      unfold finishPreparedSendCpaNormalPrim
      rw [simulateQ_bind, simulateQ_sampleCkCpaPrim]
      refine bind_congr fun ckPair => ?_
      rw [simulateQ_bind, simulateQ_primQ_spqrInitSend_m5, pure_bind]
      cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
      | none => simp [simulateQ_pure]
      | some sp =>
        rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
        rw [hBeqF, Bool.and_false]
        simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind]
        have hMk : simulateQ (primBaseImpl P)
            (if p.isIdealSend then embedUnif sampleMessageKeys80 else primQ (.deriveMsgKeys ckPair.1 spqrSalt?)) =
            (if p.isIdealSend then sampleMessageKeys80 else pure (P.deriveMsgKeys ckPair.1 spqrSalt?)) := by
          cases p.isIdealSend
          · simp only [Bool.false_eq_true, ↓reduceIte]; rw [simulateQ_primQ_deriveMsgKeys_m5]
          · simp only [↓reduceIte, simulateQ_embedUnif]
        rw [hMk]; refine bind_congr fun mk => ?_
        rw [simulateQ_primQ_aeadEnc_m5, pure_bind, simulateQ_pure]
  have hRecvSim : ∀ (prep : PreparedAuthM5Recv S),
      ValidAuthM5 S P { hyb := prep.hstDec } →
      prep.isUncorruptedHonestSender = (match findHonestPrincipal P prep.hstDec.base.principals prep.msg.hdr.ikAPk with
        | some (_, sEntry) => !sEntry.corrupted | none => false) →
      prep.matchedSess? = prep.hstDec.idealSessions.find?
        (matchIdealAuthHandshake P prep.kEntry.ikAPk prep.bEntry.spkPk prep.opkPk? prep.bEntry.pqspkPk prep.msg.hdr) →
      prep.sameEph = (match prep.matchedSess? with
        | some s0 => P.pow8 prep.msg.ephAPk == P.pow8 s0.ephAPk | none => false) →
      prep.dhRatchet = P.x25519 prep.bEntry.spkSk prep.msg.ephAPk →
      prep.ad = firstMsgAD prep.msg.hdr.ikAPk prep.kEntry.ikAPk prep.msg.ephAPk prep.msg.pqRatchetMsg →
      prep.tag.hstDec = prep.hstDec →
      simulateQ (primBaseImpl P)
        (evalAuthM5RecvScheduleForcedNonePrim { s.mst with hyb := prep.hstDec } prep >>= fun sr =>
          prep.tag.finishPrim false sr >>= fun res => pure (res.1, { s with mst := authM5EraseEvents res.2 })) =
      (evalAuthM5RecvSchedule .g4_fn P { s.mst with hyb := prep.hstDec }
        prep.kEntry prep.bEntry prep.opkPk? prep.secrets prep.msg >>= fun sr =>
        let (resp, mst') := prep.tag.finishPure false P sr
        pure (resp, { s with mst := authM5EraseEvents mst' })) := by
    intro prep hVP h1 h2 h3 h4 h5 h6
    rw [simulateQ_bind, simulateQ_evalAuthM5RecvScheduleForcedNonePrim .g4_fn rfl rfl rfl P
      { s.mst with hyb := prep.hstDec } prep h1 h2 h3 h4 h5]
    refine bind_congr fun sr => ?_
    rw [simulateQ_bind, simulateQ_authM5RecvTag_finishPrim false P prep.tag sr
      (by rw [h6]; exact hVP.principals_le)
      (by rw [h6]; exact Nat.le_trans hVP.sentOPKEvents_le (by have := hVP.sum_lengths_le; omega))
      (by rw [h6]; exact Nat.le_trans hVP.sentNoOPKEvents_le (by have := hVP.sum_lengths_le; omega)),
      pure_bind, simulateQ_pure]
  have hOtherSim : ∀ (qO : AuthQuery S),
      ¬ isAuthSendQuery (.inr qO) → ¬ isAuthRecvQuery (.inr qO) →
      simulateQ (primBaseImpl P) (stepAuthM5OtherPrim false S qO s.mst >>= fun res =>
        pure (res.1, { s with mst := res.2 })) =
      ((pqxdhAuthImpl1KeyG true false S P qO).run s.mst.hyb.base >>= fun r =>
        pure (r.1, { s with mst := cacheAuthAdvKeysM5 P { s.mst with hyb := { s.mst.hyb with base := r.2 } } })) := by
    intro qO hNS hNR
    have hO := simulateQ_stepAuthM5OtherPrim false P .g4_fn qO s.mst ⟨hNS, hNR⟩
    rw [hCacheSelf] at hO; rw [simulateQ_bind, hO, bind_map_left]
    have hStepEq : authM5Step .g4_fn false S P qO s.mst =
        ((pqxdhAuthImpl1KeyG true false S P qO).run s.mst.hyb.base >>= fun r =>
          pure (r.1, { s.mst with hyb := { s.mst.hyb with base := r.2 } })) := by
      unfold authM5Step; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      cases qO with
      | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hNS trivial)
      | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hNR trivial)
      | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
      | roQuery _ | roRootQuery _ _ | revealDhSecrets => rfl
    rw [hStepEq, bind_assoc]
    exact bind_congr fun r => by simp only [pure_bind, Prod.map, id_eq, simulateQ_pure]
  unfold cpaNormalStepPrim authM5CpaStep
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only; split
    · simp only [simulateQ_pure]
    · exact hSend _ u bundle m0 m1 (hNe trivial)
  | recvOPK k j o msg =>
    dsimp only; rw [simulateQ_bind, simulateQ_prepareAuthM5RecvOPKPrim false S P k j o msg s.mst hV hAdv]
    cases hP' : prepareAuthM5RecvOPKPure false P k j o msg s.mst with
    | none => simp [simulateQ_pure]
    | some prep =>
      have hVP := prepareAuthM5RecvOPKPure_valid false P k j o msg s.mst hV hP'
      obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := prepareAuthM5RecvOPKPure_cpa_fields P k j o msg s.mst hP'
      rw [pure_bind]; exact hRecvSim prep hVP.2 h1 h2 h3 h4 h5 h6
  | recvNoOPK k j l msg =>
    dsimp only; rw [simulateQ_bind, simulateQ_prepareAuthM5RecvNoOPKPrim false S P k j l msg s.mst hV hAdv]
    cases hP' : prepareAuthM5RecvNoOPKPure false P k j l msg s.mst with
    | none => simp [simulateQ_pure]
    | some prep =>
      have hVP := prepareAuthM5RecvNoOPKPure_valid false P k j l msg s.mst hV hP'
      obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := prepareAuthM5RecvNoOPKPure_cpa_fields P k j l msg s.mst hP'
      rw [pure_bind]; exact hRecvSim prep hVP.2 h1 h2 h3 h4 h5 h6
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    exact hOtherSim _ (by simp [isAuthSendQuery]) (by simp [isAuthRecvQuery])

private theorem simulateQ_runCpaChoose_then_dist (S : Setup) (P : Primitives)
    (qTot idx : Nat) (secb bChal : Bool) (mkChal : MessageKeys)
    (oa : OracleComp (unifSpec + authSpec S) Bool) :
    let implEager : QueryImpl (authSpec S) (StateT (AuthM5CpaState S) ProbComp) :=
      fun q => StateT.mk (authM5CpaStep S P idx bChal (some mkChal) q)
    let fullEager :=
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5CpaState S) ProbComp) + implEager
    ∀ (n : Nat) (hn : n ≤ qTot) (hB : OracleComp.IsQueryBoundP oa (fun q => isGameQuery q = true) n)
      (s : AuthM5CpaState S),
      ValidAuthM5 S P s.mst →
      ValidAdvKeysPow8 P s.mst.hyb.base.advKeys →
      (simulateQ (primBaseImpl P) (runCpaChooseM5 S qTot idx secb oa n hn hB s) >>= fun r =>
        if r.2.1.length != r.2.2.1.length then $ᵗ Bool
        else
          let ct := P.aeadEnc mkChal r.1 (if bChal then r.2.2.1 else r.2.1)
          simulateQ (primBaseImpl P) (cpaDistM5Prim S qTot r.2.2.2 (some ct))) =
      ((simulateQ fullEager oa).run s >>= fun x => finalizeAuthM5 S P false secb x.1 x.2.mst) := by
  intro implEager fullEager
  induction oa using OracleComp.inductionOn with
  | pure b' =>
    intro n hn hB s hV _
    change (simulateQ (primBaseImpl P) (pure ([], [], [], AuthM5CpaAdvState.done secb b' s.mst)) >>= _) = _
    simp only [simulateQ_pure, pure_bind, List.length_nil, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, cpaDistM5Prim, StateT.run_pure]
    exact simulateQ_finalizeAuthM5Prim S P false secb b' s.mst hV
  | query_bind q mx ih =>
    intro n hn hB s hV hAdv
    rcases q with uq | gq
    · change (simulateQ (primBaseImpl P) (embedUnif _ >>= fun u =>
        runCpaChooseM5 S qTot idx secb (mx u) n hn _ s) >>= _) = _
      simp only [fullEager, simulateQ_bind, simulateQ_embedUnif, bind_assoc, StateT.run_bind]
      simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
        OracleQuery.cont_mk, OracleQuery.input_mk, id_map, QueryImpl.liftTarget_apply,
        StateT.run_monadLift, monadLift_self, QueryImpl.ofLift_apply, bind_assoc, pure_bind]
      exact bind_congr fun u => ih u n hn _ s hV hAdv
    · have hB' := hB; rw [isQueryBoundP_query_bind_iff] at hB'
      have hCont : ∀ u, OracleComp.IsQueryBoundP (mx u) (fun q => isGameQuery q = true) (n - 1) := by
        intro u; have h := hB'.2 u; simp only [isGameQuery, ↓reduceIte] at h; exact h
      change (simulateQ (primBaseImpl P) (cpaChooseStepPrim S idx gq s >>= fun res => _) >>= _) = _
      rw [simulateQ_bind, bind_assoc]
      simp only [fullEager, simulateQ_bind, StateT.run_bind, bind_assoc]
      simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
        OracleQuery.cont_mk, OracleQuery.input_mk, id_map]
      have hRunE : (implEager gq).run s = authM5CpaStep S P idx bChal (some mkChal) gq s := rfl
      rw [hRunE]
      have hNonTarget : (isAuthSendQuery (.inr gq) → s.sendCount ≠ idx) →
          simulateQ (primBaseImpl P) (cpaChooseStepPrim S idx gq s) =
            Sum.inl <$> authM5CpaStep S P idx bChal (some mkChal) gq s := by
        intro hNe
        have hEq : cpaChooseStepPrim S idx gq s = Sum.inl <$> cpaNormalStepPrim S idx gq s := by
          cases gq with
          | sendOPK _ _ _ _ _ =>
            unfold cpaChooseStepPrim; rw [beq_false_of_ne (hNe trivial)]; rfl
          | sendNoOPK _ _ _ _ _ =>
            unfold cpaChooseStepPrim; rw [beq_false_of_ne (hNe trivial)]; rfl
          | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
          | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets => rfl
        rw [hEq, simulateQ_map, simulateQ_cpaNormalStepPrim S P idx bChal (some mkChal) gq s hV hAdv hNe]
      by_cases hHit : isAuthSendQuery (.inr gq) ∧ s.sendCount = idx
      · rcases hHit with ⟨hIsSend, hEqIdx⟩
        have hSendCase : ∀ (sid : SessionId S) (hSid : IsSendSessionId S sid) (u : Fin S.N_id)
            (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
            (hLhs : cpaChooseStepPrim S idx gq s = tryPauseSendCpaPrim S idx sid u bundle m0 m1 s)
            (hRhs : authM5CpaStep S P idx bChal (some mkChal) gq s =
              authM5CpaSendPure S P idx bChal (some mkChal) sid u bundle m0 m1 s),
            (simulateQ (primBaseImpl P) (cpaChooseStepPrim S idx gq s) >>= fun res =>
              simulateQ (primBaseImpl P) (match res with
                | .inl (resp, s') => runCpaChooseM5 S qTot idx secb (mx resp) (n - 1) (by omega) (hCont resp) s'
                | .inr (ad, m0', m1', pd) => pure (ad, m0', m1', .paused secb idx pd s mx (fun u => (hCont u).mono (by omega)))) >>=
              fun r => if r.2.1.length != r.2.2.1.length then $ᵗ Bool
                else simulateQ (primBaseImpl P) (cpaDistM5Prim S qTot r.2.2.2
                  (some (P.aeadEnc mkChal r.1 (if bChal then r.2.2.1 else r.2.1))))) =
            (authM5CpaStep S P idx bChal (some mkChal) gq s >>= fun x =>
              (simulateQ fullEager (mx x.1)).run x.2 >>= fun y => finalizeAuthM5 S P false secb y.1 y.2.mst) := by
          intro sid hSid u bundle m0 m1 hLhs hRhs
          rw [hLhs, hRhs]
          unfold tryPauseSendCpaPrim authM5CpaSendPure; dsimp only
          have hIdChal : (if s.sendCount < idx then true else if s.sendCount == idx then !bChal else false) = !bChal := by
            rw [hEqIdx]; simp
          rw [hIdChal, simulateQ_bind,
            simulateQ_prepareAuthM5SendPrim false false S P sid u bundle m0 m1 s.mst hV hAdv]
          -- Note `prepareAuthM5SendPure false false` and `prepareAuthM5SendPure false (!bChal)`
          -- produce the exact same record except `msgPlain` when `isFreshPeer = true` and `bChal = false`.
          have hPrepRel :
              prepareAuthM5SendPure false (!bChal) P sid u bundle m0 m1 s.mst =
              (Option.map (fun p : PreparedAuthM5Send S =>
                { p with msgPlain := if p.isFreshPeer && !bChal then p.m0 else p.msgPlain })) <$>
                prepareAuthM5SendPure false false P sid u bundle m0 m1 s.mst := by
            unfold prepareAuthM5SendPure
            cases (m0.length != m1.length)
            · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
              cases s.mst.hyb.base.usedSendSessions.contains sid
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases s.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
                | none => simp [map_pure]
                | some pu =>
                  rcases pu with ⟨_, uEntry⟩; dsimp only
                  cases hPeer : findHonestPrincipal P s.mst.hyb.base.principals bundle.ikB with
                  | none =>
                    dsimp only; cases (!false && (m0 != m1))
                    · simp only [Bool.false_eq_true, ↓reduceIte]
                      cases koskBundleOk P s.mst.hyb.base.principals s.mst.hyb.base.spkBundles
                          s.mst.hyb.base.opkEntries s.mst.hyb.base.advKeys bundle
                      · simp [map_pure]
                      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, map_bind]
                        refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
                        cases (P.sigVerify _ _ _ && P.sigVerify _ _ _)
                        · simp [map_pure]
                        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                          cases P.kemEncaps _ _ with
                          | none => simp [map_pure]
                          | some km =>
                            rcases km with ⟨_, _⟩; simp only [map_bind]
                            refine bind_congr fun _ => bind_congr fun _ => ?_
                            simp [map_pure]
                    · simp [map_pure]
                  | some pe =>
                    rcases pe with ⟨_, pEntry⟩; dsimp only
                    cases (!!pEntry.corrupted && (m0 != m1))
                    · simp only [Bool.false_eq_true, ↓reduceIte]
                      cases koskBundleOk P s.mst.hyb.base.principals s.mst.hyb.base.spkBundles
                          s.mst.hyb.base.opkEntries s.mst.hyb.base.advKeys bundle
                      · simp [map_pure]
                      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, map_bind]
                        refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
                        cases (P.sigVerify _ _ _ && P.sigVerify _ _ _)
                        · simp [map_pure]
                        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                          cases P.kemEncaps _ _ with
                          | none => simp [map_pure]
                          | some km =>
                            rcases km with ⟨_, _⟩; simp only [map_bind]
                            refine bind_congr fun _ => bind_congr fun _ => ?_
                            simp only [map_pure, Option.map_some]
                            by_cases hC : pEntry.corrupted = true <;> cases bChal <;> simp [hC]
                    · simp [map_pure]
              · simp [map_pure]
            · simp [map_pure]
          rw [hPrepRel, bind_map_left]
          simp only [bind_assoc]
          refine bind_congr_of_support _ _ _ (fun p? hp? => ?_)
          cases p? with
          | none =>
            simp only [Option.map_none, simulateQ_pure, pure_bind]
            exact ih .noneResp (n - 1) (by omega) (hCont .noneResp) _ hV hAdv
          | some p =>
            obtain ⟨hPSid, hNotUsed⟩ :=
              prepareAuthM5SendPure_notUsed false false P sid u bundle m0 m1 s.mst hp?
            have hLenM : p.m0.length = p.msgPlain.length := by
              have hIf : ∀ {α : Type} (c : Bool) (t e : ProbComp α) (y : α),
                  y ∈ support (if c = true then t else e) → y ∈ support t ∨ y ∈ support e := by
                intro _ c t e y hy; cases c <;> simp at hy <;> [exact Or.inr hy; exact Or.inl hy]
              unfold prepareAuthM5SendPure at hp?; dsimp only at hp?
              simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hp?
              by_cases hL : (m0.length != m1.length) = true
              · simp [hL] at hp?
              have hEqL : m0.length = m1.length := by
                revert hL; simp [bne_iff_ne]
              simp only [hL, Bool.false_eq_true, ↓reduceIte] at hp?
              rcases hIf _ _ _ _ hp? with hp? | hp?; · simp at hp?
              cases hU : s.mst.hyb.base.principals.find? _ <;> rw [hU] at hp?; · simp at hp?
              dsimp only at hp?
              rcases hIf _ _ _ _ hp? with hp? | hp?; · simp at hp?
              rcases hIf _ _ _ _ hp? with hp? | hp?; · simp at hp?
              simp only [MonadAttach.mem_support_bind] at hp?
              rcases hp? with ⟨_, _, _, _, _, _, _, _, hp?⟩
              rcases hIf _ _ _ _ hp? with hp? | hp?; · simp at hp?
              cases hK : P.kemEncaps _ _ <;> rw [hK] at hp?; · simp at hp?
              dsimp only at hp?; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hp?
              rcases hp? with ⟨_, _, _, _, hEqP⟩
              cases Option.some.inj hEqP
              dsimp only; split_ifs <;> simp [hEqL]
            simp only [Option.map_some, simulateQ_bind, bind_assoc]
            rw [simulateQ_sampleCkCpaPrim]
            refine bind_congr fun ckPair => ?_
            rw [simulateQ_primQ_spqrInitSend_m5, pure_bind]
            cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
            | none =>
              simp only [simulateQ_pure, pure_bind]
              exact ih .noneResp (n - 1) (by omega) (hCont .noneResp) _
                (hV.withCaches _ _ _ _) hAdv
            | some sp =>
              rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
              rw [hEqIdx, beq_self_eq_true, Bool.and_true]
              cases hFr : p.isFreshPeer
              · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, bind_assoc]
                have hMk : simulateQ (primBaseImpl P)
                    (if p.isIdealSend then embedUnif sampleMessageKeys80 else primQ (.deriveMsgKeys ckPair.1 spqrSalt?)) =
                    (if p.isIdealSend then sampleMessageKeys80 else pure (P.deriveMsgKeys ckPair.1 spqrSalt?)) := by
                  cases p.isIdealSend
                  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [simulateQ_primQ_deriveMsgKeys_m5]
                  · simp only [↓reduceIte, simulateQ_embedUnif]
                rw [hMk]
                refine bind_congr fun mk => ?_
                rw [simulateQ_primQ_aeadEnc_m5, pure_bind, simulateQ_pure, pure_bind]
                have hVf : ValidAuthM5 S P
                    (finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? false p.isIdealSend
                      p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
                      p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 ckPair.1 ckPair.2
                      spqrSalt? pqRatchetMsg default
                      (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg)
                      (P.aeadEnc mk (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg) p.msgPlain)
                      [] p.roCache' p.rootRoCache' s.mst).2 := by
                  rw [finishAuthM5SendNoP_eq P]
                  apply ValidAuthM5.finishSend hV p.sid (hPSid ▸ hSid) (hPSid ▸ hNotUsed)
                have hAdv' : ValidAdvKeysPow8 P
                    (finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? false p.isIdealSend
                      p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
                      p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 ckPair.1 ckPair.2
                      spqrSalt? pqRatchetMsg default
                      (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg)
                      (P.aeadEnc mk (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg) p.msgPlain)
                      [] p.roCache' p.rootRoCache' s.mst).2.hyb.base.advKeys := by
                  unfold finishAuthM5SendNoP; dsimp only; cases p.peerPrincipal?.isSome <;> exact hAdv
                exact ih _ (n - 1) (by omega) (hCont _) _ (validAuthM5_eraseCpaFields hVf) hAdv'
              · simp only [↓reduceIte, Bool.true_and, simulateQ_pure, pure_bind, hLenM,
                  bne_self_eq_false, Bool.false_eq_true, cpaDistM5Prim, Option.getD_some]
                have hMsgEq : (if bChal = true then p.msgPlain else p.m0) =
                    (if (!bChal) = true then p.m0 else p.msgPlain) := by cases bChal <;> rfl
                rw [hMsgEq, simulateQ_bind, simulateQ_runWithPrimStepM5]
                let aeadCt := P.aeadEnc mkChal
                  (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg)
                  (if (!bChal) = true then p.m0 else p.msgPlain)
                let res0 := finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? true p.isIdealSend
                  p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
                  p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 ckPair.1 ckPair.2
                  spqrSalt? pqRatchetMsg default
                  (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg) aeadCt []
                  p.roCache' p.rootRoCache' s.mst
                let s' : AuthM5CpaState S :=
                  { mst := authM5EraseEvents res0.2, sendCount := idx + 1 }
                have hV' : ValidAuthM5 S P s'.mst := by
                  refine validAuthM5_eraseCpaFields ?_
                  dsimp only [res0]; rw [finishAuthM5SendNoP_eq P]
                  apply ValidAuthM5.finishSend hV p.sid (hPSid ▸ hSid) (hPSid ▸ hNotUsed)
                have hAdv' : ValidAdvKeysPow8 P s'.mst.hyb.base.advKeys := by
                  dsimp only [s', res0]; unfold finishAuthM5SendNoP; dsimp only
                  cases p.peerPrincipal?.isSome <;> exact hAdv
                -- From `s'` onward, `sendCount ≥ idx + 1 > idx`, so `cpaNormalStepPrim` matches `implEager`!
                have hAfter := simulateQ_proj_inv_obs_m5 (id : AuthM5CpaState S → AuthM5CpaState S)
                  (fun st => ValidAuthM5 S P st.mst ∧ ValidAdvKeysPow8 P st.mst.hyb.base.advKeys ∧
                    idx < st.sendCount)
                  implEager
                  (fun gq => StateT.mk (fun st => simulateQ (primBaseImpl P) (cpaNormalStepPrim S idx gq st)))
                  (fun gq st ⟨hVs, hAdvs, hGt⟩ => by
                    dsimp only [id_eq]
                    have hRun1 : (implEager gq).run st = authM5CpaStep S P idx bChal (some mkChal) gq st := rfl
                    have hRun2 : (StateT.mk (fun st => simulateQ (primBaseImpl P) (cpaNormalStepPrim S idx gq st))).run st =
                        simulateQ (primBaseImpl P) (cpaNormalStepPrim S idx gq st) := rfl
                    rw [hRun1, hRun2,
                      simulateQ_cpaNormalStepPrim S P idx bChal (some mkChal) gq st hVs hAdvs (fun _ => by omega)]
                    refine ⟨by simp, fun x hx => ?_⟩
                    obtain ⟨hVx, hAdvx, hScx⟩ :=
                      authM5CpaStep_preserves_valid S P idx bChal (some mkChal) gq st hVs hAdvs x hx
                    exact ⟨hVx, hAdvx, by omega⟩)
                  (mx res0.1) s' ⟨hV', hAdv', by simp [s']⟩
                  (fun x => finalizeAuthM5 S P false secb x.1 x.2.mst)
                  (fun x => simulateQ (primBaseImpl P) (finalizeAuthM5Prim S false secb x.1 x.2.mst))
                  (fun x ⟨hVx, _, _⟩ => simulateQ_finalizeAuthM5Prim S P false secb x.1 x.2.mst hVx)
                rw [hFr, hEqIdx]
                exact hAfter
        cases gq with
        | sendOPK u i bundle m0 m1 =>
          cases hOpk : bundle.opkB?.isNone
          · refine hSendCase (.sendOPK u i) trivial u bundle m0 m1 ?_ ?_
            · unfold cpaChooseStepPrim; simp [hEqIdx, hOpk]
            · unfold authM5CpaStep; simp [hOpk]
          · have hLhs : cpaChooseStepPrim S idx (.sendOPK u i bundle m0 m1) s =
                pure (.inl (.noneResp, { s with sendCount := s.sendCount + 1 })) := by
              unfold cpaChooseStepPrim; simp [hEqIdx, hOpk]
            have hRhs : authM5CpaStep S P idx bChal (some mkChal) (.sendOPK u i bundle m0 m1) s =
                pure (.noneResp, { s with sendCount := s.sendCount + 1 }) := by
              unfold authM5CpaStep; simp [hOpk]
            rw [hLhs, hRhs, simulateQ_pure, pure_bind, pure_bind]
            exact ih .noneResp (n - 1) (by omega) (hCont .noneResp) _ hV hAdv
        | sendNoOPK u i bundle m0 m1 =>
          cases hOpk : bundle.opkB?.isSome
          · refine hSendCase (.sendNoOPK u i) trivial u bundle m0 m1 ?_ ?_
            · unfold cpaChooseStepPrim; simp [hEqIdx, hOpk]
            · unfold authM5CpaStep; simp [hOpk]
          · have hLhs : cpaChooseStepPrim S idx (.sendNoOPK u i bundle m0 m1) s =
                pure (.inl (.noneResp, { s with sendCount := s.sendCount + 1 })) := by
              unfold cpaChooseStepPrim; simp [hEqIdx, hOpk]
            have hRhs : authM5CpaStep S P idx bChal (some mkChal) (.sendNoOPK u i bundle m0 m1) s =
                pure (.noneResp, { s with sendCount := s.sendCount + 1 }) := by
              unfold authM5CpaStep; simp [hOpk]
            rw [hLhs, hRhs, simulateQ_pure, pure_bind, pure_bind]
            exact ih .noneResp (n - 1) (by omega) (hCont .noneResp) _ hV hAdv
        | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
        | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
          exact False.elim hIsSend
      · have hNe : isAuthSendQuery (.inr gq) → s.sendCount ≠ idx := fun h1 h2 => hHit ⟨h1, h2⟩
        rw [hNonTarget hNe, bind_map_left]
        refine bind_congr_of_support _ _ _ (fun x hx => ?_)
        obtain ⟨hVx, hAdvx, _⟩ :=
          authM5CpaStep_preserves_valid S P idx bChal (some mkChal) gq s hV hAdv x hx
        exact ih x.1 (n - 1) (by omega) (hCont x.1) x.2 hVx hAdvx

private theorem authM5CpaSendPure_sendCount (S : Setup) (P : Primitives) (idx : Nat) (bChal : Bool)
    (mkChal? : Option MessageKeys) (sid : SessionId S) (u : Fin S.N_id)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes) (st : AuthM5CpaState S) :
    ∀ x ∈ support (authM5CpaSendPure S P idx bChal mkChal? sid u bundle m0 m1 st),
      x.2.sendCount = st.sendCount + 1 := by
  intro x hx
  unfold authM5CpaSendPure at hx; dsimp only at hx
  simp only [MonadAttach.mem_support_bind] at hx
  rcases hx with ⟨p?, _, hx⟩
  cases p? with
  | none => simp at hx; subst hx; rfl
  | some _ =>
    simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
    cases hS : P.spqrInitSend _ _ <;> rw [hS] at hx
    · simp at hx; subst hx; rfl
    · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨_, _, rfl⟩; rfl

private theorem authM5CpaStep_sendCount (S : Setup) (P : Primitives) (idx : Nat) (bChal : Bool)
    (mkChal? : Option MessageKeys) (gq : AuthQuery S) (st : AuthM5CpaState S) :
    ∀ x ∈ support (authM5CpaStep S P idx bChal mkChal? gq st),
      x.2.sendCount = st.sendCount + (if isAuthSendQuery (.inr gq) then 1 else 0) := by
  intro x hx
  unfold authM5CpaStep at hx
  cases gq with
  | sendOPK u i bundle m0 m1 =>
    dsimp only [isAuthSendQuery] at hx ⊢; simp only [↓reduceIte]
    cases hO : bundle.opkB?.isNone <;> rw [hO] at hx
    · exact authM5CpaSendPure_sendCount S P idx bChal mkChal? (.sendOPK u i) u bundle m0 m1 st x hx
    · simp at hx; subst hx; rfl
  | sendNoOPK u i bundle m0 m1 =>
    dsimp only [isAuthSendQuery] at hx ⊢; simp only [↓reduceIte]
    cases hO : bundle.opkB?.isSome <;> rw [hO] at hx
    · exact authM5CpaSendPure_sendCount S P idx bChal mkChal? (.sendNoOPK u i) u bundle m0 m1 st x hx
    · simp at hx; subst hx; rfl
  | recvOPK _ _ _ _ =>
    dsimp only [isAuthSendQuery] at hx ⊢; simp only [↓reduceIte, Nat.add_zero]
    cases hP' : prepareAuthM5RecvOPKPure false P _ _ _ _ st.mst <;> rw [hP'] at hx
    · simp at hx; subst hx; rfl
    · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨_, _, rfl⟩; rfl
  | recvNoOPK _ _ _ _ =>
    dsimp only [isAuthSendQuery] at hx ⊢; simp only [↓reduceIte, Nat.add_zero]
    cases hP' : prepareAuthM5RecvNoOPKPure false P _ _ _ _ st.mst <;> rw [hP'] at hx
    · simp at hx; subst hx; rfl
    · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨_, _, rfl⟩; rfl
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    dsimp only [isAuthSendQuery] at hx ⊢; simp only [↓reduceIte, Nat.add_zero]
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨_, _, rfl⟩; rfl

private theorem authM5CpaSendPure_eq_of_ne (S : Setup) (P : Primitives) (idx : Nat) (bChal : Bool)
    (mk1 mk2 : Option MessageKeys) (sid : SessionId S) (u : Fin S.N_id)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes) (st : AuthM5CpaState S)
    (hNe : st.sendCount ≠ idx) :
    authM5CpaSendPure S P idx bChal mk1 sid u bundle m0 m1 st =
      authM5CpaSendPure S P idx bChal mk2 sid u bundle m0 m1 st := by
  have hB : (st.sendCount == idx) = false := beq_false_of_ne hNe
  unfold authM5CpaSendPure; dsimp only
  refine bind_congr fun p? => ?_; cases p? with
  | none => rfl
  | some p =>
    refine bind_congr fun ck => ?_; cases P.spqrInitSend _ _ with
    | none => rfl
    | some sp => rcases sp with ⟨_, _, _⟩; dsimp only; simp [hB]

private theorem evalDist_cpaStep_defer (S : Setup) (P : Primitives) (idx : Nat) (bChal : Bool)
    (secb : Bool) (A : AuthAdversary S) :
    let implEager := fun mkChal =>
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5CpaState S) ProbComp) +
        (fun q => StateT.mk (authM5CpaStep S P idx bChal (some mkChal) q))
    let implLazy :=
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5CpaState S) ProbComp) +
        (fun q => StateT.mk (authM5CpaStep S P idx bChal none q))
    𝒟[sampleMessageKeys80 >>= fun mkChal =>
        (simulateQ (implEager mkChal) A.run).run (AuthM5CpaState.empty S secb) >>=
          fun x => finalizeAuthM5 S P false secb x.1 x.2.mst] =
      𝒟[(simulateQ implLazy A.run).run (AuthM5CpaState.empty S secb) >>=
          fun x => finalizeAuthM5 S P false secb x.1 x.2.mst] := by
  intro implEager implLazy
  have hDef := evalDist_defer_once_m5 sampleMessageKeys80
    (fun s : AuthM5CpaState S => decide (idx < s.sendCount))
    (fun _ => True)
    (fun mkChal q => StateT.mk (authM5CpaStep S P idx bChal (some mkChal) q))
    (fun q => StateT.mk (authM5CpaStep S P idx bChal none q))
    (fun mkChal gq st _ hUsed => by
      have hGt : idx < st.sendCount := by simpa using hUsed
      have hRunE : (StateT.mk (authM5CpaStep S P idx bChal (some mkChal) gq)).run st =
          authM5CpaStep S P idx bChal (some mkChal) gq st := rfl
      have hRunL : (StateT.mk (authM5CpaStep S P idx bChal none gq)).run st =
          authM5CpaStep S P idx bChal none gq st := rfl
      rw [hRunE, hRunL]
      have hEq : authM5CpaStep S P idx bChal (some mkChal) gq st =
          authM5CpaStep S P idx bChal none gq st := by
        cases gq <;> unfold authM5CpaStep <;> try rfl
        · dsimp only; split
          · rfl
          · exact authM5CpaSendPure_eq_of_ne S P idx bChal (some mkChal) none _ _ _ _ _ st (by omega)
        · dsimp only; split
          · rfl
          · exact authM5CpaSendPure_eq_of_ne S P idx bChal (some mkChal) none _ _ _ _ _ st (by omega)
      refine ⟨hEq, fun x hx => ⟨trivial, ?_⟩⟩
      have hSc := authM5CpaStep_sendCount S P idx bChal none gq st x hx
      simp [hSc]; omega)
    (fun gq st _ hUnused => by
      have hLe : st.sendCount ≤ idx := by simpa using hUnused
      by_cases hHit : isAuthSendQuery (.inr gq) ∧ st.sendCount = idx
      · right
        rcases hHit with ⟨hIsSend, hEqIdx⟩
        have hSendDefer : ∀ (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
            (hStep : ∀ mk?, authM5CpaStep S P idx bChal mk? gq st =
              authM5CpaSendPure S P idx bChal mk? sid u bundle m0 m1 st),
            (∀ (cont : AuthResponse × AuthM5CpaState S → ProbComp Bool),
              𝒟[sampleMessageKeys80 >>= fun mkC => authM5CpaStep S P idx bChal (some mkC) gq st >>= cont] =
              𝒟[authM5CpaStep S P idx bChal none gq st >>= cont]) ∧
            (∀ mkC, ∀ x ∈ support (authM5CpaStep S P idx bChal (some mkC) gq st),
              True ∧ decide (idx < x.2.sendCount) = true) ∧
            (∀ x ∈ support (authM5CpaStep S P idx bChal none gq st),
              True ∧ decide (idx < x.2.sendCount) = true) := by
          intro sid u bundle m0 m1 hStep
          refine ⟨fun cont => ?_, ?_, ?_⟩
          · simp_rw [hStep]
            unfold authM5CpaSendPure; dsimp only
            simp_rw [bind_assoc]
            rw [OracleComp.evalDist_bind_bind_swap sampleMessageKeys80
              (prepareAuthM5SendPure false (if st.sendCount < idx then true else if st.sendCount == idx then !bChal else false)
                P sid u bundle m0 m1 st.mst)]
            apply OracleComp.evalDist_bind_congr_of_support; intro p? _
            cases p? with
            | none => simp only [pure_bind]; exact OracleComp.evalDist_bind_const _ _
            | some p =>
              simp_rw [bind_assoc]
              rw [OracleComp.evalDist_bind_bind_swap sampleMessageKeys80 (sampleCkCpaPure P p.isIdealSend p.ck1_0)]
              apply OracleComp.evalDist_bind_congr_of_support; intro ckPair _
              cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
              | none => simp only [pure_bind]; exact OracleComp.evalDist_bind_const _ _
              | some sp =>
                rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
                rw [hEqIdx, beq_self_eq_true, Bool.and_true]
                cases p.isFreshPeer
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  exact OracleComp.evalDist_bind_const _ _
                · simp only [↓reduceIte, pure_bind, bind_assoc]
          · intro mkC x hx
            rw [hStep] at hx
            have hSc := authM5CpaSendPure_sendCount S P idx bChal (some mkC) sid u bundle m0 m1 st x hx
            exact ⟨trivial, by simp [hSc, hEqIdx]⟩
          · intro x hx
            rw [hStep] at hx
            have hSc := authM5CpaSendPure_sendCount S P idx bChal none sid u bundle m0 m1 st x hx
            exact ⟨trivial, by simp [hSc, hEqIdx]⟩
        cases gq with
        | sendOPK u i bundle m0 m1 =>
          cases hOpk : bundle.opkB?.isNone
          · exact hSendDefer (.sendOPK u i) u bundle m0 m1 (fun mk? => by
              unfold authM5CpaStep; simp [hOpk])
          · have hRun : ∀ mk?, (StateT.mk (authM5CpaStep S P idx bChal mk? (.sendOPK u i bundle m0 m1))).run st =
                authM5CpaStep S P idx bChal mk? (.sendOPK u i bundle m0 m1) st := fun _ => rfl
            refine ⟨fun cont => ?_, fun mkC x hx => ?_, fun x hx => ?_⟩
            · have hEq : ∀ mk?, (StateT.mk (authM5CpaStep S P idx bChal mk? (.sendOPK u i bundle m0 m1))).run st =
                  pure (.noneResp, { st with sendCount := idx + 1 }) := fun mk? => by
                rw [hRun mk?]; unfold authM5CpaStep; simp [hEqIdx, hOpk]
              simp only [hEq, pure_bind]; exact OracleComp.evalDist_bind_const _ _
            · rw [hRun (some mkC)] at hx; unfold authM5CpaStep at hx
              simp only [hOpk, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx
              subst hx; exact ⟨trivial, by simp [hEqIdx]⟩
            · rw [hRun none] at hx; unfold authM5CpaStep at hx
              simp only [hOpk, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx
              subst hx; exact ⟨trivial, by simp [hEqIdx]⟩
        | sendNoOPK u i bundle m0 m1 =>
          cases hOpk : bundle.opkB?.isSome
          · exact hSendDefer (.sendNoOPK u i) u bundle m0 m1 (fun mk? => by
              unfold authM5CpaStep; simp [hOpk])
          · have hRun : ∀ mk?, (StateT.mk (authM5CpaStep S P idx bChal mk? (.sendNoOPK u i bundle m0 m1))).run st =
                authM5CpaStep S P idx bChal mk? (.sendNoOPK u i bundle m0 m1) st := fun _ => rfl
            refine ⟨fun cont => ?_, fun mkC x hx => ?_, fun x hx => ?_⟩
            · have hEq : ∀ mk?, (StateT.mk (authM5CpaStep S P idx bChal mk? (.sendNoOPK u i bundle m0 m1))).run st =
                  pure (.noneResp, { st with sendCount := idx + 1 }) := fun mk? => by
                rw [hRun mk?]; unfold authM5CpaStep; simp [hEqIdx, hOpk]
              simp only [hEq, pure_bind]; exact OracleComp.evalDist_bind_const _ _
            · rw [hRun (some mkC)] at hx; unfold authM5CpaStep at hx
              simp only [hOpk, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx
              subst hx; exact ⟨trivial, by simp [hEqIdx]⟩
            · rw [hRun none] at hx; unfold authM5CpaStep at hx
              simp only [hOpk, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx
              subst hx; exact ⟨trivial, by simp [hEqIdx]⟩
        | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
        | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
          exact False.elim hIsSend
      · left
        have hNe : isAuthSendQuery (.inr gq) → st.sendCount ≠ idx := fun h1 h2 => hHit ⟨h1, h2⟩
        refine ⟨fun mkC => ?_, fun x hx => ⟨trivial, ?_⟩⟩
        · cases gq <;> unfold authM5CpaStep <;> try rfl
          · dsimp only; split
            · rfl
            · exact authM5CpaSendPure_eq_of_ne S P idx bChal (some mkC) none _ _ _ _ _ st (hNe trivial)
          · dsimp only; split
            · rfl
            · exact authM5CpaSendPure_eq_of_ne S P idx bChal (some mkC) none _ _ _ _ _ st (hNe trivial)
        · have hSc := authM5CpaStep_sendCount S P idx bChal none gq st x hx
          by_cases hs : isAuthSendQuery (.inr gq)
          · have hLt : st.sendCount < idx := Nat.lt_of_le_of_ne hLe (hNe hs)
            simp [hSc, hs]; omega
          · simp [hSc, hs]; omega)
    A.run (fun x => finalizeAuthM5 S P false secb x.1 x.2.mst)
  exact hDef.2 (AuthM5CpaState.empty S secb) trivial (by simp [AuthM5CpaState.empty])

private theorem prepareAuthM5SendPure_fresh_imp_ideal {S : Setup} (checkAuth idealFreshAead : Bool)
    (P : Primitives) (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (m0 m1 : Bytes) (mst : AuthM5State S) {p : PreparedAuthM5Send S}
    (hp : some p ∈ support (prepareAuthM5SendPure checkAuth idealFreshAead P sid u bundle m0 m1 mst)) :
    p.isFreshPeer = true → p.isIdealSend = true := by
  unfold prepareAuthM5SendPure at hp; dsimp only at hp
  have hIf : ∀ {α : Type} (c : Bool) (t e : ProbComp α) (y : α),
      y ∈ support (if c = true then t else e) → y ∈ support t ∨ y ∈ support e := by
    intro _ c t e y hy; cases c <;> simp at hy <;> [exact Or.inr hy; exact Or.inl hy]
  rcases hIf _ _ _ _ hp with hp | hp; · simp at hp
  rcases hIf _ _ _ _ hp with hp | hp; · simp at hp
  rcases hIf _ _ _ _ hp with hp | hp; · simp at hp
  cases hU : mst.hyb.base.principals.find? _ <;> rw [hU] at hp; · simp at hp
  dsimp only at hp
  rcases hIf _ _ _ _ hp with hp | hp; · simp at hp
  rcases hIf _ _ _ _ hp with hp | hp; · simp at hp
  simp only [MonadAttach.mem_support_bind] at hp
  rcases hp with ⟨_, _, _, _, _, _, _, _, hp⟩
  rcases hIf _ _ _ _ hp with hp | hp; · simp at hp
  cases hK : P.kemEncaps _ _ <;> rw [hK] at hp; · simp at hp
  dsimp only at hp
  simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hp
  rcases hp with ⟨_, _, _, _, hEq⟩
  cases Option.some.inj hEq
  intro hFr; dsimp only at hFr ⊢; rw [hFr]; rfl

private theorem authM5CpaStep_false_eq_succ (S : Setup) (P : Primitives) (idx : Nat)
    (q : AuthQuery S) (s : AuthM5CpaState S) :
    authM5CpaStep S P idx false none q s = authM5CpaStep S P (idx + 1) true none q s := by
  have hBool : (if s.sendCount < idx then true else if s.sendCount == idx then true else false) =
      (if s.sendCount < idx + 1 then true else if s.sendCount == idx + 1 then false else false) := by
    by_cases h1 : s.sendCount < idx
    · have h2 : s.sendCount < idx + 1 := by omega
      simp [h1, h2]
    · by_cases h2 : s.sendCount = idx
      · subst h2; simp
      · have h3 : ¬ s.sendCount < idx + 1 := by omega
        have h4 : (s.sendCount == idx) = false := beq_false_of_ne h2
        simp [h1, h3, h4]
  have hSendEq : ∀ (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes),
      authM5CpaSendPure S P idx false none sid u bundle m0 m1 s =
        authM5CpaSendPure S P (idx + 1) true none sid u bundle m0 m1 s := by
    intro sid u bundle m0 m1
    unfold authM5CpaSendPure; dsimp only
    simp only [Bool.not_false, Bool.not_true, hBool]
    refine bind_congr_of_support _ _ _ (fun p? hp? => ?_)
    cases p? with
    | none => rfl
    | some p =>
      have hImp := prepareAuthM5SendPure_fresh_imp_ideal false _ P sid u bundle m0 m1 s.mst hp?
      refine bind_congr fun ck => ?_
      cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
      | none => rfl
      | some sp =>
        rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
        have hM : (if (p.isFreshPeer && (s.sendCount == idx)) = true then sampleMessageKeys80
            else if p.isIdealSend = true then sampleMessageKeys80
            else pure (P.deriveMsgKeys ck.1 spqrSalt?)) =
            (if (p.isFreshPeer && (s.sendCount == idx + 1)) = true then sampleMessageKeys80
             else if p.isIdealSend = true then sampleMessageKeys80
             else pure (P.deriveMsgKeys ck.1 spqrSalt?)) := by
          cases hFr : p.isFreshPeer
          · simp
          · have hId := hImp hFr; cases (s.sendCount == idx) <;> cases (s.sendCount == idx + 1) <;> simp [hId]
        rw [hM]
  cases q with
  | sendOPK u i bundle m0 m1 =>
    unfold authM5CpaStep; dsimp only
    split
    · rfl
    · exact hSendEq (.sendOPK u i) u bundle m0 m1
  | sendNoOPK u i bundle m0 m1 =>
    unfold authM5CpaStep; dsimp only
    split
    · rfl
    · exact hSendEq (.sendNoOPK u i) u bundle m0 m1
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _
  | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets => rfl

private theorem eraseCpaStateM5_eq_fields {S : Setup} (P : Primitives) (mst : AuthM5State S) :
    (eraseCpaStateM5 P mst).hyb.base.principals = mst.hyb.base.principals ∧
    (eraseCpaStateM5 P mst).hyb.base.spkBundles = mst.hyb.base.spkBundles ∧
    (eraseCpaStateM5 P mst).hyb.base.opkEntries = mst.hyb.base.opkEntries ∧
    (eraseCpaStateM5 P mst).hyb.base.usedSendSessions = mst.hyb.base.usedSendSessions ∧
    (eraseCpaStateM5 P mst).hyb.base.usedRecvOPK = mst.hyb.base.usedRecvOPK ∧
    (eraseCpaStateM5 P mst).hyb.base.usedRecvNoOPK = mst.hyb.base.usedRecvNoOPK ∧
    (eraseCpaStateM5 P mst).hyb.base.seenKyberBaseKeys = mst.hyb.base.seenKyberBaseKeys ∧
    (eraseCpaStateM5 P mst).hyb.base.secb = mst.hyb.base.secb ∧
    (eraseCpaStateM5 P mst).hyb.base.roCache = mst.hyb.base.roCache ∧
    (eraseCpaStateM5 P mst).hyb.base.rootRoCache = mst.hyb.base.rootRoCache ∧
    (eraseCpaStateM5 P mst).idealRootCache = mst.idealRootCache ∧
    (eraseCpaStateM5 P mst).mkSaltCache = mst.mkSaltCache :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem koskBundleOk_eraseCpa {S : Setup} (P : Primitives) (mst : AuthM5State S)
    (bundle : PreKeyBundleInput) :
    koskBundleOk P (eraseCpaStateM5 P mst).hyb.base.principals
      (eraseCpaStateM5 P mst).hyb.base.spkBundles
      (eraseCpaStateM5 P mst).hyb.base.opkEntries
      (eraseCpaStateM5 P mst).hyb.base.advKeys bundle =
    koskBundleOk P mst.hyb.base.principals mst.hyb.base.spkBundles
      mst.hyb.base.opkEntries mst.hyb.base.advKeys bundle :=
  koskBundleOk_cacheM5 P mst.hyb.base.principals mst.hyb.base.spkBundles
    mst.hyb.base.opkEntries mst.hyb.base.advKeys bundle

private theorem koskSenderOk_eraseCpa {S : Setup} (P : Primitives) (mst : AuthM5State S)
    (ikAPk : Bytes) :
    koskSenderOk P (eraseCpaStateM5 P mst).hyb.base.principals
      (eraseCpaStateM5 P mst).hyb.base.advKeys ikAPk =
    koskSenderOk P mst.hyb.base.principals mst.hyb.base.advKeys ikAPk :=
  koskSenderOk_cacheM5 P mst.hyb.base.principals mst.hyb.base.advKeys ikAPk

private theorem find?_eraseIdeal {S : Setup} (P : Primitives) (kPk sPk : Bytes)
    (opkPk? : Option Bytes) (pqPk : Bytes) (hdr : HandshakeHdr)
    (xs : List (IdealAuthSession S)) :
    (xs.map (fun s => { s with msgPlain := [], deriveMessageKeys := default })).find?
      (matchIdealAuthHandshake P kPk sPk opkPk? pqPk hdr) =
    (xs.find? (matchIdealAuthHandshake P kPk sPk opkPk? pqPk hdr)).map
      (fun s => { s with msgPlain := [], deriveMessageKeys := default }) := by
  rw [List.find?_map]; congr 2

private theorem evalAuthM5RecvSchedule_forcedNone_eraseCpa {S : Setup} (stage : AuthM5Stage)
    (hRk : stage.idealRkSend = true) (hCk : stage.idealCkSend = true) (hFn : stage.forcedNone = true)
    (P : Primitives) (mst : AuthM5State S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg)
    (hSenderHon : ∀ s ∈ mst.hyb.idealSessions, ∃ p ∈ mst.hyb.base.principals, p.2.ikAPk = s.ikAPk) :
    (fun r =>
      (r.1.map (fun t => (t.1, t.2.1, t.2.2.1,
        if (findHonestPrincipal P mst.hyb.base.principals msg.hdr.ikAPk).isSome then [] else t.2.2.2)),
       r.2)) <$>
      evalAuthM5RecvSchedule .g4_fn P (eraseCpaStateM5 P mst) kEntry bEntry opkPk? secrets msg =
    (fun r =>
      (r.1.map (fun t => (t.1, t.2.1, t.2.2.1,
        if (findHonestPrincipal P mst.hyb.base.principals msg.hdr.ikAPk).isSome then [] else t.2.2.2)),
       r.2)) <$>
      evalAuthM5RecvSchedule stage P mst kEntry bEntry opkPk? secrets msg := by
  have hG4Rk : AuthM5Stage.g4_fn.idealRkSend = true := rfl
  have hG4Ck : AuthM5Stage.g4_fn.idealCkSend = true := rfl
  have hG4Fn : AuthM5Stage.g4_fn.forcedNone = true := rfl
  unfold evalAuthM5RecvSchedule
  simp only [eraseCpaStateM5, cacheAuthAdvKeysM5, hRk, hCk, hFn, hG4Rk, hG4Ck, hG4Fn, ↓reduceIte, find?_eraseIdeal]
  cases hM : mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | some s =>
    have hsMem : s ∈ mst.hyb.idealSessions := List.mem_of_find?_eq_some hM
    have hsMatch := (List.find?_eq_some_iff_append.mp hM).1
    unfold matchIdealAuthHandshake at hsMatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hsMatch
    have hIkPow8 : P.pow8 msg.hdr.ikAPk = P.pow8 s.ikAPk := hsMatch.1.1.1.1.1.1
    obtain ⟨⟨pIdx, pEntry⟩, hpMem, hpIk⟩ := hSenderHon s hsMem
    have hFpSome : (findHonestPrincipal P mst.hyb.base.principals msg.hdr.ikAPk).isSome = true := by
      unfold findHonestPrincipal
      exact List.find?_isSome.mpr ⟨(pIdx, pEntry), hpMem, beq_iff_eq.mpr (by rw [hpIk, hIkPow8])⟩
    simp only [Option.map_some, hFpSome, ↓reduceIte]
    cases (P.pow8 msg.ephAPk == P.pow8 s.ephAPk)
    · simp only [Bool.false_eq_true, ↓reduceIte, map_bind, map_pure, Option.map_none]
    · simp only [↓reduceIte, pure_bind]
      cases P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
      | none => simp only [map_pure, Option.map_none]
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩; dsimp only
        cases (sameSaltKey spqrSalt? s.spqrSalt? &&
            firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg == s.ad &&
            msg.aeadCt == s.aeadCt) <;>
          simp only [↓reduceIte, Bool.false_eq_true, map_pure, Option.map_some, Option.map_none]
  | none => rfl

private theorem authM5Step_preserves_senderHon (stage : AuthM5Stage) (checkAuth : Bool)
    (S : Setup) (P : Primitives) (q : AuthQuery S) (mst : AuthM5State S)
    (hSenderHon : ∀ s ∈ mst.hyb.idealSessions, ∃ p ∈ mst.hyb.base.principals, p.2.ikAPk = s.ikAPk) :
    ∀ x ∈ support (authM5Step stage checkAuth S P q mst),
      ∀ s ∈ x.2.hyb.idealSessions, ∃ p ∈ x.2.hyb.base.principals, p.2.ikAPk = s.ikAPk := by
  cases hWon : (checkAuth && mst.hyb.base.hasWonAuth)
  swap
  · unfold authM5Step; simp only [hWon, ↓reduceIte, support_pure, Set.mem_singleton_iff]
    intro x hx; subst hx; exact hSenderHon
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
    unfold authM5Step; simp only [hWon, Bool.false_eq_true, ↓reduceIte]
    split; · intro x hx; simp at hx; subst hx; exact hSenderHon
    intro x hx
    rcases mem_support_authM5SendStep_cases stage S P _ _ _ _ _ mst x hx with
      rfl | ⟨_, _, rfl⟩ | ⟨uIdx, uEntry, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hU, rfl⟩
    · exact hSenderHon
    · exact hSenderHon
    · have huMem : (uIdx, uEntry) ∈ mst.hyb.base.principals := List.mem_of_find?_eq_some hU
      have hMemIf : ∀ (c : Bool) (a s : IdealAuthSession S) (l : List (IdealAuthSession S)),
          s ∈ (if c = true then a :: l else l) → s = a ∨ s ∈ l := fun c a s l h => by
        cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons] at h <;> tauto
      unfold finishAuthM5Send; dsimp only
      cases (findHonestPrincipal P mst.hyb.base.principals _).isSome <;>
        (intro s hs; dsimp at hs; rcases hMemIf _ _ _ _ hs with rfl | hOld
         · exact ⟨(uIdx, uEntry), huMem, rfl⟩
         · exact hSenderHon s hOld)
  | recvOPK k j o msg =>
    unfold authM5Step; simp only [hWon, Bool.false_eq_true, ↓reduceIte]
    repeat (split; · intro x hx; simp at hx; subst hx; exact hSenderHon)
    cases mst.hyb.base.principals.find? _ <;> [ (intro x hx; simp at hx; subst hx; exact hSenderHon); skip ]
    cases mst.hyb.base.spkBundles.find? _ <;> [ (intro x hx; simp at hx; subst hx; exact hSenderHon); skip ]
    cases mst.hyb.base.opkEntries.find? _ <;> [ (intro x hx; simp at hx; subst hx; exact hSenderHon); skip ]
    dsimp only; repeat (split; · intro x hx; simp at hx; subst hx; exact hSenderHon)
    cases P.kemDecaps _ _ <;> [ (intro x hx; simp at hx; subst hx; exact hSenderHon); skip ]
    intro x hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨res?, _, _, _, _⟩, _, rfl⟩
    unfold finishAuthM5RecvOPK; dsimp only
    cases res? with
    | none => exact hSenderHon
    | some _ => cases findHonestPrincipal P mst.hyb.base.principals msg.hdr.ikAPk with
      | none => exact hSenderHon | some _ => dsimp only; split <;> exact hSenderHon
  | recvNoOPK k j l msg =>
    unfold authM5Step; simp only [hWon, Bool.false_eq_true, ↓reduceIte]
    repeat (split; · intro x hx; simp at hx; subst hx; exact hSenderHon)
    cases mst.hyb.base.principals.find? _ <;> [ (intro x hx; simp at hx; subst hx; exact hSenderHon); skip ]
    cases mst.hyb.base.spkBundles.find? _ <;> [ (intro x hx; simp at hx; subst hx; exact hSenderHon); skip ]
    dsimp only; split; · intro x hx; simp at hx; subst hx; exact hSenderHon
    cases P.kemDecaps _ _ <;> [ (intro x hx; simp at hx; subst hx; exact hSenderHon); skip ]
    intro x hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨res?, _, _, _, _⟩, _, rfl⟩
    unfold finishAuthM5RecvNoOPK; dsimp only
    cases res? with
    | none => exact hSenderHon
    | some _ => cases findHonestPrincipal P mst.hyb.base.principals msg.hdr.ikAPk with
      | none => exact hSenderHon | some _ => dsimp only; split <;> exact hSenderHon
  | initPrin u =>
    unfold authM5Step; simp only [hWon, Bool.false_eq_true, ↓reduceIte]
    intro x hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨_, st'⟩, hq, rfl⟩
    unfold pqxdhAuthImpl1KeyG at hq; rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
    by_cases hA : (mst.hyb.base.principals.any (fun (idx, _) => idx == u.val)) = true
    · simp only [hA, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq; rw [(Prod.mk.inj hq).2]; exact hSenderHon
    · simp only [Bool.eq_false_iff.mpr hA, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, pure_bind, MonadAttach.mem_support_bind, support_pure,
        Set.mem_singleton_iff] at hq
      rcases hq with ⟨_, _, hEq⟩; rw [(Prod.mk.inj hEq).2]
      exact fun s hs => let ⟨p, hp, hik⟩ := hSenderHon s hs; ⟨p, List.mem_cons_of_mem _ hp, hik⟩
  | corruptIK u =>
    unfold authM5Step; simp only [hWon, Bool.false_eq_true, ↓reduceIte]
    intro x hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨_, st'⟩, hq, rfl⟩
    unfold pqxdhAuthImpl1KeyG at hq; rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
    cases hF : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => simp only [hF, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq; rw [(Prod.mk.inj hq).2]; exact hSenderHon
    | some _ =>
      simp only [hF, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hq
      rw [(Prod.mk.inj hq).2]
      intro s hs; obtain ⟨⟨idx0, e0⟩, hp, hik⟩ := hSenderHon s hs
      exact ⟨_, List.mem_map.mpr ⟨(idx0, e0), hp, rfl⟩, by dsimp only; split_ifs <;> exact hik⟩
  | genSPK u j =>
    unfold authM5Step; simp only [hWon, Bool.false_eq_true, ↓reduceIte]
    intro x hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨_, st'⟩, hq, rfl⟩
    unfold pqxdhAuthImpl1KeyG at hq; rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
    by_cases hA : (mst.hyb.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))) = true
    · simp only [hA, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq; rw [(Prod.mk.inj hq).2]; exact hSenderHon
    · simp only [Bool.eq_false_iff.mpr hA, Bool.false_eq_true, ↓reduceIte] at hq
      cases hF : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp only [hF, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq; rw [(Prod.mk.inj hq).2]; exact hSenderHon
      | some _ =>
        simp only [hF, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hq
        rcases hq with ⟨_, _, _, _, _, _, _, _, hEq⟩; rw [(Prod.mk.inj hEq).2]; exact hSenderHon
  | genOPK u j o =>
    unfold authM5Step; simp only [hWon, Bool.false_eq_true, ↓reduceIte]
    intro x hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨_, st'⟩, hq, rfl⟩
    unfold pqxdhAuthImpl1KeyG at hq; rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
    by_cases hA : (mst.hyb.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))) = true
    · simp only [hA, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq; rw [(Prod.mk.inj hq).2]; exact hSenderHon
    · simp only [Bool.eq_false_iff.mpr hA, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
        StateT.run_pure, pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hq
      rcases hq with ⟨_, _, hEq⟩; rw [(Prod.mk.inj hEq).2]; exact hSenderHon
  | registerKey sk =>
    unfold authM5Step; simp only [hWon, Bool.false_eq_true, ↓reduceIte]
    intro x hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨_, st'⟩, hq, rfl⟩
    unfold pqxdhAuthImpl1KeyG at hq; rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
    cases hR : registerAdvKey P mst.hyb.base.advKeys sk with
    | none => simp only [hR, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq; rw [(Prod.mk.inj hq).2]; exact hSenderHon
    | some _ => simp only [hR, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hq; rw [(Prod.mk.inj hq).2]; exact hSenderHon
  | roQuery _ | roRootQuery _ _ =>
    unfold authM5Step; simp only [hWon, Bool.false_eq_true, ↓reduceIte]
    intro x hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨_, st'⟩, hq, rfl⟩
    unfold pqxdhAuthImpl1KeyG at hq
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, pure_bind,
      MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hq
    rcases hq with ⟨_, _, hEq⟩; rw [(Prod.mk.inj hEq).2]; exact hSenderHon
  | revealDhSecrets =>
    unfold authM5Step; simp only [hWon, Bool.false_eq_true, ↓reduceIte]
    intro x hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨_, st'⟩, hq, rfl⟩
    unfold pqxdhAuthImpl1KeyG at hq
    simp only [↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
      support_pure, Set.mem_singleton_iff] at hq
    rw [(Prod.mk.inj hq).2]; exact hSenderHon

private theorem authM5CpaStep_proj_stage (stage : AuthM5Stage)
    (hRk : stage.idealRkSend = true) (hCk : stage.idealCkSend = true)
    (hMk : stage.idealMkSend = true) (hFn : stage.forcedNone = true)
    (S : Setup) (P : Primitives) (cut : Nat) (q : AuthQuery S) (mst : AuthM5State S)
    (sc : Nat)
    (hIdEq : isAuthSendQuery (.inr q) →
      (if sc < cut then true else false) = stage.idealFreshAead)
    (hSenderHon : ∀ s ∈ mst.hyb.idealSessions,
      ∃ p ∈ mst.hyb.base.principals, p.2.ikAPk = s.ikAPk) :
    authM5CpaStep S P cut true none q { mst := eraseCpaStateM5 P mst, sendCount := sc } =
      Prod.map id (fun m => { mst := eraseCpaStateM5 P m, sendCount := sc + (if isAuthSendQuery (.inr q) then 1 else 0) }) <$>
        authM5Step stage false S P q mst := by
  have hSend : ∀ (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
      (hId : (if sc < cut then true else false) = stage.idealFreshAead),
      authM5CpaSendPure S P cut true none sid u bundle m0 m1
          { mst := eraseCpaStateM5 P mst, sendCount := sc } =
      Prod.map id (fun m => { mst := eraseCpaStateM5 P m, sendCount := sc + 1 }) <$>
        authM5SendStep stage S P sid u bundle m0 m1 mst := by
    intro sid u bundle m0 m1 hId
    unfold authM5CpaSendPure; dsimp only
    have hCondEq : (if sc < cut then true else if sc == cut then !true else false) = stage.idealFreshAead := by
      rw [← hId]; split_ifs <;> rfl
    rw [hCondEq]
    cases stage <;> try cases hFn
    all_goals (
      unfold prepareAuthM5SendPure authM5SendStep
      simp only [eraseCpaStateM5, cacheAuthAdvKeysM5, sampleCkCpaPure, authM5WithCaches, authM5EraseEvents,
        AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.idealMkSend,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, koskBundleOk_cacheM5]
      cases (m0.length != m1.length)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases mst.hyb.base.usedSendSessions.contains sid
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
          | none => simp [map_pure]
          | some pu =>
            rcases pu with ⟨_, uEntry⟩; dsimp only
            rcases Option.eq_none_or_eq_some (findHonestPrincipal P mst.hyb.base.principals bundle.ikB) with
              hPeer | ⟨pe, hPeer⟩
            · simp only [hPeer]
              cases (!false && (m0 != m1))
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases koskBundleOk P mst.hyb.base.principals mst.hyb.base.spkBundles
                    mst.hyb.base.opkEntries mst.hyb.base.advKeys bundle
                · simp [map_pure]
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, map_bind, bind_assoc]
                  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
                  cases (P.sigVerify _ _ _ && P.sigVerify _ _ _)
                  · simp [map_pure]
                  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    cases P.kemEncaps _ _ with
                    | none => simp [map_pure]
                    | some km =>
                      rcases km with ⟨_, _⟩
                      simp only [Option.isSome_none, Bool.false_and, Bool.false_or,
                        Bool.false_eq_true, ↓reduceIte, sampleSendDrKeyPure, sampleSendRkPure,
                        map_bind, bind_assoc, pure_bind]
                      refine bind_congr fun dkp => bind_congr fun rkp => ?_
                      cases P.spqrInitSend dkp.1.pqrKey _ with
                      | none => simp [map_pure]
                      | some sp =>
                        rcases sp with ⟨_, _, _⟩
                        simp only [map_pure]
                        unfold finishAuthM5SendNoP finishAuthM5Send; dsimp only; rfl
              · simp [map_pure]
            · rcases pe with ⟨_, pEntry⟩; simp only [hPeer]
              cases (!!pEntry.corrupted && (m0 != m1))
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases koskBundleOk P mst.hyb.base.principals mst.hyb.base.spkBundles
                    mst.hyb.base.opkEntries mst.hyb.base.advKeys bundle
                · simp [map_pure]
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, map_bind, bind_assoc]
                  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
                  cases (P.sigVerify _ _ _ && P.sigVerify _ _ _)
                  · simp [map_pure]
                  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    cases P.kemEncaps _ _ with
                    | none => simp [map_pure]
                    | some km =>
                      rcases km with ⟨_, _⟩
                      simp only [Option.isSome_some, Bool.true_and]
                      cases hIdS : (!pEntry.corrupted || (
                          checkBundleSpkHonIdeal P mst.hyb.base.principals mst.hyb.base.spkBundles bundle &&
                          (checkBundleProvenanceExact P mst.hyb.base.principals mst.hyb.base.spkBundles
                            mst.hyb.base.opkEntries bundle).2.2))
                      · have hCorrT : pEntry.corrupted = true := by
                          cases hC : pEntry.corrupted <;> simp [hC] at hIdS ⊢
                        simp only [hCorrT, Bool.not_true, Bool.false_and, Bool.false_eq_true,
                          ↓reduceIte, sampleSendDrKeyPure, sampleSendRkPure, map_bind, bind_assoc, pure_bind]
                        refine bind_congr fun dkp => bind_congr fun rkp => ?_
                        cases P.spqrInitSend dkp.1.pqrKey _ with
                        | none => simp [map_pure]
                        | some sp =>
                          rcases sp with ⟨_, _, _⟩
                          simp only [map_pure]
                          unfold finishAuthM5SendNoP finishAuthM5Send; dsimp only; rfl
                      · simp only [↓reduceIte, Bool.and_true, sampleSendDrKeyPure, sampleSendRkPure,
                          map_bind, bind_assoc, pure_bind]
                        refine bind_congr fun dk => bind_congr fun r => bind_congr fun c =>
                          bind_congr fun ms => bind_congr fun cn => ?_
                        cases P.spqrInitSend dk.pqrKey _ with
                        | none => simp [map_pure]
                        | some sp =>
                          rcases sp with ⟨_, _, _⟩
                          simp only [ite_self, map_bind]
                          refine bind_congr fun mk => ?_
                          simp only [map_pure]
                          unfold finishAuthM5SendNoP finishAuthM5Send; dsimp only; rfl
              · simp [map_pure]
        · simp [map_pure]
      · simp [map_pure])
  unfold authM5CpaStep authM5Step
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
    dsimp only [isAuthSendQuery]; simp only [↓reduceIte]
    split
    · simp [map_pure]
    · exact hSend _ _ _ _ _ (hIdEq trivial)
  | recvOPK k j o msg =>
    dsimp only [isAuthSendQuery]; simp only [↓reduceIte, Nat.add_zero]
    unfold prepareAuthM5RecvOPKPure; dsimp only [eraseCpaStateM5, cacheAuthAdvKeysM5]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, koskSenderOk_cacheM5]
    by_cases hG1 : (!(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
        msg.hdr.opkId? == some (UInt32.ofNat o.val) && msg.hdr.ikAPk.length == 32 &&
        msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)) = true
    · simp only [hG1, ↓reduceIte, map_pure, Prod.map, id_eq]
    simp only [hG1, Bool.false_eq_true, ↓reduceIte]
    by_cases hG2 : mst.hyb.base.usedRecvOPK.contains (k.val, j.val, o.val) = true
    · simp only [hG2, ↓reduceIte, map_pure, Prod.map, id_eq]
    simp only [hG2, Bool.false_eq_true, ↓reduceIte]
    by_cases hG3 : (!koskSenderOk P mst.hyb.base.principals mst.hyb.base.advKeys msg.hdr.ikAPk) = true
    · simp only [hG3, ↓reduceIte, map_pure, Prod.map, id_eq]
    simp only [hG3, Bool.false_eq_true, ↓reduceIte]
    cases mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
    | none => simp only [map_pure, Prod.map, id_eq]
    | some pk =>
      cases mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => simp only [map_pure, Prod.map, id_eq]
      | some pb =>
        cases mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
        | none => simp only [map_pure, Prod.map, id_eq]
        | some po =>
          dsimp only
          by_cases hC : po.2.consumed = true
          · simp only [hC, ↓reduceIte, map_pure, Prod.map, id_eq]
          simp only [hC, Bool.false_eq_true, ↓reduceIte]
          by_cases hRep : (!(checkAndMarkKyberBaseKeySeen mst.hyb.base.seenKyberBaseKeys k.val
              msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
              !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk) = true
          · simp only [hRep, ↓reduceIte, map_pure, Prod.map, id_eq]
          simp only [hRep, Bool.false_eq_true, ↓reduceIte]
          cases P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
          | none => simp only [map_pure, Prod.map, id_eq]
          | some ss =>
            dsimp only
            let mstDec : AuthM5State S := { mst with hyb := { mst.hyb with recvKemRecs :=
              (_root_.SignalPqxdh.Security.RecvKemRecord.mk k.val j.val pb.2.pqspkPk pb.2.pqspkSk msg.hdr.kemCt ss) :: mst.hyb.recvKemRecs } }
            have hSch := evalAuthM5RecvSchedule_forcedNone_eraseCpa stage hRk hCk hFn P mstDec pk.2 pb.2 (some po.2.opkPk)
              (buildSecrets (P.x25519 pb.2.spkSk msg.hdr.ikAPk) (P.x25519 pk.2.secIKA0 msg.hdr.ekAPk)
                (P.x25519 pb.2.spkSk msg.hdr.ekAPk) (some (P.x25519 po.2.opkSk msg.hdr.ekAPk)) ss) msg hSenderHon
            let erasePt : AuthM5RecvScheduleRes S → AuthM5RecvScheduleRes S := fun r =>
              (r.1.map (fun t => (t.1, t.2.1, t.2.2.1, if (findHonestPrincipal P mst.hyb.base.principals msg.hdr.ikAPk).isSome then [] else t.2.2.2)), r.2)
            let kLhs : AuthM5RecvScheduleRes S → ProbComp (AuthResponse × AuthM5CpaState S) := fun schedRes =>
              let (resp, mst') := (AuthM5RecvTag.opk k j o pk.2 pb.2 po.2
                (checkAndMarkKyberBaseKeySeen mst.hyb.base.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).2 msg
                (eraseCpaStateM5 P mstDec).hyb).finishPure false P schedRes
              pure (resp, { mst := authM5EraseEvents mst', sendCount := sc })
            have hLhsEq : (evalAuthM5RecvSchedule .g4_fn P (eraseCpaStateM5 P mstDec) pk.2 pb.2 (some po.2.opkPk)
                (buildSecrets (P.x25519 pb.2.spkSk msg.hdr.ikAPk) (P.x25519 pk.2.secIKA0 msg.hdr.ekAPk)
                  (P.x25519 pb.2.spkSk msg.hdr.ekAPk) (some (P.x25519 po.2.opkSk msg.hdr.ekAPk)) ss) msg >>= kLhs) =
                ((erasePt <$> evalAuthM5RecvSchedule .g4_fn P (eraseCpaStateM5 P mstDec) pk.2 pb.2 (some po.2.opkPk)
                  (buildSecrets (P.x25519 pb.2.spkSk msg.hdr.ikAPk) (P.x25519 pk.2.secIKA0 msg.hdr.ekAPk)
                    (P.x25519 pb.2.spkSk msg.hdr.ekAPk) (some (P.x25519 po.2.opkSk msg.hdr.ekAPk)) ss) msg) >>= kLhs) := by
              rw [bind_map_left]; refine bind_congr fun ⟨res?, _, _, _, _⟩ => ?_
              dsimp only [kLhs, erasePt]; unfold AuthM5RecvTag.finishPure finishAuthM5RecvOPK; dsimp only [eraseCpaStateM5, cacheAuthAdvKeysM5]
              cases res? with
              | none => rfl
              | some _ => cases findHonestPrincipal P mst.hyb.base.principals msg.hdr.ikAPk with
                | none => simp [authM5EraseEvents] | some ps => dsimp only; cases ps.2.corrupted <;> simp [authM5EraseEvents]
            change (evalAuthM5RecvSchedule .g4_fn P (eraseCpaStateM5 P mstDec) _ _ _ _ _ >>= kLhs) = _
            rw [hLhsEq, hSch, bind_map_left, map_bind]
            refine bind_congr fun ⟨res?, _, _, _, _⟩ => ?_
            dsimp only [kLhs, erasePt]; unfold AuthM5RecvTag.finishPure finishAuthM5RecvOPK; dsimp only [eraseCpaStateM5, cacheAuthAdvKeysM5]
            cases res? with
            | none => simp [map_pure, authM5EraseEvents, mstDec]
            | some _ => cases findHonestPrincipal P mst.hyb.base.principals msg.hdr.ikAPk with
              | none => simp [map_pure, authM5EraseEvents, mstDec] | some ps => dsimp only; cases ps.2.corrupted <;> simp [map_pure, authM5EraseEvents, mstDec]
  | recvNoOPK k j l msg =>
    dsimp only [isAuthSendQuery]; simp only [↓reduceIte, Nat.add_zero]
    unfold prepareAuthM5RecvNoOPKPure; dsimp only [eraseCpaStateM5, cacheAuthAdvKeysM5]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, koskSenderOk_cacheM5]
    by_cases hG1 : (!(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
        msg.hdr.opkId? == none && msg.hdr.ikAPk.length == 32 &&
        msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)) = true
    · simp only [hG1, ↓reduceIte, map_pure, Prod.map, id_eq]
    simp only [hG1, Bool.false_eq_true, ↓reduceIte]
    by_cases hG2 : mst.hyb.base.usedRecvNoOPK.contains (k.val, j.val, l.val) = true
    · simp only [hG2, ↓reduceIte, map_pure, Prod.map, id_eq]
    simp only [hG2, Bool.false_eq_true, ↓reduceIte]
    by_cases hG3 : (!koskSenderOk P mst.hyb.base.principals mst.hyb.base.advKeys msg.hdr.ikAPk) = true
    · simp only [hG3, ↓reduceIte, map_pure, Prod.map, id_eq]
    simp only [hG3, Bool.false_eq_true, ↓reduceIte]
    cases mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
    | none => simp only [map_pure, Prod.map, id_eq]
    | some pk =>
      cases mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => simp only [map_pure, Prod.map, id_eq]
      | some pb =>
        dsimp only
        by_cases hRep : (!(checkAndMarkKyberBaseKeySeen mst.hyb.base.seenKyberBaseKeys k.val
            msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
            !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk) = true
        · simp only [hRep, ↓reduceIte, map_pure, Prod.map, id_eq]
        simp only [hRep, Bool.false_eq_true, ↓reduceIte]
        cases P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
        | none => simp only [map_pure, Prod.map, id_eq]
        | some ss =>
          dsimp only
          let mstDec : AuthM5State S := { mst with hyb := { mst.hyb with recvKemRecs :=
            (_root_.SignalPqxdh.Security.RecvKemRecord.mk k.val j.val pb.2.pqspkPk pb.2.pqspkSk msg.hdr.kemCt ss) :: mst.hyb.recvKemRecs } }
          have hSch := evalAuthM5RecvSchedule_forcedNone_eraseCpa stage hRk hCk hFn P mstDec pk.2 pb.2 none
            (buildSecrets (P.x25519 pb.2.spkSk msg.hdr.ikAPk) (P.x25519 pk.2.secIKA0 msg.hdr.ekAPk)
              (P.x25519 pb.2.spkSk msg.hdr.ekAPk) none ss) msg hSenderHon
          let erasePt : AuthM5RecvScheduleRes S → AuthM5RecvScheduleRes S := fun r =>
            (r.1.map (fun t => (t.1, t.2.1, t.2.2.1, if (findHonestPrincipal P mst.hyb.base.principals msg.hdr.ikAPk).isSome then [] else t.2.2.2)), r.2)
          let kLhs : AuthM5RecvScheduleRes S → ProbComp (AuthResponse × AuthM5CpaState S) := fun schedRes =>
            let (resp, mst') := (AuthM5RecvTag.noOpk k j l pk.2 pb.2
              (checkAndMarkKyberBaseKeySeen mst.hyb.base.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).2 msg
              (eraseCpaStateM5 P mstDec).hyb).finishPure false P schedRes
            pure (resp, { mst := authM5EraseEvents mst', sendCount := sc })
          have hLhsEq : (evalAuthM5RecvSchedule .g4_fn P (eraseCpaStateM5 P mstDec) pk.2 pb.2 none
              (buildSecrets (P.x25519 pb.2.spkSk msg.hdr.ikAPk) (P.x25519 pk.2.secIKA0 msg.hdr.ekAPk)
                (P.x25519 pb.2.spkSk msg.hdr.ekAPk) none ss) msg >>= kLhs) =
              ((erasePt <$> evalAuthM5RecvSchedule .g4_fn P (eraseCpaStateM5 P mstDec) pk.2 pb.2 none
                (buildSecrets (P.x25519 pb.2.spkSk msg.hdr.ikAPk) (P.x25519 pk.2.secIKA0 msg.hdr.ekAPk)
                  (P.x25519 pb.2.spkSk msg.hdr.ekAPk) none ss) msg) >>= kLhs) := by
            rw [bind_map_left]; refine bind_congr fun ⟨res?, _, _, _, _⟩ => ?_
            dsimp only [kLhs, erasePt]; unfold AuthM5RecvTag.finishPure finishAuthM5RecvNoOPK; dsimp only [eraseCpaStateM5, cacheAuthAdvKeysM5]
            cases res? with
            | none => rfl
            | some _ => cases findHonestPrincipal P mst.hyb.base.principals msg.hdr.ikAPk with
              | none => simp [authM5EraseEvents] | some ps => dsimp only; cases ps.2.corrupted <;> simp [authM5EraseEvents]
          change (evalAuthM5RecvSchedule .g4_fn P (eraseCpaStateM5 P mstDec) _ _ _ _ _ >>= kLhs) = _
          rw [hLhsEq, hSch, bind_map_left, map_bind]
          refine bind_congr fun ⟨res?, _, _, _, _⟩ => ?_
          dsimp only [kLhs, erasePt]; unfold AuthM5RecvTag.finishPure finishAuthM5RecvNoOPK; dsimp only [eraseCpaStateM5, cacheAuthAdvKeysM5]
          cases res? with
          | none => simp [map_pure, authM5EraseEvents, mstDec]
          | some _ => cases findHonestPrincipal P mst.hyb.base.principals msg.hdr.ikAPk with
            | none => simp [map_pure, authM5EraseEvents, mstDec] | some ps => dsimp only; cases ps.2.corrupted <;> simp [map_pure, authM5EraseEvents, mstDec]
  | initPrin _ | genOPK _ _ _ | registerKey _ =>
    dsimp only [isAuthSendQuery]; simp only [↓reduceIte, Nat.add_zero]
    unfold pqxdhAuthImpl1KeyG registerAdvKey
    rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_get, pure_bind]
    dsimp only [eraseCpaStateM5, cacheAuthAdvKeysM5]
    split_ifs <;>
      simp [*, StateT.run_bind, StateT.run_monadLift, StateT.run_set, StateT.run_pure, map_pure, List.map_map,
          Function.comp_def]
  | genSPK u _ =>
    dsimp only [isAuthSendQuery]; simp only [↓reduceIte, Nat.add_zero]
    unfold pqxdhAuthImpl1KeyG
    rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_get, pure_bind]
    dsimp only [eraseCpaStateM5, cacheAuthAdvKeysM5]
    split_ifs
    · simp [*, StateT.run_pure, map_pure, List.map_map, Function.comp_def]
    · simp only [*]
      cases mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) <;>
        simp [StateT.run_bind, StateT.run_monadLift, StateT.run_set, StateT.run_pure, map_pure, List.map_map,
            Function.comp_def]
  | corruptIK _ =>
    dsimp only [isAuthSendQuery]; simp only [↓reduceIte, Nat.add_zero]
    unfold pqxdhAuthImpl1KeyG
    rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_get, pure_bind]
    dsimp only [eraseCpaStateM5, cacheAuthAdvKeysM5]
    split <;> simp [StateT.run_set, StateT.run_pure, map_pure, List.map_map, Function.comp_def]
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    dsimp only [isAuthSendQuery]; simp only [↓reduceIte, Nat.add_zero]
    unfold pqxdhAuthImpl1KeyG
    rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_get, pure_bind]
    dsimp only [eraseCpaStateM5, cacheAuthAdvKeysM5]
    simp [StateT.run_bind, StateT.run_monadLift, StateT.run_set, StateT.run_pure, map_pure, List.map_map,
        Function.comp_def]

private theorem authM5CpaCutExp_zero_eq_g4_fn (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    authM5CpaCutExp S P 0 A = authM5ExpWith .g4_fn false S P A := by
  unfold authM5CpaCutExp authM5ExpWith
  refine bind_congr fun secb => ?_
  exact simulateQ_proj_inv_obs_m5
    (fun p : AuthM5State S × Nat => ({ mst := eraseCpaStateM5 P p.1, sendCount := p.2 } : AuthM5CpaState S))
    (fun p => ∀ s ∈ p.1.hyb.idealSessions, ∃ pr ∈ p.1.hyb.base.principals, pr.2.ikAPk = s.ikAPk)
    (fun q => StateT.mk fun p =>
      (fun r => (r.1, (r.2, p.2 + (if isAuthSendQuery (.inr q) then 1 else 0)))) <$>
        authM5Step .g4_fn false S P q p.1)
    (fun q => StateT.mk (authM5CpaStep S P 0 true none q))
    (fun gq p hSH => by
      have hRun1 : (StateT.mk fun p : AuthM5State S × Nat =>
          (fun r => (r.1, (r.2, p.2 + (if isAuthSendQuery (.inr gq) then 1 else 0)))) <$>
            authM5Step .g4_fn false S P gq p.1).run p =
          (fun r => (r.1, (r.2, p.2 + (if isAuthSendQuery (.inr gq) then 1 else 0)))) <$>
            authM5Step .g4_fn false S P gq p.1 := rfl
      have hRun2 : (StateT.mk (authM5CpaStep S P 0 true none gq)).run
          { mst := eraseCpaStateM5 P p.1, sendCount := p.2 } =
          authM5CpaStep S P 0 true none gq { mst := eraseCpaStateM5 P p.1, sendCount := p.2 } := rfl
      rw [hRun1, hRun2, Functor.map_map]
      refine ⟨authM5CpaStep_proj_stage .g4_fn rfl rfl rfl rfl S P 0 gq p.1 p.2
        (fun _ => by simp [AuthM5Stage.idealFreshAead]) hSH, fun x hx => ?_⟩
      simp only [support_map, Set.mem_image] at hx
      rcases hx with ⟨y, hy, rfl⟩
      exact authM5Step_preserves_senderHon .g4_fn false S P gq p.1 hSH y hy)
    A.run (AuthM5State.empty S secb, 0) (fun _ h => by cases h)
    (fun x => finalizeAuthM5 S P false secb x.1 x.2.1)
    (fun x => finalizeAuthM5 S P false secb x.1 x.2.mst)
    (fun _ _ => finalizeAuthM5_false_eraseCpa P secb _ _) |>.trans
    (simulateQ_proj_inv_obs_m5 (Prod.fst : AuthM5State S × Nat → AuthM5State S)
      (fun _ => True)
      (fun q => StateT.mk fun p : AuthM5State S × Nat =>
        (fun r => (r.1, (r.2, p.2 + (if isAuthSendQuery (.inr q) then 1 else 0)))) <$>
          authM5Step .g4_fn false S P q p.1)
      (pqxdhAuthM5Impl1Key .g4_fn false S P)
      (fun gq p _ => ⟨by simp [pqxdhAuthM5Impl1Key, Functor.map_map, Prod.map], fun _ _ => trivial⟩)
      A.run (AuthM5State.empty S secb, 0) trivial
      (fun x => finalizeAuthM5 S P false secb x.1 x.2.1)
      (fun x => finalizeAuthM5 S P false secb x.1 x.2)
      (fun _ _ => rfl)).symm

private theorem authM5CpaCutExp_end_eq_g5 (S : Setup) (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    authM5CpaCutExp S P S.N_send_tot A.1 = authM5ExpWith .g5 false S P A.1 := by
  unfold authM5CpaCutExp authM5ExpWith
  refine bind_congr fun secb => ?_
  have h1 := simulateQ_proj_bound_obs_m5 isAuthSendQuery
    (fun p : AuthM5State S × Nat => ({ mst := eraseCpaStateM5 P p.1, sendCount := p.2 } : AuthM5CpaState S))
    (fun k p => (∀ s ∈ p.1.hyb.idealSessions, ∃ pr ∈ p.1.hyb.base.principals, pr.2.ikAPk = s.ikAPk) ∧
      p.2 + k ≤ S.N_send_tot)
    (fun q => StateT.mk fun p =>
      (fun r => (r.1, (r.2, p.2 + (if isAuthSendQuery (.inr q) then 1 else 0)))) <$>
        authM5Step .g5 false S P q p.1)
    (fun q => StateT.mk (authM5CpaStep S P S.N_send_tot true none q))
    (fun hle ⟨hSH, hSum⟩ => ⟨hSH, by omega⟩)
    (fun gq k p ⟨hSH, hSum⟩ hPos => by
      have hRun1 : (StateT.mk fun p : AuthM5State S × Nat =>
          (fun r => (r.1, (r.2, p.2 + (if isAuthSendQuery (.inr gq) then 1 else 0)))) <$>
            authM5Step .g5 false S P gq p.1).run p =
          (fun r => (r.1, (r.2, p.2 + (if isAuthSendQuery (.inr gq) then 1 else 0)))) <$>
            authM5Step .g5 false S P gq p.1 := rfl
      have hRun2 : (StateT.mk (authM5CpaStep S P S.N_send_tot true none gq)).run
          { mst := eraseCpaStateM5 P p.1, sendCount := p.2 } =
          authM5CpaStep S P S.N_send_tot true none gq { mst := eraseCpaStateM5 P p.1, sendCount := p.2 } := rfl
      rw [hRun1, hRun2, Functor.map_map]
      refine ⟨authM5CpaStep_proj_stage .g5 rfl rfl rfl rfl S P S.N_send_tot gq p.1 p.2
        (fun hs => by have := hPos hs; have hLt : p.2 < S.N_send_tot := by omega
                      simp [hLt, AuthM5Stage.idealFreshAead])
        hSH, fun x hx => ?_⟩
      simp only [support_map, Set.mem_image] at hx
      rcases hx with ⟨y, hy, rfl⟩
      refine ⟨authM5Step_preserves_senderHon .g5 false S P gq p.1 hSH y hy, ?_⟩
      by_cases hs : isAuthSendQuery (.inr gq)
      · have := hPos hs; simp only [hs, ↓reduceIte]; omega
      · simp only [hs, ↓reduceIte]; omega)
    A.1.run S.N_send_tot A.2.2.1
    (AuthM5State.empty S secb, 0) ⟨(fun _ h => by cases h), by omega⟩
    (fun x => finalizeAuthM5 S P false secb x.1 x.2.1)
    (fun x => finalizeAuthM5 S P false secb x.1 x.2.mst)
    (fun _ _ _ => finalizeAuthM5_false_eraseCpa P secb _ _)
  exact h1.trans (simulateQ_proj_inv_obs_m5 (Prod.fst : AuthM5State S × Nat → AuthM5State S)
    (fun _ => True)
    (fun q => StateT.mk fun p : AuthM5State S × Nat =>
      (fun r => (r.1, (r.2, p.2 + (if isAuthSendQuery (.inr q) then 1 else 0)))) <$>
        authM5Step .g5 false S P q p.1)
    (pqxdhAuthM5Impl1Key .g5 false S P)
    (fun gq p _ => ⟨by simp [pqxdhAuthM5Impl1Key, Functor.map_map, Prod.map], fun _ _ => trivial⟩)
    A.1.run (AuthM5State.empty S secb, 0) trivial
    (fun x => finalizeAuthM5 S P false secb x.1 x.2.1)
    (fun x => finalizeAuthM5 S P false secb x.1 x.2)
    (fun _ _ => rfl)).symm

private theorem evalDist_aeadIndCpaExp_m5_branch (S : Setup) (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (bChal : Bool) :
    𝒟[do
      let mk ← sampleMessageKeys80
      let (ad, m0, m1, st) ← simulateQ (primBaseImpl P) (aeadCpaReductionAuthM5_1Key S b A).choose
      if m0.length != m1.length then $ᵗ Bool
      else
        let ct := P.aeadEnc mk ad (if bChal then m1 else m0)
        simulateQ (primBaseImpl P) ((aeadCpaReductionAuthM5_1Key S b A).dist st (some ct))] =
    𝒟[sampleIndexRange S.N_send_tot >>= fun idx =>
        authM5CpaCutExp S P (if bChal then idx else idx + 1) A.1] := by
  unfold aeadCpaReductionAuthM5_1Key; dsimp only
  simp only [simulateQ_bind, simulateQ_embedUnif, bind_assoc]
  rw [OracleComp.evalDist_bind_bind_swap sampleMessageKeys80 (sampleIndexRange S.N_send_tot)]
  apply OracleComp.evalDist_bind_congr_of_support; intro idx _
  unfold authM5CpaCutExp
  rw [OracleComp.evalDist_bind_bind_swap sampleMessageKeys80 ($ᵗ Bool)]
  apply OracleComp.evalDist_bind_congr_of_support; intro secb _
  have hRun := fun mk => simulateQ_runCpaChoose_then_dist S P b.q_total idx secb bChal mk A.1.run
    b.q_total le_rfl A.2.2.2.2.2.1 (AuthM5CpaState.empty S secb)
    (validAuthM5_empty S P secb) (fun _ h => by cases h)
  have hEqEager :
      (do
        let mk ← sampleMessageKeys80
        let r ← simulateQ (primBaseImpl P)
          (runCpaChooseM5 S b.q_total idx secb A.1.run b.q_total le_rfl A.2.2.2.2.2.1
            (AuthM5CpaState.empty S secb))
        if r.2.1.length != r.2.2.1.length then $ᵗ Bool
        else
          simulateQ (primBaseImpl P)
            (cpaDistM5Prim S b.q_total r.2.2.2
              (some (P.aeadEnc mk r.1 (if bChal then r.2.2.1 else r.2.1))))) =
      (sampleMessageKeys80 >>= fun mk =>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5CpaState S) ProbComp) +
          (fun q => StateT.mk (authM5CpaStep S P idx bChal (some mk) q))) A.1.run).run
          (AuthM5CpaState.empty S secb) >>= fun x => finalizeAuthM5 S P false secb x.1 x.2.mst) :=
    bind_congr hRun
  rw [hEqEager, evalDist_cpaStep_defer S P idx bChal secb A.1]
  cases bChal
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hImpl : (fun q => StateT.mk (authM5CpaStep S P idx false none q)) =
        (fun q => StateT.mk (authM5CpaStep S P (idx + 1) true none q)) := by
      funext q; congr 1; funext s; exact authM5CpaStep_false_eq_succ S P idx q s
    rw [hImpl]
  · rfl

/-- Audit M5 `G4_fn → G5` IND-CPA hop bound. -/
theorem authM5_hop_G4_G5_le (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    |authM5Adv .g4_fn S P A.1 - authM5Adv .g5 S P A.1| ≤
      2 * (S.N_send_tot : ℝ) * (AeadIndCpa P (aeadCpaReductionAuthM5_1Key S b A)).toReal := by
  have hG4 : authM5Adv .g4_fn S P A.1 = (𝒟[authM5CpaCutExp S P 0 A.1].boolBias).toReal := by
    unfold authM5Adv authM5Exp
    rw [evalDist_authM5ExpWith_forcedNone_checkAuth .g4_fn rfl S P hP A.1,
      ← authM5CpaCutExp_zero_eq_g4_fn S P A.1]
  have hG5 : authM5Adv .g5 S P A.1 = (𝒟[authM5CpaCutExp S P S.N_send_tot A.1].boolBias).toReal := by
    unfold authM5Adv authM5Exp
    rw [evalDist_authM5ExpWith_forcedNone_checkAuth .g5 rfl S P hP A.1,
      ← authM5CpaCutExp_end_eq_g5 S P b A]
  rw [hG4, hG5]
  by_cases hN : S.N_send_tot = 0
  · rw [hN]; simp
  · have hPos : 0 < S.N_send_tot := Nat.pos_of_ne_zero hN
    refine abs_sub_boolBias_le_two_mul_of_avg_diff S.N_send_tot
      (fun i => authM5CpaCutExp S P i A.1)
      (AeadIndCpa P (aeadCpaReductionAuthM5_1Key S b A)).toReal ?_
    unfold AeadIndCpa aeadIndCpaExp
    have hCoin := evalDist_bool_coin_eq_abs_sub (fun bChal => do
      let mk ← sampleMessageKeys80
      let (ad, m0, m1, st) ← simulateQ (primBaseImpl P) (aeadCpaReductionAuthM5_1Key S b A).choose
      if m0.length != m1.length then do let coin ← $ᵗ Bool; return coin
      else
        let ct := P.aeadEnc mk ad (if bChal then m1 else m0)
        simulateQ (primBaseImpl P) ((aeadCpaReductionAuthM5_1Key S b A).dist st (some ct)))
    have hExpDist :
        𝒟[do
          let bChal ← $ᵗ Bool
          let mk ← sampleMessageKeys80
          let (ad, m0, m1, st) ← simulateQ (primBaseImpl P) (aeadCpaReductionAuthM5_1Key S b A).choose
          if m0.length != m1.length then do let coin ← $ᵗ Bool; return coin
          else
            let ct := P.aeadEnc mk ad (if bChal then m1 else m0)
            let b' ← simulateQ (primBaseImpl P) ((aeadCpaReductionAuthM5_1Key S b A).dist st (some ct))
            return (b' == bChal)] =
        𝒟[do
          let bChal ← $ᵗ Bool
          let b' ← (do
            let mk ← sampleMessageKeys80
            let (ad, m0, m1, st) ← simulateQ (primBaseImpl P) (aeadCpaReductionAuthM5_1Key S b A).choose
            if m0.length != m1.length then do let coin ← $ᵗ Bool; return coin
            else
              let ct := P.aeadEnc mk ad (if bChal then m1 else m0)
              simulateQ (primBaseImpl P) ((aeadCpaReductionAuthM5_1Key S b A).dist st (some ct)))
          return (b' == bChal)] := by
      apply OracleComp.evalDist_bind_congr_of_support; intro bChal _
      simp only [bind_assoc]
      apply OracleComp.evalDist_bind_congr_of_support; intro mk _
      apply OracleComp.evalDist_bind_congr_of_support; intro r _
      by_cases hL : (r.2.1.length != r.2.2.1.length) = true
      · simp only [hL, ↓reduceIte]
        cases bChal
        · simpa using (ProbComp.evalDist_bind_not_uniformBool (fun z => (pure z : ProbComp Bool))).symm
        · simp
      · simp only [hL, Bool.false_eq_true, ↓reduceIte]
    rw [hExpDist, hCoin,
      congrArg (fun μ => (μ {true}).toReal) (evalDist_aeadIndCpaExp_m5_branch S P b A true),
      congrArg (fun μ => (μ {true}).toReal) (evalDist_aeadIndCpaExp_m5_branch S P b A false)]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [evalDist_sampleIndexRange_bind_true S.N_send_tot hPos (fun i => authM5CpaCutExp S P i A.1),
      evalDist_sampleIndexRange_bind_true S.N_send_tot hPos (fun i => authM5CpaCutExp S P (i + 1) A.1)]

end Proofs.SignalPqxdh.Security
