/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5BadRootRecv -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC6c3 -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC2b
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC6b
import Computational.Proofs.SignalPqxdh.Security.Collisions
import Computational.Proofs.SpecLemmas.SignalPqxdh.Game

/-!
# Audit M5 Type-(b2) root-key collision invariants and RO-cache isolation (Part 2)

Defines the monotone strengthened `DH1` bad event `badAuthM5Dh1StrongLatched` (implying
`badAuthM5Dh1Latched`), the step-preserved trace invariant `AuthM5B2RunInv` (combining key-store
validity, ideal-session validity, list length budgets, 4-origin `roCache` provenance, and forward
soundness `AuthM5B2HitSoundInv`), and the reverse RO-cache isolation lemmas used in
`Auth1KeyM5BadRootRecvC.lean` to couple a fixed Type-(b2) source slot against a dummy root key.
-/

public section

set_option autoImplicit false

open scoped ENNReal
open OracleSpec OracleComp
open SignalPqxdh SignalPqxdh.Security
open Proofs.SignalPqxdh.Security.FgGapDh

namespace Proofs.SignalPqxdh.Security

/-! ## Section 1: Monotone strengthened `DH1` bad event -/

/-- Strengthened per-index `DH1` bad event requiring a non-empty (32-byte) secret key witness in
    Clauses 3–4, making the predicate monotone under state extensions. -/
@[expose] def badAuthM5Dh1StrongAt {S : Setup} (P : Primitives) (maxLen uIdx bIdx : ℕ)
    (st : AuthState S) (advRoLog : List Bytes)
    (sendRecs : List (Nat × Bytes)) (respRecs : List AuthRespRecord) : Bool :=
  match st.principals.find? (fun (u, _) => u == uIdx),
        st.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) with
  | some (_, uEntry), some (_, bEntry) =>
    let zTarget := P.x25519 uEntry.secIKA0 bEntry.spkPk
    let spkErased := eraseSpkBundlesFg S bIdx st.spkBundles
    let advKeyPows := st.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))
    !uEntry.corrupted &&
    ((advKeyPows.take maxLen).any (fun (_, powPk) => powPk == P.pow8 uEntry.ikAPk) ||
     (advRoLog.take maxLen).any (fun sec => FgGapDh.extractDh1 sec == zTarget) ||
     (sendRecs.take S.N_dh).any (fun rec =>
       !(lookupAuthSpkSkTake S P spkErased advKeyPows rec.2).isEmpty &&
       (initSendRecDh1Cand S P st.principals spkErased advKeyPows rec == zTarget)) ||
     (respRecs.take S.N_sess_tot).any (fun r =>
       respAuthCandGuard S spkErased r.bKey &&
       (respAuthDh1Cand S P spkErased r == zTarget)))
  | _, _ => false

/-- Sticky strengthened per-index `DH1` bad event on `AuthM5G4TraceState S`. -/
@[expose] def badAuthM5Dh1StrongLatchedAt {S : Setup} (P : Primitives) (maxLen uIdx bIdx : ℕ)
    (tr : AuthM5G4TraceState S) : Bool :=
  tr.latchedDh1.contains (uIdx, bIdx) ||
    badAuthM5Dh1StrongAt P maxLen uIdx bIdx tr.mst.hyb.base tr.advRoLog tr.sendRecs tr.respRecs

/-- Disjunction of `badAuthM5Dh1StrongLatchedAt` over `(uIdx, bIdx) ∈ range N_id × range N_spk_tot`. -/
@[expose] def badAuthM5Dh1StrongLatched {S : Setup} (P : Primitives) (maxLen : ℕ)
    (tr : AuthM5G4TraceState S) : Bool :=
  (List.range S.N_id).any (fun uIdx =>
    (List.range S.N_spk_tot).any (fun bIdx =>
      badAuthM5Dh1StrongLatchedAt P maxLen uIdx bIdx tr))

theorem badAuthM5Dh1StrongAt_imp_badAuthM5Dh1At {S : Setup} (P : Primitives) (maxLen uIdx bIdx : ℕ)
    (st : AuthState S) (advRoLog : List Bytes)
    (sendRecs : List (Nat × Bytes)) (respRecs : List AuthRespRecord)
    (h : badAuthM5Dh1StrongAt P maxLen uIdx bIdx st advRoLog sendRecs respRecs = true) :
    badAuthM5Dh1At P maxLen uIdx bIdx st advRoLog sendRecs respRecs = true := by
  unfold badAuthM5Dh1StrongAt at h; unfold badAuthM5Dh1At
  cases hU : st.principals.find? (fun (u, _) => u == uIdx) with
  | none => rw [hU] at h; cases h
  | some up =>
    rw [hU] at h
    cases hB : st.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) with
    | none => rw [hB] at h; cases h
    | some bp =>
      rw [hB] at h; dsimp only at h ⊢
      rcases Bool.and_eq_true_iff.mp h with ⟨hNC, hOr⟩
      refine Bool.and_eq_true_iff.mpr ⟨hNC, ?_⟩
      rcases Bool.or_eq_true_iff.mp hOr with h123 | h4
      · rcases Bool.or_eq_true_iff.mp h123 with h12 | h3
        · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl h12)))
        · rcases List.any_eq_true.mp h3 with ⟨rec, hRec, hAnd⟩
          exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inr
            (List.any_eq_true.mpr ⟨rec, hRec, (Bool.and_eq_true_iff.mp hAnd).2⟩))))
      · rcases List.any_eq_true.mp h4 with ⟨r, hR, hAnd⟩
        exact Bool.or_eq_true_iff.mpr (Or.inr
          (List.any_eq_true.mpr ⟨r, hR, (Bool.and_eq_true_iff.mp hAnd).2⟩))

theorem badAuthM5Dh1StrongLatched_imp {S : Setup} (P : Primitives) (maxLen : ℕ)
    (tr : AuthM5G4TraceState S)
    (h : badAuthM5Dh1StrongLatched P maxLen tr = true) :
    badAuthM5Dh1Latched P maxLen tr = true := by
  unfold badAuthM5Dh1StrongLatched at h; unfold badAuthM5Dh1Latched
  rcases List.any_eq_true.mp h with ⟨uIdx, huR, hB⟩
  rcases List.any_eq_true.mp hB with ⟨bIdx, hbR, hAt⟩
  refine List.any_eq_true.mpr ⟨uIdx, huR, List.any_eq_true.mpr ⟨bIdx, hbR, ?_⟩⟩
  unfold badAuthM5Dh1StrongLatchedAt at hAt; unfold badAuthM5Dh1LatchedAt
  rcases Bool.or_eq_true_iff.mp hAt with hL | hA
  · exact Bool.or_eq_true_iff.mpr (Or.inl hL)
  · exact Bool.or_eq_true_iff.mpr (Or.inr (badAuthM5Dh1StrongAt_imp_badAuthM5Dh1At P maxLen uIdx
      bIdx tr.mst.hyb.base tr.advRoLog tr.sendRecs tr.respRecs hA))

theorem badAuthM5Dh1StrongLatched_of_at {S : Setup} (P : Primitives) (maxLen uIdx bIdx : ℕ)
    (tr : AuthM5G4TraceState S) (huLt : uIdx < S.N_id) (hbLt : bIdx < S.N_spk_tot)
    (hAt : badAuthM5Dh1StrongAt P maxLen uIdx bIdx tr.mst.hyb.base tr.advRoLog tr.sendRecs
      tr.respRecs = true) :
    badAuthM5Dh1StrongLatched P maxLen tr = true := by
  unfold badAuthM5Dh1StrongLatched
  refine List.any_eq_true.mpr ⟨uIdx, List.mem_range.mpr huLt,
    List.any_eq_true.mpr ⟨bIdx, List.mem_range.mpr hbLt, ?_⟩⟩
  unfold badAuthM5Dh1StrongLatchedAt
  exact Bool.or_eq_true_iff.mpr (Or.inr hAt)

/-! ### Helper lemmas for `badAuthM5Dh1StrongAt` monotonicity -/

private theorem lookupAuthSpkSkTake_nonEmpty_info_m5 {S : Setup} (P : Primitives) (bIdx : ℕ)
    {st : AuthState S} (hKS : ValidAuthKeyStoresFull S P st) (spkPk : Bytes)
    (hNE : (!(lookupAuthSpkSkTake S P (eraseSpkBundlesFg S bIdx st.spkBundles)
      (st.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) spkPk).isEmpty) = true) :
    let sk := lookupAuthSpkSkTake S P (eraseSpkBundlesFg S bIdx st.spkBundles)
      (st.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) spkPk
    sk.length = 32 ∧ P.pow8 (P.x25519Base sk) = P.pow8 spkPk ∧
    (isGameSpk P st.spkBundles spkPk = true ∨ isAdvRegistered P st.advKeys spkPk = true) := by
  dsimp only
  unfold lookupAuthSpkSkTake at hNE ⊢; dsimp only at hNE ⊢
  cases hF1 : ((eraseSpkBundlesFg S bIdx st.spkBundles).take S.N_dh).find?
      (fun (_, b) => !b.spkSk.isEmpty && P.pow8 b.spkPk == P.pow8 spkPk) with
  | some p =>
    rw [hF1] at hNE; dsimp only at hNE ⊢
    have hMemT := List.mem_of_find?_eq_some hF1
    have hPred := List.find?_some (p := fun (x : (Nat × Nat) × SpkBundleEntry) =>
      !x.2.spkSk.isEmpty && P.pow8 x.2.spkPk == P.pow8 spkPk) hF1
    rcases Bool.and_eq_true_iff.mp hPred with ⟨hSkNE, hPow⟩
    have hMemE := List.mem_of_mem_take hMemT
    unfold eraseSpkBundlesFg at hMemE
    rcases List.mem_map.mp hMemE with ⟨⟨k0, b0⟩, hb0Mem, hEq⟩
    have hSkEq : p.2.spkSk = b0.spkSk ∧ p.2.spkPk = b0.spkPk := by
      dsimp only [eraseSpkBundleEntryFg] at hEq
      by_cases hHit : (FgGapDh.spkBundleFlatIdxVal S k0 == bIdx) = true
      · exfalso
        simp only [hHit, ↓reduceIte] at hEq
        have hEmp : p.2.spkSk.isEmpty = true := by rw [← hEq]; rfl
        rw [hEmp] at hSkNE; cases hSkNE
      · simp only [hHit] at hEq
        rw [← hEq]; exact ⟨rfl, rfl⟩
    have hb0Info := hKS.1.2.2.2.2.1 (k0, b0) hb0Mem
    refine ⟨by rw [hSkEq.1]; exact hb0Info.1,
      by rw [hSkEq.1, ← hb0Info.2.1, ← hSkEq.2]; exact beq_iff_eq.mp hPow,
      Or.inl ?_⟩
    unfold isGameSpk
    exact List.any_eq_true.mpr ⟨(k0, b0), hb0Mem, by dsimp only; rw [← hSkEq.2]; exact hPow⟩
  | none =>
    rw [hF1] at hNE; dsimp only at hNE ⊢
    cases hF2 : (st.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))).find?
        (fun (_, powPk) => powPk == P.pow8 spkPk) with
    | none => rw [hF2] at hNE; cases hNE
    | some ap =>
      rw [hF2] at hNE; dsimp only at hNE ⊢
      rcases ap with ⟨ap1, ap2⟩
      have hMem := List.mem_of_find?_eq_some hF2
      have hPow : ap2 = P.pow8 spkPk := beq_iff_eq.mp (List.find?_some
        (p := fun (x : Bytes × Bytes) => x.2 == P.pow8 spkPk) hF2)
      rcases List.mem_map.mp hMem with ⟨⟨sk0, pk0⟩, hkvMem, hEq⟩
      injection hEq with hSkEq hPowEq
      subst hSkEq
      have hAdv := hKS.1.2.2.2.2.2.2 (sk0, pk0) hkvMem
      refine ⟨hAdv.1, by rw [← hAdv.2, hPowEq, hPow], Or.inr ?_⟩
      unfold isAdvRegistered
      exact List.any_eq_true.mpr ⟨(sk0, pk0), hkvMem, beq_iff_eq.mpr (by rw [hPowEq, hPow])⟩

private theorem lookupAuthSpkSkTake_mono_of_traceSub {S : Setup} (P : Primitives) (bIdx : ℕ)
    {st1 st2 : AuthState S}
    (hKS2 : ValidAuthKeyStoresFull S P st2) (hSub : AuthBaseTraceSub st1 st2)
    (spkPk : Bytes)
    (hNE1 : (!(lookupAuthSpkSkTake S P (eraseSpkBundlesFg S bIdx st1.spkBundles)
      (st1.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) spkPk).isEmpty) = true) :
    let sk2 := lookupAuthSpkSkTake S P (eraseSpkBundlesFg S bIdx st2.spkBundles)
      (st2.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) spkPk
    (!sk2.isEmpty) = true ∧ sk2.length = 32 ∧ P.pow8 (P.x25519Base sk2) = P.pow8 spkPk := by
  dsimp only
  have hLen2 := validAuthKeyStoresFull_lengths_le S P st2 hKS2
  have hTakeE2 : (eraseSpkBundlesFg S bIdx st2.spkBundles).take S.N_dh =
      eraseSpkBundlesFg S bIdx st2.spkBundles :=
    List.take_of_length_le (by unfold eraseSpkBundlesFg; rw [List.length_map]; exact hLen2.2.1)
  have hNonEmpty2 :
      (!(lookupAuthSpkSkTake S P (eraseSpkBundlesFg S bIdx st2.spkBundles)
        (st2.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) spkPk).isEmpty) = true := by
    unfold lookupAuthSpkSkTake at hNE1 ⊢; dsimp only at hNE1 ⊢
    rw [hTakeE2]
    cases hF1 : ((eraseSpkBundlesFg S bIdx st1.spkBundles).take S.N_dh).find?
        (fun (_, b) => !b.spkSk.isEmpty && P.pow8 b.spkPk == P.pow8 spkPk) with
    | some p1 =>
      have hMem1 := List.mem_of_mem_take (List.mem_of_find?_eq_some hF1)
      have hPred1 := List.find?_some (p := fun (x : (Nat × Nat) × SpkBundleEntry) =>
        !x.2.spkSk.isEmpty && P.pow8 x.2.spkPk == P.pow8 spkPk) hF1
      unfold eraseSpkBundlesFg at hMem1
      rcases List.mem_map.mp hMem1 with ⟨x0, hx0Mem, hx0Eq⟩
      have hx0Mem2 : x0 ∈ st2.spkBundles := hSub.spkBundles_sub.subset hx0Mem
      have hp1Mem2 : p1 ∈ eraseSpkBundlesFg S bIdx st2.spkBundles :=
        List.mem_map.mpr ⟨x0, hx0Mem2, hx0Eq⟩
      cases hF2 : (eraseSpkBundlesFg S bIdx st2.spkBundles).find?
          (fun (_, b) => !b.spkSk.isEmpty && P.pow8 b.spkPk == P.pow8 spkPk) with
      | none => exact False.elim (List.find?_eq_none.mp hF2 p1 hp1Mem2 hPred1)
      | some p2 =>
        dsimp only
        exact (Bool.and_eq_true_iff.mp (List.find?_some
          (p := fun (x : (Nat × Nat) × SpkBundleEntry) =>
            !x.2.spkSk.isEmpty && P.pow8 x.2.spkPk == P.pow8 spkPk) hF2)).1
    | none =>
      rw [hF1] at hNE1; dsimp only at hNE1
      cases hA1 : (st1.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))).find?
          (fun (_, powPk) => powPk == P.pow8 spkPk) with
      | none => rw [hA1] at hNE1; cases hNE1
      | some a1 =>
        have ha1Mem := List.mem_of_find?_eq_some hA1
        have ha1Pred := List.find?_some (p := fun (x : Bytes × Bytes) => x.2 == P.pow8 spkPk) hA1
        rcases List.mem_map.mp ha1Mem with ⟨kv, hkvMem1, hkvEq⟩
        have ha1Mem2 : a1 ∈ st2.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk)) :=
          List.mem_map.mpr ⟨kv, hSub.advKeys_sub.subset hkvMem1, hkvEq⟩
        cases hF2 : (eraseSpkBundlesFg S bIdx st2.spkBundles).find?
            (fun (_, b) => !b.spkSk.isEmpty && P.pow8 b.spkPk == P.pow8 spkPk) with
        | some p2 =>
          dsimp only
          exact (Bool.and_eq_true_iff.mp (List.find?_some
            (p := fun (x : (Nat × Nat) × SpkBundleEntry) =>
              !x.2.spkSk.isEmpty && P.pow8 x.2.spkPk == P.pow8 spkPk) hF2)).1
        | none =>
          dsimp only
          cases hA2 : (st2.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))).find?
              (fun (_, powPk) => powPk == P.pow8 spkPk) with
          | none => exact False.elim (List.find?_eq_none.mp hA2 a1 ha1Mem2 ha1Pred)
          | some a2 =>
            dsimp only
            rcases a2 with ⟨a21, a22⟩
            have ha2Mem := List.mem_of_find?_eq_some hA2
            rcases List.mem_map.mp ha2Mem with ⟨⟨sk2, pk2⟩, hkv2, hEq2⟩
            injection hEq2 with hSkEq2 _
            subst hSkEq2
            have hLen32 := (hKS2.1.2.2.2.2.2.2 (sk2, pk2) hkv2).1
            cases hSkC : sk2 <;> simp_all
  have hInfo2 := lookupAuthSpkSkTake_nonEmpty_info_m5 P bIdx hKS2 spkPk hNonEmpty2
  exact ⟨hNonEmpty2, hInfo2.1, hInfo2.2.1⟩

private theorem initSendRecDh1Cand_mono_of_traceSub {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (bIdx : ℕ)
    {st1 st2 : AuthState S} (hKS1 : ValidAuthKeyStoresFull S P st1)
    (hKS2 : ValidAuthKeyStoresFull S P st2) (hSub : AuthBaseTraceSub st1 st2)
    (rec : Nat × Bytes) (hSender : ∃ uE, (rec.1, uE) ∈ st1.principals)
    (hNE1 : (!(lookupAuthSpkSkTake S P (eraseSpkBundlesFg S bIdx st1.spkBundles)
      (st1.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) rec.2).isEmpty) = true) :
    let sk2 := lookupAuthSpkSkTake S P (eraseSpkBundlesFg S bIdx st2.spkBundles)
      (st2.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) rec.2
    (!sk2.isEmpty) = true ∧
    initSendRecDh1Cand S P st2.principals (eraseSpkBundlesFg S bIdx st2.spkBundles)
      (st2.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) rec =
    initSendRecDh1Cand S P st1.principals (eraseSpkBundlesFg S bIdx st1.spkBundles)
      (st1.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) rec := by
  dsimp only
  have hInfo1 := lookupAuthSpkSkTake_nonEmpty_info_m5 P bIdx hKS1 rec.2 hNE1
  have hMono2 := lookupAuthSpkSkTake_mono_of_traceSub P bIdx hKS2 hSub rec.2 hNE1
  refine ⟨hMono2.1, ?_⟩
  rcases hSender with ⟨uE1, huE1Mem⟩
  rcases hSub.exists_prin huE1Mem with ⟨uE2, huE2Mem, _, hIkEq⟩
  have hFU1 := find_principals_eq_some_of_mem hKS1.1.1 huE1Mem
  have hFU2 := find_principals_eq_some_of_mem hKS2.1.1 huE2Mem
  have hIk1 := hKS1.1.2.2.2.1 (rec.1, uE1) huE1Mem
  have hw := hP.toWellFormedPrimitivesδ
  unfold initSendRecDh1Cand lookupSenderIkPk
  rw [hFU1, hFU2]; dsimp only
  rw [hIkEq, hIk1.2, ← hw.x25519_comm uE1.secIKA0, ← hw.x25519_comm uE1.secIKA0]
  exact hP.x25519_pow8_congr uE1.secIKA0 _ _ (hw.x25519Base_len _) (hw.x25519Base_len _)
    (hMono2.2.2.trans hInfo1.2.1.symm)

private theorem respAuthCand_mono_of_traceSub {S : Setup} (P : Primitives) (bIdx : ℕ)
    {st1 st2 : AuthState S} (hKS1 : ValidAuthKeyStoresFull S P st1)
    (hKS2 : ValidAuthKeyStoresFull S P st2) (hSub : AuthBaseTraceSub st1 st2)
    (r : AuthRespRecord)
    (hGuard1 : respAuthCandGuard S (eraseSpkBundlesFg S bIdx st1.spkBundles) r.bKey = true) :
    respAuthCandGuard S (eraseSpkBundlesFg S bIdx st2.spkBundles) r.bKey = true ∧
    respAuthDh1Cand S P (eraseSpkBundlesFg S bIdx st2.spkBundles) r =
    respAuthDh1Cand S P (eraseSpkBundlesFg S bIdx st1.spkBundles) r := by
  have hLen1 := validAuthKeyStoresFull_lengths_le S P st1 hKS1
  have hLen2 := validAuthKeyStoresFull_lengths_le S P st2 hKS2
  have hTake1 : (eraseSpkBundlesFg S bIdx st1.spkBundles).take S.N_dh =
      eraseSpkBundlesFg S bIdx st1.spkBundles :=
    List.take_of_length_le (by unfold eraseSpkBundlesFg; rw [List.length_map]; exact hLen1.2.1)
  have hTake2 : (eraseSpkBundlesFg S bIdx st2.spkBundles).take S.N_dh =
      eraseSpkBundlesFg S bIdx st2.spkBundles :=
    List.take_of_length_le (by unfold eraseSpkBundlesFg; rw [List.length_map]; exact hLen2.2.1)
  unfold respAuthCandGuard at hGuard1 ⊢
  rw [hTake1] at hGuard1; rw [hTake2]
  cases hF1 : (eraseSpkBundlesFg S bIdx st1.spkBundles).find? (fun (idx, _) => idx == r.bKey) with
  | none => rw [hF1] at hGuard1; cases hGuard1
  | some p1 =>
    rw [hF1] at hGuard1; dsimp only at hGuard1
    have hp1Mem1 := List.mem_of_find?_eq_some hF1
    have hp1Key : p1.1 = r.bKey :=
      beq_iff_eq.mp (List.find?_some (p := fun (x : (Nat × Nat) × SpkBundleEntry) => x.1 == r.bKey) hF1)
    unfold eraseSpkBundlesFg at hp1Mem1
    rcases List.mem_map.mp hp1Mem1 with ⟨⟨k0, b0⟩, hb0Mem1, hEq0⟩
    have hk0 : k0 = r.bKey := (congrArg Prod.fst hEq0).trans hp1Key
    subst hk0
    have hb0Mem2 : (r.bKey, b0) ∈ st2.spkBundles := hSub.spkBundles_sub.subset hb0Mem1
    have hp1Mem2 : p1 ∈ eraseSpkBundlesFg S bIdx st2.spkBundles :=
      List.mem_map.mpr ⟨(r.bKey, b0), hb0Mem2, hEq0⟩
    have hNodup2 : ((eraseSpkBundlesFg S bIdx st2.spkBundles).map Prod.fst).Nodup := by
      have hMap : (eraseSpkBundlesFg S bIdx st2.spkBundles).map Prod.fst =
          st2.spkBundles.map Prod.fst := by
        unfold eraseSpkBundlesFg; rw [List.map_map]; rfl
      rw [hMap]
      have hVS := hKS2.1.2.1.2
      have hF : (st2.spkBundles.map (fun e => ecSpkSlotIdx S e.1)) =
          (st2.spkBundles.map Prod.fst).map (ecSpkSlotIdx S) := by
        rw [List.map_map]; rfl
      rw [hF] at hVS
      exact List.Nodup.of_map _ hVS
    have hF2 : (eraseSpkBundlesFg S bIdx st2.spkBundles).find? (fun (idx, _) => idx == r.bKey) =
        some p1 := by
      cases hF2' : (eraseSpkBundlesFg S bIdx st2.spkBundles).find? (fun (idx, _) => idx == r.bKey) with
      | none =>
        exact False.elim (List.find?_eq_none.mp hF2' p1 hp1Mem2 (beq_iff_eq.mpr hp1Key))
      | some p2 =>
        have hp2Mem2 := List.mem_of_find?_eq_some hF2'
        have hp2Key : p2.1 = r.bKey :=
          beq_iff_eq.mp (List.find?_some (p := fun (x : (Nat × Nat) × SpkBundleEntry) => x.1 == r.bKey) hF2')
        have hEq : p2 = p1 := by
          generalize eraseSpkBundlesFg S bIdx st2.spkBundles = l at hNodup2 hp1Mem2 hp2Mem2
          induction l with
          | nil => nomatch hp2Mem2
          | cons hd tl ih =>
            rw [List.map_cons, List.nodup_cons] at hNodup2
            rcases List.mem_cons.mp hp2Mem2 with rfl | h2tl <;>
            rcases List.mem_cons.mp hp1Mem2 with h1eq | h1tl
            · exact h1eq.symm
            · exact False.elim (hNodup2.1 (List.mem_map.mpr ⟨p1, h1tl, by rw [hp1Key, hp2Key]⟩))
            · subst h1eq
              exact False.elim (hNodup2.1 (List.mem_map.mpr ⟨p2, h2tl, by rw [hp2Key, hp1Key]⟩))
            · exact ih hNodup2.2 h1tl h2tl
        rw [hEq]
    rw [hF2]; dsimp only
    refine ⟨hGuard1, ?_⟩
    unfold respAuthDh1Cand respAuthCand
    rw [hTake1, hTake2, hF1, hF2]

theorem badAuthM5Dh1StrongAt_mono_of_traceSub {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxLen uIdx bIdx : ℕ)
    {st1 st2 : AuthState S} {advRo1 advRo2 : List Bytes}
    {send1 send2 : List (Nat × Bytes)} {resp1 resp2 : List AuthRespRecord}
    (hKS1 : ValidAuthKeyStoresFull S P st1) (hKS2 : ValidAuthKeyStoresFull S P st2)
    (hSub : AuthBaseTraceSub st1 st2)
    (hAdvLen2 : st2.advKeys.length ≤ maxLen) (hRoLen2 : advRo2.length ≤ maxLen)
    (hSendLen2 : send2.length ≤ S.N_dh) (hRespLen2 : resp2.length ≤ S.N_sess_tot)
    (hRoSub : advRo1.Sublist advRo2) (hSendSub : send1.Sublist send2)
    (hRespSub : resp1.Sublist resp2)
    (hSendSenders : ∀ rec ∈ send1, ∃ uE, (rec.1, uE) ∈ st1.principals)
    (hNotCorr2 : ∀ uE2, st2.principals.find? (fun (u, _) => u == uIdx) = some (uIdx, uE2) →
      (!uE2.corrupted) = true)
    (hAt1 : badAuthM5Dh1StrongAt P maxLen uIdx bIdx st1 advRo1 send1 resp1 = true) :
    badAuthM5Dh1StrongAt P maxLen uIdx bIdx st2 advRo2 send2 resp2 = true := by
  unfold badAuthM5Dh1StrongAt at hAt1 ⊢
  cases hU1 : st1.principals.find? (fun (u, _) => u == uIdx) with
  | none => rw [hU1] at hAt1; cases hAt1
  | some up1 =>
    rw [hU1] at hAt1
    cases hB1 : st1.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) with
    | none => rw [hB1] at hAt1; cases hAt1
    | some bp1 =>
      rw [hB1] at hAt1; dsimp only at hAt1
      rcases up1 with ⟨u1, uE1⟩
      have hu1Mem := List.mem_of_find?_eq_some hU1
      have hu1Key : u1 = uIdx :=
        beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == uIdx) hU1)
      subst hu1Key
      have hb1Mem := List.mem_of_find?_eq_some hB1
      have hb1Key : spkBundleFlatIdxVal S bp1.1 = bIdx :=
        beq_iff_eq.mp (List.find?_some (p := fun (x : (Nat × Nat) × SpkBundleEntry) =>
          spkBundleFlatIdxVal S x.1 == bIdx) hB1)
      rcases hSub.exists_prin hu1Mem with ⟨uE2, hu2Mem, hSecEq, hIkEq⟩
      have hU2 := find_principals_eq_some_of_mem hKS2.1.1 hu2Mem
      have hb2Mem : bp1 ∈ st2.spkBundles := hSub.spkBundles_sub.subset hb1Mem
      have hB2 : st2.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) = some bp1 := by
        rw [← hb1Key]; exact find_spkBundles_flatIdx_eq_some_of_mem hKS2.1.2.1 hb2Mem
      rw [hU2, hB2]; dsimp only
      have hNC2 := hNotCorr2 uE2 hU2
      rw [hNC2, Bool.true_and, hIkEq, hSecEq]
      rw [List.take_of_length_le (by rw [List.length_map]; exact hAdvLen2),
          List.take_of_length_le hRoLen2,
          List.take_of_length_le hSendLen2,
          List.take_of_length_le hRespLen2]
      rcases Bool.and_eq_true_iff.mp hAt1 with ⟨_, hOr⟩
      rcases Bool.or_eq_true_iff.mp hOr with h123 | h4
      · rcases Bool.or_eq_true_iff.mp h123 with h12 | h3
        · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
          · rcases List.any_eq_true.mp h1 with ⟨ap, hapMem, hapEq⟩
            have hapMem2 : ap ∈ st2.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk)) :=
              (hSub.advKeys_sub.map _).subset (List.mem_of_mem_take hapMem)
            exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl
              (Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨ap, hapMem2, hapEq⟩))))))
          · rcases List.any_eq_true.mp h2 with ⟨sec, hsecMem, hsecEq⟩
            have hsecMem2 : sec ∈ advRo2 := hRoSub.subset (List.mem_of_mem_take hsecMem)
            exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl
              (Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨sec, hsecMem2, hsecEq⟩))))))
        · rcases List.any_eq_true.mp h3 with ⟨rec, hrecMem, hrecAnd⟩
          have hrecMem1 := List.mem_of_mem_take hrecMem
          rcases Bool.and_eq_true_iff.mp hrecAnd with ⟨hNE1, hCand1⟩
          rcases initSendRecDh1Cand_mono_of_traceSub P hP bIdx hKS1 hKS2 hSub rec
            (hSendSenders rec hrecMem1) hNE1 with ⟨hNE2, hCandEq⟩
          refine Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inr
            (List.any_eq_true.mpr ⟨rec, hSendSub.subset hrecMem1, ?_⟩))))
          rw [Bool.and_eq_true, hCandEq]; exact ⟨hNE2, hCand1⟩
      · rcases List.any_eq_true.mp h4 with ⟨r, hrMem, hrAnd⟩
        have hrMem1 := List.mem_of_mem_take hrMem
        rcases Bool.and_eq_true_iff.mp hrAnd with ⟨hG1, hCand1⟩
        rcases respAuthCand_mono_of_traceSub P bIdx hKS1 hKS2 hSub r hG1 with ⟨hG2, hCandEq⟩
        refine Bool.or_eq_true_iff.mpr (Or.inr
          (List.any_eq_true.mpr ⟨r, hRespSub.subset hrMem1, ?_⟩))
        rw [Bool.and_eq_true, hCandEq]; exact ⟨hG2, hCand1⟩

/-! ## Section 2: Trace invariants and 4-origin `roCache` provenance -/

/-- Witness that an `roCache` entry `secrets` came from an earlier non-ideal `send` query. -/
@[expose] def AuthM5SendRoOrigin (S : Setup) (P : Primitives) (bs : AuthM5B2TraceState S)
    (secrets : Bytes) : Prop :=
  ∃ (st0 : AuthState S) (u : Fin S.N_id) (uEntry0 uEntry : PrincipalEntry)
    (bundle : PreKeyBundleInput) (kemCoins ss_s : Bytes)
    (sessEntry : AuthInitiatorEntry S) (s_ideal : IdealAuthSession S)
    (initRec : _root_.SignalPqxdh.Security.InitKemRecord S),
    ValidAuthKeyStores S P st0 ∧
    AuthBaseTraceSub st0 bs.tr.mst.hyb.base ∧
    st0.principals.find? (fun (idx, _) => idx == u.val) = some (u.val, uEntry0) ∧
    uEntry.ikAPk = uEntry0.ikAPk ∧
    (isGameSpk P st0.spkBundles bundle.spkB || isAdvRegistered P st0.advKeys bundle.spkB) = true ∧
    s_ideal.peerIkPk = bundle.ikB ∧
    s_ideal.peerSpkPk = bundle.spkB ∧
    s_ideal.peerPqspkPk = bundle.pqspkB ∧
    ValidIdealAuthSession S P bs.tr.mst.hyb s_ideal sessEntry u.val uEntry kemCoins ss_s initRec ∧
    secrets = idealSessionSecrets P uEntry sessEntry.ekASk ss_s s_ideal ∧
    (u.val, bundle.spkB) ∈ bs.tr.sendRecs ∧
    ((let peerPrincipal? := findHonestPrincipal P st0.principals bundle.ikB
      let isFreshPeer := match peerPrincipal? with | some (_, p) => !p.corrupted | none => false
      let pqspkHon :=
        (checkBundleProvenanceExact P st0.principals st0.spkBundles st0.opkEntries bundle).2.2
      let spkHonIdeal := checkBundleSpkHonIdeal P st0.principals st0.spkBundles bundle
      isFreshPeer || (peerPrincipal?.isSome && spkHonIdeal && pqspkHon)) = false)

/-- Witness that an `roCache` entry `secrets` came from an earlier non-(b2) receive query
    (corrupted honest sender or KOSK-registered adversarial sender). -/
@[expose] def AuthM5NonB2RespOrigin (S : Setup) (P : Primitives) (bs : AuthM5B2TraceState S)
    (secrets : Bytes) : Prop :=
  ∃ (r : AuthRespRecord) (b_r : SpkBundleEntry),
    r ∈ bs.tr.respRecs ∧
    (r.bKey, b_r) ∈ bs.tr.mst.hyb.base.spkBundles ∧
    r.ikAPk.length = 32 ∧
    FgGapDh.extractDh1 secrets = P.x25519 b_r.spkSk r.ikAPk ∧
    ((∃ sk_a pk_a, (sk_a, pk_a) ∈ bs.tr.mst.hyb.base.advKeys ∧
        P.pow8 r.ikAPk = P.pow8 pk_a) ∨
     (∃ u_p pEntry, (u_p, pEntry) ∈ bs.tr.mst.hyb.base.principals ∧
        P.pow8 r.ikAPk = P.pow8 pEntry.ikAPk ∧ pEntry.corrupted = true))

/-- Full handshake witness for a Type-(b2) source record `sr ∈ bs.b2SrcRecs`. -/
@[expose] def ValidB2SrcRec (S : Setup) (P : Primitives) (bs : AuthM5B2TraceState S)
    (sr : AuthM5B2SrcRec) : Prop :=
  sr.srcSlot < bs.recvCount ∧
  ∃ (uEntry : PrincipalEntry) (k : Fin S.N_id) (j : Fin S.N_recv)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? dh4? : Option Bytes) (ss_r : Bytes)
    (rKem : _root_.SignalPqxdh.Security.RecvKemRecord) (hdr : HandshakeHdr)
    (rRec : AuthRespRecord),
    sr.bKey = (k.val, j.val) ∧
    (sr.uIdx, uEntry) ∈ bs.tr.mst.hyb.base.principals ∧
    P.pow8 hdr.ikAPk = P.pow8 uEntry.ikAPk ∧
    ValidAuthRespHandshake S P bs.tr.mst.hyb k j kEntry bEntry opkPk? dh4? ss_r rKem hdr ∧
    sr.secrets = recvHandshakeSecrets P kEntry bEntry dh4? ss_r hdr ∧
    rRec ∈ bs.tr.respRecs ∧
    rRec.bKey = (k.val, j.val) ∧
    rRec.ikAPk = hdr.ikAPk ∧
    rRec.ekAPk = hdr.ekAPk ∧
    hdr.ikAPk.length = 32

/-- 4-origin provenance invariant for every `roCache` entry in `bs`. -/
@[expose] def AuthM5B2RoOriginInv (S : Setup) (P : Primitives) (bs : AuthM5B2TraceState S) : Prop :=
  ∀ secrets dk,
    bs.tr.mst.hyb.base.roCache.find? (fun (s, _) => s == secrets) = some (secrets, dk) →
    secrets ∈ bs.tr.advRoLog ∨
    AuthM5SendRoOrigin S P bs secrets ∨
    AuthM5NonB2RespOrigin S P bs secrets ∨
    (∃ sr ∈ bs.b2SrcRecs, sr.secrets = secrets ∧ sr.rkStar = dk.rootKey)

/-- Note: every entry `(s, dk)` found by `find? (fun (s, _) => s == secrets)` has `s = secrets`. -/
theorem find?_roCache_fst_eq {roCache : List (Bytes × DRKey)} {secrets : Bytes} {p : Bytes × DRKey}
    (h : roCache.find? (fun (s, _) => s == secrets) = some p) : p.1 = secrets :=
  beq_iff_eq.mp (List.find?_some (p := fun (x : Bytes × DRKey) => x.1 == secrets) h)

/-- Combined step-preserved trace invariant on `AuthM5B2TraceState S` parameterised by remaining
    query budgets `(remTotal, remRoRoot, remSend, remRecv)`. -/
structure AuthM5B2RunInv (S : Setup) (b : QueryBudget) (P : Primitives)
    (remTotal remRoRoot remSend remRecv : ℕ) (bs : AuthM5B2TraceState S) : Prop where
  validKS         : ValidAuthKeyStoresFull S P bs.tr.mst.hyb.base
  validIdeal      : ValidAllIdealAuthSessions S P bs.tr.mst.hyb
  advRoLen        : bs.tr.advRoLog.length + remTotal ≤ b.q_total
  advKeyLen       : bs.tr.mst.hyb.base.advKeys.length + remTotal ≤ b.q_total
  sendRecsLen     : bs.tr.sendRecs.length + remSend ≤ S.N_send_tot
  respRecsLen     : bs.tr.respRecs.length + remRecv ≤ S.N_recv_tot
  recvCountLe     : bs.recvCount + remRecv ≤ S.N_recv_tot
  nonB2Len        : bs.nonB2RootKeys.length + remRoRoot + remSend + remRecv ≤
                      b.q_roRoot + S.N_send_tot + S.N_recv_tot
  sendRecsSenders : ∀ rec ∈ bs.tr.sendRecs, ∃ uE, (rec.1, uE) ∈ bs.tr.mst.hyb.base.principals
  validB2Srcs     : ∀ sr ∈ bs.b2SrcRecs, ValidB2SrcRec S P bs sr
  b2SrcNodup      : (bs.b2SrcRecs.map AuthM5B2SrcRec.srcSlot).Nodup
  b2LatchedLt     : ∀ s ∈ bs.b2SrcHitLatched, s < bs.recvCount
  roOrigin        : AuthM5B2RoOriginInv S P bs
  hitSound        : (!bs.b2RootHitAtRec.isEmpty) = true →
                      isAuthG3Abort P bs.tr.mst.hyb = true ∨
                      badAuthM5Dh1StrongLatched P b.q_total bs.tr = true ∨
                      ∃ sr ∈ bs.b2SrcRecs, badRootHitB2FromSrc sr.srcSlot bs = true

/-! ### Monotonicity of origin witnesses and `badRootHitB2FromSrc` -/

theorem validAuthRespHandshake_of_traceSub {S : Setup} (P : Primitives)
    {hst1 hst2 : AuthHybridState S} (hSub : AuthHybridTraceSub hst1 hst2)
    {k : Fin S.N_id} {j : Fin S.N_recv} {kEntry : PrincipalEntry} {bEntry : SpkBundleEntry}
    {opkPk? dh4? : Option Bytes} {ss_r : Bytes}
    {rKem : _root_.SignalPqxdh.Security.RecvKemRecord} {hdr : HandshakeHdr}
    (hr : ValidAuthRespHandshake S P hst1 k j kEntry bEntry opkPk? dh4? ss_r rKem hdr) :
    ∃ kEntry2, kEntry2.secIKA0 = kEntry.secIKA0 ∧ kEntry2.ikAPk = kEntry.ikAPk ∧
      ValidAuthRespHandshake S P hst2 k j kEntry2 bEntry opkPk? dh4? ss_r rKem hdr := by
  rcases hr with ⟨hkMem, hbMem, hIkL, hEkL, hCanon, hDec, hrKemMem, hPk, hSk, hCt, hSs, hOpk⟩
  rcases hSub.base_sub.exists_prin hkMem with ⟨kEntry2, hk2Mem, hSec, hIk⟩
  refine ⟨kEntry2, hSec, hIk, hk2Mem, hSub.base_sub.spkBundles_sub.subset hbMem,
    hIkL, hEkL, hCanon, hDec, hSub.recvRecs_sub.subset hrKemMem, hPk, hSk, hCt, hSs, ?_⟩
  rcases hOpk with ⟨rfl, rfl⟩ | ⟨o, oEntry, hoMem, hOpkEq, hDh4⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · have hMem2 := hSub.base_sub.opk_keys_sub.subset
      (List.mem_map.mpr ⟨((k.val, j.val, o), oEntry), hoMem, rfl⟩)
    rcases List.mem_map.mp hMem2 with ⟨⟨idx2, oE2⟩, ho2Mem, hPair⟩
    injection hPair with hIdxEq hRest; injection hRest with hSkEq hPkEq
    subst hIdxEq
    exact Or.inr ⟨o, oE2, ho2Mem, by rw [hPkEq]; exact hOpkEq, by rw [hSkEq]; exact hDh4⟩

theorem authM5SendRoOrigin_of_traceSub {S : Setup} (P : Primitives)
    {bs1 bs2 : AuthM5B2TraceState S} {secrets : Bytes}
    (hSub : AuthHybridTraceSub bs1.tr.mst.hyb bs2.tr.mst.hyb)
    (hSendSub : bs1.tr.sendRecs.Sublist bs2.tr.sendRecs)
    (hOrig : AuthM5SendRoOrigin S P bs1 secrets) :
    AuthM5SendRoOrigin S P bs2 secrets := by
  rcases hOrig with ⟨st0, u, uEntry0, uEntry1, bundle, kemCoins, ss_s,
    sessEntry, s_ideal, initRec, hKS0, hSub0, hFU0, hIkEq1, hKosk0,
    hPeerIk, hPeerSpk, hPeerPq, hVi1, hSec1, hInSend, hNonId⟩
  rcases validIdealAuthSession_of_traceSub P hSub hVi1 with ⟨uEntry2, hSecEq, hIkEq2, hVi2⟩
  have hIdealSecEq : idealSessionSecrets P uEntry2 sessEntry.ekASk ss_s s_ideal =
      idealSessionSecrets P uEntry1 sessEntry.ekASk ss_s s_ideal := by
    unfold idealSessionSecrets; rw [hSecEq]
  exact ⟨st0, u, uEntry0, uEntry2, bundle, kemCoins, ss_s, sessEntry, s_ideal, initRec,
    hKS0, hSub0.trans hSub.base_sub, hFU0, hIkEq2.trans hIkEq1, hKosk0,
    hPeerIk, hPeerSpk, hPeerPq, hVi2, hSec1.trans hIdealSecEq.symm,
    hSendSub.subset hInSend, hNonId⟩

theorem authM5NonB2RespOrigin_of_traceSub {S : Setup} (P : Primitives)
    {bs1 bs2 : AuthM5B2TraceState S} {secrets : Bytes}
    (hSub : AuthHybridTraceSub bs1.tr.mst.hyb bs2.tr.mst.hyb)
    (hRespSub : bs1.tr.respRecs.Sublist bs2.tr.respRecs)
    (hCorrMono : ∀ u p1, (u, p1) ∈ bs1.tr.mst.hyb.base.principals → p1.corrupted = true →
      ∃ p2, (u, p2) ∈ bs2.tr.mst.hyb.base.principals ∧ p2.ikAPk = p1.ikAPk ∧ p2.corrupted = true)
    (hOrig : AuthM5NonB2RespOrigin S P bs1 secrets) :
    AuthM5NonB2RespOrigin S P bs2 secrets := by
  rcases hOrig with ⟨r, b_r, hrMem, hbMem, hLen, hDh1, hCase⟩
  refine ⟨r, b_r, hRespSub.subset hrMem, hSub.base_sub.spkBundles_sub.subset hbMem, hLen, hDh1, ?_⟩
  rcases hCase with ⟨sk_a, pk_a, hAdv, hPow⟩ | ⟨u_p, pE1, hpMem, hPow, hCorr⟩
  · exact Or.inl ⟨sk_a, pk_a, hSub.base_sub.advKeys_sub.subset hAdv, hPow⟩
  · rcases hCorrMono u_p pE1 hpMem hCorr with ⟨pE2, hp2Mem, hIkEq, hCorr2⟩
    exact Or.inr ⟨u_p, pE2, hp2Mem, by rw [hIkEq]; exact hPow, hCorr2⟩

theorem validB2SrcRec_of_traceSub {S : Setup} (P : Primitives)
    {bs1 bs2 : AuthM5B2TraceState S} {sr : AuthM5B2SrcRec}
    (hSub : AuthHybridTraceSub bs1.tr.mst.hyb bs2.tr.mst.hyb)
    (hRespSub : bs1.tr.respRecs.Sublist bs2.tr.respRecs)
    (hRcLe : bs1.recvCount ≤ bs2.recvCount)
    (hV : ValidB2SrcRec S P bs1 sr) :
    ValidB2SrcRec S P bs2 sr := by
  rcases hV with ⟨hLt, uE1, k, j, kE1, bE, opkPk?, dh4?, ss_r, rKem, hdr, rRec,
    hbKey, huMem, hPowU, hr1, hSec, hrRecMem, hrRecBk, hrRecIk, hrRecEk, hHdrLen⟩
  rcases hSub.base_sub.exists_prin huMem with ⟨uE2, hu2Mem, _, huIkEq⟩
  rcases validAuthRespHandshake_of_traceSub P hSub hr1 with ⟨kE2, hkSecEq, hkIkEq, hr2⟩
  refine ⟨Nat.lt_of_lt_of_le hLt hRcLe, uE2, k, j, kE2, bE, opkPk?, dh4?, ss_r, rKem, hdr, rRec,
    hbKey, hu2Mem, by rw [huIkEq]; exact hPowU, hr2, ?_, hRespSub.subset hrRecMem,
    hrRecBk, hrRecIk, hrRecEk, hHdrLen⟩
  rw [hSec]; unfold recvHandshakeSecrets; rw [hkSecEq]

theorem authHybridExtends_of_traceSub {S : Setup} (P : Primitives)
    {hst1 hst2 : AuthHybridState S} (hSub : AuthHybridTraceSub hst1 hst2) :
    AuthHybridExtends P hst1 hst2 := by
  have hP : (hst1.base.principals.map (fun (_, e) => P.pow8 e.ikAPk)).Sublist
      (hst2.base.principals.map (fun (_, e) => P.pow8 e.ikAPk)) := by
    have h1 := hSub.base_sub.prin_keys_sub.map (fun (_, _, ik) => P.pow8 ik)
    simp only [List.map_map] at h1; exact h1
  have hS : (hst1.base.spkBundles.map (fun (_, b) => P.pow8 b.spkPk)).Sublist
      (hst2.base.spkBundles.map (fun (_, b) => P.pow8 b.spkPk)) :=
    hSub.base_sub.spkBundles_sub.map _
  have hO : (hst1.base.opkEntries.map (fun (_, o) => P.pow8 o.opkPk)).Sublist
      (hst2.base.opkEntries.map (fun (_, o) => P.pow8 o.opkPk)) := by
    have h1 := hSub.base_sub.opk_keys_sub.map (fun (_, _, pk) => P.pow8 pk)
    simp only [List.map_map] at h1; exact h1
  have hK : (hst1.base.spkBundles.map (fun (_, b) => b.pqspkPk)).Sublist
      (hst2.base.spkBundles.map (fun (_, b) => b.pqspkPk)) :=
    hSub.base_sub.spkBundles_sub.map _
  exact ⟨hP, hS, hO, hK, hSub.base_sub.sessions_sub, hSub.initRecs_sub, hSub.recvRecs_sub⟩

/-! ## Section 3: Forward & Reverse RO-Cache Isolation Lemmas -/

/-- Helper: `advRoLog` entry with matching `DH1` triggers `badAuthM5Dh1StrongLatched`. -/
theorem badDh1Strong_of_mem_advRoLog {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxLen : ℕ) (tr : AuthM5G4TraceState S)
    (hKS : ValidAuthKeyStoresFull S P tr.mst.hyb.base)
    (hRoLen : tr.advRoLog.length ≤ maxLen)
    {u_r k j : ℕ} {senderEntry : PrincipalEntry} {bEntry : SpkBundleEntry}
    {ikAPk_hdr secrets : Bytes}
    (huMem : (u_r, senderEntry) ∈ tr.mst.hyb.base.principals)
    (huNC : (!senderEntry.corrupted) = true)
    (hPowIk : P.pow8 ikAPk_hdr = P.pow8 senderEntry.ikAPk)
    (hbMem : ((k, j), bEntry) ∈ tr.mst.hyb.base.spkBundles)
    (hRoMem : secrets ∈ tr.advRoLog)
    (hDh1 : FgGapDh.extractDh1 secrets = P.x25519 bEntry.spkSk ikAPk_hdr) :
    badAuthM5Dh1StrongLatched P maxLen tr = true := by
  have hFindU := find_principals_eq_some_of_mem hKS.1.1 huMem
  have hFindB := find_spkBundles_flatIdx_eq_some_of_mem hKS.1.2.1 hbMem
  have huIk := hKS.1.2.2.2.1 (u_r, senderEntry) huMem
  have hbSpk := hKS.1.2.2.2.2.1 ((k, j), bEntry) hbMem
  have hPowBase : P.pow8 ikAPk_hdr = P.pow8 (P.x25519Base senderEntry.secIKA0) := by
    rw [hPowIk, huIk.2]
  have hTargetEq : P.x25519 bEntry.spkSk ikAPk_hdr = P.x25519 senderEntry.secIKA0 bEntry.spkPk := by
    rw [x25519_comm_of_pow8_eq_auth P hP bEntry.spkSk senderEntry.secIKA0 ikAPk_hdr hPowBase,
        ← hbSpk.2.1]
  have huLt : u_r < S.N_id := hKS.1.1.1 (u_r, senderEntry) huMem
  have hbLt : spkBundleFlatIdxVal S (k, j) < S.N_spk_tot :=
    List.mem_range.mp (spkBundleFlatIdxVal_mem_range hKS.1.2.1 hbMem)
  refine badAuthM5Dh1StrongLatched_of_at P maxLen u_r (spkBundleFlatIdxVal S (k, j)) tr huLt hbLt ?_
  unfold badAuthM5Dh1StrongAt; rw [hFindU, hFindB]; dsimp only
  rw [huNC, Bool.true_and, List.take_of_length_le hRoLen]
  exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl
    (Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
      ⟨secrets, hRoMem, beq_iff_eq.mpr (hDh1.trans hTargetEq)⟩))))))

/-- Helper: `advKeys` `pow8` collision with an uncorrupted honest principal triggers
    `badAuthM5Dh1StrongLatched` (Clause 1). -/
theorem badDh1Strong_of_advKey_pow8_eq {S : Setup} (P : Primitives) (maxLen : ℕ)
    (tr : AuthM5G4TraceState S) (hKS : ValidAuthKeyStoresFull S P tr.mst.hyb.base)
    (hAdvLen : tr.mst.hyb.base.advKeys.length ≤ maxLen)
    {u_r k j : ℕ} {senderEntry : PrincipalEntry} {bEntry : SpkBundleEntry}
    {sk_a pk_a : Bytes}
    (huMem : (u_r, senderEntry) ∈ tr.mst.hyb.base.principals)
    (huNC : (!senderEntry.corrupted) = true)
    (hbMem : ((k, j), bEntry) ∈ tr.mst.hyb.base.spkBundles)
    (hAdvMem : (sk_a, pk_a) ∈ tr.mst.hyb.base.advKeys)
    (hPowEq : P.pow8 pk_a = P.pow8 senderEntry.ikAPk) :
    badAuthM5Dh1StrongLatched P maxLen tr = true := by
  have hFindU := find_principals_eq_some_of_mem hKS.1.1 huMem
  have hFindB := find_spkBundles_flatIdx_eq_some_of_mem hKS.1.2.1 hbMem
  have huLt : u_r < S.N_id := hKS.1.1.1 (u_r, senderEntry) huMem
  have hbLt : spkBundleFlatIdxVal S (k, j) < S.N_spk_tot :=
    List.mem_range.mp (spkBundleFlatIdxVal_mem_range hKS.1.2.1 hbMem)
  refine badAuthM5Dh1StrongLatched_of_at P maxLen u_r (spkBundleFlatIdxVal S (k, j)) tr huLt hbLt ?_
  unfold badAuthM5Dh1StrongAt; rw [hFindU, hFindB]; dsimp only
  rw [huNC, Bool.true_and, List.take_of_length_le (by rw [List.length_map]; exact hAdvLen)]
  refine Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl
    (Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr
      ⟨(sk_a, P.pow8 pk_a), List.mem_map.mpr ⟨(sk_a, pk_a), hAdvMem, rfl⟩,
       beq_iff_eq.mpr hPowEq⟩))))))

/-- Helper: earlier responder record with `r.bKey ≠ (k, j)` and matching `DH1` triggers
    `badAuthM5Dh1StrongLatched` (Clause 4). -/
theorem badDh1Strong_of_respRec_ne {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxLen : ℕ) (tr : AuthM5G4TraceState S)
    (hKS : ValidAuthKeyStoresFull S P tr.mst.hyb.base)
    (hRespLen : tr.respRecs.length ≤ S.N_sess_tot)
    {u_r k j : ℕ} {senderEntry : PrincipalEntry} {bEntry b_r : SpkBundleEntry}
    {ikAPk_hdr : Bytes} {r : AuthRespRecord}
    (huMem : (u_r, senderEntry) ∈ tr.mst.hyb.base.principals)
    (huNC : (!senderEntry.corrupted) = true)
    (hPowIk : P.pow8 ikAPk_hdr = P.pow8 senderEntry.ikAPk)
    (hbMem : ((k, j), bEntry) ∈ tr.mst.hyb.base.spkBundles)
    (hrMem : r ∈ tr.respRecs)
    (hbrMem : (r.bKey, b_r) ∈ tr.mst.hyb.base.spkBundles)
    (hNe : r.bKey ≠ (k, j))
    (hDh1 : P.x25519 b_r.spkSk r.ikAPk = P.x25519 bEntry.spkSk ikAPk_hdr) :
    badAuthM5Dh1StrongLatched P maxLen tr = true := by
  have hFindU := find_principals_eq_some_of_mem hKS.1.1 huMem
  have hFindB := find_spkBundles_flatIdx_eq_some_of_mem hKS.1.2.1 hbMem
  have huIk := hKS.1.2.2.2.1 (u_r, senderEntry) huMem
  have hbSpk := hKS.1.2.2.2.2.1 ((k, j), bEntry) hbMem
  have hbrSpk := hKS.1.2.2.2.2.1 (r.bKey, b_r) hbrMem
  have hLengths := validAuthKeyStoresFull_lengths_le S P tr.mst.hyb.base hKS
  have hPowBase : P.pow8 ikAPk_hdr = P.pow8 (P.x25519Base senderEntry.secIKA0) := by
    rw [hPowIk, huIk.2]
  have hTargetEq : P.x25519 bEntry.spkSk ikAPk_hdr = P.x25519 senderEntry.secIKA0 bEntry.spkPk := by
    rw [x25519_comm_of_pow8_eq_auth P hP bEntry.spkSk senderEntry.secIKA0 ikAPk_hdr hPowBase,
        ← hbSpk.2.1]
  rcases respAuthCand_eraseSpkBundlesFg_eq_of_ne P hKS.1.2.1 hLengths.2.1 hbrMem hbMem hNe
    r.ikAPk with ⟨hCand, hGuard⟩
  have huLt : u_r < S.N_id := hKS.1.1.1 (u_r, senderEntry) huMem
  have hbLt : spkBundleFlatIdxVal S (k, j) < S.N_spk_tot :=
    List.mem_range.mp (spkBundleFlatIdxVal_mem_range hKS.1.2.1 hbMem)
  refine badAuthM5Dh1StrongLatched_of_at P maxLen u_r (spkBundleFlatIdxVal S (k, j)) tr huLt hbLt ?_
  unfold badAuthM5Dh1StrongAt; rw [hFindU, hFindB]; dsimp only
  rw [huNC, Bool.true_and, List.take_of_length_le hRespLen]
  refine Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨r, hrMem, ?_⟩))
  rw [Bool.and_eq_true]
  exact ⟨hGuard hbrSpk.1, beq_iff_eq.mpr (by unfold respAuthDh1Cand; rw [hCand, hDh1, hTargetEq])⟩

/-- Helper: non-ideal send record with `pow8 peerSpkPk ≠ pow8 bEntry.spkPk` and matching `DH1`
    triggers `badAuthM5Dh1StrongLatched` (Clause 3). -/
theorem badDh1Strong_of_sendRec_spk_ne {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxLen : ℕ) (tr : AuthM5G4TraceState S)
    (hKS : ValidAuthKeyStoresFull S P tr.mst.hyb.base)
    (hSendLen : tr.sendRecs.length ≤ S.N_dh)
    {u_r u_s k j : ℕ} {senderEntry uEntry_s : PrincipalEntry} {bEntry : SpkBundleEntry}
    {sessEntry : AuthInitiatorEntry S} {ikAPk_hdr : Bytes}
    (huMem_r : (u_r, senderEntry) ∈ tr.mst.hyb.base.principals)
    (huNC : (!senderEntry.corrupted) = true)
    (hPowIk : P.pow8 ikAPk_hdr = P.pow8 senderEntry.ikAPk)
    (huMem_s : (u_s, uEntry_s) ∈ tr.mst.hyb.base.principals)
    (hbMem : ((k, j), bEntry) ∈ tr.mst.hyb.base.spkBundles)
    (hSendRecMem : (u_s, sessEntry.peerSpkPk) ∈ tr.sendRecs)
    (hsSender : sessionSenderIdx sessEntry.sid = u_s)
    (hSpkReg : (isGameSpk P tr.mst.hyb.base.spkBundles sessEntry.peerSpkPk ||
      isAdvRegistered P tr.mst.hyb.base.advKeys sessEntry.peerSpkPk) = true)
    (hSpkNe : P.pow8 sessEntry.peerSpkPk ≠ P.pow8 bEntry.spkPk)
    (hDh1 : P.x25519 uEntry_s.secIKA0 sessEntry.peerSpkPk = P.x25519 bEntry.spkSk ikAPk_hdr) :
    badAuthM5Dh1StrongLatched P maxLen tr = true := by
  have hFindU_r := find_principals_eq_some_of_mem hKS.1.1 huMem_r
  have hFindU_s := find_principals_eq_some_of_mem hKS.1.1 huMem_s
  have hFindB := find_spkBundles_flatIdx_eq_some_of_mem hKS.1.2.1 hbMem
  have huIk_r := hKS.1.2.2.2.1 (u_r, senderEntry) huMem_r
  have huIk_s := hKS.1.2.2.2.1 (u_s, uEntry_s) huMem_s
  have hbSpk := hKS.1.2.2.2.2.1 ((k, j), bEntry) hbMem
  have hLengths := validAuthKeyStoresFull_lengths_le S P tr.mst.hyb.base hKS
  have hSpkUnique : ∀ kv ∈ tr.mst.hyb.base.spkBundles,
      kv.2.spkSk.length = 32 ∧ kv.2.spkPk = P.x25519Base kv.2.spkSk ∧
      ((spkBundleFlatIdxVal S kv.1 == spkBundleFlatIdxVal S (k, j)) = true →
        kv.2.spkSk = bEntry.spkSk) := by
    intro kv hkv
    have hkvSpk := hKS.1.2.2.2.2.1 kv hkv
    refine ⟨hkvSpk.1, hkvSpk.2.1, fun hFlatEq => ?_⟩
    have hFB1 := find_spkBundles_flatIdx_eq_some_of_mem hKS.1.2.1 hkv
    rw [beq_iff_eq.mp hFlatEq, hFindB] at hFB1
    injection hFB1 with hPair; injection hPair with _ hbEq; rw [hbEq]
  rcases dh1_eq_imp_initAuthDh1Cand_eq_of_pow8_spk_ne_any_sender P hP
    (spkBundleFlatIdxVal S (k, j)) tr.mst.hyb.base.principals tr.mst.hyb.base.spkBundles
    (tr.mst.hyb.base.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) tr.mst.hyb.base.advKeys
    sessEntry u_s uEntry_s senderEntry bEntry ikAPk_hdr huIk_s huIk_r ⟨hbSpk.1, hbSpk.2.1⟩
    (by rw [hsSender]; exact hFindU_s) hSpkUnique hLengths.2.1 rfl hKS.1.2.2.2.2.2.2
    hSpkReg hPowIk hSpkNe hDh1 with ⟨hGuard, hCandEq⟩
  have hGuardNE : (!(lookupAuthSpkSkTake S P
      (eraseSpkBundlesFg S (spkBundleFlatIdxVal S (k, j)) tr.mst.hyb.base.spkBundles)
      (tr.mst.hyb.base.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk)))
      sessEntry.peerSpkPk).isEmpty) = true := (Bool.and_eq_true_iff.mp hGuard).1
  have huLt : u_r < S.N_id := hKS.1.1.1 (u_r, senderEntry) huMem_r
  have hbLt : spkBundleFlatIdxVal S (k, j) < S.N_spk_tot :=
    List.mem_range.mp (spkBundleFlatIdxVal_mem_range hKS.1.2.1 hbMem)
  refine badAuthM5Dh1StrongLatched_of_at P maxLen u_r (spkBundleFlatIdxVal S (k, j)) tr huLt hbLt ?_
  unfold badAuthM5Dh1StrongAt; rw [hFindU_r, hFindB]; dsimp only
  rw [huNC, Bool.true_and, List.take_of_length_le hSendLen]
  refine Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inr
    (List.any_eq_true.mpr ⟨(u_s, sessEntry.peerSpkPk), hSendRecMem, ?_⟩))))
  rw [Bool.and_eq_true]
  refine ⟨hGuardNE, beq_iff_eq.mpr ?_⟩
  have hDef : initSendRecDh1Cand S P tr.mst.hyb.base.principals
      (eraseSpkBundlesFg S (spkBundleFlatIdxVal S (k, j)) tr.mst.hyb.base.spkBundles)
      (tr.mst.hyb.base.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk)))
      (u_s, sessEntry.peerSpkPk) =
      initAuthDh1Cand S P tr.mst.hyb.base.principals
        (eraseSpkBundlesFg S (spkBundleFlatIdxVal S (k, j)) tr.mst.hyb.base.spkBundles)
        (tr.mst.hyb.base.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) sessEntry := by
    unfold initSendRecDh1Cand initAuthDh1Cand; rw [hsSender]
  rw [hDef, hCandEq]

/-- Helper: Subcase 4B (adversarial key in `advKeys` with `pow8 bEntry.spkPk = pow8 spkB`)
    triggers `badAuthM5Dh1StrongLatched` (Clause 3). -/
theorem badDh1Strong_of_sendRec_advKey_pow8_eq {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxLen : ℕ) (tr : AuthM5G4TraceState S)
    (hKS : ValidAuthKeyStoresFull S P tr.mst.hyb.base)
    (hNoEc : hasEcPkCollisionAuth P tr.mst.hyb = false)
    (hSendLen : tr.sendRecs.length ≤ S.N_dh)
    {uIdx k j : ℕ} {uEntry : PrincipalEntry} {bEntry : SpkBundleEntry}
    {s : AuthInitiatorEntry S}
    (huMem : (uIdx, uEntry) ∈ tr.mst.hyb.base.principals)
    (huNC : (!uEntry.corrupted) = true)
    (hbMem : ((k, j), bEntry) ∈ tr.mst.hyb.base.spkBundles)
    (hSendRecMem : (uIdx, s.peerSpkPk) ∈ tr.sendRecs)
    (hsMem : s ∈ tr.mst.hyb.base.sessions)
    (hsSender : sessionSenderIdx s.sid = uIdx)
    (hAdvReg : isAdvRegistered P tr.mst.hyb.base.advKeys s.peerSpkPk = true)
    (hPowEq : P.pow8 bEntry.spkPk = P.pow8 s.peerSpkPk) :
    badAuthM5Dh1StrongLatched P maxLen tr = true := by
  have hFindU := find_principals_eq_some_of_mem hKS.1.1 huMem
  have hFindB := find_spkBundles_flatIdx_eq_some_of_mem hKS.1.2.1 hbMem
  have huIk := hKS.1.2.2.2.1 (uIdx, uEntry) huMem
  have hLengths := validAuthKeyStoresFull_lengths_le S P tr.mst.hyb.base hKS
  have hsTake : s ∈ tr.mst.hyb.base.sessions.take S.N_dh := by
    rw [List.take_of_length_le hLengths.2.2.2]; exact hsMem
  have hCand := (subcase4B_advKey_imp_badAuthFgDh1AtNonEmpty P hP maxLen uIdx
    (spkBundleFlatIdxVal S (k, j)) tr.mst.hyb tr.advRoLog tr.respRecs hNoEc hFindU hFindB huNC
    huIk hKS.1.2.2.2.2.2.2 hsTake hsSender hAdvReg hPowEq).1
  have hFindNone := find_nonEmpty_eraseSpkBundlesFg_eq_none_of_noEc P tr.mst.hyb hNoEc hbMem rfl
    hPowEq
  have hNE : (!(lookupAuthSpkSkTake S P
      (eraseSpkBundlesFg S (spkBundleFlatIdxVal S (k, j)) tr.mst.hyb.base.spkBundles)
      (tr.mst.hyb.base.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) s.peerSpkPk).isEmpty) = true := by
    unfold lookupAuthSpkSkTake; dsimp only
    rw [hFindNone]; dsimp only
    cases hFA : (tr.mst.hyb.base.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))).find?
        (fun (_, wPk) => wPk == P.pow8 s.peerSpkPk) with
    | none =>
      unfold isAdvRegistered at hAdvReg
      rcases List.any_eq_true.mp hAdvReg with ⟨⟨sk0, pk0⟩, hkv, hP0⟩
      exact False.elim (List.find?_eq_none.mp hFA (sk0, P.pow8 pk0)
        (List.mem_map.mpr ⟨(sk0, pk0), hkv, rfl⟩)
        (beq_iff_eq.mpr (beq_iff_eq.mp hP0).symm))
    | some ap =>
      dsimp only
      rcases ap with ⟨ap1, ap2⟩
      rcases List.mem_map.mp (List.mem_of_find?_eq_some hFA) with ⟨⟨sk0, pk0⟩, hkv, hEq⟩
      injection hEq with hSkEq _
      subst hSkEq
      have h32 := (hKS.1.2.2.2.2.2.2 (sk0, pk0) hkv).1
      cases hSkC : sk0 <;> simp_all
  have huLt : uIdx < S.N_id := hKS.1.1.1 (uIdx, uEntry) huMem
  have hbLt : spkBundleFlatIdxVal S (k, j) < S.N_spk_tot :=
    List.mem_range.mp (spkBundleFlatIdxVal_mem_range hKS.1.2.1 hbMem)
  refine badAuthM5Dh1StrongLatched_of_at P maxLen uIdx (spkBundleFlatIdxVal S (k, j)) tr huLt hbLt ?_
  unfold badAuthM5Dh1StrongAt; rw [hFindU, hFindB]; dsimp only
  rw [huNC, Bool.true_and, List.take_of_length_le hSendLen]
  refine Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inr
    (List.any_eq_true.mpr ⟨(uIdx, s.peerSpkPk), hSendRecMem, ?_⟩))))
  rw [Bool.and_eq_true]
  refine ⟨hNE, beq_iff_eq.mpr ?_⟩
  have hDef : initSendRecDh1Cand S P tr.mst.hyb.base.principals
      (eraseSpkBundlesFg S (spkBundleFlatIdxVal S (k, j)) tr.mst.hyb.base.spkBundles)
      (tr.mst.hyb.base.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk)))
      (uIdx, s.peerSpkPk) =
      initAuthDh1CandNonEmpty S P tr.mst.hyb.base.principals
        (eraseSpkBundlesFg S (spkBundleFlatIdxVal S (k, j)) tr.mst.hyb.base.spkBundles)
        (tr.mst.hyb.base.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) s := by
    unfold initSendRecDh1Cand initAuthDh1CandNonEmpty lookupAuthSpkSkTake lookupSpkSkTakeNonEmpty
    rw [hsSender]; rfl
  rw [hDef, hCand]

/-- Core forward isolation: if an unmatched uncorrupted-honest-sender receive has `secrets` with
    `AuthM5SendRoOrigin`, then `isAuthG3Abort` or `badAuthM5Dh1StrongLatched` holds. -/
theorem b2Recv_sendRoOrigin_imp_abort_or_badDh1 {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxLen : ℕ) (bs : AuthM5B2TraceState S)
    (hKS : ValidAuthKeyStoresFull S P bs.tr.mst.hyb.base)
    (hSendLen : bs.tr.sendRecs.length ≤ S.N_dh)
    {k : Fin S.N_id} {j : Fin S.N_recv} {u_r : ℕ}
    {kEntry senderEntry : PrincipalEntry} {bEntry : SpkBundleEntry}
    {opkPk? dh4? : Option Bytes} {ss_r : Bytes}
    {rKem : _root_.SignalPqxdh.Security.RecvKemRecord} {hdr : HandshakeHdr}
    (hr : ValidAuthRespHandshake S P { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs }
      k j kEntry bEntry opkPk? dh4? ss_r rKem hdr)
    (hFp : findHonestPrincipal P bs.tr.mst.hyb.base.principals hdr.ikAPk = some (u_r, senderEntry))
    (hHon : (!senderEntry.corrupted) = true)
    (hOrig : AuthM5SendRoOrigin S P bs (recvHandshakeSecrets P kEntry bEntry dh4? ss_r hdr)) :
    isAuthG3Abort P { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs } = true ∨
    badAuthM5Dh1StrongLatched P maxLen bs.tr = true := by
  let hstDec := { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs }
  by_cases hAbDec : isAuthG3Abort P hstDec = true
  · exact Or.inl hAbDec
  · right
    have hAbDecF : isAuthG3Abort P hstDec = false := Bool.eq_false_iff.mpr hAbDec
    have hNoBadKem : hasBadKemShCrAuth P hstDec = false := by
      unfold isAuthG3Abort at hAbDecF; exact (Bool.or_eq_false_iff.mp hAbDecF).2
    have hNoEcDec : hasEcPkCollisionAuth P hstDec = false := by
      unfold isAuthG3Abort at hAbDecF
      exact (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp
        (Bool.or_eq_false_iff.mp hAbDecF).1).1).1
    have hNoEc : hasEcPkCollisionAuth P bs.tr.mst.hyb = false := hNoEcDec
    rcases hOrig with ⟨st0, u, uEntry0, uEntry, bundle, kemCoins, ss_s,
      sessEntry, s_ideal, initRec, hKS0, hSub0, hFU0, hIkEq, hKosk0,
      hPeerIk, hPeerSpk, hPeerPq, hVi, hSecEq, hInSend, hNonId⟩
    have hViDec : ValidIdealAuthSession S P hstDec s_ideal sessEntry u.val uEntry kemCoins ss_s
        initRec := hVi
    rcases secrets_eq_imp_components P hP hstDec hNoBadKem hViDec hr hSecEq.symm with
      ⟨_, hDh1, _, _, _, _, _⟩
    have hFp' : bs.tr.mst.hyb.base.principals.find? (fun (_, e) => P.pow8 hdr.ikAPk == P.pow8 e.ikAPk) =
        some (u_r, senderEntry) := hFp
    have huMem_r : (u_r, senderEntry) ∈ bs.tr.mst.hyb.base.principals := List.mem_of_find?_eq_some hFp'
    have hPowIk_r : P.pow8 hdr.ikAPk = P.pow8 senderEntry.ikAPk :=
      beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) =>
        P.pow8 hdr.ikAPk == P.pow8 x.2.ikAPk) hFp')
    have hkMem : (k.val, kEntry) ∈ bs.tr.mst.hyb.base.principals := hr.1
    have hbMem : ((k.val, j.val), bEntry) ∈ bs.tr.mst.hyb.base.spkBundles := hr.2.1
    have hSessSpk : sessEntry.peerSpkPk = bundle.spkB := by rw [hVi.2.2.2.2.2.1, hPeerSpk]
    have hSendIdx : sessionSenderIdx sessEntry.sid = u.val := by
      rw [hVi.2.1, hVi.2.2.2.2.2.2.2.2.2.1]
    by_cases hPowSpk : P.pow8 bEntry.spkPk = P.pow8 s_ideal.peerSpkPk
    · have hMatch := secrets_eq_imp_matchIdealAuthHandshake_of_pow8_spk_eq P hP hstDec
        hKS.1 hNoBadKem hViDec hr hPowSpk hSecEq.symm
      by_cases hIn0 : ∃ b0, ((k.val, j.val), b0) ∈ st0.spkBundles
      · exfalso
        rcases hIn0 with ⟨b0, hb0Mem0⟩
        unfold matchIdealAuthHandshake at hMatch
        simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
        rcases hMatch with ⟨⟨⟨⟨⟨⟨_, hPowIkB⟩, _⟩, _⟩, _⟩, hPqEq⟩, _⟩
        have hCond := subcase4A_sendRoOrigin_imp_idealSend P st0 bs.tr.mst.hyb hKS0 hSub0
          hKS.1 hNoEc hkMem hbMem hb0Mem0
          (by rw [hPowIkB, hPeerIk]) (by rw [hPowSpk, hPeerSpk]) (by rw [hPqEq, hPeerPq])
        cases hFP0 : findHonestPrincipal P st0.principals bundle.ikB <;>
          simp only [hFP0] at hCond hNonId <;> (rw [hNonId] at hCond; cases hCond)
      · have hNotIn0 : ∀ b0, ((k.val, j.val), b0) ∉ st0.spkBundles := fun b0 hb0 => hIn0 ⟨b0, hb0⟩
        unfold matchIdealAuthHandshake at hMatch
        simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
        rcases hMatch with ⟨⟨⟨⟨⟨⟨hPowIkA, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
        have huMem_s : (u.val, uEntry) ∈ bs.tr.mst.hyb.base.principals := hVi.2.2.2.2.2.2.2.2.1
        have hsIkPk : s_ideal.ikAPk = uEntry.ikAPk := hVi.2.2.2.2.2.2.2.2.2.2.1
        have hNodupPrin := nodup_principals_of_hasEcPkCollisionAuth_false P bs.tr.mst.hyb hNoEc
        have hPrinEq : (u_r, senderEntry) = (u.val, uEntry) :=
          eq_of_nodup_map_auth (fun (_, e) => P.pow8 e.ikAPk) hNodupPrin huMem_r huMem_s
            (by dsimp only; rw [← hPowIk_r, hPowIkA, hsIkPk])
        have huEntryEq : senderEntry = uEntry := congrArg Prod.snd hPrinEq
        rw [huEntryEq] at hHon
        rcases Bool.or_eq_true_iff.mp hKosk0 with hGame0 | hAdv0
        · exfalso
          have hEcT := (subcase4B_honest_spk_imp_hasEcPkCollisionAuth P st0 bs.tr.mst.hyb
            hNotIn0 (hSub0.subSpk P) hbMem hGame0 (by rw [hPowSpk, hPeerSpk])).1
          rw [hNoEc] at hEcT; cases hEcT
        · have hAdv1 : isAdvRegistered P bs.tr.mst.hyb.base.advKeys sessEntry.peerSpkPk = true := by
            rw [hSessSpk]; unfold isAdvRegistered at hAdv0 ⊢
            rcases List.any_eq_true.mp hAdv0 with ⟨kv, hkv, hP0⟩
            exact List.any_eq_true.mpr ⟨kv, hSub0.subAdv kv hkv, hP0⟩
          exact badDh1Strong_of_sendRec_advKey_pow8_eq P hP maxLen bs.tr hKS hNoEc hSendLen
            huMem_s hHon hbMem (hSessSpk ▸ hInSend) hVi.1 hSendIdx hAdv1
            (by rw [hPowSpk, hPeerSpk, ← hSessSpk])
    · have hSpkReg := isGameSpk_or_isAdvRegistered_mono_of_traceSub P hSub0
        sessEntry.peerSpkPk (by rw [hSessSpk]; exact hKosk0)
      exact badDh1Strong_of_sendRec_spk_ne P hP maxLen bs.tr hKS hSendLen huMem_r hHon hPowIk_r
        hVi.2.2.2.2.2.2.2.2.1 hbMem (hSessSpk ▸ hInSend) hSendIdx hSpkReg
        (fun h => hPowSpk (by rw [← h, hSessSpk, hPeerSpk]))
        (by rw [hSessSpk, ← hPeerSpk]; exact hDh1)

/-- Core forward isolation for Origin 3 (`AuthM5NonB2RespOrigin`): either `isAuthG3Abort` or
    `badAuthM5Dh1StrongLatched` holds. -/
theorem b2Recv_nonB2RespOrigin_imp_abort_or_badDh1 {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxLen : ℕ) (bs : AuthM5B2TraceState S)
    (hKS : ValidAuthKeyStoresFull S P bs.tr.mst.hyb.base)
    (hAdvLen : bs.tr.mst.hyb.base.advKeys.length ≤ maxLen)
    (hRespLen : bs.tr.respRecs.length ≤ S.N_sess_tot)
    {u_r k j : ℕ} {senderEntry : PrincipalEntry} {bEntry : SpkBundleEntry}
    {ikAPk_hdr secrets : Bytes}
    (huMem : (u_r, senderEntry) ∈ bs.tr.mst.hyb.base.principals)
    (huNC : (!senderEntry.corrupted) = true)
    (hPowIk : P.pow8 ikAPk_hdr = P.pow8 senderEntry.ikAPk)
    (hHdrLen : ikAPk_hdr.length = 32)
    (hbMem : ((k, j), bEntry) ∈ bs.tr.mst.hyb.base.spkBundles)
    (hDh1 : FgGapDh.extractDh1 secrets = P.x25519 bEntry.spkSk ikAPk_hdr)
    (hOrig : AuthM5NonB2RespOrigin S P bs secrets) :
    isAuthG3Abort P bs.tr.mst.hyb = true ∨ badAuthM5Dh1StrongLatched P maxLen bs.tr = true := by
  by_cases hAb : isAuthG3Abort P bs.tr.mst.hyb = true
  · exact Or.inl hAb
  · right
    have hAbF : isAuthG3Abort P bs.tr.mst.hyb = false := Bool.eq_false_iff.mpr hAb
    have hNoEc : hasEcPkCollisionAuth P bs.tr.mst.hyb = false := by
      unfold isAuthG3Abort at hAbF
      exact (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp
        (Bool.or_eq_false_iff.mp hAbF).1).1).1
    rcases hOrig with ⟨r, b_r, hrMem, hbrMem, hrLen, hrDh1, hCase⟩
    by_cases hNe : r.bKey ≠ (k, j)
    · exact badDh1Strong_of_respRec_ne P hP maxLen bs.tr hKS hRespLen huMem huNC hPowIk hbMem
        hrMem hbrMem hNe (hrDh1.symm.trans hDh1)
    · push Not at hNe
      have hbrEq : b_r = bEntry := by
        have hF1 := find_spkBundles_flatIdx_eq_some_of_mem hKS.1.2.1 (hNe ▸ hbrMem)
        have hF2 := find_spkBundles_flatIdx_eq_some_of_mem hKS.1.2.1 hbMem
        rw [hF2] at hF1; injection hF1 with hP1; injection hP1 with _ hE; exact hE.symm
      subst hbrEq
      have hbSk32 : b_r.spkSk.length = 32 := (hKS.1.2.2.2.2.1 ((k, j), b_r) hbMem).1
      have hPowR : P.pow8 r.ikAPk = P.pow8 senderEntry.ikAPk :=
        (hP.x25519_inj_pow8 b_r.spkSk r.ikAPk ikAPk_hdr hbSk32 hrLen hHdrLen
          (hrDh1.symm.trans hDh1)).trans hPowIk
      rcases hCase with ⟨sk_a, pk_a, hAdv, hPowA⟩ | ⟨u_p, pE, hpMem, hPowP, hCorr⟩
      · exact badDh1Strong_of_advKey_pow8_eq P maxLen bs.tr hKS hAdvLen huMem huNC hbMem hAdv
          (hPowA.symm.trans hPowR)
      · exfalso
        have hNodup := nodup_principals_of_hasEcPkCollisionAuth_false P bs.tr.mst.hyb hNoEc
        have hEq := eq_of_nodup_map_auth (fun (_, e) => P.pow8 e.ikAPk) hNodup hpMem huMem
          (by dsimp only; rw [← hPowP, hPowR])
        have hPEq : pE = senderEntry := congrArg Prod.snd hEq
        subst hPEq; rw [hCorr] at huNC; cases huNC

/-- Core forward isolation for Origin 4 (earlier Type-(b2) source record `sr ∈ bs.b2SrcRecs`):
    either `isAuthG3Abort`, `badAuthM5Dh1StrongLatched`, or `sr.uIdx = u_r`. -/
theorem b2Recv_b2SrcOrigin_imp_abort_or_badDh1_or_same_sender {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxLen : ℕ) (bs : AuthM5B2TraceState S)
    (hKS : ValidAuthKeyStoresFull S P bs.tr.mst.hyb.base)
    (hRespLen : bs.tr.respRecs.length ≤ S.N_sess_tot)
    {u_r k j : ℕ} {senderEntry : PrincipalEntry} {bEntry : SpkBundleEntry}
    {ikAPk_hdr secrets : Bytes} {sr : AuthM5B2SrcRec}
    (huMem : (u_r, senderEntry) ∈ bs.tr.mst.hyb.base.principals)
    (huNC : (!senderEntry.corrupted) = true)
    (hPowIk : P.pow8 ikAPk_hdr = P.pow8 senderEntry.ikAPk)
    (hHdrLen : ikAPk_hdr.length = 32)
    (hbMem : ((k, j), bEntry) ∈ bs.tr.mst.hyb.base.spkBundles)
    (hDh1 : FgGapDh.extractDh1 secrets = P.x25519 bEntry.spkSk ikAPk_hdr)
    (hValidSr : ValidB2SrcRec S P bs sr) (hSecSr : sr.secrets = secrets) :
    isAuthG3Abort P bs.tr.mst.hyb = true ∨
    badAuthM5Dh1StrongLatched P maxLen bs.tr = true ∨
    sr.uIdx = u_r := by
  by_cases hAb : isAuthG3Abort P bs.tr.mst.hyb = true
  · exact Or.inl hAb
  · have hAbF : isAuthG3Abort P bs.tr.mst.hyb = false := Bool.eq_false_iff.mpr hAb
    have hNoEc : hasEcPkCollisionAuth P bs.tr.mst.hyb = false := by
      unfold isAuthG3Abort at hAbF
      exact (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp
        (Bool.or_eq_false_iff.mp hAbF).1).1).1
    rcases hValidSr with ⟨_, uE0, k0, j0, kE0, bE0, opk0?, dh40?, ss0, rKem0, hdr0, rRec0,
      hbKey0, hu0Mem, hPow0, hr0, hSec0, hrRec0Mem, hrRec0Bk, hrRec0Ik, _, hHdr0Len⟩
    have hDh10 : FgGapDh.extractDh1 secrets = P.x25519 bE0.spkSk rRec0.ikAPk := by
      rw [← hSecSr, hSec0, hrRec0Ik]; unfold recvHandshakeSecrets
      exact extractDh1_buildSecrets (hP.toWellFormedPrimitivesδ.x25519_len bE0.spkSk hdr0.ikAPk)
    by_cases hNe : rRec0.bKey ≠ (k, j)
    · right; left
      exact badDh1Strong_of_respRec_ne P hP maxLen bs.tr hKS hRespLen huMem huNC hPowIk hbMem
        hrRec0Mem (by rw [hrRec0Bk]; exact hr0.2.1) hNe (hDh10.symm.trans hDh1)
    · push Not at hNe
      have hbE0Mem : ((k, j), bE0) ∈ bs.tr.mst.hyb.base.spkBundles := by
        have hKeyEq : (k0.val, j0.val) = (k, j) := hrRec0Bk.symm.trans hNe
        rw [← hKeyEq]; exact hr0.2.1
      have hbE0Eq : bE0 = bEntry := by
        have hF1 := find_spkBundles_flatIdx_eq_some_of_mem hKS.1.2.1 hbE0Mem
        have hF2 := find_spkBundles_flatIdx_eq_some_of_mem hKS.1.2.1 hbMem
        rw [hF2] at hF1; injection hF1 with hP1; injection hP1 with _ hE; exact hE.symm
      subst hbE0Eq
      have hbSk32 : bE0.spkSk.length = 32 := (hKS.1.2.2.2.2.1 ((k, j), bE0) hbMem).1
      have hPowEq : P.pow8 uE0.ikAPk = P.pow8 senderEntry.ikAPk := by
        rw [← hPow0, ← hrRec0Ik]
        exact (hP.x25519_inj_pow8 bE0.spkSk rRec0.ikAPk ikAPk_hdr hbSk32
          (by rw [hrRec0Ik]; exact hHdr0Len) hHdrLen (hDh10.symm.trans hDh1)).trans hPowIk
      have hNodup := nodup_principals_of_hasEcPkCollisionAuth_false P bs.tr.mst.hyb hNoEc
      have hEq := eq_of_nodup_map_auth (fun (_, e) => P.pow8 e.ikAPk) hNodup hu0Mem huMem hPowEq
      right; right; exact congrArg Prod.fst hEq

/-- Reverse RO-cache isolation (1/3): an adversarial `roQuery` querying `sr.secrets` while `sr.uIdx`
    is uncorrupted triggers `badAuthM5Dh1StrongLatched` (Clause 2). -/
theorem b2SrcRec_hit_by_roQuery_imp_badDh1 {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxLen : ℕ) (bs : AuthM5B2TraceState S)
    (hKS : ValidAuthKeyStoresFull S P bs.tr.mst.hyb.base)
    (hRoLen : (bs.tr.advRoLog.length + 1) ≤ maxLen)
    {sr : AuthM5B2SrcRec} (hValidSr : ValidB2SrcRec S P bs sr)
    (hNC : ∀ uE, bs.tr.mst.hyb.base.principals.find? (fun (u, _) => u == sr.uIdx) =
      some (sr.uIdx, uE) → (!uE.corrupted) = true) :
    badAuthM5Dh1StrongLatched P maxLen
      { bs.tr with advRoLog := sr.secrets :: bs.tr.advRoLog } = true := by
  rcases hValidSr with ⟨_, uE, k, j, kE, bE, _, dh4?, ss_r, _, hdr, _,
    _, huMem, hPowU, hr, hSec, _, _, _, _, _⟩
  have hFU := find_principals_eq_some_of_mem hKS.1.1 huMem
  have huNC := hNC uE hFU
  have hDh1 : FgGapDh.extractDh1 sr.secrets = P.x25519 bE.spkSk hdr.ikAPk := by
    rw [hSec]; unfold recvHandshakeSecrets
    exact extractDh1_buildSecrets (hP.toWellFormedPrimitivesδ.x25519_len bE.spkSk hdr.ikAPk)
  exact badDh1Strong_of_mem_advRoLog P hP maxLen
    { bs.tr with advRoLog := sr.secrets :: bs.tr.advRoLog } hKS
    (by dsimp; omega) huMem huNC hPowU hr.2.1 (List.mem_cons_self ..) hDh1

/-- Reverse RO-cache isolation (2/3): a later non-ideal `send` producing `secrets = sr.secrets`
    while `sr.uIdx` is uncorrupted triggers `isAuthG3Abort` or `badAuthM5Dh1StrongLatched` on the
    post-send state `bs'`. -/
theorem b2SrcRec_hit_by_nonIdealSend_imp_abort_or_badDh1 {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxLen : ℕ)
    (bs bs' : AuthM5B2TraceState S)
    (hKS0 : ValidAuthKeyStoresFull S P bs.tr.mst.hyb.base)
    (hKS' : ValidAuthKeyStoresFull S P bs'.tr.mst.hyb.base)
    (hSub : AuthHybridTraceSub bs.tr.mst.hyb bs'.tr.mst.hyb)
    (hSendLen' : bs'.tr.sendRecs.length ≤ S.N_dh)
    {sr : AuthM5B2SrcRec} (hValidSr : ValidB2SrcRec S P bs sr)
    (hNC' : ∀ uE, bs'.tr.mst.hyb.base.principals.find? (fun (u, _) => u == sr.uIdx) =
      some (sr.uIdx, uE) → (!uE.corrupted) = true)
    {u : Fin S.N_id} {uEntry : PrincipalEntry} {bundle : PreKeyBundleInput}
    {kemCoins ss_s : Bytes} {sessEntry : AuthInitiatorEntry S}
    {s_ideal : IdealAuthSession S} {initRec : _root_.SignalPqxdh.Security.InitKemRecord S}
    (hKosk0 : (isGameSpk P bs.tr.mst.hyb.base.spkBundles bundle.spkB ||
      isAdvRegistered P bs.tr.mst.hyb.base.advKeys bundle.spkB) = true)
    (hPeerIk : s_ideal.peerIkPk = bundle.ikB)
    (hPeerSpk : s_ideal.peerSpkPk = bundle.spkB)
    (hPeerPq : s_ideal.peerPqspkPk = bundle.pqspkB)
    (hVi' : ValidIdealAuthSession S P bs'.tr.mst.hyb s_ideal sessEntry u.val uEntry kemCoins ss_s
      initRec)
    (hSecEq : idealSessionSecrets P uEntry sessEntry.ekASk ss_s s_ideal = sr.secrets)
    (hInSend' : (u.val, bundle.spkB) ∈ bs'.tr.sendRecs)
    (hNonId : (let peerPrincipal? := findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB
      let isFreshPeer := match peerPrincipal? with | some (_, p) => !p.corrupted | none => false
      let pqspkHon :=
        (checkBundleProvenanceExact P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles
          bs.tr.mst.hyb.base.opkEntries bundle).2.2
      let spkHonIdeal := checkBundleSpkHonIdeal P bs.tr.mst.hyb.base.principals
        bs.tr.mst.hyb.base.spkBundles bundle
      isFreshPeer || (peerPrincipal?.isSome && spkHonIdeal && pqspkHon)) = false) :
    isAuthG3Abort P bs'.tr.mst.hyb = true ∨ badAuthM5Dh1StrongLatched P maxLen bs'.tr = true := by
  by_cases hAb' : isAuthG3Abort P bs'.tr.mst.hyb = true
  · exact Or.inl hAb'
  · right
    have hAbF' : isAuthG3Abort P bs'.tr.mst.hyb = false := Bool.eq_false_iff.mpr hAb'
    have hNoBadKem' : hasBadKemShCrAuth P bs'.tr.mst.hyb = false := by
      unfold isAuthG3Abort at hAbF'; exact (Bool.or_eq_false_iff.mp hAbF').2
    have hNoEc' : hasEcPkCollisionAuth P bs'.tr.mst.hyb = false := by
      unfold isAuthG3Abort at hAbF'
      exact (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp
        (Bool.or_eq_false_iff.mp hAbF').1).1).1
    rcases hValidSr with ⟨_, uE0, k, j, kE0, bE, opkPk?, dh4?, ss_r, rKem, hdr, _,
      _, hu0Mem, hPow0, hr0, hSecSr, _, _, _, _, _⟩
    rcases hSub.base_sub.exists_prin hu0Mem with ⟨uE', hu'Mem, _, huIkEq⟩
    have huNC' := hNC' uE' (find_principals_eq_some_of_mem hKS'.1.1 hu'Mem)
    rcases validAuthRespHandshake_of_traceSub P hSub hr0 with ⟨kE', hkSecEq, _, hr'⟩
    have hSecEq' : idealSessionSecrets P uEntry sessEntry.ekASk ss_s s_ideal =
        recvHandshakeSecrets P kE' bE dh4? ss_r hdr := by
      rw [hSecEq, hSecSr]; unfold recvHandshakeSecrets; rw [hkSecEq]
    rcases secrets_eq_imp_components P hP bs'.tr.mst.hyb hNoBadKem' hVi' hr' hSecEq' with
      ⟨_, hDh1, _, _, _, _, _⟩
    have hSessSpk : sessEntry.peerSpkPk = bundle.spkB := by rw [hVi'.2.2.2.2.2.1, hPeerSpk]
    have hSendIdx : sessionSenderIdx sessEntry.sid = u.val := by
      rw [hVi'.2.1, hVi'.2.2.2.2.2.2.2.2.2.1]
    by_cases hPowSpk : P.pow8 bE.spkPk = P.pow8 s_ideal.peerSpkPk
    · exfalso
      have hMatch := secrets_eq_imp_matchIdealAuthHandshake_of_pow8_spk_eq P hP bs'.tr.mst.hyb
        hKS'.1 hNoBadKem' hVi' hr' hPowSpk hSecEq'
      unfold matchIdealAuthHandshake at hMatch
      simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
      rcases hMatch with ⟨⟨⟨⟨⟨⟨_, hPowIkB⟩, _⟩, _⟩, _⟩, hPqEq⟩, _⟩
      have hCond := subcase4A_sendRoOrigin_imp_idealSend P bs.tr.mst.hyb.base bs'.tr.mst.hyb
        hKS0.1 hSub.base_sub hKS'.1 hNoEc' hr'.1 hr'.2.1 hr0.2.1
        (by rw [hPowIkB, hPeerIk]) (by rw [hPowSpk, hPeerSpk]) (by rw [hPqEq, hPeerPq])
      cases hFP0 : findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB <;>
        simp only [hFP0] at hCond hNonId <;> (rw [hNonId] at hCond; cases hCond)
    · have hSpkReg := isGameSpk_or_isAdvRegistered_mono_of_traceSub P hSub.base_sub
        sessEntry.peerSpkPk (by rw [hSessSpk]; exact hKosk0)
      exact badDh1Strong_of_sendRec_spk_ne P hP maxLen bs'.tr hKS' hSendLen' hu'Mem huNC'
        (hPow0.trans (congrArg P.pow8 huIkEq.symm)) hVi'.2.2.2.2.2.2.2.2.1 hr'.2.1
        (hSessSpk ▸ hInSend') hSendIdx hSpkReg (fun h => hPowSpk (by rw [← h, hSessSpk, hPeerSpk]))
        (by rw [hSessSpk, ← hPeerSpk]; exact hDh1)

/-- Reverse RO-cache isolation (3/3): a later non-(b2) receive query computing `secrets = sr.secrets`
    while `sr.uIdx` is uncorrupted triggers `isAuthG3Abort` or `badAuthM5Dh1StrongLatched` on the
    post-receive state `bs'`. -/
theorem b2SrcRec_hit_by_nonB2Recv_imp_abort_or_badDh1 {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxLen : ℕ) (bs : AuthM5B2TraceState S)
    (hKS : ValidAuthKeyStoresFull S P bs.tr.mst.hyb.base)
    (hAdvLen : bs.tr.mst.hyb.base.advKeys.length ≤ maxLen)
    (hRespLen : bs.tr.respRecs.length + 1 ≤ S.N_sess_tot)
    {sr : AuthM5B2SrcRec} (hValidSr : ValidB2SrcRec S P bs sr)
    (hNC : ∀ uE, bs.tr.mst.hyb.base.principals.find? (fun (u, _) => u == sr.uIdx) =
      some (sr.uIdx, uE) → (!uE.corrupted) = true)
    {k j : ℕ} {bEntry : SpkBundleEntry} {msg : PreKeyMsg}
    (hbMem : ((k, j), bEntry) ∈ bs.tr.mst.hyb.base.spkBundles)
    (hKosk : koskSenderOk P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.advKeys msg.hdr.ikAPk = true)
    (hIkLen : msg.hdr.ikAPk.length = 32)
    (hNonB2 : match findHonestPrincipal P bs.tr.mst.hyb.base.principals msg.hdr.ikAPk with
      | some (_, sE) => sE.corrupted = true
      | none => True)
    (hDh1Eq : P.x25519 bEntry.spkSk msg.hdr.ikAPk = FgGapDh.extractDh1 sr.secrets) :
    let rRec : AuthRespRecord := { bKey := (k, j), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
    isAuthG3Abort P bs.tr.mst.hyb = true ∨
    badAuthM5Dh1StrongLatched P maxLen { bs.tr with respRecs := rRec :: bs.tr.respRecs } = true := by
  dsimp only
  by_cases hAb : isAuthG3Abort P bs.tr.mst.hyb = true
  · exact Or.inl hAb
  · right
    have hAbF : isAuthG3Abort P bs.tr.mst.hyb = false := Bool.eq_false_iff.mpr hAb
    have hNoEc : hasEcPkCollisionAuth P bs.tr.mst.hyb = false := by
      unfold isAuthG3Abort at hAbF
      exact (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp
        (Bool.or_eq_false_iff.mp hAbF).1).1).1
    rcases hValidSr with ⟨_, uE, k0, j0, kE0, bE0, _, dh40?, ss0, _, hdr0, _,
      hbKey0, huMem, hPow0, hr0, hSec0, _, _, _, _, hHdr0Len⟩
    have huNC := hNC uE (find_principals_eq_some_of_mem hKS.1.1 huMem)
    have hDh1Sr : FgGapDh.extractDh1 sr.secrets = P.x25519 bE0.spkSk hdr0.ikAPk := by
      rw [hSec0]; unfold recvHandshakeSecrets
      exact extractDh1_buildSecrets (hP.toWellFormedPrimitivesδ.x25519_len bE0.spkSk hdr0.ikAPk)
    by_cases hNe : (k, j) ≠ (k0.val, j0.val)
    · exact badDh1Strong_of_respRec_ne P hP maxLen
        { bs.tr with respRecs :=
            { bKey := (k, j), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk } :: bs.tr.respRecs }
        hKS (by dsimp; omega) huMem huNC hPow0 hr0.2.1 (List.mem_cons_self ..) hbMem hNe
        (hDh1Eq.trans hDh1Sr)
    · push Not at hNe
      have hbEq : bEntry = bE0 := by
        have hF1 := find_spkBundles_flatIdx_eq_some_of_mem hKS.1.2.1 (hNe ▸ hbMem)
        have hF2 := find_spkBundles_flatIdx_eq_some_of_mem hKS.1.2.1 hr0.2.1
        rw [hF2] at hF1; injection hF1 with hP1; injection hP1 with _ hE; exact hE.symm
      subst hbEq
      have hbSk32 : bEntry.spkSk.length = 32 := (hKS.1.2.2.2.2.1 ((k, j), bEntry) hbMem).1
      have hPowMsg : P.pow8 msg.hdr.ikAPk = P.pow8 uE.ikAPk :=
        (hP.x25519_inj_pow8 bEntry.spkSk msg.hdr.ikAPk hdr0.ikAPk hbSk32 hIkLen hHdr0Len
          (hDh1Eq.trans hDh1Sr)).trans hPow0
      cases hFP : findHonestPrincipal P bs.tr.mst.hyb.base.principals msg.hdr.ikAPk with
      | some sp =>
        rcases sp with ⟨sIdx, sE⟩
        rw [hFP] at hNonB2; dsimp only at hNonB2
        have hFP' : bs.tr.mst.hyb.base.principals.find?
            (fun (_, e) => P.pow8 msg.hdr.ikAPk == P.pow8 e.ikAPk) = some (sIdx, sE) := hFP
        have hsMem := List.mem_of_find?_eq_some hFP'
        have hPowS : P.pow8 msg.hdr.ikAPk = P.pow8 sE.ikAPk :=
          beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) =>
            P.pow8 msg.hdr.ikAPk == P.pow8 x.2.ikAPk) hFP')
        have hNodup := nodup_principals_of_hasEcPkCollisionAuth_false P bs.tr.mst.hyb hNoEc
        have hEq := eq_of_nodup_map_auth (fun (_, e) => P.pow8 e.ikAPk) hNodup hsMem huMem
          (by dsimp only; rw [← hPowS, hPowMsg])
        have hsEq : sE = uE := congrArg Prod.snd hEq
        subst hsEq; rw [hNonB2] at huNC; cases huNC
      | none =>
        unfold koskSenderOk at hKosk
        rcases Bool.or_eq_true_iff.mp hKosk with hHon | hAdv
        · exfalso
          unfold isGameIdKey at hHon; rw [hFP] at hHon; cases hHon
        · unfold isAdvRegistered at hAdv
          rcases List.any_eq_true.mp hAdv with ⟨⟨sk_a, pk_a⟩, hAdvMem, hPowA⟩
          exact badDh1Strong_of_advKey_pow8_eq P maxLen
            { bs.tr with respRecs :=
                { bKey := (k, j), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk } :: bs.tr.respRecs }
            hKS hAdvLen huMem huNC hbMem hAdvMem ((beq_iff_eq.mp hPowA).symm.trans hPowMsg)

/-! ## Section 4: Step preservation of `AuthM5B2RunInv` and `badRootHitB2FromSrc` -/

theorem authM5B2RunInv_empty (S : Setup) (b : QueryBudget) (P : Primitives) (secb : Bool) :
    AuthM5B2RunInv S b P b.q_total b.q_roRoot S.N_send_tot S.N_recv_tot
      (AuthM5B2TraceState.empty S secb) :=
  { validKS := validAuthKeyStoresFull_empty S P secb
    validIdeal := validAllIdealAuthSessions_empty S P secb
    advRoLen := by simp [AuthM5B2TraceState.empty, AuthM5G4TraceState.empty]
    advKeyLen := by simp [AuthM5B2TraceState.empty, AuthM5G4TraceState.empty, AuthM5State.empty,
      AuthHybridState.empty, AuthState.empty]
    sendRecsLen := by simp [AuthM5B2TraceState.empty, AuthM5G4TraceState.empty]
    respRecsLen := by simp [AuthM5B2TraceState.empty, AuthM5G4TraceState.empty]
    recvCountLe := by simp [AuthM5B2TraceState.empty]
    nonB2Len := by simp [AuthM5B2TraceState.empty]
    sendRecsSenders := by intro _ h; cases h
    validB2Srcs := by intro _ h; cases h
    b2SrcNodup := by simp [AuthM5B2TraceState.empty]
    b2LatchedLt := by intro _ h; cases h
    roOrigin := by intro _ _ h; cases h
    hitSound := by simp [AuthM5B2TraceState.empty] }

theorem badRootHitB2FromSrc_mono_nonCorrupt {S : Setup} (srcSlot : ℕ)
    {bs1 bs2 : AuthM5B2TraceState S}
    (hPrinEq : bs2.tr.mst.hyb.base.principals = bs1.tr.mst.hyb.base.principals)
    (hNonB2Sub : bs1.nonB2RootKeys.Sublist bs2.nonB2RootKeys)
    (hSrcSub : bs1.b2SrcRecs.Sublist bs2.b2SrcRecs)
    (hLatchSub : bs1.b2SrcHitLatched.Sublist bs2.b2SrcHitLatched)
    (hHit : badRootHitB2FromSrc srcSlot bs1 = true) :
    badRootHitB2FromSrc srcSlot bs2 = true := by
  unfold badRootHitB2FromSrc at hHit ⊢
  rcases Bool.or_eq_true_iff.mp hHit with hL | hA
  · exact Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr
      (hLatchSub.subset (List.contains_iff_mem.mp hL))))
  · rcases List.any_eq_true.mp hA with ⟨r, hrMem, hrCond⟩
    rcases Bool.and_eq_true_iff.mp hrCond with ⟨h12, hRk⟩
    refine Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨r, hSrcSub.subset hrMem, ?_⟩))
    rw [hPrinEq, Bool.and_eq_true]
    exact ⟨h12, List.contains_iff_mem.mpr (hNonB2Sub.subset (List.contains_iff_mem.mp hRk))⟩

theorem badRootHitB2FromSrc_mono_initPrin {S : Setup} (srcSlot uVal : ℕ) (entry : PrincipalEntry)
    {bs1 bs2 : AuthM5B2TraceState S}
    (hNotIn : (bs1.tr.mst.hyb.base.principals.any (fun (idx, _) => idx == uVal)) = false)
    (hPrinEq : bs2.tr.mst.hyb.base.principals = (uVal, entry) :: bs1.tr.mst.hyb.base.principals)
    (hNonB2Eq : bs2.nonB2RootKeys = bs1.nonB2RootKeys)
    (hSrcEq : bs2.b2SrcRecs = bs1.b2SrcRecs)
    (hLatchEq : bs2.b2SrcHitLatched = bs1.b2SrcHitLatched)
    (hHit : badRootHitB2FromSrc srcSlot bs1 = true) :
    badRootHitB2FromSrc srcSlot bs2 = true := by
  unfold badRootHitB2FromSrc at hHit ⊢
  rw [hPrinEq, hNonB2Eq, hSrcEq, hLatchEq]
  rcases Bool.or_eq_true_iff.mp hHit with hL | hA
  · exact Bool.or_eq_true_iff.mpr (Or.inl hL)
  · rcases List.any_eq_true.mp hA with ⟨r, hrMem, hrCond⟩
    rcases Bool.and_eq_true_iff.mp hrCond with ⟨h12, hRk⟩
    rcases Bool.and_eq_true_iff.mp h12 with ⟨hSlot, hFind⟩
    cases hF : bs1.tr.mst.hyb.base.principals.find? (fun (u, _) => u == r.uIdx) with
    | none => rw [hF] at hFind; cases hFind
    | some pu =>
      rw [hF] at hFind
      have hpuMem := List.mem_of_find?_eq_some hF
      have hpuKey : pu.1 = r.uIdx :=
        beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == r.uIdx) hF)
      have hNe : (uVal == r.uIdx) = false := by
        cases hEq : (uVal == r.uIdx)
        · rfl
        · exfalso
          have hA1 : bs1.tr.mst.hyb.base.principals.any (fun (idx, _) => idx == uVal) = true :=
            List.any_eq_true.mpr ⟨pu, hpuMem, beq_iff_eq.mpr (hpuKey.trans (beq_iff_eq.mp hEq).symm)⟩
          rw [hNotIn] at hA1; cases hA1
      refine Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨r, hrMem, ?_⟩))
      rw [List.find?_cons]; dsimp only; rw [hNe, hF]
      exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hSlot, hFind⟩, hRk⟩

theorem badRootHitB2FromSrc_mono_corruptIK {S : Setup} (srcSlot uVal : ℕ) (uEntry : PrincipalEntry)
    {bs1 bs2 : AuthM5B2TraceState S}
    (hFindU : bs1.tr.mst.hyb.base.principals.find? (fun (u, _) => u == uVal) = some (uVal, uEntry))
    (hPrinEq : bs2.tr.mst.hyb.base.principals = bs1.tr.mst.hyb.base.principals.map
      (fun (idx, e) => if idx == uVal then (idx, { e with corrupted := true }) else (idx, e)))
    (hNonB2Eq : bs2.nonB2RootKeys = bs1.nonB2RootKeys)
    (hSrcEq : bs2.b2SrcRecs = bs1.b2SrcRecs)
    (hLatchEq : bs2.b2SrcHitLatched =
      if !uEntry.corrupted then
        (bs1.b2SrcRecs.filter (fun r => r.uIdx == uVal && bs1.nonB2RootKeys.contains r.rkStar)).map
          (fun r => r.srcSlot) ++ bs1.b2SrcHitLatched
      else bs1.b2SrcHitLatched)
    (hHit : badRootHitB2FromSrc srcSlot bs1 = true) :
    badRootHitB2FromSrc srcSlot bs2 = true := by
  unfold badRootHitB2FromSrc at hHit ⊢
  rw [hPrinEq, hNonB2Eq, hSrcEq, hLatchEq]
  rcases Bool.or_eq_true_iff.mp hHit with hL | hA
  · refine Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr ?_))
    split_ifs
    · exact List.mem_append_right _ (List.contains_iff_mem.mp hL)
    · exact List.contains_iff_mem.mp hL
  · rcases List.any_eq_true.mp hA with ⟨r, hrMem, hrCond⟩
    rcases Bool.and_eq_true_iff.mp hrCond with ⟨h12, hRk⟩
    rcases Bool.and_eq_true_iff.mp h12 with ⟨hSlot, hFind⟩
    by_cases hEqU : r.uIdx = uVal
    · subst hEqU
      rw [hFindU] at hFind; dsimp only at hFind
      simp only [hFind, ↓reduceIte]
      refine Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr
        (List.mem_append_left _ (List.mem_map.mpr ⟨r, ?_, beq_iff_eq.mp hSlot⟩))))
      exact List.mem_filter.mpr ⟨hrMem, by rw [beq_self_eq_true, Bool.true_and]; exact hRk⟩
    · have hMapFind : (bs1.tr.mst.hyb.base.principals.map (fun (idx, e) =>
          if idx == uVal then (idx, { e with corrupted := true }) else (idx, e))).find?
          (fun (u, _) => u == r.uIdx) =
          bs1.tr.mst.hyb.base.principals.find? (fun (u, _) => u == r.uIdx) := by
        induction bs1.tr.mst.hyb.base.principals with
        | nil => rfl
        | cons hd tl ih =>
          rcases hd with ⟨idx, e⟩
          rw [List.map_cons, List.find?_cons, List.find?_cons]
          by_cases hI : idx = uVal
          · subst hI
            simp only [beq_self_eq_true, ↓reduceIte]
            have hBeqF : (idx == r.uIdx) = false := beq_eq_false_iff_ne.mpr (Ne.symm hEqU)
            rw [hBeqF]; exact ih
          · have hBeqF : (idx == uVal) = false := beq_eq_false_iff_ne.mpr hI
            simp only [hBeqF, Bool.false_eq_true, ↓reduceIte]
            cases (idx == r.uIdx)
            · exact ih
            · rfl
      refine Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨r, hrMem, ?_⟩))
      rw [hMapFind, Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨hSlot, hFind⟩, hRk⟩

/-- Monotonicity of `badAuthM5Dh1StrongLatched` across `corruptIK uVal`. -/
theorem badAuthM5Dh1StrongLatched_mono_corruptIK {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxLen uVal : ℕ) (uEntry : PrincipalEntry)
    {tr1 tr2 : AuthM5G4TraceState S}
    (hKS1 : ValidAuthKeyStoresFull S P tr1.mst.hyb.base)
    (hKS2 : ValidAuthKeyStoresFull S P tr2.mst.hyb.base)
    (hAdvLen : tr1.mst.hyb.base.advKeys.length ≤ maxLen)
    (hRoLen : tr1.advRoLog.length ≤ maxLen)
    (hSendLen : tr1.sendRecs.length ≤ S.N_dh)
    (hRespLen : tr1.respRecs.length ≤ S.N_sess_tot)
    (hSendSenders : ∀ rec ∈ tr1.sendRecs, ∃ uE, (rec.1, uE) ∈ tr1.mst.hyb.base.principals)
    (hFindU : tr1.mst.hyb.base.principals.find? (fun (u, _) => u == uVal) = some (uVal, uEntry))
    (hSub : AuthBaseTraceSub tr1.mst.hyb.base tr2.mst.hyb.base)
    (hPrinEq : tr2.mst.hyb.base.principals = tr1.mst.hyb.base.principals.map
      (fun (idx, e) => if idx == uVal then (idx, { e with corrupted := true }) else (idx, e)))
    (hAdvKeysEq : tr2.mst.hyb.base.advKeys = tr1.mst.hyb.base.advKeys)
    (hRoEq : tr2.advRoLog = tr1.advRoLog)
    (hSendEq : tr2.sendRecs = tr1.sendRecs)
    (hRespEq : tr2.respRecs = tr1.respRecs)
    (hLatchEq : tr2.latchedDh1 = latchDh1M5ForPrincipal S P uVal tr1.mst.hyb.base tr1.advRoLog
      tr1.sendRecs tr1.respRecs tr1.latchedDh1)
    (hBad : badAuthM5Dh1StrongLatched P maxLen tr1 = true) :
    badAuthM5Dh1StrongLatched P maxLen tr2 = true := by
  unfold badAuthM5Dh1StrongLatched at hBad ⊢
  rcases List.any_eq_true.mp hBad with ⟨uIdx, huR, hB⟩
  rcases List.any_eq_true.mp hB with ⟨bIdx, hbR, hAt⟩
  refine List.any_eq_true.mpr ⟨uIdx, huR, List.any_eq_true.mpr ⟨bIdx, hbR, ?_⟩⟩
  unfold badAuthM5Dh1StrongLatchedAt at hAt ⊢
  rcases Bool.or_eq_true_iff.mp hAt with hL | hA
  · refine Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr ?_))
    rw [hLatchEq, mem_latchDh1M5ForPrincipal_iff]
    exact Or.inr (List.contains_iff_mem.mp hL)
  · by_cases hEqU : uIdx = uVal
    · subst hEqU
      refine Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr ?_))
      rw [hLatchEq, mem_latchDh1M5ForPrincipal_iff]
      exact Or.inl ⟨rfl, List.mem_range.mp hbR,
        badAuthM5Dh1At_imp_max P maxLen uIdx bIdx tr1.mst.hyb.base tr1.advRoLog tr1.sendRecs
          tr1.respRecs (badAuthM5Dh1StrongAt_imp_badAuthM5Dh1At P maxLen uIdx bIdx
            tr1.mst.hyb.base tr1.advRoLog tr1.sendRecs tr1.respRecs hA)⟩
    · refine Bool.or_eq_true_iff.mpr (Or.inr ?_)
      have hNotCorr2 : ∀ uE2, tr2.mst.hyb.base.principals.find? (fun (u, _) => u == uIdx) =
          some (uIdx, uE2) → (!uE2.corrupted) = true := by
        intro uE2 hFU2
        have hMapFind : (tr1.mst.hyb.base.principals.map (fun (idx, e) =>
            if idx == uVal then (idx, { e with corrupted := true }) else (idx, e))).find?
            (fun (u, _) => u == uIdx) =
            tr1.mst.hyb.base.principals.find? (fun (u, _) => u == uIdx) := by
          induction tr1.mst.hyb.base.principals with
          | nil => rfl
          | cons hd tl ih =>
            rcases hd with ⟨idx, e⟩
            rw [List.map_cons, List.find?_cons, List.find?_cons]
            by_cases hI : idx = uVal
            · subst hI; simp only [beq_self_eq_true, ↓reduceIte]
              rw [beq_eq_false_iff_ne.mpr (Ne.symm hEqU)]; exact ih
            · simp only [beq_eq_false_iff_ne.mpr hI, Bool.false_eq_true, ↓reduceIte]
              cases (idx == uIdx) <;> first | exact ih | rfl
        rw [hPrinEq, hMapFind] at hFU2
        unfold badAuthM5Dh1StrongAt at hA
        rw [hFU2] at hA
        cases hB1 : tr1.mst.hyb.base.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) with
        | none => rw [hB1] at hA; cases hA
        | some bp => rw [hB1] at hA; exact (Bool.and_eq_true_iff.mp hA).1
      exact badAuthM5Dh1StrongAt_mono_of_traceSub P hP maxLen uIdx bIdx hKS1 hKS2 hSub
        (by rw [hAdvKeysEq]; exact hAdvLen) (by rw [hRoEq]; exact hRoLen)
        (by rw [hSendEq]; exact hSendLen) (by rw [hRespEq]; exact hRespLen)
        (by rw [hRoEq]) (by rw [hSendEq]) (by rw [hRespEq]) hSendSenders hNotCorr2 hA

/-- Monotonicity of `badAuthM5Dh1StrongLatched` across any non-`corruptIK` step (where existing
    principals keep their `corrupted` bit). -/
theorem badAuthM5Dh1StrongLatched_mono_nonCorrupt {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxLen : ℕ)
    {tr1 tr2 : AuthM5G4TraceState S}
    (hKS1 : ValidAuthKeyStoresFull S P tr1.mst.hyb.base)
    (hKS2 : ValidAuthKeyStoresFull S P tr2.mst.hyb.base)
    (hSub : AuthBaseTraceSub tr1.mst.hyb.base tr2.mst.hyb.base)
    (hAdvLen2 : tr2.mst.hyb.base.advKeys.length ≤ maxLen)
    (hRoLen2 : tr2.advRoLog.length ≤ maxLen)
    (hSendLen2 : tr2.sendRecs.length ≤ S.N_dh)
    (hRespLen2 : tr2.respRecs.length ≤ S.N_sess_tot)
    (hRoSub : tr1.advRoLog.Sublist tr2.advRoLog)
    (hSendSub : tr1.sendRecs.Sublist tr2.sendRecs)
    (hRespSub : tr1.respRecs.Sublist tr2.respRecs)
    (hLatchSub : tr1.latchedDh1.Sublist tr2.latchedDh1)
    (hSendSenders : ∀ rec ∈ tr1.sendRecs, ∃ uE, (rec.1, uE) ∈ tr1.mst.hyb.base.principals)
    (hPrinSub : tr1.mst.hyb.base.principals.Sublist tr2.mst.hyb.base.principals)
    (hBad : badAuthM5Dh1StrongLatched P maxLen tr1 = true) :
    badAuthM5Dh1StrongLatched P maxLen tr2 = true := by
  unfold badAuthM5Dh1StrongLatched at hBad ⊢
  rcases List.any_eq_true.mp hBad with ⟨uIdx, huR, hB⟩
  rcases List.any_eq_true.mp hB with ⟨bIdx, hbR, hAt⟩
  refine List.any_eq_true.mpr ⟨uIdx, huR, List.any_eq_true.mpr ⟨bIdx, hbR, ?_⟩⟩
  unfold badAuthM5Dh1StrongLatchedAt at hAt ⊢
  rcases Bool.or_eq_true_iff.mp hAt with hL | hA
  · exact Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr
      (hLatchSub.subset (List.contains_iff_mem.mp hL))))
  · refine Bool.or_eq_true_iff.mpr (Or.inr ?_)
    have hNotCorr2 : ∀ uE2, tr2.mst.hyb.base.principals.find? (fun (u, _) => u == uIdx) =
        some (uIdx, uE2) → (!uE2.corrupted) = true := by
      intro uE2 hFU2
      unfold badAuthM5Dh1StrongAt at hA
      cases hU1 : tr1.mst.hyb.base.principals.find? (fun (u, _) => u == uIdx) with
      | none => rw [hU1] at hA; cases hA
      | some up1 =>
        rw [hU1] at hA
        cases hB1 : tr1.mst.hyb.base.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) with
        | none => rw [hB1] at hA; cases hA
        | some bp =>
          rw [hB1] at hA
          rcases up1 with ⟨u1, uE1⟩
          have hu1Mem := List.mem_of_find?_eq_some hU1
          have hu1Key : u1 = uIdx :=
            beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == uIdx) hU1)
          subst hu1Key
          have hF2' := find_principals_eq_some_of_mem hKS2.1.1 (hPrinSub.subset hu1Mem)
          rw [hF2'] at hFU2; injection hFU2 with hP; injection hP with _ hEq; subst hEq
          exact (Bool.and_eq_true_iff.mp hA).1
    exact badAuthM5Dh1StrongAt_mono_of_traceSub P hP maxLen uIdx bIdx hKS1 hKS2 hSub
      hAdvLen2 hRoLen2 hSendLen2 hRespLen2 hRoSub hSendSub hRespSub hSendSenders hNotCorr2 hA

/-! ### Step preservation helpers for `send`, `recv`, and simple queries -/

private theorem authM5B2SendStep_preserves_inv {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sid : SessionId S) (u : Fin S.N_id)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (remT remRR remS remR : ℕ) (bs : AuthM5B2TraceState S)
    (hInv : AuthM5B2RunInv S b P remT remRR (remS + 1) remR bs)
    (hSendSid : (∃ i, sid = .sendOPK u i) ∨ (∃ i, sid = .sendNoOPK u i))
    {x : AuthResponse × AuthM5B2TraceState S}
    (hx : x ∈ support (authM5B2SendStep S P sid u bundle m0 m1 bs)) :
    AuthM5B2RunInv S b P remT remRR remS remR x.2 ∧
    AuthHybridTraceSub bs.tr.mst.hyb x.2.tr.mst.hyb ∧
    bs.tr.mst.hyb.base.principals = x.2.tr.mst.hyb.base.principals ∧
    bs.tr.advRoLog = x.2.tr.advRoLog ∧
    bs.tr.sendRecs.Sublist x.2.tr.sendRecs ∧
    bs.tr.respRecs = x.2.tr.respRecs ∧
    bs.tr.latchedDh1 = x.2.tr.latchedDh1 ∧
    bs.recvCount = x.2.recvCount ∧
    bs.nonB2RootKeys.Sublist x.2.nonB2RootKeys ∧
    bs.b2SrcRecs = x.2.b2SrcRecs ∧
    bs.b2SrcHitLatched = x.2.b2SrcHitLatched := by
  have hRefl : AuthM5B2RunInv S b P remT remRR remS remR bs ∧
      AuthHybridTraceSub bs.tr.mst.hyb bs.tr.mst.hyb ∧
      bs.tr.mst.hyb.base.principals = bs.tr.mst.hyb.base.principals ∧
      bs.tr.advRoLog = bs.tr.advRoLog ∧
      bs.tr.sendRecs.Sublist bs.tr.sendRecs ∧
      bs.tr.respRecs = bs.tr.respRecs ∧
      bs.tr.latchedDh1 = bs.tr.latchedDh1 ∧
      bs.recvCount = bs.recvCount ∧
      bs.nonB2RootKeys.Sublist bs.nonB2RootKeys ∧
      bs.b2SrcRecs = bs.b2SrcRecs ∧
      bs.b2SrcHitLatched = bs.b2SrcHitLatched :=
    ⟨{ hInv with
        sendRecsLen := by have := hInv.sendRecsLen; omega
        nonB2Len := by have := hInv.nonB2Len; omega },
     AuthHybridTraceSub.refl _, rfl, rfl, List.Sublist.refl _, rfl, rfl, rfl, List.Sublist.refl _,
     rfl, rfl⟩
  unfold authM5B2SendStep at hx; dsimp only at hx
  by_cases h1 : (m0.length != m1.length) = true
  · simp only [h1, ↓reduceIte, mem_support_pure_iff] at hx; rw [hx]; exact hRefl
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hx
  by_cases h2 : bs.tr.mst.hyb.base.usedSendSessions.contains sid = true
  · simp only [h2, ↓reduceIte, mem_support_pure_iff] at hx; rw [hx]; exact hRefl
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hx
  cases hFU : bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => rw [hFU] at hx; rw [mem_support_pure_iff] at hx; rw [hx]; exact hRefl
  | some pu =>
    rw [hFU] at hx; dsimp only at hx
    rcases pu with ⟨uIdx0, uEntry⟩
    have huMem0 := List.mem_of_find?_eq_some hFU
    have huKey0 : uIdx0 = u.val :=
      beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == u.val) hFU)
    subst huKey0
    have hBody : ∀ (isFreshPeer : Bool)
        (hFreshDef : isFreshPeer = match findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB with
          | some (_, pE) => !pE.corrupted | none => false),
        x ∈ support ((do
          if !isFreshPeer && m0 != m1 then return (.noneResp, bs)
          let msgPlain := if isFreshPeer then (if bs.tr.mst.hyb.base.secb then m1 else m0) else m0
          if !koskBundleOk P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles
              bs.tr.mst.hyb.base.opkEntries bs.tr.mst.hyb.base.advKeys bundle then
            return (.noneResp, bs)
          let ekASk ← sampleScalar32
          let kemCoins ← sampleCoins32
          let ephASk ← sampleScalar32
          let spqrCoins ← sampleCoins32
          let sigPkB := resolveSigPk P bs.tr.mst.hyb.base.principals bundle.ikB
          if !(P.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig &&
               P.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) then
            return (.noneResp, bs)
          let some (ss, kemCt) := P.kemEncaps bundle.pqspkB kemCoins | return (.noneResp, bs)
          let ekAPk := P.x25519Base ekASk
          let (spkHon, opkHon, pqspkHon) := checkBundleProvenanceExact P bs.tr.mst.hyb.base.principals
            bs.tr.mst.hyb.base.spkBundles bs.tr.mst.hyb.base.opkEntries bundle
          let spkHonIdeal := checkBundleSpkHonIdeal P bs.tr.mst.hyb.base.principals
            bs.tr.mst.hyb.base.spkBundles bundle
          let isIdealSend : Bool :=
            isFreshPeer || ((findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB).isSome &&
              spkHonIdeal && pqspkHon)
          let sendRecs' := if isIdealSend then bs.tr.sendRecs else (u.val, bundle.spkB) :: bs.tr.sendRecs
          let dh1 := P.x25519 uEntry.secIKA0 bundle.spkB
          let dh2 := P.x25519 ekASk bundle.ikB
          let dh3 := P.x25519 ekASk bundle.spkB
          let dh4? := bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)
          let secrets := buildSecrets dh1 dh2 dh3 dh4? ss
          let (drKey, roCache') ←
            if isIdealSend then do let dk ← sampleDRKey96; pure (dk, bs.tr.mst.hyb.base.roCache)
            else evalHkdfOrRo true P bs.tr.mst.hyb.base.roCache secrets
          let ephAPk := P.x25519Base ephASk
          let dhRatchet := P.x25519 ephASk bundle.spkB
          let ((rk1, ck1_0), rootRoCache') ←
            if isIdealSend then do
              let r ← sampleBytes32; let c ← sampleBytes32; pure ((r, c), bs.tr.mst.hyb.base.rootRoCache)
            else evalRootKdfOrRo true P bs.tr.mst.hyb.base.rootRoCache drKey.rootKey dhRatchet
          let nonB2' := if isIdealSend then bs.nonB2RootKeys else drKey.rootKey :: bs.nonB2RootKeys
          let mstPersisted : AuthM5State S :=
            { bs.tr.mst with hyb := { bs.tr.mst.hyb with base :=
                { bs.tr.mst.hyb.base with roCache := roCache', rootRoCache := rootRoCache' } } }
          let (mkSeed, ck1_1) ←
            if isIdealSend then do let ms ← sampleBytes32; let cn ← sampleBytes32; pure (ms, cn)
            else pure (P.chainKdfSeed ck1_0, P.chainKdfNext ck1_0)
          let some (_pqrStA, spqrSalt?, pqRatchetMsg) := P.spqrInitSend drKey.pqrKey spqrCoins
            | return (.noneResp, { bs with tr := { bs.tr with mst := mstPersisted, sendRecs := sendRecs' },
                                           nonB2RootKeys := nonB2' })
          let deriveMessageKeys ←
            if isIdealSend then sampleMessageKeys80 else pure (P.deriveMsgKeys mkSeed spqrSalt?)
          let ad := firstMsgAD uEntry.ikAPk bundle.ikB ephAPk pqRatchetMsg
          let aeadCt := P.aeadEnc deriveMessageKeys ad msgPlain
          let (resp, mst') := finishAuthM5Send P sid uEntry
            (findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB)
            isFreshPeer isIdealSend bundle m0 m1 ekASk ekAPk ss kemCt ephASk ephAPk
            spkHon opkHon pqspkHon drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg
            deriveMessageKeys ad aeadCt msgPlain roCache' rootRoCache' bs.tr.mst
          return (resp, { bs with tr := { bs.tr with mst := mst', sendRecs := sendRecs' },
                                  nonB2RootKeys := nonB2' })) : ProbComp (AuthResponse × AuthM5B2TraceState S)) →
        AuthM5B2RunInv S b P remT remRR remS remR x.2 ∧
        AuthHybridTraceSub bs.tr.mst.hyb x.2.tr.mst.hyb ∧
        bs.tr.mst.hyb.base.principals = x.2.tr.mst.hyb.base.principals ∧
        bs.tr.advRoLog = x.2.tr.advRoLog ∧
        bs.tr.sendRecs.Sublist x.2.tr.sendRecs ∧
        bs.tr.respRecs = x.2.tr.respRecs ∧
        bs.tr.latchedDh1 = x.2.tr.latchedDh1 ∧
        bs.recvCount = x.2.recvCount ∧
        bs.nonB2RootKeys.Sublist x.2.nonB2RootKeys ∧
        bs.b2SrcRecs = x.2.b2SrcRecs ∧
        bs.b2SrcHitLatched = x.2.b2SrcHitLatched := by
      intro isFreshPeer hFreshDef hB
      by_cases h3 : (!isFreshPeer && m0 != m1) = true
      · simp only [h3, ↓reduceIte, mem_support_pure_iff] at hB; rw [hB]; exact hRefl
      simp only [h3, Bool.false_eq_true, ↓reduceIte] at hB
      by_cases h4 : (!koskBundleOk P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles
          bs.tr.mst.hyb.base.opkEntries bs.tr.mst.hyb.base.advKeys bundle) = true
      · simp only [h4, ↓reduceIte, mem_support_pure_iff] at hB; rw [hB]; exact hRefl
      simp only [h4, Bool.false_eq_true, ↓reduceIte] at hB
      have hKosk : koskBundleOk P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles
          bs.tr.mst.hyb.base.opkEntries bs.tr.mst.hyb.base.advKeys bundle = true := by
        cases hK : koskBundleOk P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles
            bs.tr.mst.hyb.base.opkEntries bs.tr.mst.hyb.base.advKeys bundle
        · exfalso; exact h4 (by rw [hK]; rfl)
        · rfl
      rw [MonadAttach.mem_support_bind] at hB; rcases hB with ⟨ekASk, hek, hB⟩
      rw [MonadAttach.mem_support_bind] at hB; rcases hB with ⟨kemCoins, hkc, hB⟩
      rw [MonadAttach.mem_support_bind] at hB; rcases hB with ⟨ephASk, heph, hB⟩
      rw [MonadAttach.mem_support_bind] at hB; rcases hB with ⟨spqrCoins, hspqr, hRest⟩
      have hek32 := length_of_mem_support_sampleScalar32 hek
      have heph32 := length_of_mem_support_sampleScalar32 heph
      by_cases h5 : (!(P.sigVerify (resolveSigPk P bs.tr.mst.hyb.base.principals bundle.ikB)
          (encodeEC bundle.spkB) bundle.spkSig &&
        P.sigVerify (resolveSigPk P bs.tr.mst.hyb.base.principals bundle.ikB)
          (encodeKEM bundle.pqspkB) bundle.pqspkSig)) = true
      · simp only [h5, ↓reduceIte, mem_support_pure_iff] at hRest; rw [hRest]; exact hRefl
      simp only [h5, Bool.false_eq_true, ↓reduceIte] at hRest
      cases hEnc : P.kemEncaps bundle.pqspkB kemCoins with
      | none => rw [hEnc] at hRest; rw [mem_support_pure_iff] at hRest; rw [hRest]; exact hRefl
      | some sc =>
        rcases sc with ⟨ss, kemCt⟩
        rw [hEnc] at hRest; dsimp only at hRest
        set isIdealSend : Bool :=
          isFreshPeer || ((findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB).isSome &&
            checkBundleSpkHonIdeal P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles bundle &&
            (checkBundleProvenanceExact P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles
              bs.tr.mst.hyb.base.opkEntries bundle).2.2)
        have hSpqrSome : ∀ pqrKey, ∃ pqrStA spqrSalt? pqMsg,
            P.spqrInitSend pqrKey spqrCoins = some (pqrStA, spqrSalt?, pqMsg) := by
          intro pqrKey
          have hS := hP.toWellFormedPrimitivesδ.spqrInitSend_some pqrKey spqrCoins
          cases hP0 : P.spqrInitSend pqrKey spqrCoins with
          | none => rw [hP0] at hS; cases hS
          | some triple => rcases triple with ⟨a, b0, c⟩; exact ⟨a, b0, c, rfl⟩
        set secrets := buildSecrets (P.x25519 uEntry.secIKA0 bundle.spkB)
          (P.x25519 ekASk bundle.ikB) (P.x25519 ekASk bundle.spkB)
          (bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)) ss
        set msgPlain := if isFreshPeer then (if bs.tr.mst.hyb.base.secb then m1 else m0) else m0
        have hExtract : ∃ drKey roCache' rk1 ck1_0 rootRoCache' mkSeed ck1_1 pqrStA spqrSalt? pqRatchetMsg mk,
            (if isIdealSend = true then roCache' = bs.tr.mst.hyb.base.roCache
             else (drKey, roCache') ∈ support (evalHkdfOrRo true P bs.tr.mst.hyb.base.roCache secrets)) ∧
            P.spqrInitSend drKey.pqrKey spqrCoins = some (pqrStA, spqrSalt?, pqRatchetMsg) ∧
            x = (let ad := firstMsgAD uEntry.ikAPk bundle.ikB (P.x25519Base ephASk) pqRatchetMsg
                 let aeadCt := P.aeadEnc mk ad msgPlain
                 let (resp, mst') := finishAuthM5Send P sid uEntry
                   (findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB)
                   isFreshPeer isIdealSend bundle m0 m1 ekASk (P.x25519Base ekASk) ss kemCt
                   ephASk (P.x25519Base ephASk)
                   (checkBundleProvenanceExact P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles
                     bs.tr.mst.hyb.base.opkEntries bundle).1
                   (checkBundleProvenanceExact P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles
                     bs.tr.mst.hyb.base.opkEntries bundle).2.1
                   (checkBundleProvenanceExact P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles
                     bs.tr.mst.hyb.base.opkEntries bundle).2.2
                   drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt msgPlain
                   roCache' rootRoCache' bs.tr.mst
                 (resp, { bs with
                   tr := { bs.tr with
                     mst := mst',
                     sendRecs := if isIdealSend then bs.tr.sendRecs else (u.val, bundle.spkB) :: bs.tr.sendRecs },
                   nonB2RootKeys := if isIdealSend then bs.nonB2RootKeys else drKey.rootKey :: bs.nonB2RootKeys })) := by
          by_cases hId : isIdealSend = true
          · simp only [hId, ↓reduceIte] at hRest ⊢
            rw [MonadAttach.mem_support_bind] at hRest; rcases hRest with ⟨drKey, _, hRest⟩
            rw [pure_bind, MonadAttach.mem_support_bind] at hRest; rcases hRest with ⟨rk1, _, hRest⟩
            rw [MonadAttach.mem_support_bind] at hRest; rcases hRest with ⟨ck1_0, _, hRest⟩
            rw [pure_bind, MonadAttach.mem_support_bind] at hRest; rcases hRest with ⟨mkSeed, _, hRest⟩
            rw [MonadAttach.mem_support_bind] at hRest; rcases hRest with ⟨ck1_1, _, hRest⟩
            rw [pure_bind] at hRest
            rcases hSpqrSome drKey.pqrKey with ⟨pqrStA, spqrSalt?, pqRatchetMsg, hSpqrEq⟩
            rw [hSpqrEq] at hRest; dsimp only at hRest
            rw [MonadAttach.mem_support_bind] at hRest; rcases hRest with ⟨mk, _, hPure⟩
            rw [mem_support_pure_iff] at hPure
            exact ⟨drKey, bs.tr.mst.hyb.base.roCache, rk1, ck1_0, bs.tr.mst.hyb.base.rootRoCache,
              mkSeed, ck1_1, pqrStA, spqrSalt?, pqRatchetMsg, mk, rfl, hSpqrEq, hPure⟩
          · have hIdF : isIdealSend = false := Bool.eq_false_iff.mpr hId
            simp only [hIdF, Bool.false_eq_true, ↓reduceIte] at hRest ⊢
            rw [MonadAttach.mem_support_bind] at hRest; rcases hRest with ⟨⟨drKey, roCache'⟩, hDrSup, hRest⟩
            rw [MonadAttach.mem_support_bind] at hRest; rcases hRest with ⟨⟨⟨rk1, ck1_0⟩, rootRoCache'⟩, _, hRest⟩
            rw [pure_bind] at hRest
            rcases hSpqrSome drKey.pqrKey with ⟨pqrStA, spqrSalt?, pqRatchetMsg, hSpqrEq⟩
            rw [hSpqrEq] at hRest; dsimp only at hRest
            rw [pure_bind, mem_support_pure_iff] at hRest
            exact ⟨drKey, roCache', rk1, ck1_0, rootRoCache', P.chainKdfSeed ck1_0, P.chainKdfNext ck1_0,
              pqrStA, spqrSalt?, pqRatchetMsg, P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?,
              hDrSup, hSpqrEq, hRest⟩
        rcases hExtract with ⟨drKey, roCache', rk1, ck1_0, rootRoCache', mkSeed, ck1_1,
          pqrStA, spqrSalt?, pqRatchetMsg, mk, hDrInfo, hSpqrEq, hXEq⟩
        subst hXEq
        -- Compute the exact fields of `finishAuthM5Send`
        set ad := firstMsgAD uEntry.ikAPk bundle.ikB (P.x25519Base ephASk) pqRatchetMsg
        set aeadCt := P.aeadEnc mk ad msgPlain
        set sessEntry : AuthInitiatorEntry S := {
          sid := sid, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
          peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
          spkHonest := (checkBundleProvenanceExact P bs.tr.mst.hyb.base.principals
            bs.tr.mst.hyb.base.spkBundles bs.tr.mst.hyb.base.opkEntries bundle).1,
          opkHonest := (checkBundleProvenanceExact P bs.tr.mst.hyb.base.principals
            bs.tr.mst.hyb.base.spkBundles bs.tr.mst.hyb.base.opkEntries bundle).2.1,
          pqspkHonest := (checkBundleProvenanceExact P bs.tr.mst.hyb.base.principals
            bs.tr.mst.hyb.base.spkBundles bs.tr.mst.hyb.base.opkEntries bundle).2.2,
          ekASk := ekASk, ephASk := ephASk, fresh := isFreshPeer,
          challenged := isFreshPeer && (m0 != m1) }
        set initRec : _root_.SignalPqxdh.Security.InitKemRecord S := {
          sid := sid, pqspkPk := bundle.pqspkB, kemCt := kemCt, kemSs := ss }
        set s_ideal : IdealAuthSession S := {
          sid := sid, ikAPk := uEntry.ikAPk, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
          peerOpkPk? := bundle.opkB?.map Prod.snd, ekAPk := P.x25519Base ekASk,
          peerPqspkPk := bundle.pqspkB, kemCt := kemCt, ephAPk := P.x25519Base ephASk,
          spqrSalt? := spqrSalt?, pqRatchetMsg := pqRatchetMsg, ad := ad, aeadCt := aeadCt,
          msgPlain := msgPlain, drKey := drKey, rk1 := rk1, ck1_0 := ck1_0, mkSeed := mkSeed,
          ck1_1 := ck1_1, deriveMessageKeys := mk }
        have hFinBase :
            let fin := finishAuthM5Send P sid uEntry
              (findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB)
              isFreshPeer isIdealSend bundle m0 m1 ekASk (P.x25519Base ekASk) ss kemCt
              ephASk (P.x25519Base ephASk) sessEntry.spkHonest sessEntry.opkHonest
              sessEntry.pqspkHonest drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg
              mk ad aeadCt msgPlain roCache' rootRoCache' bs.tr.mst
            fin.2.hyb.base.principals = bs.tr.mst.hyb.base.principals ∧
            fin.2.hyb.base.spkBundles = bs.tr.mst.hyb.base.spkBundles ∧
            fin.2.hyb.base.opkEntries = bs.tr.mst.hyb.base.opkEntries ∧
            fin.2.hyb.base.advKeys = bs.tr.mst.hyb.base.advKeys ∧
            fin.2.hyb.base.sessions = sessEntry :: bs.tr.mst.hyb.base.sessions ∧
            fin.2.hyb.base.usedSendSessions = sid :: bs.tr.mst.hyb.base.usedSendSessions ∧
            fin.2.hyb.base.roCache = roCache' ∧
            fin.2.hyb.initKemRecs = initRec :: bs.tr.mst.hyb.initKemRecs ∧
            fin.2.hyb.recvKemRecs = bs.tr.mst.hyb.recvKemRecs ∧
            fin.2.hyb.idealSessions =
              (if isIdealSend then s_ideal :: bs.tr.mst.hyb.idealSessions
               else bs.tr.mst.hyb.idealSessions) := by
          unfold finishAuthM5Send
          cases findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB <;>
            cases hOpk : bundle.opkB? <;>
            simp only [hOpk, s_ideal, sessEntry, initRec] <;>
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rcases hFinBase with ⟨hPrinEq, hSpkEq, hOpkEq, hAdvEq, hSessEq, hUsedEq, hRoEq,
          hInitEq, hRecvEq, hIdealEq⟩
        set bs' : AuthM5B2TraceState S :=
          { bs with
            tr := { bs.tr with
              mst := (finishAuthM5Send P sid uEntry
                (findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB)
                isFreshPeer isIdealSend bundle m0 m1 ekASk (P.x25519Base ekASk) ss kemCt
                ephASk (P.x25519Base ephASk) sessEntry.spkHonest sessEntry.opkHonest
                sessEntry.pqspkHonest drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg
                mk ad aeadCt msgPlain roCache' rootRoCache' bs.tr.mst).2,
              sendRecs := if isIdealSend then bs.tr.sendRecs else (u.val, bundle.spkB) :: bs.tr.sendRecs },
            nonB2RootKeys := if isIdealSend then bs.nonB2RootKeys else drKey.rootKey :: bs.nonB2RootKeys }
        have hSubHyb : AuthHybridTraceSub bs.tr.mst.hyb bs'.tr.mst.hyb :=
          ⟨⟨by rw [hPrinEq], by rw [hSpkEq], by rw [hOpkEq],
            by rw [hAdvEq], by rw [hSessEq]; exact List.sublist_cons_self _ _⟩,
           by rw [hInitEq]; exact List.sublist_cons_self _ _,
           by rw [hRecvEq],
           by rw [hIdealEq]; split_ifs; exact List.sublist_cons_self _ _; exact List.Sublist.refl _⟩
        have hSendSub : bs.tr.sendRecs.Sublist bs'.tr.sendRecs := by
          dsimp [bs']; split_ifs; exact List.Sublist.refl _; exact List.sublist_cons_self _ _
        have hNonB2Sub : bs.nonB2RootKeys.Sublist bs'.nonB2RootKeys := by
          dsimp [bs']; split_ifs; exact List.Sublist.refl _; exact List.sublist_cons_self _ _
        have hSidNotMem : sid ∉ bs.tr.mst.hyb.base.usedSendSessions :=
          fun hM => h2 (List.contains_iff_mem.mpr hM)
        have hValidPeer := koskBundleOk_imp_validPeerKeys P bs.tr.mst.hyb.base hInv.validKS.1
          bundle hKosk
        have hIsSendSid : IsSendSessionId S sid := by
          rcases hSendSid with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> trivial
        have hValidKS' : ValidAuthKeyStoresFull S P bs'.tr.mst.hyb.base := by
          rcases hInv.validKS with ⟨hKS, hVSI, hUsed⟩
          have hSessNew : ValidAuthKeyStores S P bs'.tr.mst.hyb.base := by
            refine ⟨by rw [hPrinEq]; exact hKS.1, by rw [hSpkEq]; exact hKS.2.1,
              by rw [hOpkEq]; exact hKS.2.2.1, by rw [hPrinEq]; exact hKS.2.2.2.1,
              by rw [hSpkEq, hPrinEq]; exact hKS.2.2.2.2.1,
              by rw [hOpkEq]; exact hKS.2.2.2.2.2.1,
              by rw [hAdvEq]; exact hKS.2.2.2.2.2.2⟩
          have hVSI' : ValidSessionIds S ((sessPksAuth S P bs'.tr.mst.hyb.base).map Prod.fst) := by
            unfold sessPksAuth; rw [hSessEq, List.map_cons, List.map_cons]; dsimp only
            refine (validSessionIds_cons S sid ((sessPksAuth S P bs.tr.mst.hyb.base).map Prod.fst)
              hIsSendSid hVSI ?_).1
            rw [← hUsed]
            cases hA : bs.tr.mst.hyb.base.usedSendSessions.any (fun s => s == sid)
            · rfl
            · exfalso
              rcases List.any_eq_true.mp hA with ⟨s0, hs0, hEq⟩
              exact hSidNotMem (beq_iff_eq.mp hEq ▸ hs0)
          have hUsed' : bs'.tr.mst.hyb.base.usedSendSessions =
              (sessPksAuth S P bs'.tr.mst.hyb.base).map Prod.fst := by
            unfold sessPksAuth; rw [hUsedEq, hSessEq, List.map_cons, List.map_cons]; dsimp only
            rw [hUsed]; rfl
          exact ⟨hSessNew, hVSI', hUsed'⟩
        have hViNew : ValidIdealAuthSession S P bs'.tr.mst.hyb s_ideal sessEntry u.val uEntry
            kemCoins ss initRec := by
          have hSenderIdx : sessionSenderIdx sid = u.val := by
            rcases hSendSid with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rfl
          refine ⟨by rw [hSessEq]; exact List.mem_cons_self .., rfl, hek32, rfl, rfl, rfl, rfl,
            rfl, by rw [hPrinEq]; exact huMem0, hSenderIdx, rfl, hEnc,
            by rw [hInitEq]; exact List.mem_cons_self .., rfl, rfl, rfl,
            hValidPeer.1, hValidPeer.2.1, hValidPeer.2.2⟩
        have hSpkRegNew : (isGameSpk P bs'.tr.mst.hyb.base.spkBundles sessEntry.peerSpkPk ||
            isAdvRegistered P bs'.tr.mst.hyb.base.advKeys sessEntry.peerSpkPk) = true := by
          rw [hSpkEq, hAdvEq]; dsimp only [sessEntry]
          unfold koskBundleOk at hKosk
          exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hKosk).1).2
        have hValidIdeal' : ValidAllIdealAuthSessions S P bs'.tr.mst.hyb := by
          intro s0 hs0
          have hOld : s0 ∈ bs.tr.mst.hyb.idealSessions →
              ∃ se u0 uE0 kc ss0 iR,
                ValidIdealAuthSession S P bs'.tr.mst.hyb s0 se u0 uE0 kc ss0 iR ∧
                (isGameSpk P bs'.tr.mst.hyb.base.spkBundles se.peerSpkPk ||
                 isAdvRegistered P bs'.tr.mst.hyb.base.advKeys se.peerSpkPk) = true := by
            intro hM
            rcases hInv.validIdeal s0 hM with ⟨se, u0, uE0, kc, ss0, iR, hVi0, hSpk0⟩
            rcases validIdealAuthSession_of_traceSub P hSubHyb hVi0 with ⟨uE1, _, _, hVi1⟩
            exact ⟨se, u0, uE1, kc, ss0, iR, hVi1,
              isGameSpk_or_isAdvRegistered_mono_of_traceSub P hSubHyb.base_sub _ hSpk0⟩
          rw [hIdealEq] at hs0
          by_cases hId : isIdealSend = true
          · simp only [hId, ↓reduceIte] at hs0
            rcases List.mem_cons.mp hs0 with rfl | hTl
            · exact ⟨sessEntry, u.val, uEntry, kemCoins, ss, initRec, hViNew, hSpkRegNew⟩
            · exact hOld hTl
          · simp only [hId] at hs0; exact hOld hs0
        have hSendRecsLen' : bs'.tr.sendRecs.length + remS ≤ S.N_send_tot := by
          dsimp [bs']; split_ifs
          · have := hInv.sendRecsLen; omega
          · have := hInv.sendRecsLen; simp only [List.length_cons]; omega
        have hNonB2Len' : bs'.nonB2RootKeys.length + remRR + remS + remR ≤
            b.q_roRoot + S.N_send_tot + S.N_recv_tot := by
          dsimp [bs']; split_ifs
          · have := hInv.nonB2Len; omega
          · have := hInv.nonB2Len; simp only [List.length_cons]; omega
        have hSendSenders' : ∀ rec ∈ bs'.tr.sendRecs, ∃ uE, (rec.1, uE) ∈ bs'.tr.mst.hyb.base.principals := by
          intro rec hrec; rw [hPrinEq]
          dsimp [bs'] at hrec
          split_ifs at hrec
          · exact hInv.sendRecsSenders rec hrec
          · rcases List.mem_cons.mp hrec with rfl | hTl
            · exact ⟨uEntry, huMem0⟩
            · exact hInv.sendRecsSenders rec hTl
        have hRoOrigin' : AuthM5B2RoOriginInv S P bs' := by
          have hPreserve : ∀ sec dk,
              bs.tr.mst.hyb.base.roCache.find? (fun (s, _) => s == sec) = some (sec, dk) →
              sec ∈ bs'.tr.advRoLog ∨ AuthM5SendRoOrigin S P bs' sec ∨
              AuthM5NonB2RespOrigin S P bs' sec ∨
              (∃ sr ∈ bs'.b2SrcRecs, sr.secrets = sec ∧ sr.rkStar = dk.rootKey) := by
            intro sec dk hF
            rcases hInv.roOrigin sec dk hF with h1 | h2 | h3 | h4
            · exact Or.inl h1
            · exact Or.inr (Or.inl (authM5SendRoOrigin_of_traceSub P hSubHyb hSendSub h2))
            · exact Or.inr (Or.inr (Or.inl (authM5NonB2RespOrigin_of_traceSub P hSubHyb
                (List.Sublist.refl _) (fun u0 p1 hm hc => ⟨p1, by rw [hPrinEq]; exact hm, rfl, hc⟩) h3)))
            · exact Or.inr (Or.inr (Or.inr h4))
          intro sec dk hF; rw [hRoEq] at hF
          by_cases hId : isIdealSend = true
          · simp only [hId, ↓reduceIte] at hDrInfo; rw [hDrInfo] at hF
            exact hPreserve sec dk hF
          · have hIdF : isIdealSend = false := Bool.eq_false_iff.mpr hId
            simp only [hId] at hDrInfo
            unfold evalHkdfOrRo at hDrInfo
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hDrInfo
            cases hOldF : bs.tr.mst.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) with
            | some p0 =>
              rw [hOldF, mem_support_pure_iff] at hDrInfo
              injection hDrInfo with _ hRoC; subst hRoC
              exact hPreserve sec dk hF
            | none =>
              rw [hOldF, MonadAttach.mem_support_bind] at hDrInfo
              rcases hDrInfo with ⟨dkNew, _, hEq⟩
              rw [mem_support_pure_iff] at hEq
              injection hEq with _ hRoC; subst hRoC
              rw [List.find?_cons] at hF; dsimp only at hF
              cases hBeq : (secrets == sec)
              · rw [hBeq] at hF; exact hPreserve sec dk hF
              · have hSecEq : secrets = sec := beq_iff_eq.mp hBeq
                subst hSecEq
                refine Or.inr (Or.inl ⟨bs.tr.mst.hyb.base, u, uEntry, uEntry, bundle, kemCoins, ss,
                  sessEntry, s_ideal, initRec, hInv.validKS.1, hSubHyb.base_sub, hFU, rfl, ?_,
                  rfl, rfl, rfl, hViNew, ?_, by dsimp [bs']; simp [hIdF], ?_⟩)
                · unfold koskBundleOk at hKosk
                  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hKosk).1).2
                · unfold idealSessionSecrets; dsimp only [s_ideal, sessEntry, secrets]
                  rw [Option.map_map]; rfl
                · dsimp only; rw [← hFreshDef]; exact hIdF
        have hHitSound' : (!bs'.b2RootHitAtRec.isEmpty) = true →
            isAuthG3Abort P bs'.tr.mst.hyb = true ∨
            badAuthM5Dh1StrongLatched P b.q_total bs'.tr = true ∨
            ∃ sr ∈ bs'.b2SrcRecs, badRootHitB2FromSrc sr.srcSlot bs' = true := by
          intro hNE
          rcases hInv.hitSound hNE with hAb | hDh | ⟨sr, hsrMem, hHit⟩
          · exact Or.inl (isAuthG3Abort_mono_of_extends P (authHybridExtends_of_traceSub P hSubHyb) hAb)
          · right; left
            exact badAuthM5Dh1StrongLatched_mono_nonCorrupt P hP b.q_total hInv.validKS hValidKS'
              hSubHyb.base_sub (by rw [hAdvEq]; have := hInv.advKeyLen; omega)
              (by dsimp [bs']; have := hInv.advRoLen; omega)
              (by have : S.N_send_tot ≤ S.N_dh := by unfold Setup.N_dh; omega
                  omega)
              (by dsimp [bs']; have : S.N_recv_tot ≤ S.N_sess_tot := by unfold Setup.N_sess_tot; omega
                  have := hInv.respRecsLen; omega)
              (List.Sublist.refl _) hSendSub (List.Sublist.refl _) (List.Sublist.refl _)
              hInv.sendRecsSenders (by rw [hPrinEq]) hDh
          · right; right
            exact ⟨sr, hsrMem, badRootHitB2FromSrc_mono_nonCorrupt sr.srcSlot hPrinEq hNonB2Sub
              (List.Sublist.refl _) (List.Sublist.refl _) hHit⟩
        exact ⟨{ validKS := hValidKS'
                 validIdeal := hValidIdeal'
                 advRoLen := by dsimp [bs']; exact hInv.advRoLen
                 advKeyLen := by rw [hAdvEq]; exact hInv.advKeyLen
                 sendRecsLen := hSendRecsLen'
                 respRecsLen := by dsimp [bs']; exact hInv.respRecsLen
                 recvCountLe := by dsimp [bs']; exact hInv.recvCountLe
                 nonB2Len := hNonB2Len'
                 sendRecsSenders := hSendSenders'
                 validB2Srcs := fun sr hsr => validB2SrcRec_of_traceSub P hSubHyb
                   (List.Sublist.refl _) (Nat.le_refl _) (hInv.validB2Srcs sr hsr)
                 b2SrcNodup := by dsimp [bs']; exact hInv.b2SrcNodup
                 b2LatchedLt := by dsimp [bs']; exact hInv.b2LatchedLt
                 roOrigin := hRoOrigin'
                 hitSound := hHitSound' },
               hSubHyb, hPrinEq.symm, rfl, hSendSub, rfl, rfl, rfl, hNonB2Sub, rfl, rfl⟩
    exact hBody _ rfl hx

/-- Helper: step preservation of `AuthM5B2RunInv` across `evalAuthM5B2RecvSchedule` +
    `finishAuthM5RecvOPK`/`finishAuthM5RecvNoOPK`. -/
private theorem authM5B2RecvSched_preserves_inv {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (lazyB2 : Bool) (targetSrc : Option ℕ)
    (sampRk : ProbComp Bytes) (remT remRR remS remR : ℕ)
    (bs : AuthM5B2TraceState S) (hInv : AuthM5B2RunInv S b P remT remRR remS (remR + 1) bs)
    (k : Fin S.N_id) (j : Fin S.N_recv) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? dh4? : Option Bytes) (ss : Bytes) (msg : PreKeyMsg)
    (rKem : _root_.SignalPqxdh.Security.RecvKemRecord)
    (hKosk : koskSenderOk P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.advKeys msg.hdr.ikAPk = true)
    (hValidResp : ValidAuthRespHandshake S P
      { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs }
      k j kEntry bEntry opkPk? dh4? ss rKem msg.hdr)
    (hIkLen : msg.hdr.ikAPk.length = 32)
    (finMst : AuthM5RecvScheduleRes S → AuthM5State S)
    (hFinSub : ∀ res, AuthHybridTraceSub
        { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs } (finMst res).hyb ∧
      (finMst res).hyb.base.principals = bs.tr.mst.hyb.base.principals ∧
      (finMst res).hyb.base.spkBundles = bs.tr.mst.hyb.base.spkBundles ∧
      (finMst res).hyb.base.advKeys = bs.tr.mst.hyb.base.advKeys ∧
      (finMst res).hyb.base.sessions = bs.tr.mst.hyb.base.sessions ∧
      (finMst res).hyb.base.usedSendSessions = bs.tr.mst.hyb.base.usedSendSessions ∧
      (finMst res).hyb.base.roCache = res.2.1 ∧
      (finMst res).hyb.idealSessions = bs.tr.mst.hyb.idealSessions ∧
      ValidAuthKeyStoresFull S P (finMst res).hyb.base)
    {schedRes : AuthM5B2RecvSchedRes S}
    (hSup : schedRes ∈ support (evalAuthM5B2RecvSchedule lazyB2 targetSrc sampRk P
      { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb :=
          { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs } } } }
      k.val j.val kEntry bEntry opkPk?
      (recvHandshakeSecrets P kEntry bEntry dh4? ss msg.hdr) msg)) :
    let rRec : AuthRespRecord := { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
    let bs' : AuthM5B2TraceState S := {
      tr := { bs.tr with mst := finMst schedRes.1, respRecs := rRec :: bs.tr.respRecs }
      recvCount := bs.recvCount + 1
      nonB2RootKeys := schedRes.2.1
      b2SrcRecs := schedRes.2.2.1
      b2RootHitAtRec := schedRes.2.2.2
      b2SrcHitLatched := bs.b2SrcHitLatched }
    AuthM5B2RunInv S b P remT remRR remS remR bs' ∧
    AuthHybridTraceSub bs.tr.mst.hyb bs'.tr.mst.hyb ∧
    bs.tr.mst.hyb.base.principals = bs'.tr.mst.hyb.base.principals ∧
    bs.tr.advRoLog = bs'.tr.advRoLog ∧
    bs.tr.sendRecs = bs'.tr.sendRecs ∧
    bs.tr.respRecs.Sublist bs'.tr.respRecs ∧
    bs.tr.latchedDh1 = bs'.tr.latchedDh1 ∧
    bs.recvCount ≤ bs'.recvCount ∧
    bs.nonB2RootKeys.Sublist bs'.nonB2RootKeys ∧
    bs.b2SrcRecs.Sublist bs'.b2SrcRecs ∧
    bs.b2SrcHitLatched = bs'.b2SrcHitLatched := by
  dsimp only
  set hstDec := { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs }
  set secrets := recvHandshakeSecrets P kEntry bEntry dh4? ss msg.hdr
  set rRec : AuthRespRecord := { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
  set bs' : AuthM5B2TraceState S := {
    tr := { bs.tr with mst := finMst schedRes.1, respRecs := rRec :: bs.tr.respRecs }
    recvCount := bs.recvCount + 1
    nonB2RootKeys := schedRes.2.1
    b2SrcRecs := schedRes.2.2.1
    b2RootHitAtRec := schedRes.2.2.2
    b2SrcHitLatched := bs.b2SrcHitLatched }
  rcases hFinSub schedRes.1 with ⟨hSubDec, hPrinEq, hSpkEq, hAdvEq, hSessEq, hUsedEq, hRoEq,
    hIdealEq, hValidKS'⟩
  have hSubHyb : AuthHybridTraceSub bs.tr.mst.hyb bs'.tr.mst.hyb :=
    ⟨hSubDec.base_sub, hSubDec.initRecs_sub,
     (List.sublist_cons_self _ _).trans hSubDec.recvRecs_sub, hSubDec.idealSessions_sub⟩
  have hRespSub : bs.tr.respRecs.Sublist bs'.tr.respRecs := List.sublist_cons_self _ _
  have hValidIdeal' : ValidAllIdealAuthSessions S P bs'.tr.mst.hyb :=
    validAllIdealAuthSessions_of_traceSub P hSubHyb hIdealEq hInv.validIdeal
  have hDh1Sec : FgGapDh.extractDh1 secrets = P.x25519 bEntry.spkSk msg.hdr.ikAPk := by
    unfold secrets recvHandshakeSecrets
    exact extractDh1_buildSecrets (hP.toWellFormedPrimitivesδ.x25519_len bEntry.spkSk msg.hdr.ikAPk)
  -- Helper to lift old `roOrigin` entries and old `hitSound`
  have hLiftOldRo : ∀ sec dk,
      bs.tr.mst.hyb.base.roCache.find? (fun (s, _) => s == sec) = some (sec, dk) →
      bs.b2SrcRecs.Sublist bs'.b2SrcRecs →
      sec ∈ bs'.tr.advRoLog ∨ AuthM5SendRoOrigin S P bs' sec ∨
      AuthM5NonB2RespOrigin S P bs' sec ∨
      (∃ sr ∈ bs'.b2SrcRecs, sr.secrets = sec ∧ sr.rkStar = dk.rootKey) := by
    intro sec dk hF hSrcSub
    rcases hInv.roOrigin sec dk hF with h1 | h2 | h3 | ⟨sr, hsr, hsrS, hsrR⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl (authM5SendRoOrigin_of_traceSub P hSubHyb (List.Sublist.refl _) h2))
    · exact Or.inr (Or.inr (Or.inl (authM5NonB2RespOrigin_of_traceSub P hSubHyb hRespSub
        (fun _ p1 hm hc => ⟨p1, by rw [hPrinEq]; exact hm, rfl, hc⟩) h3)))
    · exact Or.inr (Or.inr (Or.inr ⟨sr, hSrcSub.subset hsr, hsrS, hsrR⟩))
  have hLiftOldHit : bs.nonB2RootKeys.Sublist bs'.nonB2RootKeys →
      bs.b2SrcRecs.Sublist bs'.b2SrcRecs →
      (!bs.b2RootHitAtRec.isEmpty) = true →
      isAuthG3Abort P bs'.tr.mst.hyb = true ∨
      badAuthM5Dh1StrongLatched P b.q_total bs'.tr = true ∨
      ∃ sr ∈ bs'.b2SrcRecs, badRootHitB2FromSrc sr.srcSlot bs' = true := by
    intro hNBSub hSrcSub hNE
    rcases hInv.hitSound hNE with hAb | hDh | ⟨sr, hsr, hHit⟩
    · exact Or.inl (isAuthG3Abort_mono_of_extends P (authHybridExtends_of_traceSub P hSubHyb) hAb)
    · right; left
      exact badAuthM5Dh1StrongLatched_mono_nonCorrupt P hP b.q_total hInv.validKS hValidKS'
        hSubHyb.base_sub (by rw [hAdvEq]; have := hInv.advKeyLen; omega)
        (by dsimp [bs']; have := hInv.advRoLen; omega)
        (by dsimp [bs']; have : S.N_send_tot ≤ S.N_dh := by unfold Setup.N_dh; omega
            have := hInv.sendRecsLen; omega)
        (by have : S.N_recv_tot ≤ S.N_sess_tot := by unfold Setup.N_sess_tot; omega
            dsimp [bs']; have := hInv.respRecsLen; omega)
        (List.Sublist.refl _) (List.Sublist.refl _) hRespSub (List.Sublist.refl _)
        hInv.sendRecsSenders (by rw [hPrinEq]) hDh
    · right; right
      exact ⟨sr, hSrcSub.subset hsr, badRootHitB2FromSrc_mono_nonCorrupt sr.srcSlot hPrinEq
        hNBSub hSrcSub (List.Sublist.refl _) hHit⟩
  -- Helper packaging the final goal from branch-specific facts
  have hFinish :
      bs.nonB2RootKeys.Sublist bs'.nonB2RootKeys →
      bs'.nonB2RootKeys.length ≤ bs.nonB2RootKeys.length + 1 →
      bs.b2SrcRecs.Sublist bs'.b2SrcRecs →
      (∀ sr ∈ bs'.b2SrcRecs, ValidB2SrcRec S P bs' sr) →
      (bs'.b2SrcRecs.map AuthM5B2SrcRec.srcSlot).Nodup →
      AuthM5B2RoOriginInv S P bs' →
      ((!bs'.b2RootHitAtRec.isEmpty) = true →
        isAuthG3Abort P bs'.tr.mst.hyb = true ∨
        badAuthM5Dh1StrongLatched P b.q_total bs'.tr = true ∨
        ∃ sr ∈ bs'.b2SrcRecs, badRootHitB2FromSrc sr.srcSlot bs' = true) →
      AuthM5B2RunInv S b P remT remRR remS remR bs' ∧
      AuthHybridTraceSub bs.tr.mst.hyb bs'.tr.mst.hyb ∧
      bs.tr.mst.hyb.base.principals = bs'.tr.mst.hyb.base.principals ∧
      bs.tr.advRoLog = bs'.tr.advRoLog ∧
      bs.tr.sendRecs = bs'.tr.sendRecs ∧
      bs.tr.respRecs.Sublist bs'.tr.respRecs ∧
      bs.tr.latchedDh1 = bs'.tr.latchedDh1 ∧
      bs.recvCount ≤ bs'.recvCount ∧
      bs.nonB2RootKeys.Sublist bs'.nonB2RootKeys ∧
      bs.b2SrcRecs.Sublist bs'.b2SrcRecs ∧
      bs.b2SrcHitLatched = bs'.b2SrcHitLatched := by
    intro hNBSub hNBLen hSrcSub hVSrcs hNodup hRoO hHitS
    exact ⟨{ validKS := hValidKS'
             validIdeal := hValidIdeal'
             advRoLen := hInv.advRoLen
             advKeyLen := by rw [hAdvEq]; exact hInv.advKeyLen
             sendRecsLen := hInv.sendRecsLen
             respRecsLen := by dsimp [bs']; have := hInv.respRecsLen; omega
             recvCountLe := by dsimp [bs']; have := hInv.recvCountLe; omega
             nonB2Len := by have := hInv.nonB2Len; omega
             sendRecsSenders := fun rec hr => by rw [hPrinEq]; exact hInv.sendRecsSenders rec hr
             validB2Srcs := hVSrcs
             b2SrcNodup := hNodup
             b2LatchedLt := fun s hs => Nat.lt_succ_of_lt (hInv.b2LatchedLt s hs)
             roOrigin := hRoO
             hitSound := hHitS },
           hSubHyb, hPrinEq.symm, rfl, rfl, hRespSub, rfl, Nat.le_succ _, hNBSub, hSrcSub, rfl⟩
  -- Unfold `evalAuthM5B2RecvSchedule` on `hSup`
  unfold evalAuthM5B2RecvSchedule at hSup; dsimp only at hSup
  cases hMatch : bs.tr.mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | some s =>
    rw [hMatch] at hSup; dsimp only at hSup
    have hSame : schedRes.1.2.1 = bs.tr.mst.hyb.base.roCache ∧
        schedRes.2.1 = bs.nonB2RootKeys ∧ schedRes.2.2.1 = bs.b2SrcRecs ∧
        schedRes.2.2.2 = bs.b2RootHitAtRec := by
      split_ifs at hSup
      · cases hSp : P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
        | none => rw [hSp, mem_support_pure_iff] at hSup; subst hSup; exact ⟨rfl, rfl, rfl, rfl⟩
        | some sp =>
          rw [hSp] at hSup; dsimp only at hSup
          split_ifs at hSup <;> (rw [mem_support_pure_iff] at hSup; subst hSup; exact ⟨rfl, rfl, rfl, rfl⟩)
      · rw [MonadAttach.mem_support_bind] at hSup
        rcases hSup with ⟨_, _, hPure⟩
        rw [mem_support_pure_iff] at hPure; subst hPure; exact ⟨rfl, rfl, rfl, rfl⟩
    rcases hSame with ⟨hRoSame, hNbSame, hSrcSame, hHitSame⟩
    have hSrcEq : bs'.b2SrcRecs = bs.b2SrcRecs := hSrcSame
    have hNbEq : bs'.nonB2RootKeys = bs.nonB2RootKeys := hNbSame
    refine hFinish (by rw [hNbEq]) (by rw [hNbEq]; omega) (by rw [hSrcEq])
      (fun sr hsr => validB2SrcRec_of_traceSub P hSubHyb hRespSub (Nat.le_succ _)
        (hInv.validB2Srcs sr (hSrcEq ▸ hsr)))
      (by rw [hSrcEq]; exact hInv.b2SrcNodup)
      (fun sec dk hF => by
        rw [hRoEq, hRoSame] at hF; exact hLiftOldRo sec dk hF (by rw [hSrcEq]))
      (fun hNE => hLiftOldHit (by rw [hNbEq]) (by rw [hSrcEq]) (by dsimp [bs'] at hNE; rw [hHitSame] at hNE; exact hNE))
  | none =>
    rw [hMatch] at hSup; dsimp only at hSup
    -- Helper for the two non-(b2) branches (sender not honest OR sender corrupted)
    have hNonB2Branch :
        ((∃ sk_a pk_a, (sk_a, pk_a) ∈ bs.tr.mst.hyb.base.advKeys ∧
            P.pow8 msg.hdr.ikAPk = P.pow8 pk_a) ∨
         (∃ u_p pE, (u_p, pE) ∈ bs.tr.mst.hyb.base.principals ∧
            P.pow8 msg.hdr.ikAPk = P.pow8 pE.ikAPk ∧ pE.corrupted = true)) →
        schedRes ∈ support (do
          let (drKey, roCache') ← evalHkdfOrRo true P bs.tr.mst.hyb.base.roCache secrets
          let ((rk1, ck1_0), rootRoCache') ←
            evalRootKdfOrRo true P bs.tr.mst.hyb.base.rootRoCache drKey.rootKey
              (P.x25519 bEntry.spkSk msg.ephAPk)
          let nonB2' := drKey.rootKey :: bs.nonB2RootKeys
          let mkSeed := P.chainKdfSeed ck1_0
          let ck1_1 := P.chainKdfNext ck1_0
          match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
          | none =>
            pure ((none, roCache', rootRoCache', bs.tr.mst.idealRootCache, bs.tr.mst.mkSaltCache),
              nonB2', bs.b2SrcRecs, bs.b2RootHitAtRec)
          | some (_pqrStB, spqrSalt?) =>
            match P.aeadDec (P.deriveMsgKeys mkSeed spqrSalt?)
                (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
            | none =>
              pure ((none, roCache', rootRoCache', bs.tr.mst.idealRootCache, bs.tr.mst.mkSaltCache),
                nonB2', bs.b2SrcRecs, bs.b2RootHitAtRec)
            | some pt =>
              pure ((some (drKey, rk1, ck1_1, pt), roCache', rootRoCache',
                  bs.tr.mst.idealRootCache, bs.tr.mst.mkSaltCache),
                nonB2', bs.b2SrcRecs, bs.b2RootHitAtRec)) →
        AuthM5B2RunInv S b P remT remRR remS remR bs' ∧
        AuthHybridTraceSub bs.tr.mst.hyb bs'.tr.mst.hyb ∧
        bs.tr.mst.hyb.base.principals = bs'.tr.mst.hyb.base.principals ∧
        bs.tr.advRoLog = bs'.tr.advRoLog ∧
        bs.tr.sendRecs = bs'.tr.sendRecs ∧
        bs.tr.respRecs.Sublist bs'.tr.respRecs ∧
        bs.tr.latchedDh1 = bs'.tr.latchedDh1 ∧
        bs.recvCount ≤ bs'.recvCount ∧
        bs.nonB2RootKeys.Sublist bs'.nonB2RootKeys ∧
        bs.b2SrcRecs.Sublist bs'.b2SrcRecs ∧
        bs.b2SrcHitLatched = bs'.b2SrcHitLatched := by
      intro hSenderCase hSupNB
      rw [MonadAttach.mem_support_bind] at hSupNB
      rcases hSupNB with ⟨⟨dk, roC⟩, hHkdf, hRest1⟩
      rw [MonadAttach.mem_support_bind] at hRest1
      rcases hRest1 with ⟨⟨⟨rk1, ck1_0⟩, rrc⟩, _, hRest2⟩
      have hExtract : schedRes.1.2.1 = roC ∧ schedRes.2.1 = dk.rootKey :: bs.nonB2RootKeys ∧
          schedRes.2.2.1 = bs.b2SrcRecs ∧ schedRes.2.2.2 = bs.b2RootHitAtRec := by
        cases hSp : P.spqrInitRecv dk.pqrKey msg.pqRatchetMsg with
        | none => rw [hSp, mem_support_pure_iff] at hRest2; subst hRest2; exact ⟨rfl, rfl, rfl, rfl⟩
        | some sp =>
          rw [hSp] at hRest2; dsimp only at hRest2
          cases hDec : P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) sp.2)
              (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
          | none => rw [hDec, mem_support_pure_iff] at hRest2; subst hRest2; exact ⟨rfl, rfl, rfl, rfl⟩
          | some pt => rw [hDec, mem_support_pure_iff] at hRest2; subst hRest2; exact ⟨rfl, rfl, rfl, rfl⟩
      rcases hExtract with ⟨hRoC, hNbC, hSrcC, hHitC⟩
      have hRoOrigin' : AuthM5B2RoOriginInv S P bs' := by
        intro sec dk0 hF; rw [hRoEq, hRoC] at hF
        unfold evalHkdfOrRo at hHkdf
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hHkdf
        cases hOld : bs.tr.mst.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) with
        | some p0 =>
          rw [hOld, mem_support_pure_iff] at hHkdf; injection hHkdf with _ hEqC; subst hEqC
          exact hLiftOldRo sec dk0 hF (by dsimp [bs']; rw [hSrcC])
        | none =>
          rw [hOld, MonadAttach.mem_support_bind] at hHkdf
          rcases hHkdf with ⟨dkNew, _, hEq⟩; rw [mem_support_pure_iff] at hEq
          injection hEq with _ hEqC; subst hEqC
          rw [List.find?_cons] at hF; dsimp only at hF
          cases hBeq : (secrets == sec)
          · rw [hBeq] at hF; exact hLiftOldRo sec dk0 hF (by dsimp [bs']; rw [hSrcC])
          · have hSecEq : secrets = sec := beq_iff_eq.mp hBeq; subst hSecEq
            refine Or.inr (Or.inr (Or.inl ⟨rRec, bEntry, List.mem_cons_self ..,
              by rw [hSpkEq]; exact hValidResp.2.1, hIkLen, hDh1Sec, ?_⟩))
            rcases hSenderCase with ⟨sk_a, pk_a, hAdv, hPow⟩ | ⟨u_p, pE, hpMem, hPow, hCorr⟩
            · exact Or.inl ⟨sk_a, pk_a, by rw [hAdvEq]; exact hAdv, hPow⟩
            · exact Or.inr ⟨u_p, pE, by rw [hPrinEq]; exact hpMem, hPow, hCorr⟩
      refine hFinish (by dsimp [bs']; rw [hNbC]; exact List.sublist_cons_self _ _)
        (by dsimp [bs']; rw [hNbC]; simp) (by dsimp [bs']; rw [hSrcC])
        (fun sr hsr => validB2SrcRec_of_traceSub P hSubHyb hRespSub (Nat.le_succ _)
          (hInv.validB2Srcs sr (by dsimp [bs'] at hsr; rw [hSrcC] at hsr; exact hsr)))
        (by dsimp [bs']; rw [hSrcC]; exact hInv.b2SrcNodup) hRoOrigin'
        (fun hNE => hLiftOldHit (by dsimp [bs']; rw [hNbC]; exact List.sublist_cons_self _ _)
          (by dsimp [bs']; rw [hSrcC])
          (by dsimp [bs'] at hNE; rw [hHitC] at hNE; exact hNE))
    cases hFP : findHonestPrincipal P bs.tr.mst.hyb.base.principals msg.hdr.ikAPk with
    | none =>
      rw [hFP] at hSup; dsimp only at hSup
      have hAdvSender : ∃ sk_a pk_a, (sk_a, pk_a) ∈ bs.tr.mst.hyb.base.advKeys ∧
          P.pow8 msg.hdr.ikAPk = P.pow8 pk_a := by
        unfold koskSenderOk at hKosk
        rcases Bool.or_eq_true_iff.mp hKosk with hHon | hAdv
        · exfalso; unfold isGameIdKey at hHon; rw [hFP] at hHon; cases hHon
        · unfold isAdvRegistered at hAdv
          rcases List.any_eq_true.mp hAdv with ⟨⟨sk_a, pk_a⟩, hM, hP'⟩
          exact ⟨sk_a, pk_a, hM, beq_iff_eq.mp hP'⟩
      exact hNonB2Branch (Or.inl hAdvSender) hSup
    | some spH =>
      rcases spH with ⟨sIdx, sEntry⟩
      rw [hFP] at hSup; dsimp only at hSup
      have hFP' : bs.tr.mst.hyb.base.principals.find?
          (fun (_, e) => P.pow8 msg.hdr.ikAPk == P.pow8 e.ikAPk) = some (sIdx, sEntry) := hFP
      have hsMem := List.mem_of_find?_eq_some hFP'
      have hPowS : P.pow8 msg.hdr.ikAPk = P.pow8 sEntry.ikAPk :=
        beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) =>
          P.pow8 msg.hdr.ikAPk == P.pow8 x.2.ikAPk) hFP')
      by_cases hNC : (!sEntry.corrupted) = true
      · simp only [hNC, ↓reduceIte] at hSup
        -- Type-(b2) receive branch!
        have hExtractB2 :
            ∃ (dk : DRKey) (roC : List (Bytes × DRKey)) (wasMiss : Bool)
              (rrc : List ((Bytes × Bytes) × (Bytes × Bytes))),
              ((bs.tr.mst.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) = none ∧
                roC = (secrets, dk) :: bs.tr.mst.hyb.base.roCache ∧ wasMiss = true) ∨
               (bs.tr.mst.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) = some (secrets, dk) ∧
                roC = bs.tr.mst.hyb.base.roCache ∧ wasMiss = false)) ∧
              schedRes =
                ((none, roC, rrc, bs.tr.mst.idealRootCache, bs.tr.mst.mkSaltCache),
                 bs.nonB2RootKeys,
                 (if wasMiss then
                    { srcSlot := bs.recvCount, uIdx := sIdx, bKey := (k.val, j.val),
                      secrets := secrets, rkStar := dk.rootKey } :: bs.b2SrcRecs
                  else bs.b2SrcRecs),
                 (if bs.nonB2RootKeys.contains dk.rootKey then bs.recvCount :: bs.b2RootHitAtRec
                  else bs.b2RootHitAtRec)) := by
          have hStepRrc : ∀ (dk : DRKey) (roC : List (Bytes × DRKey)) (wasMiss : Bool),
              schedRes ∈ support
                (if lazyB2 = true then do
                  let rootRoCache' ← pure bs.tr.mst.hyb.base.rootRoCache
                  return ((none, roC, rootRoCache', bs.tr.mst.idealRootCache, bs.tr.mst.mkSaltCache),
                    bs.nonB2RootKeys,
                    (if wasMiss = true then
                      { srcSlot := bs.recvCount, uIdx := sIdx, bKey := (k.val, j.val),
                        secrets := secrets, rkStar := dk.rootKey } :: bs.b2SrcRecs
                     else bs.b2SrcRecs),
                    (if bs.nonB2RootKeys.contains dk.rootKey = true then bs.recvCount :: bs.b2RootHitAtRec
                     else bs.b2RootHitAtRec))
                else do
                  let resRoot ← evalRootKdfOrRo true P bs.tr.mst.hyb.base.rootRoCache
                    dk.rootKey (P.x25519 bEntry.spkSk msg.ephAPk)
                  let rootRoCache' ← pure resRoot.2
                  return ((none, roC, rootRoCache', bs.tr.mst.idealRootCache, bs.tr.mst.mkSaltCache),
                    bs.nonB2RootKeys,
                    (if wasMiss = true then
                      { srcSlot := bs.recvCount, uIdx := sIdx, bKey := (k.val, j.val),
                        secrets := secrets, rkStar := dk.rootKey } :: bs.b2SrcRecs
                     else bs.b2SrcRecs),
                    (if bs.nonB2RootKeys.contains dk.rootKey = true then bs.recvCount :: bs.b2RootHitAtRec
                     else bs.b2RootHitAtRec))) →
              ∃ rrc, schedRes =
                ((none, roC, rrc, bs.tr.mst.idealRootCache, bs.tr.mst.mkSaltCache),
                 bs.nonB2RootKeys,
                 (if wasMiss then
                    { srcSlot := bs.recvCount, uIdx := sIdx, bKey := (k.val, j.val),
                      secrets := secrets, rkStar := dk.rootKey } :: bs.b2SrcRecs
                  else bs.b2SrcRecs),
                 (if bs.nonB2RootKeys.contains dk.rootKey then bs.recvCount :: bs.b2RootHitAtRec
                  else bs.b2RootHitAtRec)) := by
            intro dk roC wasMiss hM
            cases lazyB2
            · simp only [Bool.false_eq_true, ↓reduceIte] at hM
              rw [MonadAttach.mem_support_bind] at hM
              rcases hM with ⟨resRoot, _, hM⟩
              rw [pure_bind, mem_support_pure_iff] at hM; exact ⟨resRoot.2, hM⟩
            · simp only [↓reduceIte, pure_bind, mem_support_pure_iff] at hM
              exact ⟨bs.tr.mst.hyb.base.rootRoCache, hM⟩
          cases hRoFind : bs.tr.mst.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) with
          | some p0 =>
            rcases p0 with ⟨sec0, dk⟩
            have hSec0Eq : sec0 = secrets := find?_roCache_fst_eq hRoFind
            subst hSec0Eq
            rw [hRoFind] at hSup; dsimp only at hSup
            rw [pure_bind] at hSup; dsimp only at hSup
            rcases hStepRrc dk bs.tr.mst.hyb.base.roCache false hSup with ⟨rrc, hEq⟩
            exact ⟨dk, bs.tr.mst.hyb.base.roCache, false, rrc, Or.inr ⟨rfl, rfl, rfl⟩, hEq⟩
          | none =>
            rw [hRoFind] at hSup; dsimp only at hSup
            by_cases hTgt : (targetSrc == some bs.recvCount) = true
            · simp only [hTgt, ↓reduceIte] at hSup
              rw [MonadAttach.mem_support_bind] at hSup; rcases hSup with ⟨rk, _, hSup⟩
              rw [MonadAttach.mem_support_bind] at hSup; rcases hSup with ⟨ck, _, hSup⟩
              rw [MonadAttach.mem_support_bind] at hSup; rcases hSup with ⟨pk, _, hSup⟩
              rw [pure_bind, pure_bind] at hSup; dsimp only at hSup
              let dk : DRKey := { rootKey := rk, chainKey := ck, pqrKey := pk }
              rcases hStepRrc dk ((secrets, dk) :: bs.tr.mst.hyb.base.roCache) true hSup with ⟨rrc, hEq⟩
              exact ⟨dk, (secrets, dk) :: bs.tr.mst.hyb.base.roCache, true, rrc,
                Or.inl ⟨rfl, rfl, rfl⟩, hEq⟩
            · simp only [hTgt, Bool.false_eq_true, ↓reduceIte] at hSup
              rw [MonadAttach.mem_support_bind] at hSup; rcases hSup with ⟨dk, _, hSup⟩
              rw [pure_bind] at hSup; dsimp only at hSup
              rcases hStepRrc dk ((secrets, dk) :: bs.tr.mst.hyb.base.roCache) true hSup with ⟨rrc, hEq⟩
              exact ⟨dk, (secrets, dk) :: bs.tr.mst.hyb.base.roCache, true, rrc,
                Or.inl ⟨rfl, rfl, rfl⟩, hEq⟩
        rcases hExtractB2 with ⟨dk, roC, wasMiss, rrc, hRoCase, hSchedEq⟩
        subst hSchedEq
        set srcRec : AuthM5B2SrcRec := {
          srcSlot := bs.recvCount, uIdx := sIdx, bKey := (k.val, j.val),
          secrets := secrets, rkStar := dk.rootKey }
        have hSrcSub : bs.b2SrcRecs.Sublist bs'.b2SrcRecs := by
          dsimp [bs']; split_ifs; exact List.sublist_cons_self _ _; exact List.Sublist.refl _
        have hValidSrcNew : ValidB2SrcRec S P bs' srcRec := by
          rcases validAuthRespHandshake_of_traceSub P hSubDec hValidResp with ⟨kE', hkSec, _, hr'⟩
          refine ⟨Nat.lt_succ_self _, sEntry, k, j, kE', bEntry, opkPk?, dh4?, ss, rKem,
            msg.hdr, rRec, rfl, by rw [hPrinEq]; exact hsMem, hPowS, hr', ?_,
            List.mem_cons_self .., rfl, rfl, rfl, hIkLen⟩
          unfold srcRec secrets recvHandshakeSecrets; rw [hkSec]
        have hVSrcs' : ∀ sr ∈ bs'.b2SrcRecs, ValidB2SrcRec S P bs' sr := by
          intro sr hsr; dsimp [bs'] at hsr
          split_ifs at hsr
          · rcases List.mem_cons.mp hsr with rfl | hTl
            · exact hValidSrcNew
            · exact validB2SrcRec_of_traceSub P hSubHyb hRespSub (Nat.le_succ _) (hInv.validB2Srcs sr hTl)
          · exact validB2SrcRec_of_traceSub P hSubHyb hRespSub (Nat.le_succ _) (hInv.validB2Srcs sr hsr)
        have hNodup' : (bs'.b2SrcRecs.map AuthM5B2SrcRec.srcSlot).Nodup := by
          dsimp [bs']; split_ifs
          · rw [List.map_cons, List.nodup_cons]
            refine ⟨fun hIn => ?_, hInv.b2SrcNodup⟩
            rcases List.mem_map.mp hIn with ⟨sr0, hsr0, hEqSlot⟩
            have hLt := (hInv.validB2Srcs sr0 hsr0).1
            dsimp [srcRec] at hEqSlot; omega
          · exact hInv.b2SrcNodup
        rcases hRoCase with ⟨hRoFind, rfl, rfl⟩ | ⟨hRoFind, rfl, rfl⟩
        · have hRoOrigin' : AuthM5B2RoOriginInv S P bs' := by
            intro sec dk1 hF; rw [hRoEq, List.find?_cons] at hF; dsimp only at hF
            cases hBeq : (secrets == sec)
            · rw [hBeq] at hF; exact hLiftOldRo sec dk1 hF hSrcSub
            · rw [hBeq] at hF; injection hF with hP1; injection hP1 with _ hDk1Eq; subst hDk1Eq
              have hSecEq : secrets = sec := beq_iff_eq.mp hBeq; subst hSecEq
              exact Or.inr (Or.inr (Or.inr ⟨srcRec, by dsimp [bs']; exact List.mem_cons_self ..,
                rfl, rfl⟩))
          have hHitSound' : (!bs'.b2RootHitAtRec.isEmpty) = true →
              isAuthG3Abort P bs'.tr.mst.hyb = true ∨
              badAuthM5Dh1StrongLatched P b.q_total bs'.tr = true ∨
              ∃ sr ∈ bs'.b2SrcRecs, badRootHitB2FromSrc sr.srcSlot bs' = true := by
            intro hNE; dsimp [bs'] at hNE
            by_cases hC : bs.nonB2RootKeys.contains dk.rootKey = true
            · right; right
              refine ⟨srcRec, by dsimp [bs']; exact List.mem_cons_self .., ?_⟩
              unfold badRootHitB2FromSrc
              refine Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
                ⟨srcRec, by dsimp [bs']; exact List.mem_cons_self .., ?_⟩))
              have hFPrin := find_principals_eq_some_of_mem hValidKS'.1.1 (by rw [hPrinEq]; exact hsMem)
              dsimp [srcRec]; rw [beq_self_eq_true, hFPrin]; dsimp only
              rw [hNC, hC]; rfl
            · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hNE
              exact hLiftOldHit (List.Sublist.refl _) hSrcSub hNE
          exact hFinish (List.Sublist.refl _) (by dsimp [bs']; omega) hSrcSub hVSrcs' hNodup' hRoOrigin' hHitSound'
        · have hRoOrigin' : AuthM5B2RoOriginInv S P bs' := by
            intro sec dk1 hF; rw [hRoEq] at hF; exact hLiftOldRo sec dk1 hF hSrcSub
          have hHitSound' : (!bs'.b2RootHitAtRec.isEmpty) = true →
              isAuthG3Abort P bs'.tr.mst.hyb = true ∨
              badAuthM5Dh1StrongLatched P b.q_total bs'.tr = true ∨
              ∃ sr ∈ bs'.b2SrcRecs, badRootHitB2FromSrc sr.srcSlot bs' = true := by
            intro hNE; dsimp [bs'] at hNE
            by_cases hC : bs.nonB2RootKeys.contains dk.rootKey = true
            · -- Use 4-origin provenance of `(secrets, dk) ∈ roCache`!
              have hLiftDh : badAuthM5Dh1StrongLatched P b.q_total bs.tr = true →
                  badAuthM5Dh1StrongLatched P b.q_total bs'.tr = true :=
                badAuthM5Dh1StrongLatched_mono_nonCorrupt P hP b.q_total hInv.validKS hValidKS'
                  hSubHyb.base_sub (by rw [hAdvEq]; have := hInv.advKeyLen; omega)
                  (by dsimp [bs']; have := hInv.advRoLen; omega)
                  (by dsimp [bs']; have : S.N_send_tot ≤ S.N_dh := by unfold Setup.N_dh; omega
                      have := hInv.sendRecsLen; omega)
                  (by have : S.N_recv_tot ≤ S.N_sess_tot := by unfold Setup.N_sess_tot; omega
                      dsimp [bs']; have := hInv.respRecsLen; omega)
                  (List.Sublist.refl _) (List.Sublist.refl _) hRespSub (List.Sublist.refl _)
                  hInv.sendRecsSenders (by rw [hPrinEq])
              rcases hInv.roOrigin secrets dk hRoFind with hInLog | hSendO | hNonB2O | ⟨sr, hsrMem, hsrSec, hsrRk⟩
              · right; left
                exact hLiftDh (badDh1Strong_of_mem_advRoLog P hP b.q_total bs.tr hInv.validKS
                  (by have := hInv.advRoLen; omega) hsMem hNC hPowS hValidResp.2.1 hInLog hDh1Sec)
              · rcases b2Recv_sendRoOrigin_imp_abort_or_badDh1 P hP b.q_total bs hInv.validKS
                  (by have : S.N_send_tot ≤ S.N_dh := by unfold Setup.N_dh; omega
                      have := hInv.sendRecsLen; omega)
                  hValidResp hFP hNC hSendO with hAbDec | hDh
                · exact Or.inl (isAuthG3Abort_mono_of_extends P (authHybridExtends_of_traceSub P hSubDec) hAbDec)
                · exact Or.inr (Or.inl (hLiftDh hDh))
              · rcases b2Recv_nonB2RespOrigin_imp_abort_or_badDh1 P hP b.q_total bs hInv.validKS
                  (by have := hInv.advKeyLen; omega)
                  (by have : S.N_recv_tot ≤ S.N_sess_tot := by unfold Setup.N_sess_tot; omega
                      have := hInv.respRecsLen; omega)
                  hsMem hNC hPowS hIkLen hValidResp.2.1 hDh1Sec hNonB2O with hAb | hDh
                · exact Or.inl (isAuthG3Abort_mono_of_extends P (authHybridExtends_of_traceSub P hSubHyb) hAb)
                · exact Or.inr (Or.inl (hLiftDh hDh))
              · rcases b2Recv_b2SrcOrigin_imp_abort_or_badDh1_or_same_sender P hP b.q_total bs
                  hInv.validKS
                  (by have : S.N_recv_tot ≤ S.N_sess_tot := by unfold Setup.N_sess_tot; omega
                      have := hInv.respRecsLen; omega)
                  hsMem hNC hPowS hIkLen hValidResp.2.1 hDh1Sec (hInv.validB2Srcs sr hsrMem) hsrSec
                  with hAb | hDh | hSameU
                · exact Or.inl (isAuthG3Abort_mono_of_extends P (authHybridExtends_of_traceSub P hSubHyb) hAb)
                · exact Or.inr (Or.inl (hLiftDh hDh))
                · right; right
                  refine ⟨sr, hSrcSub.subset hsrMem, ?_⟩
                  unfold badRootHitB2FromSrc
                  refine Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
                    ⟨sr, hSrcSub.subset hsrMem, ?_⟩))
                  have hFPrin := find_principals_eq_some_of_mem hValidKS'.1.1 (by rw [hPrinEq]; exact hsMem)
                  rw [beq_self_eq_true, hSameU, hFPrin]; dsimp only
                  rw [hNC, hsrRk, hC]; rfl
            · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hNE
              exact hLiftOldHit (List.Sublist.refl _) hSrcSub hNE
          exact hFinish (List.Sublist.refl _) (by dsimp [bs']; omega) hSrcSub hVSrcs' hNodup' hRoOrigin' hHitSound'
      · simp only [hNC, Bool.false_eq_true, ↓reduceIte] at hSup
        have hCorr : sEntry.corrupted = true := by
          cases hC : sEntry.corrupted
          · exfalso; exact hNC (by rw [hC]; rfl)
          · rfl
        exact hNonB2Branch (Or.inr ⟨sIdx, sEntry, hsMem, hPowS, hCorr⟩) hSup

/-- Helper: `AuthHybridTraceSub` is preserved when only `roCache` and/or `rootRoCache` change. -/
private theorem authHybridTraceSub_of_roCaches {S : Setup} (hst : AuthHybridState S)
    (rc : List (Bytes × DRKey)) (rrc : List ((Bytes × Bytes) × (Bytes × Bytes))) :
    AuthHybridTraceSub hst
      { hst with base := { hst.base with roCache := rc, rootRoCache := rrc } } :=
  ⟨⟨List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _,
    List.Sublist.refl _⟩, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩

/-- Full step preservation of `AuthM5B2RunInv` across every query `q : AuthQuery S` of
    `authM5B2StepCore lazyB2 targetSrc sampRk`. -/
private theorem authM5B2RunInv_lift_simple {S : Setup} (b : QueryBudget) (P : Primitives)
    (_hP : CryptoWellFormedPrimitivesδ P) (remT remRR remS remR remRR' : ℕ)
    {bs bs' : AuthM5B2TraceState S}
    (hInv : AuthM5B2RunInv S b P (remT + 1) remRR remS remR bs)
    (hKS' : ValidAuthKeyStoresFull S P bs'.tr.mst.hyb.base)
    (hSub : AuthHybridTraceSub bs.tr.mst.hyb bs'.tr.mst.hyb)
    (hIdEq : bs'.tr.mst.hyb.idealSessions = bs.tr.mst.hyb.idealSessions)
    (hAdvRoLen : bs'.tr.advRoLog.length + remT ≤ b.q_total)
    (hAdvKeyLen : bs'.tr.mst.hyb.base.advKeys.length + remT ≤ b.q_total)
    (hSndEq : bs'.tr.sendRecs = bs.tr.sendRecs)
    (hRspEq : bs'.tr.respRecs = bs.tr.respRecs)
    (hRcEq : bs'.recvCount = bs.recvCount)
    (hNBSub : bs.nonB2RootKeys.Sublist bs'.nonB2RootKeys)
    (hNBLen : bs'.nonB2RootKeys.length + remRR' + remS + remR ≤ b.q_roRoot + S.N_send_tot + S.N_recv_tot)
    (hSrcEq : bs'.b2SrcRecs = bs.b2SrcRecs)
    (hHitEq : bs'.b2RootHitAtRec = bs.b2RootHitAtRec)
    (hLatSub : bs.b2SrcHitLatched.Sublist bs'.b2SrcHitLatched)
    (hLatLt : ∀ s ∈ bs'.b2SrcHitLatched, s < bs'.recvCount)
    (hRoOrig : AuthM5B2RoOriginInv S P bs')
    (hMonoDh : badAuthM5Dh1StrongLatched P b.q_total bs.tr = true →
      badAuthM5Dh1StrongLatched P b.q_total bs'.tr = true)
    (hMonoB2 : ∀ slot, badRootHitB2FromSrc slot bs = true → badRootHitB2FromSrc slot bs' = true) :
    AuthM5B2RunInv S b P remT remRR' remS remR bs' ∧
    AuthHybridTraceSub bs.tr.mst.hyb bs'.tr.mst.hyb ∧
    bs.nonB2RootKeys.Sublist bs'.nonB2RootKeys ∧
    bs.b2SrcRecs.Sublist bs'.b2SrcRecs ∧
    bs.b2SrcHitLatched.Sublist bs'.b2SrcHitLatched ∧
    (isAuthG3Abort P bs.tr.mst.hyb = true → isAuthG3Abort P bs'.tr.mst.hyb = true) ∧
    (badAuthM5Dh1StrongLatched P b.q_total bs.tr = true →
      badAuthM5Dh1StrongLatched P b.q_total bs'.tr = true) ∧
    (∀ srcSlot, badRootHitB2FromSrc srcSlot bs = true → badRootHitB2FromSrc srcSlot bs' = true) := by
  have hAb := isAuthG3Abort_mono_of_extends P (authHybridExtends_of_traceSub P hSub)
  refine ⟨{ validKS := hKS'
            validIdeal := validAllIdealAuthSessions_of_traceSub P hSub hIdEq hInv.validIdeal
            advRoLen := hAdvRoLen
            advKeyLen := hAdvKeyLen
            sendRecsLen := by rw [hSndEq]; exact hInv.sendRecsLen
            respRecsLen := by rw [hRspEq]; exact hInv.respRecsLen
            recvCountLe := by rw [hRcEq]; exact hInv.recvCountLe
            nonB2Len := hNBLen
            sendRecsSenders := fun rec hrec => by
              rw [hSndEq] at hrec
              rcases hInv.sendRecsSenders rec hrec with ⟨uE, huE⟩
              rcases hSub.base_sub.exists_prin huE with ⟨uE', huE', _, _⟩
              exact ⟨uE', huE'⟩
            validB2Srcs := fun sr hsr => by
              rw [hSrcEq] at hsr
              exact validB2SrcRec_of_traceSub P hSub (by rw [hRspEq]) (by rw [hRcEq]) (hInv.validB2Srcs sr hsr)
            b2SrcNodup := by rw [hSrcEq]; exact hInv.b2SrcNodup
            b2LatchedLt := hLatLt
            roOrigin := hRoOrig
            hitSound := fun hNE => by
              rw [hHitEq] at hNE
              rcases hInv.hitSound hNE with hA | hD | ⟨sr, hsr, hH⟩
              · exact Or.inl (hAb hA)
              · exact Or.inr (Or.inl (hMonoDh hD))
              · exact Or.inr (Or.inr ⟨sr, by rw [hSrcEq]; exact hsr, hMonoB2 sr.srcSlot hH⟩) },
    hSub, hNBSub, by rw [hSrcEq], hLatSub, hAb, hMonoDh, hMonoB2⟩

private theorem roOrigin_of_same_roCache {S : Setup} (P : Primitives)
    {bs bs' : AuthM5B2TraceState S}
    (hInv : AuthM5B2RoOriginInv S P bs)
    (hSub : AuthHybridTraceSub bs.tr.mst.hyb bs'.tr.mst.hyb)
    (hRoEq : bs'.tr.mst.hyb.base.roCache = bs.tr.mst.hyb.base.roCache)
    (hAdvRoSub : bs.tr.advRoLog.Sublist bs'.tr.advRoLog)
    (hSndSub : bs.tr.sendRecs.Sublist bs'.tr.sendRecs)
    (hRspSub : bs.tr.respRecs.Sublist bs'.tr.respRecs)
    (hSrcSub : bs.b2SrcRecs.Sublist bs'.b2SrcRecs)
    (hCorrMono : ∀ u0 p1, (u0, p1) ∈ bs.tr.mst.hyb.base.principals → p1.corrupted = true →
      ∃ p2, (u0, p2) ∈ bs'.tr.mst.hyb.base.principals ∧ p2.ikAPk = p1.ikAPk ∧ p2.corrupted = true) :
    AuthM5B2RoOriginInv S P bs' := by
  intro sec dk hF; rw [hRoEq] at hF
  rcases hInv sec dk hF with h1 | h2 | h3 | ⟨sr, hsr, hs⟩
  · exact Or.inl (hAdvRoSub.subset h1)
  · exact Or.inr (Or.inl (authM5SendRoOrigin_of_traceSub P hSub hSndSub h2))
  · exact Or.inr (Or.inr (Or.inl (authM5NonB2RespOrigin_of_traceSub P hSub hRspSub hCorrMono h3)))
  · exact Or.inr (Or.inr (Or.inr ⟨sr, hSrcSub.subset hsr, hs⟩))

theorem authM5B2StepCore_preserves_inv {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (lazyB2 : Bool) (targetSrc : Option ℕ)
    (sampRk : ProbComp Bytes) (q : AuthQuery S) (remT remRR remS remR : ℕ)
    (bs : AuthM5B2TraceState S)
    (hInv : AuthM5B2RunInv S b P (remT + 1) remRR remS remR bs)
    (hRoRootPos : isAuthRoRootQuery (.inr q) → 0 < remRR)
    (hSendPos : isAuthSendQuery (.inr q) → 0 < remS)
    (hRecvPos : isAuthRecvQuery (.inr q) → 0 < remR)
    {x : AuthResponse × AuthM5B2TraceState S}
    (hx : x ∈ support (authM5B2StepCore lazyB2 targetSrc sampRk S P q bs)) :
    AuthM5B2RunInv S b P remT
      (remRR - if isAuthRoRootQuery (.inr q) then 1 else 0)
      (remS - if isAuthSendQuery (.inr q) then 1 else 0)
      (remR - if isAuthRecvQuery (.inr q) then 1 else 0) x.2 ∧
    AuthHybridTraceSub bs.tr.mst.hyb x.2.tr.mst.hyb ∧
    bs.nonB2RootKeys.Sublist x.2.nonB2RootKeys ∧
    bs.b2SrcRecs.Sublist x.2.b2SrcRecs ∧
    bs.b2SrcHitLatched.Sublist x.2.b2SrcHitLatched ∧
    (isAuthG3Abort P bs.tr.mst.hyb = true → isAuthG3Abort P x.2.tr.mst.hyb = true) ∧
    (badAuthM5Dh1StrongLatched P b.q_total bs.tr = true →
      badAuthM5Dh1StrongLatched P b.q_total x.2.tr = true) ∧
    (∀ srcSlot, badRootHitB2FromSrc srcSlot bs = true → badRootHitB2FromSrc srcSlot x.2 = true) := by
  have hUnchanged : ∀ (hRR : ¬isAuthRoRootQuery (.inr q)) (hS : ¬isAuthSendQuery (.inr q))
      (hR : ¬isAuthRecvQuery (.inr q)),
      AuthM5B2RunInv S b P remT
        (remRR - if isAuthRoRootQuery (.inr q) then 1 else 0)
        (remS - if isAuthSendQuery (.inr q) then 1 else 0)
        (remR - if isAuthRecvQuery (.inr q) then 1 else 0) bs ∧
      AuthHybridTraceSub bs.tr.mst.hyb bs.tr.mst.hyb ∧
      bs.nonB2RootKeys.Sublist bs.nonB2RootKeys ∧
      bs.b2SrcRecs.Sublist bs.b2SrcRecs ∧
      bs.b2SrcHitLatched.Sublist bs.b2SrcHitLatched ∧
      (isAuthG3Abort P bs.tr.mst.hyb = true → isAuthG3Abort P bs.tr.mst.hyb = true) ∧
      (badAuthM5Dh1StrongLatched P b.q_total bs.tr = true →
        badAuthM5Dh1StrongLatched P b.q_total bs.tr = true) ∧
      (∀ srcSlot, badRootHitB2FromSrc srcSlot bs = true → badRootHitB2FromSrc srcSlot bs = true) := by
    intro hRR hS hR; simp only [hRR, hS, hR, ↓reduceIte, Nat.sub_zero]
    exact ⟨{ hInv with advRoLen := by have := hInv.advRoLen; omega
                       advKeyLen := by have := hInv.advKeyLen; omega },
           AuthHybridTraceSub.refl _, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _,
           id, id, fun _ => id⟩
  have hSendPack : ∀ (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
      (remS' : ℕ) (hS : remS = remS' + 1) (hSid : (∃ i, sid = .sendOPK u i) ∨ (∃ i, sid = .sendNoOPK u i))
      (hMem : x ∈ support (authM5B2SendStep S P sid u bundle m0 m1 bs)),
      AuthM5B2RunInv S b P remT remRR remS' remR x.2 ∧
      AuthHybridTraceSub bs.tr.mst.hyb x.2.tr.mst.hyb ∧
      bs.nonB2RootKeys.Sublist x.2.nonB2RootKeys ∧
      bs.b2SrcRecs.Sublist x.2.b2SrcRecs ∧
      bs.b2SrcHitLatched.Sublist x.2.b2SrcHitLatched ∧
      (isAuthG3Abort P bs.tr.mst.hyb = true → isAuthG3Abort P x.2.tr.mst.hyb = true) ∧
      (badAuthM5Dh1StrongLatched P b.q_total bs.tr = true →
        badAuthM5Dh1StrongLatched P b.q_total x.2.tr = true) ∧
      (∀ srcSlot, badRootHitB2FromSrc srcSlot bs = true → badRootHitB2FromSrc srcSlot x.2 = true) := by
    intro sid u bundle m0 m1 remS' hS hSid hMem
    subst hS
    have hInv' : AuthM5B2RunInv S b P remT remRR (remS' + 1) remR bs :=
      { hInv with advRoLen := by have := hInv.advRoLen; omega
                  advKeyLen := by have := hInv.advKeyLen; omega }
    rcases authM5B2SendStep_preserves_inv b P hP sid u bundle m0 m1 remT remRR remS' remR bs hInv' hSid hMem with
      ⟨hI', hSub, hPEq, hRoEq, hSSub, hREq, hLEq, _, hNBSub, hSrcEq, hLatEq⟩
    refine ⟨hI', hSub, hNBSub, by rw [hSrcEq], by rw [hLatEq],
      isAuthG3Abort_mono_of_extends P (authHybridExtends_of_traceSub P hSub),
      badAuthM5Dh1StrongLatched_mono_nonCorrupt P hP b.q_total hInv.validKS hI'.validKS hSub.base_sub
        (by have := hI'.advKeyLen; omega) (by have := hI'.advRoLen; omega)
        (by have : S.N_send_tot ≤ S.N_dh := by unfold Setup.N_dh; omega
            have := hI'.sendRecsLen; omega)
        (by have : S.N_recv_tot ≤ S.N_sess_tot := by unfold Setup.N_sess_tot; omega
            have := hI'.respRecsLen; omega)
        (by rw [hRoEq]) hSSub (by rw [hREq]) (by rw [hLEq]) hInv.sendRecsSenders (by rw [hPEq]),
      fun slot => badRootHitB2FromSrc_mono_nonCorrupt slot hPEq.symm hNBSub (by rw [hSrcEq]) (by rw [hLatEq])⟩
  have hRecvEarly : ∀ (k : Fin S.N_id) (j : Fin S.N_recv) (msg : PreKeyMsg) (remR' : ℕ) (hR : remR = remR' + 1),
      let respRecs' := if (msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32) = true then
        { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk } :: bs.tr.respRecs else bs.tr.respRecs
      let bsE : AuthM5B2TraceState S := { bs with tr := { bs.tr with respRecs := respRecs' }, recvCount := bs.recvCount + 1 }
      AuthM5B2RunInv S b P remT remRR remS remR' bsE ∧
      AuthHybridTraceSub bs.tr.mst.hyb bsE.tr.mst.hyb ∧
      bs.nonB2RootKeys.Sublist bsE.nonB2RootKeys ∧
      bs.b2SrcRecs.Sublist bsE.b2SrcRecs ∧
      bs.b2SrcHitLatched.Sublist bsE.b2SrcHitLatched ∧
      (isAuthG3Abort P bs.tr.mst.hyb = true → isAuthG3Abort P bsE.tr.mst.hyb = true) ∧
      (badAuthM5Dh1StrongLatched P b.q_total bs.tr = true →
        badAuthM5Dh1StrongLatched P b.q_total bsE.tr = true) ∧
      (∀ srcSlot, badRootHitB2FromSrc srcSlot bs = true → badRootHitB2FromSrc srcSlot bsE = true) := by
    intro k j msg remR' hR respRecs' bsE; subst hR
    have hRespSubE : bs.tr.respRecs.Sublist respRecs' := by
      show bs.tr.respRecs.Sublist (if (msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32) = true then
        { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk } :: bs.tr.respRecs else bs.tr.respRecs)
      cases hC : (msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32)
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact List.Sublist.refl _
      · simp only [↓reduceIte]; exact List.sublist_cons_self _ _
    have hRespLenE : respRecs'.length + remR' ≤ S.N_recv_tot := by
      show (if (msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32) = true then
        { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk } :: bs.tr.respRecs else bs.tr.respRecs).length + remR' ≤ S.N_recv_tot
      cases hC : (msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32)
      · simp only [Bool.false_eq_true, ↓reduceIte]; have := hInv.respRecsLen; omega
      · simp only [↓reduceIte, List.length_cons]; have := hInv.respRecsLen; omega
    have hMonoDhE : badAuthM5Dh1StrongLatched P b.q_total bs.tr = true →
        badAuthM5Dh1StrongLatched P b.q_total bsE.tr = true :=
      badAuthM5Dh1StrongLatched_mono_nonCorrupt P hP b.q_total hInv.validKS hInv.validKS
        (AuthBaseTraceSub.refl _) (by dsimp only [bsE]; have := hInv.advKeyLen; omega)
        (by dsimp only [bsE]; have := hInv.advRoLen; omega)
        (by dsimp only [bsE]; have : S.N_send_tot ≤ S.N_dh := by unfold Setup.N_dh; omega
            have := hInv.sendRecsLen; omega)
        (by dsimp only [bsE]; have : S.N_recv_tot ≤ S.N_sess_tot := by unfold Setup.N_sess_tot; omega
            omega)
        (List.Sublist.refl _) (List.Sublist.refl _) hRespSubE (List.Sublist.refl _)
        hInv.sendRecsSenders (List.Sublist.refl _)
    exact ⟨{ hInv with
              advRoLen := by dsimp only [bsE]; have := hInv.advRoLen; omega
              advKeyLen := by dsimp only [bsE]; have := hInv.advKeyLen; omega
              respRecsLen := hRespLenE
              recvCountLe := by dsimp only [bsE]; have := hInv.recvCountLe; omega
              nonB2Len := by dsimp only [bsE]; have := hInv.nonB2Len; omega
              validB2Srcs := fun sr hsr => validB2SrcRec_of_traceSub P (bs1 := bs) (bs2 := bsE)
                (AuthHybridTraceSub.refl _) hRespSubE (Nat.le_succ _) (hInv.validB2Srcs sr hsr)
              b2LatchedLt := fun s hs => Nat.lt_succ_of_lt (hInv.b2LatchedLt s hs)
              roOrigin := roOrigin_of_same_roCache P hInv.roOrigin (AuthHybridTraceSub.refl _) rfl
                (List.Sublist.refl _) (List.Sublist.refl _) hRespSubE (List.Sublist.refl _)
                (fun _ p hm hc => ⟨p, hm, rfl, hc⟩)
              hitSound := fun hNE => by
                rcases hInv.hitSound hNE with hAb | hDh | hHit
                · exact Or.inl hAb
                · exact Or.inr (Or.inl (hMonoDhE hDh))
                · exact Or.inr (Or.inr hHit) },
      AuthHybridTraceSub.refl _, List.Sublist.refl _, List.Sublist.refl _,
      List.Sublist.refl _, id, hMonoDhE, fun _ => id⟩
  have hRecvPack : ∀ {bs' : AuthM5B2TraceState S} {remR' : ℕ}
      (hI' : AuthM5B2RunInv S b P remT remRR remS remR' bs')
      (hSub : AuthHybridTraceSub bs.tr.mst.hyb bs'.tr.mst.hyb)
      (hPEq : bs.tr.mst.hyb.base.principals = bs'.tr.mst.hyb.base.principals)
      (hRoEq : bs'.tr.advRoLog = bs.tr.advRoLog) (hSEq : bs'.tr.sendRecs = bs.tr.sendRecs)
      (hRSub : bs.tr.respRecs.Sublist bs'.tr.respRecs) (hLEq : bs'.tr.latchedDh1 = bs.tr.latchedDh1)
      (hNBSub : bs.nonB2RootKeys.Sublist bs'.nonB2RootKeys) (hSrcSub : bs.b2SrcRecs.Sublist bs'.b2SrcRecs)
      (hLatEq : bs'.b2SrcHitLatched = bs.b2SrcHitLatched),
      AuthM5B2RunInv S b P remT remRR remS remR' bs' ∧
      AuthHybridTraceSub bs.tr.mst.hyb bs'.tr.mst.hyb ∧
      bs.nonB2RootKeys.Sublist bs'.nonB2RootKeys ∧
      bs.b2SrcRecs.Sublist bs'.b2SrcRecs ∧
      bs.b2SrcHitLatched.Sublist bs'.b2SrcHitLatched ∧
      (isAuthG3Abort P bs.tr.mst.hyb = true → isAuthG3Abort P bs'.tr.mst.hyb = true) ∧
      (badAuthM5Dh1StrongLatched P b.q_total bs.tr = true →
        badAuthM5Dh1StrongLatched P b.q_total bs'.tr = true) ∧
      (∀ srcSlot, badRootHitB2FromSrc srcSlot bs = true → badRootHitB2FromSrc srcSlot bs' = true) := by
    intro bs' remR' hI' hSub hPEq hRoEq hSEq hRSub hLEq hNBSub hSrcSub hLatEq
    exact ⟨hI', hSub, hNBSub, hSrcSub, by rw [hLatEq],
      isAuthG3Abort_mono_of_extends P (authHybridExtends_of_traceSub P hSub),
      badAuthM5Dh1StrongLatched_mono_nonCorrupt P hP b.q_total hInv.validKS hI'.validKS hSub.base_sub
        (by have := hI'.advKeyLen; omega) (by have := hI'.advRoLen; omega)
        (by have : S.N_send_tot ≤ S.N_dh := by unfold Setup.N_dh; omega
            have := hI'.sendRecsLen; omega)
        (by have : S.N_recv_tot ≤ S.N_sess_tot := by unfold Setup.N_sess_tot; omega
            have := hI'.respRecsLen; omega)
        (by rw [hRoEq]) (by rw [hSEq]) hRSub (by rw [hLEq]) hInv.sendRecsSenders (by rw [hPEq]),
      fun slot => badRootHitB2FromSrc_mono_nonCorrupt slot hPEq.symm hNBSub hSrcSub (by rw [hLatEq])⟩
  cases q with
  | sendOPK u i bundle m0 m1 =>
    have hSP := hSendPos trivial
    obtain ⟨remS', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remS ≠ 0)
    have hF1 : ¬isAuthRoRootQuery (S := S) (.inr (.sendOPK u i bundle m0 m1)) := id
    have hT2 : isAuthSendQuery (S := S) (.inr (.sendOPK u i bundle m0 m1)) := trivial
    have hF3 : ¬isAuthRecvQuery (S := S) (.inr (.sendOPK u i bundle m0 m1)) := id
    simp only [hF1, hT2, hF3, ↓reduceIte, Nat.sub_zero, Nat.succ_sub_one]
    unfold authM5B2StepCore at hx; dsimp only at hx
    by_cases hOpt : bundle.opkB?.isNone = true
    · simp only [hOpt, ↓reduceIte, mem_support_pure_iff] at hx; rw [hx]; dsimp only
      exact ⟨{ hInv with advRoLen := by have := hInv.advRoLen; omega
                         advKeyLen := by have := hInv.advKeyLen; omega
                         sendRecsLen := by have := hInv.sendRecsLen; omega
                         nonB2Len := by have := hInv.nonB2Len; omega },
             AuthHybridTraceSub.refl _, List.Sublist.refl _, List.Sublist.refl _,
             List.Sublist.refl _, id, id, fun _ => id⟩
    · simp only [hOpt, Bool.false_eq_true, ↓reduceIte] at hx
      exact hSendPack (.sendOPK u i) u bundle m0 m1 remS' rfl (Or.inl ⟨i, rfl⟩) hx
  | sendNoOPK u i bundle m0 m1 =>
    have hSP := hSendPos trivial
    obtain ⟨remS', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remS ≠ 0)
    have hF1 : ¬isAuthRoRootQuery (S := S) (.inr (.sendNoOPK u i bundle m0 m1)) := id
    have hT2 : isAuthSendQuery (S := S) (.inr (.sendNoOPK u i bundle m0 m1)) := trivial
    have hF3 : ¬isAuthRecvQuery (S := S) (.inr (.sendNoOPK u i bundle m0 m1)) := id
    simp only [hF1, hT2, hF3, ↓reduceIte, Nat.sub_zero, Nat.succ_sub_one]
    unfold authM5B2StepCore at hx; dsimp only at hx
    by_cases hOpt : bundle.opkB?.isSome = true
    · simp only [hOpt, ↓reduceIte, mem_support_pure_iff] at hx; rw [hx]; dsimp only
      exact ⟨{ hInv with advRoLen := by have := hInv.advRoLen; omega
                         advKeyLen := by have := hInv.advKeyLen; omega
                         sendRecsLen := by have := hInv.sendRecsLen; omega
                         nonB2Len := by have := hInv.nonB2Len; omega },
             AuthHybridTraceSub.refl _, List.Sublist.refl _, List.Sublist.refl _,
             List.Sublist.refl _, id, id, fun _ => id⟩
    · simp only [hOpt, Bool.false_eq_true, ↓reduceIte] at hx
      exact hSendPack (.sendNoOPK u i) u bundle m0 m1 remS' rfl (Or.inr ⟨i, rfl⟩) hx
  | recvOPK k j o msg =>
    have hRP := hRecvPos trivial
    obtain ⟨remR', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remR ≠ 0)
    have hF1 : ¬isAuthRoRootQuery (S := S) (.inr (.recvOPK k j o msg)) := id
    have hF2 : ¬isAuthSendQuery (S := S) (.inr (.recvOPK k j o msg)) := id
    have hT3 : isAuthRecvQuery (S := S) (.inr (.recvOPK k j o msg)) := trivial
    simp only [hF1, hF2, hT3, ↓reduceIte, Nat.sub_zero, Nat.succ_sub_one]
    have hEarly := hRecvEarly k j msg remR' rfl
    unfold authM5B2StepCore at hx; dsimp only at hx
    by_cases h1 : (!(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
        msg.hdr.opkId? == some (UInt32.ofNat o.val) && msg.hdr.ikAPk.length == 32 &&
        msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)) = true
    · simp only [h1, ↓reduceIte, mem_support_pure_iff] at hx; rw [hx]; exact hEarly
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hx
    have hHdrOk : (msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
        msg.hdr.opkId? == some (UInt32.ofNat o.val) && msg.hdr.ikAPk.length == 32 &&
        msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32) = true := by
      cases hC : (msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
        msg.hdr.opkId? == some (UInt32.ofNat o.val) && msg.hdr.ikAPk.length == 32 &&
        msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32) <;> simp_all
    simp only [Bool.and_eq_true, beq_iff_eq] at hHdrOk
    rcases hHdrOk with ⟨⟨⟨⟨⟨_, _⟩, _⟩, hIkLen⟩, hEkLen⟩, _⟩
    by_cases h2 : bs.tr.mst.hyb.base.usedRecvOPK.contains (k.val, j.val, o.val) = true
    · simp only [h2, ↓reduceIte, mem_support_pure_iff] at hx; rw [hx]; exact hEarly
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at hx
    by_cases h3 : (!koskSenderOk P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.advKeys msg.hdr.ikAPk) = true
    · simp only [h3, ↓reduceIte, mem_support_pure_iff] at hx; rw [hx]; exact hEarly
    simp only [h3, Bool.false_eq_true, ↓reduceIte] at hx
    have hKosk : koskSenderOk P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.advKeys msg.hdr.ikAPk = true := by
      cases hC : koskSenderOk P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.advKeys msg.hdr.ikAPk
      · exfalso; exact h3 (by rw [hC]; rfl)
      · rfl
    cases hFK : bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
    | none => rw [hFK, mem_support_pure_iff] at hx; rw [hx]; exact hEarly
    | some pk =>
      rw [hFK] at hx
      cases hFB : bs.tr.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => rw [hFB, mem_support_pure_iff] at hx; rw [hx]; exact hEarly
      | some pb =>
        rw [hFB] at hx
        cases hFO : bs.tr.mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
        | none => rw [hFO, mem_support_pure_iff] at hx; rw [hx]; exact hEarly
        | some po =>
          rw [hFO] at hx; dsimp only at hx
          by_cases h4 : po.2.consumed = true
          · simp only [h4, ↓reduceIte, mem_support_pure_iff] at hx; rw [hx]; exact hEarly
          simp only [h4, Bool.false_eq_true, ↓reduceIte] at hx
          by_cases h5 : (!(checkAndMarkKyberBaseKeySeen bs.tr.mst.hyb.base.seenKyberBaseKeys k.val
              msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
              !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk) = true
          · simp only [h5, ↓reduceIte, mem_support_pure_iff] at hx; rw [hx]; exact hEarly
          simp only [h5, Bool.false_eq_true, ↓reduceIte] at hx
          have hCanonEk : P.isCanonical msg.hdr.ekAPk = true := by
            cases hC : P.isCanonical msg.hdr.ekAPk; exfalso; exact h5 (by simp [hC]); rfl
          cases hDec : P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
          | none => rw [hDec, mem_support_pure_iff] at hx; rw [hx]; exact hEarly
          | some ss =>
            rw [hDec] at hx; dsimp only at hx; rw [MonadAttach.mem_support_bind] at hx
            rcases hx with ⟨schedRes, hSup, hPure⟩; rw [mem_support_pure_iff] at hPure; subst hPure
            rcases pk with ⟨kIdx, kEntry⟩; rcases pb with ⟨bIdx, bEntry⟩; rcases po with ⟨oIdx, oEntry⟩
            have hkEq : kIdx = k.val := beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == k.val) hFK)
            have hbEq : bIdx = (k.val, j.val) := beq_iff_eq.mp (List.find?_some (p := fun (x : (Nat × Nat) × SpkBundleEntry) => x.1 == (k.val, j.val)) hFB)
            have hoEq : oIdx = (k.val, j.val, o.val) := beq_iff_eq.mp (List.find?_some (p := fun (x : (Nat × Nat × Nat) × OpkEntry) => x.1 == (k.val, j.val, o.val)) hFO)
            subst hkEq; subst hbEq; subst hoEq
            set rKem : _root_.SignalPqxdh.Security.RecvKemRecord :=
              { k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk, pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss }
            have hValidResp : ValidAuthRespHandshake S P
                { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs }
                k j kEntry bEntry (some oEntry.opkPk) (some (P.x25519 oEntry.opkSk msg.hdr.ekAPk)) ss rKem msg.hdr :=
              ⟨List.mem_of_find?_eq_some hFK, List.mem_of_find?_eq_some hFB, hIkLen, hEkLen, hCanonEk, hDec,
               List.mem_cons_self .., rfl, rfl, rfl, rfl, Or.inr ⟨o.val, oEntry, List.mem_of_find?_eq_some hFO, rfl, rfl⟩⟩
            have hFinSub : ∀ res,
                let fin := (finishAuthM5RecvOPK false P k j o kEntry bEntry oEntry
                  (checkAndMarkKyberBaseKeySeen bs.tr.mst.hyb.base.seenKyberBaseKeys k.val
                    msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).2 msg
                  { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs } res).2
                AuthHybridTraceSub { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs } fin.hyb ∧
                fin.hyb.base.principals = bs.tr.mst.hyb.base.principals ∧
                fin.hyb.base.spkBundles = bs.tr.mst.hyb.base.spkBundles ∧
                fin.hyb.base.advKeys = bs.tr.mst.hyb.base.advKeys ∧
                fin.hyb.base.sessions = bs.tr.mst.hyb.base.sessions ∧
                fin.hyb.base.usedSendSessions = bs.tr.mst.hyb.base.usedSendSessions ∧
                fin.hyb.base.roCache = res.2.1 ∧ fin.hyb.idealSessions = bs.tr.mst.hyb.idealSessions ∧
                ValidAuthKeyStoresFull S P fin.hyb.base := by
              rintro ⟨res?, roC, rootRoC, idealC, mkC⟩; unfold finishAuthM5RecvOPK; dsimp only
              cases res? with
              | none => exact ⟨authHybridTraceSub_of_roCaches _ roC rootRoC, rfl, rfl, rfl, rfl, rfl, rfl, rfl, validAuthKeyStoresFull_of_fields_eq hInv.validKS⟩
              | some _ =>
                have hOpkMap : (bs.tr.mst.hyb.base.opkEntries.map (fun (idx, e) =>
                    if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))).map
                    (fun (idx, o0) => (idx, o0.opkSk, o0.opkPk)) =
                    bs.tr.mst.hyb.base.opkEntries.map (fun (idx, o0) => (idx, o0.opkSk, o0.opkPk)) := by
                  rw [List.map_map]; congr 1; funext ⟨idx, e⟩; dsimp only [Function.comp]
                  cases (idx == (k.val, j.val, o.val)) <;> simp only [Bool.false_eq_true, ↓reduceIte]
                have hKS' : ValidAuthKeyStoresFull S P
                    { bs.tr.mst.hyb.base with
                      opkEntries := bs.tr.mst.hyb.base.opkEntries.map (fun (idx, e) =>
                        if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
                      usedRecvOPK := (k.val, j.val, o.val) :: bs.tr.mst.hyb.base.usedRecvOPK
                      seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen bs.tr.mst.hyb.base.seenKyberBaseKeys
                        k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).2
                      roCache := roC, rootRoCache := rootRoC } := by
                  rcases hInv.validKS with ⟨hKS, hVSI, hUsed⟩
                  refine ⟨⟨hKS.1, hKS.2.1, ?_, hKS.2.2.2.1, hKS.2.2.2.2.1, ?_, hKS.2.2.2.2.2.2⟩, hVSI, hUsed⟩
                  · constructor
                    · intro e he; rcases List.mem_map.mp he with ⟨⟨idx, oe⟩, hM, hE⟩
                      have := hKS.2.2.1.1 (idx, oe) hM; dsimp only at hE
                      by_cases hC : (idx == (k.val, j.val, o.val)) = true <;> (simp only [hC, Bool.false_eq_true, ↓reduceIte] at hE; rw [← hE]; exact this)
                    · have hM : (bs.tr.mst.hyb.base.opkEntries.map (fun (idx, e) =>
                          if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))).map (fun e => ecOpkSlotIdx S e.1) =
                          bs.tr.mst.hyb.base.opkEntries.map (fun e => ecOpkSlotIdx S e.1) := by
                        rw [List.map_map]; congr 1; funext ⟨idx, e⟩; dsimp only [Function.comp]
                        cases (idx == (k.val, j.val, o.val)) <;> simp only [Bool.false_eq_true, ↓reduceIte]
                      rw [hM]; exact hKS.2.2.1.2
                  · intro e he; rcases List.mem_map.mp he with ⟨⟨idx, oe⟩, hM, hE⟩
                    have := hKS.2.2.2.2.2.1 (idx, oe) hM; dsimp only at hE
                    by_cases hC : (idx == (k.val, j.val, o.val)) = true <;> (simp only [hC, Bool.false_eq_true, ↓reduceIte] at hE; rw [← hE]; exact this)
                have hSub0 : ∀ hasW sentO recO, AuthHybridTraceSub
                    { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs }
                    { bs.tr.mst.hyb with
                      base := { bs.tr.mst.hyb.base with
                        hasWonAuth := hasW,
                        opkEntries := bs.tr.mst.hyb.base.opkEntries.map (fun (idx, e) =>
                          if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e)),
                        usedRecvOPK := (k.val, j.val, o.val) :: bs.tr.mst.hyb.base.usedRecvOPK,
                        seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen bs.tr.mst.hyb.base.seenKyberBaseKeys
                          k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).2,
                        sentOPKEvents := sentO, recvdOPKEvents := recO, roCache := roC, rootRoCache := rootRoC },
                      recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs } := fun _ _ _ =>
                  ⟨⟨List.Sublist.refl _, List.Sublist.refl _, by rw [hOpkMap], List.Sublist.refl _, List.Sublist.refl _⟩,
                   List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩
                cases findHonestPrincipal P bs.tr.mst.hyb.base.principals msg.hdr.ikAPk with
                | none => exact ⟨hSub0 _ _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hKS'⟩
                | some sp => dsimp only; cases (!sp.2.corrupted) <;>
                    exact ⟨hSub0 _ _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, validAuthKeyStoresFull_of_fields_eq hKS'⟩
            have hRecCond : (msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32) = true := by rw [hIkLen, hEkLen]; rfl
            simp only [hRecCond, ↓reduceIte]
            rcases authM5B2RecvSched_preserves_inv b P hP lazyB2 targetSrc sampRk remT remRR remS
              remR' bs { hInv with advRoLen := (by have := hInv.advRoLen; omega), advKeyLen := (by have := hInv.advKeyLen; omega) }
              k j kEntry bEntry (some oEntry.opkPk) (some (P.x25519 oEntry.opkSk msg.hdr.ekAPk)) ss msg rKem
              hKosk hValidResp hIkLen _ hFinSub hSup with
              ⟨hI', hSub, hPEq, hRoEq, hSEq, hRSub, hLEq, _, hNBSub, hSrcSub, hLatEq⟩
            exact hRecvPack hI' hSub hPEq hRoEq hSEq hRSub hLEq hNBSub hSrcSub hLatEq
  | recvNoOPK k j l msg =>
    have hRP := hRecvPos trivial
    obtain ⟨remR', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remR ≠ 0)
    have hF1 : ¬isAuthRoRootQuery (S := S) (.inr (.recvNoOPK k j l msg)) := id
    have hF2 : ¬isAuthSendQuery (S := S) (.inr (.recvNoOPK k j l msg)) := id
    have hT3 : isAuthRecvQuery (S := S) (.inr (.recvNoOPK k j l msg)) := trivial
    simp only [hF1, hF2, hT3, ↓reduceIte, Nat.sub_zero, Nat.succ_sub_one]
    have hEarly := hRecvEarly k j msg remR' rfl
    unfold authM5B2StepCore at hx; dsimp only at hx
    by_cases h1 : (!(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
        msg.hdr.opkId? == none && msg.hdr.ikAPk.length == 32 &&
        msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)) = true
    · simp only [h1, ↓reduceIte, mem_support_pure_iff] at hx; rw [hx]; exact hEarly
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hx
    have hHdrOk : (msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
        msg.hdr.opkId? == none && msg.hdr.ikAPk.length == 32 &&
        msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32) = true := by
      cases hC : (msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
        msg.hdr.opkId? == none && msg.hdr.ikAPk.length == 32 &&
        msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)
      · exfalso; exact h1 (by rw [hC]; rfl)
      · rfl
    simp only [Bool.and_eq_true, beq_iff_eq] at hHdrOk
    rcases hHdrOk with ⟨⟨⟨⟨⟨_, _⟩, _⟩, hIkLen⟩, hEkLen⟩, _⟩
    by_cases h2 : bs.tr.mst.hyb.base.usedRecvNoOPK.contains (k.val, j.val, l.val) = true
    · simp only [h2, ↓reduceIte, mem_support_pure_iff] at hx; rw [hx]; exact hEarly
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at hx
    by_cases h3 : (!koskSenderOk P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.advKeys msg.hdr.ikAPk) = true
    · simp only [h3, ↓reduceIte, mem_support_pure_iff] at hx; rw [hx]; exact hEarly
    simp only [h3, Bool.false_eq_true, ↓reduceIte] at hx
    have hKosk : koskSenderOk P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.advKeys msg.hdr.ikAPk = true := by
      cases hC : koskSenderOk P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.advKeys msg.hdr.ikAPk
      · exfalso; exact h3 (by rw [hC]; rfl)
      · rfl
    cases hFK : bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
    | none => rw [hFK, mem_support_pure_iff] at hx; rw [hx]; exact hEarly
    | some pk =>
      rw [hFK] at hx
      cases hFB : bs.tr.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => rw [hFB, mem_support_pure_iff] at hx; rw [hx]; exact hEarly
      | some pb =>
        rw [hFB] at hx; dsimp only at hx
        by_cases h5 : (!(checkAndMarkKyberBaseKeySeen bs.tr.mst.hyb.base.seenKyberBaseKeys k.val
            msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
            !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk) = true
        · simp only [h5, ↓reduceIte, mem_support_pure_iff] at hx; rw [hx]; exact hEarly
        simp only [h5, Bool.false_eq_true, ↓reduceIte] at hx
        have hCanonEk : P.isCanonical msg.hdr.ekAPk = true := by
          cases hC : P.isCanonical msg.hdr.ekAPk; exfalso; exact h5 (by simp [hC]); rfl
        cases hDec : P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
        | none => rw [hDec, mem_support_pure_iff] at hx; rw [hx]; exact hEarly
        | some ss =>
          rw [hDec] at hx; dsimp only at hx; rw [MonadAttach.mem_support_bind] at hx
          rcases hx with ⟨schedRes, hSup, hPure⟩; rw [mem_support_pure_iff] at hPure; subst hPure
          rcases pk with ⟨kIdx, kEntry⟩; rcases pb with ⟨bIdx, bEntry⟩
          have hkEq : kIdx = k.val := beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == k.val) hFK)
          have hbEq : bIdx = (k.val, j.val) := beq_iff_eq.mp (List.find?_some (p := fun (x : (Nat × Nat) × SpkBundleEntry) => x.1 == (k.val, j.val)) hFB)
          subst hkEq; subst hbEq
          set rKem : _root_.SignalPqxdh.Security.RecvKemRecord :=
            { k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk, pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss }
          have hValidResp : ValidAuthRespHandshake S P
              { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs }
              k j kEntry bEntry none none ss rKem msg.hdr :=
            ⟨List.mem_of_find?_eq_some hFK, List.mem_of_find?_eq_some hFB, hIkLen, hEkLen, hCanonEk, hDec,
             List.mem_cons_self .., rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
          have hFinSub : ∀ res,
              let fin := (finishAuthM5RecvNoOPK false P k j l kEntry bEntry
                (checkAndMarkKyberBaseKeySeen bs.tr.mst.hyb.base.seenKyberBaseKeys k.val
                  msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).2 msg
                { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs } res).2
              AuthHybridTraceSub { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs } fin.hyb ∧
              fin.hyb.base.principals = bs.tr.mst.hyb.base.principals ∧
              fin.hyb.base.spkBundles = bs.tr.mst.hyb.base.spkBundles ∧
              fin.hyb.base.advKeys = bs.tr.mst.hyb.base.advKeys ∧
              fin.hyb.base.sessions = bs.tr.mst.hyb.base.sessions ∧
              fin.hyb.base.usedSendSessions = bs.tr.mst.hyb.base.usedSendSessions ∧
              fin.hyb.base.roCache = res.2.1 ∧ fin.hyb.idealSessions = bs.tr.mst.hyb.idealSessions ∧
              ValidAuthKeyStoresFull S P fin.hyb.base := by
            rintro ⟨res?, roC, rootRoC, idealC, mkC⟩; unfold finishAuthM5RecvNoOPK; dsimp only
            have hSubSame : ∀ hasW usedN seenK sentN recN, AuthHybridTraceSub
                { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs }
                { bs.tr.mst.hyb with
                  base := { bs.tr.mst.hyb.base with
                    hasWonAuth := hasW, usedRecvNoOPK := usedN,
                    seenKyberBaseKeys := seenK, sentNoOPKEvents := sentN, recvdNoOPKEvents := recN,
                    roCache := roC, rootRoCache := rootRoC },
                  recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs } := fun _ _ _ _ _ =>
              ⟨⟨List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩,
               List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩
            cases res? with
            | none => exact ⟨hSubSame _ _ _ _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, validAuthKeyStoresFull_of_fields_eq hInv.validKS⟩
            | some _ =>
              cases findHonestPrincipal P bs.tr.mst.hyb.base.principals msg.hdr.ikAPk with
              | none => exact ⟨hSubSame _ _ _ _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, validAuthKeyStoresFull_of_fields_eq hInv.validKS⟩
              | some sp => dsimp only; cases (!sp.2.corrupted) <;>
                  exact ⟨hSubSame _ _ _ _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, validAuthKeyStoresFull_of_fields_eq hInv.validKS⟩
          have hRecCond : (msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32) = true := by rw [hIkLen, hEkLen]; rfl
          simp only [hRecCond, ↓reduceIte]
          rcases authM5B2RecvSched_preserves_inv b P hP lazyB2 targetSrc sampRk remT remRR remS
            remR' bs { hInv with advRoLen := (by have := hInv.advRoLen; omega), advKeyLen := (by have := hInv.advKeyLen; omega) }
            k j kEntry bEntry none none ss msg rKem hKosk hValidResp hIkLen _ hFinSub hSup with
            ⟨hI', hSub, hPEq, hRoEq, hSEq, hRSub, hLEq, _, hNBSub, hSrcSub, hLatEq⟩
          exact hRecvPack hI' hSub hPEq hRoEq hSEq hRSub hLEq hNBSub hSrcSub hLatEq
  | roRootQuery rk dh =>
    have hRRP := hRoRootPos trivial
    obtain ⟨remRR', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remRR ≠ 0)
    have hT1 : isAuthRoRootQuery (S := S) (.inr (.roRootQuery rk dh)) := trivial
    have hF2 : ¬isAuthSendQuery (S := S) (.inr (.roRootQuery rk dh)) := id
    have hF3 : ¬isAuthRecvQuery (S := S) (.inr (.roRootQuery rk dh)) := id
    simp only [hT1, hF2, hF3, ↓reduceIte, Nat.sub_zero, Nat.succ_sub_one]
    unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG at hx
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
      StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set,
      StateT.run_pure, pure_bind, bind_assoc, MonadAttach.mem_support_bind, mem_support_pure_iff] at hx
    rcases hx with ⟨⟨_, rrc'⟩, _, hEq⟩; rw [hEq]; dsimp only
    have hSub : AuthHybridTraceSub bs.tr.mst.hyb { bs.tr.mst.hyb with base := { bs.tr.mst.hyb.base with rootRoCache := rrc' } } :=
      authHybridTraceSub_of_roCaches _ _ rrc'
    have hNBSub : bs.nonB2RootKeys.Sublist (rk :: bs.nonB2RootKeys) := List.sublist_cons_self _ _
    exact authM5B2RunInv_lift_simple b P hP remT (remRR' + 1) remS remR remRR' hInv
      (validAuthKeyStoresFull_of_fields_eq hInv.validKS) hSub rfl
      (by dsimp only; have := hInv.advRoLen; omega) (by dsimp only; have := hInv.advKeyLen; omega) rfl rfl rfl hNBSub
      (by dsimp only; have := hInv.nonB2Len; simp only [List.length_cons]; omega)
      rfl rfl (List.Sublist.refl _) hInv.b2LatchedLt
      (roOrigin_of_same_roCache P hInv.roOrigin hSub rfl (List.Sublist.refl _) (List.Sublist.refl _)
        (List.Sublist.refl _) (List.Sublist.refl _) (fun _ p hm hc => ⟨p, hm, rfl, hc⟩))
      id (fun slot => badRootHitB2FromSrc_mono_nonCorrupt (bs1 := bs) slot rfl hNBSub (List.Sublist.refl _) (List.Sublist.refl _))
  | roQuery secrets =>
    have hF1 : ¬isAuthRoRootQuery (S := S) (.inr (.roQuery secrets)) := id
    have hF2 : ¬isAuthSendQuery (S := S) (.inr (.roQuery secrets)) := id
    have hF3 : ¬isAuthRecvQuery (S := S) (.inr (.roQuery secrets)) := id
    simp only [hF1, hF2, hF3, ↓reduceIte, Nat.sub_zero]
    unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG at hx
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
      StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set,
      StateT.run_pure, pure_bind, bind_assoc, MonadAttach.mem_support_bind, mem_support_pure_iff] at hx
    rcases hx with ⟨⟨dk, roC'⟩, hHkdf, rfl⟩
    have hKS' : ValidAuthKeyStoresFull S P { bs.tr.mst.hyb.base with roCache := roC' } :=
      validAuthKeyStoresFull_of_fields_eq hInv.validKS
    have hSub : AuthHybridTraceSub bs.tr.mst.hyb { bs.tr.mst.hyb with base := { bs.tr.mst.hyb.base with roCache := roC' } } :=
      authHybridTraceSub_of_roCaches _ roC' _
    let bs' : AuthM5B2TraceState S :=
      { bs with tr := { bs.tr with
          mst := { bs.tr.mst with hyb := { bs.tr.mst.hyb with base := { bs.tr.mst.hyb.base with roCache := roC' } } },
          advRoLog := secrets :: bs.tr.advRoLog } }
    have hRoOrigin' : AuthM5B2RoOriginInv S P bs' := by
      have hLift : ∀ sec dk0, bs.tr.mst.hyb.base.roCache.find? (fun (s, _) => s == sec) = some (sec, dk0) →
          sec ∈ (secrets :: bs.tr.advRoLog) ∨ AuthM5SendRoOrigin S P bs' sec ∨ AuthM5NonB2RespOrigin S P bs' sec ∨
          (∃ sr ∈ bs.b2SrcRecs, sr.secrets = sec ∧ sr.rkStar = dk0.rootKey) := by
        intro sec dk0 hF
        rcases hInv.roOrigin sec dk0 hF with h1 | h2 | h3 | h4
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr (Or.inl (authM5SendRoOrigin_of_traceSub P hSub (List.Sublist.refl _) h2))
        · exact Or.inr (Or.inr (Or.inl (authM5NonB2RespOrigin_of_traceSub P hSub (List.Sublist.refl _) (fun _ p hm hc => ⟨p, hm, rfl, hc⟩) h3)))
        · exact Or.inr (Or.inr (Or.inr h4))
      intro sec dk0 hF; dsimp only at hF
      unfold evalHkdfOrRo at hHkdf; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hHkdf
      cases hOld : bs.tr.mst.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) with
      | some p0 => rw [hOld, mem_support_pure_iff] at hHkdf; injection hHkdf with _ hC; subst hC; exact hLift sec dk0 hF
      | none =>
        rw [hOld, MonadAttach.mem_support_bind] at hHkdf
        rcases hHkdf with ⟨dkN, _, hEq⟩; rw [mem_support_pure_iff] at hEq; injection hEq with _ hC; subst hC
        rw [List.find?_cons] at hF; dsimp only at hF
        cases hBeq : (secrets == sec)
        · rw [hBeq] at hF; exact hLift sec dk0 hF
        · have hSE : secrets = sec := beq_iff_eq.mp hBeq; subst hSE; exact Or.inl (List.mem_cons_self ..)
    exact authM5B2RunInv_lift_simple b P hP remT remRR remS remR remRR hInv hKS' hSub rfl
      (by dsimp only; have := hInv.advRoLen; simp only [List.length_cons]; omega)
      (by dsimp only; have := hInv.advKeyLen; omega) rfl rfl rfl (List.Sublist.refl _) hInv.nonB2Len
      rfl rfl (List.Sublist.refl _) hInv.b2LatchedLt hRoOrigin'
      (badAuthM5Dh1StrongLatched_mono_nonCorrupt P hP b.q_total hInv.validKS hKS' hSub.base_sub
        (by dsimp only; have := hInv.advKeyLen; omega)
        (by dsimp only; have := hInv.advRoLen; simp only [List.length_cons]; omega)
        (by dsimp only; have : S.N_send_tot ≤ S.N_dh := by unfold Setup.N_dh; omega
            have := hInv.sendRecsLen; omega)
        (by dsimp only; have : S.N_recv_tot ≤ S.N_sess_tot := by unfold Setup.N_sess_tot; omega
            have := hInv.respRecsLen; omega)
        (List.sublist_cons_self _ _) (List.Sublist.refl _) (List.Sublist.refl _) (List.Sublist.refl _)
        hInv.sendRecsSenders (List.Sublist.refl _))
      (fun _ => id)
  | corruptIK u =>
    have hF1 : ¬isAuthRoRootQuery (S := S) (.inr (.corruptIK u)) := id
    have hF2 : ¬isAuthSendQuery (S := S) (.inr (.corruptIK u)) := id
    have hF3 : ¬isAuthRecvQuery (S := S) (.inr (.corruptIK u)) := id
    unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG at hx
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      pure_bind, bind_assoc] at hx
    cases hFU : bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none =>
      rw [hFU, StateT.run_pure, pure_bind, mem_support_pure_iff] at hx; rw [hx]; dsimp only
      simp only [hF1, hF2, hF3, ↓reduceIte, Nat.sub_zero]
      exact authM5B2RunInv_lift_simple b P hP remT remRR remS remR remRR hInv hInv.validKS
        (AuthHybridTraceSub.refl _) rfl (by dsimp only; have := hInv.advRoLen; omega) (by dsimp only; have := hInv.advKeyLen; omega)
        rfl rfl rfl (List.Sublist.refl _) hInv.nonB2Len rfl rfl (List.Sublist.refl _) hInv.b2LatchedLt
        hInv.roOrigin
        (badAuthM5Dh1StrongLatched_mono_nonCorrupt P hP b.q_total hInv.validKS hInv.validKS
          (AuthBaseTraceSub.refl _) (by dsimp only; have := hInv.advKeyLen; omega) (by dsimp only; have := hInv.advRoLen; omega)
          (by dsimp only; have : S.N_send_tot ≤ S.N_dh := by unfold Setup.N_dh; omega
              have := hInv.sendRecsLen; omega)
          (by dsimp only; have : S.N_recv_tot ≤ S.N_sess_tot := by unfold Setup.N_sess_tot; omega
              have := hInv.respRecsLen; omega)
          (List.Sublist.refl _) (List.Sublist.refl _) (List.Sublist.refl _)
          (by unfold latchDh1M5ForPrincipal; exact List.sublist_append_right _ _)
          hInv.sendRecsSenders (List.Sublist.refl _))
        (fun _ => id)
    | some pu =>
      rcases pu with ⟨uIdx0, uEntry⟩
      have huKey0 : uIdx0 = u.val := beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == u.val) hFU)
      subst huKey0
      rw [hFU] at hx; dsimp only at hx
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, mem_support_pure_iff] at hx
      rw [hx]; dsimp only; simp only [hF1, hF2, hF3, ↓reduceIte, Nat.sub_zero]
      set principals' := bs.tr.mst.hyb.base.principals.map (fun (idx, e) =>
        if idx == u.val then (idx, { e with corrupted := true }) else (idx, e))
      have hPrinMap : principals'.map (fun (idx, e) => (idx, e.secIKA0, e.ikAPk)) =
          bs.tr.mst.hyb.base.principals.map (fun (idx, e) => (idx, e.secIKA0, e.ikAPk)) := by
        unfold principals'; rw [List.map_map]; congr 1; funext ⟨idx, e⟩; dsimp only [Function.comp]
        cases (idx == u.val) <;> simp only [Bool.false_eq_true, ↓reduceIte]
      have hSub : AuthHybridTraceSub bs.tr.mst.hyb
          { bs.tr.mst.hyb with base := { bs.tr.mst.hyb.base with principals := principals' } } :=
        ⟨⟨by rw [hPrinMap], List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩,
         List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩
      have hKS' : ValidAuthKeyStoresFull S P { bs.tr.mst.hyb.base with principals := principals' } := by
        rcases hInv.validKS with ⟨hKS, hVSI, hUsed⟩
        refine ⟨⟨?_, hKS.2.1, hKS.2.2.1, ?_, ?_, hKS.2.2.2.2.2.1, hKS.2.2.2.2.2.2⟩, hVSI, hUsed⟩
        · constructor
          · intro p hp; rcases List.mem_map.mp hp with ⟨⟨idx, e⟩, hm, heq⟩
            have := hKS.1.1 (idx, e) hm; dsimp only at heq
            by_cases hC : (idx == u.val) = true <;> (simp only [hC, Bool.false_eq_true, ↓reduceIte] at heq; rw [← heq]; exact this)
          · have hFst : principals'.map Prod.fst = bs.tr.mst.hyb.base.principals.map Prod.fst := by
              unfold principals'; rw [List.map_map]; congr 1; funext ⟨idx, e⟩; dsimp only [Function.comp]
              cases (idx == u.val) <;> simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hFst]; exact hKS.1.2
        · intro p hp; rcases List.mem_map.mp hp with ⟨⟨idx, e⟩, hm, heq⟩
          have := hKS.2.2.2.1 (idx, e) hm; dsimp only at heq
          by_cases hC : (idx == u.val) = true <;> (simp only [hC, Bool.false_eq_true, ↓reduceIte] at heq; rw [← heq]; exact this)
        · intro kb hkb; rcases hKS.2.2.2.2.1 kb hkb with ⟨h1, h2, ⟨kE, hkM⟩, h4⟩
          rcases hSub.base_sub.exists_prin hkM with ⟨kE', hkM', _, _⟩; exact ⟨h1, h2, ⟨kE', hkM'⟩, h4⟩
      exact authM5B2RunInv_lift_simple b P hP remT remRR remS remR remRR hInv hKS' hSub rfl
        (by dsimp only; have := hInv.advRoLen; omega) (by dsimp only; have := hInv.advKeyLen; omega) rfl rfl rfl
        (List.Sublist.refl _) hInv.nonB2Len rfl rfl
        (by split_ifs; exact List.sublist_append_right _ _; exact List.Sublist.refl _)
        (fun s hs => by
          dsimp only at hs; split_ifs at hs
          · rcases List.mem_append.mp hs with hL | hR
            · rcases List.mem_map.mp hL with ⟨sr, hsr, rfl⟩
              exact (hInv.validB2Srcs sr (List.mem_filter.mp hsr).1).1
            · exact hInv.b2LatchedLt s hR
          · exact hInv.b2LatchedLt s hs)
        (roOrigin_of_same_roCache P hInv.roOrigin hSub rfl (List.Sublist.refl _) (List.Sublist.refl _)
          (List.Sublist.refl _) (List.Sublist.refl _) (fun u0 p1 hm hc => by
            by_cases hE : u0 = u.val
            · subst hE; exact ⟨{ p1 with corrupted := true }, List.mem_map.mpr ⟨(u.val, p1), hm, by simp⟩, rfl, rfl⟩
            · exact ⟨p1, List.mem_map.mpr ⟨(u0, p1), hm, by simp [beq_eq_false_iff_ne.mpr hE]⟩, rfl, hc⟩))
        (badAuthM5Dh1StrongLatched_mono_corruptIK P hP b.q_total u.val uEntry hInv.validKS hKS'
          (by have := hInv.advKeyLen; omega) (by have := hInv.advRoLen; omega)
          (by have : S.N_send_tot ≤ S.N_dh := by unfold Setup.N_dh; omega
              have := hInv.sendRecsLen; omega)
          (by have : S.N_recv_tot ≤ S.N_sess_tot := by unfold Setup.N_sess_tot; omega
              have := hInv.respRecsLen; omega)
          hInv.sendRecsSenders hFU hSub.base_sub rfl rfl rfl rfl rfl rfl)
        (fun slot => badRootHitB2FromSrc_mono_corruptIK slot u.val uEntry hFU rfl rfl rfl rfl)
  | initPrin u =>
    have hF1 : ¬isAuthRoRootQuery (S := S) (.inr (.initPrin u)) := id
    have hF2 : ¬isAuthSendQuery (S := S) (.inr (.initPrin u)) := id
    have hF3 : ¬isAuthRecvQuery (S := S) (.inr (.initPrin u)) := id
    unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG at hx
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      pure_bind, bind_assoc] at hx
    by_cases h1 : (bs.tr.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val)) = true
    · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind, mem_support_pure_iff] at hx
      rw [hx]; exact hUnchanged hF1 hF2 hF3
    · have h1F : (bs.tr.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val)) = false := Bool.eq_false_iff.mpr h1
      simp only [h1F, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
        MonadAttach.mem_support_bind, mem_support_pure_iff] at hx
      rcases hx with ⟨secIKA0, hSk, hEq⟩; rw [hEq]; dsimp only
      simp only [hF1, hF2, hF3, ↓reduceIte, Nat.sub_zero]
      set entry : PrincipalEntry := {
        secIKA0 := secIKA0, ikAPk := P.x25519Base secIKA0,
        secIKAsign := secIKA0, ikSignPk := P.x25519Base secIKA0, corrupted := false }
      have hSub : AuthHybridTraceSub bs.tr.mst.hyb
          { bs.tr.mst.hyb with base := { bs.tr.mst.hyb.base with principals := (u.val, entry) :: bs.tr.mst.hyb.base.principals } } :=
        ⟨⟨List.sublist_cons_self _ _, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩,
         List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩
      have hKS' : ValidAuthKeyStoresFull S P
          { bs.tr.mst.hyb.base with principals := (u.val, entry) :: bs.tr.mst.hyb.base.principals } := by
        rcases hInv.validKS with ⟨hKS, hVSI, hUsed⟩
        refine ⟨⟨?_, hKS.2.1, hKS.2.2.1, ?_, ?_, hKS.2.2.2.2.2.1, hKS.2.2.2.2.2.2⟩, hVSI, hUsed⟩
        · constructor
          · intro p hp; rcases List.mem_cons.mp hp with rfl | hTl; exact u.isLt; exact hKS.1.1 p hTl
          · rw [List.map_cons, List.nodup_cons]
            refine ⟨fun hIn => ?_, hKS.1.2⟩
            rcases List.mem_map.mp hIn with ⟨p, hp, hEqP⟩
            have hA : bs.tr.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val) = true :=
              List.any_eq_true.mpr ⟨p, hp, beq_iff_eq.mpr hEqP⟩
            rw [h1F] at hA; cases hA
        · intro p hp; rcases List.mem_cons.mp hp with rfl | hTl
          exact ⟨length_of_mem_support_sampleScalar32 hSk, rfl⟩; exact hKS.2.2.2.1 p hTl
        · intro kb hkb; rcases hKS.2.2.2.2.1 kb hkb with ⟨h1', h2', ⟨kE, hkM⟩, h4'⟩
          exact ⟨h1', h2', ⟨kE, List.mem_cons_of_mem _ hkM⟩, h4'⟩
      exact authM5B2RunInv_lift_simple b P hP remT remRR remS remR remRR hInv hKS' hSub rfl
        (by dsimp only; have := hInv.advRoLen; omega) (by dsimp only; have := hInv.advKeyLen; omega) rfl rfl rfl
        (List.Sublist.refl _) hInv.nonB2Len rfl rfl (List.Sublist.refl _) hInv.b2LatchedLt
        (roOrigin_of_same_roCache P hInv.roOrigin hSub rfl (List.Sublist.refl _) (List.Sublist.refl _)
          (List.Sublist.refl _) (List.Sublist.refl _) (fun _ p hm hc => ⟨p, List.mem_cons_of_mem _ hm, rfl, hc⟩))
        (badAuthM5Dh1StrongLatched_mono_nonCorrupt P hP b.q_total hInv.validKS hKS' hSub.base_sub
          (by dsimp only; have := hInv.advKeyLen; omega) (by dsimp only; have := hInv.advRoLen; omega)
          (by dsimp only; have : S.N_send_tot ≤ S.N_dh := by unfold Setup.N_dh; omega
              have := hInv.sendRecsLen; omega)
          (by dsimp only; have : S.N_recv_tot ≤ S.N_sess_tot := by unfold Setup.N_sess_tot; omega
              have := hInv.respRecsLen; omega)
          (List.Sublist.refl _) (List.Sublist.refl _) (List.Sublist.refl _) (List.Sublist.refl _)
          hInv.sendRecsSenders (List.sublist_cons_self _ _))
        (fun slot => badRootHitB2FromSrc_mono_initPrin slot u.val entry h1F rfl rfl rfl rfl)
  | genSPK u j =>
    have hF1 : ¬isAuthRoRootQuery (S := S) (.inr (.genSPK u j)) := id
    have hF2 : ¬isAuthSendQuery (S := S) (.inr (.genSPK u j)) := id
    have hF3 : ¬isAuthRecvQuery (S := S) (.inr (.genSPK u j)) := id
    unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG at hx
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      pure_bind, bind_assoc] at hx
    by_cases h1 : (bs.tr.mst.hyb.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))) = true
    · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind, mem_support_pure_iff] at hx
      rw [hx]; exact hUnchanged hF1 hF2 hF3
    · have h1F : (bs.tr.mst.hyb.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))) = false := Bool.eq_false_iff.mpr h1
      simp only [h1F, Bool.false_eq_true, ↓reduceIte] at hx
      cases hFU : bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => rw [hFU, StateT.run_pure, pure_bind, mem_support_pure_iff] at hx; rw [hx]; exact hUnchanged hF1 hF2 hF3
      | some pu =>
        rcases pu with ⟨uIdx0, uEntry⟩
        have huKey0 : uIdx0 = u.val := beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == u.val) hFU)
        subst huKey0
        rw [hFU] at hx
        simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, pure_bind, bind_assoc, MonadAttach.mem_support_bind, mem_support_pure_iff] at hx
        rcases hx with ⟨spkSk, hSpk, rSpk, _, ⟨pqspkPk, pqspkSk⟩, hKem, rPq, _, hEq⟩
        rw [hEq]; dsimp only; simp only [hF1, hF2, hF3, ↓reduceIte, Nat.sub_zero]
        set bEntry : SpkBundleEntry := {
          spkSk := spkSk, spkPk := P.x25519Base spkSk,
          spkSig := P.sigSign uEntry.secIKAsign (encodeEC (P.x25519Base spkSk)) rSpk,
          pqspkSk := pqspkSk, pqspkPk := pqspkPk,
          pqspkSig := P.sigSign uEntry.secIKAsign (encodeKEM pqspkPk) rPq }
        have hSub : AuthHybridTraceSub bs.tr.mst.hyb
            { bs.tr.mst.hyb with base := { bs.tr.mst.hyb.base with spkBundles := ((u.val, j.val), bEntry) :: bs.tr.mst.hyb.base.spkBundles } } :=
          ⟨⟨List.Sublist.refl _, List.sublist_cons_self _ _, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩,
           List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩
        have hKS' : ValidAuthKeyStoresFull S P
            { bs.tr.mst.hyb.base with spkBundles := ((u.val, j.val), bEntry) :: bs.tr.mst.hyb.base.spkBundles } := by
          rcases hInv.validKS with ⟨hKS, hVSI, hUsed⟩
          refine ⟨⟨hKS.1, (validSpkBundles_cons S u j bEntry bs.tr.mst.hyb.base.spkBundles hKS.2.1 h1F).1,
            hKS.2.2.1, hKS.2.2.2.1, ?_, hKS.2.2.2.2.2.1, hKS.2.2.2.2.2.2⟩, hVSI, hUsed⟩
          intro kb hkb; rcases List.mem_cons.mp hkb with rfl | hTl
          · refine ⟨length_of_mem_support_sampleScalar32 hSpk, rfl, ⟨uEntry, List.mem_of_find?_eq_some hFU⟩, ?_⟩
            unfold sampleKemKeyGen at hKem
            simp only [MonadAttach.mem_support_bind, mem_support_pure_iff] at hKem
            rcases hKem with ⟨seed, _, hEqK⟩
            exact ⟨seed, congrArg Prod.fst hEqK.symm, congrArg Prod.snd hEqK.symm⟩
          · exact hKS.2.2.2.2.1 kb hTl
        exact authM5B2RunInv_lift_simple b P hP remT remRR remS remR remRR hInv hKS' hSub rfl
          (by dsimp only; have := hInv.advRoLen; omega) (by dsimp only; have := hInv.advKeyLen; omega) rfl rfl rfl
          (List.Sublist.refl _) hInv.nonB2Len rfl rfl (List.Sublist.refl _) hInv.b2LatchedLt
          (roOrigin_of_same_roCache P hInv.roOrigin hSub rfl (List.Sublist.refl _) (List.Sublist.refl _)
            (List.Sublist.refl _) (List.Sublist.refl _) (fun _ p hm hc => ⟨p, hm, rfl, hc⟩))
          (badAuthM5Dh1StrongLatched_mono_nonCorrupt P hP b.q_total hInv.validKS hKS' hSub.base_sub
            (by dsimp only; have := hInv.advKeyLen; omega) (by dsimp only; have := hInv.advRoLen; omega)
            (by dsimp only; have : S.N_send_tot ≤ S.N_dh := by unfold Setup.N_dh; omega
                have := hInv.sendRecsLen; omega)
            (by dsimp only; have : S.N_recv_tot ≤ S.N_sess_tot := by unfold Setup.N_sess_tot; omega
                have := hInv.respRecsLen; omega)
            (List.Sublist.refl _) (List.Sublist.refl _) (List.Sublist.refl _) (List.Sublist.refl _)
            hInv.sendRecsSenders (List.Sublist.refl _))
          (fun _ => id)
  | genOPK u j o =>
    have hF1 : ¬isAuthRoRootQuery (S := S) (.inr (.genOPK u j o)) := id
    have hF2 : ¬isAuthSendQuery (S := S) (.inr (.genOPK u j o)) := id
    have hF3 : ¬isAuthRecvQuery (S := S) (.inr (.genOPK u j o)) := id
    unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG at hx
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      pure_bind, bind_assoc] at hx
    by_cases h1 : (bs.tr.mst.hyb.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))) = true
    · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind, mem_support_pure_iff] at hx
      rw [hx]; exact hUnchanged hF1 hF2 hF3
    · have h1F : (bs.tr.mst.hyb.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))) = false := Bool.eq_false_iff.mpr h1
      simp only [h1F, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
        MonadAttach.mem_support_bind, mem_support_pure_iff] at hx
      rcases hx with ⟨opkSk, hOpk, hEq⟩; rw [hEq]; dsimp only
      simp only [hF1, hF2, hF3, ↓reduceIte, Nat.sub_zero]
      set oEntry : OpkEntry := { opkSk := opkSk, opkPk := P.x25519Base opkSk, consumed := false }
      have hSub : AuthHybridTraceSub bs.tr.mst.hyb
          { bs.tr.mst.hyb with base := { bs.tr.mst.hyb.base with opkEntries := ((u.val, j.val, o.val), oEntry) :: bs.tr.mst.hyb.base.opkEntries } } :=
        ⟨⟨List.Sublist.refl _, List.Sublist.refl _, List.sublist_cons_self _ _, List.Sublist.refl _, List.Sublist.refl _⟩,
         List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩
      have hKS' : ValidAuthKeyStoresFull S P
          { bs.tr.mst.hyb.base with opkEntries := ((u.val, j.val, o.val), oEntry) :: bs.tr.mst.hyb.base.opkEntries } := by
        rcases hInv.validKS with ⟨hKS, hVSI, hUsed⟩
        refine ⟨⟨hKS.1, hKS.2.1, (validOpkEntries_cons S u j o oEntry bs.tr.mst.hyb.base.opkEntries hKS.2.2.1 h1F).1,
          hKS.2.2.2.1, hKS.2.2.2.2.1, ?_, hKS.2.2.2.2.2.2⟩, hVSI, hUsed⟩
        intro ko hko; rcases List.mem_cons.mp hko with rfl | hTl
        exact ⟨length_of_mem_support_sampleScalar32 hOpk, rfl⟩; exact hKS.2.2.2.2.2.1 ko hTl
      exact authM5B2RunInv_lift_simple b P hP remT remRR remS remR remRR hInv hKS' hSub rfl
        (by dsimp only; have := hInv.advRoLen; omega) (by dsimp only; have := hInv.advKeyLen; omega) rfl rfl rfl
        (List.Sublist.refl _) hInv.nonB2Len rfl rfl (List.Sublist.refl _) hInv.b2LatchedLt
        (roOrigin_of_same_roCache P hInv.roOrigin hSub rfl (List.Sublist.refl _) (List.Sublist.refl _)
          (List.Sublist.refl _) (List.Sublist.refl _) (fun _ p hm hc => ⟨p, hm, rfl, hc⟩))
        (badAuthM5Dh1StrongLatched_mono_nonCorrupt P hP b.q_total hInv.validKS hKS' hSub.base_sub
          (by dsimp only; have := hInv.advKeyLen; omega) (by dsimp only; have := hInv.advRoLen; omega)
          (by dsimp only; have : S.N_send_tot ≤ S.N_dh := by unfold Setup.N_dh; omega
              have := hInv.sendRecsLen; omega)
          (by dsimp only; have : S.N_recv_tot ≤ S.N_sess_tot := by unfold Setup.N_sess_tot; omega
              have := hInv.respRecsLen; omega)
          (List.Sublist.refl _) (List.Sublist.refl _) (List.Sublist.refl _) (List.Sublist.refl _)
          hInv.sendRecsSenders (List.Sublist.refl _))
        (fun _ => id)
  | registerKey sk =>
    have hF1 : ¬isAuthRoRootQuery (S := S) (.inr (.registerKey sk)) := id
    have hF2 : ¬isAuthSendQuery (S := S) (.inr (.registerKey sk)) := id
    have hF3 : ¬isAuthRecvQuery (S := S) (.inr (.registerKey sk)) := id
    unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG at hx
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      pure_bind, bind_assoc] at hx
    cases hReg : registerAdvKey P bs.tr.mst.hyb.base.advKeys sk with
    | none => rw [hReg, StateT.run_pure, pure_bind, mem_support_pure_iff] at hx; rw [hx]; exact hUnchanged hF1 hF2 hF3
    | some p =>
      rcases p with ⟨pk, advKeys'⟩; rw [hReg] at hx; dsimp only at hx
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, mem_support_pure_iff] at hx
      rw [hx]; dsimp only; simp only [hF1, hF2, hF3, ↓reduceIte, Nat.sub_zero]
      have hRegInfo : sk.length = 32 ∧ pk = P.x25519Base sk ∧ advKeys' = (sk, pk) :: bs.tr.mst.hyb.base.advKeys := by
        unfold registerAdvKey at hReg
        by_cases hL : (sk.length != 32) = true
        · simp only [hL, ↓reduceIte] at hReg; cases hReg
        · simp only [hL, Bool.false_eq_true, ↓reduceIte] at hReg
          injection hReg with hEq; injection hEq with h1 h2
          exact ⟨by cases hC : (sk.length == 32)
                    · exfalso; exact hL (by rw [bne_iff_ne]; intro h32; rw [beq_iff_eq.mpr h32] at hC; cases hC)
                    · exact beq_iff_eq.mp hC, h1.symm, by rw [← h1]; exact h2.symm⟩
      rcases hRegInfo with ⟨hSk32, hPkEq, hAdvEq⟩
      have hSub : AuthHybridTraceSub bs.tr.mst.hyb { bs.tr.mst.hyb with base := { bs.tr.mst.hyb.base with advKeys := advKeys' } } :=
        ⟨⟨List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _, by rw [hAdvEq]; exact List.sublist_cons_self _ _, List.Sublist.refl _⟩,
         List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩
      have hKS' : ValidAuthKeyStoresFull S P { bs.tr.mst.hyb.base with advKeys := advKeys' } := by
        rcases hInv.validKS with ⟨hKS, hVSI, hUsed⟩
        refine ⟨⟨hKS.1, hKS.2.1, hKS.2.2.1, hKS.2.2.2.1, hKS.2.2.2.2.1, hKS.2.2.2.2.2.1, ?_⟩, hVSI, hUsed⟩
        intro kv hkv; rw [hAdvEq] at hkv; rcases List.mem_cons.mp hkv with rfl | hTl
        exact ⟨hSk32, hPkEq⟩; exact hKS.2.2.2.2.2.2 kv hTl
      exact authM5B2RunInv_lift_simple b P hP remT remRR remS remR remRR hInv hKS' hSub rfl
        (by dsimp only; have := hInv.advRoLen; omega) (by dsimp only; rw [hAdvEq]; have := hInv.advKeyLen; simp only [List.length_cons]; omega)
        rfl rfl rfl (List.Sublist.refl _) hInv.nonB2Len rfl rfl (List.Sublist.refl _) hInv.b2LatchedLt
        (roOrigin_of_same_roCache P hInv.roOrigin hSub rfl (List.Sublist.refl _) (List.Sublist.refl _)
          (List.Sublist.refl _) (List.Sublist.refl _) (fun _ p hm hc => ⟨p, hm, rfl, hc⟩))
        (badAuthM5Dh1StrongLatched_mono_nonCorrupt P hP b.q_total hInv.validKS hKS' hSub.base_sub
          (by dsimp only; rw [hAdvEq]; have := hInv.advKeyLen; simp only [List.length_cons]; omega)
          (by dsimp only; have := hInv.advRoLen; omega)
          (by dsimp only; have : S.N_send_tot ≤ S.N_dh := by unfold Setup.N_dh; omega
              have := hInv.sendRecsLen; omega)
          (by dsimp only; have : S.N_recv_tot ≤ S.N_sess_tot := by unfold Setup.N_sess_tot; omega
              have := hInv.respRecsLen; omega)
          (List.Sublist.refl _) (List.Sublist.refl _) (List.Sublist.refl _) (List.Sublist.refl _)
          hInv.sendRecsSenders (List.Sublist.refl _))
        (fun _ => id)
  | revealDhSecrets =>
    have hF1 : ¬isAuthRoRootQuery (S := S) (.inr .revealDhSecrets) := id
    have hF2 : ¬isAuthSendQuery (S := S) (.inr .revealDhSecrets) := id
    have hF3 : ¬isAuthRecvQuery (S := S) (.inr .revealDhSecrets) := id
    unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG at hx
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      StateT.run_pure, pure_bind, mem_support_pure_iff] at hx
    rw [hx]; exact hUnchanged hF1 hF2 hF3

/-- Preservation of `AuthM5B2RunInv` across a full `simulateQ` execution of `pqxdhAuthM5B2ImplCore`. -/
theorem simulateQ_authM5B2ImplCore_preserves_inv {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (lazyB2 : Bool) (targetSrc : Option ℕ)
    (sampRk : ProbComp Bytes) :
    ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
      (remT remRR remS remR : ℕ) (bs : AuthM5B2TraceState S),
      OracleComp.IsQueryBoundP oa (fun q => isGameQuery q = true) remT →
      OracleComp.IsQueryBoundP oa (isAuthRoRootQuery (S := S)) remRR →
      OracleComp.IsQueryBoundP oa (isAuthSendQuery (S := S)) remS →
      OracleComp.IsQueryBoundP oa (isAuthRecvQuery (S := S)) remR →
      AuthM5B2RunInv S b P remT remRR remS remR bs →
      ∀ y ∈ support ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (AuthM5B2TraceState S) ProbComp) +
        pqxdhAuthM5B2ImplCore lazyB2 targetSrc sampRk S P) oa).run bs),
      AuthM5B2RunInv S b P 0 0 0 0 y.2 ∧
      bs.nonB2RootKeys.Sublist y.2.nonB2RootKeys ∧
      (isAuthG3Abort P bs.tr.mst.hyb = true → isAuthG3Abort P y.2.tr.mst.hyb = true) ∧
      (badAuthM5Dh1StrongLatched P b.q_total bs.tr = true →
        badAuthM5Dh1StrongLatched P b.q_total y.2.tr = true) ∧
      (∀ srcSlot, badRootHitB2FromSrc srcSlot bs = true → badRootHitB2FromSrc srcSlot y.2 = true) := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro remT remRR remS remR bs _ _ _ _ hInv y hy
    rw [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hy; rw [hy]; dsimp only
    exact ⟨{ hInv with
              advRoLen := by have := hInv.advRoLen; omega
              advKeyLen := by have := hInv.advKeyLen; omega
              sendRecsLen := by have := hInv.sendRecsLen; omega
              respRecsLen := by have := hInv.respRecsLen; omega
              recvCountLe := by have := hInv.recvCountLe; omega
              nonB2Len := by have := hInv.nonB2Len; omega },
           List.Sublist.refl _, id, id, fun _ => id⟩
  | query_bind t mx ih =>
    intro remT remRR remS remR bs hT hRR hS hR hInv y hy
    rw [OracleComp.isQueryBoundP_query_bind_iff] at hT hRR hS hR
    rcases hT with ⟨hT0, hTCont⟩
    rcases hRR with ⟨hRR0, hRRCont⟩
    rcases hS with ⟨hS0, hSCont⟩
    rcases hR with ⟨hR0, hRCont⟩
    rcases t with uq | gq
    · rw [simulateQ_run_query_inl, MonadAttach.mem_support_bind] at hy
      rcases hy with ⟨u, _, hy'⟩
      have hT' := hTCont u
      have hRR' := hRRCont u
      have hS' := hSCont u
      have hR' := hRCont u
      simp only [isGameQuery, isAuthRoRootQuery, isAuthSendQuery, isAuthRecvQuery,
        Bool.false_eq_true, ↓reduceIte] at hT' hRR' hS' hR'
      exact ih u remT remRR remS remR bs hT' hRR' hS' hR' hInv y hy'
    · rw [simulateQ_run_query_inr, MonadAttach.mem_support_bind] at hy
      rcases hy with ⟨⟨r, bs1⟩, hStep, hy'⟩
      have hTPos : 0 < remT := hT0.resolve_left (fun h => h rfl)
      obtain ⟨remT', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remT ≠ 0)
      rcases authM5B2StepCore_preserves_inv b P hP lazyB2 targetSrc sampRk gq remT' remRR remS remR
        bs hInv (fun h => hRR0.resolve_left (fun hn => hn h))
        (fun h => hS0.resolve_left (fun hn => hn h))
        (fun h => hR0.resolve_left (fun hn => hn h)) hStep with ⟨hInv1, _, hNB1, _, _, hAb1, hDh1, hB21⟩
      have hSubIf : ∀ (Q : Prop) [Decidable Q] (n : ℕ),
          (n - if Q then 1 else 0) = if Q then n - 1 else n := by
        intro Q _ n; split_ifs <;> omega
      rw [hSubIf, hSubIf, hSubIf] at hInv1
      have hT' := hTCont r
      have hRR' := hRRCont r
      have hS' := hSCont r
      have hR' := hRCont r
      have hTG : isGameQuery (Sum.inr gq : Nat ⊕ AuthQuery S) = true := rfl
      simp only [hTG, ↓reduceIte, Nat.succ_sub_one] at hT'
      rcases ih r remT' _ _ _ bs1 hT' hRR' hS' hR' hInv1 y hy' with
        ⟨hInvF, hNB2, hAb2, hDh2, hB22⟩
      exact ⟨hInvF, hNB1.trans hNB2, fun h => hAb2 (hAb1 h), fun h => hDh2 (hDh1 h),
        fun s h => hB22 s (hB21 s h)⟩

end Proofs.SignalPqxdh.Security