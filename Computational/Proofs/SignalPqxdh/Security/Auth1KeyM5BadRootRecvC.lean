/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5BadRootRecvB -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5RootRo
import Computational.Proofs.SignalPqxdh.Security.CollisionsB
import Computational.Proofs.SignalPqxdh.Security.FgGapDhE

/-! # M5 Type-(b2) Bad-Root-Collision Bound (Part C: Single-Slot Coupling & Union Bound)

Couples `runAuthM5B2TraceCore true (some srcSlot) (pure rkStar)` against the `rkStar`-independent
execution `runAuthM5B2TraceCore true (some srcSlot) (pure rkZero)` via a dead1/win2 state
synchronisation invariant `AgreeOffSrcRk`, integrates over `rkStar ← sampleBytes32` using
`evalDist_runAuthM5B2TraceLazy_eq_preSample` and `evalDist_sampleBytes32_any_leM5`, and sums over
`srcSlot ∈ Finset.range S.N_recv_tot` to export `prob_b2RootHitAny_le`.
-/

public section

set_option autoImplicit false

open scoped ENNReal
open OracleSpec OracleComp
open SignalPqxdh SignalPqxdh.Security

namespace Proofs.SignalPqxdh.Security

/-! ## Section 1: Probability / `evalDist` helpers -/

private theorem evalDist_bind_true_eq_probExpect_c {α : Type}
    (mx : ProbComp α) (f : α → ProbComp Bool) :
    𝒟[mx >>= f] {true} = probExpect mx (fun a => 𝒟[f a] {true}) := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  unfold probExpect
  rw [evalDist_bind_of_discrete,
      MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete
        Measurable.of_discrete.aemeasurable]

private theorem evalDist_bind_true_le_of_support {α : Type}
    (mx : ProbComp α) (f g : α → ProbComp Bool)
    (h : ∀ a ∈ support mx, 𝒟[f a] {true} ≤ 𝒟[g a] {true}) :
    𝒟[mx >>= f] {true} ≤ 𝒟[mx >>= g] {true} := by
  rw [evalDist_bind_true_eq_probExpect_c, evalDist_bind_true_eq_probExpect_c]
  exact probExpect_mono_of_support mx _ _ h

private theorem evalDist_bind_true_eq_zero_of_support {α : Type}
    (mx : ProbComp α) (f : α → ProbComp Bool)
    (h : ∀ a ∈ support mx, 𝒟[f a] {true} = 0) :
    𝒟[mx >>= f] {true} = 0 := by
  refine le_antisymm ?_ (zero_le)
  rw [evalDist_bind_true_eq_probExpect_c]
  exact probExpect_const_le_of_support mx _ 0 (fun a ha => by rw [h a ha])

private theorem evalDist_bind_true_eq_one_of_support {α : Type}
    (mx : ProbComp α) (f : α → ProbComp Bool)
    (h : ∀ a ∈ support mx, 𝒟[f a] {true} = 1) :
    𝒟[mx >>= f] {true} = 1 := by
  refine le_antisymm MeasureTheory.prob_le_one ?_
  rw [evalDist_bind_true_eq_probExpect_c]
  calc (1 : ℝ≥0∞) = probExpect mx (fun _ => 1) := (probExpect_const mx 1).symm
    _ ≤ probExpect mx (fun a => 𝒟[f a] {true}) :=
        probExpect_mono_of_support mx _ _ (fun a ha => by rw [h a ha])

private theorem evalDist_bind_finset_union_le {α : Type} (mx : ProbComp α)
    (p : α → Bool) (q : ℕ → α → Bool) (N : ℕ)
    (hImp : ∀ x ∈ support mx, p x = true → ∃ i ∈ Finset.range N, q i x = true) :
    𝒟[mx >>= fun x => pure (p x)] {true} ≤
      ∑ i ∈ Finset.range N, 𝒟[mx >>= fun x => pure (q i x)] {true} := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  rw [evalDist_bind_true_eq_probExpect_c]
  simp_rw [evalDist_bind_true_eq_probExpect_c]
  unfold probExpect
  rw [← MeasureTheory.lintegral_finsetSum _ (fun _ _ => Measurable.of_discrete)]
  have hWp :
      (∫⁻ x, 𝒟[(pure (p x) : ProbComp Bool)] {true} ∂𝒟[mx]) ≤
      (∫⁻ x, ∑ i ∈ Finset.range N, 𝒟[(pure (q i x) : ProbComp Bool)] {true} ∂𝒟[mx]) := by
    have hMono := probExpect_mono_of_support mx
      (fun x => 𝒟[(pure (p x) : ProbComp Bool)] {true})
      (fun x => ∑ i ∈ Finset.range N, 𝒟[(pure (q i x) : ProbComp Bool)] {true})
      (fun x hx => by
        cases hp : p x
        · simp
        · rcases hImp x hx hp with ⟨i, hiMem, hqi⟩
          have h1 : (1 : ℝ≥0∞) ≤ ∑ j ∈ Finset.range N,
              𝒟[(pure (q j x) : ProbComp Bool)] {true} := by
            calc (1 : ℝ≥0∞) = 𝒟[(pure (q i x) : ProbComp Bool)] {true} := by simp [hqi]
              _ ≤ ∑ j ∈ Finset.range N, 𝒟[(pure (q j x) : ProbComp Bool)] {true} :=
                  Finset.single_le_sum (f := fun j => 𝒟[(pure (q j x) : ProbComp Bool)] {true})
                    (fun _ _ => zero_le) hiMem
          simpa using h1)
    exact hMono
  exact hWp

private theorem contains_eq_any_beq (L : List Bytes) (x : Bytes) :
    L.contains x = L.any (fun y => y == x) := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.contains_cons, List.any_cons, ih]
    cases h : (x == hd) with
    | true =>
      have hEq : x = hd := beq_iff_eq.mp h
      simp [hEq]
    | false =>
      have hNe : hd ≠ x := fun hEq => by
        have hT : (x == hd) = true := beq_iff_eq.mpr hEq.symm
        rw [hT] at h; cases h
      simp [beq_eq_false_iff_ne.mpr hNe]

/-! ## Section 2: Monotone `dead1` and `win2` predicates -/

/-- The unique Type-(b2) source record at `srcSlot` has already been created and its sender
    principal has been corrupted without latching `srcSlot` in `b2SrcHitLatched`. -/
@[expose] def isSrcPrinCorruptedAndUnlatched {S : Setup} (srcSlot : ℕ)
    (bs : AuthM5B2TraceState S) : Bool :=
  !bs.b2SrcHitLatched.contains srcSlot &&
  bs.b2SrcRecs.any (fun r =>
    r.srcSlot == srcSlot &&
    match bs.tr.mst.hyb.base.principals.find? (fun (u, _) => u == r.uIdx) with
    | some (_, uE) => uE.corrupted
    | none         => false)

/-- Monotone "LHS is dead" predicate: once true, the LHS target event can never fire. -/
@[expose] def dead1M5B2 {S : Setup} (b : QueryBudget) (P : Primitives) (srcSlot : ℕ)
    (bs : AuthM5B2TraceState S) : Bool :=
  isAuthG3Abort P bs.tr.mst.hyb ||
  badAuthM5Dh1StrongLatched P b.q_total bs.tr ||
  isSrcPrinCorruptedAndUnlatched srcSlot bs

/-- Monotone "RHS has already won" predicate: `rkStar` is already in `nonB2RootKeys`. -/
@[expose] def win2M5B2 {S : Setup} (rkStar : Bytes) (bs : AuthM5B2TraceState S) : Bool :=
  bs.nonB2RootKeys.contains rkStar

/-- Target LHS observable at a single source slot `srcSlot`. -/
@[expose] def obs1M5B2 {S : Setup} (b : QueryBudget) (P : Primitives) (srcSlot : ℕ)
    (bs : AuthM5B2TraceState S) : Bool :=
  !isAuthG3Abort P bs.tr.mst.hyb &&
  !badAuthM5Dh1StrongLatched P b.q_total bs.tr &&
  badRootHitB2FromSrc srcSlot bs

private theorem obs1M5B2_eq_false_of_dead1 {S : Setup} (b : QueryBudget) (P : Primitives)
    (srcSlot : ℕ) (remT remRR remS remR : ℕ) (bs : AuthM5B2TraceState S)
    (hInv : AuthM5B2RunInv S b P remT remRR remS remR bs)
    (hDead : dead1M5B2 b P srcSlot bs = true) :
    obs1M5B2 b P srcSlot bs = false := by
  unfold dead1M5B2 at hDead
  unfold obs1M5B2
  rcases Bool.or_eq_true_iff.mp hDead with h12 | h3
  · rcases Bool.or_eq_true_iff.mp h12 with hAb | hDh
    · simp [hAb]
    · simp [hDh]
  · unfold isSrcPrinCorruptedAndUnlatched at h3
    rcases Bool.and_eq_true_iff.mp h3 with ⟨hNotLat, hAny⟩
    rcases List.any_eq_true.mp hAny with ⟨r0, hr0Mem, hr0Cond⟩
    rcases Bool.and_eq_true_iff.mp hr0Cond with ⟨hr0Slot, hr0Corr⟩
    have hHitF : badRootHitB2FromSrc srcSlot bs = false := by
      unfold badRootHitB2FromSrc
      have hLatF : bs.b2SrcHitLatched.contains srcSlot = false := by
        cases hC : bs.b2SrcHitLatched.contains srcSlot <;> simp_all
      rw [hLatF, Bool.false_or]
      apply List.any_eq_false.mpr
      intro r hrMem
      by_cases hSl : (r.srcSlot == srcSlot) = true
      · have hEqSlot : r.srcSlot = r0.srcSlot :=
          (beq_iff_eq.mp hSl).trans (beq_iff_eq.mp hr0Slot).symm
        have hEqR : r = r0 := by
          have hNd := hInv.b2SrcNodup
          generalize bs.b2SrcRecs = l at hNd hrMem hr0Mem
          induction l with
          | nil => nomatch hrMem
          | cons hd tl ih =>
            rw [List.map_cons, List.nodup_cons] at hNd
            rcases List.mem_cons.mp hrMem with rfl | hTl1 <;>
            rcases List.mem_cons.mp hr0Mem with hEq2 | hTl2
            · exact hEq2.symm
            · exfalso; exact hNd.1 (List.mem_map.mpr ⟨r0, hTl2, hEqSlot.symm⟩)
            · subst hEq2; exfalso; exact hNd.1 (List.mem_map.mpr ⟨r, hTl1, hEqSlot⟩)
            · exact ih hNd.2 hTl1 hTl2
        subst hEqR
        cases hF : bs.tr.mst.hyb.base.principals.find? (fun (u, _) => u == r.uIdx) with
        | none => rw [hF] at hr0Corr; cases hr0Corr
        | some pu =>
          rw [hF] at hr0Corr; dsimp only at hr0Corr ⊢
          simp [hr0Corr]
      · have hSlF : (r.srcSlot == srcSlot) = false := Bool.eq_false_iff.mpr hSl
        simp [hSlF]
    simp [hHitF]

private theorem badAuthM5Dh1StrongLatched_of_fields_eq {S : Setup} (P : Primitives) (maxLen : ℕ)
    {tr1 tr2 : AuthM5G4TraceState S}
    (hPrin : tr1.mst.hyb.base.principals = tr2.mst.hyb.base.principals)
    (hSpk : tr1.mst.hyb.base.spkBundles = tr2.mst.hyb.base.spkBundles)
    (hAdv : tr1.mst.hyb.base.advKeys = tr2.mst.hyb.base.advKeys)
    (hRo : tr1.advRoLog = tr2.advRoLog)
    (hSend : tr1.sendRecs = tr2.sendRecs)
    (hResp : tr1.respRecs = tr2.respRecs)
    (hLat : tr1.latchedDh1 = tr2.latchedDh1) :
    badAuthM5Dh1StrongLatched P maxLen tr1 = badAuthM5Dh1StrongLatched P maxLen tr2 := by
  unfold badAuthM5Dh1StrongLatched badAuthM5Dh1StrongLatchedAt badAuthM5Dh1StrongAt
  rw [hPrin, hSpk, hAdv, hRo, hSend, hResp, hLat]

private theorem authM5B2SendStep_eq_with_isFresh {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (bs : AuthM5B2TraceState S) (uEntry : PrincipalEntry)
    (h1 : (m0.length != m1.length) = false)
    (h2 : bs.tr.mst.hyb.base.usedSendSessions.contains sid = false)
    (hFU : bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) = some (u.val, uEntry)) :
    authM5B2SendStep S P sid u bundle m0 m1 bs =
    (let isFresh : Bool :=
       (findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB).elim false (fun p => !p.2.corrupted)
     if !isFresh && m0 != m1 then pure (.noneResp, bs)
     else if !koskBundleOk P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles
         bs.tr.mst.hyb.base.opkEntries bs.tr.mst.hyb.base.advKeys bundle then pure (.noneResp, bs)
     else do
       let ekASk ← sampleScalar32
       let kemCoins ← sampleCoins32
       let ephASk ← sampleScalar32
       let spqrCoins ← sampleCoins32
       let sigPkB := resolveSigPk P bs.tr.mst.hyb.base.principals bundle.ikB
       if !(P.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig &&
            P.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) then
         pure (.noneResp, bs)
       else
         let some (ss, kemCt) := P.kemEncaps bundle.pqspkB kemCoins | pure (.noneResp, bs)
         let (spkHon, opkHon, pqspkHon) :=
           checkBundleProvenanceExact P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles
             bs.tr.mst.hyb.base.opkEntries bundle
         let spkHonIdeal := checkBundleSpkHonIdeal P bs.tr.mst.hyb.base.principals
           bs.tr.mst.hyb.base.spkBundles bundle
         let isIdealSend : Bool :=
           isFresh || ((findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB).isSome &&
             spkHonIdeal && pqspkHon)
         let sendRecs' := if isIdealSend then bs.tr.sendRecs else (u.val, bundle.spkB) :: bs.tr.sendRecs
         let secrets := buildSecrets (P.x25519 uEntry.secIKA0 bundle.spkB)
           (P.x25519 ekASk bundle.ikB) (P.x25519 ekASk bundle.spkB)
           (bundle.opkB?.map (fun p => P.x25519 ekASk p.2)) ss
         let (drKey, roCache') ←
           if isIdealSend then do let dk ← sampleDRKey96; pure (dk, bs.tr.mst.hyb.base.roCache)
           else evalHkdfOrRo true P bs.tr.mst.hyb.base.roCache secrets
         let ((rk1, ck1_0), rootRoCache') ←
           if isIdealSend then do
             let r ← sampleBytes32; let c ← sampleBytes32; pure ((r, c), bs.tr.mst.hyb.base.rootRoCache)
           else evalRootKdfOrRo true P bs.tr.mst.hyb.base.rootRoCache drKey.rootKey (P.x25519 ephASk bundle.spkB)
         let nonB2' := if isIdealSend then bs.nonB2RootKeys else drKey.rootKey :: bs.nonB2RootKeys
         let mstPersisted : AuthM5State S :=
           { bs.tr.mst with hyb := { bs.tr.mst.hyb with base :=
             { bs.tr.mst.hyb.base with roCache := roCache', rootRoCache := rootRoCache' } } }
         let (mkSeed, ck1_1) ←
           if isIdealSend then do let ms ← sampleBytes32; let cn ← sampleBytes32; pure (ms, cn)
           else pure (P.chainKdfSeed ck1_0, P.chainKdfNext ck1_0)
         let some (_pqrStA, spqrSalt?, pqRatchetMsg) := P.spqrInitSend drKey.pqrKey spqrCoins
           | pure (.noneResp,
               { bs with
                 tr := { bs.tr with mst := mstPersisted, sendRecs := sendRecs' },
                 nonB2RootKeys := nonB2' })
         let deriveMessageKeys ←
           if isIdealSend then sampleMessageKeys80 else pure (P.deriveMsgKeys mkSeed spqrSalt?)
         let msgPlain := if isFresh then (if bs.tr.mst.hyb.base.secb then m1 else m0) else m0
         let ad := firstMsgAD uEntry.ikAPk bundle.ikB (P.x25519Base ephASk) pqRatchetMsg
         let aeadCt := P.aeadEnc deriveMessageKeys ad msgPlain
         let (resp, mst') := finishAuthM5Send P sid uEntry
           (findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB)
           isFresh isIdealSend bundle m0 m1 ekASk (P.x25519Base ekASk) ss kemCt
           ephASk (P.x25519Base ephASk) spkHon opkHon pqspkHon drKey rk1 ck1_0 mkSeed ck1_1
           spqrSalt? pqRatchetMsg deriveMessageKeys ad aeadCt msgPlain roCache' rootRoCache' bs.tr.mst
         pure (resp,
           { bs with
             tr := { bs.tr with mst := mst', sendRecs := sendRecs' },
             nonB2RootKeys := nonB2' })) := by
  unfold authM5B2SendStep; dsimp only
  simp only [h1, h2, hFU, Bool.false_eq_true, ↓reduceIte]
  cases findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB <;>
    (cases bundle.opkB? with
     | none => simp only [Option.map_none, Option.elim]; rfl
     | some p => rcases p with ⟨_, opkPk⟩; simp only [Option.map_some, Option.elim]; rfl)

private theorem authM5B2SendStep_pres_src_fields {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (bs : AuthM5B2TraceState S) {x : AuthResponse × AuthM5B2TraceState S}
    (hS : x ∈ support (authM5B2SendStep S P sid u bundle m0 m1 bs)) :
    x.2.tr.mst.hyb.base.principals = bs.tr.mst.hyb.base.principals ∧
    x.2.b2SrcHitLatched = bs.b2SrcHitLatched ∧
    x.2.b2SrcRecs = bs.b2SrcRecs := by
  by_cases h1 : (m0.length != m1.length) = true
  · unfold authM5B2SendStep at hS; simp only [h1, ↓reduceIte, mem_support_pure_iff] at hS
    rw [hS]; exact ⟨rfl, rfl, rfl⟩
  have h1F : (m0.length != m1.length) = false := Bool.eq_false_iff.mpr h1
  by_cases h2 : bs.tr.mst.hyb.base.usedSendSessions.contains sid = true
  · unfold authM5B2SendStep at hS; simp only [h1F, h2, Bool.false_eq_true, ↓reduceIte, mem_support_pure_iff] at hS
    rw [hS]; exact ⟨rfl, rfl, rfl⟩
  have h2F : bs.tr.mst.hyb.base.usedSendSessions.contains sid = false := Bool.eq_false_iff.mpr h2
  cases hFU : bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none =>
    unfold authM5B2SendStep at hS
    simp only [h1F, h2F, hFU, Bool.false_eq_true, ↓reduceIte, mem_support_pure_iff] at hS
    rw [hS]; exact ⟨rfl, rfl, rfl⟩
  | some pu =>
    rcases pu with ⟨uIdx, uEntry⟩
    have huKey : uIdx = u.val :=
      beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == u.val) hFU)
    subst huKey
    rw [authM5B2SendStep_eq_with_isFresh P sid u bundle m0 m1 bs uEntry h1F h2F hFU] at hS
    dsimp only at hS
    let isFresh : Bool :=
      (findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB).elim false (fun p => !p.2.corrupted)
    change x ∈ support (if !isFresh && m0 != m1 then pure (.noneResp, bs) else _) at hS
    by_cases h3 : (!isFresh && m0 != m1) = true
    · simp only [h3, ↓reduceIte, mem_support_pure_iff] at hS; rw [hS]; exact ⟨rfl, rfl, rfl⟩
    simp only [h3, Bool.false_eq_true, ↓reduceIte] at hS
    by_cases h4 : (!koskBundleOk P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles
        bs.tr.mst.hyb.base.opkEntries bs.tr.mst.hyb.base.advKeys bundle) = true
    · simp only [h4, ↓reduceIte, mem_support_pure_iff] at hS; rw [hS]; exact ⟨rfl, rfl, rfl⟩
    simp only [h4, Bool.false_eq_true, ↓reduceIte] at hS
    rw [MonadAttach.mem_support_bind] at hS; rcases hS with ⟨ekASk, _, hS⟩
    rw [MonadAttach.mem_support_bind] at hS; rcases hS with ⟨kemCoins, _, hS⟩
    rw [MonadAttach.mem_support_bind] at hS; rcases hS with ⟨ephASk, _, hS⟩
    rw [MonadAttach.mem_support_bind] at hS; rcases hS with ⟨spqrCoins, _, hS⟩
    by_cases h5 : (!(P.sigVerify (resolveSigPk P bs.tr.mst.hyb.base.principals bundle.ikB)
        (encodeEC bundle.spkB) bundle.spkSig &&
      P.sigVerify (resolveSigPk P bs.tr.mst.hyb.base.principals bundle.ikB)
        (encodeKEM bundle.pqspkB) bundle.pqspkSig)) = true
    · simp only [h5, ↓reduceIte, mem_support_pure_iff] at hS; rw [hS]; exact ⟨rfl, rfl, rfl⟩
    simp only [h5, Bool.false_eq_true, ↓reduceIte] at hS
    cases hEnc : P.kemEncaps bundle.pqspkB kemCoins with
    | none => rw [hEnc, mem_support_pure_iff] at hS; rw [hS]; exact ⟨rfl, rfl, rfl⟩
    | some sc =>
      rw [hEnc] at hS; dsimp only at hS
      by_cases hId : (isFresh || ((findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB).isSome &&
          checkBundleSpkHonIdeal P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles bundle &&
          (checkBundleProvenanceExact P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles
            bs.tr.mst.hyb.base.opkEntries bundle).2.2)) = true
      · simp only [isFresh, hId, ↓reduceIte, pure_bind] at hS
        rw [MonadAttach.mem_support_bind] at hS; rcases hS with ⟨dk, _, hS⟩
        rw [MonadAttach.mem_support_bind] at hS; rcases hS with ⟨_, _, hS⟩
        rw [MonadAttach.mem_support_bind] at hS; rcases hS with ⟨_, _, hS⟩
        rw [MonadAttach.mem_support_bind] at hS; rcases hS with ⟨_, _, hS⟩
        rw [MonadAttach.mem_support_bind] at hS; rcases hS with ⟨_, _, hS⟩
        cases hSp : P.spqrInitSend dk.pqrKey spqrCoins with
        | none => rw [hSp, mem_support_pure_iff] at hS; rw [hS]; exact ⟨rfl, rfl, rfl⟩
        | some sp =>
          rw [hSp] at hS; dsimp only at hS
          rw [MonadAttach.mem_support_bind] at hS; rcases hS with ⟨_, _, hS⟩
          rw [mem_support_pure_iff] at hS; rw [hS]; dsimp only
          unfold finishAuthM5Send
          cases findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB <;>
            cases bundle.opkB? <;> exact ⟨rfl, rfl, rfl⟩
      · simp only [isFresh, hId, Bool.false_eq_true, ↓reduceIte, pure_bind] at hS
        rw [MonadAttach.mem_support_bind] at hS; rcases hS with ⟨⟨dk, _⟩, _, hS⟩
        rw [MonadAttach.mem_support_bind] at hS; rcases hS with ⟨⟨⟨_, _⟩, _⟩, _, hS⟩
        cases hSp : P.spqrInitSend dk.pqrKey spqrCoins with
        | none => rw [hSp, mem_support_pure_iff] at hS; rw [hS]; exact ⟨rfl, rfl, rfl⟩
        | some sp =>
          rw [hSp] at hS; dsimp only at hS
          rw [mem_support_pure_iff] at hS; rw [hS]; dsimp only
          unfold finishAuthM5Send
          cases findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB <;>
            cases bundle.opkB? <;> exact ⟨rfl, rfl, rfl⟩


private theorem evalAuthM5B2RecvSchedule_b2SrcRecs_sublist {S : Setup} (lazyB2 : Bool)
    (targetSrc : Option ℕ) (sampRk : ProbComp Bytes) (P : Primitives)
    (bs0 : AuthM5B2TraceState S) (kVal jVal : ℕ) (kE : PrincipalEntry)
    (bE : SpkBundleEntry) (opkPk? : Option Bytes) (sec : Bytes) (msg : PreKeyMsg)
    {sr : AuthM5B2RecvSchedRes S}
    (hS : sr ∈ support (evalAuthM5B2RecvSchedule lazyB2 targetSrc sampRk P bs0 kVal jVal kE bE opkPk? sec msg)) :
    bs0.b2SrcRecs.Sublist sr.2.2.1 := by
  unfold evalAuthM5B2RecvSchedule at hS; dsimp only at hS
  cases hM : bs0.tr.mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kE.ikAPk bE.spkPk opkPk? bE.pqspkPk msg.hdr) with
  | some s =>
    rw [hM] at hS; dsimp only at hS
    split_ifs at hS
    · cases hSp : P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
      | none => rw [hSp, mem_support_pure_iff] at hS; simp [hS]
      | some sp =>
        rw [hSp] at hS; dsimp only at hS
        split_ifs at hS <;> (rw [mem_support_pure_iff] at hS; simp [hS])
    · rw [MonadAttach.mem_support_bind] at hS; rcases hS with ⟨_, _, hP⟩
      rw [mem_support_pure_iff] at hP; simp [hP]
  | none =>
    rw [hM] at hS; dsimp only at hS
    have hNonB2 : ∀ (hS' : sr ∈ support (do
        let (drKey, roCache') ← evalHkdfOrRo true P bs0.tr.mst.hyb.base.roCache sec
        let ((rk1, ck1_0), rootRoCache') ←
          evalRootKdfOrRo true P bs0.tr.mst.hyb.base.rootRoCache drKey.rootKey
            (P.x25519 bE.spkSk msg.ephAPk)
        let nonB2' := drKey.rootKey :: bs0.nonB2RootKeys
        let mkSeed := P.chainKdfSeed ck1_0
        let ck1_1 := P.chainKdfNext ck1_0
        match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
        | none =>
          return ((none, roCache', rootRoCache', bs0.tr.mst.idealRootCache, bs0.tr.mst.mkSaltCache),
            nonB2', bs0.b2SrcRecs, bs0.b2RootHitAtRec)
        | some (_pqrStB, spqrSalt?) =>
          let mk := P.deriveMsgKeys mkSeed spqrSalt?
          match P.aeadDec mk (firstMsgAD msg.hdr.ikAPk kE.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
          | none =>
            return ((none, roCache', rootRoCache', bs0.tr.mst.idealRootCache, bs0.tr.mst.mkSaltCache),
              nonB2', bs0.b2SrcRecs, bs0.b2RootHitAtRec)
          | some pt =>
            return ((some (drKey, rk1, ck1_1, pt), roCache', rootRoCache',
                bs0.tr.mst.idealRootCache, bs0.tr.mst.mkSaltCache),
              nonB2', bs0.b2SrcRecs, bs0.b2RootHitAtRec))),
        bs0.b2SrcRecs.Sublist sr.2.2.1 := by
      intro hS'
      rw [MonadAttach.mem_support_bind] at hS'; rcases hS' with ⟨⟨dk, _⟩, _, hS'⟩
      rw [MonadAttach.mem_support_bind] at hS'; rcases hS' with ⟨_, _, hS'⟩
      cases hSp : P.spqrInitRecv dk.pqrKey msg.pqRatchetMsg with
      | none => rw [hSp, mem_support_pure_iff] at hS'; simp [hS']
      | some sp =>
        rw [hSp] at hS'; dsimp only at hS'
        cases hDec : P.aeadDec _ _ msg.aeadCt <;> (rw [hDec, mem_support_pure_iff] at hS'; simp [hS'])
    cases hFP : findHonestPrincipal P bs0.tr.mst.hyb.base.principals msg.hdr.ikAPk with
    | none => rw [hFP] at hS; exact hNonB2 hS
    | some sp =>
      rw [hFP] at hS; dsimp only at hS
      by_cases hNC : (!sp.2.corrupted) = true
      · simp only [hNC, ↓reduceIte] at hS
        cases hRF : bs0.tr.mst.hyb.base.roCache.find? (fun (inp, _) => inp == sec) with
        | some p0 =>
          rw [hRF] at hS; dsimp only at hS; rw [pure_bind] at hS; dsimp only at hS
          cases lazyB2
          · simp only [Bool.false_eq_true, ↓reduceIte] at hS
            rw [MonadAttach.mem_support_bind] at hS; rcases hS with ⟨_, _, hS⟩
            rw [pure_bind, mem_support_pure_iff] at hS; simp [hS]
          · simp only [↓reduceIte, pure_bind, mem_support_pure_iff] at hS; simp [hS]
        | none =>
          rw [hRF] at hS; dsimp only at hS
          have hMissSub : ∀ (dk : DRKey),
              sr ∈ support (if lazyB2 = true then do
                let rootRoCache' ← pure bs0.tr.mst.hyb.base.rootRoCache
                pure ((none, (sec, dk) :: bs0.tr.mst.hyb.base.roCache, rootRoCache',
                    bs0.tr.mst.idealRootCache, bs0.tr.mst.mkSaltCache),
                  bs0.nonB2RootKeys,
                  (if true = true then
                    { srcSlot := bs0.recvCount, uIdx := sp.1, bKey := (kVal, jVal),
                      secrets := sec, rkStar := dk.rootKey } :: bs0.b2SrcRecs
                   else bs0.b2SrcRecs),
                  (if bs0.nonB2RootKeys.contains dk.rootKey = true then bs0.recvCount :: bs0.b2RootHitAtRec
                   else bs0.b2RootHitAtRec))
              else do
                let resRoot ← evalRootKdfOrRo true P bs0.tr.mst.hyb.base.rootRoCache
                  dk.rootKey (P.x25519 bE.spkSk msg.ephAPk)
                let rootRoCache' ← pure resRoot.2
                pure ((none, (sec, dk) :: bs0.tr.mst.hyb.base.roCache, rootRoCache',
                    bs0.tr.mst.idealRootCache, bs0.tr.mst.mkSaltCache),
                  bs0.nonB2RootKeys,
                  (if true = true then
                    { srcSlot := bs0.recvCount, uIdx := sp.1, bKey := (kVal, jVal),
                      secrets := sec, rkStar := dk.rootKey } :: bs0.b2SrcRecs
                   else bs0.b2SrcRecs),
                  (if bs0.nonB2RootKeys.contains dk.rootKey = true then bs0.recvCount :: bs0.b2RootHitAtRec
                   else bs0.b2RootHitAtRec))) →
              bs0.b2SrcRecs.Sublist sr.2.2.1 := by
            intro dk hM2
            cases lazyB2
            · simp only [Bool.false_eq_true, ↓reduceIte] at hM2
              rw [MonadAttach.mem_support_bind] at hM2; rcases hM2 with ⟨_, _, hM2⟩
              rw [pure_bind, mem_support_pure_iff] at hM2; rw [hM2]; exact List.sublist_cons_self _ _
            · simp only [↓reduceIte, pure_bind, mem_support_pure_iff] at hM2
              rw [hM2]; exact List.sublist_cons_self _ _
          by_cases hTgt : (targetSrc == some bs0.recvCount) = true
          · simp only [hTgt, ↓reduceIte] at hS
            rw [MonadAttach.mem_support_bind] at hS; rcases hS with ⟨rk, _, hS⟩
            rw [MonadAttach.mem_support_bind] at hS; rcases hS with ⟨ck, _, hS⟩
            rw [MonadAttach.mem_support_bind] at hS; rcases hS with ⟨pk, _, hS⟩
            rw [pure_bind, pure_bind] at hS; dsimp only at hS
            exact hMissSub { rootKey := rk, chainKey := ck, pqrKey := pk } hS
          · simp only [hTgt, Bool.false_eq_true, ↓reduceIte] at hS
            rw [MonadAttach.mem_support_bind] at hS; rcases hS with ⟨dk, _, hS⟩
            rw [pure_bind] at hS; dsimp only at hS; exact hMissSub dk hS
      · simp only [hNC, Bool.false_eq_true, ↓reduceIte] at hS; exact hNonB2 hS

private theorem isSrcPrinCorruptedAndUnlatched_mono_step {S : Setup} (b : QueryBudget)
    (P : Primitives) (lazyB2 : Bool) (targetSrc : Option ℕ) (sampRk : ProbComp Bytes)
    (srcSlot : ℕ) (q : AuthQuery S) (remT remRR remS remR : ℕ) (bs : AuthM5B2TraceState S)
    (hInv : AuthM5B2RunInv S b P (remT + 1) remRR remS remR bs)
    {x : AuthResponse × AuthM5B2TraceState S}
    (hx : x ∈ support (authM5B2StepCore lazyB2 targetSrc sampRk S P q bs))
    (hDead : isSrcPrinCorruptedAndUnlatched srcSlot bs = true) :
    isSrcPrinCorruptedAndUnlatched srcSlot x.2 = true := by
  unfold isSrcPrinCorruptedAndUnlatched at hDead ⊢
  rcases Bool.and_eq_true_iff.mp hDead with ⟨hNotLat, hAny⟩
  rcases List.any_eq_true.mp hAny with ⟨r0, hr0Mem, hr0Cond⟩
  rcases Bool.and_eq_true_iff.mp hr0Cond with ⟨hr0Slot, hr0Corr⟩
  cases hF0 : bs.tr.mst.hyb.base.principals.find? (fun (u, _) => u == r0.uIdx) with
  | none => rw [hF0] at hr0Corr; cases hr0Corr
  | some pu0 =>
    rw [hF0] at hr0Corr; dsimp only at hr0Corr
    rcases pu0 with ⟨u0Idx, u0E⟩
    have hu0Key : u0Idx = r0.uIdx :=
      beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == r0.uIdx) hF0)
    subst hu0Key
    have hu0Mem := List.mem_of_find?_eq_some hF0
    have hOfSame : ∀ {bs' : AuthM5B2TraceState S},
        bs'.tr.mst.hyb.base.principals = bs.tr.mst.hyb.base.principals →
        bs'.b2SrcHitLatched = bs.b2SrcHitLatched →
        bs.b2SrcRecs.Sublist bs'.b2SrcRecs →
        (!bs'.b2SrcHitLatched.contains srcSlot &&
          bs'.b2SrcRecs.any (fun r => r.srcSlot == srcSlot &&
            match bs'.tr.mst.hyb.base.principals.find? (fun (u, _) => u == r.uIdx) with
            | some (_, uE) => uE.corrupted | none => false)) = true := by
      intro bs' hP hL hS
      rw [hL, hP, hNotLat, Bool.true_and]
      refine List.any_eq_true.mpr ⟨r0, hS.subset hr0Mem, ?_⟩
      rw [hr0Slot, hF0]; exact hr0Corr
    cases q with
    | initPrin u =>
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG at hx
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
        pure_bind, bind_assoc] at hx
      by_cases h1 : (bs.tr.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind, mem_support_pure_iff] at hx
        rw [hx]; exact hOfSame rfl rfl (List.Sublist.refl _)
      · have h1F : (bs.tr.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val)) = false :=
          Bool.eq_false_iff.mpr h1
        simp only [h1F, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
          MonadAttach.mem_support_bind, mem_support_pure_iff] at hx
        rcases hx with ⟨sec, _, hEq⟩; rw [hEq]; dsimp only
        have hNe : (u.val == r0.uIdx) = false := by
          cases hC : (u.val == r0.uIdx)
          · rfl
          · exfalso
            have hA : bs.tr.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val) = true :=
              List.any_eq_true.mpr ⟨(r0.uIdx, u0E), hu0Mem, beq_iff_eq.mpr (beq_iff_eq.mp hC).symm⟩
            rw [h1F] at hA; cases hA
        rw [hNotLat, Bool.true_and]
        refine List.any_eq_true.mpr ⟨r0, hr0Mem, ?_⟩
        rw [hr0Slot, List.find?_cons]; dsimp only; rw [hNe, hF0]; exact hr0Corr
    | corruptIK u =>
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG at hx
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
        pure_bind, bind_assoc] at hx
      cases hFU : bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none =>
        rw [hFU, StateT.run_pure, pure_bind, mem_support_pure_iff] at hx
        rw [hx]; exact hOfSame rfl rfl (List.Sublist.refl _)
      | some pu =>
        rcases pu with ⟨uIdx, uEntry⟩
        have huK : uIdx = u.val :=
          beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == u.val) hFU)
        subst huK
        rw [hFU] at hx; dsimp only at hx
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
          mem_support_pure_iff] at hx
        rw [hx]; dsimp only
        have hNotInNewLat :
            (if (!uEntry.corrupted) = true then
              List.map (fun r => r.srcSlot)
                (List.filter (fun r => r.uIdx == u.val && bs.nonB2RootKeys.contains r.rkStar) bs.b2SrcRecs) ++
                bs.b2SrcHitLatched
             else bs.b2SrcHitLatched).contains srcSlot = false := by
          have hLatF : bs.b2SrcHitLatched.contains srcSlot = false := by
            cases hC : bs.b2SrcHitLatched.contains srcSlot <;> simp_all
          by_cases hNCu : (!uEntry.corrupted) = true
          · simp only [hNCu, ↓reduceIte]
            apply Bool.eq_false_iff.mpr; intro hIn
            rcases List.mem_append.mp (List.contains_iff_mem.mp hIn) with hL | hR
            · rcases List.mem_map.mp hL with ⟨r1, hr1Filt, hr1Slot⟩
              rcases List.mem_filter.mp hr1Filt with ⟨hr1Mem, hr1Pred⟩
              have hr1U : r1.uIdx = u.val := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hr1Pred).1
              have hSlotEq : r1.srcSlot = r0.srcSlot := hr1Slot.trans (beq_iff_eq.mp hr0Slot).symm
              have hEqR : r1 = r0 := by
                have hNd := hInv.b2SrcNodup
                generalize bs.b2SrcRecs = l at hNd hr1Mem hr0Mem
                induction l with
                | nil => nomatch hr1Mem
                | cons hd tl ih =>
                  rw [List.map_cons, List.nodup_cons] at hNd
                  rcases List.mem_cons.mp hr1Mem with rfl | hTl1 <;>
                  rcases List.mem_cons.mp hr0Mem with hEq2 | hTl2
                  · exact hEq2.symm
                  · exfalso; exact hNd.1 (List.mem_map.mpr ⟨r0, hTl2, hSlotEq.symm⟩)
                  · subst hEq2; exfalso; exact hNd.1 (List.mem_map.mpr ⟨r1, hTl1, hSlotEq⟩)
                  · exact ih hNd.2 hTl1 hTl2
              subst hEqR; rw [hr1U] at hF0; rw [hF0] at hFU
              injection hFU with hP; injection hP with _ hE; subst hE
              rw [hr0Corr] at hNCu; cases hNCu
            · rw [List.contains_iff_mem.mpr hR] at hLatF; cases hLatF
          · simp only [hNCu]; exact hLatF
        rw [hNotInNewLat, Bool.not_false, Bool.true_and]
        refine List.any_eq_true.mpr ⟨r0, hr0Mem, ?_⟩
        rw [hr0Slot, Bool.true_and]
        have hFindMap :
            (bs.tr.mst.hyb.base.principals.map (fun (idx, e) =>
              if idx == u.val then (idx, { e with corrupted := true }) else (idx, e))).find?
              (fun (u', _) => u' == r0.uIdx) =
            some (r0.uIdx, if r0.uIdx == u.val then { u0E with corrupted := true } else u0E) := by
          generalize bs.tr.mst.hyb.base.principals = l at hF0
          induction l with
          | nil => cases hF0
          | cons hd tl ih =>
            rcases hd with ⟨idx, e⟩
            rw [List.find?_cons] at hF0; dsimp only at hF0
            rw [List.map_cons, List.find?_cons]; dsimp only
            by_cases hI : (idx == r0.uIdx) = true
            · simp only [hI] at hF0; injection hF0 with hPair; injection hPair with hIdx hE
              subst hIdx; subst hE
              cases hU : (r0.uIdx == u.val) <;> simp only [hI, Bool.false_eq_true, ↓reduceIte]
            · have hIF : (idx == r0.uIdx) = false := Bool.eq_false_iff.mpr hI
              rw [hIF] at hF0
              cases hU : (idx == u.val) <;> simp only [hIF, Bool.false_eq_true, ↓reduceIte, ih hF0]
        rw [hFindMap]; dsimp only; split_ifs <;> first | rfl | exact hr0Corr
    | genSPK u j =>
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG at hx
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
        pure_bind, bind_assoc] at hx
      by_cases h1 : (bs.tr.mst.hyb.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind, mem_support_pure_iff] at hx
        rw [hx]; exact hOfSame rfl rfl (List.Sublist.refl _)
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hx
        cases hFU : bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
        | none =>
          rw [hFU, StateT.run_pure, pure_bind, mem_support_pure_iff] at hx
          rw [hx]; exact hOfSame rfl rfl (List.Sublist.refl _)
        | some pu =>
          rw [hFU] at hx
          simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
            StateT.run_pure, pure_bind, bind_assoc, MonadAttach.mem_support_bind,
            mem_support_pure_iff] at hx
          rcases hx with ⟨_, _, _, _, _, _, _, _, hEq⟩
          rw [hEq]; exact hOfSame rfl rfl (List.Sublist.refl _)
    | genOPK u j o =>
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG at hx
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
        pure_bind, bind_assoc] at hx
      by_cases h1 : (bs.tr.mst.hyb.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind, mem_support_pure_iff] at hx
        rw [hx]; exact hOfSame rfl rfl (List.Sublist.refl _)
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
          MonadAttach.mem_support_bind, mem_support_pure_iff] at hx
        rcases hx with ⟨_, _, hEq⟩; rw [hEq]; exact hOfSame rfl rfl (List.Sublist.refl _)
    | sendOPK u i bundle m0 m1 =>
      unfold authM5B2StepCore at hx; dsimp only at hx
      by_cases hOpt : bundle.opkB?.isNone = true
      · simp only [hOpt, ↓reduceIte, mem_support_pure_iff] at hx
        rw [hx]; exact hOfSame rfl rfl (List.Sublist.refl _)
      · simp only [hOpt, Bool.false_eq_true, ↓reduceIte] at hx
        rcases authM5B2SendStep_pres_src_fields P (.sendOPK u i) u bundle m0 m1 bs hx with ⟨hP, hL, hS⟩
        exact hOfSame hP hL (by rw [hS])
    | sendNoOPK u i bundle m0 m1 =>
      unfold authM5B2StepCore at hx; dsimp only at hx
      by_cases hOpt : bundle.opkB?.isSome = true
      · simp only [hOpt, ↓reduceIte, mem_support_pure_iff] at hx
        rw [hx]; exact hOfSame rfl rfl (List.Sublist.refl _)
      · simp only [hOpt, Bool.false_eq_true, ↓reduceIte] at hx
        rcases authM5B2SendStep_pres_src_fields P (.sendNoOPK u i) u bundle m0 m1 bs hx with ⟨hP, hL, hS⟩
        exact hOfSame hP hL (by rw [hS])
    | recvOPK k j o msg =>
      unfold authM5B2StepCore at hx; dsimp only at hx
      by_cases h1 : (!(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
          msg.hdr.opkId? == some (UInt32.ofNat o.val) && msg.hdr.ikAPk.length == 32 &&
          msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)) = true
      · simp only [h1, ↓reduceIte, mem_support_pure_iff] at hx; rw [hx]; exact hOfSame rfl rfl (List.Sublist.refl _)
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at hx
      by_cases h2 : bs.tr.mst.hyb.base.usedRecvOPK.contains (k.val, j.val, o.val) = true
      · simp only [h2, ↓reduceIte, mem_support_pure_iff] at hx; rw [hx]; exact hOfSame rfl rfl (List.Sublist.refl _)
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at hx
      by_cases h3 : (!koskSenderOk P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.advKeys msg.hdr.ikAPk) = true
      · simp only [h3, ↓reduceIte, mem_support_pure_iff] at hx; rw [hx]; exact hOfSame rfl rfl (List.Sublist.refl _)
      simp only [h3, Bool.false_eq_true, ↓reduceIte] at hx
      cases hFK : bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
      | none => rw [hFK, mem_support_pure_iff] at hx; rw [hx]; exact hOfSame rfl rfl (List.Sublist.refl _)
      | some pk =>
        rw [hFK] at hx
        cases hFB : bs.tr.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
        | none => rw [hFB, mem_support_pure_iff] at hx; rw [hx]; exact hOfSame rfl rfl (List.Sublist.refl _)
        | some pb =>
          rw [hFB] at hx
          cases hFO : bs.tr.mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
          | none => rw [hFO, mem_support_pure_iff] at hx; rw [hx]; exact hOfSame rfl rfl (List.Sublist.refl _)
          | some po =>
            rw [hFO] at hx; dsimp only at hx
            by_cases h4 : po.2.consumed = true
            · simp only [h4, ↓reduceIte, mem_support_pure_iff] at hx
              rw [hx]
              exact hOfSame rfl rfl (List.Sublist.refl _)
            simp only [h4, Bool.false_eq_true, ↓reduceIte] at hx
            by_cases h5 : (!(checkAndMarkKyberBaseKeySeen bs.tr.mst.hyb.base.seenKyberBaseKeys k.val
                msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
                !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk) = true
            · simp only [h5, ↓reduceIte, mem_support_pure_iff] at hx
              rw [hx]
              exact hOfSame rfl rfl (List.Sublist.refl _)
            simp only [h5, Bool.false_eq_true, ↓reduceIte] at hx
            cases hDec : P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
            | none => rw [hDec, mem_support_pure_iff] at hx; rw [hx]; exact hOfSame rfl rfl (List.Sublist.refl _)
            | some ss =>
              rw [hDec] at hx; dsimp only at hx
              rw [MonadAttach.mem_support_bind] at hx
              rcases hx with ⟨⟨schedRes, nonB2', b2Src', b2Hit'⟩, hSr, hPure⟩
              rw [mem_support_pure_iff] at hPure; rw [hPure]
              refine hOfSame ?_ rfl (evalAuthM5B2RecvSchedule_b2SrcRecs_sublist lazyB2 targetSrc sampRk P _ _ _ _ _ _ _ _ hSr)
              dsimp only; rcases schedRes with ⟨res?, _, _, _, _⟩
              unfold finishAuthM5RecvOPK; dsimp only
              cases res? with
              | none => rfl
              | some _ =>
                cases findHonestPrincipal P bs.tr.mst.hyb.base.principals msg.hdr.ikAPk with
                | none => rfl
                | some sp => dsimp only; cases (!sp.2.corrupted) <;> rfl
    | recvNoOPK k j l msg =>
      unfold authM5B2StepCore at hx; dsimp only at hx
      by_cases h1 : (!(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
          msg.hdr.opkId? == none && msg.hdr.ikAPk.length == 32 &&
          msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)) = true
      · simp only [h1, ↓reduceIte, mem_support_pure_iff] at hx; rw [hx]; exact hOfSame rfl rfl (List.Sublist.refl _)
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at hx
      by_cases h2 : bs.tr.mst.hyb.base.usedRecvNoOPK.contains (k.val, j.val, l.val) = true
      · simp only [h2, ↓reduceIte, mem_support_pure_iff] at hx; rw [hx]; exact hOfSame rfl rfl (List.Sublist.refl _)
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at hx
      by_cases h3 : (!koskSenderOk P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.advKeys msg.hdr.ikAPk) = true
      · simp only [h3, ↓reduceIte, mem_support_pure_iff] at hx; rw [hx]; exact hOfSame rfl rfl (List.Sublist.refl _)
      simp only [h3, Bool.false_eq_true, ↓reduceIte] at hx
      cases hFK : bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
      | none => rw [hFK, mem_support_pure_iff] at hx; rw [hx]; exact hOfSame rfl rfl (List.Sublist.refl _)
      | some pk =>
        rw [hFK] at hx
        cases hFB : bs.tr.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
        | none => rw [hFB, mem_support_pure_iff] at hx; rw [hx]; exact hOfSame rfl rfl (List.Sublist.refl _)
        | some pb =>
          rw [hFB] at hx; dsimp only at hx
          by_cases h5 : (!(checkAndMarkKyberBaseKeySeen bs.tr.mst.hyb.base.seenKyberBaseKeys k.val
              msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
              !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk) = true
          · simp only [h5, ↓reduceIte, mem_support_pure_iff] at hx; rw [hx]; exact hOfSame rfl rfl (List.Sublist.refl _)
          simp only [h5, Bool.false_eq_true, ↓reduceIte] at hx
          cases hDec : P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
          | none => rw [hDec, mem_support_pure_iff] at hx; rw [hx]; exact hOfSame rfl rfl (List.Sublist.refl _)
          | some ss =>
            rw [hDec] at hx; dsimp only at hx
            rw [MonadAttach.mem_support_bind] at hx
            rcases hx with ⟨⟨schedRes, nonB2', b2Src', b2Hit'⟩, hSr, hPure⟩
            rw [mem_support_pure_iff] at hPure; rw [hPure]
            refine hOfSame ?_ rfl (evalAuthM5B2RecvSchedule_b2SrcRecs_sublist lazyB2 targetSrc sampRk P _ _ _ _ _ _ _ _ hSr)
            dsimp only; rcases schedRes with ⟨res?, _, _, _, _⟩
            unfold finishAuthM5RecvNoOPK; dsimp only
            cases res? with
            | none => rfl
            | some _ =>
              cases findHonestPrincipal P bs.tr.mst.hyb.base.principals msg.hdr.ikAPk with
              | none => rfl
              | some sp => dsimp only; cases (!sp.2.corrupted) <;> rfl
    | roQuery secrets =>
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG at hx
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
        StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set,
        StateT.run_pure, pure_bind, bind_assoc, MonadAttach.mem_support_bind,
        mem_support_pure_iff] at hx
      rcases hx with ⟨_, _, hEq⟩; rw [hEq]; exact hOfSame rfl rfl (List.Sublist.refl _)
    | roRootQuery rk dh =>
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG at hx
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
        StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set,
        StateT.run_pure, pure_bind, bind_assoc, MonadAttach.mem_support_bind,
        mem_support_pure_iff] at hx
      rcases hx with ⟨_, _, hEq⟩; rw [hEq]; exact hOfSame rfl rfl (List.Sublist.refl _)
    | registerKey sk =>
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG at hx
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
        pure_bind, bind_assoc] at hx
      cases hReg : registerAdvKey P bs.tr.mst.hyb.base.advKeys sk with
      | none =>
        rw [hReg, StateT.run_pure, pure_bind, mem_support_pure_iff] at hx
        rw [hx]; exact hOfSame rfl rfl (List.Sublist.refl _)
      | some p =>
        rw [hReg] at hx; dsimp only at hx
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
          mem_support_pure_iff] at hx
        rw [hx]; exact hOfSame rfl rfl (List.Sublist.refl _)
    | revealDhSecrets =>
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG at hx
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
        StateT.run_pure, pure_bind, mem_support_pure_iff] at hx
      rw [hx]; exact hOfSame rfl rfl (List.Sublist.refl _)

private theorem evalDist_sim2_eq_one_of_win2 {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (srcSlot : ℕ) (rkStar rkZero : Bytes)
    {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
    (remT remRR remS remR : ℕ) (bs2 : AuthM5B2TraceState S)
    (hT : OracleComp.IsQueryBoundP oa (fun q => isGameQuery q = true) remT)
    (hRR : OracleComp.IsQueryBoundP oa (isAuthRoRootQuery (S := S)) remRR)
    (hS : OracleComp.IsQueryBoundP oa (isAuthSendQuery (S := S)) remS)
    (hR : OracleComp.IsQueryBoundP oa (isAuthRecvQuery (S := S)) remR)
    (hInv2 : AuthM5B2RunInv S b P remT remRR remS remR bs2)
    (hWin : win2M5B2 rkStar bs2 = true) :
    𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (AuthM5B2TraceState S) ProbComp) +
        pqxdhAuthM5B2ImplCore true (some srcSlot) (pure rkZero) S P) oa).run bs2 >>=
      fun p => pure (win2M5B2 rkStar p.2)] {true} = 1 := by
  refine evalDist_bind_true_eq_one_of_support _ _ (fun y hy => ?_)
  have hSub := (simulateQ_authM5B2ImplCore_preserves_inv b P hP true (some srcSlot) (pure rkZero)
    oa remT remRR remS remR bs2 hT hRR hS hR hInv2 y hy).2.1
  have hW : win2M5B2 rkStar y.2 = true :=
    List.contains_iff_mem.mpr (hSub.subset (List.contains_iff_mem.mp hWin))
  simp [hW]

/-! ## Section 3: Two-phase coupling invariant `AgreeOffSrcRk` & step preservation -/

/-- Synchronisation invariant between `impl1` (`pure rkStar`) and `impl2` (`pure rkZero`)
    prior to `dead1` or `win2`. -/
@[expose] def AgreeOffSrcRk {S : Setup} (srcSlot : ℕ) (rkStar rkZero : Bytes)
    (bs1 bs2 : AuthM5B2TraceState S) : Prop :=
  bs1.b2SrcHitLatched.contains srcSlot = false ∧
  bs1.recvCount = bs2.recvCount ∧
  bs1.nonB2RootKeys = bs2.nonB2RootKeys ∧
  bs1.tr.advRoLog = bs2.tr.advRoLog ∧
  bs1.tr.sendRecs = bs2.tr.sendRecs ∧
  bs1.tr.respRecs = bs2.tr.respRecs ∧
  bs1.tr.latchedDh1 = bs2.tr.latchedDh1 ∧
  bs1.tr.mst.idealRootCache = bs2.tr.mst.idealRootCache ∧
  bs1.tr.mst.mkSaltCache = bs2.tr.mst.mkSaltCache ∧
  bs1.tr.mst.hyb.initKemRecs = bs2.tr.mst.hyb.initKemRecs ∧
  bs1.tr.mst.hyb.recvKemRecs = bs2.tr.mst.hyb.recvKemRecs ∧
  bs1.tr.mst.hyb.idealSessions = bs2.tr.mst.hyb.idealSessions ∧
  bs2.tr.mst.hyb.base = { bs1.tr.mst.hyb.base with roCache := bs2.tr.mst.hyb.base.roCache } ∧
  ((bs1.tr.mst.hyb.base.roCache = bs2.tr.mst.hyb.base.roCache ∧
    ∀ r ∈ bs1.b2SrcRecs, r.srcSlot ≠ srcSlot) ∨
   (∃ (sr : AuthM5B2SrcRec) (dkBase : DRKey),
      sr.srcSlot = srcSlot ∧
      sr.rkStar = rkStar ∧
      dkBase.rootKey = rkStar ∧
      sr ∈ bs1.b2SrcRecs ∧
      (∀ r ∈ bs1.b2SrcRecs, r.srcSlot = srcSlot → r = sr) ∧
      (∀ s, s ≠ sr.secrets →
        bs1.tr.mst.hyb.base.roCache.find? (fun (inp, _) => inp == s) =
        bs2.tr.mst.hyb.base.roCache.find? (fun (inp, _) => inp == s)) ∧
      bs1.tr.mst.hyb.base.roCache.find? (fun (inp, _) => inp == sr.secrets) =
        some (sr.secrets, dkBase) ∧
      bs2.tr.mst.hyb.base.roCache.find? (fun (inp, _) => inp == sr.secrets) =
        some (sr.secrets, { dkBase with rootKey := rkZero })))

private theorem agreeOffSrcRk_empty (S : Setup) (srcSlot : ℕ) (rkStar rkZero : Bytes) (secb : Bool) :
    AgreeOffSrcRk srcSlot rkStar rkZero (AuthM5B2TraceState.empty S secb)
      (AuthM5B2TraceState.empty S secb) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   Or.inl ⟨rfl, fun _ h => by cases h⟩⟩

private theorem obs1M5B2_eq_false_of_agree_not_win2 {S : Setup} (b : QueryBudget) (P : Primitives)
    (srcSlot : ℕ) (rkStar rkZero : Bytes) {bs1 bs2 : AuthM5B2TraceState S}
    (hWinF : win2M5B2 rkStar bs2 = false)
    (hAg : AgreeOffSrcRk srcSlot rkStar rkZero bs1 bs2) :
    obs1M5B2 b P srcSlot bs1 = false := by
  rcases hAg with ⟨hLatF, _, hNbEq, _, _, _, _, _, _, _, _, _, _, hPhase⟩
  have hHitF : badRootHitB2FromSrc srcSlot bs1 = false := by
    unfold badRootHitB2FromSrc
    rw [hLatF, Bool.false_or]
    apply List.any_eq_false.mpr
    intro r hrMem
    rcases hPhase with ⟨_, hNoSrc⟩ | ⟨sr, _, _, hSrRk, _, _, hUniq, _, _, _⟩
    · have hNe : (r.srcSlot == srcSlot) = false := beq_eq_false_iff_ne.mpr (hNoSrc r hrMem)
      simp [hNe]
    · by_cases hSl : (r.srcSlot == srcSlot) = true
      · have hEqR : r = sr := hUniq r hrMem (beq_iff_eq.mp hSl)
        subst hEqR
        have hNotIn : bs1.nonB2RootKeys.contains rkStar = false := by
          rw [hNbEq]; exact hWinF
        simp only [hSrRk, hNotIn, Bool.and_false, Bool.false_eq_true, not_false_eq_true]
      · have hSlF : (r.srcSlot == srcSlot) = false := Bool.eq_false_iff.mpr hSl
        simp [hSlF]
  unfold obs1M5B2; simp [hHitF]

/-- Helper: in Phase 1 with `dead1 = false`, the source sender `sr.uIdx` is uncorrupted. -/
private theorem srcPrin_uncorrupted_of_not_dead1 {S : Setup} (b : QueryBudget) (P : Primitives)
    (srcSlot : ℕ) {bs1 : AuthM5B2TraceState S} {sr : AuthM5B2SrcRec}
    (hDeadF : dead1M5B2 b P srcSlot bs1 = false)
    (hLatF : bs1.b2SrcHitLatched.contains srcSlot = false)
    (hSrSlot : sr.srcSlot = srcSlot) (hSrMem : sr ∈ bs1.b2SrcRecs) :
    ∀ uE, bs1.tr.mst.hyb.base.principals.find? (fun (u, _) => u == sr.uIdx) = some (sr.uIdx, uE) →
      (!uE.corrupted) = true := by
  intro uE hFind
  have hUnlatF : isSrcPrinCorruptedAndUnlatched srcSlot bs1 = false := by
    unfold dead1M5B2 at hDeadF; exact (Bool.or_eq_false_iff.mp hDeadF).2
  unfold isSrcPrinCorruptedAndUnlatched at hUnlatF
  rw [hLatF, Bool.not_false, Bool.true_and] at hUnlatF
  have hF := List.any_eq_false.mp hUnlatF sr hSrMem
  rw [beq_iff_eq.mpr hSrSlot, Bool.true_and, hFind] at hF; dsimp only at hF
  cases hC : uE.corrupted
  · rfl
  · exfalso; exact hF hC

/-- Helper: `AgreeOffSrcRk` implies identical `roCache.find?` off `sr.secrets`, and `roCache`
    lookup-preservation when prepending the same `(secrets, dk)` to both sides. -/
private theorem roCache_find_cons_agree {ro1 ro2 : List (Bytes × DRKey)} {srSec secrets : Bytes}
    {dkBase dk : DRKey} {rkZero : Bytes}
    (hNe : secrets ≠ srSec)
    (hOff : ∀ s, s ≠ srSec →
      ro1.find? (fun (inp, _) => inp == s) = ro2.find? (fun (inp, _) => inp == s))
    (h1 : ro1.find? (fun (inp, _) => inp == srSec) = some (srSec, dkBase))
    (h2 : ro2.find? (fun (inp, _) => inp == srSec) = some (srSec, { dkBase with rootKey := rkZero })) :
    (∀ s, s ≠ srSec →
      ((secrets, dk) :: ro1).find? (fun (inp, _) => inp == s) =
      ((secrets, dk) :: ro2).find? (fun (inp, _) => inp == s)) ∧
    ((secrets, dk) :: ro1).find? (fun (inp, _) => inp == srSec) = some (srSec, dkBase) ∧
    ((secrets, dk) :: ro2).find? (fun (inp, _) => inp == srSec) =
      some (srSec, { dkBase with rootKey := rkZero }) := by
  refine ⟨fun s hs => ?_, ?_, ?_⟩
  · rw [List.find?_cons, List.find?_cons]; dsimp only
    cases (secrets == s)
    · exact hOff s hs
    · rfl
  · rw [List.find?_cons]; dsimp only
    rw [beq_eq_false_iff_ne.mpr hNe]; exact h1
  · rw [List.find?_cons]; dsimp only
    rw [beq_eq_false_iff_ne.mpr hNe]; exact h2

/-- Helper: `finishAuthM5Send` preserves `base2' = { base1' with roCache := roCache2' }` and all
    other fields when starting from `AgreeOffSrcRk`. -/
private theorem finishAuthM5Send_agree_step {S : Setup} (P : Primitives)
    (srcSlot : ℕ) (rkStar rkZero : Bytes)
    {bs1 bs2 : AuthM5B2TraceState S}
    (hAg : AgreeOffSrcRk srcSlot rkStar rkZero bs1 bs2)
    (sid : SessionId S) (uEntry : PrincipalEntry) (isFreshPeer isIdealSend : Bool)
    (bundle : PreKeyBundleInput) (m0 m1 ekASk ekAPk ss kemCt ephASk ephAPk : Bytes)
    (spkHon opkHon pqspkHon : Bool) (drKey : DRKey) (rk1 ck1_0 mkSeed ck1_1 : Bytes)
    (spqrSalt? : Option Bytes) (pqRatchetMsg : Bytes) (mk : MessageKeys)
    (ad aeadCt msgPlain : Bytes)
    (roCache1' roCache2' : List (Bytes × DRKey))
    (rootRoCache' : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (sendRecs' : List (Nat × Bytes)) (nonB2' : List Bytes)
    (hPhase' :
      (roCache1' = roCache2' ∧ ∀ r ∈ bs1.b2SrcRecs, r.srcSlot ≠ srcSlot) ∨
      (∃ (sr : AuthM5B2SrcRec) (dkBase : DRKey),
        sr.srcSlot = srcSlot ∧ sr.rkStar = rkStar ∧ dkBase.rootKey = rkStar ∧
        sr ∈ bs1.b2SrcRecs ∧ (∀ r ∈ bs1.b2SrcRecs, r.srcSlot = srcSlot → r = sr) ∧
        (∀ s, s ≠ sr.secrets →
          roCache1'.find? (fun (inp, _) => inp == s) = roCache2'.find? (fun (inp, _) => inp == s)) ∧
        roCache1'.find? (fun (inp, _) => inp == sr.secrets) = some (sr.secrets, dkBase) ∧
        roCache2'.find? (fun (inp, _) => inp == sr.secrets) =
          some (sr.secrets, { dkBase with rootKey := rkZero }))) :
    let fin1 := finishAuthM5Send P sid uEntry
      (findHonestPrincipal P bs1.tr.mst.hyb.base.principals bundle.ikB)
      isFreshPeer isIdealSend bundle m0 m1 ekASk ekAPk ss kemCt ephASk ephAPk
      spkHon opkHon pqspkHon drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg
      mk ad aeadCt msgPlain roCache1' rootRoCache' bs1.tr.mst
    let fin2 := finishAuthM5Send P sid uEntry
      (findHonestPrincipal P bs2.tr.mst.hyb.base.principals bundle.ikB)
      isFreshPeer isIdealSend bundle m0 m1 ekASk ekAPk ss kemCt ephASk ephAPk
      spkHon opkHon pqspkHon drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg
      mk ad aeadCt msgPlain roCache2' rootRoCache' bs2.tr.mst
    fin1.1 = fin2.1 ∧
    AgreeOffSrcRk srcSlot rkStar rkZero
      { bs1 with tr := { bs1.tr with mst := fin1.2, sendRecs := sendRecs' }, nonB2RootKeys := nonB2' }
      { bs2 with tr := { bs2.tr with mst := fin2.2, sendRecs := sendRecs' }, nonB2RootKeys := nonB2' } := by
  rcases hAg with ⟨hLatF, hRc, hNb, hAdvRo, hSnd, hRsp, hLatD, hIrc, hMkc, hInit, hRecv, hIdl, hBase, _⟩
  dsimp only
  unfold finishAuthM5Send; dsimp only
  rw [hBase, hIrc, hMkc, hInit, hRecv, hIdl]
  cases findHonestPrincipal P bs1.tr.mst.hyb.base.principals bundle.ikB <;> cases bundle.opkB? <;>
    exact ⟨rfl, hLatF, hRc, rfl, hAdvRo, rfl, hRsp, hLatD, rfl, rfl, rfl, rfl, rfl, rfl, hPhase'⟩

/-- Step-level continuation coupling for the 8 non-send/non-recv queries. -/
private theorem authM5B2StepCore_coupling_basic_le {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (srcSlot : ℕ) (rkStar rkZero : Bytes)
    (q : AuthQuery S) (remT remRR remS remR : ℕ)
    (bs1 bs2 : AuthM5B2TraceState S)
    (hInv1 : AuthM5B2RunInv S b P (remT + 1) remRR remS remR bs1)
    (hInv2 : AuthM5B2RunInv S b P (remT + 1) remRR remS remR bs2)
    (hRoRootPos : isAuthRoRootQuery (.inr q) → 0 < remRR)
    (hSendPos : isAuthSendQuery (.inr q) → 0 < remS)
    (hRecvPos : isAuthRecvQuery (.inr q) → 0 < remR)
    (hDead1F : dead1M5B2 b P srcSlot bs1 = false)
    (hWin2F : win2M5B2 rkStar bs2 = false)
    (hAg : AgreeOffSrcRk srcSlot rkStar rkZero bs1 bs2)
    (cont1 cont2 : AuthResponse × AuthM5B2TraceState S → ProbComp Bool)
    (hDispatch : ∀ r bs1' bs2',
      (r, bs1') ∈ support (authM5B2StepCore true (some srcSlot) (pure rkStar) S P q bs1) →
      (r, bs2') ∈ support (authM5B2StepCore true (some srcSlot) (pure rkZero) S P q bs2) →
      AgreeOffSrcRk srcSlot rkStar rkZero bs1' bs2' →
      𝒟[cont1 (r, bs1')] {true} ≤ 𝒟[cont2 (r, bs2')] {true})
    (hKillLhs :
      (∀ x ∈ support (authM5B2StepCore true (some srcSlot) (pure rkStar) S P q bs1),
        dead1M5B2 b P srcSlot x.2 = true) →
      𝒟[authM5B2StepCore true (some srcSlot) (pure rkStar) S P q bs1 >>= cont1] {true} ≤
      𝒟[authM5B2StepCore true (some srcSlot) (pure rkZero) S P q bs2 >>= cont2] {true})
    (hBasic : match q with
      | .sendOPK .. | .sendNoOPK .. | .recvOPK .. | .recvNoOPK .. => False
      | _ => True) :
    𝒟[authM5B2StepCore true (some srcSlot) (pure rkStar) S P q bs1 >>= cont1] {true} ≤
    𝒟[authM5B2StepCore true (some srcSlot) (pure rkZero) S P q bs2 >>= cont2] {true} := by
  rcases hAg with ⟨hLatF, hRc, hNb, hAdvRo, hSnd, hRsp, hLatD, hIrc, hMkc, hInit, hRecv, hIdl, hBase, hPhase⟩
  have hAgSelf : AgreeOffSrcRk srcSlot rkStar rkZero bs1 bs2 :=
    ⟨hLatF, hRc, hNb, hAdvRo, hSnd, hRsp, hLatD, hIrc, hMkc, hInit, hRecv, hIdl, hBase, hPhase⟩
  cases q with
  | initPrin u =>
    have hStep1 : authM5B2StepCore true (some srcSlot) (pure rkStar) S P (.initPrin u) bs1 =
        (if bs1.tr.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val) then
           pure (.noneResp, bs1)
         else do
           let secIKA0 ← sampleScalar32
           let ikAPk := P.x25519Base secIKA0
           let entry : PrincipalEntry := {
             secIKA0 := secIKA0, ikAPk := ikAPk, secIKAsign := secIKA0, ikSignPk := ikAPk,
             corrupted := false }
           pure (.initPrinResp ikAPk ikAPk,
             { bs1 with tr := { bs1.tr with mst := { bs1.tr.mst with hyb := { bs1.tr.mst.hyb with
               base := { bs1.tr.mst.hyb.base with
                 principals := (u.val, entry) :: bs1.tr.mst.hyb.base.principals } } } } })) := by
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
        pure_bind, bind_assoc]
      split_ifs
      · simp [StateT.run_pure]
      · simp [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set]
    have hStep2 : authM5B2StepCore true (some srcSlot) (pure rkZero) S P (.initPrin u) bs2 =
        (if bs1.tr.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val) then
           pure (.noneResp, bs2)
         else do
           let secIKA0 ← sampleScalar32
           let ikAPk := P.x25519Base secIKA0
           let entry : PrincipalEntry := {
             secIKA0 := secIKA0, ikAPk := ikAPk, secIKAsign := secIKA0, ikSignPk := ikAPk,
             corrupted := false }
           pure (.initPrinResp ikAPk ikAPk,
             { bs2 with tr := { bs2.tr with mst := { bs2.tr.mst with hyb := { bs2.tr.mst.hyb with
               base := { bs2.tr.mst.hyb.base with
                 principals := (u.val, entry) :: bs2.tr.mst.hyb.base.principals } } } } })) := by
      have hPrinEq : bs2.tr.mst.hyb.base.principals = bs1.tr.mst.hyb.base.principals := by rw [hBase]
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
        pure_bind, bind_assoc]
      rw [hPrinEq]
      split_ifs
      · simp [StateT.run_pure]
      · simp [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set]
    rw [hStep1, hStep2]
    by_cases h1 : (bs1.tr.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val)) = true
    · simp only [h1, ↓reduceIte, pure_bind]
      exact hDispatch .noneResp bs1 bs2
        (by rw [hStep1]; simp only [h1, ↓reduceIte, mem_support_pure_iff])
        (by rw [hStep2]; simp only [h1, ↓reduceIte, mem_support_pure_iff]) hAgSelf
    · have h1F : (bs1.tr.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val)) = false :=
        Bool.eq_false_iff.mpr h1
      simp only [h1F, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
      refine evalDist_bind_true_le_of_support sampleScalar32 _ _ (fun sec hSec => ?_)
      exact hDispatch _ _ _
        (by rw [hStep1]; simp only [h1F, Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind]
            exact ⟨sec, hSec, by simp⟩)
        (by rw [hStep2]; simp only [h1F, Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind]
            exact ⟨sec, hSec, by simp⟩)
        ⟨hLatF, hRc, hNb, hAdvRo, hSnd, hRsp, hLatD, hIrc, hMkc, hInit, hRecv, hIdl,
         by dsimp only; rw [hBase], hPhase⟩
  | corruptIK u =>
    unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      pure_bind, bind_assoc]
    have hFindEq : bs2.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) =
        bs1.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) := by rw [hBase]
    have hLatchEq :
        latchDh1M5ForPrincipal S P u.val bs2.tr.mst.hyb.base bs2.tr.advRoLog bs2.tr.sendRecs
          bs2.tr.respRecs bs2.tr.latchedDh1 =
        latchDh1M5ForPrincipal S P u.val bs1.tr.mst.hyb.base bs1.tr.advRoLog bs1.tr.sendRecs
          bs1.tr.respRecs bs1.tr.latchedDh1 := by
      unfold latchDh1M5ForPrincipal badAuthM5Dh1At
      rw [hBase, hAdvRo, hSnd, hRsp, hLatD]
    cases hFU : bs1.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none =>
      rw [hFindEq, hFU, StateT.run_pure, pure_bind]
      let l1 := latchDh1M5ForPrincipal S P u.val bs1.tr.mst.hyb.base bs1.tr.advRoLog bs1.tr.sendRecs
        bs1.tr.respRecs bs1.tr.latchedDh1
      let l2 := latchDh1M5ForPrincipal S P u.val bs2.tr.mst.hyb.base bs2.tr.advRoLog bs2.tr.sendRecs
        bs2.tr.respRecs bs2.tr.latchedDh1
      have hSup1 : (.noneResp, { bs1 with tr := { bs1.tr with latchedDh1 := l1 } }) ∈
          support (authM5B2StepCore true (some srcSlot) (pure rkStar) S P (.corruptIK u) bs1) := by
        unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
        simp [StateT.run_bind, StateT.run_get, StateT.run_pure, hFU, l1]
      have hSup2 : (.noneResp, { bs2 with tr := { bs2.tr with latchedDh1 := l2 } }) ∈
          support (authM5B2StepCore true (some srcSlot) (pure rkZero) S P (.corruptIK u) bs2) := by
        unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
        simp [StateT.run_bind, StateT.run_get, StateT.run_pure, hFindEq, hFU, l2]
      exact hDispatch _ _ _ hSup1 hSup2
        ⟨hLatF, hRc, hNb, hAdvRo, hSnd, hRsp, hLatchEq.symm, hIrc, hMkc, hInit, hRecv, hIdl,
         hBase, hPhase⟩
    | some pu =>
      rcases pu with ⟨uIdx, uEntry⟩
      rw [hFindEq, hFU]; dsimp only
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
      have hNotInLat' :
          (if (!uEntry.corrupted) = true then
            List.map (fun r => r.srcSlot)
              (List.filter (fun r => r.uIdx == u.val && bs1.nonB2RootKeys.contains r.rkStar) bs1.b2SrcRecs) ++
              bs1.b2SrcHitLatched
           else bs1.b2SrcHitLatched).contains srcSlot = false := by
        by_cases hNCu : (!uEntry.corrupted) = true
        · simp only [hNCu, ↓reduceIte]
          apply Bool.eq_false_iff.mpr; intro hIn
          rcases List.mem_append.mp (List.contains_iff_mem.mp hIn) with hL | hR
          · rcases List.mem_map.mp hL with ⟨r1, hr1F, hr1S⟩
            rcases List.mem_filter.mp hr1F with ⟨hr1Mem, hr1Pred⟩
            have hr1Rk := (Bool.and_eq_true_iff.mp hr1Pred).2
            rcases hPhase with ⟨_, hNoSrc⟩ | ⟨sr, _, _, hSrRk, _, _, hUniq, _, _, _⟩
            · exact hNoSrc r1 hr1Mem hr1S
            · have hEqR : r1 = sr := hUniq r1 hr1Mem hr1S
              subst hEqR; rw [hSrRk, hNb] at hr1Rk
              unfold win2M5B2 at hWin2F; rw [hWin2F] at hr1Rk; cases hr1Rk
          · rw [List.contains_iff_mem.mpr hR] at hLatF; cases hLatF
        · simp only [hNCu]; exact hLatF
      exact hDispatch _ _ _
        (by unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
            simp [StateT.run_bind, StateT.run_get, StateT.run_set, hFU])
        (by unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
            simp [StateT.run_bind, StateT.run_get, StateT.run_set, hFindEq, hFU])
        ⟨hNotInLat', hRc, hNb, hAdvRo, hSnd, hRsp, hLatchEq.symm, hIrc, hMkc, hInit, hRecv, hIdl,
         by dsimp only; rw [hBase], hPhase⟩
  | genSPK u j =>
    have hStepEq : ∀ (samp : ProbComp Bytes) (bs : AuthM5B2TraceState S),
        authM5B2StepCore true (some srcSlot) samp S P (.genSPK u j) bs =
        (if bs.tr.mst.hyb.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) then
           pure (.noneResp, bs)
         else match bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
         | none => pure (.noneResp, bs)
         | some (_, uEntry) => do
           let spkSk ← sampleScalar32
           let spkPk := P.x25519Base spkSk
           let rSpk ← sampleRandom64
           let spkSig := P.sigSign uEntry.secIKAsign (encodeEC spkPk) rSpk
           let (pqspkPk, pqspkSk) ← sampleKemKeyGen P
           let rPq ← sampleRandom64
           let pqspkSig := P.sigSign uEntry.secIKAsign (encodeKEM pqspkPk) rPq
           let bEntry : SpkBundleEntry := {
             spkSk := spkSk, spkPk := spkPk, spkSig := spkSig,
             pqspkSk := pqspkSk, pqspkPk := pqspkPk, pqspkSig := pqspkSig }
           pure (.bundleResp {
               ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk, spkSig := spkSig,
               opkB? := none, pqspkId := UInt32.ofNat j.val, pqspkB := pqspkPk, pqspkSig := pqspkSig },
             { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := { bs.tr.mst.hyb with
               base := { bs.tr.mst.hyb.base with
                 spkBundles := ((u.val, j.val), bEntry) :: bs.tr.mst.hyb.base.spkBundles } } } } })) := by
      intro samp bs
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
        pure_bind, bind_assoc]
      split_ifs
      · simp [StateT.run_pure]
      · cases bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val)
        · simp [StateT.run_pure]
        · simp [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set]
    rw [hStepEq _ bs1, hStepEq _ bs2]
    have hSpkEq : bs2.tr.mst.hyb.base.spkBundles = bs1.tr.mst.hyb.base.spkBundles := by rw [hBase]
    have hPrinEq : bs2.tr.mst.hyb.base.principals = bs1.tr.mst.hyb.base.principals := by rw [hBase]
    rw [hSpkEq, hPrinEq]
    by_cases h1 : (bs1.tr.mst.hyb.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))) = true
    · simp only [h1, ↓reduceIte, pure_bind]
      exact hDispatch .noneResp bs1 bs2
        (by rw [hStepEq]; simp only [h1, ↓reduceIte, mem_support_pure_iff])
        (by rw [hStepEq, hSpkEq]; simp only [h1, ↓reduceIte, mem_support_pure_iff]) hAgSelf
    · have h1F : (bs1.tr.mst.hyb.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))) = false :=
        Bool.eq_false_iff.mpr h1
      simp only [h1F, Bool.false_eq_true, ↓reduceIte]
      cases hFU : bs1.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none =>
        rw [pure_bind]
        exact hDispatch .noneResp bs1 bs2
          (by rw [hStepEq]; simp only [h1F, Bool.false_eq_true, ↓reduceIte, hFU, mem_support_pure_iff])
          (by rw [hStepEq, hSpkEq, hPrinEq]; simp only [h1F, Bool.false_eq_true, ↓reduceIte, hFU, mem_support_pure_iff]) hAgSelf
      | some pu =>
        simp only [bind_assoc, pure_bind]
        refine evalDist_bind_true_le_of_support sampleScalar32 _ _ (fun spkSk hSpk => ?_)
        refine evalDist_bind_true_le_of_support sampleRandom64 _ _ (fun rSpk hRSpk => ?_)
        refine evalDist_bind_true_le_of_support (sampleKemKeyGen P) _ _ (fun kp hKp => ?_)
        refine evalDist_bind_true_le_of_support sampleRandom64 _ _ (fun rPq hRPq => ?_)
        exact hDispatch _ _ _
          (by rw [hStepEq]; simp only [h1F, Bool.false_eq_true, ↓reduceIte, hFU]
              rw [MonadAttach.mem_support_bind]; refine ⟨spkSk, hSpk, ?_⟩
              rw [MonadAttach.mem_support_bind]; refine ⟨rSpk, hRSpk, ?_⟩
              rw [MonadAttach.mem_support_bind]; refine ⟨kp, hKp, ?_⟩
              rw [MonadAttach.mem_support_bind]; exact ⟨rPq, hRPq, by simp⟩)
          (by rw [hStepEq, hSpkEq, hPrinEq]; simp only [h1F, Bool.false_eq_true, ↓reduceIte, hFU]
              rw [MonadAttach.mem_support_bind]; refine ⟨spkSk, hSpk, ?_⟩
              rw [MonadAttach.mem_support_bind]; refine ⟨rSpk, hRSpk, ?_⟩
              rw [MonadAttach.mem_support_bind]; refine ⟨kp, hKp, ?_⟩
              rw [MonadAttach.mem_support_bind]; exact ⟨rPq, hRPq, by simp [hPrinEq]⟩)
          ⟨hLatF, hRc, hNb, hAdvRo, hSnd, hRsp, hLatD, hIrc, hMkc, hInit, hRecv, hIdl,
           by dsimp only; rw [hBase], hPhase⟩
  | genOPK u j o =>
    have hStepEq : ∀ (samp : ProbComp Bytes) (bs : AuthM5B2TraceState S),
        authM5B2StepCore true (some srcSlot) samp S P (.genOPK u j o) bs =
        (if bs.tr.mst.hyb.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) then
           pure (.noneResp, bs)
         else do
           let opkSk ← sampleScalar32
           let opkPk := P.x25519Base opkSk
           let oEntry : OpkEntry := { opkSk := opkSk, opkPk := opkPk, consumed := false }
           pure (.pkResp opkPk,
             { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := { bs.tr.mst.hyb with
               base := { bs.tr.mst.hyb.base with
                 opkEntries := ((u.val, j.val, o.val), oEntry) :: bs.tr.mst.hyb.base.opkEntries } } } } })) := by
      intro samp bs
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
        pure_bind, bind_assoc]
      split_ifs
      · simp [StateT.run_pure]
      · simp [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set]
    rw [hStepEq _ bs1, hStepEq _ bs2]
    have hOpkEq : bs2.tr.mst.hyb.base.opkEntries = bs1.tr.mst.hyb.base.opkEntries := by rw [hBase]
    rw [hOpkEq]
    by_cases h1 : (bs1.tr.mst.hyb.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))) = true
    · simp only [h1, ↓reduceIte, pure_bind]
      exact hDispatch .noneResp bs1 bs2
        (by rw [hStepEq]; simp only [h1, ↓reduceIte, mem_support_pure_iff])
        (by rw [hStepEq, hOpkEq]; simp only [h1, ↓reduceIte, mem_support_pure_iff]) hAgSelf
    · have h1F : (bs1.tr.mst.hyb.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))) = false :=
        Bool.eq_false_iff.mpr h1
      simp only [h1F, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
      refine evalDist_bind_true_le_of_support sampleScalar32 _ _ (fun opkSk hOpk => ?_)
      exact hDispatch _ _ _
        (by rw [hStepEq]; simp only [h1F, Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind]
            exact ⟨opkSk, hOpk, by simp⟩)
        (by rw [hStepEq, hOpkEq]; simp only [h1F, Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind]
            exact ⟨opkSk, hOpk, by simp⟩)
        ⟨hLatF, hRc, hNb, hAdvRo, hSnd, hRsp, hLatD, hIrc, hMkc, hInit, hRecv, hIdl,
         by dsimp only; rw [hBase], hPhase⟩
  | registerKey sk =>
    unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      pure_bind, bind_assoc]
    have hAdvEq : bs2.tr.mst.hyb.base.advKeys = bs1.tr.mst.hyb.base.advKeys := by rw [hBase]
    rw [hAdvEq]
    cases hReg : registerAdvKey P bs1.tr.mst.hyb.base.advKeys sk with
    | none =>
      rw [StateT.run_pure, pure_bind]
      exact hDispatch .noneResp bs1 bs2
        (by unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
            simp [StateT.run_bind, StateT.run_get, StateT.run_pure, hReg])
        (by unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
            simp [StateT.run_bind, StateT.run_get, StateT.run_pure, hAdvEq, hReg]) hAgSelf
    | some p =>
      rcases p with ⟨pk, advKeys'⟩
      dsimp only
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
      exact hDispatch _ _ _
        (by unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
            simp [StateT.run_bind, StateT.run_get, StateT.run_set, hReg])
        (by unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
            simp [StateT.run_bind, StateT.run_get, StateT.run_set, hAdvEq, hReg])
        ⟨hLatF, hRc, hNb, hAdvRo, hSnd, hRsp, hLatD, hIrc, hMkc, hInit, hRecv, hIdl,
         by dsimp only; rw [hBase], hPhase⟩
  | revealDhSecrets =>
    unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      StateT.run_pure, pure_bind]
    exact hDispatch .noneResp bs1 bs2
      (by unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
          simp [StateT.run_pure])
      (by unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
          simp [StateT.run_pure]) hAgSelf
  | roRootQuery rk dh =>
    have hStepEq : ∀ (samp : ProbComp Bytes) (bs : AuthM5B2TraceState S),
        authM5B2StepCore true (some srcSlot) samp S P (.roRootQuery rk dh) bs =
        (evalRootKdfOrRo true P bs.tr.mst.hyb.base.rootRoCache rk dh >>= fun p =>
          pure (.rootKdfResp p.1.1 p.1.2,
            { bs with
              tr := { bs.tr with mst := { bs.tr.mst with hyb := { bs.tr.mst.hyb with
                base := { bs.tr.mst.hyb.base with rootRoCache := p.2 } } } },
              nonB2RootKeys := rk :: bs.nonB2RootKeys })) := by
      intro samp bs
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
      simp [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
        StateT.run_monadLift, monadLift_self, StateT.run_set]
    rw [hStepEq _ bs1, hStepEq _ bs2]
    have hRrcEq : bs2.tr.mst.hyb.base.rootRoCache = bs1.tr.mst.hyb.base.rootRoCache := by rw [hBase]
    rw [hRrcEq]
    simp only [bind_assoc, pure_bind]
    refine evalDist_bind_true_le_of_support
      (evalRootKdfOrRo true P bs1.tr.mst.hyb.base.rootRoCache rk dh) _ _ (fun p hp => ?_)
    exact hDispatch _ _ _
      (by rw [hStepEq, MonadAttach.mem_support_bind]; exact ⟨p, hp, by simp⟩)
      (by rw [hStepEq, hRrcEq, MonadAttach.mem_support_bind]; exact ⟨p, hp, by simp⟩)
      ⟨hLatF, hRc, by dsimp only; rw [hNb], hAdvRo, hSnd, hRsp, hLatD, hIrc, hMkc, hInit, hRecv,
       hIdl, by dsimp only; rw [hBase], hPhase⟩
  | roQuery secrets =>
    have hStepEq : ∀ (samp : ProbComp Bytes) (bs : AuthM5B2TraceState S),
        authM5B2StepCore true (some srcSlot) samp S P (.roQuery secrets) bs =
        (evalHkdfOrRo true P bs.tr.mst.hyb.base.roCache secrets >>= fun p =>
          pure (.drKeyResp p.1,
            { bs with
              tr := { bs.tr with
                mst := { bs.tr.mst with hyb := { bs.tr.mst.hyb with
                  base := { bs.tr.mst.hyb.base with roCache := p.2 } } },
                advRoLog := secrets :: bs.tr.advRoLog } })) := by
      intro samp bs
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
      simp [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
        StateT.run_monadLift, monadLift_self, StateT.run_set]
    rcases hPhase with ⟨hRoEq, hNoSrc⟩ | ⟨sr, dkBase, hSrSlot, hSrRk, hDkRk, hSrMem, hUniq, hOff, hF1, hF2⟩
    · rw [hStepEq _ bs1, hStepEq _ bs2, ← hRoEq]
      simp only [bind_assoc, pure_bind]
      refine evalDist_bind_true_le_of_support
        (evalHkdfOrRo true P bs1.tr.mst.hyb.base.roCache secrets) _ _ (fun p hp => ?_)
      exact hDispatch _ _ _
        (by rw [hStepEq, MonadAttach.mem_support_bind]; exact ⟨p, hp, by simp⟩)
        (by rw [hStepEq, ← hRoEq, MonadAttach.mem_support_bind]; exact ⟨p, hp, by simp⟩)
        ⟨hLatF, hRc, hNb, by dsimp only; rw [hAdvRo], hSnd, hRsp, hLatD, hIrc, hMkc, hInit, hRecv,
         hIdl, by dsimp only; rw [hBase], Or.inl ⟨rfl, hNoSrc⟩⟩
    · by_cases hHitSr : secrets = sr.secrets
      · subst hHitSr
        -- Reverse RO-cache isolation (1/3): `roQuery sr.secrets` immediately kills LHS!
        apply hKillLhs
        intro x hx
        rw [hStepEq, MonadAttach.mem_support_bind] at hx
        rcases hx with ⟨⟨dk, roC'⟩, _, hPure⟩
        rw [mem_support_pure_iff] at hPure; rw [hPure]; dsimp only
        have hNC := srcPrin_uncorrupted_of_not_dead1 b P srcSlot hDead1F hLatF hSrSlot hSrMem
        have hBadDh := b2SrcRec_hit_by_roQuery_imp_badDh1 P hP b.q_total bs1 hInv1.validKS
          (by have := hInv1.advRoLen; omega) (hInv1.validB2Srcs sr hSrMem) hNC
        have hBadEq : badAuthM5Dh1StrongLatched P b.q_total
            { bs1.tr with
              mst := { bs1.tr.mst with hyb := { bs1.tr.mst.hyb with
                base := { bs1.tr.mst.hyb.base with roCache := roC' } } },
              advRoLog := sr.secrets :: bs1.tr.advRoLog } =
            badAuthM5Dh1StrongLatched P b.q_total
              { bs1.tr with advRoLog := sr.secrets :: bs1.tr.advRoLog } :=
          badAuthM5Dh1StrongLatched_of_fields_eq P b.q_total rfl rfl rfl rfl rfl rfl rfl
        unfold dead1M5B2; rw [hBadEq, hBadDh]; simp
      · -- `secrets ≠ sr.secrets`: both sides see identical `roCache.find?`!
        rw [hStepEq _ bs1, hStepEq _ bs2]
        unfold evalHkdfOrRo
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hFEq := hOff secrets hHitSr
        rw [← hFEq]
        cases hOld : bs1.tr.mst.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) with
        | some p0 =>
          simp only [pure_bind]
          exact hDispatch _ _ _
            (by rw [hStepEq, MonadAttach.mem_support_bind]
                exact ⟨(p0.2, bs1.tr.mst.hyb.base.roCache), by unfold evalHkdfOrRo; simp [hOld], by simp⟩)
            (by rw [hStepEq, MonadAttach.mem_support_bind]
                exact ⟨(p0.2, bs2.tr.mst.hyb.base.roCache), by unfold evalHkdfOrRo; simp [← hFEq, hOld], by simp⟩)
            ⟨hLatF, hRc, hNb, by dsimp only; rw [hAdvRo], hSnd, hRsp, hLatD, hIrc, hMkc, hInit, hRecv,
             hIdl, by dsimp only; rw [hBase],
             Or.inr ⟨sr, dkBase, hSrSlot, hSrRk, hDkRk, hSrMem, hUniq, hOff, hF1, hF2⟩⟩
        | none =>
          simp only [bind_assoc, pure_bind]
          refine evalDist_bind_true_le_of_support sampleDRKey96 _ _ (fun dk hDk => ?_)
          rcases roCache_find_cons_agree (dk := dk) hHitSr hOff hF1 hF2 with ⟨hOff', hF1', hF2'⟩
          exact hDispatch _ _ _
            (by rw [hStepEq, MonadAttach.mem_support_bind]
                refine ⟨(dk, (secrets, dk) :: bs1.tr.mst.hyb.base.roCache), ?_, by simp⟩
                unfold evalHkdfOrRo; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hOld]
                rw [MonadAttach.mem_support_bind]; exact ⟨dk, hDk, by simp⟩)
            (by rw [hStepEq, MonadAttach.mem_support_bind]
                refine ⟨(dk, (secrets, dk) :: bs2.tr.mst.hyb.base.roCache), ?_, by simp⟩
                unfold evalHkdfOrRo; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hFEq, hOld]
                rw [MonadAttach.mem_support_bind]; exact ⟨dk, hDk, by simp⟩)
            ⟨hLatF, hRc, hNb, by dsimp only; rw [hAdvRo], hSnd, hRsp, hLatD, hIrc, hMkc, hInit, hRecv,
             hIdl, by dsimp only; rw [hBase],
             Or.inr ⟨sr, dkBase, hSrSlot, hSrRk, hDkRk, hSrMem, hUniq, hOff', hF1', hF2'⟩⟩
  | sendOPK _ _ _ _ _ => exact False.elim hBasic
  | sendNoOPK _ _ _ _ _ => exact False.elim hBasic
  | recvOPK _ _ _ _ => exact False.elim hBasic
  | recvNoOPK _ _ _ _ => exact False.elim hBasic

/-- Step-level continuation coupling for `authM5B2SendStep` (handles both `sendOPK` and `sendNoOPK`). -/
private theorem authM5B2StepCore_coupling_sendStep_le {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (srcSlot : ℕ) (rkStar rkZero : Bytes)
    (q : AuthQuery S) (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (m0 m1 : Bytes) (hSid : (∃ i0, sid = .sendOPK u i0) ∨ (∃ i0, sid = .sendNoOPK u i0))
    (remT remRR remS remR : ℕ)
    (bs1 bs2 : AuthM5B2TraceState S)
    (hInv1 : AuthM5B2RunInv S b P (remT + 1) remRR remS remR bs1)
    (hRoRootPos : isAuthRoRootQuery (.inr q) → 0 < remRR)
    (hSendPos : isAuthSendQuery (.inr q) → 0 < remS)
    (hRecvPos : isAuthRecvQuery (.inr q) → 0 < remR)
    (hDead1F : dead1M5B2 b P srcSlot bs1 = false)
    (hAg : AgreeOffSrcRk srcSlot rkStar rkZero bs1 bs2)
    (cont1 cont2 : AuthResponse × AuthM5B2TraceState S → ProbComp Bool)
    (hDispatch : ∀ r bs1' bs2',
      (r, bs1') ∈ support (authM5B2StepCore true (some srcSlot) (pure rkStar) S P q bs1) →
      (r, bs2') ∈ support (authM5B2StepCore true (some srcSlot) (pure rkZero) S P q bs2) →
      AgreeOffSrcRk srcSlot rkStar rkZero bs1' bs2' →
      𝒟[cont1 (r, bs1')] {true} ≤ 𝒟[cont2 (r, bs2')] {true})
    (hContDead : ∀ r bs1',
      AuthM5B2RunInv S b P remT
        (remRR - if isAuthRoRootQuery (.inr q) then 1 else 0)
        (remS - if isAuthSendQuery (.inr q) then 1 else 0)
        (remR - if isAuthRecvQuery (.inr q) then 1 else 0) bs1' →
      dead1M5B2 b P srcSlot bs1' = true →
      𝒟[cont1 (r, bs1')] {true} = 0)
    (hLift1 : ∀ x, x ∈ support (authM5B2SendStep S P sid u bundle m0 m1 bs1) →
      x ∈ support (authM5B2StepCore true (some srcSlot) (pure rkStar) S P q bs1))
    (hLift2 : ∀ x, x ∈ support (authM5B2SendStep S P sid u bundle m0 m1 bs2) →
      x ∈ support (authM5B2StepCore true (some srcSlot) (pure rkZero) S P q bs2)) :
    𝒟[authM5B2SendStep S P sid u bundle m0 m1 bs1 >>= cont1] {true} ≤
    𝒟[authM5B2SendStep S P sid u bundle m0 m1 bs2 >>= cont2] {true} := by
  rcases hAg with ⟨hLatF, hRc, hNb, hAdvRo, hSnd, hRsp, hLatD, hIrc, hMkc, hInit, hRecv, hIdl, hBase, hPhase⟩
  have hAgSelf : AgreeOffSrcRk srcSlot rkStar rkZero bs1 bs2 :=
    ⟨hLatF, hRc, hNb, hAdvRo, hSnd, hRsp, hLatD, hIrc, hMkc, hInit, hRecv, hIdl, hBase, hPhase⟩
  have hSendCoupling :
      𝒟[authM5B2SendStep S P sid u bundle m0 m1 bs1 >>= cont1] {true} ≤
      𝒟[authM5B2SendStep S P sid u bundle m0 m1 bs2 >>= cont2] {true} := by
    have hUsedEq : bs2.tr.mst.hyb.base.usedSendSessions = bs1.tr.mst.hyb.base.usedSendSessions := by rw [hBase]
    have hPrinEq : bs2.tr.mst.hyb.base.principals = bs1.tr.mst.hyb.base.principals := by rw [hBase]
    have hSpkEq : bs2.tr.mst.hyb.base.spkBundles = bs1.tr.mst.hyb.base.spkBundles := by rw [hBase]
    have hOpkEq : bs2.tr.mst.hyb.base.opkEntries = bs1.tr.mst.hyb.base.opkEntries := by rw [hBase]
    have hAdvEq : bs2.tr.mst.hyb.base.advKeys = bs1.tr.mst.hyb.base.advKeys := by rw [hBase]
    have hSecbEq : bs2.tr.mst.hyb.base.secb = bs1.tr.mst.hyb.base.secb := by rw [hBase]
    have hRrcEq : bs2.tr.mst.hyb.base.rootRoCache = bs1.tr.mst.hyb.base.rootRoCache := by rw [hBase]
    by_cases h1 : (m0.length != m1.length) = true
    · unfold authM5B2SendStep; simp only [h1, ↓reduceIte, pure_bind]
      exact hDispatch .noneResp bs1 bs2
        (hLift1 _ (by unfold authM5B2SendStep; simp only [h1, ↓reduceIte, mem_support_pure_iff]))
        (hLift2 _ (by unfold authM5B2SendStep; simp only [h1, ↓reduceIte, mem_support_pure_iff])) hAgSelf
    have h1F : (m0.length != m1.length) = false := Bool.eq_false_iff.mpr h1
    by_cases h2 : bs1.tr.mst.hyb.base.usedSendSessions.contains sid = true
    · unfold authM5B2SendStep; simp only [h1F, hUsedEq, h2, Bool.false_eq_true, ↓reduceIte, pure_bind]
      exact hDispatch .noneResp bs1 bs2
        (hLift1 _ (by unfold authM5B2SendStep; simp only [h1F, h2, Bool.false_eq_true, ↓reduceIte, mem_support_pure_iff]))
        (hLift2 _ (by unfold authM5B2SendStep; simp only [h1F, hUsedEq, h2, Bool.false_eq_true, ↓reduceIte, mem_support_pure_iff])) hAgSelf
    have h2F : bs1.tr.mst.hyb.base.usedSendSessions.contains sid = false := Bool.eq_false_iff.mpr h2
    cases hFU : bs1.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none =>
      unfold authM5B2SendStep; simp only [h1F, hUsedEq, h2F, hPrinEq, hFU, Bool.false_eq_true, ↓reduceIte, pure_bind]
      exact hDispatch .noneResp bs1 bs2
        (hLift1 _ (by unfold authM5B2SendStep; simp only [h1F, h2F, hFU, Bool.false_eq_true, ↓reduceIte, mem_support_pure_iff]))
        (hLift2 _ (by unfold authM5B2SendStep; simp only [h1F, hUsedEq, h2F, hPrinEq, hFU, Bool.false_eq_true, ↓reduceIte, mem_support_pure_iff])) hAgSelf
    | some pu =>
      rcases pu with ⟨uIdx0, uEntry⟩
      have huK : uIdx0 = u.val :=
        beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == u.val) hFU)
      subst huK
      have huMem := List.mem_of_find?_eq_some hFU
      have hSend1Eq := authM5B2SendStep_eq_with_isFresh P sid u bundle m0 m1 bs1 uEntry h1F h2F hFU
      have hSend2Eq := authM5B2SendStep_eq_with_isFresh P sid u bundle m0 m1 bs2 uEntry h1F
        (by rw [hUsedEq]; exact h2F) (by rw [hPrinEq]; exact hFU)
      rw [hSend1Eq, hSend2Eq]
      dsimp only
      rw [hPrinEq, hSpkEq, hOpkEq, hAdvEq, hSecbEq, hRrcEq, ← hSnd, ← hNb]
      set isFresh : Bool :=
        (findHonestPrincipal P bs1.tr.mst.hyb.base.principals bundle.ikB).elim false (fun p => !p.2.corrupted)
      by_cases h3 : (!isFresh && m0 != m1) = true
      · simp only [h3, ↓reduceIte, pure_bind]
        exact hDispatch .noneResp bs1 bs2
          (hLift1 _ (by rw [hSend1Eq]; simp only [isFresh, h3, ↓reduceIte, mem_support_pure_iff]))
          (hLift2 _ (by rw [hSend2Eq]; simp only [hPrinEq, isFresh, h3, ↓reduceIte, mem_support_pure_iff])) hAgSelf
      simp only [h3, Bool.false_eq_true, ↓reduceIte]
      by_cases h4 : (!koskBundleOk P bs1.tr.mst.hyb.base.principals bs1.tr.mst.hyb.base.spkBundles
          bs1.tr.mst.hyb.base.opkEntries bs1.tr.mst.hyb.base.advKeys bundle) = true
      · simp only [h4, ↓reduceIte, pure_bind]
        exact hDispatch .noneResp bs1 bs2
          (hLift1 _ (by rw [hSend1Eq]; simp only [isFresh, h3, h4, Bool.false_eq_true, ↓reduceIte, mem_support_pure_iff]))
          (hLift2 _ (by rw [hSend2Eq]; simp only [hPrinEq, hSpkEq, hOpkEq, hAdvEq, isFresh, h3, h4, Bool.false_eq_true, ↓reduceIte, mem_support_pure_iff])) hAgSelf
      simp only [h4, Bool.false_eq_true, ↓reduceIte, bind_assoc]
      have hKosk : koskBundleOk P bs1.tr.mst.hyb.base.principals bs1.tr.mst.hyb.base.spkBundles
          bs1.tr.mst.hyb.base.opkEntries bs1.tr.mst.hyb.base.advKeys bundle = true := by
        cases hC : koskBundleOk P bs1.tr.mst.hyb.base.principals bs1.tr.mst.hyb.base.spkBundles
            bs1.tr.mst.hyb.base.opkEntries bs1.tr.mst.hyb.base.advKeys bundle
        · exfalso; exact h4 (by rw [hC]; rfl)
        · rfl
      refine evalDist_bind_true_le_of_support sampleScalar32 _ _ (fun ekASk hek => ?_)
      refine evalDist_bind_true_le_of_support sampleCoins32 _ _ (fun kemCoins hkc => ?_)
      refine evalDist_bind_true_le_of_support sampleScalar32 _ _ (fun ephASk heph => ?_)
      refine evalDist_bind_true_le_of_support sampleCoins32 _ _ (fun spqrCoins hspqr => ?_)
      by_cases h5 : (!(P.sigVerify (resolveSigPk P bs1.tr.mst.hyb.base.principals bundle.ikB)
          (encodeEC bundle.spkB) bundle.spkSig &&
        P.sigVerify (resolveSigPk P bs1.tr.mst.hyb.base.principals bundle.ikB)
          (encodeKEM bundle.pqspkB) bundle.pqspkSig)) = true
      · simp only [h5, ↓reduceIte, pure_bind]
        have hS1 : (.noneResp, bs1) ∈ support (authM5B2SendStep S P sid u bundle m0 m1 bs1) := by
          rw [hSend1Eq]; simp only [isFresh, h3, h4, Bool.false_eq_true, ↓reduceIte]
          rw [MonadAttach.mem_support_bind]; refine ⟨ekASk, hek, ?_⟩
          rw [MonadAttach.mem_support_bind]; refine ⟨kemCoins, hkc, ?_⟩
          rw [MonadAttach.mem_support_bind]; refine ⟨ephASk, heph, ?_⟩
          rw [MonadAttach.mem_support_bind]; exact ⟨spqrCoins, hspqr, by simp [h5]⟩
        have hS2 : (.noneResp, bs2) ∈ support (authM5B2SendStep S P sid u bundle m0 m1 bs2) := by
          rw [hSend2Eq]
          simp only [hPrinEq, hSpkEq, hOpkEq, hAdvEq, isFresh, h3, h4,
            Bool.false_eq_true, ↓reduceIte]
          rw [MonadAttach.mem_support_bind]; refine ⟨ekASk, hek, ?_⟩
          rw [MonadAttach.mem_support_bind]; refine ⟨kemCoins, hkc, ?_⟩
          rw [MonadAttach.mem_support_bind]; refine ⟨ephASk, heph, ?_⟩
          rw [MonadAttach.mem_support_bind]; exact ⟨spqrCoins, hspqr, by simp [h5]⟩
        exact hDispatch .noneResp bs1 bs2 (hLift1 _ hS1) (hLift2 _ hS2) hAgSelf
      simp only [h5, Bool.false_eq_true, ↓reduceIte]
      cases hEnc : P.kemEncaps bundle.pqspkB kemCoins with
      | none =>
        rw [pure_bind]
        have hS1 : (.noneResp, bs1) ∈ support (authM5B2SendStep S P sid u bundle m0 m1 bs1) := by
          rw [hSend1Eq]; simp only [isFresh, h3, h4, Bool.false_eq_true, ↓reduceIte]
          rw [MonadAttach.mem_support_bind]; refine ⟨ekASk, hek, ?_⟩
          rw [MonadAttach.mem_support_bind]; refine ⟨kemCoins, hkc, ?_⟩
          rw [MonadAttach.mem_support_bind]; refine ⟨ephASk, heph, ?_⟩
          rw [MonadAttach.mem_support_bind]; exact ⟨spqrCoins, hspqr, by simp [h5, hEnc]⟩
        have hS2 : (.noneResp, bs2) ∈ support (authM5B2SendStep S P sid u bundle m0 m1 bs2) := by
          rw [hSend2Eq]
          simp only [hPrinEq, hSpkEq, hOpkEq, hAdvEq, isFresh, h3, h4,
            Bool.false_eq_true, ↓reduceIte]
          rw [MonadAttach.mem_support_bind]; refine ⟨ekASk, hek, ?_⟩
          rw [MonadAttach.mem_support_bind]; refine ⟨kemCoins, hkc, ?_⟩
          rw [MonadAttach.mem_support_bind]; refine ⟨ephASk, heph, ?_⟩
          rw [MonadAttach.mem_support_bind]; exact ⟨spqrCoins, hspqr, by simp [h5, hEnc]⟩
        exact hDispatch .noneResp bs1 bs2 (hLift1 _ hS1) (hLift2 _ hS2) hAgSelf
      | some sc =>
        rcases sc with ⟨ss, kemCt⟩
        dsimp only
        set isId : Bool :=
          isFresh || ((findHonestPrincipal P bs1.tr.mst.hyb.base.principals bundle.ikB).isSome &&
            checkBundleSpkHonIdeal P bs1.tr.mst.hyb.base.principals bs1.tr.mst.hyb.base.spkBundles bundle &&
            (checkBundleProvenanceExact P bs1.tr.mst.hyb.base.principals bs1.tr.mst.hyb.base.spkBundles
              bs1.tr.mst.hyb.base.opkEntries bundle).2.2)
        set secrets := buildSecrets (P.x25519 uEntry.secIKA0 bundle.spkB)
          (P.x25519 ekASk bundle.ikB) (P.x25519 ekASk bundle.spkB)
          (bundle.opkB?.map (fun p => P.x25519 ekASk p.2)) ss
        set prov := checkBundleProvenanceExact P bs1.tr.mst.hyb.base.principals
          bs1.tr.mst.hyb.base.spkBundles bs1.tr.mst.hyb.base.opkEntries bundle
        have hSpqrSome : ∀ pqrKey, ∃ pqrStA spqrSalt? pqMsg,
            P.spqrInitSend pqrKey spqrCoins = some (pqrStA, spqrSalt?, pqMsg) := by
          intro pqrKey
          have hS := hP.toWellFormedPrimitivesδ.spqrInitSend_some pqrKey spqrCoins
          cases hP0 : P.spqrInitSend pqrKey spqrCoins with
          | none => rw [hP0] at hS; cases hS
          | some triple => rcases triple with ⟨a, b0, c⟩; exact ⟨a, b0, c, rfl⟩
        by_cases hId : isId = true
        · simp only [hId, ↓reduceIte, bind_assoc, pure_bind]
          refine evalDist_bind_true_le_of_support sampleDRKey96 _ _ (fun dk hDk => ?_)
          refine evalDist_bind_true_le_of_support sampleBytes32 _ _ (fun rk1 hRk1 => ?_)
          refine evalDist_bind_true_le_of_support sampleBytes32 _ _ (fun ck1_0 hCk0 => ?_)
          refine evalDist_bind_true_le_of_support sampleBytes32 _ _ (fun mkSeed hMs => ?_)
          refine evalDist_bind_true_le_of_support sampleBytes32 _ _ (fun ck1_1 hCk1 => ?_)
          rcases hSpqrSome dk.pqrKey with ⟨pqrStA, spqrSalt?, pqRatchetMsg, hSpqrEq⟩
          rw [hSpqrEq]; dsimp only
          simp only [bind_assoc, pure_bind]
          refine evalDist_bind_true_le_of_support sampleMessageKeys80 _ _ (fun mk hMk => ?_)
          let msgPlain := if isFresh then (if bs1.tr.mst.hyb.base.secb then m1 else m0) else m0
          let ad := firstMsgAD uEntry.ikAPk bundle.ikB (P.x25519Base ephASk) pqRatchetMsg
          let aeadCt := P.aeadEnc mk ad msgPlain
          let fin1 := finishAuthM5Send P sid uEntry
            (findHonestPrincipal P bs1.tr.mst.hyb.base.principals bundle.ikB)
            isFresh true bundle m0 m1 ekASk (P.x25519Base ekASk) ss kemCt ephASk (P.x25519Base ephASk)
            prov.1 prov.2.1 prov.2.2 dk rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt msgPlain
            bs1.tr.mst.hyb.base.roCache bs1.tr.mst.hyb.base.rootRoCache bs1.tr.mst
          let fin2 := finishAuthM5Send P sid uEntry
            (findHonestPrincipal P bs1.tr.mst.hyb.base.principals bundle.ikB)
            isFresh true bundle m0 m1 ekASk (P.x25519Base ekASk) ss kemCt ephASk (P.x25519Base ephASk)
            prov.1 prov.2.1 prov.2.2 dk rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt msgPlain
            bs2.tr.mst.hyb.base.roCache bs1.tr.mst.hyb.base.rootRoCache bs2.tr.mst
          have hFin := finishAuthM5Send_agree_step P srcSlot rkStar rkZero hAgSelf sid uEntry
            isFresh true bundle m0 m1 ekASk (P.x25519Base ekASk) ss kemCt ephASk (P.x25519Base ephASk)
            prov.1 prov.2.1 prov.2.2 dk rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt msgPlain
            bs1.tr.mst.hyb.base.roCache bs2.tr.mst.hyb.base.roCache bs1.tr.mst.hyb.base.rootRoCache
            bs1.tr.sendRecs bs1.nonB2RootKeys hPhase
          have hIdExp :
              (((findHonestPrincipal P bs1.tr.mst.hyb.base.principals bundle.ikB).elim false
                  (fun p => !p.2.corrupted)) ||
                ((findHonestPrincipal P bs1.tr.mst.hyb.base.principals bundle.ikB).isSome &&
                  checkBundleSpkHonIdeal P bs1.tr.mst.hyb.base.principals bs1.tr.mst.hyb.base.spkBundles bundle &&
                  prov.2.2)) = true := hId
          have hS1 : (fin1.1, { bs1 with
              tr := { bs1.tr with mst := fin1.2, sendRecs := bs1.tr.sendRecs },
              nonB2RootKeys := bs1.nonB2RootKeys }) ∈
              support (authM5B2SendStep S P sid u bundle m0 m1 bs1) := by
            rw [hSend1Eq]; simp only [isFresh, h3, h4, Bool.false_eq_true, ↓reduceIte]
            rw [MonadAttach.mem_support_bind]; refine ⟨ekASk, hek, ?_⟩
            rw [MonadAttach.mem_support_bind]; refine ⟨kemCoins, hkc, ?_⟩
            rw [MonadAttach.mem_support_bind]; refine ⟨ephASk, heph, ?_⟩
            rw [MonadAttach.mem_support_bind]; refine ⟨spqrCoins, hspqr, ?_⟩
            simp only [h5, hEnc, hIdExp, Bool.false_eq_true, ↓reduceIte]
            rw [MonadAttach.mem_support_bind]; refine ⟨dk, hDk, ?_⟩
            rw [pure_bind, MonadAttach.mem_support_bind]; refine ⟨rk1, hRk1, ?_⟩
            rw [MonadAttach.mem_support_bind]; refine ⟨ck1_0, hCk0, ?_⟩
            rw [pure_bind, MonadAttach.mem_support_bind]; refine ⟨mkSeed, hMs, ?_⟩
            rw [MonadAttach.mem_support_bind]; refine ⟨ck1_1, hCk1, ?_⟩
            rw [pure_bind, hSpqrEq]; dsimp only
            rw [MonadAttach.mem_support_bind]; exact ⟨mk, hMk, by rw [mem_support_pure_iff]⟩
          have hIdExp2 :
              (((findHonestPrincipal P bs1.tr.mst.hyb.base.principals bundle.ikB).elim false
                  (fun p => !p.2.corrupted)) ||
                ((findHonestPrincipal P bs1.tr.mst.hyb.base.principals bundle.ikB).isSome &&
                  checkBundleSpkHonIdeal P bs1.tr.mst.hyb.base.principals bs1.tr.mst.hyb.base.spkBundles bundle &&
                  (checkBundleProvenanceExact P bs1.tr.mst.hyb.base.principals bs1.tr.mst.hyb.base.spkBundles
                    bs1.tr.mst.hyb.base.opkEntries bundle).2.2)) = true := hId
          have hS2 : (fin2.1, { bs2 with
              tr := { bs2.tr with mst := fin2.2, sendRecs := bs1.tr.sendRecs },
              nonB2RootKeys := bs1.nonB2RootKeys }) ∈
              support (authM5B2SendStep S P sid u bundle m0 m1 bs2) := by
            rw [hSend2Eq]
            simp only [hPrinEq, hSpkEq, hOpkEq, hAdvEq, hSecbEq, hRrcEq,
              isFresh, h3, h4, Bool.false_eq_true, ↓reduceIte]
            rw [MonadAttach.mem_support_bind]; refine ⟨ekASk, hek, ?_⟩
            rw [MonadAttach.mem_support_bind]; refine ⟨kemCoins, hkc, ?_⟩
            rw [MonadAttach.mem_support_bind]; refine ⟨ephASk, heph, ?_⟩
            rw [MonadAttach.mem_support_bind]; refine ⟨spqrCoins, hspqr, ?_⟩
            simp only [h5, hEnc, hIdExp2, Bool.false_eq_true, ↓reduceIte, ← hSnd, ← hNb]
            rw [MonadAttach.mem_support_bind]; refine ⟨dk, hDk, ?_⟩
            rw [pure_bind, MonadAttach.mem_support_bind]; refine ⟨rk1, hRk1, ?_⟩
            rw [MonadAttach.mem_support_bind]; refine ⟨ck1_0, hCk0, ?_⟩
            rw [pure_bind, MonadAttach.mem_support_bind]; refine ⟨mkSeed, hMs, ?_⟩
            rw [MonadAttach.mem_support_bind]; refine ⟨ck1_1, hCk1, ?_⟩
            rw [pure_bind, hSpqrEq]; dsimp only
            rw [MonadAttach.mem_support_bind]; exact ⟨mk, hMk, by rw [mem_support_pure_iff]⟩
          have hR12 := hFin.1; rw [hPrinEq] at hR12
          have hAg' := hFin.2; rw [hPrinEq] at hAg'
          rw [← hR12]
          exact hDispatch _ _ _ (hLift1 _ hS1) (by rw [hR12]; exact hLift2 _ hS2) hAg'
        · -- Non-ideal send (`isId = false`)
          have hIdF : isId = false := Bool.eq_false_iff.mpr hId
          have hIdFExp :
              (((findHonestPrincipal P bs1.tr.mst.hyb.base.principals bundle.ikB).elim false
                  (fun p => !p.2.corrupted)) ||
                ((findHonestPrincipal P bs1.tr.mst.hyb.base.principals bundle.ikB).isSome &&
                  checkBundleSpkHonIdeal P bs1.tr.mst.hyb.base.principals bs1.tr.mst.hyb.base.spkBundles bundle &&
                  prov.2.2)) = false := hIdF
          have hIdFExp2 :
              (((findHonestPrincipal P bs1.tr.mst.hyb.base.principals bundle.ikB).elim false
                  (fun p => !p.2.corrupted)) ||
                ((findHonestPrincipal P bs1.tr.mst.hyb.base.principals bundle.ikB).isSome &&
                  checkBundleSpkHonIdeal P bs1.tr.mst.hyb.base.principals bs1.tr.mst.hyb.base.spkBundles bundle &&
                  (checkBundleProvenanceExact P bs1.tr.mst.hyb.base.principals bs1.tr.mst.hyb.base.spkBundles
                    bs1.tr.mst.hyb.base.opkEntries bundle).2.2)) = false := hIdF
          simp only [hIdF, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
          have hSyncRest : ∀ (dk : DRKey) (roC1' roC2' : List (Bytes × DRKey)),
              (dk, roC1') ∈ support (evalHkdfOrRo true P bs1.tr.mst.hyb.base.roCache secrets) →
              (dk, roC2') ∈ support (evalHkdfOrRo true P bs2.tr.mst.hyb.base.roCache secrets) →
              ((roC1' = roC2' ∧ ∀ r ∈ bs1.b2SrcRecs, r.srcSlot ≠ srcSlot) ∨
               (∃ (sr : AuthM5B2SrcRec) (dkBase : DRKey),
                 sr.srcSlot = srcSlot ∧ sr.rkStar = rkStar ∧ dkBase.rootKey = rkStar ∧
                 sr ∈ bs1.b2SrcRecs ∧ (∀ r ∈ bs1.b2SrcRecs, r.srcSlot = srcSlot → r = sr) ∧
                 (∀ s, s ≠ sr.secrets →
                   roC1'.find? (fun (inp, _) => inp == s) = roC2'.find? (fun (inp, _) => inp == s)) ∧
                 roC1'.find? (fun (inp, _) => inp == sr.secrets) = some (sr.secrets, dkBase) ∧
                 roC2'.find? (fun (inp, _) => inp == sr.secrets) =
                   some (sr.secrets, { dkBase with rootKey := rkZero }))) →
              𝒟[(do
                  let ((rk1, ck1_0), rootRoCache') ←
                    evalRootKdfOrRo true P bs1.tr.mst.hyb.base.rootRoCache dk.rootKey
                      (P.x25519 ephASk bundle.spkB)
                  let some (_pqrStA, spqrSalt?, pqRatchetMsg) := P.spqrInitSend dk.pqrKey spqrCoins
                    | pure (.noneResp, { bs1 with
                        tr := { bs1.tr with
                          mst := { bs1.tr.mst with hyb := { bs1.tr.mst.hyb with base :=
                            { bs1.tr.mst.hyb.base with roCache := roC1', rootRoCache := rootRoCache' } } },
                          sendRecs := (u.val, bundle.spkB) :: bs1.tr.sendRecs },
                        nonB2RootKeys := dk.rootKey :: bs1.nonB2RootKeys })
                  let mk := P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?
                  let ad := firstMsgAD uEntry.ikAPk bundle.ikB (P.x25519Base ephASk) pqRatchetMsg
                  let msgPlain := if isFresh then (if bs1.tr.mst.hyb.base.secb then m1 else m0) else m0
                  let aeadCt := P.aeadEnc mk ad msgPlain
                  let (resp, mst') := finishAuthM5Send P sid uEntry
                    (findHonestPrincipal P bs1.tr.mst.hyb.base.principals bundle.ikB)
                    isFresh false bundle m0 m1 ekASk (P.x25519Base ekASk) ss kemCt
                    ephASk (P.x25519Base ephASk)
                    (checkBundleProvenanceExact P bs1.tr.mst.hyb.base.principals bs1.tr.mst.hyb.base.spkBundles
                      bs1.tr.mst.hyb.base.opkEntries bundle).1
                    (checkBundleProvenanceExact P bs1.tr.mst.hyb.base.principals bs1.tr.mst.hyb.base.spkBundles
                      bs1.tr.mst.hyb.base.opkEntries bundle).2.1
                    (checkBundleProvenanceExact P bs1.tr.mst.hyb.base.principals bs1.tr.mst.hyb.base.spkBundles
                      bs1.tr.mst.hyb.base.opkEntries bundle).2.2
                    dk rk1 ck1_0 (P.chainKdfSeed ck1_0) (P.chainKdfNext ck1_0) spqrSalt? pqRatchetMsg
                    mk ad aeadCt msgPlain roC1' rootRoCache' bs1.tr.mst
                  pure (resp, { bs1 with
                    tr := { bs1.tr with mst := mst', sendRecs := (u.val, bundle.spkB) :: bs1.tr.sendRecs },
                    nonB2RootKeys := dk.rootKey :: bs1.nonB2RootKeys })) >>= cont1] {true} ≤
              𝒟[(do
                  let ((rk1, ck1_0), rootRoCache') ←
                    evalRootKdfOrRo true P bs1.tr.mst.hyb.base.rootRoCache dk.rootKey
                      (P.x25519 ephASk bundle.spkB)
                  let some (_pqrStA, spqrSalt?, pqRatchetMsg) := P.spqrInitSend dk.pqrKey spqrCoins
                    | pure (.noneResp, { bs2 with
                        tr := { bs2.tr with
                          mst := { bs2.tr.mst with hyb := { bs2.tr.mst.hyb with base :=
                            { bs2.tr.mst.hyb.base with roCache := roC2', rootRoCache := rootRoCache' } } },
                          sendRecs := (u.val, bundle.spkB) :: bs1.tr.sendRecs },
                        nonB2RootKeys := dk.rootKey :: bs1.nonB2RootKeys })
                  let mk := P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?
                  let ad := firstMsgAD uEntry.ikAPk bundle.ikB (P.x25519Base ephASk) pqRatchetMsg
                  let msgPlain := if isFresh then (if bs1.tr.mst.hyb.base.secb then m1 else m0) else m0
                  let aeadCt := P.aeadEnc mk ad msgPlain
                  let (resp, mst') := finishAuthM5Send P sid uEntry
                    (findHonestPrincipal P bs1.tr.mst.hyb.base.principals bundle.ikB)
                    isFresh false bundle m0 m1 ekASk (P.x25519Base ekASk) ss kemCt
                    ephASk (P.x25519Base ephASk)
                    (checkBundleProvenanceExact P bs1.tr.mst.hyb.base.principals bs1.tr.mst.hyb.base.spkBundles
                      bs1.tr.mst.hyb.base.opkEntries bundle).1
                    (checkBundleProvenanceExact P bs1.tr.mst.hyb.base.principals bs1.tr.mst.hyb.base.spkBundles
                      bs1.tr.mst.hyb.base.opkEntries bundle).2.1
                    (checkBundleProvenanceExact P bs1.tr.mst.hyb.base.principals bs1.tr.mst.hyb.base.spkBundles
                      bs1.tr.mst.hyb.base.opkEntries bundle).2.2
                    dk rk1 ck1_0 (P.chainKdfSeed ck1_0) (P.chainKdfNext ck1_0) spqrSalt? pqRatchetMsg
                    mk ad aeadCt msgPlain roC2' rootRoCache' bs2.tr.mst
                  pure (resp, { bs2 with
                    tr := { bs2.tr with mst := mst', sendRecs := (u.val, bundle.spkB) :: bs1.tr.sendRecs },
                    nonB2RootKeys := dk.rootKey :: bs1.nonB2RootKeys })) >>= cont2] {true} := by
            intro dk roC1' roC2' hRo1Sup hRo2Sup hPh'
            simp only [bind_assoc]
            refine evalDist_bind_true_le_of_support
              (evalRootKdfOrRo true P bs1.tr.mst.hyb.base.rootRoCache dk.rootKey
                (P.x25519 ephASk bundle.spkB)) _ _ (fun rRes hRRes => ?_)
            rcases rRes with ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩
            rcases hSpqrSome dk.pqrKey with ⟨pqrStA, spqrSalt?, pqRatchetMsg, hSpqrEq⟩
            rw [hSpqrEq]; dsimp only; rw [pure_bind, pure_bind]
            let mk := P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?
            let ad := firstMsgAD uEntry.ikAPk bundle.ikB (P.x25519Base ephASk) pqRatchetMsg
            let msgPlain := if isFresh then (if bs1.tr.mst.hyb.base.secb then m1 else m0) else m0
            let aeadCt := P.aeadEnc mk ad msgPlain
            let fin1 := finishAuthM5Send P sid uEntry
              (findHonestPrincipal P bs1.tr.mst.hyb.base.principals bundle.ikB)
              isFresh false bundle m0 m1 ekASk (P.x25519Base ekASk) ss kemCt ephASk (P.x25519Base ephASk)
              prov.1 prov.2.1 prov.2.2 dk rk1 ck1_0 (P.chainKdfSeed ck1_0) (P.chainKdfNext ck1_0)
              spqrSalt? pqRatchetMsg mk ad aeadCt msgPlain roC1' rootRoCache' bs1.tr.mst
            let fin2 := finishAuthM5Send P sid uEntry
              (findHonestPrincipal P bs1.tr.mst.hyb.base.principals bundle.ikB)
              isFresh false bundle m0 m1 ekASk (P.x25519Base ekASk) ss kemCt ephASk (P.x25519Base ephASk)
              prov.1 prov.2.1 prov.2.2 dk rk1 ck1_0 (P.chainKdfSeed ck1_0) (P.chainKdfNext ck1_0)
              spqrSalt? pqRatchetMsg mk ad aeadCt msgPlain roC2' rootRoCache' bs2.tr.mst
            have hFin := finishAuthM5Send_agree_step P srcSlot rkStar rkZero hAgSelf sid uEntry
              isFresh false bundle m0 m1 ekASk (P.x25519Base ekASk) ss kemCt ephASk (P.x25519Base ephASk)
              prov.1 prov.2.1 prov.2.2 dk rk1 ck1_0 (P.chainKdfSeed ck1_0) (P.chainKdfNext ck1_0)
              spqrSalt? pqRatchetMsg mk ad aeadCt msgPlain
              roC1' roC2' rootRoCache' ((u.val, bundle.spkB) :: bs1.tr.sendRecs)
              (dk.rootKey :: bs1.nonB2RootKeys) hPh'
            have hS1 : (fin1.1, { bs1 with
                tr := { bs1.tr with mst := fin1.2, sendRecs := (u.val, bundle.spkB) :: bs1.tr.sendRecs },
                nonB2RootKeys := dk.rootKey :: bs1.nonB2RootKeys }) ∈
                support (authM5B2SendStep S P sid u bundle m0 m1 bs1) := by
              rw [hSend1Eq]; simp only [isFresh, h3, h4, Bool.false_eq_true, ↓reduceIte]
              rw [MonadAttach.mem_support_bind]; refine ⟨ekASk, hek, ?_⟩
              rw [MonadAttach.mem_support_bind]; refine ⟨kemCoins, hkc, ?_⟩
              rw [MonadAttach.mem_support_bind]; refine ⟨ephASk, heph, ?_⟩
              rw [MonadAttach.mem_support_bind]; refine ⟨spqrCoins, hspqr, ?_⟩
              simp only [h5, hEnc, hIdFExp, Bool.false_eq_true, ↓reduceIte]
              rw [MonadAttach.mem_support_bind]; refine ⟨(dk, roC1'), hRo1Sup, ?_⟩
              rw [MonadAttach.mem_support_bind]; refine ⟨((rk1, ck1_0), rootRoCache'), hRRes, ?_⟩
              rw [pure_bind, hSpqrEq]; dsimp only; rw [pure_bind, mem_support_pure_iff]
            have hS2 : (fin2.1, { bs2 with
                tr := { bs2.tr with mst := fin2.2, sendRecs := (u.val, bundle.spkB) :: bs1.tr.sendRecs },
                nonB2RootKeys := dk.rootKey :: bs1.nonB2RootKeys }) ∈
                support (authM5B2SendStep S P sid u bundle m0 m1 bs2) := by
              rw [hSend2Eq]
              simp only [hPrinEq, hSpkEq, hOpkEq, hAdvEq, hSecbEq, hRrcEq,
                isFresh, h3, h4, Bool.false_eq_true, ↓reduceIte]
              rw [MonadAttach.mem_support_bind]; refine ⟨ekASk, hek, ?_⟩
              rw [MonadAttach.mem_support_bind]; refine ⟨kemCoins, hkc, ?_⟩
              rw [MonadAttach.mem_support_bind]; refine ⟨ephASk, heph, ?_⟩
              rw [MonadAttach.mem_support_bind]; refine ⟨spqrCoins, hspqr, ?_⟩
              simp only [h5, hEnc, hIdFExp2, Bool.false_eq_true, ↓reduceIte, ← hSnd, ← hNb]
              rw [MonadAttach.mem_support_bind]; refine ⟨(dk, roC2'), hRo2Sup, ?_⟩
              rw [MonadAttach.mem_support_bind]; refine ⟨((rk1, ck1_0), rootRoCache'), hRRes, ?_⟩
              rw [pure_bind, hSpqrEq]; dsimp only; rw [pure_bind, mem_support_pure_iff]
            have hR12 := hFin.1
            rw [hPrinEq] at hR12
            have hAg' := hFin.2; rw [hPrinEq] at hAg'
            rw [← hR12]
            exact hDispatch _ _ _ (hLift1 _ hS1) (by rw [hR12]; exact hLift2 _ hS2) hAg'
          rcases hPhase with ⟨hRoEq, hNoSrc⟩ | ⟨sr, dkBase, hSrSlot, hSrRk, hDkRk, hSrMem, hUniq, hOff, hF1, hF2⟩
          · rw [← hRoEq]
            refine evalDist_bind_true_le_of_support
              (evalHkdfOrRo true P bs1.tr.mst.hyb.base.roCache secrets) _ _ (fun ⟨dk, roC'⟩ hp => ?_)
            have hRes := hSyncRest dk roC' roC' hp (by rw [← hRoEq]; exact hp) (Or.inl ⟨rfl, hNoSrc⟩)
            simpa only [bind_assoc, pure_bind, hSecbEq, hPrinEq, hSpkEq, hOpkEq, hAdvEq] using hRes
          · by_cases hHitSr : secrets = sr.secrets
            · -- Reverse RO-cache isolation (2/3): non-ideal send hitting `sr.secrets` kills LHS!
              have hZero :
                  𝒟[(evalHkdfOrRo true P bs1.tr.mst.hyb.base.roCache secrets >>= fun p => do
                    let ((rk1, ck1_0), rootRoCache') ←
                      evalRootKdfOrRo true P bs1.tr.mst.hyb.base.rootRoCache p.1.rootKey
                        (P.x25519 ephASk bundle.spkB)
                    let some (_pqrStA, spqrSalt?, pqRatchetMsg) := P.spqrInitSend p.1.pqrKey spqrCoins
                      | pure (.noneResp, { bs1 with
                          tr := { bs1.tr with
                            mst := { bs1.tr.mst with hyb := { bs1.tr.mst.hyb with base :=
                              { bs1.tr.mst.hyb.base with roCache := p.2, rootRoCache := rootRoCache' } } },
                            sendRecs := (u.val, bundle.spkB) :: bs1.tr.sendRecs },
                          nonB2RootKeys := p.1.rootKey :: bs1.nonB2RootKeys })
                    let mk := P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?
                    let ad := firstMsgAD uEntry.ikAPk bundle.ikB (P.x25519Base ephASk) pqRatchetMsg
                    let msgPlain := if isFresh then (if bs1.tr.mst.hyb.base.secb then m1 else m0) else m0
                    let aeadCt := P.aeadEnc mk ad msgPlain
                    let (resp, mst') := finishAuthM5Send P sid uEntry
                      (findHonestPrincipal P bs1.tr.mst.hyb.base.principals bundle.ikB)
                      isFresh false bundle m0 m1 ekASk (P.x25519Base ekASk) ss kemCt
                      ephASk (P.x25519Base ephASk)
                      (checkBundleProvenanceExact P bs1.tr.mst.hyb.base.principals bs1.tr.mst.hyb.base.spkBundles
                        bs1.tr.mst.hyb.base.opkEntries bundle).1
                      (checkBundleProvenanceExact P bs1.tr.mst.hyb.base.principals bs1.tr.mst.hyb.base.spkBundles
                        bs1.tr.mst.hyb.base.opkEntries bundle).2.1
                      (checkBundleProvenanceExact P bs1.tr.mst.hyb.base.principals bs1.tr.mst.hyb.base.spkBundles
                        bs1.tr.mst.hyb.base.opkEntries bundle).2.2
                      p.1 rk1 ck1_0 (P.chainKdfSeed ck1_0) (P.chainKdfNext ck1_0) spqrSalt? pqRatchetMsg
                      mk ad aeadCt msgPlain p.2 rootRoCache' bs1.tr.mst
                    pure (resp, { bs1 with
                      tr := { bs1.tr with mst := mst', sendRecs := (u.val, bundle.spkB) :: bs1.tr.sendRecs },
                      nonB2RootKeys := p.1.rootKey :: bs1.nonB2RootKeys })) >>= cont1] {true} = 0 := by
                refine evalDist_bind_true_eq_zero_of_support _ _ (fun x hx => ?_)
                rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨⟨dk, roC1'⟩, hRo1Sup, hx⟩
                rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨⟨⟨rk1, ck1_0⟩, rootRoCache'⟩, hRRes, hx⟩
                rcases hSpqrSome dk.pqrKey with ⟨pqrStA, spqrSalt?, pqRatchetMsg, hSpqrEq⟩
                rw [hSpqrEq] at hx; dsimp only at hx; rw [mem_support_pure_iff] at hx; subst hx
                set mk := P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?
                set ad := firstMsgAD uEntry.ikAPk bundle.ikB (P.x25519Base ephASk) pqRatchetMsg
                set msgPlain := if isFresh then (if bs1.tr.mst.hyb.base.secb then m1 else m0) else m0
                set aeadCt := P.aeadEnc mk ad msgPlain
                let fin1 := finishAuthM5Send P sid uEntry
                  (findHonestPrincipal P bs1.tr.mst.hyb.base.principals bundle.ikB)
                  isFresh false bundle m0 m1 ekASk (P.x25519Base ekASk) ss kemCt ephASk (P.x25519Base ephASk)
                  prov.1 prov.2.1 prov.2.2 dk rk1 ck1_0 (P.chainKdfSeed ck1_0) (P.chainKdfNext ck1_0)
                  spqrSalt? pqRatchetMsg mk ad aeadCt msgPlain roC1' rootRoCache' bs1.tr.mst
                have hS1 : (fin1.1, { bs1 with
                    tr := { bs1.tr with mst := fin1.2, sendRecs := (u.val, bundle.spkB) :: bs1.tr.sendRecs },
                    nonB2RootKeys := dk.rootKey :: bs1.nonB2RootKeys }) ∈
                    support (authM5B2SendStep S P sid u bundle m0 m1 bs1) := by
                  rw [hSend1Eq]; simp only [isFresh, h3, h4, Bool.false_eq_true, ↓reduceIte]
                  rw [MonadAttach.mem_support_bind]; refine ⟨ekASk, hek, ?_⟩
                  rw [MonadAttach.mem_support_bind]; refine ⟨kemCoins, hkc, ?_⟩
                  rw [MonadAttach.mem_support_bind]; refine ⟨ephASk, heph, ?_⟩
                  rw [MonadAttach.mem_support_bind]; refine ⟨spqrCoins, hspqr, ?_⟩
                  simp only [h5, hEnc, hIdFExp, Bool.false_eq_true, ↓reduceIte]
                  rw [MonadAttach.mem_support_bind]; refine ⟨(dk, roC1'), hRo1Sup, ?_⟩
                  rw [MonadAttach.mem_support_bind]; refine ⟨((rk1, ck1_0), rootRoCache'), hRRes, ?_⟩
                  rw [pure_bind, hSpqrEq]; dsimp only; rw [pure_bind, mem_support_pure_iff]
                rcases authM5B2StepCore_preserves_inv b P hP true (some srcSlot) (pure rkStar)
                  q remT remRR remS remR bs1 hInv1 hRoRootPos hSendPos
                  hRecvPos (hLift1 _ hS1) with ⟨hI1', hSub1, _, _, _, _, _, _⟩
                set sessEntry : AuthInitiatorEntry S := {
                  sid := sid, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
                  peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
                  spkHonest := (checkBundleProvenanceExact P bs1.tr.mst.hyb.base.principals
                    bs1.tr.mst.hyb.base.spkBundles bs1.tr.mst.hyb.base.opkEntries bundle).1,
                  opkHonest := (checkBundleProvenanceExact P bs1.tr.mst.hyb.base.principals
                    bs1.tr.mst.hyb.base.spkBundles bs1.tr.mst.hyb.base.opkEntries bundle).2.1,
                  pqspkHonest := (checkBundleProvenanceExact P bs1.tr.mst.hyb.base.principals
                    bs1.tr.mst.hyb.base.spkBundles bs1.tr.mst.hyb.base.opkEntries bundle).2.2,
                  ekASk := ekASk, ephASk := ephASk, fresh := isFresh,
                  challenged := isFresh && (m0 != m1) }
                set initRec : _root_.SignalPqxdh.Security.InitKemRecord S := {
                  sid := sid, pqspkPk := bundle.pqspkB, kemCt := kemCt, kemSs := ss }
                set s_ideal : IdealAuthSession S := {
                  sid := sid, ikAPk := uEntry.ikAPk, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
                  peerOpkPk? := bundle.opkB?.map Prod.snd, ekAPk := P.x25519Base ekASk,
                  peerPqspkPk := bundle.pqspkB, kemCt := kemCt, ephAPk := P.x25519Base ephASk,
                  spqrSalt? := spqrSalt?, pqRatchetMsg := pqRatchetMsg, ad := ad, aeadCt := aeadCt,
                  msgPlain := msgPlain, drKey := dk, rk1 := rk1, ck1_0 := ck1_0,
                  mkSeed := P.chainKdfSeed ck1_0, ck1_1 := P.chainKdfNext ck1_0,
                  deriveMessageKeys := mk }
                have hFinF :
                    let fin := finishAuthM5Send P sid uEntry
                      (findHonestPrincipal P bs1.tr.mst.hyb.base.principals bundle.ikB)
                      isFresh false bundle m0 m1 ekASk (P.x25519Base ekASk) ss kemCt
                      ephASk (P.x25519Base ephASk) sessEntry.spkHonest sessEntry.opkHonest
                      sessEntry.pqspkHonest dk rk1 ck1_0 (P.chainKdfSeed ck1_0) (P.chainKdfNext ck1_0)
                      spqrSalt? pqRatchetMsg mk ad aeadCt msgPlain roC1' rootRoCache' bs1.tr.mst
                    fin.2.hyb.base.principals = bs1.tr.mst.hyb.base.principals ∧
                    fin.2.hyb.base.sessions = sessEntry :: bs1.tr.mst.hyb.base.sessions ∧
                    fin.2.hyb.initKemRecs = initRec :: bs1.tr.mst.hyb.initKemRecs := by
                  unfold finishAuthM5Send
                  cases findHonestPrincipal P bs1.tr.mst.hyb.base.principals bundle.ikB <;>
                    cases hOpk : bundle.opkB? <;>
                    simp only [hOpk, sessEntry, initRec] <;> exact ⟨rfl, rfl, rfl⟩
                have hValidPeer := koskBundleOk_imp_validPeerKeys P bs1.tr.mst.hyb.base
                  hInv1.validKS.1 bundle hKosk
                have hVi' : ValidIdealAuthSession S P
                    (finishAuthM5Send P sid uEntry
                      (findHonestPrincipal P bs1.tr.mst.hyb.base.principals bundle.ikB)
                      isFresh false bundle m0 m1 ekASk (P.x25519Base ekASk) ss kemCt
                      ephASk (P.x25519Base ephASk) sessEntry.spkHonest sessEntry.opkHonest
                      sessEntry.pqspkHonest dk rk1 ck1_0 (P.chainKdfSeed ck1_0) (P.chainKdfNext ck1_0)
                      spqrSalt? pqRatchetMsg mk ad aeadCt msgPlain roC1' rootRoCache' bs1.tr.mst).2.hyb
                    s_ideal sessEntry u.val uEntry kemCoins ss initRec := by
                  have hSenderIdx : sessionSenderIdx sid = u.val := by
                    rcases hSid with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
                  refine ⟨by rw [hFinF.2.1]; exact List.mem_cons_self .., rfl,
                    FgGapDh.length_of_mem_support_sampleScalar32 hek, rfl, rfl, rfl, rfl, rfl,
                    by rw [hFinF.1]; exact huMem, hSenderIdx, rfl, hEnc,
                    by rw [hFinF.2.2]; exact List.mem_cons_self .., rfl, rfl, rfl,
                    hValidPeer.1, hValidPeer.2.1, hValidPeer.2.2⟩
                have hNC := srcPrin_uncorrupted_of_not_dead1 b P srcSlot hDead1F hLatF hSrSlot hSrMem
                have hAbOrDh := b2SrcRec_hit_by_nonIdealSend_imp_abort_or_badDh1 P hP b.q_total
                  bs1 _ hInv1.validKS hI1'.validKS hSub1
                  (by have : S.N_send_tot ≤ S.N_dh := by unfold Setup.N_dh; omega
                      have := hI1'.sendRecsLen; omega)
                  (hInv1.validB2Srcs sr hSrMem)
                  (fun uE hF => hNC uE (by rw [hFinF.1] at hF; exact hF))
                  (by unfold koskBundleOk at hKosk
                      exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hKosk).1).2)
                  rfl rfl rfl hVi'
                  (by unfold idealSessionSecrets; dsimp only [s_ideal, sessEntry]
                      rw [Option.map_map]; exact hHitSr)
                  (List.mem_cons_self ..)
                  (by cases hFp : findHonestPrincipal P bs1.tr.mst.hyb.base.principals bundle.ikB <;>
                      simpa only [hFp, Option.elim, isId, isFresh, prov] using hIdF)
                refine hContDead _ _ hI1' ?_
                unfold dead1M5B2
                rcases hAbOrDh with hAb | hDh
                · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl hAb)))
                · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inr hDh)))
              simp only [bind_assoc] at hZero
              rw [hZero]; exact zero_le
            · -- Non-ideal send with `secrets ≠ sr.secrets`: both see identical `roCache.find?`!
              unfold evalHkdfOrRo
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hFEq := hOff secrets hHitSr
              rw [← hFEq]
              cases hOld : bs1.tr.mst.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) with
              | some p0 =>
                simp only [pure_bind]
                have hRes := hSyncRest p0.2 bs1.tr.mst.hyb.base.roCache bs2.tr.mst.hyb.base.roCache
                  (by unfold evalHkdfOrRo; simp [hOld])
                  (by unfold evalHkdfOrRo; simp [← hFEq, hOld])
                  (Or.inr ⟨sr, dkBase, hSrSlot, hSrRk, hDkRk, hSrMem, hUniq, hOff, hF1, hF2⟩)
                simpa only [bind_assoc, pure_bind, hSecbEq, hPrinEq, hSpkEq, hOpkEq, hAdvEq] using hRes
              | none =>
                simp only [bind_assoc, pure_bind]
                refine evalDist_bind_true_le_of_support sampleDRKey96 _ _ (fun dk hDk => ?_)
                rcases roCache_find_cons_agree (dk := dk) hHitSr hOff hF1 hF2 with ⟨hOff', hF1', hF2'⟩
                have hRes := hSyncRest dk ((secrets, dk) :: bs1.tr.mst.hyb.base.roCache)
                  ((secrets, dk) :: bs2.tr.mst.hyb.base.roCache)
                  (by unfold evalHkdfOrRo; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hOld]
                      rw [MonadAttach.mem_support_bind]; exact ⟨dk, hDk, by simp⟩)
                  (by unfold evalHkdfOrRo; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hFEq, hOld]
                      rw [MonadAttach.mem_support_bind]; exact ⟨dk, hDk, by simp⟩)
                  (Or.inr ⟨sr, dkBase, hSrSlot, hSrRk, hDkRk, hSrMem, hUniq, hOff', hF1', hF2'⟩)
                simpa only [bind_assoc, pure_bind, hSecbEq, hPrinEq, hSpkEq, hOpkEq, hAdvEq] using hRes
  exact hSendCoupling

private abbrev PhaseRel (srcSlot : ℕ) (rkStar rkZero : Bytes)
    (ro1 ro2 : List (Bytes × DRKey)) (srcs1 : List AuthM5B2SrcRec) : Prop :=
  (ro1 = ro2 ∧ ∀ r ∈ srcs1, r.srcSlot ≠ srcSlot) ∨
  (∃ (sr : AuthM5B2SrcRec) (dkBase : DRKey),
    sr.srcSlot = srcSlot ∧ sr.rkStar = rkStar ∧ dkBase.rootKey = rkStar ∧
    sr ∈ srcs1 ∧ (∀ r ∈ srcs1, r.srcSlot = srcSlot → r = sr) ∧
    (∀ s, s ≠ sr.secrets →
      ro1.find? (fun (inp, _) => inp == s) = ro2.find? (fun (inp, _) => inp == s)) ∧
    ro1.find? (fun (inp, _) => inp == sr.secrets) = some (sr.secrets, dkBase) ∧
    ro2.find? (fun (inp, _) => inp == sr.secrets) = some (sr.secrets, { dkBase with rootKey := rkZero }))

private abbrev RecvSchedTuple (S : Setup) :=
  Option (DRKey × Bytes × Bytes × Bytes) × List (Bytes × DRKey) ×
  List ((Bytes × Bytes) × (Bytes × Bytes)) × List ((SessionId S × Bytes) × (Bytes × Bytes)) ×
  List ((SessionId S × List.Vector UInt8 32) × MessageKeys)

/-- Unified schedule-level coupling for both `recvOPK` and `recvNoOPK`. -/
private theorem authM5B2RecvSched_coupling_le {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (srcSlot : ℕ) (rkStar rkZero : Bytes)
    (q : AuthQuery S) (k : Fin S.N_id) (j : Fin S.N_recv)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg)
    (rKem : _root_.SignalPqxdh.Security.RecvKemRecord)
    (remT remRR remS remR : ℕ)
    (bs1 bs2 : AuthM5B2TraceState S)
    (hInv1 : AuthM5B2RunInv S b P (remT + 1) remRR remS remR bs1)
    (hRoRootPos : isAuthRoRootQuery (.inr q) → 0 < remRR)
    (hSendPos : isAuthSendQuery (.inr q) → 0 < remS)
    (hRecvPos : isAuthRecvQuery (.inr q) → 0 < remR)
    (hIsRecv : isAuthRecvQuery (.inr q))
    (hDead1F : dead1M5B2 b P srcSlot bs1 = false)
    (hAg : AgreeOffSrcRk srcSlot rkStar rkZero bs1 bs2)
    (hbMem : ((k.val, j.val), bEntry) ∈ bs1.tr.mst.hyb.base.spkBundles)
    (hKosk : koskSenderOk P bs1.tr.mst.hyb.base.principals bs1.tr.mst.hyb.base.advKeys msg.hdr.ikAPk = true)
    (hIkLen : msg.hdr.ikAPk.length = 32) (hEkLen : msg.hdr.ekAPk.length = 32)
    (hDh1Sec : P.x25519 bEntry.spkSk msg.hdr.ikAPk = FgGapDh.extractDh1 secrets)
    (fin1 fin2 : RecvSchedTuple S → AuthResponse × AuthM5State S)
    (cont1 cont2 : AuthResponse × AuthM5B2TraceState S → ProbComp Bool)
    (hDispatch : ∀ r bs1' bs2',
      (r, bs1') ∈ support (authM5B2StepCore true (some srcSlot) (pure rkStar) S P q bs1) →
      (r, bs2') ∈ support (authM5B2StepCore true (some srcSlot) (pure rkZero) S P q bs2) →
      AgreeOffSrcRk srcSlot rkStar rkZero bs1' bs2' →
      𝒟[cont1 (r, bs1')] {true} ≤ 𝒟[cont2 (r, bs2')] {true})
    (hContDead : ∀ r bs1',
      AuthM5B2RunInv S b P remT
        (remRR - if isAuthRoRootQuery (.inr q) then 1 else 0)
        (remS - if isAuthSendQuery (.inr q) then 1 else 0)
        (remR - if isAuthRecvQuery (.inr q) then 1 else 0) bs1' →
      dead1M5B2 b P srcSlot bs1' = true →
      𝒟[cont1 (r, bs1')] {true} = 0)
    (hFinAg : ∀ res? roC1' roC2' rrc' irc' mkc' nb' srcs1' srcs2' hit1' hit2',
      PhaseRel srcSlot rkStar rkZero roC1' roC2' srcs1' →
      let f1 := fin1 (res?, roC1', rrc', irc', mkc')
      let f2 := fin2 (res?, roC2', rrc', irc', mkc')
      let respRecs1' :=
        if (msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32) = true then
          { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk } :: bs1.tr.respRecs
        else bs1.tr.respRecs
      f1.1 = f2.1 ∧
      AgreeOffSrcRk srcSlot rkStar rkZero
        { tr := { bs1.tr with mst := f1.2, respRecs := respRecs1' }
          recvCount := bs1.recvCount + 1, nonB2RootKeys := nb',
          b2SrcRecs := srcs1', b2RootHitAtRec := hit1', b2SrcHitLatched := bs1.b2SrcHitLatched }
        { tr := { bs2.tr with mst := f2.2, respRecs := respRecs1' }
          recvCount := bs1.recvCount + 1, nonB2RootKeys := nb',
          b2SrcRecs := srcs2', b2RootHitAtRec := hit2', b2SrcHitLatched := bs2.b2SrcHitLatched })
    (hFinFields : ∀ tup,
      (fin1 tup).2.hyb.base.principals = bs1.tr.mst.hyb.base.principals ∧
      (fin1 tup).2.hyb.base.spkBundles = bs1.tr.mst.hyb.base.spkBundles ∧
      (fin1 tup).2.hyb.base.advKeys = bs1.tr.mst.hyb.base.advKeys)
    (hStepSup1 : ∀ sr1,
      sr1 ∈ support (evalAuthM5B2RecvSchedule true (some srcSlot) (pure rkStar) P
        { bs1 with tr := { bs1.tr with mst := { bs1.tr.mst with hyb := { bs1.tr.mst.hyb with recvKemRecs := rKem :: bs1.tr.mst.hyb.recvKemRecs } } } }
        k.val j.val kEntry bEntry opkPk? secrets msg) →
      let respRecs1' :=
        if (msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32) = true then
          { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk } :: bs1.tr.respRecs
        else bs1.tr.respRecs
      let f1 := fin1 sr1.1
      (f1.1, { tr := { bs1.tr with mst := f1.2, respRecs := respRecs1' }
               recvCount := bs1.recvCount + 1, nonB2RootKeys := sr1.2.1,
               b2SrcRecs := sr1.2.2.1, b2RootHitAtRec := sr1.2.2.2,
               b2SrcHitLatched := bs1.b2SrcHitLatched }) ∈
      support (authM5B2StepCore true (some srcSlot) (pure rkStar) S P q bs1))
    (hStepSup2 : ∀ sr2,
      sr2 ∈ support (evalAuthM5B2RecvSchedule true (some srcSlot) (pure rkZero) P
        { bs2 with tr := { bs2.tr with mst := { bs2.tr.mst with hyb := { bs2.tr.mst.hyb with recvKemRecs := rKem :: bs2.tr.mst.hyb.recvKemRecs } } } }
        k.val j.val kEntry bEntry opkPk? secrets msg) →
      let respRecs1' :=
        if (msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32) = true then
          { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk } :: bs1.tr.respRecs
        else bs1.tr.respRecs
      let f2 := fin2 sr2.1
      (f2.1, { tr := { bs2.tr with mst := f2.2, respRecs := respRecs1' }
               recvCount := bs2.recvCount + 1, nonB2RootKeys := sr2.2.1,
               b2SrcRecs := sr2.2.2.1, b2RootHitAtRec := sr2.2.2.2,
               b2SrcHitLatched := bs2.b2SrcHitLatched }) ∈
      support (authM5B2StepCore true (some srcSlot) (pure rkZero) S P q bs2)) :
    let respRecs1' :=
      if (msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32) = true then
        { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk } :: bs1.tr.respRecs
      else bs1.tr.respRecs
    𝒟[(evalAuthM5B2RecvSchedule true (some srcSlot) (pure rkStar) P
        { bs1 with tr := { bs1.tr with mst := { bs1.tr.mst with hyb := { bs1.tr.mst.hyb with recvKemRecs := rKem :: bs1.tr.mst.hyb.recvKemRecs } } } }
        k.val j.val kEntry bEntry opkPk? secrets msg >>= fun sr =>
      let f1 := fin1 sr.1
      cont1 (f1.1, { tr := { bs1.tr with mst := f1.2, respRecs := respRecs1' }
                     recvCount := bs1.recvCount + 1, nonB2RootKeys := sr.2.1,
                     b2SrcRecs := sr.2.2.1, b2RootHitAtRec := sr.2.2.2,
                     b2SrcHitLatched := bs1.b2SrcHitLatched }))] {true} ≤
    𝒟[(evalAuthM5B2RecvSchedule true (some srcSlot) (pure rkZero) P
        { bs2 with tr := { bs2.tr with mst := { bs2.tr.mst with hyb := { bs2.tr.mst.hyb with recvKemRecs := rKem :: bs2.tr.mst.hyb.recvKemRecs } } } }
        k.val j.val kEntry bEntry opkPk? secrets msg >>= fun sr =>
      let f2 := fin2 sr.1
      cont2 (f2.1, { tr := { bs2.tr with mst := f2.2, respRecs := respRecs1' }
                     recvCount := bs2.recvCount + 1, nonB2RootKeys := sr.2.1,
                     b2SrcRecs := sr.2.2.1, b2RootHitAtRec := sr.2.2.2,
                     b2SrcHitLatched := bs2.b2SrcHitLatched }))] {true} := by
  intro respRecs1'
  rcases hAg with ⟨hLatF, hRc, hNb, hAdvRo, hSnd, hRsp, hLatD, hIrc, hMkc, hInit, hRecv, hIdl, hBase, hPhase⟩
  have hPrinEq : bs2.tr.mst.hyb.base.principals = bs1.tr.mst.hyb.base.principals := by rw [hBase]
  have hRrcEq : bs2.tr.mst.hyb.base.rootRoCache = bs1.tr.mst.hyb.base.rootRoCache := by rw [hBase]
  set hstDec1 := { bs1.tr.mst.hyb with recvKemRecs := rKem :: bs1.tr.mst.hyb.recvKemRecs }
  set hstDec2 := { bs2.tr.mst.hyb with recvKemRecs := rKem :: bs2.tr.mst.hyb.recvKemRecs }
  have hHstIdl1 : hstDec1.idealSessions = bs1.tr.mst.hyb.idealSessions := rfl
  have hHstIdl2 : hstDec2.idealSessions = bs1.tr.mst.hyb.idealSessions := hIdl.symm
  have hHstBase1 : hstDec1.base = bs1.tr.mst.hyb.base := rfl
  have hHstBase2 : hstDec2.base = bs2.tr.mst.hyb.base := rfl
  let wrap1 (sr : AuthM5B2RecvSchedRes S) : AuthResponse × AuthM5B2TraceState S :=
    let f1 := fin1 sr.1
    (f1.1, { tr := { bs1.tr with mst := f1.2, respRecs := respRecs1' }
             recvCount := bs1.recvCount + 1, nonB2RootKeys := sr.2.1,
             b2SrcRecs := sr.2.2.1, b2RootHitAtRec := sr.2.2.2,
             b2SrcHitLatched := bs1.b2SrcHitLatched })
  let wrap2 (sr : AuthM5B2RecvSchedRes S) : AuthResponse × AuthM5B2TraceState S :=
    let f2 := fin2 sr.1
    (f2.1, { tr := { bs2.tr with mst := f2.2, respRecs := respRecs1' }
             recvCount := bs1.recvCount + 1, nonB2RootKeys := sr.2.1,
             b2SrcRecs := sr.2.2.1, b2RootHitAtRec := sr.2.2.2,
             b2SrcHitLatched := bs2.b2SrcHitLatched })
  have hDispPair : ∀ res? roC1' roC2' rrc' irc' mkc' nb' srcs1' srcs2' hit1' hit2',
      PhaseRel srcSlot rkStar rkZero roC1' roC2' srcs1' →
      ((res?, roC1', rrc', irc', mkc'), nb', srcs1', hit1') ∈
        support (evalAuthM5B2RecvSchedule true (some srcSlot) (pure rkStar) P
          { bs1 with tr := { bs1.tr with mst := { bs1.tr.mst with hyb := hstDec1 } } }
          k.val j.val kEntry bEntry opkPk? secrets msg) →
      ((res?, roC2', rrc', irc', mkc'), nb', srcs2', hit2') ∈
        support (evalAuthM5B2RecvSchedule true (some srcSlot) (pure rkZero) P
          { bs2 with tr := { bs2.tr with mst := { bs2.tr.mst with hyb := hstDec2 } } }
          k.val j.val kEntry bEntry opkPk? secrets msg) →
      𝒟[cont1 (wrap1 ((res?, roC1', rrc', irc', mkc'), nb', srcs1', hit1'))] {true} ≤
      𝒟[cont2 (wrap2 ((res?, roC2', rrc', irc', mkc'), nb', srcs2', hit2'))] {true} := by
    intro res? roC1' roC2' rrc' irc' mkc' nb' srcs1' srcs2' hit1' hit2' hPh' hSr1 hSr2
    have hF := hFinAg res? roC1' roC2' rrc' irc' mkc' nb' srcs1' srcs2' hit1' hit2' hPh'
    have hS1 := hStepSup1 _ hSr1
    have hS2 := hStepSup2 _ hSr2
    rw [← hRc] at hS2
    dsimp only [wrap1, wrap2]; rw [← hF.1]
    exact hDispatch _ _ _ hS1 (by rw [hF.1]; exact hS2) hF.2
  unfold evalAuthM5B2RecvSchedule; dsimp only
  simp only [hHstIdl1, hHstIdl2, hHstBase1, hHstBase2, hPrinEq, hRrcEq, ← hIrc, ← hMkc, ← hNb, ← hRc]
  cases hMatch : bs1.tr.mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | some s =>
    dsimp only
    by_cases hEph : (P.pow8 msg.ephAPk == P.pow8 s.ephAPk) = true
    · simp only [hEph, ↓reduceIte]
      cases hSp : P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
      | none =>
        rw [pure_bind, pure_bind]
        exact hDispPair none _ _ _ _ _ _ _ _ _ _ hPhase
          (by unfold evalAuthM5B2RecvSchedule; simp only [hHstIdl1, hHstBase1, hMatch, hEph, hSp, ↓reduceIte, mem_support_pure_iff]; try rfl)
          (by unfold evalAuthM5B2RecvSchedule; simp only [hHstIdl2, hHstBase2, hRrcEq, ← hIrc, ← hMkc, ← hNb, hMatch, hEph, hSp, ↓reduceIte, mem_support_pure_iff]; try rfl)
      | some sp =>
        dsimp only
        by_cases hOk : (sameSaltKey sp.2 s.spqrSalt? &&
            firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg == s.ad &&
            msg.aeadCt == s.aeadCt) = true
        · simp only [hOk, ↓reduceIte, pure_bind]
          exact hDispPair (some (s.drKey, s.rk1, s.ck1_1, s.msgPlain)) _ _ _ _ _ _ _ _ _ _ hPhase
            (by unfold evalAuthM5B2RecvSchedule; simp only [hHstIdl1, hHstBase1, hMatch, hEph, hSp, hOk, ↓reduceIte, mem_support_pure_iff]; try rfl)
            (by unfold evalAuthM5B2RecvSchedule; simp only [hHstIdl2, hHstBase2, hRrcEq, ← hIrc, ← hMkc, ← hNb, hMatch, hEph, hSp, hOk, ↓reduceIte, mem_support_pure_iff]; try rfl)
        · simp only [hOk, Bool.false_eq_true, ↓reduceIte, pure_bind]
          exact hDispPair none _ _ _ _ _ _ _ _ _ _ hPhase
            (by unfold evalAuthM5B2RecvSchedule; simp only [hHstIdl1, hHstBase1, hMatch, hEph, hSp, hOk, Bool.false_eq_true, ↓reduceIte, mem_support_pure_iff]; try rfl)
            (by unfold evalAuthM5B2RecvSchedule; simp only [hHstIdl2, hHstBase2, hRrcEq, ← hIrc, ← hMkc, ← hNb, hMatch, hEph, hSp, hOk, Bool.false_eq_true, ↓reduceIte, mem_support_pure_iff]; try rfl)
    · simp only [hEph, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
      refine evalDist_bind_true_le_of_support
        (evalIdealRootCache bs1.tr.mst.idealRootCache s.sid (P.x25519 bEntry.spkSk msg.ephAPk))
        _ _ (fun p hp => ?_)
      exact hDispPair none _ _ _ p.2 _ _ _ _ _ _ hPhase
        (by unfold evalAuthM5B2RecvSchedule; simp only [hstDec1, hMatch, hEph, Bool.false_eq_true, ↓reduceIte]
            rw [MonadAttach.mem_support_bind]; exact ⟨p, hp, by simp only [mem_support_pure_iff]; try rfl⟩)
        (by unfold evalAuthM5B2RecvSchedule
            simp only [hstDec2, ← hIdl, hRrcEq, ← hIrc, ← hMkc, ← hNb, hMatch, hEph, Bool.false_eq_true, ↓reduceIte]
            rw [MonadAttach.mem_support_bind]; exact ⟨p, hp, by simp only [mem_support_pure_iff]; try rfl⟩)
  | none =>
    dsimp only
    let nonB2Comp (roC : List (Bytes × DRKey)) (srcs : List AuthM5B2SrcRec) (hits : List ℕ) :
        ProbComp (AuthM5B2RecvSchedRes S) := do
      let (drKey, roCache') ← evalHkdfOrRo true P roC secrets
      let ((rk1, ck1_0), rootRoCache') ←
        evalRootKdfOrRo true P bs1.tr.mst.hyb.base.rootRoCache drKey.rootKey
          (P.x25519 bEntry.spkSk msg.ephAPk)
      let nonB2' := drKey.rootKey :: bs1.nonB2RootKeys
      let mkSeed := P.chainKdfSeed ck1_0
      let ck1_1 := P.chainKdfNext ck1_0
      match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
      | none =>
        return ((none, roCache', rootRoCache', bs1.tr.mst.idealRootCache, bs1.tr.mst.mkSaltCache),
          nonB2', srcs, hits)
      | some (_pqrStB, spqrSalt?) =>
        let mk := P.deriveMsgKeys mkSeed spqrSalt?
        match P.aeadDec mk (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
        | none =>
          return ((none, roCache', rootRoCache', bs1.tr.mst.idealRootCache, bs1.tr.mst.mkSaltCache),
            nonB2', srcs, hits)
        | some pt =>
          return ((some (drKey, rk1, ck1_1, pt), roCache', rootRoCache',
              bs1.tr.mst.idealRootCache, bs1.tr.mst.mkSaltCache),
            nonB2', srcs, hits)
    have hNonB2Step :
        (match findHonestPrincipal P bs1.tr.mst.hyb.base.principals msg.hdr.ikAPk with
         | some (_, sE) => sE.corrupted = true | none => True) →
        (∀ sr1, sr1 ∈ support (nonB2Comp bs1.tr.mst.hyb.base.roCache bs1.b2SrcRecs bs1.b2RootHitAtRec) →
          sr1 ∈ support (evalAuthM5B2RecvSchedule true (some srcSlot) (pure rkStar) P
            { bs1 with tr := { bs1.tr with mst := { bs1.tr.mst with hyb := hstDec1 } } }
            k.val j.val kEntry bEntry opkPk? secrets msg)) →
        (∀ sr2, sr2 ∈ support (nonB2Comp bs2.tr.mst.hyb.base.roCache bs2.b2SrcRecs bs2.b2RootHitAtRec) →
          sr2 ∈ support (evalAuthM5B2RecvSchedule true (some srcSlot) (pure rkZero) P
            { bs2 with tr := { bs2.tr with mst := { bs2.tr.mst with hyb := hstDec2 } } }
            k.val j.val kEntry bEntry opkPk? secrets msg)) →
        𝒟[nonB2Comp bs1.tr.mst.hyb.base.roCache bs1.b2SrcRecs bs1.b2RootHitAtRec >>= fun sr => cont1 (wrap1 sr)] {true} ≤
        𝒟[nonB2Comp bs2.tr.mst.hyb.base.roCache bs2.b2SrcRecs bs2.b2RootHitAtRec >>= fun sr => cont2 (wrap2 sr)] {true} := by
      intro hNonB2 hLiftS1 hLiftS2
      have hAfterRo : ∀ (dk : DRKey) (roC1' roC2' : List (Bytes × DRKey)),
          (dk, roC1') ∈ support (evalHkdfOrRo true P bs1.tr.mst.hyb.base.roCache secrets) →
          (dk, roC2') ∈ support (evalHkdfOrRo true P bs2.tr.mst.hyb.base.roCache secrets) →
          PhaseRel srcSlot rkStar rkZero roC1' roC2' bs1.b2SrcRecs →
          𝒟[(evalRootKdfOrRo true P bs1.tr.mst.hyb.base.rootRoCache dk.rootKey
              (P.x25519 bEntry.spkSk msg.ephAPk) >>= fun rRes =>
            (match P.spqrInitRecv dk.pqrKey msg.pqRatchetMsg with
            | none =>
              pure ((none, roC1', rRes.2, bs1.tr.mst.idealRootCache, bs1.tr.mst.mkSaltCache),
                dk.rootKey :: bs1.nonB2RootKeys, bs1.b2SrcRecs, bs1.b2RootHitAtRec)
            | some (_pqrStB, spqrSalt?) =>
              match P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed rRes.1.2) spqrSalt?)
                  (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
              | none =>
                pure ((none, roC1', rRes.2, bs1.tr.mst.idealRootCache, bs1.tr.mst.mkSaltCache),
                  dk.rootKey :: bs1.nonB2RootKeys, bs1.b2SrcRecs, bs1.b2RootHitAtRec)
              | some pt =>
                pure ((some (dk, rRes.1.1, P.chainKdfNext rRes.1.2, pt), roC1', rRes.2,
                    bs1.tr.mst.idealRootCache, bs1.tr.mst.mkSaltCache),
                  dk.rootKey :: bs1.nonB2RootKeys, bs1.b2SrcRecs, bs1.b2RootHitAtRec)) >>= fun sr => cont1 (wrap1 sr))] {true} ≤
          𝒟[(evalRootKdfOrRo true P bs1.tr.mst.hyb.base.rootRoCache dk.rootKey
              (P.x25519 bEntry.spkSk msg.ephAPk) >>= fun rRes =>
            (match P.spqrInitRecv dk.pqrKey msg.pqRatchetMsg with
            | none =>
              pure ((none, roC2', rRes.2, bs1.tr.mst.idealRootCache, bs1.tr.mst.mkSaltCache),
                dk.rootKey :: bs1.nonB2RootKeys, bs2.b2SrcRecs, bs2.b2RootHitAtRec)
            | some (_pqrStB, spqrSalt?) =>
              match P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed rRes.1.2) spqrSalt?)
                  (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
              | none =>
                pure ((none, roC2', rRes.2, bs1.tr.mst.idealRootCache, bs1.tr.mst.mkSaltCache),
                  dk.rootKey :: bs1.nonB2RootKeys, bs2.b2SrcRecs, bs2.b2RootHitAtRec)
              | some pt =>
                pure ((some (dk, rRes.1.1, P.chainKdfNext rRes.1.2, pt), roC2', rRes.2,
                    bs1.tr.mst.idealRootCache, bs1.tr.mst.mkSaltCache),
                  dk.rootKey :: bs1.nonB2RootKeys, bs2.b2SrcRecs, bs2.b2RootHitAtRec)) >>= fun sr => cont2 (wrap2 sr))] {true} := by
        intro dk roC1' roC2' hRo1S hRo2S hPh'
        refine evalDist_bind_true_le_of_support _ _ _ (fun rRes hRRes => ?_)
        cases hSp : P.spqrInitRecv dk.pqrKey msg.pqRatchetMsg with
        | none =>
          dsimp only; rw [pure_bind, pure_bind]
          exact hDispPair none roC1' roC2' rRes.2 _ _ (dk.rootKey :: bs1.nonB2RootKeys) _ _ _ _ hPh'
            (hLiftS1 _ (by dsimp only [nonB2Comp]; rw [MonadAttach.mem_support_bind]; refine ⟨(dk, roC1'), hRo1S, ?_⟩
                           rw [MonadAttach.mem_support_bind]; exact ⟨rRes, hRRes, by simp only [hSp, mem_support_pure_iff]; try rfl⟩))
            (hLiftS2 _ (by dsimp only [nonB2Comp]; rw [MonadAttach.mem_support_bind]; refine ⟨(dk, roC2'), hRo2S, ?_⟩
                           rw [MonadAttach.mem_support_bind]; exact ⟨rRes, hRRes, by simp only [hSp, mem_support_pure_iff]; try rfl⟩))
        | some sp =>
          dsimp only
          cases hAD : P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed rRes.1.2) sp.2)
              (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
          | none =>
            dsimp only; rw [pure_bind, pure_bind]
            exact hDispPair none roC1' roC2' rRes.2 _ _ (dk.rootKey :: bs1.nonB2RootKeys) _ _ _ _ hPh'
              (hLiftS1 _ (by dsimp only [nonB2Comp]; rw [MonadAttach.mem_support_bind]; refine ⟨(dk, roC1'), hRo1S, ?_⟩
                             rw [MonadAttach.mem_support_bind]; exact ⟨rRes, hRRes, by simp only [hSp, hAD, mem_support_pure_iff]; try rfl⟩))
              (hLiftS2 _ (by dsimp only [nonB2Comp]; rw [MonadAttach.mem_support_bind]; refine ⟨(dk, roC2'), hRo2S, ?_⟩
                             rw [MonadAttach.mem_support_bind]; exact ⟨rRes, hRRes, by simp only [hSp, hAD, mem_support_pure_iff]; try rfl⟩))
          | some pt =>
            dsimp only; rw [pure_bind, pure_bind]
            exact hDispPair (some (dk, rRes.1.1, P.chainKdfNext rRes.1.2, pt)) roC1' roC2' rRes.2 _ _
              (dk.rootKey :: bs1.nonB2RootKeys) _ _ _ _ hPh'
              (hLiftS1 _ (by dsimp only [nonB2Comp]; rw [MonadAttach.mem_support_bind]; refine ⟨(dk, roC1'), hRo1S, ?_⟩
                             rw [MonadAttach.mem_support_bind]; exact ⟨rRes, hRRes, by simp only [hSp, hAD, mem_support_pure_iff]; try rfl⟩))
              (hLiftS2 _ (by dsimp only [nonB2Comp]; rw [MonadAttach.mem_support_bind]; refine ⟨(dk, roC2'), hRo2S, ?_⟩
                             rw [MonadAttach.mem_support_bind]; exact ⟨rRes, hRRes, by simp only [hSp, hAD, mem_support_pure_iff]; try rfl⟩))
      rcases hPhase with ⟨hRoEq, hNoSrc⟩ | ⟨sr, dkBase, hSrSlot, hSrRk, hDkRk, hSrMem, hUniq, hOff, hF1, hF2⟩
      · dsimp only [nonB2Comp]; rw [← hRoEq]; simp only [bind_assoc]
        refine evalDist_bind_true_le_of_support
          (evalHkdfOrRo true P bs1.tr.mst.hyb.base.roCache secrets) _ _ (fun ⟨dk, roC'⟩ hp => ?_)
        have hRes := hAfterRo dk roC' roC' hp (by rw [← hRoEq]; exact hp) (Or.inl ⟨rfl, hNoSrc⟩)
        simpa only [bind_assoc, pure_bind] using hRes
      · by_cases hHitSr : secrets = sr.secrets
        · have hZero :
              𝒟[nonB2Comp bs1.tr.mst.hyb.base.roCache bs1.b2SrcRecs bs1.b2RootHitAtRec >>= fun sr0 => cont1 (wrap1 sr0)] {true} = 0 := by
            refine evalDist_bind_true_eq_zero_of_support _ _ (fun sr0 hSr0 => ?_)
            have hS1 := hStepSup1 sr0 (hLiftS1 sr0 hSr0)
            rcases authM5B2StepCore_preserves_inv b P hP true (some srcSlot) (pure rkStar)
              q remT remRR remS remR bs1 hInv1 hRoRootPos hSendPos hRecvPos hS1 with
              ⟨hI1', hSub1, _, _, _, _, _, _⟩
            have hNC := srcPrin_uncorrupted_of_not_dead1 b P srcSlot hDead1F hLatF hSrSlot hSrMem
            have hDh1Eq : P.x25519 bEntry.spkSk msg.hdr.ikAPk = FgGapDh.extractDh1 sr.secrets := by
              rw [← hHitSr]; exact hDh1Sec
            have hRP := hRecvPos hIsRecv
            have hAbOrDh := b2SrcRec_hit_by_nonB2Recv_imp_abort_or_badDh1 P hP b.q_total
              bs1 hInv1.validKS (by have := hInv1.advKeyLen; omega)
              (by have : S.N_recv_tot ≤ S.N_sess_tot := by unfold Setup.N_sess_tot; omega
                  have := hInv1.respRecsLen; omega)
              (hInv1.validB2Srcs sr hSrMem) hNC hbMem hKosk hIkLen hNonB2 hDh1Eq
            have hResp1Eq : respRecs1' =
                { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk } :: bs1.tr.respRecs := by
              dsimp only [respRecs1']; rw [hIkLen, hEkLen]; rfl
            have hFF := hFinFields sr0.1
            refine hContDead _ _ hI1' ?_
            unfold dead1M5B2
            rcases hAbOrDh with hAb | hDh
            · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl
                (isAuthG3Abort_mono_of_extends P (authHybridExtends_of_traceSub P hSub1) hAb))))
            · have hEqDh := badAuthM5Dh1StrongLatched_of_fields_eq P b.q_total
                (tr1 := { bs1.tr with mst := (fin1 sr0.1).2, respRecs := respRecs1' })
                (tr2 := { bs1.tr with respRecs :=
                  { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk } :: bs1.tr.respRecs })
                hFF.1 hFF.2.1 hFF.2.2 rfl rfl hResp1Eq rfl
              exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inr
                (by dsimp only; rw [hEqDh]; exact hDh))))
          rw [hZero]; exact zero_le
        · dsimp only [nonB2Comp]; unfold evalHkdfOrRo
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc]
          have hFEq := hOff secrets hHitSr
          rw [← hFEq]
          cases hOld : bs1.tr.mst.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) with
          | some p0 =>
            simp only [pure_bind]
            have hRes := hAfterRo p0.2 bs1.tr.mst.hyb.base.roCache bs2.tr.mst.hyb.base.roCache
              (by unfold evalHkdfOrRo; simp [hOld]) (by unfold evalHkdfOrRo; simp [← hFEq, hOld])
              (Or.inr ⟨sr, dkBase, hSrSlot, hSrRk, hDkRk, hSrMem, hUniq, hOff, hF1, hF2⟩)
            simpa only [bind_assoc, pure_bind] using hRes
          | none =>
            simp only [bind_assoc, pure_bind]
            refine evalDist_bind_true_le_of_support sampleDRKey96 _ _ (fun dk hDk => ?_)
            rcases roCache_find_cons_agree (dk := dk) hHitSr hOff hF1 hF2 with ⟨hOff', hF1', hF2'⟩
            have hRes := hAfterRo dk ((secrets, dk) :: bs1.tr.mst.hyb.base.roCache)
              ((secrets, dk) :: bs2.tr.mst.hyb.base.roCache)
              (by unfold evalHkdfOrRo; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hOld]
                  rw [MonadAttach.mem_support_bind]; exact ⟨dk, hDk, by simp⟩)
              (by unfold evalHkdfOrRo; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hFEq, hOld]
                  rw [MonadAttach.mem_support_bind]; exact ⟨dk, hDk, by simp⟩)
              (Or.inr ⟨sr, dkBase, hSrSlot, hSrRk, hDkRk, hSrMem, hUniq, hOff', hF1', hF2'⟩)
            simpa only [bind_assoc, pure_bind] using hRes
    cases hFP : findHonestPrincipal P bs1.tr.mst.hyb.base.principals msg.hdr.ikAPk with
    | none =>
      dsimp only
      exact hNonB2Step (by rw [hFP]; trivial)
        (fun sr1 h1' => by unfold evalAuthM5B2RecvSchedule; simp only [hHstIdl1, hHstBase1, hMatch, hFP]; exact h1')
        (fun sr2 h2' => by unfold evalAuthM5B2RecvSchedule; simp only [hHstIdl2, hHstBase2, hPrinEq, hRrcEq, ← hIrc, ← hMkc, ← hNb, hMatch, hFP]; exact h2')
    | some sp =>
      rcases sp with ⟨sIdx, sEntry⟩; dsimp only
      by_cases hNC : (!sEntry.corrupted) = true
      · simp only [hNC, ↓reduceIte]
        rcases hPhase with ⟨hRoEq, hNoSrc⟩ | ⟨sr, dkBase, hSrSlot, hSrRk, hDkRk, hSrMem, hUniq, hOff, hF1, hF2⟩
        · rw [← hRoEq]
          cases hRF : bs1.tr.mst.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) with
          | some p0 =>
            simp only [pure_bind]
            exact hDispPair none bs1.tr.mst.hyb.base.roCache bs1.tr.mst.hyb.base.roCache _ _ _ _ _ _ _ _
              (Or.inl ⟨rfl, hNoSrc⟩)
              (by unfold evalAuthM5B2RecvSchedule; simp only [hHstIdl1, hHstBase1, hMatch, hFP, hNC, hRF, ↓reduceIte, pure_bind, mem_support_pure_iff]; try rfl)
              (by unfold evalAuthM5B2RecvSchedule; simp only [hHstIdl2, hHstBase2, hPrinEq, hRrcEq, ← hIrc, ← hMkc, ← hNb, ← hRc, ← hRoEq, hMatch, hFP, hNC, hRF, ↓reduceIte, pure_bind, mem_support_pure_iff]; try rfl)
          | none =>
            by_cases hTgt : (some srcSlot == some bs1.recvCount) = true
            · have hSlotEq : bs1.recvCount = srcSlot := (Option.some.inj (beq_iff_eq.mp hTgt)).symm
              simp only [hTgt, ↓reduceIte, bind_assoc, pure_bind]
              refine evalDist_bind_true_le_of_support sampleBytes32 _ _ (fun ck hCk => ?_)
              refine evalDist_bind_true_le_of_support sampleBytes32 _ _ (fun pk hPk => ?_)
              let dk1 : DRKey := { rootKey := rkStar, chainKey := ck, pqrKey := pk }
              let dk2 : DRKey := { rootKey := rkZero, chainKey := ck, pqrKey := pk }
              let srNew1 : AuthM5B2SrcRec :=
                { srcSlot := bs1.recvCount, uIdx := sIdx, bKey := (k.val, j.val), secrets := secrets, rkStar := rkStar }
              let srNew2 : AuthM5B2SrcRec :=
                { srcSlot := bs1.recvCount, uIdx := sIdx, bKey := (k.val, j.val), secrets := secrets, rkStar := rkZero }
              have hPh1 : PhaseRel srcSlot rkStar rkZero ((secrets, dk1) :: bs1.tr.mst.hyb.base.roCache)
                  ((secrets, dk2) :: bs1.tr.mst.hyb.base.roCache) (srNew1 :: bs1.b2SrcRecs) := by
                refine Or.inr ⟨srNew1, dk1, hSlotEq, rfl, rfl, List.mem_cons_self .., ?_, ?_, ?_, ?_⟩
                · intro r hr hSl; rcases List.mem_cons.mp hr with rfl | hTl
                  · rfl
                  · exfalso; exact hNoSrc r hTl hSl
                · intro s hs; rw [List.find?_cons, List.find?_cons]; dsimp only
                  rw [beq_eq_false_iff_ne.mpr (Ne.symm hs)]
                · rw [List.find?_cons]; dsimp only [srNew1]; rw [beq_self_eq_true]
                · rw [List.find?_cons]; dsimp only [srNew1]; rw [beq_self_eq_true]
              exact hDispPair none ((secrets, dk1) :: bs1.tr.mst.hyb.base.roCache)
                ((secrets, dk2) :: bs1.tr.mst.hyb.base.roCache) _ _ _ _ (srNew1 :: bs1.b2SrcRecs)
                (srNew2 :: bs2.b2SrcRecs) _ _ hPh1
                (by unfold evalAuthM5B2RecvSchedule
                    simp only [hstDec1, hMatch, hFP, hNC, hRF, hTgt, ↓reduceIte, pure_bind]
                    rw [MonadAttach.mem_support_bind]; refine ⟨ck, hCk, ?_⟩
                    rw [MonadAttach.mem_support_bind]; exact ⟨pk, hPk, by simp only [mem_support_pure_iff]; try rfl⟩)
                (by unfold evalAuthM5B2RecvSchedule
                    simp only [hstDec2, ← hIdl, hPrinEq, hRrcEq, ← hIrc, ← hMkc, ← hNb, ← hRc, ← hRoEq,
                      hMatch, hFP, hNC, hRF, hTgt, ↓reduceIte, pure_bind]
                    rw [MonadAttach.mem_support_bind]; refine ⟨ck, hCk, ?_⟩
                    rw [MonadAttach.mem_support_bind]; exact ⟨pk, hPk, by simp only [mem_support_pure_iff]; try rfl⟩)
            · have hSlotNe : bs1.recvCount ≠ srcSlot := fun h => hTgt (beq_iff_eq.mpr (congrArg some h.symm))
              simp only [hTgt, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
              refine evalDist_bind_true_le_of_support sampleDRKey96 _ _ (fun dk hDk => ?_)
              let srNew : AuthM5B2SrcRec :=
                { srcSlot := bs1.recvCount, uIdx := sIdx, bKey := (k.val, j.val), secrets := secrets, rkStar := dk.rootKey }
              have hNoSrc' : ∀ r ∈ srNew :: bs1.b2SrcRecs, r.srcSlot ≠ srcSlot := by
                intro r hr; rcases List.mem_cons.mp hr with rfl | hTl; exact hSlotNe; exact hNoSrc r hTl
              exact hDispPair none ((secrets, dk) :: bs1.tr.mst.hyb.base.roCache)
                ((secrets, dk) :: bs1.tr.mst.hyb.base.roCache) _ _ _ _ (srNew :: bs1.b2SrcRecs)
                (srNew :: bs2.b2SrcRecs) _ _ (Or.inl ⟨rfl, hNoSrc'⟩)
                (by unfold evalAuthM5B2RecvSchedule
                    simp only [hstDec1, hMatch, hFP, hNC, hRF, hTgt, Bool.false_eq_true, ↓reduceIte]
                    rw [MonadAttach.mem_support_bind]; exact ⟨dk, hDk, by simp only [↓reduceIte, pure_bind, mem_support_pure_iff]; try rfl⟩)
                (by unfold evalAuthM5B2RecvSchedule
                    simp only [hstDec2, ← hIdl, hPrinEq, hRrcEq, ← hIrc, ← hMkc, ← hNb, ← hRc, ← hRoEq,
                      hMatch, hFP, hNC, hRF, hTgt, Bool.false_eq_true, ↓reduceIte]
                    rw [MonadAttach.mem_support_bind]; exact ⟨dk, hDk, by simp only [↓reduceIte, pure_bind, mem_support_pure_iff]; try rfl⟩)
        · have hSlotLt : srcSlot < bs1.recvCount := by
            rw [← hSrSlot]; exact (hInv1.validB2Srcs sr hSrMem).1
          have hTgtF : (some srcSlot == some bs1.recvCount) = false :=
            beq_eq_false_iff_ne.mpr (fun h => by have := Option.some.inj h; omega)
          by_cases hHitSr : secrets = sr.secrets
          · rw [hHitSr, hF1, hF2]; simp only [pure_bind]
            exact hDispPair none _ _ _ _ _ _ _ _ _ _
              (Or.inr ⟨sr, dkBase, hSrSlot, hSrRk, hDkRk, hSrMem, hUniq, hOff, hF1, hF2⟩)
              (by unfold evalAuthM5B2RecvSchedule; simp only [hHstIdl1, hHstBase1, hMatch, hFP, hNC, hHitSr, hF1, ↓reduceIte, pure_bind, mem_support_pure_iff]; try rfl)
              (by unfold evalAuthM5B2RecvSchedule; simp only [hHstIdl2, hHstBase2, hPrinEq, hRrcEq, ← hIrc, ← hMkc, ← hNb, ← hRc, hMatch, hFP, hNC, hHitSr, hF2, ↓reduceIte, pure_bind, mem_support_pure_iff]; try rfl)
          · have hFEq := hOff secrets hHitSr; rw [← hFEq]
            cases hRF : bs1.tr.mst.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) with
            | some p0 =>
              simp only [pure_bind]
              exact hDispPair none _ _ _ _ _ _ _ _ _ _
                (Or.inr ⟨sr, dkBase, hSrSlot, hSrRk, hDkRk, hSrMem, hUniq, hOff, hF1, hF2⟩)
                (by unfold evalAuthM5B2RecvSchedule; simp only [hHstIdl1, hHstBase1, hMatch, hFP, hNC, hRF, ↓reduceIte, pure_bind, mem_support_pure_iff]; try rfl)
                (by unfold evalAuthM5B2RecvSchedule; simp only [hHstIdl2, hHstBase2, hPrinEq, hRrcEq, ← hIrc, ← hMkc, ← hNb, ← hRc, hMatch, hFP, hNC, ← hFEq, hRF, ↓reduceIte, pure_bind, mem_support_pure_iff]; try rfl)
            | none =>
              simp only [hTgtF, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
              refine evalDist_bind_true_le_of_support sampleDRKey96 _ _ (fun dk hDk => ?_)
              rcases roCache_find_cons_agree (dk := dk) hHitSr hOff hF1 hF2 with ⟨hOff', hF1', hF2'⟩
              let srNew : AuthM5B2SrcRec :=
                { srcSlot := bs1.recvCount, uIdx := sIdx, bKey := (k.val, j.val), secrets := secrets, rkStar := dk.rootKey }
              have hUniq' : ∀ r ∈ srNew :: bs1.b2SrcRecs, r.srcSlot = srcSlot → r = sr := by
                intro r hr hSl; rcases List.mem_cons.mp hr with rfl | hTl
                · dsimp [srNew] at hSl; omega
                · exact hUniq r hTl hSl
              exact hDispPair none ((secrets, dk) :: bs1.tr.mst.hyb.base.roCache)
                ((secrets, dk) :: bs2.tr.mst.hyb.base.roCache) _ _ _ _ (srNew :: bs1.b2SrcRecs)
                (srNew :: bs2.b2SrcRecs) _ _
                (Or.inr ⟨sr, dkBase, hSrSlot, hSrRk, hDkRk, List.mem_cons_of_mem _ hSrMem, hUniq', hOff', hF1', hF2'⟩)
                (by unfold evalAuthM5B2RecvSchedule
                    simp only [hstDec1, hMatch, hFP, hNC, hRF, hTgtF, Bool.false_eq_true, ↓reduceIte]
                    rw [MonadAttach.mem_support_bind]; exact ⟨dk, hDk, by simp only [↓reduceIte, pure_bind, mem_support_pure_iff]; try rfl⟩)
                (by unfold evalAuthM5B2RecvSchedule
                    simp only [hstDec2, ← hIdl, hPrinEq, hRrcEq, ← hIrc, ← hMkc, ← hNb, ← hRc,
                      hMatch, hFP, hNC, ← hFEq, hRF, hTgtF, Bool.false_eq_true, ↓reduceIte]
                    rw [MonadAttach.mem_support_bind]; exact ⟨dk, hDk, by simp only [↓reduceIte, pure_bind, mem_support_pure_iff]; try rfl⟩)
      · simp only [hNC, Bool.false_eq_true, ↓reduceIte]
        have hCorr : sEntry.corrupted = true := by
          cases hC : sEntry.corrupted; exfalso; exact hNC (by rw [hC]; rfl); rfl
        exact hNonB2Step (by rw [hFP]; exact hCorr)
          (fun sr1 h1' => by unfold evalAuthM5B2RecvSchedule; simp only [hHstIdl1, hHstBase1, hMatch, hFP, hNC, Bool.false_eq_true, ↓reduceIte]; exact h1')
          (fun sr2 h2' => by unfold evalAuthM5B2RecvSchedule; simp only [hHstIdl2, hHstBase2, hPrinEq, hRrcEq, ← hIrc, ← hMkc, ← hNb, hMatch, hFP, hNC, Bool.false_eq_true, ↓reduceIte]; exact h2')

/-- Step-level continuation coupling for `recvOPK`. -/
private theorem authM5B2StepCore_coupling_recvOPK_le {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (srcSlot : ℕ) (rkStar rkZero : Bytes)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (remT remRR remS remR : ℕ) (bs1 bs2 : AuthM5B2TraceState S)
    (hInv1 : AuthM5B2RunInv S b P (remT + 1) remRR remS remR bs1)
    (hRoRootPos : isAuthRoRootQuery (.inr (.recvOPK k j o msg)) → 0 < remRR)
    (hSendPos : isAuthSendQuery (.inr (.recvOPK k j o msg)) → 0 < remS)
    (hRecvPos : isAuthRecvQuery (.inr (.recvOPK k j o msg)) → 0 < remR)
    (hDead1F : dead1M5B2 b P srcSlot bs1 = false)
    (hAg : AgreeOffSrcRk srcSlot rkStar rkZero bs1 bs2)
    (cont1 cont2 : AuthResponse × AuthM5B2TraceState S → ProbComp Bool)
    (hDispatch : ∀ r bs1' bs2',
      (r, bs1') ∈ support (authM5B2StepCore true (some srcSlot) (pure rkStar) S P (.recvOPK k j o msg) bs1) →
      (r, bs2') ∈ support (authM5B2StepCore true (some srcSlot) (pure rkZero) S P (.recvOPK k j o msg) bs2) →
      AgreeOffSrcRk srcSlot rkStar rkZero bs1' bs2' →
      𝒟[cont1 (r, bs1')] {true} ≤ 𝒟[cont2 (r, bs2')] {true})
    (hContDead : ∀ r bs1',
      AuthM5B2RunInv S b P remT
        (remRR - if isAuthRoRootQuery (.inr (.recvOPK k j o msg)) then 1 else 0)
        (remS - if isAuthSendQuery (.inr (.recvOPK k j o msg)) then 1 else 0)
        (remR - if isAuthRecvQuery (.inr (.recvOPK k j o msg)) then 1 else 0) bs1' →
      dead1M5B2 b P srcSlot bs1' = true →
      𝒟[cont1 (r, bs1')] {true} = 0) :
    𝒟[authM5B2StepCore true (some srcSlot) (pure rkStar) S P (.recvOPK k j o msg) bs1 >>= cont1] {true} ≤
    𝒟[authM5B2StepCore true (some srcSlot) (pure rkZero) S P (.recvOPK k j o msg) bs2 >>= cont2] {true} := by
  have hAg0 := hAg
  rcases hAg with ⟨hLatF, hRc, hNb, hAdvRo, hSnd, hRsp, hLatD, hIrc, hMkc, hInit, hRecv, hIdl, hBase, hPhase⟩
  have hUsedEq : bs2.tr.mst.hyb.base.usedRecvOPK = bs1.tr.mst.hyb.base.usedRecvOPK := by rw [hBase]
  have hPrinEq : bs2.tr.mst.hyb.base.principals = bs1.tr.mst.hyb.base.principals := by rw [hBase]
  have hSpkEq : bs2.tr.mst.hyb.base.spkBundles = bs1.tr.mst.hyb.base.spkBundles := by rw [hBase]
  have hOpkEq : bs2.tr.mst.hyb.base.opkEntries = bs1.tr.mst.hyb.base.opkEntries := by rw [hBase]
  have hAdvEq : bs2.tr.mst.hyb.base.advKeys = bs1.tr.mst.hyb.base.advKeys := by rw [hBase]
  have hSeenEq : bs2.tr.mst.hyb.base.seenKyberBaseKeys = bs1.tr.mst.hyb.base.seenKyberBaseKeys := by rw [hBase]
  let respRecs1' :=
    if (msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32) = true then
      { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk } :: bs1.tr.respRecs
    else bs1.tr.respRecs
  let bs1E : AuthM5B2TraceState S :=
    { bs1 with tr := { bs1.tr with respRecs := respRecs1' }, recvCount := bs1.recvCount + 1 }
  let bs2E : AuthM5B2TraceState S :=
    { bs2 with tr := { bs2.tr with respRecs := respRecs1' }, recvCount := bs2.recvCount + 1 }
  have hAgE : AgreeOffSrcRk srcSlot rkStar rkZero bs1E bs2E :=
    ⟨hLatF, by dsimp [bs1E, bs2E]; omega, hNb, hAdvRo, hSnd, rfl, hLatD, hIrc, hMkc, hInit, hRecv, hIdl, hBase, hPhase⟩
  unfold authM5B2StepCore; dsimp only
  rw [← hRsp, hUsedEq, hPrinEq, hSpkEq, hOpkEq, hAdvEq, hSeenEq]
  by_cases h1 : (!(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
      msg.hdr.opkId? == some (UInt32.ofNat o.val) && msg.hdr.ikAPk.length == 32 &&
      msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)) = true
  · simp only [h1, ↓reduceIte, pure_bind]
    exact hDispatch .noneResp bs1E bs2E
      (by unfold authM5B2StepCore; simp only [h1, ↓reduceIte, bs1E, respRecs1', mem_support_pure_iff])
      (by unfold authM5B2StepCore; simp only [h1, ↓reduceIte, bs2E, respRecs1', ← hRsp, mem_support_pure_iff]) hAgE
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  have hHdrOk : (msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
      msg.hdr.opkId? == some (UInt32.ofNat o.val) && msg.hdr.ikAPk.length == 32 &&
      msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32) = true := by
    cases hC : (msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
      msg.hdr.opkId? == some (UInt32.ofNat o.val) && msg.hdr.ikAPk.length == 32 &&
      msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)
    · exfalso; exact h1 (by rw [hC]; rfl)
    · rfl
  simp only [Bool.and_eq_true, beq_iff_eq] at hHdrOk
  rcases hHdrOk with ⟨⟨⟨⟨⟨_, _⟩, _⟩, hIkLen⟩, hEkLen⟩, _⟩
  by_cases h2 : bs1.tr.mst.hyb.base.usedRecvOPK.contains (k.val, j.val, o.val) = true
  · simp only [h2, ↓reduceIte, pure_bind]
    exact hDispatch .noneResp bs1E bs2E
      (by unfold authM5B2StepCore; simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, bs1E, respRecs1', mem_support_pure_iff])
      (by unfold authM5B2StepCore; simp only [h1, hUsedEq, h2, Bool.false_eq_true, ↓reduceIte, bs2E, respRecs1', ← hRsp, mem_support_pure_iff]) hAgE
  simp only [h2, Bool.false_eq_true, ↓reduceIte]
  by_cases h3 : (!koskSenderOk P bs1.tr.mst.hyb.base.principals bs1.tr.mst.hyb.base.advKeys msg.hdr.ikAPk) = true
  · simp only [h3, ↓reduceIte, pure_bind]
    exact hDispatch .noneResp bs1E bs2E
      (by unfold authM5B2StepCore; simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, bs1E, respRecs1', mem_support_pure_iff])
      (by unfold authM5B2StepCore; simp only [h1, hUsedEq, h2, hPrinEq, hAdvEq, h3, Bool.false_eq_true, ↓reduceIte, bs2E, respRecs1', ← hRsp, mem_support_pure_iff]) hAgE
  simp only [h3, Bool.false_eq_true, ↓reduceIte]
  have hKosk : koskSenderOk P bs1.tr.mst.hyb.base.principals bs1.tr.mst.hyb.base.advKeys msg.hdr.ikAPk = true := by
    cases hC : koskSenderOk P bs1.tr.mst.hyb.base.principals bs1.tr.mst.hyb.base.advKeys msg.hdr.ikAPk
    · exfalso; exact h3 (by rw [hC]; rfl)
    · rfl
  cases hFK : bs1.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none =>
    rw [pure_bind]; exact hDispatch .noneResp bs1E bs2E
      (by unfold authM5B2StepCore; simp only [h1, h2, h3, hFK, Bool.false_eq_true, ↓reduceIte, bs1E, respRecs1', mem_support_pure_iff])
      (by unfold authM5B2StepCore; simp only [h1, hUsedEq, h2, hPrinEq, hAdvEq, h3, hFK, Bool.false_eq_true, ↓reduceIte, bs2E, respRecs1', ← hRsp, mem_support_pure_iff]) hAgE
  | some pk =>
    cases hFB : bs1.tr.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none =>
      rw [pure_bind]; exact hDispatch .noneResp bs1E bs2E
        (by unfold authM5B2StepCore; simp only [h1, h2, h3, hFK, hFB, Bool.false_eq_true, ↓reduceIte, bs1E, respRecs1', mem_support_pure_iff])
        (by unfold authM5B2StepCore; simp only [h1, hUsedEq, h2, hPrinEq, hSpkEq, hAdvEq, h3, hFK, hFB, Bool.false_eq_true, ↓reduceIte, bs2E, respRecs1', ← hRsp, mem_support_pure_iff]) hAgE
    | some pb =>
      cases hFO : bs1.tr.mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
      | none =>
        rw [pure_bind]; exact hDispatch .noneResp bs1E bs2E
          (by unfold authM5B2StepCore; simp only [h1, h2, h3, hFK, hFB, hFO, Bool.false_eq_true, ↓reduceIte, bs1E, respRecs1', mem_support_pure_iff])
          (by unfold authM5B2StepCore; simp only [h1, hUsedEq, h2, hPrinEq, hSpkEq, hOpkEq, hAdvEq, h3, hFK, hFB, hFO, Bool.false_eq_true, ↓reduceIte, bs2E, respRecs1', ← hRsp, mem_support_pure_iff]) hAgE
      | some po =>
        dsimp only
        by_cases h4 : po.2.consumed = true
        · simp only [h4, ↓reduceIte, pure_bind]
          exact hDispatch .noneResp bs1E bs2E
            (by unfold authM5B2StepCore; simp only [h1, h2, h3, hFK, hFB, hFO, h4, Bool.false_eq_true, ↓reduceIte, bs1E, respRecs1', mem_support_pure_iff])
            (by unfold authM5B2StepCore; simp only [h1, hUsedEq, h2, hPrinEq, hSpkEq, hOpkEq, hAdvEq, h3, hFK, hFB, hFO, h4, Bool.false_eq_true, ↓reduceIte, bs2E, respRecs1', ← hRsp, mem_support_pure_iff]) hAgE
        simp only [h4, Bool.false_eq_true, ↓reduceIte]
        by_cases h5 : (!(checkAndMarkKyberBaseKeySeen bs1.tr.mst.hyb.base.seenKyberBaseKeys k.val
            msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
            !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk) = true
        · simp only [h5, ↓reduceIte, pure_bind]
          exact hDispatch .noneResp bs1E bs2E
            (by unfold authM5B2StepCore; simp only [h1, h2, h3, hFK, hFB, hFO, h4, h5, Bool.false_eq_true, ↓reduceIte, bs1E, respRecs1', mem_support_pure_iff])
            (by unfold authM5B2StepCore; simp only [h1, hUsedEq, h2, hPrinEq, hSpkEq, hOpkEq, hAdvEq, hSeenEq, h3, hFK, hFB, hFO, h4, h5, Bool.false_eq_true, ↓reduceIte, bs2E, respRecs1', ← hRsp, mem_support_pure_iff]) hAgE
        simp only [h5, Bool.false_eq_true, ↓reduceIte]
        cases hDec : P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
        | none =>
          rw [pure_bind]; exact hDispatch .noneResp bs1E bs2E
            (by unfold authM5B2StepCore; simp only [h1, h2, h3, hFK, hFB, hFO, h4, h5, hDec, Bool.false_eq_true, ↓reduceIte, bs1E, respRecs1', mem_support_pure_iff])
            (by unfold authM5B2StepCore; simp only [h1, hUsedEq, h2, hPrinEq, hSpkEq, hOpkEq, hAdvEq, hSeenEq, h3, hFK, hFB, hFO, h4, h5, hDec, Bool.false_eq_true, ↓reduceIte, bs2E, respRecs1', ← hRsp, mem_support_pure_iff]) hAgE
        | some ss =>
          rcases pk with ⟨kIdx, kEntry⟩; rcases pb with ⟨bIdx, bEntry⟩; rcases po with ⟨oIdx, oEntry⟩
          dsimp only at h4 hDec
          have hbEq : bIdx = (k.val, j.val) :=
            beq_iff_eq.mp (List.find?_some (p := fun (x : (Nat × Nat) × SpkBundleEntry) => x.1 == (k.val, j.val)) hFB)
          subst hbEq
          have hbMem := List.mem_of_find?_eq_some hFB
          dsimp only; simp only [bind_assoc, pure_bind]
          set rKem : _root_.SignalPqxdh.Security.RecvKemRecord :=
            { k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk, pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss }
          exact authM5B2RecvSched_coupling_le b P hP srcSlot rkStar rkZero (.recvOPK k j o msg) k j
            kEntry bEntry (some oEntry.opkPk)
            (buildSecrets (P.x25519 bEntry.spkSk msg.hdr.ikAPk) (P.x25519 kEntry.secIKA0 msg.hdr.ekAPk)
              (P.x25519 bEntry.spkSk msg.hdr.ekAPk) (some (P.x25519 oEntry.opkSk msg.hdr.ekAPk)) ss)
            msg rKem remT remRR remS remR bs1 bs2 hInv1 hRoRootPos hSendPos hRecvPos trivial hDead1F hAg0
            hbMem hKosk hIkLen hEkLen
            (extractDh1_buildSecrets (hP.toWellFormedPrimitivesδ.x25519_len bEntry.spkSk msg.hdr.ikAPk)).symm
            (finishAuthM5RecvOPK false P k j o kEntry bEntry oEntry
              (checkAndMarkKyberBaseKeySeen bs1.tr.mst.hyb.base.seenKyberBaseKeys k.val
                msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).2 msg
              { bs1.tr.mst.hyb with recvKemRecs := rKem :: bs1.tr.mst.hyb.recvKemRecs })
            (finishAuthM5RecvOPK false P k j o kEntry bEntry oEntry
              (checkAndMarkKyberBaseKeySeen bs1.tr.mst.hyb.base.seenKyberBaseKeys k.val
                msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).2 msg
              { bs2.tr.mst.hyb with recvKemRecs := rKem :: bs2.tr.mst.hyb.recvKemRecs })
            cont1 cont2 hDispatch hContDead
            (fun res? roC1' roC2' rrc' irc' mkc' nb' srcs1' srcs2' hit1' hit2' hPh' => by
              dsimp only; unfold finishAuthM5RecvOPK; dsimp only; rw [hBase, hInit, hRecv, hIdl]
              cases res? with
              | none => exact ⟨rfl, hLatF, rfl, rfl, hAdvRo, hSnd, rfl, hLatD, rfl, rfl, rfl, rfl, rfl, rfl, hPh'⟩
              | some _ =>
                cases findHonestPrincipal P bs1.tr.mst.hyb.base.principals msg.hdr.ikAPk with
                | none => exact ⟨rfl, hLatF, rfl, rfl, hAdvRo, hSnd, rfl, hLatD, rfl, rfl, rfl, rfl, rfl, rfl, hPh'⟩
                | some sp => dsimp only; cases (!sp.2.corrupted) <;>
                    exact ⟨rfl, hLatF, rfl, rfl, hAdvRo, hSnd, rfl, hLatD, rfl, rfl, rfl, rfl, rfl, rfl, hPh'⟩)
            (fun ⟨res?, _, _, _, _⟩ => by
              unfold finishAuthM5RecvOPK; dsimp only
              cases res? with
              | none => exact ⟨rfl, rfl, rfl⟩
              | some _ =>
                cases findHonestPrincipal P bs1.tr.mst.hyb.base.principals msg.hdr.ikAPk with
                | none => exact ⟨rfl, rfl, rfl⟩
                | some sp => dsimp only; cases (!sp.2.corrupted) <;> exact ⟨rfl, rfl, rfl⟩)
            (fun sr1 hSr1 => by
              unfold authM5B2StepCore; dsimp only
              simp only [h1, h2, h3, hFK, hFB, hFO, h4, h5, hDec, Bool.false_eq_true, ↓reduceIte]
              rw [MonadAttach.mem_support_bind]; exact ⟨sr1, hSr1, by simp [rKem]⟩)
            (fun sr2 hSr2 => by
              unfold authM5B2StepCore; dsimp only
              simp only [h1, hUsedEq, h2, hPrinEq, hSpkEq, hOpkEq, hAdvEq, hSeenEq, h3, hFK, hFB, hFO, h4,
                h5, hDec, Bool.false_eq_true, ↓reduceIte, ← hRsp]
              rw [MonadAttach.mem_support_bind]; exact ⟨sr2, hSr2, by simp [rKem]⟩)

/-- Step-level continuation coupling for `recvNoOPK`. -/
private theorem authM5B2StepCore_coupling_recvNoOPK_le {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (srcSlot : ℕ) (rkStar rkZero : Bytes)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (remT remRR remS remR : ℕ) (bs1 bs2 : AuthM5B2TraceState S)
    (hInv1 : AuthM5B2RunInv S b P (remT + 1) remRR remS remR bs1)
    (hRoRootPos : isAuthRoRootQuery (.inr (.recvNoOPK k j l msg)) → 0 < remRR)
    (hSendPos : isAuthSendQuery (.inr (.recvNoOPK k j l msg)) → 0 < remS)
    (hRecvPos : isAuthRecvQuery (.inr (.recvNoOPK k j l msg)) → 0 < remR)
    (hDead1F : dead1M5B2 b P srcSlot bs1 = false)
    (hAg : AgreeOffSrcRk srcSlot rkStar rkZero bs1 bs2)
    (cont1 cont2 : AuthResponse × AuthM5B2TraceState S → ProbComp Bool)
    (hDispatch : ∀ r bs1' bs2',
      (r, bs1') ∈ support (authM5B2StepCore true (some srcSlot) (pure rkStar) S P (.recvNoOPK k j l msg) bs1) →
      (r, bs2') ∈ support (authM5B2StepCore true (some srcSlot) (pure rkZero) S P (.recvNoOPK k j l msg) bs2) →
      AgreeOffSrcRk srcSlot rkStar rkZero bs1' bs2' →
      𝒟[cont1 (r, bs1')] {true} ≤ 𝒟[cont2 (r, bs2')] {true})
    (hContDead : ∀ r bs1',
      AuthM5B2RunInv S b P remT
        (remRR - if isAuthRoRootQuery (.inr (.recvNoOPK k j l msg)) then 1 else 0)
        (remS - if isAuthSendQuery (.inr (.recvNoOPK k j l msg)) then 1 else 0)
        (remR - if isAuthRecvQuery (.inr (.recvNoOPK k j l msg)) then 1 else 0) bs1' →
      dead1M5B2 b P srcSlot bs1' = true →
      𝒟[cont1 (r, bs1')] {true} = 0) :
    𝒟[authM5B2StepCore true (some srcSlot) (pure rkStar) S P (.recvNoOPK k j l msg) bs1 >>= cont1] {true} ≤
    𝒟[authM5B2StepCore true (some srcSlot) (pure rkZero) S P (.recvNoOPK k j l msg) bs2 >>= cont2] {true} := by
  have hAg0 := hAg
  rcases hAg with ⟨hLatF, hRc, hNb, hAdvRo, hSnd, hRsp, hLatD, hIrc, hMkc, hInit, hRecv, hIdl, hBase, hPhase⟩
  have hUsedEq : bs2.tr.mst.hyb.base.usedRecvNoOPK = bs1.tr.mst.hyb.base.usedRecvNoOPK := by rw [hBase]
  have hPrinEq : bs2.tr.mst.hyb.base.principals = bs1.tr.mst.hyb.base.principals := by rw [hBase]
  have hSpkEq : bs2.tr.mst.hyb.base.spkBundles = bs1.tr.mst.hyb.base.spkBundles := by rw [hBase]
  have hAdvEq : bs2.tr.mst.hyb.base.advKeys = bs1.tr.mst.hyb.base.advKeys := by rw [hBase]
  have hSeenEq : bs2.tr.mst.hyb.base.seenKyberBaseKeys = bs1.tr.mst.hyb.base.seenKyberBaseKeys := by rw [hBase]
  let respRecs1' :=
    if (msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32) = true then
      { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk } :: bs1.tr.respRecs
    else bs1.tr.respRecs
  let bs1E : AuthM5B2TraceState S :=
    { bs1 with tr := { bs1.tr with respRecs := respRecs1' }, recvCount := bs1.recvCount + 1 }
  let bs2E : AuthM5B2TraceState S :=
    { bs2 with tr := { bs2.tr with respRecs := respRecs1' }, recvCount := bs2.recvCount + 1 }
  have hAgE : AgreeOffSrcRk srcSlot rkStar rkZero bs1E bs2E :=
    ⟨hLatF, by dsimp [bs1E, bs2E]; omega, hNb, hAdvRo, hSnd, rfl, hLatD, hIrc, hMkc, hInit, hRecv, hIdl, hBase, hPhase⟩
  unfold authM5B2StepCore; dsimp only
  rw [← hRsp, hUsedEq, hPrinEq, hSpkEq, hAdvEq, hSeenEq]
  by_cases h1 : (!(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
      msg.hdr.opkId? == none && msg.hdr.ikAPk.length == 32 &&
      msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)) = true
  · simp only [h1, ↓reduceIte, pure_bind]
    exact hDispatch .noneResp bs1E bs2E
      (by unfold authM5B2StepCore; simp only [h1, ↓reduceIte, bs1E, respRecs1', mem_support_pure_iff])
      (by unfold authM5B2StepCore; simp only [h1, ↓reduceIte, bs2E, respRecs1', ← hRsp, mem_support_pure_iff]) hAgE
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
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
  by_cases h2 : bs1.tr.mst.hyb.base.usedRecvNoOPK.contains (k.val, j.val, l.val) = true
  · simp only [h2, ↓reduceIte, pure_bind]
    exact hDispatch .noneResp bs1E bs2E
      (by unfold authM5B2StepCore; simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, bs1E, respRecs1', mem_support_pure_iff])
      (by unfold authM5B2StepCore; simp only [h1, hUsedEq, h2, Bool.false_eq_true, ↓reduceIte, bs2E, respRecs1', ← hRsp, mem_support_pure_iff]) hAgE
  simp only [h2, Bool.false_eq_true, ↓reduceIte]
  by_cases h3 : (!koskSenderOk P bs1.tr.mst.hyb.base.principals bs1.tr.mst.hyb.base.advKeys msg.hdr.ikAPk) = true
  · simp only [h3, ↓reduceIte, pure_bind]
    exact hDispatch .noneResp bs1E bs2E
      (by unfold authM5B2StepCore; simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, bs1E, respRecs1', mem_support_pure_iff])
      (by unfold authM5B2StepCore; simp only [h1, hUsedEq, h2, hPrinEq, hAdvEq, h3, Bool.false_eq_true, ↓reduceIte, bs2E, respRecs1', ← hRsp, mem_support_pure_iff]) hAgE
  simp only [h3, Bool.false_eq_true, ↓reduceIte]
  have hKosk : koskSenderOk P bs1.tr.mst.hyb.base.principals bs1.tr.mst.hyb.base.advKeys msg.hdr.ikAPk = true := by
    cases hC : koskSenderOk P bs1.tr.mst.hyb.base.principals bs1.tr.mst.hyb.base.advKeys msg.hdr.ikAPk
    · exfalso; exact h3 (by rw [hC]; rfl)
    · rfl
  cases hFK : bs1.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none =>
    rw [pure_bind]; exact hDispatch .noneResp bs1E bs2E
      (by unfold authM5B2StepCore; simp only [h1, h2, h3, hFK, Bool.false_eq_true, ↓reduceIte, bs1E, respRecs1', mem_support_pure_iff])
      (by unfold authM5B2StepCore; simp only [h1, hUsedEq, h2, hPrinEq, hAdvEq, h3, hFK, Bool.false_eq_true, ↓reduceIte, bs2E, respRecs1', ← hRsp, mem_support_pure_iff]) hAgE
  | some pk =>
    cases hFB : bs1.tr.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none =>
      rw [pure_bind]; exact hDispatch .noneResp bs1E bs2E
        (by unfold authM5B2StepCore; simp only [h1, h2, h3, hFK, hFB, Bool.false_eq_true, ↓reduceIte, bs1E, respRecs1', mem_support_pure_iff])
        (by unfold authM5B2StepCore; simp only [h1, hUsedEq, h2, hPrinEq, hSpkEq, hAdvEq, h3, hFK, hFB, Bool.false_eq_true, ↓reduceIte, bs2E, respRecs1', ← hRsp, mem_support_pure_iff]) hAgE
    | some pb =>
      dsimp only
      by_cases h5 : (!(checkAndMarkKyberBaseKeySeen bs1.tr.mst.hyb.base.seenKyberBaseKeys k.val
          msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
          !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk) = true
      · simp only [h5, ↓reduceIte, pure_bind]
        exact hDispatch .noneResp bs1E bs2E
          (by unfold authM5B2StepCore; simp only [h1, h2, h3, hFK, hFB, h5, Bool.false_eq_true, ↓reduceIte, bs1E, respRecs1', mem_support_pure_iff])
          (by unfold authM5B2StepCore; simp only [h1, hUsedEq, h2, hPrinEq, hSpkEq, hAdvEq, hSeenEq, h3, hFK, hFB, h5, Bool.false_eq_true, ↓reduceIte, bs2E, respRecs1', ← hRsp, mem_support_pure_iff]) hAgE
      simp only [h5, Bool.false_eq_true, ↓reduceIte]
      cases hDec : P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
      | none =>
        rw [pure_bind]; exact hDispatch .noneResp bs1E bs2E
          (by unfold authM5B2StepCore; simp only [h1, h2, h3, hFK, hFB, h5, hDec, Bool.false_eq_true, ↓reduceIte, bs1E, respRecs1', mem_support_pure_iff])
          (by unfold authM5B2StepCore; simp only [h1, hUsedEq, h2, hPrinEq, hSpkEq, hAdvEq, hSeenEq, h3, hFK, hFB, h5, hDec, Bool.false_eq_true, ↓reduceIte, bs2E, respRecs1', ← hRsp, mem_support_pure_iff]) hAgE
      | some ss =>
        rcases pk with ⟨kIdx, kEntry⟩; rcases pb with ⟨bIdx, bEntry⟩
        dsimp only at hDec
        have hbEq : bIdx = (k.val, j.val) :=
          beq_iff_eq.mp (List.find?_some (p := fun (x : (Nat × Nat) × SpkBundleEntry) => x.1 == (k.val, j.val)) hFB)
        subst hbEq
        have hbMem := List.mem_of_find?_eq_some hFB
        dsimp only; simp only [bind_assoc, pure_bind]
        set rKem : _root_.SignalPqxdh.Security.RecvKemRecord :=
          { k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk, pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss }
        exact authM5B2RecvSched_coupling_le b P hP srcSlot rkStar rkZero (.recvNoOPK k j l msg) k j
          kEntry bEntry none
          (buildSecrets (P.x25519 bEntry.spkSk msg.hdr.ikAPk) (P.x25519 kEntry.secIKA0 msg.hdr.ekAPk)
            (P.x25519 bEntry.spkSk msg.hdr.ekAPk) none ss)
          msg rKem remT remRR remS remR bs1 bs2 hInv1 hRoRootPos hSendPos hRecvPos trivial hDead1F hAg0
          hbMem hKosk hIkLen hEkLen
          (extractDh1_buildSecrets (hP.toWellFormedPrimitivesδ.x25519_len bEntry.spkSk msg.hdr.ikAPk)).symm
          (finishAuthM5RecvNoOPK false P k j l kEntry bEntry
            (checkAndMarkKyberBaseKeySeen bs1.tr.mst.hyb.base.seenKyberBaseKeys k.val
              msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).2 msg
            { bs1.tr.mst.hyb with recvKemRecs := rKem :: bs1.tr.mst.hyb.recvKemRecs })
          (finishAuthM5RecvNoOPK false P k j l kEntry bEntry
            (checkAndMarkKyberBaseKeySeen bs1.tr.mst.hyb.base.seenKyberBaseKeys k.val
              msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).2 msg
            { bs2.tr.mst.hyb with recvKemRecs := rKem :: bs2.tr.mst.hyb.recvKemRecs })
          cont1 cont2 hDispatch hContDead
          (fun res? roC1' roC2' rrc' irc' mkc' nb' srcs1' srcs2' hit1' hit2' hPh' => by
            dsimp only; unfold finishAuthM5RecvNoOPK; dsimp only; rw [hBase, hInit, hRecv, hIdl]
            cases res? with
            | none => exact ⟨rfl, hLatF, rfl, rfl, hAdvRo, hSnd, rfl, hLatD, rfl, rfl, rfl, rfl, rfl, rfl, hPh'⟩
            | some _ =>
              cases findHonestPrincipal P bs1.tr.mst.hyb.base.principals msg.hdr.ikAPk with
              | none => exact ⟨rfl, hLatF, rfl, rfl, hAdvRo, hSnd, rfl, hLatD, rfl, rfl, rfl, rfl, rfl, rfl, hPh'⟩
              | some sp => dsimp only; cases (!sp.2.corrupted) <;>
                  exact ⟨rfl, hLatF, rfl, rfl, hAdvRo, hSnd, rfl, hLatD, rfl, rfl, rfl, rfl, rfl, rfl, hPh'⟩)
          (fun ⟨res?, _, _, _, _⟩ => by
            unfold finishAuthM5RecvNoOPK; dsimp only
            cases res? with
            | none => exact ⟨rfl, rfl, rfl⟩
            | some _ =>
              cases findHonestPrincipal P bs1.tr.mst.hyb.base.principals msg.hdr.ikAPk with
              | none => exact ⟨rfl, rfl, rfl⟩
              | some sp => dsimp only; cases (!sp.2.corrupted) <;> exact ⟨rfl, rfl, rfl⟩)
          (fun sr1 hSr1 => by
            unfold authM5B2StepCore; dsimp only
            simp only [h1, h2, h3, hFK, hFB, h5, hDec, Bool.false_eq_true, ↓reduceIte]
            rw [MonadAttach.mem_support_bind]; exact ⟨sr1, hSr1, by simp [rKem]⟩)
          (fun sr2 hSr2 => by
            unfold authM5B2StepCore; dsimp only
            simp only [h1, hUsedEq, h2, hPrinEq, hSpkEq, hAdvEq, hSeenEq, h3, hFK, hFB, h5, hDec,
              Bool.false_eq_true, ↓reduceIte, ← hRsp]
            rw [MonadAttach.mem_support_bind]; exact ⟨sr2, hSr2, by simp [rKem]⟩)

/-- Step-level continuation coupling for `authM5B2StepCore true (some srcSlot) (pure rkStar)` vs
    `authM5B2StepCore true (some srcSlot) (pure rkZero)`. -/
private theorem authM5B2StepCore_coupling_le {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (srcSlot : ℕ) (rkStar rkZero : Bytes)
    (q : AuthQuery S) (remT remRR remS remR : ℕ) (bs1 bs2 : AuthM5B2TraceState S)
    (hInv1 : AuthM5B2RunInv S b P (remT + 1) remRR remS remR bs1)
    (hInv2 : AuthM5B2RunInv S b P (remT + 1) remRR remS remR bs2)
    (hRoRootPos : isAuthRoRootQuery (.inr q) → 0 < remRR)
    (hSendPos : isAuthSendQuery (.inr q) → 0 < remS)
    (hRecvPos : isAuthRecvQuery (.inr q) → 0 < remR)
    (hDead1F : dead1M5B2 b P srcSlot bs1 = false)
    (hWin2F : win2M5B2 rkStar bs2 = false)
    (hAg : AgreeOffSrcRk srcSlot rkStar rkZero bs1 bs2)
    (cont1 cont2 : AuthResponse × AuthM5B2TraceState S → ProbComp Bool)
    (hContDead : ∀ r bs1',
      AuthM5B2RunInv S b P remT
        (remRR - if isAuthRoRootQuery (.inr q) then 1 else 0)
        (remS - if isAuthSendQuery (.inr q) then 1 else 0)
        (remR - if isAuthRecvQuery (.inr q) then 1 else 0) bs1' →
      dead1M5B2 b P srcSlot bs1' = true →
      𝒟[cont1 (r, bs1')] {true} = 0)
    (hContWin : ∀ r bs2',
      AuthM5B2RunInv S b P remT
        (remRR - if isAuthRoRootQuery (.inr q) then 1 else 0)
        (remS - if isAuthSendQuery (.inr q) then 1 else 0)
        (remR - if isAuthRecvQuery (.inr q) then 1 else 0) bs2' →
      win2M5B2 rkStar bs2' = true →
      𝒟[cont2 (r, bs2')] {true} = 1)
    (hContSync : ∀ r bs1' bs2',
      AuthM5B2RunInv S b P remT
        (remRR - if isAuthRoRootQuery (.inr q) then 1 else 0)
        (remS - if isAuthSendQuery (.inr q) then 1 else 0)
        (remR - if isAuthRecvQuery (.inr q) then 1 else 0) bs1' →
      AuthM5B2RunInv S b P remT
        (remRR - if isAuthRoRootQuery (.inr q) then 1 else 0)
        (remS - if isAuthSendQuery (.inr q) then 1 else 0)
        (remR - if isAuthRecvQuery (.inr q) then 1 else 0) bs2' →
      dead1M5B2 b P srcSlot bs1' = false →
      win2M5B2 rkStar bs2' = false →
      AgreeOffSrcRk srcSlot rkStar rkZero bs1' bs2' →
      𝒟[cont1 (r, bs1')] {true} ≤ 𝒟[cont2 (r, bs2')] {true}) :
    𝒟[authM5B2StepCore true (some srcSlot) (pure rkStar) S P q bs1 >>= cont1] {true} ≤
    𝒟[authM5B2StepCore true (some srcSlot) (pure rkZero) S P q bs2 >>= cont2] {true} := by
  have hDispatch : ∀ r bs1' bs2',
      (r, bs1') ∈ support (authM5B2StepCore true (some srcSlot) (pure rkStar) S P q bs1) →
      (r, bs2') ∈ support (authM5B2StepCore true (some srcSlot) (pure rkZero) S P q bs2) →
      AgreeOffSrcRk srcSlot rkStar rkZero bs1' bs2' →
      𝒟[cont1 (r, bs1')] {true} ≤ 𝒟[cont2 (r, bs2')] {true} := by
    intro r bs1' bs2' hSup1 hSup2 hAg'
    have hI1' := (authM5B2StepCore_preserves_inv b P hP true (some srcSlot) (pure rkStar) q
      remT remRR remS remR bs1 hInv1 hRoRootPos hSendPos hRecvPos hSup1).1
    have hI2' := (authM5B2StepCore_preserves_inv b P hP true (some srcSlot) (pure rkZero) q
      remT remRR remS remR bs2 hInv2 hRoRootPos hSendPos hRecvPos hSup2).1
    cases hD1 : dead1M5B2 b P srcSlot bs1'
    · cases hW2 : win2M5B2 rkStar bs2'
      · exact hContSync r bs1' bs2' hI1' hI2' hD1 hW2 hAg'
      · rw [hContWin r bs2' hI2' hW2]; exact MeasureTheory.prob_le_one
    · rw [hContDead r bs1' hI1' hD1]; exact zero_le
  have hKillLhs :
      (∀ x ∈ support (authM5B2StepCore true (some srcSlot) (pure rkStar) S P q bs1),
        dead1M5B2 b P srcSlot x.2 = true) →
      𝒟[authM5B2StepCore true (some srcSlot) (pure rkStar) S P q bs1 >>= cont1] {true} ≤
      𝒟[authM5B2StepCore true (some srcSlot) (pure rkZero) S P q bs2 >>= cont2] {true} := by
    intro hAllDead
    rw [evalDist_bind_true_eq_zero_of_support _ _ (fun x hx => by
      have hI1' := (authM5B2StepCore_preserves_inv b P hP true (some srcSlot) (pure rkStar) q
        remT remRR remS remR bs1 hInv1 hRoRootPos hSendPos hRecvPos hx).1
      exact hContDead x.1 x.2 hI1' (hAllDead x hx))]
    exact zero_le
  cases q with
  | sendOPK u i bundle m0 m1 =>
    unfold authM5B2StepCore; dsimp only
    by_cases hOpt : bundle.opkB?.isNone = true
    · simp only [hOpt, ↓reduceIte, pure_bind]
      exact hDispatch .noneResp bs1 bs2
        (by unfold authM5B2StepCore; simp [hOpt]) (by unfold authM5B2StepCore; simp [hOpt]) hAg
    · simp only [hOpt, Bool.false_eq_true, ↓reduceIte]
      exact authM5B2StepCore_coupling_sendStep_le b P hP srcSlot rkStar rkZero
        (.sendOPK u i bundle m0 m1) (.sendOPK u i) u bundle m0 m1 (Or.inl ⟨i, rfl⟩) remT remRR remS remR
        bs1 bs2 hInv1 hRoRootPos hSendPos hRecvPos hDead1F hAg cont1 cont2 hDispatch hContDead
        (fun x hx => by unfold authM5B2StepCore; simp only [hOpt, Bool.false_eq_true, ↓reduceIte]; exact hx)
        (fun x hx => by unfold authM5B2StepCore; simp only [hOpt, Bool.false_eq_true, ↓reduceIte]; exact hx)
  | sendNoOPK u i bundle m0 m1 =>
    unfold authM5B2StepCore; dsimp only
    by_cases hOpt : bundle.opkB?.isSome = true
    · simp only [hOpt, ↓reduceIte, pure_bind]
      exact hDispatch .noneResp bs1 bs2
        (by unfold authM5B2StepCore; simp [hOpt]) (by unfold authM5B2StepCore; simp [hOpt]) hAg
    · simp only [hOpt, Bool.false_eq_true, ↓reduceIte]
      exact authM5B2StepCore_coupling_sendStep_le b P hP srcSlot rkStar rkZero
        (.sendNoOPK u i bundle m0 m1) (.sendNoOPK u i) u bundle m0 m1 (Or.inr ⟨i, rfl⟩) remT remRR remS remR
        bs1 bs2 hInv1 hRoRootPos hSendPos hRecvPos hDead1F hAg cont1 cont2 hDispatch hContDead
        (fun x hx => by unfold authM5B2StepCore; simp only [hOpt, Bool.false_eq_true, ↓reduceIte]; exact hx)
        (fun x hx => by unfold authM5B2StepCore; simp only [hOpt, Bool.false_eq_true, ↓reduceIte]; exact hx)
  | recvOPK k j o msg =>
    exact authM5B2StepCore_coupling_recvOPK_le b P hP srcSlot rkStar rkZero k j o msg
      remT remRR remS remR bs1 bs2 hInv1 hRoRootPos hSendPos hRecvPos hDead1F hAg cont1 cont2 hDispatch hContDead
  | recvNoOPK k j l msg =>
    exact authM5B2StepCore_coupling_recvNoOPK_le b P hP srcSlot rkStar rkZero k j l msg
      remT remRR remS remR bs1 bs2 hInv1 hRoRootPos hSendPos hRecvPos hDead1F hAg cont1 cont2 hDispatch hContDead
  | _ =>
    exact authM5B2StepCore_coupling_basic_le b P hP srcSlot rkStar rkZero _ remT remRR remS remR
      bs1 bs2 hInv1 hInv2 hRoRootPos hSendPos hRecvPos hDead1F hWin2F hAg cont1 cont2 hDispatch hKillLhs trivial

/-! ## Sections 4–6: Parameterized full-execution coupling, `rkStar` integration, and union bounds -/

private def implParamC (stopOnHit lazyB2 : Bool) (targetSrc : Option ℕ) (sampRk : ProbComp Bytes)
    (S : Setup) (P : Primitives) :
    QueryImpl (authSpec S) (StateT (AuthM5B2TraceState S) ProbComp) :=
  if stopOnHit then pqxdhAuthM5B2ImplStop lazyB2 targetSrc sampRk S P
  else pqxdhAuthM5B2ImplCore lazyB2 targetSrc sampRk S P

private def runParamC (stopOnHit lazyB2 : Bool) (targetSrc : Option ℕ) (sampRk : ProbComp Bytes)
    (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    ProbComp (Bool × Bool × AuthM5B2TraceState S) :=
  if stopOnHit then runAuthM5B2TraceStopCore lazyB2 targetSrc sampRk S P A
  else runAuthM5B2TraceCore lazyB2 targetSrc sampRk S P A

private theorem authM5B2RunInv_mono {S : Setup} {b : QueryBudget} {P : Primitives}
    {remT remT' remRR remRR' remS remS' remR remR' : ℕ} {bs : AuthM5B2TraceState S}
    (hT : remT' ≤ remT) (hRR : remRR' ≤ remRR) (hS : remS' ≤ remS) (hR : remR' ≤ remR)
    (hInv : AuthM5B2RunInv S b P remT remRR remS remR bs) :
    AuthM5B2RunInv S b P remT' remRR' remS' remR' bs where
  validKS := hInv.validKS
  validIdeal := hInv.validIdeal
  advRoLen := by have := hInv.advRoLen; omega
  advKeyLen := by have := hInv.advKeyLen; omega
  sendRecsLen := by have := hInv.sendRecsLen; omega
  respRecsLen := by have := hInv.respRecsLen; omega
  recvCountLe := by have := hInv.recvCountLe; omega
  nonB2Len := by have := hInv.nonB2Len; omega
  sendRecsSenders := hInv.sendRecsSenders
  validB2Srcs := hInv.validB2Srcs
  b2SrcNodup := hInv.b2SrcNodup
  b2LatchedLt := hInv.b2LatchedLt
  roOrigin := hInv.roOrigin
  hitSound := hInv.hitSound

private theorem simulateQ_implParamC_preserves_inv {S : Setup} (stopOnHit : Bool) (b : QueryBudget)
    (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) (lazyB2 : Bool)
    (targetSrc : Option ℕ) (sampRk : ProbComp Bytes) :
    ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
      (remT remRR remS remR : ℕ) (bs : AuthM5B2TraceState S),
      OracleComp.IsQueryBoundP oa (fun q => isGameQuery q = true) remT →
      OracleComp.IsQueryBoundP oa (isAuthRoRootQuery (S := S)) remRR →
      OracleComp.IsQueryBoundP oa (isAuthSendQuery (S := S)) remS →
      OracleComp.IsQueryBoundP oa (isAuthRecvQuery (S := S)) remR →
      AuthM5B2RunInv S b P remT remRR remS remR bs →
      ∀ x ∈ support ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5B2TraceState S) ProbComp) +
          implParamC stopOnHit lazyB2 targetSrc sampRk S P) oa).run bs),
        AuthM5B2RunInv S b P 0 0 0 0 x.2 := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro remT remRR remS remR bs _ _ _ _ hInv x hx
    rw [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hx; subst hx
    exact authM5B2RunInv_mono (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hInv
  | query_bind t mx ih =>
    intro remT remRR remS remR bs hT hRR hS hR hInv x hx
    rw [OracleComp.isQueryBoundP_query_bind_iff] at hT hRR hS hR
    rcases t with uq | gq
    · rw [simulateQ_run_query_inl, MonadAttach.mem_support_bind] at hx; rcases hx with ⟨u, _, hx⟩
      have hT' := hT.2 u; have hRR' := hRR.2 u; have hS' := hS.2 u; have hR' := hR.2 u
      simp only [isGameQuery, isAuthRoRootQuery, isAuthSendQuery, isAuthRecvQuery, Bool.false_eq_true,
          ↓reduceIte] at hT' hRR' hS' hR'
      exact ih u remT remRR remS remR bs hT' hRR' hS' hR' hInv x hx
    · rw [simulateQ_run_query_inr, MonadAttach.mem_support_bind] at hx; rcases hx with ⟨⟨r, bs'⟩, hStep, hx⟩
      have hTPos : 0 < remT := hT.1.resolve_left (fun h => h rfl)
      obtain ⟨remT', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remT ≠ 0)
      have hT' := hT.2 r; have hTG : isGameQuery (Sum.inr gq : Nat ⊕ AuthQuery S) = true := rfl
      simp only [hTG, ↓reduceIte, Nat.succ_sub_one] at hT'
      have hSubIf : ∀ (Q : Prop) [Decidable Q] (n : ℕ), (n - if Q then 1 else 0) = if Q then n - 1 else n := by
        intro Q _ n; split_ifs <;> omega
      have hCore : (r, bs') ∈ support (authM5B2StepCore lazyB2 targetSrc sampRk S P gq bs) →
          AuthM5B2RunInv S b P 0 0 0 0 x.2 := by
        intro hC
        have hInv' := (authM5B2StepCore_preserves_inv b P hP lazyB2 targetSrc sampRk gq
          remT' remRR remS remR bs hInv
          (fun h => hRR.1.resolve_left (fun hn => hn h))
          (fun h => hS.1.resolve_left (fun hn => hn h))
          (fun h => hR.1.resolve_left (fun hn => hn h)) hC).1
        rw [hSubIf, hSubIf, hSubIf] at hInv'
        exact ih r remT' _ _ _ bs' hT' (hRR.2 r) (hS.2 r) (hR.2 r) hInv' x hx
      cases stopOnHit
      · simp only [implParamC, Bool.false_eq_true, ↓reduceIte, pqxdhAuthM5B2ImplCore, StateT.run_mk] at hStep
        exact hCore hStep
      · simp only [implParamC, ↓reduceIte, pqxdhAuthM5B2ImplStop, StateT.run_mk] at hStep
        unfold authM5B2StepStop at hStep
        by_cases hStop : (!bs.b2RootHitAtRec.isEmpty) = true
        · simp only [hStop, ↓reduceIte, mem_support_pure_iff] at hStep
          injection hStep with _ hBsEq; subst hBsEq
          exact ih r remT' _ _ _ bs' hT' (hRR.2 r) (hS.2 r) (hR.2 r)
            (authM5B2RunInv_mono (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega) hInv) x hx
        · simp only [hStop, Bool.false_eq_true, ↓reduceIte] at hStep; exact hCore hStep

private theorem simulateQ_b2_stop_const_of_stopped {S : Setup} (lazyB2 : Bool)
    (targetSrc : Option ℕ) (sampRk : ProbComp Bytes) (P : Primitives) :
    ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α) (bs : AuthM5B2TraceState S),
      (!bs.b2RootHitAtRec.isEmpty) = true →
      ∀ x ∈ support ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5B2TraceState S) ProbComp) +
          pqxdhAuthM5B2ImplStop lazyB2 targetSrc sampRk S P) oa).run bs),
        x.2 = bs := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro bs _ x hx
    rw [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hx; subst hx; rfl
  | query_bind t mx ih =>
    intro bs hStop x hx
    rcases t with uq | gq
    · rw [simulateQ_run_query_inl, MonadAttach.mem_support_bind] at hx; rcases hx with ⟨u, _, hx⟩
      exact ih u bs hStop x hx
    · rw [simulateQ_run_query_inr, MonadAttach.mem_support_bind] at hx; rcases hx with ⟨⟨r, bs'⟩, hStep, hx⟩
      dsimp only [pqxdhAuthM5B2ImplStop, StateT.run_mk] at hStep
      unfold authM5B2StepStop at hStep; simp only [hStop, ↓reduceIte, mem_support_pure_iff] at hStep
      injection hStep with _ hBsEq; subst hBsEq; exact ih r bs' hStop x hx

private theorem evalDist_sim1_param_eq_zero_of_dead1 {S : Setup} (stopOnHit : Bool) (b : QueryBudget)
    (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) (srcSlot : ℕ) (rkStar : Bytes) :
    ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
      (remT remRR remS remR : ℕ) (bs : AuthM5B2TraceState S),
      OracleComp.IsQueryBoundP oa (fun q => isGameQuery q = true) remT →
      OracleComp.IsQueryBoundP oa (isAuthRoRootQuery (S := S)) remRR →
      OracleComp.IsQueryBoundP oa (isAuthSendQuery (S := S)) remS →
      OracleComp.IsQueryBoundP oa (isAuthRecvQuery (S := S)) remR →
      AuthM5B2RunInv S b P remT remRR remS remR bs →
      dead1M5B2 b P srcSlot bs = true →
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5B2TraceState S) ProbComp) +
          implParamC stopOnHit true (some srcSlot) (pure rkStar) S P) oa).run bs >>=
        fun p => pure (obs1M5B2 b P srcSlot p.2)] {true} = 0 := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro remT remRR remS remR bs _ _ _ _ hInv hDead
    rw [simulateQ_pure, StateT.run_pure, pure_bind, obs1M5B2_eq_false_of_dead1 b P srcSlot _ _ _ _ _ hInv hDead]; simp
  | query_bind t mx ih =>
    intro remT remRR remS remR bs hT hRR hS hR hInv hDead
    rw [OracleComp.isQueryBoundP_query_bind_iff] at hT hRR hS hR
    rcases t with uq | gq
    · rw [simulateQ_run_query_inl, bind_assoc]
      refine evalDist_bind_true_eq_zero_of_support ($ᵗ Fin (uq + 1)) _ (fun u _ => ?_)
      have hT' := hT.2 u; have hRR' := hRR.2 u; have hS' := hS.2 u; have hR' := hR.2 u
      simp only [isGameQuery, isAuthRoRootQuery, isAuthSendQuery, isAuthRecvQuery, Bool.false_eq_true,
          ↓reduceIte] at hT' hRR' hS' hR'
      exact ih u remT remRR remS remR bs hT' hRR' hS' hR' hInv hDead
    · rw [simulateQ_run_query_inr, bind_assoc]
      have hTPos : 0 < remT := hT.1.resolve_left (fun h => h rfl)
      obtain ⟨remT', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remT ≠ 0)
      have hSubIf : ∀ (Q : Prop) [Decidable Q] (n : ℕ), (n - if Q then 1 else 0) = if Q then n - 1 else n := by
        intro Q _ n; split_ifs <;> omega
      have hCoreStep :
          𝒟[authM5B2StepCore true (some srcSlot) (pure rkStar) S P gq bs >>= fun x =>
            (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
                (StateT (AuthM5B2TraceState S) ProbComp) +
              implParamC stopOnHit true (some srcSlot) (pure rkStar) S P) (mx x.1)).run x.2 >>=
            fun p => pure (obs1M5B2 b P srcSlot p.2)] {true} = 0 := by
        refine evalDist_bind_true_eq_zero_of_support _ _ (fun x hx => ?_)
        rcases authM5B2StepCore_preserves_inv b P hP true (some srcSlot) (pure rkStar) gq
          remT' remRR remS remR bs hInv
          (fun h => hRR.1.resolve_left (fun hn => hn h))
          (fun h => hS.1.resolve_left (fun hn => hn h))
          (fun h => hR.1.resolve_left (fun hn => hn h)) hx with
          ⟨hI', _, _, _, _, hAb1, hDh1, _⟩
        have hD' : dead1M5B2 b P srcSlot x.2 = true := by
          unfold dead1M5B2 at hDead ⊢
          rcases Bool.or_eq_true_iff.mp hDead with h12 | h3
          · rcases Bool.or_eq_true_iff.mp h12 with hAb | hDh
            · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl (hAb1 hAb))))
            · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inr (hDh1 hDh))))
          · exact Bool.or_eq_true_iff.mpr (Or.inr
              (isSrcPrinCorruptedAndUnlatched_mono_step b P true (some srcSlot) (pure rkStar) srcSlot gq
                remT' remRR remS remR bs hInv hx h3))
        rw [hSubIf, hSubIf, hSubIf] at hI'
        have hT' := hT.2 x.1; have hTG : isGameQuery (Sum.inr gq : Nat ⊕ AuthQuery S) = true := rfl
        simp only [hTG, ↓reduceIte, Nat.succ_sub_one] at hT'
        exact ih x.1 remT' _ _ _ x.2 hT' (hRR.2 x.1) (hS.2 x.1) (hR.2 x.1) hI' hD'
      cases stopOnHit
      · simp only [implParamC, Bool.false_eq_true, ↓reduceIte, pqxdhAuthM5B2ImplCore, StateT.run_mk]
        exact hCoreStep
      · simp only [implParamC, ↓reduceIte, pqxdhAuthM5B2ImplStop, StateT.run_mk]
        unfold authM5B2StepStop
        by_cases hStop : (!bs.b2RootHitAtRec.isEmpty) = true
        · simp only [hStop, ↓reduceIte, pure_bind]
          have hT' := hT.2 .noneResp; have hTG : isGameQuery (Sum.inr gq : Nat ⊕ AuthQuery S) = true := rfl
          simp only [hTG, ↓reduceIte, Nat.succ_sub_one] at hT'
          exact ih .noneResp remT' _ _ _ bs hT' (hRR.2 _) (hS.2 _) (hR.2 _)
            (authM5B2RunInv_mono (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega) hInv) hDead
        · simp only [hStop, Bool.false_eq_true, ↓reduceIte]; exact hCoreStep

private theorem simulateQ_b2_param_coupling_le {S : Setup} (stopOnHit : Bool) (b : QueryBudget)
    (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) (srcSlot : ℕ) (rkStar rkZero : Bytes) :
    ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
      (remT remRR remS remR : ℕ) (bs1 bs2 : AuthM5B2TraceState S),
      OracleComp.IsQueryBoundP oa (fun q => isGameQuery q = true) remT →
      OracleComp.IsQueryBoundP oa (isAuthRoRootQuery (S := S)) remRR →
      OracleComp.IsQueryBoundP oa (isAuthSendQuery (S := S)) remS →
      OracleComp.IsQueryBoundP oa (isAuthRecvQuery (S := S)) remR →
      AuthM5B2RunInv S b P remT remRR remS remR bs1 →
      AuthM5B2RunInv S b P remT remRR remS remR bs2 →
      dead1M5B2 b P srcSlot bs1 = false →
      win2M5B2 rkStar bs2 = false →
      AgreeOffSrcRk srcSlot rkStar rkZero bs1 bs2 →
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5B2TraceState S) ProbComp) +
          implParamC stopOnHit true (some srcSlot) (pure rkStar) S P) oa).run bs1 >>=
        fun p => pure (obs1M5B2 b P srcSlot p.2)] {true} ≤
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5B2TraceState S) ProbComp) +
          pqxdhAuthM5B2ImplCore true (some srcSlot) (pure rkZero) S P) oa).run bs2 >>=
        fun p => pure (win2M5B2 rkStar p.2)] {true} := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro remT remRR remS remR bs1 bs2 _ _ _ _ _ _ _ hWinF hAg
    rw [simulateQ_pure, StateT.run_pure, pure_bind, simulateQ_pure, StateT.run_pure, pure_bind]
    rw [obs1M5B2_eq_false_of_agree_not_win2 b P srcSlot rkStar rkZero hWinF hAg]; simp
  | query_bind t mx ih =>
    intro remT remRR remS remR bs1 bs2 hT hRR hS hR hInv1 hInv2 hDeadF hWinF hAg
    by_cases hStopHit : (stopOnHit && !bs1.b2RootHitAtRec.isEmpty) = true
    · rcases Bool.and_eq_true_iff.mp hStopHit with ⟨hSt, hStop⟩
      subst hSt
      have hZero :
          𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
                (StateT (AuthM5B2TraceState S) ProbComp) +
              pqxdhAuthM5B2ImplStop true (some srcSlot) (pure rkStar) S P)
              (liftM (OracleSpec.query t) >>= mx)).run bs1 >>=
            fun p => pure (obs1M5B2 b P srcSlot p.2)] {true} = 0 := by
        refine evalDist_bind_true_eq_zero_of_support _ _ (fun x hx => ?_)
        have hEq := simulateQ_b2_stop_const_of_stopped true (some srcSlot) (pure rkStar) P
          (liftM (OracleSpec.query t) >>= mx) bs1 hStop x hx
        rw [hEq, obs1M5B2_eq_false_of_agree_not_win2 b P srcSlot rkStar rkZero hWinF hAg]; simp
      simp only [implParamC, ↓reduceIte]; rw [hZero]; exact zero_le
    · rw [OracleComp.isQueryBoundP_query_bind_iff] at hT hRR hS hR
      rcases hT with ⟨hT0, hTCont⟩; rcases hRR with ⟨hRR0, hRRCont⟩
      rcases hS with ⟨hS0, hSCont⟩; rcases hR with ⟨hR0, hRCont⟩
      rcases t with uq | gq
      · rw [simulateQ_run_query_inl, simulateQ_run_query_inl, bind_assoc, bind_assoc]
        refine evalDist_bind_true_le_of_support ($ᵗ Fin (uq + 1)) _ _ (fun u _ => ?_)
        have hT' := hTCont u; have hRR' := hRRCont u; have hS' := hSCont u; have hR' := hRCont u
        simp only [isGameQuery, isAuthRoRootQuery, isAuthSendQuery, isAuthRecvQuery, Bool.false_eq_true,
            ↓reduceIte] at hT' hRR' hS' hR'
        exact ih u remT remRR remS remR bs1 bs2 hT' hRR' hS' hR' hInv1 hInv2 hDeadF hWinF hAg
      · rw [simulateQ_run_query_inr, simulateQ_run_query_inr, bind_assoc, bind_assoc]
        have hTPos : 0 < remT := hT0.resolve_left (fun h => h rfl)
        obtain ⟨remT', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remT ≠ 0)
        have hSubIf : ∀ (Q : Prop) [Decidable Q] (n : ℕ), (n - if Q then 1 else 0) = if Q then n - 1 else n := by
          intro Q _ n; split_ifs <;> omega
        have hStepEq : (implParamC stopOnHit true (some srcSlot) (pure rkStar) S P gq).run bs1 =
            authM5B2StepCore true (some srcSlot) (pure rkStar) S P gq bs1 := by
          cases stopOnHit
          · rfl
          · have hStopF : (!bs1.b2RootHitAtRec.isEmpty) = false := by
              cases hC : (!bs1.b2RootHitAtRec.isEmpty)
              · rfl
              · exfalso; exact hStopHit (by simp [hC])
            simp only [implParamC, ↓reduceIte, pqxdhAuthM5B2ImplStop, StateT.run_mk]
            unfold authM5B2StepStop; simp only [hStopF, Bool.false_eq_true, ↓reduceIte]
        rw [hStepEq]; dsimp only [pqxdhAuthM5B2ImplCore]
        exact authM5B2StepCore_coupling_le b P hP srcSlot rkStar rkZero gq remT' remRR remS remR
          bs1 bs2 hInv1 hInv2
          (fun h => hRR0.resolve_left (fun hn => hn h))
          (fun h => hS0.resolve_left (fun hn => hn h))
          (fun h => hR0.resolve_left (fun hn => hn h))
          hDeadF hWinF hAg
          (fun p => (simulateQ
              (QueryImpl.liftTarget (StateT (AuthM5B2TraceState S) ProbComp)
                (QueryImpl.ofLift unifSpec ProbComp) +
                implParamC stopOnHit true (some srcSlot) (pure rkStar) S P)
              (mx p.1)).run p.2 >>= fun y => pure (obs1M5B2 b P srcSlot y.2))
          (fun p => (simulateQ
              (QueryImpl.liftTarget (StateT (AuthM5B2TraceState S) ProbComp)
                (QueryImpl.ofLift unifSpec ProbComp) +
                pqxdhAuthM5B2ImplCore true (some srcSlot) (pure rkZero) S P)
              (mx p.1)).run p.2 >>= fun y => pure (win2M5B2 rkStar y.2))
          (fun r bs1' hI1' hD1 => by
            rw [hSubIf, hSubIf, hSubIf] at hI1'
            have hT' := hTCont r; have hTG : isGameQuery (Sum.inr gq : Nat ⊕ AuthQuery S) = true := rfl
            simp only [hTG, ↓reduceIte, Nat.succ_sub_one] at hT'
            exact evalDist_sim1_param_eq_zero_of_dead1 stopOnHit b P hP srcSlot rkStar (mx r) remT' _ _ _ bs1'
              hT' (hRRCont r) (hSCont r) (hRCont r) hI1' hD1)
          (fun r bs2' hI2' hW2 => by
            rw [hSubIf, hSubIf, hSubIf] at hI2'
            have hT' := hTCont r; have hTG : isGameQuery (Sum.inr gq : Nat ⊕ AuthQuery S) = true := rfl
            simp only [hTG, ↓reduceIte, Nat.succ_sub_one] at hT'
            exact evalDist_sim2_eq_one_of_win2 b P hP srcSlot rkStar rkZero (mx r) remT' _ _ _ bs2'
              hT' (hRRCont r) (hSCont r) (hRCont r) hI2' hW2)
          (fun r bs1' bs2' hI1' hI2' hD1 hW2 hAg' => by
            rw [hSubIf, hSubIf, hSubIf] at hI1' hI2'
            have hT' := hTCont r; have hTG : isGameQuery (Sum.inr gq : Nat ⊕ AuthQuery S) = true := rfl
            simp only [hTG, ↓reduceIte, Nat.succ_sub_one] at hT'
            exact ih r remT' _ _ _ bs1' bs2' hT' (hRRCont r) (hSCont r) (hRCont r) hI1' hI2' hD1 hW2 hAg')

private theorem prob_badRootHitB2ParamFromSrc_le {S : Setup} {b : QueryBudget} (stopOnHit : Bool)
    (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) (A : BoundedAdv (AuthAdversary S) b) (srcSlot : ℕ) :
    𝒟[runParamC stopOnHit true none sampleBytes32 S P A.1 >>= fun (_, _, bs) => pure (obs1M5B2 b P srcSlot bs)] {true} ≤
      ((b.q_roRoot : ℝ≥0∞) + (S.N_sess_tot : ℝ≥0∞)) / (2 : ℝ≥0∞) ^ 256 := by
  let rkZero : Bytes := List.replicate 32 0
  have hPre :
      𝒟[sampleBytes32 >>= fun rkStar =>
          runParamC stopOnHit true (some srcSlot) (pure rkStar) S P A.1 >>= fun p =>
            pure (obs1M5B2 b P srcSlot p.2.2)] =
      𝒟[runParamC stopOnHit true none sampleBytes32 S P A.1 >>= fun p =>
          pure (obs1M5B2 b P srcSlot p.2.2)] := by
    cases stopOnHit
    · exact evalDist_runAuthM5B2TraceLazy_eq_preSample P A.1 srcSlot (fun p => pure (obs1M5B2 b P srcSlot p.2.2))
    · exact evalDist_runAuthM5B2TraceStopLazy_eq_preSample P A.1 srcSlot (fun p => pure (obs1M5B2 b P srcSlot p.2.2))
  rw [← hPre]
  have hCoupled :
      𝒟[sampleBytes32 >>= fun rkStar =>
          runParamC stopOnHit true (some srcSlot) (pure rkStar) S P A.1 >>= fun p =>
            pure (obs1M5B2 b P srcSlot p.2.2)] {true} ≤
      𝒟[sampleBytes32 >>= fun rkStar =>
          runAuthM5B2TraceCore true (some srcSlot) (pure rkZero) S P A.1 >>= fun p =>
            pure (win2M5B2 rkStar p.2.2)] {true} := by
    refine evalDist_bind_true_le_of_support sampleBytes32 _ _ (fun rkStar _ => ?_)
    have hRunEq : runParamC stopOnHit true (some srcSlot) (pure rkStar) S P A.1 =
        (do let secb ← $ᵗ Bool
            let (b', bs) ← (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
                (StateT (AuthM5B2TraceState S) ProbComp) +
              implParamC stopOnHit true (some srcSlot) (pure rkStar) S P) A.1.run).run
              (AuthM5B2TraceState.empty S secb)
            pure (secb, b', bs)) := by
      cases stopOnHit <;> rfl
    rw [hRunEq]; unfold runAuthM5B2TraceCore; simp only [bind_assoc, pure_bind]
    refine evalDist_bind_true_le_of_support ($ᵗ Bool) _ _ (fun secb _ => ?_)
    have hDead0 : dead1M5B2 b P srcSlot (AuthM5B2TraceState.empty S secb) = false := by
      unfold dead1M5B2 isAuthG3Abort hasEcPkCollisionAuth hasBadSigAuth hasKemPkCollisionAuth
        hasBadKemShCrAuth badAuthM5Dh1StrongLatched badAuthM5Dh1StrongLatchedAt
        badAuthM5Dh1StrongAt isSrcPrinCorruptedAndUnlatched
      simp [AuthM5B2TraceState.empty, AuthM5G4TraceState.empty, AuthM5State.empty,
        AuthHybridState.empty, AuthState.empty, allHonestEcPksAuth, allHonestKemPksAuth,
        hasDuplicateBytes, _root_.SignalPqxdh.Security.hasBadKemShCrRecords,
        HasAuthState.toAuthState, HasAuthState.toInitKemRecs, HasAuthState.toRecvKemRecs]
    exact simulateQ_b2_param_coupling_le stopOnHit b P hP srcSlot rkStar rkZero A.1.run
      b.q_total b.q_roRoot S.N_send_tot S.N_recv_tot
      (AuthM5B2TraceState.empty S secb) (AuthM5B2TraceState.empty S secb)
      A.2.2.2.2.2.1 A.2.2.2.2.1 A.2.2.1 A.2.2.2.1
      (authM5B2RunInv_empty S b P secb) (authM5B2RunInv_empty S b P secb)
      hDead0 rfl (agreeOffSrcRk_empty S srcSlot rkStar rkZero secb)
  refine hCoupled.trans ?_
  rw [OracleComp.evalDist_bind_bind_swap sampleBytes32, evalDist_bind_true_eq_probExpect_c]
  refine probExpect_const_le_of_support _ _ _ (fun p hp => ?_)
  unfold runAuthM5B2TraceCore at hp
  rw [MonadAttach.mem_support_bind] at hp; rcases hp with ⟨secb, _, hp⟩
  rw [MonadAttach.mem_support_bind] at hp; rcases hp with ⟨⟨b', bsF⟩, hSim, hPure⟩
  rw [mem_support_pure_iff] at hPure; subst hPure
  have hInvF := (simulateQ_authM5B2ImplCore_preserves_inv b P hP true (some srcSlot) (pure rkZero)
    A.1.run b.q_total b.q_roRoot S.N_send_tot S.N_recv_tot (AuthM5B2TraceState.empty S secb)
    A.2.2.2.2.2.1 A.2.2.2.2.1 A.2.2.1 A.2.2.2.1 (authM5B2RunInv_empty S b P secb) (b', bsF) hSim).1
  have hLen : bsF.nonB2RootKeys.length ≤ b.q_roRoot + S.N_sess_tot := by
    have hL := hInvF.nonB2Len; dsimp only at hL; unfold Setup.N_sess_tot; omega
  have hAnyEq :
      (sampleBytes32 >>= fun rkStar => pure (win2M5B2 rkStar bsF)) =
      (sampleBytes32 >>= fun rkStar => pure (bsF.nonB2RootKeys.any (fun x => x == rkStar))) := by
    congr 1; funext rkStar; unfold win2M5B2; rw [contains_eq_any_beq]
  rw [hAnyEq]
  have hInv256 : ENNReal.ofReal (1 / (2 : ℝ) ^ 256) = 1 / (2 : ℝ≥0∞) ^ 256 := by
    rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
  calc 𝒟[sampleBytes32 >>= fun rkStar => pure (bsF.nonB2RootKeys.any (fun x => x == rkStar))] {true}
      ≤ (bsF.nonB2RootKeys.length : ℝ≥0∞) * ENNReal.ofReal (1 / (2 : ℝ) ^ 256) :=
        evalDist_sampleBytes32_any_leM5 bsF.nonB2RootKeys
    _ ≤ ((b.q_roRoot + S.N_sess_tot : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / (2 : ℝ) ^ 256) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hLen) (zero_le)
    _ = ((b.q_roRoot : ℝ≥0∞) + (S.N_sess_tot : ℝ≥0∞)) / (2 : ℝ≥0∞) ^ 256 := by
        rw [hInv256, Nat.cast_add, mul_one_div]

/-- Single-slot lazy bound for `srcSlot`: integrating over `rkStar ← sampleBytes32` yields
    `(b.q_roRoot + S.N_sess_tot) / 2^256`. -/
theorem prob_badRootHitB2FromSrc_le {S : Setup} {b : QueryBudget} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (A : BoundedAdv (AuthAdversary S) b) (srcSlot : ℕ) :
    𝒟[runAuthM5B2TraceLazy S P A.1 >>= fun (_, _, bs) => pure (obs1M5B2 b P srcSlot bs)] {true} ≤
      ((b.q_roRoot : ℝ≥0∞) + (S.N_sess_tot : ℝ≥0∞)) / (2 : ℝ≥0∞) ^ 256 :=
  prob_badRootHitB2ParamFromSrc_le false P hP A srcSlot

private theorem prob_b2RootHitParamStrong_le {S : Setup} {b : QueryBudget} (stopOnHit : Bool)
    (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) (A : BoundedAdv (AuthAdversary S) b) :
    𝒟[runParamC stopOnHit false none sampleBytes32 S P A.1 >>= fun (_, _, bs) =>
        pure (!isAuthG3Abort P bs.tr.mst.hyb &&
              !badAuthM5Dh1StrongLatched P b.q_total bs.tr &&
              !bs.b2RootHitAtRec.isEmpty)] {true} ≤
      (S.N_recv_tot : ℝ≥0∞) * ((b.q_roRoot : ℝ≥0∞) + (S.N_sess_tot : ℝ≥0∞)) / (2 : ℝ≥0∞) ^ 256 := by
  have hToLazy :
      𝒟[runParamC stopOnHit false none sampleBytes32 S P A.1 >>= fun (_, _, bs) =>
          pure (!isAuthG3Abort P bs.tr.mst.hyb &&
                !badAuthM5Dh1StrongLatched P b.q_total bs.tr &&
                !bs.b2RootHitAtRec.isEmpty)] =
      𝒟[runParamC stopOnHit true none sampleBytes32 S P A.1 >>= fun (_, _, bs) =>
          pure (!isAuthG3Abort P bs.tr.mst.hyb &&
                !badAuthM5Dh1StrongLatched P b.q_total bs.tr &&
                !bs.b2RootHitAtRec.isEmpty)] := by
    cases stopOnHit
    · exact evalDist_runAuthM5B2Trace_eq_lazy P A.1 _ (fun _ _ _ _ _ => rfl)
    · exact evalDist_runAuthM5B2TraceStop_eq_lazy P A.1 _ (fun _ _ _ _ _ => rfl)
  rw [hToLazy]
  have hUnion :
      𝒟[runParamC stopOnHit true none sampleBytes32 S P A.1 >>= fun p =>
          pure (!isAuthG3Abort P p.2.2.tr.mst.hyb &&
                !badAuthM5Dh1StrongLatched P b.q_total p.2.2.tr &&
                !p.2.2.b2RootHitAtRec.isEmpty)] {true} ≤
      ∑ srcSlot ∈ Finset.range S.N_recv_tot,
        𝒟[runParamC stopOnHit true none sampleBytes32 S P A.1 >>= fun p => pure (obs1M5B2 b P srcSlot p.2.2)] {true} := by
    refine evalDist_bind_finset_union_le (runParamC stopOnHit true none sampleBytes32 S P A.1) _
      (fun srcSlot p => obs1M5B2 b P srcSlot p.2.2) S.N_recv_tot (fun p hp hT => ?_)
    have hRunEq : runParamC stopOnHit true none sampleBytes32 S P A.1 =
        (do let secb ← $ᵗ Bool
            let (b', bs) ← (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
                (StateT (AuthM5B2TraceState S) ProbComp) +
              implParamC stopOnHit true none sampleBytes32 S P) A.1.run).run
              (AuthM5B2TraceState.empty S secb)
            pure (secb, b', bs)) := by
      cases stopOnHit <;> rfl
    rw [hRunEq] at hp
    rw [MonadAttach.mem_support_bind] at hp; rcases hp with ⟨secb, _, hp⟩
    rw [MonadAttach.mem_support_bind] at hp; rcases hp with ⟨⟨b', bsF⟩, hSim, hPure⟩
    rw [mem_support_pure_iff] at hPure; subst hPure
    have hInvF := simulateQ_implParamC_preserves_inv stopOnHit b P hP true none sampleBytes32
      A.1.run b.q_total b.q_roRoot S.N_send_tot S.N_recv_tot (AuthM5B2TraceState.empty S secb)
      A.2.2.2.2.2.1 A.2.2.2.2.1 A.2.2.1 A.2.2.2.1 (authM5B2RunInv_empty S b P secb) (b', bsF) hSim
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hT
    rcases hT with ⟨⟨hAbF, hDhF⟩, hNE⟩
    have hNE' : (!bsF.b2RootHitAtRec.isEmpty) = true := by rw [hNE]; rfl
    rcases hInvF.hitSound hNE' with hAb | hDh | ⟨sr, hsrMem, hHit⟩
    · rw [hAb] at hAbF; cases hAbF
    · rw [hDh] at hDhF; cases hDhF
    · have hLt : sr.srcSlot < S.N_recv_tot := by
        have h1 := (hInvF.validB2Srcs sr hsrMem).1; have h2 := hInvF.recvCountLe; omega
      refine ⟨sr.srcSlot, Finset.mem_range.mpr hLt, ?_⟩
      unfold obs1M5B2; simp [hAbF, hDhF, hHit]
  refine hUnion.trans ?_
  calc ∑ srcSlot ∈ Finset.range S.N_recv_tot,
        𝒟[runParamC stopOnHit true none sampleBytes32 S P A.1 >>= fun p => pure (obs1M5B2 b P srcSlot p.2.2)] {true}
      ≤ ∑ _srcSlot ∈ Finset.range S.N_recv_tot,
          (((b.q_roRoot : ℝ≥0∞) + (S.N_sess_tot : ℝ≥0∞)) / (2 : ℝ≥0∞) ^ 256) :=
        Finset.sum_le_sum (fun srcSlot _ => prob_badRootHitB2ParamFromSrc_le stopOnHit P hP A srcSlot)
    _ = (S.N_recv_tot : ℝ≥0∞) * (((b.q_roRoot : ℝ≥0∞) + (S.N_sess_tot : ℝ≥0∞)) / (2 : ℝ≥0∞) ^ 256) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (S.N_recv_tot : ℝ≥0∞) * ((b.q_roRoot : ℝ≥0∞) + (S.N_sess_tot : ℝ≥0∞)) / (2 : ℝ≥0∞) ^ 256 := by
        rw [mul_div_assoc]

private theorem prob_b2RootHitParam_le {S : Setup} {b : QueryBudget} (stopOnHit : Bool)
    (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) (A : BoundedAdv (AuthAdversary S) b) :
    𝒟[runParamC stopOnHit false none sampleBytes32 S P A.1 >>= fun (_, _, bs) =>
        pure (!isAuthG3Abort P bs.tr.mst.hyb &&
              !badAuthM5Dh1Latched P b.q_total bs.tr &&
              !bs.b2RootHitAtRec.isEmpty)] {true} ≤
      (S.N_recv_tot : ℝ≥0∞) * ((b.q_roRoot : ℝ≥0∞) + (S.N_sess_tot : ℝ≥0∞)) / (2 : ℝ≥0∞) ^ 256 := by
  have hToStrong :
      𝒟[runParamC stopOnHit false none sampleBytes32 S P A.1 >>= fun (_, _, bs) =>
          pure (!isAuthG3Abort P bs.tr.mst.hyb &&
                !badAuthM5Dh1Latched P b.q_total bs.tr &&
                !bs.b2RootHitAtRec.isEmpty)] {true} ≤
      𝒟[runParamC stopOnHit false none sampleBytes32 S P A.1 >>= fun (_, _, bs) =>
          pure (!isAuthG3Abort P bs.tr.mst.hyb &&
                !badAuthM5Dh1StrongLatched P b.q_total bs.tr &&
                !bs.b2RootHitAtRec.isEmpty)] {true} := by
    refine evalDist_bind_bool_mono_of_support _ _ _ (fun ⟨_, _, bs⟩ _ hT => ?_)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hT ⊢
    rcases hT with ⟨⟨hAb, hDh⟩, hNE⟩
    refine ⟨⟨hAb, ?_⟩, hNE⟩
    cases hS : badAuthM5Dh1StrongLatched P b.q_total bs.tr
    · rfl
    · exfalso; rw [badAuthM5Dh1StrongLatched_imp P b.q_total bs.tr hS] at hDh; cases hDh
  exact hToStrong.trans (prob_b2RootHitParamStrong_le stopOnHit P hP A)

/-- Main Type-(b2) bad-root-collision bound on the live `.g4_fn` trace `runAuthM5B2Trace`:
    ```
    Pr[¬isAuthG3Abort ∧ ¬badAuthM5Dh1Latched ∧ !b2RootHitAtRec.isEmpty]
      ≤ N_recv_tot * (q_roRoot + N_sess_tot) / 2^256.
    ``` -/
theorem prob_b2RootHitAny_le {S : Setup} {b : QueryBudget} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (A : BoundedAdv (AuthAdversary S) b) :
    𝒟[runAuthM5B2Trace S P A.1 >>= fun (_, _, bs) =>
        pure (!isAuthG3Abort P bs.tr.mst.hyb &&
              !badAuthM5Dh1Latched P b.q_total bs.tr &&
              !bs.b2RootHitAtRec.isEmpty)] {true} ≤
      (S.N_recv_tot : ℝ≥0∞) * ((b.q_roRoot : ℝ≥0∞) + (S.N_sess_tot : ℝ≥0∞)) / (2 : ℝ≥0∞) ^ 256 :=
  prob_b2RootHitParam_le false P hP A

/-- Stop-on-hit Type-(b2) bad-root-collision bound with the monotone `badAuthM5Dh1StrongLatched`
    guard: freezing on the first hit avoids any post-hit abort masking. -/
theorem prob_b2RootHitStopStrong_le {S : Setup} {b : QueryBudget} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (A : BoundedAdv (AuthAdversary S) b) :
    𝒟[runAuthM5B2TraceStop S P A.1 >>= fun (_, _, bs) =>
        pure (!isAuthG3Abort P bs.tr.mst.hyb &&
              !badAuthM5Dh1StrongLatched P b.q_total bs.tr &&
              !bs.b2RootHitAtRec.isEmpty)] {true} ≤
      (S.N_recv_tot : ℝ≥0∞) * ((b.q_roRoot : ℝ≥0∞) + (S.N_sess_tot : ℝ≥0∞)) / (2 : ℝ≥0∞) ^ 256 :=
  prob_b2RootHitParamStrong_le true P hP A

/-- Stop-on-hit Type-(b2) bad-root-collision bound: freezing on the first hit avoids any
    post-hit abort masking. -/
theorem prob_b2RootHitStop_le {S : Setup} {b : QueryBudget} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (A : BoundedAdv (AuthAdversary S) b) :
    𝒟[runAuthM5B2TraceStop S P A.1 >>= fun (_, _, bs) =>
        pure (!isAuthG3Abort P bs.tr.mst.hyb &&
              !badAuthM5Dh1Latched P b.q_total bs.tr &&
              !bs.b2RootHitAtRec.isEmpty)] {true} ≤
      (S.N_recv_tot : ℝ≥0∞) * ((b.q_roRoot : ℝ≥0∞) + (S.N_sess_tot : ℝ≥0∞)) / (2 : ℝ≥0∞) ^ 256 :=
  prob_b2RootHitParam_le true P hP A

end Proofs.SignalPqxdh.Security
