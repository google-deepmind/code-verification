/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.Pqxdh.Defs
public import Computational.Proofs.Hndl.Pqxdh.SamplingBase
public import Computational.Proofs.Hndl.Pqxdh.HybridsDefs
import Computational.Proofs.GameHop.Rnd
import VCVio.EvalDist.Monad.Basic

/-!
# Hop 4 Base Infrastructure: Deferred List Filling, DH Prefix Injectivity, and Early-Abort Soundness

Provides:
1. Generic `ProbComp` helpers and `fillList` (deferred uniform 96-byte `DRKey` sampling over a
   `Nodup` key list with a partial known-value association list), including `fillList_cons_fresh`,
   `fillList_cons_known`, `fillList_congr_known`, and `fillList_update_known`.
2. Pure algebraic injectivity of `buildDhPrefix` on 32-byte X25519 outputs (`buildDhPrefix_inj`)
   and 32-byte public-key length consequences of `koskBundleOk`.
3. Early-abort simulation `simAbort` with the unconditionally monotone dead-state predicate
   `isDeadReal`, minimal provenance invariant `CleanInv`, and exact distributional equivalence
   `evalDistEq_runFinalPrfOutcome_eq_simAbort`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.Pqxdh.Hop4Base

open scoped ENNReal
open OracleComp OracleSpec
open SignalPqxdh (Bytes DRKey Setup Primitives PreKeyBundleInput HandshakeHdr
  SessionId PrincipalEntry SpkBundleEntry OpkEntry KeyIndInitiatorEntry KeyIndRespEntry
  KeyIndState KeyIndQuery KeyIndResponse keyIndSpec KeyIndAdversary
  F_X25519 sampleScalar32 sampleRandom64 sampleCoins32 sampleDRKey96
  encodeEC encodeKEM findHonestPrincipal resolveSigPk isHonestUncorruptedPeer
  checkBundleProvenance checkAndMarkKyberBaseKeySeen
  isAdvRegistered isGameIdKey isGameSpk isGameOpk koskBundleOk koskSenderOk
  keyIndPartner keyIndPartnerRandKey? recordKeyIndResp
  keyIndInitCorruptionClause isKeyIndInitStillFresh isKeyIndRespStillFresh
  isKeyIndSessionTestable registerAdvKey pqxdhKeyIndImpl pqxdhKeyIndImpl1KeyReal
  CryptoWellFormedPrimitivesδ)
open Computational.Proofs.GameHop.Rnd (evalDistEq_bind_right_of_mem_support)
open Computational.Proofs.Hndl.Pqxdh.Defs (allTestedCleanHndl buildDhPrefix
  spkFlatIdx sendOpkFlatIdx sendNoOpkFlatIdx sendSlotIdx sendSlotIdx_inj pairFlatIdx)
open Computational.Proofs.Hndl.Pqxdh.HybridsDefs (HndlTables kemEncAt kemCtAt hasPkCollision
  hasPkCollision_eq_false_imp hasCtCollision acceptKeysPreChecks findHonestBundleIdx
  findHonestCtSlot findHonestCtSlot_of_kemCtAt hndlKemHybridImpl HndlPrfState evalPrfCache
  liftKeyIndToPrf hndlPrfHybridInitiate hndlPrfHybridImpl)

/-! ## 1. Basic `ProbComp` helpers and deferred `fillList` lemmas -/

theorem evalDistEq_bind_const {α β : Type} (mx : ProbComp α) (my : ProbComp β) :
    (mx >>= fun _ => my) =ᵈ my := by
  let : MeasurableSpace β := ⊤
  let : DiscreteMeasurableSpace β := ⟨fun _ => trivial⟩
  exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_const mx my)

theorem evalDistEq_bind_bind_swap {α β γ : Type}
    (mx : ProbComp α) (my : ProbComp β) (f : α → β → ProbComp γ) :
    (mx >>= fun a => my >>= fun b => f a b) =ᵈ (my >>= fun b => mx >>= fun a => f a b) := by
  let : MeasurableSpace γ := ⊤
  let : DiscreteMeasurableSpace γ := ⟨fun _ => trivial⟩
  exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_bind_swap mx my f)

/-- Samples a 96-byte `DRKey` for each key in `keys`, reusing the value stored in `known` when
present and sampling an independent fresh `sampleDRKey96` otherwise. -/
@[expose] def fillList {α : Type} [BEq α] (known : List (α × DRKey)) :
    List α → ProbComp (List (α × DRKey))
  | [] => pure []
  | x :: xs => do
    let rest ← fillList known xs
    match known.find? (fun p => p.1 == x) with
    | some (_, dk) => pure ((x, dk) :: rest)
    | none => do
      let dk ← sampleDRKey96
      pure ((x, dk) :: rest)

theorem fillList_keys {α : Type} [BEq α] {known : List (α × DRKey)}
    {keys : List α} {m : List (α × DRKey)} (hm : m ∈ support (fillList known keys)) :
    m.map Prod.fst = keys := by
  induction keys generalizing m with
  | nil =>
    simp only [fillList, mem_support_pure_iff] at hm
    subst hm; rfl
  | cons x xs ih =>
    unfold fillList at hm
    simp only [mem_support_bind_iff] at hm
    rcases hm with ⟨rest, hRest, hm⟩
    cases hK : known.find? (fun p => p.1 == x) with
    | some p =>
      simp only [hK, mem_support_pure_iff] at hm
      subst hm
      simp [ih hRest]
    | none =>
      simp only [hK, mem_support_bind_iff, mem_support_pure_iff] at hm
      rcases hm with ⟨dk, _, rfl⟩
      simp [ih hRest]

theorem fillList_find?_eq_none_of_not_mem {α : Type} [BEq α] [LawfulBEq α]
    {known : List (α × DRKey)} {keys : List α} {m : List (α × DRKey)}
    (hm : m ∈ support (fillList known keys)) {x : α} (hx : x ∉ keys) :
    m.find? (fun p => p.1 == x) = none := by
  rw [List.find?_eq_none]
  intro p hp
  have hFst : p.1 ∈ keys := by
    rw [← fillList_keys hm]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  simp only [beq_iff_eq]
  intro hEq
  exact hx (hEq ▸ hFst)

theorem fillList_find?_isSome_of_mem {α : Type} [BEq α] [LawfulBEq α]
    {known : List (α × DRKey)} {keys : List α} {m : List (α × DRKey)}
    (hm : m ∈ support (fillList known keys)) {x : α} (hx : x ∈ keys) :
    ∃ dk, m.find? (fun p => p.1 == x) = some (x, dk) := by
  induction keys generalizing m with
  | nil => exact absurd hx List.not_mem_nil
  | cons y ys ih =>
    unfold fillList at hm
    simp only [mem_support_bind_iff] at hm
    rcases hm with ⟨rest, hRest, hm⟩
    have hCons : ∃ dk0, m = (y, dk0) :: rest := by
      cases hK : known.find? (fun p => p.1 == y) with
      | some p =>
        simp only [hK, mem_support_pure_iff] at hm
        exact ⟨p.2, hm⟩
      | none =>
        simp only [hK, mem_support_bind_iff, mem_support_pure_iff] at hm
        rcases hm with ⟨dk, _, rfl⟩
        exact ⟨dk, rfl⟩
    rcases hCons with ⟨dk0, rfl⟩
    by_cases hxy : y = x
    · subst hxy
      exact ⟨dk0, by simp⟩
    · have hBeq : (y == x) = false := beq_false_of_ne hxy
      have hx' : x ∈ ys := by
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact absurd rfl hxy
        · exact hmem
      obtain ⟨dk, hFind⟩ := ih hRest hx'
      exact ⟨dk, by simp [hBeq, hFind]⟩

theorem fillList_find?_of_known {α : Type} [BEq α] [LawfulBEq α]
    {known : List (α × DRKey)} {keys : List α}
    {m : List (α × DRKey)} (hm : m ∈ support (fillList known keys))
    {x : α} (hx : x ∈ keys) {dk : DRKey}
    (hK : known.find? (fun p => p.1 == x) = some (x, dk)) :
    m.find? (fun p => p.1 == x) = some (x, dk) := by
  induction keys generalizing m with
  | nil => exact absurd hx List.not_mem_nil
  | cons y ys ih =>
    unfold fillList at hm
    simp only [mem_support_bind_iff] at hm
    rcases hm with ⟨rest, hRest, hm⟩
    by_cases hxy : y = x
    · subst hxy
      simp only [hK, mem_support_pure_iff] at hm
      subst hm
      simp
    · have hBeq : (y == x) = false := beq_false_of_ne hxy
      have hx' : x ∈ ys := by
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact absurd rfl hxy
        · exact hmem
      have hRestFind := ih hRest hx'
      cases hKy : known.find? (fun p => p.1 == y) with
      | some p =>
        simp only [hKy, mem_support_pure_iff] at hm
        subst hm
        simp [hBeq, hRestFind]
      | none =>
        simp only [hKy, mem_support_bind_iff, mem_support_pure_iff] at hm
        rcases hm with ⟨dk', _, rfl⟩
        simp [hBeq, hRestFind]

theorem fillList_congr_known {α : Type} [BEq α]
    (known₁ known₂ : List (α × DRKey)) (keys : List α)
    (hAgree : ∀ x ∈ keys, known₁.find? (fun p => p.1 == x) = known₂.find? (fun p => p.1 == x)) :
    fillList known₁ keys = fillList known₂ keys := by
  induction keys with
  | nil => rfl
  | cons y ys ih =>
    unfold fillList
    rw [hAgree y List.mem_cons_self,
      ih (fun x hx => hAgree x (List.mem_cons_of_mem y hx))]

theorem fillList_cons_fresh {α : Type} [BEq α]
    (known : List (α × DRKey)) (x : α) (xs : List α)
    (hK : known.find? (fun p => p.1 == x) = none) :
    fillList known (x :: xs) =ᵈ
      (do
        let rest ← fillList known xs
        let dk ← sampleDRKey96
        pure ((x, dk) :: rest)) := by
  rw [fillList, hK]

theorem fillList_cons_known {α : Type} [BEq α] [LawfulBEq α]
    (known : List (α × DRKey)) (x : α) (dk : DRKey) (xs : List α)
    (hx : x ∉ xs) :
    fillList ((x, dk) :: known) (x :: xs) =ᵈ
      (do
        let rest ← fillList known xs
        pure ((x, dk) :: rest)) := by
  rw [fillList]
  have hHead : ((x, dk) :: known).find? (fun p => p.1 == x) = some (x, dk) := by simp
  rw [hHead]
  have hTail : fillList ((x, dk) :: known) xs = fillList known xs := by
    refine fillList_congr_known _ _ xs fun y hy => ?_
    have hne : x ≠ y := fun heq => hx (heq ▸ hy)
    simp [beq_false_of_ne hne]
  rw [hTail]

/-- Pulling out the uniform value sampled for an unknown key `x ∈ keys` inside `fillList` is
distributionally identical to sampling `dk ← sampleDRKey96` first and fixing `(x, dk)` in `known`. -/
theorem fillList_update_known {α : Type} [BEq α] [LawfulBEq α]
    (known : List (α × DRKey)) (keys : List α) (hNd : keys.Nodup)
    (x : α) (hx : x ∈ keys)
    (hNone : known.find? (fun p => p.1 == x) = none) :
    (do
      let m ← fillList known keys
      pure (((m.find? (fun p : α × DRKey => p.1 == x)).map Prod.snd).getD default, m)) =ᵈ
    (do
      let dk ← sampleDRKey96
      let m ← fillList ((x, dk) :: known) keys
      pure (dk, m)) := by
  induction keys with
  | nil => exact absurd hx List.not_mem_nil
  | cons y ys ih =>
    rw [List.nodup_cons] at hNd
    by_cases hxy : y = x
    · subst hxy
      rw [fillList]
      have hHead : ∀ dk, ((y, dk) :: known).find? (fun p => p.1 == y) = some (y, dk) := by
        intro dk; simp
      simp only [hNone, bind_assoc, pure_bind]
      refine (evalDistEq_bind_bind_swap (fillList known ys) sampleDRKey96 _).trans ?_
      refine evalDistEq_bind_right_of_mem_support _ fun dk _ => ?_
      have hTail : fillList ((y, dk) :: known) ys = fillList known ys := by
        refine fillList_congr_known _ _ ys fun z hz => ?_
        have hne : y ≠ z := fun heq => hNd.1 (heq ▸ hz)
        simp [beq_false_of_ne hne]
      rw [fillList, hTail, hHead dk]
      simp only [bind_assoc, pure_bind]
      refine evalDistEq_bind_right_of_mem_support _ fun rest _ => ?_
      simp
    · have hx' : x ∈ ys := by
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact absurd rfl hxy
        · exact hmem
      have hBeq : (y == x) = false := beq_false_of_ne hxy
      have hBeqSym : (x == y) = false := beq_false_of_ne (Ne.symm hxy)
      rw [fillList]
      cases hKy : known.find? (fun p => p.1 == y) with
      | some p =>
        simp only [bind_assoc, pure_bind]
        have hKnownY : ∀ dk, ((x, dk) :: known).find? (fun q => q.1 == y) = some p := by
          intro dk; simp [hBeqSym, hKy]
        have hLhs :
            (fillList known ys >>= fun rest =>
              pure (((((y, p.2) :: rest).find? (fun q => q.1 == x)).map Prod.snd).getD default,
                (y, p.2) :: rest)) =
            ((fillList known ys >>= fun rest =>
              pure (((rest.find? (fun q => q.1 == x)).map Prod.snd).getD default, rest)) >>=
              fun r => pure (r.1, (y, p.2) :: r.2)) := by
          simp only [bind_assoc, pure_bind, List.find?_cons, hBeq]
        rw [hLhs]
        refine ((ih hNd.2 hx').bind_left _).trans ?_
        simp only [bind_assoc, pure_bind]
        refine evalDistEq_bind_right_of_mem_support _ fun dk _ => ?_
        rw [fillList, hKnownY dk]
        simp only [bind_assoc, pure_bind]
        rfl
      | none =>
        simp only [bind_assoc, pure_bind]
        have hKnownY : ∀ dk, ((x, dk) :: known).find? (fun q => q.1 == y) = none := by
          intro dk; simp [hBeqSym, hKy]
        have hLhs :
            (fillList known ys >>= fun rest =>
              sampleDRKey96 >>= fun dky =>
              pure (((((y, dky) :: rest).find? (fun q => q.1 == x)).map Prod.snd).getD default,
                (y, dky) :: rest)) =
            ((fillList known ys >>= fun rest =>
              pure (((rest.find? (fun q => q.1 == x)).map Prod.snd).getD default, rest)) >>=
              fun r => sampleDRKey96 >>= fun dky => pure (r.1, (y, dky) :: r.2)) := by
          simp only [bind_assoc, pure_bind, List.find?_cons, hBeq]
        rw [hLhs]
        refine ((ih hNd.2 hx').bind_left _).trans ?_
        simp only [bind_assoc, pure_bind]
        refine evalDistEq_bind_right_of_mem_support _ fun dk _ => ?_
        rw [fillList, hKnownY dk]
        simp only [bind_assoc, pure_bind]
        rfl

/-- Decreasing list `[n - 1, ..., 0]` of allocated random-key group IDs `< n`. -/
@[expose] def ridList : Nat → List Nat
  | 0 => []
  | n + 1 => n :: ridList n

theorem mem_ridList_iff (n x : Nat) : x ∈ ridList n ↔ x < n := by
  induction n with
  | zero => simp [ridList]
  | succ m ih =>
    simp only [ridList, List.mem_cons, ih]
    omega

theorem ridList_nodup (n : Nat) : (ridList n).Nodup := by
  induction n with
  | zero => simp [ridList]
  | succ m ih =>
    rw [ridList, List.nodup_cons]
    exact ⟨fun h => Nat.lt_irrefl m ((mem_ridList_iff m m).mp h), ih⟩

/-! ## 2. Pure algebraic lemmas (`buildDhPrefix_inj`, KOSK key lengths, slot extractors) -/

theorem buildDhPrefix_inj {dh1 dh2 dh3 dh1' dh2' dh3' : Bytes} {dh4? dh4?' : Option Bytes}
    (h1 : dh1.length = 32) (h2 : dh2.length = 32) (h3 : dh3.length = 32)
    (h4 : ∀ d, dh4? = some d → d.length = 32)
    (h1' : dh1'.length = 32) (h2' : dh2'.length = 32) (h3' : dh3'.length = 32)
    (h4' : ∀ d, dh4?' = some d → d.length = 32)
    (hEq : buildDhPrefix dh1 dh2 dh3 dh4? = buildDhPrefix dh1' dh2' dh3' dh4?') :
    dh1 = dh1' ∧ dh2 = dh2' ∧ dh3 = dh3' ∧ dh4? = dh4?' := by
  have hFLen : F_X25519.length = 32 := List.length_replicate
  cases dh4? with
  | none =>
    cases dh4?' with
    | none =>
      unfold buildDhPrefix at hEq
      have hLen1 : (F_X25519 ++ dh1 ++ dh2).length = (F_X25519 ++ dh1' ++ dh2').length := by
        simp [hFLen, h1, h2, h1', h2']
      obtain ⟨h12, h3eq⟩ := List.append_inj hEq hLen1
      have hLen2 : (F_X25519 ++ dh1).length = (F_X25519 ++ dh1').length := by
        simp [hFLen, h1, h1']
      obtain ⟨hF1, h2eq⟩ := List.append_inj h12 hLen2
      obtain ⟨_, h1eq⟩ := List.append_inj hF1 rfl
      exact ⟨h1eq, h2eq, h3eq, rfl⟩
    | some d4' =>
      unfold buildDhPrefix at hEq
      have hLen := congrArg List.length hEq
      have hd4' := h4' d4' rfl
      simp [hFLen, h1, h2, h3, h1', h2', h3', hd4'] at hLen
  | some d4 =>
    cases dh4?' with
    | none =>
      unfold buildDhPrefix at hEq
      have hLen := congrArg List.length hEq
      have hd4 := h4 d4 rfl
      simp [hFLen, h1, h2, h3, h1', h2', h3', hd4] at hLen
    | some d4' =>
      unfold buildDhPrefix at hEq
      have hLen0 : (F_X25519 ++ dh1 ++ dh2 ++ dh3).length =
          (F_X25519 ++ dh1' ++ dh2' ++ dh3').length := by
        simp [hFLen, h1, h2, h3, h1', h2', h3']
      obtain ⟨h123, h4eq⟩ := List.append_inj hEq hLen0
      have hLen1 : (F_X25519 ++ dh1 ++ dh2).length = (F_X25519 ++ dh1' ++ dh2').length := by
        simp [hFLen, h1, h2, h1', h2']
      obtain ⟨h12, h3eq⟩ := List.append_inj h123 hLen1
      have hLen2 : (F_X25519 ++ dh1).length = (F_X25519 ++ dh1').length := by
        simp [hFLen, h1, h1']
      obtain ⟨hF1, h2eq⟩ := List.append_inj h12 hLen2
      obtain ⟨_, h1eq⟩ := List.append_inj hF1 rfl
      exact ⟨h1eq, h2eq, h3eq, congrArg some h4eq⟩

theorem koskBundleOk_lens (P : Primitives) (hWf : CryptoWellFormedPrimitivesδ P)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry))
    (advKeys : List (Bytes × Bytes))
    (hPrins : ∀ p ∈ principals, p.2.ikAPk = P.x25519Base p.2.secIKA0)
    (hSpks : ∀ p ∈ spkBundles, p.2.spkPk = P.x25519Base p.2.spkSk)
    (hOpks : ∀ p ∈ opkEntries, p.2.opkPk = P.x25519Base p.2.opkSk)
    (hAdv : ∀ p ∈ advKeys, p.2 = P.x25519Base p.1)
    {bundle : PreKeyBundleInput}
    (hKosk : koskBundleOk P principals spkBundles opkEntries advKeys bundle = true) :
    bundle.ikB.length = 32 ∧ bundle.spkB.length = 32 ∧
      (∀ id opk, bundle.opkB? = some (id, opk) → opk.length = 32) := by
  unfold koskBundleOk at hKosk
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hKosk
  rcases hKosk with ⟨⟨hIk, hSpk⟩, hOpk⟩
  refine ⟨?_, ?_, ?_⟩
  · rcases hIk with hG | hA
    · unfold isGameIdKey findHonestPrincipal at hG
      cases hF : principals.find? (fun (_, e) => P.pow8 bundle.ikB == P.pow8 e.ikAPk) with
      | none => simp [hF] at hG
      | some p =>
        have hMem := List.mem_of_find?_eq_some hF
        have hPow := List.find?_some hF
        dsimp only at hPow
        have hEq := beq_iff_eq.mp hPow
        rw [hPrins p hMem] at hEq
        exact hWf.pow8_base_len bundle.ikB p.2.secIKA0 hEq
    · unfold isAdvRegistered at hA
      rw [List.any_eq_true] at hA
      rcases hA with ⟨p, hMem, hPow⟩
      dsimp only at hPow
      have hEq := beq_iff_eq.mp hPow
      rw [hAdv p hMem] at hEq
      exact hWf.pow8_base_len bundle.ikB p.1 hEq
  · rcases hSpk with hG | hA
    · unfold isGameSpk at hG
      rw [List.any_eq_true] at hG
      rcases hG with ⟨p, hMem, hPow⟩
      dsimp only at hPow
      have hEq := (beq_iff_eq.mp hPow).symm
      rw [hSpks p hMem] at hEq
      exact hWf.pow8_base_len bundle.spkB p.2.spkSk hEq
    · unfold isAdvRegistered at hA
      rw [List.any_eq_true] at hA
      rcases hA with ⟨p, hMem, hPow⟩
      dsimp only at hPow
      have hEq := beq_iff_eq.mp hPow
      rw [hAdv p hMem] at hEq
      exact hWf.pow8_base_len bundle.spkB p.1 hEq
  · intro id opk hOpt
    rw [hOpt] at hOpk
    dsimp only at hOpk
    rw [Bool.or_eq_true] at hOpk
    rcases hOpk with hG | hA
    · unfold isGameOpk at hG
      rw [List.any_eq_true] at hG
      rcases hG with ⟨p, hMem, hPow⟩
      dsimp only at hPow
      have hEq := (beq_iff_eq.mp hPow).symm
      rw [hOpks p hMem] at hEq
      exact hWf.pow8_base_len opk p.2.opkSk hEq
    · unfold isAdvRegistered at hA
      rw [List.any_eq_true] at hA
      rcases hA with ⟨p, hMem, hPow⟩
      dsimp only at hPow
      have hEq := beq_iff_eq.mp hPow
      rw [hAdv p hMem] at hEq
      exact hWf.pow8_base_len opk p.1 hEq

/-- Extracts `(u, sSlot)` from an initiator `SessionId S`. -/
@[expose] def initOwnerSlot {S : Setup} : SessionId S → Option (Fin S.N_id × Fin S.N_send_tot)
  | .sendOPK u i   => some (u, sendOpkFlatIdx S u i)
  | .sendNoOPK u i => some (u, sendNoOpkFlatIdx S u i)
  | .recvOPK _ _ _ => none
  | .recvNoOPK _ _ _ => none

/-- Extracts `(kB, j)` from a responder `SessionId S`. -/
@[expose] def respBundleIdx {S : Setup} : SessionId S → Option (Fin S.N_id × Fin S.N_recv)
  | .recvOPK kB j _   => some (kB, j)
  | .recvNoOPK kB j _ => some (kB, j)
  | .sendOPK _ _      => none
  | .sendNoOPK _ _    => none

/-- Honest initiator ciphertext slot matching a responder record `(sid, kemCt)`, if any. -/
@[expose] def respTagSlot? {S : Setup} (P : Primitives) (tbl : HndlTables S)
    (sid : SessionId S) (kemCt : Bytes) : Option (Fin S.N_send_tot) :=
  match respBundleIdx sid with
  | some (kB, j) => findHonestCtSlot S P tbl (spkFlatIdx S kB j) kemCt
  | none => none

/-! ## 3. Unconditionally monotone early-abort predicate `isDeadReal` and `simAbort` -/

/-- Decidable early-abort predicate on `KeyIndState S`: once true, `allTestedCleanHndl` is
permanently doomed to be `false` at the end of the game. -/
@[expose] def isDeadReal {S : Setup} (P : Primitives) (tbl : HndlTables S)
    (st : KeyIndState S) : Bool :=
  st.sessions.any (fun s =>
    s.tested &&
      (!s.fresh || !s.pqspkHonest || s.revealed ||
       st.respSessions.any (fun r => keyIndPartner P s r && (!r.senderHonest || r.revealed)))) ||
  st.respSessions.any (fun r =>
    r.tested &&
      (!r.senderHonest || r.revealed ||
       (respTagSlot? P tbl r.sid r.hdr.kemCt).isNone ||
       st.sessions.any (fun s => keyIndPartner P s r && (s.revealed || !s.fresh || !s.pqspkHonest)) ||
       st.sessions.any (fun s =>
         (sendSlotIdx s.sid == respTagSlot? P tbl r.sid r.hdr.kemCt) && !s.pqspkHonest)))

/-- Minimal structural invariant on `KeyIndState S` guaranteeing `isDeadReal = true → allTestedCleanHndl = false`. -/
private structure CleanInv (S : Setup) (P : Primitives) (tbl : HndlTables S)
    (st : KeyIndState S) : Prop where
  spk_pk : ∀ x ∈ st.spkBundles,
    ∃ (hu : x.1.1 < S.N_id) (hj : x.1.2 < S.N_recv),
      x.2.pqspkPk = (tbl.kemKeys (spkFlatIdx S ⟨x.1.1, hu⟩ ⟨x.1.2, hj⟩)).1
  sess_nodup : (st.sessions.map fun s => s.sid).Nodup
  init_hon : ∀ s ∈ st.sessions, s.pqspkHonest = true →
    ∃ (b : Fin S.N_spk_tot) (sSlot : Fin S.N_send_tot),
      sendSlotIdx s.sid = some sSlot ∧
      s.peerPqspkPk = (tbl.kemKeys b).1 ∧
      kemCtAt P tbl b sSlot = some s.hdr.kemCt
  resp_pk : ∀ r ∈ st.respSessions,
    ∃ (kB : Fin S.N_id) (j : Fin S.N_recv),
      respBundleIdx r.sid = some (kB, j) ∧
      r.pqspkPk = (tbl.kemKeys (spkFlatIdx S kB j)).1

private theorem cleanInv_empty (S : Setup) (P : Primitives) (tbl : HndlTables S) (secb : Bool) :
    CleanInv S P tbl (KeyIndState.empty S secb) where
  spk_pk := fun _ h => absurd h List.not_mem_nil
  sess_nodup := List.nodup_nil
  init_hon := fun _ h => absurd h List.not_mem_nil
  resp_pk := fun _ h => absurd h List.not_mem_nil

private theorem isDeadReal_imp_not_clean {S : Setup} (P : Primitives) (tbl : HndlTables S)
    (hNoPk : hasPkCollision tbl = false) (hNoCt : hasCtCollision P tbl = false)
    {st : KeyIndState S} (hInv : CleanInv S P tbl st)
    (hDead : isDeadReal P tbl st = true) :
    allTestedCleanHndl P st = false := by
  by_contra hNotFalse
  have hClean : allTestedCleanHndl P st = true := Bool.eq_true_of_not_eq_false hNotFalse
  unfold allTestedCleanHndl at hClean
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hClean
  rcases hClean with ⟨hInitAll, hRespAll⟩
  unfold isDeadReal at hDead
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hDead
  rcases hDead with ⟨s, hsMem, hsTest, hBadS⟩ | ⟨r, hrMem, hrTest, hBadR⟩
  · have hsFresh := hInitAll s hsMem
    simp only [hsTest, Bool.true_eq_false, false_or] at hsFresh
    unfold isKeyIndInitStillFresh keyIndInitCorruptionClause at hsFresh
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
      List.all_eq_true, Bool.or_eq_true] at hsFresh
    rcases hsFresh with ⟨⟨⟨hF, hPq⟩, hNotRev⟩, hAllR⟩
    rcases hBadS with ((hNF | hNPq) | hRev) | ⟨r, hrMem, hPart, hRBad⟩
    · exact absurd hF (by rw [hNF]; decide)
    · exact absurd hPq (by rw [hNPq]; decide)
    · exact absurd hRev (by rw [hNotRev]; decide)
    · have hrOk := hAllR r hrMem
      simp only [hPart, Bool.true_eq_false, false_or] at hrOk
      rcases hRBad with hNS | hRRev
      · exact absurd hrOk.1 (by rw [hNS]; decide)
      · exact absurd hrOk.2 (by rw [hRRev]; decide)
  · have hrFresh := hRespAll r hrMem
    simp only [hrTest, Bool.true_eq_false, false_or] at hrFresh
    unfold isKeyIndRespStillFresh at hrFresh
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrFresh
    rcases hrFresh with ⟨⟨hNotRev, hSendHon⟩, hPartnerClause⟩
    have hHasPart : st.sessions.any (fun s => keyIndPartner P s r) = true := by
      cases hAny : st.sessions.any (fun s => keyIndPartner P s r)
      · simp [hAny] at hPartnerClause
      · rfl
    simp only [hHasPart, ↓reduceIte, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hPartnerClause
    rw [List.any_eq_true] at hHasPart
    rcases hHasPart with ⟨s0, hs0Mem, hs0Part⟩
    have hs0Ok := hPartnerClause s0 hs0Mem
    simp only [hs0Part, Bool.true_eq_false, false_or] at hs0Ok
    unfold keyIndInitCorruptionClause at hs0Ok
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hs0Ok
    obtain ⟨b0, sSlot0, hSlot0, hPk0, hCt0⟩ := hInv.init_hon s0 hs0Mem hs0Ok.2.2
    obtain ⟨kB, j, hRespId, hRespPk⟩ := hInv.resp_pk r hrMem
    unfold keyIndPartner at hs0Part
    simp only [Bool.and_eq_true, beq_iff_eq] at hs0Part
    have hPkEq : (tbl.kemKeys b0).1 = (tbl.kemKeys (spkFlatIdx S kB j)).1 := by
      rw [← hPk0, ← hRespPk]; exact hs0Part.1.2
    have hbEq : b0 = spkFlatIdx S kB j := hasPkCollision_eq_false_imp hNoPk hPkEq
    subst hbEq
    have hCtR : kemCtAt P tbl (spkFlatIdx S kB j) sSlot0 = some r.hdr.kemCt := by
      rw [← hs0Part.2]; exact hCt0
    have hTagR : respTagSlot? P tbl r.sid r.hdr.kemCt = some sSlot0 := by
      unfold respTagSlot?
      rw [hRespId]
      exact findHonestCtSlot_of_kemCtAt hNoCt hCtR
    rcases hBadR with (((hNS | hRev) | hNone) | ⟨s, hsMem, hPart, hSBad⟩) | ⟨s, hsMem, hSlotEq, hNPq⟩
    · exact absurd hSendHon (by rw [hNS]; decide)
    · exact absurd hRev (by rw [hNotRev]; decide)
    · rw [hTagR] at hNone; simp at hNone
    · have hsOk := hPartnerClause s hsMem
      simp only [hPart, Bool.true_eq_false, false_or] at hsOk
      unfold keyIndInitCorruptionClause at hsOk
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hsOk
      rcases hSBad with (hSRev | hSNF) | hSNPq
      · exact absurd hSRev (by rw [hsOk.1]; decide)
      · exact absurd hsOk.2.1 (by rw [hSNF]; decide)
      · exact absurd hsOk.2.2 (by rw [hSNPq]; decide)
    · rw [beq_iff_eq, hTagR] at hSlotEq
      have hSidEq : s.sid = s0.sid := sendSlotIdx_inj hSlotEq hSlot0
      have hSEq : s = s0 := by
        have hNodup := hInv.sess_nodup
        clear hInitAll hRespAll hPartnerClause
        generalize st.sessions = L at hNodup hsMem hs0Mem
        induction L with
        | nil => exact absurd hsMem List.not_mem_nil
        | cons x xs ih =>
          simp only [List.map_cons, List.nodup_cons] at hNodup
          rcases List.mem_cons.mp hsMem with rfl | hs' <;>
            rcases List.mem_cons.mp hs0Mem with rfl | hs0'
          · rfl
          · exfalso; exact hNodup.1 (List.mem_map.mpr ⟨s0, hs0', hSidEq.symm⟩)
          · exfalso; exact hNodup.1 (List.mem_map.mpr ⟨s, hs', hSidEq⟩)
          · exact ih hNodup.2 hs' hs0'
      rw [hSEq] at hNPq
      exact absurd hs0Ok.2.2 (by rw [hNPq]; decide)

private theorem isDeadReal_mono_of_lists {S : Setup} (P : Primitives) (tbl : HndlTables S)
    {st st' : KeyIndState S}
    (hInit : ∀ s ∈ st.sessions, ∃ s' ∈ st'.sessions,
      s'.sid = s.sid ∧ s'.peerIkPk = s.peerIkPk ∧ s'.peerSpkPk = s.peerSpkPk ∧
      s'.peerOpkPk? = s.peerOpkPk? ∧ s'.peerPqspkPk = s.peerPqspkPk ∧
      s'.hdr = s.hdr ∧ s'.fresh = s.fresh ∧ s'.pqspkHonest = s.pqspkHonest ∧
      (s.tested = true → s'.tested = true) ∧ (s.revealed = true → s'.revealed = true))
    (hResp : ∀ r ∈ st.respSessions, ∃ r' ∈ st'.respSessions,
      r'.sid = r.sid ∧ r'.respIkPk = r.respIkPk ∧ r'.spkPk = r.spkPk ∧
      r'.opkPk? = r.opkPk? ∧ r'.pqspkPk = r.pqspkPk ∧ r'.hdr = r.hdr ∧
      r'.senderHonest = r.senderHonest ∧
      (r.tested = true → r'.tested = true) ∧ (r.revealed = true → r'.revealed = true))
    (hDead : isDeadReal P tbl st = true) :
    isDeadReal P tbl st' = true := by
  have hPartEq : ∀ {s s' : KeyIndInitiatorEntry S} {r r' : KeyIndRespEntry S},
      s'.peerIkPk = s.peerIkPk → s'.peerSpkPk = s.peerSpkPk →
      s'.peerOpkPk? = s.peerOpkPk? → s'.peerPqspkPk = s.peerPqspkPk → s'.hdr = s.hdr →
      r'.respIkPk = r.respIkPk → r'.spkPk = r.spkPk →
      r'.opkPk? = r.opkPk? → r'.pqspkPk = r.pqspkPk → r'.hdr = r.hdr →
      keyIndPartner P s' r' = keyIndPartner P s r := by
    intro s s' r r' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    unfold keyIndPartner
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  unfold isDeadReal at hDead ⊢
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hDead ⊢
  rcases hDead with ⟨s, hsMem, hsTest, hBadS⟩ | ⟨r, hrMem, hrTest, hBadR⟩
  · left
    obtain ⟨s', hs'Mem, _, h1, h2, h3, h4, h5, hF, hPq, hT, hRev⟩ := hInit s hsMem
    refine ⟨s', hs'Mem, hT hsTest, ?_⟩
    rcases hBadS with ((hNF | hNPq) | hSRev) | ⟨r, hrMem, hPart, hRBad⟩
    · left; left; left; rw [hF]; exact hNF
    · left; left; right; rw [hPq]; exact hNPq
    · left; right; exact hRev hSRev
    · right
      obtain ⟨r', hr'Mem, _, h6, h7, h8, h9, h10, hSH, _, hRRev⟩ := hResp r hrMem
      refine ⟨r', hr'Mem, ?_, ?_⟩
      · rw [hPartEq h1 h2 h3 h4 h5 h6 h7 h8 h9 h10]; exact hPart
      · rcases hRBad with hNS | hRR
        · left; rw [hSH]; exact hNS
        · right; exact hRRev hRR
  · right
    obtain ⟨r', hr'Mem, hRid, h6, h7, h8, h9, h10, hSH, hRT, hRRev⟩ := hResp r hrMem
    refine ⟨r', hr'Mem, hRT hrTest, ?_⟩
    rcases hBadR with (((hNS | hRR) | hNone) | ⟨s, hsMem, hPart, hSBad⟩) | ⟨s, hsMem, hSlot, hNPq⟩
    · left; left; left; left; rw [hSH]; exact hNS
    · left; left; left; right; exact hRRev hRR
    · left; left; right; rw [hRid, h10]; exact hNone
    · left; right
      obtain ⟨s', hs'Mem, _, h1, h2, h3, h4, h5, hF, hPq, _, hSRev⟩ := hInit s hsMem
      refine ⟨s', hs'Mem, ?_, ?_⟩
      · rw [hPartEq h1 h2 h3 h4 h5 h6 h7 h8 h9 h10]; exact hPart
      · rcases hSBad with (hSR | hNF) | hNPq
        · left; left; exact hSRev hSR
        · left; right; rw [hF]; exact hNF
        · right; rw [hPq]; exact hNPq
    · right
      obtain ⟨s', hs'Mem, hSid, _, _, _, _, _, _, hPq, _, _⟩ := hInit s hsMem
      refine ⟨s', hs'Mem, ?_, ?_⟩
      · rw [hSid, hRid, h10]; exact hSlot
      · rw [hPq]; exact hNPq

private theorem isDeadReal_mono_same {S : Setup} (P : Primitives) (tbl : HndlTables S)
    {st st' : KeyIndState S}
    (hs : st'.sessions = st.sessions) (hr : st'.respSessions = st.respSessions)
    (hDead : isDeadReal P tbl st = true) :
    isDeadReal P tbl st' = true := by
  unfold isDeadReal at hDead ⊢; rw [hs, hr]; exact hDead

private theorem isDeadReal_mono_cons_init {S : Setup} (P : Primitives) (tbl : HndlTables S)
    {st st' : KeyIndState S} {e : KeyIndInitiatorEntry S}
    (hs : st'.sessions = e :: st.sessions) (hr : st'.respSessions = st.respSessions)
    (hDead : isDeadReal P tbl st = true) :
    isDeadReal P tbl st' = true :=
  isDeadReal_mono_of_lists P tbl
    (fun s hsMem => ⟨s, hs ▸ List.mem_cons_of_mem e hsMem, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, id⟩)
    (fun r hrMem => ⟨r, hr ▸ hrMem, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, id⟩) hDead

private theorem isDeadReal_mono_cons_resp {S : Setup} (P : Primitives) (tbl : HndlTables S)
    {st st' : KeyIndState S} {r0 : KeyIndRespEntry S}
    (hs : st'.sessions = st.sessions) (hr : st'.respSessions = r0 :: st.respSessions)
    (hDead : isDeadReal P tbl st = true) :
    isDeadReal P tbl st' = true :=
  isDeadReal_mono_of_lists P tbl
    (fun s hsMem => ⟨s, hs ▸ hsMem, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, id⟩)
    (fun r hrMem => ⟨r, hr ▸ List.mem_cons_of_mem r0 hrMem, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, id⟩) hDead

private theorem recordKeyIndResp_preserves_dead_and_clean {S : Setup} (P : Primitives)
    (r0 : KeyIndRespEntry S) (st : KeyIndState S)
    {p : Unit × KeyIndState S} (hp : p ∈ support ((recordKeyIndResp S P r0).run st)) :
    p.2.sessions = st.sessions ∧
    p.2.spkBundles = st.spkBundles ∧
    ∃ dk, p.2.respSessions = { r0 with drKeyRand := dk } :: st.respSessions := by
  unfold recordKeyIndResp at hp
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
  cases hF : st.sessions.find? (fun s => keyIndPartner P s r0) with
  | some s =>
    simp only [hF, StateT.run_set, mem_support_pure_iff] at hp
    rw [hp]; exact ⟨rfl, rfl, s.drKeyRand, rfl⟩
  | none =>
    simp only [hF, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
      mem_support_bind_iff, mem_support_pure_iff] at hp
    rcases hp with ⟨dk, _, hEq⟩
    rw [hEq]; exact ⟨rfl, rfl, dk.1, rfl⟩

private theorem hndlPrfHybridInitiate_preserves_dead_and_clean {S : Setup} (P : Primitives)
    (tbl : HndlTables S) (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot)
    (hSlot : sendSlotIdx sid = some sSlot) (bundle : PreKeyBundleInput)
    (pst : HndlPrfState S) {p : KeyIndResponse × HndlPrfState S}
    (hp : p ∈ support ((hndlPrfHybridInitiate S P (S.N_spk_tot * S.N_send_tot) tbl sid u sSlot bundle).run pst)) :
    (isDeadReal P tbl pst.base = true → isDeadReal P tbl p.2.base = true) ∧
    (CleanInv S P tbl pst.base → CleanInv S P tbl p.2.base) := by
  have hFinish : ∀ (drKeyReal : DRKey) (kemCt : Bytes) (prfCache' : List ((Nat × Bytes) × DRKey))
      (hPq : (checkBundleProvenance P pst.base.principals pst.base.spkBundles pst.base.opkEntries bundle).2.2 = true →
        CleanInv S P tbl pst.base →
        ∃ b : Fin S.N_spk_tot, bundle.pqspkB = (tbl.kemKeys b).1 ∧ kemCtAt P tbl b sSlot = some kemCt),
      ∀ {uEntry : PrincipalEntry} (hAny : (pst.base.sessions.any fun e => e.sid == sid) = false),
      p ∈ support ((do
        let hdr : HandshakeHdr := {
          ikAPk := uEntry.ikAPk, ekAPk := P.x25519Base (tbl.ekSks sSlot),
          spkId := bundle.spkId, opkId? := bundle.opkB?.map Prod.fst,
          pqspkId := bundle.pqspkId, kemCt := kemCt }
        let honestPeer := isHonestUncorruptedPeer P pst.base.principals bundle.ikB
        let (spkHon, opkHon, pqspkHon) :=
          checkBundleProvenance P pst.base.principals pst.base.spkBundles pst.base.opkEntries bundle
        let sessEntry : KeyIndInitiatorEntry S := {
          sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB,
          peerSpkPk := bundle.spkB, peerOpkPk? := bundle.opkB?.map Prod.snd,
          peerPqspkPk := bundle.pqspkB, spkHonest := spkHon, opkHonest := opkHon,
          pqspkHonest := pqspkHon, ekASk := tbl.ekSks sSlot, fresh := honestPeer.isSome,
          drKeyReal := drKeyReal, drKeyRand := drKeyReal, hdr := hdr, tested := false }
        let drKeyRand ← match keyIndPartnerRandKey? P pst.base.respSessions sessEntry with
          | some dk => pure dk
          | none => liftM sampleDRKey96
        set ({ base := { pst.base with sessions := { sessEntry with drKeyRand := drKeyRand } :: pst.base.sessions },
               prfCache := prfCache' } : HndlPrfState S)
        match findHonestPrincipal P pst.base.principals bundle.ikB with
        | some _ => return KeyIndResponse.hdrResp hdr
        | none => return KeyIndResponse.initUnfreshResp drKeyReal hdr :
        StateT (HndlPrfState S) ProbComp KeyIndResponse).run pst) →
      (isDeadReal P tbl pst.base = true → isDeadReal P tbl p.2.base = true) ∧
      (CleanInv S P tbl pst.base → CleanInv S P tbl p.2.base) := by
    intro drKeyReal kemCt prfCache' hPq uEntry hAny hp'
    let hdr0 : HandshakeHdr := {
      ikAPk := uEntry.ikAPk, ekAPk := P.x25519Base (tbl.ekSks sSlot),
      spkId := bundle.spkId, opkId? := bundle.opkB?.map Prod.fst,
      pqspkId := bundle.pqspkId, kemCt := kemCt }
    let sess0 : KeyIndInitiatorEntry S := {
      sid := sid,
      honestPeer := isHonestUncorruptedPeer P pst.base.principals bundle.ikB,
      peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
      peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
      spkHonest := (checkBundleProvenance P pst.base.principals pst.base.spkBundles pst.base.opkEntries bundle).1,
      opkHonest := (checkBundleProvenance P pst.base.principals pst.base.spkBundles pst.base.opkEntries bundle).2.1,
      pqspkHonest := (checkBundleProvenance P pst.base.principals pst.base.spkBundles pst.base.opkEntries bundle).2.2,
      ekASk := tbl.ekSks sSlot,
      fresh := (isHonestUncorruptedPeer P pst.base.principals bundle.ikB).isSome,
      drKeyReal := drKeyReal, drKeyRand := drKeyReal,
      hdr := hdr0, tested := false }
    have hExists : ∃ dk, p.2.base =
        { pst.base with sessions := { sess0 with drKeyRand := dk } :: pst.base.sessions } := by
      dsimp only at hp'
      split at hp'
      next dk _ =>
        simp only [StateT.run_bind, StateT.run_set, pure_bind] at hp'
        cases hFP : findHonestPrincipal P pst.base.principals bundle.ikB <;>
          (simp only [hFP, StateT.run_pure, mem_support_pure_iff] at hp'; rw [hp']; exact ⟨dk, rfl⟩)
      next _ =>
        simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          bind_assoc, pure_bind, mem_support_bind_iff] at hp'
        rcases hp' with ⟨dk, _, hp'⟩
        cases hFP : findHonestPrincipal P pst.base.principals bundle.ikB <;>
          (simp only [hFP, StateT.run_pure, mem_support_pure_iff] at hp'; rw [hp']; exact ⟨dk, rfl⟩)
    rcases hExists with ⟨dk, hBaseEq⟩
    constructor
    · intro hD
      exact isDeadReal_mono_cons_init P tbl (by rw [hBaseEq]) (by rw [hBaseEq]) hD
    · intro hInv
      have hNotMem : sid ∉ pst.base.sessions.map (·.sid) := by
        intro hMem
        rcases List.mem_map.mp hMem with ⟨e, he, hEq⟩
        have hTrue : pst.base.sessions.any (fun e => e.sid == sid) = true :=
          List.any_eq_true.mpr ⟨e, he, beq_iff_eq.mpr hEq⟩
        rw [hAny] at hTrue; exact Bool.false_ne_true hTrue
      refine ⟨by rw [hBaseEq]; exact hInv.spk_pk, ?_, ?_, by rw [hBaseEq]; exact hInv.resp_pk⟩
      · rw [hBaseEq]; dsimp only
        exact List.nodup_cons.mpr ⟨hNotMem, hInv.sess_nodup⟩
      · rw [hBaseEq]; dsimp only
        intro s hsMem hsPq
        rcases List.mem_cons.mp hsMem with rfl | hs'
        · obtain ⟨b, hPk, hCt⟩ := hPq hsPq hInv
          exact ⟨b, sSlot, hSlot, hPk, hCt⟩
        · exact hInv.init_hon s hs' hsPq
  unfold hndlPrfHybridInitiate at hp
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
  cases hAny : pst.base.sessions.any (fun e => e.sid == sid)
  · simp only [hAny, Bool.false_eq_true, ↓reduceIte] at hp
    cases hP : pst.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => simp only [hP, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨id, id⟩
    | some uP =>
      simp only [hP] at hp
      cases hKosk : koskBundleOk P pst.base.principals pst.base.spkBundles pst.base.opkEntries pst.base.advKeys bundle
      · simp only [hKosk, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp
        rw [hp]; exact ⟨id, id⟩
      · simp only [hKosk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
        by_cases hSig : (P.sigVerify (resolveSigPk P pst.base.principals bundle.ikB)
            (encodeEC bundle.spkB) bundle.spkSig &&
            P.sigVerify (resolveSigPk P pst.base.principals bundle.ikB)
              (encodeKEM bundle.pqspkB) bundle.pqspkSig) = false
        · simp only [hSig, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp
          rw [hp]; exact ⟨id, id⟩
        · have hSigT := Bool.eq_true_of_not_eq_false hSig
          simp only [hSigT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
          cases hHon : findHonestBundleIdx S pst.base.spkBundles bundle.pqspkB with
          | none =>
            simp only [hHon, StateT.run_bind, StateT.run_monadLift, monadLift_self,
              bind_assoc, pure_bind, mem_support_bind_iff] at hp
            rcases hp with ⟨coins, _, hp⟩
            cases hEnc : P.kemEncaps bundle.pqspkB coins with
            | none => simp only [hEnc, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨id, id⟩
            | some res =>
              simp only [hEnc] at hp
              refine hFinish _ res.2 pst.prfCache ?_ hAny hp
              intro hPq hInv
              exfalso
              unfold checkBundleProvenance at hPq
              cases hFP : findHonestPrincipal P pst.base.principals bundle.ikB with
              | none => simp [hFP] at hPq
              | some kP =>
                simp only [hFP, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hPq
                rcases hPq with ⟨x, hxMem, _, hxPk⟩
                unfold findHonestBundleIdx at hHon
                cases hFind : pst.base.spkBundles.find? (fun (_, b) => b.pqspkPk == bundle.pqspkB) with
                | none =>
                  rw [List.find?_eq_none] at hFind
                  have hF := hFind x hxMem
                  simp [hxPk] at hF
                | some y =>
                  have hyMem := List.mem_of_find?_eq_some hFind
                  obtain ⟨hu, hj, _⟩ := hInv.spk_pk y hyMem
                  have hlt : y.1.1 < S.N_id ∧ y.1.2 < S.N_recv := ⟨hu, hj⟩
                  simp [hFind, hlt] at hHon
          | some bIdx =>
            simp only [hHon] at hp
            cases hEnc : P.kemEncaps bundle.pqspkB (tbl.kemCoins (pairFlatIdx S bIdx sSlot)) with
            | none => simp only [hEnc, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨id, id⟩
            | some res =>
              have hlt : (pairFlatIdx S bIdx sSlot).val < S.N_spk_tot * S.N_send_tot :=
                (pairFlatIdx S bIdx sSlot).isLt
              simp only [hEnc, hlt, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
                bind_assoc, pure_bind, mem_support_bind_iff] at hp
              rcases hp with ⟨resPrf, _, hp⟩
              refine hFinish resPrf.1 res.2 resPrf.2 ?_ hAny hp
              intro _ hInv
              unfold findHonestBundleIdx at hHon
              cases hFind : pst.base.spkBundles.find? (fun (_, b) => b.pqspkPk == bundle.pqspkB) with
              | none => simp [hFind] at hHon
              | some y =>
                have hyMem := List.mem_of_find?_eq_some hFind
                have hyPk := List.find?_some hFind
                dsimp only at hyPk
                have hEqPk := beq_iff_eq.mp hyPk
                obtain ⟨hu, hj, hTablePk⟩ := hInv.spk_pk y hyMem
                have hltY : y.1.1 < S.N_id ∧ y.1.2 < S.N_recv := ⟨hu, hj⟩
                simp only [hFind, dite_eq_left_of_eq_true (eq_true hltY), Option.some.injEq] at hHon
                have hPkB : bundle.pqspkB = (tbl.kemKeys bIdx).1 := by
                  rw [← hEqPk, hTablePk, hHon]
                refine ⟨bIdx, hPkB, ?_⟩
                unfold kemCtAt kemEncAt
                rw [← hPkB, hEnc]; rfl
  · simp only [hAny, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨id, id⟩

private theorem hndlPrfHybridImpl_preserves_dead_and_clean {S : Setup} (P : Primitives)
    (tbl : HndlTables S) (q : KeyIndQuery S) (pst : HndlPrfState S)
    {p : (keyIndSpec S).Range q × HndlPrfState S}
    (hp : p ∈ support ((hndlPrfHybridImpl S P (S.N_spk_tot * S.N_send_tot) tbl q).run pst)) :
    (isDeadReal P tbl pst.base = true → isDeadReal P tbl p.2.base = true) ∧
    (CleanInv S P tbl pst.base → CleanInv S P tbl p.2.base) := by
  cases q with
  | initiateOPK u i bundle =>
    dsimp only [hndlPrfHybridImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hN : bundle.opkB?.isNone
    · simp only [hN, Bool.false_eq_true, ↓reduceIte] at hp
      exact hndlPrfHybridInitiate_preserves_dead_and_clean P tbl (.sendOPK u i) u _ rfl bundle pst hp
    · simp only [hN, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨id, id⟩
  | initiateNoOPK u i bundle =>
    dsimp only [hndlPrfHybridImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases hS : bundle.opkB?.isSome
    · simp only [hS, Bool.false_eq_true, ↓reduceIte] at hp
      exact hndlPrfHybridInitiate_preserves_dead_and_clean P tbl (.sendNoOPK u i) u _ rfl bundle pst hp
    · simp only [hS, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨id, id⟩
  | acceptOPK kB j o hdr =>
    dsimp only [hndlPrfHybridImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases h1 : (hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
        hdr.opkId? == some (UInt32.ofNat o.val) && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32)
    · simp only [h1, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp
      rw [hp]; exact ⟨id, id⟩
    · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
      cases h2 : pst.base.usedRecvOPK.contains (kB.val, j.val, o.val)
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hp
        cases h3 : koskSenderOk P pst.base.principals pst.base.advKeys hdr.ikAPk
        · simp only [h3, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp
          rw [hp]; exact ⟨id, id⟩
        · simp only [h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
          cases hP : pst.base.principals.find? (fun (idx, _) => idx == kB.val) with
          | none => simp only [hP, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨id, id⟩
          | some kP =>
            simp only [hP] at hp
            cases hB : pst.base.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
            | none => simp only [hB, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨id, id⟩
            | some bP =>
              simp only [hB] at hp
              cases hO : pst.base.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val)) with
              | none => simp only [hO, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨id, id⟩
              | some oP =>
                simp only [hO] at hp
                cases hC : oP.2.consumed
                · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hp
                  cases hPre : acceptKeysPreChecks P {
                      ikBSk := kP.2.secIKA0, ikBPk := kP.2.ikAPk, spkBSk := bP.2.spkSk,
                      spkBPk := bP.2.spkPk, opkBSk? := some oP.2.opkSk, pqspkBSk := bP.2.pqspkSk,
                      pqspkBPk := bP.2.pqspkPk, trustedPeer := true,
                      replayOk := (checkAndMarkKyberBaseKeySeen pst.base.seenKyberBaseKeys
                        kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).1, hdr := hdr }
                  · simp only [hPre, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp
                    rw [hp]; exact ⟨id, id⟩
                  · simp only [hPre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
                    have hFinishResp : ∀ (drKey : DRKey) (cache' : List ((Nat × Bytes) × DRKey))
                        (stFinal : KeyIndState S),
                        ((), stFinal) ∈ support ((recordKeyIndResp S P {
                          sid := .recvOPK kB j o, respIkPk := kP.2.ikAPk, spkPk := bP.2.spkPk,
                          opkPk? := some oP.2.opkPk, pqspkPk := bP.2.pqspkPk, hdr := hdr,
                          senderHonest := (findHonestPrincipal P pst.base.principals hdr.ikAPk).isSome,
                          drKeyReal := drKey, drKeyRand := drKey }).run { pst.base with
                            opkEntries := pst.base.opkEntries.map (fun (idx, e) =>
                              if idx == (kB.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e)),
                            usedRecvOPK := (kB.val, j.val, o.val) :: pst.base.usedRecvOPK,
                            seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen pst.base.seenKyberBaseKeys
                              kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).2 }) →
                        p.2 = { base := stFinal, prfCache := cache' } →
                        (isDeadReal P tbl pst.base = true → isDeadReal P tbl p.2.base = true) ∧
                        (CleanInv S P tbl pst.base → CleanInv S P tbl p.2.base) := by
                      intro drKey cache' stFinal hRec hP2
                      obtain ⟨hS, hSpk, dk, hR⟩ := recordKeyIndResp_preserves_dead_and_clean P _ _ hRec
                      rw [hP2]; dsimp only
                      constructor
                      · intro hD
                        exact isDeadReal_mono_cons_resp P tbl hS hR hD
                      · intro hInv
                        have hbMem := List.mem_of_find?_eq_some hB
                        have hbKey := List.find?_some hB
                        dsimp only at hbKey
                        have hbEq : bP.1 = (kB.val, j.val) := beq_iff_eq.mp hbKey
                        obtain ⟨hu, hj, hTablePk⟩ := hInv.spk_pk bP hbMem
                        have hFinEq : spkFlatIdx S ⟨bP.1.1, hu⟩ ⟨bP.1.2, hj⟩ = spkFlatIdx S kB j := by
                          apply congrArg₂ (spkFlatIdx S)
                          · exact Fin.ext (congrArg Prod.fst hbEq)
                          · exact Fin.ext (congrArg Prod.snd hbEq)
                        refine ⟨by rw [hSpk]; exact hInv.spk_pk,
                          by rw [hS]; exact hInv.sess_nodup,
                          by rw [hS]; exact hInv.init_hon, ?_⟩
                        rw [hR]
                        intro r hrMem
                        rcases List.mem_cons.mp hrMem with rfl | hr'
                        · exact ⟨kB, j, rfl, hFinEq ▸ hTablePk⟩
                        · exact hInv.resp_pk r hr'
                    cases hSlotF : findHonestCtSlot S P tbl (spkFlatIdx S kB j) hdr.kemCt with
                    | some s =>
                      have hlt : (pairFlatIdx S (spkFlatIdx S kB j) s).val < S.N_spk_tot * S.N_send_tot :=
                        (pairFlatIdx S (spkFlatIdx S kB j) s).isLt
                      simp only [hSlotF, hlt, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
                        monadLift_self, StateT.run_set, bind_assoc, pure_bind, mem_support_bind_iff] at hp
                      rcases hp with ⟨resPrf, _, stRec, hRec, hp⟩
                      cases hFP : findHonestPrincipal P pst.base.principals hdr.ikAPk <;>
                        (simp only [hFP, StateT.run_pure, mem_support_pure_iff] at hp;
                         exact hFinishResp resPrf.1 resPrf.2 stRec.2 (by cases stRec.1; exact hRec) (by rw [hp]))
                    | none =>
                      simp only [hSlotF] at hp
                      cases hDec : P.kemDecaps bP.2.pqspkSk hdr.kemCt with
                      | none => simp only [hDec, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨id, id⟩
                      | some ss =>
                        simp only [hDec, StateT.run_bind, StateT.run_monadLift, monadLift_self,
                          StateT.run_set, bind_assoc, pure_bind, mem_support_bind_iff] at hp
                        rcases hp with ⟨stRec, hRec, hp⟩
                        cases hFP : findHonestPrincipal P pst.base.principals hdr.ikAPk <;>
                          (simp only [hFP, StateT.run_pure, mem_support_pure_iff] at hp;
                           exact hFinishResp _ pst.prfCache stRec.2 (by cases stRec.1; exact hRec) (by rw [hp]))
                · simp only [hC, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨id, id⟩
      · simp only [h2, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨id, id⟩
  | acceptNoOPK kB j l hdr =>
    dsimp only [hndlPrfHybridImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp
    cases h1 : (hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
        hdr.opkId? == none && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32)
    · simp only [h1, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp
      rw [hp]; exact ⟨id, id⟩
    · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
      cases h2 : pst.base.usedRecvNoOPK.contains (kB.val, j.val, l.val)
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hp
        cases h3 : koskSenderOk P pst.base.principals pst.base.advKeys hdr.ikAPk
        · simp only [h3, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp
          rw [hp]; exact ⟨id, id⟩
        · simp only [h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
          cases hP : pst.base.principals.find? (fun (idx, _) => idx == kB.val) with
          | none => simp only [hP, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨id, id⟩
          | some kP =>
            simp only [hP] at hp
            cases hB : pst.base.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
            | none => simp only [hB, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨id, id⟩
            | some bP =>
              simp only [hB] at hp
              cases hPre : acceptKeysPreChecks P {
                  ikBSk := kP.2.secIKA0, ikBPk := kP.2.ikAPk, spkBSk := bP.2.spkSk,
                  spkBPk := bP.2.spkPk, opkBSk? := none, pqspkBSk := bP.2.pqspkSk,
                  pqspkBPk := bP.2.pqspkPk, trustedPeer := true,
                  replayOk := (checkAndMarkKyberBaseKeySeen pst.base.seenKyberBaseKeys
                    kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).1, hdr := hdr }
              · simp only [hPre, Bool.not_false, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp
                rw [hp]; exact ⟨id, id⟩
              · simp only [hPre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
                have hFinishResp : ∀ (drKey : DRKey) (cache' : List ((Nat × Bytes) × DRKey))
                    (stFinal : KeyIndState S),
                    ((), stFinal) ∈ support ((recordKeyIndResp S P {
                      sid := .recvNoOPK kB j l, respIkPk := kP.2.ikAPk, spkPk := bP.2.spkPk,
                      opkPk? := none, pqspkPk := bP.2.pqspkPk, hdr := hdr,
                      senderHonest := (findHonestPrincipal P pst.base.principals hdr.ikAPk).isSome,
                      drKeyReal := drKey, drKeyRand := drKey }).run { pst.base with
                        usedRecvNoOPK := (kB.val, j.val, l.val) :: pst.base.usedRecvNoOPK,
                        seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen pst.base.seenKyberBaseKeys
                          kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).2 }) →
                    p.2 = { base := stFinal, prfCache := cache' } →
                    (isDeadReal P tbl pst.base = true → isDeadReal P tbl p.2.base = true) ∧
                    (CleanInv S P tbl pst.base → CleanInv S P tbl p.2.base) := by
                  intro drKey cache' stFinal hRec hP2
                  obtain ⟨hS, hSpk, dk, hR⟩ := recordKeyIndResp_preserves_dead_and_clean P _ _ hRec
                  rw [hP2]; dsimp only
                  constructor
                  · intro hD
                    exact isDeadReal_mono_cons_resp P tbl hS hR hD
                  · intro hInv
                    have hbMem := List.mem_of_find?_eq_some hB
                    have hbKey := List.find?_some hB
                    dsimp only at hbKey
                    have hbEq : bP.1 = (kB.val, j.val) := beq_iff_eq.mp hbKey
                    obtain ⟨hu, hj, hTablePk⟩ := hInv.spk_pk bP hbMem
                    have hFinEq : spkFlatIdx S ⟨bP.1.1, hu⟩ ⟨bP.1.2, hj⟩ = spkFlatIdx S kB j := by
                      apply congrArg₂ (spkFlatIdx S)
                      · exact Fin.ext (congrArg Prod.fst hbEq)
                      · exact Fin.ext (congrArg Prod.snd hbEq)
                    refine ⟨by rw [hSpk]; exact hInv.spk_pk,
                      by rw [hS]; exact hInv.sess_nodup,
                      by rw [hS]; exact hInv.init_hon, ?_⟩
                    rw [hR]
                    intro r hrMem
                    rcases List.mem_cons.mp hrMem with rfl | hr'
                    · exact ⟨kB, j, rfl, hFinEq ▸ hTablePk⟩
                    · exact hInv.resp_pk r hr'
                cases hSlotF : findHonestCtSlot S P tbl (spkFlatIdx S kB j) hdr.kemCt with
                | some s =>
                  have hlt : (pairFlatIdx S (spkFlatIdx S kB j) s).val < S.N_spk_tot * S.N_send_tot :=
                    (pairFlatIdx S (spkFlatIdx S kB j) s).isLt
                  simp only [hSlotF, hlt, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
                    monadLift_self, StateT.run_set, bind_assoc, pure_bind, mem_support_bind_iff] at hp
                  rcases hp with ⟨resPrf, _, stRec, hRec, hp⟩
                  cases hFP : findHonestPrincipal P pst.base.principals hdr.ikAPk <;>
                    (simp only [hFP, StateT.run_pure, mem_support_pure_iff] at hp;
                     exact hFinishResp resPrf.1 resPrf.2 stRec.2 (by cases stRec.1; exact hRec) (by rw [hp]))
                | none =>
                  simp only [hSlotF] at hp
                  cases hDec : P.kemDecaps bP.2.pqspkSk hdr.kemCt with
                  | none => simp only [hDec, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨id, id⟩
                  | some ss =>
                    simp only [hDec, StateT.run_bind, StateT.run_monadLift, monadLift_self,
                      StateT.run_set, bind_assoc, pure_bind, mem_support_bind_iff] at hp
                    rcases hp with ⟨stRec, hRec, hp⟩
                    cases hFP : findHonestPrincipal P pst.base.principals hdr.ikAPk <;>
                      (simp only [hFP, StateT.run_pure, mem_support_pure_iff] at hp;
                       exact hFinishResp _ pst.prfCache stRec.2 (by cases stRec.1; exact hRec) (by rw [hp]))
      · simp only [h2, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨id, id⟩
  | initPrin u =>
    dsimp only [hndlPrfHybridImpl, liftKeyIndToPrf, hndlKemHybridImpl, pqxdhKeyIndImpl1KeyReal] at hp
    simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
      StateT.run_set, StateT.run_pure, bind_assoc, pure_bind] at hp
    cases hA : pst.base.principals.any (fun (idx, _) => idx == u.val)
    · simp only [hA, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
        mem_support_bind_iff, mem_support_pure_iff] at hp
      rcases hp with ⟨_, _, rfl⟩
      exact ⟨fun hD => isDeadReal_mono_same P tbl rfl rfl hD, fun hI => ⟨hI.spk_pk, hI.sess_nodup, hI.init_hon, hI.resp_pk⟩⟩
    · simp only [hA, ↓reduceIte, StateT.run_pure, pure_bind, mem_support_pure_iff] at hp
      rw [hp]; exact ⟨id, id⟩
  | corruptIK u =>
    dsimp only [hndlPrfHybridImpl, liftKeyIndToPrf, hndlKemHybridImpl, pqxdhKeyIndImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
      StateT.run_set, StateT.run_pure, bind_assoc, pure_bind] at hp
    cases hF : pst.base.principals.find? (fun (idx, _) => idx == u.val) <;>
      (simp only [hF, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
        mem_support_pure_iff] at hp; rw [hp]; exact ⟨fun hD => isDeadReal_mono_same P tbl rfl rfl hD, fun hI => ⟨hI.spk_pk, hI.sess_nodup, hI.init_hon, hI.resp_pk⟩⟩)
  | genSPK u j =>
    dsimp only [hndlPrfHybridImpl, liftKeyIndToPrf, hndlKemHybridImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
      StateT.run_set, StateT.run_pure, bind_assoc, pure_bind] at hp
    cases hA : pst.base.spkBundles.any (fun (idx, _) => idx == (u.val, j.val))
    · simp only [hA, Bool.false_eq_true, ↓reduceIte] at hp
      cases hP : pst.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp only [hP, StateT.run_pure, pure_bind, mem_support_pure_iff] at hp; rw [hp]; exact ⟨id, id⟩
      | some _ =>
        simp only [hP, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
        rcases hp with ⟨_, _, _, _, _, _, rfl⟩
        refine ⟨fun hD => isDeadReal_mono_same P tbl rfl rfl hD, fun hInv => ?_⟩
        refine ⟨?_, hInv.sess_nodup, hInv.init_hon, hInv.resp_pk⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨u.isLt, j.isLt, rfl⟩
        · exact hInv.spk_pk x hx'
    · simp only [hA, ↓reduceIte, StateT.run_pure, pure_bind, mem_support_pure_iff] at hp; rw [hp]; exact ⟨id, id⟩
  | genOPK u j o =>
    dsimp only [hndlPrfHybridImpl, liftKeyIndToPrf, hndlKemHybridImpl, pqxdhKeyIndImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
      StateT.run_set, StateT.run_pure, bind_assoc, pure_bind] at hp
    cases hA : pst.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))
    · simp only [hA, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
        mem_support_bind_iff, mem_support_pure_iff] at hp
      rcases hp with ⟨_, _, rfl⟩
      exact ⟨fun hD => isDeadReal_mono_same P tbl rfl rfl hD, fun hI => ⟨hI.spk_pk, hI.sess_nodup, hI.init_hon, hI.resp_pk⟩⟩
    · simp only [hA, ↓reduceIte, StateT.run_pure, pure_bind, mem_support_pure_iff] at hp; rw [hp]; exact ⟨id, id⟩
  | testSession sid =>
    dsimp only [hndlPrfHybridImpl, liftKeyIndToPrf, hndlKemHybridImpl, pqxdhKeyIndImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
      StateT.run_set, StateT.run_pure, bind_assoc, pure_bind] at hp
    cases hTest : isKeyIndSessionTestable pst.base sid
    · simp only [hTest, Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind, mem_support_pure_iff] at hp
      rw [hp]; exact ⟨id, id⟩
    · simp only [hTest, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
      cases h1 : pst.base.sessions.find? (fun e => e.sid == sid) with
      | some e =>
        simp only [h1, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
          mem_support_pure_iff] at hp
        rw [hp]; dsimp only
        constructor
        · exact isDeadReal_mono_of_lists P tbl
            (fun s hs => by
              refine ⟨if s.sid == sid then { s with tested := true } else s,
                List.mem_map.mpr ⟨s, hs, rfl⟩, ?_⟩
              split_ifs
              · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, id⟩
              · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, id⟩)
            (fun r hr => ⟨r, hr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, id⟩)
        · intro hInv
          refine ⟨hInv.spk_pk, ?_, ?_, hInv.resp_pk⟩
          · have hMap : (pst.base.sessions.map (fun s => if s.sid == sid then { s with tested := true } else s)).map (·.sid) =
                pst.base.sessions.map (·.sid) := by
              rw [List.map_map]; refine List.map_congr_left fun s _ => ?_
              simp only [Function.comp_apply]; split_ifs <;> rfl
            rw [hMap]; exact hInv.sess_nodup
          · intro s hs
            rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
            split_ifs <;> exact hInv.init_hon s0 hs0
      | none =>
        simp only [h1] at hp
        cases h2 : pst.base.respSessions.find? (fun r => r.sid == sid) with
        | none => simp only [h2, StateT.run_pure, pure_bind, mem_support_pure_iff] at hp; rw [hp]; exact ⟨id, id⟩
        | some r =>
          simp only [h2, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            mem_support_pure_iff] at hp
          rw [hp]; dsimp only
          constructor
          · exact isDeadReal_mono_of_lists P tbl
              (fun s hs => ⟨s, hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, id⟩)
              (fun r0 hr0 => by
                refine ⟨if r0.sid == sid then { r0 with tested := true } else r0,
                  List.mem_map.mpr ⟨r0, hr0, rfl⟩, ?_⟩
                split_ifs
                · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, id⟩
                · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, id⟩)
          · intro hInv
            refine ⟨hInv.spk_pk, hInv.sess_nodup, hInv.init_hon, ?_⟩
            intro r0 hr0
            rcases List.mem_map.mp hr0 with ⟨r1, hr1, rfl⟩
            split_ifs <;> exact hInv.resp_pk r1 hr1
  | roQuery _ =>
    dsimp only [hndlPrfHybridImpl, liftKeyIndToPrf, hndlKemHybridImpl, pqxdhKeyIndImpl] at hp
    simp [StateT.run_pure] at hp
    rw [hp]; exact ⟨id, id⟩
  | revealDhSecrets =>
    dsimp only [hndlPrfHybridImpl, liftKeyIndToPrf, hndlKemHybridImpl, pqxdhKeyIndImpl] at hp
    simp [StateT.run_get] at hp
    rw [hp]; exact ⟨id, id⟩
  | revealSessionKey sid =>
    dsimp only [hndlPrfHybridImpl, liftKeyIndToPrf, hndlKemHybridImpl, pqxdhKeyIndImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
      StateT.run_set, StateT.run_pure, bind_assoc, pure_bind] at hp
    cases h1 : pst.base.sessions.find? (fun e => e.sid == sid) with
    | some e =>
      simp only [h1] at hp
      cases hT : e.tested
      · simp only [hT, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
          StateT.run_pure, pure_bind, mem_support_pure_iff] at hp
        rw [hp]; dsimp only
        constructor
        · exact isDeadReal_mono_of_lists P tbl
            (fun s hs => by
              refine ⟨if s.sid == sid then { s with revealed := true } else s,
                List.mem_map.mpr ⟨s, hs, rfl⟩, ?_⟩
              split_ifs
              · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, fun _ => rfl⟩
              · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, id⟩)
            (fun r hr => ⟨r, hr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, id⟩)
        · intro hInv
          refine ⟨hInv.spk_pk, ?_, ?_, hInv.resp_pk⟩
          · have hMap : (pst.base.sessions.map (fun s => if s.sid == sid then { s with revealed := true } else s)).map (·.sid) =
                pst.base.sessions.map (·.sid) := by
              rw [List.map_map]; refine List.map_congr_left fun s _ => ?_
              simp only [Function.comp_apply]; split_ifs <;> rfl
            rw [hMap]; exact hInv.sess_nodup
          · intro s hs
            rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
            split_ifs <;> exact hInv.init_hon s0 hs0
      · simp only [hT, ↓reduceIte, StateT.run_pure, pure_bind, mem_support_pure_iff] at hp
        rw [hp]; exact ⟨id, id⟩
    | none =>
      simp only [h1] at hp
      cases h2 : pst.base.respSessions.find? (fun r => r.sid == sid) with
      | none => simp only [h2, StateT.run_pure, pure_bind, mem_support_pure_iff] at hp; rw [hp]; exact ⟨id, id⟩
      | some r =>
        simp only [h2] at hp
        cases hT : r.tested
        · simp only [hT, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
            StateT.run_pure, pure_bind, mem_support_pure_iff] at hp
          rw [hp]; dsimp only
          constructor
          · exact isDeadReal_mono_of_lists P tbl
              (fun s hs => ⟨s, hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, id⟩)
              (fun r0 hr0 => by
                refine ⟨if r0.sid == sid then { r0 with revealed := true } else r0,
                  List.mem_map.mpr ⟨r0, hr0, rfl⟩, ?_⟩
                split_ifs
                · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, fun _ => rfl⟩
                · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, id⟩)
          · intro hInv
            refine ⟨hInv.spk_pk, hInv.sess_nodup, hInv.init_hon, ?_⟩
            intro r0 hr0
            rcases List.mem_map.mp hr0 with ⟨r1, hr1, rfl⟩
            split_ifs <;> exact hInv.resp_pk r1 hr1
        · simp only [hT, ↓reduceIte, StateT.run_pure, pure_bind, mem_support_pure_iff] at hp
          rw [hp]; exact ⟨id, id⟩
  | registerKey sk =>
    dsimp only [hndlPrfHybridImpl, liftKeyIndToPrf, hndlKemHybridImpl, pqxdhKeyIndImpl, registerAdvKey] at hp
    simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
      StateT.run_set, StateT.run_pure, bind_assoc, pure_bind] at hp
    cases hL : (sk.length != 32) <;>
      (simp only [hL, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
        StateT.run_pure, pure_bind, mem_support_pure_iff] at hp;
       rw [hp]; exact ⟨fun hD => isDeadReal_mono_same P tbl rfl rfl hD, fun hI => ⟨hI.spk_pk, hI.sess_nodup, hI.init_hon, hI.resp_pk⟩⟩)
  | revealSpkSk u j =>
    dsimp only [hndlPrfHybridImpl, liftKeyIndToPrf, hndlKemHybridImpl, pqxdhKeyIndImpl] at hp
    simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
      StateT.run_set, StateT.run_pure, bind_assoc, pure_bind] at hp
    cases hF : pst.base.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) with
    | none => simp only [hF, StateT.run_pure, pure_bind, mem_support_pure_iff] at hp; rw [hp]; exact ⟨id, id⟩
    | some _ =>
      simp only [hF, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
        mem_support_pure_iff] at hp
      rw [hp]; dsimp only
      refine ⟨fun hD => isDeadReal_mono_same P tbl rfl rfl hD, fun hInv => ?_⟩
      refine ⟨?_, hInv.sess_nodup, hInv.init_hon, hInv.resp_pk⟩
      intro x hx
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      split_ifs <;> exact hInv.spk_pk y hy

/-- Outcome of the final HKDF-PRF hybrid `F_M` for fixed `(tbl, secb)`: returns `none` when
`allTestedCleanHndl` fails, and `some b'` otherwise. -/
@[expose] def runFinalPrfOutcome (S : Setup) (P : Primitives) (tbl : HndlTables S)
    (A : KeyIndAdversary S) (secb : Bool) : ProbComp (Option Bool) := do
  let impl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (HndlPrfState S) ProbComp) +
      hndlPrfHybridImpl S P (S.N_spk_tot * S.N_send_tot) tbl
  let (b', finalSt) ← (simulateQ impl A.run).run (HndlPrfState.empty S secb)
  if !allTestedCleanHndl P finalSt.base then
    return none
  else
    return some b'

/-- Early-aborting simulation of `oa` against `hndlPrfHybridImpl S P M tbl`: immediately aborts to
`pure none` on the first oracle step whose post-state satisfies `isDeadReal P tbl st'.base = true`. -/
@[expose] def simAbortReal (S : Setup) (P : Primitives) (tbl : HndlTables S)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (pst : HndlPrfState S) :
    ProbComp (Option Bool) :=
  match oa with
  | .pure b' =>
    if !allTestedCleanHndl P pst.base then pure none else pure (some b')
  | .queryBind q k =>
    match q with
    | .inl uq =>
      liftM (OracleSpec.query (spec := unifSpec) uq) >>= fun u =>
        simAbortReal S P tbl (k u) pst
    | .inr gq =>
      (hndlPrfHybridImpl S P (S.N_spk_tot * S.N_send_tot) tbl gq).run pst >>= fun (out, pst') =>
        if isDeadReal P tbl pst'.base then pure none
        else simAbortReal S P tbl (k out) pst'

private theorem evalDistEq_simulateQ_eq_simAbortReal {S : Setup} (P : Primitives)
    (tbl : HndlTables S) (hNoPk : hasPkCollision tbl = false) (hNoCt : hasCtCollision P tbl = false)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (pst : HndlPrfState S)
    (hInv : CleanInv S P tbl pst.base) :
    ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (HndlPrfState S) ProbComp) +
        hndlPrfHybridImpl S P (S.N_spk_tot * S.N_send_tot) tbl) oa).run pst >>=
      fun (b', finalSt) =>
        if !allTestedCleanHndl P finalSt.base then pure none else pure (some b')) =ᵈ
    (if isDeadReal P tbl pst.base then pure none else simAbortReal S P tbl oa pst) := by
  induction oa using OracleComp.inductionOn generalizing pst with
  | pure b' =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    cases hD : isDeadReal P tbl pst.base
    · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    · simp [isDeadReal_imp_not_clean P tbl hNoPk hNoCt hInv hD]
  | query_bind q k ih =>
    rcases q with uq | gq
    · simp only [simulateQ_query_bind, StateT.run_bind, monadLift_self, bind_assoc]
      change (liftM (OracleSpec.query (spec := unifSpec) uq) >>= fun u =>
          (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (HndlPrfState S) ProbComp) +
            hndlPrfHybridImpl S P (S.N_spk_tot * S.N_send_tot) tbl) (k u)).run pst >>=
          fun (b', finalSt) =>
            if !allTestedCleanHndl P finalSt.base then pure none else pure (some b')) =ᵈ
        (if isDeadReal P tbl pst.base then pure none
         else liftM (OracleSpec.query (spec := unifSpec) uq) >>= fun u =>
           simAbortReal S P tbl (k u) pst)
      cases hD : isDeadReal P tbl pst.base
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine evalDistEq_bind_right_of_mem_support _ fun u _ => ?_
        simpa only [hD, Bool.false_eq_true, ↓reduceIte] using ih u pst hInv
      · simp only [↓reduceIte]
        refine (evalDistEq_bind_right_of_mem_support _ fun u _ => ?_).trans
          (evalDistEq_bind_const _ (pure none))
        simpa only [hD, ↓reduceIte] using ih u pst hInv
    · simp only [simulateQ_query_bind, StateT.run_bind, bind_assoc]
      change ((hndlPrfHybridImpl S P (S.N_spk_tot * S.N_send_tot) tbl gq).run pst >>= fun p =>
          (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (HndlPrfState S) ProbComp) +
            hndlPrfHybridImpl S P (S.N_spk_tot * S.N_send_tot) tbl) (k p.1)).run p.2 >>=
          fun (b', finalSt) =>
            if !allTestedCleanHndl P finalSt.base then pure none else pure (some b')) =ᵈ
        (if isDeadReal P tbl pst.base then pure none
         else (hndlPrfHybridImpl S P (S.N_spk_tot * S.N_send_tot) tbl gq).run pst >>= fun p =>
           if isDeadReal P tbl p.2.base then pure none else simAbortReal S P tbl (k p.1) p.2)
      cases hD : isDeadReal P tbl pst.base
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine evalDistEq_bind_right_of_mem_support _ fun p hp => ?_
        have hInv' := (hndlPrfHybridImpl_preserves_dead_and_clean P tbl gq pst hp).2 hInv
        exact ih p.1 p.2 hInv'
      · simp only [↓reduceIte]
        refine (evalDistEq_bind_right_of_mem_support _ fun p hp => ?_).trans
          (evalDistEq_bind_const _ (pure none))
        have hPres := hndlPrfHybridImpl_preserves_dead_and_clean P tbl gq pst hp
        have hD' := hPres.1 hD
        simpa only [hD', ↓reduceIte] using ih p.1 p.2 (hPres.2 hInv)

theorem evalDistEq_runFinalPrfOutcome_eq_simAbortReal {S : Setup} (P : Primitives)
    (tbl : HndlTables S) (hNoPk : hasPkCollision tbl = false) (hNoCt : hasCtCollision P tbl = false)
    (A : KeyIndAdversary S) (secb : Bool) :
    runFinalPrfOutcome S P tbl A secb =ᵈ
      simAbortReal S P tbl A.run (HndlPrfState.empty S secb) := by
  unfold runFinalPrfOutcome
  have hEmptyDead : isDeadReal P tbl (HndlPrfState.empty S secb).base = false := by
    simp [isDeadReal, HndlPrfState.empty, KeyIndState.empty]
  simpa only [hEmptyDead, Bool.false_eq_true, ↓reduceIte] using
    evalDistEq_simulateQ_eq_simAbortReal P tbl hNoPk hNoCt A.run
      (HndlPrfState.empty S secb) (cleanInv_empty S P tbl secb)

end Computational.Proofs.Hndl.Pqxdh.Hop4Base
