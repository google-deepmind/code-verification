/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers -- proof-setup: allow-public-import

/-! # Pure Shadow Coupling (`GdhSimRel`) for FunVM KeyInd `Gdh`

Defines `GdhSimRel` coupling the runtime shadow fields of `GdhVMState S` (`roCache`, `fgSessL`,
`advCands`, `U`, `V`, `Up`) to `vs.stA : FgKeyInd1KeyActiveSimState S` (`fgL`, `rawRoCache`,
`advRoLog`), together with `parseRoSecrets_inj`, symmetry of `fgEntryMatchesPure`, the
RO-shadow hit/miss agreement theorems (`gdhSimRel_parsedHit_findMatch`,
`gdhSimRel_parsedMiss_findMatch`), and preservation lemmas for all `Gdh` transitions. -/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhRoShadow

open _root_.SignalPqxdh (Setup Bytes DRKey F_X25519 QueryBudget)
open _root_.SignalPqxdh.Security.FgGapDh (FgPoS FgPatchEntry parseRoSecrets extractDh1 extractDh2
  extractDh3 extractDh4 extractKemSsNoOPK extractKemSsOPK)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow (FgKeyInd1KeyActiveSimState)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FVal)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (AvlTree)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg (GdhCfg effMode)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase (GdhVMState)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers (extractDhForMode)

public section

theorem avlLookup_allKV {P : List UInt8 → FVal → Prop} :
    ∀ {t : AvlTree} {k : List UInt8} {v : FVal}, t.AllKV P → t.lookup k = some v → P k v
  | .empty, _, _, _, hLk => by cases hLk
  | .node k0 v0 _ l r, k, v, ⟨h0, hl, hr⟩, hLk => by
      dsimp only [AvlTree.lookup] at hLk
      split at hLk
      · rename_i hEq; cases hLk; subst hEq; exact h0
      · split at hLk
        · exact avlLookup_allKV hl hLk
        · exact avlLookup_allKV hr hLk

private theorem drop_step32 {α : Type} (n : Nat) (l : List α) :
    l.drop n = (l.drop n).take 32 ++ l.drop (n + 32) := by
  have h := (List.take_append_drop 32 (l.drop n)).symm
  rw [List.drop_drop] at h
  exact h

private theorem list_decomp_160 {α : Type} {l : List α} (hLen : l.length = 160) :
    l = l.take 32 ++ (l.drop 32).take 32 ++ (l.drop 64).take 32 ++
        (l.drop 96).take 32 ++ (l.drop 128).take 32 := by
  have h6 : l.drop 160 = [] := List.drop_eq_nil_of_le (Nat.le_of_eq hLen)
  have h5 : l.drop 128 = (l.drop 128).take 32 := by
    have := drop_step32 128 l; rw [h6, List.append_nil] at this; exact this
  have h4 : l.drop 96 = (l.drop 96).take 32 ++ (l.drop 128).take 32 := by
    have := drop_step32 96 l; rw [h5] at this; exact this
  have h3 : l.drop 64 = (l.drop 64).take 32 ++ ((l.drop 96).take 32 ++ (l.drop 128).take 32) := by
    have := drop_step32 64 l; rw [h4] at this; exact this
  have h2 : l.drop 32 = (l.drop 32).take 32 ++
      ((l.drop 64).take 32 ++ ((l.drop 96).take 32 ++ (l.drop 128).take 32)) := by
    have := drop_step32 32 l; rw [h3] at this; exact this
  have h1 : l = l.take 32 ++ l.drop 32 := (List.take_append_drop 32 l).symm
  rw [h2] at h1
  simpa only [List.append_assoc] using h1

private theorem list_decomp_192 {α : Type} {l : List α} (hLen : l.length = 192) :
    l = l.take 32 ++ (l.drop 32).take 32 ++ (l.drop 64).take 32 ++
        (l.drop 96).take 32 ++ (l.drop 128).take 32 ++ (l.drop 160).take 32 := by
  have h7 : l.drop 192 = [] := List.drop_eq_nil_of_le (Nat.le_of_eq hLen)
  have h6 : l.drop 160 = (l.drop 160).take 32 := by
    have := drop_step32 160 l; rw [h7, List.append_nil] at this; exact this
  have h5 : l.drop 128 = (l.drop 128).take 32 ++ (l.drop 160).take 32 := by
    have := drop_step32 128 l; rw [h6] at this; exact this
  have h4 : l.drop 96 = (l.drop 96).take 32 ++ ((l.drop 128).take 32 ++ (l.drop 160).take 32) := by
    have := drop_step32 96 l; rw [h5] at this; exact this
  have h3 : l.drop 64 = (l.drop 64).take 32 ++
      ((l.drop 96).take 32 ++ ((l.drop 128).take 32 ++ (l.drop 160).take 32)) := by
    have := drop_step32 64 l; rw [h4] at this; exact this
  have h2 : l.drop 32 = (l.drop 32).take 32 ++
      ((l.drop 64).take 32 ++ ((l.drop 96).take 32 ++
        ((l.drop 128).take 32 ++ (l.drop 160).take 32))) := by
    have := drop_step32 32 l; rw [h3] at this; exact this
  have h1 : l = l.take 32 ++ l.drop 32 := (List.take_append_drop 32 l).symm
  rw [h2] at h1
  simpa only [List.append_assoc] using h1

theorem parseRoSecrets_inj {s1 s2 : Bytes}
    {t : Bytes × Bytes × Bytes × Option Bytes × Bytes}
    (h1 : parseRoSecrets s1 = some t) (h2 : parseRoSecrets s2 = some t) : s1 = s2 := by
  unfold parseRoSecrets at h1 h2
  split at h1
  · cases h1
  · rename_i hPre1
    have hEqPre1 : s1.take 32 = F_X25519 := by
      simp only [bne_iff_ne, ne_eq, not_not] at hPre1; exact hPre1
    split at h2
    · cases h2
    · rename_i hPre2
      have hEqPre2 : s2.take 32 = F_X25519 := by
        simp only [bne_iff_ne, ne_eq, not_not] at hPre2; exact hPre2
      split at h1
      · rename_i hL1
        have hLen1 : s1.length = 160 := beq_iff_eq.mp hL1
        split at h2
        · rename_i hL2
          have hLen2 : s2.length = 160 := beq_iff_eq.mp hL2
          have ht := h1.trans h2.symm
          simp only [Option.some.injEq, Prod.mk.injEq] at ht
          rcases ht with ⟨hd1, hd2, hd3, _, hss⟩
          rw [list_decomp_160 hLen1, list_decomp_160 hLen2, hEqPre1, hEqPre2]
          dsimp only [extractDh1, extractDh2, extractDh3, extractKemSsNoOPK] at hd1 hd2 hd3 hss
          rw [hd1, hd2, hd3, hss]
        · split at h2
          · have ht := h1.trans h2.symm
            simp only [Option.some.injEq, Prod.mk.injEq] at ht
            cases ht.2.2.2.1
          · cases h2
      · split at h1
        · rename_i hL1
          have hLen1 : s1.length = 192 := beq_iff_eq.mp hL1
          split at h2
          · have ht := h1.trans h2.symm
            simp only [Option.some.injEq, Prod.mk.injEq] at ht
            cases ht.2.2.2.1
          · split at h2
            · rename_i hL2
              have hLen2 : s2.length = 192 := beq_iff_eq.mp hL2
              have ht := h1.trans h2.symm
              simp only [Option.some.injEq, Prod.mk.injEq] at ht
              rcases ht with ⟨hd1, hd2, hd3, hd4, hss⟩
              rw [list_decomp_192 hLen1, list_decomp_192 hLen2, hEqPre1, hEqPre2]
              dsimp only [extractDh1, extractDh2, extractDh3, extractDh4, extractKemSsOPK]
                at hd1 hd2 hd3 hd4 hss
              rw [hd1, hd2, hd3, hd4, hss]
            · cases h2
        · cases h1

/-- Guarded DDH predicate matching `guardDdhSpec` under a deterministic DDH oracle `d`. -/
@[expose] def guardedDdh (d : Bytes → Bytes → Bytes → Bool) (X Y Z : Bytes) : Bool :=
  if X.length ≤ 32 ∧ Y.length ≤ 32 ∧ Z.length ≤ 32 then d X Y Z else false

/-- Pure deterministic `ddhEq` over any DDH predicate `d`. -/
@[expose] def ddhEqPure (d : Bytes → Bytes → Bytes → Bool) : FgPoS → FgPoS → Bool
  | .secret z1 _, .secret z2 _ => z1 == z2
  | .pair _ _ w1 w2, .pair _ _ w3 w4 => (w1 == w3 && w2 == w4) || (w1 == w4 && w2 == w3)
  | .pair pk1 pk2 _ _, .secret z isCanon => if isCanon then d pk1 pk2 z else false
  | .secret z isCanon, .pair pk1 pk2 _ _ => if isCanon then d pk1 pk2 z else false

@[expose] def ddhEqOptPure (d : Bytes → Bytes → Bytes → Bool) :
    Option FgPoS → Option FgPoS → Bool
  | none, none => true
  | some p1, some p2 => ddhEqPure d p1 p2
  | _, _ => false

@[expose] def fgEntryMatchesPure (d : Bytes → Bytes → Bytes → Bool)
    (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (ss : Bytes) (e : FgPatchEntry) : Bool :=
  (ss == e.ss) && ddhEqPure d pos1 e.pos1 && ddhEqPure d pos2 e.pos2 &&
    ddhEqPure d pos3 e.pos3 && ddhEqOptPure d pos4? e.pos4?

@[expose] def fgFindMatchPure (d : Bytes → Bytes → Bytes → Bool)
    (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (ss : Bytes) :
    List FgPatchEntry → Option DRKey
  | [] => none
  | e :: rest =>
      if fgEntryMatchesPure d pos1 pos2 pos3 pos4? ss e then some e.dk
      else fgFindMatchPure d pos1 pos2 pos3 pos4? ss rest

private theorem beq_bytes_comm (a b : Bytes) : (a == b) = (b == a) := by
  cases h : (a == b)
  · cases h2 : (b == a)
    · rfl
    · rw [beq_iff_eq] at h2; subst h2; simp at h
  · rw [beq_iff_eq] at h; subst h; simp

theorem ddhEqPure_symm (d : Bytes → Bytes → Bytes → Bool) (p1 p2 : FgPoS) :
    ddhEqPure d p1 p2 = ddhEqPure d p2 p1 := by
  cases p1 <;> cases p2
  · exact beq_bytes_comm _ _
  · rfl
  · rfl
  · rename_i a1 a2 w1 w2 b1 b2 w3 w4
    dsimp only [ddhEqPure]
    rw [beq_bytes_comm w1 w3, beq_bytes_comm w2 w4, beq_bytes_comm w1 w4, beq_bytes_comm w2 w3,
      Bool.and_comm (w3 == w2) (w4 == w1)]

theorem ddhEqOptPure_symm (d : Bytes → Bytes → Bytes → Bool) (o1 o2 : Option FgPoS) :
    ddhEqOptPure d o1 o2 = ddhEqOptPure d o2 o1 := by
  cases o1 <;> cases o2
  · rfl
  · rfl
  · rfl
  · exact ddhEqPure_symm d _ _

theorem fgEntryMatchesPure_symm (d : Bytes → Bytes → Bytes → Bool) (e1 e2 : FgPatchEntry) :
    fgEntryMatchesPure d e1.pos1 e1.pos2 e1.pos3 e1.pos4? e1.ss e2 =
    fgEntryMatchesPure d e2.pos1 e2.pos2 e2.pos3 e2.pos4? e2.ss e1 := by
  dsimp only [fgEntryMatchesPure]
  rw [beq_bytes_comm e1.ss e2.ss, ddhEqPure_symm d e1.pos1 e2.pos1,
    ddhEqPure_symm d e1.pos2 e2.pos2, ddhEqPure_symm d e1.pos3 e2.pos3,
    ddhEqOptPure_symm d e1.pos4? e2.pos4?]

theorem fgFindMatchPure_none_forall {d : Bytes → Bytes → Bytes → Bool}
    {pos1 pos2 pos3 : FgPoS} {pos4? : Option FgPoS} {ss : Bytes} :
    ∀ {L : List FgPatchEntry},
      fgFindMatchPure d pos1 pos2 pos3 pos4? ss L = none →
      ∀ x ∈ L, fgEntryMatchesPure d pos1 pos2 pos3 pos4? ss x = false
  | [], _, _, hx => by cases hx
  | e :: rest, hNone, x, hx => by
      dsimp only [fgFindMatchPure] at hNone
      cases hM : fgEntryMatchesPure d pos1 pos2 pos3 pos4? ss e
      · simp only [hM, Bool.false_eq_true, ↓reduceIte] at hNone
        cases hx with
        | head => exact hM
        | tail _ hIn => exact fgFindMatchPure_none_forall hNone x hIn
      · simp only [hM, ↓reduceIte] at hNone; cases hNone

/-- `e` is the canonical parsed-RO `FgPatchEntry` for `s` under `isCanon`. -/
@[expose] def IsParsedRoEntry (isCanon : Bytes → Bool) (s : Bytes) (e : FgPatchEntry) : Prop :=
  ∃ dh1 dh2 dh3 dh4? ss,
    parseRoSecrets s = some (dh1, dh2, dh3, dh4?, ss) ∧
    e.pos1 = .secret dh1 (isCanon dh1) ∧
    e.pos2 = .secret dh2 (isCanon dh2) ∧
    e.pos3 = .secret dh3 (isCanon dh3) ∧
    e.pos4? = dh4?.map (fun dh4 => .secret dh4 (isCanon dh4)) ∧
    e.ss = ss

theorem isParsedRoEntry_self_match (isCanon : Bytes → Bool) (d : Bytes → Bytes → Bytes → Bool)
    {s : Bytes} {e1 e2 : FgPatchEntry}
    (h1 : IsParsedRoEntry isCanon s e1) (h2 : IsParsedRoEntry isCanon s e2) :
    fgEntryMatchesPure d e1.pos1 e1.pos2 e1.pos3 e1.pos4? e1.ss e2 = true := by
  rcases h1 with ⟨dh1, dh2, dh3, dh4?, ss, hP1, hp1, hp2, hp3, hp4, hss1⟩
  rcases h2 with ⟨dh1', dh2', dh3', dh4'?, ss', hP2, hp1', hp2', hp3', hp4', hss2⟩
  have ht := hP1.symm.trans hP2
  simp only [Option.some.injEq, Prod.mk.injEq] at ht
  rcases ht with ⟨rfl, rfl, rfl, rfl, rfl⟩
  dsimp only [fgEntryMatchesPure]
  rw [hss1, hss2, hp1, hp1', hp2, hp2', hp3, hp3', hp4, hp4']
  cases dh4? with
  | none => simp [ddhEqPure, ddhEqOptPure]
  | some dh4 => simp [ddhEqPure, ddhEqOptPure]

theorem isParsedRoEntry_eq_of_match (isCanon : Bytes → Bool) (d : Bytes → Bytes → Bytes → Bool)
    {s1 s2 : Bytes} {e1 e2 : FgPatchEntry}
    (h1 : IsParsedRoEntry isCanon s1 e1) (h2 : IsParsedRoEntry isCanon s2 e2)
    (hM : fgEntryMatchesPure d e1.pos1 e1.pos2 e1.pos3 e1.pos4? e1.ss e2 = true) :
    s1 = s2 := by
  rcases h1 with ⟨dh1, dh2, dh3, dh4?, ss, hP1, hp1, hp2, hp3, hp4, hss1⟩
  rcases h2 with ⟨dh1', dh2', dh3', dh4'?, ss', hP2, hp1', hp2', hp3', hp4', hss2⟩
  dsimp only [fgEntryMatchesPure] at hM
  rw [hss1, hss2, hp1, hp1', hp2, hp2', hp3, hp3', hp4, hp4'] at hM
  simp only [Bool.and_eq_true, ddhEqPure, beq_iff_eq] at hM
  rcases hM with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, h4⟩
  have hOpt : dh4? = dh4'? := by
    cases dh4? <;> cases dh4'? <;> dsimp only [Option.map, ddhEqOptPure, ddhEqPure] at h4
    · rfl
    · cases h4
    · cases h4
    · rw [beq_iff_eq] at h4; exact congrArg some h4
  subst hOpt
  exact parseRoSecrets_inj hP1 hP2

theorem isParsedRoEntry_fields_eq {isCanon : Bytes → Bool} {s : Bytes} {e1 e2 : FgPatchEntry}
    (h1 : IsParsedRoEntry isCanon s e1) (h2 : IsParsedRoEntry isCanon s e2) :
    e1.pos1 = e2.pos1 ∧ e1.pos2 = e2.pos2 ∧ e1.pos3 = e2.pos3 ∧
      e1.pos4? = e2.pos4? ∧ e1.ss = e2.ss := by
  rcases h1 with ⟨dh1, dh2, dh3, dh4?, ss, hP1, hp1, hp2, hp3, hp4, hss1⟩
  rcases h2 with ⟨dh1', dh2', dh3', dh4'?, ss', hP2, hp1', hp2', hp3', hp4', hss2⟩
  have ht := hP1.symm.trans hP2
  simp only [Option.some.injEq, Prod.mk.injEq] at ht
  rcases ht with ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨hp1.trans hp1'.symm, hp2.trans hp2'.symm, hp3.trans hp3'.symm,
    hp4.trans hp4'.symm, hss1.trans hss2.symm⟩

/-- Every entry in `fgL` fails to match every later entry (guaranteed because new entries are
    prepended only after `fgFindMatch` returns `none`). -/
inductive FgPairwiseDisjoint (d : Bytes → Bytes → Bytes → Bool) : List FgPatchEntry → Prop where
  | nil : FgPairwiseDisjoint d []
  | cons {e : FgPatchEntry} {rest : List FgPatchEntry}
      (hNone : ∀ x ∈ rest, fgEntryMatchesPure d e.pos1 e.pos2 e.pos3 e.pos4? e.ss x = false)
      (hRest : FgPairwiseDisjoint d rest) :
      FgPairwiseDisjoint d (e :: rest)

/-- `fgL` is an interleaving of session entries (`fgSessL`, preserving exact order) and
    parsed-RO entries recorded in `roCache`. -/
inductive FgPartition (isCanon : Bytes → Bool) (roCache : List (Bytes × DRKey)) :
    List FgPatchEntry → List FgPatchEntry → Prop where
  | nil : FgPartition isCanon roCache [] []
  | sess {e : FgPatchEntry} {fgL fgSessL : List FgPatchEntry}
      (hRest : FgPartition isCanon roCache fgL fgSessL) :
      FgPartition isCanon roCache (e :: fgL) (e :: fgSessL)
  | ro {s : Bytes} {e : FgPatchEntry} {fgL fgSessL : List FgPatchEntry}
      (hParsed : IsParsedRoEntry isCanon s e)
      (hCache : roCache.find? (fun p => p.1 == s) = some (s, e.dk))
      (hRest : FgPartition isCanon roCache fgL fgSessL) :
      FgPartition isCanon roCache (e :: fgL) fgSessL

theorem FgPartition.cons_roCache {isCanon : Bytes → Bool} {roCache : List (Bytes × DRKey)}
    {k : Bytes} {dk : DRKey} (hMiss : roCache.find? (fun p => p.1 == k) = none) :
    ∀ {fgL fgSessL : List FgPatchEntry},
      FgPartition isCanon roCache fgL fgSessL →
      FgPartition isCanon ((k, dk) :: roCache) fgL fgSessL
  | _, _, .nil => .nil
  | _, _, .sess hR => .sess (hR.cons_roCache hMiss)
  | _, _, .ro (s := s) hP hC hR => by
      have hNe : (k == s) = false := by
        cases hEq : (k == s)
        · rfl
        · rw [beq_iff_eq] at hEq; subst hEq; rw [hMiss] at hC; cases hC
      refine .ro hP ?_ (hR.cons_roCache hMiss)
      simp only [List.find?_cons, hNe, hC]

/-- Coupling invariant connecting `GdhVMState S` shadow structures (`roCache`, `fgSessL`,
    `advCands`, `U`, `V`, `Up`) to `vs.stA : FgKeyInd1KeyActiveSimState S`. -/
structure GdhSimRel (cfg : GdhCfg) (isCanon : Bytes → Bool) (d : Bytes → Bytes → Bytes → Bool)
    (U_in V_in : Bytes) {S : Setup} (vs : GdhVMState S) : Prop where
  uvEq : vs.U = (cfg.toParams U_in V_in).U ∧
    vs.V = (cfg.toParams U_in V_in).V ∧ vs.Up = (cfg.toParams U_in V_in).Up
  advCandsEq : vs.advCands = vs.stA.st1.sim.advRoLog.map (extractDhForMode (effMode cfg.mode))
  rawRoSync : ∀ k : Bytes, parseRoSecrets k = none →
    vs.roCache.find? (fun p => p.1 == k) = vs.stA.st1.sim.rawRoCache.find? (fun p => p.1 == k)
  fgPart : FgPartition isCanon vs.roCache vs.stA.st1.sim.fgL vs.fgSessL
  fgDisj : FgPairwiseDisjoint d vs.stA.st1.sim.fgL
  roParsedComplete : ∀ s dk, (parseRoSecrets s).isSome = true →
    vs.roCache.find? (fun p => p.1 == s) = some (s, dk) →
    ∃ e ∈ vs.stA.st1.sim.fgL, IsParsedRoEntry isCanon s e ∧ e.dk = dk

theorem gdhSimRel_parsedHit_findMatch {isCanon : Bytes → Bool} {d : Bytes → Bytes → Bytes → Bool}
    {s : Bytes} {qE : FgPatchEntry} (hqE : IsParsedRoEntry isCanon s qE) :
    ∀ {fgL : List FgPatchEntry} (_hDisj : FgPairwiseDisjoint d fgL) {e : FgPatchEntry},
      e ∈ fgL → IsParsedRoEntry isCanon s e →
      fgFindMatchPure d qE.pos1 qE.pos2 qE.pos3 qE.pos4? qE.ss fgL = some e.dk
  | [], _, _, hMem, _ => by cases hMem
  | hd :: rest, .cons hNone hRest, e, hMem, he => by
      dsimp only [fgFindMatchPure]
      cases hMem with
      | head =>
          rw [isParsedRoEntry_self_match isCanon d hqE he]; rfl
      | tail _ hIn =>
          have hF : fgEntryMatchesPure d hd.pos1 hd.pos2 hd.pos3 hd.pos4? hd.ss e = false :=
            hNone e hIn
          rw [fgEntryMatchesPure_symm d hd e] at hF
          rcases isParsedRoEntry_fields_eq hqE he with ⟨h1, h2, h3, h4, h5⟩
          have hF' : fgEntryMatchesPure d qE.pos1 qE.pos2 qE.pos3 qE.pos4? qE.ss hd = false := by
            rw [h1, h2, h3, h4, h5]; exact hF
          rw [hF']; exact gdhSimRel_parsedHit_findMatch hqE hRest hIn he

theorem gdhSimRel_parsedMiss_findMatch {isCanon : Bytes → Bool} {d : Bytes → Bytes → Bytes → Bool}
    {roCache : List (Bytes × DRKey)} {s : Bytes} {qE : FgPatchEntry}
    (hqE : IsParsedRoEntry isCanon s qE)
    (hMiss : roCache.find? (fun p => p.1 == s) = none) :
    ∀ {fgL fgSessL : List FgPatchEntry} (_hPart : FgPartition isCanon roCache fgL fgSessL),
      fgFindMatchPure d qE.pos1 qE.pos2 qE.pos3 qE.pos4? qE.ss fgL =
      fgFindMatchPure d qE.pos1 qE.pos2 qE.pos3 qE.pos4? qE.ss fgSessL
  | _, _, .nil => rfl
  | _, _, .sess hR => by
      dsimp only [fgFindMatchPure]
      split
      · rfl
      · exact gdhSimRel_parsedMiss_findMatch hqE hMiss hR
  | _, _, .ro (s := s') (e := e') hP' hC' hR => by
      dsimp only [fgFindMatchPure]
      have hF : fgEntryMatchesPure d qE.pos1 qE.pos2 qE.pos3 qE.pos4? qE.ss e' = false := by
        cases hM : fgEntryMatchesPure d qE.pos1 qE.pos2 qE.pos3 qE.pos4? qE.ss e'
        · rfl
        · have hEq : s = s' := isParsedRoEntry_eq_of_match isCanon d hqE hP' hM
          subst hEq; rw [hMiss] at hC'; cases hC'
      rw [hF]; exact gdhSimRel_parsedMiss_findMatch hqE hMiss hR

theorem gdhSimRel_sameShadow {cfg : GdhCfg} {isCanon : Bytes → Bool}
    {d : Bytes → Bytes → Bytes → Bool} {U_in V_in : Bytes} {S : Setup}
    {vs vs' : GdhVMState S} (hRel : GdhSimRel cfg isCanon d U_in V_in vs)
    (hUV : vs'.U = vs.U ∧ vs'.V = vs.V ∧ vs'.Up = vs.Up)
    (hAdv : vs'.advCands = vs.advCands ∧ vs'.stA.st1.sim.advRoLog = vs.stA.st1.sim.advRoLog)
    (hRo : vs'.roCache = vs.roCache ∧ vs'.stA.st1.sim.rawRoCache = vs.stA.st1.sim.rawRoCache)
    (hFg : vs'.stA.st1.sim.fgL = vs.stA.st1.sim.fgL ∧ vs'.fgSessL = vs.fgSessL) :
    GdhSimRel cfg isCanon d U_in V_in vs' where
  uvEq := ⟨hUV.1.trans hRel.uvEq.1, hUV.2.1.trans hRel.uvEq.2.1, hUV.2.2.trans hRel.uvEq.2.2⟩
  advCandsEq := by rw [hAdv.1, hAdv.2]; exact hRel.advCandsEq
  rawRoSync := fun k hk => by rw [hRo.1, hRo.2]; exact hRel.rawRoSync k hk
  fgPart := by rw [hRo.1, hFg.1, hFg.2]; exact hRel.fgPart
  fgDisj := by rw [hFg.1]; exact hRel.fgDisj
  roParsedComplete := fun s dk hP hF => by
    rw [hRo.1] at hF; rw [hFg.1]; exact hRel.roParsedComplete s dk hP hF

theorem gdhSimRel_pushAdvCands {cfg : GdhCfg} {isCanon : Bytes → Bool}
    {d : Bytes → Bytes → Bytes → Bool} {U_in V_in : Bytes} {S : Setup}
    {vs vs' : GdhVMState S} (hRel : GdhSimRel cfg isCanon d U_in V_in vs) {s : Bytes}
    (hUV : vs'.U = vs.U ∧ vs'.V = vs.V ∧ vs'.Up = vs.Up)
    (hAdv : vs'.advCands = extractDhForMode (effMode cfg.mode) s :: vs.advCands ∧
      vs'.stA.st1.sim.advRoLog = s :: vs.stA.st1.sim.advRoLog)
    (hRo : vs'.roCache = vs.roCache ∧ vs'.stA.st1.sim.rawRoCache = vs.stA.st1.sim.rawRoCache)
    (hFg : vs'.stA.st1.sim.fgL = vs.stA.st1.sim.fgL ∧ vs'.fgSessL = vs.fgSessL) :
    GdhSimRel cfg isCanon d U_in V_in vs' where
  uvEq := ⟨hUV.1.trans hRel.uvEq.1, hUV.2.1.trans hRel.uvEq.2.1, hUV.2.2.trans hRel.uvEq.2.2⟩
  advCandsEq := by rw [hAdv.1, hAdv.2, List.map_cons, hRel.advCandsEq]
  rawRoSync := fun k hk => by rw [hRo.1, hRo.2]; exact hRel.rawRoSync k hk
  fgPart := by rw [hRo.1, hFg.1, hFg.2]; exact hRel.fgPart
  fgDisj := by rw [hFg.1]; exact hRel.fgDisj
  roParsedComplete := fun s0 dk0 hP0 hF0 => by
    rw [hRo.1] at hF0; rw [hFg.1]; exact hRel.roParsedComplete s0 dk0 hP0 hF0

theorem gdhSimRel_insertSess {cfg : GdhCfg} {isCanon : Bytes → Bool}
    {d : Bytes → Bytes → Bytes → Bool} {U_in V_in : Bytes} {S : Setup}
    {vs vs' : GdhVMState S} (hRel : GdhSimRel cfg isCanon d U_in V_in vs)
    {e : FgPatchEntry}
    (hMiss : fgFindMatchPure d e.pos1 e.pos2 e.pos3 e.pos4? e.ss vs.stA.st1.sim.fgL = none)
    (hUV : vs'.U = vs.U ∧ vs'.V = vs.V ∧ vs'.Up = vs.Up)
    (hAdv : vs'.advCands = vs.advCands ∧ vs'.stA.st1.sim.advRoLog = vs.stA.st1.sim.advRoLog)
    (hRo : vs'.roCache = vs.roCache ∧ vs'.stA.st1.sim.rawRoCache = vs.stA.st1.sim.rawRoCache)
    (hFg : vs'.stA.st1.sim.fgL = e :: vs.stA.st1.sim.fgL ∧ vs'.fgSessL = e :: vs.fgSessL) :
    GdhSimRel cfg isCanon d U_in V_in vs' where
  uvEq := ⟨hUV.1.trans hRel.uvEq.1, hUV.2.1.trans hRel.uvEq.2.1, hUV.2.2.trans hRel.uvEq.2.2⟩
  advCandsEq := by rw [hAdv.1, hAdv.2]; exact hRel.advCandsEq
  rawRoSync := fun k hk => by rw [hRo.1, hRo.2]; exact hRel.rawRoSync k hk
  fgPart := by rw [hRo.1, hFg.1, hFg.2]; exact .sess hRel.fgPart
  fgDisj := by
    rw [hFg.1]; exact .cons (fgFindMatchPure_none_forall hMiss) hRel.fgDisj
  roParsedComplete := fun s dk hP hF => by
    rw [hRo.1] at hF
    rcases hRel.roParsedComplete s dk hP hF with ⟨e0, hIn, hPe, hDk⟩
    rw [hFg.1]; exact ⟨e0, List.mem_cons_of_mem e hIn, hPe, hDk⟩

theorem gdhSimRel_insertParsed {cfg : GdhCfg} {isCanon : Bytes → Bool}
    {d : Bytes → Bytes → Bytes → Bool} {U_in V_in : Bytes} {S : Setup}
    {vs vs' : GdhVMState S} (hRel : GdhSimRel cfg isCanon d U_in V_in vs)
    {s : Bytes} {e : FgPatchEntry} (hParsed : IsParsedRoEntry isCanon s e)
    (hMissRo : vs.roCache.find? (fun p => p.1 == s) = none)
    (hMissSess : fgFindMatchPure d e.pos1 e.pos2 e.pos3 e.pos4? e.ss vs.fgSessL = none)
    (hUV : vs'.U = vs.U ∧ vs'.V = vs.V ∧ vs'.Up = vs.Up)
    (hAdv : vs'.advCands = extractDhForMode (effMode cfg.mode) s :: vs.advCands ∧
      vs'.stA.st1.sim.advRoLog = s :: vs.stA.st1.sim.advRoLog)
    (hRo : vs'.roCache = (s, e.dk) :: vs.roCache ∧
      vs'.stA.st1.sim.rawRoCache = vs.stA.st1.sim.rawRoCache)
    (hFg : vs'.stA.st1.sim.fgL = e :: vs.stA.st1.sim.fgL ∧ vs'.fgSessL = vs.fgSessL) :
    GdhSimRel cfg isCanon d U_in V_in vs' where
  uvEq := ⟨hUV.1.trans hRel.uvEq.1, hUV.2.1.trans hRel.uvEq.2.1, hUV.2.2.trans hRel.uvEq.2.2⟩
  advCandsEq := by rw [hAdv.1, hAdv.2, List.map_cons, hRel.advCandsEq]
  rawRoSync := fun k hk => by
    rw [hRo.1, hRo.2]
    have hNe : (s == k) = false := by
      cases hEq : (s == k)
      · rfl
      · rw [beq_iff_eq] at hEq; subst hEq
        rcases hParsed with ⟨_, _, _, _, _, hP, _⟩
        rw [hk] at hP; cases hP
    simp only [List.find?_cons, hNe]; exact hRel.rawRoSync k hk
  fgPart := by
    rw [hRo.1, hFg.1, hFg.2]
    exact .ro hParsed (by simp) (hRel.fgPart.cons_roCache hMissRo)
  fgDisj := by
    rw [hFg.1]
    have hMissL : fgFindMatchPure d e.pos1 e.pos2 e.pos3 e.pos4? e.ss vs.stA.st1.sim.fgL = none := by
      rw [gdhSimRel_parsedMiss_findMatch hParsed hMissRo hRel.fgPart]; exact hMissSess
    exact .cons (fgFindMatchPure_none_forall hMissL) hRel.fgDisj
  roParsedComplete := fun s0 dk0 hP0 hF0 => by
    rw [hRo.1] at hF0
    by_cases hEq : s = s0
    · subst hEq; simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hF0
      rw [hFg.1]; exact ⟨e, List.mem_cons_self, hParsed, hF0.2⟩
    · have hBeq : (s == s0) = false := by
        cases h : (s == s0)
        · rfl
        · exact absurd (beq_iff_eq.mp h) hEq
      simp only [List.find?_cons, hBeq] at hF0
      rcases hRel.roParsedComplete s0 dk0 hP0 hF0 with ⟨e0, hIn, hPe, hDk⟩
      rw [hFg.1]; exact ⟨e0, List.mem_cons_of_mem e hIn, hPe, hDk⟩

theorem gdhSimRel_insertUnparsed {cfg : GdhCfg} {isCanon : Bytes → Bool}
    {d : Bytes → Bytes → Bytes → Bool} {U_in V_in : Bytes} {S : Setup}
    {vs vs' : GdhVMState S} (hRel : GdhSimRel cfg isCanon d U_in V_in vs)
    {s : Bytes} {dk : DRKey} (hUnp : parseRoSecrets s = none)
    (hMissRo : vs.roCache.find? (fun p => p.1 == s) = none)
    (hUV : vs'.U = vs.U ∧ vs'.V = vs.V ∧ vs'.Up = vs.Up)
    (hAdv : vs'.advCands = extractDhForMode (effMode cfg.mode) s :: vs.advCands ∧
      vs'.stA.st1.sim.advRoLog = s :: vs.stA.st1.sim.advRoLog)
    (hRo : vs'.roCache = (s, dk) :: vs.roCache ∧
      vs'.stA.st1.sim.rawRoCache = (s, dk) :: vs.stA.st1.sim.rawRoCache)
    (hFg : vs'.stA.st1.sim.fgL = vs.stA.st1.sim.fgL ∧ vs'.fgSessL = vs.fgSessL) :
    GdhSimRel cfg isCanon d U_in V_in vs' where
  uvEq := ⟨hUV.1.trans hRel.uvEq.1, hUV.2.1.trans hRel.uvEq.2.1, hUV.2.2.trans hRel.uvEq.2.2⟩
  advCandsEq := by rw [hAdv.1, hAdv.2, List.map_cons, hRel.advCandsEq]
  rawRoSync := fun k hk => by
    rw [hRo.1, hRo.2]; simp only [List.find?_cons]
    split
    · rfl
    · exact hRel.rawRoSync k hk
  fgPart := by rw [hRo.1, hFg.1, hFg.2]; exact hRel.fgPart.cons_roCache hMissRo
  fgDisj := by rw [hFg.1]; exact hRel.fgDisj
  roParsedComplete := fun s0 dk0 hP0 hF0 => by
    rw [hRo.1] at hF0
    have hBeq : (s == s0) = false := by
      cases h : (s == s0)
      · rfl
      · rw [beq_iff_eq] at h; subst h; rw [hUnp] at hP0; cases hP0
    simp only [List.find?_cons, hBeq] at hF0
    rw [hFg.1]; exact hRel.roParsedComplete s0 dk0 hP0 hF0

theorem gdhSimRel_empty (cfg : GdhCfg) (isCanon : Bytes → Bool)
    (d : Bytes → Bytes → Bytes → Bool) (S : Setup) (b : QueryBudget) (secb : Bool)
    (U_in V_in : Bytes) :
    GdhSimRel cfg isCanon d U_in V_in
      ({ stA := FgKeyInd1KeyActiveSimState.empty S b secb, roTree := .empty, roCache := [],
         fgSessL := [], advCands := [], U := if cfg.swapUV then V_in else U_in,
         V := if cfg.swapUV then U_in else V_in, Up := U_in } : GdhVMState S) where
  uvEq := ⟨rfl, rfl, rfl⟩
  advCandsEq := rfl
  rawRoSync := fun _ _ => rfl
  fgPart := .nil
  fgDisj := .nil
  roParsedComplete := fun _ _ _ h => by cases h

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhRoShadow
