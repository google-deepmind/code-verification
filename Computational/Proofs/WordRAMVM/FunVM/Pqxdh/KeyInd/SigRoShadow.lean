/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigPatchEval -- proof-setup: allow-public-import

/-!
# Shadow-AVL RO Theory & `fgSess` Scan Loop for `SigProg`

Proves `parseRoSecrets_inj`, `decodeRoTreeHit`, `sigShadowInv_insertParsed`,
`sigShadowInv_insertUnparsed`, `sigFgEntryMatchesSpec_parsed`,
`sigRoLookupShadow_eq_findM`, and `eval_roLoop`.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigRoShadow

public section

open _root_.SignalPqxdh (Bytes DRKey F_X25519 PrimQuery QueryBudget Setup SigQuery DdhQuery
  primSpec)
open _root_.SignalPqxdh.Security.FgGapDh (FgPatchEntry FgPoS extractDh1 extractDh2 extractDh3
  extractDh4 extractKemSsNoOPK extractKemSsOPK parseRoSecrets)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FCost FEnv FProg FStmt FVal OracleHandler)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (AvlTree)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (drKeyToFVal fvalToDrKey optToFVal seqList)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (DdhCostBounded
  HandlesSigDdhOracle)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg (idSigFgEntryMatches sigFProg)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEvalBase (EnvAgrees FgListRelAt
  IsParsedEntry SigShadowInv evalOk_block evalOk_call_regs evalOk_of_runBlock evalOk_peel_regs
  fgPatchEntryToFVal fgPoSToFVal fgSessEntryToFVal linLe_sound ls lv nat_add_const_le nat_le_ble
  roTreeValToFVal runPrefix_sound sigFProg_get_fgEntryMatches)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigListEval (fcost_add_bulk_eq
  fcost_add_heap_eq fcost_add_q_eq fcost_add_steps_eq)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigDdhMatchEval (ddhUnitBulk ddhUnitHeap
  ddhUnitStep evalOk_seq_k eval_sigFgEntryMatchesFn fgMatchBulkCap sigDdhEqOptSpec sigDdhEqSpec
  sigFgEntryMatchesSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigPatchEval (evalOk_whileTrue_k
  roTreeValToFVal_inj sigFgFindMatchSpec)

private theorem loop_step_add {a b X k0 k1 k2 k3 n : Nat}
    (ha : a ≤ X + k1) (hb : b ≤ n * (X + k2) + k3) (hk : Nat.ble (k0 + k1) k2 = true) :
    k0 + a + b ≤ (n + 1) * (X + k2) + k3 := by
  rw [Nat.succ_mul]
  exact Nat.le_trans (Nat.add_le_add (nat_add_const_le (Nat.le_refl k0) ha hk) hb)
    (linLe_sound [X + k2, n * (X + k2), k3] (lv 0 + (lv 1 + lv 2)) (lv 1 + lv 0 + lv 2) rfl)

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

/-! ## 1. `parseRoSecrets_inj`, `decodeRoTreeHit`, and `SigShadowInv` Preservation -/

private theorem list_eq_of_take_drop {α : Type} (k : Nat) {l1 l2 : List α}
    (hT : l1.take k = l2.take k) (hD : l1.drop k = l2.drop k) : l1 = l2 := by
  rw [← List.take_append_drop k l1, ← List.take_append_drop k l2, hT, hD]

private theorem drop_drop_eq {α : Type} (a b : Nat) (l : List α) :
    (l.drop a).drop b = l.drop (a + b) := by
  rw [List.drop_drop, Nat.add_comm]

theorem parseRoSecrets_inj {s1 s2 : Bytes}
    {t : Bytes × Bytes × Bytes × Option Bytes × Bytes}
    (h1 : parseRoSecrets s1 = some t) (h2 : parseRoSecrets s2 = some t) : s1 = s2 := by
  dsimp only [parseRoSecrets] at h1 h2
  split at h1; · cases h1
  split at h2; · cases h2
  rename_i hP1 hP2
  have hTake0 : s1.take 32 = s2.take 32 := by
    have hp1 : s1.take 32 = F_X25519 := by simpa [bne] using hP1
    have hp2 : s2.take 32 = F_X25519 := by simpa [bne] using hP2
    rw [hp1, hp2]
  split at h1
  · rename_i hL1
    have hL1' : s1.length = 160 := by simpa using hL1
    split at h2
    · rename_i hL2
      have hL2' : s2.length = 160 := by simpa using hL2
      have hEq := Option.some.inj (h1.trans h2.symm)
      rcases Prod.mk.inj hEq with ⟨hd1, hEq⟩
      rcases Prod.mk.inj hEq with ⟨hd2, hEq⟩
      rcases Prod.mk.inj hEq with ⟨hd3, hEq⟩
      rcases Prod.mk.inj hEq with ⟨_, hss⟩
      dsimp only [extractDh1, extractDh2, extractDh3, extractKemSsNoOPK] at hd1 hd2 hd3 hss
      have hDrop160 : s1.drop 160 = s2.drop 160 := by
        rw [List.drop_eq_nil_of_le (Nat.le_of_eq hL1'), List.drop_eq_nil_of_le (Nat.le_of_eq hL2')]
      have hDrop128 : s1.drop 128 = s2.drop 128 :=
        list_eq_of_take_drop 32 hss (by rw [drop_drop_eq, drop_drop_eq]; exact hDrop160)
      have hDrop96 : s1.drop 96 = s2.drop 96 :=
        list_eq_of_take_drop 32 hd3 (by rw [drop_drop_eq, drop_drop_eq]; exact hDrop128)
      have hDrop64 : s1.drop 64 = s2.drop 64 :=
        list_eq_of_take_drop 32 hd2 (by rw [drop_drop_eq, drop_drop_eq]; exact hDrop96)
      have hDrop32 : s1.drop 32 = s2.drop 32 :=
        list_eq_of_take_drop 32 hd1 (by rw [drop_drop_eq, drop_drop_eq]; exact hDrop64)
      exact list_eq_of_take_drop 32 hTake0 hDrop32
    · split at h2
      · have hEq := Option.some.inj (h1.trans h2.symm)
        rcases Prod.mk.inj hEq with ⟨_, hEq⟩; rcases Prod.mk.inj hEq with ⟨_, hEq⟩
        rcases Prod.mk.inj hEq with ⟨_, hEq⟩; rcases Prod.mk.inj hEq with ⟨hNone, _⟩
        cases hNone
      · cases h2
  · split at h1
    · rename_i hL1
      have hL1' : s1.length = 192 := by simpa using hL1
      split at h2
      · have hEq := Option.some.inj (h1.trans h2.symm)
        rcases Prod.mk.inj hEq with ⟨_, hEq⟩; rcases Prod.mk.inj hEq with ⟨_, hEq⟩
        rcases Prod.mk.inj hEq with ⟨_, hEq⟩; rcases Prod.mk.inj hEq with ⟨hSome, _⟩
        cases hSome
      · split at h2
        · rename_i hL2
          have hL2' : s2.length = 192 := by simpa using hL2
          have hEq := Option.some.inj (h1.trans h2.symm)
          rcases Prod.mk.inj hEq with ⟨hd1, hEq⟩
          rcases Prod.mk.inj hEq with ⟨hd2, hEq⟩
          rcases Prod.mk.inj hEq with ⟨hd3, hEq⟩
          rcases Prod.mk.inj hEq with ⟨hd4, hss⟩
          rw [Option.some.injEq] at hd4
          dsimp only [extractDh1, extractDh2, extractDh3, extractDh4, extractKemSsOPK] at hd1 hd2 hd3 hd4 hss
          have hDrop192 : s1.drop 192 = s2.drop 192 := by
            rw [List.drop_eq_nil_of_le (Nat.le_of_eq hL1'), List.drop_eq_nil_of_le (Nat.le_of_eq hL2')]
          have hDrop160 : s1.drop 160 = s2.drop 160 :=
            list_eq_of_take_drop 32 hss (by rw [drop_drop_eq, drop_drop_eq]; exact hDrop192)
          have hDrop128 : s1.drop 128 = s2.drop 128 :=
            list_eq_of_take_drop 32 hd4 (by rw [drop_drop_eq, drop_drop_eq]; exact hDrop160)
          have hDrop96 : s1.drop 96 = s2.drop 96 :=
            list_eq_of_take_drop 32 hd3 (by rw [drop_drop_eq, drop_drop_eq]; exact hDrop128)
          have hDrop64 : s1.drop 64 = s2.drop 64 :=
            list_eq_of_take_drop 32 hd2 (by rw [drop_drop_eq, drop_drop_eq]; exact hDrop96)
          have hDrop32 : s1.drop 32 = s2.drop 32 :=
            list_eq_of_take_drop 32 hd1 (by rw [drop_drop_eq, drop_drop_eq]; exact hDrop64)
          exact list_eq_of_take_drop 32 hTake0 hDrop32
        · cases h2
    · cases h1

/-- Decode a stored AVL shadow-tree value `roTreeValToFVal (ctr, dk)`. -/
@[expose] def decodeRoTreeVal : FVal → Option (Nat × DRKey)
  | .tuple [.nat ctr, v] => (fvalToDrKey v).map (ctr, ·)
  | _ => none

@[expose] def decodeRoTreeHit (ov : Option FVal) : Option (Nat × DRKey) :=
  ov.bind decodeRoTreeVal

theorem decodeRoTreeVal_roTreeValToFVal (p : Nat × DRKey) :
    decodeRoTreeVal (roTreeValToFVal p) = some p := by
  rcases p with ⟨ctr, ⟨rk, ck, pk⟩⟩; rfl

theorem decodeRoTreeHit_some_roTreeVal (p : Nat × DRKey) :
    decodeRoTreeHit (some (roTreeValToFVal p)) = some p :=
  decodeRoTreeVal_roTreeValToFVal p

theorem sigShadowInv_insertParsed {fgL : List FgPatchEntry} {rawRoCache : List (Bytes × DRKey)}
    {roTree : AvlTree} {fgSess : List (Nat × FgPatchEntry)} {fgCtr : Nat}
    (hSh : SigShadowInv fgL rawRoCache roTree fgSess fgCtr)
    {s : Bytes} {e : FgPatchEntry} (hP : IsParsedEntry s e) (hMiss : roTree.lookup s = none) :
    SigShadowInv (e :: fgL) rawRoCache
      (roTree.insert s (roTreeValToFVal (fgCtr, e.dk))) fgSess (fgCtr + 1) := by
  let t' := roTree.insert s (roTreeValToFVal (fgCtr, e.dk))
  have hWf' : t'.wf := AvlTree.insert_wf hSh.roTree_wf s _
  have hAt : t'.lookup s = some (roTreeValToFVal (fgCtr, e.dk)) :=
    AvlTree.lookup_insert_self hSh.roTree_wf s _
  have hSame : ∀ s', s' ≠ s → t'.lookup s' = roTree.lookup s' := fun s' hNe =>
    AvlTree.lookup_insert_ne hSh.roTree_wf _ hNe
  have hRelLift : FgListRelAt t' fgCtr fgL fgSess :=
    hSh.listRel.lift_insert_at hMiss hAt hSame (Nat.le_refl fgCtr)
  refine ⟨hWf', .consRo hP hAt (fun s' c' d' hNe hs' hLk' => ?_) hRelLift, ?_, ?_⟩
  · rw [hSame s' hNe] at hLk'
    rcases hSh.parsed_below s' _ hs' hLk' with ⟨c'', _, hEq, hLt⟩
    have hc : c' = c'' := congrArg Prod.fst (roTreeValToFVal_inj hEq)
    rw [hc]; exact Nat.ne_of_lt hLt
  · intro s' v hs' hLk'
    by_cases hEq : s' = s
    · subst hEq; rw [hAt, Option.some.injEq] at hLk'
      exact ⟨fgCtr, e.dk, hLk'.symm, Nat.lt_succ_self fgCtr⟩
    · rw [hSame s' hEq] at hLk'
      rcases hSh.parsed_below s' v hs' hLk' with ⟨c', d', hv, hLt⟩
      exact ⟨c', d', hv, Nat.lt_succ_of_lt hLt⟩
  · intro s' hUnp
    have hNe : s' ≠ s := fun hEq => by
      subst hEq; rcases hP with ⟨_, _, _, _, _, hPr, _⟩; rw [hUnp] at hPr; cases hPr
    rw [hSame s' hNe]; exact hSh.unparsed_ro s' hUnp

theorem sigShadowInv_insertUnparsed {fgL : List FgPatchEntry} {rawRoCache : List (Bytes × DRKey)}
    {roTree : AvlTree} {fgSess : List (Nat × FgPatchEntry)} {fgCtr : Nat}
    (hSh : SigShadowInv fgL rawRoCache roTree fgSess fgCtr)
    {s : Bytes} (hUnp : parseRoSecrets s = none) (dk : DRKey) :
    SigShadowInv fgL ((s, dk) :: rawRoCache)
      (roTree.insert s (roTreeValToFVal (0, dk))) fgSess fgCtr := by
  let t' := roTree.insert s (roTreeValToFVal (0, dk))
  have hWf' : t'.wf := AvlTree.insert_wf hSh.roTree_wf s _
  have hAt : t'.lookup s = some (roTreeValToFVal (0, dk)) :=
    AvlTree.lookup_insert_self hSh.roTree_wf s _
  have hSame : ∀ s', s' ≠ s → t'.lookup s' = roTree.lookup s' := fun s' hNe =>
    AvlTree.lookup_insert_ne hSh.roTree_wf _ hNe
  refine ⟨hWf', hSh.listRel.lift_insert_unparsed hUnp hSame, ?_, ?_⟩
  · intro s' v hs' hLk'
    have hNe : s' ≠ s := fun hEq => by subst hEq; rw [hUnp] at hs'; cases hs'
    rw [hSame s' hNe] at hLk'; exact hSh.parsed_below s' v hs' hLk'
  · intro s' hUnp'
    by_cases hEq : s' = s
    · subst hEq; dsimp only [t'] at hAt; simp [hAt]
    · rw [hSame s' hEq]
      have hBeq : (s == s') = false := by
        cases h : (s == s')
        · rfl
        · exact False.elim (hEq (beq_iff_eq.mp h).symm)
      simp only [List.find?_cons, hBeq]
      exact hSh.unparsed_ro s' hUnp'

/-! ## 2. Shadow Lookup Equivalence (`sigRoLookupShadow_eq_findM`) -/

section WithSigDdh

variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
  {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
  {oracleSem : OracleHandler W}
  {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
  {qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost}
  {qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost}
  {cS cB cH : Nat}

/-- Shadow-AVL accelerated lookup over `fgSess` (newest-first, strictly decreasing timestamps). -/
@[expose] def sigRoLookupShadowSpec
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool)
    (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (ss : Bytes)
    (hit? : Option (Nat × DRKey)) :
    List (Nat × FgPatchEntry) → OracleComp (unifSpec + W) (Option DRKey)
  | [] => pure (hit?.map Prod.snd)
  | (ts, e) :: rest =>
      match hit? with
      | some (hitTs, hitDk) =>
          if ts < hitTs then
            pure (some hitDk)
          else do
            let m ← sigFgEntryMatchesSpec emitDdh pos1 pos2 pos3 pos4? ss e
            if m then pure (some e.dk)
            else sigRoLookupShadowSpec emitDdh pos1 pos2 pos3 pos4? ss (some (hitTs, hitDk)) rest
      | none => do
          let m ← sigFgEntryMatchesSpec emitDdh pos1 pos2 pos3 pos4? ss e
          if m then pure (some e.dk)
          else sigRoLookupShadowSpec emitDdh pos1 pos2 pos3 pos4? ss none rest

theorem sigFgEntryMatchesSpec_parsed
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool)
    {s s' : Bytes} {pos1 pos2 pos3 : FgPoS} {pos4? : Option FgPoS} {ss : Bytes} {dk0 : DRKey}
    {e : FgPatchEntry}
    (hP : IsParsedEntry s ⟨pos1, pos2, pos3, pos4?, ss, dk0⟩) (hP' : IsParsedEntry s' e) :
    sigFgEntryMatchesSpec emitDdh pos1 pos2 pos3 pos4? ss e = pure (decide (s = s')) := by
  rcases hP with ⟨d1, d2, d3, d4?, ss0, hPr, ⟨c1, hp1⟩, ⟨c2, hp2⟩, ⟨c3, hp3⟩, hp4, hss0⟩
  rcases hP' with ⟨d1', d2', d3', d4'?, ss', hPr', ⟨c1', he1⟩, ⟨c2', he2⟩, ⟨c3', he3⟩, he4, hss'⟩
  dsimp only at hp1 hp2 hp3 hp4 hss0
  subst hp1 hp2 hp3 hss0
  rw [sigFgEntryMatchesSpec, he1, he2, he3, hss']
  have hOpt4 : ∃ b4 : Bool, sigDdhEqOptSpec emitDdh pos4? e.pos4? = pure b4 ∧
      (b4 = true ↔ d4? = d4'?) := by
    cases d4? with
    | none =>
      cases pos4? with
      | some _ => cases hp4
      | none =>
        cases d4'? with
        | none =>
          cases hE4 : e.pos4? with
          | none => exact ⟨true, rfl, by simp⟩
          | some _ => rw [hE4] at he4; cases he4
        | some d4' =>
          cases hE4 : e.pos4? with
          | none => rw [hE4] at he4; cases he4
          | some _ => exact ⟨false, rfl, by simp⟩
    | some d4 =>
      cases pos4? with
      | none => cases hp4
      | some p4 =>
        cases p4 with
        | pair _ _ _ _ => cases hp4
        | secret z4 c4 =>
          dsimp only at hp4; subst hp4
          cases d4'? with
          | none =>
            cases hE4 : e.pos4? with
            | none => exact ⟨false, rfl, by simp⟩
            | some _ => rw [hE4] at he4; cases he4
          | some d4' =>
            cases hE4 : e.pos4? with
            | none => rw [hE4] at he4; cases he4
            | some e4 =>
              cases e4 with
              | pair _ _ _ _ => rw [hE4] at he4; cases he4
              | secret z4' c4' =>
                rw [hE4] at he4; dsimp only at he4; subst he4
                exact ⟨z4 == z4', rfl, by simp⟩
  rcases hOpt4 with ⟨b4, hOpt4Eq, hOpt4Iff⟩
  have hCond : (ss == ss' && d1 == d1' && d2 == d2' && d3 == d3' && b4) = decide (s = s') := by
    cases hEq : decide (s = s') with
    | true =>
        have hS : s = s' := decide_eq_true_eq.mp hEq
        subst hS
        have hEqT := Option.some.inj (hPr.symm.trans hPr')
        rcases Prod.mk.inj hEqT with ⟨hd1, hEqT⟩
        rcases Prod.mk.inj hEqT with ⟨hd2, hEqT⟩
        rcases Prod.mk.inj hEqT with ⟨hd3, hEqT⟩
        rcases Prod.mk.inj hEqT with ⟨hd4, hssEq⟩
        have hb4 : b4 = true := hOpt4Iff.mpr hd4
        simp [hd1, hd2, hd3, hssEq, hb4]
    | false =>
        have hNe : s ≠ s' := decide_eq_false_iff_not.mp hEq
        cases hAll : (ss == ss' && d1 == d1' && d2 == d2' && d3 == d3' && b4) with
        | false => rfl
        | true =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hAll
            rcases hAll with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hb4⟩
            have hd4Eq : d4? = d4'? := hOpt4Iff.mp hb4
            subst hd4Eq
            exact False.elim (hNe (parseRoSecrets_inj hPr hPr'))
  cases hSs : (ss == ss') with
  | false =>
      have hBne : (ss != ss') = true := by simp [bne, hSs]
      have hDecF : decide (s = s') = false := by rw [← hCond, hSs]; rfl
      simp [hBne, hDecF]
  | true =>
      have hBne : (ss != ss') = false := by simp [bne, hSs]
      have hDecEq : (d1 == d1' && d2 == d2' && d3 == d3' && b4) = decide (s = s') := by
        rw [← hCond, hSs, Bool.true_and]
      simp [hBne, sigDdhEqSpec, hOpt4Eq, hDecEq]

theorem sigRoLookupShadow_eq_findM
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool)
    {roTree : AvlTree} {ctr : Nat} {fgL : List FgPatchEntry} {fgSess : List (Nat × FgPatchEntry)}
    (hRel : FgListRelAt roTree ctr fgL fgSess)
    {s : Bytes} {pos1 pos2 pos3 : FgPoS} {pos4? : Option FgPoS} {ss : Bytes} {dk0 : DRKey}
    (hP : IsParsedEntry s ⟨pos1, pos2, pos3, pos4?, ss, dk0⟩)
    {hit? : Option (Nat × DRKey)}
    (hHit : match hit? with
      | none => roTree.lookup s = none
      | some p => roTree.lookup s = some (roTreeValToFVal p))
    (hLt : ∀ hitTs hitDk, hit? = some (hitTs, hitDk) → hitTs < ctr) :
    sigRoLookupShadowSpec emitDdh pos1 pos2 pos3 pos4? ss hit? fgSess =
      sigFgFindMatchSpec emitDdh pos1 pos2 pos3 pos4? ss fgL := by
  have hsSome : (parseRoSecrets s).isSome = true := by
    rcases hP with ⟨_, _, _, _, _, hPr, _⟩; simp [hPr]
  revert hit?
  induction hRel with
  | nil =>
      intro hit? _ hLt
      cases hit? with
      | none => rfl
      | some p => exact False.elim (Nat.not_lt_zero p.1 (hLt p.1 p.2 rfl))
  | @consSess c e l sess hNe _ ih =>
      intro hit? hHit hLt
      cases hit? with
      | none =>
          dsimp only [sigRoLookupShadowSpec, sigFgFindMatchSpec]
          congr 1; funext m; cases m <;> [exact ih hHit (fun _ _ h => nomatch h); rfl]
      | some p =>
          rcases p with ⟨hitTs, hitDk⟩
          have hLe : hitTs ≤ c := Nat.le_of_lt_succ (hLt hitTs hitDk rfl)
          have hNeC : hitTs ≠ c := hNe s hitTs hitDk hsSome hHit
          have hLtC : hitTs < c := Nat.lt_of_le_of_ne hLe hNeC
          have hNotLt : ¬ (c < hitTs) := Nat.not_lt.mpr (Nat.le_of_lt hLtC)
          dsimp only [sigRoLookupShadowSpec, sigFgFindMatchSpec]
          rw [ite_eq_right (fun h => False.elim (hNotLt h))]
          congr 1; funext m
          cases m
          · exact ih hHit (fun _ _ h => by cases h; exact hLtC)
          · rfl
  | @consRo c s' e l sess hP' hLk' hOth hRel' ih =>
      intro hit? hHit hLt
      by_cases hEq : s = s'
      · subst hEq
        have hHitEq : hit? = some (c, e.dk) := by
          cases hit? with
          | none => rw [hHit] at hLk'; cases hLk'
          | some p =>
              rw [hHit, Option.some.injEq] at hLk'
              rw [roTreeValToFVal_inj hLk']
        subst hHitEq
        have hM : sigFgEntryMatchesSpec emitDdh pos1 pos2 pos3 pos4? ss e = pure true := by
          simpa using sigFgEntryMatchesSpec_parsed emitDdh hP hP'
        rw [sigFgFindMatchSpec, hM, pure_bind]; simp only [↓reduceIte]
        cases sess with
        | nil => rfl
        | cons hd tl =>
            rcases hd with ⟨ts0, e0⟩
            have hTsLt : ts0 < c := hRel'.fgSess_ts_lt (ts0, e0) List.mem_cons_self
            dsimp only [sigRoLookupShadowSpec]
            simp only [hTsLt, ↓reduceIte]
      · have hM : sigFgEntryMatchesSpec emitDdh pos1 pos2 pos3 pos4? ss e = pure false := by
          simpa [hEq] using sigFgEntryMatchesSpec_parsed emitDdh hP hP'
        rw [sigFgFindMatchSpec, hM, pure_bind]; simp only [Bool.false_eq_true, ↓reduceIte]
        refine ih hHit fun hitTs hitDk hSome => ?_
        have hLe : hitTs ≤ c := Nat.le_of_lt_succ (hLt hitTs hitDk hSome)
        rw [hSome] at hHit
        have hNeC : hitTs ≠ c := hOth s hitTs hitDk hEq hsSome hHit
        exact Nat.lt_of_le_of_ne hLe hNeC

/-! ## 3. `fgSess` Shadow-Scan Loop Evaluation (`eval_roLoop`) -/

/-- Pure loop spec of the `fgSess` scan before the post-loop `hit?` fallback. -/
@[expose] def sigRoLoopSpec
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool)
    (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (ss : Bytes)
    (hit? : Option (Nat × DRKey)) :
    List (Nat × FgPatchEntry) → OracleComp (unifSpec + W) (Option DRKey)
  | [] => pure none
  | (ts, e) :: rest =>
      match hit? with
      | some (hitTs, hitDk) =>
          if ts < hitTs then
            pure (some hitDk)
          else do
            let m ← sigFgEntryMatchesSpec emitDdh pos1 pos2 pos3 pos4? ss e
            if m then pure (some e.dk)
            else sigRoLoopSpec emitDdh pos1 pos2 pos3 pos4? ss (some (hitTs, hitDk)) rest
      | none => do
          let m ← sigFgEntryMatchesSpec emitDdh pos1 pos2 pos3 pos4? ss e
          if m then pure (some e.dk)
          else sigRoLoopSpec emitDdh pos1 pos2 pos3 pos4? ss none rest

theorem sigRoLoopSpec_fallback
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool)
    (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (ss : Bytes)
    (hit? : Option (Nat × DRKey)) :
    ∀ (rem : List (Nat × FgPatchEntry)),
      (sigRoLoopSpec emitDdh pos1 pos2 pos3 pos4? ss hit? rem >>= fun r =>
        pure (match r with | some dk => some dk | none => hit?.map Prod.snd)) =
      sigRoLookupShadowSpec emitDdh pos1 pos2 pos3 pos4? ss hit? rem
  | [] => by simp [sigRoLoopSpec, sigRoLookupShadowSpec]
  | (ts, e) :: rest => by
      cases hit? with
      | none =>
          simp only [sigRoLoopSpec, sigRoLookupShadowSpec, bind_assoc]
          congr 1; funext m; cases m <;> [exact sigRoLoopSpec_fallback ..; simp]
      | some p =>
          rcases p with ⟨hitTs, hitDk⟩
          dsimp only [sigRoLoopSpec, sigRoLookupShadowSpec]
          split
          · simp
          · simp only [bind_assoc]
            congr 1; funext m; cases m <;> [exact sigRoLoopSpec_fallback ..; simp]

@[expose] def roLoopBody : FStmt :=
  seqList [
    .head 7 21, .tail 21 21, .getField 8 7 0, .getField 9 7 1,
    .constBool 25 false,
    .ifTrue 17 (.natOp 25 .lt 8 19) .skip,
    .ifTrue 25
      (seqList [.mov 23 20, .constBool 22 true, .constBool 24 false])
      (seqList [
        .call 25 idSigFgEntryMatches [10, 11, 12, 13, 14, 9],
        .ifTrue 25 (seqList [.getField 23 9 5, .constBool 22 true, .constBool 24 false])
          (seqList [.isNil 24 21, .boolNot 24 24]) ]) ]

@[expose] def roLoopStmt : FStmt := .whileTrue 24 roLoopBody

structure RoLoopPost (vsF : FVal) (secrets : Bytes) (roTree : AvlTree)
    (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (ss : Bytes)
    (hit? : Option (Nat × DRKey)) (rem : List (Nat × FgPatchEntry))
    (cS cB cH : Nat) (res : Option DRKey) (e : FEnv) (c : FCost) : Prop where
  v0 : e 0 = vsF
  v1 : e 1 = .bytes secrets
  v10 : e 10 = fgPoSToFVal pos1
  v11 : e 11 = fgPoSToFVal pos2
  v12 : e 12 = fgPoSToFVal pos3
  v13 : e 13 = optToFVal fgPoSToFVal pos4?
  v14 : e 14 = .bytes ss
  v15 : e 15 = roTree.toFVal
  v17 : e 17 = .bool hit?.isSome
  v20 : ∀ ts dk, hit? = some (ts, dk) → e 20 = drKeyToFVal dk
  v22 : e 22 = .bool res.isSome
  v23 : ∀ dk, res = some dk → e 23 = drKeyToFVal dk
  mem : ∀ dk, res = some dk → (∃ ts, hit? = some (ts, dk)) ∨ (∃ p ∈ rem, p.2.dk = dk)
  hq : c.q ≤ 4 * rem.length
  hs : c.steps ≤ rem.length * (4 * ddhUnitStep cS + 78) + 4
  hbk : c.bulk ≤ rem.length * (4 * ddhUnitBulk cB + fgMatchBulkCap pos1 pos2 pos3 pos4? ss)
  hh : c.heap ≤ rem.length * (4 * ddhUnitHeap cH + 44) + 2

private def hitLtBool (ts : Nat) : Option (Nat × DRKey) → Bool
  | some (hitTs, _) => decide (ts < hitTs)
  | none => false

theorem eval_roLoop
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hDdh : DdhCostBounded qCostDdh cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget)
    (vsF : FVal) (secrets : Bytes) (roTree : AvlTree)
    (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (ss : Bytes)
    (hit? : Option (Nat × DRKey)) :
    ∀ (rem : List (Nat × FgPatchEntry)) (fuel : Nat), rem.length + 3 ≤ fuel →
    ∀ (env : FEnv),
      env 0 = vsF → env 1 = .bytes secrets →
      env 10 = fgPoSToFVal pos1 → env 11 = fgPoSToFVal pos2 → env 12 = fgPoSToFVal pos3 →
      env 13 = optToFVal fgPoSToFVal pos4? → env 14 = .bytes ss → env 15 = roTree.toFVal →
      env 17 = .bool hit?.isSome →
      (∀ ts dk, hit? = some (ts, dk) → env 19 = .nat ts ∧ env 20 = drKeyToFVal dk) →
      env 21 = .list (rem.map fgSessEntryToFVal) →
      env 22 = .bool false → env 24 = .bool (!rem.isEmpty) →
      EvalOk oracleSem (sigFProg tO S b) fuel roLoopStmt env
        (sigRoLoopSpec emitDdh pos1 pos2 pos3 pos4? ss hit? rem)
        (RoLoopPost vsF secrets roTree pos1 pos2 pos3 pos4? ss hit? rem cS cB cH) := by
  intro rem
  induction rem with
  | nil =>
      intro fuel _ env h0 h1 h10 h11 h12 h13 h14 h15 h17 h1920 _ h22 h24
      exact EvalOk.whileTrue_false h24
        ⟨h0, h1, h10, h11, h12, h13, h14, h15, h17, (fun ts dk h => (h1920 ts dk h).2),
          h22, (fun _ h => nomatch h), (fun _ h => nomatch h),
          Nat.zero_le _, Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 4 _),
          Nat.zero_le _, Nat.le_add_left 0 _⟩
  | cons hd rest ih =>
      rcases hd with ⟨ts, ent⟩
      intro fuel hFuel env h0 h1 h10 h11 h12 h13 h14 h15 h17 h1920 h21 h22 h24
      obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hFuel)
      have hRestFuel : rest.length + 3 ≤ f := by
        rw [List.length_cons, Nat.add_right_comm] at hFuel; exact Nat.le_of_succ_le_succ hFuel
      have hBodyFuel : 3 ≤ f := Nat.le_trans (Nat.le_add_left 3 rest.length) hRestFuel
      dsimp only [roLoopStmt, sigRoLoopSpec]
      have hPre : ∃ e1 c1, ShcrEvalBase.evalPurePrefix 6 roLoopBody env {} =
          some (.ifTrue 25 (seqList [.mov 23 20, .constBool 22 true, .constBool 24 false])
            (seqList [.call 25 idSigFgEntryMatches [10, 11, 12, 13, 14, 9],
              .ifTrue 25 (seqList [.getField 23 9 5, .constBool 22 true, .constBool 24 false])
                (seqList [.isNil 24 21, .boolNot 24 24])]), e1, c1) ∧
          (∀ r, r ∈ [0, 1, 10, 11, 12, 13, 14, 15, 20, 22] → e1 r = env r) ∧
          e1 17 = .bool hit?.isSome ∧
          (∀ ts' dk', hit? = some (ts', dk') → e1 19 = .nat ts') ∧
          e1 9 = fgPatchEntryToFVal ent ∧ e1 21 = .list (rest.map fgSessEntryToFVal) ∧
          e1 25 = .bool (hitLtBool ts hit?) ∧
          c1.q = 0 ∧ c1.bulk = 0 ∧ c1.steps ≤ 7 ∧ c1.heap ≤ 4 := by
        cases hit? with
        | none =>
            have hA0 : EnvAgrees env [(17, .bool false), (21, .list (fgSessEntryToFVal (ts, ent) :: rest.map fgSessEntryToFVal))] :=
              .cons h17 (.cons h21 .nil)
            rcases runPrefix_sound (n := 6) (s := roLoopBody) hA0 rfl with ⟨e1, hP, hA1, hPr⟩
            exact ⟨e1, _, hP, fun r hr => hPr r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl),
              hA1.get 17 rfl, (fun _ _ h => nomatch h),
              hA1.get 9 rfl, hA1.get 21 rfl, hA1.get 25 rfl, rfl, rfl, nat_le_ble rfl, nat_le_ble rfl⟩
        | some p =>
            rcases p with ⟨hitTs, hitDk⟩; rcases h1920 hitTs hitDk rfl with ⟨h19, _⟩
            have hA0 : EnvAgrees env [(17, .bool true), (19, .nat hitTs), (21, .list (fgSessEntryToFVal (ts, ent) :: rest.map fgSessEntryToFVal))] :=
              .cons h17 (.cons h19 (.cons h21 .nil))
            rcases runPrefix_sound (n := 6) (s := roLoopBody) hA0 rfl with ⟨e1, hP, hA1, hPr⟩
            exact ⟨e1, _, hP, fun r hr => hPr r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl),
              hA1.get 17 rfl, (fun _ _ h => by cases h; exact hA1.get 19 rfl),
              hA1.get 9 rfl, hA1.get 21 rfl, hA1.get 25 rfl, rfl, rfl, nat_le_ble rfl, nat_le_ble rfl⟩
      rcases hPre with ⟨e1, c1, hPre, hPres1, he17, he19, he9, he21, he25, hc1q, hc1bk, hc1s, hc1h⟩
      have he0 : e1 0 = vsF := (hPres1 0 (by decide)).trans h0
      have he1 : e1 1 = .bytes secrets := (hPres1 1 (by decide)).trans h1
      have he10 : e1 10 = fgPoSToFVal pos1 := (hPres1 10 (by decide)).trans h10
      have he11 : e1 11 = fgPoSToFVal pos2 := (hPres1 11 (by decide)).trans h11
      have he12 : e1 12 = fgPoSToFVal pos3 := (hPres1 12 (by decide)).trans h12
      have he13 : e1 13 = optToFVal fgPoSToFVal pos4? := (hPres1 13 (by decide)).trans h13
      have he14 : e1 14 = .bytes ss := (hPres1 14 (by decide)).trans h14
      have he15 : e1 15 = roTree.toFVal := (hPres1 15 (by decide)).trans h15
      have he1920 : ∀ ts' dk', hit? = some (ts', dk') → e1 19 = .nat ts' ∧ e1 20 = drKeyToFVal dk' :=
        fun ts' dk' h => ⟨he19 ts' dk' h, (hPres1 20 (by decide)).trans (h1920 ts' dk' h).2⟩
      have he22 : e1 22 = .bool false := (hPres1 22 (by decide)).trans h22
      have hStepMatch : ∀ (hFalse : e1 25 = .bool false),
          EvalOk oracleSem (sigFProg tO S b) (f + 1) (.whileTrue 24 roLoopBody) env
            (sigFgEntryMatchesSpec emitDdh pos1 pos2 pos3 pos4? ss ent >>= fun m =>
              if m then pure (some ent.dk)
              else sigRoLoopSpec emitDdh pos1 pos2 pos3 pos4? ss hit? rest)
            (RoLoopPost vsF secrets roTree pos1 pos2 pos3 pos4? ss hit? ((ts, ent) :: rest) cS cB cH) := by
        intro hFalse
        have hBody : EvalOk oracleSem (sigFProg tO S b) f roLoopBody env
            (sigFgEntryMatchesSpec emitDdh pos1 pos2 pos3 pos4? ss ent)
            (fun m e3 c3 =>
              e3 0 = vsF ∧ e3 1 = .bytes secrets ∧ e3 10 = fgPoSToFVal pos1 ∧
              e3 11 = fgPoSToFVal pos2 ∧ e3 12 = fgPoSToFVal pos3 ∧
              e3 13 = optToFVal fgPoSToFVal pos4? ∧ e3 14 = .bytes ss ∧ e3 15 = roTree.toFVal ∧
              e3 17 = .bool hit?.isSome ∧
              (∀ ts' dk', hit? = some (ts', dk') → e3 19 = .nat ts' ∧ e3 20 = drKeyToFVal dk') ∧
              e3 21 = .list (rest.map fgSessEntryToFVal) ∧ e3 22 = .bool m ∧
              (m = true → e3 23 = drKeyToFVal ent.dk) ∧
              e3 24 = .bool (if m then false else !rest.isEmpty) ∧
              c3.q ≤ 4 ∧ c3.steps ≤ 4 * ddhUnitStep cS + 72 ∧
              c3.bulk ≤ 4 * ddhUnitBulk cB + fgMatchBulkCap pos1 pos2 pos3 pos4? ss ∧
              c3.heap ≤ 4 * ddhUnitHeap cH + 38) := by
          refine EvalOk.peel_prefix hPre (EvalOk.ifTrue_false hFalse ?_)
          obtain ⟨f', rfl⟩ := Nat.exists_eq_add_of_le' hBodyFuel
          dsimp only [seqList]
          have hA1 : EnvAgrees e1 [(9, fgPatchEntryToFVal ent), (10, fgPoSToFVal pos1),
              (11, fgPoSToFVal pos2), (12, fgPoSToFVal pos3), (13, optToFVal fgPoSToFVal pos4?),
              (14, .bytes ss), (21, .list (rest.map fgSessEntryToFVal)), (22, .bool false)] :=
            .cons he9 (.cons he10 (.cons he11 (.cons he12 (.cons he13 (.cons he14 (.cons he21 (.cons he22 .nil)))))))
          have hCall : EvalOk oracleSem (sigFProg tO S b) (f' + 3)
              (.call 25 idSigFgEntryMatches [10, 11, 12, 13, 14, 9]) e1
              (sigFgEntryMatchesSpec emitDdh pos1 pos2 pos3 pos4? ss ent)
              (fun m e2 c2 => e2 = Function.update e1 25 (.bool m) ∧ c2.q ≤ 4 ∧
                c2.steps ≤ 4 * ddhUnitStep cS + 56 ∧
                c2.bulk ≤ 4 * ddhUnitBulk cB + fgMatchBulkCap pos1 pos2 pos3 pos4? ss ∧
                c2.heap ≤ 4 * ddhUnitHeap cH + 24) :=
            evalOk_call_regs (sigFProg_get_fgEntryMatches tO S b) rfl hA1 rfl
              ((eval_sigFgEntryMatchesFn hO hDdh tO S b pos1 pos2 pos3 pos4? ss ent
                (fuel := f' + 2) (Nat.le_add_left 2 f')).conseq rfl fun m e0' c0' ⟨hRet, hq, hs, hbk, hh⟩ => by
                simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
                  Nat.zero_add, List.length_cons, List.length_nil]
                exact ⟨by rw [hRet], hq, nat_add_const_le (Nat.le_refl 8) hs rfl, hbk, hh⟩)
          refine (evalOk_seq_k (comp2 := pure) hCall fun m e2 c2 ⟨he2Eq, hq2, hs2, hbk2, hh2⟩ => ?_).conseq
            (bind_pure _) (fun _ _ _ h => h)
          subst he2Eq
          cases m with
          | true =>
              refine evalOk_of_runBlock (hA1.update 25 (.bool true)) rfl rfl fun e3 hA3 hP3 =>
                ⟨(hP3 0 rfl).trans (by rw [Function.update_of_ne (by decide)]; exact he0),
                 (hP3 1 rfl).trans (by rw [Function.update_of_ne (by decide)]; exact he1),
                 hA3.get 10 rfl, hA3.get 11 rfl, hA3.get 12 rfl, hA3.get 13 rfl, hA3.get 14 rfl,
                 (hP3 15 rfl).trans (by rw [Function.update_of_ne (by decide)]; exact he15),
                 (hP3 17 rfl).trans (by rw [Function.update_of_ne (by decide)]; exact he17),
                 (fun ts' dk' h => ⟨(hP3 19 rfl).trans (by rw [Function.update_of_ne (by decide)]; exact (he1920 ts' dk' h).1),
                   (hP3 20 rfl).trans (by rw [Function.update_of_ne (by decide)]; exact (he1920 ts' dk' h).2)⟩),
                 hA3.get 21 rfl, hA3.get 22 rfl, (fun _ => hA3.get 23 rfl), hA3.get 24 rfl,
                 by simp only [fcost_add_q_eq, hc1q, Nat.zero_add, Nat.add_zero]; exact hq2,
                 by simp only [fcost_add_steps_eq]
                    exact Nat.le_trans (Nat.add_le_add hc1s (Nat.add_le_add_left (Nat.add_le_add_right hs2 4) 1))
                      (linLe_sound [ddhUnitStep cS] (7 + (1 + (ls 4 0 + 56 + 4))) (ls 4 0 + 72) rfl),
                 by simp only [fcost_add_bulk_eq, hc1bk, Nat.zero_add, Nat.add_zero]; exact hbk2,
                 by simp only [fcost_add_heap_eq, Nat.zero_add]
                    exact Nat.le_trans (Nat.add_le_add hc1h (Nat.add_le_add_right hh2 4))
                      (linLe_sound [ddhUnitHeap cH] (4 + (ls 4 0 + 24 + 4)) (ls 4 0 + 38) rfl)⟩
          | false =>
              refine evalOk_of_runBlock (hA1.update 25 (.bool false)) rfl rfl fun e3 hA3 hP3 =>
                ⟨(hP3 0 rfl).trans (by rw [Function.update_of_ne (by decide)]; exact he0),
                 (hP3 1 rfl).trans (by rw [Function.update_of_ne (by decide)]; exact he1),
                 hA3.get 10 rfl, hA3.get 11 rfl, hA3.get 12 rfl, hA3.get 13 rfl, hA3.get 14 rfl,
                 (hP3 15 rfl).trans (by rw [Function.update_of_ne (by decide)]; exact he15),
                 (hP3 17 rfl).trans (by rw [Function.update_of_ne (by decide)]; exact he17),
                 (fun ts' dk' h => ⟨(hP3 19 rfl).trans (by rw [Function.update_of_ne (by decide)]; exact (he1920 ts' dk' h).1),
                   (hP3 20 rfl).trans (by rw [Function.update_of_ne (by decide)]; exact (he1920 ts' dk' h).2)⟩),
                 hA3.get 21 rfl, hA3.get 22 rfl, (fun h => nomatch h),
                 by rw [hA3.get 24 rfl, List.isEmpty_map]; rfl,
                 by simp only [fcost_add_q_eq, hc1q, Nat.zero_add, Nat.add_zero]; exact hq2,
                 by simp only [fcost_add_steps_eq]
                    exact Nat.le_trans (Nat.add_le_add hc1s (Nat.add_le_add_left (Nat.add_le_add_right hs2 3) 1))
                      (linLe_sound [ddhUnitStep cS] (7 + (1 + (ls 4 0 + 56 + 3))) (ls 4 0 + 72) rfl),
                 by simp only [fcost_add_bulk_eq, hc1bk, Nat.zero_add, Nat.add_zero]; exact hbk2,
                 by simp only [fcost_add_heap_eq, Nat.zero_add]
                    exact Nat.le_trans (Nat.add_le_add hc1h (Nat.add_le_add_right hh2 4))
                      (linLe_sound [ddhUnitHeap cH] (4 + (ls 4 0 + 24 + 4)) (ls 4 0 + 38) rfl)⟩
        refine evalOk_whileTrue_k (by simpa using h24) hBody ?_
        intro m e3 c3 ⟨k0, k1, k10, k11, k12, k13, k14, k15, k17, k1920, k21, k22, k23, k24,
          hq3, hs3, hbk3, hh3⟩
        cases m with
        | true =>
            simp only [↓reduceIte]
            refine EvalOk.whileTrue_false k24
              ⟨k0, k1, k10, k11, k12, k13, k14, k15, k17, (fun ts' dk' h => (k1920 ts' dk' h).2),
                k22, (fun dk h => by cases h; exact k23 rfl),
                (fun dk h => by cases h; exact Or.inr ⟨(ts, ent), List.mem_cons_self, rfl⟩),
                by simp only [fcost_add_q_eq, Nat.zero_add, Nat.add_zero]; rw [List.length_cons, Nat.mul_succ]; exact Nat.le_trans hq3 (Nat.le_add_left 4 _),
                by simp only [fcost_add_steps_eq]; rw [List.length_cons, Nat.succ_mul rest.length]
                   exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hs3 1) 1)
                     (linLe_sound [4 * ddhUnitStep cS, rest.length * (4 * ddhUnitStep cS + 78)] (1 + (lv 0 + 72) + 1) (lv 1 + (lv 0 + 78) + 4) rfl),
                by simp only [fcost_add_bulk_eq, Nat.zero_add, Nat.add_zero]; rw [List.length_cons, Nat.succ_mul rest.length]; exact Nat.le_trans hbk3 (Nat.le_add_left _ _),
                by simp only [fcost_add_heap_eq, Nat.zero_add, Nat.add_zero]; rw [List.length_cons, Nat.succ_mul rest.length]
                   exact Nat.le_trans hh3 (linLe_sound [4 * ddhUnitHeap cH, rest.length * (4 * ddhUnitHeap cH + 44)] (lv 0 + 38) (lv 1 + (lv 0 + 44) + 2) rfl)⟩
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine (ih f hRestFuel e3 k0 k1 k10 k11 k12 k13 k14 k15 k17 k1920 k21 k22 k24).conseq rfl fun res e4 c4 hL =>
              ⟨hL.v0, hL.v1, hL.v10, hL.v11, hL.v12, hL.v13, hL.v14, hL.v15, hL.v17, hL.v20, hL.v22, hL.v23,
               (fun dk hDk => match hL.mem dk hDk with | Or.inl hH => Or.inl hH | Or.inr ⟨p, hMem, hEq⟩ => Or.inr ⟨p, List.mem_cons_of_mem _ hMem, hEq⟩),
               by simp only [fcost_add_q_eq, Nat.zero_add]; rw [List.length_cons, Nat.mul_succ, Nat.add_comm]; exact Nat.add_le_add hL.hq hq3,
               by simp only [fcost_add_steps_eq]; rw [List.length_cons]; exact loop_step_add hs3 hL.hs rfl,
               by simp only [fcost_add_bulk_eq, Nat.zero_add]; rw [List.length_cons, Nat.succ_mul rest.length, Nat.add_comm]; exact Nat.add_le_add hL.hbk hbk3,
               by simp only [fcost_add_heap_eq, Nat.zero_add]; rw [List.length_cons]; simpa only [Nat.zero_add] using loop_step_add (k0 := 0) hh3 hL.hh rfl⟩
      cases hit? with
      | none => exact hStepMatch he25
      | some p =>
          rcases p with ⟨hitTs, hitDk⟩
          dsimp only [hitLtBool] at he25 ⊢
          cases hLt : decide (ts < hitTs) with
          | false =>
              rw [hLt] at he25
              rw [ite_eq_right (fun h => False.elim (decide_eq_false_iff_not.mp hLt h))]
              exact hStepMatch he25
          | true =>
              rw [hLt] at he25
              simp only [decide_eq_true_eq.mp hLt, ↓reduceIte]
              have hA1s : EnvAgrees e1 [(20, drKeyToFVal hitDk)] := .cons (he1920 hitTs hitDk rfl).2 .nil
              refine (evalOk_whileTrue_k (comp1 := pure ()) (comp2 := fun _ => pure (some hitDk))
                (post1 := fun _ e2 c2 =>
                  e2 0 = vsF ∧ e2 1 = .bytes secrets ∧ e2 10 = fgPoSToFVal pos1 ∧ e2 11 = fgPoSToFVal pos2 ∧
                  e2 12 = fgPoSToFVal pos3 ∧ e2 13 = optToFVal fgPoSToFVal pos4? ∧ e2 14 = .bytes ss ∧
                  e2 15 = roTree.toFVal ∧ e2 17 = .bool true ∧ e2 20 = drKeyToFVal hitDk ∧
                  e2 22 = .bool true ∧ e2 23 = drKeyToFVal hitDk ∧ e2 24 = .bool false ∧
                  c2.q = 0 ∧ c2.bulk = 0 ∧ c2.steps ≤ 11 ∧ c2.heap ≤ 8)
                (by simpa using h24)
                (EvalOk.peel_prefix hPre (EvalOk.ifTrue_true he25
                  (evalOk_of_runBlock hA1s rfl rfl fun e2 hA2 hP2 =>
                    ⟨(hP2 0 rfl).trans he0, (hP2 1 rfl).trans he1, (hP2 10 rfl).trans he10,
                     (hP2 11 rfl).trans he11, (hP2 12 rfl).trans he12, (hP2 13 rfl).trans he13,
                     (hP2 14 rfl).trans he14, (hP2 15 rfl).trans he15, (hP2 17 rfl).trans he17,
                     hA2.get 20 rfl, hA2.get 22 rfl, hA2.get 23 rfl, hA2.get 24 rfl,
                     by simp [fcost_add_q_eq, hc1q], by simp [fcost_add_bulk_eq, hc1bk],
                     by simp only [fcost_add_steps_eq]; exact Nat.le_trans (Nat.add_le_add_right hc1s 4) (nat_le_ble rfl),
                     by simp only [fcost_add_heap_eq, Nat.zero_add]; exact Nat.le_trans (Nat.add_le_add_right hc1h 4) (nat_le_ble rfl)⟩))) ?_).conseq
                (pure_bind _ _) (fun _ _ _ h => h)
              rintro _ e2 c2 ⟨k0, k1, k10, k11, k12, k13, k14, k15, k17, k20, k22, k23, k24, hq2, hbk2, hs2, hh2⟩
              refine EvalOk.whileTrue_false k24
                ⟨k0, k1, k10, k11, k12, k13, k14, k15, k17, (fun _ _ h => by cases h; exact k20),
                 k22, (fun dk h => by cases h; exact k23), (fun dk h => by cases h; exact Or.inl ⟨hitTs, rfl⟩),
                 by simp [fcost_add_q_eq, hq2],
                 by simp only [fcost_add_steps_eq]; rw [List.length_cons, Nat.succ_mul rest.length]
                    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hs2 1) 1)
                      (linLe_sound [4 * ddhUnitStep cS, rest.length * (4 * ddhUnitStep cS + 78)] 13 (lv 1 + (lv 0 + 78) + 4) rfl),
                 by simp [fcost_add_bulk_eq, hbk2],
                 by simp only [fcost_add_heap_eq, Nat.zero_add, Nat.add_zero]; rw [List.length_cons, Nat.succ_mul rest.length]
                    exact Nat.le_trans hh2 (linLe_sound [4 * ddhUnitHeap cH, rest.length * (4 * ddhUnitHeap cH + 44)] 8 (lv 1 + (lv 0 + 44) + 2) rfl)⟩

end WithSigDdh

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigRoShadow
