/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import Lean
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.ScanFloatPure
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.DecfloatPost

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

private theorem decfloatParseDigits_consumed_ge_pb :
    ∀ (bs : List (BitVec 8)) (st : DecParseState),
      st.consumed ≤ (decfloatParseDigits st bs).consumed
  | [], _ => Nat.le_refl _
  | b :: rest, st => by
    unfold decfloatParseDigits
    by_cases hdot : st.c = 0x2e#8
    · simp only [hdot, ↓reduceIte]
      by_cases hgr : st.gotrad
      · simp only [hgr, ↓reduceIte]; exact Nat.le_refl _
      · simp only [hgr, Bool.false_eq_true, ↓reduceIte]
        refine Nat.le_trans ?_ (decfloatParseDigits_consumed_ge_pb rest _); dsimp only; omega
    · simp only [hdot, ↓reduceIte]
      by_cases hdig : isAsciiDigitByte st.c
      · simp only [hdig, ↓reduceIte]
        by_cases hk : st.k ≤ 2044
        · simp only [hk, ↓reduceIte]
          by_cases hj : st.j = 0
          · simp only [hj, ↓reduceIte]
            refine Nat.le_trans ?_ (decfloatParseDigits_consumed_ge_pb rest _); dsimp only; omega
          · simp only [hj, ↓reduceIte]
            refine Nat.le_trans ?_ (decfloatParseDigits_consumed_ge_pb rest _); dsimp only; omega
        · simp only [hk, ↓reduceIte]
          by_cases hz : st.c = 0x30#8
          · simp only [hz, ↓reduceIte]
            refine Nat.le_trans ?_ (decfloatParseDigits_consumed_ge_pb rest _); dsimp only; omega
          · simp only [hz, ↓reduceIte]
            refine Nat.le_trans ?_ (decfloatParseDigits_consumed_ge_pb rest _); dsimp only; omega
      · simp only [hdig, Bool.false_eq_true, ↓reduceIte]; exact Nat.le_refl _

private theorem ite_congr_skip_false_pb {α : Type} {c : Prop} [Decidable c] {a0 a1 b1 a2 b2 : α}
    (h1 : c → a1 = a2) (h2 : ¬c → b1 = b2) :
    (if false = true then a0 else if c then a1 else b1) = (if c then a2 else b2) := by
  simp only [Bool.false_eq_true, ↓reduceIte]; exact ite_congr rfl h1 h2

open Lean Meta Elab Tactic in
local elab "zeta_head_eq" : tactic => withMainContext do
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  let some (α, lhs, rhs) := ty.eq? | throwError "zeta_head_eq: expected Eq, got {ty}"
  let peel (e : Expr) : Expr :=
    match e.consumeMData with
    | .letE _ _ v b _ => b.instantiate1 v
    | e' => e'
  let ty' := mkApp3 (.const ``Eq [← getLevel α]) α (peel lhs) (peel rhs)
  replaceMainGoal [← g.replaceTargetDefEq ty']

local macro "close_after_exp " ops:term:arg st:term:arg bits:term:arg emin:term:arg sign:term:arg rp2:term:arg cons:term:arg : tactic =>
  `(tactic| (
    refine Eq.trans ?_ (decfloatAfterExp_matches_pure $ops $st $bits $emin $sign $rp2 $cons).symm
    refine ite_congr_skip_false_pb (fun _ => rfl) fun _ => ?_
    refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    cases decfloatPadPartial ($st).arr ($st).k ($st).j with
    | mk arrP kP =>
      refine ite_congr rfl (fun _ => rfl) fun _ => ?_
      cases decfloatAlign9 arrP (decfloatStripZeros arrP kP) (BitVec.truncate 32 $rp2) with
      | mk arrA rA =>
        cases rA with
        | mk aA rA2 =>
          cases rA2 with
          | mk zA rpA =>
            cases decfloatShiftLeftFuel arrA aA zA rpA 0#32 6000 with
            | mk arrL rL =>
              cases rL with
              | mk aL rL2 =>
                cases rL2 with
                | mk zL rL3 =>
                  cases rL3 with
                  | mk rpL e2L =>
                    cases decfloatShiftRightFuel arrL aL zL rpL e2L 60000 with
                    | mk arrR rR =>
                      cases rR with
                      | mk aR rR2 =>
                        cases rR2 with
                        | mk zR rR3 =>
                          cases rR3 with
                          | mk _ e2R =>
                            cases decfloatRound $ops arrR aR zR $bits $emin $sign e2R with
                            | mk rv eo => rfl
  ))

local macro "close_exp_branch " ops:term:arg bs:term:arg cIdx:term:arg stVar:term:arg bits:term:arg emin:term:arg sign:term:arg pok:term:arg hBs:term:arg : tactic =>
  `(tactic| (
    rw [$hBs:term]
    split
    · next _ =>
      zeta_head_eq
      cases scanexpPure (($bs).drop ($cIdx + ($stVar).consumed)) $pok with
      | mk eVal eCons =>
        conv => lhs; arg 2; dsimp only
        conv => rhs; arg 2; dsimp only
        by_cases hMin : eVal = 0x8000000000000000#64
        · conv => lhs; arg 2; simp only [hMin, ↓reduceIte]
          conv => rhs; arg 2; simp only [hMin, ↓reduceIte]
          by_cases hPok : $pok = 0#32
          · conv => lhs; arg 2; simp only [hPok, ne_eq, not_true_eq_false, ↓reduceIte]
            conv => rhs; arg 2; simp only [hPok, ne_eq, not_true_eq_false, ↓reduceIte]
            rfl
          · conv => lhs; arg 2; simp only [ne_eq, hPok, not_false_eq_true, ↓reduceIte]
            conv => rhs; arg 2; simp only [ne_eq, hPok, not_false_eq_true, ↓reduceIte]
            close_after_exp $ops $stVar $bits $emin $sign
              (if ($stVar).gotrad then ($stVar).rp else ($stVar).l) (($stVar).consumed + eCons - 1)
        · conv => lhs; arg 2; simp only [hMin, ↓reduceIte]
          conv => rhs; arg 2; simp only [hMin, ↓reduceIte]
          close_after_exp $ops $stVar $bits $emin $sign
            ((if ($stVar).gotrad then ($stVar).rp else ($stVar).l) + eVal) (($stVar).consumed + eCons)
    · next _ =>
      close_after_exp $ops $stVar $bits $emin $sign
        (if ($stVar).gotrad then ($stVar).rp else ($stVar).l) (($stVar).consumed - 1)
  ))

private theorem decfloatPure_eq_postRes_dot_nil (ops : F128Ops) (bs : List (BitVec 8)) (cIdx : Nat)
    (c0 : BitVec 8) (bits emin sign pok : BitVec 32)
    (n1 : Nat) (gd1 : Bool)
    (h1 : decfloatSkipZeros c0 false (bs.drop (cIdx + 1)) = (0x2e#8, n1, gd1))
    (hBs1 : (bs.drop (cIdx + 1)).drop n1 = []) :
    let initSt : DecParseState :=
      { arr := List.replicate 2048 0#32, k := 0, j := 0, l := 0#64, rp := 0#64,
        lastrp := 0#32, gotdig := gd1, gotrad := true, c := 0x2e#8, consumed := 1 + n1 + 0 }
    decfloatPure ops (bs.drop (cIdx + 1)) c0 bits emin sign pok =
      decfloatPostRes ops bs cIdx
        (decfloatParseDigits initSt (bs.drop (cIdx + 1 + n1 + 0))) bits emin sign pok := by
  intro initSt
  have hBs2 : [].drop 0 = bs.drop (cIdx + 1 + n1 + 0) := by
    rw [← hBs1, List.drop_drop, List.drop_drop]; congr 1
  have hge : 1 ≤ (decfloatParseDigits initSt ([].drop 0)).consumed := by
    have := decfloatParseDigits_consumed_ge_pb ([].drop 0) initSt
    change 1 + n1 + 0 ≤ _ at this; omega
  have hBs : (bs.drop (cIdx + 1)).drop ((decfloatParseDigits initSt ([].drop 0)).consumed - 1) =
      bs.drop (cIdx + (decfloatParseDigits initSt ([].drop 0)).consumed) := by
    rw [List.drop_drop]; congr 1; omega
  unfold decfloatPure
  split
  next c1' n1' gd1' h1' =>
    rw [h1] at h1'; simp only [Prod.mk.injEq] at h1'
    rcases h1' with ⟨rfl, rfl, rfl⟩
    split
    · next _ =>
      rw [hBs1, ← hBs2]
      have hInitEq : initSt =
          { arr := List.replicate 2048 0#32, k := 0, j := 0, l := 0#64, rp := 0#64,
            lastrp := 0#32, gotdig := gd1, gotrad := true, c := 0x2e#8, consumed := 1 + n1 + 0 } := rfl
      rw [hInitEq] at hBs ⊢
      unfold decfloatPostRes
      refine ite_congr rfl (fun _ => rfl) fun _ => ?_
      generalize decfloatParseDigits
        ({ arr := List.replicate 2048 0#32, k := 0, j := 0, l := 0#64, rp := 0#64,
           lastrp := 0#32, gotdig := gd1, gotrad := true, c := 0x2e#8, consumed := 1 + n1 + 0 } : DecParseState)
        ([].drop 0) = stVar at hBs ⊢
      close_exp_branch ops bs cIdx stVar bits emin sign pok hBs
    · next hne => exact absurd rfl hne

private theorem decfloatPure_eq_postRes_dot_cons (ops : F128Ops) (bs : List (BitVec 8)) (cIdx : Nat)
    (c0 : BitVec 8) (bits emin sign pok : BitVec 32)
    (n1 : Nat) (gd1 : Bool) (b : BitVec 8) (rest : List (BitVec 8))
    (c' : BitVec 8) (m : Nat) (rp' : BitVec 64) (gd' : Bool)
    (h1 : decfloatSkipZeros c0 false (bs.drop (cIdx + 1)) = (0x2e#8, n1, gd1))
    (hBs1 : (bs.drop (cIdx + 1)).drop n1 = b :: rest)
    (hSF : decfloatSkipFracZeros b 0#64 gd1 rest = (c', m, rp', gd')) :
    let initSt : DecParseState :=
      { arr := List.replicate 2048 0#32, k := 0, j := 0, l := 0#64, rp := rp',
        lastrp := 0#32, gotdig := gd', gotrad := true, c := c', consumed := 1 + n1 + (m + 1) }
    decfloatPure ops (bs.drop (cIdx + 1)) c0 bits emin sign pok =
      decfloatPostRes ops bs cIdx
        (decfloatParseDigits initSt (bs.drop (cIdx + 1 + n1 + (m + 1)))) bits emin sign pok := by
  intro initSt
  have hBs2 : (b :: rest).drop (m + 1) = bs.drop (cIdx + 1 + n1 + (m + 1)) := by
    rw [← hBs1, List.drop_drop, List.drop_drop]; congr 1; omega
  have hge : 1 ≤ (decfloatParseDigits initSt ((b :: rest).drop (m + 1))).consumed := by
    have := decfloatParseDigits_consumed_ge_pb ((b :: rest).drop (m + 1)) initSt
    change 1 + n1 + (m + 1) ≤ _ at this; omega
  have hBs : (bs.drop (cIdx + 1)).drop ((decfloatParseDigits initSt ((b :: rest).drop (m + 1))).consumed - 1) =
      bs.drop (cIdx + (decfloatParseDigits initSt ((b :: rest).drop (m + 1))).consumed) := by
    rw [List.drop_drop]; congr 1; omega
  unfold decfloatPure
  split
  next c1' n1' gd1' h1' =>
    rw [h1] at h1'; simp only [Prod.mk.injEq] at h1'
    rcases h1' with ⟨rfl, rfl, rfl⟩
    split
    · next _ =>
      rw [hBs1, ← hBs2]
      have hInitEq : initSt =
          { arr := List.replicate 2048 0#32, k := 0, j := 0, l := 0#64, rp := rp',
            lastrp := 0#32, gotdig := gd', gotrad := true, c := c', consumed := 1 + n1 + (m + 1) } := rfl
      rw [hInitEq] at hBs ⊢
      zeta_head_eq
      conv => lhs; arg 2; dsimp only; rw [hSF]; dsimp only
      unfold decfloatPostRes
      refine ite_congr rfl (fun _ => rfl) fun _ => ?_
      generalize decfloatParseDigits
        ({ arr := List.replicate 2048 0#32, k := 0, j := 0, l := 0#64, rp := rp',
           lastrp := 0#32, gotdig := gd', gotrad := true, c := c', consumed := 1 + n1 + (m + 1) } : DecParseState)
        ((b :: rest).drop (m + 1)) = stVar at hBs ⊢
      close_exp_branch ops bs cIdx stVar bits emin sign pok hBs
    · next hne => exact absurd rfl hne

private theorem decfloatPure_eq_postRes_ne_dot (ops : F128Ops) (bs : List (BitVec 8)) (cIdx : Nat)
    (c0 : BitVec 8) (bits emin sign pok : BitVec 32)
    (c1 : BitVec 8) (n1 : Nat) (gd1 : Bool)
    (h1 : decfloatSkipZeros c0 false (bs.drop (cIdx + 1)) = (c1, n1, gd1))
    (hc1 : c1 ≠ 0x2e#8) :
    let initSt : DecParseState :=
      { arr := List.replicate 2048 0#32, k := 0, j := 0, l := 0#64, rp := 0#64,
        lastrp := 0#32, gotdig := gd1, gotrad := false, c := c1, consumed := 1 + n1 + 0 }
    decfloatPure ops (bs.drop (cIdx + 1)) c0 bits emin sign pok =
      decfloatPostRes ops bs cIdx
        (decfloatParseDigits initSt (bs.drop (cIdx + 1 + n1 + 0))) bits emin sign pok := by
  intro initSt
  have hDrop2 : ((bs.drop (cIdx + 1)).drop n1).drop 0 = bs.drop (cIdx + 1 + n1 + 0) := by
    rw [List.drop_drop, List.drop_drop]; congr 1
  have hge : 1 ≤ (decfloatParseDigits initSt (((bs.drop (cIdx + 1)).drop n1).drop 0)).consumed := by
    have := decfloatParseDigits_consumed_ge_pb (((bs.drop (cIdx + 1)).drop n1).drop 0) initSt
    change 1 + n1 + 0 ≤ _ at this; omega
  have hBs : (bs.drop (cIdx + 1)).drop ((decfloatParseDigits initSt (((bs.drop (cIdx + 1)).drop n1).drop 0)).consumed - 1) =
      bs.drop (cIdx + (decfloatParseDigits initSt (((bs.drop (cIdx + 1)).drop n1).drop 0)).consumed) := by
    rw [List.drop_drop]; congr 1; omega
  unfold decfloatPure
  split
  next c1' n1' gd1' h1' =>
    rw [h1] at h1'; simp only [Prod.mk.injEq] at h1'
    rcases h1' with ⟨rfl, rfl, rfl⟩
    split
    · next hEq => exact absurd hEq hc1
    · next _ =>
      rw [← hDrop2]
      have hInitEq : initSt =
          { arr := List.replicate 2048 0#32, k := 0, j := 0, l := 0#64, rp := 0#64,
            lastrp := 0#32, gotdig := gd1, gotrad := false, c := c1, consumed := 1 + n1 + 0 } := rfl
      rw [hInitEq] at hBs ⊢
      unfold decfloatPostRes
      refine ite_congr rfl (fun _ => rfl) fun _ => ?_
      generalize decfloatParseDigits
        ({ arr := List.replicate 2048 0#32, k := 0, j := 0, l := 0#64, rp := 0#64,
           lastrp := 0#32, gotdig := gd1, gotrad := false, c := c1, consumed := 1 + n1 + 0 } : DecParseState)
        (((bs.drop (cIdx + 1)).drop n1).drop 0) = stVar at hBs ⊢
      close_exp_branch ops bs cIdx stVar bits emin sign pok hBs

public section

/-- Bridge equating the full `decfloatPure` model with `decfloatPostRes` after leading-zero
    and fractional-zero skipping. -/
theorem decfloatPure_eq_postRes (ops : F128Ops) (bs : List (BitVec 8)) (cIdx : Nat)
    (c0 : BitVec 8) (bits emin sign pok : BitVec 32)
    (c1 : BitVec 8) (n1 : Nat) (gd1 : Bool)
    (h1 : decfloatSkipZeros c0 false (bs.drop (cIdx + 1)) = (c1, n1, gd1))
    (c2 : BitVec 8) (n2 : Nat) (rp0 : BitVec 64) (gd2 gr2 : Bool)
    (h2 : (if c1 = 0x2e#8 then
        match (bs.drop (cIdx + 1)).drop n1 with
        | [] => (c1, 0, 0#64, gd1, true)
        | b :: rest =>
          let (c', m, rp', gd') := decfloatSkipFracZeros b 0#64 gd1 rest
          (c', m + 1, rp', gd', true)
      else (c1, 0, 0#64, gd1, false)) = (c2, n2, rp0, gd2, gr2)) :
    let initSt : DecParseState :=
      { arr := List.replicate 2048 0#32, k := 0, j := 0, l := 0#64, rp := rp0,
        lastrp := 0#32, gotdig := gd2, gotrad := gr2, c := c2, consumed := 1 + n1 + n2 }
    decfloatPure ops (bs.drop (cIdx + 1)) c0 bits emin sign pok =
      decfloatPostRes ops bs cIdx
        (decfloatParseDigits initSt (bs.drop (cIdx + 1 + n1 + n2))) bits emin sign pok := by
  by_cases hc1 : c1 = 0x2e#8
  · subst hc1
    cases hBs1 : (bs.drop (cIdx + 1)).drop n1 with
    | nil =>
      simp only [↓reduceIte, hBs1, Prod.mk.injEq] at h2
      rcases h2 with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact decfloatPure_eq_postRes_dot_nil ops bs cIdx c0 bits emin sign pok n1 gd1 h1 hBs1
    | cons b rest =>
      rcases hSF : decfloatSkipFracZeros b 0#64 gd1 rest with ⟨c', m, rp', gd'⟩
      simp only [↓reduceIte, hBs1, hSF, Prod.mk.injEq] at h2
      rcases h2 with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact decfloatPure_eq_postRes_dot_cons ops bs cIdx c0 bits emin sign pok n1 gd1 b rest c' m rp' gd' h1 hBs1 hSF
  · simp only [hc1, ↓reduceIte, Prod.mk.injEq] at h2
    rcases h2 with ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact decfloatPure_eq_postRes_ne_dot ops bs cIdx c0 bits emin sign pok c1 n1 gd1 h1 hc1

end

end VerifiedLibraries.MuslRust
