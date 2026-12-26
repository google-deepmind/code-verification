/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.Stdlib.Transducer
-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.DriverBase
-- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Lib.Avl

/-!
# Generic `FunVM` Static Safety & Oracle-Transfer Engine (`FunVM.StaticSafety`)
Domain-agnostic static abstract-interpretation engine, polymorphic AVL safety engine, and oracle-cost transfer
framework parameterized over arbitrary `W : OracleSpec ιW`, `ansBW : W.Domain → Nat`, and `cfg : StaticCfg`.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.StaticSafety

open _root_.MainSecurity (BitCodec Fits ShortAnsAt specAnsAt restrictAnsAt eqOnAnsAt supportAnsAt wordsFor)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FVal FBinOp WireSchema FVar FStmt FFunc FProg FCost FEnv mkCalleeEnv evalPureAtom evalFStmt evalFStmtStep fOptBind fOptMap OracleHandler sampleBytes sampleBytes_length bytesLtBool evalFStmt_skip evalFStmt_seq evalFStmt_ifTrue_true evalFStmt_ifTrue_false evalFStmt_whileTrue_false evalFStmt_whileTrue_true evalFStmt_call evalFStmt_fuel_mono listVarBound_le_iff)
open Computational.Proofs.WordRAMVM.FunVM.WireCodec (encode decodeW_encode bitCodec_encode_bytes_length)
open Computational.Proofs.WordRAMVM.FunVM.Compile (oracleSteps oracleBulk oracleHeap OracleHandlerSoundOnAns FExecSafe restrictOracleHandler simulateQ_restrictAnsAt_evalFStmt)
open Computational.Proofs.WordRAMVM.FunVM.CompileOps (costLe)
open Computational.Proofs.WordRAMVM.FunVM.DriverBase (FunCallOk)
open Computational.Proofs.WordRAMVM.Stdlib.Transducer (CoupledOnAns)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (AvlTree HasAvlFns avlFns avlHeightFn avlMkNodeFn avlBalanceFn avlGetFn avlInsertFn avlHeightId avlMkNodeId avlBalanceId avlGetId avlInsertId eval_avlGet eval_avlInsert)

public section

/-! ## 1. `WireSchema` Equality, `noNatSchema`, `EvalOk`, & Generic Oracle Handlers -/

mutual
/-- Structural boolean equality on `WireSchema` (uses fast kernel `Nat.beq`). -/
@[expose] def wireSchemaEqb : WireSchema → WireSchema → Bool
  | .unit, .unit | .bool, .bool | .nat, .nat | .uint8, .uint8 | .uint32, .uint32 | .bytes, .bytes => true
  | .fin a, .fin b | .fixedBytes a, .fixedBytes b => Nat.beq a b
  | .opt a, .opt b | .list a, .list b => wireSchemaEqb a b
  | .sum a1 b1, .sum a2 b2 | .pair a1 b1, .pair a2 b2 => wireSchemaEqb a1 a2 && wireSchemaEqb b1 b2
  | .natTagged bs1, .natTagged bs2 => wireSchemaListEqb bs1 bs2
  | _, _ => false

/-- Structural boolean equality on `List WireSchema`. -/
@[expose] def wireSchemaListEqb : List WireSchema → List WireSchema → Bool
  | [], [] => true | a :: as, b :: bs => wireSchemaEqb a b && wireSchemaListEqb as bs | _, _ => false
end

mutual
theorem wireSchemaEqb_refl : ∀ s : WireSchema, wireSchemaEqb s s = true
  | .unit | .bool | .nat | .uint8 | .uint32 | .bytes => rfl
  | .fin a | .fixedBytes a => Nat.beq_refl a | .opt a | .list a => wireSchemaEqb_refl a
  | .sum a b | .pair a b => by change wireSchemaEqb a a && wireSchemaEqb b b = true; rw [wireSchemaEqb_refl a, wireSchemaEqb_refl b]; rfl
  | .natTagged bs => wireSchemaListEqb_refl bs
theorem wireSchemaListEqb_refl : ∀ bs : List WireSchema, wireSchemaListEqb bs bs = true
  | [] => rfl | a :: as => by change wireSchemaEqb a a && wireSchemaListEqb as as = true; rw [wireSchemaEqb_refl a, wireSchemaListEqb_refl as]; rfl
end

mutual
theorem wireSchemaEqb_eq : ∀ s1 s2, wireSchemaEqb s1 s2 = true → s1 = s2
  | .unit, .unit, _ | .bool, .bool, _ | .nat, .nat, _ | .uint8, .uint8, _ | .uint32, .uint32, _ | .bytes, .bytes, _ => rfl
  | .fin _, .fin _, h => congrArg WireSchema.fin (Nat.beq_eq.mp h)
  | .fixedBytes _, .fixedBytes _, h => congrArg WireSchema.fixedBytes (Nat.beq_eq.mp h)
  | .opt a, .opt b, h => congrArg WireSchema.opt (wireSchemaEqb_eq a b h)
  | .list a, .list b, h => congrArg WireSchema.list (wireSchemaEqb_eq a b h)
  | .sum a1 b1, .sum a2 b2, h => let h := Bool.and_eq_true _ _ |>.mp h; congrArg₂ WireSchema.sum (wireSchemaEqb_eq a1 a2 h.1) (wireSchemaEqb_eq b1 b2 h.2)
  | .pair a1 b1, .pair a2 b2, h => let h := Bool.and_eq_true _ _ |>.mp h; congrArg₂ WireSchema.pair (wireSchemaEqb_eq a1 a2 h.1) (wireSchemaEqb_eq b1 b2 h.2)
  | .natTagged bs1, .natTagged bs2, h => congrArg WireSchema.natTagged (wireSchemaListEqb_eq bs1 bs2 h)
  | .unit, .bool, h | .unit, .nat, h | .unit, .fin _, h | .unit, .uint8, h | .unit, .uint32, h | .unit, .bytes, h | .unit, .fixedBytes _, h | .unit, .opt _, h | .unit, .sum _ _, h | .unit, .pair _ _, h | .unit, .list _, h | .unit, .natTagged _, h | .bool, .unit, h | .bool, .nat, h | .bool, .fin _, h | .bool, .uint8, h | .bool, .uint32, h | .bool, .bytes, h | .bool, .fixedBytes _, h | .bool, .opt _, h | .bool, .sum _ _, h | .bool, .pair _ _, h | .bool, .list _, h | .bool, .natTagged _, h | .nat, .unit, h | .nat, .bool, h | .nat, .fin _, h | .nat, .uint8, h | .nat, .uint32, h | .nat, .bytes, h | .nat, .fixedBytes _, h | .nat, .opt _, h | .nat, .sum _ _, h | .nat, .pair _ _, h | .nat, .list _, h | .nat, .natTagged _, h
  | .fin _, .unit, h | .fin _, .bool, h | .fin _, .nat, h | .fin _, .uint8, h | .fin _, .uint32, h | .fin _, .bytes, h | .fin _, .fixedBytes _, h | .fin _, .opt _, h | .fin _, .sum _ _, h | .fin _, .pair _ _, h | .fin _, .list _, h | .fin _, .natTagged _, h | .uint8, .unit, h | .uint8, .bool, h | .uint8, .nat, h | .uint8, .fin _, h | .uint8, .uint32, h | .uint8, .bytes, h | .uint8, .fixedBytes _, h | .uint8, .opt _, h | .uint8, .sum _ _, h | .uint8, .pair _ _, h | .uint8, .list _, h | .uint8, .natTagged _, h | .uint32, .unit, h | .uint32, .bool, h | .uint32, .nat, h | .uint32, .fin _, h | .uint32, .uint8, h | .uint32, .bytes, h | .uint32, .fixedBytes _, h | .uint32, .opt _, h | .uint32, .sum _ _, h | .uint32, .pair _ _, h | .uint32, .list _, h | .uint32, .natTagged _, h
  | .bytes, .unit, h | .bytes, .bool, h | .bytes, .nat, h | .bytes, .fin _, h | .bytes, .uint8, h | .bytes, .uint32, h | .bytes, .fixedBytes _, h | .bytes, .opt _, h | .bytes, .sum _ _, h | .bytes, .pair _ _, h | .bytes, .list _, h | .bytes, .natTagged _, h | .fixedBytes _, .unit, h | .fixedBytes _, .bool, h | .fixedBytes _, .nat, h | .fixedBytes _, .fin _, h | .fixedBytes _, .uint8, h | .fixedBytes _, .uint32, h | .fixedBytes _, .bytes, h | .fixedBytes _, .opt _, h | .fixedBytes _, .sum _ _, h | .fixedBytes _, .pair _ _, h | .fixedBytes _, .list _, h | .fixedBytes _, .natTagged _, h | .opt _, .unit, h | .opt _, .bool, h | .opt _, .nat, h | .opt _, .fin _, h | .opt _, .uint8, h | .opt _, .uint32, h | .opt _, .bytes, h | .opt _, .fixedBytes _, h | .opt _, .sum _ _, h | .opt _, .pair _ _, h | .opt _, .list _, h | .opt _, .natTagged _, h
  | .sum _ _, .unit, h | .sum _ _, .bool, h | .sum _ _, .nat, h | .sum _ _, .fin _, h | .sum _ _, .uint8, h | .sum _ _, .uint32, h | .sum _ _, .bytes, h | .sum _ _, .fixedBytes _, h | .sum _ _, .opt _, h | .sum _ _, .pair _ _, h | .sum _ _, .list _, h | .sum _ _, .natTagged _, h | .pair _ _, .unit, h | .pair _ _, .bool, h | .pair _ _, .nat, h | .pair _ _, .fin _, h | .pair _ _, .uint8, h | .pair _ _, .uint32, h | .pair _ _, .bytes, h | .pair _ _, .fixedBytes _, h | .pair _ _, .opt _, h | .pair _ _, .sum _ _, h | .pair _ _, .list _, h | .pair _ _, .natTagged _, h
  | .list _, .unit, h | .list _, .bool, h | .list _, .nat, h | .list _, .fin _, h | .list _, .uint8, h | .list _, .uint32, h | .list _, .bytes, h | .list _, .fixedBytes _, h | .list _, .opt _, h | .list _, .sum _ _, h | .list _, .pair _ _, h | .list _, .natTagged _, h | .natTagged _, .unit, h | .natTagged _, .bool, h | .natTagged _, .nat, h | .natTagged _, .fin _, h | .natTagged _, .uint8, h | .natTagged _, .uint32, h | .natTagged _, .bytes, h | .natTagged _, .fixedBytes _, h | .natTagged _, .opt _, h | .natTagged _, .sum _ _, h | .natTagged _, .pair _ _, h | .natTagged _, .list _, h => nomatch h
theorem wireSchemaListEqb_eq : ∀ bs1 bs2, wireSchemaListEqb bs1 bs2 = true → bs1 = bs2
  | [], [], _ => rfl | [], _ :: _, h | _ :: _, [], h => nomatch h
  | x :: xs, y :: ys, h => let h := Bool.and_eq_true _ _ |>.mp h; congrArg₂ List.cons (wireSchemaEqb_eq x y h.1) (wireSchemaListEqb_eq xs ys h.2)
end

mutual
/-- Returns `true` when `s` contains no unbounded `.nat` leaf (so every encoded value with bit-length `< 2 ^ w` fits in `w` bits for `64 ≤ w`). -/
@[expose] def noNatSchema : WireSchema → Bool
  | .unit | .bool | .fin _ | .uint8 | .uint32 | .bytes | .fixedBytes _ => true | .nat => false
  | .opt a | .list a => noNatSchema a | .sum a b | .pair a b => noNatSchema a && noNatSchema b | .natTagged bs => noNatSchemaList bs
/-- List helper for `noNatSchema`. -/
@[expose] def noNatSchemaList : List WireSchema → Bool | [] => true | s :: ss => noNatSchema s && noNatSchemaList ss
end

/-- Any `FVal` encoded under a `noNatSchema` schema whose encoding has length `< 2 ^ w` fits in `w` bits. -/
theorem fitsW_of_encode_noNat {w : Nat} (hw : 64 ≤ w) :
    ∀ {s : WireSchema} {v : FVal} {bits : List Bool}, noNatSchema s = true → s.fitsW w → encode s v = some bits → bits.length < 2 ^ w → v.fitsW w := by
  have hw2 : 2 < 2 ^ w := Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw)
  have hw256 : 256 < 2 ^ w := Nat.lt_of_lt_of_le (by decide : 256 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw)
  have hw32 : 2 ^ 32 < 2 ^ w := Nat.lt_of_lt_of_le (by decide : 2 ^ 32 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw)
  intro s
  refine WireSchema.rec
    (motive_1 := fun s => ∀ {v : FVal} {bits : List Bool}, noNatSchema s = true → s.fitsW w → encode s v = some bits → bits.length < 2 ^ w → v.fitsW w)
    (motive_2 := fun brs => ∀ {t : Nat} {v : FVal} {bits : List Bool}, noNatSchemaList brs = true → WireSchema.fitsWList w brs →
      Computational.Proofs.WordRAMVM.FunVM.WireCodec.encodeBranch brs t v = some bits → bits.length < 2 ^ w → v.fitsW w) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ s
  · intro v _ _ _ hEnc _; cases v with | unit => trivial | _ => cases hEnc
  · intro v _ _ _ hEnc _; cases v with | bool _ => trivial | _ => cases hEnc
  · intro _ _ hN _ _ _; cases hN
  · intro _ v _ _ hF hEnc _; cases v with | nat _ => dsimp only [encode] at hEnc; split_ifs at hEnc with hlt; exact Nat.lt_trans hlt hF | _ => cases hEnc
  · intro v _ _ _ hEnc _; cases v with | nat _ => dsimp only [encode] at hEnc; split_ifs at hEnc with hlt; exact Nat.lt_trans hlt hw256 | _ => cases hEnc
  · intro v _ _ _ hEnc _; cases v with | nat _ => dsimp only [encode] at hEnc; split_ifs at hEnc with hlt; exact Nat.lt_trans hlt hw32 | _ => cases hEnc
  · intro v _ _ _ hEnc hLen; cases v with
    | bytes _ => dsimp only [encode] at hEnc; cases hEnc; rw [bitCodec_encode_bytes_length] at hLen; exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 9)) (Nat.le_add_right _ 1)) hLen
    | _ => cases hEnc
  · intro _ v _ _ hF hEnc _; cases v with | bytes bs => dsimp only [encode] at hEnc; split_ifs at hEnc with hEq; show bs.length < 2 ^ w; rw [hEq]; exact hF | _ => cases hEnc
  · intro _ ih v _ hN hF hEnc hLen; cases v with
    | tagged t p => match t with
      | 0 => cases p with | unit => exact ⟨Nat.lt_trans (by decide : 0 < 2) hw2, trivial⟩ | _ => cases hEnc
      | 1 => simp only [encode, Option.map_eq_some_iff] at hEnc; rcases hEnc with ⟨_, hbv, rfl⟩; exact ⟨Nat.lt_trans (by decide : 1 < 2) hw2, ih hN hF hbv (Nat.lt_trans (Nat.lt_succ_self _) hLen)⟩
      | _ + 2 => cases hEnc
    | _ => cases hEnc
  · intro _ _ iha ihb v _ hN hF hEnc hLen; simp only [noNatSchema, Bool.and_eq_true] at hN; cases v with
    | tagged t _ => match t with
      | 0 => simp only [encode, Option.map_eq_some_iff] at hEnc; rcases hEnc with ⟨_, hbv, rfl⟩; exact ⟨Nat.lt_trans (by decide : 0 < 2) hw2, iha hN.1 hF.1 hbv (Nat.lt_trans (Nat.lt_succ_self _) hLen)⟩
      | 1 => simp only [encode, Option.map_eq_some_iff] at hEnc; rcases hEnc with ⟨_, hbv, rfl⟩; exact ⟨Nat.lt_trans (by decide : 1 < 2) hw2, ihb hN.2 hF.2 hbv (Nat.lt_trans (Nat.lt_succ_self _) hLen)⟩
      | _ + 2 => cases hEnc
    | _ => cases hEnc
  · intro a _ iha ihb v _ hN hF hEnc hLen; simp only [noNatSchema, Bool.and_eq_true] at hN; cases v with
    | tuple vs => match vs with
      | [va, _] =>
          dsimp only [encode] at hEnc; cases ha : encode a va with
          | none => rw [ha] at hEnc; cases hEnc
          | some _ => rw [ha] at hEnc; simp only [Option.map_eq_some_iff] at hEnc; rcases hEnc with ⟨_, hbb, rfl⟩
                      exact ⟨hw2, iha hN.1 hF.1 ha (Nat.lt_of_le_of_lt (by rw [List.length_append]; exact Nat.le_add_right _ _) hLen), ihb hN.2 hF.2 hbb (Nat.lt_of_le_of_lt (by rw [List.length_append]; exact Nat.le_add_left _ _) hLen), trivial⟩
      | [] | [_] | _ :: _ :: _ :: _ => cases hEnc
    | _ => cases hEnc
  · intro elem ih v bits hN hF hEnc hLen; cases v with
    | list xs =>
        dsimp only [encode] at hEnc
        have hAux : ∀ (l : List FVal) (bl : List Bool), Computational.Proofs.WordRAMVM.FunVM.WireCodec.encodeListAux (encode elem) l = some bl → bl.length < 2 ^ w → FVal.fitsWList w l := by
          intro l; induction l with
          | nil => intro _ _ _; trivial
          | cons x _ ihL =>
              intro bl hE hL; dsimp only [Computational.Proofs.WordRAMVM.FunVM.WireCodec.encodeListAux] at hE
              cases hx : encode elem x with
              | none => rw [hx] at hE; cases hE
              | some _ => rw [hx] at hE; simp only [Option.map_eq_some_iff] at hE; rcases hE with ⟨br, hbr, rfl⟩; simp only [List.length_cons, List.length_append] at hL
                          exact ⟨ih hN hF hx (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ _)) hL), ihL br hbr (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hL)⟩
        exact hAux xs bits hEnc hLen
    | _ => cases hEnc
  · intro branches ihB v _ hN hF hEnc hLen; cases v with
    | tagged t _ =>
        simp only [encode, Option.map_eq_some_iff] at hEnc; rcases hEnc with ⟨_, hbv, rfl⟩
        have hlt : t < branches.length := by rw [Computational.Proofs.WordRAMVM.FunVM.WireCodec.encodeBranch_eq] at hbv; by_contra hc; rw [List.getElem?_eq_none (Nat.le_of_not_lt hc)] at hbv; cases hbv
        exact ⟨Nat.lt_trans hlt hF.1, ihB hN hF.2 hbv (Nat.lt_of_le_of_lt (by rw [List.length_append]; exact Nat.le_add_left _ _) hLen)⟩
    | _ => cases hEnc
  · intro _ _ _ _ _ hEnc _; cases hEnc
  · intro _ _ ihS ihSS t _ _ hN hF hEnc hLen; simp only [noNatSchemaList, Bool.and_eq_true] at hN; cases t with | zero => exact ihS hN.1 hF.1 hEnc hLen | succ _ => exact ihSS hN.2 hF.2 hEnc hLen

/-- Compositional `evalFStmt` specification matching `comp` with postcondition `post`. -/
@[expose] def EvalOk {ι : Type} {W : OracleSpec ι} (oracleSem : OracleHandler W) (p : FProg) (fuel : Nat) (s : FStmt) (env : FEnv) {α : Type}
    (comp : OracleComp (unifSpec + W) α) (post : α → FEnv → FCost → Prop) : Prop :=
  ∃ m : OracleComp (unifSpec + W) (α × FEnv × FCost), (Prod.fst <$> m) = comp ∧ (∀ t ∈ support m, post t.1 t.2.1 t.2.2) ∧ evalFStmt oracleSem p fuel s env = (fun t => some (t.2.1, t.2.2)) <$> m

/-- Constant per-query `FCost` charged by `mkConstCostOracleHandler`. -/
@[expose] def constCost (stepPerQ bulkPerQ heapPerQ : Nat) : FCost := { steps := stepPerQ, bulk := bulkPerQ, q := 1, heap := heapPerQ }

/-- Monoid homomorphism lifting zero-cost oracle traces (`{ q := 1 }`) to constant per-query costs. -/
@[expose] def addQCost (stepPerQ bulkPerQ heapPerQ : Nat) (c : FCost) : FCost :=
  { steps := c.steps + c.q * stepPerQ, bulk := c.bulk + c.q * bulkPerQ, q := c.q, heap := c.heap + c.q * heapPerQ }

theorem addQCost_zero (s b h : Nat) : addQCost s b h {} = {} := by simp [addQCost]
theorem addQCost_unitQ (s b h : Nat) : addQCost s b h { q := 1 } = constCost s b h := by simp [addQCost, constCost]
theorem addQCost_noQ (s b h : Nat) {c : FCost} (hq : c.q = 0) : addQCost s b h c = c := by cases c; simp only at hq; subst hq; simp [addQCost]
theorem addQCost_add (s b h : Nat) (c1 c2 : FCost) : addQCost s b h (c1 + c2) = addQCost s b h c1 + addQCost s b h c2 := by
  rcases c1 with ⟨s1, b1, q1, h1⟩; rcases c2 with ⟨s2, b2, q2, h2⟩
  change FCost.mk (s1 + s2 + (q1 + q2) * s) (b1 + b2 + (q1 + q2) * b) (q1 + q2) (h1 + h2 + (q1 + q2) * h) = FCost.mk (s1 + q1 * s + (s2 + q2 * s)) (b1 + q1 * b + (b2 + q2 * b)) (q1 + q2) (h1 + q1 * h + (h2 + q2 * h))
  congr 1 <;> rw [Nat.add_mul, Nat.add_add_add_comm]
theorem addQCost_mono (s b h : Nat) {c1 c2 : FCost} (hle : costLe c1 c2) : costLe (addQCost s b h c1) (addQCost s b h c2) :=
  ⟨Nat.add_le_add hle.1 (Nat.mul_le_mul_right s hle.2.2.1), Nat.add_le_add hle.2.1 (Nat.mul_le_mul_right b hle.2.2.1), hle.2.2.1, Nat.add_le_add hle.2.2.2 (Nat.mul_le_mul_right h hle.2.2.1)⟩

/-- Generic zero-overhead oracle handler (`{ q := 1 }`) for arbitrary `W : OracleSpec ιW`. -/
@[expose] def mkZeroOracleHandler {ιW : Type} (W : OracleSpec ιW) (qS aS : WireSchema) (fvalToQ : FVal → Option W.Domain) (ansToFVal : (q : W.Domain) → W.Range q → FVal) (qCapOf aCapOf : W.Domain → Nat) : OracleHandler W :=
  fun qS' aS' qV qCap aCap =>
    if wireSchemaEqb qS' qS && wireSchemaEqb aS' aS then match fvalToQ qV with
      | some q => if qCapOf q ≤ qCap ∧ aCapOf q ≤ aCap then query (spec := unifSpec + W) (Sum.inr q) >>= fun ans => pure (some (ansToFVal q ans, { q := 1 })) else pure none
      | none => pure none
    else pure none

/-- Generic bounded constant-cost oracle handler (`constCost stepPerQ bulkPerQ heapPerQ`) for arbitrary `W`. -/
@[expose] def mkConstCostOracleHandler {ιW : Type} (W : OracleSpec ιW) (qS aS : WireSchema) (fvalToQ : FVal → Option W.Domain) (ansToFVal : (q : W.Domain) → W.Range q → FVal) (qCapOf aCapOf : W.Domain → Nat) (qMax aMax stepPerQ bulkPerQ heapPerQ : Nat) : OracleHandler W :=
  fun qS' aS' qV qCap aCap =>
    if wireSchemaEqb qS' qS && wireSchemaEqb aS' aS then match fvalToQ qV with
      | some q => if qCapOf q ≤ qCap ∧ aCapOf q ≤ aCap ∧ qCap ≤ qMax ∧ aCap ≤ aMax then query (spec := unifSpec + W) (Sum.inr q) >>= fun ans => pure (some (ansToFVal q ans, constCost stepPerQ bulkPerQ heapPerQ)) else pure none
      | none => pure none
    else pure none

theorem mkConstCost_eq_mapAddQ_mkZero {ιW : Type} (W : OracleSpec ιW) (qS aS : WireSchema) (fvalToQ : FVal → Option W.Domain) (ansToFVal : (q : W.Domain) → W.Range q → FVal) (qCapOf aCapOf : W.Domain → Nat) (qMax aMax stepPerQ bulkPerQ heapPerQ : Nat) (qS' aS' : WireSchema) (qV : FVal) {qCap aCap : Nat} (hq : qCap ≤ qMax) (ha : aCap ≤ aMax) :
    mkConstCostOracleHandler W qS aS fvalToQ ansToFVal qCapOf aCapOf qMax aMax stepPerQ bulkPerQ heapPerQ qS' aS' qV qCap aCap =
    Option.map (fun vc => (vc.1, addQCost stepPerQ bulkPerQ heapPerQ vc.2)) <$> mkZeroOracleHandler W qS aS fvalToQ ansToFVal qCapOf aCapOf qS' aS' qV qCap aCap := by
  simp only [mkConstCostOracleHandler, mkZeroOracleHandler]; split_ifs with hS
  · cases fvalToQ qV with
    | none => simp
    | some q =>
        by_cases hC : qCapOf q ≤ qCap ∧ aCapOf q ≤ aCap
        · simp only [hC.1, hC.2, hq, ha, and_self, ↓reduceIte, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Option.map_some, addQCost_unitQ]
        · have hC' : ¬(qCapOf q ≤ qCap ∧ aCapOf q ≤ aCap ∧ qCap ≤ qMax ∧ aCap ≤ aMax) := fun h => hC ⟨h.1, h.2.1⟩; simp [hC, hC']
  · simp

theorem restrict_mkConstCost_eq_mapAddQ_mkZero {ιW : Type} (W : OracleSpec ιW) [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] (ansBW : W.Domain → Nat) (qS aS : WireSchema) (fvalToQ : FVal → Option W.Domain) (ansToFVal : (q : W.Domain) → W.Range q → FVal) (qCapOf aCapOf : W.Domain → Nat) (qMax aMax stepPerQ bulkPerQ heapPerQ : Nat) (qS' aS' : WireSchema) (qV : FVal) {qCap aCap : Nat} (hq : qCap ≤ qMax) (ha : aCap ≤ aMax) :
    restrictOracleHandler ansBW (mkConstCostOracleHandler W qS aS fvalToQ ansToFVal qCapOf aCapOf qMax aMax stepPerQ bulkPerQ heapPerQ) qS' aS' qV qCap aCap =
    Option.map (fun vc => (vc.1, addQCost stepPerQ bulkPerQ heapPerQ vc.2)) <$> restrictOracleHandler ansBW (mkZeroOracleHandler W qS aS fvalToQ ansToFVal qCapOf aCapOf) qS' aS' qV qCap aCap := by
  simp only [restrictOracleHandler, mkConstCost_eq_mapAddQ_mkZero W qS aS fvalToQ ansToFVal qCapOf aCapOf qMax aMax stepPerQ bulkPerQ heapPerQ qS' aS' qV hq ha, simulateQ_map]

theorem wordsFor_mono_anti {w1 w2 b1 b2 : Nat} (hw1 : 1 ≤ w1) (hw : w1 ≤ w2) (hb : b1 ≤ b2) : wordsFor w2 b1 ≤ wordsFor w1 b2 := by
  have hw2pos := Nat.lt_of_lt_of_le hw1 hw; simp only [wordsFor, Nat.ne_of_gt hw1, Nat.ne_of_gt hw2pos, ↓reduceIte]
  rcases Nat.eq_zero_or_pos b2 with rfl | hb2
  · rw [Nat.le_zero.mp hb, Nat.zero_add, Nat.div_eq_of_lt (Nat.sub_lt hw2pos Nat.one_pos)]; exact Nat.zero_le _
  · have hEq : ∀ w, 0 < w → b2 + w - 1 = (b2 - 1) + w := fun w _ => by rw [Nat.add_comm b2 w, Nat.add_sub_assoc hb2, Nat.add_comm]
    exact Nat.le_trans (Nat.div_le_div_right (c := w2) (Nat.sub_le_sub_right (Nat.add_le_add_right hb w2) 1))
      (by rw [hEq w2 hw2pos, Nat.add_div_right _ hw2pos, hEq w1 hw1, Nat.add_div_right _ hw1]; exact Nat.add_le_add_right (Nat.div_le_div_left hw hw1) 1)

theorem decHeapBound_mono (s : WireSchema) {a1 a2 : Nat} (ha : a1 ≤ a2) :
    Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.decHeapBound s a1 ≤ Computational.Proofs.WordRAMVM.FunVM.WireCodecRT.decHeapBound s a2 :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ ha) _

theorem ceilDiv_mul_ge (k d : Nat) (hd : 0 < d) : k ≤ d * ((k + (d - 1)) / d) := by
  have hle : d * ((k + (d - 1)) / d) + (k + (d - 1)) % d ≤ d * ((k + (d - 1)) / d) + (d - 1) := Nat.add_le_add_left (Nat.le_pred_of_lt (Nat.mod_lt _ hd)) _
  rw [Nat.div_add_mod] at hle; exact Nat.le_of_add_le_add_right hle

theorem fits_add_sub_one_of_lt_pow {w k x : Nat} (hk : k + 1 ≤ w) (hx : x < 2 ^ k) : Fits w (x + (w - 1)) := by
  have h2w : 2 ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by calc 2 ^ w = 2 ^ ((w - 1) + 1) := by rw [Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left 1 k) hk)]
    _ = 2 ^ (w - 1) * 2 := Nat.pow_succ _ _
    _ = 2 ^ (w - 1) + 2 ^ (w - 1) := Nat.mul_two _
  show x + (w - 1) < 2 ^ w; rw [h2w]; exact Nat.add_lt_add (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.le_sub_of_add_le hk))) Nat.lt_two_pow_self

/-- Generic `OracleHandlerSoundOnAns` proof for `mkConstCostOracleHandler` over arbitrary `W`. -/
theorem oracleHandlerSoundOnAns_mkConstCost {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {ansBW : W.Domain → Nat}
    {w maxAnsWords stepMult : Nat} {qS aS : WireSchema} {fvalToQ : FVal → Option W.Domain} {qToFVal : W.Domain → FVal}
    {ansToFVal : (q : W.Domain) → W.Range q → FVal} {qCapOf aCapOf : W.Domain → Nat} {qMax aMax stepPerQ bulkPerQ heapPerQ : Nat}
    (hw : 64 ≤ w) (hFvalToQ_eq : ∀ {v q}, fvalToQ v = some q → v = qToFVal q) (hEncQ : ∀ q, encode qS (qToFVal q) = some (BitCodec.encode q))
    (hLenQ : ∀ q, (BitCodec.encode q).length ≤ qCapOf q) (hDecQ : ∀ q, BitCodec.decode (α := W.Domain) (BitCodec.encode q) = some (q, []))
    (hNE : ∀ q, ∃ a : W.Range q, ShortAnsAt W ansBW q a) (hEncA : ∀ q (ans : W.Range q), encode aS (ansToFVal q ans) = some (BitCodec.encode (⟨q, ans⟩ : Σ q' : W.Domain, W.Range q')))
    (hLenA : ∀ q (ans : W.Range q), ShortAnsAt W ansBW q ans → (BitCodec.encode (⟨q, ans⟩ : Σ q' : W.Domain, W.Range q')).length ≤ aCapOf q)
    (hFitR : ∀ q (ans : W.Range q), ShortAnsAt W ansBW q ans → aS.fitsW w → (BitCodec.encode (⟨q, ans⟩ : Σ q' : W.Domain, W.Range q')).length < 2 ^ w → (ansToFVal q ans).fitsW w)
    (hFitQMax : Fits w (qMax + (w - 1))) (hFitAMax : Fits w (aMax + (w - 1))) (hMaxWords : wordsFor 64 aMax ≤ maxAnsWords)
    (hStep : oracleSteps 64 qS aS qMax aMax ≤ stepMult * stepPerQ) (hBulk : wordsFor 64 qMax ≤ bulkPerQ) (hHeap : oracleHeap 64 aS qMax aMax ≤ heapPerQ) :
    OracleHandlerSoundOnAns ansBW w maxAnsWords stepMult (mkConstCostOracleHandler W qS aS fvalToQ ansToFVal qCapOf aCapOf qMax aMax stepPerQ bulkPerQ heapPerQ) := by
  intro qS' aS' qVal qCap aCap _ _ hAS _ _ _ hNoNone _
  have hS : wireSchemaEqb qS' qS = true ∧ wireSchemaEqb aS' aS = true := by
    by_contra h; apply hNoNone
    have hEq : (wireSchemaEqb qS' qS && wireSchemaEqb aS' aS) = false := by cases h1 : wireSchemaEqb qS' qS <;> cases h2 : wireSchemaEqb aS' aS <;> first | rfl | exact absurd ⟨h1, h2⟩ h
    simp [mkConstCostOracleHandler, hEq, supportAnsAt]
  cases wireSchemaEqb_eq _ _ hS.1; cases wireSchemaEqb_eq _ _ hS.2
  cases hfv : fvalToQ qVal with
  | none => exfalso; apply hNoNone; simp [mkConstCostOracleHandler, wireSchemaEqb_refl, hfv, supportAnsAt]
  | some q =>
      have hCap : qCapOf q ≤ qCap ∧ aCapOf q ≤ aCap ∧ qCap ≤ qMax ∧ aCap ≤ aMax := by by_contra hc; apply hNoNone; simp [mkConstCostOracleHandler, wireSchemaEqb_refl, hfv, hc, supportAnsAt]
      rcases hCap with ⟨hqC, haC, hqM, haM⟩
      have hFitA : Fits w (aCap + (w - 1)) := Nat.lt_of_le_of_lt (Nat.add_le_add_right haM (w - 1)) hFitAMax
      refine ⟨BitCodec.encode q, q, [], fun ans => ansToFVal q ans, fun _ => constCost stepPerQ bulkPerQ heapPerQ, hFvalToQ_eq hfv ▸ hEncQ q, Nat.le_trans (hLenQ q) hqC, Nat.lt_of_le_of_lt (Nat.add_le_add_right hqM (w - 1)) hFitQMax, hFitA, hDecQ q, hNE q, ?_, by simp only [mkConstCostOracleHandler, wireSchemaEqb_refl, Bool.and_self, ↓reduceIte, hfv, hqC, haC, hqM, haM, and_self]; rfl⟩
      intro ans hShort; have hLen := Nat.le_trans (hLenA q ans hShort) haC; have hWQ := wordsFor_mono_anti (by decide) hw hqM; have hWA := wordsFor_mono_anti (by decide) hw haM
      have hFitAns := hFitR q ans hShort hAS (Nat.lt_of_le_of_lt hLen (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hFitA))
      exact ⟨hLen, Nat.le_trans (wordsFor_mono_anti (by decide) hw (Nat.le_trans hLen haM)) hMaxWords, [], by simpa using decodeW_encode hFitAns (hEncA q ans) [],
        Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hWQ) 17) (Nat.add_le_add_left (Nat.mul_le_mul_left _ hqM) _)) 8) (Nat.add_le_add_left (Nat.mul_le_mul_left _ haM) _)) hStep,
        Nat.le_trans hWQ hBulk, Nat.le_refl 1, Nat.le_trans (Nat.add_le_add (Nat.add_le_add hWQ hWA) (decHeapBound_mono aS haM)) hHeap⟩

/-- Convenience wrapper for `oracleHandlerSoundOnAns_mkConstCost` when `noNatSchema aS = true`. -/
theorem oracleHandlerSoundOnAns_mkConstCost_noNat {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {ansBW : W.Domain → Nat}
    {w maxAnsWords stepMult : Nat} {qS aS : WireSchema} {fvalToQ : FVal → Option W.Domain} {qToFVal : W.Domain → FVal}
    {ansToFVal : (q : W.Domain) → W.Range q → FVal} {qCapOf aCapOf : W.Domain → Nat} {qMax aMax stepPerQ bulkPerQ heapPerQ : Nat}
    (hw : 64 ≤ w) (hNoNat : noNatSchema aS = true) (hFvalToQ_eq : ∀ {v q}, fvalToQ v = some q → v = qToFVal q) (hEncQ : ∀ q, encode qS (qToFVal q) = some (BitCodec.encode q))
    (hLenQ : ∀ q, (BitCodec.encode q).length ≤ qCapOf q) (hDecQ : ∀ q, BitCodec.decode (α := W.Domain) (BitCodec.encode q) = some (q, []))
    (hNE : ∀ q, ∃ a : W.Range q, ShortAnsAt W ansBW q a) (hEncA : ∀ q (ans : W.Range q), encode aS (ansToFVal q ans) = some (BitCodec.encode (⟨q, ans⟩ : Σ q' : W.Domain, W.Range q')))
    (hLenA : ∀ q (ans : W.Range q), ShortAnsAt W ansBW q ans → (BitCodec.encode (⟨q, ans⟩ : Σ q' : W.Domain, W.Range q')).length ≤ aCapOf q)
    (hFitQMax : Fits w (qMax + (w - 1))) (hFitAMax : Fits w (aMax + (w - 1))) (hMaxWords : wordsFor 64 aMax ≤ maxAnsWords)
    (hStep : oracleSteps 64 qS aS qMax aMax ≤ stepMult * stepPerQ) (hBulk : wordsFor 64 qMax ≤ bulkPerQ) (hHeap : oracleHeap 64 aS qMax aMax ≤ heapPerQ) :
    OracleHandlerSoundOnAns ansBW w maxAnsWords stepMult (mkConstCostOracleHandler W qS aS fvalToQ ansToFVal qCapOf aCapOf qMax aMax stepPerQ bulkPerQ heapPerQ) :=
  oracleHandlerSoundOnAns_mkConstCost hw hFvalToQ_eq hEncQ hLenQ hDecQ hNE hEncA hLenA (fun q ans _ hAS hLt => fitsW_of_encode_noNat hw hNoNat hAS (hEncA q ans) hLt) hFitQMax hFitAMax hMaxWords hStep hBulk hHeap

private noncomputable def unrestrictAnsAt {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {ansBW : W.Domain → Nat}
    (hNE : ∀ q : W.Domain, ∃ a : W.Range q, ShortAnsAt W ansBW q a) : QueryImpl (unifSpec + specAnsAt W ansBW) (OracleComp (unifSpec + W)) where
  toFun
  | .inl u => query (spec := unifSpec + W) (.inl u)
  | .inr q => query (spec := unifSpec + W) (.inr q) >>= fun a => if h : ShortAnsAt W ansBW q a then pure ⟨a, h⟩ else pure ⟨Classical.choose (hNE q), Classical.choose_spec (hNE q)⟩

private theorem simulateQ_restrict_unrestrict {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {ansBW : W.Domain → Nat}
    (hNE : ∀ q : W.Domain, ∃ a : W.Range q, ShortAnsAt W ansBW q a) {α : Type} :
    ∀ m : OracleComp (unifSpec + specAnsAt W ansBW) α, simulateQ (restrictAnsAt (spec := W) ansBW) (simulateQ (unrestrictAnsAt hNE) m) = m := by
  intro m; induction m using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q k ih => cases q with
    | inl u => simp only [simulateQ_bind, simulateQ_query, OracleSpec.query, ih]; show (simulateQ (restrictAnsAt (spec := W) ansBW) (id <$> query (spec := unifSpec + W) (.inl u)) >>= k) = _; simp only [id_map]; rfl
    | inr q =>
        simp only [simulateQ_bind, simulateQ_query, OracleSpec.query, ih]
        have hStep : simulateQ (restrictAnsAt (spec := W) ansBW) (id <$> (query (spec := unifSpec + W) (.inr q) >>= fun a =>
            if h : ShortAnsAt W ansBW q a then pure ⟨a, h⟩ else pure ⟨Classical.choose (hNE q), Classical.choose_spec (hNE q)⟩)) = query (spec := unifSpec + specAnsAt W ansBW) (.inr q) := by
          rw [id_map, simulateQ_bind, show simulateQ (restrictAnsAt (spec := W) ansBW) (query (spec := unifSpec + W) (.inr q)) = Subtype.val <$> query (spec := unifSpec + specAnsAt W ansBW) (.inr q) by simp [restrictAnsAt], map_eq_bind_pure_comp, bind_assoc]
          conv_rhs => rw [← bind_pure (query (spec := unifSpec + specAnsAt W ansBW) (.inr q))]
          congr 1; funext x; simp only [Function.comp_def, pure_bind, x.2, ↓reduceDIte, simulateQ_pure]
        exact congrArg (· >>= k) hStep

/-- Lift a joint distribution over `unifSpec + specAnsAt W ansBW` to `CoupledOnAns ansBW`. -/
theorem coupledOnAns_of_restrict_joint {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {ansBW : W.Domain → Nat}
    (hNE : ∀ q : W.Domain, ∃ a : W.Range q, ShortAnsAt W ansBW q a) {α β : Type} {m1 : OracleComp (unifSpec + W) α} {m2 : OracleComp (unifSpec + W) β} {R : α → β → Prop}
    (j : OracleComp (unifSpec + specAnsAt W ansBW) (α × β)) (h1 : simulateQ (restrictAnsAt (spec := W) ansBW) m1 = Prod.fst <$> j) (h2 : simulateQ (restrictAnsAt (spec := W) ansBW) m2 = Prod.snd <$> j) (hR : ∀ p ∈ support j, R p.1 p.2) :
    CoupledOnAns ansBW m1 m2 R :=
  ⟨simulateQ (unrestrictAnsAt hNE) j, by show simulateQ (restrictAnsAt ansBW) m1 = simulateQ (restrictAnsAt ansBW) (Prod.fst <$> simulateQ (unrestrictAnsAt hNE) j); rw [simulateQ_map, simulateQ_restrict_unrestrict hNE, h1],
   by show simulateQ (restrictAnsAt ansBW) m2 = simulateQ (restrictAnsAt ansBW) (Prod.snd <$> simulateQ (unrestrictAnsAt hNE) j); rw [simulateQ_map, simulateQ_restrict_unrestrict hNE, h2],
   fun p hp => by simp only [supportAnsAt, simulateQ_restrict_unrestrict hNE] at hp; exact hR p hp⟩

/-- Boolean check that every `.call` inside `s` targets a function id `< n`. -/
@[expose] def stmtCallsLt (n : Nat) : FStmt → Bool
  | .seq s1 s2 | .ifTrue _ s1 s2 => stmtCallsLt n s1 && stmtCallsLt n s2 | .whileTrue _ body => stmtCallsLt n body | .call _ fnId _ => decide (fnId < n) | _ => true

theorem stmtCallsLt_of_wf {arities : Array Nat} {w nLocals : Nat} : ∀ {s : FStmt}, s.wf arities w nLocals → stmtCallsLt arities.size s = true
  | .seq s1 s2, h => by rw [Computational.Proofs.WordRAMVM.FunVM.Syntax.FStmt.wf_seq] at h; change stmtCallsLt arities.size s1 && stmtCallsLt arities.size s2 = true; rw [stmtCallsLt_of_wf h.1, stmtCallsLt_of_wf h.2]; rfl
  | .ifTrue _ sT sE, h => by rw [Computational.Proofs.WordRAMVM.FunVM.Syntax.FStmt.wf_ifTrue] at h; change stmtCallsLt arities.size sT && stmtCallsLt arities.size sE = true; rw [stmtCallsLt_of_wf h.2.1, stmtCallsLt_of_wf h.2.2]; rfl
  | .whileTrue _ body, h => by rw [Computational.Proofs.WordRAMVM.FunVM.Syntax.FStmt.wf_whileTrue] at h; change stmtCallsLt arities.size body = true; exact stmtCallsLt_of_wf h.2
  | .call _ fnId _, h => by simp only [Computational.Proofs.WordRAMVM.FunVM.Syntax.FStmt.wf, Computational.Proofs.WordRAMVM.FunVM.Syntax.FStmt.wfMeta] at h; rcases h.2 with ⟨_, hAr, _⟩; exact decide_eq_true (by by_contra hc; exact Option.some_ne_none _ (hAr.symm.trans (Array.getElem?_eq_none (Nat.le_of_not_lt hc))))
  | .skip, _ | .mov .., _ | .constUnit _, _ | .constBool .., _ | .constNat .., _ | .constBytesLit .., _ | .constZeroBytes .., _ | .natOp .., _ | .boolNot .., _ | .mkTuple .., _ | .getField .., _ | .setField .., _ | .mkTag .., _ | .getTag .., _ | .getPay .., _ | .mkNil _, _ | .mkCons .., _ | .isNil .., _ | .head .., _ | .tail .., _ | .bytesLen .., _ | .bytesEq .., _ | .bytesLt .., _ | .bytesConcat .., _ | .bytesSlice .., _ | .bytesXor .., _ | .bytesAt .., _ | .bytesOfByte .., _ | .randBytes .., _ | .oracle .., _ => rfl

/-- Appending extra functions `p2` to a closed prefix `p1` preserves `evalFStmt` identically. -/
theorem evalFStmt_append_prefix {ι : Type} {W : OracleSpec ι} (oracleSem : OracleHandler W) {p1 p2 : FProg} (hWF : ∀ (i : Nat) (hi : i < Array.size p1), stmtCallsLt (Array.size p1) (p1[i]'hi).body = true) :
    ∀ (fuel : Nat) (s : FStmt) (env : FEnv), stmtCallsLt (Array.size p1) s = true → evalFStmt oracleSem (p1 ++ p2) fuel s env = evalFStmt oracleSem p1 fuel s env := by
  have hStep : ∀ (rec1 rec2 : FStmt → FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost))), (∀ s e, stmtCallsLt (Array.size p1) s = true → rec2 s e = rec1 s e) →
      ∀ (s : FStmt) (env : FEnv), stmtCallsLt (Array.size p1) s = true → evalFStmtStep oracleSem (p1 ++ p2) rec2 s env = evalFStmtStep oracleSem p1 rec1 s env := by
    intro rec1 rec2 hR s; induction s with
    | seq _ _ ih1 ih2 => intro env hs; have hs := Bool.and_eq_true _ _ |>.mp hs; simp only [evalFStmtStep, ih1 env hs.1]; congr 1; funext p; simp [ih2 p.1 hs.2]
    | ifTrue c _ _ ihT ihE => intro env hs; have hs := Bool.and_eq_true _ _ |>.mp hs; simp only [evalFStmtStep]; cases env c with | bool b => cases b <;> simp [ihT env hs.1, ihE env hs.2] | _ => rfl
    | whileTrue c body _ => intro env hs; change stmtCallsLt (Array.size p1) body = true at hs; simp only [evalFStmtStep]; cases env c with | bool b => (cases b with | false => rfl | true => dsimp only; rw [hR body env hs]; congr 1; funext p; simp [hR (.whileTrue c body) p.1 hs]) | _ => rfl
    | call _ fnId _ => intro env hs; have hs : fnId < Array.size p1 := of_decide_eq_true hs; simp only [evalFStmtStep, Array.getElem?_append_left hs, Array.getElem?_eq_getElem hs]; split_ifs; { rw [hR (p1[fnId]'hs).body _ (hWF fnId hs)] }; { rfl }
    | _ => intro _ _; rfl
  intro fuel; induction fuel with
  | zero => intro s env hs; exact hStep _ _ (fun _ _ _ => rfl) s env hs
  | succ _ ih => intro s env hs; exact hStep _ _ (fun s' e' hs' => ih s' e' hs') s env hs

/-! ## 2. Value Typing, Parameterized `StaticCfg`, & Finite-Kind Static Checker -/

mutual
/-- All `.nat` and `.tagged` tag numbers inside `v` are `≤ B` (no byte-length cap). -/
@[expose] def FValNatOnly (B : Nat) : FVal → Prop
  | .unit | .bool _ | .bytes _ => True | .nat k => k ≤ B | .tuple vs | .list vs => FValNatOnlyList B vs | .tagged t v => t ≤ B ∧ FValNatOnly B v
@[expose] def FValNatOnlyList (B : Nat) : List FVal → Prop | [] => True | v :: vs => FValNatOnly B v ∧ FValNatOnlyList B vs
end

mutual
/-- All `.nat`/tag numbers inside `v` are `≤ B` and all `.bytes` lengths are `≤ M`. -/
@[expose] def FValSmall (B M : Nat) : FVal → Prop
  | .unit | .bool _ => True | .nat k => k ≤ B | .bytes bs => bs.length ≤ M | .tagged t v => t ≤ B ∧ FValSmall B M v | .list xs | .tuple xs => FValSmallList B M xs
@[expose] def FValSmallList (B M : Nat) : List FVal → Prop | [] => True | v :: vs => FValSmall B M v ∧ FValSmallList B M vs
end

/-- Well-formed AVL tree representation with height `≤ min H B` and `FValSmall B M` values. -/
@[expose] def AvlValOk (B M H : Nat) (v : FVal) : Prop := ∃ t : AvlTree, v = t.toFVal ∧ t.wf ∧ t.height ≤ H ∧ t.height ≤ B ∧ t.AllKV (fun _ val => FValSmall B M val)
/-- Field-wise invariant on a VM state tuple whose `isAvlField i = true` slots hold `AvlValOk` and others hold `FValSmall`. -/
@[expose] def FValStateFields (isAvlField : Nat → Bool) (B M H : Nat) : Nat → List FVal → Prop
  | _, [] => True | i, v :: vs => (if isAvlField i then AvlValOk B M H v else FValSmall B M v) ∧ FValStateFields isAvlField B M H (i + 1) vs
/-- VM state tuple of arity `stateArity` with AVL slots selected by `isAvlField`. -/
@[expose] def FValVmState (stateArity : Nat) (isAvlField : Nat → Bool) (B M H : Nat) (v : FVal) : Prop := ∃ vs, v = .tuple vs ∧ vs.length = stateArity ∧ FValStateFields isAvlField B M H 0 vs
/-- Pair `.tuple [vs, s]` of a VM state and a small value (`Driver1`/`Driver2` return). -/
@[expose] def FValPairVmSmall (stateArity : Nat) (isAvlField : Nat → Bool) (B M H : Nat) (v : FVal) : Prop := ∃ vs s, v = .tuple [vs, s] ∧ FValVmState stateArity isAvlField B M H vs ∧ FValSmall B M s
/-- Tagged `pairVmSmall` with tag `≤ B`. -/
@[expose] def FValTaggedPairVm (stateArity : Nat) (isAvlField : Nat → Bool) (B M H : Nat) (v : FVal) : Prop := ∃ t p, t ≤ B ∧ v = .tagged t p ∧ FValPairVmSmall stateArity isAvlField B M H p
/-- `Driver2` `handle1` return: tag `0` carries `pairVmSmall`, non-zero tag carries `small`. -/
@[expose] def FValResumeRet (stateArity : Nat) (isAvlField : Nat → Bool) (B M H : Nat) (v : FVal) : Prop := ∃ t p, t ≤ B ∧ v = .tagged t p ∧ (t = 0 → FValPairVmSmall stateArity isAvlField B M H p) ∧ (t ≠ 0 → FValSmall B M p)
/-- RO evaluation pair `.tuple [key, avlTree]`. -/
@[expose] def FValRoPair (B M H : Nat) (v : FVal) : Prop := ∃ k t, v = .tuple [k, t] ∧ FValSmall B M k ∧ AvlValOk B M H t
/-- Unwrapped oracle response payload `.tuple [qPay, ans]` with `FValNatOnly B qPay` and `FValSmall B M ans`. -/
@[expose] def FValOracleRespPay (B M : Nat) (v : FVal) : Prop := ∃ qPay ans, v = .tuple [qPay, ans] ∧ FValNatOnly B qPay ∧ FValSmall B M ans
/-- 1-layer tagged oracle response (e.g. `primSpec`). -/
@[expose] def FValOracleResp1 (B M : Nat) (v : FVal) : Prop := ∃ t p, t ≤ B ∧ v = .tagged t p ∧ FValOracleRespPay B M p
/-- 2-layer tagged oracle response (e.g. `primSpec + sigAndDdhSpec`). -/
@[expose] def FValOracleResp2 (B M : Nat) (v : FVal) : Prop := ∃ t p, t ≤ B ∧ v = .tagged t p ∧ FValOracleResp1 B M p

mutual
theorem fvalNatOnly_mono {B1 B2 : Nat} (hB : B1 ≤ B2) : ∀ v, FValNatOnly B1 v → FValNatOnly B2 v
  | .unit, _ | .bool _, _ | .bytes _, _ => trivial | .nat _, h => Nat.le_trans h hB | .tuple vs, h | .list vs, h => fvalNatOnlyList_mono hB vs h | .tagged _ v, ⟨ht, hv⟩ => ⟨Nat.le_trans ht hB, fvalNatOnly_mono hB v hv⟩
theorem fvalNatOnlyList_mono {B1 B2 : Nat} (hB : B1 ≤ B2) : ∀ vs, FValNatOnlyList B1 vs → FValNatOnlyList B2 vs
  | [], _ => trivial | v :: vs, ⟨h1, h2⟩ => ⟨fvalNatOnly_mono hB v h1, fvalNatOnlyList_mono hB vs h2⟩
end

mutual
theorem fvalSmall_mono {B1 B2 M1 M2 : Nat} (hB : B1 ≤ B2) (hM : M1 ≤ M2) : ∀ v, FValSmall B1 M1 v → FValSmall B2 M2 v
  | .unit, _ | .bool _, _ => trivial | .nat _, h => Nat.le_trans h hB | .bytes _, h => Nat.le_trans h hM | .tagged _ v, ⟨ht, hv⟩ => ⟨Nat.le_trans ht hB, fvalSmall_mono hB hM v hv⟩ | .list xs, h | .tuple xs, h => fvalSmallList_mono hB hM xs h
theorem fvalSmallList_mono {B1 B2 M1 M2 : Nat} (hB : B1 ≤ B2) (hM : M1 ≤ M2) : ∀ vs, FValSmallList B1 M1 vs → FValSmallList B2 M2 vs
  | [], _ => trivial | v :: vs, ⟨h1, h2⟩ => ⟨fvalSmall_mono hB hM v h1, fvalSmallList_mono hB hM vs h2⟩
end

mutual
theorem fvalSmall_to_natOnly {B M : Nat} : ∀ v, FValSmall B M v → FValNatOnly B v
  | .unit, _ | .bool _, _ | .bytes _, _ => trivial | .nat _, h => h | .tagged _ v, ⟨ht, hv⟩ => ⟨ht, fvalSmall_to_natOnly v hv⟩ | .list xs, h | .tuple xs, h => fvalSmallList_to_natOnly xs h
theorem fvalSmallList_to_natOnly {B M : Nat} : ∀ vs, FValSmallList B M vs → FValNatOnlyList B vs
  | [], _ => trivial | v :: vs, ⟨h1, h2⟩ => ⟨fvalSmall_to_natOnly v h1, fvalSmallList_to_natOnly vs h2⟩
end

mutual
/-- Reset the `Nat`/tag cap `B'` down to `B0` inside `FValSmall` given `FValNatOnly B0`. -/
theorem fvalSmall_of_natOnly {B0 B' M : Nat} : ∀ {v : FVal}, FValNatOnly B0 v → FValSmall B' M v → FValSmall B0 M v
  | .unit, _, _ | .bool _, _, _ => trivial | .nat _, hN, _ => hN | .bytes _, _, hS => hS | .tagged _ _, hN, hS => ⟨hN.1, fvalSmall_of_natOnly hN.2 hS.2⟩ | .list _, hN, hS | .tuple _, hN, hS => fvalSmallList_of_natOnly hN hS
theorem fvalSmallList_of_natOnly {B0 B' M : Nat} : ∀ {vs : List FVal}, FValNatOnlyList B0 vs → FValSmallList B' M vs → FValSmallList B0 M vs
  | [], _, _ => trivial | _ :: _, hN, hS => ⟨fvalSmall_of_natOnly hN.1 hS.1, fvalSmallList_of_natOnly hN.2 hS.2⟩
end

theorem avlTree_toFVal_inj : ∀ {t1 t2 : AvlTree}, t1.toFVal = t2.toFVal → t1 = t2
  | .empty, .empty, _ => rfl | .empty, .node .., h | .node .., .empty, h => by simp [AvlTree.toFVal] at h
  | .node .., .node .., h => by simp only [AvlTree.toFVal, FVal.tagged.injEq, FVal.tuple.injEq, List.cons.injEq, FVal.nat.injEq, FVal.bytes.injEq, true_and, and_true] at h; rcases h with ⟨rfl, rfl, rfl, hl, hr⟩; rw [avlTree_toFVal_inj hl, avlTree_toFVal_inj hr]

private theorem allKV_reset {B0 B' M : Nat} : ∀ {t : AvlTree}, t.AllKV (fun _ val => FValSmall B' M val) → t.AllKV (fun _ val => FValNatOnly B0 val) → t.AllKV (fun _ val => FValSmall B0 M val)
  | .empty, _, _ => trivial | .node .., hS, hN => ⟨fvalSmall_of_natOnly hN.1 hS.1, allKV_reset hS.2.1 hN.2.1, allKV_reset hS.2.2 hN.2.2⟩

theorem avlValOk_of_natOnly {B0 B' M H0 H' : Nat} {v : FVal} (hAvl : AvlValOk B' M H' v) (hH : ∀ t : AvlTree, v = t.toFVal → t.height ≤ H0 ∧ t.height ≤ B0 ∧ t.AllKV (fun _ val => FValNatOnly B0 val)) : AvlValOk B0 M H0 v := by
  rcases hAvl with ⟨t, rfl, hwf, _, _, hkv⟩; obtain ⟨hh, hb, hn⟩ := hH t rfl; exact ⟨t, rfl, hwf, hh, hb, allKV_reset hkv hn⟩

private theorem fvalStateFields_of_natOnly {isAvlField : Nat → Bool} {B0 B' M H0 H' : Nat} :
    ∀ {i : Nat} {vs : List FVal}, FValStateFields isAvlField B' M H' i vs → FValNatOnlyList B0 vs →
      (∀ (j : Nat) (t : AvlTree), isAvlField (i + j) = true → vs[j]? = some t.toFVal → t.height ≤ H0 ∧ t.height ≤ B0 ∧ t.AllKV (fun _ val => FValNatOnly B0 val)) → FValStateFields isAvlField B0 M H0 i vs
  | _, [], _, _, _ => trivial
  | i, _ :: _, hT, hN, hH => by
      dsimp only [FValStateFields] at hT ⊢
      refine ⟨?_, fvalStateFields_of_natOnly hT.2 hN.2 (fun j t hAvl hget => hH (j + 1) t ((show i + (j + 1) = (i + 1) + j by rw [Nat.add_assoc, Nat.add_comm j 1]) ▸ hAvl) (by simpa using hget))⟩
      cases hi : isAvlField i with
      | true => simp only [hi, ↓reduceIte] at hT ⊢; exact avlValOk_of_natOnly hT.1 (fun t ht => hH 0 t (by rw [Nat.add_zero]; exact hi) (by simp [ht]))
      | false => simp only [hi, Bool.false_eq_true, ↓reduceIte] at hT ⊢; exact fvalSmall_of_natOnly hN.1 hT.1

theorem fvalVmState_of_natOnly {stateArity : Nat} {isAvlField : Nat → Bool} {B0 B' M H0 H' : Nat} {v : FVal} (hVm : FValVmState stateArity isAvlField B' M H' v) (hNat : FValNatOnly B0 v)
    (hH : ∀ vs, v = .tuple vs → ∀ (j : Nat) (t : AvlTree), isAvlField j = true → vs[j]? = some t.toFVal → t.height ≤ H0 ∧ t.height ≤ B0 ∧ t.AllKV (fun _ val => FValNatOnly B0 val)) : FValVmState stateArity isAvlField B0 M H0 v := by
  rcases hVm with ⟨vs, rfl, hlen, hT⟩; exact ⟨vs, rfl, hlen, fvalStateFields_of_natOnly hT hNat (fun j t hAvl hg => hH vs rfl j t (by simpa [Nat.zero_add] using hAvl) hg)⟩

private theorem avlTree_toFVal_natOnly {B M : Nat} (hB1 : 1 ≤ B) : ∀ t : AvlTree, t.wf → t.height ≤ B → t.AllKV (fun _ val => FValSmall B M val) → FValNatOnly B t.toFVal
  | .empty, _, _, _ => ⟨Nat.zero_le _, trivial⟩
  | .node _ _ h l r, ⟨hlw, hrw, _, _, hheq, _, _⟩, hH, ⟨hv, hlk, hrk⟩ => by
      change h ≤ B at hH
      exact ⟨hB1, trivial, fvalSmall_to_natOnly _ hv, hH, avlTree_toFVal_natOnly hB1 l hlw (Nat.le_trans (hheq ▸ Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_left _ 1)) hH) hlk,
        avlTree_toFVal_natOnly hB1 r hrw (Nat.le_trans (hheq ▸ Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_left _ 1)) hH) hrk, trivial⟩

theorem avlValOk_mono {B1 B2 M H1 H2 : Nat} (hB : B1 ≤ B2) (hH : H1 ≤ H2) {v : FVal} (h : AvlValOk B1 M H1 v) : AvlValOk B2 M H2 v := by
  rcases h with ⟨t, rfl, hwf, hh, hb, hkv⟩; exact ⟨t, rfl, hwf, Nat.le_trans hh hH, Nat.le_trans hb hB, AvlTree.AllKV.mono hkv fun _ _ hv => fvalSmall_mono hB (Nat.le_refl _) _ hv⟩

private theorem fvalStateFields_mono {isAvlField : Nat → Bool} {B1 B2 M H1 H2 : Nat} (hB : B1 ≤ B2) (hH : H1 ≤ H2) : ∀ i vs, FValStateFields isAvlField B1 M H1 i vs → FValStateFields isAvlField B2 M H2 i vs
  | _, [], _ => trivial
  | i, v :: vs, ⟨h1, h2⟩ => ⟨by cases hi : isAvlField i with | true => simp only [hi, ↓reduceIte] at h1 ⊢; exact avlValOk_mono hB hH h1 | false => simp only [hi, Bool.false_eq_true, ↓reduceIte] at h1 ⊢; exact fvalSmall_mono hB (Nat.le_refl _) v h1, fvalStateFields_mono hB hH (i + 1) vs h2⟩

private theorem fvalStateFields_to_natOnly {isAvlField : Nat → Bool} {B M H : Nat} (hB1 : 1 ≤ B) : ∀ i vs, FValStateFields isAvlField B M H i vs → FValNatOnlyList B vs
  | _, [], _ => trivial
  | i, v :: vs, ⟨h1, h2⟩ => ⟨by cases hi : isAvlField i with | true => simp only [hi, ↓reduceIte] at h1; rcases h1 with ⟨t, rfl, hwf, _, hb, hkv⟩; exact avlTree_toFVal_natOnly hB1 t hwf hb hkv | false => simp only [hi, Bool.false_eq_true, ↓reduceIte] at h1; exact fvalSmall_to_natOnly v h1, fvalStateFields_to_natOnly hB1 (i + 1) vs h2⟩

theorem fvalVmState_mono {stateArity : Nat} {isAvlField : Nat → Bool} {B1 B2 M H1 H2 : Nat} (hB : B1 ≤ B2) (hH : H1 ≤ H2) {v : FVal} (h : FValVmState stateArity isAvlField B1 M H1 v) : FValVmState stateArity isAvlField B2 M H2 v := by
  rcases h with ⟨vs, rfl, hlen, hF⟩; exact ⟨vs, rfl, hlen, fvalStateFields_mono hB hH 0 vs hF⟩

theorem fvalPairVmSmall_mono {stateArity : Nat} {isAvlField : Nat → Bool} {B1 B2 M H1 H2 : Nat} (hB : B1 ≤ B2) (hH : H1 ≤ H2) {v : FVal} (h : FValPairVmSmall stateArity isAvlField B1 M H1 v) : FValPairVmSmall stateArity isAvlField B2 M H2 v := by
  rcases h with ⟨vs, s, rfl, hvs, hs⟩; exact ⟨vs, s, rfl, fvalVmState_mono hB hH hvs, fvalSmall_mono hB (Nat.le_refl _) s hs⟩

/-- Finite abstract value-kind lattice (zero dependent `Nat` indices for fast kernel reduction). -/
inductive VKind : Type where
  | tag0Unit | tagNzSmall | small | plus1 | avl | roPair | vmState | pairVmSmall | tag0PairVm | taggedPairVm
  | resumeRet | oracleResp2 | oracleResp1 | oracleRespPay | big

noncomputable section StaticCheckerDefs

@[expose] def VKind.tag : VKind → Nat
  | .tag0Unit => 0 | .tagNzSmall => 1 | .small => 2 | .plus1 => 3 | .avl => 4 | .roPair => 5 | .vmState => 6 | .pairVmSmall => 7
  | .tag0PairVm => 8 | .taggedPairVm => 9 | .resumeRet => 10 | .oracleResp2 => 11 | .oracleResp1 => 12 | .oracleRespPay => 13 | .big => 14

@[expose] def VKind.ofTag : Nat → VKind
  | 0 => .tag0Unit | 1 => .tagNzSmall | 2 => .small | 3 => .plus1 | 4 => .avl | 5 => .roPair | 6 => .vmState | 7 => .pairVmSmall
  | 8 => .tag0PairVm | 9 => .taggedPairVm | 10 => .resumeRet | 11 => .oracleResp2 | 12 => .oracleResp1 | 13 => .oracleRespPay | _ => .big

@[expose] def VKind.isSmall : VKind → Bool | .tag0Unit | .tagNzSmall | .small => true | _ => false
@[expose] def VKind.isPlus1 : VKind → Bool | .tag0Unit | .tagNzSmall | .small | .plus1 => true | _ => false
@[expose] def VKind.isAvl : VKind → Bool | .tag0Unit | .avl => true | _ => false
@[expose] def VKind.isTaggedPairVm : VKind → Bool | .tag0PairVm | .taggedPairVm => true | _ => false
@[expose] def VKind.isResumeRet : VKind → Bool | .tagNzSmall | .tag0PairVm | .resumeRet => true | _ => false

@[expose] def VKind.le (a b : VKind) : Bool := match b with
  | .big => true | .small => a.isSmall | .plus1 => a.isPlus1 | .avl => a.isAvl
  | .taggedPairVm => a.isTaggedPairVm | .resumeRet => a.isResumeRet | _ => Nat.beq a.tag b.tag

@[expose] def VKind.join (a b : VKind) : VKind :=
  if Nat.beq a.tag b.tag then a else if a.isSmall && b.isSmall then .small else if a.isAvl && b.isAvl then .avl
  else if a.isTaggedPairVm && b.isTaggedPairVm then .taggedPairVm else if a.isResumeRet && b.isResumeRet then .resumeRet
  else if a.isPlus1 && b.isPlus1 then .plus1 else .big

@[expose] def natMax (a b : Nat) : Nat := if Nat.ble a b then b else a
@[expose] def natMin (a b : Nat) : Nat := if Nat.ble a b then a else b
@[expose] def optNatLe : Option Nat → Option Nat → Bool | _, none => true | some a, some b => Nat.ble a b | none, some _ => false
@[expose] def optNatJoin : Option Nat → Option Nat → Option Nat | some a, some b => some (natMax a b) | _, _ => none
@[expose] def linCapLe : Option (Nat × Nat) → Option (Nat × Nat) → Bool | _, none => true | some (a1, b1), some (a2, b2) => Nat.ble a1 a2 && Nat.ble b1 b2 | none, some _ => false
@[expose] def linCapJoin : Option (Nat × Nat) → Option (Nat × Nat) → Option (Nat × Nat) | some (a1, b1), some (a2, b2) => some (natMax a1 a2, natMax b1 b2) | _, _ => none

/-- Abstract register descriptor tracking value kind, small-constant/bytes flags, tag bounds, and linear cap `a * (M + 1) + b`. -/
structure AReg where
  kind : VKind
  smallNat : Bool := false
  natLeM : Bool := false
  isZero : Bool := false
  isBytesTag : Bool := false
  isUnit : Bool := false
  isOneByte : Bool := false
  isBytes : Bool := false
  tagMax : Option Nat := none
  payTagMax : Option Nat := none
  bytesTagIsBytes : Bool := false
  linCap : Option (Nat × Nat) := none
@[expose] def AReg.ofKind (k : VKind) : AReg := { kind := k }
@[expose] def AReg.defSmall : AReg := { kind := .small }
@[expose] def AReg.defBig : AReg := { kind := .big }
@[expose] def AReg.bigBytes : AReg := { kind := .big, isBytes := true }
@[expose] def AReg.smallBytes : AReg := { kind := .small, isBytes := true }
@[expose] def AReg.plus1Bytes : AReg := { kind := .plus1, isBytes := true }
@[expose] def AReg.le (a b : AReg) : Bool :=
  a.kind.le b.kind && (!b.smallNat || a.smallNat) && (!b.natLeM || a.natLeM) && (!b.isZero || a.isZero) && (!b.isBytesTag || a.isBytesTag) && (!b.isUnit || a.isUnit) && (!b.isOneByte || a.isOneByte) && (!b.isBytes || a.isBytes) && optNatLe a.tagMax b.tagMax && optNatLe a.payTagMax b.payTagMax && (!b.bytesTagIsBytes || a.bytesTagIsBytes) && linCapLe a.linCap b.linCap
@[expose] def AReg.join (a b : AReg) : AReg :=
  { kind := a.kind.join b.kind, smallNat := a.smallNat && b.smallNat, natLeM := a.natLeM && b.natLeM, isZero := a.isZero && b.isZero, isBytesTag := a.isBytesTag && b.isBytesTag, isUnit := a.isUnit && b.isUnit, isOneByte := a.isOneByte && b.isOneByte, isBytes := a.isBytes && b.isBytes, tagMax := optNatJoin a.tagMax b.tagMax, payTagMax := optNatJoin a.payTagMax b.payTagMax, bytesTagIsBytes := a.bytesTagIsBytes && b.bytesTagIsBytes, linCap := linCapJoin a.linCap b.linCap }
/-- Abstract local-variable state with relational tag/payload tracking for `ifTrue` refinement. -/
structure AState where
  regs : List AReg
  tagOf : List (FVar × FVar) := []
  payOf : List (FVar × FVar) := []
  tagZero : List (FVar × FVar) := []
  tagBytes : List (FVar × FVar) := []
abbrev AState.length (st : AState) : Nat := st.regs.length
@[expose] def getRegList : List AReg → Nat → AReg | [], _ => AReg.defBig | a :: _, 0 => a | _ :: as, r + 1 => getRegList as r
@[expose] def getReg (st : AState) (r : Nat) : AReg := getRegList st.regs r
@[expose] def lookupPair : List (FVar × FVar) → FVar → Option FVar | [], _ => none | (r, x) :: ps, k => if Nat.beq r k then some x else lookupPair ps k
@[expose] def clearPairs (d : FVar) : List (FVar × FVar) → List (FVar × FVar) | [] => [] | (r, x) :: ps => if Nat.beq r d || Nat.beq x d then clearPairs d ps else (r, x) :: clearPairs d ps
@[expose] def addPairOpt (d : FVar) (ox : Option FVar) (ps : List (FVar × FVar)) : List (FVar × FVar) := match ox with | none => ps | some x => if Nat.beq x d then ps else (d, x) :: ps
@[expose] def memPair (r x : FVar) : List (FVar × FVar) → Bool | [] => false | (r', x') :: ps => (Nat.beq r r' && Nat.beq x x') || memPair r x ps
@[expose] def subsetPairs (qs : List (FVar × FVar)) : List (FVar × FVar) → Bool | [] => true | (r, x) :: ps => memPair r x qs && subsetPairs qs ps
@[expose] def interPairs : List (FVar × FVar) → List (FVar × FVar) → List (FVar × FVar) | [], _ | _, [] => [] | (r, x) :: ps, qs => if memPair r x qs then (r, x) :: interPairs ps qs else interPairs ps qs
inductive RefUpd : Type where | none | mov (src : FVar) | tagOf (src : FVar) | payOf (src : FVar) | tagVars (tz tb : Option FVar)
structure AtomRes where
  dst : FVar
  reg : AReg
  ref : RefUpd := .none
  usedRo : Nat := 0
@[expose] def setReg (st : AState) (r : FVar) (v : AReg) (u : RefUpd := .none) : AState :=
  let regs' := st.regs.set r v; let t0 := clearPairs r st.tagOf; let p0 := clearPairs r st.payOf; let z0 := clearPairs r st.tagZero; let b0 := clearPairs r st.tagBytes
  match u with
  | .none => ⟨regs', t0, p0, z0, b0⟩
  | .mov src => ⟨regs', addPairOpt r (lookupPair st.tagOf src) t0, addPairOpt r (lookupPair st.payOf src) p0, addPairOpt r (lookupPair st.tagZero src) z0, addPairOpt r (lookupPair st.tagBytes src) b0⟩
  | .tagOf src => ⟨regs', addPairOpt r (some src) t0, p0, z0, b0⟩ | .payOf src => ⟨regs', t0, addPairOpt r (some src) p0, z0, b0⟩ | .tagVars tz tb => ⟨regs', t0, p0, addPairOpt r tz z0, addPairOpt r tb b0⟩
@[expose] def leRegs : List AReg → List AReg → Bool | [], [] => true | a :: as, b :: bs => a.le b && leRegs as bs | _, _ => false
@[expose] def leState (a b : AState) : Bool := leRegs a.regs b.regs && subsetPairs a.tagOf b.tagOf && subsetPairs a.payOf b.payOf && subsetPairs a.tagZero b.tagZero && subsetPairs a.tagBytes b.tagBytes
@[expose] def joinRegs : List AReg → List AReg → List AReg | [], _ | _, [] => [] | a :: as, b :: bs => a.join b :: joinRegs as bs
@[expose] def joinState (a b : AState) : AState := ⟨joinRegs a.regs b.regs, interPairs a.tagOf b.tagOf, interPairs a.payOf b.payOf, interPairs a.tagZero b.tagZero, interPairs a.tagBytes b.tagBytes⟩
/-- Computable configuration for the generic static safety & oracle-transfer checker.
    Zero `Prop` fields so `checkListAux cfg 0 progList0 = true` reduces by `rfl`. -/
structure StaticCfg where
  stateArity : Nat := 15
  isAvlField : Nat → Bool := fun _ => false
  hasAvl : Bool := false
  avlBaseId : Nat := 0
  bytesTag : Nat := 9
  maxTag : Nat := 19
  maxSmallAdd : Nat := 2
  constNatMax : Nat := 4294967296
  constBytesMax : Nat := 64
  randBytesMax : Nat := 64
  constLinCapMax : Nat := 131072
  maxLinA : Nat := 45
  maxLinB : Nat := 131392
  oracleMaxAQ : Nat := 45
  oracleMaxBQ : Nat := 320
  oracleMaxAA : Nat := 45
  oracleMaxBA : Nat := 131392
  oracleRetReg : WireSchema → WireSchema → AReg → Option AReg
  isGenericFnId : Nat → Bool
  isLeafFnId : Nat → Bool := fun _ => false
  fnArgReg : Nat → Nat → AReg
  fnRetReg : Nat → AReg
  fnRoBudget : Nat → Nat := fun _ => 0
  fnStaticDepth : Nat → Nat := fun _ => 0

@[expose] def StaticCfg.stepInc (cfg : StaticCfg) : Nat := max 1 cfg.maxSmallAdd
@[expose] def StaticCfg.minM (cfg : StaticCfg) : Nat := max 1 (max cfg.constBytesMax cfg.randBytesMax)
@[expose] def StaticCfg.minB0 (cfg : StaticCfg) (M : Nat) : Nat := max (max 255 (max cfg.constNatMax cfg.maxTag)) (max (M + 1) (cfg.maxLinA * (M + 1) + cfg.maxLinB))
@[expose] def StaticCfg.oracleQMax (cfg : StaticCfg) (M : Nat) : Nat := cfg.oracleMaxAQ * (M + 1) + cfg.oracleMaxBQ
@[expose] def StaticCfg.oracleAMax (cfg : StaticCfg) (M : Nat) : Nat := cfg.oracleMaxAA * (M + 1) + cfg.oracleMaxBA
/-- Recognizes a neutral placeholder constant `k0` safe for `StmtRefines.constNat` substitution. -/
@[expose] def StaticCfg.isPlaceholderConst (cfg : StaticCfg) (k0 : Nat) : Bool :=
  Nat.ble k0 cfg.constNatMax && !Nat.ble k0 cfg.maxSmallAdd && !Nat.ble k0 cfg.constBytesMax && !Nat.beq k0 0 && !Nat.beq k0 cfg.bytesTag && !Nat.ble k0 cfg.constLinCapMax
@[expose] def StaticCfg.isAvlGet (cfg : StaticCfg) (fnId : Nat) : Bool := cfg.hasAvl && Nat.beq fnId (cfg.avlBaseId + 3)
@[expose] def StaticCfg.isAvlInsert (cfg : StaticCfg) (fnId : Nat) : Bool := cfg.hasAvl && Nat.beq fnId (cfg.avlBaseId + 4)
@[expose] def StaticCfg.effFnArgReg (cfg : StaticCfg) (fnId i : Nat) : AReg :=
  if cfg.isAvlGet fnId || cfg.isAvlInsert fnId then if Nat.beq i 0 then AReg.ofKind .avl else if Nat.beq i 1 then AReg.bigBytes else AReg.defSmall else cfg.fnArgReg fnId i
@[expose] def StaticCfg.effFnRetReg (cfg : StaticCfg) (fnId : Nat) : AReg :=
  if cfg.isAvlGet fnId then AReg.defSmall else if cfg.isAvlInsert fnId then AReg.ofKind .avl else cfg.fnRetReg fnId
@[expose] def StaticCfg.effFnRoBudget (cfg : StaticCfg) (fnId : Nat) : Nat :=
  if cfg.isAvlGet fnId then 0 else if cfg.isAvlInsert fnId then 1 else cfg.fnRoBudget fnId
@[expose] def StaticCfg.effFnStaticDepth (cfg : StaticCfg) (fnId : Nat) : Nat :=
  if cfg.isAvlGet fnId then 0 else if cfg.isAvlInsert fnId then 3 else cfg.fnStaticDepth fnId

/-- Required call-stack depth for a statement with static depth `d`, AVL height `H`, and RO budget `ro`. -/
@[expose] def needCallDepth (H ro d : Nat) : Nat := if ro = 0 then d else H + (ro - 1) + d

@[expose] def checkCallArgs (cfg : StaticCfg) (st : AState) (fnId : Nat) : Nat → List FVar → Bool
  | _, [] => true | i, a :: as => (getReg st a).le (cfg.effFnArgReg fnId i) && checkCallArgs cfg st fnId (i + 1) as

@[expose] def checkStateTuple (cfg : StaticCfg) (st : AState) : Nat → List FVar → Bool
  | _, [] => true | i, a :: as => (if cfg.isAvlField i then (getReg st a).kind.isAvl else (getReg st a).kind.isSmall) && checkStateTuple cfg st (i + 1) as

@[expose] def allSmall (st : AState) : List FVar → Bool | [] => true | a :: as => (getReg st a).kind.isSmall && allSmall st as

@[expose] def stepAtomNatOp (cfg : StaticCfg) (d : FVar) (op : FBinOp) (a b : FVar) (st : AState) : Option AtomRes :=
  match op with
  | .eq => let toA := lookupPair st.tagOf a; let rb := getReg st b
      some { dst := d, reg := AReg.defSmall, ref := .tagVars (match toA, rb.isZero with | some x, true => some x | _, _ => none) (match toA, rb.isBytesTag with | some x, true => some x | _, _ => none) }
  | .lt | .le => some { dst := d, reg := AReg.defSmall }
  | .sub | .mod | .div => some { dst := d, reg := { kind := .small, natLeM := (getReg st a).natLeM } }
  | .add => let ra := getReg st a; let rb := getReg st b
      match ra.linCap, rb.linCap with
      | some (a1, b1), some (a2, b2) =>
          if Nat.ble (a1 + a2) cfg.maxLinA && Nat.ble (b1 + b2) cfg.maxLinB then some { dst := d, reg := { kind := .small, linCap := some (a1 + a2, b1 + b2) } }
          else if ra.smallNat || rb.smallNat then some { dst := d, reg := AReg.defSmall } else none
      | _, _ => if ra.smallNat || rb.smallNat then some { dst := d, reg := AReg.defSmall } else none
  | .mul => match (getReg st a).linCap, (getReg st b).linCap with
      | some (0, c), some (a2, b2) => if Nat.ble (c * a2) cfg.maxLinA && Nat.ble (c * b2) cfg.maxLinB then some { dst := d, reg := { kind := .small, linCap := some (c * a2, c * b2) } } else none
      | some (a1, b1), some (0, c) => if Nat.ble (a1 * c) cfg.maxLinA && Nat.ble (b1 * c) cfg.maxLinB then some { dst := d, reg := { kind := .small, linCap := some (a1 * c, b1 * c) } } else none
      | _, _ => none
  | .bitAnd | .bitOr | .bitXor | .shl | .shr => none

@[expose] def stepAtomMkTuple (cfg : StaticCfg) (d : FVar) (args : List FVar) (st : AState) : Option AtomRes :=
  match args with
  | [a0, a1] => let k0 := (getReg st a0).kind; let k1 := (getReg st a1).kind
      if Nat.beq cfg.stateArity 2 && checkStateTuple cfg st 0 args then some { dst := d, reg := AReg.ofKind .vmState }
      else if k0.isSmall && k1.isSmall then some { dst := d, reg := AReg.defSmall }
      else if Nat.beq k0.tag VKind.vmState.tag && k1.isSmall then some { dst := d, reg := AReg.ofKind .pairVmSmall }
      else if k0.isSmall && k1.isAvl then some { dst := d, reg := AReg.ofKind .roPair }
      else some { dst := d, reg := AReg.defBig }
  | _ => if Nat.beq args.length cfg.stateArity && checkStateTuple cfg st 0 args then some { dst := d, reg := AReg.ofKind .vmState }
         else if allSmall st args then some { dst := d, reg := AReg.defSmall } else some { dst := d, reg := AReg.defBig }

@[expose] def stepAtomGetField (cfg : StaticCfg) (d src : FVar) (idx : Nat) (st : AState) : Option AtomRes :=
  match (getReg st src).kind with
  | .roPair => if Nat.beq idx 0 then some { dst := d, reg := AReg.defSmall } else if Nat.beq idx 1 then some { dst := d, reg := AReg.ofKind .avl } else none
  | .vmState => if cfg.isAvlField idx then some { dst := d, reg := AReg.ofKind .avl } else some { dst := d, reg := AReg.defSmall }
  | .pairVmSmall => if Nat.beq idx 0 then some { dst := d, reg := AReg.ofKind .vmState } else if Nat.beq idx 1 then some { dst := d, reg := AReg.defSmall } else none
  | .oracleRespPay => if Nat.beq idx 1 then some { dst := d, reg := AReg.defSmall } else none
  | .tag0Unit | .tagNzSmall | .small => some { dst := d, reg := AReg.defSmall }
  | .plus1 | .avl | .tag0PairVm | .taggedPairVm | .resumeRet | .oracleResp2 | .oracleResp1 | .big => none

@[expose] def stepAtomSetField (cfg : StaticCfg) (d src : FVar) (idx : Nat) (val : FVar) (st : AState) : Option AtomRes :=
  match (getReg st src).kind with
  | .vmState => if cfg.isAvlField idx then (if (getReg st val).kind.isAvl then some { dst := d, reg := AReg.ofKind .vmState } else none)
                else (if (getReg st val).kind.isSmall then some { dst := d, reg := AReg.ofKind .vmState } else none)
  | .tag0Unit | .tagNzSmall | .small => if (getReg st val).kind.isSmall then some { dst := d, reg := AReg.defSmall } else none
  | .plus1 | .avl | .roPair | .pairVmSmall | .tag0PairVm | .taggedPairVm | .resumeRet | .oracleResp2 | .oracleResp1 | .oracleRespPay | .big => none

@[expose] def stepAtomMkTag (cfg : StaticCfg) (d : FVar) (t : Nat) (p : FVar) (st : AState) : Option AtomRes :=
  if Nat.ble t cfg.maxTag then
    let rp := getReg st p; let pk := rp.kind
    let k := if Nat.beq t 0 && rp.isUnit then VKind.tag0Unit else if Nat.beq t 0 && Nat.beq pk.tag VKind.pairVmSmall.tag then .tag0PairVm
      else if Nat.beq pk.tag VKind.pairVmSmall.tag then .taggedPairVm else if !Nat.beq t 0 && pk.isSmall then .tagNzSmall
      else if pk.isSmall then .small else .big
    some { dst := d, reg := { kind := k, tagMax := some t, payTagMax := rp.tagMax } }
  else none

@[expose] def stepAtomGetPay (d src : FVar) (st : AState) : Option AtomRes :=
  match (getReg st src).kind with
  | .tag0Unit | .tagNzSmall | .small => some { dst := d, reg := AReg.defSmall, ref := .payOf src }
  | .tag0PairVm | .taggedPairVm => some { dst := d, reg := AReg.ofKind .pairVmSmall, ref := .payOf src }
  | .oracleResp2 => some { dst := d, reg := AReg.ofKind .oracleResp1, ref := .payOf src }
  | .oracleResp1 => some { dst := d, reg := AReg.ofKind .oracleRespPay, ref := .payOf src }
  | .plus1 | .avl | .roPair | .vmState | .pairVmSmall | .resumeRet | .oracleRespPay | .big => none

/-- Abstract step for atomic `FStmt` constructors (pure atoms, `randBytes`, `oracle`, `call`). -/
@[expose] def stepAtom (cfg : StaticCfg) (callerDepth : Nat) (s : FStmt) (st : AState) (roRem : Nat) : Option AtomRes :=
  match s with
  | .mov d src => some { dst := d, reg := getReg st src, ref := .mov src }
  | .constUnit d => some { dst := d, reg := { kind := .small, isUnit := true } }
  | .constBool d _ | .boolNot d _ | .mkNil d | .isNil d _ | .bytesEq d _ _ | .bytesLt d _ _ | .bytesAt d _ _ => some { dst := d, reg := AReg.defSmall }
  | .bytesOfByte d _ => some { dst := d, reg := { kind := .small, isOneByte := true, isBytes := true } }
  | .getTag d src => some { dst := d, reg := AReg.defSmall, ref := .tagOf src }
  | .constNat d k => if Nat.ble k cfg.constNatMax then
      some { dst := d, reg := { kind := .small, smallNat := Nat.ble k cfg.maxSmallAdd, natLeM := Nat.ble k cfg.constBytesMax, isZero := Nat.beq k 0, isBytesTag := Nat.beq k cfg.bytesTag, linCap := if Nat.ble k cfg.constLinCapMax then some (0, k) else none } } else none
  | .constZeroBytes d lv => if (getReg st lv).natLeM then some { dst := d, reg := AReg.smallBytes } else none
  | .constBytesLit d bs => let n := bs.length; if Nat.ble n cfg.constBytesMax then some { dst := d, reg := { kind := .small, isOneByte := Nat.beq n 1, isBytes := true } } else none
  | .natOp d op a b => stepAtomNatOp cfg d op a b st
  | .bytesLen d src => let rs := getReg st src; if rs.kind.isPlus1 then some { dst := d, reg := { kind := .small, natLeM := rs.kind.isSmall, linCap := some (1, 0) } } else none
  | .bytesConcat d a b => if (getReg st a).isOneByte && (getReg st b).kind.isSmall then some { dst := d, reg := AReg.plus1Bytes } else some { dst := d, reg := AReg.bigBytes }
  | .mkTuple d args => stepAtomMkTuple cfg d args st
  | .getField d src idx => stepAtomGetField cfg d src idx st
  | .setField d src idx val => stepAtomSetField cfg d src idx val st
  | .mkTag d t p => stepAtomMkTag cfg d t p st
  | .getPay d src => stepAtomGetPay d src st
  | .head d src | .tail d src => if (getReg st src).kind.isSmall then some { dst := d, reg := AReg.defSmall } else none
  | .bytesSlice d src _ len => if (getReg st src).kind.isSmall || (getReg st len).natLeM then some { dst := d, reg := AReg.smallBytes } else none
  | .bytesXor d a b => if (getReg st a).kind.isSmall && (getReg st b).kind.isSmall then some { dst := d, reg := AReg.smallBytes } else none
  | .mkCons d a b => if (getReg st a).kind.isSmall && (getReg st b).kind.isSmall then some { dst := d, reg := AReg.defSmall } else none
  | .randBytes d nb => if Nat.ble nb cfg.randBytesMax then some { dst := d, reg := AReg.smallBytes } else none
  | .oracle dst qs rs qV qcV acV =>
      match cfg.oracleRetReg qs rs (getReg st qV), (getReg st qcV).linCap, (getReg st acV).linCap with
      | some retReg, some (aq, bq), some (aa, ba) =>
          if Nat.ble aq cfg.oracleMaxAQ && Nat.ble bq cfg.oracleMaxBQ && Nat.ble aa cfg.oracleMaxAA && Nat.ble ba cfg.oracleMaxBA then
            some { dst := dst, reg := retReg } else none
      | _, _, _ => none
  | .call d fnId args =>
      if (((cfg.isAvlGet fnId && Nat.beq args.length 2) || (cfg.isAvlInsert fnId && Nat.beq args.length 3)) ||
          cfg.isGenericFnId fnId || cfg.isLeafFnId fnId) &&
         checkCallArgs cfg st fnId 0 args && Nat.ble (cfg.effFnStaticDepth fnId + 1) callerDepth && Nat.ble (cfg.effFnRoBudget fnId) roRem then
        some { dst := d, reg := cfg.effFnRetReg fnId, usedRo := cfg.effFnRoBudget fnId } else none
  | .skip | .seq _ _ | .ifTrue _ _ _ | .whileTrue _ _ => none

@[expose] def refinePayOf (x : FVar) : List (FVar × FVar) → List AReg → List AReg
  | [], regs => regs
  | (r, y) :: ps, regs => refinePayOf x ps (if Nat.beq y x then regs.set r { getRegList regs r with isBytes := true } else regs)

@[expose] def refineIfTrue (st : AState) (cond : FVar) : AState :=
  let regs1 := match lookupPair st.tagZero cond with
    | some x => let rx := getRegList st.regs x; if Nat.beq rx.kind.tag VKind.resumeRet.tag then st.regs.set x { rx with kind := .tag0PairVm } else st.regs
    | none => st.regs
  let regs2 := match lookupPair st.tagBytes cond with
    | some x => if (getRegList st.regs x).bytesTagIsBytes then refinePayOf x st.payOf regs1 else regs1
    | none => regs1
  { st with regs := regs2 }

private theorem refinePayOf_length (x : FVar) : ∀ ps regs, (refinePayOf x ps regs).length = regs.length
  | [], _ => rfl | (_, _) :: _, _ => by dsimp only [refinePayOf]; rw [refinePayOf_length]; split_ifs <;> simp

private theorem refineIfTrue_length (st : AState) (cond : FVar) : (refineIfTrue st cond).length = st.length := by
  dsimp only [refineIfTrue, AState.length]
  have h1 : (match lookupPair st.tagZero cond with
    | some x => if Nat.beq (getRegList st.regs x).kind.tag VKind.resumeRet.tag then st.regs.set x { getRegList st.regs x with kind := .tag0PairVm } else st.regs
    | none => st.regs).length = st.regs.length := by cases lookupPair st.tagZero cond with | none => rfl | some _ => dsimp only; split_ifs <;> simp
  cases lookupPair st.tagBytes cond with | none => exact h1 | some _ => dsimp only; split_ifs; { rw [refinePayOf_length, h1] }; { exact h1 }

@[expose] def stepStmtAtom (cfg : StaticCfg) (callerDepth : Nat) (s : FStmt) (st : AState) (roRem : Nat) : Option (AState × Nat) :=
  match stepAtom cfg callerDepth s st roRem with | none => none | some r => some (setReg st r.dst r.reg r.ref, roRem - r.usedRo)

@[expose] def stepWhileStep (res : Option (AState × Nat)) (st : AState) (ro : Nat) (next : AState → Option (AState × Nat)) : Option (AState × Nat) :=
  match res with | none => none | some (s1, ro1) => if !Nat.beq ro1 ro then none else if leState s1 st then some (st, ro) else next (joinState st s1)

/-- Structured abstract interpreter over `FStmt` using `@FStmt.rec` (no `brecOn`). -/
@[expose] def stepStmt (cfg : StaticCfg) (callerDepth : Nat) (s : FStmt) : AState → Nat → Option (AState × Nat) :=
  @FStmt.rec (fun _ => AState → Nat → Option (AState × Nat))
    (fun st ro => some (st, ro))
    (fun _ _ ih1 ih2 st ro => match ih1 st ro with | none => none | some (st1, ro1) => ih2 st1 ro1)
    (fun d src => stepStmtAtom cfg callerDepth (.mov d src)) (fun d => stepStmtAtom cfg callerDepth (.constUnit d))
    (fun d b => stepStmtAtom cfg callerDepth (.constBool d b)) (fun d k => stepStmtAtom cfg callerDepth (.constNat d k))
    (fun d lv => stepStmtAtom cfg callerDepth (.constZeroBytes d lv)) (fun d bs => stepStmtAtom cfg callerDepth (.constBytesLit d bs))
    (fun d op a b => stepStmtAtom cfg callerDepth (.natOp d op a b)) (fun d src => stepStmtAtom cfg callerDepth (.boolNot d src))
    (fun d args => stepStmtAtom cfg callerDepth (.mkTuple d args)) (fun d src idx => stepStmtAtom cfg callerDepth (.getField d src idx))
    (fun d src idx val => stepStmtAtom cfg callerDepth (.setField d src idx val)) (fun d t p => stepStmtAtom cfg callerDepth (.mkTag d t p))
    (fun d src => stepStmtAtom cfg callerDepth (.getTag d src)) (fun d src => stepStmtAtom cfg callerDepth (.getPay d src))
    (fun d => stepStmtAtom cfg callerDepth (.mkNil d)) (fun d hd tl => stepStmtAtom cfg callerDepth (.mkCons d hd tl))
    (fun d src => stepStmtAtom cfg callerDepth (.isNil d src)) (fun d src => stepStmtAtom cfg callerDepth (.head d src))
    (fun d src => stepStmtAtom cfg callerDepth (.tail d src)) (fun d src => stepStmtAtom cfg callerDepth (.bytesLen d src))
    (fun d a b => stepStmtAtom cfg callerDepth (.bytesEq d a b)) (fun d a b => stepStmtAtom cfg callerDepth (.bytesLt d a b))
    (fun d a b => stepStmtAtom cfg callerDepth (.bytesConcat d a b)) (fun d src off len => stepStmtAtom cfg callerDepth (.bytesSlice d src off len))
    (fun d a b => stepStmtAtom cfg callerDepth (.bytesXor d a b)) (fun d src idx => stepStmtAtom cfg callerDepth (.bytesAt d src idx))
    (fun d bv => stepStmtAtom cfg callerDepth (.bytesOfByte d bv))
    (fun cond _ _ ihT ihE st ro => match ihT (refineIfTrue st cond) ro, ihE st ro with | some (st1, ro1), some (st2, ro2) => some (joinState st1 st2, natMin ro1 ro2) | _, _ => none)
    (fun _ _ ihB st ro => stepWhileStep (ihB st ro) st ro fun c1 => stepWhileStep (ihB c1 ro) c1 ro fun c2 => stepWhileStep (ihB c2 ro) c2 ro fun _ => none)
    (fun d fnId args => stepStmtAtom cfg callerDepth (.call d fnId args)) (fun d nb => stepStmtAtom cfg callerDepth (.randBytes d nb))
    (fun d qs rs qV qcV acV => stepStmtAtom cfg callerDepth (.oracle d qs rs qV qcV acV)) s

private theorem stepStmt_seq (cfg : StaticCfg) (d : Nat) (s1 s2 : FStmt) (st : AState) (ro : Nat) :
    stepStmt cfg d (.seq s1 s2) st ro = match stepStmt cfg d s1 st ro with | none => none | some (st1, ro1) => stepStmt cfg d s2 st1 ro1 := rfl
private theorem stepStmt_ifTrue (cfg : StaticCfg) (d : Nat) (c : FVar) (sT sE : FStmt) (st : AState) (ro : Nat) :
    stepStmt cfg d (.ifTrue c sT sE) st ro = match stepStmt cfg d sT (refineIfTrue st c) ro, stepStmt cfg d sE st ro with | some (st1, ro1), some (st2, ro2) => some (joinState st1 st2, natMin ro1 ro2) | _, _ => none := rfl
private theorem stepStmt_whileTrue (cfg : StaticCfg) (d : Nat) (c : FVar) (body : FStmt) (st : AState) (ro : Nat) :
    stepStmt cfg d (.whileTrue c body) st ro = stepWhileStep (stepStmt cfg d body st ro) st ro fun c1 => stepWhileStep (stepStmt cfg d body c1 ro) c1 ro fun c2 => stepWhileStep (stepStmt cfg d body c2 ro) c2 ro fun _ => none := rfl

@[expose] def initAStateAux (cfg : StaticCfg) (fnId arity : Nat) : Nat → Nat → List AReg
  | _, 0 => [] | i, n + 1 => (if Nat.blt i arity then cfg.effFnArgReg fnId i else AReg.defSmall) :: initAStateAux cfg fnId arity (i + 1) n

@[expose] def initAState (cfg : StaticCfg) (fnId : Nat) (f : FFunc) : AState := { regs := initAStateAux cfg fnId f.arity 0 f.nLocals }

/-- Check a single generic function `f` at index `fnId` against `cfg`. -/
@[expose] def checkGenericFn (cfg : StaticCfg) (fnId : Nat) (f : FFunc) : Bool :=
  match stepStmt cfg (cfg.effFnStaticDepth fnId) f.body (initAState cfg fnId f) (cfg.effFnRoBudget fnId) with
  | some (stEnd, _) => (getReg stEnd 0).le (cfg.effFnRetReg fnId) | none => false

/-- Batch-check every generic function in `fs` starting at index `base` (reduces by `rfl`). -/
@[expose] def checkListAux (cfg : StaticCfg) : Nat → List FFunc → Bool
  | _, [] => true | i, f :: fs => (!cfg.isGenericFnId i || checkGenericFn cfg i f) && checkListAux cfg (i + 1) fs

theorem checkListAux_sound (cfg : StaticCfg) :
    ∀ (base : Nat) (fs : List FFunc) (j : Nat) (g : FFunc),
      checkListAux cfg base fs = true → fs[j]? = some g → cfg.isGenericFnId (base + j) = true → checkGenericFn cfg (base + j) g = true
  | _, [], _, _, _, hM, _ => by cases hM
  | base, _ :: _, 0, _, hOk, hM, hG => by
      cases hM; simp only [checkListAux, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hOk
      rw [Nat.add_zero] at hG ⊢; rcases hOk.1 with hF | hT; { rw [hG] at hF; cases hF }; { exact hT }
  | base, _ :: fs, j + 1, g, hOk, hM, hG => by
      simp only [checkListAux, Bool.and_eq_true] at hOk
      have hEq : base + (j + 1) = (base + 1) + j := by rw [Nat.add_assoc, Nat.add_comm j 1]
      rw [hEq] at hG ⊢; exact checkListAux_sound cfg (base + 1) fs j g hOk.2 hM hG

end StaticCheckerDefs

/-! ## 3. Transfer Helpers, `VKindOk` / `ValRegOk` / `EnvTyped`, & Polymorphic AVL Safety -/

@[expose] def mapAddQ (s b h : Nat) : Option (FEnv × FCost) → Option (FEnv × FCost) := Option.map fun (e, c) => (e, addQCost s b h c)

private theorem bind_congr_support {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type} {m : OracleComp spec α} {f g : α → OracleComp spec β} (h : ∀ x ∈ support m, f x = g x) : (m >>= f) = (m >>= g) := by
  induction m using OracleComp.induction with | pure a => simp only [pure_bind]; exact h a (by simp) | query_bind q k ih => simp only [bind_assoc]; congr 1; funext u; exact ih u fun x hx => h x (by simp only [mem_support_bind_iff]; exact ⟨u, by simp, hx⟩)
private theorem map_congr_support {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type} {m : OracleComp spec α} {f g : α → β} (h : ∀ x ∈ support m, f x = g x) : (f <$> m) = (g <$> m) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]; exact bind_congr_support fun x hx => congrArg pure (h x hx)
private theorem mem_support_map_iff {ι : Type} {W : OracleSpec ι} {α β : Type} {f : α → β} {m : OracleComp (unifSpec + W) α} {y : β} : y ∈ support (f <$> m) ↔ ∃ x ∈ support m, f x = y := by
  simp only [map_eq_bind_pure_comp, mem_support_bind_iff, Function.comp_def, mem_support_pure_iff, eq_comm]
private theorem fOptMap_mapAddQ {ι : Type} {W : OracleSpec ι} (s b h : Nat) (g : FEnv → FEnv) {addC : FCost} (hq : addC.q = 0) (m : OracleComp (unifSpec + W) (Option (FEnv × FCost))) :
    fOptMap (fun (e, c) => (g e, addC + c)) (mapAddQ s b h <$> m) = mapAddQ s b h <$> fOptMap (fun (e, c) => (g e, addC + c)) m := by
  simp only [fOptMap, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]; congr 1; funext x; cases x with | none => rfl | some ec => show pure (some (g ec.1, addC + addQCost s b h ec.2)) = pure (some (g ec.1, addQCost s b h (addC + ec.2))); rw [addQCost_add, addQCost_noQ s b h hq]
private theorem fOptBind_mapAddQ {ι : Type} {W : OracleSpec ι} (s b h : Nat) {addC : FCost} (hq : addC.q = 0) (m : OracleComp (unifSpec + W) (Option (FEnv × FCost))) (k1 k0 : FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost))) (hk : ∀ e c, some (e, c) ∈ support m → k1 e = mapAddQ s b h <$> k0 e) :
    fOptBind (mapAddQ s b h <$> m) (fun (e1, c1) => fOptMap (fun (e2, c2) => (e2, addC + c1 + c2)) (k1 e1)) = mapAddQ s b h <$> fOptBind m (fun (e1, c1) => fOptMap (fun (e2, c2) => (e2, addC + c1 + c2)) (k0 e1)) := by
  simp only [fOptBind, fOptMap, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]; refine bind_congr_support fun x hx => ?_; cases x with
  | none => simp [mapAddQ]
  | some ec1 => simp only [mapAddQ, Option.map_some, hk ec1.1 ec1.2 hx, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]; congr 1; funext y; cases y with | none => rfl | some ec2 => show pure (some (ec2.1, addC + addQCost s b h ec1.2 + addQCost s b h ec2.2)) = pure (some (ec2.1, addQCost s b h (addC + ec1.2 + ec2.2))); rw [addQCost_add, addQCost_add, addQCost_noQ s b h hq]
private theorem fOptBind_mapAddQ_zero {ι : Type} {W : OracleSpec ι} (s b h : Nat) (m : OracleComp (unifSpec + W) (Option (FEnv × FCost))) (k1 k0 : FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost))) (hk : ∀ e c, some (e, c) ∈ support m → k1 e = mapAddQ s b h <$> k0 e) :
    fOptBind (mapAddQ s b h <$> m) (fun (e1, c1) => fOptMap (fun (e2, c2) => (e2, c1 + c2)) (k1 e1)) = mapAddQ s b h <$> fOptBind m (fun (e1, c1) => fOptMap (fun (e2, c2) => (e2, c1 + c2)) (k0 e1)) := by
  have h0 : ∀ c1 c2 : FCost, ({} : FCost) + c1 + c2 = c1 + c2 := fun ⟨s1, b1, q1, h1⟩ ⟨s2, b2, q2, h2⟩ => by change FCost.mk (0 + s1 + s2) (0 + b1 + b2) (0 + q1 + q2) (0 + h1 + h2) = FCost.mk (s1 + s2) (b1 + b2) (q1 + q2) (h1 + h2); simp only [Nat.zero_add]
  simpa only [h0] using fOptBind_mapAddQ s b h (addC := {}) rfl m k1 k0 hk
private theorem mem_support_fOptMap_some {ι : Type} {W : OracleSpec ι} {α β : Type} {f : α → β} {m : OracleComp (unifSpec + W) (Option α)} {y : β} (h : some y ∈ support (fOptMap f m)) : ∃ x, some x ∈ support m ∧ f x = y := by
  simp only [fOptMap, mem_support_bind_iff] at h; rcases h with ⟨ox, hox, h2⟩; cases ox with | none => simp at h2 | some x => simp only [mem_support_pure_iff, Option.some.injEq] at h2; exact ⟨x, hox, h2.symm⟩
private theorem noNone_of_fOptMap {ι : Type} {W : OracleSpec ι} {α β : Type} {f : α → β} {m : OracleComp (unifSpec + W) (Option α)} (h : none ∉ support (fOptMap f m)) : none ∉ support m :=
  fun hm => h (by simp only [fOptMap, mem_support_bind_iff]; exact ⟨none, hm, by simp⟩)
private theorem mem_support_fOptBind_some {ι : Type} {W : OracleSpec ι} {α β : Type} {m : OracleComp (unifSpec + W) (Option α)} {k : α → OracleComp (unifSpec + W) (Option β)} {y : β} (h : some y ∈ support (fOptBind m k)) : ∃ x, some x ∈ support m ∧ some y ∈ support (k x) := by
  simp only [fOptBind, mem_support_bind_iff] at h; rcases h with ⟨ox, hox, h2⟩; cases ox with | none => simp at h2 | some x => exact ⟨x, hox, h2⟩
private theorem noNone_of_fOptBind_left {ι : Type} {W : OracleSpec ι} {α β : Type} {m : OracleComp (unifSpec + W) (Option α)} {k : α → OracleComp (unifSpec + W) (Option β)} (h : none ∉ support (fOptBind m k)) : none ∉ support m :=
  fun hm => h (by simp only [fOptBind, mem_support_bind_iff]; exact ⟨none, hm, by simp⟩)
private theorem noNone_of_fOptBind_right {ι : Type} {W : OracleSpec ι} {α β : Type} {m : OracleComp (unifSpec + W) (Option α)} {k : α → OracleComp (unifSpec + W) (Option β)} (h : none ∉ support (fOptBind m k)) {x : α} (hx : some x ∈ support m) : none ∉ support (k x) :=
  fun hk => h (by simp only [fOptBind, mem_support_bind_iff]; exact ⟨some x, hx, hk⟩)

private theorem some_cost_q_zero {e1 e2 : FEnv} {st bk hp : Nat} {c : FCost} (h : some (e1, { steps := st, bulk := bk, q := 0, heap := hp }) = some (e2, c)) : c.q = 0 := by cases h; rfl
private theorem ite_some_cost_q_zero {p : Prop} [Decidable p] {e1 e2 : FEnv} {st bk hp : Nat} {c : FCost} (h : (if p then some (e1, { steps := st, bulk := bk, q := 0, heap := hp }) else none) = some (e2, c)) : c.q = 0 := by split_ifs at h; exact some_cost_q_zero h
private theorem optMap_cost_q_zero {α : Type} {o : Option α} {f : α → FEnv} {st bk hp : Nat} {e2 : FEnv} {c : FCost} (h : o.map (fun x => (f x, ({ steps := st, bulk := bk, q := 0, heap := hp } : FCost))) = some (e2, c)) : c.q = 0 := by cases o with | none => cases h | some _ => exact some_cost_q_zero h

private theorem evalPureAtom_q_zero : ∀ {s : FStmt} {env env' : FEnv} {c : FCost}, evalPureAtom s env = some (env', c) → c.q = 0
  | .mov .., _, _, _, h | .constUnit .., _, _, _, h | .constBool .., _, _, _, h | .constNat .., _, _, _, h | .constBytesLit .., _, _, _, h | .mkTuple .., _, _, _, h | .mkTag .., _, _, _, h | .mkNil .., _, _, _, h => some_cost_q_zero h
  | .constZeroBytes _ lv, env, _, _, h => by dsimp only [evalPureAtom] at h; cases hl : env lv <;> rw [hl] at h <;> first | exact some_cost_q_zero h | cases h
  | .bytesOfByte _ lv, env, _, _, h => by dsimp only [evalPureAtom] at h; cases hl : env lv <;> rw [hl] at h <;> first | exact ite_some_cost_q_zero h | cases h
  | .natOp _ _ a b, env, _, _, h => by dsimp only [evalPureAtom] at h; cases ha : env a <;> rw [ha] at h <;> first | cases h | (cases hb : env b <;> rw [hb] at h <;> first | exact some_cost_q_zero h | cases h)
  | .boolNot _ a, env, _, _, h => by dsimp only [evalPureAtom] at h; cases ha : env a <;> rw [ha] at h <;> first | exact some_cost_q_zero h | cases h
  | .getTag _ a, env, _, _, h | .getPay _ a, env, _, _, h => by dsimp only [evalPureAtom] at h; cases ha : env a <;> rw [ha] at h <;> first | exact some_cost_q_zero h | cases h
  | .isNil _ a, env, _, _, h | .mkCons _ _ a, env, _, _, h => by dsimp only [evalPureAtom] at h; cases ha : env a <;> rw [ha] at h <;> first | exact some_cost_q_zero h | cases h
  | .bytesLen _ a, env, _, _, h => by dsimp only [evalPureAtom] at h; cases ha : env a <;> rw [ha] at h <;> first | exact some_cost_q_zero h | cases h
  | .getField _ a _, env, _, _, h => by dsimp only [evalPureAtom] at h; cases ha : env a <;> rw [ha] at h <;> first | exact optMap_cost_q_zero h | cases h
  | .setField _ a _ _, env, _, _, h => by dsimp only [evalPureAtom] at h; cases ha : env a <;> rw [ha] at h <;> first | exact ite_some_cost_q_zero h | cases h
  | .head _ a, env, _, _, h | .tail _ a, env, _, _, h => by dsimp only [evalPureAtom] at h; cases h1 : env a with | list xs => (rw [h1] at h; cases xs with | nil => dsimp only at h; cases h | cons x xs' => dsimp only at h; exact some_cost_q_zero h) | _ => rw [h1] at h; cases h
  | .bytesEq _ a b, env, _, _, h | .bytesLt _ a b, env, _, _, h | .bytesConcat _ a b, env, _, _, h => by dsimp only [evalPureAtom] at h; cases ha : env a <;> rw [ha] at h <;> first | cases h | (cases hb : env b <;> rw [hb] at h <;> first | exact some_cost_q_zero h | cases h)
  | .bytesXor _ a b, env, _, _, h => by dsimp only [evalPureAtom] at h; cases ha : env a <;> rw [ha] at h <;> first | cases h | (cases hb : env b <;> rw [hb] at h <;> first | exact ite_some_cost_q_zero h | cases h)
  | .bytesSlice _ a o l, env, _, _, h => by dsimp only [evalPureAtom] at h; cases ha : env a <;> rw [ha] at h <;> first | cases h | (cases ho : env o <;> rw [ho] at h <;> first | cases h | (cases hl : env l <;> rw [hl] at h <;> first | exact ite_some_cost_q_zero h | cases h))
  | .bytesAt _ a i, env, _, _, h => by dsimp only [evalPureAtom] at h; cases ha : env a <;> rw [ha] at h <;> first | cases h | (cases hi : env i <;> rw [hi] at h <;> first | exact optMap_cost_q_zero h | cases h)
  | .skip, _, _, _, h | .seq .., _, _, _, h | .ifTrue .., _, _, _, h | .whileTrue .., _, _, _, h | .call .., _, _, _, h | .randBytes .., _, _, _, h | .oracle .., _, _, _, h => nomatch h

/-! ### 3A. `VKindOk`, `ValRegOk`, `EnvTyped`, & Lattice Soundness -/

@[expose] def VKindOk (cfg : StaticCfg) (B M H : Nat) : VKind → FVal → Prop
  | .tag0Unit, v => v = .tagged 0 .unit
  | .tagNzSmall, v => ∃ t p, t ≤ B ∧ t ≠ 0 ∧ v = .tagged t p ∧ FValSmall B M p
  | .small, v => FValSmall B M v | .plus1, v => FValSmall B (M + 1) v | .avl, v => AvlValOk B M H v
  | .roPair, v => FValRoPair B M H v | .vmState, v => FValVmState cfg.stateArity cfg.isAvlField B M H v
  | .pairVmSmall, v => FValPairVmSmall cfg.stateArity cfg.isAvlField B M H v
  | .tag0PairVm, v => ∃ p, v = .tagged 0 p ∧ FValPairVmSmall cfg.stateArity cfg.isAvlField B M H p
  | .taggedPairVm, v => FValTaggedPairVm cfg.stateArity cfg.isAvlField B M H v
  | .resumeRet, v => FValResumeRet cfg.stateArity cfg.isAvlField B M H v
  | .oracleResp2, v => FValOracleResp2 B M v | .oracleResp1, v => FValOracleResp1 B M v
  | .oracleRespPay, v => FValOracleRespPay B M v | .big, v => FValNatOnly B v

structure ValRegOk (cfg : StaticCfg) (B M H : Nat) (a : AReg) (v : FVal) : Prop where
  kindOk : VKindOk cfg B M H a.kind v
  smallNatOk : a.smallNat = true → ∃ m, v = .nat m ∧ m ≤ cfg.maxSmallAdd
  natLeMOk : a.natLeM = true → ∃ m, v = .nat m ∧ m ≤ M
  isZeroOk : a.isZero = true → v = .nat 0
  isBytesTagOk : a.isBytesTag = true → v = .nat cfg.bytesTag
  isUnitOk : a.isUnit = true → v = .unit
  isOneByteOk : a.isOneByte = true → ∃ bs, v = .bytes bs ∧ bs.length = 1
  isBytesOk : a.isBytes = true → ∃ bs, v = .bytes bs
  tagMaxOk : ∀ k, a.tagMax = some k → ∃ t p, v = .tagged t p ∧ t ≤ k
  payTagMaxOk : ∀ k, a.payTagMax = some k → ∃ t1 t2 p, v = .tagged t1 (.tagged t2 p) ∧ t2 ≤ k
  bytesTagIsBytesOk : a.bytesTagIsBytes = true → ∀ p, v = .tagged cfg.bytesTag p → ∃ bs, p = .bytes bs
  linCapOk : ∀ c1 c2, a.linCap = some (c1, c2) → ∃ m, v = .nat m ∧ m ≤ c1 * (M + 1) + c2

structure EnvTyped (cfg : StaticCfg) (B M H : Nat) (st : AState) (env : FEnv) : Prop where
  regsOk : ∀ i (hi : i < st.regs.length), ValRegOk cfg B M H st.regs[i] (env i)
  tagOfOk : ∀ r x, (r, x) ∈ st.tagOf → ∃ t p, env x = .tagged t p ∧ env r = .nat t
  payOfOk : ∀ r x, (r, x) ∈ st.payOf → ∃ t, env x = .tagged t (env r)
  tagZeroOk : ∀ r x, (r, x) ∈ st.tagZero → env r = .bool true → ∃ p, env x = .tagged 0 p
  tagBytesOk : ∀ r x, (r, x) ∈ st.tagBytes → env r = .bool true → ∃ p, env x = .tagged cfg.bytesTag p

theorem valRegOk_ofKind {cfg : StaticCfg} {B M H : Nat} {k : VKind} {v : FVal} (hk : VKindOk cfg B M H k v) :
    ValRegOk cfg B M H (AReg.ofKind k) v :=
  ⟨hk, (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
   (fun h => nomatch h), (fun h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun h => nomatch h), (fun _ _ h => nomatch h)⟩

theorem valRegOk_defSmall {cfg : StaticCfg} {B M H : Nat} {v : FVal} (h : FValSmall B M v) : ValRegOk cfg B M H AReg.defSmall v := valRegOk_ofKind h
theorem valRegOk_bigBytes {cfg : StaticCfg} {B M H : Nat} {bs : List UInt8} : ValRegOk cfg B M H AReg.bigBytes (.bytes bs) :=
  ⟨trivial, (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
   (fun h => nomatch h), (fun _ => ⟨bs, rfl⟩), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun h => nomatch h), (fun _ _ h => nomatch h)⟩
theorem valRegOk_smallBytes {cfg : StaticCfg} {B M H : Nat} {bs : List UInt8} (hle : bs.length ≤ M) : ValRegOk cfg B M H AReg.smallBytes (.bytes bs) :=
  ⟨hle, (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
   (fun h => nomatch h), (fun _ => ⟨bs, rfl⟩), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun h => nomatch h), (fun _ _ h => nomatch h)⟩

private theorem vkindOk_to_natOnly {cfg : StaticCfg} {B M H : Nat} (hB1 : 1 ≤ B) {k : VKind} {v : FVal} (h : VKindOk cfg B M H k v) : FValNatOnly B v := by
  cases k with
  | tag0Unit => subst h; exact ⟨Nat.zero_le _, trivial⟩
  | tagNzSmall => rcases h with ⟨_, p, ht, _, rfl, hp⟩; exact ⟨ht, fvalSmall_to_natOnly p hp⟩
  | small | plus1 => exact fvalSmall_to_natOnly v h
  | avl => rcases h with ⟨t, rfl, hwf, _, hb, hkv⟩; exact avlTree_toFVal_natOnly hB1 t hwf hb hkv
  | roPair => rcases h with ⟨k, _, rfl, hk, ⟨tr, rfl, hwf, _, hb, hkv⟩⟩; exact ⟨fvalSmall_to_natOnly k hk, avlTree_toFVal_natOnly hB1 tr hwf hb hkv, trivial⟩
  | vmState => rcases h with ⟨vs, rfl, _, hF⟩; exact fvalStateFields_to_natOnly hB1 0 vs hF
  | pairVmSmall => rcases h with ⟨_, s, rfl, ⟨l, rfl, _, hF⟩, hs⟩; exact ⟨fvalStateFields_to_natOnly hB1 0 l hF, fvalSmall_to_natOnly s hs, trivial⟩
  | tag0PairVm => rcases h with ⟨_, rfl, ⟨_, s, rfl, ⟨l, rfl, _, hF⟩, hs⟩⟩; exact ⟨Nat.zero_le _, fvalStateFields_to_natOnly hB1 0 l hF, fvalSmall_to_natOnly s hs, trivial⟩
  | taggedPairVm => rcases h with ⟨_, _, ht, rfl, ⟨_, s, rfl, ⟨l, rfl, _, hF⟩, hs⟩⟩; exact ⟨ht, fvalStateFields_to_natOnly hB1 0 l hF, fvalSmall_to_natOnly s hs, trivial⟩
  | resumeRet => rcases h with ⟨t, p, ht, rfl, h0, hnz⟩; by_cases htz : t = 0; { rcases h0 htz with ⟨_, s, rfl, ⟨l, rfl, _, hF⟩, hs⟩; exact ⟨ht, fvalStateFields_to_natOnly hB1 0 l hF, fvalSmall_to_natOnly s hs, trivial⟩ }; { exact ⟨ht, fvalSmall_to_natOnly p (hnz htz)⟩ }
  | oracleRespPay => rcases h with ⟨_, ans, rfl, hq, ha⟩; exact ⟨hq, fvalSmall_to_natOnly ans ha, trivial⟩
  | oracleResp1 => rcases h with ⟨_, _, ht, rfl, ⟨_, ans, rfl, hq, ha⟩⟩; exact ⟨ht, hq, fvalSmall_to_natOnly ans ha, trivial⟩
  | oracleResp2 => rcases h with ⟨_, _, ht1, rfl, ⟨_, _, ht2, rfl, ⟨_, ans, rfl, hq, ha⟩⟩⟩; exact ⟨ht1, ht2, hq, fvalSmall_to_natOnly ans ha, trivial⟩
  | big => exact h
private theorem vkindOk_mono_eq {cfg : StaticCfg} {B1 B2 M H1 H2 : Nat} (hB : B1 ≤ B2) (hH : H1 ≤ H2) {k : VKind} {v : FVal} (hv : VKindOk cfg B1 M H1 k v) : VKindOk cfg B2 M H2 k v := by
  have hSM : ∀ u, FValSmall B1 M u → FValSmall B2 M u := fun u => fvalSmall_mono hB (Nat.le_refl _) u
  cases k with
  | tag0Unit => exact hv | small => exact hSM v hv | plus1 => exact fvalSmall_mono hB (Nat.le_refl _) v hv | avl => exact avlValOk_mono hB hH hv | vmState => exact fvalVmState_mono hB hH hv | pairVmSmall => exact fvalPairVmSmall_mono hB hH hv | big => exact fvalNatOnly_mono hB v hv
  | tagNzSmall => rcases hv with ⟨t, p, ht, hnz, rfl, hp⟩; exact ⟨t, p, Nat.le_trans ht hB, hnz, rfl, hSM p hp⟩
  | roPair => rcases hv with ⟨k, t, rfl, hk, ht⟩; exact ⟨k, t, rfl, hSM k hk, avlValOk_mono hB hH ht⟩
  | tag0PairVm => rcases hv with ⟨p, rfl, hp⟩; exact ⟨p, rfl, fvalPairVmSmall_mono hB hH hp⟩
  | taggedPairVm => rcases hv with ⟨t, p, ht, rfl, hp⟩; exact ⟨t, p, Nat.le_trans ht hB, rfl, fvalPairVmSmall_mono hB hH hp⟩
  | resumeRet => rcases hv with ⟨t, p, ht, rfl, h0, hnz⟩; exact ⟨t, p, Nat.le_trans ht hB, rfl, fun hz => fvalPairVmSmall_mono hB hH (h0 hz), fun h => hSM p (hnz h)⟩
  | oracleRespPay => rcases hv with ⟨qPay, ans, rfl, hq, ha⟩; exact ⟨qPay, ans, rfl, fvalNatOnly_mono hB qPay hq, hSM ans ha⟩
  | oracleResp1 => rcases hv with ⟨t, _, ht, rfl, ⟨qPay, ans, rfl, hq, ha⟩⟩; exact ⟨t, _, Nat.le_trans ht hB, rfl, qPay, ans, rfl, fvalNatOnly_mono hB qPay hq, hSM ans ha⟩
  | oracleResp2 => rcases hv with ⟨t1, _, ht1, rfl, ⟨t2, _, ht2, rfl, ⟨qPay, ans, rfl, hq, ha⟩⟩⟩; exact ⟨t1, _, Nat.le_trans ht1 hB, rfl, t2, _, Nat.le_trans ht2 hB, rfl, qPay, ans, rfl, fvalNatOnly_mono hB qPay hq, hSM ans ha⟩
private theorem vkind_ofTag_tag (k : VKind) : VKind.ofTag k.tag = k := by cases k <;> rfl
private theorem vkind_eq_of_tag_eq {a b : VKind} (h : Nat.beq a.tag b.tag = true) : a = b := by rw [← vkind_ofTag_tag a, ← vkind_ofTag_tag b, Nat.beq_eq.mp h]
private theorem vkind_isPlus1_of_isSmall {k : VKind} (h : k.isSmall = true) : k.isPlus1 = true := by cases k <;> first | rfl | cases h
private theorem vkind_le_elim {a b : VKind} (h : a.le b = true) :
    a = b ∨ b = .big ∨ (b = .small ∧ a.isSmall = true) ∨ (b = .plus1 ∧ a.isPlus1 = true) ∨ (b = .avl ∧ a.isAvl = true) ∨ (b = .taggedPairVm ∧ a.isTaggedPairVm = true) ∨ (b = .resumeRet ∧ a.isResumeRet = true) := by
  cases b with | big => exact Or.inr (Or.inl rfl) | small => exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)) | plus1 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) | avl => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))) | taggedPairVm => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))) | resumeRet => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))))) | _ => exact Or.inl (vkind_eq_of_tag_eq h)
theorem vkindOk_mono {cfg : StaticCfg} {B1 B2 M H1 H2 : Nat} (hB1 : 1 ≤ B1) (hB : B1 ≤ B2) (hH : H1 ≤ H2) {k1 k2 : VKind} (hle : k1.le k2 = true) {v : FVal} (hv : VKindOk cfg B1 M H1 k1 v) : VKindOk cfg B2 M H2 k2 v := by
  have hv2 := vkindOk_mono_eq hB hH hv; rcases vkind_le_elim hle with rfl | rfl | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
  · exact hv2
  · exact vkindOk_to_natOnly (Nat.le_trans hB1 hB) hv2
  · cases k1 with | tag0Unit => subst hv2; exact ⟨Nat.zero_le _, trivial⟩ | tagNzSmall => rcases hv2 with ⟨_, _, ht, _, rfl, hp⟩; exact ⟨ht, hp⟩ | small => exact hv2 | _ => cases h1
  · cases k1 with | tag0Unit => subst hv2; exact ⟨Nat.zero_le _, trivial⟩ | tagNzSmall => rcases hv2 with ⟨_, p, ht, _, rfl, hp⟩; exact ⟨ht, fvalSmall_mono (Nat.le_refl _) (Nat.le_succ _) p hp⟩ | small => exact fvalSmall_mono (Nat.le_refl _) (Nat.le_succ _) v hv2 | plus1 => exact hv2 | _ => cases h1
  · cases k1 with | tag0Unit => subst hv2; exact ⟨.empty, rfl, trivial, Nat.zero_le _, Nat.zero_le _, trivial⟩ | avl => exact hv2 | _ => cases h1
  · cases k1 with | tag0PairVm => rcases hv2 with ⟨p, rfl, hp⟩; exact ⟨0, p, Nat.zero_le _, rfl, hp⟩ | taggedPairVm => exact hv2 | _ => cases h1
  · cases k1 with | tagNzSmall => rcases hv2 with ⟨t, p, ht, hnz, rfl, hp⟩; exact ⟨t, p, ht, rfl, fun h0 => absurd h0 hnz, fun _ => hp⟩ | tag0PairVm => rcases hv2 with ⟨p, rfl, hp⟩; exact ⟨0, p, Nat.zero_le _, rfl, fun _ => hp, fun h => absurd rfl h⟩ | resumeRet => exact hv2 | _ => cases h1
private theorem bool_imp_of_le {a b : Bool} (h : (!b || a) = true) (hb : b = true) : a = true := by rw [hb] at h; exact h
theorem valRegOk_mono {cfg : StaticCfg} {B1 B2 M H1 H2 : Nat} (hB1 : 1 ≤ B1) (hB : B1 ≤ B2) (hH : H1 ≤ H2) {a b : AReg} {v : FVal} (hle : a.le b = true) (ha : ValRegOk cfg B1 M H1 a v) : ValRegOk cfg B2 M H2 b v := by
  simp only [AReg.le, Bool.and_eq_true] at hle; rcases hle with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, hsn⟩, hnm⟩, hz⟩, hbt⟩, hu⟩, h1b⟩, hib⟩, htm⟩, hptm⟩, hbtb⟩, hlc⟩
  refine ⟨vkindOk_mono hB1 hB hH hk ha.kindOk, fun h => ha.smallNatOk (bool_imp_of_le hsn h), fun h => ha.natLeMOk (bool_imp_of_le hnm h), fun h => ha.isZeroOk (bool_imp_of_le hz h), fun h => ha.isBytesTagOk (bool_imp_of_le hbt h), fun h => ha.isUnitOk (bool_imp_of_le hu h), fun h => ha.isOneByteOk (bool_imp_of_le h1b h), fun h => ha.isBytesOk (bool_imp_of_le hib h), fun k hb => ?_, fun k hb => ?_, fun h => ha.bytesTagIsBytesOk (bool_imp_of_le hbtb h), fun c1 c2 hb => ?_⟩
  · cases hta : a.tagMax with | none => rw [hta, hb] at htm; cases htm | some k1 => rw [hta, hb] at htm; obtain ⟨t, p, hv, htk⟩ := ha.tagMaxOk k1 hta; exact ⟨t, p, hv, Nat.le_trans htk (Nat.ble_eq.mp htm)⟩
  · cases hpa : a.payTagMax with | none => rw [hpa, hb] at hptm; cases hptm | some k1 => rw [hpa, hb] at hptm; obtain ⟨t1, t2, p, hv, htk⟩ := ha.payTagMaxOk k1 hpa; exact ⟨t1, t2, p, hv, Nat.le_trans htk (Nat.ble_eq.mp hptm)⟩
  · cases hla : a.linCap with | none => rw [hla, hb] at hlc; cases hlc | some p => rcases p with ⟨a1, b1⟩; rw [hla, hb] at hlc; simp only [linCapLe, Bool.and_eq_true] at hlc; obtain ⟨m, hm, hleM⟩ := ha.linCapOk a1 b1 hla; exact ⟨m, hm, Nat.le_trans hleM (Nat.add_le_add (Nat.mul_le_mul_right (M + 1) (Nat.ble_eq.mp hlc.1)) (Nat.ble_eq.mp hlc.2))⟩
private theorem memPair_iff {r x : FVar} : ∀ {ps : List (FVar × FVar)}, memPair r x ps = true ↔ (r, x) ∈ ps | [] => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩ | (_, _) :: _ => by simp only [memPair, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, List.mem_cons, Prod.mk.injEq, memPair_iff]
private theorem subsetPairs_mem {qs : List (FVar × FVar)} : ∀ {ps : List (FVar × FVar)}, subsetPairs qs ps = true → ∀ p ∈ ps, p ∈ qs | [], _, _, hp => nomatch hp | _ :: _, h, p, hp => by simp only [subsetPairs, Bool.and_eq_true] at h; rcases List.mem_cons.mp hp with rfl | hp'; { exact memPair_iff.mp h.1 }; { exact subsetPairs_mem h.2 p hp' }
private theorem subsetPairs_of_sub {qs : List (FVar × FVar)} : ∀ {ps : List (FVar × FVar)}, (∀ p ∈ ps, p ∈ qs) → subsetPairs qs ps = true | [], _ => rfl | (r, x) :: _, h => by simp only [subsetPairs, Bool.and_eq_true]; exact ⟨memPair_iff.mpr (h (r, x) (List.Mem.head _)), subsetPairs_of_sub fun p hp => h p (List.Mem.tail _ hp)⟩
private theorem interPairs_mem {ps qs : List (FVar × FVar)} {p : FVar × FVar} : p ∈ interPairs ps qs ↔ p ∈ ps ∧ p ∈ qs := by
  induction ps with
  | nil => simp [interPairs]
  | cons rx ps ih => rcases rx with ⟨r, x⟩; cases qs with
    | nil => simp [interPairs]
    | cons q qs' => dsimp only [interPairs]; split_ifs with hm; { have hm' := memPair_iff.mp hm; simp only [List.mem_cons (a := p) (b := (r, x)) (l := _), ih]; exact ⟨fun h => h.elim (fun h => ⟨Or.inl h, h ▸ hm'⟩) (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩), fun ⟨h1, h2⟩ => h1.elim Or.inl (fun h => Or.inr ⟨h, h2⟩)⟩ }; { simp only [ih, List.mem_cons (a := p) (b := (r, x)) (l := ps)]; exact ⟨fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩, fun ⟨h1, h2⟩ => h1.elim (fun he => absurd (memPair_iff.mpr (he ▸ h2)) hm) (fun h => ⟨h, h2⟩)⟩ }
private theorem lookupPair_mem {k x : FVar} : ∀ {ps : List (FVar × FVar)}, lookupPair ps k = some x → (k, x) ∈ ps | [], h => nomatch h | (_, _) :: _, h => by dsimp only [lookupPair] at h; split_ifs at h with hr; { cases h; rw [Nat.beq_eq.mp hr]; exact List.Mem.head _ }; { exact List.Mem.tail _ (lookupPair_mem h) }
private theorem clearPairs_mem {d r x : FVar} : ∀ {ps : List (FVar × FVar)}, (r, x) ∈ clearPairs d ps → (r, x) ∈ ps ∧ r ≠ d ∧ x ≠ d
  | [], h => nomatch h
  | (_, _) :: _, h => by dsimp only [clearPairs] at h; split_ifs at h with hc; { obtain ⟨hm, hr, hx⟩ := clearPairs_mem h; exact ⟨List.Mem.tail _ hm, hr, hx⟩ }; { rcases List.mem_cons.mp h with hEq | hTail; { cases hEq; exact ⟨List.Mem.head _, fun he => hc (by rw [he, Nat.beq_refl]; rfl), fun he => hc (by rw [he, Nat.beq_refl, Bool.or_true])⟩ }; { obtain ⟨hm, hr, hx⟩ := clearPairs_mem hTail; exact ⟨List.Mem.tail _ hm, hr, hx⟩ } }
private theorem addPairOpt_mem {d r x : FVar} {ox : Option FVar} {ps : List (FVar × FVar)} (h : (r, x) ∈ addPairOpt d ox ps) : (r, x) ∈ ps ∨ (r = d ∧ ox = some x ∧ x ≠ d) := by
  cases ox with | none => exact Or.inl h | some _ => dsimp only [addPairOpt] at h; split_ifs at h with hEq; { exact Or.inl h }; { rcases List.mem_cons.mp h with hHead | hTail; { cases hHead; exact Or.inr ⟨rfl, rfl, fun hy => hEq (by rw [hy, Nat.beq_refl])⟩ }; { exact Or.inl hTail } }
private theorem leRegs_len : ∀ {s1 s2 : List AReg}, leRegs s1 s2 = true → s1.length = s2.length | [], [], _ => rfl | _ :: _, _ :: _, h => congrArg Nat.succ (leRegs_len (Bool.and_eq_true _ _ |>.mp h).2) | [], _ :: _, h | _ :: _, [], h => nomatch h
private theorem leState_len {s1 s2 : AState} (h : leState s1 s2 = true) : s1.length = s2.length := by simp only [leState, Bool.and_eq_true] at h; exact leRegs_len h.1.1.1.1
private theorem leRegs_get : ∀ {s1 s2 : List AReg}, leRegs s1 s2 = true → ∀ i (hi1 : i < s1.length) (hi2 : i < s2.length), s1[i].le s2[i] = true
  | [], _, _, _, hi1, _ => nomatch hi1 | _ :: _, [], h, _, _, _ => nomatch h | _ :: _, _ :: _, h, 0, _, _ => (Bool.and_eq_true _ _ |>.mp h).1 | _ :: _, _ :: _, h, _ + 1, hi1, hi2 => leRegs_get (Bool.and_eq_true _ _ |>.mp h).2 _ (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)
private theorem envTyped_mono {cfg : StaticCfg} {B1 B2 M H1 H2 : Nat} (hB1 : 1 ≤ B1) (hB : B1 ≤ B2) (hH : H1 ≤ H2) {s1 s2 : AState} {env : FEnv} (hle : leState s1 s2 = true) (ht : EnvTyped cfg B1 M H1 s1 env) : EnvTyped cfg B2 M H2 s2 env := by
  have hLen : s1.regs.length = s2.regs.length := leState_len hle; simp only [leState, Bool.and_eq_true] at hle
  exact ⟨fun i hi => valRegOk_mono hB1 hB hH (leRegs_get hle.1.1.1.1 i (hLen.symm ▸ hi) hi) (ht.regsOk i (hLen.symm ▸ hi)), fun r x hp => ht.tagOfOk r x (subsetPairs_mem hle.1.1.1.2 (r, x) hp), fun r x hp => ht.payOfOk r x (subsetPairs_mem hle.1.1.2 (r, x) hp), fun r x hp => ht.tagZeroOk r x (subsetPairs_mem hle.1.2 (r, x) hp), fun r x hp => ht.tagBytesOk r x (subsetPairs_mem hle.2 (r, x) hp)⟩

private theorem vkind_le_refl (a : VKind) : a.le a = true := by cases a <;> rfl
private theorem vkind_le_join_left (a b : VKind) : a.le (a.join b) = true := by dsimp only [VKind.join]; split_ifs with h1 h2 h3 h4 h5 h6; { exact vkind_le_refl a }; { exact (Bool.and_eq_true _ _ |>.mp h2).1 }; { exact (Bool.and_eq_true _ _ |>.mp h3).1 }; { exact (Bool.and_eq_true _ _ |>.mp h4).1 }; { exact (Bool.and_eq_true _ _ |>.mp h5).1 }; { exact (Bool.and_eq_true _ _ |>.mp h6).1 }; { rfl }
private theorem vkind_le_join_right (a b : VKind) : b.le (a.join b) = true := by dsimp only [VKind.join]; split_ifs with h1 h2 h3 h4 h5 h6; { rw [vkind_eq_of_tag_eq h1]; exact vkind_le_refl b }; { exact (Bool.and_eq_true _ _ |>.mp h2).2 }; { exact (Bool.and_eq_true _ _ |>.mp h3).2 }; { exact (Bool.and_eq_true _ _ |>.mp h4).2 }; { exact (Bool.and_eq_true _ _ |>.mp h5).2 }; { exact (Bool.and_eq_true _ _ |>.mp h6).2 }; { rfl }
private theorem natMax_ge_left (a b : Nat) : Nat.ble a (natMax a b) = true := by dsimp only [natMax]; split_ifs with h; { exact h }; { exact Nat.ble_eq.mpr (Nat.le_refl _) }
private theorem natMax_ge_right (a b : Nat) : Nat.ble b (natMax a b) = true := by dsimp only [natMax]; split_ifs with h; { exact Nat.ble_eq.mpr (Nat.le_refl _) }; { exact Nat.ble_eq.mpr (Nat.le_of_not_le fun hle => h (Nat.ble_eq.mpr hle)) }
private theorem natMin_le_left (a b : Nat) : natMin a b ≤ a := by dsimp only [natMin]; split_ifs with h; { exact Nat.le_refl _ }; { exact Nat.le_of_not_le fun hle => h (Nat.ble_eq.mpr hle) }
private theorem natMin_le_right (a b : Nat) : natMin a b ≤ b := by dsimp only [natMin]; split_ifs with h; { exact Nat.ble_eq.mp h }; { exact Nat.le_refl _ }
private theorem optNatLe_refl (o : Option Nat) : optNatLe o o = true := by cases o with | none => rfl | some _ => exact Nat.ble_eq.mpr (Nat.le_refl _)
private theorem optNatLe_join_left (a b : Option Nat) : optNatLe a (optNatJoin a b) = true := by cases a <;> cases b <;> first | rfl | exact natMax_ge_left _ _
private theorem optNatLe_join_right (a b : Option Nat) : optNatLe b (optNatJoin a b) = true := by cases a <;> cases b <;> first | rfl | exact natMax_ge_right _ _
private theorem linCapLe_refl (o : Option (Nat × Nat)) : linCapLe o o = true := by cases o with | none => rfl | some _ => simp only [linCapLe, Bool.and_eq_true]; exact ⟨Nat.ble_eq.mpr (Nat.le_refl _), Nat.ble_eq.mpr (Nat.le_refl _)⟩
private theorem linCapLe_join_left (a b : Option (Nat × Nat)) : linCapLe a (linCapJoin a b) = true := by cases a <;> cases b <;> first | rfl | exact Bool.and_eq_true _ _ |>.mpr ⟨natMax_ge_left _ _, natMax_ge_left _ _⟩
private theorem linCapLe_join_right (a b : Option (Nat × Nat)) : linCapLe b (linCapJoin a b) = true := by cases a <;> cases b <;> first | rfl | exact Bool.and_eq_true _ _ |>.mpr ⟨natMax_ge_right _ _, natMax_ge_right _ _⟩
private theorem bool_le_refl (b : Bool) : (!b || b) = true := by cases b <;> rfl
private theorem bool_le_and_l (a b : Bool) : (!(a && b) || a) = true := by cases a <;> cases b <;> rfl
private theorem bool_le_and_r (a b : Bool) : (!(a && b) || b) = true := by cases a <;> cases b <;> rfl
private theorem areg_le_refl (a : AReg) : a.le a = true := by simp only [AReg.le, Bool.and_eq_true, vkind_le_refl, bool_le_refl, optNatLe_refl, linCapLe_refl, and_self]
private theorem areg_le_join_left (a b : AReg) : a.le (a.join b) = true := by simp only [AReg.le, AReg.join, Bool.and_eq_true, vkind_le_join_left, bool_le_and_l, optNatLe_join_left, linCapLe_join_left, and_self]
private theorem areg_le_join_right (a b : AReg) : b.le (a.join b) = true := by simp only [AReg.le, AReg.join, Bool.and_eq_true, vkind_le_join_right, bool_le_and_r, optNatLe_join_right, linCapLe_join_right, and_self]

private theorem vkind_le_trans {a b c : VKind} (h1 : a.le b = true) (h2 : b.le c = true) : a.le c = true := by
  rcases vkind_le_elim h2 with rfl | rfl | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  · exact h1
  · rfl
  · rcases vkind_le_elim h1 with rfl | rfl | ⟨rfl, ha⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact hb | exact ha | cases hb
  · rcases vkind_le_elim h1 with rfl | rfl | ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact hb | exact vkind_isPlus1_of_isSmall ha | exact ha | cases hb
  · rcases vkind_le_elim h1 with rfl | rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, ha⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact hb | exact ha | cases hb
  · rcases vkind_le_elim h1 with rfl | rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, ha⟩ | ⟨rfl, _⟩ <;> first | exact hb | exact ha | cases hb
  · rcases vkind_le_elim h1 with rfl | rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, ha⟩ <;> first | exact hb | exact ha | cases hb

private theorem bool_le_trans {a b c : Bool} (h1 : (!b || a) = true) (h2 : (!c || b) = true) : (!c || a) = true := by cases c with | false => rfl | true => cases b with | false => cases h2 | true => exact h1
private theorem optNatLe_trans {a b c : Option Nat} (h1 : optNatLe a b = true) (h2 : optNatLe b c = true) : optNatLe a c = true := by
  cases c with | none => rfl | some _ => cases b with | none => cases h2 | some _ => cases a with | none => cases h1 | some _ => exact Nat.ble_eq.mpr (Nat.le_trans (Nat.ble_eq.mp h1) (Nat.ble_eq.mp h2))
private theorem linCapLe_trans {a b c : Option (Nat × Nat)} (h1 : linCapLe a b = true) (h2 : linCapLe b c = true) : linCapLe a c = true := by
  cases c with | none => rfl | some _ => cases b with | none => cases h2 | some _ => cases a with | none => cases h1 | some _ =>
    simp only [linCapLe, Bool.and_eq_true] at h1 h2 ⊢; exact ⟨Nat.ble_eq.mpr (Nat.le_trans (Nat.ble_eq.mp h1.1) (Nat.ble_eq.mp h2.1)), Nat.ble_eq.mpr (Nat.le_trans (Nat.ble_eq.mp h1.2) (Nat.ble_eq.mp h2.2))⟩

private theorem areg_le_trans {a b c : AReg} (h1 : a.le b = true) (h2 : b.le c = true) : a.le c = true := by
  simp only [AReg.le, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨vkind_le_trans h1.1.1.1.1.1.1.1.1.1.1.1 h2.1.1.1.1.1.1.1.1.1.1.1, bool_le_trans h1.1.1.1.1.1.1.1.1.1.1.2 h2.1.1.1.1.1.1.1.1.1.1.2⟩,
    bool_le_trans h1.1.1.1.1.1.1.1.1.1.2 h2.1.1.1.1.1.1.1.1.1.2⟩, bool_le_trans h1.1.1.1.1.1.1.1.1.2 h2.1.1.1.1.1.1.1.1.2⟩,
    bool_le_trans h1.1.1.1.1.1.1.1.2 h2.1.1.1.1.1.1.1.2⟩, bool_le_trans h1.1.1.1.1.1.1.2 h2.1.1.1.1.1.1.2⟩,
    bool_le_trans h1.1.1.1.1.1.2 h2.1.1.1.1.1.2⟩, bool_le_trans h1.1.1.1.1.2 h2.1.1.1.1.2⟩,
    optNatLe_trans h1.1.1.1.2 h2.1.1.1.2⟩, optNatLe_trans h1.1.1.2 h2.1.1.2⟩, bool_le_trans h1.1.2 h2.1.2⟩, linCapLe_trans h1.2 h2.2⟩

private theorem leRegs_refl : ∀ rs : List AReg, leRegs rs rs = true | [] => rfl | a :: as => by simp only [leRegs, Bool.and_eq_true]; exact ⟨areg_le_refl a, leRegs_refl as⟩
private theorem leRegs_trans : ∀ {a b c : List AReg}, leRegs a b = true → leRegs b c = true → leRegs a c = true
  | [], [], [], _, _ => rfl | _ :: _, _ :: _, _ :: _, h1, h2 => by simp only [leRegs, Bool.and_eq_true] at h1 h2 ⊢; exact ⟨areg_le_trans h1.1 h2.1, leRegs_trans h1.2 h2.2⟩
  | [], _ :: _, _, h1, _ | _ :: _, [], _, h1, _ => nomatch h1 | [], [], _ :: _, _, h2 | _ :: _, _ :: _, [], _, h2 => nomatch h2
private theorem leRegs_join_left : ∀ {a b : List AReg}, a.length = b.length → leRegs a (joinRegs a b) = true
  | [], [], _ => rfl | x :: _, y :: _, h => by simp only [joinRegs, leRegs, Bool.and_eq_true]; exact ⟨areg_le_join_left x y, leRegs_join_left (Nat.succ.inj h)⟩
  | [], _ :: _, h | _ :: _, [], h => nomatch h
private theorem leRegs_join_right : ∀ {a b : List AReg}, a.length = b.length → leRegs b (joinRegs a b) = true
  | [], [], _ => rfl | x :: _, y :: _, h => by simp only [joinRegs, leRegs, Bool.and_eq_true]; exact ⟨areg_le_join_right x y, leRegs_join_right (Nat.succ.inj h)⟩
  | [], _ :: _, h | _ :: _, [], h => nomatch h
private theorem joinRegs_length : ∀ {a b : List AReg}, a.length = b.length → (joinRegs a b).length = a.length
  | [], [], _ => rfl | _ :: _, _ :: _, h => congrArg Nat.succ (joinRegs_length (Nat.succ.inj h)) | [], _ :: _, h | _ :: _, [], h => nomatch h

private theorem leState_refl (st : AState) : leState st st = true := by
  simp only [leState, Bool.and_eq_true, leRegs_refl, true_and]; exact ⟨⟨⟨subsetPairs_of_sub fun _ h => h, subsetPairs_of_sub fun _ h => h⟩, subsetPairs_of_sub fun _ h => h⟩, subsetPairs_of_sub fun _ h => h⟩
private theorem leState_trans {a b c : AState} (h1 : leState a b = true) (h2 : leState b c = true) : leState a c = true := by
  simp only [leState, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨⟨⟨⟨leRegs_trans h1.1.1.1.1 h2.1.1.1.1, subsetPairs_of_sub fun p hp => subsetPairs_mem h1.1.1.1.2 p (subsetPairs_mem h2.1.1.1.2 p hp)⟩, subsetPairs_of_sub fun p hp => subsetPairs_mem h1.1.1.2 p (subsetPairs_mem h2.1.1.2 p hp)⟩, subsetPairs_of_sub fun p hp => subsetPairs_mem h1.1.2 p (subsetPairs_mem h2.1.2 p hp)⟩, subsetPairs_of_sub fun p hp => subsetPairs_mem h1.2 p (subsetPairs_mem h2.2 p hp)⟩
private theorem leState_join_left {a b : AState} (hlen : a.length = b.length) : leState a (joinState a b) = true := by
  simp only [leState, joinState, Bool.and_eq_true]; exact ⟨⟨⟨⟨leRegs_join_left hlen, subsetPairs_of_sub fun _ hp => (interPairs_mem.mp hp).1⟩, subsetPairs_of_sub fun _ hp => (interPairs_mem.mp hp).1⟩, subsetPairs_of_sub fun _ hp => (interPairs_mem.mp hp).1⟩, subsetPairs_of_sub fun _ hp => (interPairs_mem.mp hp).1⟩
private theorem leState_join_right {a b : AState} (hlen : a.length = b.length) : leState b (joinState a b) = true := by
  simp only [leState, joinState, Bool.and_eq_true]; exact ⟨⟨⟨⟨leRegs_join_right hlen, subsetPairs_of_sub fun _ hp => (interPairs_mem.mp hp).2⟩, subsetPairs_of_sub fun _ hp => (interPairs_mem.mp hp).2⟩, subsetPairs_of_sub fun _ hp => (interPairs_mem.mp hp).2⟩, subsetPairs_of_sub fun _ hp => (interPairs_mem.mp hp).2⟩

private theorem stepStmt_props (cfg : StaticCfg) (d : Nat) :
    ∀ (s : FStmt) (st st' : AState) (ro ro' : Nat), stepStmt cfg d s st ro = some (st', ro') → st'.length = st.length ∧ ro' ≤ ro := by
  have hAtom : ∀ (s : FStmt) (st st' : AState) (ro ro' : Nat), stepStmtAtom cfg d s st ro = some (st', ro') → st'.length = st.length ∧ ro' ≤ ro := by
    intro s st st' ro ro' h; dsimp only [stepStmtAtom] at h
    cases ha : stepAtom cfg d s st ro with | none => rw [ha] at h; cases h | some r =>
      rw [ha] at h; cases h; refine ⟨?_, Nat.sub_le _ _⟩; dsimp only [setReg, AState.length]; cases r.ref <;> simp
  intro s; induction s with
  | skip => intro _ _ _ _ h; cases h; exact ⟨rfl, Nat.le_refl _⟩
  | seq s1 s2 ih1 ih2 =>
      intro st st' ro ro' h; rw [stepStmt_seq] at h
      cases h1 : stepStmt cfg d s1 st ro with | none => rw [h1] at h; cases h | some p1 =>
        rw [h1] at h; have hp1 := ih1 st p1.1 ro p1.2 h1; have hp2 := ih2 p1.1 st' p1.2 ro' h; exact ⟨hp2.1.trans hp1.1, Nat.le_trans hp2.2 hp1.2⟩
  | ifTrue c sT sE ihT ihE =>
      intro st st' ro ro' h; rw [stepStmt_ifTrue] at h
      cases hT : stepStmt cfg d sT (refineIfTrue st c) ro with | none => rw [hT] at h; cases h | some p1 =>
        cases hE : stepStmt cfg d sE st ro with | none => rw [hT, hE] at h; cases h | some p2 =>
          rw [hT, hE] at h; cases h; have hp1 := ihT (refineIfTrue st c) p1.1 ro p1.2 hT; have hp2 := ihE st p2.1 ro p2.2 hE
          exact ⟨(joinRegs_length (hp1.1.trans ((refineIfTrue_length st c).trans hp2.1.symm))).trans (hp1.1.trans (refineIfTrue_length st c)), Nat.le_trans (natMin_le_left _ _) hp1.2⟩
  | whileTrue _ body ihB =>
      intro st st' ro ro' h
      have hW : ∀ (st0 : AState) (next : AState → Option (AState × Nat)),
          (∀ c1, c1.length = st0.length → next c1 = some (st', ro') → st'.length = st0.length ∧ ro' ≤ ro) →
          stepWhileStep (stepStmt cfg d body st0 ro) st0 ro next = some (st', ro') → st'.length = st0.length ∧ ro' ≤ ro := by
        intro st0 next hN hws; dsimp only [stepWhileStep] at hws
        cases hb : stepStmt cfg d body st0 ro with | none => rw [hb] at hws; cases hws | some p1 =>
          rw [hb] at hws; dsimp only at hws; split_ifs at hws with hne hle
          · cases hws; exact ⟨rfl, Nat.le_refl _⟩
          · exact hN (joinState st0 p1.1) (joinRegs_length (ihB st0 p1.1 ro p1.2 hb).1.symm) hws
      rw [stepStmt_whileTrue] at h
      exact hW st _ (fun c1 hc1 h1 => let r1 := hW c1 _ (fun c2 hc2 h2 => let r2 := hW c2 _ (fun _ _ h3 => by cases h3) h2; ⟨r2.1.trans hc2, r2.2⟩) h1; ⟨r1.1.trans hc1, r1.2⟩) h
  | _ => intro st st' ro ro' h; dsimp only [stepStmt] at h; exact hAtom _ st st' ro ro' h

private theorem stepStmt_while_inv (cfg : StaticCfg) (d : Nat) (cond : FVar) (body : FStmt) (st : AState) (ro : Nat) {st' : AState} {ro' : Nat}
    (h : stepStmt cfg d (.whileTrue cond body) st ro = some (st', ro')) :
    ro' = ro ∧ leState st st' = true ∧ st'.length = st.length ∧ ∃ s1, stepStmt cfg d body st' ro = some (s1, ro) ∧ leState s1 st' = true := by
  have hStep : ∀ (st0 : AState) (next : AState → Option (AState × Nat)),
      (∀ c, leState st0 c = true → c.length = st0.length → next c = some (st', ro') →
        ro' = ro ∧ leState c st' = true ∧ st'.length = c.length ∧ ∃ s1, stepStmt cfg d body st' ro = some (s1, ro) ∧ leState s1 st' = true) →
      stepWhileStep (stepStmt cfg d body st0 ro) st0 ro next = some (st', ro') →
      ro' = ro ∧ leState st0 st' = true ∧ st'.length = st0.length ∧ ∃ s1, stepStmt cfg d body st' ro = some (s1, ro) ∧ leState s1 st' = true := by
    intro st0 next hN hws; dsimp only [stepWhileStep] at hws
    cases hb : stepStmt cfg d body st0 ro with | none => rw [hb] at hws; cases hws | some p1 =>
      rw [hb] at hws; dsimp only at hws; split_ifs at hws with hne hle
      · cases hws; have hEq : p1.2 = ro := Nat.beq_eq.mp (by cases h : Nat.beq p1.2 ro <;> simp [h] at hne ⊢)
        exact ⟨rfl, leState_refl st', rfl, p1.1, hEq ▸ hb, hle⟩
      · have hlen := (stepStmt_props cfg d body st0 p1.1 ro p1.2 hb).1
        have hjl : (joinState st0 p1.1).length = st0.length := joinRegs_length hlen.symm
        have hleJ := leState_join_left hlen.symm
        obtain ⟨hr, hlc, hcl, hEx⟩ := hN (joinState st0 p1.1) hleJ hjl hws
        exact ⟨hr, leState_trans hleJ hlc, hcl.trans hjl, hEx⟩
  rw [stepStmt_whileTrue] at h
  exact hStep st _ (fun c1 _ _ h1 => hStep c1 _ (fun c2 _ _ h2 => hStep c2 _ (fun _ _ _ h3 => by cases h3) h2) h1) h

private def RefUpdOk (cfg : StaticCfg) (env : FEnv) (val : FVal) : RefUpd → Prop
  | .none => True | .mov src => val = env src | .tagOf src => ∃ t p, env src = .tagged t p ∧ val = .nat t
  | .payOf src => ∃ t, env src = .tagged t val
  | .tagVars tz tb => (∀ x, tz = some x → val = .bool true → ∃ p, env x = .tagged 0 p) ∧ (∀ x, tb = some x → val = .bool true → ∃ p, env x = .tagged cfg.bytesTag p)

private theorem envTyped_setReg {cfg : StaticCfg} {B M H : Nat} {st : AState} {env : FEnv} {d : FVar} {val : FVal} {a : AReg} {u : RefUpd}
    (ht : EnvTyped cfg B M H st env) (hd : d < st.length) (hval : ValRegOk cfg B M H a val) (hu : RefUpdOk cfg env val u) :
    EnvTyped cfg B M H (setReg st d a u) (Function.update env d val) := by
  have hRegs : ∀ i (hi : i < (st.regs.set d a).length), ValRegOk cfg B M H (st.regs.set d a)[i] (Function.update env d val i) := by
    intro i hi; have hi' : i < st.regs.length := by simpa using hi
    by_cases heq : i = d
    · subst heq; simp only [List.getElem_set_self, Function.update_self]; exact hval
    · rw [List.getElem_set_ne (Ne.symm heq), Function.update_of_ne heq]; exact ht.regsOk i hi'
  have hTO : ∀ r x, (r, x) ∈ clearPairs d st.tagOf → ∃ t p, Function.update env d val x = .tagged t p ∧ Function.update env d val r = .nat t :=
    fun r x h => let ⟨hm, hr, hx⟩ := clearPairs_mem h; by rw [Function.update_of_ne hx, Function.update_of_ne hr]; exact ht.tagOfOk r x hm
  have hPO : ∀ r x, (r, x) ∈ clearPairs d st.payOf → ∃ t, Function.update env d val x = .tagged t (Function.update env d val r) :=
    fun r x h => let ⟨hm, hr, hx⟩ := clearPairs_mem h; by rw [Function.update_of_ne hx, Function.update_of_ne hr]; exact ht.payOfOk r x hm
  have hTZ : ∀ r x, (r, x) ∈ clearPairs d st.tagZero → Function.update env d val r = .bool true → ∃ p, Function.update env d val x = .tagged 0 p :=
    fun r x h hb => let ⟨hm, hr, hx⟩ := clearPairs_mem h; by rw [Function.update_of_ne hr] at hb; rw [Function.update_of_ne hx]; exact ht.tagZeroOk r x hm hb
  have hTB : ∀ r x, (r, x) ∈ clearPairs d st.tagBytes → Function.update env d val r = .bool true → ∃ p, Function.update env d val x = .tagged cfg.bytesTag p :=
    fun r x h hb => let ⟨hm, hr, hx⟩ := clearPairs_mem h; by rw [Function.update_of_ne hr] at hb; rw [Function.update_of_ne hx]; exact ht.tagBytesOk r x hm hb
  cases u with
  | none => exact ⟨hRegs, hTO, hPO, hTZ, hTB⟩
  | mov src =>
      refine ⟨hRegs, ?_, ?_, ?_, ?_⟩
      · intro r x h; rcases addPairOpt_mem h with h1 | ⟨rfl, hlk, hx⟩; { exact hTO r x h1 }; { rw [Function.update_of_ne hx, Function.update_self, hu]; exact ht.tagOfOk src x (lookupPair_mem hlk) }
      · intro r x h; rcases addPairOpt_mem h with h1 | ⟨rfl, hlk, hx⟩; { exact hPO r x h1 }; { rw [Function.update_of_ne hx, Function.update_self, hu]; exact ht.payOfOk src x (lookupPair_mem hlk) }
      · intro r x h hb; rcases addPairOpt_mem h with h1 | ⟨rfl, hlk, hx⟩; { exact hTZ r x h1 hb }; { rw [Function.update_self, hu] at hb; rw [Function.update_of_ne hx]; exact ht.tagZeroOk src x (lookupPair_mem hlk) hb }
      · intro r x h hb; rcases addPairOpt_mem h with h1 | ⟨rfl, hlk, hx⟩; { exact hTB r x h1 hb }; { rw [Function.update_self, hu] at hb; rw [Function.update_of_ne hx]; exact ht.tagBytesOk src x (lookupPair_mem hlk) hb }
  | tagOf _ => refine ⟨hRegs, fun r x h => by dsimp only [setReg] at h; rcases addPairOpt_mem h with h1 | ⟨rfl, hEq, hx⟩; { exact hTO r x h1 }; { cases hEq; rw [Function.update_of_ne hx, Function.update_self]; exact hu }, hPO, hTZ, hTB⟩
  | payOf _ => refine ⟨hRegs, hTO, fun r x h => by dsimp only [setReg] at h; rcases addPairOpt_mem h with h1 | ⟨rfl, hEq, hx⟩; { exact hPO r x h1 }; { cases hEq; rw [Function.update_of_ne hx, Function.update_self]; exact hu }, hTZ, hTB⟩
  | tagVars _ _ =>
      refine ⟨hRegs, hTO, hPO,
      fun r x h hb => by rcases addPairOpt_mem h with h1 | ⟨rfl, hEq, hx⟩; { exact hTZ r x h1 hb }; { rw [Function.update_self] at hb; rw [Function.update_of_ne hx]; exact hu.1 x hEq hb },
      fun r x h hb => by rcases addPairOpt_mem h with h1 | ⟨rfl, hEq, hx⟩; { exact hTB r x h1 hb }; { rw [Function.update_self] at hb; rw [Function.update_of_ne hx]; exact hu.2 x hEq hb }⟩

private theorem getRegList_eq : ∀ {regs : List AReg} {r : Nat} (hr : r < regs.length), getRegList regs r = regs[r]
  | _ :: _, 0, _ => rfl | _ :: _, _ + 1, hr => getRegList_eq (Nat.lt_of_succ_lt_succ hr)
private theorem getReg_eq {st : AState} {r : Nat} (hr : r < st.length) : getReg st r = st.regs[r] := getRegList_eq hr
private theorem initAStateAux_length (cfg : StaticCfg) (fnId arity : Nat) : ∀ i n, (initAStateAux cfg fnId arity i n).length = n
  | _, 0 => rfl | i, n + 1 => congrArg Nat.succ (initAStateAux_length cfg fnId arity (i + 1) n)
private theorem initAState_length (cfg : StaticCfg) (fnId : Nat) (f : FFunc) : (initAState cfg fnId f).length = f.nLocals := initAStateAux_length cfg fnId f.arity 0 f.nLocals
private theorem initAStateAux_getElem (cfg : StaticCfg) (fnId arity : Nat) :
    ∀ i n k (hk : k < (initAStateAux cfg fnId arity i n).length), (initAStateAux cfg fnId arity i n)[k] = if i + k < arity then cfg.effFnArgReg fnId (i + k) else AReg.defSmall
  | _, 0, _, hk => nomatch hk
  | i, _ + 1, 0, _ => by
      simp only [initAStateAux, List.getElem_cons_zero, Nat.add_zero]; by_cases h : i < arity
      · simp only [Nat.blt, Nat.ble_eq.mpr h, ↓reduceIte, h]
      · have hb : Nat.blt i arity = false := by cases h1 : Nat.blt i arity with | false => rfl | true => exact absurd (Nat.ble_eq.mp h1) h
        simp only [hb, Bool.false_eq_true, ↓reduceIte, h]
  | i, n + 1, k + 1, hk => by simp only [initAStateAux, List.getElem_cons_succ]; rw [initAStateAux_getElem cfg fnId arity (i + 1) n k (Nat.lt_of_succ_lt_succ hk), show i + 1 + k = i + (k + 1) by rw [Nat.add_assoc, Nat.add_comm 1 k]]
private theorem initAState_getElem (cfg : StaticCfg) (fnId : Nat) (f : FFunc) {k : Nat} (hk : k < f.nLocals) :
    (initAState cfg fnId f).regs[k]'(by change k < (initAState cfg fnId f).length; rw [initAState_length]; exact hk) = if k < f.arity then cfg.effFnArgReg fnId k else AReg.defSmall := by
  simpa only [initAState, Nat.zero_add] using initAStateAux_getElem cfg fnId f.arity 0 f.nLocals k (by rw [initAStateAux_length]; exact hk)

private theorem fvalSmallList_get {B M : Nat} : ∀ {vs : List FVal} {i : Nat} {v : FVal}, FValSmallList B M vs → vs[i]? = some v → FValSmall B M v
  | _ :: _, 0, _, ⟨h1, _⟩, h => by cases h; exact h1 | _ :: _, _ + 1, _, ⟨_, h2⟩, h => fvalSmallList_get h2 h
private theorem fvalSmallList_set {B M : Nat} : ∀ {vs : List FVal} {i : Nat} {v : FVal}, FValSmallList B M vs → FValSmall B M v → FValSmallList B M (vs.set i v)
  | [], _, _, _, _ => trivial | _ :: _, 0, _, ⟨_, h2⟩, hv => ⟨hv, h2⟩ | _ :: _, _ + 1, _, ⟨h1, h2⟩, hv => ⟨h1, fvalSmallList_set h2 hv⟩
private theorem fvalStateFields_get {isAvlField : Nat → Bool} {B M H : Nat} :
    ∀ {j : Nat} {vs : List FVal} {i : Nat} {v : FVal}, FValStateFields isAvlField B M H j vs → vs[i]? = some v → (if isAvlField (j + i) then AvlValOk B M H v else FValSmall B M v)
  | _, _ :: _, 0, _, ⟨h1, _⟩, h => by cases h; rw [Nat.add_zero]; exact h1
  | j, _ :: _, i + 1, _, ⟨_, h2⟩, h => by rw [show j + (i + 1) = (j + 1) + i by rw [Nat.add_assoc, Nat.add_comm i 1]]; exact fvalStateFields_get h2 h
private theorem fvalStateFields_set {isAvlField : Nat → Bool} {B M H : Nat} :
    ∀ {j : Nat} {vs : List FVal} {i : Nat} {v : FVal}, FValStateFields isAvlField B M H j vs →
      (if isAvlField (j + i) then AvlValOk B M H v else FValSmall B M v) → FValStateFields isAvlField B M H j (vs.set i v)
  | _, [], _, _, _, _ => trivial
  | _, _ :: _, 0, _, ⟨_, h2⟩, hv => ⟨by rw [Nat.add_zero] at hv; exact hv, h2⟩
  | j, _ :: _, i + 1, _, ⟨h1, h2⟩, hv => ⟨h1, fvalStateFields_set h2 ((show j + (i + 1) = (j + 1) + i by rw [Nat.add_assoc, Nat.add_comm i 1]) ▸ hv)⟩

/-! ### 3B. Polymorphic Built-In AVL Safety (`avlAddBudget`, `fExecSafe_avlAddBudget_core`) -/

private noncomputable def stmtAvlOnly (baseFnId : Nat) : FStmt → Bool
  | .seq s1 s2 | .ifTrue _ s1 s2 => stmtAvlOnly baseFnId s1 && stmtAvlOnly baseFnId s2
  | .whileTrue _ b => stmtAvlOnly baseFnId b
  | .call _ fnId _ => Nat.ble baseFnId fnId && Nat.ble fnId (baseFnId + 4)
  | .oracle .. => false
  | _ => true

private theorem ble_avl_in_range (b k : Nat) (hk : k ≤ 4) : (Nat.ble b (b + k) && Nat.ble (b + k) (b + 4)) = true :=
  Bool.and_eq_true _ _ |>.mpr ⟨Nat.ble_eq.mpr (Nat.le_add_right b k), Nat.ble_eq.mpr (Nat.add_le_add_left hk b)⟩

private theorem avlFns_stmtAvlOnly (b i : Nat) (hi : i < 5) : stmtAvlOnly b ((avlFns b)[i]).body = true := by
  have h0' : (Nat.ble b b && Nat.ble b (b + 4)) = true := by have h := ble_avl_in_range b 0 (Nat.zero_le 4); rw [Nat.add_zero] at h; exact h
  have h1 := ble_avl_in_range b 1 (by decide); have h2 := ble_avl_in_range b 2 (by decide); have h4 := ble_avl_in_range b 4 (by decide)
  have hUnp : ∀ t p k v l r, stmtAvlOnly b (Computational.Proofs.WordRAMVM.FunVM.Lib.Avl.avlUnpackNode t p k v l r) = true := fun _ _ _ _ _ _ => rfl
  match i, hi with
  | 0, _ | 3, _ => rfl
  | 1, _ => change stmtAvlOnly b (avlMkNodeFn b).body = true; simp only [avlMkNodeFn, avlHeightId, stmtAvlOnly, Computational.Proofs.WordRAMVM.FunVM.Lib.Avl.seqList, h0', Bool.and_true]
  | 2, _ =>
      change stmtAvlOnly b (avlBalanceFn b).body = true
      have hL : stmtAvlOnly b (Computational.Proofs.WordRAMVM.FunVM.Lib.Avl.avlBalanceLeftStmt b) = true := by
        simp only [Computational.Proofs.WordRAMVM.FunVM.Lib.Avl.avlBalanceLeftStmt, avlHeightId, avlMkNodeId, stmtAvlOnly, hUnp, h0', h1, Bool.and_true]
      have hR : stmtAvlOnly b (Computational.Proofs.WordRAMVM.FunVM.Lib.Avl.avlBalanceRightStmt b) = true := by
        simp only [Computational.Proofs.WordRAMVM.FunVM.Lib.Avl.avlBalanceRightStmt, avlHeightId, avlMkNodeId, stmtAvlOnly, hUnp, h0', h1, Bool.and_true]
      simp only [avlBalanceFn, avlHeightId, avlMkNodeId, stmtAvlOnly, Computational.Proofs.WordRAMVM.FunVM.Lib.Avl.seqList, h0', h1, hL, hR, Bool.and_true]
  | 4, _ =>
      change stmtAvlOnly b (avlInsertFn b).body = true
      simp only [avlInsertFn, avlInsertId, avlBalanceId, stmtAvlOnly, Computational.Proofs.WordRAMVM.FunVM.Lib.Avl.seqList, hUnp, h2, h4, Bool.and_true]

private theorem evalFStmtStep_avlOnly {ι : Type} {W : OracleSpec ι} {oh0 oh1 : OracleHandler W} {p : FProg} {baseFnId : Nat} (hp : HasAvlFns p baseFnId) (rec1 rec0 : FStmt → FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost)))
    (hRec : ∀ s env, stmtAvlOnly baseFnId s = true → rec1 s env = rec0 s env ∧ ∀ e c, some (e, c) ∈ support (rec0 s env) → c.q = 0) :
    ∀ s env, stmtAvlOnly baseFnId s = true → evalFStmtStep oh1 p rec1 s env = evalFStmtStep oh0 p rec0 s env ∧ ∀ e c, some (e, c) ∈ support (evalFStmtStep oh0 p rec0 s env) → c.q = 0 := by
  have hPureA : ∀ (s : FStmt) (env : FEnv), evalFStmtStep oh1 p rec1 s env = pure (evalPureAtom s env) → evalFStmtStep oh0 p rec0 s env = pure (evalPureAtom s env) →
      evalFStmtStep oh1 p rec1 s env = evalFStmtStep oh0 p rec0 s env ∧ ∀ e c, some (e, c) ∈ support (evalFStmtStep oh0 p rec0 s env) → c.q = 0 :=
    fun _ _ h1 h0 => ⟨h1.trans h0.symm, fun _ _ hm => by rw [h0, mem_support_pure_iff] at hm; exact evalPureAtom_q_zero hm.symm⟩
  intro s; induction s with
  | skip => intro _ _; exact ⟨rfl, fun _ _ h => by simp [evalFStmtStep] at h; rcases h with ⟨_, rfl⟩; rfl⟩
  | seq _ s2 ih1 ih2 =>
      intro env hs; simp only [stmtAvlOnly, Bool.and_eq_true] at hs; obtain ⟨he1, hq1⟩ := ih1 env hs.1
      exact ⟨by simp only [evalFStmtStep, he1, fOptBind]; congr 1; funext x; cases x with | none => rfl | some ec => simp only [(ih2 ec.1 hs.2).1],
        fun _ _ hc => by dsimp only [evalFStmtStep] at hc; obtain ⟨ec1, hx, h2⟩ := mem_support_fOptBind_some hc; obtain ⟨ec2, hy, h3⟩ := mem_support_fOptMap_some h2; cases h3; change ec1.2.q + ec2.2.q = 0; rw [hq1 ec1.1 ec1.2 hx, (ih2 ec1.1 hs.2).2 ec2.1 ec2.2 hy]⟩
  | ifTrue c _ _ ihT ihE =>
      intro env hs; simp only [stmtAvlOnly, Bool.and_eq_true] at hs
      have hBr : ∀ {s' : FStmt}, evalFStmtStep oh1 p rec1 s' env = evalFStmtStep oh0 p rec0 s' env → (∀ e c', some (e, c') ∈ support (evalFStmtStep oh0 p rec0 s' env) → c'.q = 0) →
          fOptMap (fun (env', c') => (env', ({ steps := 1 } : FCost) + c')) (evalFStmtStep oh1 p rec1 s' env) = fOptMap (fun (env', c') => (env', ({ steps := 1 } : FCost) + c')) (evalFStmtStep oh0 p rec0 s' env) ∧
          ∀ e c', some (e, c') ∈ support (fOptMap (fun (env', c') => (env', ({ steps := 1 } : FCost) + c')) (evalFStmtStep oh0 p rec0 s' env)) → c'.q = 0 :=
        fun he hq => ⟨congrArg _ he, fun _ _ h => by obtain ⟨ec, hx, h2⟩ := mem_support_fOptMap_some h; cases h2; change 0 + ec.2.q = 0; rw [hq ec.1 ec.2 hx]⟩
      cases hc : env c with
      | bool b => cases b with
        | true => obtain ⟨he, hq⟩ := ihT env hs.1; simpa only [evalFStmtStep, hc] using hBr he hq
        | false => obtain ⟨he, hq⟩ := ihE env hs.2; simpa only [evalFStmtStep, hc] using hBr he hq
      | _ => exact ⟨by simp only [evalFStmtStep, hc], fun _ _ h => by simp [evalFStmtStep, hc] at h⟩
  | whileTrue c body _ => intro env hs; simp only [stmtAvlOnly] at hs; cases hc : env c with
    | bool b => cases b with
      | false => simp [evalFStmtStep, hc]
      | true =>
          obtain ⟨heB, hqB⟩ := hRec body env hs
          exact ⟨by simp only [evalFStmtStep, hc, heB, fOptBind]; congr 1; funext x; cases x with | none => rfl | some ec => simp only [(hRec (.whileTrue c body) ec.1 hs).1],
            fun _ _ h => by simp only [evalFStmtStep, hc] at h; obtain ⟨ec1, hx, h2⟩ := mem_support_fOptBind_some h; obtain ⟨ec2, hy, h3⟩ := mem_support_fOptMap_some h2; cases h3; change 0 + ec1.2.q + ec2.2.q = 0; rw [hqB ec1.1 ec1.2 hx, (hRec (.whileTrue c body) ec1.1 hs).2 ec2.1 ec2.2 hy]⟩
    | _ => exact ⟨by simp only [evalFStmtStep, hc], fun _ _ h => by simp [evalFStmtStep, hc] at h⟩
  | call _ fnId args =>
      intro env hs; simp only [stmtAvlOnly, Bool.and_eq_true] at hs
      have hOff : fnId - baseFnId < 5 := Nat.lt_succ_of_le (Nat.sub_le_of_le_add (Nat.add_comm baseFnId 4 ▸ Nat.ble_eq.mp hs.2))
      have hfn : p[fnId]? = some (avlFns baseFnId)[fnId - baseFnId] := by have h := hp (fnId - baseFnId) hOff; rw [Nat.add_sub_of_le (Nat.ble_eq.mp hs.1)] at h; exact h
      simp only [evalFStmtStep, hfn]; split_ifs with har
      · obtain ⟨heB, hqB⟩ := hRec ((avlFns baseFnId)[fnId - baseFnId]).body (mkCalleeEnv (args.map env)) (avlFns_stmtAvlOnly baseFnId (fnId - baseFnId) hOff)
        exact ⟨by rw [heB], fun _ _ h => by obtain ⟨ec, hx, h2⟩ := mem_support_fOptMap_some h; cases h2; change 0 + ec.2.q = 0; rw [hqB ec.1 ec.2 hx]⟩
      · exact ⟨rfl, fun _ _ h => by simp at h⟩
  | randBytes _ _ => intro _ _; exact ⟨rfl, fun _ _ h => by simp only [evalFStmtStep, mem_support_bind_iff] at h; rcases h with ⟨_, _, h2⟩; simp at h2; rcases h2 with ⟨_, rfl⟩; rfl⟩
  | oracle _ _ _ _ _ _ => intro _ hs; simp [stmtAvlOnly] at hs
  | _ => intro env _; exact hPureA _ env rfl rfl

private theorem evalFStmt_avlOnly {ι : Type} {W : OracleSpec ι} {oh0 oh1 : OracleHandler W} {p : FProg} {baseFnId : Nat}
    (hp : HasAvlFns p baseFnId) (fuel : Nat) : ∀ s env, stmtAvlOnly baseFnId s = true →
      evalFStmt oh1 p fuel s env = evalFStmt oh0 p fuel s env ∧ ∀ e c, some (e, c) ∈ support (evalFStmt oh0 p fuel s env) → c.q = 0 := by
  induction fuel with
  | zero => exact evalFStmtStep_avlOnly hp _ _ fun _ _ _ => ⟨rfl, fun _ _ h => by simp at h⟩
  | succ _ ih => exact evalFStmtStep_avlOnly hp _ _ ih

private theorem evalFStmt_avlOnly_map {ι : Type} {W : OracleSpec ι} {s b h baseFnId : Nat} {oh0 oh1 : OracleHandler W} {p : FProg}
    (hp : HasAvlFns p baseFnId) (fuel : Nat) (stmt : FStmt) (env : FEnv) (hs : stmtAvlOnly baseFnId stmt = true) :
    evalFStmt oh1 p fuel stmt env = mapAddQ s b h <$> evalFStmt oh0 p fuel stmt env := by
  obtain ⟨heq, hq⟩ := evalFStmt_avlOnly (oh0 := oh0) (oh1 := oh1) hp fuel stmt env hs; rw [heq]; symm
  calc mapAddQ s b h <$> evalFStmt oh0 p fuel stmt env = id <$> evalFStmt oh0 p fuel stmt env :=
        map_congr_support fun x hx => by cases x with | none => rfl | some ec => simp [mapAddQ, addQCost_noQ s b h (hq ec.1 ec.2 hx)]
    _ = evalFStmt oh0 p fuel stmt env := id_map _

private theorem fvalNatOnlyList_get {B : Nat} : ∀ {vs : List FVal} {i : Nat} {v : FVal}, FValNatOnlyList B vs → vs[i]? = some v → FValNatOnly B v
  | _ :: _, 0, _, ⟨h1, _⟩, h => by cases h; exact h1 | _ :: _, _ + 1, _, ⟨_, h2⟩, h => fvalNatOnlyList_get h2 h
private theorem fvalNatOnlyList_map {B : Nat} {env : FEnv} (h : ∀ x, FValNatOnly B (env x)) : ∀ args : List FVar, FValNatOnlyList B (args.map env)
  | [] => trivial | a :: as => ⟨h a, fvalNatOnlyList_map h as⟩
private theorem fvalNatOnly_mkCalleeEnv {B : Nat} {vs : List FVal} (h : FValNatOnlyList B vs) : ∀ x, FValNatOnly B (mkCalleeEnv vs x) := fun x => by
  dsimp only [mkCalleeEnv]; rw [List.getD_eq_getElem?_getD]; cases hx : vs[x]? with | none => trivial | some _ => exact fvalNatOnlyList_get h hx

private theorem avlTree_toFVal_natOnly_gen {B : Nat} (hB1 : 1 ≤ B) : ∀ {t : AvlTree}, t.wf → t.height ≤ B → t.AllKV (fun _ v => FValNatOnly B v) → FValNatOnly B t.toFVal
  | .empty, _, _, _ => ⟨Nat.zero_le _, trivial⟩
  | .node _ _ h l r, ⟨hlw, hrw, _, _, hheq, _, _⟩, hH, ⟨hv, hlk, hrk⟩ => by
      change h ≤ B at hH
      exact ⟨hB1, trivial, hv, hH, avlTree_toFVal_natOnly_gen hB1 hlw (Nat.le_trans (hheq ▸ Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_left _ 1)) hH) hlk,
        avlTree_toFVal_natOnly_gen hB1 hrw (Nat.le_trans (hheq ▸ Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_left _ 1)) hH) hrk, trivial⟩

private theorem avlTree_lookup_small {B M : Nat} (hB1 : 1 ≤ B) : ∀ {t : AvlTree} (k : List UInt8), t.AllKV (fun _ v => FValSmall B M v) →
    FValSmall B M (Computational.Proofs.WordRAMVM.FunVM.Lib.Avl.optToFVal (t.lookup k))
  | .empty, _, _ => ⟨Nat.zero_le _, trivial⟩
  | .node _ _ _ _ _, k, ⟨hv, hlk, hrk⟩ => by simp only [AvlTree.lookup]; split_ifs; { exact ⟨hB1, hv⟩ }; { exact avlTree_lookup_small hB1 k hlk }; { exact avlTree_lookup_small hB1 k hrk }

/-- Atomic add-budget analyzer for AVL helper functions (`avlHeight`, `avlMkNode`, `avlBalance`, `avlGet`). -/
@[expose] noncomputable def avlAddBudgetAtom (baseFnId allow : Nat) (s : FStmt) (r6 : Bool) : Option (Nat × Bool) :=
  match s with
  | .constNat d k => if k ≤ 1 then some (0, if d == 6 then k == 1 else r6) else none
  | .mov d _ | .constBool d _ | .constUnit d | .bytesEq d _ _ | .bytesLt d _ _ | .mkTuple d _ | .getField d _ _ | .getTag d _ | .getPay d _ => some (0, if d == 6 then false else r6)
  | .mkTag d t _ => if t ≤ 1 then some (0, if d == 6 then false else r6) else none
  | .natOp d op _ b => match op with | .eq | .lt | .le => some (0, if d == 6 then false else r6) | .add => if r6 && b == 6 then some (1, if d == 6 then false else r6) else none | _ => none
  | .call d fnId args => if fnId == baseFnId && args.length == 1 && 1 ≤ allow then some (0, if d == 6 then false else r6)
      else if fnId == baseFnId + 1 && args.length == 4 && 2 ≤ allow then some (1, if d == 6 then false else r6) else none
  | _ => none

/-- Statement add-budget analyzer for AVL helpers installed at `baseFnId`. -/
@[expose] noncomputable def avlAddBudget (baseFnId allow : Nat) : FStmt → Bool → Option (Nat × Bool)
  | .skip, r6 => some (0, r6)
  | .seq s1 s2, r6 => match avlAddBudget baseFnId allow s1 r6 with
      | none => none | some (k1, r1) => match avlAddBudget baseFnId allow s2 r1 with | none => none | some (k2, r2) => some (k1 + k2, r2)
  | .ifTrue _ sT sE, r6 => match avlAddBudget baseFnId allow sT r6, avlAddBudget baseFnId allow sE r6 with
      | some (k1, r1), some (k2, r2) => some (max k1 k2, r1 && r2) | _, _ => none
  | .whileTrue _ body, r6 => match avlAddBudget baseFnId allow body r6 with | some (0, r') => if !r6 || r' then some (0, r6) else none | _ => none
  | s@(.constNat ..), r6 | s@(.mov ..), r6 | s@(.constBool ..), r6 | s@(.constUnit ..), r6 | s@(.bytesEq ..), r6 | s@(.bytesLt ..), r6
  | s@(.mkTuple ..), r6 | s@(.getField ..), r6 | s@(.getTag ..), r6 | s@(.getPay ..), r6 | s@(.mkTag ..), r6 | s@(.natOp ..), r6
  | s@(.call ..), r6 => avlAddBudgetAtom baseFnId allow s r6
  | _, _ => none

private theorem upd_r6_false {d : FVar} {r6 : Bool} {env : FEnv} {v : FVal} (hr6 : r6 = true → env 6 = .nat 1) :
    (if (d == 6) = true then false else r6) = true → Function.update env d v 6 = .nat 1 := by
  split_ifs with h6; { intro h; cases h }; { intro h; rw [Function.update_of_ne (fun he => h6 (by subst he; rfl))]; exact hr6 h }

private def isTrivSafeStmt : FStmt → Prop | .seq .. | .ifTrue .. | .whileTrue .. | .call .. | .natOp .. => False | _ => True

private theorem fExecSafe_triv {ι : Type} {W : OracleSpec ι} {w fuel cd : Nat} {o : OracleHandler W} {p : FProg} :
    ∀ {s : FStmt} {env : FEnv}, isTrivSafeStmt s → FExecSafe w o p fuel cd s env
  | .seq .., _, hs | .ifTrue .., _, hs | .whileTrue .., _, hs | .call .., _, hs | .natOp .., _, hs => False.elim hs
  | .skip, _, _ | .mov .., _, _ | .constUnit .., _, _ | .constBool .., _, _ | .constNat .., _, _ | .constZeroBytes .., _, _ | .constBytesLit .., _, _ | .boolNot .., _, _ | .mkTuple .., _, _ | .getField .., _, _ | .setField .., _, _ | .mkTag .., _, _ | .getTag .., _, _ | .getPay .., _, _ | .mkNil .., _, _ | .mkCons .., _, _ | .isNil .., _, _ | .head .., _, _ | .tail .., _, _ | .bytesLen .., _, _ | .bytesEq .., _, _ | .bytesLt .., _, _ | .bytesConcat .., _, _ | .bytesSlice .., _, _ | .bytesXor .., _, _ | .bytesAt .., _, _ | .bytesOfByte .., _, _ | .randBytes .., _, _ | .oracle .., _, _ => by cases fuel <;> simp only [FExecSafe]

private theorem natOnly_upd {B : Nat} {env : FEnv} {d : FVar} {v : FVal} (hEnv : ∀ x, FValNatOnly B (env x)) (hv : FValNatOnly B v) :
    ∀ x, FValNatOnly B (Function.update env d v x) := fun x => by by_cases hx : x = d; { subst hx; rw [Function.update_self]; exact hv }; { rw [Function.update_of_ne hx]; exact hEnv x }

structure AvlSafeOk {ι : Type} {W : OracleSpec ι} (w : Nat) (o : OracleHandler W) (p : FProg) (fuel cd B k : Nat) (r6' : Bool) (s : FStmt) (env : FEnv) : Prop where
  safe : FExecSafe w o p fuel cd s env
  post : ∀ e' c, some (e', c) ∈ support (evalFStmt o p fuel s env) → (∀ x, FValNatOnly (B + k) (e' x)) ∧ (r6' = true → e' 6 = .nat 1)

private theorem fExecSafe_avlAddBudget_step {ι : Type} {W : OracleSpec ι} {w : Nat} {o : OracleHandler W} {p : FProg} (baseFnId allow fuel : Nat)
    (hWhile : ∀ c body cd B k r6 r6' env, 1 ≤ B → B + k < 2 ^ w → allow ≤ cd → (∀ x, FValNatOnly B (env x)) → (r6 = true → env 6 = .nat 1) →
      avlAddBudget baseFnId allow (.whileTrue c body) r6 = some (k, r6') → none ∉ support (evalFStmt o p fuel (.whileTrue c body) env) →
      AvlSafeOk w o p fuel cd B k r6' (.whileTrue c body) env)
    (hCall : ∀ d fnId args cd B k r6 r6' env, 1 ≤ B → B + k < 2 ^ w → allow ≤ cd → (∀ x, FValNatOnly B (env x)) → (r6 = true → env 6 = .nat 1) →
      avlAddBudget baseFnId allow (.call d fnId args) r6 = some (k, r6') → none ∉ support (evalFStmt o p fuel (.call d fnId args) env) →
      AvlSafeOk w o p fuel cd B k r6' (.call d fnId args) env) :
    ∀ (s : FStmt) (cd B k : Nat) (r6 r6' : Bool) (env : FEnv), 1 ≤ B → B + k < 2 ^ w → allow ≤ cd → (∀ x, FValNatOnly B (env x)) →
      (r6 = true → env 6 = .nat 1) → avlAddBudget baseFnId allow s r6 = some (k, r6') → none ∉ support (evalFStmt o p fuel s env) →
      AvlSafeOk w o p fuel cd B k r6' s env := by
  have hPureOk : ∀ {s : FStmt} {cd B : Nat} {r6 : Bool} {env : FEnv} {d : FVar}, isTrivSafeStmt s →
      (evalFStmt o p fuel s env = pure (evalPureAtom s env)) → (∀ x, FValNatOnly B (env x)) → (r6 = true → env 6 = .nat 1) →
      (∀ e' c, evalPureAtom s env = some (e', c) → ∃ v, e' = Function.update env d v ∧ FValNatOnly B v) →
      AvlSafeOk w o p fuel cd B 0 (if d == 6 then false else r6) s env := fun hs hEq hEnv hr6 hP =>
    ⟨fExecSafe_triv hs, fun e' c hm => by
      rw [hEq, mem_support_pure_iff] at hm; obtain ⟨v, rfl, hv⟩ := hP e' c hm.symm; exact ⟨natOnly_upd hEnv hv, upd_r6_false hr6⟩⟩
  intro s; induction s with
  | skip =>
      intro _ _ _ _ _ _ _ _ _ hEnv hr6 hBud _; cases hBud
      exact ⟨fExecSafe_triv trivial, fun _ _ hm => by rw [evalFStmt_skip, mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at hm; rw [hm.1]; exact ⟨hEnv, hr6⟩⟩
  | seq s1 s2 ih1 ih2 =>
      intro cd B k r6 r6' env hB hFit hCD hEnv hr6 hBud hNN; dsimp only [avlAddBudget] at hBud
      cases h1 : avlAddBudget baseFnId allow s1 r6 with | none => rw [h1] at hBud; cases hBud | some p1 =>
        rcases p1 with ⟨k1, r1⟩; rw [h1] at hBud; dsimp only at hBud
        cases h2 : avlAddBudget baseFnId allow s2 r1 with | none => rw [h2] at hBud; cases hBud | some p2 =>
          rcases p2 with ⟨k2, r2⟩; rw [h2] at hBud; cases hBud; rw [evalFStmt_seq] at hNN
          obtain ⟨hSf1, hPost1⟩ := ih1 cd B k1 r6 r1 env hB (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right _ _) B) hFit) hCD hEnv hr6 h1 (noNone_of_fOptBind_left hNN)
          have hStep2 : ∀ e1 c1, some (e1, c1) ∈ support (evalFStmt o p fuel s1 env) → AvlSafeOk w o p fuel cd (B + k1) k2 r6' s2 e1 := fun e1 c1 he1 =>
            ih2 cd (B + k1) k2 r1 r6' e1 (Nat.le_trans hB (Nat.le_add_right _ _)) (Nat.add_assoc B k1 k2 ▸ hFit) hCD (hPost1 e1 c1 he1).1 (hPost1 e1 c1 he1).2 h2 (noNone_of_fOptMap (noNone_of_fOptBind_right hNN he1))
          refine ⟨by rw [FExecSafe]; exact ⟨hSf1, fun e1 c1 he1 => (hStep2 e1 c1 he1).safe⟩, fun _ _ hm => ?_⟩
          rw [evalFStmt_seq] at hm; obtain ⟨ec1, hx, h2m⟩ := mem_support_fOptBind_some hm; obtain ⟨ec2, hy, h3m⟩ := mem_support_fOptMap_some h2m; cases h3m
          have hP2 := (hStep2 ec1.1 ec1.2 hx).post ec2.1 ec2.2 hy; rw [Nat.add_assoc] at hP2; exact hP2
  | ifTrue c sT sE ihT ihE =>
      intro cd B k r6 r6' env hB hFit hCD hEnv hr6 hBud hNN; dsimp only [avlAddBudget] at hBud
      cases h1 : avlAddBudget baseFnId allow sT r6 with | none => rw [h1] at hBud; cases hBud | some p1 =>
        rcases p1 with ⟨k1, r1⟩; rw [h1] at hBud
        cases h2 : avlAddBudget baseFnId allow sE r6 with | none => rw [h2] at hBud; cases hBud | some p2 =>
          rcases p2 with ⟨k2, r2⟩; rw [h2] at hBud; cases hBud; cases hc : env c with
          | bool b => cases b with
            | true =>
                rw [evalFStmt_ifTrue_true (hc := hc)] at hNN
                obtain ⟨hSf, hPost⟩ := ihT cd B k1 r6 r1 env hB (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_max_left _ _) B) hFit) hCD hEnv hr6 h1 (noNone_of_fOptMap hNN)
                refine ⟨by rw [FExecSafe, hc]; exact hSf, fun _ _ hm => ?_⟩
                rw [evalFStmt_ifTrue_true (hc := hc)] at hm; obtain ⟨ec, hx, h2m⟩ := mem_support_fOptMap_some hm; cases h2m
                have hp := hPost ec.1 ec.2 hx; exact ⟨fun x => fvalNatOnly_mono (Nat.add_le_add_left (Nat.le_max_left _ _) B) _ (hp.1 x), fun h => hp.2 (Bool.and_eq_true _ _ |>.mp h).1⟩
            | false =>
                rw [evalFStmt_ifTrue_false (hc := hc)] at hNN
                obtain ⟨hSf, hPost⟩ := ihE cd B k2 r6 r2 env hB (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_max_right _ _) B) hFit) hCD hEnv hr6 h2 (noNone_of_fOptMap hNN)
                refine ⟨by rw [FExecSafe, hc]; exact hSf, fun _ _ hm => ?_⟩
                rw [evalFStmt_ifTrue_false (hc := hc)] at hm; obtain ⟨ec, hx, h2m⟩ := mem_support_fOptMap_some hm; cases h2m
                have hp := hPost ec.1 ec.2 hx; exact ⟨fun x => fvalNatOnly_mono (Nat.add_le_add_left (Nat.le_max_right _ _) B) _ (hp.1 x), fun h => hp.2 (Bool.and_eq_true _ _ |>.mp h).2⟩
          | _ => exfalso; apply hNN; cases fuel <;> simp [evalFStmt, evalFStmtStep, hc]
  | whileTrue c body _ => exact hWhile c body
  | call d fnId args => exact hCall d fnId args
  | constNat d n =>
      intro _ B _ r6 _ env hB _ _ hEnv hr6 hBud _; dsimp only [avlAddBudget, avlAddBudgetAtom] at hBud
      by_cases hn : n ≤ 1
      · simp only [hn, ↓reduceIte] at hBud; cases hBud
        refine ⟨fExecSafe_triv trivial, fun _ _ hm => ?_⟩
        have hEq : evalFStmt o p fuel (.constNat d n) env = pure (evalPureAtom (.constNat d n) env) := by cases fuel <;> rfl
        rw [hEq, mem_support_pure_iff] at hm; simp only [evalPureAtom, Option.some.injEq, Prod.mk.injEq] at hm; rw [hm.1]
        exact ⟨natOnly_upd hEnv (Nat.le_trans hn hB), fun h => by split_ifs at h with h6; { rw [beq_iff_eq.mp h6, Function.update_self, beq_iff_eq.mp h] }; { rw [Function.update_of_ne (fun he => h6 (by subst he; rfl))]; exact hr6 h }⟩
      · simp only [hn, ↓reduceIte] at hBud; cases hBud
  | mov d src => intro _ _ _ _ _ _ _ _ _ hEnv hr6 hBud _; cases hBud; exact hPureOk trivial (by cases fuel <;> rfl) hEnv hr6 fun _ _ h => by cases h; exact ⟨_, rfl, hEnv src⟩
  | constBool d _ | constUnit d => intro _ _ _ _ _ _ _ _ _ hEnv hr6 hBud _; cases hBud; exact hPureOk trivial (by cases fuel <;> rfl) hEnv hr6 fun _ _ h => by cases h; exact ⟨_, rfl, trivial⟩
  | mkTuple d args => intro _ _ _ _ _ _ _ _ _ hEnv hr6 hBud _; cases hBud; exact hPureOk trivial (by cases fuel <;> rfl) hEnv hr6 fun _ _ h => by cases h; exact ⟨_, rfl, fvalNatOnlyList_map hEnv args⟩
  | bytesEq d a b | bytesLt d a b => intro _ _ _ _ _ env _ _ _ hEnv hr6 hBud _; cases hBud; exact hPureOk trivial (by cases fuel <;> rfl) hEnv hr6 fun _ _ h => by dsimp only [evalPureAtom] at h; cases ha : env a with | bytes ba => (cases hb : env b with | bytes bb => (rw [ha, hb] at h; cases h; exact ⟨_, rfl, trivial⟩) | _ => rw [ha, hb] at h; cases h) | _ => rw [ha] at h; cases h
  | getField d src idx =>
      intro _ _ _ _ _ env _ _ _ hEnv hr6 hBud _; cases hBud
      exact hPureOk trivial (by cases fuel <;> rfl) hEnv hr6 fun _ _ h => by
        dsimp only [evalPureAtom] at h; cases hs : env src with
        | tuple vs => rw [hs] at h; dsimp only at h; cases hg : vs[idx]? with | none => rw [hg] at h; cases h | some v => rw [hg] at h; cases h; exact ⟨v, rfl, fvalNatOnlyList_get (by have h0 := hEnv src; rw [hs] at h0; exact h0) hg⟩
        | _ => rw [hs] at h; cases h
  | getTag d src => intro _ _ _ _ _ env _ _ _ hEnv hr6 hBud _; cases hBud; exact hPureOk trivial (by cases fuel <;> rfl) hEnv hr6 fun _ _ h => by dsimp only [evalPureAtom] at h; cases hs : env src with | tagged t p => (rw [hs] at h; cases h; exact ⟨.nat t, rfl, by have h0 := hEnv src; rw [hs] at h0; exact h0.1⟩) | _ => rw [hs] at h; cases h
  | getPay d src => intro _ _ _ _ _ env _ _ _ hEnv hr6 hBud _; cases hBud; exact hPureOk trivial (by cases fuel <;> rfl) hEnv hr6 fun _ _ h => by dsimp only [evalPureAtom] at h; cases hs : env src with | tagged t p => (rw [hs] at h; cases h; exact ⟨p, rfl, by have h0 := hEnv src; rw [hs] at h0; exact h0.2⟩) | _ => rw [hs] at h; cases h
  | mkTag d t p0 => intro _ _ _ _ _ _ hB _ _ hEnv hr6 hBud _; dsimp only [avlAddBudget, avlAddBudgetAtom] at hBud; by_cases ht : t ≤ 1; { simp only [ht, ↓reduceIte] at hBud; cases hBud; exact hPureOk trivial (by cases fuel <;> rfl) hEnv hr6 fun _ _ h => by cases h; exact ⟨_, rfl, Nat.le_trans ht hB, hEnv p0⟩ }; { simp only [ht, ↓reduceIte] at hBud; cases hBud }
  | natOp d op a b =>
      intro _ B _ r6 _ env _ hFit _ hEnv hr6 hBud hNN
      have hEq : evalFStmt o p fuel (.natOp d op a b) env = pure (evalPureAtom (.natOp d op a b) env) := by cases fuel <;> rfl
      rw [hEq, mem_support_pure_iff] at hNN
      have hNat2 : ∃ va vb, env a = .nat va ∧ env b = .nat vb := by
        cases ha : env a with | nat va => (cases hb : env b with | nat vb => exact ⟨va, vb, rfl, rfl⟩ | _ => exfalso; apply hNN; simp [evalPureAtom, ha, hb]) | _ => exfalso; apply hNN; simp [evalPureAtom, ha]
      rcases hNat2 with ⟨va, vb, ha, hb⟩; have hva : va ≤ B := by have h := hEnv a; rw [ha] at h; exact h
      dsimp only [avlAddBudget, avlAddBudgetAtom] at hBud; cases op with
      | eq | lt | le =>
          cases hBud; refine ⟨by simp only [FExecSafe, ha, hb, FBinOp.eval]; trivial, fun _ _ hm => ?_⟩
          rw [hEq, mem_support_pure_iff] at hm; simp only [evalPureAtom, ha, hb, FBinOp.eval, Option.some.injEq, Prod.mk.injEq] at hm; rw [hm.1]; exact ⟨natOnly_upd hEnv trivial, upd_r6_false hr6⟩
      | add =>
          by_cases h6 : (r6 && b == 6) = true
          · simp only [h6, ↓reduceIte] at hBud; cases hBud; simp only [Bool.and_eq_true, beq_iff_eq] at h6
            have hvb : vb = 1 := by have := hr6 h6.1; rw [h6.2, this] at hb; cases hb; rfl
            have hAddLe : va + vb ≤ B + 1 := by rw [hvb]; exact Nat.add_le_add_right hva 1
            refine ⟨by simp only [FExecSafe, ha, hb, FBinOp.eval]; exact Nat.lt_of_le_of_lt hAddLe hFit, fun _ _ hm => ?_⟩
            rw [hEq, mem_support_pure_iff] at hm; simp only [evalPureAtom, ha, hb, FBinOp.eval, Option.some.injEq, Prod.mk.injEq] at hm
            rw [hm.1]; exact ⟨natOnly_upd (fun x => fvalNatOnly_mono (Nat.le_succ B) _ (hEnv x)) hAddLe, upd_r6_false hr6⟩
          · simp only [h6, Bool.false_eq_true, ↓reduceIte] at hBud; cases hBud
      | sub | mul | div | mod | bitAnd | bitOr | bitXor | shl | shr => cases hBud
  | _ => intro _ _ _ _ _ _ _ _ _ _ _ hBud; cases hBud

/-- Generic `FExecSafe` + `FValNatOnly` soundness for `avlAddBudget` over arbitrary `W` and `baseFnId`. -/
theorem fExecSafe_avlAddBudget_core {ι : Type} {W : OracleSpec ι} {w : Nat} {o : OracleHandler W} {p : FProg} {baseFnId : Nat}
    (hp : HasAvlFns p baseFnId) (allow : Nat)
    (hCall0 : 1 ≤ allow → ∀ fuel cd B e, 1 ≤ B → B < 2 ^ w → (∀ x, FValNatOnly B (e x)) → none ∉ support (evalFStmt o p fuel avlHeightFn.body e) →
      FExecSafe w o p fuel cd avlHeightFn.body e ∧ ∀ e' c, some (e', c) ∈ support (evalFStmt o p fuel avlHeightFn.body e) → FValNatOnly B (e' 0))
    (hCall1 : 2 ≤ allow → ∀ fuel cd B e, 1 ≤ B → B + 1 < 2 ^ w → 1 ≤ cd → (∀ x, FValNatOnly B (e x)) → none ∉ support (evalFStmt o p fuel (avlMkNodeFn baseFnId).body e) →
      FExecSafe w o p fuel cd (avlMkNodeFn baseFnId).body e ∧ ∀ e' c, some (e', c) ∈ support (evalFStmt o p fuel (avlMkNodeFn baseFnId).body e) → FValNatOnly (B + 1) (e' 0))
    (fuel : Nat) : ∀ (s : FStmt) (cd B k : Nat) (r6 r6' : Bool) (env : FEnv), 1 ≤ B → B + k < 2 ^ w → allow ≤ cd → (∀ x, FValNatOnly B (env x)) →
      (r6 = true → env 6 = .nat 1) → avlAddBudget baseFnId allow s r6 = some (k, r6') → none ∉ support (evalFStmt o p fuel s env) →
      AvlSafeOk w o p fuel cd B k r6' s env := by
  induction fuel with
  | zero =>
      refine fExecSafe_avlAddBudget_step baseFnId allow 0 ?_ ?_
      · intro c body _ _ _ r6 _ env _ _ _ hEnv hr6 hBud hNN; dsimp only [avlAddBudget] at hBud
        cases h1 : avlAddBudget baseFnId allow body r6 with | none => rw [h1] at hBud; cases hBud | some p1 =>
          rcases p1 with ⟨k1, r1⟩; cases k1 with | succ _ => rw [h1] at hBud; cases hBud | zero =>
            rw [h1] at hBud; simp only at hBud; split_ifs at hBud; cases hBud; cases hc : env c with
            | bool b => cases b with
              | false => exact ⟨by simpa [FExecSafe] using hc, fun _ _ hm => by rw [evalFStmt_whileTrue_false _ _ _ _ _ _ hc, mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at hm; rw [hm.1]; exact ⟨hEnv, hr6⟩⟩
              | true => exfalso; apply hNN; simp [evalFStmt, evalFStmtStep, hc, fOptBind]
            | _ => exfalso; apply hNN; simp [evalFStmt, evalFStmtStep, hc]
      · intro _ fnId _ _ _ _ _ _ _ _ _ _ _ _ _ hNN; exfalso; apply hNN; simp only [evalFStmt, evalFStmtStep]; cases p[fnId]? <;> simp [fOptMap]
  | succ fuel ihF =>
      refine fExecSafe_avlAddBudget_step baseFnId allow (fuel + 1) ?_ ?_
      · intro c body cd B _ r6 _ env hB hFit hCD hEnv hr6 hBud hNN; have hBudOrig := hBud; dsimp only [avlAddBudget] at hBud
        cases h1 : avlAddBudget baseFnId allow body r6 with | none => rw [h1] at hBud; cases hBud | some p1 =>
          rcases p1 with ⟨k1, r1⟩; cases k1 with | succ _ => rw [h1] at hBud; cases hBud | zero =>
            rw [h1] at hBud; simp only at hBud; split_ifs at hBud with hrIm; cases hBud; cases hc : env c with
            | bool b => cases b with
              | false => exact ⟨by simp only [FExecSafe, hc], fun _ _ hm => by rw [evalFStmt_whileTrue_false _ _ _ _ _ _ hc, mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at hm; rw [hm.1]; exact ⟨hEnv, hr6⟩⟩
              | true =>
                  rw [evalFStmt_whileTrue_true _ _ _ _ _ _ hc] at hNN
                  obtain ⟨hSfB, hPostB⟩ := ihF body cd B 0 r6 r1 env hB hFit hCD hEnv hr6 h1 (noNone_of_fOptBind_left hNN)
                  have hr1Imp : r6 = true → r1 = true := by cases r6 <;> simp at hrIm ⊢; exact hrIm
                  have hLoop : ∀ e1 c1, some (e1, c1) ∈ support (evalFStmt o p fuel body env) → AvlSafeOk w o p fuel cd B 0 r6 (.whileTrue c body) e1 := fun e1 c1 he1 =>
                    ihF (.whileTrue c body) cd B 0 r6 r6 e1 hB hFit hCD (hPostB e1 c1 he1).1 (fun h => (hPostB e1 c1 he1).2 (hr1Imp h)) hBudOrig (noNone_of_fOptMap (noNone_of_fOptBind_right hNN he1))
                  refine ⟨by simp only [FExecSafe, hc]; exact ⟨hSfB, fun e1 c1 he1 => (hLoop e1 c1 he1).safe⟩, fun _ _ hm => ?_⟩
                  rw [evalFStmt_whileTrue_true _ _ _ _ _ _ hc] at hm; obtain ⟨ec1, hx, h2m⟩ := mem_support_fOptBind_some hm
                  obtain ⟨ec2, hy, h3m⟩ := mem_support_fOptMap_some h2m; cases h3m; exact (hLoop ec1.1 ec1.2 hx).post ec2.1 ec2.2 hy
            | _ => exfalso; apply hNN; simp [evalFStmt, evalFStmtStep, hc]
      · intro d fnId args cd B _ r6 _ env hB hFit hCD hEnv hr6 hBud hNN; dsimp only [avlAddBudget, avlAddBudgetAtom] at hBud
        by_cases h0 : (fnId == baseFnId && args.length == 1 && decide (1 ≤ allow)) = true
        · simp only [h0, ↓reduceIte] at hBud; cases hBud; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h0; rcases h0 with ⟨⟨rfl, har⟩, hall⟩
          rw [evalFStmt_call _ _ _ _ _ _ _ hp.get_height har] at hNN
          obtain ⟨hSf, hRet⟩ := hCall0 hall fuel (cd - 1) B (mkCalleeEnv (args.map env)) hB (Nat.add_zero B ▸ hFit) (fvalNatOnly_mkCalleeEnv (fvalNatOnlyList_map hEnv args)) (noNone_of_fOptMap hNN)
          refine ⟨by simp only [FExecSafe, hp.get_height]; exact ⟨Nat.le_trans hall hCD, har, hSf⟩, fun _ _ hm => ?_⟩
          rw [evalFStmt_call _ _ _ _ _ _ _ hp.get_height har] at hm; obtain ⟨ec, hx, h2m⟩ := mem_support_fOptMap_some hm; cases h2m
          exact ⟨natOnly_upd hEnv (hRet ec.1 ec.2 hx), upd_r6_false hr6⟩
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hBud
          by_cases h1 : (fnId == baseFnId + 1 && args.length == 4 && decide (2 ≤ allow)) = true
          · simp only [h1, ↓reduceIte] at hBud; cases hBud; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1; rcases h1 with ⟨⟨rfl, har⟩, hall⟩
            rw [evalFStmt_call _ _ _ _ _ _ _ hp.get_mkNode har] at hNN; have hCD2 : 2 ≤ cd := Nat.le_trans hall hCD
            obtain ⟨hSf, hRet⟩ := hCall1 hall fuel (cd - 1) B (mkCalleeEnv (args.map env)) hB hFit (Nat.le_sub_of_add_le hCD2) (fvalNatOnly_mkCalleeEnv (fvalNatOnlyList_map hEnv args)) (noNone_of_fOptMap hNN)
            refine ⟨by simp only [FExecSafe, hp.get_mkNode]; exact ⟨Nat.le_trans (by decide : 1 ≤ 2) hCD2, har, hSf⟩, fun _ _ hm => ?_⟩
            rw [evalFStmt_call _ _ _ _ _ _ _ hp.get_mkNode har] at hm; obtain ⟨ec, hx, h2m⟩ := mem_support_fOptMap_some hm; cases h2m
            exact ⟨natOnly_upd (fun x => fvalNatOnly_mono (Nat.le_succ B) _ (hEnv x)) (hRet ec.1 ec.2 hx), upd_r6_false hr6⟩
          · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hBud; cases hBud

private theorem avlHeight_safe_natOnly {ι : Type} {W : OracleSpec ι} {w baseFnId : Nat} {o : OracleHandler W} {p : FProg} (hp : HasAvlFns p baseFnId) (fuel cd B : Nat) (e : FEnv) (hB : 1 ≤ B) (hFit : B < 2 ^ w) (hEnv : ∀ x, FValNatOnly B (e x)) (hNN : none ∉ support (evalFStmt o p fuel avlHeightFn.body e)) :
    FExecSafe w o p fuel cd avlHeightFn.body e ∧ ∀ e' c, some (e', c) ∈ support (evalFStmt o p fuel avlHeightFn.body e) → FValNatOnly B (e' 0) :=
  let h := fExecSafe_avlAddBudget_core hp 0 (fun h => nomatch h) (fun h => nomatch h) fuel avlHeightFn.body cd B 0 false false e hB (Nat.add_zero B ▸ hFit) (Nat.zero_le _) hEnv Bool.noConfusion rfl hNN
  ⟨h.safe, fun e' c hm => (h.post e' c hm).1 0⟩
private noncomputable def shiftCalls (b : Nat) : FStmt → FStmt
  | .seq s1 s2 => .seq (shiftCalls b s1) (shiftCalls b s2) | .ifTrue c sT sE => .ifTrue c (shiftCalls b sT) (shiftCalls b sE) | .whileTrue c body => .whileTrue c (shiftCalls b body) | .call d fnId args => .call d (b + fnId) args | s => s
private theorem avlAddBudget_shift (b allow : Nat) : ∀ s r6, avlAddBudget b allow (shiftCalls b s) r6 = avlAddBudget 0 allow s r6 := by
  intro s; induction s with
  | skip => intro _; rfl | ifTrue _ _ _ ihT ihE => intro _; dsimp only [shiftCalls, avlAddBudget]; rw [ihT, ihE] | whileTrue _ _ ih => intro _; dsimp only [shiftCalls, avlAddBudget]; rw [ih]
  | seq s1 _ ih1 ih2 => intro r6; dsimp only [shiftCalls, avlAddBudget]; rw [ih1]; cases avlAddBudget 0 allow s1 r6 with | none => rfl | some p1 => rcases p1 with ⟨_, _⟩; dsimp only; rw [ih2]
  | call _ fnId _ => intro _; dsimp only [shiftCalls, avlAddBudget, avlAddBudgetAtom]; rw [show (b + fnId == b) = (fnId == 0) by cases fnId with | zero => simp | succ k => exact beq_false_of_ne (Nat.ne_of_gt (Nat.lt_add_of_pos_right (Nat.succ_pos k))), show (b + fnId == b + 1) = (fnId == 1) by cases fnId with | zero => exact beq_false_of_ne (Nat.ne_of_lt (Nat.lt_succ_self b)) | succ k => cases k with | zero => simp | succ m => exact beq_false_of_ne (Nat.ne_of_gt (Nat.add_lt_add_left (Nat.succ_lt_succ (Nat.succ_pos m)) b))]
  | _ => intro _; rfl
private theorem avlMkNodeFn_body_shift (b : Nat) : (avlMkNodeFn b).body = shiftCalls b (avlMkNodeFn 0).body := by simp only [avlMkNodeFn, avlHeightId, shiftCalls, Computational.Proofs.WordRAMVM.FunVM.Lib.Avl.seqList, Nat.add_zero]
private theorem avlBalanceFn_body_shift (b : Nat) : (avlBalanceFn b).body = shiftCalls b (avlBalanceFn 0).body := by
  have hUnp : ∀ t p k v l r, shiftCalls b (Computational.Proofs.WordRAMVM.FunVM.Lib.Avl.avlUnpackNode t p k v l r) = Computational.Proofs.WordRAMVM.FunVM.Lib.Avl.avlUnpackNode t p k v l r := fun _ _ _ _ _ _ => rfl
  have hL : Computational.Proofs.WordRAMVM.FunVM.Lib.Avl.avlBalanceLeftStmt b = shiftCalls b (Computational.Proofs.WordRAMVM.FunVM.Lib.Avl.avlBalanceLeftStmt 0) := by simp only [Computational.Proofs.WordRAMVM.FunVM.Lib.Avl.avlBalanceLeftStmt, avlHeightId, avlMkNodeId, shiftCalls, hUnp, Nat.add_zero, Nat.zero_add]
  have hR : Computational.Proofs.WordRAMVM.FunVM.Lib.Avl.avlBalanceRightStmt b = shiftCalls b (Computational.Proofs.WordRAMVM.FunVM.Lib.Avl.avlBalanceRightStmt 0) := by simp only [Computational.Proofs.WordRAMVM.FunVM.Lib.Avl.avlBalanceRightStmt, avlHeightId, avlMkNodeId, shiftCalls, hUnp, Nat.add_zero, Nat.zero_add]
  simp only [avlBalanceFn, avlHeightId, avlMkNodeId, shiftCalls, Computational.Proofs.WordRAMVM.FunVM.Lib.Avl.seqList, hL, hR, Nat.add_zero, Nat.zero_add]
private theorem avlMkNode_safe_natOnly {ι : Type} {W : OracleSpec ι} {w baseFnId : Nat} {o : OracleHandler W} {p : FProg} (hp : HasAvlFns p baseFnId) (fuel cd B : Nat) (e : FEnv) (hB : 1 ≤ B) (hFit : B + 1 < 2 ^ w) (hCD : 1 ≤ cd) (hEnv : ∀ x, FValNatOnly B (e x)) (hNN : none ∉ support (evalFStmt o p fuel (avlMkNodeFn baseFnId).body e)) :
    FExecSafe w o p fuel cd (avlMkNodeFn baseFnId).body e ∧ ∀ e' c, some (e', c) ∈ support (evalFStmt o p fuel (avlMkNodeFn baseFnId).body e) → FValNatOnly (B + 1) (e' 0) :=
  let h := fExecSafe_avlAddBudget_core hp 1 (fun _ => avlHeight_safe_natOnly hp) (fun h => nomatch Nat.le_of_succ_le_succ h) fuel (avlMkNodeFn baseFnId).body cd B 1 false true e hB hFit hCD hEnv Bool.noConfusion (by rw [avlMkNodeFn_body_shift, avlAddBudget_shift]; rfl) hNN
  ⟨h.safe, fun e' c hm => (h.post e' c hm).1 0⟩
private theorem avlBalance_safe_natOnly {ι : Type} {W : OracleSpec ι} {w baseFnId : Nat} {o : OracleHandler W} {p : FProg} (hp : HasAvlFns p baseFnId) (fuel cd B : Nat) (e : FEnv) (hB : 1 ≤ B) (hFit : B + 5 < 2 ^ w) (hCD : 2 ≤ cd) (hEnv : ∀ x, FValNatOnly B (e x)) (hNN : none ∉ support (evalFStmt o p fuel (avlBalanceFn baseFnId).body e)) : FExecSafe w o p fuel cd (avlBalanceFn baseFnId).body e :=
  (fExecSafe_avlAddBudget_core hp 2 (fun _ => avlHeight_safe_natOnly hp) (fun _ => avlMkNode_safe_natOnly hp) fuel (avlBalanceFn baseFnId).body cd B 5 false true e hB hFit hCD hEnv Bool.noConfusion (by rw [avlBalanceFn_body_shift, avlAddBudget_shift]; rfl) hNN).safe
/-- Polymorphic soundness for `avlGetFn` (reuses `FunVM.Lib.Avl.eval_avlGet` + `avlAddBudget`). -/
theorem leaf_avlGet_ok {ι : Type} {W : OracleSpec ι} {w s b h B M H fuel cd baseFnId : Nat} {oh0 oh1 : OracleHandler W} {p : FProg} (hp : HasAvlFns p baseFnId) (hB1 : 1 ≤ B) (hFit : B < 2 ^ w) {vT vK : FVal} (hT : AvlValOk B M H vT) (hK : ∃ k, vK = .bytes k) (hNN : none ∉ support (evalFStmt oh0 p fuel avlGetFn.body (mkCalleeEnv [vT, vK]))) :
    FExecSafe w oh1 p fuel cd avlGetFn.body (mkCalleeEnv [vT, vK]) ∧ evalFStmt oh1 p fuel avlGetFn.body (mkCalleeEnv [vT, vK]) = mapAddQ s b h <$> evalFStmt oh0 p fuel avlGetFn.body (mkCalleeEnv [vT, vK]) ∧ ∀ e' c, some (e', c) ∈ support (evalFStmt oh0 p fuel avlGetFn.body (mkCalleeEnv [vT, vK])) → FValSmall B M (e' 0) := by
  rcases hT with ⟨t, rfl, hwf, _, hb, hkv⟩; rcases hK with ⟨k, rfl⟩
  have hMap := evalFStmt_avlOnly_map (s := s) (b := b) (h := h) (oh0 := oh0) (oh1 := oh1) hp fuel avlGetFn.body (mkCalleeEnv [t.toFVal, .bytes k]) (avlFns_stmtAvlOnly baseFnId 3 (by decide))
  have hNN1 : none ∉ support (evalFStmt oh1 p fuel avlGetFn.body (mkCalleeEnv [t.toFVal, .bytes k])) := by rw [hMap, mem_support_map_iff]; rintro ⟨x, hx, hEq⟩; cases x with | none => exact hNN hx | some _ => cases hEq
  refine ⟨(fExecSafe_avlAddBudget_core hp 0 (fun h => nomatch h) (fun h => nomatch h) fuel avlGetFn.body cd B 0 false false (mkCalleeEnv [t.toFVal, .bytes k]) hB1 (Nat.add_zero B ▸ hFit) (Nat.zero_le _) (fvalNatOnly_mkCalleeEnv ⟨avlTree_toFVal_natOnly hB1 t hwf hb hkv, trivial, trivial⟩) Bool.noConfusion rfl hNN1).safe, hMap, fun _ _ hm => ?_⟩
  obtain ⟨_, _, hEv, hRet, _, _, _, _⟩ := eval_avlGet (oracleSem := oh0) (p := p) (max fuel t.height) t k hwf (Nat.le_max_right fuel t.height)
  rw [← evalFStmt_fuel_mono (oracleSem := oh0) (p := p) hNN (Nat.le_max_left fuel t.height), hEv, mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at hm; rw [hm.1, hRet]; exact avlTree_lookup_small hB1 k hkv
private theorem fExecSafe_call {ι : Type} {W : OracleSpec ι} {w : Nat} {o : OracleHandler W} {p : FProg} {fuel cd' d fnId : Nat} {args : List FVar} {env : FEnv} {fn : FFunc} (hfn : p[fnId]? = some fn) (har : args.length = fn.arity) (hB : FExecSafe w o p fuel cd' fn.body (mkCalleeEnv (args.map env))) : FExecSafe w o p (fuel + 1) (cd' + 1) (.call d fnId args) env := by simp only [FExecSafe, hfn, Nat.add_sub_cancel]; exact ⟨Nat.succ_le_succ (Nat.zero_le _), har, hB⟩
private theorem fExecSafe_ifTrue_true {ι : Type} {W : OracleSpec ι} {w : Nat} {o : OracleHandler W} {p : FProg} {fuel cd : Nat} {c : FVar} {sT sE : FStmt} {env : FEnv} (hc : env c = .bool true) (hT : FExecSafe w o p fuel cd sT env) : FExecSafe w o p fuel cd (.ifTrue c sT sE) env := by cases fuel <;> simp only [FExecSafe, hc] <;> exact hT
private theorem fExecSafe_ifTrue_false {ι : Type} {W : OracleSpec ι} {w : Nat} {o : OracleHandler W} {p : FProg} {fuel cd : Nat} {c : FVar} {sT sE : FStmt} {env : FEnv} (hc : env c = .bool false) (hE : FExecSafe w o p fuel cd sE env) : FExecSafe w o p fuel cd (.ifTrue c sT sE) env := by cases fuel <;> simp only [FExecSafe, hc] <;> exact hE

private theorem fExecSafe_seq_pure {ι : Type} {W : OracleSpec ι} {w : Nat} {o : OracleHandler W} {p : FProg} {fuel cd : Nat} {s1 s2 : FStmt} {e e1 : FEnv} {c1 : FCost}
    (h1 : evalFStmt o p fuel s1 e = pure (some (e1, c1))) (hS1 : FExecSafe w o p fuel cd s1 e) (hS2 : FExecSafe w o p fuel cd s2 e1) : FExecSafe w o p fuel cd (.seq s1 s2) e := by
  rw [FExecSafe]; exact ⟨hS1, fun _ _ hm => by rw [h1, mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at hm; exact hm.1 ▸ hS2⟩

private theorem avlInsert_safe_ind {ι : Type} {W : OracleSpec ι} {w baseFnId : Nat} {o : OracleHandler W} {p : FProg} (hp : HasAvlFns p baseFnId) :
    ∀ (t : AvlTree) (fuel cd B : Nat) (k : List UInt8) (v : FVal), t.wf → 1 ≤ B → t.height ≤ B → B + 6 < 2 ^ w → t.height + 3 ≤ cd →
      t.AllKV (fun _ val => FValNatOnly B val) → FValNatOnly B v →
      none ∉ support (evalFStmt o p fuel (avlInsertFn baseFnId).body (mkCalleeEnv [t.toFVal, .bytes k, v])) →
      FExecSafe w o p fuel cd (avlInsertFn baseFnId).body (mkCalleeEnv [t.toFVal, .bytes k, v]) := by
  have hEqSafe : ∀ {fuel cd n : Nat} (e : FEnv), e 3 = .nat n → e 4 = .nat 0 → FExecSafe w o p fuel cd (.natOp 5 .eq 3 4) e := fun {fuel} _ _ e h3 h4 => by
    cases fuel <;> simp only [FExecSafe, h3, h4] <;> exact trivial
  intro t; induction t with
  | empty =>
      intro fuel cd _ k v _ _ _ _ _ _ _ _
      let e0 := mkCalleeEnv [AvlTree.empty.toFVal, .bytes k, v]
      let e1 := Function.update (Function.update (Function.update e0 3 (.nat 0)) 4 (.nat 0)) 5 (.bool true)
      have hSfPre : FExecSafe w o p fuel cd (Computational.Proofs.WordRAMVM.FunVM.Lib.Avl.seqList [.getTag 3 0, .constNat 4 0, .natOp 5 .eq 3 4]) e0 :=
        fExecSafe_seq_pure (by cases fuel <;> rfl) (fExecSafe_triv trivial) (fExecSafe_seq_pure (by cases fuel <;> rfl) (fExecSafe_triv trivial)
          (hEqSafe (Function.update (Function.update e0 3 (.nat 0)) 4 (.nat 0)) (by rw [Function.update_of_ne (by decide : (3 : Nat) ≠ 4), Function.update_self]) (by rw [Function.update_self])))
      dsimp only [avlInsertFn]
      refine fExecSafe_seq_pure (e1 := e1) (c1 := { steps := 3, heap := 6 }) (by cases fuel <;> rfl) hSfPre (fExecSafe_ifTrue_true (by dsimp only [e1]; rw [Function.update_self]) ?_)
      dsimp only [Computational.Proofs.WordRAMVM.FunVM.Lib.Avl.seqList]; rw [FExecSafe]; refine ⟨fExecSafe_triv trivial, fun _ _ _ => ?_⟩; rw [FExecSafe]; exact ⟨fExecSafe_triv trivial, fun _ _ _ => fExecSafe_triv trivial⟩
  | node k0 v0 h l r ihl ihr =>
      intro fuel cd B k v hwf hB1 hhB hFit hCD hkv hv hNN
      rcases hwf with ⟨hlw, hrw, _, _, hheq, _, _⟩; rcases hkv with ⟨hv0, hlk, hrk⟩
      let e0 := mkCalleeEnv [(AvlTree.node k0 v0 h l r).toFVal, .bytes k, v]
      let e1 := Function.update (Function.update (Function.update e0 3 (.nat 1)) 4 (.nat 0)) 5 (.bool false)
      have hPre1 : evalFStmt o p fuel (Computational.Proofs.WordRAMVM.FunVM.Lib.Avl.seqList [.getTag 3 0, .constNat 4 0, .natOp 5 .eq 3 4]) e0 = pure (some (e1, { steps := 3, heap := 6 })) := by cases fuel <;> rfl
      have hSfPre1 : FExecSafe w o p fuel cd (Computational.Proofs.WordRAMVM.FunVM.Lib.Avl.seqList [.getTag 3 0, .constNat 4 0, .natOp 5 .eq 3 4]) e0 :=
        fExecSafe_seq_pure (by cases fuel <;> rfl) (fExecSafe_triv trivial) (fExecSafe_seq_pure (by cases fuel <;> rfl) (fExecSafe_triv trivial)
          (hEqSafe (Function.update (Function.update e0 3 (.nat 1)) 4 (.nat 0)) (by rw [Function.update_of_ne (by decide : (3 : Nat) ≠ 4), Function.update_self]) (by rw [Function.update_self])))
      rw [avlInsertFn] at hNN ⊢; dsimp only at hNN ⊢; rw [evalFStmt_seq, hPre1, fOptBind, pure_bind] at hNN
      have hNNelse : none ∉ support (evalFStmt o p fuel (.seq (Computational.Proofs.WordRAMVM.FunVM.Lib.Avl.avlUnpackNode 0 3 6 7 9 10)
          (.seq (.getField 8 3 2) (.seq (.bytesEq 5 1 6) (.ifTrue 5 (Computational.Proofs.WordRAMVM.FunVM.Lib.Avl.seqList [.mkTuple 11 [6, 2, 8, 9, 10], .mkTag 0 1 11])
            (.seq (.bytesLt 5 1 6) (.ifTrue 5 (.seq (.call 11 (avlInsertId baseFnId) [9, 1, 2]) (.call 0 (avlBalanceId baseFnId) [6, 7, 11, 10]))
              (.seq (.call 11 (avlInsertId baseFnId) [10, 1, 2]) (.call 0 (avlBalanceId baseFnId) [6, 7, 9, 11])))))))) e1) := by
        have hNN2 := noNone_of_fOptMap hNN; rw [evalFStmt_ifTrue_false (hc := by dsimp only [e1]; rw [Function.update_self])] at hNN2; exact noNone_of_fOptMap hNN2
      refine fExecSafe_seq_pure hPre1 hSfPre1 (fExecSafe_ifTrue_false (by dsimp only [e1]; rw [Function.update_self]) ?_)
      let eUnp := Function.update (Function.update (Function.update (Function.update (Function.update e1 3 (.tuple [.bytes k0, v0, .nat h, l.toFVal, r.toFVal])) 6 (.bytes k0)) 7 v0) 9 l.toFVal) 10 r.toFVal
      let eH := Function.update eUnp 8 (.nat h); let eU := Function.update eH 5 (.bool (decide (k = k0)))
      have hStp : ∀ s e e' c (s2 : FStmt), evalFStmt o p fuel s e = pure (some (e', c)) → FExecSafe w o p fuel cd s e →
          (none ∉ support (evalFStmt o p fuel s2 e') → FExecSafe w o p fuel cd s2 e') → none ∉ support (evalFStmt o p fuel (.seq s s2) e) → FExecSafe w o p fuel cd (.seq s s2) e :=
        fun _ _ _ _ _ hE hS h2 hN0 => fExecSafe_seq_pure hE hS (h2 (by rw [evalFStmt_seq, hE, fOptBind, pure_bind] at hN0; exact noNone_of_fOptMap hN0))
      refine hStp _ e1 eUnp { steps := 5 } _ (by cases fuel <;> rfl)
        (by dsimp only [Computational.Proofs.WordRAMVM.FunVM.Lib.Avl.avlUnpackNode, Computational.Proofs.WordRAMVM.FunVM.Lib.Avl.seqList]
            rw [FExecSafe]; refine ⟨fExecSafe_triv trivial, fun _ _ _ => ?_⟩; rw [FExecSafe]; refine ⟨fExecSafe_triv trivial, fun _ _ _ => ?_⟩
            rw [FExecSafe]; refine ⟨fExecSafe_triv trivial, fun _ _ _ => ?_⟩; rw [FExecSafe]; exact ⟨fExecSafe_triv trivial, fun _ _ _ => fExecSafe_triv trivial⟩)
        (fun hN1 => hStp _ eUnp eH { steps := 1 } _ (by cases fuel <;> rfl) (fExecSafe_triv trivial)
          (fun hN2 => hStp _ eH eU { steps := 1, bulk := min k.length k0.length, heap := 2 } _ (by cases fuel <;> rfl) (fExecSafe_triv trivial) (fun hNIf => ?_) hN2) hN1) hNNelse
      by_cases hEqK : k = k0
      · refine fExecSafe_ifTrue_true (by dsimp only [eU]; rw [Function.update_self, decide_eq_true hEqK]) ?_
        dsimp only [Computational.Proofs.WordRAMVM.FunVM.Lib.Avl.seqList]; rw [FExecSafe]; exact ⟨fExecSafe_triv trivial, fun _ _ _ => fExecSafe_triv trivial⟩
      · have hEqF : eU 5 = .bool false := by dsimp only [eU]; rw [Function.update_self, decide_eq_false hEqK]
        refine fExecSafe_ifTrue_false hEqF ?_; rw [evalFStmt_ifTrue_false (hc := hEqF)] at hNIf
        let eLt := Function.update eU 5 (.bool (bytesLtBool k k0))
        have hLtEv : evalFStmt o p fuel (.bytesLt 5 1 6) eU = pure (some (eLt, { steps := 1, bulk := min k.length k0.length, heap := 2 })) := by cases fuel <;> rfl
        refine fExecSafe_seq_pure hLtEv (fExecSafe_triv trivial) ?_
        have hNLt := noNone_of_fOptMap hNIf; rw [evalFStmt_seq, hLtEv, fOptBind, pure_bind] at hNLt; have hNBr := noNone_of_fOptMap hNLt
        have hlH : l.height + 1 ≤ h := by rw [hheq, Nat.add_comm 1]; exact Nat.succ_le_succ (Nat.le_max_left _ _)
        have hrH : r.height + 1 ≤ h := by rw [hheq, Nat.add_comm 1]; exact Nat.succ_le_succ (Nat.le_max_right _ _)
        have hB1' : 1 ≤ B + 1 := Nat.le_trans hB1 (Nat.le_succ B)
        have hCDpos : cd = (cd - 1) + 1 := (Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_trans (Nat.le_add_left 3 h) hCD))).symm
        have hCD2 : 2 ≤ cd - 1 := Nat.le_sub_of_add_le (Nat.le_trans (by decide : 2 + 1 ≤ 3) (Nat.le_trans (Nat.le_add_left 3 h) hCD))
        have hSub : ∀ (sub other : AvlTree) (subV balL balR : FVar),
            sub.wf → other.wf → sub.height + 1 ≤ h → other.height + 1 ≤ h →
            sub.AllKV (fun _ val => FValNatOnly B val) → other.AllKV (fun _ val => FValNatOnly B val) →
            (∀ f', none ∉ support (evalFStmt o p f' (avlInsertFn baseFnId).body (mkCalleeEnv [sub.toFVal, .bytes k, v])) →
              FExecSafe w o p f' (cd - 1) (avlInsertFn baseFnId).body (mkCalleeEnv [sub.toFVal, .bytes k, v])) →
            [subV, 1, 2].map eLt = [sub.toFVal, .bytes k, v] →
            (∀ vIns, [6, 7, balL, balR].map (Function.update eLt 11 vIns) = [.bytes k0, v0, vIns, other.toFVal] ∨
                     [6, 7, balL, balR].map (Function.update eLt 11 vIns) = [.bytes k0, v0, other.toFVal, vIns]) →
            none ∉ support (evalFStmt o p fuel (.seq (.call 11 (avlInsertId baseFnId) [subV, 1, 2]) (.call 0 (avlBalanceId baseFnId) [6, 7, balL, balR])) eLt) →
            FExecSafe w o p fuel cd (.seq (.call 11 (avlInsertId baseFnId) [subV, 1, 2]) (.call 0 (avlBalanceId baseFnId) [6, 7, balL, balR])) eLt := by
          intro sub other subV balL balR hsw how hsh hoh hsk hok ihSub hArgs hBalA hNSeq
          cases fuel with
          | zero => exfalso; apply hNSeq; rw [evalFStmt_seq]; simp only [evalFStmt, evalFStmtStep, hp.get_insert, fOptMap, fOptBind]; simp [avlInsertFn]
          | succ f' =>
              rw [evalFStmt_seq] at hNSeq; have hNCall := noNone_of_fOptBind_left hNSeq
              rw [evalFStmt_call _ _ _ _ _ _ _ hp.get_insert rfl, hArgs] at hNCall; have hNS := noNone_of_fOptMap hNCall
              rw [FExecSafe]; refine ⟨by rw [hCDpos]; exact fExecSafe_call hp.get_insert rfl (by rw [hArgs]; exact ihSub f' hNS), fun _ _ hm => ?_⟩
              have hNB := noNone_of_fOptMap (noNone_of_fOptBind_right hNSeq hm)
              rw [evalFStmt_call _ _ _ _ _ _ _ hp.get_insert rfl, hArgs] at hm; obtain ⟨ec, hx, h2m⟩ := mem_support_fOptMap_some hm; cases h2m
              obtain ⟨_, _, hEvS, hRetS, _, _, _, _⟩ := eval_avlInsert (oracleSem := o) (p := p) hp (max f' (sub.height + 2)) sub k v hsw (Nat.le_max_right f' (sub.height + 2))
              rw [← evalFStmt_fuel_mono (oracleSem := o) (p := p) hNS (Nat.le_max_left f' (sub.height + 2)), hEvS, mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at hx
              have hSIns : FValNatOnly (B + 1) (sub.insert k v).toFVal := avlTree_toFVal_natOnly_gen hB1' (AvlTree.insert_wf hsw k v)
                (Nat.le_trans (AvlTree.height_insert_le hsw k v) ((Nat.le_trans hsh hhB).trans (Nat.le_succ B)))
                (AvlTree.AllKV_insert (AvlTree.AllKV.mono hsk fun _ _ hx => fvalNatOnly_mono (Nat.le_succ B) _ hx) (fvalNatOnly_mono (Nat.le_succ B) _ hv))
              have hONat : FValNatOnly (B + 1) other.toFVal := avlTree_toFVal_natOnly_gen hB1' how
                (Nat.le_trans (Nat.le_of_succ_le hoh) (Nat.le_trans hhB (Nat.le_succ B))) (AvlTree.AllKV.mono hok fun _ _ hx => fvalNatOnly_mono (Nat.le_succ B) _ hx)
              have hEc0 : ec.1 0 = (sub.insert k v).toFVal := by rw [hx.1, hRetS]
              rw [evalFStmt_call _ _ _ _ _ _ _ hp.get_balance rfl] at hNB
              rcases hBalA (ec.1 0) with hBA | hBA <;>
                (rw [hBA] at hNB; rw [hCDpos]; exact fExecSafe_call hp.get_balance rfl (by rw [hBA]; exact avlBalance_safe_natOnly hp f' (cd - 1) (B + 1) _ hB1' (by rw [Nat.add_assoc]; exact hFit) hCD2 (fvalNatOnly_mkCalleeEnv (by first | exact ⟨trivial, fvalNatOnly_mono (Nat.le_succ B) _ hv0, hEc0 ▸ hSIns, hONat, trivial⟩ | exact ⟨trivial, fvalNatOnly_mono (Nat.le_succ B) _ hv0, hONat, hEc0 ▸ hSIns, trivial⟩)) (noNone_of_fOptMap hNB)))
        cases hlt : bytesLtBool k k0 with
        | true =>
            refine fExecSafe_ifTrue_true (by dsimp only [eLt]; rw [Function.update_self, hlt]) ?_
            rw [evalFStmt_ifTrue_true (hc := by dsimp only [eLt]; rw [Function.update_self, hlt])] at hNBr
            exact hSub l r 9 11 10 hlw hrw hlH hrH hlk hrk (fun f' hN => ihl f' (cd - 1) B k v hlw hB1 (Nat.le_trans (Nat.le_of_succ_le hlH) hhB) hFit (Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_le_add_right hlH 3) hCD)) hlk hv hN) rfl (fun _ => Or.inl rfl) (noNone_of_fOptMap hNBr)
        | false =>
            refine fExecSafe_ifTrue_false (by dsimp only [eLt]; rw [Function.update_self, hlt]) ?_
            rw [evalFStmt_ifTrue_false (hc := by dsimp only [eLt]; rw [Function.update_self, hlt])] at hNBr
            exact hSub r l 10 9 11 hrw hlw hrH hlH hrk hlk (fun f' hN => ihr f' (cd - 1) B k v hrw hB1 (Nat.le_trans (Nat.le_of_succ_le hrH) hhB) hFit (Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_le_add_right hrH 3) hCD)) hrk hv hN) rfl (fun _ => Or.inr rfl) (noNone_of_fOptMap hNBr)

/-- Polymorphic soundness for `avlInsertFn` (reuses `FunVM.Lib.Avl.eval_avlInsert` + `avlAddBudget`). -/
theorem leaf_avlInsert_ok {ι : Type} {W : OracleSpec ι} {w s b h B M H fuel cd baseFnId : Nat} {oh0 oh1 : OracleHandler W} {p : FProg}
    (hp : HasAvlFns p baseFnId) (hB1 : 1 ≤ B) (hFit : B + 6 < 2 ^ w) (hCD : H + 3 ≤ cd) {vT vK vV : FVal}
    (hT : AvlValOk B M H vT) (hK : ∃ k, vK = .bytes k) (hV : FValSmall B M vV)
    (hNN : none ∉ support (evalFStmt oh0 p fuel (avlInsertFn baseFnId).body (mkCalleeEnv [vT, vK, vV]))) :
    FExecSafe w oh1 p fuel cd (avlInsertFn baseFnId).body (mkCalleeEnv [vT, vK, vV]) ∧
    evalFStmt oh1 p fuel (avlInsertFn baseFnId).body (mkCalleeEnv [vT, vK, vV]) = mapAddQ s b h <$> evalFStmt oh0 p fuel (avlInsertFn baseFnId).body (mkCalleeEnv [vT, vK, vV]) ∧
    ∀ e' c, some (e', c) ∈ support (evalFStmt oh0 p fuel (avlInsertFn baseFnId).body (mkCalleeEnv [vT, vK, vV])) → AvlValOk (B + 1) M (H + 1) (e' 0) ∧ 1 ≤ c.steps := by
  rcases hT with ⟨t, rfl, hwf, hhH, hhB, hkv⟩; rcases hK with ⟨k, rfl⟩
  have hMap := evalFStmt_avlOnly_map (s := s) (b := b) (h := h) (oh0 := oh0) (oh1 := oh1) hp fuel (avlInsertFn baseFnId).body (mkCalleeEnv [t.toFVal, .bytes k, vV]) (avlFns_stmtAvlOnly baseFnId 4 (by decide))
  have hNN1 : none ∉ support (evalFStmt oh1 p fuel (avlInsertFn baseFnId).body (mkCalleeEnv [t.toFVal, .bytes k, vV])) := by rw [hMap, mem_support_map_iff]; rintro ⟨x, hx, hEq⟩; cases x with | none => exact hNN hx | some _ => cases hEq
  refine ⟨avlInsert_safe_ind hp t fuel cd B k vV hwf hB1 hhB hFit (Nat.le_trans (Nat.add_le_add_right hhH 3) hCD) (AvlTree.AllKV.mono hkv fun _ _ hv => fvalSmall_to_natOnly _ hv) (fvalSmall_to_natOnly _ hV) hNN1, hMap, fun _ c hm => ?_⟩
  obtain ⟨_, _, hEv, hRet, _, _, _, _⟩ := eval_avlInsert (oracleSem := oh0) (p := p) hp (max fuel (t.height + 2)) t k vV hwf (Nat.le_max_right fuel (t.height + 2))
  have hPos : 1 ≤ c.steps := by
    have h1 : evalFStmt oh0 p fuel (.getTag 3 0) (mkCalleeEnv [t.toFVal, .bytes k, vV]) = pure (some (Function.update (mkCalleeEnv [t.toFVal, .bytes k, vV]) 3 (.nat (match t with | .empty => 0 | .node .. => 1)), { steps := 1, heap := 2 })) := by cases t <;> cases fuel <;> rfl
    dsimp only [avlInsertFn, Computational.Proofs.WordRAMVM.FunVM.Lib.Avl.seqList] at hm; rw [evalFStmt_seq] at hm
    obtain ⟨ec1, hx1, hm2⟩ := mem_support_fOptBind_some hm; obtain ⟨ec2, _, hEq2⟩ := mem_support_fOptMap_some hm2; cases hEq2
    rw [evalFStmt_seq, h1, fOptBind, pure_bind] at hx1; obtain ⟨ec3, _, hEq3⟩ := mem_support_fOptMap_some hx1; cases hEq3
    change 1 ≤ 1 + ec3.2.steps + ec2.2.steps; exact Nat.le_trans (Nat.le_add_right 1 _) (Nat.le_add_right _ _)
  rw [← evalFStmt_fuel_mono (oracleSem := oh0) (p := p) hNN (Nat.le_max_left fuel (t.height + 2)), hEv, mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at hm
  exact ⟨⟨t.insert k vV, by rw [hm.1, hRet], AvlTree.insert_wf hwf k vV, Nat.le_trans (AvlTree.height_insert_le hwf k vV) (Nat.add_le_add_right hhH 1),
    Nat.le_trans (AvlTree.height_insert_le hwf k vV) (Nat.add_le_add_right hhB 1),
    AvlTree.AllKV_insert (AvlTree.AllKV.mono hkv fun _ _ hv => fvalSmall_mono (Nat.le_succ B) (Nat.le_refl _) _ hv) (fvalSmall_mono (Nat.le_succ B) (Nat.le_refl _) _ hV)⟩, hPos⟩

/-! ## 4. Refinement, Soundness (`evalPureAtom_stepAtom_sound`, `evalFStmt_stepStmt_sound`), & Lifting -/

/-- Structural statement refinement allowing neutral placeholder constants (`isPlaceholderConst`) to be instantiated by any runtime constant `k ≤ B0`. -/
inductive StmtRefines (cfg : StaticCfg) (B0 : Nat) : FStmt → FStmt → Prop where
  | refl (s : FStmt) : StmtRefines cfg B0 s s
  | constNat (d k0 k : Nat) (hk : k ≤ B0) (h0 : cfg.isPlaceholderConst k0 = true) : StmtRefines cfg B0 (.constNat d k0) (.constNat d k)
  | seq {s01 s02 s1 s2 : FStmt} : StmtRefines cfg B0 s01 s1 → StmtRefines cfg B0 s02 s2 → StmtRefines cfg B0 (.seq s01 s02) (.seq s1 s2)
  | ifTrue (c : FVar) {s0T s0E sT sE : FStmt} : StmtRefines cfg B0 s0T sT → StmtRefines cfg B0 s0E sE → StmtRefines cfg B0 (.ifTrue c s0T s0E) (.ifTrue c sT sE)
  | whileTrue (c : FVar) {b0 b : FStmt} : StmtRefines cfg B0 b0 b → StmtRefines cfg B0 (.whileTrue c b0) (.whileTrue c b)

@[expose] def FFuncRefines (cfg : StaticCfg) (B0 : Nat) (f0 f : FFunc) : Prop :=
  f0.arity = f.arity ∧ f0.nLocals = f.nLocals ∧ StmtRefines cfg B0 f0.body f.body

theorem ffuncRefines_refl {cfg : StaticCfg} {B0 : Nat} (f : FFunc) : FFuncRefines cfg B0 f f := ⟨rfl, rfl, .refl f.body⟩

/-- Oracle-step cost transfer & return-value typing contract required by `evalFStmt_stepStmt_sound`. -/
@[expose] def OracleTransferOk {ιW : Type} {W : OracleSpec ιW} (cfg : StaticCfg) (M stepPerQ bulkPerQ heapPerQ : Nat) (oh0 oh1 : OracleHandler W) : Prop :=
  ∀ (qs rs : WireSchema) (rq retReg : AReg) (qV : FVal) (qCap aCap B H : Nat),
    cfg.oracleRetReg qs rs rq = some retReg → cfg.minB0 M ≤ B → ValRegOk cfg B M H rq qV → qCap ≤ cfg.oracleQMax M → aCap ≤ cfg.oracleAMax M →
    oh1 qs rs qV qCap aCap = Option.map (fun vc => (vc.1, addQCost stepPerQ bulkPerQ heapPerQ vc.2)) <$> oh0 qs rs qV qCap aCap ∧
    ∀ ansVal c, some (ansVal, c) ∈ support (oh0 qs rs qV qCap aCap) → ValRegOk cfg B M H retReg ansVal

/-- Optional custom non-AVL, non-generic leaf contract (vacuous when `cfg.isLeafFnId = fun _ => false`). -/
@[expose] def LeafFnOk {ιW : Type} {W : OracleSpec ιW} (cfg : StaticCfg) (w M stepPerQ bulkPerQ heapPerQ : Nat) (oh0 oh1 : OracleHandler W) (p : FProg) : Prop :=
  ∀ (fnId fuel cd B H S_lim : Nat) (fn : FFunc) (argVals : List FVal),
    cfg.isLeafFnId fnId = true → p[fnId]? = some fn → argVals.length = fn.arity → cfg.minB0 M ≤ B →
    (∀ i (hi : i < argVals.length), ValRegOk cfg B M H (cfg.fnArgReg fnId i) argVals[i]) →
    needCallDepth H (cfg.fnRoBudget fnId) (cfg.fnStaticDepth fnId) ≤ cd → B + cfg.stepInc * S_lim + 6 < 2 ^ w →
    none ∉ support (evalFStmt oh0 p fuel fn.body (mkCalleeEnv argVals)) →
    (∀ e' c0, some (e', c0) ∈ support (evalFStmt oh0 p fuel fn.body (mkCalleeEnv argVals)) → c0.steps ≤ S_lim) →
    FExecSafe w oh1 p fuel cd fn.body (mkCalleeEnv argVals) ∧
    evalFStmt oh1 p fuel fn.body (mkCalleeEnv argVals) = mapAddQ stepPerQ bulkPerQ heapPerQ <$> evalFStmt oh0 p fuel fn.body (mkCalleeEnv argVals) ∧
    ∀ e' c0, some (e', c0) ∈ support (evalFStmt oh0 p fuel fn.body (mkCalleeEnv argVals)) →
      ValRegOk cfg (B + cfg.stepInc * c0.steps) M (H + cfg.fnRoBudget fnId) (cfg.fnRetReg fnId) (e' 0)

/-- Bundled static-checker verification certificate for a whole `FProg` against `(oh0, oh1)`. -/
structure ProgStaticOk {ιW : Type} {W : OracleSpec ιW} (cfg : StaticCfg) (w B0 M stepPerQ bulkPerQ heapPerQ : Nat) (oh0 oh1 : OracleHandler W) (p : FProg) : Prop where
  wf : p.wf w
  rangeNE : ∀ q : W.Domain, Nonempty (W.Range q)
  minM : cfg.minM ≤ M
  minB0 : cfg.minB0 M ≤ B0
  avlInstalled : cfg.hasAvl = true → HasAvlFns p cfg.avlBaseId
  oracleOk : OracleTransferOk cfg M stepPerQ bulkPerQ heapPerQ oh0 oh1
  genericOk : ∀ fnId fn, p[fnId]? = some fn → cfg.isGenericFnId fnId = true → ∃ fn0, FFuncRefines cfg B0 fn0 fn ∧ checkGenericFn cfg fnId fn0 = true
  leafOk : LeafFnOk cfg w M stepPerQ bulkPerQ heapPerQ oh0 oh1 p

private theorem support_nonempty_of_rangeNE {ιW : Type} {W : OracleSpec ιW} (hNE : ∀ q : W.Domain, Nonempty (W.Range q)) {α : Type} (m : OracleComp (unifSpec + W) α) : ∃ x, x ∈ support m := by
  induction m using OracleComp.inductionOn with
  | pure a => exact ⟨a, by simp⟩
  | query_bind q k ih => cases q with
    | inl u => obtain ⟨x, hx⟩ := ih ⟨0, Nat.zero_lt_succ _⟩; exact ⟨x, by simp only [mem_support_bind_iff]; exact ⟨⟨0, Nat.zero_lt_succ _⟩, by simp, hx⟩⟩
    | inr q => obtain ⟨a⟩ := hNE q; obtain ⟨x, hx⟩ := ih a; exact ⟨x, by simp only [mem_support_bind_iff]; exact ⟨a, by simp, hx⟩⟩

private theorem mem_support_fOptBind_fOptMap {ιW : Type} {W : OracleSpec ιW}
    {m : OracleComp (unifSpec + W) (Option (FEnv × FCost))} {k : FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost))}
    {f : FCost → FCost → FCost} {e1 e2 : FEnv} {c1 c2 : FCost} (ha : some (e1, c1) ∈ support m) (hb : some (e2, c2) ∈ support (k e1)) :
    some (e2, f c1 c2) ∈ support (fOptBind m fun (env1, c1) => fOptMap (fun (env2, c2) => (env2, f c1 c2)) (k env1)) := by
  simp only [fOptBind, fOptMap, mem_support_bind_iff]; refine ⟨some (e1, c1), ha, ?_⟩; dsimp only; rw [mem_support_bind_iff]; exact ⟨some (e2, c2), hb, by simp⟩

private theorem mv1 {a n : Nat} (h : a + 1 ≤ n) : a < n := h
private theorem mv2 {a b n : Nat} (h : max a b + 1 ≤ n) : a < n ∧ b < n := ⟨Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h, Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h⟩
private theorem mv3 {a b c n : Nat} (h : max a (max b c) + 1 ≤ n) : a < n ∧ b < n ∧ c < n := ⟨Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h, mv2 (Nat.le_trans (Nat.add_le_add_right (Nat.le_max_right _ _) 1) h)⟩
private theorem mv4 {a b c d n : Nat} (h : max a (max b (max c d)) + 1 ≤ n) : a < n ∧ b < n ∧ c < n ∧ d < n := ⟨Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h, mv3 (Nat.le_trans (Nat.add_le_add_right (Nat.le_max_right _ _) 1) h)⟩

private theorem minB0_props {cfg : StaticCfg} {M B : Nat} (h : cfg.minB0 M ≤ B) :
    1 ≤ B ∧ 255 ≤ B ∧ cfg.constNatMax ≤ B ∧ cfg.maxTag ≤ B ∧ M + 1 ≤ B ∧ cfg.maxLinA * (M + 1) + cfg.maxLinB ≤ B := by
  have hL := Nat.le_trans (Nat.le_max_left _ _) h; have hR := Nat.le_trans (Nat.le_max_right _ _) h; have h255 := Nat.le_trans (Nat.le_max_left _ _) hL
  exact ⟨Nat.le_trans (by decide : 1 ≤ 255) h255, h255, Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hL),
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hL), Nat.le_trans (Nat.le_max_left _ _) hR, Nat.le_trans (Nat.le_max_right _ _) hR⟩

private theorem minM_props {cfg : StaticCfg} {M : Nat} (h : cfg.minM ≤ M) : 1 ≤ M ∧ cfg.constBytesMax ≤ M ∧ cfg.randBytesMax ≤ M :=
  ⟨Nat.le_trans (Nat.le_max_left _ _) h, Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) h), Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) h)⟩

private theorem getRegList_ge : ∀ {regs : List AReg} {r : Nat}, regs.length ≤ r → getRegList regs r = AReg.defBig
  | [], _, _ => rfl | _ :: _, 0, h => nomatch h | _ :: tl, n + 1, h => getRegList_ge (regs := tl) (r := n) (Nat.le_of_succ_le_succ h)

private theorem refinePayOf_sound {cfg : StaticCfg} {B M H : Nat} {env : FEnv} {x : FVar} {bs : List UInt8} {ps : List (FVar × FVar)}
    (hPay : ∀ r y, (r, y) ∈ ps → ∃ t, env y = .tagged t (env r)) (hx : env x = .tagged cfg.bytesTag (.bytes bs)) :
    ∀ regs, (∀ i (hi : i < regs.length), ValRegOk cfg B M H regs[i] (env i)) → ∀ i (hi : i < (refinePayOf x ps regs).length), ValRegOk cfg B M H (refinePayOf x ps regs)[i] (env i) := by
  induction ps with
  | nil => intro _ hR; exact hR
  | cons ry ps ih =>
      rcases ry with ⟨r, y⟩; intro regs hR; dsimp only [refinePayOf]
      refine ih (fun r' y' hm => hPay r' y' (List.Mem.tail _ hm)) _ fun i hi => ?_
      by_cases hy : Nat.beq y x = true
      · simp only [hy, ↓reduceIte] at hi ⊢; have hy' := Nat.beq_eq.mp hy; have hi' : i < regs.length := by simpa using hi
        by_cases hir : i = r
        · subst hir; simp only [List.getElem_set_self, getRegList_eq hi']; have hBase := hR i hi'
          obtain ⟨_, hEq⟩ := hPay i y (List.Mem.head _); rw [hy', hx, FVal.tagged.injEq] at hEq
          exact ⟨hBase.kindOk, hBase.smallNatOk, hBase.natLeMOk, hBase.isZeroOk, hBase.isBytesTagOk, hBase.isUnitOk, hBase.isOneByteOk, fun _ => ⟨bs, hEq.2.symm⟩, hBase.tagMaxOk, hBase.payTagMaxOk, hBase.bytesTagIsBytesOk, hBase.linCapOk⟩
        · rw [List.getElem_set_ne (Ne.symm hir)]; exact hR i hi'
      · simp only [hy, Bool.false_eq_true, ↓reduceIte] at hi ⊢; exact hR i hi

private theorem refineIfTrue_sound {cfg : StaticCfg} {B M H : Nat} {st : AState} {env : FEnv} {cond : FVar}
    (ht : EnvTyped cfg B M H st env) (hc : env cond = .bool true) : EnvTyped cfg B M H (refineIfTrue st cond) env := by
  dsimp only [refineIfTrue]
  have h1 : ∀ i (hi : i < (match lookupPair st.tagZero cond with
      | some x => if Nat.beq (getRegList st.regs x).kind.tag VKind.resumeRet.tag then st.regs.set x { getRegList st.regs x with kind := .tag0PairVm } else st.regs | none => st.regs).length),
      ValRegOk cfg B M H (match lookupPair st.tagZero cond with
      | some x => if Nat.beq (getRegList st.regs x).kind.tag VKind.resumeRet.tag then st.regs.set x { getRegList st.regs x with kind := .tag0PairVm } else st.regs | none => st.regs)[i] (env i) := by
    cases hlk : lookupPair st.tagZero cond with
    | none => exact ht.regsOk
    | some x =>
        dsimp only; split_ifs with hT
        · intro i hi; have hi' : i < st.regs.length := by simpa using hi
          by_cases hix : i = x
          · subst hix; simp only [List.getElem_set_self, getRegList_eq hi']; have hBase := ht.regsOk i hi'
            have hk : st.regs[i].kind = .resumeRet := by rw [getRegList_eq hi'] at hT; exact vkind_eq_of_tag_eq hT
            have hRes : FValResumeRet cfg.stateArity cfg.isAvlField B M H (env i) := by have h0 := hBase.kindOk; rw [hk] at h0; exact h0
            obtain ⟨p0, hp0⟩ := ht.tagZeroOk cond i (lookupPair_mem hlk) hc; rcases hRes with ⟨t, p, _, heq, h0, _⟩; rw [hp0] at heq; cases heq
            exact ⟨⟨p0, hp0, h0 rfl⟩, hBase.smallNatOk, hBase.natLeMOk, hBase.isZeroOk, hBase.isBytesTagOk, hBase.isUnitOk, hBase.isOneByteOk, hBase.isBytesOk, hBase.tagMaxOk, hBase.payTagMaxOk, hBase.bytesTagIsBytesOk, hBase.linCapOk⟩
          · rw [List.getElem_set_ne (Ne.symm hix)]; exact ht.regsOk i hi'
        · exact ht.regsOk
  refine ⟨?_, ht.tagOfOk, ht.payOfOk, ht.tagZeroOk, ht.tagBytesOk⟩
  cases hlk : lookupPair st.tagBytes cond with
  | none => exact h1
  | some x =>
      dsimp only; split_ifs with hbt
      · by_cases hxLt : x < st.regs.length
        · rw [getRegList_eq hxLt] at hbt; obtain ⟨p0, hp0⟩ := ht.tagBytesOk cond x (lookupPair_mem hlk) hc
          obtain ⟨bs, rfl⟩ := (ht.regsOk x hxLt).bytesTagIsBytesOk hbt p0 hp0; exact refinePayOf_sound ht.payOfOk hp0 _ h1
        · rw [getRegList_ge (Nat.le_of_not_lt hxLt)] at hbt; cases hbt
      · exact h1

private theorem checkStateTuple_sound {cfg : StaticCfg} {B M H : Nat} {st : AState} {env : FEnv} (hB1 : 1 ≤ B) (ht : EnvTyped cfg B M H st env) :
    ∀ (i : Nat) (args : List FVar), (∀ a ∈ args, a < st.length) → checkStateTuple cfg st i args = true → FValStateFields cfg.isAvlField B M H i (args.map env)
  | _, [], _, _ => trivial
  | i, a :: as, hVar, hChk => by
      simp only [checkStateTuple, Bool.and_eq_true] at hChk; have ha := hVar a (List.Mem.head _); rw [getReg_eq ha] at hChk
      refine ⟨?_, checkStateTuple_sound hB1 ht (i + 1) as (fun x hx => hVar x (List.Mem.tail _ hx)) hChk.2⟩
      cases hf : cfg.isAvlField i with
      | true => simp only [hf, ↓reduceIte] at hChk ⊢; exact vkindOk_mono hB1 (Nat.le_refl B) (Nat.le_refl H) (k2 := .avl) hChk.1 (ht.regsOk a ha).kindOk
      | false => simp only [hf, Bool.false_eq_true, ↓reduceIte] at hChk ⊢; exact vkindOk_mono hB1 (Nat.le_refl B) (Nat.le_refl H) (k2 := .small) hChk.1 (ht.regsOk a ha).kindOk

private theorem allSmall_sound {cfg : StaticCfg} {B M H : Nat} {st : AState} {env : FEnv} (hB1 : 1 ≤ B) (ht : EnvTyped cfg B M H st env) :
    ∀ (args : List FVar), (∀ a ∈ args, a < st.length) → allSmall st args = true → FValSmallList B M (args.map env)
  | [], _, _ => trivial
  | a :: as, hVar, hChk => by
      simp only [allSmall, Bool.and_eq_true] at hChk; have ha := hVar a (List.Mem.head _); rw [getReg_eq ha] at hChk
      exact ⟨vkindOk_mono hB1 (Nat.le_refl B) (Nat.le_refl H) (k2 := .small) hChk.1 (ht.regsOk a ha).kindOk, allSmall_sound hB1 ht as (fun x hx => hVar x (List.Mem.tail _ hx)) hChk.2⟩

private theorem map_natOnly_of_envTyped {cfg : StaticCfg} {B M H : Nat} {st : AState} {env : FEnv} (hB1 : 1 ≤ B) (ht : EnvTyped cfg B M H st env) :
    ∀ (args : List FVar), (∀ a ∈ args, a < st.length) → FValNatOnlyList B (args.map env)
  | [], _ => trivial
  | a :: as, hVar => ⟨vkindOk_to_natOnly hB1 (ht.regsOk a (hVar a (List.Mem.head _))).kindOk, map_natOnly_of_envTyped hB1 ht as fun x hx => hVar x (List.Mem.tail _ hx)⟩

private theorem checkCallArgs_sound {cfg : StaticCfg} {B M H : Nat} {st : AState} {env : FEnv} {fnId : Nat} (hB1 : 1 ≤ B) (ht : EnvTyped cfg B M H st env) :
    ∀ (i : Nat) (args : List FVar), (∀ a ∈ args, a < st.length) → checkCallArgs cfg st fnId i args = true →
      ∀ j (hj : j < args.length), ValRegOk cfg B M H (cfg.effFnArgReg fnId (i + j)) (env args[j])
  | _, [], _, _, _, hj => nomatch hj
  | i, a :: _, hVar, hChk, 0, _ => by
      simp only [checkCallArgs, Bool.and_eq_true] at hChk; have ha := hVar a (List.Mem.head _); rw [getReg_eq ha] at hChk; rw [Nat.add_zero]
      exact valRegOk_mono hB1 (Nat.le_refl B) (Nat.le_refl H) hChk.1 (ht.regsOk a ha)
  | i, _ :: as, hVar, hChk, j + 1, hj => by
      simp only [checkCallArgs, Bool.and_eq_true] at hChk; rw [show i + (j + 1) = (i + 1) + j by rw [Nat.add_assoc, Nat.add_comm j 1]]
      exact checkCallArgs_sound hB1 ht (i + 1) as (fun x hx => hVar x (List.Mem.tail _ hx)) hChk.2 j (Nat.lt_of_succ_lt_succ hj)

/-- Postcondition bundle for `evalPureAtom_stepAtom_sound`. -/
structure PureAtomOk (cfg : StaticCfg) (w B M H : Nat) (s : FStmt) (st : AState) (env : FEnv) (res : AtomRes) : Prop where
  safe : ∀ {ι : Type} {W : OracleSpec ι} (o : OracleHandler W) (p : FProg) (fuel cd : Nat), FExecSafe w o p fuel cd s env
  post : ∀ e' c, evalPureAtom s env = some (e', c) → c.q = 0 ∧ res.usedRo = 0 ∧ EnvTyped cfg (B + cfg.stepInc * c.steps) M H (setReg st res.dst res.reg res.ref) e'

private theorem envTyped_bump {cfg : StaticCfg} {B B' M H : Nat} {st : AState} {env : FEnv} (hB1 : 1 ≤ B) (hLe : B ≤ B') (ht : EnvTyped cfg B M H st env) : EnvTyped cfg B' M H st env :=
  envTyped_mono hB1 hLe (Nat.le_refl H) (leState_refl st) ht
private theorem valRegOk_bump {cfg : StaticCfg} {B B' M H : Nat} {a : AReg} {v : FVal} (hB1 : 1 ≤ B) (hLe : B ≤ B') (hv : ValRegOk cfg B M H a v) : ValRegOk cfg B' M H a v :=
  valRegOk_mono hB1 hLe (Nat.le_refl H) (areg_le_refl a) hv
private theorem valRegOk_natLeM {cfg : StaticCfg} {B M H n : Nat} {b : Bool} (hB : n ≤ B) (hM : b = true → n ≤ M) :
    ValRegOk cfg B M H { kind := .small, natLeM := b } (.nat n) :=
  ⟨hB, (fun h => nomatch h), fun h => ⟨n, rfl, hM h⟩, (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
   (fun h => nomatch h), (fun h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun h => nomatch h), (fun _ _ h => nomatch h)⟩
private theorem valRegOk_linCap {cfg : StaticCfg} {B M H n a1 b1 : Nat} (hB : n ≤ B) (hL : n ≤ a1 * (M + 1) + b1) :
    ValRegOk cfg B M H { kind := .small, linCap := some (a1, b1) } (.nat n) :=
  ⟨hB, (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
   (fun h => nomatch h), (fun h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun h => nomatch h), fun _ _ h => by cases h; exact ⟨n, rfl, hL⟩⟩
private theorem valRegOk_bytes {cfg : StaticCfg} {B M H : Nat} {k : VKind} {b1 : Bool} {bs : List UInt8} (hK : VKindOk cfg B M H k (.bytes bs)) (h1 : b1 = true → bs.length = 1) :
    ValRegOk cfg B M H { kind := k, isOneByte := b1, isBytes := true } (.bytes bs) :=
  ⟨hK, (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
   fun h => ⟨bs, rfl, h1 h⟩, fun _ => ⟨bs, rfl⟩, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun h => nomatch h), (fun _ _ h => nomatch h)⟩

/-- Unified soundness of `stepAtom` against `evalPureAtom` for all 27 pure atomic `FStmt`s. -/
theorem evalPureAtom_stepAtom_sound {cfg : StaticCfg} {w callerDepth B0 B M H S_lim roRem : Nat} {s0 s : FStmt} {st : AState} {env : FEnv} {res : AtomRes}
    (hMinM : cfg.minM ≤ M) (hMinB0 : cfg.minB0 M ≤ B0) (hB0 : B0 ≤ B) (hVar : s.maxVar ≤ st.length) (hRef : StmtRefines cfg B0 s0 s)
    (hAtom : stepAtom cfg callerDepth s0 st roRem = some res) (ht : EnvTyped cfg B M H st env) (hFit : B + cfg.stepInc * S_lim + 6 < 2 ^ w)
    (hNN : evalPureAtom s env ≠ none) (hLim : ∀ e' c, evalPureAtom s env = some (e', c) → c.steps ≤ S_lim) :
    PureAtomOk cfg w B M H s st env res := by
  have hBp := minB0_props (Nat.le_trans hMinB0 hB0); have hMp := minM_props hMinM; have hB1 : 1 ≤ B := hBp.1
  have hBw : B < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right B _) (Nat.le_add_right _ 6)) hFit
  have hTrivPost : ∀ {d : FVar} {a : AReg} {u : RefUpd} {val : FVal} {c0 : FCost}, isTrivSafeStmt s → res = { dst := d, reg := a, ref := u } → d < st.length →
      evalPureAtom s env = some (Function.update env d val, c0) → c0.q = 0 → ValRegOk cfg (B + cfg.stepInc * c0.steps) M H a val → RefUpdOk cfg env val u →
      PureAtomOk cfg w B M H s st env res := fun hs hRes hd hEv hq hVal hRefU =>
    ⟨fun _ _ _ _ => fExecSafe_triv hs, fun _ _ hm => by rw [hEv, Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩; subst hRes; exact ⟨hq, rfl, envTyped_setReg (envTyped_bump hB1 (Nat.le_add_right B _) ht) hd hVal hRefU⟩⟩
  cases hRef with
  | constNat d k0 k hk h0 =>
      simp only [StaticCfg.isPlaceholderConst, Bool.and_eq_true, Bool.not_eq_true'] at h0; rcases h0 with ⟨⟨⟨⟨⟨hLeC, hSm⟩, hCb⟩, hZ⟩, hBt⟩, hLc⟩
      dsimp only [stepAtom] at hAtom; simp only [hLeC, hSm, hCb, hZ, hBt, hLc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAtom
      exact hTrivPost trivial hAtom.symm (mv1 hVar) rfl rfl (valRegOk_defSmall (Nat.le_trans hk (Nat.le_trans hB0 (Nat.le_add_right B _)))) trivial
  | seq _ _ | ifTrue _ _ _ | whileTrue _ _ => cases hAtom
  | refl =>
      cases s0 with
      | skip | seq _ _ | ifTrue _ _ _ | whileTrue _ _ => cases hAtom
      | call _ _ _ | randBytes _ _ | oracle _ _ _ _ _ _ => exact absurd rfl hNN
      | mov d src =>
          obtain ⟨hd, hs⟩ := mv2 hVar; dsimp only [stepAtom] at hAtom; rw [getReg_eq hs] at hAtom; cases hAtom
          exact hTrivPost trivial rfl hd rfl rfl (valRegOk_bump hB1 (Nat.le_add_right B _) (ht.regsOk src hs)) rfl
      | constUnit d =>
          cases hAtom
          exact hTrivPost trivial rfl (mv1 hVar) rfl rfl ⟨trivial, (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun _ => rfl), (fun h => nomatch h), (fun h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun h => nomatch h), (fun _ _ h => nomatch h)⟩ trivial
      | constBool d b => cases hAtom; exact hTrivPost trivial rfl (mv1 hVar) rfl rfl (valRegOk_defSmall trivial) trivial
      | constNat d k =>
          dsimp only [stepAtom] at hAtom; by_cases hk : Nat.ble k cfg.constNatMax = true
          · simp only [hk, ↓reduceIte, Option.some.injEq] at hAtom
            refine hTrivPost trivial hAtom.symm (mv1 hVar) rfl rfl
              ⟨Nat.le_trans (Nat.ble_eq.mp hk) (Nat.le_trans hBp.2.2.1 (Nat.le_add_right B _)), fun h => ⟨k, rfl, Nat.ble_eq.mp h⟩,
               fun h => ⟨k, rfl, Nat.le_trans (Nat.ble_eq.mp h) hMp.2.1⟩, fun h => by rw [Nat.beq_eq.mp h], fun h => by rw [Nat.beq_eq.mp h],
               (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun h => nomatch h),
               fun _ _ h => by by_cases hlc : Nat.ble k cfg.constLinCapMax = true; { simp only [hlc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨k, rfl, by simp⟩ }; { simp only [hlc, Bool.false_eq_true, ↓reduceIte] at h; cases h }⟩ trivial
          · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hAtom; cases hAtom
      | constZeroBytes d lv =>
          dsimp only [stepAtom] at hAtom; obtain ⟨hd, hlv⟩ := mv2 hVar; rw [getReg_eq hlv] at hAtom; by_cases hnm : st.regs[lv].natLeM = true
          · simp only [hnm, ↓reduceIte, Option.some.injEq] at hAtom; obtain ⟨m, hm, hmM⟩ := (ht.regsOk lv hlv).natLeMOk hnm
            exact hTrivPost trivial hAtom.symm hd (by simp only [evalPureAtom, hm]; rfl) rfl (valRegOk_smallBytes (by rw [List.length_replicate]; exact hmM)) trivial
          · simp only [hnm, Bool.false_eq_true, ↓reduceIte] at hAtom; cases hAtom
      | constBytesLit d bs =>
          dsimp only [stepAtom] at hAtom; by_cases hbl : Nat.ble bs.length cfg.constBytesMax = true
          · simp only [hbl, ↓reduceIte, Option.some.injEq] at hAtom
            exact hTrivPost trivial hAtom.symm (mv1 hVar) rfl rfl (valRegOk_bytes (k := .small) (Nat.le_trans (Nat.ble_eq.mp hbl) hMp.2.1) Nat.beq_eq.mp) trivial
          · simp only [hbl, Bool.false_eq_true, ↓reduceIte] at hAtom; cases hAtom
      | boolNot d src => cases hAtom; obtain ⟨hd, _⟩ := mv2 hVar; cases hb : env src with | bool b => exact hTrivPost (val := .bool !b) trivial rfl hd (by dsimp only [evalPureAtom]; rw [hb]) rfl (valRegOk_defSmall trivial) trivial | _ => dsimp only [evalPureAtom] at hNN; rw [hb] at hNN; exact absurd rfl hNN
      | mkNil d => cases hAtom; exact hTrivPost trivial rfl (mv1 hVar) rfl rfl (valRegOk_defSmall trivial) trivial
      | isNil d src => cases hAtom; obtain ⟨hd, _⟩ := mv2 hVar; cases hl : env src with | list xs => exact hTrivPost (val := .bool xs.isEmpty) trivial rfl hd (by dsimp only [evalPureAtom]; rw [hl]) rfl (valRegOk_defSmall trivial) trivial | _ => dsimp only [evalPureAtom] at hNN; rw [hl] at hNN; exact absurd rfl hNN
      | head d src =>
          dsimp only [stepAtom] at hAtom; obtain ⟨hd, hs⟩ := mv2 hVar; rw [getReg_eq hs] at hAtom; by_cases hsm : st.regs[src].kind.isSmall = true
          · simp only [hsm, ↓reduceIte, Option.some.injEq] at hAtom; cases hl : env src with
            | list xs => cases xs with
              | nil => dsimp only [evalPureAtom] at hNN; rw [hl] at hNN; exact absurd rfl hNN
              | cons x xs' => have hSm : FValSmall B M (.list (x :: xs')) := by have h0 := vkindOk_mono hB1 (Nat.le_refl B) (Nat.le_refl H) (k2 := .small) hsm (ht.regsOk src hs).kindOk; rw [hl] at h0; exact h0
                              exact hTrivPost trivial hAtom.symm hd (by dsimp only [evalPureAtom]; rw [hl]) rfl (valRegOk_defSmall (fvalSmall_mono (Nat.le_add_right B _) (Nat.le_refl M) x hSm.1)) trivial
            | _ => dsimp only [evalPureAtom] at hNN; rw [hl] at hNN; exact absurd rfl hNN
          · simp only [hsm, Bool.false_eq_true, ↓reduceIte] at hAtom; cases hAtom
      | tail d src =>
          dsimp only [stepAtom] at hAtom; obtain ⟨hd, hs⟩ := mv2 hVar; rw [getReg_eq hs] at hAtom; by_cases hsm : st.regs[src].kind.isSmall = true
          · simp only [hsm, ↓reduceIte, Option.some.injEq] at hAtom; cases hl : env src with
            | list xs => cases xs with
              | nil => dsimp only [evalPureAtom] at hNN; rw [hl] at hNN; exact absurd rfl hNN
              | cons x xs' => have hSm : FValSmall B M (.list (x :: xs')) := by have h0 := vkindOk_mono hB1 (Nat.le_refl B) (Nat.le_refl H) (k2 := .small) hsm (ht.regsOk src hs).kindOk; rw [hl] at h0; exact h0
                              exact hTrivPost trivial hAtom.symm hd (by dsimp only [evalPureAtom]; rw [hl]) rfl (valRegOk_defSmall (fvalSmall_mono (Nat.le_add_right B _) (Nat.le_refl M) (.list xs') hSm.2)) trivial
            | _ => dsimp only [evalPureAtom] at hNN; rw [hl] at hNN; exact absurd rfl hNN
          · simp only [hsm, Bool.false_eq_true, ↓reduceIte] at hAtom; cases hAtom
      | mkCons d a b =>
          dsimp only [stepAtom] at hAtom; obtain ⟨hd, ha, hb⟩ := mv3 hVar; rw [getReg_eq ha, getReg_eq hb] at hAtom; by_cases hsm : (st.regs[a].kind.isSmall && st.regs[b].kind.isSmall) = true
          · simp only [hsm, ↓reduceIte, Option.some.injEq] at hAtom; have hsm' := Bool.and_eq_true _ _ |>.mp hsm; cases hl : env b with
            | list xs => have hA := vkindOk_mono hB1 (Nat.le_refl B) (Nat.le_refl H) (k2 := .small) hsm'.1 (ht.regsOk a ha).kindOk
                         have hB' : FValSmall B M (.list xs) := by have h0 := vkindOk_mono hB1 (Nat.le_refl B) (Nat.le_refl H) (k2 := .small) hsm'.2 (ht.regsOk b hb).kindOk; rw [hl] at h0; exact h0
                         exact hTrivPost trivial hAtom.symm hd (by dsimp only [evalPureAtom]; rw [hl]) rfl (valRegOk_defSmall (fvalSmall_mono (Nat.le_add_right B _) (Nat.le_refl M) (.list (env a :: xs)) ⟨hA, hB'⟩)) trivial
            | _ => dsimp only [evalPureAtom] at hNN; rw [hl] at hNN; exact absurd rfl hNN
          · simp only [hsm, Bool.false_eq_true, ↓reduceIte] at hAtom; cases hAtom
      | bytesEq d a b => cases hAtom; obtain ⟨hd, _, _⟩ := mv3 hVar; cases h1 : env a with | bytes ba => (cases h2 : env b with | bytes bb => exact hTrivPost (val := .bool (decide (ba = bb))) trivial rfl hd (by dsimp only [evalPureAtom]; rw [h1, h2]) rfl (valRegOk_defSmall trivial) trivial | _ => dsimp only [evalPureAtom] at hNN; rw [h1, h2] at hNN; exact absurd rfl hNN) | _ => dsimp only [evalPureAtom] at hNN; rw [h1] at hNN; exact absurd rfl hNN
      | bytesLt d a b => cases hAtom; obtain ⟨hd, _, _⟩ := mv3 hVar; cases h1 : env a with | bytes ba => (cases h2 : env b with | bytes bb => exact hTrivPost (val := .bool (bytesLtBool ba bb)) trivial rfl hd (by dsimp only [evalPureAtom]; rw [h1, h2]) rfl (valRegOk_defSmall trivial) trivial | _ => dsimp only [evalPureAtom] at hNN; rw [h1, h2] at hNN; exact absurd rfl hNN) | _ => dsimp only [evalPureAtom] at hNN; rw [h1] at hNN; exact absurd rfl hNN
      | bytesAt d a i =>
          cases hAtom; obtain ⟨hd, _, _⟩ := mv3 hVar; cases h1 : env a with
          | bytes ba => cases h2 : env i with
            | nat idx => cases hg : ba[idx]? with
              | none => dsimp only [evalPureAtom] at hNN; rw [h1, h2] at hNN; dsimp only at hNN; rw [hg] at hNN; exact absurd rfl hNN
              | some bt => exact hTrivPost trivial rfl hd (by dsimp only [evalPureAtom]; rw [h1, h2]; dsimp only; rw [hg]; rfl) rfl (valRegOk_defSmall (Nat.le_trans (Nat.le_of_lt_succ bt.toNat_lt) (Nat.le_trans hBp.2.1 (Nat.le_add_right B _)))) trivial
            | _ => dsimp only [evalPureAtom] at hNN; rw [h1, h2] at hNN; exact absurd rfl hNN
          | _ => dsimp only [evalPureAtom] at hNN; rw [h1] at hNN; exact absurd rfl hNN
      | bytesOfByte d bv =>
          cases hAtom; obtain ⟨hd, _⟩ := mv2 hVar; cases h1 : env bv with
          | nat b => by_cases hlt : b < 256; { exact hTrivPost (val := .bytes [UInt8.ofNat b]) trivial rfl hd (by dsimp only [evalPureAtom]; rw [h1]; dsimp only; simp only [hlt, ↓reduceIte]; rfl) rfl (valRegOk_bytes (k := .small) hMp.1 (fun _ => rfl)) trivial }; { dsimp only [evalPureAtom] at hNN; rw [h1] at hNN; dsimp only at hNN; simp only [hlt, ↓reduceIte] at hNN; exact absurd rfl hNN }
          | _ => dsimp only [evalPureAtom] at hNN; rw [h1] at hNN; exact absurd rfl hNN
      | bytesLen d src =>
          dsimp only [stepAtom] at hAtom; obtain ⟨hd, hs⟩ := mv2 hVar; rw [getReg_eq hs] at hAtom; by_cases hp1 : st.regs[src].kind.isPlus1 = true
          · simp only [hp1, ↓reduceIte, Option.some.injEq] at hAtom; cases h1 : env src with
            | bytes bs =>
                have hLenP1 : bs.length ≤ M + 1 := by have h0 := vkindOk_mono hB1 (Nat.le_refl B) (Nat.le_refl H) (k2 := .plus1) hp1 (ht.regsOk src hs).kindOk; rw [h1] at h0; exact h0
                exact hTrivPost trivial hAtom.symm hd (by dsimp only [evalPureAtom]; rw [h1]) rfl ⟨Nat.le_trans hLenP1 (Nat.le_trans hBp.2.2.2.2.1 (Nat.le_add_right B _)), (fun h => nomatch h), fun hsm => ⟨bs.length, rfl, by have h0 := vkindOk_mono hB1 (Nat.le_refl B) (Nat.le_refl H) (k2 := .small) hsm (ht.regsOk src hs).kindOk; rw [h1] at h0; exact h0⟩, (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun h => nomatch h), fun _ _ h => by cases h; exact ⟨bs.length, rfl, by simpa using hLenP1⟩⟩ trivial
            | _ => dsimp only [evalPureAtom] at hNN; rw [h1] at hNN; exact absurd rfl hNN
          · simp only [hp1, Bool.false_eq_true, ↓reduceIte] at hAtom; cases hAtom
      | bytesConcat d a b =>
          dsimp only [stepAtom] at hAtom; obtain ⟨hd, ha, hb⟩ := mv3 hVar; rw [getReg_eq ha, getReg_eq hb] at hAtom; cases h1 : env a with
          | bytes ba => cases h2 : env b with
            | bytes bb =>
                by_cases h1b : (st.regs[a].isOneByte && st.regs[b].kind.isSmall) = true
                · simp only [h1b, ↓reduceIte, Option.some.injEq] at hAtom; have h1b' := Bool.and_eq_true _ _ |>.mp h1b
                  obtain ⟨_, hba', hlen1⟩ := (ht.regsOk a ha).isOneByteOk h1b'.1; rw [h1] at hba'; cases hba'
                  have hlenB : bb.length ≤ M := by have h0 := vkindOk_mono hB1 (Nat.le_refl B) (Nat.le_refl H) (k2 := .small) h1b'.2 (ht.regsOk b hb).kindOk; rw [h2] at h0; exact h0
                  exact hTrivPost (val := .bytes (ba ++ bb)) trivial hAtom.symm hd (by dsimp only [evalPureAtom]; rw [h1, h2]) rfl (valRegOk_bytes (k := .plus1) (b1 := false) (by show (ba ++ bb).length ≤ M + 1; rw [List.length_append, hlen1, Nat.add_comm]; exact Nat.add_le_add_right hlenB 1) (fun h => nomatch h)) trivial
                · simp only [h1b, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAtom; exact hTrivPost trivial hAtom.symm hd (by dsimp only [evalPureAtom]; rw [h1, h2]) rfl valRegOk_bigBytes trivial
            | _ => dsimp only [evalPureAtom] at hNN; rw [h1, h2] at hNN; exact absurd rfl hNN
          | _ => dsimp only [evalPureAtom] at hNN; rw [h1] at hNN; exact absurd rfl hNN
      | bytesSlice d src off len =>
          dsimp only [stepAtom] at hAtom; obtain ⟨hd, hs, _, hl⟩ := mv4 hVar; rw [getReg_eq hs, getReg_eq hl] at hAtom; by_cases hok : (st.regs[src].kind.isSmall || st.regs[len].natLeM) = true
          · simp only [hok, ↓reduceIte, Option.some.injEq] at hAtom; cases h1 : env src with
            | bytes bs => cases h2 : env off with
              | nat o => cases h3 : env len with
                | nat l =>
                    by_cases hbd : o + l ≤ bs.length
                    · have hLen : ((bs.drop o).take l).length ≤ M := by rcases Bool.or_eq_true _ _ |>.mp hok with hsm | hnm; { have hbs : bs.length ≤ M := (by have h0 := vkindOk_mono hB1 (Nat.le_refl B) (Nat.le_refl H) (k2 := .small) hsm (ht.regsOk src hs).kindOk; rw [h1] at h0; exact h0); rw [List.length_take, List.length_drop]; exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.sub_le _ _) hbs) }; { obtain ⟨_, hm, hmM⟩ := (ht.regsOk len hl).natLeMOk hnm; rw [h3] at hm; cases hm; exact Nat.le_trans (List.length_take_le _ _) hmM }
                      exact hTrivPost trivial hAtom.symm hd (by dsimp only [evalPureAtom]; rw [h1, h2, h3]; dsimp only; simp only [hbd, ↓reduceIte]; rfl) rfl (valRegOk_smallBytes hLen) trivial
                    · dsimp only [evalPureAtom] at hNN; rw [h1, h2, h3] at hNN; dsimp only at hNN; simp only [hbd, ↓reduceIte] at hNN; exact absurd rfl hNN
                | _ => dsimp only [evalPureAtom] at hNN; rw [h1, h2, h3] at hNN; exact absurd rfl hNN
              | _ => dsimp only [evalPureAtom] at hNN; rw [h1, h2] at hNN; exact absurd rfl hNN
            | _ => dsimp only [evalPureAtom] at hNN; rw [h1] at hNN; exact absurd rfl hNN
          · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hAtom; cases hAtom
      | bytesXor d a b =>
          dsimp only [stepAtom] at hAtom; obtain ⟨hd, ha, hb⟩ := mv3 hVar; rw [getReg_eq ha, getReg_eq hb] at hAtom; by_cases hsm : (st.regs[a].kind.isSmall && st.regs[b].kind.isSmall) = true
          · simp only [hsm, ↓reduceIte, Option.some.injEq] at hAtom; have hsm' := Bool.and_eq_true _ _ |>.mp hsm; cases h1 : env a with
            | bytes ba => cases h2 : env b with
              | bytes bb =>
                  by_cases hEq : ba.length = bb.length
                  · have hba : ba.length ≤ M := by have h0 := vkindOk_mono hB1 (Nat.le_refl B) (Nat.le_refl H) (k2 := .small) hsm'.1 (ht.regsOk a ha).kindOk; rw [h1] at h0; exact h0
                    exact hTrivPost trivial hAtom.symm hd (by dsimp only [evalPureAtom]; rw [h1, h2]; dsimp only; simp only [hEq, ↓reduceIte]; rfl) rfl (valRegOk_smallBytes (by rw [List.length_zipWith, hEq, Nat.min_self, ← hEq]; exact hba)) trivial
                  · dsimp only [evalPureAtom] at hNN; rw [h1, h2] at hNN; dsimp only at hNN; simp only [hEq, ↓reduceIte] at hNN; exact absurd rfl hNN
              | _ => dsimp only [evalPureAtom] at hNN; rw [h1, h2] at hNN; exact absurd rfl hNN
            | _ => dsimp only [evalPureAtom] at hNN; rw [h1] at hNN; exact absurd rfl hNN
          · simp only [hsm, Bool.false_eq_true, ↓reduceIte] at hAtom; cases hAtom
      | getTag d src =>
          cases hAtom; obtain ⟨hd, hs⟩ := mv2 hVar; cases h1 : env src with
          | tagged t p => have htLe : t ≤ B := by have h0 := vkindOk_to_natOnly hB1 (ht.regsOk src hs).kindOk; rw [h1] at h0; exact h0.1
                          exact hTrivPost trivial rfl hd (by dsimp only [evalPureAtom]; rw [h1]) rfl (valRegOk_defSmall (Nat.le_trans htLe (Nat.le_add_right B _))) ⟨t, p, h1, rfl⟩
          | _ => dsimp only [evalPureAtom] at hNN; rw [h1] at hNN; exact absurd rfl hNN
      | getPay d src =>
          dsimp only [stepAtom, stepAtomGetPay] at hAtom; obtain ⟨hd, hs⟩ := mv2 hVar; rw [getReg_eq hs] at hAtom; cases h1 : env src with
          | tagged t p =>
              have hOk := (ht.regsOk src hs).kindOk; cases hk : st.regs[src].kind with
              | tag0Unit | tagNzSmall | small => rw [hk] at hAtom; cases hAtom; have hSm : FValSmall B M (.tagged t p) := by have h0 := vkindOk_mono hB1 (Nat.le_refl B) (Nat.le_refl H) (k2 := .small) (by rw [hk]; rfl) hOk; rw [h1] at h0; exact h0
                                                 exact hTrivPost trivial rfl hd (by dsimp only [evalPureAtom]; rw [h1]) rfl (valRegOk_defSmall (fvalSmall_mono (Nat.le_add_right B _) (Nat.le_refl M) p hSm.2)) ⟨t, h1⟩
              | tag0PairVm => rw [hk] at hAtom hOk; cases hAtom; rcases hOk with ⟨_, hp', hP⟩; rw [h1] at hp'; cases hp'; exact hTrivPost trivial rfl hd (by dsimp only [evalPureAtom]; rw [h1]) rfl (valRegOk_ofKind (fvalPairVmSmall_mono (Nat.le_add_right B _) (Nat.le_refl H) hP)) ⟨0, h1⟩
              | taggedPairVm => rw [hk] at hAtom hOk; cases hAtom; rcases hOk with ⟨_, _, _, hp', hP⟩; rw [h1] at hp'; cases hp'; exact hTrivPost trivial rfl hd (by dsimp only [evalPureAtom]; rw [h1]) rfl (valRegOk_ofKind (fvalPairVmSmall_mono (Nat.le_add_right B _) (Nat.le_refl H) hP)) ⟨t, h1⟩
              | oracleResp2 => rw [hk] at hAtom hOk; cases hAtom; rcases hOk with ⟨_, _, _, hp', hR⟩; rw [h1] at hp'; cases hp'; exact hTrivPost trivial rfl hd (by dsimp only [evalPureAtom]; rw [h1]) rfl (valRegOk_ofKind (vkindOk_mono_eq (k := .oracleResp1) (Nat.le_add_right B _) (Nat.le_refl H) hR)) ⟨t, h1⟩
              | oracleResp1 => rw [hk] at hAtom hOk; cases hAtom; rcases hOk with ⟨_, _, _, hp', hR⟩; rw [h1] at hp'; cases hp'; exact hTrivPost trivial rfl hd (by dsimp only [evalPureAtom]; rw [h1]) rfl (valRegOk_ofKind (vkindOk_mono_eq (k := .oracleRespPay) (Nat.le_add_right B _) (Nat.le_refl H) hR)) ⟨t, h1⟩
              | plus1 | avl | roPair | vmState | pairVmSmall | resumeRet | oracleRespPay | big => rw [hk] at hAtom; cases hAtom
          | _ => dsimp only [evalPureAtom] at hNN; rw [h1] at hNN; exact absurd rfl hNN
      | mkTag d t p =>
          dsimp only [stepAtom, stepAtomMkTag] at hAtom; obtain ⟨hd, hp⟩ := mv2 hVar; rw [getReg_eq hp] at hAtom; by_cases htLe : Nat.ble t cfg.maxTag = true
          · simp only [htLe, ↓reduceIte, Option.some.injEq] at hAtom
            have htB : t ≤ B + cfg.stepInc * 1 := Nat.le_trans (Nat.ble_eq.mp htLe) (Nat.le_trans hBp.2.2.2.1 (Nat.le_add_right B _))
            have hRp := valRegOk_bump hB1 (Nat.le_add_right B (cfg.stepInc * 1)) (ht.regsOk p hp); have hB' : 1 ≤ B + cfg.stepInc * 1 := Nat.le_trans hB1 (Nat.le_add_right B _)
            have hKOk : VKindOk cfg (B + cfg.stepInc * 1) M H (if Nat.beq t 0 && st.regs[p].isUnit then VKind.tag0Unit else if Nat.beq t 0 && Nat.beq st.regs[p].kind.tag VKind.pairVmSmall.tag then .tag0PairVm
                else if Nat.beq st.regs[p].kind.tag VKind.pairVmSmall.tag then .taggedPairVm else if !Nat.beq t 0 && st.regs[p].kind.isSmall then .tagNzSmall else if st.regs[p].kind.isSmall then .small else .big) (.tagged t (env p)) := by
              split_ifs with h1 h2 h3 h4 h5
              · have h1' := Bool.and_eq_true _ _ |>.mp h1; rw [Nat.beq_eq.mp h1'.1, hRp.isUnitOk h1'.2]; rfl
              · have h2' := Bool.and_eq_true _ _ |>.mp h2; rw [Nat.beq_eq.mp h2'.1]; exact ⟨env p, rfl, by have h0 := hRp.kindOk; rw [vkind_eq_of_tag_eq h2'.2] at h0; exact h0⟩
              · exact ⟨t, env p, htB, rfl, by have h0 := hRp.kindOk; rw [vkind_eq_of_tag_eq h3] at h0; exact h0⟩
              · have h4' := Bool.and_eq_true _ _ |>.mp h4; exact ⟨t, env p, htB, (fun hz => by rw [hz] at h4'; cases h4'.1), rfl, vkindOk_mono hB' (Nat.le_refl _) (Nat.le_refl H) (k2 := .small) h4'.2 hRp.kindOk⟩
              · exact ⟨htB, vkindOk_mono hB' (Nat.le_refl _) (Nat.le_refl H) (k2 := .small) h5 hRp.kindOk⟩
              · exact ⟨htB, vkindOk_to_natOnly hB' hRp.kindOk⟩
            exact hTrivPost trivial hAtom.symm hd rfl rfl ⟨hKOk, (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
              fun _ hk => by cases hk; exact ⟨t, env p, rfl, Nat.le_refl t⟩, fun k hk => let ⟨t2, p2, hEq, hle2⟩ := hRp.tagMaxOk k hk; ⟨t, t2, p2, by rw [hEq], hle2⟩, (fun h => nomatch h), (fun _ _ h => nomatch h)⟩ trivial
          · simp only [htLe, Bool.false_eq_true, ↓reduceIte] at hAtom; cases hAtom
      | mkTuple d args =>
          dsimp only [stepAtom, stepAtomMkTuple] at hAtom
          have hd : d < st.length := Nat.lt_of_succ_le (Nat.le_trans (Nat.le_max_left _ _) hVar)
          have hArgsV : ∀ a ∈ args, a < st.length := (listVarBound_le_iff args st.length).mp (Nat.le_trans (Nat.le_max_right _ _) hVar)
          have hB' : 1 ≤ B + cfg.stepInc * (args.length + 1) := Nat.le_trans hB1 (Nat.le_add_right B _)
          have ht' := envTyped_bump hB1 (Nat.le_add_right B (cfg.stepInc * (args.length + 1))) ht
          have hMkGen : ∀ (as : List FVar), args = as →
              (if Nat.beq as.length cfg.stateArity && checkStateTuple cfg st 0 as then some { dst := d, reg := { kind := .vmState } }
               else if allSmall st as then some { dst := d, reg := AReg.defSmall } else some { dst := d, reg := { kind := .big } }) = some res →
              PureAtomOk cfg w B M H (.mkTuple d args) st env res := fun as hEq hAt => by
            subst hEq; split_ifs at hAt with h1 h2
            · cases hAt; have h1' := Bool.and_eq_true _ _ |>.mp h1
              exact hTrivPost trivial rfl hd rfl rfl (valRegOk_ofKind ⟨args.map env, rfl, by rw [List.length_map]; exact Nat.beq_eq.mp h1'.1, checkStateTuple_sound hB' ht' 0 args hArgsV h1'.2⟩) trivial
            · cases hAt; exact hTrivPost trivial rfl hd rfl rfl (valRegOk_defSmall (allSmall_sound hB' ht' args hArgsV h2)) trivial
            · cases hAt; exact hTrivPost trivial rfl hd rfl rfl (valRegOk_ofKind (k := .big) (map_natOnly_of_envTyped hB' ht' args hArgsV)) trivial
          cases args with
          | nil => exact hMkGen [] rfl hAtom
          | cons a0 rest => cases rest with
            | nil => exact hMkGen [a0] rfl hAtom
            | cons a1 rest2 => cases rest2 with
              | cons a2 rest3 => exact hMkGen (a0 :: a1 :: a2 :: rest3) rfl hAtom
              | nil =>
                  dsimp only at hAtom; have ha0 := hArgsV a0 (List.Mem.head _); have ha1 := hArgsV a1 (List.Mem.tail _ (List.Mem.head _))
                  rw [getReg_eq ha0, getReg_eq ha1] at hAtom; split_ifs at hAtom with h1 h2 h3 h4
                  · cases hAtom; have h1' := Bool.and_eq_true _ _ |>.mp h1; exact hTrivPost trivial rfl hd rfl rfl (valRegOk_ofKind ⟨[env a0, env a1], rfl, (Nat.beq_eq.mp h1'.1).symm, checkStateTuple_sound hB' ht' 0 [a0, a1] hArgsV h1'.2⟩) trivial
                  · cases hAtom; have h2' := Bool.and_eq_true _ _ |>.mp h2
                    exact hTrivPost trivial rfl hd rfl rfl (valRegOk_defSmall ⟨vkindOk_mono hB' (Nat.le_refl _) (Nat.le_refl H) (k2 := .small) h2'.1 (ht'.regsOk a0 ha0).kindOk, vkindOk_mono hB' (Nat.le_refl _) (Nat.le_refl H) (k2 := .small) h2'.2 (ht'.regsOk a1 ha1).kindOk, trivial⟩) trivial
                  · cases hAtom; have h3' := Bool.and_eq_true _ _ |>.mp h3
                    exact hTrivPost trivial rfl hd rfl rfl (valRegOk_ofKind ⟨env a0, env a1, rfl, by have h0 := (ht'.regsOk a0 ha0).kindOk; rw [vkind_eq_of_tag_eq h3'.1] at h0; exact h0, vkindOk_mono hB' (Nat.le_refl _) (Nat.le_refl H) (k2 := .small) h3'.2 (ht'.regsOk a1 ha1).kindOk⟩) trivial
                  · cases hAtom; have h4' := Bool.and_eq_true _ _ |>.mp h4
                    exact hTrivPost trivial rfl hd rfl rfl (valRegOk_ofKind ⟨env a0, env a1, rfl, vkindOk_mono hB' (Nat.le_refl _) (Nat.le_refl H) (k2 := .small) h4'.1 (ht'.regsOk a0 ha0).kindOk, vkindOk_mono hB' (Nat.le_refl _) (Nat.le_refl H) (k2 := .avl) h4'.2 (ht'.regsOk a1 ha1).kindOk⟩) trivial
                  · cases hAtom; exact hTrivPost trivial rfl hd rfl rfl (valRegOk_ofKind (k := .big) (map_natOnly_of_envTyped hB' ht' [a0, a1] hArgsV)) trivial
      | getField d src idx =>
          dsimp only [stepAtom, stepAtomGetField] at hAtom; obtain ⟨hd, hs⟩ := mv2 hVar; rw [getReg_eq hs] at hAtom; cases h1 : env src with
          | tuple vs => cases hg : vs[idx]? with
            | none => dsimp only [evalPureAtom] at hNN; rw [h1] at hNN; dsimp only at hNN; rw [hg] at hNN; exact absurd rfl hNN
            | some v =>
                have hOk := (ht.regsOk src hs).kindOk; cases hk : st.regs[src].kind with
                | roPair =>
                    rw [hk] at hAtom hOk; rcases hOk with ⟨_, _, heq, hkS, htA⟩; rw [h1] at heq; cases heq; by_cases h0 : Nat.beq idx 0 = true
                    · simp only [h0, ↓reduceIte, Option.some.injEq] at hAtom; have hi0 := Nat.beq_eq.mp h0; subst hi0; cases hg; exact hTrivPost trivial hAtom.symm hd (by dsimp only [evalPureAtom]; rw [h1]; rfl) rfl (valRegOk_defSmall (fvalSmall_mono (Nat.le_add_right B _) (Nat.le_refl M) _ hkS)) trivial
                    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hAtom; by_cases h1i : Nat.beq idx 1 = true; { simp only [h1i, ↓reduceIte, Option.some.injEq] at hAtom; have hi1 := Nat.beq_eq.mp h1i; subst hi1; cases hg; exact hTrivPost trivial hAtom.symm hd (by dsimp only [evalPureAtom]; rw [h1]; rfl) rfl (valRegOk_ofKind (avlValOk_mono (Nat.le_add_right B _) (Nat.le_refl H) htA)) trivial }; { simp only [h1i, Bool.false_eq_true, ↓reduceIte] at hAtom; cases hAtom }
                | vmState =>
                    rw [hk] at hAtom hOk; rcases hOk with ⟨_, heq, _, hF⟩; rw [h1] at heq; cases heq; have hElem := fvalStateFields_get hF hg; rw [Nat.zero_add] at hElem; cases hAv : cfg.isAvlField idx with
                    | true => simp only [hAv, ↓reduceIte, Option.some.injEq] at hAtom hElem; exact hTrivPost trivial hAtom.symm hd (by dsimp only [evalPureAtom]; rw [h1]; dsimp only; rw [hg]; rfl) rfl (valRegOk_ofKind (avlValOk_mono (Nat.le_add_right B _) (Nat.le_refl H) hElem)) trivial
                    | false => simp only [hAv, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAtom hElem; exact hTrivPost trivial hAtom.symm hd (by dsimp only [evalPureAtom]; rw [h1]; dsimp only; rw [hg]; rfl) rfl (valRegOk_defSmall (fvalSmall_mono (Nat.le_add_right B _) (Nat.le_refl M) v hElem)) trivial
                | pairVmSmall =>
                    rw [hk] at hAtom hOk; rcases hOk with ⟨_, _, heq, hVs, hS0⟩; rw [h1] at heq; cases heq; by_cases h0 : Nat.beq idx 0 = true
                    · simp only [h0, ↓reduceIte, Option.some.injEq] at hAtom; have hi0 := Nat.beq_eq.mp h0; subst hi0; cases hg; exact hTrivPost trivial hAtom.symm hd (by dsimp only [evalPureAtom]; rw [h1]; rfl) rfl (valRegOk_ofKind (fvalVmState_mono (Nat.le_add_right B _) (Nat.le_refl H) hVs)) trivial
                    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hAtom; by_cases h1i : Nat.beq idx 1 = true; { simp only [h1i, ↓reduceIte, Option.some.injEq] at hAtom; have hi1 := Nat.beq_eq.mp h1i; subst hi1; cases hg; exact hTrivPost trivial hAtom.symm hd (by dsimp only [evalPureAtom]; rw [h1]; rfl) rfl (valRegOk_defSmall (fvalSmall_mono (Nat.le_add_right B _) (Nat.le_refl M) _ hS0)) trivial }; { simp only [h1i, Bool.false_eq_true, ↓reduceIte] at hAtom; cases hAtom }
                | oracleRespPay =>
                    rw [hk] at hAtom hOk; rcases hOk with ⟨_, _, heq, _, hAns⟩; rw [h1] at heq; cases heq; by_cases h1i : Nat.beq idx 1 = true
                    · simp only [h1i, ↓reduceIte, Option.some.injEq] at hAtom; have hi1 := Nat.beq_eq.mp h1i; subst hi1; cases hg; exact hTrivPost trivial hAtom.symm hd (by dsimp only [evalPureAtom]; rw [h1]; rfl) rfl (valRegOk_defSmall (fvalSmall_mono (Nat.le_add_right B _) (Nat.le_refl M) _ hAns)) trivial
                    · simp only [h1i, Bool.false_eq_true, ↓reduceIte] at hAtom; cases hAtom
                | tag0Unit | tagNzSmall | small =>
                    rw [hk] at hAtom; cases hAtom; have hSm : FValSmallList B M vs := by have h0 := vkindOk_mono hB1 (Nat.le_refl B) (Nat.le_refl H) (k2 := .small) (by rw [hk]; rfl) hOk; rw [h1] at h0; exact h0
                    exact hTrivPost trivial rfl hd (by dsimp only [evalPureAtom]; rw [h1]; dsimp only; rw [hg]; rfl) rfl (valRegOk_defSmall (fvalSmall_mono (Nat.le_add_right B _) (Nat.le_refl M) v (fvalSmallList_get hSm hg))) trivial
                | plus1 | avl | tag0PairVm | taggedPairVm | resumeRet | oracleResp2 | oracleResp1 | big => rw [hk] at hAtom; cases hAtom
          | _ => dsimp only [evalPureAtom] at hNN; rw [h1] at hNN; exact absurd rfl hNN
      | setField d src idx val =>
          dsimp only [stepAtom, stepAtomSetField] at hAtom; obtain ⟨hd, hs, hv⟩ := mv3 hVar; rw [getReg_eq hs, getReg_eq hv] at hAtom; cases h1 : env src with
          | tuple vs =>
              by_cases hlt : idx < vs.length
              · have hOk := (ht.regsOk src hs).kindOk; cases hk : st.regs[src].kind with
                | vmState =>
                    rw [hk] at hAtom hOk; rcases hOk with ⟨_, heq, hlen, hF⟩; rw [h1] at heq; cases heq; have hF' := fvalStateFields_mono (Nat.le_add_right B (cfg.stepInc * 1)) (Nat.le_refl H) 0 vs hF; cases hAv : cfg.isAvlField idx with
                    | true => simp only [hAv, ↓reduceIte] at hAtom; by_cases hva : st.regs[val].kind.isAvl = true; { simp only [hva, ↓reduceIte, Option.some.injEq] at hAtom; have hValA := vkindOk_mono hB1 (Nat.le_add_right B (cfg.stepInc * 1)) (Nat.le_refl H) (k2 := .avl) hva (ht.regsOk val hv).kindOk; exact hTrivPost trivial hAtom.symm hd (by dsimp only [evalPureAtom]; rw [h1]; dsimp only; simp only [hlt, ↓reduceIte]; rfl) rfl (valRegOk_ofKind ⟨vs.set idx (env val), rfl, by simp [hlen], fvalStateFields_set hF' (by rw [Nat.zero_add, hAv]; exact hValA)⟩) trivial }; { simp only [hva, Bool.false_eq_true, ↓reduceIte] at hAtom; cases hAtom }
                    | false => simp only [hAv, Bool.false_eq_true, ↓reduceIte] at hAtom; by_cases hvs : st.regs[val].kind.isSmall = true; { simp only [hvs, ↓reduceIte, Option.some.injEq] at hAtom; have hValS := vkindOk_mono hB1 (Nat.le_add_right B (cfg.stepInc * 1)) (Nat.le_refl H) (k2 := .small) hvs (ht.regsOk val hv).kindOk; exact hTrivPost trivial hAtom.symm hd (by dsimp only [evalPureAtom]; rw [h1]; dsimp only; simp only [hlt, ↓reduceIte]; rfl) rfl (valRegOk_ofKind ⟨vs.set idx (env val), rfl, by simp [hlen], fvalStateFields_set hF' (by rw [Nat.zero_add, hAv]; exact hValS)⟩) trivial }; { simp only [hvs, Bool.false_eq_true, ↓reduceIte] at hAtom; cases hAtom }
                | tag0Unit | tagNzSmall | small =>
                    rw [hk] at hAtom; by_cases hvs : st.regs[val].kind.isSmall = true
                    · simp only [hvs, ↓reduceIte, Option.some.injEq] at hAtom; have hSm : FValSmallList B M vs := by have h0 := vkindOk_mono hB1 (Nat.le_refl B) (Nat.le_refl H) (k2 := .small) (by rw [hk]; rfl) hOk; rw [h1] at h0; exact h0
                      exact hTrivPost (val := .tuple (vs.set idx (env val))) trivial hAtom.symm hd (by dsimp only [evalPureAtom]; rw [h1]; dsimp only; simp only [hlt, ↓reduceIte]; rfl) rfl (valRegOk_defSmall (fvalSmallList_mono (Nat.le_add_right B _) (Nat.le_refl M) _ (fvalSmallList_set hSm (vkindOk_mono hB1 (Nat.le_refl B) (Nat.le_refl H) (k2 := .small) hvs (ht.regsOk val hv).kindOk)))) trivial
                    · simp only [hvs, Bool.false_eq_true, ↓reduceIte] at hAtom; cases hAtom
                | plus1 | avl | roPair | pairVmSmall | tag0PairVm | taggedPairVm | resumeRet | oracleResp2 | oracleResp1 | oracleRespPay | big => rw [hk] at hAtom; cases hAtom
              · dsimp only [evalPureAtom] at hNN; rw [h1] at hNN; dsimp only at hNN; simp only [hlt, ↓reduceIte] at hNN; exact absurd rfl hNN
          | _ => dsimp only [evalPureAtom] at hNN; rw [h1] at hNN; exact absurd rfl hNN
      | natOp d op a b =>
          dsimp only [stepAtom, stepAtomNatOp] at hAtom; obtain ⟨hd, ha, hb⟩ := mv3 hVar; rw [getReg_eq ha, getReg_eq hb] at hAtom; cases h1 : env a with
          | nat va => cases h2 : env b with
            | nat vb =>
                have hvaB : va ≤ B := by have h0 := vkindOk_to_natOnly hB1 (ht.regsOk a ha).kindOk; rw [h1] at h0; exact h0
                have hvbB : vb ≤ B := by have h0 := vkindOk_to_natOnly hB1 (ht.regsOk b hb).kindOk; rw [h2] at h0; exact h0
                have hS1 : 1 ≤ S_lim := hLim (Function.update env d (op.eval va vb)) { steps := 1, heap := 2 } (by simp only [evalPureAtom, h1, h2])
                have hNatPost : ∀ {aR : AReg} {u : RefUpd}, res = { dst := d, reg := aR, ref := u } → (op.eval va vb).fitsW w →
                    ValRegOk cfg (B + cfg.stepInc * 1) M H aR (op.eval va vb) → RefUpdOk cfg env (op.eval va vb) u → PureAtomOk cfg w B M H (.natOp d op a b) st env res :=
                  fun hR hF hV hU => ⟨fun _ _ fuel _ => by cases fuel <;> simp only [FExecSafe, h1, h2] <;> exact hF,
                    fun _ _ hm => by simp only [evalPureAtom, h1, h2, Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩; subst hR; exact ⟨rfl, rfl, envTyped_setReg (envTyped_bump hB1 (Nat.le_add_right B _) ht) hd hV hU⟩⟩
                have hSubLike : ∀ (f : Nat → Nat → Nat), (∀ x y, f x y ≤ x) → op.eval va vb = .nat (f va vb) →
                    res = { dst := d, reg := { kind := .small, natLeM := st.regs[a].natLeM } } → PureAtomOk cfg w B M H (.natOp d op a b) st env res := fun f hf hEv hR => by
                  have hLe : f va vb ≤ B := Nat.le_trans (hf va vb) hvaB
                  exact hNatPost hR (by rw [hEv]; exact Nat.lt_of_le_of_lt hLe hBw) (by rw [hEv]; exact valRegOk_natLeM (Nat.le_trans hLe (Nat.le_add_right B _)) (fun hnm => by
                    obtain ⟨_, hm, hmM⟩ := (ht.regsOk a ha).natLeMOk hnm; rw [h1] at hm; cases hm; exact Nat.le_trans (hf va vb) hmM)) trivial
                cases op with
                | eq =>
                    cases hAtom
                    have hTagCmp : ∀ (flag : Bool) (t0 : Nat), (flag = true → env b = .nat t0) →
                        let r := (match lookupPair st.tagOf a, flag with | some y, true => some y | _, _ => none)
                        ∀ x, r = some x → FBinOp.eq.eval va vb = .bool true → ∃ p, env x = .tagged t0 p := by
                      intro flag t0 hfl r x hx hEq; dsimp only [r] at hx; cases hto : lookupPair st.tagOf a with
                      | none => rw [hto] at hx; cases hx
                      | some y => cases flag with
                        | false => rw [hto] at hx; cases hx
                        | true =>
                            rw [hto] at hx; cases hx; obtain ⟨t, p, hy, hta⟩ := ht.tagOfOk a x (lookupPair_mem hto)
                            have hvbt := hfl rfl; rw [h1] at hta; cases hta; rw [h2] at hvbt; cases hvbt
                            simp only [FBinOp.eval, FVal.bool.injEq, decide_eq_true_eq] at hEq; exact ⟨p, hEq ▸ hy⟩
                    exact hNatPost rfl trivial (valRegOk_defSmall trivial) ⟨hTagCmp _ 0 (ht.regsOk b hb).isZeroOk, hTagCmp _ cfg.bytesTag (ht.regsOk b hb).isBytesTagOk⟩
                | lt | le => cases hAtom; exact hNatPost rfl trivial (valRegOk_defSmall trivial) trivial
                | sub => cases hAtom; exact hSubLike (· - ·) Nat.sub_le rfl rfl
                | mod => cases hAtom; exact hSubLike (· % ·) Nat.mod_le rfl rfl
                | div => cases hAtom; exact hSubLike (· / ·) Nat.div_le_self rfl rfl
                | add =>
                    have hAddSmall : (st.regs[a].smallNat || st.regs[b].smallNat) = true → res = { dst := d, reg := AReg.defSmall } → PureAtomOk cfg w B M H (.natOp d .add a b) st env res := fun hsm hRes => by
                      have hLe : va + vb ≤ B + cfg.stepInc * 1 := by
                        rw [Nat.mul_one]; rcases Bool.or_eq_true _ _ |>.mp hsm with hA | hB'
                        · obtain ⟨_, hm, hmS⟩ := (ht.regsOk a ha).smallNatOk hA; rw [h1] at hm; cases hm; rw [Nat.add_comm]; exact Nat.add_le_add hvbB (Nat.le_trans hmS (Nat.le_max_right 1 _))
                        · obtain ⟨_, hm, hmS⟩ := (ht.regsOk b hb).smallNatOk hB'; rw [h2] at hm; cases hm; exact Nat.add_le_add hvaB (Nat.le_trans hmS (Nat.le_max_right 1 _))
                      exact hNatPost hRes (Nat.lt_of_le_of_lt hLe (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hS1) B) (Nat.le_add_right _ 6)) hFit)) (valRegOk_defSmall hLe) trivial
                    have hFallback : (if st.regs[a].smallNat || st.regs[b].smallNat then some { dst := d, reg := AReg.defSmall } else none) = some res → PureAtomOk cfg w B M H (.natOp d .add a b) st env res := fun hAt => by
                      by_cases hsm : (st.regs[a].smallNat || st.regs[b].smallNat) = true
                      · simp only [hsm, ↓reduceIte, Option.some.injEq] at hAt; exact hAddSmall hsm hAt.symm
                      · simp only [hsm, Bool.false_eq_true, ↓reduceIte] at hAt; cases hAt
                    cases hla : st.regs[a].linCap with
                    | none => rw [hla] at hAtom; exact hFallback hAtom
                    | some p1 => cases hlb : st.regs[b].linCap with
                      | none => rw [hla, hlb] at hAtom; exact hFallback hAtom
                      | some p2 =>
                          rcases p1 with ⟨a1, b1⟩; rcases p2 with ⟨a2, b2⟩; rw [hla, hlb] at hAtom; dsimp only at hAtom
                          by_cases hbd : (Nat.ble (a1 + a2) cfg.maxLinA && Nat.ble (b1 + b2) cfg.maxLinB) = true
                          · simp only [hbd, ↓reduceIte, Option.some.injEq] at hAtom; have hbd' := Bool.and_eq_true _ _ |>.mp hbd
                            obtain ⟨_, hm1, hle1⟩ := (ht.regsOk a ha).linCapOk a1 b1 hla; obtain ⟨_, hm2, hle2⟩ := (ht.regsOk b hb).linCapOk a2 b2 hlb
                            rw [h1] at hm1; cases hm1; rw [h2] at hm2; cases hm2
                            have hSum : va + vb ≤ (a1 + a2) * (M + 1) + (b1 + b2) := by rw [Nat.add_mul, Nat.add_add_add_comm]; exact Nat.add_le_add hle1 hle2
                            have hSumB : va + vb ≤ B := Nat.le_trans hSum (Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right (M + 1) (Nat.ble_eq.mp hbd'.1)) (Nat.ble_eq.mp hbd'.2)) hBp.2.2.2.2.2)
                            exact hNatPost hAtom.symm (Nat.lt_of_le_of_lt hSumB hBw) (valRegOk_linCap (Nat.le_trans hSumB (Nat.le_add_right B _)) hSum) trivial
                          · simp only [hbd, Bool.false_eq_true, ↓reduceIte] at hAtom; exact hFallback hAtom
                | mul =>
                    have hMulOk : ∀ {c a0 b0 : Nat}, va * vb ≤ (c * a0) * (M + 1) + c * b0 → Nat.ble (c * a0) cfg.maxLinA = true → Nat.ble (c * b0) cfg.maxLinB = true →
                        res = { dst := d, reg := { kind := .small, linCap := some (c * a0, c * b0) } } → PureAtomOk cfg w B M H (.natOp d .mul a b) st env res := fun hProd hca hcb hRes => by
                      have hProdB : va * vb ≤ B := Nat.le_trans hProd (Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right (M + 1) (Nat.ble_eq.mp hca)) (Nat.ble_eq.mp hcb)) hBp.2.2.2.2.2)
                      exact hNatPost hRes (Nat.lt_of_le_of_lt hProdB hBw) (valRegOk_linCap (Nat.le_trans hProdB (Nat.le_add_right B _)) hProd) trivial
                    cases hla : st.regs[a].linCap with
                    | none => rw [hla] at hAtom; cases hAtom
                    | some p1 => rcases p1 with ⟨a1, b1⟩; cases hlb : st.regs[b].linCap with
                      | none => rw [hla, hlb] at hAtom; cases a1 <;> (dsimp only at hAtom; cases hAtom)
                      | some p2 =>
                          rcases p2 with ⟨a2, b2⟩; rw [hla, hlb] at hAtom
                          obtain ⟨_, hm1, hle1⟩ := (ht.regsOk a ha).linCapOk a1 b1 hla; obtain ⟨_, hm2, hle2⟩ := (ht.regsOk b hb).linCapOk a2 b2 hlb
                          rw [h1] at hm1; cases hm1; rw [h2] at hm2; cases hm2
                          cases a1 with
                          | zero =>
                              dsimp only at hAtom; by_cases hbd : (Nat.ble (b1 * a2) cfg.maxLinA && Nat.ble (b1 * b2) cfg.maxLinB) = true
                              · simp only [hbd, ↓reduceIte, Option.some.injEq] at hAtom; have hbd' := Bool.and_eq_true _ _ |>.mp hbd
                                have hP : va * vb ≤ (b1 * a2) * (M + 1) + b1 * b2 := by
                                  calc va * vb ≤ b1 * (a2 * (M + 1) + b2) := Nat.mul_le_mul (by simpa using hle1) hle2
                                    _ = b1 * (a2 * (M + 1)) + b1 * b2 := Nat.mul_add _ _ _
                                    _ = (b1 * a2) * (M + 1) + b1 * b2 := by rw [Nat.mul_assoc]
                                exact hMulOk hP hbd'.1 hbd'.2 hAtom.symm
                              · simp only [hbd, Bool.false_eq_true, ↓reduceIte] at hAtom; cases hAtom
                          | succ a1' => cases a2 with
                            | zero =>
                                dsimp only at hAtom; by_cases hbd : (Nat.ble ((a1' + 1) * b2) cfg.maxLinA && Nat.ble (b1 * b2) cfg.maxLinB) = true
                                · simp only [hbd, ↓reduceIte, Option.some.injEq] at hAtom; have hbd' := Bool.and_eq_true _ _ |>.mp hbd
                                  have hP : va * vb ≤ (b2 * (a1' + 1)) * (M + 1) + b2 * b1 := by
                                    calc va * vb ≤ (a1'.succ * (M + 1) + b1) * b2 := Nat.mul_le_mul hle1 (by simpa using hle2)
                                      _ = b2 * ((a1' + 1) * (M + 1) + b1) := Nat.mul_comm _ _
                                      _ = b2 * ((a1' + 1) * (M + 1)) + b2 * b1 := Nat.mul_add _ _ _
                                      _ = (b2 * (a1' + 1)) * (M + 1) + b2 * b1 := by rw [Nat.mul_assoc]
                                  rw [Nat.mul_comm (a1' + 1) b2, Nat.mul_comm b1 b2] at hAtom hbd'; exact hMulOk hP hbd'.1 hbd'.2 hAtom.symm
                                · simp only [hbd, Bool.false_eq_true, ↓reduceIte] at hAtom; cases hAtom
                            | succ _ => dsimp only at hAtom; cases hAtom
                | bitAnd | bitOr | bitXor | shl | shr => cases hAtom
            | _ => dsimp only [evalPureAtom] at hNN; rw [h1, h2] at hNN; exact absurd rfl hNN
          | _ => dsimp only [evalPureAtom] at hNN; rw [h1] at hNN; exact absurd rfl hNN

/-! ### 4B. Full Statement Soundness (`evalFStmt_stepStmt_sound`) & Lifting Theorems -/

/-- Postcondition bundle for `evalFStmt_stepStmt_sound`. -/
structure StepOk {ιW : Type} {W : OracleSpec ιW} (cfg : StaticCfg) (w M stepPerQ bulkPerQ heapPerQ fuel callDepth B H : Nat)
    (oh0 oh1 : OracleHandler W) (p : FProg) (s : FStmt) (st' : AState) (ro ro' : Nat) (env : FEnv) : Prop where
  safe : FExecSafe w oh1 p fuel callDepth s env
  eqMap : evalFStmt oh1 p fuel s env = mapAddQ stepPerQ bulkPerQ heapPerQ <$> evalFStmt oh0 p fuel s env
  post : ∀ e' c0, some (e', c0) ∈ support (evalFStmt oh0 p fuel s env) → EnvTyped cfg (B + cfg.stepInc * c0.steps) M (H + (ro - ro')) st' e'

private theorem needCallDepth_le_of_ro_zero (H ro d : Nat) : d ≤ needCallDepth H ro d := by
  dsimp only [needCallDepth]; split_ifs; { exact Nat.le_refl d }; { exact Nat.le_add_left d _ }
private theorem needCallDepth_seq {H ro0 ro1 d : Nat} (hle : ro1 ≤ ro0) : needCallDepth (H + (ro0 - ro1)) ro1 d ≤ needCallDepth H ro0 d := by
  cases ro1 with
  | zero => exact needCallDepth_le_of_ro_zero H ro0 d
  | succ k => cases ro0 with
    | zero => exact absurd hle (Nat.not_le_of_gt (Nat.succ_pos k))
    | succ m => simp only [needCallDepth, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.add_sub_add_right]; rw [Nat.add_assoc H (m - k) k, Nat.sub_add_cancel (Nat.le_of_succ_le_succ hle)]
private theorem needCallDepth_call {H ro u dCallee dCaller : Nat} (hu : u ≤ ro) (hd : dCallee + 1 ≤ dCaller) : needCallDepth H u dCallee + 1 ≤ needCallDepth H ro dCaller := by
  cases u with
  | zero => simp only [needCallDepth, ↓reduceIte]; exact Nat.le_trans hd (needCallDepth_le_of_ro_zero H ro dCaller)
  | succ k => cases ro with
    | zero => exact absurd hu (Nat.not_le_of_gt (Nat.succ_pos k))
    | succ m => simp only [needCallDepth, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; rw [Nat.add_assoc (H + k) dCallee 1]; exact Nat.add_le_add (Nat.add_le_add_left (Nat.le_of_succ_le_succ hu) H) hd
private theorem step_inc_add {B k c1 c2 : Nat} : B + k * c1 + k * c2 ≤ B + k * (c1 + c2) := by rw [Nat.mul_add, Nat.add_assoc]
private theorem step_inc_add1 {B k c1 c2 : Nat} : B + k * c1 + k * c2 ≤ B + k * (1 + c1 + c2) := by rw [Nat.mul_add, Nat.mul_add, Nat.add_assoc]; exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.le_add_left _ _) _) B
private theorem fit_sub_step {B k c S w : Nat} (hc : c ≤ S) (h : B + k * S + 6 < 2 ^ w) : B + k * c + k * (S - c) + 6 < 2 ^ w := by rw [Nat.add_assoc B, ← Nat.mul_add, Nat.add_sub_of_le hc]; exact h
private theorem stmtRefines_seq_inv {cfg : StaticCfg} {B0 : Nat} {s0 s1 s2 : FStmt} (h : StmtRefines cfg B0 s0 (.seq s1 s2)) : ∃ s01 s02, s0 = .seq s01 s02 ∧ StmtRefines cfg B0 s01 s1 ∧ StmtRefines cfg B0 s02 s2 := by
  cases h with | refl => exact ⟨s1, s2, rfl, .refl s1, .refl s2⟩ | seq h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
private theorem stmtRefines_ifTrue_inv {cfg : StaticCfg} {B0 : Nat} {s0 sT sE : FStmt} {c : FVar} (h : StmtRefines cfg B0 s0 (.ifTrue c sT sE)) : ∃ s0T s0E, s0 = .ifTrue c s0T s0E ∧ StmtRefines cfg B0 s0T sT ∧ StmtRefines cfg B0 s0E sE := by
  cases h with | refl => exact ⟨sT, sE, rfl, .refl sT, .refl sE⟩ | ifTrue _ hT hE => exact ⟨_, _, rfl, hT, hE⟩
private theorem nat_sub_add_eq_sub_sub_rev {a b c : Nat} (h1 : c ≤ b) (h2 : b ≤ a) : a - b + (b - c) = a - c :=
  Nat.eq_sub_of_add_eq (by rw [Nat.add_assoc, Nat.sub_add_cancel h1, Nat.sub_add_cancel h2])

private theorem initAState_envTyped {cfg : StaticCfg} {B M H fnId : Nat} {fn0 fn : FFunc} {argVals : List FVal}
    (hAr0 : fn0.arity = fn.arity) (hAr : argVals.length = fn.arity)
    (hArgs : ∀ i (hi : i < argVals.length), ValRegOk cfg B M H (cfg.effFnArgReg fnId i) argVals[i]) :
    EnvTyped cfg B M H (initAState cfg fnId fn0) (mkCalleeEnv argVals) := by
  refine ⟨fun i hi => ?_, (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  change i < (initAState cfg fnId fn0).length at hi; rw [initAState_length] at hi
  rw [initAState_getElem cfg fnId fn0 hi]; split_ifs with hiAr
  · have hiArgs : i < argVals.length := hAr.symm ▸ hAr0 ▸ hiAr
    rw [show mkCalleeEnv argVals i = argVals[i] by simp [mkCalleeEnv, hiArgs]]; exact hArgs i hiArgs
  · rw [show mkCalleeEnv argVals i = .unit by simp [mkCalleeEnv, List.getD_eq_getElem?_getD, show argVals.length ≤ i by rw [hAr, ← hAr0]; exact Nat.le_of_not_lt hiAr]]
    exact valRegOk_defSmall trivial

private theorem evalFStmt_stepStmt_pureAtom {ιW : Type} {W : OracleSpec ιW} {cfg : StaticCfg} {w B0 M stepPerQ bulkPerQ heapPerQ fuel callerDepth callDepth B H S_lim ro ro' : Nat}
    {oh0 oh1 : OracleHandler W} {p : FProg} {s0 s : FStmt} {st st' : AState} {env : FEnv}
    (hMinM : cfg.minM ≤ M) (hMinB0 : cfg.minB0 M ≤ B0) (hB0 : B0 ≤ B) (hVar : s.maxVar ≤ st.length) (hRef : StmtRefines cfg B0 s0 s)
    (hPure0 : ∀ (e : FEnv), evalFStmt oh0 p fuel s e = pure (evalPureAtom s e)) (hPure1 : ∀ (e : FEnv), evalFStmt oh1 p fuel s e = pure (evalPureAtom s e))
    (hSt : stepStmtAtom cfg callerDepth s0 st ro = some (st', ro')) (ht : EnvTyped cfg B M H st env) (hFit : B + cfg.stepInc * S_lim + 6 < 2 ^ w)
    (hNN : none ∉ support (evalFStmt oh0 p fuel s env)) (hLim : ∀ e' c0, some (e', c0) ∈ support (evalFStmt oh0 p fuel s env) → c0.steps ≤ S_lim) :
    StepOk cfg w M stepPerQ bulkPerQ heapPerQ fuel callDepth B H oh0 oh1 p s st' ro ro' env := by
  dsimp only [stepStmtAtom] at hSt; cases ha : stepAtom cfg callerDepth s0 st ro with
  | none => rw [ha] at hSt; cases hSt
  | some r =>
      rw [ha] at hSt; cases hSt
      have hNNp : evalPureAtom s env ≠ none := fun hEq => hNN (by rw [hPure0, hEq]; simp)
      obtain ⟨hSf, hPost⟩ := evalPureAtom_stepAtom_sound hMinM hMinB0 hB0 hVar hRef ha ht hFit hNNp fun e' c he => hLim e' c (by rw [hPure0, he]; simp)
      cases hEv : evalPureAtom s env with
      | none => exact absurd hEv hNNp
      | some ec =>
          obtain ⟨hq, hro, hET⟩ := hPost ec.1 ec.2 hEv
          refine ⟨hSf oh1 p fuel callDepth, by rw [hPure1, hPure0, hEv]; simp [mapAddQ, addQCost_noQ stepPerQ bulkPerQ heapPerQ hq], fun _ _ hm => ?_⟩
          rw [hPure0, hEv, mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩; rw [hro, Nat.sub_zero, Nat.sub_self, Nat.add_zero]; exact hET

private def isPureAtomStmt : FStmt → Bool
  | .skip | .seq .. | .ifTrue .. | .whileTrue .. | .call .. | .randBytes .. | .oracle .. => false | _ => true
private theorem pureAtom_eval {ι : Type} {W : OracleSpec ι} (o : OracleHandler W) (p : FProg) (fuel : Nat) :
    ∀ {s : FStmt} (env : FEnv), isPureAtomStmt s = true → evalFStmt o p fuel s env = pure (evalPureAtom s env) := by
  intro s env hs; cases s <;> first | exact absurd hs Bool.noConfusion | (cases fuel <;> rfl)
private theorem pureAtom_stepStmt {cfg : StaticCfg} {d : Nat} :
    ∀ {s : FStmt} {st : AState} {ro : Nat}, isPureAtomStmt s = true → stepStmt cfg d s st ro = stepStmtAtom cfg d s st ro := by
  intro s st ro hs; cases s <;> first | exact absurd hs Bool.noConfusion | rfl
private theorem pureAtom_refines {cfg : StaticCfg} {B0 : Nat} {s0 s : FStmt} (h : StmtRefines cfg B0 s0 s) (hs : isPureAtomStmt s = true) : isPureAtomStmt s0 = true := by
  cases h <;> exact hs

private theorem evalFStmt_stepStmt_step {ιW : Type} {W : OracleSpec ιW} {cfg : StaticCfg} {w B0 M stepPerQ bulkPerQ heapPerQ : Nat}
    {oh0 oh1 : OracleHandler W} {p : FProg} (hProg : ProgStaticOk cfg w B0 M stepPerQ bulkPerQ heapPerQ oh0 oh1 p) (fuel : Nat)
    (hWhile : ∀ callerDepth callDepth B H S_lim c b0 b st st' ro ro' env,
      B0 ≤ B → (FStmt.whileTrue c b).maxVar ≤ st.length → StmtRefines cfg B0 (.whileTrue c b0) (.whileTrue c b) → stepStmt cfg callerDepth (.whileTrue c b0) st ro = some (st', ro') →
      EnvTyped cfg B M H st env → needCallDepth H ro callerDepth ≤ callDepth → B + cfg.stepInc * S_lim + 6 < 2 ^ w → none ∉ support (evalFStmt oh0 p fuel (.whileTrue c b) env) →
      (∀ e' c0, some (e', c0) ∈ support (evalFStmt oh0 p fuel (.whileTrue c b) env) → c0.steps ≤ S_lim) → StepOk cfg w M stepPerQ bulkPerQ heapPerQ fuel callDepth B H oh0 oh1 p (.whileTrue c b) st' ro ro' env)
    (hCall : ∀ callerDepth callDepth B H S_lim d fnId args st st' ro ro' env,
      B0 ≤ B → (FStmt.call d fnId args).maxVar ≤ st.length → stepStmt cfg callerDepth (.call d fnId args) st ro = some (st', ro') → EnvTyped cfg B M H st env →
      needCallDepth H ro callerDepth ≤ callDepth → B + cfg.stepInc * S_lim + 6 < 2 ^ w → none ∉ support (evalFStmt oh0 p fuel (.call d fnId args) env) →
      (∀ e' c0, some (e', c0) ∈ support (evalFStmt oh0 p fuel (.call d fnId args) env) → c0.steps ≤ S_lim) → StepOk cfg w M stepPerQ bulkPerQ heapPerQ fuel callDepth B H oh0 oh1 p (.call d fnId args) st' ro ro' env) :
    ∀ (s s0 : FStmt) (callerDepth callDepth B H S_lim : Nat) (st st' : AState) (ro ro' : Nat) (env : FEnv),
      B0 ≤ B → s.maxVar ≤ st.length → StmtRefines cfg B0 s0 s → stepStmt cfg callerDepth s0 st ro = some (st', ro') → EnvTyped cfg B M H st env →
      needCallDepth H ro callerDepth ≤ callDepth → B + cfg.stepInc * S_lim + 6 < 2 ^ w → none ∉ support (evalFStmt oh0 p fuel s env) →
      (∀ e' c0, some (e', c0) ∈ support (evalFStmt oh0 p fuel s env) → c0.steps ≤ S_lim) → StepOk cfg w M stepPerQ bulkPerQ heapPerQ fuel callDepth B H oh0 oh1 p s st' ro ro' env := by
  have hPure : ∀ (s s0 : FStmt) (callerDepth callDepth B H S_lim : Nat) (st st' : AState) (ro ro' : Nat) (env : FEnv),
      isPureAtomStmt s = true → B0 ≤ B → s.maxVar ≤ st.length → StmtRefines cfg B0 s0 s → stepStmt cfg callerDepth s0 st ro = some (st', ro') →
      EnvTyped cfg B M H st env → needCallDepth H ro callerDepth ≤ callDepth → B + cfg.stepInc * S_lim + 6 < 2 ^ w →
      none ∉ support (evalFStmt oh0 p fuel s env) → (∀ e' c0, some (e', c0) ∈ support (evalFStmt oh0 p fuel s env) → c0.steps ≤ S_lim) →
      StepOk cfg w M stepPerQ bulkPerQ heapPerQ fuel callDepth B H oh0 oh1 p s st' ro ro' env :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ hs hB0 hVar hRef hSt ht _ hFit hNN hLim =>
      evalFStmt_stepStmt_pureAtom hProg.minM hProg.minB0 hB0 hVar hRef (fun e => pureAtom_eval oh0 p fuel e hs) (fun e => pureAtom_eval oh1 p fuel e hs) (pureAtom_stepStmt (pureAtom_refines hRef hs) ▸ hSt) ht hFit hNN hLim
  intro s; induction s with
  | skip =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ hRef hSt ht _ _ _ _; cases hRef; cases hSt
      exact ⟨fExecSafe_triv trivial, by rw [evalFStmt_skip, evalFStmt_skip]; simp [mapAddQ, addQCost_zero], fun _ _ hm => by rw [evalFStmt_skip, mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩; simpa using ht⟩
  | seq s1 s2 ih1 ih2 =>
      intro s0 callerDepth callDepth B H S_lim st st' ro ro' env hB0 hVar hRef hSt ht hCD hFit hNN hLim
      obtain ⟨s01, s02, rfl, hR1, hR2⟩ := stmtRefines_seq_inv hRef; rw [stepStmt_seq] at hSt
      cases hSt1 : stepStmt cfg callerDepth s01 st ro with
      | none => rw [hSt1] at hSt; cases hSt
      | some p1 =>
          rcases p1 with ⟨st1, ro1⟩; rw [hSt1] at hSt
          have hp1 := stepStmt_props cfg callerDepth s01 st st1 ro ro1 hSt1; have hp2 := stepStmt_props cfg callerDepth s02 st1 st' ro1 ro' hSt
          rw [evalFStmt_seq] at hNN hLim
          have hLim1 : ∀ e1 c1, some (e1, c1) ∈ support (evalFStmt oh0 p fuel s1 env) → c1.steps ≤ S_lim := fun e1 c1 hm1 => by
            have hNN2 := noNone_of_fOptMap (noNone_of_fOptBind_right hNN hm1)
            obtain ⟨x, hx⟩ := support_nonempty_of_rangeNE hProg.rangeNE (evalFStmt oh0 p fuel s2 e1)
            cases x with | none => exact absurd hx hNN2 | some ec2 => exact Nat.le_trans (Nat.le_add_right _ _) (hLim ec2.1 (c1 + ec2.2) (mem_support_fOptBind_fOptMap (f := (· + ·)) hm1 hx))
          obtain ⟨hSf1, hEq1, hPost1⟩ := ih1 s01 callerDepth callDepth B H S_lim st st1 ro ro1 env hB0 (Nat.le_trans (Nat.le_max_left _ _) hVar) hR1 hSt1 ht hCD hFit (noNone_of_fOptBind_left hNN) hLim1
          have hStep2 : ∀ e1 c1, some (e1, c1) ∈ support (evalFStmt oh0 p fuel s1 env) → StepOk cfg w M stepPerQ bulkPerQ heapPerQ fuel callDepth (B + cfg.stepInc * c1.steps) (H + (ro - ro1)) oh0 oh1 p s2 st' ro1 ro' e1 := fun e1 c1 hm1 =>
            ih2 s02 callerDepth callDepth (B + cfg.stepInc * c1.steps) (H + (ro - ro1)) (S_lim - c1.steps) st1 st' ro1 ro' e1 (Nat.le_trans hB0 (Nat.le_add_right B _)) (hp1.1.symm ▸ Nat.le_trans (Nat.le_max_right _ _) hVar)
              hR2 hSt (hPost1 e1 c1 hm1) (Nat.le_trans (needCallDepth_seq hp1.2) hCD) (fit_sub_step (hLim1 e1 c1 hm1) hFit) (noNone_of_fOptMap (noNone_of_fOptBind_right hNN hm1))
              (fun e2 c2 hm2 => Nat.le_sub_of_add_le' (hLim e2 (c1 + c2) (mem_support_fOptBind_fOptMap (f := (· + ·)) hm1 hm2)))
          refine ⟨by rw [FExecSafe]; exact ⟨hSf1, fun _ _ hm1 => by rw [hEq1, mem_support_map_iff] at hm1; rcases hm1 with ⟨x, hx, hEq⟩; cases x with | none => cases hEq | some ec1 => simp only [mapAddQ, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEq; exact hEq.1 ▸ (hStep2 ec1.1 ec1.2 hx).safe⟩,
            by rw [evalFStmt_seq, evalFStmt_seq, hEq1]; exact fOptBind_mapAddQ_zero stepPerQ bulkPerQ heapPerQ _ _ _ fun e1 c1 hm1 => (hStep2 e1 c1 hm1).eqMap,
            fun _ _ hm => by
              rw [evalFStmt_seq] at hm; obtain ⟨ec1, hx, h2m⟩ := mem_support_fOptBind_some hm; obtain ⟨ec2, hy, h3m⟩ := mem_support_fOptMap_some h2m; cases h3m
              exact envTyped_mono (Nat.le_trans (minB0_props (Nat.le_trans hProg.minB0 hB0)).1 (Nat.le_trans (Nat.le_add_right B _) (Nat.le_add_right _ _))) step_inc_add (by rw [Nat.add_assoc, nat_sub_add_eq_sub_sub_rev hp2.2 hp1.2]) (leState_refl st') ((hStep2 ec1.1 ec1.2 hx).post ec2.1 ec2.2 hy)⟩
  | ifTrue c sT sE ihT ihE =>
      intro s0 callerDepth callDepth B H S_lim st st' ro ro' env hB0 hVar hRef hSt ht hCD hFit hNN hLim
      obtain ⟨s0T, s0E, rfl, hRT, hRE⟩ := stmtRefines_ifTrue_inv hRef; rw [stepStmt_ifTrue] at hSt
      cases hT : stepStmt cfg callerDepth s0T (refineIfTrue st c) ro with
      | none => rw [hT] at hSt; cases hSt
      | some p1 => cases hE : stepStmt cfg callerDepth s0E st ro with
        | none => rw [hT, hE] at hSt; cases hSt
        | some p2 =>
            rw [hT, hE] at hSt; cases hSt
            have hp1 := stepStmt_props cfg callerDepth s0T (refineIfTrue st c) p1.1 ro p1.2 hT; have hp2 := stepStmt_props cfg callerDepth s0E st p2.1 ro p2.2 hE
            have hLenEq : p1.1.length = p2.1.length := by rw [hp1.1, refineIfTrue_length, hp2.1]
            have hVarB : max sT.maxVar sE.maxVar ≤ st.length := Nat.le_trans (Nat.le_max_right _ _) hVar
            have hIfBr : ∀ {sBr : FStmt} {stBr : AState} {roBr : Nat},
                (∀ (o : OracleHandler W), evalFStmt o p fuel (.ifTrue c sT sE) env = fOptMap (fun (env', c') => (env', ({ steps := 1 } : FCost) + c')) (evalFStmt o p fuel sBr env)) →
                (FExecSafe w oh1 p fuel callDepth sBr env → FExecSafe w oh1 p fuel callDepth (.ifTrue c sT sE) env) →
                leState stBr (joinState p1.1 p2.1) = true → natMin p1.2 p2.2 ≤ roBr →
                ((∀ e' c0, some (e', c0) ∈ support (evalFStmt oh0 p fuel sBr env) → c0.steps ≤ S_lim) → none ∉ support (evalFStmt oh0 p fuel sBr env) → StepOk cfg w M stepPerQ bulkPerQ heapPerQ fuel callDepth B H oh0 oh1 p sBr stBr ro roBr env) →
                StepOk cfg w M stepPerQ bulkPerQ heapPerQ fuel callDepth B H oh0 oh1 p (.ifTrue c sT sE) (joinState p1.1 p2.1) ro (natMin p1.2 p2.2) env := fun hEv hSfLift hLeSt hLeRo hRun => by
              rw [hEv oh0] at hNN hLim
              obtain ⟨hSf, hEq, hPost⟩ := hRun (fun e' c0 hm => Nat.le_trans (Nat.le_add_left c0.steps 1) (hLim e' (({ steps := 1 } : FCost) + c0) (by simp only [fOptMap, mem_support_bind_iff]; exact ⟨some (e', c0), hm, by simp⟩))) (noNone_of_fOptMap hNN)
              refine ⟨hSfLift hSf, by rw [hEv oh1, hEv oh0, hEq]; exact fOptMap_mapAddQ stepPerQ bulkPerQ heapPerQ id rfl _, fun _ _ hm => ?_⟩
              rw [hEv oh0] at hm; obtain ⟨ec, hx, h2m⟩ := mem_support_fOptMap_some hm; cases h2m
              exact envTyped_mono (Nat.le_trans (minB0_props (Nat.le_trans hProg.minB0 hB0)).1 (Nat.le_add_right B _)) (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_left _ 1)) B) (Nat.add_le_add_left (Nat.sub_le_sub_left hLeRo ro) H) hLeSt (hPost ec.1 ec.2 hx)
            cases hc : env c with
            | bool b => cases b with
              | true =>
                  exact hIfBr (fun o => evalFStmt_ifTrue_true o p fuel c sT sE env hc) (fExecSafe_ifTrue_true hc) (leState_join_left hLenEq) (natMin_le_left p1.2 p2.2)
                    (fun hL hN => ihT s0T callerDepth callDepth B H S_lim (refineIfTrue st c) p1.1 ro p1.2 env hB0 (by rw [refineIfTrue_length]; exact Nat.le_trans (Nat.le_max_left _ _) hVarB) hRT hT (refineIfTrue_sound ht hc) hCD hFit hN hL)
              | false =>
                  exact hIfBr (fun o => evalFStmt_ifTrue_false o p fuel c sT sE env hc) (fExecSafe_ifTrue_false hc) (leState_join_right hLenEq) (natMin_le_right p1.2 p2.2)
                    (fun hL hN => ihE s0E callerDepth callDepth B H S_lim st p2.1 ro p2.2 env hB0 (Nat.le_trans (Nat.le_max_right _ _) hVarB) hRE hE ht hCD hFit hN hL)
            | _ => exfalso; apply hNN; cases fuel <;> simp [evalFStmt, evalFStmtStep, hc]
  | whileTrue c body _ =>
      intro s0 callerDepth callDepth B H S_lim st st' ro ro' env hB0 hVar hRef hSt ht hCD hFit hNN hLim
      cases hRef with
      | refl => exact hWhile callerDepth callDepth B H S_lim c body body st st' ro ro' env hB0 hVar (.refl _) hSt ht hCD hFit hNN hLim
      | whileTrue _ hB => exact hWhile callerDepth callDepth B H S_lim c _ body st st' ro ro' env hB0 hVar (.whileTrue c hB) hSt ht hCD hFit hNN hLim
  | call d fnId args =>
      intro _ callerDepth callDepth B H S_lim st st' ro ro' env hB0 hVar hRef hSt ht hCD hFit hNN hLim
      cases hRef; exact hCall callerDepth callDepth B H S_lim d fnId args st st' ro ro' env hB0 hVar hSt ht hCD hFit hNN hLim
  | randBytes d nb =>
      intro _ _ _ B H _ st _ ro _ env hB0 hVar hRef hSt ht _ _ _ _; cases hRef; dsimp only [stepStmt, stepStmtAtom, stepAtom] at hSt
      by_cases hnb : Nat.ble nb cfg.randBytesMax = true
      · simp only [hnb, ↓reduceIte, Option.some.injEq] at hSt; cases hSt
        have hEv : ∀ (o : OracleHandler W), evalFStmt o p fuel (.randBytes d nb) env = sampleBytes nb >>= fun bs => pure (some (Function.update env d (.bytes bs), { steps := nb + 1, heap := 2 + nb })) := fun _ => by cases fuel <;> rfl
        refine ⟨fExecSafe_triv trivial, by rw [hEv oh1, hEv oh0]; simp [map_eq_bind_pure_comp, bind_assoc, mapAddQ, addQCost_noQ stepPerQ bulkPerQ heapPerQ (c := { steps := nb + 1, heap := 2 + nb }) rfl], fun _ _ hm => ?_⟩
        rw [hEv oh0, mem_support_bind_iff] at hm; rcases hm with ⟨bs, hbs, hEq⟩; simp only [mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl⟩
        rw [Nat.sub_zero, Nat.sub_self, Nat.add_zero]
        exact envTyped_setReg (envTyped_bump (minB0_props (Nat.le_trans hProg.minB0 hB0)).1 (Nat.le_add_right B _) ht) (mv1 hVar) (valRegOk_smallBytes (by rw [sampleBytes_length nb hbs]; exact Nat.le_trans (Nat.ble_eq.mp hnb) (minM_props hProg.minM).2.2)) trivial
      · simp only [hnb, Bool.false_eq_true, ↓reduceIte] at hSt; cases hSt
  | oracle d qs rs qV qcV acV =>
      intro _ _ _ B H _ st _ ro _ env hB0 hVar hRef hSt ht _ _ _ _; cases hRef; dsimp only [stepStmt, stepStmtAtom, stepAtom] at hSt
      obtain ⟨hd, hqV, hqcV, hacV⟩ := mv4 hVar; rw [getReg_eq hqV, getReg_eq hqcV, getReg_eq hacV] at hSt
      cases hRet : cfg.oracleRetReg qs rs st.regs[qV] with
      | none => rw [hRet] at hSt; cases hSt
      | some retReg => cases hqc : st.regs[qcV].linCap with
        | none => rw [hRet, hqc] at hSt; cases hSt
        | some pq => cases hac : st.regs[acV].linCap with
          | none => rw [hRet, hqc, hac] at hSt; cases hSt
          | some pa =>
              rcases pq with ⟨aq, bq⟩; rcases pa with ⟨aa, ba⟩; rw [hRet, hqc, hac] at hSt; dsimp only at hSt
              by_cases hbd : (Nat.ble aq cfg.oracleMaxAQ && Nat.ble bq cfg.oracleMaxBQ && Nat.ble aa cfg.oracleMaxAA && Nat.ble ba cfg.oracleMaxBA) = true
              · simp only [hbd, ↓reduceIte, Option.some.injEq] at hSt; cases hSt; simp only [Bool.and_eq_true] at hbd
                obtain ⟨qCap, hqEq, hqLe⟩ := (ht.regsOk qcV hqcV).linCapOk aq bq hqc; obtain ⟨aCap, haEq, haLe⟩ := (ht.regsOk acV hacV).linCapOk aa ba hac
                have hMinB := Nat.le_trans hProg.minB0 hB0; have hB1 := (minB0_props hMinB).1
                obtain ⟨hOhEq, hOhRet⟩ := hProg.oracleOk qs rs st.regs[qV] retReg (env qV) qCap aCap B H hRet hMinB (ht.regsOk qV hqV)
                  (Nat.le_trans hqLe (Nat.add_le_add (Nat.mul_le_mul_right (M + 1) (Nat.ble_eq.mp hbd.1.1.1)) (Nat.ble_eq.mp hbd.1.1.2)))
                  (Nat.le_trans haLe (Nat.add_le_add (Nat.mul_le_mul_right (M + 1) (Nat.ble_eq.mp hbd.1.2)) (Nat.ble_eq.mp hbd.2)))
                have hEv : ∀ (o : OracleHandler W), evalFStmt o p fuel (.oracle d qs rs qV qcV acV) env = fOptMap (fun (ansVal, c) => (Function.update env d ansVal, c)) (o qs rs (env qV) qCap aCap) := fun _ => by cases fuel <;> simp [evalFStmt, evalFStmtStep, hqEq, haEq]
                refine ⟨fExecSafe_triv trivial, by rw [hEv oh1, hEv oh0, hOhEq]; simp only [fOptMap, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]; congr 1; funext x; cases x <;> rfl, fun _ _ hm => ?_⟩
                rw [hEv oh0] at hm; obtain ⟨vc, hvc, hEq⟩ := mem_support_fOptMap_some hm; cases hEq; rw [Nat.sub_zero, Nat.sub_self, Nat.add_zero]
                exact envTyped_setReg (envTyped_bump hB1 (Nat.le_add_right B _) ht) hd (valRegOk_bump hB1 (Nat.le_add_right B _) (hOhRet vc.1 vc.2 hvc)) trivial
              · simp only [hbd, Bool.false_eq_true, ↓reduceIte] at hSt; cases hSt
  | _ => exact fun s0 cd' callD B H Sl st st' ro ro' env => hPure _ s0 cd' callD B H Sl st st' ro ro' env rfl

/-- Unified static-checker soundness theorem over arbitrary `W : OracleSpec ιW` and `cfg : StaticCfg`:
    simultaneously proves `FExecSafe`, exact `OracleComp` cost transfer `oh0 → oh1` via `addQCost`,
    and post-environment typing `EnvTyped`. -/
theorem evalFStmt_stepStmt_sound {ιW : Type} {W : OracleSpec ιW} {cfg : StaticCfg} {w B0 M stepPerQ bulkPerQ heapPerQ : Nat}
    {oh0 oh1 : OracleHandler W} {p : FProg} (hProg : ProgStaticOk cfg w B0 M stepPerQ bulkPerQ heapPerQ oh0 oh1 p) :
    ∀ (fuel callerDepth callDepth B H S_lim : Nat) (s0 s : FStmt) (st st' : AState) (ro ro' : Nat) (env : FEnv),
      B0 ≤ B → s.maxVar ≤ st.length → StmtRefines cfg B0 s0 s → stepStmt cfg callerDepth s0 st ro = some (st', ro') → EnvTyped cfg B M H st env →
      needCallDepth H ro callerDepth ≤ callDepth → B + cfg.stepInc * S_lim + 6 < 2 ^ w → none ∉ support (evalFStmt oh0 p fuel s env) →
      (∀ e' c0, some (e', c0) ∈ support (evalFStmt oh0 p fuel s env) → c0.steps ≤ S_lim) → StepOk cfg w M stepPerQ bulkPerQ heapPerQ fuel callDepth B H oh0 oh1 p s st' ro ro' env := by
  intro fuel; induction fuel with
  | zero =>
      intro callerDepth callDepth B H S_lim s0 s st st' ro ro' env
      refine evalFStmt_stepStmt_step hProg 0 ?_ ?_ s s0 callerDepth callDepth B H S_lim st st' ro ro' env
      · intro cd' _ B' H' _ c b0 _ st0 _ ro0 _ env0 hB0 _ _ hSt ht0 _ _ hNN _
        obtain ⟨rfl, hle, _, _⟩ := stepStmt_while_inv cfg cd' c b0 st0 ro0 hSt; cases hc : env0 c with
        | bool bl => cases bl with
          | false => exact ⟨by simp only [FExecSafe, hc], by simp [evalFStmt, evalFStmtStep, hc, mapAddQ, addQCost_noQ stepPerQ bulkPerQ heapPerQ (c := { steps := 1 }) rfl],
              fun _ _ hm => by simp only [evalFStmt, evalFStmtStep, hc, mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩; rw [Nat.sub_self, Nat.add_zero]; exact envTyped_mono (minB0_props (Nat.le_trans hProg.minB0 hB0)).1 (Nat.le_add_right B' _) (Nat.le_refl H') hle ht0⟩
          | true => exfalso; apply hNN; simp [evalFStmt, evalFStmtStep, hc, fOptBind]
        | _ => exfalso; apply hNN; simp [evalFStmt, evalFStmtStep, hc]
      · intro _ _ _ _ _ _ fnId _ _ _ _ _ _ _ _ _ _ _ _ hNN _; exfalso; apply hNN; simp only [evalFStmt, evalFStmtStep]; cases p[fnId]? <;> simp [fOptMap]
  | succ fuel ihF =>
      intro callerDepth callDepth B H S_lim s0 s st st' ro ro' env
      refine evalFStmt_stepStmt_step hProg (fuel + 1) ?_ ?_ s s0 callerDepth callDepth B H S_lim st st' ro ro' env
      · intro cd' callD B' H' Sl c b0 b st0 st1 ro0 ro1 env0 hB0 hVar hRef hSt ht0 hCD hFit hNN hLim
        have hRefB : StmtRefines cfg B0 b0 b := by cases hRef with | refl => exact .refl b0 | whileTrue _ hb => exact hb
        obtain ⟨hRoEq, hle, hlen, sEnd, hBody, hleEnd⟩ := stepStmt_while_inv cfg cd' c b0 st0 ro0 hSt; subst hRoEq
        have hB1 : 1 ≤ B' := (minB0_props (Nat.le_trans hProg.minB0 hB0)).1; cases hc : env0 c with
        | bool bl => cases bl with
          | false => exact ⟨by simp only [FExecSafe, hc], by rw [evalFStmt_whileTrue_false _ _ _ _ _ _ hc, evalFStmt_whileTrue_false _ _ _ _ _ _ hc]; simp [mapAddQ, addQCost_noQ stepPerQ bulkPerQ heapPerQ (c := { steps := 1 }) rfl],
              fun _ _ hm => by rw [evalFStmt_whileTrue_false _ _ _ _ _ _ hc, mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩; rw [Nat.sub_self, Nat.add_zero]; exact envTyped_mono hB1 (Nat.le_add_right B' _) (Nat.le_refl H') hle ht0⟩
          | true =>
              rw [evalFStmt_whileTrue_true _ _ _ _ _ _ hc] at hNN hLim
              have hLimB : ∀ e1 c1, some (e1, c1) ∈ support (evalFStmt oh0 p fuel b env0) → c1.steps ≤ Sl := fun e1 c1 hm1 => by
                have hNN2 := noNone_of_fOptMap (noNone_of_fOptBind_right hNN hm1)
                obtain ⟨x, hx⟩ := support_nonempty_of_rangeNE hProg.rangeNE (evalFStmt oh0 p fuel (.whileTrue c b) e1)
                cases x with | none => exact absurd hx hNN2 | some ec2 => exact Nat.le_trans (Nat.le_add_left c1.steps 1) (Nat.le_trans (Nat.le_add_right _ _) (hLim ec2.1 (({ steps := 1 } : FCost) + c1 + ec2.2) (mem_support_fOptBind_fOptMap (f := fun c1 c2 => ({ steps := 1 } : FCost) + c1 + c2) hm1 hx)))
              obtain ⟨hSfB, hEqB, hPostB⟩ := ihF cd' callD B' H' Sl b0 b st1 sEnd ro1 ro1 env0 hB0 (hlen ▸ Nat.le_trans (Nat.le_max_right _ _) hVar) hRefB hBody (envTyped_mono hB1 (Nat.le_refl B') (Nat.le_refl H') hle ht0) hCD hFit (noNone_of_fOptBind_left hNN) hLimB
              have hStLoop : stepStmt cfg cd' (.whileTrue c b0) st1 ro1 = some (st1, ro1) := by rw [stepStmt_whileTrue, hBody]; dsimp only [stepWhileStep]; simp [Nat.beq_refl, hleEnd]
              have hStepL : ∀ e1 c1, some (e1, c1) ∈ support (evalFStmt oh0 p fuel b env0) → StepOk cfg w M stepPerQ bulkPerQ heapPerQ fuel callD (B' + cfg.stepInc * c1.steps) H' oh0 oh1 p (.whileTrue c b) st1 ro1 ro1 e1 := fun e1 c1 hm1 => by
                have hET1 := hPostB e1 c1 hm1; rw [Nat.sub_self, Nat.add_zero] at hET1
                exact ihF cd' callD (B' + cfg.stepInc * c1.steps) H' (Sl - c1.steps) (.whileTrue c b0) (.whileTrue c b) st1 st1 ro1 ro1 e1 (Nat.le_trans hB0 (Nat.le_add_right B' _)) (hlen ▸ hVar) hRef hStLoop
                  (envTyped_mono (Nat.le_trans hB1 (Nat.le_add_right B' _)) (Nat.le_refl _) (Nat.le_refl H') hleEnd hET1) hCD (fit_sub_step (hLimB e1 c1 hm1) hFit) (noNone_of_fOptMap (noNone_of_fOptBind_right hNN hm1))
                  (fun e2 c2 hm2 => Nat.le_sub_of_add_le' (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left c1.steps 1) c2.steps) (hLim e2 (({ steps := 1 } : FCost) + c1 + c2) (mem_support_fOptBind_fOptMap (f := fun c1 c2 => ({ steps := 1 } : FCost) + c1 + c2) hm1 hm2))))
              refine ⟨by simp only [FExecSafe, hc]; exact ⟨hSfB, fun _ _ hm1 => by rw [hEqB, mem_support_map_iff] at hm1; rcases hm1 with ⟨x, hx, hEq⟩; cases x with | none => cases hEq | some ec1 => simp only [mapAddQ, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEq; exact hEq.1 ▸ (hStepL ec1.1 ec1.2 hx).safe⟩,
                by rw [evalFStmt_whileTrue_true _ _ _ _ _ _ hc, evalFStmt_whileTrue_true _ _ _ _ _ _ hc, hEqB]; exact fOptBind_mapAddQ stepPerQ bulkPerQ heapPerQ (addC := { steps := 1 }) rfl _ _ _ fun e1 c1 hm1 => (hStepL e1 c1 hm1).eqMap,
                fun _ _ hm => by
                  rw [evalFStmt_whileTrue_true _ _ _ _ _ _ hc] at hm; obtain ⟨ec1, hx, h2m⟩ := mem_support_fOptBind_some hm; obtain ⟨ec2, hy, h3m⟩ := mem_support_fOptMap_some h2m; cases h3m
                  have hET2 := (hStepL ec1.1 ec1.2 hx).post ec2.1 ec2.2 hy; rw [Nat.sub_self, Nat.add_zero] at hET2 ⊢
                  exact envTyped_mono (Nat.le_trans hB1 (Nat.le_trans (Nat.le_add_right B' _) (Nat.le_add_right _ _))) step_inc_add1 (Nat.le_refl H') (leState_refl st1) hET2⟩
        | _ => exfalso; apply hNN; simp [evalFStmt, evalFStmtStep, hc]
      · intro cd' callD B' H' Sl d fnId args st0 _ ro0 _ env0 hB0 hVar hSt ht0 hCD hFit hNN hLim
        dsimp only [stepStmt, stepStmtAtom, stepAtom] at hSt
        by_cases hOk : ((((cfg.isAvlGet fnId && Nat.beq args.length 2) || (cfg.isAvlInsert fnId && Nat.beq args.length 3)) || cfg.isGenericFnId fnId || cfg.isLeafFnId fnId) &&
            checkCallArgs cfg st0 fnId 0 args && Nat.ble (cfg.effFnStaticDepth fnId + 1) cd' && Nat.ble (cfg.effFnRoBudget fnId) ro0) = true
        · simp only [hOk, ↓reduceIte, Option.some.injEq] at hSt; cases hSt; simp only [Bool.and_eq_true] at hOk
          rcases hOk with ⟨⟨⟨hAllowed, hChkA⟩, hDepth⟩, hRoLe⟩
          have hd : d < st0.length := Nat.lt_of_succ_le (Nat.le_trans (Nat.le_max_left _ _) hVar)
          have hArgsV : ∀ a ∈ args, a < st0.length := (listVarBound_le_iff args st0.length).mp (Nat.le_trans (Nat.le_max_right _ _) hVar)
          have hMinB := Nat.le_trans hProg.minB0 hB0; have hB1 := (minB0_props hMinB).1
          have hArgsOk := checkCallArgs_sound hB1 ht0 0 args hArgsV hChkA
          have hRoLeN := Nat.ble_eq.mp hRoLe; have hNeedCall := Nat.le_trans (needCallDepth_call hRoLeN (Nat.ble_eq.mp hDepth)) hCD
          have hCD1 : 1 ≤ callD := Nat.le_trans (Nat.le_add_left 1 _) hNeedCall; have hCDSub := Nat.le_sub_of_add_le hNeedCall; have hRoDiff := Nat.sub_sub_self hRoLeN
          cases hfn : p[fnId]? with
          | none => exfalso; apply hNN; simp [evalFStmt, evalFStmtStep, hfn]
          | some fn =>
              by_cases har : args.length = fn.arity
              · rw [evalFStmt_call _ _ _ _ _ _ _ hfn har] at hNN hLim; have hNNBody := noNone_of_fOptMap hNN
                have hLimBody : ∀ e' c0, some (e', c0) ∈ support (evalFStmt oh0 p fuel fn.body (mkCalleeEnv (args.map env0))) → c0.steps ≤ Sl := fun e' c0 hm =>
                  Nat.le_trans (Nat.le_add_left c0.steps (args.length + 2)) (hLim (Function.update env0 d (e' 0)) (({ steps := args.length + 2 } : FCost) + c0) (by simp only [fOptMap, mem_support_bind_iff]; exact ⟨some (e', c0), hm, by simp⟩))
                have hFinish : FExecSafe w oh1 p fuel (callD - 1) fn.body (mkCalleeEnv (args.map env0)) →
                    evalFStmt oh1 p fuel fn.body (mkCalleeEnv (args.map env0)) = mapAddQ stepPerQ bulkPerQ heapPerQ <$> evalFStmt oh0 p fuel fn.body (mkCalleeEnv (args.map env0)) →
                    (∀ e' c0, some (e', c0) ∈ support (evalFStmt oh0 p fuel fn.body (mkCalleeEnv (args.map env0))) → ValRegOk cfg (B' + cfg.stepInc * (args.length + 2 + c0.steps)) M (H' + cfg.effFnRoBudget fnId) (cfg.effFnRetReg fnId) (e' 0)) →
                    StepOk cfg w M stepPerQ bulkPerQ heapPerQ (fuel + 1) callD B' H' oh0 oh1 p (.call d fnId args) (setReg st0 d (cfg.effFnRetReg fnId)) ro0 (ro0 - cfg.effFnRoBudget fnId) env0 := fun hSfB hEqB hRetB =>
                  ⟨by simp only [FExecSafe, hfn]; exact ⟨hCD1, har, hSfB⟩,
                   by rw [evalFStmt_call _ _ _ _ _ _ _ hfn har, evalFStmt_call _ _ _ _ _ _ _ hfn har, hEqB]; exact fOptMap_mapAddQ stepPerQ bulkPerQ heapPerQ (fun e' => Function.update env0 d (e' 0)) rfl _,
                   fun _ _ hm => by rw [evalFStmt_call _ _ _ _ _ _ _ hfn har] at hm; obtain ⟨ec, hx, h2m⟩ := mem_support_fOptMap_some hm; cases h2m; rw [hRoDiff]; exact envTyped_setReg (envTyped_mono hB1 (Nat.le_add_right B' _) (Nat.le_add_right H' _) (leState_refl st0) ht0) hd (hRetB ec.1 ec.2 hx) trivial⟩
                by_cases hAvG : cfg.isAvlGet fnId = true
                · have hAvl := hProg.avlInstalled (Bool.and_eq_true _ _ |>.mp hAvG).1
                  have hFnEq : fn = avlGetFn := Option.some.inj (hfn.symm.trans ((Nat.beq_eq.mp (Bool.and_eq_true _ _ |>.mp hAvG).2) ▸ hAvl.get_get)); subst hFnEq
                  rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> cases har
                  have hArg0 := hArgsOk 0 (Nat.zero_lt_succ 1); have hArg1 := hArgsOk 1 (Nat.lt_succ_self 1)
                  simp only [Nat.zero_add, StaticCfg.effFnArgReg, hAvG, Bool.true_or, ↓reduceIte] at hArg0 hArg1
                  obtain ⟨hSfG, hEqG, hRetG⟩ := leaf_avlGet_ok (s := stepPerQ) (b := bulkPerQ) (h := heapPerQ) hAvl hB1 (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right B' _) (Nat.le_add_right _ 6)) hFit) hArg0.kindOk (hArg1.isBytesOk rfl) hNNBody
                  exact hFinish hSfG hEqG fun e' c0 hm => by simp only [StaticCfg.effFnRetReg, StaticCfg.effFnRoBudget, hAvG, ↓reduceIte, Nat.add_zero]; exact valRegOk_defSmall (fvalSmall_mono (Nat.le_add_right B' _) (Nat.le_refl M) _ (hRetG e' c0 hm))
                · by_cases hAvI : cfg.isAvlInsert fnId = true
                  · have hAvl := hProg.avlInstalled (Bool.and_eq_true _ _ |>.mp hAvI).1
                    have hFnEq : fn = avlInsertFn cfg.avlBaseId := Option.some.inj (hfn.symm.trans ((Nat.beq_eq.mp (Bool.and_eq_true _ _ |>.mp hAvI).2) ▸ hAvl.get_insert)); subst hFnEq
                    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨_, _⟩⟩⟩⟩ <;> cases har
                    have hArg0 := hArgsOk 0 (Nat.zero_lt_succ 2); have hArg1 := hArgsOk 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 1)); have hArg2 := hArgsOk 2 (Nat.lt_succ_self 2)
                    simp only [Nat.zero_add, StaticCfg.effFnArgReg, hAvI, Bool.or_true, ↓reduceIte] at hArg0 hArg1 hArg2
                    have hCD3 : H' + 3 ≤ callD - 1 := by simpa only [StaticCfg.effFnRoBudget, StaticCfg.effFnStaticDepth, hAvG, hAvI, Bool.false_eq_true, ↓reduceIte, needCallDepth, Nat.one_ne_zero, Nat.sub_self, Nat.add_zero] using hCDSub
                    obtain ⟨hSfI, hEqI, hRetI⟩ := leaf_avlInsert_ok (s := stepPerQ) (b := bulkPerQ) (h := heapPerQ) hAvl hB1 (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_add_right B' _) 6) hFit) hCD3 hArg0.kindOk (hArg1.isBytesOk rfl) hArg2.kindOk hNNBody
                    refine hFinish hSfI hEqI fun e' c0 hm => ?_; simp only [StaticCfg.effFnRetReg, StaticCfg.effFnRoBudget, hAvG, hAvI, Bool.false_eq_true, ↓reduceIte]
                    exact valRegOk_ofKind (avlValOk_mono (Nat.add_le_add_left (Nat.le_trans (Nat.le_max_left 1 _) (Nat.le_mul_of_pos_right _ (Nat.add_pos_left (Nat.succ_pos 4) c0.steps))) B') (Nat.le_refl _) (hRetI e' c0 hm).1)
                  · by_cases hGen : cfg.isGenericFnId fnId = true
                    · obtain ⟨fn0, ⟨hAr0, hLoc0, hRef0⟩, hChk0⟩ := hProg.genericOk fnId fn hfn hGen; dsimp only [checkGenericFn] at hChk0
                      cases hSt0 : stepStmt cfg (cfg.effFnStaticDepth fnId) fn0.body (initAState cfg fnId fn0) (cfg.effFnRoBudget fnId) with
                      | none => rw [hSt0] at hChk0; cases hChk0
                      | some pEnd =>
                          rw [hSt0] at hChk0; dsimp only at hChk0
                          have hFnLt : fnId < Array.size p := by by_contra hc; exact Option.some_ne_none _ (hfn.symm.trans (Array.getElem?_eq_none (Nat.le_of_not_lt hc)))
                          have hFnWF := hProg.wf.2 fnId hFnLt; rw [Option.some.inj ((Array.getElem?_eq_getElem hFnLt).symm.trans hfn)] at hFnWF
                          have hLenInit : (initAState cfg fnId fn0).length = fn.nLocals := by rw [initAState_length, hLoc0]
                          have hEnvInit := initAState_envTyped (cfg := cfg) (B := B') (M := M) (H := H') (fnId := fnId) (argVals := args.map env0) hAr0 (by rw [List.length_map]; exact har)
                            fun i hi => by rw [List.length_map] at hi; simpa only [Nat.zero_add, List.getElem_map] using hArgsOk i hi
                          have hpEnd := stepStmt_props cfg (cfg.effFnStaticDepth fnId) fn0.body (initAState cfg fnId fn0) pEnd.1 (cfg.effFnRoBudget fnId) pEnd.2 hSt0
                          obtain ⟨hSfB, hEqB, hPostB⟩ := ihF (cfg.effFnStaticDepth fnId) (callD - 1) B' H' Sl fn0.body fn.body (initAState cfg fnId fn0) pEnd.1 (cfg.effFnRoBudget fnId) pEnd.2 (mkCalleeEnv (args.map env0)) hB0 (hLenInit.symm ▸ hFnWF.2.2.2.1) hRef0 hSt0 hEnvInit hCDSub hFit hNNBody hLimBody
                          refine hFinish hSfB hEqB fun e' c0 hm => ?_
                          have h0Lt : 0 < pEnd.1.length := by rw [hpEnd.1, hLenInit]; exact hFnWF.1
                          rw [getReg_eq h0Lt] at hChk0
                          exact valRegOk_mono (Nat.le_trans hB1 (Nat.le_add_right B' _)) (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_left c0.steps _)) B') (Nat.add_le_add_left (Nat.sub_le _ _) H') hChk0 ((hPostB e' c0 hm).regsOk 0 h0Lt)
                    · have hLeaf : cfg.isLeafFnId fnId = true := by
                        rcases Bool.or_eq_true _ _ |>.mp hAllowed with h1 | hL
                        · rcases Bool.or_eq_true _ _ |>.mp h1 with hAv | hG
                          · rcases Bool.or_eq_true _ _ |>.mp hAv with hG' | hI'; { exact absurd (Bool.and_eq_true _ _ |>.mp hG').1 hAvG }; { exact absurd (Bool.and_eq_true _ _ |>.mp hI').1 hAvI }
                          · exact absurd hG hGen
                        · exact hL
                      have hArgLeaf : ∀ i (hi : i < (args.map env0).length), ValRegOk cfg B' M H' (cfg.fnArgReg fnId i) (args.map env0)[i] := fun i hi => by
                        rw [List.length_map] at hi; have h := hArgsOk i hi; simp only [Nat.zero_add, StaticCfg.effFnArgReg, hAvG, hAvI, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h; simpa using h
                      obtain ⟨hSfL, hEqL, hRetL⟩ := hProg.leafOk fnId fuel (callD - 1) B' H' Sl fn (args.map env0) hLeaf hfn (by rw [List.length_map]; exact har) hMinB hArgLeaf
                        (by simpa only [StaticCfg.effFnRoBudget, StaticCfg.effFnStaticDepth, hAvG, hAvI, Bool.false_eq_true, ↓reduceIte] using hCDSub) hFit hNNBody hLimBody
                      refine hFinish hSfL hEqL fun e' c0 hm => ?_; simp only [StaticCfg.effFnRetReg, StaticCfg.effFnRoBudget, hAvG, hAvI, Bool.false_eq_true, ↓reduceIte]
                      exact valRegOk_bump (Nat.le_trans hB1 (Nat.le_add_right B' _)) (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_left c0.steps _)) B') (hRetL e' c0 hm)
              · exfalso; apply hNN; simp [evalFStmt, evalFStmtStep, hfn, har]
        · simp only [hOk, Bool.false_eq_true, ↓reduceIte] at hSt; cases hSt

private theorem genericFnCall_sound {ιW : Type} {W : OracleSpec ιW} {cfg : StaticCfg} {w B0 M stepPerQ bulkPerQ heapPerQ H S_lim fuel callDepth fnId : Nat}
    {oh0 oh1 : OracleHandler W} {p : FProg} (hProg : ProgStaticOk cfg w B0 M stepPerQ bulkPerQ heapPerQ oh0 oh1 p)
    (hFn : fnId < Array.size p) (hGen : cfg.isGenericFnId fnId = true) {argVals : List FVal}
    (hAr : argVals.length = p[fnId].arity) (hArgs : ∀ i (hi : i < argVals.length), ValRegOk cfg B0 M H (cfg.effFnArgReg fnId i) argVals[i])
    (hCD : needCallDepth H (cfg.effFnRoBudget fnId) (cfg.effFnStaticDepth fnId) ≤ callDepth) (hFit : B0 + cfg.stepInc * S_lim + 6 < 2 ^ w)
    (hNN : none ∉ support (evalFStmt oh0 p fuel p[fnId].body (mkCalleeEnv argVals)))
    (hLim : ∀ e' c0, some (e', c0) ∈ support (evalFStmt oh0 p fuel p[fnId].body (mkCalleeEnv argVals)) → c0.steps ≤ S_lim) :
    FExecSafe w oh1 p fuel callDepth p[fnId].body (mkCalleeEnv argVals) ∧
    evalFStmt oh1 p fuel p[fnId].body (mkCalleeEnv argVals) = mapAddQ stepPerQ bulkPerQ heapPerQ <$> evalFStmt oh0 p fuel p[fnId].body (mkCalleeEnv argVals) ∧
    ∀ e' c0, some (e', c0) ∈ support (evalFStmt oh0 p fuel p[fnId].body (mkCalleeEnv argVals)) →
      ValRegOk cfg (B0 + cfg.stepInc * c0.steps) M (H + cfg.effFnRoBudget fnId) (cfg.effFnRetReg fnId) (e' 0) := by
  obtain ⟨fn0, ⟨hAr0, hLoc0, hRef0⟩, hChk0⟩ := hProg.genericOk fnId p[fnId] (Array.getElem?_eq_getElem hFn) hGen
  dsimp only [checkGenericFn] at hChk0
  cases hSt0 : stepStmt cfg (cfg.effFnStaticDepth fnId) fn0.body (initAState cfg fnId fn0) (cfg.effFnRoBudget fnId) with
  | none => rw [hSt0] at hChk0; cases hChk0
  | some pEnd =>
      rw [hSt0] at hChk0; dsimp only at hChk0; have hFnWF := hProg.wf.2 fnId hFn
      have hLenInit : (initAState cfg fnId fn0).length = p[fnId].nLocals := by rw [initAState_length, hLoc0]
      have hpEnd := stepStmt_props cfg (cfg.effFnStaticDepth fnId) fn0.body (initAState cfg fnId fn0) pEnd.1 (cfg.effFnRoBudget fnId) pEnd.2 hSt0
      obtain ⟨hSf, hEq, hPost⟩ := evalFStmt_stepStmt_sound hProg fuel (cfg.effFnStaticDepth fnId) callDepth B0 H S_lim fn0.body p[fnId].body
        (initAState cfg fnId fn0) pEnd.1 (cfg.effFnRoBudget fnId) pEnd.2 (mkCalleeEnv argVals) (Nat.le_refl B0) (hLenInit.symm ▸ hFnWF.2.2.2.1) hRef0 hSt0
        (initAState_envTyped hAr0 hAr hArgs) hCD hFit hNN hLim
      have h0Lt : 0 < pEnd.1.length := by rw [hpEnd.1, hLenInit]; exact hFnWF.1
      rw [getReg_eq h0Lt] at hChk0
      exact ⟨hSf, hEq, fun e' c0 hm => valRegOk_mono (Nat.le_trans (minB0_props hProg.minB0).1 (Nat.le_add_right B0 _)) (Nat.le_refl _) (Nat.add_le_add_left (Nat.sub_le _ _) H) hChk0 ((hPost e' c0 hm).regsOk 0 h0Lt)⟩

/-- Lift any `EvalOk` proved at the zero-cost restricted handler `restrictOracleHandler ansBW oh0`
    directly to `Compile.FunCallOk` at `oh1` (for `Driver1` and `Driver2`). -/
theorem funCallOk_of_evalOk_zero {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {ansBW : W.Domain → Nat}
    {cfg : StaticCfg} {w B0 M stepPerQ bulkPerQ heapPerQ H fuel callDepth fnId : Nat} {oh0 oh1 : OracleHandler W} {p : FProg}
    (hProg : ProgStaticOk cfg w B0 M stepPerQ bulkPerQ heapPerQ (restrictOracleHandler ansBW oh0) (restrictOracleHandler ansBW oh1) p)
    (hNE : ∀ q : W.Domain, ∃ a : W.Range q, ShortAnsAt W ansBW q a) (hFn : fnId < Array.size p) (hGen : cfg.isGenericFnId fnId = true)
    {argVals : List FVal} {α : Type} {comp : OracleComp (unifSpec + W) α} {budget : FCost} {Post : α → FVal → Prop} {post : α → FEnv → FCost → Prop}
    (hAr : argVals.length = p[fnId].arity) (hArgs : ∀ i (hi : i < argVals.length), ValRegOk cfg B0 M H (cfg.effFnArgReg fnId i) argVals[i])
    (hCD : needCallDepth H (cfg.effFnRoBudget fnId) (cfg.effFnStaticDepth fnId) ≤ callDepth) (hFit : B0 + cfg.stepInc * budget.steps + 6 < 2 ^ w)
    (hEv : EvalOk (restrictOracleHandler ansBW oh0) p fuel p[fnId].body (mkCalleeEnv argVals) (simulateQ (restrictAnsAt ansBW) comp) post)
    (hPost : ∀ y e' c0, post y e' c0 → costLe (addQCost stepPerQ bulkPerQ heapPerQ c0) budget ∧ Post y (e' 0)) :
    FunCallOk w ansBW oh1 p hFn fuel callDepth argVals comp budget Post := by
  rcases hEv with ⟨m, hmComp, hmPost, hmEv⟩
  obtain ⟨hSf, hEq, _⟩ := genericFnCall_sound hProg hFn hGen hAr hArgs hCD hFit
    (by rw [hmEv, mem_support_map_iff]; rintro ⟨_, _, h⟩; cases h)
    (fun _ _ hm => by rw [hmEv, mem_support_map_iff] at hm; rcases hm with ⟨t, ht, htEq⟩; simp only [Option.some.injEq, Prod.mk.injEq] at htEq; rcases htEq with ⟨rfl, rfl⟩; exact Nat.le_trans (Nat.le_add_right _ _) (hPost t.1 t.2.1 t.2.2 (hmPost t ht)).1.1)
  refine ⟨hSf, coupledOnAns_of_restrict_joint hNE (j := (fun t => (some (t.2.1, addQCost stepPerQ bulkPerQ heapPerQ t.2.2), t.1)) <$> m) ?_ ?_ ?_⟩
  · rw [simulateQ_restrictAnsAt_evalFStmt, hEq, hmEv]; simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, mapAddQ, Option.map_some]
  · simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def] at hmComp ⊢; exact hmComp.symm
  · intro _ hr; rw [mem_support_map_iff] at hr; rcases hr with ⟨t, ht, rfl⟩; obtain ⟨hB, hP⟩ := hPost t.1 t.2.1 t.2.2 (hmPost t ht); exact ⟨t.2.1, addQCost stepPerQ bulkPerQ heapPerQ t.2.2, rfl, hB, hP⟩

/-- Strengthen any `EvalOk` at `oh0` with the static checker's return-register invariant
    `ValRegOk cfg (B0 + cfg.stepInc * c0.steps) M (H + cfg.effFnRoBudget fnId) (cfg.effFnRetReg fnId) (e' 0)`. -/
theorem evalOk_ret_typed {ιW : Type} {W : OracleSpec ιW} {cfg : StaticCfg} {w B0 M stepPerQ bulkPerQ heapPerQ H S_lim fuel callDepth fnId : Nat}
    {oh0 oh1 : OracleHandler W} {p : FProg} (hProg : ProgStaticOk cfg w B0 M stepPerQ bulkPerQ heapPerQ oh0 oh1 p)
    (hFn : fnId < Array.size p) (hGen : cfg.isGenericFnId fnId = true) {argVals : List FVal} {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hAr : argVals.length = p[fnId].arity) (hArgs : ∀ i (hi : i < argVals.length), ValRegOk cfg B0 M H (cfg.effFnArgReg fnId i) argVals[i])
    (hCD : needCallDepth H (cfg.effFnRoBudget fnId) (cfg.effFnStaticDepth fnId) ≤ callDepth) (hFit : B0 + cfg.stepInc * S_lim + 6 < 2 ^ w)
    (hEv : EvalOk oh0 p fuel p[fnId].body (mkCalleeEnv argVals) comp post) (hSteps : ∀ y e' c0, post y e' c0 → c0.steps ≤ S_lim) :
    EvalOk oh0 p fuel p[fnId].body (mkCalleeEnv argVals) comp (fun y e' c0 => post y e' c0 ∧ ValRegOk cfg (B0 + cfg.stepInc * c0.steps) M (H + cfg.effFnRoBudget fnId) (cfg.effFnRetReg fnId) (e' 0)) := by
  rcases hEv with ⟨m, hmComp, hmPost, hmEv⟩
  obtain ⟨_, _, hRet⟩ := genericFnCall_sound hProg hFn hGen hAr hArgs hCD hFit
    (by rw [hmEv, mem_support_map_iff]; rintro ⟨_, _, h⟩; cases h)
    (fun _ _ hm => by rw [hmEv, mem_support_map_iff] at hm; rcases hm with ⟨t, ht, htEq⟩; simp only [Option.some.injEq, Prod.mk.injEq] at htEq; rcases htEq with ⟨rfl, rfl⟩; exact hSteps t.1 t.2.1 t.2.2 (hmPost t ht))
  exact ⟨m, hmComp, fun t ht => ⟨hmPost t ht, hRet t.2.1 t.2.2 (by rw [hmEv, mem_support_map_iff]; exact ⟨t, ht, rfl⟩)⟩, hmEv⟩

end
end Computational.Proofs.WordRAMVM.FunVM.StaticSafety
