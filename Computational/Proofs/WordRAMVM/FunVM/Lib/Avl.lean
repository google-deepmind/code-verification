/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Syntax -- proof-setup: allow-public-import

/-! # Pure `FunVM` AVL Balanced Binary Search Tree (`WordRAMVM.FunVM.Lib.Avl`)
Self-balancing AVL map `List UInt8 → FVal` in `FunVM.Syntax.FStmt`, verified over `evalFStmt` with zero VM-state coupling. -/
public section
set_option autoImplicit false
namespace Computational.Proofs.WordRAMVM.FunVM.Lib.Avl
open MainSecurity (Fits RAMBinOp)
open OracleComp OracleSpec
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FVal FBinOp FVar FStmt FFunc FProg FCost FEnv OracleHandler mkCalleeEnv
  bytesLexLt bytesLtBool fOptBind fOptMap evalFStmt evalFStmt_seq evalFStmt_ifTrue_true evalFStmt_ifTrue_false
  evalFStmt_whileTrue_false evalFStmt_whileTrue_true evalFStmt_call listVarBound)

/-! ## 1. Strict Total Order on `List UInt8` (`bytesLtBool`) -/
private theorem lex_trans {p1 p2 p3 : Nat} {r1 r2 r3 : Bool}
    (h1 : (if p1 < p2 then true else if p1 = p2 then r1 else false) = true) (h2 : (if p2 < p3 then true else if p2 = p3 then r2 else false) = true)
    (hr : p1 = p2 → p2 = p3 → r1 = true → r2 = true → r3 = true) : (if p1 < p3 then true else if p1 = p3 then r3 else false) = true := by
  have hle : ∀ {a b : Nat} {r : Bool}, (if a < b then true else if a = b then r else false) = true → a ≤ b := fun h =>
    (Nat.lt_trichotomy _ _).elim Nat.le_of_lt fun h' => h'.elim Nat.le_of_eq fun hgt => by simp only [Nat.not_lt.mpr (Nat.le_of_lt hgt), Nat.ne_of_gt hgt, ↓reduceIte] at h; cases h
  rcases Nat.lt_or_eq_of_le (hle h1) with h12 | rfl
  · simp only [Nat.lt_of_lt_of_le h12 (hle h2), ↓reduceIte]
  · rcases Nat.lt_or_eq_of_le (hle h2) with h23 | rfl
    · simp only [h23, ↓reduceIte]
    · simp only [Nat.lt_irrefl, ↓reduceIte] at h1 h2 ⊢; exact hr rfl rfl h1 h2
private theorem lex_trichotomy {p1 p2 : Nat} {r1 r2 : Bool} {P : Prop} (hr : p1 = p2 → r1 = true ∨ P ∨ r2 = true) :
    (if p1 < p2 then true else if p1 = p2 then r1 else false) = true ∨ P ∨ (if p2 < p1 then true else if p2 = p1 then r2 else false) = true := by
  rcases Nat.lt_trichotomy p1 p2 with h | rfl | h
  · exact Or.inl (by simp only [h, ↓reduceIte])
  · exact (hr rfl).elim (fun h1 => Or.inl (by simp only [Nat.lt_irrefl, ↓reduceIte, h1]))
      (fun h => h.elim (Or.inr ∘ Or.inl) (fun h1 => Or.inr (Or.inr (by simp only [Nat.lt_irrefl, ↓reduceIte, h1]))))
  · exact Or.inr (Or.inr (by simp only [h, ↓reduceIte]))
private theorem bytesLexLt_irrefl (a : List UInt8) : bytesLexLt a a = false := by
  induction a with | nil => rfl | cons _ _ ih => simp only [bytesLexLt, Nat.lt_irrefl, ↓reduceIte, ih]
private theorem bytesLexLt_trans :
    ∀ {a b c : List UInt8}, a.length = b.length → b.length = c.length → bytesLexLt a b = true → bytesLexLt b c = true → bytesLexLt a c = true
  | [], [], [], _, _, h, _ => by cases h
  | _ :: _, _ :: _, _ :: _, hab, hbc, h1, h2 => by
      simp only [List.length_cons, Nat.succ.injEq] at hab hbc; simp only [bytesLexLt, ← UInt8.toNat_inj] at h1 h2 ⊢; exact lex_trans h1 h2 fun _ _ => bytesLexLt_trans hab hbc
private theorem bytesLexLt_trichotomy : ∀ {a b : List UInt8}, a.length = b.length → bytesLexLt a b = true ∨ a = b ∨ bytesLexLt b a = true
  | [], [], _ => Or.inr (Or.inl rfl)
  | _ :: _, _ :: _, hl => by
      simp only [List.length_cons, Nat.succ.injEq] at hl; simp only [bytesLexLt, ← UInt8.toNat_inj]
      exact lex_trichotomy fun he => (bytesLexLt_trichotomy hl).elim Or.inl (fun h => h.elim (fun e => Or.inr (Or.inl (by rw [UInt8.toNat_inj.mp he, e]))) (Or.inr ∘ Or.inr))
theorem bytesLtBool_irrefl (a : List UInt8) : bytesLtBool a a = false := by simp only [bytesLtBool, Nat.lt_irrefl, ↓reduceIte, bytesLexLt_irrefl]
theorem bytesLtBool_trans {a b c : List UInt8} (h1 : bytesLtBool a b = true) (h2 : bytesLtBool b c = true) : bytesLtBool a c = true := lex_trans h1 h2 bytesLexLt_trans
theorem bytesLtBool_trichotomy (a b : List UInt8) : bytesLtBool a b = true ∨ a = b ∨ bytesLtBool b a = true := lex_trichotomy bytesLexLt_trichotomy
theorem bytesLtBool_asymm {a b : List UInt8} (h : bytesLtBool a b = true) : bytesLtBool b a = false := by
  cases hba : bytesLtBool b a with | false => rfl | true => exact absurd (bytesLtBool_trans h hba) (by rw [bytesLtBool_irrefl]; decide)
theorem bytesLtBool_ne_of_true {a b : List UInt8} (h : bytesLtBool a b = true) : a ≠ b := fun heq => by subst heq; rw [bytesLtBool_irrefl] at h; cases h
theorem bytesLtBool_gt_of_ne_not_lt {a b : List UInt8} (hne : a ≠ b) (hlt : ¬bytesLtBool a b = true) : bytesLtBool b a = true :=
  (bytesLtBool_trichotomy a b).elim (fun h => absurd h hlt) (fun h => h.elim (fun h => absurd h hne) id)

/-! ## 2. Pure Functional AVL Tree Model (`AvlTree`) -/
inductive AvlTree : Type where | empty : AvlTree | node : List UInt8 → FVal → Nat → AvlTree → AvlTree → AvlTree
@[expose] def optToFVal : Option FVal → FVal | none => .tagged 0 .unit | some v => .tagged 1 v
@[expose] def AvlTree.toFVal : AvlTree → FVal | .empty => .tagged 0 .unit | .node k v h l r => .tagged 1 (.tuple [.bytes k, v, .nat h, l.toFVal, r.toFVal])
@[expose] def AvlTree.height : AvlTree → Nat | .empty => 0 | .node _ _ h _ _ => h
@[expose] def AvlTree.size : AvlTree → Nat | .empty => 0 | .node _ _ _ l r => 1 + l.size + r.size
@[expose] def AvlTree.AllKV (P : List UInt8 → FVal → Prop) : AvlTree → Prop | .empty => True | .node k v _ l r => P k v ∧ l.AllKV P ∧ r.AllKV P
abbrev AvlTree.AllKeys (P : List UInt8 → Prop) : AvlTree → Prop := AvlTree.AllKV (fun k _ => P k)
@[expose] def AvlTree.wf : AvlTree → Prop
  | .empty => True
  | .node k _ h l r => l.wf ∧ r.wf ∧ l.AllKeys (fun x => bytesLtBool x k = true) ∧ r.AllKeys (fun x => bytesLtBool k x = true) ∧ h = 1 + max l.height r.height ∧ l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1
@[expose] def AvlTree.mkNode (k : List UInt8) (v : FVal) (l r : AvlTree) : AvlTree := .node k v (1 + max l.height r.height) l r
@[expose] def AvlTree.balanceLeft (k : List UInt8) (v : FVal) : AvlTree → AvlTree → AvlTree
  | .node kl vl _ ll (.node klr vlr hlr lrl lrr), r => if ll.height < hlr then AvlTree.mkNode klr vlr (AvlTree.mkNode kl vl ll lrl) (AvlTree.mkNode k v lrr r) else AvlTree.mkNode kl vl ll (AvlTree.mkNode k v (.node klr vlr hlr lrl lrr) r)
  | .node kl vl _ ll .empty, r => AvlTree.mkNode kl vl ll (AvlTree.mkNode k v .empty r)
  | .empty, r => AvlTree.mkNode k v .empty r
@[expose] def AvlTree.balanceRight (k : List UInt8) (v : FVal) (l : AvlTree) : AvlTree → AvlTree
  | .node kr vr _ (.node krl vrl hrl rll rlr) rr => if rr.height < hrl then AvlTree.mkNode krl vrl (AvlTree.mkNode k v l rll) (AvlTree.mkNode kr vr rlr rr) else AvlTree.mkNode kr vr (AvlTree.mkNode k v l (.node krl vrl hrl rll rlr)) rr
  | .node kr vr _ .empty rr => AvlTree.mkNode kr vr (AvlTree.mkNode k v l .empty) rr
  | .empty => AvlTree.mkNode k v l .empty
@[expose] def AvlTree.balance (k : List UInt8) (v : FVal) (l r : AvlTree) : AvlTree :=
  if r.height + 1 < l.height then AvlTree.balanceLeft k v l r else if l.height + 1 < r.height then AvlTree.balanceRight k v l r else AvlTree.mkNode k v l r
@[expose] def AvlTree.lookup : AvlTree → List UInt8 → Option FVal
  | .empty, _ => none | .node k0 v0 _ l r, k => if k = k0 then some v0 else if bytesLtBool k k0 then l.lookup k else r.lookup k
@[expose] def AvlTree.insert : AvlTree → List UInt8 → FVal → AvlTree
  | .empty, k, v => .node k v 1 .empty .empty
  | .node k0 v0 h l r, k, v => if k = k0 then .node k0 v h l r else if bytesLtBool k k0 then AvlTree.balance k0 v0 (l.insert k v) r else AvlTree.balance k0 v0 l (r.insert k v)
theorem AvlTree.empty_wf : AvlTree.empty.wf := trivial
theorem AvlTree.lookup_empty (k : List UInt8) : AvlTree.empty.lookup k = none := rfl
theorem AvlTree.AllKV.mono {P Q : List UInt8 → FVal → Prop} {t : AvlTree} (ht : t.AllKV P) (h : ∀ k v, P k v → Q k v) : t.AllKV Q := by
  induction t with | empty => trivial | node k v _ _ _ ihl ihr => exact ⟨h k v ht.1, ihl ht.2.1, ihr ht.2.2⟩
private theorem AvlTree.AllKV_balance {P : List UInt8 → FVal → Prop} {k : List UInt8} {v : FVal} {l r : AvlTree} (hk : P k v) (hl : l.AllKV P) (hr : r.AllKV P) : (AvlTree.balance k v l r).AllKV P := by
  unfold AvlTree.balance; split_ifs
  · cases l with | empty => exact ⟨hk, hl, hr⟩ | node _ _ _ _ lr =>
      rcases hl with ⟨hkl, hll, hlr⟩; cases lr with | empty => exact ⟨hkl, hll, ⟨hk, trivial, hr⟩⟩ | node _ _ _ _ _ =>
        rcases hlr with ⟨a, b, c⟩; simp only [AvlTree.balanceLeft]; split_ifs <;> [exact ⟨a, ⟨hkl, hll, b⟩, ⟨hk, c, hr⟩⟩; exact ⟨hkl, hll, ⟨hk, ⟨a, b, c⟩, hr⟩⟩]
  · cases r with | empty => exact ⟨hk, hl, hr⟩ | node _ _ _ rl _ =>
      rcases hr with ⟨hkr, hrl, hrr⟩; cases rl with | empty => exact ⟨hkr, ⟨hk, hl, trivial⟩, hrr⟩ | node _ _ _ _ _ =>
        rcases hrl with ⟨a, b, c⟩; simp only [AvlTree.balanceRight]; split_ifs <;> [exact ⟨a, ⟨hk, hl, b⟩, ⟨hkr, c, hrr⟩⟩; exact ⟨hkr, ⟨hk, hl, ⟨a, b, c⟩⟩, hrr⟩]
  · exact ⟨hk, hl, hr⟩
theorem AvlTree.AllKV_insert {P : List UInt8 → FVal → Prop} {t : AvlTree} {k : List UInt8} {v : FVal} (ht : t.AllKV P) (hkv : P k v) : (t.insert k v).AllKV P := by
  induction t with | empty => exact ⟨hkv, trivial, trivial⟩ | node _ _ _ _ _ ihl ihr =>
    rcases ht with ⟨hk0, hl, hr⟩; simp only [AvlTree.insert]; split_ifs with heq
    · subst heq; exact ⟨hkv, hl, hr⟩
    · exact AvlTree.AllKV_balance hk0 (ihl hl) hr
    · exact AvlTree.AllKV_balance hk0 hl (ihr hr)
theorem AvlTree.AllKeys_insert {P : List UInt8 → Prop} {t : AvlTree} {k : List UInt8} {v : FVal} (ht : t.AllKeys P) (hk : P k) : (t.insert k v).AllKeys P := AvlTree.AllKV_insert ht hk
private theorem avl_rot1_arith {a b c : Nat} (h1 : 1 + max a b = c + 2) (h2 : a ≤ b + 1) (h3 : ¬a < b) :
    b ≤ c + 1 ∧ c ≤ b + 1 ∧ a ≤ 1 + max b c + 1 ∧ 1 + max b c ≤ a + 1 ∧ c + 2 ≤ 1 + max a (1 + max b c) ∧ 1 + max a (1 + max b c) ≤ c + 3 := by
  have hba : b ≤ a := Nat.not_lt.mp h3; rw [Nat.max_eq_left hba, Nat.add_comm 1 a] at h1; have ha : a = c + 1 := Nat.succ.inj h1; subst ha
  have hcb : c ≤ b := Nat.le_of_succ_le_succ h2; have hab : c + 1 ≤ 1 + b := by rw [Nat.add_comm 1 b]; exact Nat.succ_le_succ hcb
  rw [Nat.max_eq_left hcb, Nat.max_eq_right hab]; have h1b : 1 + b ≤ c + 2 := by rw [Nat.add_comm 1 b]; exact Nat.succ_le_succ hba
  have hc2 : 1 + (c + 1) = c + 2 := Nat.add_comm 1 (c + 1); have hc3 : 1 + (c + 2) = c + 3 := Nat.add_comm 1 (c + 2)
  exact ⟨hba, Nat.le_trans hcb (Nat.le_succ _), Nat.le_trans hab (Nat.le_succ _), h1b, hc2 ▸ Nat.add_le_add_left hab 1, hc3 ▸ Nat.add_le_add_left h1b 1⟩
private theorem avl_rot2_arith {a x y c : Nat} (h1 : 1 + max a (1 + max x y) = c + 2) (h2 : 1 + max x y ≤ a + 1) (h3 : a < 1 + max x y) (h4 : x ≤ y + 1) (h5 : y ≤ x + 1) :
    a ≤ x + 1 ∧ x ≤ a + 1 ∧ y ≤ c + 1 ∧ c ≤ y + 1 ∧ 1 + max a x ≤ 1 + max y c + 1 ∧ 1 + max y c ≤ 1 + max a x + 1 ∧
    c + 2 ≤ 1 + max (1 + max a x) (1 + max y c) ∧ 1 + max (1 + max a x) (1 + max y c) ≤ c + 3 := by
  rw [Nat.max_eq_right (Nat.le_of_lt h3), Nat.add_comm 1 (1 + max x y)] at h1
  have hm1 : 1 + max x y = c + 1 := Nat.succ.inj h1; have hm : max x y = c := Nat.succ.inj (by rw [Nat.add_comm] at hm1; exact hm1)
  rw [hm1] at h3 h2; have ha : a = c := Nat.le_antisymm (Nat.le_of_lt_succ h3) (Nat.le_of_succ_le_succ h2)
  have hx : x ≤ c := hm ▸ Nat.le_max_left x y; have hy : y ≤ c := hm ▸ Nat.le_max_right x y
  have hxy : x = c ∨ y = c := (Nat.le_total x y).elim (fun h => Or.inr (by rw [Nat.max_eq_right h] at hm; exact hm)) (fun h => Or.inl (by rw [Nat.max_eq_left h] at hm; exact hm))
  have hxc : c ≤ x + 1 := hxy.elim (fun h => h ▸ Nat.le_succ _) (fun h => h ▸ h5); have hyc : c ≤ y + 1 := hxy.elim (fun h => h ▸ h4) (fun h => h ▸ Nat.le_succ _)
  rw [ha, Nat.max_eq_left hx, Nat.max_eq_right hy, Nat.max_self]; have hc2 : 1 + (1 + c) = c + 2 := by rw [Nat.add_comm 1 c, Nat.add_comm 1 (c + 1)]
  exact ⟨hxc, Nat.le_trans hx (Nat.le_succ _), Nat.le_trans hy (Nat.le_succ _), hyc, Nat.le_succ _, Nat.le_succ _, hc2 ▸ Nat.le_refl _, hc2 ▸ Nat.le_succ _⟩

private theorem rotRight_wf {k kl : List UInt8} {v vl : FVal} {hl : Nat} {ll lr r : AvlTree}
    (hllwf : ll.wf) (hlrwf : lr.wf) (hrwf : r.wf) (hllk : ll.AllKeys (fun x => bytesLtBool x kl = true)) (hlrk : lr.AllKeys (fun x => bytesLtBool kl x = true))
    (hkl_k : bytesLtBool kl k = true) (hlr_k : lr.AllKeys (fun x => bytesLtBool x k = true)) (hrk : r.AllKeys (fun x => bytesLtBool k x = true))
    (hhl : hl = 1 + max ll.height lr.height) (hb1 : ll.height ≤ lr.height + 1) (hbal : hl = r.height + 2) (hlt : ¬ll.height < lr.height) :
    (AvlTree.mkNode kl vl ll (AvlTree.mkNode k v lr r)).wf ∧ r.height + 2 ≤ (AvlTree.mkNode kl vl ll (AvlTree.mkNode k v lr r)).height ∧ (AvlTree.mkNode kl vl ll (AvlTree.mkNode k v lr r)).height ≤ r.height + 3 := by
  have h := avl_rot1_arith (a := ll.height) (b := lr.height) (c := r.height) (hhl ▸ hbal) hb1 hlt
  exact ⟨⟨hllwf, ⟨hlrwf, hrwf, hlr_k, hrk, rfl, h.1, h.2.1⟩, hllk, ⟨hkl_k, hlrk, hrk.mono (fun _ _ hx => bytesLtBool_trans hkl_k hx)⟩, rfl, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2.1, h.2.2.2.2.2⟩
private theorem rotLeft_wf {k kr : List UInt8} {v vr : FVal} {hr : Nat} {l rl rr : AvlTree}
    (hlwf : l.wf) (hrlwf : rl.wf) (hrrwf : rr.wf) (hlk : l.AllKeys (fun x => bytesLtBool x k = true)) (hk_kr : bytesLtBool k kr = true)
    (hrl_k : rl.AllKeys (fun x => bytesLtBool k x = true)) (hrlk : rl.AllKeys (fun x => bytesLtBool x kr = true)) (hrrk : rr.AllKeys (fun x => bytesLtBool kr x = true))
    (hhr : hr = 1 + max rl.height rr.height) (hb2 : rr.height ≤ rl.height + 1) (hbal : hr = l.height + 2) (hlt : ¬rr.height < rl.height) :
    (AvlTree.mkNode kr vr (AvlTree.mkNode k v l rl) rr).wf ∧ l.height + 2 ≤ (AvlTree.mkNode kr vr (AvlTree.mkNode k v l rl) rr).height ∧ (AvlTree.mkNode kr vr (AvlTree.mkNode k v l rl) rr).height ≤ l.height + 3 := by
  have h := avl_rot1_arith (a := rr.height) (b := rl.height) (c := l.height) (by rw [Nat.max_comm, ← hhr, hbal]) hb2 hlt
  exact ⟨⟨⟨hlwf, hrlwf, hlk, hrl_k, rfl, h.2.1, h.1⟩, hrrwf, ⟨hk_kr, hlk.mono (fun _ _ hx => bytesLtBool_trans hx hk_kr), hrlk⟩, hrrk, rfl,
    by change 1 + max l.height rl.height ≤ rr.height + 1; rw [Nat.max_comm]; exact h.2.2.2.1, by change rr.height ≤ 1 + max l.height rl.height + 1; rw [Nat.max_comm]; exact h.2.2.1⟩,
    by change l.height + 2 ≤ 1 + max (1 + max l.height rl.height) rr.height; rw [Nat.max_comm, Nat.max_comm l.height]; exact h.2.2.2.2.1,
    by change 1 + max (1 + max l.height rl.height) rr.height ≤ l.height + 3; rw [Nat.max_comm, Nat.max_comm l.height]; exact h.2.2.2.2.2⟩
private theorem AvlTree.balanceLeft_wf {k : List UInt8} {v : FVal} {l r : AvlTree} (hlwf : l.wf) (hrwf : r.wf)
    (hlk : l.AllKeys (fun x => bytesLtBool x k = true)) (hrk : r.AllKeys (fun x => bytesLtBool k x = true)) (hbal : l.height = r.height + 2) :
    (AvlTree.balanceLeft k v l r).wf ∧ r.height + 2 ≤ (AvlTree.balanceLeft k v l r).height ∧ (AvlTree.balanceLeft k v l r).height ≤ r.height + 3 := by
  cases l with | empty => cases hbal | node kl vl hl ll lr =>
    rcases hlwf with ⟨hllwf, hlrwf, hllk, hlrk, hhl, hb1, hb2⟩; rcases hlk with ⟨hkl_k, _, hlr_k⟩
    cases lr with | empty => exact rotRight_wf hllwf hlrwf hrwf hllk hlrk hkl_k hlr_k hrk hhl hb1 hbal (Nat.not_lt_zero _) | node klr vlr hlr lrl lrr =>
      simp only [AvlTree.balanceLeft]; split_ifs with hlt
      · rcases hlrwf with ⟨hlrlwf, hlrrwf, hlrlk, hlrrk, hhlr, hlb1, hlb2⟩; rcases hlrk with ⟨hkl_klr, hlrl_kl, hlrr_kl⟩; rcases hlr_k with ⟨hklr_k, hlrl_k, hlrr_k⟩
        have h := avl_rot2_arith (a := ll.height) (x := lrl.height) (y := lrr.height) (c := r.height)
          (by change hl = 1 + max ll.height hlr at hhl; rw [← hhlr, ← hhl]; exact hbal) (by change hlr ≤ ll.height + 1 at hb2; rwa [hhlr] at hb2) (by rwa [hhlr] at hlt) hlb1 hlb2
        exact ⟨⟨⟨hllwf, hlrlwf, hllk, hlrl_kl, rfl, h.1, h.2.1⟩, ⟨hlrrwf, hrwf, hlrr_k, hrk, rfl, h.2.2.1, h.2.2.2.1⟩,
          ⟨hkl_klr, hllk.mono (fun _ _ hx => bytesLtBool_trans hx hkl_klr), hlrlk⟩, ⟨hklr_k, hlrrk, hrk.mono (fun _ _ hx => bytesLtBool_trans hklr_k hx)⟩,
          rfl, h.2.2.2.2.1, h.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
      · exact rotRight_wf hllwf hlrwf hrwf hllk hlrk hkl_k hlr_k hrk hhl hb1 hbal hlt
private theorem AvlTree.balanceRight_wf {k : List UInt8} {v : FVal} {l r : AvlTree} (hlwf : l.wf) (hrwf : r.wf)
    (hlk : l.AllKeys (fun x => bytesLtBool x k = true)) (hrk : r.AllKeys (fun x => bytesLtBool k x = true)) (hbal : r.height = l.height + 2) :
    (AvlTree.balanceRight k v l r).wf ∧ l.height + 2 ≤ (AvlTree.balanceRight k v l r).height ∧ (AvlTree.balanceRight k v l r).height ≤ l.height + 3 := by
  cases r with | empty => cases hbal | node kr vr hr rl rr =>
    rcases hrwf with ⟨hrlwf, hrrwf, hrlk, hrrk, hhr, hb1, hb2⟩; rcases hrk with ⟨hk_kr, hrl_k, _⟩
    cases rl with | empty => exact rotLeft_wf hlwf hrlwf hrrwf hlk hk_kr hrl_k hrlk hrrk hhr hb2 hbal (Nat.not_lt_zero _) | node krl vrl hrl rll rlr =>
      simp only [AvlTree.balanceRight]; split_ifs with hlt
      · rcases hrlwf with ⟨hrllwf, hrlrwf, hrllk, hrlrk, hhrl, hrb1, hrb2⟩; rcases hrlk with ⟨hkrl_kr, hrll_kr, hrlr_kr⟩; rcases hrl_k with ⟨hk_krl, hrll_k, hrlr_k⟩
        have h := avl_rot2_arith (a := rr.height) (x := rlr.height) (y := rll.height) (c := l.height)
          (by change hr = 1 + max hrl rr.height at hhr; rw [Nat.max_comm, Nat.max_comm rlr.height, ← hhrl, ← hhr]; exact hbal)
          (by change hrl ≤ rr.height + 1 at hb1; rw [Nat.max_comm, ← hhrl]; exact hb1) (by rw [Nat.max_comm, ← hhrl]; exact hlt) hrb2 hrb1
        exact ⟨⟨⟨hlwf, hrllwf, hlk, hrll_k, rfl, h.2.2.2.1, h.2.2.1⟩, ⟨hrlrwf, hrrwf, hrlr_kr, hrrk, rfl, h.2.1, h.1⟩,
          ⟨hk_krl, hlk.mono (fun _ _ hx => bytesLtBool_trans hx hk_krl), hrllk⟩, ⟨hkrl_kr, hrlrk, hrrk.mono (fun _ _ hx => bytesLtBool_trans hkrl_kr hx)⟩, rfl,
          by change 1 + max l.height rll.height ≤ 1 + max rlr.height rr.height + 1; rw [Nat.max_comm l.height, Nat.max_comm rlr.height]; exact h.2.2.2.2.2.1,
          by change 1 + max rlr.height rr.height ≤ 1 + max l.height rll.height + 1; rw [Nat.max_comm l.height, Nat.max_comm rlr.height]; exact h.2.2.2.2.1⟩,
          by change l.height + 2 ≤ 1 + max (1 + max l.height rll.height) (1 + max rlr.height rr.height); rw [Nat.max_comm, Nat.max_comm l.height, Nat.max_comm rlr.height]; exact h.2.2.2.2.2.2.1,
          by change 1 + max (1 + max l.height rll.height) (1 + max rlr.height rr.height) ≤ l.height + 3; rw [Nat.max_comm, Nat.max_comm l.height, Nat.max_comm rlr.height]; exact h.2.2.2.2.2.2.2⟩
      · exact rotLeft_wf hlwf hrlwf hrrwf hlk hk_kr hrl_k hrlk hrrk hhr hb2 hbal hlt
private theorem avl_ins_rot_eq {a a' b : Nat} (hb : a ≤ b + 1) (hhi : a' ≤ a + 1) (hL : b + 1 < a') : a' = b + 2 := Nat.le_antisymm (Nat.le_trans hhi (Nat.succ_le_succ hb)) hL
private theorem avl_ins_rot_hb {a a' b h x : Nat} (hh : h = 1 + max a b) (hb : a ≤ b + 1) (hhi : a' ≤ a + 1) (hL : b + 1 < a') (hx1 : b + 2 ≤ x) (hx2 : x ≤ b + 3) : h ≤ x ∧ x ≤ h + 1 := by
  have ha : a = b + 1 := Nat.le_antisymm hb (Nat.le_of_succ_le_succ (Nat.le_trans hL hhi))
  have hh2 : h = b + 2 := by rw [hh, ha, Nat.max_eq_left (Nat.le_succ b), Nat.add_comm]
  exact ⟨hh2 ▸ hx1, hh2 ▸ hx2⟩
private theorem avl_ins_keep_hb {a a' b h : Nat} (hh : h = 1 + max a b) (hlo : a ≤ a') (hhi : a' ≤ a + 1) : h ≤ 1 + max a' b ∧ 1 + max a' b ≤ h + 1 :=
  ⟨by rw [hh]; exact Nat.add_le_add_left (Nat.max_le.mpr ⟨Nat.le_trans hlo (Nat.le_max_left _ _), Nat.le_max_right _ _⟩) 1,
   by rw [hh, Nat.add_assoc]; exact Nat.add_le_add_left (Nat.max_le.mpr ⟨Nat.le_trans hhi (Nat.succ_le_succ (Nat.le_max_left _ _)), Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _)⟩) 1⟩
private theorem AvlTree.insert_wf_aux (t : AvlTree) (k : List UInt8) (v : FVal) (hwf : t.wf) :
    (t.insert k v).wf ∧ t.height ≤ (t.insert k v).height ∧ (t.insert k v).height ≤ t.height + 1 := by
  induction t with | empty => exact ⟨⟨trivial, trivial, trivial, trivial, rfl, Nat.le_succ 0, Nat.le_succ 0⟩, Nat.zero_le 1, Nat.le_refl 1⟩ | node k0 v0 h l r ihl ihr =>
    rcases hwf with ⟨hlwf, hrwf, hlk, hrk, hh, hb1, hb2⟩; simp only [AvlTree.insert]; split_ifs with heq hlt
    · exact ⟨⟨hlwf, hrwf, hlk, hrk, hh, hb1, hb2⟩, Nat.le_refl _, Nat.le_succ _⟩
    · obtain ⟨hl'wf, hlo, hhi⟩ := ihl hlwf; have hl'k := AvlTree.AllKeys_insert (v := v) hlk hlt; unfold AvlTree.balance; split_ifs with hL hR
      · obtain ⟨hwf', h1, h2⟩ := AvlTree.balanceLeft_wf hl'wf hrwf hl'k hrk (avl_ins_rot_eq hb1 hhi hL); exact ⟨hwf', avl_ins_rot_hb hh hb1 hhi hL h1 h2⟩
      · exact absurd hR (Nat.not_lt.mpr (Nat.le_trans hb2 (Nat.succ_le_succ hlo)))
      · exact ⟨⟨hl'wf, hrwf, hl'k, hrk, rfl, Nat.not_lt.mp hL, Nat.not_lt.mp hR⟩, avl_ins_keep_hb hh hlo hhi⟩
    · obtain ⟨hr'wf, hlo, hhi⟩ := ihr hrwf; have hr'k := AvlTree.AllKeys_insert (v := v) hrk (bytesLtBool_gt_of_ne_not_lt heq hlt)
      have hhc : h = 1 + max r.height l.height := by rw [hh, Nat.max_comm]
      unfold AvlTree.balance; split_ifs with hL hR
      · exact absurd hL (Nat.not_lt.mpr (Nat.le_trans hb1 (Nat.succ_le_succ hlo)))
      · obtain ⟨hwf', h1, h2⟩ := AvlTree.balanceRight_wf hlwf hr'wf hlk hr'k (avl_ins_rot_eq hb2 hhi hR); exact ⟨hwf', avl_ins_rot_hb hhc hb2 hhi hR h1 h2⟩
      · have hk := avl_ins_keep_hb hhc hlo hhi; rw [Nat.max_comm] at hk; exact ⟨⟨hlwf, hr'wf, hlk, hr'k, rfl, Nat.not_lt.mp hL, Nat.not_lt.mp hR⟩, hk⟩
theorem AvlTree.insert_wf {t : AvlTree} (hwf : t.wf) (k : List UInt8) (v : FVal) : (t.insert k v).wf := (AvlTree.insert_wf_aux t k v hwf).1
theorem AvlTree.height_insert_le {t : AvlTree} (hwf : t.wf) (k : List UInt8) (v : FVal) : (t.insert k v).height ≤ t.height + 1 := (AvlTree.insert_wf_aux t k v hwf).2.2
private theorem AvlTree.lookup_rotRight {k kl : List UInt8} {v vl : FVal} {h hl : Nat} {ll lr r : AvlTree} (q : List UInt8) (hkl : bytesLtBool kl k = true) :
    (AvlTree.mkNode kl vl ll (AvlTree.mkNode k v lr r)).lookup q = (AvlTree.node k v h (.node kl vl hl ll lr) r).lookup q := by
  simp only [AvlTree.mkNode, AvlTree.lookup]; rcases bytesLtBool_trichotomy q kl with hqkl | rfl | hklq
  · have hqk := bytesLtBool_trans hqkl hkl; simp only [bytesLtBool_ne_of_true hqkl, hqkl, bytesLtBool_ne_of_true hqk, hqk, ↓reduceIte]
  · simp only [bytesLtBool_ne_of_true hkl, hkl, ↓reduceIte]
  · simp only [(bytesLtBool_ne_of_true hklq).symm, bytesLtBool_asymm hklq, Bool.false_eq_true, ↓reduceIte]
private theorem AvlTree.lookup_rotLeft {k kr : List UInt8} {v vr : FVal} {h hr : Nat} {l rl rr : AvlTree} (q : List UInt8) (hkr : bytesLtBool k kr = true) :
    (AvlTree.mkNode kr vr (AvlTree.mkNode k v l rl) rr).lookup q = (AvlTree.node k v h l (.node kr vr hr rl rr)).lookup q := by
  simp only [AvlTree.mkNode, AvlTree.lookup]; rcases bytesLtBool_trichotomy q kr with hqkr | rfl | hkrq
  · simp only [bytesLtBool_ne_of_true hqkr, hqkr, ↓reduceIte]
  · simp only [(bytesLtBool_ne_of_true hkr).symm, bytesLtBool_asymm hkr, Bool.false_eq_true, ↓reduceIte]
  · have hkq := bytesLtBool_trans hkr hkrq; simp only [(bytesLtBool_ne_of_true hkq).symm, bytesLtBool_asymm hkq, (bytesLtBool_ne_of_true hkrq).symm, bytesLtBool_asymm hkrq, Bool.false_eq_true, ↓reduceIte]
private theorem AvlTree.lookup_balance {k : List UInt8} {v : FVal} {l r : AvlTree} (q : List UInt8)
    (hlwf : l.wf) (hrwf : r.wf) (hlk : l.AllKeys (fun x => bytesLtBool x k = true)) (hrk : r.AllKeys (fun x => bytesLtBool k x = true)) : (AvlTree.balance k v l r).lookup q = (AvlTree.mkNode k v l r).lookup q := by
  unfold AvlTree.balance; split_ifs
  · cases l with | empty => rfl | node _ _ _ _ lr =>
      rcases hlwf with ⟨_, _, _, hlrk, _, _, _⟩; rcases hlk with ⟨hkl_k, _, hlr_k⟩
      cases lr with | empty => exact AvlTree.lookup_rotRight q hkl_k | node _ _ _ _ _ =>
        simp only [AvlTree.balanceLeft]; split_ifs
        · rw [AvlTree.lookup_rotRight (h := 0) (hl := 0) q hlr_k.1]; (conv_lhs => rw [AvlTree.lookup]); (conv_rhs => unfold AvlTree.mkNode; rw [AvlTree.lookup])
          split_ifs <;> first | rfl | exact AvlTree.lookup_rotLeft q hlrk.1
        · exact AvlTree.lookup_rotRight q hkl_k
  · cases r with | empty => rfl | node _ _ _ rl _ =>
      rcases hrwf with ⟨_, _, hrlk, _, _, _, _⟩; rcases hrk with ⟨hk_kr, hrl_k, _⟩
      cases rl with | empty => exact AvlTree.lookup_rotLeft q hk_kr | node _ _ _ _ _ =>
        simp only [AvlTree.balanceRight]; split_ifs
        · rw [AvlTree.lookup_rotLeft (h := 0) (hr := 0) q hrl_k.1]; (conv_lhs => rw [AvlTree.lookup]); (conv_rhs => unfold AvlTree.mkNode; rw [AvlTree.lookup])
          split_ifs <;> first | rfl | exact AvlTree.lookup_rotRight q hrlk.1
        · exact AvlTree.lookup_rotLeft q hk_kr
  · rfl
theorem AvlTree.lookup_insert_self {t : AvlTree} (hwf : t.wf) (k : List UInt8) (v : FVal) : (t.insert k v).lookup k = some v := by
  induction t with | empty => simp only [AvlTree.insert, AvlTree.lookup, ↓reduceIte] | node _ _ _ _ _ ihl ihr =>
    rcases hwf with ⟨hlwf, hrwf, hlk, hrk, _, _, _⟩; simp only [AvlTree.insert]; split_ifs with heq hlt
    · subst heq; simp only [AvlTree.lookup, ↓reduceIte]
    · rw [AvlTree.lookup_balance k (AvlTree.insert_wf hlwf k v) hrwf (AvlTree.AllKeys_insert hlk hlt) hrk]; simp only [AvlTree.mkNode, AvlTree.lookup, heq, hlt, ↓reduceIte, ihl hlwf]
    · rw [AvlTree.lookup_balance k hlwf (AvlTree.insert_wf hrwf k v) hlk (AvlTree.AllKeys_insert hrk (bytesLtBool_gt_of_ne_not_lt heq hlt))]
      have hltf := Bool.eq_false_iff.mpr hlt; simp only [AvlTree.mkNode, AvlTree.lookup, heq, hltf, Bool.false_eq_true, ↓reduceIte, ihr hrwf]
theorem AvlTree.lookup_insert_ne {t : AvlTree} (hwf : t.wf) {k q : List UInt8} (v : FVal) (hne : q ≠ k) : (t.insert k v).lookup q = t.lookup q := by
  induction t with | empty => simp only [AvlTree.insert, AvlTree.lookup, hne, ↓reduceIte]; split_ifs <;> rfl | node _ _ _ _ _ ihl ihr =>
    rcases hwf with ⟨hlwf, hrwf, hlk, hrk, _, _, _⟩; simp only [AvlTree.insert]; split_ifs with heq hlt
    · subst heq; simp only [AvlTree.lookup, hne, ↓reduceIte]
    · rw [AvlTree.lookup_balance q (AvlTree.insert_wf hlwf k v) hrwf (AvlTree.AllKeys_insert hlk hlt) hrk]; simp only [AvlTree.mkNode, AvlTree.lookup]; split_ifs <;> first | rfl | exact ihl hlwf
    · rw [AvlTree.lookup_balance q hlwf (AvlTree.insert_wf hrwf k v) hlk (AvlTree.AllKeys_insert hrk (bytesLtBool_gt_of_ne_not_lt heq hlt))]; simp only [AvlTree.mkNode, AvlTree.lookup]; split_ifs <;> first | rfl | exact ihr hrwf
private theorem AvlTree.size_balance (k : List UInt8) (v : FVal) (l r : AvlTree) : (AvlTree.balance k v l r).size = 1 + l.size + r.size := by
  unfold AvlTree.balance; split_ifs
  · cases l with | empty => rfl | node _ _ _ _ lr => cases lr with
      | empty => simp only [AvlTree.balanceLeft, AvlTree.mkNode, AvlTree.size, Nat.add_zero]; ac_rfl
      | node _ _ _ _ _ => simp only [AvlTree.balanceLeft]; split_ifs <;> (simp only [AvlTree.mkNode, AvlTree.size]; ac_rfl)
  · cases r with | empty => rfl | node _ _ _ rl _ => cases rl with
      | empty => simp only [AvlTree.balanceRight, AvlTree.mkNode, AvlTree.size, Nat.add_zero]; ac_rfl
      | node _ _ _ _ _ => simp only [AvlTree.balanceRight]; split_ifs <;> (simp only [AvlTree.mkNode, AvlTree.size]; ac_rfl)
  · rfl
theorem AvlTree.size_insert_le (t : AvlTree) (k : List UInt8) (v : FVal) : (t.insert k v).size ≤ t.size + 1 := by
  induction t with | empty => exact Nat.le_refl 1 | node _ _ _ l r ihl ihr =>
    simp only [AvlTree.insert]; split_ifs
    · exact Nat.le_succ _
    · rw [AvlTree.size_balance]; simp only [AvlTree.size]; rw [Nat.add_right_comm (1 + l.size)]; exact Nat.add_le_add_right (Nat.add_le_add_left ihl 1) _
    · rw [AvlTree.size_balance]; simp only [AvlTree.size]; rw [Nat.add_assoc (1 + l.size)]; exact Nat.add_le_add_left ihr _
theorem AvlTree.two_pow_half_height_le {t : AvlTree} (hwf : t.wf) : 2 ^ (t.height / 2) ≤ t.size + 1 := by
  induction t with | empty => exact Nat.le_refl 1 | node _ _ h l r ihl ihr =>
    rcases hwf with ⟨hlwf, hrwf, _, _, hh, hb1, hb2⟩; have hl := ihl hlwf; have hr := ihr hrwf; change 2 ^ (h / 2) ≤ 1 + l.size + r.size + 1
    by_cases h2 : h < 2
    · rw [Nat.div_eq_of_lt h2]; exact Nat.succ_le_succ (Nat.zero_le _)
    · set m := h / 2 - 1; have hm : h / 2 = m + 1 ∧ m ≤ l.height / 2 ∧ m ≤ r.height / 2 := by omega
      have hpl := Nat.le_trans (Nat.pow_le_pow_right (n := 2) (by decide) hm.2.1) hl; have hpr := Nat.le_trans (Nat.pow_le_pow_right (n := 2) (by decide) hm.2.2) hr
      rw [hm.1, Nat.pow_succ, Nat.mul_two]; exact Nat.le_trans (Nat.add_le_add hpl hpr) (Nat.le_of_eq (by ac_rfl))
theorem AvlTree.height_bound {t : AvlTree} (hwf : t.wf) : t.height ≤ 2 * Nat.log2 (t.size + 1) + 1 := by
  have := (Nat.le_log2 (Nat.add_one_ne_zero t.size)).mpr (AvlTree.two_pow_half_height_le hwf); omega
theorem optToFVal_fitsW {w : Nat} {ov : Option FVal} (hw : Fits w 1) (hv : ∀ v, ov = some v → v.fitsW w) : (optToFVal ov).fitsW w := by
  cases ov with | none => exact ⟨Nat.lt_trans (by decide : 0 < 1) hw, trivial⟩ | some v => exact ⟨hw, hv v rfl⟩
theorem AvlTree.toFVal_fitsW {w : Nat} {t : AvlTree} (hw : Fits w 5) (hwf : t.wf) (hh : Fits w t.height) (hkv : t.AllKV (fun k v => Fits w k.length ∧ v.fitsW w)) : t.toFVal.fitsW w := by
  induction t with | empty => exact ⟨Nat.lt_trans (by decide : 0 < 5) hw, trivial⟩ | node _ _ h l r ihl ihr =>
    rcases hwf with ⟨hlwf, hrwf, _, _, hheq, _, _⟩; rcases hkv with ⟨⟨hk, hv⟩, hlkv, hrkv⟩
    have hhl : Fits w l.height := Nat.lt_of_le_of_lt (by rw [hheq, Nat.add_comm]; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _)) hh
    have hhr : Fits w r.height := Nat.lt_of_le_of_lt (by rw [hheq, Nat.add_comm]; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _)) hh
    exact ⟨Nat.lt_trans (by decide : 1 < 5) hw, hw, hk, hv, hh, ihl hlwf hhl hlkv, ihr hrwf hhr hrkv, trivial⟩

/-! ## 3. `FunVM` AVL Implementation (`avlFns`) -/
@[expose] def seqList : List FStmt → FStmt | [] => .skip | [s] => s | s :: ss => .seq s (seqList ss)
@[expose] def avlUnpackNode (t p k v l r : FVar) : FStmt := seqList [.getPay p t, .getField k p 0, .getField v p 1, .getField l p 3, .getField r p 4]
abbrev avlHeightId  (b : Nat) : Nat := b
abbrev avlMkNodeId  (b : Nat) : Nat := b + 1
abbrev avlBalanceId (b : Nat) : Nat := b + 2
abbrev avlGetId     (b : Nat) : Nat := b + 3
abbrev avlInsertId  (b : Nat) : Nat := b + 4
@[expose] def avlHeightFn : FFunc :=
  { arity := 1, nLocals := 4, body := .seq (seqList [.getTag 1 0, .constNat 2 0, .natOp 3 .eq 1 2]) (.ifTrue 3 (.mov 0 2) (seqList [.getPay 1 0, .getField 0 1 2])) }
@[expose] def avlMkNodeFn (b : Nat) : FFunc :=
  { arity := 4, nLocals := 9, body := .seq (.call 4 (avlHeightId b) [2]) (.seq (.call 5 (avlHeightId b) [3]) (.seq (.natOp 6 .lt 4 5)
      (.seq (.ifTrue 6 (.mov 7 5) (.mov 7 4)) (seqList [.constNat 6 1, .natOp 7 .add 7 6, .mkTuple 8 [0, 1, 7, 2, 3], .mkTag 0 1 8])))) }
@[expose] def avlBalanceLeftStmt (b : Nat) : FStmt :=
  .seq (avlUnpackNode 2 9 10 11 12 13) (.seq (.call 14 (avlHeightId b) [12]) (.seq (.call 15 (avlHeightId b) [13]) (.seq (.natOp 8 .lt 14 15) (.ifTrue 8
    (.seq (avlUnpackNode 13 16 17 18 19 20) (.seq (.call 21 (avlMkNodeId b) [10, 11, 12, 19]) (.seq (.call 22 (avlMkNodeId b) [0, 1, 20, 3]) (.call 0 (avlMkNodeId b) [17, 18, 21, 22]))))
    (.seq (.call 21 (avlMkNodeId b) [0, 1, 13, 3]) (.call 0 (avlMkNodeId b) [10, 11, 12, 21]))))))
@[expose] def avlBalanceRightStmt (b : Nat) : FStmt :=
  .seq (avlUnpackNode 3 9 10 11 12 13) (.seq (.call 14 (avlHeightId b) [12]) (.seq (.call 15 (avlHeightId b) [13]) (.seq (.natOp 8 .lt 15 14) (.ifTrue 8
    (.seq (avlUnpackNode 12 16 17 18 19 20) (.seq (.call 21 (avlMkNodeId b) [0, 1, 2, 19]) (.seq (.call 22 (avlMkNodeId b) [10, 11, 20, 13]) (.call 0 (avlMkNodeId b) [17, 18, 21, 22]))))
    (.seq (.call 21 (avlMkNodeId b) [0, 1, 2, 12]) (.call 0 (avlMkNodeId b) [10, 11, 21, 13]))))))
@[expose] def avlBalanceFn (b : Nat) : FFunc :=
  { arity := 4, nLocals := 23, body := .seq (.call 4 (avlHeightId b) [2]) (.seq (.call 5 (avlHeightId b) [3])
      (.seq (.constNat 6 1) (.seq (seqList [.natOp 7 .add 5 6, .natOp 8 .lt 7 4]) (.ifTrue 8 (avlBalanceLeftStmt b)
        (.seq (seqList [.natOp 7 .add 4 6, .natOp 8 .lt 7 5]) (.ifTrue 8 (avlBalanceRightStmt b) (.call 0 (avlMkNodeId b) [0, 1, 2, 3]))))))) }
@[expose] def avlGetLoopBody : FStmt :=
  .seq (seqList [.getPay 5 2, .getField 6 5 0, .bytesEq 8 1 6]) (.ifTrue 8 (seqList [.getField 7 5 1, .mkTag 0 1 7, .constBool 3 false])
    (.seq (.bytesLt 8 1 6) (.seq (.ifTrue 8 (.getField 2 5 3) (.getField 2 5 4)) (seqList [.getTag 5 2, .natOp 3 .lt 4 5]))))
@[expose] def avlGetFn : FFunc :=
  { arity := 2, nLocals := 10, body := .seq (seqList [.mov 2 0, .constUnit 9, .mkTag 0 0 9, .constNat 4 0, .getTag 5 2, .natOp 3 .lt 4 5]) (.whileTrue 3 avlGetLoopBody) }
@[expose] def avlInsertFn (b : Nat) : FFunc :=
  { arity := 3, nLocals := 12, body := .seq (seqList [.getTag 3 0, .constNat 4 0, .natOp 5 .eq 3 4]) (.ifTrue 5 (seqList [.constNat 6 1, .mkTuple 11 [1, 2, 6, 0, 0], .mkTag 0 1 11])
      (.seq (avlUnpackNode 0 3 6 7 9 10) (.seq (.getField 8 3 2) (.seq (.bytesEq 5 1 6) (.ifTrue 5 (seqList [.mkTuple 11 [6, 2, 8, 9, 10], .mkTag 0 1 11])
        (.seq (.bytesLt 5 1 6) (.ifTrue 5 (.seq (.call 11 (avlInsertId b) [9, 1, 2]) (.call 0 (avlBalanceId b) [6, 7, 11, 10]))
          (.seq (.call 11 (avlInsertId b) [10, 1, 2]) (.call 0 (avlBalanceId b) [6, 7, 9, 11]))))))))) }
@[expose] def avlFns (b : Nat) : Array FFunc := #[avlHeightFn, avlMkNodeFn b, avlBalanceFn b, avlGetFn, avlInsertFn b]
@[expose] def avlMaxLocals : Nat := 23
@[expose] def HasAvlFns (p : FProg) (b : Nat) : Prop := ∀ i (hi : i < (avlFns b).size), p[b + i]? = some (avlFns b)[i]
theorem HasAvlFns.self : HasAvlFns (avlFns 0) 0 := fun i hi => by rw [Nat.zero_add, Array.getElem?_eq_getElem hi]
theorem HasAvlFns.get_height  {p : FProg} {b : Nat} (h : HasAvlFns p b) : p[avlHeightId b]?  = some avlHeightFn      := h 0 (Nat.zero_lt_succ 4)
theorem HasAvlFns.get_mkNode  {p : FProg} {b : Nat} (h : HasAvlFns p b) : p[avlMkNodeId b]?  = some (avlMkNodeFn b)  := h 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 3))
theorem HasAvlFns.get_balance {p : FProg} {b : Nat} (h : HasAvlFns p b) : p[avlBalanceId b]? = some (avlBalanceFn b) := h 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2)))
theorem HasAvlFns.get_get     {p : FProg} {b : Nat} (h : HasAvlFns p b) : p[avlGetId b]?     = some avlGetFn         := h 3 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))))
theorem HasAvlFns.get_insert  {p : FProg} {b : Nat} (h : HasAvlFns p b) : p[avlInsertId b]?  = some (avlInsertFn b)  := h 4 (Nat.lt_succ_self 4)
private theorem mv_seq {s1 s2 : FStmt} {n : Nat} (h1 : s1.maxVar ≤ n) (h2 : s2.maxVar ≤ n) : (FStmt.seq s1 s2).maxVar ≤ n := Nat.max_le.mpr ⟨h1, h2⟩
private theorem mv_if {c : FVar} {s1 s2 : FStmt} {n : Nat} (hc : c < n) (h1 : s1.maxVar ≤ n) (h2 : s2.maxVar ≤ n) : (FStmt.ifTrue c s1 s2).maxVar ≤ n := Nat.max_le.mpr ⟨hc, Nat.max_le.mpr ⟨h1, h2⟩⟩
private theorem mv_call {d fn : Nat} {as : List FVar} {n : Nat} (h : max (d + 1) (listVarBound as) ≤ n) : (FStmt.call d fn as).maxVar ≤ n := h
theorem avlFns_wf (arities : Array Nat) (baseFnId w : Nat)
    (hAr : ∀ i (hi : i < (avlFns baseFnId).size), arities[baseFnId + i]? = some (avlFns baseFnId)[i].arity) (hw : Fits w avlMaxLocals) :
    ∀ i (hi : i < (avlFns baseFnId).size), (avlFns baseFnId)[i].wf arities w := by
  have h0 : ∃ a, arities[avlHeightId baseFnId]? = some a ∧ 1 = a := ⟨1, hAr 0 (Nat.zero_lt_succ 4), rfl⟩
  have h1 : ∃ a, arities[avlMkNodeId baseFnId]? = some a ∧ 4 = a := ⟨4, hAr 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 3)), rfl⟩
  have h2 : ∃ a, arities[avlBalanceId baseFnId]? = some a ∧ 4 = a := ⟨4, hAr 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2))), rfl⟩
  have h4 : ∃ a, arities[avlInsertId baseFnId]? = some a ∧ 3 = a := ⟨3, hAr 4 (Nat.lt_succ_self 4), rfl⟩
  have hf : ∀ n, n ≤ avlMaxLocals → Fits w n := fun _ hn => Nat.lt_of_le_of_lt hn hw
  have f0 := hf 0 (by decide); have f1 := hf 1 (by decide); have f2 := hf 2 (by decide); have f3 := hf 3 (by decide); have f4 := hf 4 (by decide); have f5 := hf 5 (by decide)
  intro i hi; match i, hi with
  | 0, _ => change avlHeightFn.wf arities w; dsimp only [FFunc.wf, FStmt.wf, avlHeightFn]; exact ⟨by decide, by decide, f4, by decide, ⟨⟨trivial, f0, trivial⟩, trivial, trivial, f2⟩⟩
  | 1, _ => change (avlMkNodeFn baseFnId).wf arities w; dsimp only [FFunc.wf, FStmt.wf, avlMkNodeFn]; exact ⟨by decide, by decide, hf 9 (by decide), mv_seq (mv_call (by decide)) (mv_seq (mv_call (by decide)) (by decide)), ⟨h0, h0, trivial, ⟨trivial, trivial⟩, f1, trivial, f5, f1⟩⟩
  | 2, _ => change (avlBalanceFn baseFnId).wf arities w; dsimp only [FFunc.wf, FStmt.wf, avlBalanceFn]
            have hL : (avlBalanceLeftStmt baseFnId).maxVar ≤ 23 := mv_seq (by decide) (mv_seq (mv_call (by decide)) (mv_seq (mv_call (by decide)) (mv_seq (by decide) (mv_if (by decide) (mv_seq (by decide) (mv_seq (mv_call (by decide)) (mv_seq (mv_call (by decide)) (mv_call (by decide))))) (mv_seq (mv_call (by decide)) (mv_call (by decide)))))))
            have hR : (avlBalanceRightStmt baseFnId).maxVar ≤ 23 := mv_seq (by decide) (mv_seq (mv_call (by decide)) (mv_seq (mv_call (by decide)) (mv_seq (by decide) (mv_if (by decide) (mv_seq (by decide) (mv_seq (mv_call (by decide)) (mv_seq (mv_call (by decide)) (mv_call (by decide))))) (mv_seq (mv_call (by decide)) (mv_call (by decide)))))))
            exact ⟨by decide, by decide, hw, mv_seq (mv_call (by decide)) (mv_seq (mv_call (by decide)) (mv_seq (by decide) (mv_seq (by decide) (mv_if (by decide) hL (mv_seq (by decide) (mv_if (by decide) hR (mv_call (by decide)))))))),
              ⟨h0, h0, f1, ⟨trivial, trivial⟩, ⟨⟨trivial, f0, f1, f3, f4⟩, h0, h0, trivial, ⟨⟨trivial, f0, f1, f3, f4⟩, h1, h1, h1⟩, ⟨h1, h1⟩⟩, ⟨trivial, trivial⟩, ⟨⟨trivial, f0, f1, f3, f4⟩, h0, h0, trivial, ⟨⟨trivial, f0, f1, f3, f4⟩, h1, h1, h1⟩, ⟨h1, h1⟩⟩, h1⟩⟩
  | 3, _ => change avlGetFn.wf arities w; dsimp only [FFunc.wf, FStmt.wf, avlGetFn]; exact ⟨by decide, by decide, hf 10 (by decide), by decide, ⟨⟨trivial, trivial, f0, f0, trivial, trivial⟩, ⟨trivial, f0, trivial⟩, ⟨f1, f1, trivial⟩, trivial, ⟨f3, f4⟩, trivial, trivial⟩⟩
  | 4, _ => change (avlInsertFn baseFnId).wf arities w; dsimp only [FFunc.wf, FStmt.wf, avlInsertFn]
            exact ⟨by decide, by decide, hf 12 (by decide), mv_seq (by decide) (mv_if (by decide) (by decide) (mv_seq (by decide) (mv_seq (by decide) (mv_seq (by decide) (mv_if (by decide) (by decide) (mv_seq (by decide) (mv_if (by decide) (mv_seq (mv_call (by decide)) (mv_call (by decide))) (mv_seq (mv_call (by decide)) (mv_call (by decide)))))))))),
              ⟨⟨trivial, f0, trivial⟩, ⟨f1, f5, f1⟩, ⟨trivial, f0, f1, f3, f4⟩, f2, trivial, ⟨f5, f1⟩, trivial, ⟨h4, h2⟩, ⟨h4, h2⟩⟩⟩
theorem avlFns_wf_of_hasAvlFns {p : FProg} {baseFnId w : Nat} (hp : HasAvlFns p baseFnId) (hw : Fits w avlMaxLocals) :
    ∀ i (hi : i < (avlFns baseFnId).size), (avlFns baseFnId)[i].wf (p.map FFunc.arity) w :=
  avlFns_wf (p.map FFunc.arity) baseFnId w (fun i hi => by rw [Array.getElem?_map, hp i hi]; rfl) hw

/-! ## 4. Big-Step Evaluation Proofs (`evalFStmt`) -/
@[expose] def avlGetStepConst    : Nat := 11
@[expose] def avlGetHeapConst    : Nat := 10
@[expose] def avlInsertStepConst : Nat := 188
@[expose] def avlInsertHeapConst : Nat := 130
@[expose] def avlBulkConst       : Nat := 2

section EvalProofs
variable {ι : Type} {W : OracleSpec ι} (oracleSem : OracleHandler W) (p : FProg)
private abbrev CostLe (st bk hp : Nat) (c : FCost) : Prop := c.steps ≤ st ∧ c.bulk ≤ bk ∧ c.q = 0 ∧ c.heap ≤ hp
private theorem CostLe.add {s1 b1 h1 s2 b2 h2 : Nat} {c1 c2 : FCost} (hc1 : CostLe s1 b1 h1 c1) (hc2 : CostLe s2 b2 h2 c2) : CostLe (s1 + s2) (b1 + b2) (h1 + h2) (c1 + c2) :=
  ⟨Nat.add_le_add hc1.1 hc2.1, Nat.add_le_add hc1.2.1 hc2.2.1, by change c1.q + c2.q = 0; rw [hc1.2.2.1, hc2.2.2.1], Nat.add_le_add hc1.2.2.2 hc2.2.2.2⟩
private theorem CostLe.mono {s1 b1 h1 s2 b2 h2 : Nat} {c : FCost} (hc : CostLe s1 b1 h1 c) (hs : s1 ≤ s2) (hb : b1 ≤ b2) (hh : h1 ≤ h2) : CostLe s2 b2 h2 c :=
  ⟨Nat.le_trans hc.1 hs, Nat.le_trans hc.2.1 hb, hc.2.2.1, Nat.le_trans hc.2.2.2 hh⟩
private theorem CostLe.lit (s b h : Nat) : CostLe s b h { steps := s, bulk := b, q := 0, heap := h } := ⟨Nat.le_refl _, Nat.le_refl _, rfl, Nat.le_refl _⟩
private theorem upd_ne {e : FEnv} {d i : FVar} {v w : FVal} (hne : i ≠ d) (h : e i = w) : Function.update e d v i = w := by rw [Function.update_of_ne hne, h]
private theorem bulk_hit_bound {a c h : Nat} (h1 : a ≤ c) (hh : 1 ≤ h) : a ≤ 2 * h * c :=
  Nat.le_trans h1 (Nat.le_trans (Nat.le_of_eq (Nat.one_mul c).symm) (Nat.mul_le_mul_right c (Nat.le_trans hh (Nat.le_mul_of_pos_left h (by decide : 0 < 2)))))
private theorem bulk_step_bound {a b c d h : Nat} (h1 : a ≤ c) (h2 : b ≤ 2 * d * c) (hd : d + 1 ≤ h) : a + a + b ≤ 2 * h * c :=
  Nat.le_trans (Nat.add_le_add (Nat.add_le_add h1 h1) h2) (by rw [← Nat.two_mul c, Nat.add_comm, ← Nat.add_mul, ← Nat.mul_one 2, ← Nat.mul_add 2, Nat.mul_one]; exact Nat.mul_le_mul_right c (Nat.mul_le_mul_left 2 hd))
private theorem lin_hit_le {k m c h : Nat} (hk : k ≤ m + c) (hh : 1 ≤ h) : k ≤ m * h + c :=
  Nat.le_trans hk (Nat.add_le_add_right (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left m hh) c)
private theorem lin_step_le {k m c d h : Nat} (hk : k ≤ m) (hd : d + 1 ≤ h) : k + (m * d + c) ≤ m * h + c := by
  rw [← Nat.add_assoc, Nat.add_comm k]; exact Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add_left hk (m * d)) (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left m hd)) c
private theorem CostLe.bal_dbl {c0 c5 cn1 cn2 cn3 : FCost} (h0 : CostLe 24 0 14 c0) (h5 : CostLe 5 0 0 c5) (hn1 : CostLe 36 0 28 cn1) (hn2 : CostLe 36 0 28 cn2) (hn3 : CostLe 36 0 28 cn3) :
    CostLe 138 0 98 (c0 + ({ steps := 1 } + (c5 + (cn1 + (cn2 + cn3))))) := h0.add ((CostLe.lit 1 0 0).add (h5.add (hn1.add (hn2.add hn3))))
private theorem CostLe.bal_sgl {c0 cn1 cn2 : FCost} (h0 : CostLe 24 0 14 c0) (hn1 : CostLe 36 0 28 cn1) (hn2 : CostLe 36 0 28 cn2) :
    CostLe 138 0 98 (c0 + ({ steps := 1 } + (cn1 + cn2))) := (h0.add ((CostLe.lit 1 0 0).add (hn1.add hn2))).mono (by decide) (by decide) (by decide)
private theorem CostLe.get_hd {a b : Nat} : CostLe 3 (min a b) 2 ({ steps := 1 } + ({ steps := 1 } + { steps := 1, bulk := min a b, heap := 2 })) :=
  ((CostLe.lit 1 0 0).add ((CostLe.lit 1 0 0).add (CostLe.lit 1 (min a b) 2))).mono (by decide) (by simp only [Nat.zero_add]; exact Nat.le_refl _) (by decide)
private theorem CostLe.get_body_cont {cb : FCost} {a b : Nat} (hcb : CostLe 2 0 0 cb) :
    CostLe 9 (min a b + min a b) 8 ({ steps := 1 } + ({ steps := 1 } + { steps := 1, bulk := min a b, heap := 2 }) + ({ steps := 1 } + ({ steps := 1, bulk := min a b, heap := 2 } + (cb + { steps := 2, heap := 4 })))) :=
  (CostLe.get_hd.add ((CostLe.lit 1 0 0).add ((CostLe.lit 1 (min a b) 2).add (hcb.add (CostLe.lit 2 0 4))))).mono (by decide) (by simp only [Nat.zero_add, Nat.add_zero]; exact Nat.le_refl _) (by decide)
private theorem CostLe.get_hit {c1 : FCost} {kl nl h : Nat} (hc : CostLe 7 (min kl nl) 7 c1) (hh : 1 ≤ h) : CostLe (10 * h + 1) (2 * h * kl) (8 * h) ({ steps := 1 } + c1 + { steps := 1 }) :=
  (((CostLe.lit 1 0 0).add hc).add (CostLe.lit 1 0 0)).mono (lin_hit_le (by decide) hh) (by simp only [Nat.zero_add, Nat.add_zero]; exact bulk_hit_bound (Nat.min_le_left kl nl) hh) (by simpa only [Nat.add_zero] using lin_hit_le (c := 0) (by decide) hh)
private theorem CostLe.get_step {c1 c2 : FCost} {kl nl ch h : Nat} (hc1 : CostLe 9 (min kl nl + min kl nl) 8 c1) (hc2 : CostLe (10 * ch + 1) (2 * ch * kl) (8 * ch) c2) (hch : ch + 1 ≤ h) :
    CostLe (10 * h + 1) (2 * h * kl) (8 * h) ({ steps := 1 } + c1 + c2) :=
  (((CostLe.lit 1 0 0).add hc1).add hc2).mono (lin_step_le (by decide) hch) (by simp only [Nat.zero_add]; exact bulk_step_bound (Nat.min_le_left kl nl) (Nat.le_refl _) hch) (by simpa only [Nat.add_zero] using lin_step_le (c := 0) (by decide) hch)
private theorem CostLe.ins_hit {c1 : FCost} {kl nl h : Nat} (hc1 : CostLe 5 0 0 c1) (hh : 1 ≤ h) :
    CostLe (188 * h + 12) (2 * h * kl) (130 * h + 18) ({ steps := 3, heap := 6 } + ({ steps := 1 } + (c1 + ({ steps := 1 } + ({ steps := 1, bulk := min kl nl, heap := 2 } + ({ steps := 1 } + { steps := 7, heap := 10 })))))) :=
  ((CostLe.lit 3 0 6).add ((CostLe.lit 1 0 0).add (hc1.add ((CostLe.lit 1 0 0).add ((CostLe.lit 1 (min kl nl) 2).add ((CostLe.lit 1 0 0).add (CostLe.lit 7 0 10))))))).mono
    (lin_hit_le (by decide) hh) (by simp only [Nat.zero_add, Nat.add_zero]; exact bulk_hit_bound (Nat.min_le_left kl nl) hh) (lin_hit_le (by decide) hh)
private theorem CostLe.ins_step {c1 cr cb : FCost} {kl nl ch h : Nat} (hc1 : CostLe 5 0 0 c1) (hcr : CostLe (188 * ch + 12) (2 * ch * kl) (130 * ch + 18) cr) (hcb : CostLe 169 0 120 cb) (hch : ch + 1 ≤ h) :
    CostLe (188 * h + 12) (2 * h * kl) (130 * h + 18) ({ steps := 3, heap := 6 } + ({ steps := 1 } + (c1 + ({ steps := 1 } + ({ steps := 1, bulk := min kl nl, heap := 2 } + ({ steps := 1 } + ({ steps := 1, bulk := min kl nl, heap := 2 } + ({ steps := 1 } + (({ steps := 5 } + cr) + cb))))))))) :=
  ((CostLe.lit 3 0 6).add ((CostLe.lit 1 0 0).add (hc1.add ((CostLe.lit 1 0 0).add ((CostLe.lit 1 (min kl nl) 2).add ((CostLe.lit 1 0 0).add ((CostLe.lit 1 (min kl nl) 2).add ((CostLe.lit 1 0 0).add (((CostLe.lit 5 0 0).add hcr).add hcb))))))))).mono
    (by have h1 : 3 + (1 + (5 + (1 + (1 + (1 + (1 + (1 + (5 + (188 * ch + 12) + 169)))))))) = 188 + (188 * ch + 12) := by simp only [Nat.add_assoc]; rw [Nat.add_comm (188 * ch + 12) 169]; simp only [← Nat.add_assoc]
        exact h1 ▸ lin_step_le (Nat.le_refl _) hch)
    (by simp only [Nat.zero_add, Nat.add_zero, ← Nat.add_assoc]; exact bulk_step_bound (Nat.min_le_left kl nl) (Nat.le_refl _) hch)
    (by have h2 : 6 + (0 + (0 + (0 + (2 + (0 + (2 + (0 + (0 + (130 * ch + 18) + 120)))))))) = 130 + (130 * ch + 18) := by simp only [Nat.add_assoc]; rw [Nat.add_comm (130 * ch + 18) 120]; simp only [← Nat.add_assoc]
        exact h2 ▸ lin_step_le (Nat.le_refl _) hch)
private theorem CostLe.to_final {c : FCost} {d a b m hm hb hh h kl : Nat} (hd : d + b ≤ m) (ham : a ≤ m) (hhb : hb ≤ hh) (hha : hm ≤ hh)
    (hc : CostLe (a * h + b) (2 * h * kl) (hm * h + hb) c) :
    ({ steps := d } + c).steps ≤ m * (h + 1) ∧ ({ steps := d } + c).bulk ≤ 2 * (h + 1) * kl ∧ ({ steps := d } + c).q = 0 ∧ ({ steps := d } + c).heap ≤ hh * (h + 1) :=
  ⟨by change d + c.steps ≤ m * (h + 1); rw [Nat.mul_succ]; exact Nat.le_trans (Nat.add_le_add_left hc.1 d) (by rw [Nat.add_left_comm]; exact Nat.add_le_add (Nat.mul_le_mul_right h ham) hd),
   by change 0 + c.bulk ≤ 2 * (h + 1) * kl; rw [Nat.zero_add]; exact Nat.le_trans hc.2.1 (Nat.mul_le_mul_right kl (Nat.mul_le_mul_left 2 (Nat.le_succ h))),
   by change 0 + c.q = 0; rw [Nat.zero_add, hc.2.2.1],
   by change 0 + c.heap ≤ hh * (h + 1); rw [Nat.zero_add, Nat.mul_succ]; exact Nat.le_trans hc.2.2.2 (Nat.add_le_add (Nat.mul_le_mul_right h hha) hhb)⟩
private def AvlTree.tag : AvlTree → Nat | .empty => 0 | .node _ _ _ _ _ => 1
private theorem AvlTree.toFVal_eq_tagged (t : AvlTree) : ∃ pay, t.toFVal = .tagged t.tag pay := by cases t <;> exact ⟨_, rfl⟩
private theorem eval_seq_pure {fuel : Nat} {s1 s2 : FStmt} {env env1 env2 : FEnv} {c1 c2 : FCost}
    (h1 : evalFStmt oracleSem p fuel s1 env = pure (some (env1, c1))) (h2 : evalFStmt oracleSem p fuel s2 env1 = pure (some (env2, c2))) :
    evalFStmt oracleSem p fuel (.seq s1 s2) env = pure (some (env2, c1 + c2)) := by rw [evalFStmt_seq, h1]; simp only [fOptBind, fOptMap, pure_bind, h2]
private abbrev EvalDet (fuel : Nat) (s : FStmt) (env : FEnv) (P : FEnv → FCost → Prop) : Prop := ∃ env' c, evalFStmt oracleSem p fuel s env = pure (some (env', c)) ∧ P env' c
private theorem EvalDet.step {fuel : Nat} {s1 s2 : FStmt} {env env1 : FEnv} {c1 : FCost} {P : FEnv → FCost → Prop}
    (h1 : evalFStmt oracleSem p fuel s1 env = pure (some (env1, c1))) (h2 : EvalDet oracleSem p fuel s2 env1 fun e c => P e (c1 + c)) : EvalDet oracleSem p fuel (.seq s1 s2) env P :=
  let ⟨e, c, he, hp⟩ := h2; ⟨e, c1 + c, eval_seq_pure oracleSem p h1 he, hp⟩
private theorem EvalDet.bind {fuel : Nat} {s1 s2 : FStmt} {env : FEnv} {Q P : FEnv → FCost → Prop}
    (h1 : EvalDet oracleSem p fuel s1 env Q) (h2 : ∀ e1 c1, Q e1 c1 → EvalDet oracleSem p fuel s2 e1 fun e2 c2 => P e2 (c1 + c2)) : EvalDet oracleSem p fuel (.seq s1 s2) env P :=
  let ⟨e1, c1, he1, hq⟩ := h1; let ⟨e2, c2, he2, hp⟩ := h2 e1 c1 hq; ⟨e2, c1 + c2, eval_seq_pure oracleSem p he1 he2, hp⟩
private theorem EvalDet.mono {fuel : Nat} {s : FStmt} {env : FEnv} {Q P : FEnv → FCost → Prop}
    (h1 : EvalDet oracleSem p fuel s env Q) (h2 : ∀ e c, Q e c → P e c) : EvalDet oracleSem p fuel s env P := let ⟨e, c, he, hq⟩ := h1; ⟨e, c, he, h2 e c hq⟩
private theorem EvalDet.ifT {fuel : Nat} {cond : FVar} {sT sE : FStmt} {env : FEnv} {P : FEnv → FCost → Prop}
    (hc : env cond = .bool true) (h : EvalDet oracleSem p fuel sT env fun e c => P e ({ steps := 1 } + c)) : EvalDet oracleSem p fuel (.ifTrue cond sT sE) env P :=
  let ⟨e, c, he, hp⟩ := h; ⟨e, { steps := 1 } + c, by rw [evalFStmt_ifTrue_true oracleSem p fuel cond sT sE env hc, he]; simp only [fOptMap, pure_bind], hp⟩
private theorem EvalDet.ifF {fuel : Nat} {cond : FVar} {sT sE : FStmt} {env : FEnv} {P : FEnv → FCost → Prop}
    (hc : env cond = .bool false) (h : EvalDet oracleSem p fuel sE env fun e c => P e ({ steps := 1 } + c)) : EvalDet oracleSem p fuel (.ifTrue cond sT sE) env P :=
  let ⟨e, c, he, hp⟩ := h; ⟨e, { steps := 1 } + c, by rw [evalFStmt_ifTrue_false oracleSem p fuel cond sT sE env hc, he]; simp only [fOptMap, pure_bind], hp⟩
private theorem EvalDet.whileT {fuel : Nat} {cond : FVar} {body : FStmt} {env : FEnv} {Q P : FEnv → FCost → Prop}
    (hc : env cond = .bool true) (hb : EvalDet oracleSem p fuel body env Q) (hl : ∀ e1 c1, Q e1 c1 → EvalDet oracleSem p fuel (.whileTrue cond body) e1 fun e2 c2 => P e2 ({ steps := 1 } + c1 + c2)) :
    EvalDet oracleSem p (fuel + 1) (.whileTrue cond body) env P :=
  let ⟨e1, c1, heb, hq⟩ := hb; let ⟨e2, c2, hel, hp⟩ := hl e1 c1 hq
  ⟨e2, { steps := 1 } + c1 + c2, by rw [evalFStmt_whileTrue_true oracleSem p fuel cond body env hc, heb]; simp only [fOptBind, fOptMap, pure_bind, hel], hp⟩
private theorem EvalDet.seqCall {fuel : Nat} {dst fnId : Nat} {args : List FVar} {s2 : FStmt} {env : FEnv} {fn : FFunc} {Q P : FEnv → FCost → Prop}
    (hfn : p[fnId]? = some fn) (har : args.length = fn.arity) (hb : EvalDet oracleSem p fuel fn.body (mkCalleeEnv (args.map env)) Q)
    (h2 : ∀ e' er c1, Q er c1 → e' dst = er 0 → (∀ i, i ≠ dst → e' i = env i) → EvalDet oracleSem p (fuel + 1) s2 e' fun e2 c2 => P e2 (({ steps := args.length + 2 } + c1) + c2)) :
    EvalDet oracleSem p (fuel + 1) (.seq (.call dst fnId args) s2) env P := by
  obtain ⟨er, c1, he1, hq⟩ := hb
  have hc : evalFStmt oracleSem p (fuel + 1) (.call dst fnId args) env = pure (some (Function.update env dst (er 0), ({ steps := args.length + 2 } : FCost) + c1)) := by
    rw [evalFStmt_call oracleSem p fuel dst fnId args env hfn har, he1]; simp only [fOptMap, pure_bind]
  exact EvalDet.step oracleSem p hc (h2 _ er c1 hq (Function.update_self _ _ _) (fun _ hi => Function.update_of_ne hi _ _))
private theorem at_mov (f d s : Nat) (e : FEnv) : evalFStmt oracleSem p f (.mov d s) e = pure (some (Function.update e d (e s), { steps := 1 })) := by cases f <;> rfl
private theorem at_unit (f d : Nat) (e : FEnv) : evalFStmt oracleSem p f (.constUnit d) e = pure (some (Function.update e d .unit, { steps := 1, heap := 1 })) := by cases f <;> rfl
private theorem at_bool (f d : Nat) (b : Bool) (e : FEnv) : evalFStmt oracleSem p f (.constBool d b) e = pure (some (Function.update e d (.bool b), { steps := 1, heap := 2 })) := by cases f <;> rfl
private theorem at_nat (f d n : Nat) (e : FEnv) : evalFStmt oracleSem p f (.constNat d n) e = pure (some (Function.update e d (.nat n), { steps := 1, heap := 2 })) := by cases f <;> rfl
private theorem at_tup (f d : Nat) (as : List FVar) (e : FEnv) : evalFStmt oracleSem p f (.mkTuple d as) e = pure (some (Function.update e d (.tuple (as.map e)), { steps := as.length + 1, heap := 2 + as.length })) := by cases f <;> rfl
private theorem at_tag (f d t y : Nat) (e : FEnv) : evalFStmt oracleSem p f (.mkTag d t y) e = pure (some (Function.update e d (.tagged t (e y)), { steps := 1, heap := 3 })) := by cases f <;> rfl
private theorem at_op {f d a b va vb : Nat} {op : FBinOp} {e : FEnv} (ha : e a = .nat va) (hb : e b = .nat vb) : evalFStmt oracleSem p f (.natOp d op a b) e = pure (some (Function.update e d (op.eval va vb), { steps := 1, heap := 2 })) := by
  cases f <;> (change pure (match e a, e b with | .nat va, .nat vb => some (Function.update e d (op.eval va vb), FCost.mk 1 0 0 2) | _, _ => none) = _; rw [ha, hb])
private theorem at_gf {f d s idx : Nat} {e : FEnv} {vs : List FVal} {v : FVal} (hs : e s = .tuple vs) (hi : vs[idx]? = some v) : evalFStmt oracleSem p f (.getField d s idx) e = pure (some (Function.update e d v, { steps := 1 })) := by
  cases f <;> (change pure (match e s with | .tuple vs => (vs[idx]?).map fun v => (Function.update e d v, FCost.mk 1 0 0 0) | _ => none) = _; rw [hs]; change pure ((vs[idx]?).map _) = _; rw [hi]; rfl)
private theorem at_gt {f d s t : Nat} {e : FEnv} {v : FVal} (hs : e s = .tagged t v) : evalFStmt oracleSem p f (.getTag d s) e = pure (some (Function.update e d (.nat t), { steps := 1, heap := 2 })) := by
  cases f <;> (change pure (match e s with | .tagged t _ => some (Function.update e d (.nat t), FCost.mk 1 0 0 2) | _ => none) = _; rw [hs])
private theorem at_gp {f d s t : Nat} {e : FEnv} {v : FVal} (hs : e s = .tagged t v) : evalFStmt oracleSem p f (.getPay d s) e = pure (some (Function.update e d v, { steps := 1 })) := by
  cases f <;> (change pure (match e s with | .tagged _ v => some (Function.update e d v, FCost.mk 1 0 0 0) | _ => none) = _; rw [hs])
private theorem at_beq {f d a b : Nat} {e : FEnv} {ba bb : List UInt8} (ha : e a = .bytes ba) (hb : e b = .bytes bb) : evalFStmt oracleSem p f (.bytesEq d a b) e = pure (some (Function.update e d (.bool (decide (ba = bb))), { steps := 1, bulk := min ba.length bb.length, heap := 2 })) := by
  cases f <;> (change pure (match e a, e b with | .bytes ba, .bytes bb => some (Function.update e d (.bool (decide (ba = bb))), FCost.mk 1 (min ba.length bb.length) 0 2) | _, _ => none) = _; rw [ha, hb])
private theorem at_blt {f d a b : Nat} {e : FEnv} {ba bb : List UInt8} (ha : e a = .bytes ba) (hb : e b = .bytes bb) : evalFStmt oracleSem p f (.bytesLt d a b) e = pure (some (Function.update e d (.bool (bytesLtBool ba bb)), { steps := 1, bulk := min ba.length bb.length, heap := 2 })) := by
  cases f <;> (change pure (match e a, e b with | .bytes ba, .bytes bb => some (Function.update e d (.bool (bytesLtBool ba bb)), FCost.mk 1 (min ba.length bb.length) 0 2) | _, _ => none) = _; rw [ha, hb])
private theorem EvalDet.seqUnpack {fuel : Nat} {tVar payVar kVar vVar lVar rVar : FVar} {s2 : FStmt} {env : FEnv} {k : List UInt8} {v : FVal} {h : Nat} {l r : AvlTree} {P : FEnv → FCost → Prop}
    (ht : env tVar = (AvlTree.node k v h l r).toFVal)
    (hdisj : payVar ≠ kVar ∧ payVar ≠ vVar ∧ payVar ≠ lVar ∧ payVar ≠ rVar ∧ kVar ≠ vVar ∧ kVar ≠ lVar ∧ kVar ≠ rVar ∧ vVar ≠ lVar ∧ vVar ≠ rVar ∧ lVar ≠ rVar)
    (h2 : ∀ e1 c1, CostLe 5 0 0 c1 → e1 payVar = .tuple [.bytes k, v, .nat h, l.toFVal, r.toFVal] → e1 kVar = .bytes k → e1 vVar = v → e1 lVar = l.toFVal → e1 rVar = r.toFVal →
        (∀ i, i ∉ [payVar, kVar, vVar, lVar, rVar] → e1 i = env i) → EvalDet oracleSem p fuel s2 e1 fun e2 c2 => P e2 (c1 + c2)) :
    EvalDet oracleSem p fuel (.seq (avlUnpackNode tVar payVar kVar vVar lVar rVar) s2) env P := by
  rcases hdisj with ⟨hpk, hpv, hpl, hpr, hkv, hkl, hkr, hvl, hvr, hlr⟩; set vs : List FVal := [.bytes k, v, .nat h, l.toFVal, r.toFVal]
  have he1 : evalFStmt oracleSem p fuel (avlUnpackNode tVar payVar kVar vVar lVar rVar) env = pure (some (_, _)) :=
    eval_seq_pure oracleSem p (at_gp oracleSem p (t := 1) (v := .tuple vs) ht) (eval_seq_pure oracleSem p (at_gf oracleSem p (vs := vs) (v := .bytes k) (Function.update_self _ _ _) rfl)
      (eval_seq_pure oracleSem p (at_gf oracleSem p (vs := vs) (v := v) (upd_ne hpk (Function.update_self _ _ _)) rfl)
        (eval_seq_pure oracleSem p (at_gf oracleSem p (vs := vs) (v := l.toFVal) (upd_ne hpv (upd_ne hpk (Function.update_self _ _ _))) rfl)
          (at_gf oracleSem p (vs := vs) (v := r.toFVal) (upd_ne hpl (upd_ne hpv (upd_ne hpk (Function.update_self _ _ _)))) rfl))))
  exact EvalDet.step oracleSem p he1 (h2 _ _ (CostLe.lit 5 0 0) (upd_ne hpr (upd_ne hpl (upd_ne hpv (upd_ne hpk (Function.update_self _ _ _)))))
    (upd_ne hkr (upd_ne hkl (upd_ne hkv (Function.update_self _ _ _)))) (upd_ne hvr (upd_ne hvl (Function.update_self _ _ _))) (upd_ne hlr (Function.update_self _ _ _)) (Function.update_self _ _ _)
    (fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi; exact upd_ne hi.2.2.2.2 (upd_ne hi.2.2.2.1 (upd_ne hi.2.2.1 (upd_ne hi.2.1 (Function.update_of_ne hi.1 _ _))))))
theorem eval_avlHeight (fuel : Nat) (t : AvlTree) :
    ∃ env' c, evalFStmt oracleSem p fuel avlHeightFn.body (mkCalleeEnv [t.toFVal]) = pure (some (env', c)) ∧ env' 0 = .nat t.height ∧ c.steps ≤ 6 ∧ c.bulk = 0 ∧ c.q = 0 ∧ c.heap = 6 := by
  dsimp only [avlHeightFn]; cases t with
  | empty =>
    exact EvalDet.step oracleSem p (eval_seq_pure oracleSem p (at_gt oracleSem p (t := 0) (v := .unit) rfl) (eval_seq_pure oracleSem p (at_nat oracleSem p fuel 2 0 _) (at_op oracleSem p (va := 0) (vb := 0) rfl rfl)))
      (EvalDet.ifT oracleSem p rfl ⟨_, _, at_mov oracleSem p fuel 0 2 _, rfl, by decide, rfl, rfl, rfl⟩)
  | node k v h l r =>
    exact EvalDet.step oracleSem p (eval_seq_pure oracleSem p (at_gt oracleSem p (t := 1) (v := .tuple [.bytes k, v, .nat h, l.toFVal, r.toFVal]) rfl) (eval_seq_pure oracleSem p (at_nat oracleSem p fuel 2 0 _) (at_op oracleSem p (va := 1) (vb := 0) rfl rfl)))
      (EvalDet.ifF oracleSem p rfl ⟨_, _, eval_seq_pure oracleSem p (at_gp oracleSem p (t := 1) (v := .tuple [.bytes k, v, .nat h, l.toFVal, r.toFVal]) rfl) (at_gf oracleSem p (vs := [.bytes k, v, .nat h, l.toFVal, r.toFVal]) (v := .nat h) rfl rfl), rfl, by decide, rfl, rfl, rfl⟩)
private theorem EvalDet.seqHeight {b fuel : Nat} (hp : HasAvlFns p b) {dst v : FVar} {s2 : FStmt} {env : FEnv} (t : AvlTree) {P : FEnv → FCost → Prop} (ht : env v = t.toFVal)
    (h2 : ∀ e' c, CostLe 9 0 6 c → e' dst = .nat t.height → (∀ i, i ≠ dst → e' i = env i) → EvalDet oracleSem p (fuel + 1) s2 e' fun e c2 => P e (c + c2)) :
    EvalDet oracleSem p (fuel + 1) (.seq (.call dst (avlHeightId b) [v]) s2) env P := by
  obtain ⟨e', c, he, hr, hs, hb, hq, hh⟩ := eval_avlHeight oracleSem p fuel t
  have hc : evalFStmt oracleSem p (fuel + 1) (.call dst (avlHeightId b) [v]) env = pure (some (Function.update env dst (.nat t.height), ({ steps := 3 } : FCost) + c)) := by
    rw [evalFStmt_call oracleSem p fuel dst (avlHeightId b) [v] env hp.get_height rfl]; simp only [List.map_cons, List.map_nil, ht, he, fOptMap, pure_bind, hr]; rfl
  exact EvalDet.step oracleSem p hc (h2 _ _ ((CostLe.lit 3 0 0).add ⟨hs, Nat.le_of_eq hb, hq, Nat.le_of_eq hh⟩) (Function.update_self _ _ _) (fun _ hi => Function.update_of_ne hi _ _))
theorem eval_avlMkNode {baseFnId : Nat} (hp : HasAvlFns p baseFnId) (fuel : Nat) (k : List UInt8) (v : FVal) (l r : AvlTree) :
    ∃ env' c, evalFStmt oracleSem p (fuel + 1) (avlMkNodeFn baseFnId).body (mkCalleeEnv [.bytes k, v, l.toFVal, r.toFVal]) = pure (some (env', c)) ∧
      env' 0 = (AvlTree.mkNode k v l r).toFVal ∧ c.steps ≤ 30 ∧ c.bulk = 0 ∧ c.q = 0 ∧ c.heap ≤ 28 := by
  dsimp only [avlMkNodeFn]
  refine EvalDet.seqHeight oracleSem p hp l rfl fun e1 c1 hc1 h4 hfr1 => EvalDet.seqHeight oracleSem p hp r (hfr1 3 (by decide)) fun e2 c2 hc2 h5 hfr2 => ?_
  have h4' : e2 4 = .nat l.height := (hfr2 4 (by decide)).trans h4
  refine EvalDet.step oracleSem p (at_op oracleSem p (va := l.height) (vb := r.height) h4' h5)
    (EvalDet.bind oracleSem p (Q := fun e c => e 0 = .bytes k ∧ e 1 = v ∧ e 2 = l.toFVal ∧ e 3 = r.toFVal ∧ e 7 = .nat (max l.height r.height) ∧ CostLe 2 0 0 c) ?_ ?_)
  · have hfr : ∀ i, i ≠ 7 → i ≠ 6 → i ≠ 5 → i ≠ 4 → ∀ w, Function.update (Function.update e2 6 (FBinOp.lt.eval l.height r.height)) 7 w i = mkCalleeEnv [.bytes k, v, l.toFVal, r.toFVal] i :=
      fun i h7 h6 h5' h4' _ => upd_ne h7 (upd_ne h6 ((hfr2 i h5').trans (hfr1 i h4')))
    by_cases hlt : l.height < r.height
    · exact EvalDet.ifT oracleSem p (by simp only [Function.update_self, FBinOp.eval, hlt, decide_true]) ⟨_, _, at_mov oracleSem p (fuel + 1) 7 5 _, hfr 0 (by decide) (by decide) (by decide) (by decide) _, hfr 1 (by decide) (by decide) (by decide) (by decide) _, hfr 2 (by decide) (by decide) (by decide) (by decide) _, hfr 3 (by decide) (by decide) (by decide) (by decide) _, by rw [Function.update_self, upd_ne (by decide) h5, Nat.max_eq_right (Nat.le_of_lt hlt)], CostLe.lit 2 0 0⟩
    · exact EvalDet.ifF oracleSem p (by simp only [Function.update_self, FBinOp.eval, hlt, decide_false]) ⟨_, _, at_mov oracleSem p (fuel + 1) 7 4 _, hfr 0 (by decide) (by decide) (by decide) (by decide) _, hfr 1 (by decide) (by decide) (by decide) (by decide) _, hfr 2 (by decide) (by decide) (by decide) (by decide) _, hfr 3 (by decide) (by decide) (by decide) (by decide) _, by rw [Function.update_self, upd_ne (by decide) h4', Nat.max_eq_left (Nat.not_lt.mp hlt)], CostLe.lit 2 0 0⟩
  · rintro e4 c3 ⟨h0, h1, h2, h3, h7, hc3⟩; have hcost := hc1.add (hc2.add ((CostLe.lit 1 0 2).add (hc3.add (CostLe.lit 9 0 14))))
    refine ⟨_, _, eval_seq_pure oracleSem p (at_nat oracleSem p (fuel + 1) 6 1 e4) (eval_seq_pure oracleSem p (at_op oracleSem p (va := max l.height r.height) (vb := 1) (upd_ne (by decide) h7) rfl) (eval_seq_pure oracleSem p (at_tup oracleSem p (fuel + 1) 8 [0, 1, 7, 2, 3] _) (at_tag oracleSem p (fuel + 1) 0 1 8 _))), ?_, hcost.1, Nat.eq_zero_of_le_zero hcost.2.1, hcost.2.2.1, hcost.2.2.2⟩
    rw [Function.update_self, Function.update_self]; simp only [List.map_cons, List.map_nil, Function.update_self, upd_ne (by decide : (0 : Nat) ≠ 7) (upd_ne (by decide : (0 : Nat) ≠ 6) h0), upd_ne (by decide : (1 : Nat) ≠ 7) (upd_ne (by decide : (1 : Nat) ≠ 6) h1), upd_ne (by decide : (2 : Nat) ≠ 7) (upd_ne (by decide : (2 : Nat) ≠ 6) h2), upd_ne (by decide : (3 : Nat) ≠ 7) (upd_ne (by decide : (3 : Nat) ≠ 6) h3), FBinOp.eval, RAMBinOp.eval, AvlTree.mkNode, AvlTree.toFVal, Nat.add_comm]
private theorem EvalDet.mkNode {b fuel : Nat} (hp : HasAvlFns p b) {dst kv vv lv rv : FVar} {env : FEnv} (k : List UInt8) (v : FVal) (l r : AvlTree)
    {P : FEnv → FCost → Prop} (hk : env kv = .bytes k) (hv : env vv = v) (hl : env lv = l.toFVal) (hr : env rv = r.toFVal)
    (hp2 : ∀ c, CostLe 36 0 28 c → P (Function.update env dst (AvlTree.mkNode k v l r).toFVal) c) : EvalDet oracleSem p (fuel + 2) (.call dst (avlMkNodeId b) [kv, vv, lv, rv]) env P := by
  obtain ⟨e', c, he, hret, hs, hb, hq, hh⟩ := eval_avlMkNode oracleSem p hp fuel k v l r
  refine ⟨_, ({ steps := 6 } : FCost) + c, ?_, hp2 _ ((CostLe.lit 6 0 0).add ⟨hs, Nat.le_of_eq hb, hq, hh⟩)⟩
  rw [evalFStmt_call oracleSem p (fuel + 1) dst (avlMkNodeId b) [kv, vv, lv, rv] env hp.get_mkNode rfl]; simp only [List.map_cons, List.map_nil, hk, hv, hl, hr, he, fOptMap, pure_bind, hret]; rfl
private theorem EvalDet.seqMkNode {b fuel : Nat} (hp : HasAvlFns p b) {dst kv vv lv rv : FVar} {s2 : FStmt} {env : FEnv} (k : List UInt8) (v : FVal) (l r : AvlTree)
    {P : FEnv → FCost → Prop} (hk : env kv = .bytes k) (hv : env vv = v) (hl : env lv = l.toFVal) (hr : env rv = r.toFVal)
    (h2 : ∀ e' c, CostLe 36 0 28 c → e' dst = (AvlTree.mkNode k v l r).toFVal → (∀ i, i ≠ dst → e' i = env i) → EvalDet oracleSem p (fuel + 2) s2 e' fun e c2 => P e (c + c2)) :
    EvalDet oracleSem p (fuel + 2) (.seq (.call dst (avlMkNodeId b) [kv, vv, lv, rv]) s2) env P := by
  obtain ⟨_, c, he, rfl, hc⟩ := EvalDet.mkNode oracleSem p hp (dst := dst) k v l r hk hv hl hr (P := fun e c => e = Function.update env dst (AvlTree.mkNode k v l r).toFVal ∧ CostLe 36 0 28 c) fun _ hc => ⟨rfl, hc⟩
  exact EvalDet.step oracleSem p he (h2 _ c hc (Function.update_self _ _ _) (fun _ hi => Function.update_of_ne hi _ _))
private theorem EvalDet.seqUnpackH {b fuel : Nat} (hp : HasAvlFns p b) {tVar aVar bVar : FVar} {s2 : FStmt} {env : FEnv}
    {k : List UInt8} {v : FVal} {h : Nat} {l r : AvlTree} {va vb : Nat} {P : FEnv → FCost → Prop} (ht : env tVar = (AvlTree.node k v h l r).toFVal)
    (hab : (aVar = 14 ∧ bVar = 15 ∧ va = l.height ∧ vb = r.height) ∨ (aVar = 15 ∧ bVar = 14 ∧ va = r.height ∧ vb = l.height))
    (h2 : ∀ e' c, CostLe 24 0 14 c → e' 8 = .bool (decide (va < vb)) → e' 10 = .bytes k → e' 11 = v → e' 12 = l.toFVal → e' 13 = r.toFVal →
        (∀ i, i ∉ [8, 9, 10, 11, 12, 13, 14, 15] → e' i = env i) → EvalDet oracleSem p (fuel + 2) s2 e' fun e c2 => P e (c + c2)) :
    EvalDet oracleSem p (fuel + 2) (.seq (avlUnpackNode tVar 9 10 11 12 13) (.seq (.call 14 (avlHeightId b) [12]) (.seq (.call 15 (avlHeightId b) [13]) (.seq (.natOp 8 .lt aVar bVar) s2)))) env P := by
  refine EvalDet.seqUnpack oracleSem p ht (by decide) fun e1 c1 hc1 _ hk1 hv1 hl1 hr1 hfr1 => EvalDet.seqHeight oracleSem p hp l hl1 fun e2 c2 hc2 h14 hfr2 => EvalDet.seqHeight oracleSem p hp r ((hfr2 13 (by decide)).trans hr1) fun e3 c3 hc3 h15 hfr3 => ?_
  have h14' : e3 14 = .nat l.height := (hfr3 14 (by decide)).trans h14
  have hop : evalFStmt oracleSem p (fuel + 2) (.natOp 8 .lt aVar bVar) e3 = pure (some (Function.update e3 8 (.bool (decide (va < vb))), { steps := 1, heap := 2 })) := by
    rcases hab with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact at_op oracleSem p h14' h15; exact at_op oracleSem p h15 h14'
  have hf : ∀ i, i ≠ 8 → i ≠ 15 → i ≠ 14 → Function.update e3 8 (.bool (decide (va < vb))) i = e1 i := fun i a b c => upd_ne a ((hfr3 i b).trans (hfr2 i c))
  refine EvalDet.step oracleSem p hop (EvalDet.mono oracleSem p (h2 _ (c1 + (c2 + (c3 + { steps := 1, heap := 2 }))) (hc1.add (hc2.add (hc3.add (CostLe.lit 1 0 2)))) rfl
    ((hf 10 (by decide) (by decide) (by decide)).trans hk1) ((hf 11 (by decide) (by decide) (by decide)).trans hv1) ((hf 12 (by decide) (by decide) (by decide)).trans hl1) ((hf 13 (by decide) (by decide) (by decide)).trans hr1)
    (fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi; exact (hf i hi.1 hi.2.2.2.2.2.2.2 hi.2.2.2.2.2.2.1).trans (hfr1 i (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1⟩))))
    fun e c4 hp4 => by simpa only [FCost.add_assoc] using hp4)
private theorem eval_avlBalanceLeft {b : Nat} (hp : HasAvlFns p b) (fuel : Nat) {env : FEnv} {k kl : List UInt8} {v vl : FVal} {hl : Nat} {ll lr r : AvlTree} {P : FEnv → FCost → Prop}
    (hk : env 0 = .bytes k) (hv : env 1 = v) (hlv : env 2 = (AvlTree.node kl vl hl ll lr).toFVal) (hrv : env 3 = r.toFVal)
    (hp2 : ∀ env' c, env' 0 = (AvlTree.balanceLeft k v (.node kl vl hl ll lr) r).toFVal → CostLe 138 0 98 c → P env' c) : EvalDet oracleSem p (fuel + 2) (avlBalanceLeftStmt b) env P := by
  dsimp only [avlBalanceLeftStmt]; refine EvalDet.seqUnpackH oracleSem p hp hlv (Or.inl ⟨rfl, rfl, rfl, rfl⟩) fun e c0 hc0 h8 hk1 hv1 hll1 hlr1 hfr => ?_
  have he0 := (hfr 0 (by decide)).trans hk; have he1 := (hfr 1 (by decide)).trans hv; have he3 := (hfr 3 (by decide)).trans hrv
  by_cases hlt : ll.height < lr.height
  · cases lr with | empty => cases hlt | node klr vlr hlr lrl lrr =>
      refine EvalDet.ifT oracleSem p (by simp only [h8, hlt, decide_true]) (EvalDet.seqUnpack oracleSem p (k := klr) (v := vlr) (h := hlr) (l := lrl) (r := lrr) hlr1 (by decide) fun e5 c5 hc5 _ hk2 hv2 hlrl hlrr hfr5 => ?_)
      refine EvalDet.seqMkNode oracleSem p hp kl vl ll lrl ((hfr5 10 (by decide)).trans hk1) ((hfr5 11 (by decide)).trans hv1) ((hfr5 12 (by decide)).trans hll1) hlrl fun e6 cn1 hcn1 h21 hfr6 => ?_
      refine EvalDet.seqMkNode oracleSem p hp k v lrr r ((hfr6 0 (by decide)).trans ((hfr5 0 (by decide)).trans he0)) ((hfr6 1 (by decide)).trans ((hfr5 1 (by decide)).trans he1)) ((hfr6 20 (by decide)).trans hlrr) ((hfr6 3 (by decide)).trans ((hfr5 3 (by decide)).trans he3)) fun e7 cn2 hcn2 h22 hfr7 => ?_
      exact EvalDet.mkNode oracleSem p hp klr vlr (AvlTree.mkNode kl vl ll lrl) (AvlTree.mkNode k v lrr r) ((hfr7 17 (by decide)).trans ((hfr6 17 (by decide)).trans hk2)) ((hfr7 18 (by decide)).trans ((hfr6 18 (by decide)).trans hv2)) ((hfr7 21 (by decide)).trans h21) h22 fun cn3 hcn3 =>
        hp2 _ _ (by rw [Function.update_self]; change ll.height < hlr at hlt; simp only [AvlTree.balanceLeft, hlt, ↓reduceIte]) (CostLe.bal_dbl hc0 hc5 hcn1 hcn2 hcn3)
  · refine EvalDet.ifF oracleSem p (by simp only [h8, hlt, decide_false]) (EvalDet.seqMkNode oracleSem p hp k v lr r he0 he1 hlr1 he3 fun e6 cn1 hcn1 h21 hfr6 => ?_)
    exact EvalDet.mkNode oracleSem p hp kl vl ll (AvlTree.mkNode k v lr r) ((hfr6 10 (by decide)).trans hk1) ((hfr6 11 (by decide)).trans hv1) ((hfr6 12 (by decide)).trans hll1) h21 fun cn2 hcn2 =>
      hp2 _ _ (by rw [Function.update_self]; cases lr with | empty => rfl | node _ _ hlr _ _ => change ¬ll.height < hlr at hlt; simp only [AvlTree.balanceLeft, hlt, ↓reduceIte]) (CostLe.bal_sgl hc0 hcn1 hcn2)
private theorem eval_avlBalanceRight {b : Nat} (hp : HasAvlFns p b) (fuel : Nat) {env : FEnv} {k kr : List UInt8} {v vr : FVal} {hr : Nat} {l rl rr : AvlTree} {P : FEnv → FCost → Prop}
    (hk : env 0 = .bytes k) (hv : env 1 = v) (hlv : env 2 = l.toFVal) (hrv : env 3 = (AvlTree.node kr vr hr rl rr).toFVal)
    (hp2 : ∀ env' c, env' 0 = (AvlTree.balanceRight k v l (.node kr vr hr rl rr)).toFVal → CostLe 138 0 98 c → P env' c) : EvalDet oracleSem p (fuel + 2) (avlBalanceRightStmt b) env P := by
  dsimp only [avlBalanceRightStmt]; refine EvalDet.seqUnpackH oracleSem p hp hrv (Or.inr ⟨rfl, rfl, rfl, rfl⟩) fun e c0 hc0 h8 hk1 hv1 hrl1 hrr1 hfr => ?_
  have he0 := (hfr 0 (by decide)).trans hk; have he1 := (hfr 1 (by decide)).trans hv; have he2 := (hfr 2 (by decide)).trans hlv
  by_cases hlt : rr.height < rl.height
  · cases rl with | empty => cases hlt | node krl vrl hrl rll rlr =>
      refine EvalDet.ifT oracleSem p (by simp only [h8, hlt, decide_true]) (EvalDet.seqUnpack oracleSem p (k := krl) (v := vrl) (h := hrl) (l := rll) (r := rlr) hrl1 (by decide) fun e5 c5 hc5 _ hk2 hv2 hrll hrlr hfr5 => ?_)
      refine EvalDet.seqMkNode oracleSem p hp k v l rll ((hfr5 0 (by decide)).trans he0) ((hfr5 1 (by decide)).trans he1) ((hfr5 2 (by decide)).trans he2) hrll fun e6 cn1 hcn1 h21 hfr6 => ?_
      refine EvalDet.seqMkNode oracleSem p hp kr vr rlr rr ((hfr6 10 (by decide)).trans ((hfr5 10 (by decide)).trans hk1)) ((hfr6 11 (by decide)).trans ((hfr5 11 (by decide)).trans hv1)) ((hfr6 20 (by decide)).trans hrlr) ((hfr6 13 (by decide)).trans ((hfr5 13 (by decide)).trans hrr1)) fun e7 cn2 hcn2 h22 hfr7 => ?_
      exact EvalDet.mkNode oracleSem p hp krl vrl (AvlTree.mkNode k v l rll) (AvlTree.mkNode kr vr rlr rr) ((hfr7 17 (by decide)).trans ((hfr6 17 (by decide)).trans hk2)) ((hfr7 18 (by decide)).trans ((hfr6 18 (by decide)).trans hv2)) ((hfr7 21 (by decide)).trans h21) h22 fun cn3 hcn3 =>
        hp2 _ _ (by rw [Function.update_self]; change rr.height < hrl at hlt; simp only [AvlTree.balanceRight, hlt, ↓reduceIte]) (CostLe.bal_dbl hc0 hc5 hcn1 hcn2 hcn3)
  · refine EvalDet.ifF oracleSem p (by simp only [h8, hlt, decide_false]) (EvalDet.seqMkNode oracleSem p hp k v l rl he0 he1 he2 hrl1 fun e6 cn1 hcn1 h21 hfr6 => ?_)
    exact EvalDet.mkNode oracleSem p hp kr vr (AvlTree.mkNode k v l rl) rr ((hfr6 10 (by decide)).trans hk1) ((hfr6 11 (by decide)).trans hv1) h21 ((hfr6 13 (by decide)).trans hrr1) fun cn2 hcn2 =>
      hp2 _ _ (by rw [Function.update_self]; cases rl with | empty => rfl | node _ _ hrl _ _ => change ¬rr.height < hrl at hlt; simp only [AvlTree.balanceRight, hlt, ↓reduceIte]) (CostLe.bal_sgl hc0 hcn1 hcn2)
private theorem EvalDet.seqAdd1Lt {fuel : Nat} {a b : FVar} {s2 : FStmt} {env : FEnv} {va vb : Nat} {P : FEnv → FCost → Prop}
    (ha : env a = .nat va) (hb : env b = .nat vb) (h6 : env 6 = .nat 1) (hb7 : b ≠ 7)
    (h2 : ∀ e', e' 8 = .bool (decide (va + 1 < vb)) → (∀ i, i ≠ 7 → i ≠ 8 → e' i = env i) → EvalDet oracleSem p fuel s2 e' fun e c => P e ({ steps := 2, heap := 4 } + c)) :
    EvalDet oracleSem p fuel (.seq (seqList [.natOp 7 .add a 6, .natOp 8 .lt 7 b]) s2) env P :=
  EvalDet.step oracleSem p (eval_seq_pure oracleSem p (at_op oracleSem p ha h6) (at_op oracleSem p (va := va + 1) (vb := vb) rfl (upd_ne hb7 hb))) (h2 _ rfl fun _ h7 h8 => upd_ne h8 (Function.update_of_ne h7 _ _))
theorem eval_avlBalance {baseFnId : Nat} (hp : HasAvlFns p baseFnId) (fuel : Nat) (k : List UInt8) (v : FVal) (l r : AvlTree) :
    ∃ env' c, evalFStmt oracleSem p (fuel + 2) (avlBalanceFn baseFnId).body (mkCalleeEnv [.bytes k, v, l.toFVal, r.toFVal]) = pure (some (env', c)) ∧
      env' 0 = (AvlTree.balance k v l r).toFVal ∧ c.steps ≤ 163 ∧ c.bulk = 0 ∧ c.q = 0 ∧ c.heap ≤ 120 := by
  dsimp only [avlBalanceFn]
  refine EvalDet.seqHeight oracleSem p hp l rfl fun e1 c1 hc1 h4 hfr1 => EvalDet.seqHeight oracleSem p hp r (hfr1 3 (by decide)) fun e2 c2 hc2 h5 hfr2 => ?_
  have h4' : e2 4 = .nat l.height := (hfr2 4 (by decide)).trans h4
  refine EvalDet.step oracleSem p (at_nat oracleSem p (fuel + 2) 6 1 e2) (EvalDet.seqAdd1Lt oracleSem p (upd_ne (by decide) h5) (upd_ne (by decide) h4') (Function.update_self _ _ _) (by decide) fun e3 h8 hfr3 => ?_)
  have hf3 : ∀ i, i ∉ [4, 5, 6, 7, 8] → e3 i = mkCalleeEnv [.bytes k, v, l.toFVal, r.toFVal] i := fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi; exact (hfr3 i hi.2.2.2.1 hi.2.2.2.2).trans (upd_ne hi.2.2.1 ((hfr2 i hi.2.1).trans (hfr1 i hi.1)))
  by_cases hL : r.height + 1 < l.height
  · cases l with | empty => cases hL | node kl vl hl ll lr =>
      refine EvalDet.ifT oracleSem p (by simp only [h8, hL, decide_true]) (eval_avlBalanceLeft oracleSem p hp fuel (hf3 0 (by decide)) (hf3 1 (by decide)) (hf3 2 (by decide)) (hf3 3 (by decide)) fun eb cb hr hcb => ?_)
      have hc : CostLe 163 0 120 _ := (hc1.add (hc2.add ((CostLe.lit 1 0 2).add ((CostLe.lit 2 0 4).add ((CostLe.lit 1 0 0).add hcb))))).mono (by decide) (by decide) (by decide)
      exact ⟨by simp only [AvlTree.balance, hL, ↓reduceIte]; exact hr, hc.1, Nat.eq_zero_of_le_zero hc.2.1, hc.2.2.1, hc.2.2.2⟩
  · refine EvalDet.ifF oracleSem p (by simp only [h8, hL, decide_false]) (EvalDet.seqAdd1Lt oracleSem p ((hfr3 4 (by decide) (by decide)).trans (upd_ne (by decide) h4')) ((hfr3 5 (by decide) (by decide)).trans (upd_ne (by decide) h5)) ((hfr3 6 (by decide) (by decide)).trans (Function.update_self _ _ _)) (by decide) fun e4 h8' hfr4 => ?_)
    have hf4 : ∀ i, i ∉ [4, 5, 6, 7, 8] → e4 i = mkCalleeEnv [.bytes k, v, l.toFVal, r.toFVal] i := fun i hi => by
      have h78 : i ≠ 7 ∧ i ≠ 8 := by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi; exact ⟨hi.2.2.2.1, hi.2.2.2.2⟩
      exact (hfr4 i h78.1 h78.2).trans (hf3 i hi)
    by_cases hR : l.height + 1 < r.height
    · cases r with | empty => cases hR | node kr vr hr rl rr =>
        refine EvalDet.ifT oracleSem p (by simp only [h8', hR, decide_true]) (eval_avlBalanceRight oracleSem p hp fuel (hf4 0 (by decide)) (hf4 1 (by decide)) (hf4 2 (by decide)) (hf4 3 (by decide)) fun eb cb hr hcb => ?_)
        have hc := hc1.add (hc2.add ((CostLe.lit 1 0 2).add ((CostLe.lit 2 0 4).add ((CostLe.lit 1 0 0).add ((CostLe.lit 2 0 4).add ((CostLe.lit 1 0 0).add hcb))))))
        exact ⟨by simp only [AvlTree.balance, hL, hR, ↓reduceIte]; exact hr, hc.1, Nat.eq_zero_of_le_zero hc.2.1, hc.2.2.1, hc.2.2.2⟩
    · refine EvalDet.ifF oracleSem p (by simp only [h8', hR, decide_false]) (EvalDet.mkNode oracleSem p hp k v l r (hf4 0 (by decide)) (hf4 1 (by decide)) (hf4 2 (by decide)) (hf4 3 (by decide)) fun cn hcn => ?_)
      have hc : CostLe 163 0 120 _ := (hc1.add (hc2.add ((CostLe.lit 1 0 2).add ((CostLe.lit 2 0 4).add ((CostLe.lit 1 0 0).add ((CostLe.lit 2 0 4).add ((CostLe.lit 1 0 0).add hcn))))))).mono (by decide) (by decide) (by decide)
      exact ⟨by rw [Function.update_self]; simp only [AvlTree.balance, hL, hR, ↓reduceIte], hc.1, Nat.eq_zero_of_le_zero hc.2.1, hc.2.2.1, hc.2.2.2⟩
private theorem EvalDet.balance {b fuel : Nat} (hp : HasAvlFns p b) {dst kv vv lv rv : FVar} {env : FEnv} (k : List UInt8) (v : FVal) (l r : AvlTree)
    {P : FEnv → FCost → Prop} (hk : env kv = .bytes k) (hv : env vv = v) (hl : env lv = l.toFVal) (hr : env rv = r.toFVal)
    (hp2 : ∀ c, CostLe 169 0 120 c → P (Function.update env dst (AvlTree.balance k v l r).toFVal) c) : EvalDet oracleSem p (fuel + 3) (.call dst (avlBalanceId b) [kv, vv, lv, rv]) env P := by
  obtain ⟨e', c, he, hret, hs, hb, hq, hh⟩ := eval_avlBalance oracleSem p hp fuel k v l r
  refine ⟨_, ({ steps := 6 } : FCost) + c, ?_, hp2 _ ((CostLe.lit 6 0 0).add ⟨hs, Nat.le_of_eq hb, hq, hh⟩)⟩
  rw [evalFStmt_call oracleSem p (fuel + 2) dst (avlBalanceId b) [kv, vv, lv, rv] env hp.get_balance rfl]; simp only [List.map_cons, List.map_nil, hk, hv, hl, hr, he, fOptMap, pure_bind, hret]; rfl
private theorem eval_avlGetLoop (t : AvlTree) (k : List UInt8) :
    ∀ (fuel : Nat) (env : FEnv), t.wf → t.height ≤ fuel → env 0 = optToFVal none → env 1 = .bytes k → env 2 = t.toFVal → env 4 = .nat 0 → env 3 = .bool (decide (0 < t.tag)) →
      EvalDet oracleSem p fuel (.whileTrue 3 avlGetLoopBody) env fun env' c => env' 0 = optToFVal (t.lookup k) ∧ CostLe (10 * t.height + 1) (2 * t.height * k.length) (8 * t.height) c := by
  induction t with
  | empty => intro fuel env _ _ h0 _ _ _ h3; exact ⟨env, { steps := 1 }, evalFStmt_whileTrue_false oracleSem p fuel 3 avlGetLoopBody env h3, h0, (CostLe.lit 1 0 0).mono (by decide) (Nat.zero_le _) (by decide)⟩
  | node nk nv h l r ihl ihr =>
      intro fuel env hwf hfuel h0 h1 h2 h4 h3; rcases hwf with ⟨hlwf, hrwf, _, _, hheq, _, _⟩
      have h1h : 1 ≤ h := by rw [hheq, Nat.add_comm]; exact Nat.succ_le_succ (Nat.zero_le _)
      have hlh : l.height + 1 ≤ h := by rw [hheq, Nat.add_comm l.height]; exact Nat.add_le_add_left (Nat.le_max_left _ _) 1
      have hrh : r.height + 1 ≤ h := by rw [hheq, Nat.add_comm r.height]; exact Nat.add_le_add_left (Nat.le_max_right _ _) 1
      cases fuel with | zero => exact absurd hfuel (Nat.not_le.mpr h1h) | succ fuel' =>
        have hhd := eval_seq_pure oracleSem p (at_gp oracleSem p (f := fuel') (d := 5) (s := 2) (t := 1) (v := .tuple [.bytes nk, nv, .nat h, l.toFVal, r.toFVal]) h2)
          (eval_seq_pure oracleSem p (at_gf oracleSem p (f := fuel') (d := 6) (s := 5) (idx := 0) (vs := [.bytes nk, nv, .nat h, l.toFVal, r.toFVal]) (v := .bytes nk) rfl rfl) (at_beq oracleSem p (f := fuel') (d := 8) (a := 1) (b := 6) (ba := k) (bb := nk) (upd_ne (by decide) (upd_ne (by decide) h1)) rfl))
        by_cases heq : k = nk
        · refine EvalDet.whileT oracleSem p h3 (Q := fun e c => e 0 = optToFVal (some nv) ∧ e 3 = .bool false ∧ CostLe 7 (min k.length nk.length) 7 c)
            (EvalDet.step oracleSem p hhd (EvalDet.ifT oracleSem p (by simp only [Function.update_self, heq, decide_true]) ⟨_, _, eval_seq_pure oracleSem p (at_gf oracleSem p (vs := [.bytes nk, nv, .nat h, l.toFVal, r.toFVal]) (v := nv) rfl rfl) (eval_seq_pure oracleSem p (at_tag oracleSem p fuel' 0 1 7 _) (at_bool oracleSem p fuel' 3 false _)), rfl, rfl, (CostLe.get_hd.add ((CostLe.lit 1 0 0).add (CostLe.lit 3 0 5))).mono (by decide) (by simp only [Nat.add_zero]; exact Nat.le_refl _) (by decide)⟩))
            fun e1 c1 ⟨he0, he3, hc1⟩ => ⟨e1, { steps := 1 }, evalFStmt_whileTrue_false oracleSem p fuel' 3 avlGetLoopBody e1 he3, by simp only [he0, AvlTree.lookup, heq, ↓reduceIte], CostLe.get_hit hc1 h1h⟩
        · set child : AvlTree := if bytesLtBool k nk then l else r
          refine EvalDet.whileT oracleSem p h3 (Q := fun e c => e 0 = optToFVal none ∧ e 1 = .bytes k ∧ e 2 = child.toFVal ∧ e 4 = .nat 0 ∧ e 3 = .bool (decide (0 < child.tag)) ∧ CostLe 9 (min k.length nk.length + min k.length nk.length) 8 c) ?_ ?_
          · refine EvalDet.step oracleSem p hhd (EvalDet.ifF oracleSem p (by simp only [Function.update_self, heq, decide_false]) (EvalDet.step oracleSem p (at_blt oracleSem p (ba := k) (bb := nk) (upd_ne (by decide) (upd_ne (by decide) (upd_ne (by decide) h1))) (upd_ne (by decide) rfl))
              (EvalDet.bind oracleSem p (Q := fun e c => e 0 = optToFVal none ∧ e 1 = .bytes k ∧ e 2 = child.toFVal ∧ e 4 = .nat 0 ∧ CostLe 2 0 0 c) ?_ ?_)))
            · have hfr : ∀ i, i ≠ 2 → i ≠ 8 → i ≠ 6 → i ≠ 5 → ∀ w, Function.update (Function.update (Function.update (Function.update (Function.update env 5 (.tuple [.bytes nk, nv, .nat h, l.toFVal, r.toFVal])) 6 (.bytes nk)) 8 (.bool (decide (k = nk)))) 8 (.bool (bytesLtBool k nk))) 2 w i = env i :=
                fun i h2' h8 h6 h5 _ => upd_ne h2' (upd_ne h8 (upd_ne h8 (upd_ne h6 (Function.update_of_ne h5 _ _))))
              by_cases hlt : bytesLtBool k nk = true
              · exact EvalDet.ifT oracleSem p (by simp only [Function.update_self, hlt]) ⟨_, _, at_gf oracleSem p (vs := [.bytes nk, nv, .nat h, l.toFVal, r.toFVal]) (v := l.toFVal) rfl rfl, (hfr 0 (by decide) (by decide) (by decide) (by decide) _).trans h0, (hfr 1 (by decide) (by decide) (by decide) (by decide) _).trans h1, by rw [Function.update_self]; simp only [child, hlt, ↓reduceIte], (hfr 4 (by decide) (by decide) (by decide) (by decide) _).trans h4, CostLe.lit 2 0 0⟩
              · have hltf := Bool.eq_false_iff.mpr hlt; exact EvalDet.ifF oracleSem p (by simp only [Function.update_self, hltf]) ⟨_, _, at_gf oracleSem p (vs := [.bytes nk, nv, .nat h, l.toFVal, r.toFVal]) (v := r.toFVal) rfl rfl, (hfr 0 (by decide) (by decide) (by decide) (by decide) _).trans h0, (hfr 1 (by decide) (by decide) (by decide) (by decide) _).trans h1, by rw [Function.update_self]; simp only [child, hltf, Bool.false_eq_true, ↓reduceIte], (hfr 4 (by decide) (by decide) (by decide) (by decide) _).trans h4, CostLe.lit 2 0 0⟩
            · rintro e3 cb ⟨he0, he1, he2, he4, hcb⟩; obtain ⟨cpay, hctag⟩ := child.toFVal_eq_tagged
              exact ⟨_, _, eval_seq_pure oracleSem p (at_gt oracleSem p (t := child.tag) (v := cpay) (he2.trans hctag)) (at_op oracleSem p (va := 0) (vb := child.tag) (upd_ne (by decide) he4) rfl), upd_ne (by decide) (upd_ne (by decide) he0), upd_ne (by decide) (upd_ne (by decide) he1), upd_ne (by decide) (upd_ne (by decide) he2), upd_ne (by decide) (upd_ne (by decide) he4), rfl, CostLe.get_body_cont hcb⟩
          · rintro e1 c1 ⟨he0, he1, he2, he4, he3, hc1⟩
            have hstep : EvalDet oracleSem p fuel' (.whileTrue 3 avlGetLoopBody) e1 fun e2 c2 => e2 0 = optToFVal (child.lookup k) ∧ CostLe (10 * child.height + 1) (2 * child.height * k.length) (8 * child.height) c2 ∧ child.height + 1 ≤ h := by
              by_cases hlt : bytesLtBool k nk = true
              · simp only [child, hlt, ↓reduceIte] at he2 he3 ⊢; exact EvalDet.mono oracleSem p (ihl fuel' e1 hlwf (Nat.le_of_succ_le_succ (Nat.le_trans hlh hfuel)) he0 he1 he2 he4 he3) fun _ _ ⟨a, b⟩ => ⟨a, b, hlh⟩
              · have hltf := Bool.eq_false_iff.mpr hlt; simp only [child, hltf, Bool.false_eq_true, ↓reduceIte] at he2 he3 ⊢; exact EvalDet.mono oracleSem p (ihr fuel' e1 hrwf (Nat.le_of_succ_le_succ (Nat.le_trans hrh hfuel)) he0 he1 he2 he4 he3) fun _ _ ⟨a, b⟩ => ⟨a, b, hrh⟩
            exact EvalDet.mono oracleSem p hstep fun e2 c2 ⟨hr2, hc2, hch⟩ => ⟨by rw [hr2]; simp only [AvlTree.lookup, heq, ↓reduceIte, child]; split_ifs <;> rfl, CostLe.get_step hc1 hc2 hch⟩
private theorem eval_avlGet_aux (fuel : Nat) (t : AvlTree) (k : List UInt8) (hwf : t.wf) (hfuel : t.height ≤ fuel) :
    EvalDet oracleSem p fuel avlGetFn.body (mkCalleeEnv [t.toFVal, .bytes k]) fun env' c => env' 0 = optToFVal (t.lookup k) ∧ CostLe (10 * t.height + 7) (2 * t.height * k.length) (8 * t.height + 10) c := by
  dsimp only [avlGetFn]; obtain ⟨tpay, httag⟩ := t.toFVal_eq_tagged
  exact EvalDet.step oracleSem p (eval_seq_pure oracleSem p (at_mov oracleSem p fuel 2 0 _) (eval_seq_pure oracleSem p (at_unit oracleSem p fuel 9 _) (eval_seq_pure oracleSem p (at_tag oracleSem p fuel 0 0 9 _) (eval_seq_pure oracleSem p (at_nat oracleSem p fuel 4 0 _)
      (eval_seq_pure oracleSem p (at_gt oracleSem p (t := t.tag) (v := tpay) (upd_ne (by decide) (upd_ne (by decide) (upd_ne (by decide) (by rw [Function.update_self]; exact httag))))) (at_op oracleSem p (va := 0) (vb := t.tag) rfl rfl))))))
    (EvalDet.mono oracleSem p (eval_avlGetLoop oracleSem p t k fuel _ hwf hfuel rfl rfl rfl rfl rfl) fun e c ⟨hr, hc⟩ => ⟨hr, ((CostLe.lit 6 0 10).add hc).mono (by rw [Nat.add_left_comm]) (by simp only [Nat.zero_add]; exact Nat.le_refl _) (by rw [Nat.add_comm])⟩)
theorem eval_avlGet (fuel : Nat) (t : AvlTree) (k : List UInt8) (hwf : t.wf) (hfuel : t.height ≤ fuel) :
    ∃ env' c, evalFStmt oracleSem p fuel avlGetFn.body (mkCalleeEnv [t.toFVal, .bytes k]) = pure (some (env', c)) ∧ env' 0 = optToFVal (t.lookup k) ∧
      c.steps ≤ avlGetStepConst * (t.height + 1) ∧ c.bulk ≤ avlBulkConst * (t.height + 1) * k.length ∧ c.q = 0 ∧ c.heap ≤ avlGetHeapConst * (t.height + 1) := by
  obtain ⟨e', c, he, hr, hc⟩ := eval_avlGet_aux oracleSem p fuel t k hwf hfuel
  have h := CostLe.to_final (d := 0) (m := 11) (hh := 10) (by decide) (by decide) (by decide) (by decide) hc; rw [FCost.add_zero_left] at h; exact ⟨e', c, he, hr, h⟩
theorem eval_call_avlGet {baseFnId : Nat} (hp : HasAvlFns p baseFnId) (fuel : Nat) (dst tVar kVar : FVar) (env : FEnv) (t : AvlTree) (k : List UInt8) (ht : env tVar = t.toFVal) (hk : env kVar = .bytes k) (hwf : t.wf) (hfuel : t.height + 1 ≤ fuel) :
    ∃ c, evalFStmt oracleSem p fuel (.call dst (avlGetId baseFnId) [tVar, kVar]) env = pure (some (Function.update env dst (optToFVal (t.lookup k)), c)) ∧
      c.steps ≤ avlGetStepConst * (t.height + 1) ∧ c.bulk ≤ avlBulkConst * (t.height + 1) * k.length ∧ c.q = 0 ∧ c.heap ≤ avlGetHeapConst * (t.height + 1) := by
  cases fuel with | zero => cases hfuel | succ fuel' =>
    obtain ⟨e', c, he, hr, hc⟩ := eval_avlGet_aux oracleSem p fuel' t k hwf (Nat.le_of_succ_le_succ hfuel)
    refine ⟨({ steps := 4 } : FCost) + c, ?_, CostLe.to_final (d := 4) (m := 11) (hh := 10) (by decide) (by decide) (by decide) (by decide) hc⟩
    rw [evalFStmt_call oracleSem p fuel' dst (avlGetId baseFnId) [tVar, kVar] env hp.get_get rfl]; simp only [List.map_cons, List.map_nil, ht, hk, he, fOptMap, pure_bind, hr]; rfl
private theorem eval_avlInsert_aux {baseFnId : Nat} (hp : HasAvlFns p baseFnId) (t : AvlTree) (k : List UInt8) (v : FVal) :
    ∀ fuel, t.wf → t.height + 2 ≤ fuel →
      EvalDet oracleSem p fuel (avlInsertFn baseFnId).body (mkCalleeEnv [t.toFVal, .bytes k, v]) fun env' c => env' 0 = (t.insert k v).toFVal ∧ CostLe (188 * t.height + 12) (2 * t.height * k.length) (130 * t.height + 18) c := by
  induction t with
  | empty => intro fuel _ _; dsimp only [avlInsertFn]
             exact EvalDet.step oracleSem p (eval_seq_pure oracleSem p (at_gt oracleSem p (t := 0) (v := .unit) rfl) (eval_seq_pure oracleSem p (at_nat oracleSem p fuel 4 0 _) (at_op oracleSem p (va := 0) (vb := 0) rfl rfl)))
               (EvalDet.ifT oracleSem p rfl ⟨_, _, eval_seq_pure oracleSem p (at_nat oracleSem p fuel 6 1 _) (eval_seq_pure oracleSem p (at_tup oracleSem p fuel 11 [1, 2, 6, 0, 0] _) (at_tag oracleSem p fuel 0 1 11 _)), rfl, ⟨by decide, Nat.zero_le _, rfl, by decide⟩⟩)
  | node k0 v0 h l r ihl ihr =>
      intro fuel hwf hfuel; rcases hwf with ⟨hlwf, hrwf, _, _, hheq, _, _⟩; dsimp only [avlInsertFn]
      have h1h : 1 ≤ h := by rw [hheq, Nat.add_comm]; exact Nat.succ_le_succ (Nat.zero_le _)
      have hlh : l.height + 1 ≤ h := by rw [hheq, Nat.add_comm l.height]; exact Nat.add_le_add_left (Nat.le_max_left _ _) 1
      have hrh : r.height + 1 ≤ h := by rw [hheq, Nat.add_comm r.height]; exact Nat.add_le_add_left (Nat.le_max_right _ _) 1
      refine EvalDet.step oracleSem p (eval_seq_pure oracleSem p (at_gt oracleSem p (t := 1) (v := .tuple [.bytes k0, v0, .nat h, l.toFVal, r.toFVal]) rfl) (eval_seq_pure oracleSem p (at_nat oracleSem p fuel 4 0 _) (at_op oracleSem p (va := 1) (vb := 0) rfl rfl)))
        (EvalDet.ifF oracleSem p rfl (EvalDet.seqUnpack oracleSem p (k := k0) (v := v0) (h := h) (l := l) (r := r) rfl (by decide) fun e1 c1 hc1 hpay hk0 hv0 hl0 hr0 hfr1 => ?_))
      have hk1 : e1 1 = .bytes k := hfr1 1 (by decide); have hv1 : e1 2 = v := hfr1 2 (by decide)
      refine EvalDet.step oracleSem p (at_gf oracleSem p hpay (idx := 2) (v := .nat h) rfl) (EvalDet.step oracleSem p (at_beq oracleSem p (ba := k) (bb := k0) (upd_ne (by decide) hk1) (upd_ne (by decide) hk0)) ?_)
      by_cases heq : k = k0
      · refine EvalDet.ifT oracleSem p (by simp only [Function.update_self, heq, decide_true]) ⟨_, _, eval_seq_pure oracleSem p (at_tup oracleSem p fuel 11 [6, 2, 8, 9, 10] _) (at_tag oracleSem p fuel 0 1 11 _), ?_, CostLe.ins_hit hc1 h1h⟩
        rw [Function.update_self, Function.update_self]; simp only [List.map_cons, List.map_nil, upd_ne (by decide : (6 : Nat) ≠ 5) (upd_ne (by decide : (6 : Nat) ≠ 8) hk0), upd_ne (by decide : (2 : Nat) ≠ 5) (upd_ne (by decide : (2 : Nat) ≠ 8) hv1), upd_ne (by decide : (8 : Nat) ≠ 5) (Function.update_self _ _ _), upd_ne (by decide : (9 : Nat) ≠ 5) (upd_ne (by decide : (9 : Nat) ≠ 8) hl0), upd_ne (by decide : (10 : Nat) ≠ 5) (upd_ne (by decide : (10 : Nat) ≠ 8) hr0), AvlTree.insert, heq, ↓reduceIte, AvlTree.toFVal]
      · obtain ⟨fuelB, rfl⟩ : ∃ fb, fuel = fb + 3 := ⟨fuel - 3, (Nat.sub_add_cancel (Nat.le_trans (Nat.add_le_add_right h1h 2) hfuel)).symm⟩
        refine EvalDet.ifF oracleSem p (by simp only [Function.update_self, heq, decide_false]) (EvalDet.step oracleSem p (at_blt oracleSem p (ba := k) (bb := k0) (upd_ne (by decide) (upd_ne (by decide) hk1)) (upd_ne (by decide) (upd_ne (by decide) hk0))) ?_)
        have hfr' : ∀ i, i ≠ 5 → i ≠ 8 → Function.update (Function.update (Function.update e1 8 (.nat h)) 5 (.bool (decide (k = k0)))) 5 (.bool (bytesLtBool k k0)) i = e1 i := fun i h5 h8 => upd_ne h5 (upd_ne h5 (Function.update_of_ne h8 _ _))
        have hk0' := (hfr' 6 (by decide) (by decide)).trans hk0; have hv0' := (hfr' 7 (by decide) (by decide)).trans hv0; have hl0' := (hfr' 9 (by decide) (by decide)).trans hl0
        have hr0' := (hfr' 10 (by decide) (by decide)).trans hr0; have hk1' := (hfr' 1 (by decide) (by decide)).trans hk1; have hv1' := (hfr' 2 (by decide) (by decide)).trans hv1
        by_cases hlt : bytesLtBool k k0 = true
        · refine EvalDet.ifT oracleSem p (by simp only [Function.update_self, hlt]) (EvalDet.seqCall oracleSem p hp.get_insert rfl (by simp only [List.map_cons, List.map_nil, hl0', hk1', hv1']; exact ihl (fuelB + 2) hlwf (Nat.le_of_succ_le_succ (by show (l.height + 2) + 1 ≤ fuelB + 3; rw [Nat.add_right_comm l.height 2 1]; exact Nat.le_trans (Nat.add_le_add_right hlh 2) hfuel))) ?_)
          rintro e2 er cr ⟨hretr, hcr⟩ h11 hfr2; exact EvalDet.balance oracleSem p hp k0 v0 (l.insert k v) r ((hfr2 6 (by decide)).trans hk0') ((hfr2 7 (by decide)).trans hv0') (h11.trans hretr) ((hfr2 10 (by decide)).trans hr0') fun cb hcb => ⟨by rw [Function.update_self]; simp only [AvlTree.insert, heq, hlt, ↓reduceIte], CostLe.ins_step hc1 hcr hcb hlh⟩
        · have hltf := Bool.eq_false_iff.mpr hlt
          refine EvalDet.ifF oracleSem p (by simp only [Function.update_self, hltf]) (EvalDet.seqCall oracleSem p hp.get_insert rfl (by simp only [List.map_cons, List.map_nil, hr0', hk1', hv1']; exact ihr (fuelB + 2) hrwf (Nat.le_of_succ_le_succ (by show (r.height + 2) + 1 ≤ fuelB + 3; rw [Nat.add_right_comm r.height 2 1]; exact Nat.le_trans (Nat.add_le_add_right hrh 2) hfuel))) ?_)
          rintro e2 er cr ⟨hretr, hcr⟩ h11 hfr2; exact EvalDet.balance oracleSem p hp k0 v0 l (r.insert k v) ((hfr2 6 (by decide)).trans hk0') ((hfr2 7 (by decide)).trans hv0') ((hfr2 9 (by decide)).trans hl0') (h11.trans hretr) fun cb hcb => ⟨by rw [Function.update_self]; simp only [AvlTree.insert, heq, hltf, Bool.false_eq_true, ↓reduceIte], CostLe.ins_step hc1 hcr hcb hrh⟩
theorem eval_avlInsert {baseFnId : Nat} (hp : HasAvlFns p baseFnId) (fuel : Nat) (t : AvlTree) (k : List UInt8) (v : FVal) (hwf : t.wf) (hfuel : t.height + 2 ≤ fuel) :
    ∃ env' c, evalFStmt oracleSem p fuel (avlInsertFn baseFnId).body (mkCalleeEnv [t.toFVal, .bytes k, v]) = pure (some (env', c)) ∧ env' 0 = (t.insert k v).toFVal ∧
      c.steps ≤ avlInsertStepConst * (t.height + 1) ∧ c.bulk ≤ avlBulkConst * (t.height + 1) * k.length ∧ c.q = 0 ∧ c.heap ≤ avlInsertHeapConst * (t.height + 1) := by
  obtain ⟨e', c, he, hr, hc⟩ := eval_avlInsert_aux oracleSem p hp t k v fuel hwf hfuel
  have h := CostLe.to_final (d := 0) (m := 188) (hh := 130) (by decide) (by decide) (by decide) (by decide) hc; rw [FCost.add_zero_left] at h; exact ⟨e', c, he, hr, h⟩
theorem eval_call_avlInsert {baseFnId : Nat} (hp : HasAvlFns p baseFnId) (fuel : Nat) (dst tVar kVar vVar : FVar) (env : FEnv) (t : AvlTree) (k : List UInt8) (v : FVal)
    (ht : env tVar = t.toFVal) (hk : env kVar = .bytes k) (hv : env vVar = v) (hwf : t.wf) (hfuel : t.height + 3 ≤ fuel) :
    ∃ c, evalFStmt oracleSem p fuel (.call dst (avlInsertId baseFnId) [tVar, kVar, vVar]) env = pure (some (Function.update env dst (t.insert k v).toFVal, c)) ∧
      c.steps ≤ avlInsertStepConst * (t.height + 1) ∧ c.bulk ≤ avlBulkConst * (t.height + 1) * k.length ∧ c.q = 0 ∧ c.heap ≤ avlInsertHeapConst * (t.height + 1) := by
  cases fuel with | zero => cases hfuel | succ fuel' =>
    obtain ⟨e', c, he, hr, hc⟩ := eval_avlInsert_aux oracleSem p hp t k v fuel' hwf (Nat.le_of_succ_le_succ hfuel)
    refine ⟨({ steps := 5 } : FCost) + c, ?_, CostLe.to_final (d := 5) (m := 188) (hh := 130) (by decide) (by decide) (by decide) (by decide) hc⟩
    rw [evalFStmt_call oracleSem p fuel' dst (avlInsertId baseFnId) [tVar, kVar, vVar] env hp.get_insert rfl]; simp only [List.map_cons, List.map_nil, ht, hk, hv, he, fOptMap, pure_bind, hr]; rfl
end EvalProofs
end Computational.Proofs.WordRAMVM.FunVM.Lib.Avl
