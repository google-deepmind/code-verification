/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean

/-!
# Fast Direct-Term BitVec AC Tactic (`ProofLib.BV.AC`)

- **Layer / Role**: Untrusted bitvector proof automation (`ProofLibBVCore`, zero ISA imports,
  zero extra axioms; strictly `[propext, Classical.choice, Quot.sound]`).
- **Purpose**: Exports the `bv_ac` tactic (and programmatic entry point `AtomSep.BV.AC.tryCloseBvAc?`)
  for proving associative-commutative equalities over `BitVec w` (concrete or polymorphic `w : Nat`)
  for `+`, `^^^`, `&&&`, and `|||`, including arbitrarily nested combinations of these operators.
- **Design**: Avoids `Std.LawfulIdentity` typeclass search and reflective `ac_rfl` kernel reduction
  by directly constructing compact proof terms out of width-parametric `BitVec w` building-block
  lemmas with zero typeclass parameters. Flattening to right-associated chains is O(n) with fused
  associativity-congruence steps, and top-level chains permute the RHS directly into the LHS order
  using fused single-node pull lemmas (zero sorting swaps on the LHS).
-/

set_option autoImplicit false

public section

namespace AtomSep.BV.AC

/-! ## 1. Direct `BitVec w` Building-Block Lemmas (Zero Typeclass Parameters) -/

theorem add_assoc {w : Nat} (a b c : BitVec w) : (a + b) + c = a + (b + c) :=
  BitVec.add_assoc a b c

theorem add_assoc_right {w : Nat} (a b t bt : BitVec w) (h : b + t = bt) :
    (a + b) + t = a + bt := by
  rw [BitVec.add_assoc, h]

theorem add_comm {w : Nat} (a b : BitVec w) : a + b = b + a :=
  BitVec.add_comm a b

theorem add_left_comm {w : Nat} (a b c : BitVec w) : a + (b + c) = b + (a + c) := by
  rw [← BitVec.add_assoc, BitVec.add_comm a b, BitVec.add_assoc]

theorem add_pull_step {w : Nat} (r target rest rest' : BitVec w) (h : rest = target + rest') :
    r + rest = target + (r + rest') := by
  rw [h, ← BitVec.add_assoc, BitVec.add_comm r target, BitVec.add_assoc]

theorem add_pull_trans {w : Nat} (a r1 r2 r3 : BitVec w) (h1 : r1 = a + r2) (h2 : r2 = r3) :
    r1 = a + r3 := by
  rw [h1, h2]

theorem add_insert_step {w : Nat} (x y yRest zChain : BitVec w) (h : x + yRest = zChain) :
    x + (y + yRest) = y + zChain := by
  rw [← BitVec.add_assoc, BitVec.add_comm x y, BitVec.add_assoc, h]

theorem add_congr_left {w : Nat} {a a' : BitVec w} (b : BitVec w) (h : a = a') :
    a + b = a' + b :=
  h ▸ rfl

theorem add_congr_right {w : Nat} (a : BitVec w) {b b' : BitVec w} (h : b = b') :
    a + b = a + b' :=
  h ▸ rfl

theorem add_congr {w : Nat} {a a' b b' : BitVec w} (ha : a = a') (hb : b = b') :
    a + b = a' + b' := by
  cases ha; cases hb; rfl

theorem add_of_raw {w : Nat} (a b : BitVec w) : BitVec.add a b = a + b := rfl

theorem xor_assoc {w : Nat} (a b c : BitVec w) : (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) :=
  BitVec.xor_assoc a b c

theorem xor_assoc_right {w : Nat} (a b t bt : BitVec w) (h : b ^^^ t = bt) :
    (a ^^^ b) ^^^ t = a ^^^ bt := by
  rw [BitVec.xor_assoc, h]

theorem xor_comm {w : Nat} (a b : BitVec w) : a ^^^ b = b ^^^ a :=
  BitVec.xor_comm a b

theorem xor_left_comm {w : Nat} (a b c : BitVec w) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm a b, BitVec.xor_assoc]

theorem xor_pull_step {w : Nat} (r target rest rest' : BitVec w) (h : rest = target ^^^ rest') :
    r ^^^ rest = target ^^^ (r ^^^ rest') := by
  rw [h, ← BitVec.xor_assoc, BitVec.xor_comm r target, BitVec.xor_assoc]

theorem xor_pull_trans {w : Nat} (a r1 r2 r3 : BitVec w) (h1 : r1 = a ^^^ r2) (h2 : r2 = r3) :
    r1 = a ^^^ r3 := by
  rw [h1, h2]

theorem xor_insert_step {w : Nat} (x y yRest zChain : BitVec w) (h : x ^^^ yRest = zChain) :
    x ^^^ (y ^^^ yRest) = y ^^^ zChain := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm x y, BitVec.xor_assoc, h]

theorem xor_congr_left {w : Nat} {a a' : BitVec w} (b : BitVec w) (h : a = a') :
    a ^^^ b = a' ^^^ b :=
  h ▸ rfl

theorem xor_congr_right {w : Nat} (a : BitVec w) {b b' : BitVec w} (h : b = b') :
    a ^^^ b = a ^^^ b' :=
  h ▸ rfl

theorem xor_congr {w : Nat} {a a' b b' : BitVec w} (ha : a = a') (hb : b = b') :
    a ^^^ b = a' ^^^ b' := by
  cases ha; cases hb; rfl

theorem xor_of_raw {w : Nat} (a b : BitVec w) : BitVec.xor a b = a ^^^ b := rfl

theorem and_assoc {w : Nat} (a b c : BitVec w) : (a &&& b) &&& c = a &&& (b &&& c) :=
  BitVec.and_assoc a b c

theorem and_assoc_right {w : Nat} (a b t bt : BitVec w) (h : b &&& t = bt) :
    (a &&& b) &&& t = a &&& bt := by
  rw [BitVec.and_assoc, h]

theorem and_comm {w : Nat} (a b : BitVec w) : a &&& b = b &&& a :=
  BitVec.and_comm a b

theorem and_left_comm {w : Nat} (a b c : BitVec w) : a &&& (b &&& c) = b &&& (a &&& c) := by
  rw [← BitVec.and_assoc, BitVec.and_comm a b, BitVec.and_assoc]

theorem and_pull_step {w : Nat} (r target rest rest' : BitVec w) (h : rest = target &&& rest') :
    r &&& rest = target &&& (r &&& rest') := by
  rw [h, ← BitVec.and_assoc, BitVec.and_comm r target, BitVec.and_assoc]

theorem and_pull_trans {w : Nat} (a r1 r2 r3 : BitVec w) (h1 : r1 = a &&& r2) (h2 : r2 = r3) :
    r1 = a &&& r3 := by
  rw [h1, h2]

theorem and_insert_step {w : Nat} (x y yRest zChain : BitVec w) (h : x &&& yRest = zChain) :
    x &&& (y &&& yRest) = y &&& zChain := by
  rw [← BitVec.and_assoc, BitVec.and_comm x y, BitVec.and_assoc, h]

theorem and_congr_left {w : Nat} {a a' : BitVec w} (b : BitVec w) (h : a = a') :
    a &&& b = a' &&& b :=
  h ▸ rfl

theorem and_congr_right {w : Nat} (a : BitVec w) {b b' : BitVec w} (h : b = b') :
    a &&& b = a &&& b' :=
  h ▸ rfl

theorem and_congr {w : Nat} {a a' b b' : BitVec w} (ha : a = a') (hb : b = b') :
    a &&& b = a' &&& b' := by
  cases ha; cases hb; rfl

theorem and_of_raw {w : Nat} (a b : BitVec w) : BitVec.and a b = a &&& b := rfl

theorem or_assoc {w : Nat} (a b c : BitVec w) : (a ||| b) ||| c = a ||| (b ||| c) :=
  BitVec.or_assoc a b c

theorem or_assoc_right {w : Nat} (a b t bt : BitVec w) (h : b ||| t = bt) :
    (a ||| b) ||| t = a ||| bt := by
  rw [BitVec.or_assoc, h]

theorem or_comm {w : Nat} (a b : BitVec w) : a ||| b = b ||| a :=
  BitVec.or_comm a b

theorem or_left_comm {w : Nat} (a b c : BitVec w) : a ||| (b ||| c) = b ||| (a ||| c) := by
  rw [← BitVec.or_assoc, BitVec.or_comm a b, BitVec.or_assoc]

theorem or_pull_step {w : Nat} (r target rest rest' : BitVec w) (h : rest = target ||| rest') :
    r ||| rest = target ||| (r ||| rest') := by
  rw [h, ← BitVec.or_assoc, BitVec.or_comm r target, BitVec.or_assoc]

theorem or_pull_trans {w : Nat} (a r1 r2 r3 : BitVec w) (h1 : r1 = a ||| r2) (h2 : r2 = r3) :
    r1 = a ||| r3 := by
  rw [h1, h2]

theorem or_insert_step {w : Nat} (x y yRest zChain : BitVec w) (h : x ||| yRest = zChain) :
    x ||| (y ||| yRest) = y ||| zChain := by
  rw [← BitVec.or_assoc, BitVec.or_comm x y, BitVec.or_assoc, h]

theorem or_congr_left {w : Nat} {a a' : BitVec w} (b : BitVec w) (h : a = a') :
    a ||| b = a' ||| b :=
  h ▸ rfl

theorem or_congr_right {w : Nat} (a : BitVec w) {b b' : BitVec w} (h : b = b') :
    a ||| b = a ||| b' :=
  h ▸ rfl

theorem or_congr {w : Nat} {a a' b b' : BitVec w} (ha : a = a') (hb : b = b') :
    a ||| b = a' ||| b' := by
  cases ha; cases hb; rfl

theorem or_of_raw {w : Nat} (a b : BitVec w) : BitVec.or a b = a ||| b := rfl

end AtomSep.BV.AC

end

/-! ## 2. `bv_ac` Direct-Term AC Normalizer & Tactic -/

public meta section

namespace AtomSep.BV.AC

open Lean Meta Elab Tactic

private inductive BvAcOp where
  | add
  | xor
  | and
  | or
  deriving BEq, DecidableEq, Repr

/-! ### 2.1 Fast Structural Equality & Ordering (Modulo `mdata` and Binder Info) -/

private partial def eqExprModMData (a b : Expr) : Bool :=
  let a := a.consumeMData
  let b := b.consumeMData
  if a == b then true
  else
    match a, b with
    | .app f1 a1, .app f2 a2 => eqExprModMData f1 f2 && eqExprModMData a1 a2
    | .lam _ t1 b1 _, .lam _ t2 b2 _ => eqExprModMData t1 t2 && eqExprModMData b1 b2
    | .forallE _ t1 b1 _, .forallE _ t2 b2 _ => eqExprModMData t1 t2 && eqExprModMData b1 b2
    | .letE _ t1 v1 b1 _, .letE _ t2 v2 b2 _ =>
      eqExprModMData t1 t2 && eqExprModMData v1 v2 && eqExprModMData b1 b2
    | .proj n1 i1 s1, .proj n2 i2 s2 => n1 == n2 && i1 == i2 && eqExprModMData s1 s2
    | _, _ => false

private def exprTag : Expr → Nat
  | .bvar _ => 0
  | .fvar _ => 1
  | .mvar _ => 2
  | .sort _ => 3
  | .const _ _ => 4
  | .app _ _ => 5
  | .lam _ _ _ _ => 6
  | .forallE _ _ _ _ => 7
  | .letE _ _ _ _ _ => 8
  | .lit _ => 9
  | .proj _ _ _ => 10
  | .mdata _ _ => 11

private def levelTag : Level → Nat
  | .zero => 0
  | .succ _ => 1
  | .max _ _ => 2
  | .imax _ _ => 3
  | .param _ => 4
  | .mvar _ => 5

private partial def cmpLevel (u v : Level) : Ordering :=
  if u == v then .eq
  else
    match u, v with
    | .succ u1, .succ v1 => cmpLevel u1 v1
    | .max u1 u2, .max v1 v2 =>
      match cmpLevel u1 v1 with
      | .eq => cmpLevel u2 v2
      | o => o
    | .imax u1 u2, .imax v1 v2 =>
      match cmpLevel u1 v1 with
      | .eq => cmpLevel u2 v2
      | o => o
    | .param n1, .param n2 => Name.quickCmp n1 n2
    | .mvar m1, .mvar m2 => Name.quickCmp m1.name m2.name
    | _, _ => compare (levelTag u) (levelTag v)

private def cmpLevels : List Level → List Level → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | u :: us, v :: vs =>
    match cmpLevel u v with
    | .eq => cmpLevels us vs
    | o => o

private def cmpLit : Literal → Literal → Ordering
  | .natVal n1, .natVal n2 => compare n1 n2
  | .strVal s1, .strVal s2 => compare s1 s2
  | .natVal _, .strVal _ => .lt
  | .strVal _, .natVal _ => .gt

private def cmpFVar (lctx : LocalContext) (i j : FVarId) : Ordering :=
  if i == j then .eq
  else
    match lctx.find? i, lctx.find? j with
    | some d1, some d2 =>
      match compare d1.index d2.index with
      | .eq => Name.quickCmp i.name j.name
      | o => o
    | some _, none => .lt
    | none, some _ => .gt
    | none, none => Name.quickCmp i.name j.name

private partial def cmpExpr (lctx : LocalContext) (a b : Expr) : Ordering :=
  let a := a.consumeMData
  let b := b.consumeMData
  if a == b then .eq
  else
    match a, b with
    | .bvar i, .bvar j => compare i j
    | .fvar i, .fvar j => cmpFVar lctx i j
    | .mvar i, .mvar j => Name.quickCmp i.name j.name
    | .sort u, .sort v => cmpLevel u v
    | .const n1 us1, .const n2 us2 =>
      match Name.quickCmp n1 n2 with
      | .eq => cmpLevels us1 us2
      | o => o
    | .app f1 a1, .app f2 a2 =>
      match cmpExpr lctx f1 f2 with
      | .eq => cmpExpr lctx a1 a2
      | o => o
    | .lam _ t1 b1 _, .lam _ t2 b2 _ =>
      match cmpExpr lctx t1 t2 with
      | .eq => cmpExpr lctx b1 b2
      | o => o
    | .forallE _ t1 b1 _, .forallE _ t2 b2 _ =>
      match cmpExpr lctx t1 t2 with
      | .eq => cmpExpr lctx b1 b2
      | o => o
    | .letE _ t1 v1 b1 _, .letE _ t2 v2 b2 _ =>
      match cmpExpr lctx t1 t2 with
      | .eq =>
        match cmpExpr lctx v1 v2 with
        | .eq => cmpExpr lctx b1 b2
        | o => o
      | o => o
    | .lit l1, .lit l2 => cmpLit l1 l2
    | .proj n1 i1 s1, .proj n2 i2 s2 =>
      match Name.quickCmp n1 n2 with
      | .eq =>
        match compare i1 i2 with
        | .eq => cmpExpr lctx s1 s2
        | o => o
      | o => o
    | _, _ => compare (exprTag a) (exprTag b)

/-! ### 2.2 Per-Width Cached Operator Heads & Proof Builders -/

private structure AcCtx where
  w : Expr
  wLit? : Option Nat
  bvTy : Expr
  origTy : Expr
  addHead : Expr
  xorHead : Expr
  andHead : Expr
  orHead : Expr
  lctx : LocalContext
  unfoldLets : Bool

private def getNatLit? (e : Expr) : Option Nat :=
  let c := e.consumeMData
  if let .lit (.natVal n) := c then some n
  else if c.isConstOf ``Nat.zero then some 0
  else if c.isAppOfArity ``OfNat.ofNat 3 then
    if (c.getArg! 0).consumeMData.isConstOf ``Nat then
      match (c.getArg! 1).consumeMData with
      | .lit (.natVal n) => some n
      | _ => none
    else none
  else none

private def AcCtx.mkFor (w origTy : Expr) (lctx : LocalContext) (unfoldLets : Bool) : AcCtx :=
  let bvTy := mkApp (mkConst ``BitVec) w
  let u0 := Level.zero
  let addHead := mkApp4 (mkConst ``HAdd.hAdd [u0, u0, u0]) bvTy bvTy bvTy
    (mkApp2 (mkConst ``instHAdd [u0]) bvTy (mkApp (mkConst ``BitVec.instAdd) w))
  let xorHead := mkApp4 (mkConst ``HXor.hXor [u0, u0, u0]) bvTy bvTy bvTy
    (mkApp2 (mkConst ``instHXorOfXorOp [u0]) bvTy (mkApp (mkConst ``BitVec.instXorOp) w))
  let andHead := mkApp4 (mkConst ``HAnd.hAnd [u0, u0, u0]) bvTy bvTy bvTy
    (mkApp2 (mkConst ``instHAndOfAndOp [u0]) bvTy (mkApp (mkConst ``BitVec.instAndOp) w))
  let orHead := mkApp4 (mkConst ``HOr.hOr [u0, u0, u0]) bvTy bvTy bvTy
    (mkApp2 (mkConst ``instHOrOfOrOp [u0]) bvTy (mkApp (mkConst ``BitVec.instOrOp) w))
  { w, wLit? := getNatLit? w, bvTy, origTy := origTy.consumeMData,
    addHead, xorHead, andHead, orHead, lctx, unfoldLets }

private def AcCtx.opHead (ctx : AcCtx) : BvAcOp → Expr
  | .add => ctx.addHead
  | .xor => ctx.xorHead
  | .and => ctx.andHead
  | .or => ctx.orHead

private def AcCtx.opApp (ctx : AcCtx) (op : BvAcOp) (a b : Expr) : Expr :=
  mkApp2 (ctx.opHead op) a b

private def AcCtx.mkAssoc (ctx : AcCtx) (op : BvAcOp) (a b c : Expr) : Expr :=
  let nm := match op with
    | .add => ``add_assoc
    | .xor => ``xor_assoc
    | .and => ``and_assoc
    | .or => ``or_assoc
  mkApp4 (mkConst nm) ctx.w a b c

private def AcCtx.mkAssocRight (ctx : AcCtx) (op : BvAcOp) (a b t bt h : Expr) : Expr :=
  let nm := match op with
    | .add => ``add_assoc_right
    | .xor => ``xor_assoc_right
    | .and => ``and_assoc_right
    | .or => ``or_assoc_right
  mkApp6 (mkConst nm) ctx.w a b t bt h

private def AcCtx.mkComm (ctx : AcCtx) (op : BvAcOp) (a b : Expr) : Expr :=
  let nm := match op with
    | .add => ``add_comm
    | .xor => ``xor_comm
    | .and => ``and_comm
    | .or => ``or_comm
  mkApp3 (mkConst nm) ctx.w a b

private def AcCtx.mkLeftComm (ctx : AcCtx) (op : BvAcOp) (a b c : Expr) : Expr :=
  let nm := match op with
    | .add => ``add_left_comm
    | .xor => ``xor_left_comm
    | .and => ``and_left_comm
    | .or => ``or_left_comm
  mkApp4 (mkConst nm) ctx.w a b c

private def AcCtx.mkPullStep (ctx : AcCtx) (op : BvAcOp) (r target rest rest' h : Expr) : Expr :=
  let nm := match op with
    | .add => ``add_pull_step
    | .xor => ``xor_pull_step
    | .and => ``and_pull_step
    | .or => ``or_pull_step
  mkApp6 (mkConst nm) ctx.w r target rest rest' h

private def AcCtx.mkPullTrans (ctx : AcCtx) (op : BvAcOp) (a r1 r2 r3 h1 h2 : Expr) : Expr :=
  let nm := match op with
    | .add => ``add_pull_trans
    | .xor => ``xor_pull_trans
    | .and => ``and_pull_trans
    | .or => ``or_pull_trans
  mkApp7 (mkConst nm) ctx.w a r1 r2 r3 h1 h2

private def AcCtx.mkInsertStep (ctx : AcCtx) (op : BvAcOp) (x y yRest zChain h : Expr) : Expr :=
  let nm := match op with
    | .add => ``add_insert_step
    | .xor => ``xor_insert_step
    | .and => ``and_insert_step
    | .or => ``or_insert_step
  mkApp6 (mkConst nm) ctx.w x y yRest zChain h

private def AcCtx.mkCongrLeft (ctx : AcCtx) (op : BvAcOp) (a a' b h : Expr) : Expr :=
  let nm := match op with
    | .add => ``add_congr_left
    | .xor => ``xor_congr_left
    | .and => ``and_congr_left
    | .or => ``or_congr_left
  mkApp5 (mkConst nm) ctx.w a a' b h

private def AcCtx.mkCongrRight (ctx : AcCtx) (op : BvAcOp) (a b b' h : Expr) : Expr :=
  let nm := match op with
    | .add => ``add_congr_right
    | .xor => ``xor_congr_right
    | .and => ``and_congr_right
    | .or => ``or_congr_right
  mkApp5 (mkConst nm) ctx.w a b b' h

private def AcCtx.mkRaw (ctx : AcCtx) (op : BvAcOp) (a b : Expr) : Expr :=
  let nm := match op with
    | .add => ``add_of_raw
    | .xor => ``xor_of_raw
    | .and => ``and_of_raw
    | .or => ``or_of_raw
  mkApp3 (mkConst nm) ctx.w a b

private def AcCtx.transOpt (ctx : AcCtx) (a b c : Expr) (h1? h2? : Option Expr) : Option Expr :=
  match h1?, h2? with
  | none, h2? => h2?
  | h1?, none => h1?
  | some h1, some h2 =>
    some (mkApp6 (mkConst ``Eq.trans [Level.one]) ctx.bvTy a b c h1 h2)

private def AcCtx.sameWidth (ctx : AcCtx) (w' : Expr) : Bool :=
  let w' := w'.consumeMData
  if w' == ctx.w || eqExprModMData w' ctx.w then true
  else
    match ctx.wLit?, getNatLit? w' with
    | some n1, some n2 => n1 == n2
    | _, _ => false

private def AcCtx.isTargetBvTy (ctx : AcCtx) (ty : Expr) : Bool :=
  let ty := ty.consumeMData
  if ty == ctx.bvTy || ty == ctx.origTy then true
  else if ty.isAppOfArity ``BitVec 1 then ctx.sameWidth (ty.getArg! 0)
  else false

/-- Single-pass head dispatch for `+`, `^^^`, `&&&`, `|||`, and raw `BitVec.{add,xor,and,or}`. -/
private def AcCtx.matchAcOp? (ctx : AcCtx) (e : Expr) : Option (BvAcOp × Bool × Expr × Expr) :=
  let c := e.consumeMData
  match c with
  | .app (.app f a) b =>
    match f with
    | .app (.app (.app (.app (.const nm _) ty0) ty1) _) _ =>
      let op? :=
        if nm == ``HAdd.hAdd then some .add
        else if nm == ``HXor.hXor then some .xor
        else if nm == ``HAnd.hAnd then some .and
        else if nm == ``HOr.hOr then some .or
        else none
      match op? with
      | some op =>
        if ctx.isTargetBvTy ty0 && ctx.isTargetBvTy ty1 then some (op, false, a, b) else none
      | none => none
    | .app (.const nm _) wArg =>
      let op? :=
        if nm == ``BitVec.add then some .add
        else if nm == ``BitVec.xor then some .xor
        else if nm == ``BitVec.and then some .and
        else if nm == ``BitVec.or then some .or
        else none
      match op? with
      | some op =>
        if ctx.sameWidth wArg then some (op, true, a, b) else none
      | none => none
    | _ => none
  | _ => none

private partial def AcCtx.stripWrapper (ctx : AcCtx) (e : Expr) (fuel : Nat) : Expr × Nat :=
  let c := e.consumeMData
  match c with
  | .app (.app (.const nm _) _) inner =>
    if nm == ``id then ctx.stripWrapper inner fuel else (c, fuel)
  | .letE _ _ val body _ =>
    if fuel > 0 then ctx.stripWrapper (body.instantiate1 val) (fuel - 1) else (c, fuel)
  | .fvar fv =>
    if ctx.unfoldLets && fuel > 0 then
      match ctx.lctx.find? fv with
      | some (.ldecl _ _ _ _ val _ _) => ctx.stripWrapper val (fuel - 1)
      | _ => (c, fuel)
    else (c, fuel)
  | _ => (c, fuel)

private def hasUnfoldableLet (lctx : LocalContext) (e : Expr) : Bool :=
  (e.find? fun sub =>
    sub.isLet ||
    match sub with
    | .fvar fv =>
      match lctx.find? fv with
      | some (.ldecl ..) => true
      | _ => false
    | _ => false).isSome

/-! ### 2.3 Fused Insertion Sort (Nested Subtrees) & Direct Pull-to-Front Permutation -/

private def insertInto (ctx : AcCtx) (op : BvAcOp) (x : Expr) :
    List Expr → Expr → List Expr × Expr × Option Expr
  | [y], _ =>
    if cmpExpr ctx.lctx x y != .gt then
      ([x, y], ctx.opApp op x y, none)
    else
      ([y, x], ctx.opApp op y x, some (ctx.mkComm op x y))
  | y :: z :: zs, yChain =>
    if cmpExpr ctx.lctx x y != .gt then
      (x :: y :: z :: zs, ctx.opApp op x yChain, none)
    else
      let yRest := yChain.appArg!
      let (zLeaves, zChain, pfRec?) := insertInto ctx op x (z :: zs) yRest
      let pf := match pfRec? with
        | none => ctx.mkLeftComm op x y yRest
        | some pfRec => ctx.mkInsertStep op x y yRest zChain pfRec
      (y :: zLeaves, ctx.opApp op y zChain, some pf)
  | [], yChain =>
    ([x], yChain, none)

private def sortChain (ctx : AcCtx) (op : BvAcOp) :
    List Expr → Expr → List Expr × Expr × Option Expr
  | [], chain => ([], chain, none)
  | [x], chain => ([x], chain, none)
  | x :: y :: ys, chain =>
    let rest := chain.appArg!
    let (sortedRest, restChain, pfRest?) := sortChain ctx op (y :: ys) rest
    let pf1? := pfRest?.map (ctx.mkCongrRight op x rest restChain)
    let (sortedAll, finalChain, pfIns?) := insertInto ctx op x sortedRest restChain
    let pf? := ctx.transOpt chain (ctx.opApp op x restChain) finalChain pf1? pfIns?
    (sortedAll, finalChain, pf?)

/-- Pull the first occurrence of `target` in `xs` (`xs.length ≥ 2`, `chain = rightAssoc op xs`)
    to the front using fused single-node `pull_step` lemmas. -/
private def pullFront (ctx : AcCtx) (op : BvAcOp) (target : Expr) :
    List Expr → Expr → Option (List Expr × Expr × Option Expr)
  | [x, y], _ =>
    if eqExprModMData target x then
      some ([y], y, none)
    else if eqExprModMData target y then
      some ([x], x, some (ctx.mkComm op x y))
    else
      none
  | x :: y :: zs, chain =>
    let rest := chain.appArg!
    if eqExprModMData target x then
      some (y :: zs, rest, none)
    else
      match pullFront ctx op target (y :: zs) rest with
      | none => none
      | some (remRest, remRestChain, pfRest?) =>
        let newTail := ctx.opApp op x remRestChain
        let pf := match pfRest? with
          | none => ctx.mkLeftComm op x y remRestChain
          | some pfRest => ctx.mkPullStep op x target rest remRestChain pfRest
        some (x :: remRest, newTail, some pf)
  | _, _ => none

/-- Directly prove `srcChain = targetChain` by pulling each `targetLeaves` element to the front
    of `srcChain` in order (zero sorting swaps on the target/LHS chain). -/
private def permChain (ctx : AcCtx) (op : BvAcOp) :
    List Expr → Expr → List Expr → Expr → Option (Option Expr)
  | [a], _, [b], _ =>
    if eqExprModMData a b then some none else none
  | a :: a2 :: as, targetChain, srcLeaves, srcChain =>
    let targetRest := targetChain.appArg!
    match pullFront ctx op a srcLeaves srcChain with
    | none => none
    | some (remLeaves, remChain, pfPull?) =>
      match permChain ctx op (a2 :: as) targetRest remLeaves remChain with
      | none => none
      | some pfTail? =>
        match pfPull?, pfTail? with
        | none, none => some none
        | some pfPull, none => some (some pfPull)
        | none, some pfTail => some (some (ctx.mkCongrRight op a remChain targetRest pfTail))
        | some pfPull, some pfTail =>
          some (some (ctx.mkPullTrans op a srcChain remChain targetRest pfPull pfTail))
  | _, _, _, _ => none

/-! ### 2.4 O(n) Right-Association Flattening (Fused `assoc_right`) -/

mutual
private partial def flattenInto (ctx : AcCtx) (op : BvAcOp) (e : Expr)
    (rest? : Option (List Expr × Expr)) (fuel : Nat) : List Expr × Expr × Option Expr × Nat :=
  let (c, fuel) := ctx.stripWrapper e fuel
  match rest? with
  | none =>
    match ctx.matchAcOp? c with
    | some (op', isRaw, a, b) =>
      if op' == op then
        let ab := ctx.opApp op a b
        let pfRaw? := if isRaw then some (ctx.mkRaw op a b) else none
        let (bLeaves, bChain, pfB?, fuel) := flattenInto ctx op b none fuel
        let aBChain := ctx.opApp op a bChain
        let pf1? := pfB?.map (ctx.mkCongrRight op a b bChain)
        let (fullLeaves, fullChain, pf2?, fuel) := flattenInto ctx op a (some (bLeaves, bChain)) fuel
        let pf01? := ctx.transOpt c ab aBChain pfRaw? pf1?
        let pfAll? := ctx.transOpt c aBChain fullChain pf01? pf2?
        (fullLeaves, fullChain, pfAll?, fuel)
      else
        let (e', pf?, fuel) := canonExpr ctx c fuel
        ([e'], e', pf?, fuel)
    | none =>
      ([c], c, none, fuel)
  | some (tLeaves, tExpr) =>
    match ctx.matchAcOp? c with
    | some (op', isRaw, a, b) =>
      if op' == op then
        let ab := ctx.opApp op a b
        let startExpr := ctx.opApp op c tExpr
        let pfRaw? := if isRaw then some (ctx.mkCongrLeft op c ab tExpr (ctx.mkRaw op a b)) else none
        let (btLeaves, btExpr, pfBT?, fuel) := flattenInto ctx op b (some (tLeaves, tExpr)) fuel
        let aBtExpr := ctx.opApp op a btExpr
        let pf12 := match pfBT? with
          | none => ctx.mkAssoc op a b tExpr
          | some pfBT => ctx.mkAssocRight op a b tExpr btExpr pfBT
        let (fullLeaves, fullChain, pf3?, fuel) := flattenInto ctx op a (some (btLeaves, btExpr)) fuel
        let pf012? := ctx.transOpt startExpr (ctx.opApp op ab tExpr) aBtExpr pfRaw? (some pf12)
        let pfAll? := ctx.transOpt startExpr aBtExpr fullChain pf012? pf3?
        (fullLeaves, fullChain, pfAll?, fuel)
      else
        let (e', pfE?, fuel) := canonExpr ctx c fuel
        let pf? := pfE?.map (ctx.mkCongrLeft op c e' tExpr)
        (e' :: tLeaves, ctx.opApp op e' tExpr, pf?, fuel)
    | none =>
      (c :: tLeaves, ctx.opApp op c tExpr, none, fuel)

private partial def canonExpr (ctx : AcCtx) (e : Expr) (fuel : Nat) : Expr × Option Expr × Nat :=
  let (c, fuel) := ctx.stripWrapper e fuel
  match ctx.matchAcOp? c with
  | none => (c, none, fuel)
  | some (op, _, _, _) =>
    let (leaves, chain, pfFlat?, fuel) := flattenInto ctx op c none fuel
    let (_, sortedChain, pfSort?) := sortChain ctx op leaves chain
    let pf? := ctx.transOpt c chain sortedChain pfFlat? pfSort?
    (sortedChain, pf?, fuel)
end

/-! ### 2.5 Goal Solving & Tactic Entry Points -/

private def runPass (w origTy : Expr) (lctx : LocalContext) (lhs rhs : Expr) (unfoldLets : Bool) :
    Except (Expr × Expr) Expr :=
  let ctx := AcCtx.mkFor w origTy lctx unfoldLets
  let (lhs0, fuelL) := ctx.stripWrapper lhs 64
  let (rhs0, fuelR) := ctx.stripWrapper rhs 64
  if eqExprModMData lhs0 rhs0 then
    .ok (mkApp2 (mkConst ``Eq.refl [Level.one]) ctx.bvTy lhs0)
  else
    match ctx.matchAcOp? lhs0, ctx.matchAcOp? rhs0 with
    | some (opL, _, _, _), some (opR, _, _, _) =>
      if opL == opR then
        let (lhsLeaves, lhsChain, pfL?, _) := flattenInto ctx opL lhs0 none fuelL
        let (rhsLeaves, rhsChain, pfR?, _) := flattenInto ctx opR rhs0 none fuelR
        if lhsLeaves.length == rhsLeaves.length then
          match permChain ctx opL lhsLeaves lhsChain rhsLeaves rhsChain with
          | some pfPerm? =>
            let pfRToL? := ctx.transOpt rhs0 rhsChain lhsChain pfR? pfPerm?
            match pfL?, pfRToL? with
            | none, none =>
              .ok (mkApp2 (mkConst ``Eq.refl [Level.one]) ctx.bvTy lhsChain)
            | some hL, none =>
              .ok hL
            | none, some hRToL =>
              .ok (mkApp4 (mkConst ``Eq.symm [Level.one]) ctx.bvTy rhs0 lhsChain hRToL)
            | some hL, some hRToL =>
              let hSymm := mkApp4 (mkConst ``Eq.symm [Level.one]) ctx.bvTy rhs0 lhsChain hRToL
              .ok (mkApp6 (mkConst ``Eq.trans [Level.one]) ctx.bvTy lhs0 lhsChain rhs0 hL hSymm)
          | none =>
            let (_, lhsSorted, _) := sortChain ctx opL lhsLeaves lhsChain
            let (_, rhsSorted, _) := sortChain ctx opR rhsLeaves rhsChain
            .error (lhsSorted, rhsSorted)
        else
          let (_, lhsSorted, _) := sortChain ctx opL lhsLeaves lhsChain
          let (_, rhsSorted, _) := sortChain ctx opR rhsLeaves rhsChain
          .error (lhsSorted, rhsSorted)
      else
        let (lhsCanon, _, _) := canonExpr ctx lhs0 fuelL
        let (rhsCanon, _, _) := canonExpr ctx rhs0 fuelR
        .error (lhsCanon, rhsCanon)
    | _, _ =>
      let (lhsCanon, pfL?, _) := canonExpr ctx lhs0 fuelL
      let (rhsCanon, pfR?, _) := canonExpr ctx rhs0 fuelR
      if eqExprModMData lhsCanon rhsCanon then
        match pfL?, pfR? with
        | none, none =>
          .ok (mkApp2 (mkConst ``Eq.refl [Level.one]) ctx.bvTy lhsCanon)
        | some hL, none =>
          .ok hL
        | none, some hR =>
          .ok (mkApp4 (mkConst ``Eq.symm [Level.one]) ctx.bvTy rhs0 lhsCanon hR)
        | some hL, some hR =>
          let hRSymm := mkApp4 (mkConst ``Eq.symm [Level.one]) ctx.bvTy rhs0 rhsCanon hR
          .ok (mkApp6 (mkConst ``Eq.trans [Level.one]) ctx.bvTy lhs0 lhsCanon rhs0 hL hRSymm)
      else
        .error (lhsCanon, rhsCanon)

private def extractBvEqGoal? (goalTy : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let g := goalTy.consumeMData
  let eqParts? ←
    match g.eq? with
    | some p => pure (some p)
    | none =>
      let g' ← withTransparency .reducible (whnf g)
      pure g'.consumeMData.eq?
  let some (ty, lhs, rhs) := eqParts? | return none
  let ty0 := ty.consumeMData
  if ty0.isAppOfArity ``BitVec 1 then
    return some (ty0.getArg! 0, ty0, lhs, rhs)
  let ty' ← withTransparency .reducible (whnf ty0)
  let ty' := ty'.consumeMData
  if ty'.isAppOfArity ``BitVec 1 then
    return some (ty'.getArg! 0, ty0, lhs, rhs)
  return none

/-- Programmatic entry point: close `mvar` if it is a `BitVec w` AC equality over
    `+`, `^^^`, `&&&`, `|||`. Returns `true` iff `mvar` was closed. -/
def tryCloseBvAc? (mvar : MVarId) : MetaM Bool := mvar.withContext do
  let goalTy ← instantiateMVars (← mvar.getType)
  let some (w, origTy, lhs, rhs) ← extractBvEqGoal? goalTy | return false
  let lctx ← getLCtx
  match runPass w origTy lctx lhs rhs false with
  | .ok pf =>
    mvar.assign pf
    return true
  | .error _ =>
    if hasUnfoldableLet lctx lhs || hasUnfoldableLet lctx rhs then
      match runPass w origTy lctx lhs rhs true with
      | .ok pf =>
        mvar.assign pf
        return true
      | .error _ => return false
    else
      return false

/-- Core implementation of the `bv_ac` tactic. -/
def bvAcCore : TacticM Unit := withMainContext do
  let mvar ← getMainGoal
  let goalTy ← instantiateMVars (← mvar.getType)
  let g := goalTy.consumeMData
  let eqParts? ←
    match g.eq? with
    | some p => pure (some p)
    | none =>
      let g' ← withTransparency .reducible (whnf g)
      pure g'.consumeMData.eq?
  let some (ty, lhs, rhs) := eqParts?
    | throwError "bv_ac: expected a `BitVec` equality goal, got\n  {goalTy}"
  let w? ← do
    let ty0 := ty.consumeMData
    if ty0.isAppOfArity ``BitVec 1 then pure (some (ty0.getArg! 0))
    else
      let ty' ← withTransparency .reducible (whnf ty0)
      let ty' := ty'.consumeMData
      if ty'.isAppOfArity ``BitVec 1 then pure (some (ty'.getArg! 0))
      else pure none
  let some w := w?
    | throwError "bv_ac: expected a `BitVec` equality goal, got equality on `{ty}`"
  let lctx ← getLCtx
  match runPass w ty lctx lhs rhs false with
  | .ok pf =>
    mvar.assign pf
  | .error (lhsC, rhsC) =>
    if hasUnfoldableLet lctx lhs || hasUnfoldableLet lctx rhs then
      match runPass w ty lctx lhs rhs true with
      | .ok pf =>
        mvar.assign pf
      | .error (lhsC2, rhsC2) =>
        throwError "bv_ac: normalized `BitVec` AC expressions do not match\n  LHS (canonical): {lhsC2}\n  RHS (canonical): {rhsC2}"
    else
      throwError "bv_ac: normalized `BitVec` AC expressions do not match\n  LHS (canonical): {lhsC}\n  RHS (canonical): {rhsC}"

/-- Fast direct-term associative-commutative equality prover for `BitVec w` over
    `+`, `^^^`, `&&&`, and `|||` (including nested combinations of these operators). -/
syntax "bv_ac" : tactic

elab_rules : tactic
  | `(tactic| bv_ac) => bvAcCore

end AtomSep.BV.AC

end
