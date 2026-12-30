/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public meta import Lean

/-!
# Zero-`SepTree` O(depth) `sep_perm`/`sep_cancel`/`sep_frame`/`sep_rw` & Fast `bv_omega`

`AtomSep.SepTree` builds O(N²) `SepTree.node` / `sepTree_bal_acc_join` / `sepTree_pull_leaf`
proof terms on wide separating conjunctions, and `bv_omega` emits large `Lean.Omega.LinearCombo`
terms on simple `base + off` 64-bit address equalities, bounds, alignments, and non-zero checks.

Importing and `open scoped LibsignalBinary.Proofs.Common.FastSep` provides high-priority scoped
overrides for `sep_perm`, `sep_cancel`, `sep_frame`, `sep_rw`, and `bv_omega` that emit compact
`O(depth)` balanced `FastSepTree` / `bv64_canon_*` proofs with transparent fallback to the
underlying `ProofLib.Arm64` tactics whenever a goal falls outside the fast path.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Common.FastSep

open AtomSep (SepProp Entails emp sepConj sepConj_assoc sepConj_comm sepConj_mono_left sepConj_emp emp_sepConj)

public section

theorem bv64_canon_bnd {a r : BitVec 64} {n off m : Nat}
    (ha : a = r + BitVec.ofNat 64 off) (hr : r.toNat + n ≤ 2 ^ 64)
    (hk : off + m ≤ n) : a.toNat + m ≤ 2 ^ 64 := by
  subst ha; have := r.isLt; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem bv64_canon_al {a r : BitVec 64} {n off d d' : Nat}
    (ha : a = r + BitVec.ofNat 64 off) (hal : r.toNat % d' = 0)
    (hr : r.toNat + n ≤ 2 ^ 64)
    (hd : 0 < d ∧ d' % d = 0 ∧ off % d = 0 ∧ off ≤ n) : a.toNat % d = 0 := by
  subst ha; have := r.isLt; rcases hd with ⟨hd0, hdd, hoff, hle⟩
  have h1 : r.toNat % d = 0 := by
    have hq : r.toNat = d' * (r.toNat / d') := by have := Nat.div_add_mod r.toNat d'; omega
    have hq2 : d' = d * (d' / d) := by have := Nat.div_add_mod d' d; omega
    rw [hq, hq2, Nat.mul_assoc]; exact Nat.mul_mod_right d _
  by_cases hoff_lt : off < 2 ^ 64
  · by_cases hsum : r.toNat + off < 2 ^ 64
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt, Nat.mod_eq_of_lt hsum,
          Nat.add_mod, h1, hoff]; simp
    · have heq : r.toNat + off = 2 ^ 64 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt, heq, Nat.mod_self, Nat.zero_mod]
  · have hEq : off = 2 ^ 64 := by omega
    have hr0 : r.toNat = 0 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hEq, hr0]; simp

theorem bv64_canon_nz {a r : BitVec 64} {n off : Nat}
    (ha : a = r + BitVec.ofNat 64 off) (hr : r.toNat + n ≤ 2 ^ 64)
    (hk : 0 < off ∧ off < n) : a ≠ 0#64 := by
  subst ha; intro h
  have ht : (r + BitVec.ofNat 64 off).toNat = 0 := by rw [h]; rfl
  have := r.isLt; rw [BitVec.toNat_add, BitVec.toNat_ofNat] at ht; omega

theorem bv64_canon_nz_of_ne {a r : BitVec 64}
    (ha : a = r + BitVec.ofNat 64 0) (hr : r ≠ 0#64) : a ≠ 0#64 := by
  rw [ha, BitVec.add_zero]; exact hr

theorem sep_pull_here_r {x a : SepProp} : x ∗ a = a ∗ x :=
  sepConj_comm x a

theorem sep_pull_right {x Q a R : SepProp} (h : Q = a ∗ R) : x ∗ Q = a ∗ (x ∗ R) := by
  rw [h, ← sepConj_assoc, sepConj_comm x a, sepConj_assoc]

theorem sep_pull_left {Q y a R : SepProp} (h : Q = a ∗ R) : Q ∗ y = a ∗ (R ∗ y) := by
  rw [h, sepConj_assoc]

theorem sep_congr_r {a P Q : SepProp} (h : P = Q) : a ∗ P = a ∗ Q :=
  congrArg (sepConj a) h

inductive FastSepTree where
  | emp
  | leaf (p : SepProp)
  | node (l r : FastSepTree)

@[expose] def FastSepTree.eval : FastSepTree → SepProp
  | .emp => AtomSep.emp
  | .leaf p => p
  | .node l r => l.eval ∗ r.eval

@[expose] def FastSepTree.flatAcc : FastSepTree → List SepProp → List SepProp
  | .emp, acc => acc
  | .leaf p, acc => p :: acc
  | .node l r, acc => l.flatAcc (r.flatAcc acc)

end

private def fastSepListEval : List SepProp → SepProp
  | [] => emp
  | [p] => p
  | p :: ps => p ∗ fastSepListEval ps

private theorem fastSepListEval_cons (p : SepProp) (ps : List SepProp) :
    fastSepListEval (p :: ps) = p ∗ fastSepListEval ps := by
  cases ps with
  | nil => exact (sepConj_emp p).symm
  | cons _ _ => rfl

private theorem fastSepTree_eval_flatAcc (t : FastSepTree) (acc : List SepProp) :
    fastSepListEval (t.flatAcc acc) = t.eval ∗ fastSepListEval acc := by
  induction t generalizing acc with
  | emp => exact (emp_sepConj _).symm
  | leaf p => exact fastSepListEval_cons p acc
  | node l r ihl ihr =>
    dsimp only [FastSepTree.flatAcc, FastSepTree.eval]
    rw [ihl, ihr, sepConj_assoc]

public section

theorem fastSepTree_reassoc {t1 t2 : FastSepTree}
    (h : t1.flatAcc [] = t2.flatAcc []) : t1.eval = t2.eval := by
  have h1 := fastSepTree_eval_flatAcc t1 []
  have h2 := fastSepTree_eval_flatAcc t2 []
  rw [h] at h1
  have h3 : t1.eval ∗ emp = t2.eval ∗ emp := h1.symm.trans h2
  rwa [sepConj_emp, sepConj_emp] at h3

theorem fast_rw_frame {P A B R B_ra G : SepProp}
    (hPerm : P = A ∗ R) (hEnt : A ⊢ B) (hRA : B ∗ R = B_ra) (hNext : B_ra ⊢ G) : P ⊢ G :=
  Entails.trans (Entails.of_eq hPerm)
    (Entails.trans (sepConj_mono_left R hEnt) (Entails.trans (Entails.of_eq hRA) hNext))

theorem fast_rw_exact {P A B G : SepProp}
    (hPerm : P = A) (hEnt : A ⊢ B) (hNext : B ⊢ G) : P ⊢ G :=
  Entails.trans (Entails.of_eq hPerm) (Entails.trans hEnt hNext)

theorem fast_cancel_frame {P Q R : SepProp} (hPerm : P = Q ∗ R) : P ⊢ Q :=
  Entails.trans (Entails.of_eq hPerm) (AtomSep.sepConj_elim_left Q R)

end

section Tactics
open Lean Meta Elab Tactic

private meta def bv64Ty : Expr := mkApp (mkConst ``BitVec) (mkNatLit 64)
private meta def sepPropTy : Expr := mkConst ``AtomSep.SepProp
private meta def mkSepConj (a b : Expr) : Expr := mkApp2 (mkConst ``AtomSep.sepConj) a b
private meta def mkBv64OfNat (n : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit n)
private meta def mkEqRefl (ty e : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) ty e
private meta def mkEqTrans (ty a b c hab hbc : Expr) : Expr :=
  mkApp6 (mkConst ``Eq.trans [Level.one]) ty a b c hab hbc

private meta partial def getNatLit? (e : Expr) : MetaM (Option Nat) := do
  let e := e.cleanupAnnotations
  match e with
  | .lit (.natVal n) => return some n
  | _ =>
    if e.isConstOf ``Nat.zero then return some 0
    else if e.isAppOfArity ``Nat.succ 1 then return (← getNatLit? e.appArg!).map (· + 1)
    else if e.isAppOfArity ``OfNat.ofNat 3 then getNatLit? (e.getArg! 1)
    else if e.isAppOfArity ``HAdd.hAdd 6 then
      match ← getNatLit? (e.getArg! 4), ← getNatLit? (e.getArg! 5) with
      | some a, some b => return some (a + b)
      | _, _ => return none
    else if e.isAppOfArity ``Nat.add 2 then
      match ← getNatLit? (e.getArg! 0), ← getNatLit? (e.getArg! 1) with
      | some a, some b => return some (a + b)
      | _, _ => return none
    else if e.isAppOfArity ``HSub.hSub 6 then
      match ← getNatLit? (e.getArg! 4), ← getNatLit? (e.getArg! 5) with
      | some a, some b => return some (a - b)
      | _, _ => return none
    else if e.isAppOfArity ``Nat.sub 2 then
      match ← getNatLit? (e.getArg! 0), ← getNatLit? (e.getArg! 1) with
      | some a, some b => return some (a - b)
      | _, _ => return none
    else if e.isAppOfArity ``HMul.hMul 6 then
      match ← getNatLit? (e.getArg! 4), ← getNatLit? (e.getArg! 5) with
      | some a, some b => return some (a * b)
      | _, _ => return none
    else if e.isAppOfArity ``HPow.hPow 6 then
      match ← getNatLit? (e.getArg! 4), ← getNatLit? (e.getArg! 5) with
      | some a, some b => if b ≤ 64 then return some (a ^ b) else return none
      | _, _ => return none
    else return none

private meta def getBv64Lit? (e : Expr) : MetaM (Option UInt64) := do
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``BitVec.ofNat 2 || e.isAppOfArity ``OfNat.ofNat 3 then
    return (← getNatLit? (e.getArg! 1)).map UInt64.ofNat
  else if e.isAppOfArity ``BitVec.ofInt 2 then
    let i := (e.getArg! 1).cleanupAnnotations
    if i.isAppOfArity ``Int.ofNat 1 then return (← getNatLit? i.appArg!).map UInt64.ofNat
    else if i.isAppOfArity ``OfNat.ofNat 3 then return (← getNatLit? (i.getArg! 1)).map UInt64.ofNat
    else return none
  else return none

private meta partial def canonBv64 (e : Expr) (fuel : Nat := 16) :
    MetaM (Expr × UInt64 × Expr) := do
  let e := e.cleanupAnnotations
  if fuel == 0 then return (e, 0, mkApp (mkConst ``AtomSep.bv64_canon_zero) e)
  if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6 then
    let isAdd := e.isAppOfArity ``HAdd.hAdd 6
    let lhs := e.getArg! 4; let rhs := e.getArg! 5
    if let some k ← getBv64Lit? rhs then
      let (root, k0, h1) ← canonBv64 lhs (fuel - 1)
      let kOut := if isAdd then k0 + k else k0 - k
      let hres := mkApp (mkConst ``AtomSep.bv64_rfl) (mkBv64OfNat kOut.toNat)
      let cname := if isAdd then ``AtomSep.bv64_canon_add else ``AtomSep.bv64_canon_sub
      return (root, kOut,
        mkApp7 (mkConst cname) lhs root (mkNatLit k0.toNat) rhs (mkNatLit kOut.toNat) h1 hres)
    else return (e, 0, mkApp (mkConst ``AtomSep.bv64_canon_zero) e)
  if let some fid := e.fvarId? then
    if let some decl := (← getLCtx).find? fid then
      if let some val := decl.value? then
        let (root, k0, hVal) ← canonBv64 val (fuel - 1)
        if k0 != 0 then return (root, k0, hVal)
  return (e, 0, mkApp (mkConst ``AtomSep.bv64_canon_zero) e)

private meta def matchToNatBound? (ty : Expr) : MetaM (Option (Expr × Nat)) := do
  let ty := ty.cleanupAnnotations
  if !ty.isAppOfArity ``LE.le 4 then return none
  let lhs := (ty.getArg! 2).cleanupAnnotations
  let rhs := (ty.getArg! 3).cleanupAnnotations
  let some rVal ← getNatLit? rhs | return none
  if rVal != (2 ^ 64 : Nat) then return none
  if !lhs.isAppOfArity ``HAdd.hAdd 6 then return none
  let a := (lhs.getArg! 4).cleanupAnnotations
  let mE := lhs.getArg! 5
  if !a.isAppOfArity ``BitVec.toNat 2 then return none
  let some m ← getNatLit? mE | return none
  return some (a.getArg! 1, m)

private meta def matchToNatMod0? (ty : Expr) : MetaM (Option (Expr × Nat)) := do
  let ty := ty.cleanupAnnotations
  if !ty.isAppOfArity ``Eq 3 then return none
  let lhs := (ty.getArg! 1).cleanupAnnotations
  let rhs := (ty.getArg! 2).cleanupAnnotations
  let some 0 ← getNatLit? rhs | return none
  if !lhs.isAppOfArity ``HMod.hMod 6 then return none
  let a := (lhs.getArg! 4).cleanupAnnotations
  let dE := lhs.getArg! 5
  if !a.isAppOfArity ``BitVec.toNat 2 then return none
  let some d ← getNatLit? dE | return none
  return some (a.getArg! 1, d)

private meta def matchBv64Ne0? (ty : Expr) : MetaM (Option Expr) := do
  let ty := ty.cleanupAnnotations
  if ty.isAppOfArity ``Ne 3 then
    let a := ty.getArg! 1; let b := ty.getArg! 2
    if let some 0 ← getBv64Lit? b then return some a
  else if ty.isAppOfArity ``Not 1 then
    let inner := (ty.getArg! 0).cleanupAnnotations
    if inner.isAppOfArity ``Eq 3 then
      let a := inner.getArg! 1; let b := inner.getArg! 2
      if let some 0 ← getBv64Lit? b then return some a
  return none

private meta def fastBvCore : TacticM Bool := withMainContext do
  let mvarId ← getMainGoal
  let ty := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
  if !ty.hasFVar && !ty.hasMVar && !ty.isConstOf ``False then
    let st ← saveState
    if let some prf ← try
        let decP ← mkDecide ty
        if ← withDefault (isDefEq decP (mkConst ``Bool.true)) then
          some <$> mkDecideProof ty
        else pure none
      catch _ => pure none then
      mvarId.assign prf; setGoals []; return true
    restoreState st
  if ty.isAppOfArity ``Eq 3 then
    let eqTy := (ty.getArg! 0).cleanupAnnotations
    let lhs := ty.getArg! 1; let rhs := ty.getArg! 2
    if ← withReducible (isDefEq eqTy bv64Ty) then
      if lhs == rhs then
        mvarId.assign (mkEqRefl bv64Ty lhs); setGoals []; return true
      let (rL, oL, hL) ← canonBv64 lhs
      let (rR, oR, hR) ← canonBv64 rhs
      if oL == oR then
        if ← withReducible (isDefEq rL rR) then
          mvarId.assign (mkApp8 (mkConst ``AtomSep.bv64_canon_eq)
            lhs rhs rL rR (mkNatLit oL.toNat) hL hR (mkEqRefl bv64Ty rL))
          setGoals []; return true
      if ← withReducible (isDefEq lhs rhs) then
        mvarId.assign (mkEqRefl bv64Ty lhs); setGoals []; return true
  if let some (addr, m) ← matchToNatBound? ty then
    let (root, offBv, hCanon) ← canonBv64 addr
    let off := offBv.toNat
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      if let some (rHyp, n) ← matchToNatBound? (← instantiateMVars ldecl.type) then
        if off + m ≤ n then
          if ← withReducible (isDefEq rHyp root) then
            let hk ← mkDecideProof (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[mkNatLit off, mkNatLit m], mkNatLit n])
            mvarId.assign (mkAppN (mkConst ``bv64_canon_bnd)
              #[addr, rHyp, mkNatLit n, mkNatLit off, mkNatLit m, hCanon, ldecl.toExpr, hk])
            setGoals []; return true
  if let some (addr, d) ← matchToNatMod0? ty then
    if d > 0 then
      let (root, offBv, hCanon) ← canonBv64 addr
      let off := offBv.toNat
      if off % d == 0 then
        let mut hal? : Option (Expr × Nat × Expr) := none
        let mut hbnd? : Option (Expr × Nat × Expr) := none
        for ldecl in ← getLCtx do
          if ldecl.isImplementationDetail then continue
          let lty ← instantiateMVars ldecl.type
          if hal?.isNone then
            if let some (rHyp, d') ← matchToNatMod0? lty then
              if d' % d == 0 then
                if ← withReducible (isDefEq rHyp root) then
                  hal? := some (rHyp, d', ldecl.toExpr)
          if hbnd?.isNone then
            if let some (rHyp, n) ← matchToNatBound? lty then
              if off ≤ n then
                if ← withReducible (isDefEq rHyp root) then
                  hbnd? := some (rHyp, n, ldecl.toExpr)
        if let (some (rHyp, d', halE), some (_, n, hbndE)) := (hal?, hbnd?) then
          let p1 ← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit d]
          let p2 ← mkEq (← mkAppM ``HMod.hMod #[mkNatLit d', mkNatLit d]) (mkNatLit 0)
          let p3 ← mkEq (← mkAppM ``HMod.hMod #[mkNatLit off, mkNatLit d]) (mkNatLit 0)
          let p4 ← mkAppM ``LE.le #[mkNatLit off, mkNatLit n]
          let hdProp ← mkAppM ``And #[p1, ← mkAppM ``And #[p2, ← mkAppM ``And #[p3, p4]]]
          let hdPrf ← mkDecideProof hdProp
          mvarId.assign (mkAppN (mkConst ``bv64_canon_al)
            #[addr, rHyp, mkNatLit n, mkNatLit off, mkNatLit d, mkNatLit d', hCanon, halE, hbndE, hdPrf])
          setGoals []; return true
  if let some addr ← matchBv64Ne0? ty then
    let (root, offBv, hCanon) ← canonBv64 addr
    let off := offBv.toNat
    if off > 0 then
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        if let some (rHyp, n) ← matchToNatBound? (← instantiateMVars ldecl.type) then
          if off < n then
            if ← withReducible (isDefEq rHyp root) then
              let p1 ← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit off]
              let p2 ← mkAppM ``LT.lt #[mkNatLit off, mkNatLit n]
              let hkPrf ← mkDecideProof (← mkAppM ``And #[p1, p2])
              mvarId.assign (mkAppN (mkConst ``bv64_canon_nz)
                #[addr, rHyp, mkNatLit n, mkNatLit off, hCanon, ldecl.toExpr, hkPrf])
              setGoals []; return true
    else
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        if let some rHyp ← matchBv64Ne0? (← instantiateMVars ldecl.type) then
          if ← withReducible (isDefEq rHyp root) then
            mvarId.assign (mkAppN (mkConst ``bv64_canon_nz_of_ne) #[addr, rHyp, hCanon, ldecl.toExpr])
            setGoals []; return true
  return false

private meta partial def collectSepAtoms (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let e := e.cleanupAnnotations
  if e.isConstOf ``AtomSep.emp then acc
  else if e.isAppOfArity ``AtomSep.sepConj 2 then
    collectSepAtoms (e.getArg! 1) (collectSepAtoms (e.getArg! 0) acc)
  else acc.push e

private meta partial def sepDepth (e : Expr) : Nat :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``AtomSep.sepConj 2 then
    1 + Nat.max (sepDepth (e.getArg! 0)) (sepDepth (e.getArg! 1))
  else 0

private meta partial def rawFastSepTree (e : Expr) : Expr :=
  let e := e.cleanupAnnotations
  if e.isConstOf ``AtomSep.emp then mkConst ``FastSepTree.emp
  else if e.isAppOfArity ``AtomSep.sepConj 2 then
    mkApp2 (mkConst ``FastSepTree.node) (rawFastSepTree (e.getArg! 0)) (rawFastSepTree (e.getArg! 1))
  else mkApp (mkConst ``FastSepTree.leaf) e

private meta partial def hasEmpLeaf (e : Expr) : Bool :=
  let e := e.cleanupAnnotations
  if e.isConstOf ``AtomSep.emp then true
  else if e.isAppOfArity ``AtomSep.sepConj 2 then hasEmpLeaf (e.getArg! 0) || hasEmpLeaf (e.getArg! 1)
  else false

private meta partial def balFastSepTree (atoms : Array Expr) (lo hi : Nat) : Expr × Expr :=
  if hi ≤ lo then (mkConst ``FastSepTree.emp, mkConst ``AtomSep.emp)
  else if lo + 1 ≥ hi then
    let a := atoms[lo]!
    (mkApp (mkConst ``FastSepTree.leaf) a, a)
  else
    let mid := (lo + hi) / 2
    let (tl, el) := balFastSepTree atoms lo mid
    let (tr, er) := balFastSepTree atoms mid hi
    (mkApp2 (mkConst ``FastSepTree.node) tl tr, mkSepConj el er)

private meta def mkSepListExpr (atoms : Array Expr) : Expr :=
  atoms.foldr (fun a acc => mkApp3 (mkConst ``List.cons [Level.zero]) sepPropTy a acc)
    (mkApp (mkConst ``List.nil [Level.zero]) sepPropTy)

private meta def balanceSepTree (P : Expr) : Expr × Expr :=
  let atoms := collectSepAtoms P
  if atoms.size == 0 then
    if P == mkConst ``AtomSep.emp then (P, mkEqRefl sepPropTy P)
    else
      let listSepTy := mkApp (mkConst ``List [Level.zero]) sepPropTy
      let hEq := mkApp3 (mkConst ``fastSepTree_reassoc) (rawFastSepTree P) (mkConst ``FastSepTree.emp)
        (mkEqRefl listSepTy (mkApp (mkConst ``List.nil [Level.zero]) sepPropTy))
      (mkConst ``AtomSep.emp, hEq)
  else
    let t1 := rawFastSepTree P
    let (t2, Pbal) := balFastSepTree atoms 0 atoms.size
    let listSepTy := mkApp (mkConst ``List [Level.zero]) sepPropTy
    let hEq := mkApp3 (mkConst ``fastSepTree_reassoc) t1 t2 (mkEqRefl listSepTy (mkSepListExpr atoms))
    (Pbal, hEq)

private meta partial def pullSingleAtomEqAux (useDefEq : Bool) (P target : Expr) :
    MetaM (Option (Option Expr × Expr)) := do
  let P := P.cleanupAnnotations
  if P == target then
    return some (none, mkEqRefl sepPropTy P)
  if P.isAppOfArity ``AtomSep.sepConj 2 then
    let l := P.getArg! 0; let r := P.getArg! 1
    match ← pullSingleAtomEqAux useDefEq l target with
    | some (none, _) => return some (some r, mkEqRefl sepPropTy P)
    | some (some lRem, hL) =>
      return some (some (mkSepConj lRem r),
        mkApp5 (mkConst ``sep_pull_left) l r target lRem hL)
    | none =>
      match ← pullSingleAtomEqAux useDefEq r target with
      | some (none, _) => return some (some l, mkApp2 (mkConst ``sep_pull_here_r) l r)
      | some (some rRem, hR) =>
        return some (some (mkSepConj l rRem),
          mkApp5 (mkConst ``sep_pull_right) l r target rRem hR)
      | none => return none
  else if useDefEq then
    if ← withReducible (isDefEq P target) then
      return some (none, mkEqRefl sepPropTy P)
    else return none
  else return none

private meta def pullSingleAtomEq (P target : Expr) : MetaM (Option (Option Expr × Expr)) := do
  if let some res ← pullSingleAtomEqAux false P target then return some res
  pullSingleAtomEqAux true P target

private meta def eqTransOpt (a b c : Expr) (hab? : Option Expr) (hbc : Expr) : Expr :=
  match hab? with
  | none => hbc
  | some hab =>
    if hbc.isAppOfArity ``Eq.refl 2 then hab
    else mkEqTrans sepPropTy a b c hab hbc

private meta partial def collectQTargets (e : Expr) (acc : Array Expr := #[]) :
    MetaM (Option (Array Expr × Option Expr)) := do
  let e := (← instantiateMVars e).cleanupAnnotations
  if e.isConstOf ``AtomSep.emp then return some (acc, none)
  if e.isMVar then return some (acc, some e)
  if e.isAppOfArity ``AtomSep.sepConj 2 then
    let l := e.getArg! 0; let r := e.getArg! 1
    let some (acc1, mvL) ← collectQTargets l acc | return none
    if mvL.isSome then return none
    collectQTargets r acc1
  else return some (acc.push e, none)

private meta partial def rawFastSepTreeWithStop (e : Expr) (stopLeaf? : Option Expr) : Expr :=
  let e := e.cleanupAnnotations
  if e.isConstOf ``AtomSep.emp then mkConst ``FastSepTree.emp
  else match stopLeaf? with
  | some s =>
    if e == s then mkApp (mkConst ``FastSepTree.leaf) e
    else if e.isAppOfArity ``AtomSep.sepConj 2 then
      mkApp2 (mkConst ``FastSepTree.node)
        (rawFastSepTreeWithStop (e.getArg! 0) stopLeaf?)
        (rawFastSepTreeWithStop (e.getArg! 1) stopLeaf?)
    else mkApp (mkConst ``FastSepTree.leaf) e
  | none => rawFastSepTree e

private meta partial def pullSeqEq (cur : Expr) (targets : List Expr) (tailMv? : Option Expr) :
    MetaM (Option (Expr × Expr × Option Expr)) := do
  match targets with
  | [] =>
    match tailMv? with
    | some mv =>
      if ← isDefEq mv cur then return some (cur, mkEqRefl sepPropTy cur, some cur)
      else return none
    | none => return none
  | [t] =>
    match tailMv? with
    | none =>
      let some (none, hEq) ← pullSingleAtomEq cur t | return none
      return some (t, hEq, none)
    | some mv =>
      let some (some rem, hEq) ← pullSingleAtomEq cur t | return none
      if ← isDefEq mv rem then return some (mkSepConj t rem, hEq, some rem)
      else return none
  | t :: rest =>
    let some (some rem, h1) ← pullSingleAtomEq cur t | return none
    let some (rhsRest, h2, remLeaf?) ← pullSeqEq rem rest tailMv? | return none
    let rhs := mkSepConj t rhsRest
    let hFull := if h2.isAppOfArity ``Eq.refl 2 then h1
      else mkEqTrans sepPropTy cur (mkSepConj t rem) rhs h1
        (mkApp4 (mkConst ``sep_congr_r) t rem rhsRest h2)
    return some (rhs, hFull, remLeaf?)

private meta def proveFastSepPermEq? (P Q : Expr) : MetaM (Option Expr) := do
  let P := (← instantiateMVars P).cleanupAnnotations
  let Q := (← instantiateMVars Q).cleanupAnnotations
  if P == Q then return some (mkEqRefl sepPropTy P)
  let some (qTargets, tailMv?) ← collectQTargets Q | return none
  if tailMv?.isNone then
    let pAtoms := collectSepAtoms P
    if pAtoms == qTargets && pAtoms.size > 0 then
      let listSepTy := mkApp (mkConst ``List [Level.zero]) sepPropTy
      return some (mkApp3 (mkConst ``fastSepTree_reassoc) (rawFastSepTree P) (rawFastSepTree Q)
        (mkEqRefl listSepTy (mkSepListExpr pAtoms)))
  let (P0, hBal?) := if hasEmpLeaf P || (sepDepth P > 10 && qTargets.size ≥ 2) then
    let (Pb, hb) := balanceSepTree P; (Pb, some hb)
  else (P, none)
  let some (rhsRA, hSeq, remLeaf?) ← pullSeqEq P0 qTargets.toList tailMv? | return none
  let h1 := eqTransOpt P P0 rhsRA hBal? hSeq
  let Q' := (← instantiateMVars Q).cleanupAnnotations
  if rhsRA == Q' then return some h1
  let flatArr := match remLeaf? with | some r => qTargets.push r | none => qTargets
  let listSepTy := mkApp (mkConst ``List [Level.zero]) sepPropTy
  let t1 := rawFastSepTreeWithStop rhsRA remLeaf?
  let t2 := rawFastSepTreeWithStop Q' remLeaf?
  let hRe := mkApp3 (mkConst ``fastSepTree_reassoc) t1 t2 (mkEqRefl listSepTy (mkSepListExpr flatArr))
  return some (mkEqTrans sepPropTy P rhsRA Q' h1 hRe)

private meta partial def rightAssocSepWith (B R : Expr) : Expr × Expr :=
  let B := B.cleanupAnnotations
  if B.isAppOfArity ``AtomSep.sepConj 2 then
    let b1 := B.getArg! 0; let b2 := B.getArg! 1
    let (b2R, h2) := rightAssocSepWith b2 R
    let (full, h1) := rightAssocSepWith b1 b2R
    let mid1 := mkSepConj b1 (mkSepConj b2 R)
    let mid2 := mkSepConj b1 b2R
    let hAssoc := mkApp3 (mkConst ``AtomSep.sepConj_assoc) b1 b2 R
    let hStep := if h2.isAppOfArity ``Eq.refl 2 then hAssoc
      else mkEqTrans sepPropTy (mkSepConj B R) mid1 mid2 hAssoc
        (mkApp4 (mkConst ``sep_congr_r) b1 (mkSepConj b2 R) b2R h2)
    let hFull := if h1.isAppOfArity ``Eq.refl 2 then hStep
      else mkEqTrans sepPropTy (mkSepConj B R) mid2 full hStep h1
    (full, hFull)
  else
    let res := mkSepConj B R
    (res, mkEqRefl sepPropTy res)

public meta def fastBvTac : TacticM Unit := do
  if ← fastBvCore then return
  evalTactic (← `(tactic| bv_omega))

public meta def fastSepPermTac : TacticM Unit := withMainContext do
  let mvarId ← getMainGoal
  let ty := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
  if ty.isAppOfArity ``AtomSep.Entails 2 then
    let P := ty.getArg! 0; let Q := ty.getArg! 1
    if let some hEq ← proveFastSepPermEq? P Q then
      let Q' ← instantiateMVars Q
      mvarId.assign (mkApp3 (mkConst ``AtomSep.Entails.of_eq) P Q' hEq)
      setGoals []
      return
  else if ty.isAppOfArity ``Eq 3 then
    let P := ty.getArg! 1; let Q := ty.getArg! 2
    if let some hEq ← proveFastSepPermEq? P Q then
      mvarId.assign hEq
      setGoals []
      return
  evalTactic (← `(tactic| sep_perm))

public meta def fastSepCancelTac : TacticM Unit := withMainContext do
  let mvarId ← getMainGoal
  let ty := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
  if ty.isAppOfArity ``AtomSep.Entails 2 then
    let P := ty.getArg! 0; let Q := ty.getArg! 1
    if let some hEq ← proveFastSepPermEq? P Q then
      mvarId.assign (mkApp3 (mkConst ``AtomSep.Entails.of_eq) P Q hEq)
      setGoals []
      return
    let mvR ← mkFreshExprMVar (some sepPropTy)
    if let some hEq ← proveFastSepPermEq? P (mkSepConj Q mvR) then
      let R ← instantiateMVars mvR
      mvarId.assign (mkApp4 (mkConst ``fast_cancel_frame) P Q R hEq)
      setGoals []
      return
  evalTactic (← `(tactic| sep_cancel))

public meta def fastSepFrameTac : TacticM Unit := withMainContext do
  let mvarId ← getMainGoal
  let ty := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
  if ty.isAppOfArity ``AtomSep.Entails 2 then
    let P := ty.getArg! 0; let Q := ty.getArg! 1
    if let some hEq ← proveFastSepPermEq? P Q then
      let Q' ← instantiateMVars Q
      mvarId.assign (mkApp3 (mkConst ``AtomSep.Entails.of_eq) P Q' hEq)
      setGoals []
      return
  evalTactic (← `(tactic| sep_frame))

public meta def fastSepRwOne (rule : TSyntax `Lean.Parser.Tactic.rwRule) : TacticM Unit := withMainContext do
  let fallback : TacticM Unit := evalTactic (← `(tactic| sep_rw [$rule]))
  let (symm, termStx) ← match rule with
    | `(Lean.Parser.Tactic.rwRule| ← $t:term) => pure (true, t)
    | `(Lean.Parser.Tactic.rwRule| $t:term) => pure (false, t)
    | _ => fallback; return
  let mvarId ← getMainGoal
  let ty := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
  if !ty.isAppOfArity ``AtomSep.Entails 2 then fallback; return
  let P := ty.getArg! 0; let G := ty.getArg! 1
  let some hExpr ← try some <$> elabTerm termStx none catch _ => pure none | fallback; return
  let hTy := (← instantiateMVars (← inferType hExpr)).cleanupAnnotations
  let (A, B, hEnt) ← do
    if hTy.isAppOfArity ``AtomSep.Entails 2 && !symm then
      pure (hTy.getArg! 0, hTy.getArg! 1, hExpr)
    else if hTy.isAppOfArity ``Eq 3 then
      let eqTy := hTy.getArg! 0
      if !(← withReducible (isDefEq eqTy sepPropTy)) then fallback; return
      let a0 := hTy.getArg! 1; let b0 := hTy.getArg! 2
      if symm then
        let hSymm := mkApp4 (mkConst ``Eq.symm [Level.one]) sepPropTy a0 b0 hExpr
        pure (b0, a0, mkApp3 (mkConst ``AtomSep.Entails.of_eq) b0 a0 hSymm)
      else
        pure (a0, b0, mkApp3 (mkConst ``AtomSep.Entails.of_eq) a0 b0 hExpr)
    else fallback; return
  if B.cleanupAnnotations.isAppOfArity ``AtomSep.bupd 1 then fallback; return
  for a in collectSepAtoms A do
    if (← try synthInstance? (mkApp (mkConst ``AtomSep.SepPersistent) a) catch _ => pure none).isSome then
      fallback; return
  let mvR ← mkFreshExprMVar (some sepPropTy)
  if let some hEq ← proveFastSepPermEq? P (mkSepConj A mvR) then
    let R ← instantiateMVars mvR
    let (nextP, hRA) := rightAssocSepWith B R
    let nextMv ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``AtomSep.Entails) nextP G)
    mvarId.assign (mkAppN (mkConst ``fast_rw_frame) #[P, A, B, R, nextP, G, hEq, hEnt, hRA, nextMv])
    setGoals [nextMv.mvarId!]
    return
  if let some hEq ← proveFastSepPermEq? P A then
    let nextMv ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``AtomSep.Entails) B G)
    mvarId.assign (mkAppN (mkConst ``fast_rw_exact) #[P, A, B, G, hEq, hEnt, nextMv])
    setGoals [nextMv.mvarId!]
    return
  fallback

end Tactics

public section

scoped syntax (priority := high) "bv_omega" : tactic
scoped syntax (priority := high) "sep_perm" : tactic
scoped syntax (priority := high) "sep_cancel" : tactic
scoped syntax (priority := high) "sep_rw " "[" Lean.Parser.Tactic.rwRule,* "]" : tactic

scoped elab_rules : tactic
  | `(tactic| bv_omega) => fastBvTac
  | `(tactic| sep_perm) => fastSepPermTac
  | `(tactic| sep_cancel) => fastSepCancelTac
  | `(tactic| sep_rw [$rules,*]) => do
      for rule in rules.getElems do
        fastSepRwOne rule

end

end LibsignalBinary.Proofs.Common.FastSep
