/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean

/-!
# Algebraic `O(depth)` `Nat` `max`-Tree Inequality Solver (`ProofLib.Solvers.NatMaxLe`)

- **Layer / Role**: Untrusted pure `Nat` tactic (`ProofLib:Proof`, zero ISA/Iris/Mathlib
  imports, zero extra axioms, zero `ofReduceBool`).
- **Purpose & Key Exports**:
  - `AtomSep.Solvers.tryCloseNatMaxLe?`: closes `Nat` inequalities `lhs ≤ rhs` / `lhs < rhs`
    (including `≥` / `>`) over nested `max` / `Nat.max` trees and additive constants in linear
    traversal time with `O(depth)` kernel proof terms (zero `omega` `O(2^N)` case splits).
  - `nat_max_le` (and `nat_max_le [def1, def2, ...]`): user-facing tactic wrapper.
-/

set_option autoImplicit false

public section

namespace AtomSep.Solvers

/-! ## 1. Compact `O(1)` Kernel Proof Combinators -/

theorem natMaxLe_of_ble {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

theorem natMaxLe_of_lt_goal {a b : Nat} (h : a + 1 ≤ b) : a < b := h

theorem natMaxLe_add_const_le {a c b : Nat} (h : a ≤ c) : a ≤ c + b :=
  Nat.le_trans h (Nat.le_add_right c b)

theorem natMaxLe_le_add_left {a b c : Nat} (h : a ≤ c) : a ≤ b + c :=
  Nat.le_trans h (Nat.le_add_left c b)

theorem natMaxLe_le_add_right {a b c : Nat} (h : a ≤ b) : a ≤ b + c :=
  Nat.le_trans h (Nat.le_add_right b c)

theorem natMaxLe_max_left {a b c : Nat} (h : a ≤ b) : a ≤ max b c :=
  Nat.le_trans h (Nat.le_max_left b c)

theorem natMaxLe_max_right {a b c : Nat} (h : a ≤ c) : a ≤ max b c :=
  Nat.le_trans h (Nat.le_max_right b c)

theorem natMaxLe_max_elim {a b c : Nat} (h1 : a ≤ c) (h2 : b ≤ c) : max a b ≤ c :=
  Nat.max_le.mpr ⟨h1, h2⟩

theorem natMaxLe_natMax_left {a b c : Nat} (h : a ≤ b) : a ≤ Nat.max b c :=
  Nat.le_trans h (Nat.le_max_left b c)

theorem natMaxLe_natMax_right {a b c : Nat} (h : a ≤ c) : a ≤ Nat.max b c :=
  Nat.le_trans h (Nat.le_max_right b c)

theorem natMaxLe_natMax_elim {a b c : Nat} (h1 : a ≤ c) (h2 : b ≤ c) : Nat.max a b ≤ c :=
  Nat.max_le.mpr ⟨h1, h2⟩

theorem natMaxLe_rhs_k_max_left {l k r1 r2 : Nat} (h : l ≤ k + r1) : l ≤ k + max r1 r2 :=
  Nat.le_trans h (Nat.add_le_add_left (Nat.le_max_left r1 r2) k)

theorem natMaxLe_rhs_k_max_right {l k r1 r2 : Nat} (h : l ≤ k + r2) : l ≤ k + max r1 r2 :=
  Nat.le_trans h (Nat.add_le_add_left (Nat.le_max_right r1 r2) k)

theorem natMaxLe_rhs_k_natMax_left {l k r1 r2 : Nat} (h : l ≤ k + r1) : l ≤ k + Nat.max r1 r2 :=
  Nat.le_trans h (Nat.add_le_add_left (Nat.le_max_left r1 r2) k)

theorem natMaxLe_rhs_k_natMax_right {l k r1 r2 : Nat} (h : l ≤ k + r2) : l ≤ k + Nat.max r1 r2 :=
  Nat.le_trans h (Nat.add_le_add_left (Nat.le_max_right r1 r2) k)

theorem natMaxLe_lhs_k_max_elim {k l1 l2 r : Nat}
    (h1 : k + l1 ≤ r) (h2 : k + l2 ≤ r) : k + max l1 l2 ≤ r := by
  by_cases hle : l1 ≤ l2
  · rw [Nat.max_eq_right hle]; exact h2
  · rw [Nat.max_eq_left (Nat.le_of_not_le hle)]; exact h1

theorem natMaxLe_lhs_k_natMax_elim {k l1 l2 r : Nat}
    (h1 : k + l1 ≤ r) (h2 : k + l2 ≤ r) : k + Nat.max l1 l2 ≤ r :=
  natMaxLe_lhs_k_max_elim h1 h2

theorem natMaxLe_rhs_k_drop_left {l k r1 r2 : Nat} (h : l ≤ k + r2) : l ≤ k + (r1 + r2) :=
  Nat.le_trans h (Nat.add_le_add_left (Nat.le_add_left r2 r1) k)

theorem natMaxLe_rhs_k_drop_right {l k r1 r2 : Nat} (h : l ≤ k + r1) : l ≤ k + (r1 + r2) :=
  Nat.le_trans h (Nat.add_le_add_left (Nat.le_add_right r1 r2) k)

theorem natMaxLe_cancel_le {kL kR d a b : Nat} (hd : kL + d = kR) (h : a ≤ d + b) :
    kL + a ≤ kR + b := by
  rw [← hd, Nat.add_assoc]
  exact Nat.add_le_add_left h kL

theorem natMaxLe_cancel_eq {k a b : Nat} (h : a ≤ b) : k + a ≤ k + b :=
  Nat.add_le_add_left h k

theorem natMaxLe_cancel_gt {kL kR d a b : Nat} (hd : kR + d = kL) (h : d + a ≤ b) :
    kL + a ≤ kR + b := by
  rw [← hd, Nat.add_assoc]
  exact Nat.add_le_add_left h kR

theorem natMaxLe_peel_lhs_l {kL c d x r : Nat} (hd : kL + c = d) (h : d + x ≤ r) :
    kL + (c + x) ≤ r := by
  rw [← Nat.add_assoc, hd]; exact h

theorem natMaxLe_peel_lhs_r {kL c d x r : Nat} (hd : kL + c = d) (h : d + x ≤ r) :
    kL + (x + c) ≤ r := by
  rw [Nat.add_comm x c, ← Nat.add_assoc, hd]; exact h

theorem natMaxLe_peel_lhs0_r {c x r : Nat} (h : c + x ≤ r) : x + c ≤ r := by
  rw [Nat.add_comm]; exact h

theorem natMaxLe_peel_lhs0_zero_l {c x r : Nat} (hc : c = 0) (h : x ≤ r) : c + x ≤ r := by
  rw [hc, Nat.zero_add]; exact h

theorem natMaxLe_peel_lhs0_zero_r {c x r : Nat} (hc : c = 0) (h : x ≤ r) : x + c ≤ r := by
  rw [hc, Nat.add_zero]; exact h

theorem natMaxLe_peel_rhs_l {l kR c d y : Nat} (hd : kR + c = d) (h : l ≤ d + y) :
    l ≤ kR + (c + y) := by
  rw [← Nat.add_assoc, hd]; exact h

theorem natMaxLe_peel_rhs_r {l kR c d y : Nat} (hd : kR + c = d) (h : l ≤ d + y) :
    l ≤ kR + (y + c) := by
  rw [Nat.add_comm y c, ← Nat.add_assoc, hd]; exact h

theorem natMaxLe_peel_rhs0_r {l c y : Nat} (h : l ≤ c + y) : l ≤ y + c := by
  rw [Nat.add_comm]; exact h

theorem natMaxLe_peel_rhs0_zero_l {l c y : Nat} (hc : c = 0) (h : l ≤ y) : l ≤ c + y := by
  rw [hc, Nat.zero_add]; exact h

theorem natMaxLe_peel_rhs0_zero_r {l c y : Nat} (hc : c = 0) (h : l ≤ y) : l ≤ y + c := by
  rw [hc, Nat.add_zero]; exact h

theorem natMaxLe_add_le_add_comm {a b c d : Nat} (h1 : a ≤ d) (h2 : b ≤ c) :
    a + b ≤ c + d := by
  rw [Nat.add_comm c d]; exact Nat.add_le_add h1 h2

theorem natMaxLe_kL_add_pair {kL l1 l2 r1 r2 : Nat} (h1 : kL + l1 ≤ r1) (h2 : l2 ≤ r2) :
    kL + (l1 + l2) ≤ r1 + r2 := by
  rw [← Nat.add_assoc]; exact Nat.add_le_add h1 h2

theorem natMaxLe_kL_add_pair_swap {kL l1 l2 r1 r2 : Nat} (h1 : kL + l1 ≤ r2) (h2 : l2 ≤ r1) :
    kL + (l1 + l2) ≤ r1 + r2 := by
  rw [← Nat.add_assoc, Nat.add_comm r1 r2]; exact Nat.add_le_add h1 h2

theorem natMaxLe_kR_add_pair {l1 l2 kR r1 r2 : Nat} (h1 : l1 ≤ kR + r1) (h2 : l2 ≤ r2) :
    l1 + l2 ≤ kR + (r1 + r2) := by
  rw [← Nat.add_assoc]; exact Nat.add_le_add h1 h2

theorem natMaxLe_kR_add_pair_swap {l1 l2 kR r1 r2 : Nat} (h1 : l1 ≤ kR + r2) (h2 : l2 ≤ r1) :
    l1 + l2 ≤ kR + (r1 + r2) := by
  rw [Nat.add_comm r1 r2, ← Nat.add_assoc]; exact Nat.add_le_add h1 h2

theorem natMaxLe_const_lhs_kL {kL cL d r : Nat} (hd : kL + cL = d) (h : d ≤ r) :
    kL + cL ≤ r := by
  rw [hd]; exact h

theorem natMaxLe_const_rhs_kR {l kR cR d : Nat} (hd : kR + cR = d) (h : l ≤ d) :
    l ≤ kR + cR := by
  rw [hd]; exact h

theorem natMaxLe_const_rhs_le {cL cR : Nat} (h : Nat.ble cL cR = true) (b : Nat) :
    cL ≤ cR + b :=
  Nat.le_trans (Nat.le_of_ble_eq_true h) (Nat.le_add_right cR b)

theorem natMaxLe_trans_rhs_k {l k a b : Nat} (h1 : l ≤ k + a) (h2 : a ≤ b) :
    l ≤ k + b :=
  Nat.le_trans h1 (Nat.add_le_add_left h2 k)

theorem natMaxLe_trans_lhs_k {k a b r : Nat} (h1 : a ≤ b) (h2 : k + b ≤ r) :
    k + a ≤ r :=
  Nat.le_trans (Nat.add_le_add_left h1 k) h2

theorem natMaxLe_eq_rhs {l a b : Nat} (heq : a = b) (h : l ≤ b) : l ≤ a :=
  heq ▸ h

theorem natMaxLe_eq_lhs {a b r : Nat} (heq : a = b) (h : b ≤ r) : a ≤ r :=
  heq ▸ h

theorem natMaxLe_eq_rhs_k {l k a b : Nat} (heq : a = b) (h : l ≤ k + b) : l ≤ k + a :=
  heq ▸ h

theorem natMaxLe_eq_lhs_k {k a b r : Nat} (heq : a = b) (h : k + b ≤ r) : k + a ≤ r :=
  heq ▸ h

theorem natMaxLe_of_lt_hyp {a b : Nat} (h : a < b) : a ≤ b :=
  Nat.le_of_lt h

end AtomSep.Solvers

end

public meta section

namespace AtomSep.Solvers

open Lean Meta Elab Tactic

/-! ## 2. Structural Recognizers & Safe Step Unfolding -/

/-- Match `max a b` or `Nat.max a b` on `Nat`. Returns `(a, b, isNatMax)`. -/
private def matchNatMax? (e : Expr) : Option (Expr × Expr × Bool) :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``Max.max 4 then
    let args := e.getAppArgs
    if args[0]!.cleanupAnnotations.isConstOf ``Nat then
      some (args[2]!, args[3]!, false)
    else none
  else if e.isAppOfArity ``Nat.max 2 then
    some (e.appFn!.appArg!, e.appArg!, true)
  else none

/-- Match `a + b` or `Nat.add a b` on `Nat`. -/
private def matchNatAdd? (e : Expr) : Option (Expr × Expr) :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``HAdd.hAdd 6 then
    let args := e.getAppArgs
    if args[0]!.cleanupAnnotations.isConstOf ``Nat &&
        args[1]!.cleanupAnnotations.isConstOf ``Nat then
      some (args[4]!, args[5]!)
    else none
  else if e.isAppOfArity ``Nat.add 2 then
    some (e.appFn!.appArg!, e.appArg!)
  else none

/-- Evaluate a small closed `Nat` arithmetic literal expression without kernel reduction. -/
private partial def evalSmallNat? (e : Expr) (fuel : Nat := 16) : Option Nat :=
  if fuel == 0 then none
  else
    let e := e.cleanupAnnotations
    match e with
    | .lit (.natVal n) => some n
    | .const ``Nat.zero _ => some 0
    | _ =>
      if e.isAppOfArity ``OfNat.ofNat 3 then
        if e.getAppArgs[0]!.cleanupAnnotations.isConstOf ``Nat then
          match e.getAppArgs[1]!.cleanupAnnotations with
          | .lit (.natVal n) => some n
          | _ => none
        else none
      else if e.isAppOfArity ``Nat.succ 1 then
        (· + 1) <$> evalSmallNat? e.appArg! (fuel - 1)
      else if let some (a, b) := matchNatAdd? e then
        match evalSmallNat? a (fuel - 1), evalSmallNat? b (fuel - 1) with
        | some na, some nb => some (na + nb)
        | _, _ => none
      else if e.isAppOfArity ``HMul.hMul 6 then
        let args := e.getAppArgs
        if args[0]!.cleanupAnnotations.isConstOf ``Nat then
          match evalSmallNat? args[4]! (fuel - 1), evalSmallNat? args[5]! (fuel - 1) with
          | some na, some nb => some (na * nb)
          | _, _ => none
        else none
      else if e.isAppOfArity ``Nat.mul 2 then
        match evalSmallNat? e.appFn!.appArg! (fuel - 1), evalSmallNat? e.appArg! (fuel - 1) with
        | some na, some nb => some (na * nb)
        | _, _ => none
      else if e.isAppOfArity ``HSub.hSub 6 then
        let args := e.getAppArgs
        if args[0]!.cleanupAnnotations.isConstOf ``Nat then
          match evalSmallNat? args[4]! (fuel - 1), evalSmallNat? args[5]! (fuel - 1) with
          | some na, some nb => some (na - nb)
          | _, _ => none
        else none
      else if e.isAppOfArity ``Nat.sub 2 then
        match evalSmallNat? e.appFn!.appArg! (fuel - 1), evalSmallNat? e.appArg! (fuel - 1) with
        | some na, some nb => some (na - nb)
        | _, _ => none
      else if let some (a, b, _) := matchNatMax? e then
        match evalSmallNat? a (fuel - 1), evalSmallNat? b (fuel - 1) with
        | some na, some nb => some (Nat.max na nb)
        | _, _ => none
      else none

/-- Constants that must NEVER be unfolded by `stepUnfoldNat?`. -/
private def isProtectedNatHead (nm : Name) : Bool :=
  nm == ``Max.max || nm == ``Nat.max ||
  nm == ``Min.min || nm == ``Nat.min ||
  nm == ``HAdd.hAdd || nm == ``Nat.add ||
  nm == ``HSub.hSub || nm == ``Nat.sub ||
  nm == ``HMul.hMul || nm == ``Nat.mul ||
  nm == ``HDiv.hDiv || nm == ``Nat.div ||
  nm == ``HMod.hMod || nm == ``Nat.mod ||
  nm == ``HPow.hPow || nm == ``Nat.pow ||
  nm == ``Nat.succ || nm == ``Nat.zero ||
  nm == ``OfNat.ofNat || nm == ``List.length ||
  nm == ``BitVec.toNat || nm == ``Fin.val ||
  nm == ``ite || nm == ``dite || nm == ``cond

/-- Perform ONE safe head-unfolding step on a `Nat`-valued expression (unfolding `let`s,
    `abbrev`s, structure projections like `CallSig.stackNeed` / `GenericCallSpec.sig`,
    `@[simp]` declarations, `Nat`-valued `*Stack*` formulas, and — when `unfoldOpaqueDefs` is
    `true` — transparent non-`Init`/`Std` user definitions) without ever unfolding `max` or `+`. -/
private partial def stepUnfoldNat? (e : Expr) (extraUnfold : Array Name)
    (unfoldOpaqueDefs : Bool := true) (simpThms? : Option SimpTheorems := none) :
    MetaM (Option Expr) := do
  let e := (← instantiateMVars e).cleanupAnnotations
  if (evalSmallNat? e).isSome then return none
  if (matchNatMax? e).isSome || (matchNatAdd? e).isSome then return none
  match e with
  | .fvar fid =>
    if let some ldecl := (← getLCtx).find? fid then
      if let some v := ldecl.value? then
        return some (← instantiateMVars v).cleanupAnnotations
    return none
  | .proj structName idx inner =>
    let innerR ← withTransparency .reducible (whnf inner)
    let eR := Expr.proj structName idx innerR
    let eW ← withTransparency .reducible (whnf eR)
    if eW != e && eW != eR then
      return some eW.cleanupAnnotations
    if let some innerU ← stepUnfoldNat? innerR extraUnfold unfoldOpaqueDefs simpThms? then
      let eNext := Expr.proj structName idx innerU
      let eW2 ← withTransparency .reducible (whnf eNext)
      return some eW2.cleanupAnnotations
    return none
  | _ =>
    if let some fnNm := e.getAppFn.constName? then
      if isProtectedNatHead fnNm then return none
      -- Check reducible unfolding first (handles `abbrev`, projections, `CallSpec.fn*`, etc.).
      let eRed ← withTransparency .reducible (whnf e)
      if eRed != e then
        return some eRed.cleanupAnnotations
      -- Unfold structure projection functions (like `CallSig.stackNeed`, `GenericCallSpec.sig`,
      -- `CallCfg.maxCalleeStack`), explicitly requested `extraUnfold` defs, `@[simp]` decls,
      -- `Nat`-valued `*Stack*` formulas, and (when `unfoldOpaqueDefs`) general user defs.
      let env ← getEnv
      let isProjFn := env.isProjectionFn fnNm
      let isStackNat ←
        if isProjFn || unfoldOpaqueDefs || extraUnfold.contains fnNm then
          Pure.pure false
        else
          let s := fnNm.toString
          if (s.splitOn "Stack").length > 1 || (s.splitOn "stack").length > 1 then
            try
              let eTy ← inferType e
              Pure.pure ((← whnfR eTy).isConstOf ``Nat)
            catch _ =>
              Pure.pure false
          else
            Pure.pure false
      let isSimpDecl := match simpThms? with
        | some st => st.isDeclToUnfold fnNm || st.isLemma (.decl fnNm)
        | none => false
      let allowUnfold :=
        isProjFn ||
        extraUnfold.contains fnNm ||
        isStackNat ||
        isSimpDecl ||
        (unfoldOpaqueDefs &&
          match fnNm.getRoot with
          | `Nat | `Int | `List | `Array | `BitVec | `Fin | `UInt8 | `UInt16 | `UInt32 | `UInt64 | `String => false
          | _ => true)
      if allowUnfold then
        if let some u ← Meta.unfoldDefinition? e then
          let u' ← withTransparency .reducible (whnf u)
          if u' != e then
            return some u'.cleanupAnnotations
        -- If `fnNm` is a projection function applied to an unreduced def (e.g. `mySpec.sig`),
        -- try unfolding the receiver argument once under the same unfolding policy.
        if isProjFn && e.isApp then
          let args := e.getAppArgs
          if 0 < args.size then
            let recvIdx := args.size - 1
            if let some recvU ← stepUnfoldNat? args[recvIdx]! extraUnfold unfoldOpaqueDefs simpThms? then
              let newArgs := args.set! recvIdx recvU
              let eNext := mkAppN e.getAppFn newArgs
              let eW ← withTransparency .reducible (whnf eNext)
              if eW != e then
                return some eW.cleanupAnnotations
    return none

/-- Collected pure `Nat` local hypotheses and unfolding policy for `proveShiftLe?`. -/
private structure LocalNatFacts where
  leFacts : Array (Expr × Expr × Expr) := #[] -- (lhs, rhs, proof : lhs ≤ rhs)
  eqFacts : Array (Expr × Expr × Expr) := #[] -- (lhs, rhs, proof : lhs = rhs)
  unfoldOpaqueDefs : Bool := true
  simpThms? : Option SimpTheorems := none

/-- Extract `Nat` `≤`, `<`, and `=` hypotheses from the local context (skipping non-`Nat`
    and spatial/program hypotheses). -/
private def collectLocalNatFacts : MetaM LocalNatFacts := do
  let mut leFacts : Array (Expr × Expr × Expr) := #[]
  let mut eqFacts : Array (Expr × Expr × Expr) := #[]
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty := (← instantiateMVars decl.type).cleanupAnnotations
    if ty.isAppOfArity ``LE.le 4 then
      let args := ty.getAppArgs
      if args[0]!.cleanupAnnotations.isConstOf ``Nat then
        leFacts := leFacts.push (args[2]!.cleanupAnnotations, args[3]!.cleanupAnnotations, decl.toExpr)
    else if ty.isAppOfArity ``GE.ge 4 then
      let args := ty.getAppArgs
      if args[0]!.cleanupAnnotations.isConstOf ``Nat then
        leFacts := leFacts.push (args[3]!.cleanupAnnotations, args[2]!.cleanupAnnotations, decl.toExpr)
    else if ty.isAppOfArity ``LT.lt 4 then
      let args := ty.getAppArgs
      if args[0]!.cleanupAnnotations.isConstOf ``Nat then
        let prf := mkApp3 (mkConst ``natMaxLe_of_lt_hyp)
          args[2]!.cleanupAnnotations args[3]!.cleanupAnnotations decl.toExpr
        leFacts := leFacts.push (args[2]!.cleanupAnnotations, args[3]!.cleanupAnnotations, prf)
    else if ty.isAppOfArity ``GT.gt 4 then
      let args := ty.getAppArgs
      if args[0]!.cleanupAnnotations.isConstOf ``Nat then
        let prf := mkApp3 (mkConst ``natMaxLe_of_lt_hyp)
          args[3]!.cleanupAnnotations args[2]!.cleanupAnnotations decl.toExpr
        leFacts := leFacts.push (args[3]!.cleanupAnnotations, args[2]!.cleanupAnnotations, prf)
    else if let some (eqTy, lhs, rhs) := ty.eq? then
      if eqTy.cleanupAnnotations.isConstOf ``Nat then
        eqFacts := eqFacts.push (lhs.cleanupAnnotations, rhs.cleanupAnnotations, decl.toExpr)
  return { leFacts, eqFacts }

/-- Check syntactic or reducible definitional equality between two `Nat` expressions. -/
private def natExprEq (a b : Expr) : MetaM Bool := do
  if a == b then return true
  if a.getAppFn != b.getAppFn && !a.isFVar && !b.isFVar then return false
  withTransparency .reducible (isDefEq a b)

/-- Build `Eq.refl (Nat.lit val)` of type `lhs = rhs` when `lhs` and `rhs` are defeq small `Nat`s. -/
private def mkNatEqRefl (e : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) e

/-- Build `Eq.refl Bool.true` for `Nat.ble a b = true`. -/
private def mkBoolTrueRefl : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- Build a proof of `kL + lhs ≤ kR + rhs` (with at least one of `kL`, `kR` equal to `0` at entry).
    Normalizes `(kL, kR)` when both are positive via `natMaxLe_cancel_*`. -/
private partial def proveShiftLe?
    (facts : LocalNatFacts) (extraUnfold : Array Name)
    (kL : Nat) (lhs : Expr) (kR : Nat) (rhs : Expr)
    (depth : Nat := 32) (unfoldFuel : Nat := 10) (hypFuel : Nat := 2) :
    MetaM (Option Expr) := do
  if depth == 0 then return none
  -- 0. Cancel positive constant shifts on both sides so at least one of `kL`, `kR` is 0.
  if kL > 0 && kR > 0 then
    if kL == kR then
      let some h ← proveShiftLe? facts extraUnfold 0 lhs 0 rhs (depth - 1) unfoldFuel hypFuel
        | return none
      return some (mkApp4 (mkConst ``natMaxLe_cancel_eq) (mkNatLit kL) lhs rhs h)
    else if kL < kR then
      let d := kR - kL
      let some h ← proveShiftLe? facts extraUnfold 0 lhs d rhs (depth - 1) unfoldFuel hypFuel
        | return none
      return some (mkAppN (mkConst ``natMaxLe_cancel_le)
        #[mkNatLit kL, mkNatLit kR, mkNatLit d, lhs, rhs, mkNatEqRefl (mkNatLit kR), h])
    else
      let d := kL - kR
      let some h ← proveShiftLe? facts extraUnfold d lhs 0 rhs (depth - 1) unfoldFuel hypFuel
        | return none
      return some (mkAppN (mkConst ``natMaxLe_cancel_gt)
        #[mkNatLit kL, mkNatLit kR, mkNatLit d, lhs, rhs, mkNatEqRefl (mkNatLit kL), h])

  let lhs := lhs.cleanupAnnotations
  let rhs := rhs.cleanupAnnotations

  -- 1. Immediate leaf base cases:
  -- 1a. `lhs == rhs` (when `kL == 0`):
  if kL == 0 then
    if ← natExprEq lhs rhs then
      if kR == 0 then
        return some (mkApp (mkConst ``Nat.le_refl) lhs)
      else
        return some (mkApp2 (mkConst ``Nat.le_add_left) rhs (mkNatLit kR))

  -- 1b. Concrete `Nat` constants on LHS / RHS:
  let cL? := evalSmallNat? lhs
  let cR? := evalSmallNat? rhs
  if let some cL := cL? then
    let totL := kL + cL
    if totL == 0 && kL == 0 then
      if kR == 0 then
        return some (mkApp (mkConst ``Nat.zero_le) rhs)
      else
        return some (mkApp (mkConst ``Nat.zero_le)
          (mkApp2 (mkConst ``Nat.add) (mkNatLit kR) rhs))
    if kL == 0 && kR > 0 && cL ≤ kR then
      return some (mkApp4 (mkConst ``natMaxLe_const_rhs_le)
        lhs (mkNatLit kR) mkBoolTrueRefl rhs)
    if let some cR := cR? then
      let totR := kR + cR
      if totL ≤ totR then
        let lhsFull := if kL == 0 then lhs else mkApp2 (mkConst ``Nat.add) (mkNatLit kL) lhs
        let rhsFull := if kR == 0 then rhs else mkApp2 (mkConst ``Nat.add) (mkNatLit kR) rhs
        return some (mkApp3 (mkConst ``natMaxLe_of_ble) lhsFull rhsFull mkBoolTrueRefl)
      else
        return none

  -- 2. Peel concrete constant addends from LHS (`c + x` or `x + c`):
  if let some (l1, l2) := matchNatAdd? lhs then
    if let some c := evalSmallNat? l1 then
      let d := kL + c
      if kL == 0 then
        if let some h ← proveShiftLe? facts extraUnfold c l2 kR rhs (depth - 1) unfoldFuel hypFuel then
          if c == 0 then
            let rhsFull := if kR == 0 then rhs else mkApp2 (mkConst ``Nat.add) (mkNatLit kR) rhs
            return some (mkApp5 (mkConst ``natMaxLe_peel_lhs0_zero_l)
              l1 l2 rhsFull (mkNatEqRefl (mkNatLit 0)) h)
          else
            return some h
      else
        if let some h ← proveShiftLe? facts extraUnfold d l2 kR rhs (depth - 1) unfoldFuel hypFuel then
          let rhsFull := if kR == 0 then rhs else mkApp2 (mkConst ``Nat.add) (mkNatLit kR) rhs
          return some (mkAppN (mkConst ``natMaxLe_peel_lhs_l)
            #[mkNatLit kL, l1, mkNatLit d, l2, rhsFull, mkNatEqRefl (mkNatLit d), h])
    else if let some c := evalSmallNat? l2 then
      let d := kL + c
      if kL == 0 then
        if let some h ← proveShiftLe? facts extraUnfold c l1 kR rhs (depth - 1) unfoldFuel hypFuel then
          let rhsFull := if kR == 0 then rhs else mkApp2 (mkConst ``Nat.add) (mkNatLit kR) rhs
          if c == 0 then
            return some (mkApp5 (mkConst ``natMaxLe_peel_lhs0_zero_r)
              l2 l1 rhsFull (mkNatEqRefl (mkNatLit 0)) h)
          else
            return some (mkApp4 (mkConst ``natMaxLe_peel_lhs0_r) l2 l1 rhsFull h)
      else
        if let some h ← proveShiftLe? facts extraUnfold d l1 kR rhs (depth - 1) unfoldFuel hypFuel then
          let rhsFull := if kR == 0 then rhs else mkApp2 (mkConst ``Nat.add) (mkNatLit kR) rhs
          return some (mkAppN (mkConst ``natMaxLe_peel_lhs_r)
            #[mkNatLit kL, l2, mkNatLit d, l1, rhsFull, mkNatEqRefl (mkNatLit d), h])

  -- 3. Peel concrete constant addends from RHS (`c + y` or `y + c`):
  if let some (r1, r2) := matchNatAdd? rhs then
    if let some c := evalSmallNat? r1 then
      let d := kR + c
      if kR == 0 then
        if let some h ← proveShiftLe? facts extraUnfold kL lhs c r2 (depth - 1) unfoldFuel hypFuel then
          if c == 0 then
            let lhsFull := if kL == 0 then lhs else mkApp2 (mkConst ``Nat.add) (mkNatLit kL) lhs
            return some (mkApp5 (mkConst ``natMaxLe_peel_rhs0_zero_l)
              lhsFull r1 r2 (mkNatEqRefl (mkNatLit 0)) h)
          else
            return some h
      else
        if let some h ← proveShiftLe? facts extraUnfold kL lhs d r2 (depth - 1) unfoldFuel hypFuel then
          let lhsFull := if kL == 0 then lhs else mkApp2 (mkConst ``Nat.add) (mkNatLit kL) lhs
          return some (mkAppN (mkConst ``natMaxLe_peel_rhs_l)
            #[lhsFull, mkNatLit kR, r1, mkNatLit d, r2, mkNatEqRefl (mkNatLit d), h])
    else if let some c := evalSmallNat? r2 then
      let d := kR + c
      if kR == 0 then
        if let some h ← proveShiftLe? facts extraUnfold kL lhs c r1 (depth - 1) unfoldFuel hypFuel then
          let lhsFull := if kL == 0 then lhs else mkApp2 (mkConst ``Nat.add) (mkNatLit kL) lhs
          if c == 0 then
            return some (mkApp5 (mkConst ``natMaxLe_peel_rhs0_zero_r)
              lhsFull r2 r1 (mkNatEqRefl (mkNatLit 0)) h)
          else
            return some (mkApp4 (mkConst ``natMaxLe_peel_rhs0_r) lhsFull r2 r1 h)
      else
        if let some h ← proveShiftLe? facts extraUnfold kL lhs d r1 (depth - 1) unfoldFuel hypFuel then
          let lhsFull := if kL == 0 then lhs else mkApp2 (mkConst ``Nat.add) (mkNatLit kL) lhs
          return some (mkAppN (mkConst ``natMaxLe_peel_rhs_r)
            #[lhsFull, mkNatLit kR, r2, mkNatLit d, r1, mkNatEqRefl (mkNatLit d), h])

  -- 4. LHS is `max l1 l2` / `Nat.max l1 l2`: split cleanly via `Nat.max_le` (no case split!).
  if let some (l1, l2, isNatMax) := matchNatMax? lhs then
    if let some h1 ← proveShiftLe? facts extraUnfold kL l1 kR rhs (depth - 1) unfoldFuel hypFuel then
      if let some h2 ← proveShiftLe? facts extraUnfold kL l2 kR rhs (depth - 1) unfoldFuel hypFuel then
        let rhsFull := if kR == 0 then rhs else mkApp2 (mkConst ``Nat.add) (mkNatLit kR) rhs
        if kL == 0 then
          let lem := if isNatMax then ``natMaxLe_natMax_elim else ``natMaxLe_max_elim
          return some (mkApp5 (mkConst lem) l1 l2 rhsFull h1 h2)
        else
          let lem := if isNatMax then ``natMaxLe_lhs_k_natMax_elim else ``natMaxLe_lhs_k_max_elim
          return some (mkAppN (mkConst lem) #[mkNatLit kL, l1, l2, rhsFull, h1, h2])

  -- 5. RHS is `max r1 r2` / `Nat.max r1 r2`: try left branch, then right branch (linear in tree!).
  if let some (r1, r2, isNatMax) := matchNatMax? rhs then
    let lhsFull := if kL == 0 then lhs else mkApp2 (mkConst ``Nat.add) (mkNatLit kL) lhs
    if let some h1 ← proveShiftLe? facts extraUnfold kL lhs kR r1 (depth - 1) unfoldFuel hypFuel then
      if kR == 0 then
        let lem := if isNatMax then ``natMaxLe_natMax_left else ``natMaxLe_max_left
        return some (mkApp4 (mkConst lem) lhsFull r1 r2 h1)
      else
        let lem := if isNatMax then ``natMaxLe_rhs_k_natMax_left else ``natMaxLe_rhs_k_max_left
        return some (mkApp5 (mkConst lem) lhsFull (mkNatLit kR) r1 r2 h1)
    if let some h2 ← proveShiftLe? facts extraUnfold kL lhs kR r2 (depth - 1) unfoldFuel hypFuel then
      if kR == 0 then
        let lem := if isNatMax then ``natMaxLe_natMax_right else ``natMaxLe_max_right
        return some (mkApp4 (mkConst lem) lhsFull r1 r2 h2)
      else
        let lem := if isNatMax then ``natMaxLe_rhs_k_natMax_right else ``natMaxLe_rhs_k_max_right
        return some (mkApp5 (mkConst lem) lhsFull (mkNatLit kR) r1 r2 h2)
    return none

  -- 6. Symbolic sum on RHS (`r1 + r2`):
  if let some (r1, r2) := matchNatAdd? rhs then
    let lhsFull := if kL == 0 then lhs else mkApp2 (mkConst ``Nat.add) (mkNatLit kL) lhs
    -- 6a. If LHS is also a symbolic sum `l1 + l2`, try direct and swapped pairing first.
    if let some (l1, l2) := matchNatAdd? lhs then
      if let some h1 ← proveShiftLe? facts extraUnfold kL l1 kR r1 (depth - 1) unfoldFuel hypFuel then
        if let some h2 ← proveShiftLe? facts extraUnfold 0 l2 0 r2 (depth - 1) unfoldFuel hypFuel then
          if kL == 0 && kR == 0 then
            return some (mkAppN (mkConst ``Nat.add_le_add) #[l1, r1, l2, r2, h1, h2])
          else if kL > 0 then
            return some (mkAppN (mkConst ``natMaxLe_kL_add_pair)
              #[mkNatLit kL, l1, l2, r1, r2, h1, h2])
          else
            return some (mkAppN (mkConst ``natMaxLe_kR_add_pair)
              #[l1, l2, mkNatLit kR, r1, r2, h1, h2])
      if let some h1 ← proveShiftLe? facts extraUnfold kL l1 kR r2 (depth - 1) unfoldFuel hypFuel then
        if let some h2 ← proveShiftLe? facts extraUnfold 0 l2 0 r1 (depth - 1) unfoldFuel hypFuel then
          if kL == 0 && kR == 0 then
            return some (mkAppN (mkConst ``natMaxLe_add_le_add_comm) #[l1, l2, r1, r2, h1, h2])
          else if kL > 0 then
            return some (mkAppN (mkConst ``natMaxLe_kL_add_pair_swap)
              #[mkNatLit kL, l1, l2, r1, r2, h1, h2])
          else
            return some (mkAppN (mkConst ``natMaxLe_kR_add_pair_swap)
              #[l1, l2, mkNatLit kR, r1, r2, h1, h2])
    -- 6b. Try dropping `r1` (keep `r2`), then dropping `r2` (keep `r1`).
    if let some h2 ← proveShiftLe? facts extraUnfold kL lhs kR r2 (depth - 1) unfoldFuel hypFuel then
      if kR == 0 then
        return some (mkApp4 (mkConst ``natMaxLe_le_add_left) lhsFull r1 r2 h2)
      else
        return some (mkApp5 (mkConst ``natMaxLe_rhs_k_drop_left) lhsFull (mkNatLit kR) r1 r2 h2)
    if let some h1 ← proveShiftLe? facts extraUnfold kL lhs kR r1 (depth - 1) unfoldFuel hypFuel then
      if kR == 0 then
        return some (mkApp4 (mkConst ``natMaxLe_le_add_right) lhsFull r1 r2 h1)
      else
        return some (mkApp5 (mkConst ``natMaxLe_rhs_k_drop_right) lhsFull (mkNatLit kR) r1 r2 h1)

  -- 7. Safe one-step unfolding of transparent `Nat` definitions (e.g. `*CalleeStack`, `spec.sig.stackNeed`):
  if unfoldFuel > 0 then
    if let some rhs' ← stepUnfoldNat? rhs extraUnfold facts.unfoldOpaqueDefs facts.simpThms? then
      if let some h ← proveShiftLe? facts extraUnfold kL lhs kR rhs' (depth - 1) (unfoldFuel - 1) hypFuel then
        return some h
    if let some lhs' ← stepUnfoldNat? lhs extraUnfold facts.unfoldOpaqueDefs facts.simpThms? then
      if let some h ← proveShiftLe? facts extraUnfold kL lhs' kR rhs (depth - 1) (unfoldFuel - 1) hypFuel then
        return some h

  -- 8. Local hypothesis chaining (1-2 hops, skipping unrelated hyps):
  if hypFuel > 0 then
    let lhsFull := if kL == 0 then lhs else mkApp2 (mkConst ``Nat.add) (mkNatLit kL) lhs
    let rhsFull := if kR == 0 then rhs else mkApp2 (mkConst ``Nat.add) (mkNatLit kR) rhs
    -- 8a. Direct `h : hL ≤ hR` matching `rhs` (or `lhs`):
    for (hL, hR, hPrf) in facts.leFacts do
      if ← natExprEq hR rhs then
        if let some h1 ← proveShiftLe? facts extraUnfold kL lhs kR hL (depth - 1) unfoldFuel (hypFuel - 1) then
          if kR == 0 then
            return some (mkApp5 (mkConst ``Nat.le_trans) lhsFull hL rhs h1 hPrf)
          else
            return some (mkAppN (mkConst ``natMaxLe_trans_rhs_k)
              #[lhsFull, mkNatLit kR, hL, rhs, h1, hPrf])
      if ← natExprEq hL lhs then
        if let some h2 ← proveShiftLe? facts extraUnfold kL hR kR rhs (depth - 1) unfoldFuel (hypFuel - 1) then
          if kL == 0 then
            return some (mkApp5 (mkConst ``Nat.le_trans) lhs hR rhsFull hPrf h2)
          else
            return some (mkAppN (mkConst ``natMaxLe_trans_lhs_k)
              #[mkNatLit kL, lhs, hR, rhsFull, hPrf, h2])
    -- 8b. Local `h : a = b` matching `rhs` or `lhs`:
    for (eL, eR, ePrf) in facts.eqFacts do
      if ← natExprEq eL rhs then
        if let some h ← proveShiftLe? facts extraUnfold kL lhs kR eR (depth - 1) unfoldFuel (hypFuel - 1) then
          if kR == 0 then
            return some (mkApp5 (mkConst ``natMaxLe_eq_rhs) lhsFull rhs eR ePrf h)
          else
            return some (mkAppN (mkConst ``natMaxLe_eq_rhs_k)
              #[lhsFull, mkNatLit kR, rhs, eR, ePrf, h])
      if ← natExprEq eR rhs then
        if let some h ← proveShiftLe? facts extraUnfold kL lhs kR eL (depth - 1) unfoldFuel (hypFuel - 1) then
          let symm ← mkEqSymm ePrf
          if kR == 0 then
            return some (mkApp5 (mkConst ``natMaxLe_eq_rhs) lhsFull rhs eL symm h)
          else
            return some (mkAppN (mkConst ``natMaxLe_eq_rhs_k)
              #[lhsFull, mkNatLit kR, rhs, eL, symm, h])
      if ← natExprEq eL lhs then
        if let some h ← proveShiftLe? facts extraUnfold kL eR kR rhs (depth - 1) unfoldFuel (hypFuel - 1) then
          if kL == 0 then
            return some (mkApp5 (mkConst ``natMaxLe_eq_lhs) lhs eR rhsFull ePrf h)
          else
            return some (mkAppN (mkConst ``natMaxLe_eq_lhs_k)
              #[mkNatLit kL, lhs, eR, rhsFull, ePrf, h])
      if ← natExprEq eR lhs then
        if let some h ← proveShiftLe? facts extraUnfold kL eL kR rhs (depth - 1) unfoldFuel (hypFuel - 1) then
          let symm ← mkEqSymm ePrf
          if kL == 0 then
            return some (mkApp5 (mkConst ``natMaxLe_eq_lhs) lhs eL rhsFull symm h)
          else
            return some (mkAppN (mkConst ``natMaxLe_eq_lhs_k)
              #[mkNatLit kL, lhs, eL, rhsFull, symm, h])

  return none

/-- Try to close a `Nat` inequality goal (`≤`, `<`, `≥`, `>`) algebraically in `O(depth)` without
    splitting `max` trees. Returns `true` iff `g` was closed and assigned.
    When `unfoldOpaqueDefs := false` (used inside `wp_call`), non-reducible non-`@[simp]`
    user definitions outside `extraUnfold` and `Nat`-valued `*Stack*` formulas are left opaque
    so explicit caller side-goal proofs (e.g., `· dsimp only [myCallSpec]; omega`) stay intact. -/
def tryCloseNatMaxLe? (g : MVarId) (extraUnfold : Array Name := #[])
    (unfoldOpaqueDefs : Bool := true) : MetaM Bool := do
  let saved ← saveState
  try
    g.withContext do
      let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
      let parsed? : Option (Expr × Expr × Bool) :=
        if tgt.isAppOfArity ``LE.le 4 then
          let args := tgt.getAppArgs
          if args[0]!.cleanupAnnotations.isConstOf ``Nat then
            some (args[2]!, args[3]!, false)
          else none
        else if tgt.isAppOfArity ``GE.ge 4 then
          let args := tgt.getAppArgs
          if args[0]!.cleanupAnnotations.isConstOf ``Nat then
            some (args[3]!, args[2]!, false)
          else none
        else if tgt.isAppOfArity ``LT.lt 4 then
          let args := tgt.getAppArgs
          if args[0]!.cleanupAnnotations.isConstOf ``Nat then
            some (args[2]!, args[3]!, true)
          else none
        else if tgt.isAppOfArity ``GT.gt 4 then
          let args := tgt.getAppArgs
          if args[0]!.cleanupAnnotations.isConstOf ``Nat then
            some (args[3]!, args[2]!, true)
          else none
        else none
      let some (lhs, rhs, isLt) := parsed? | return false
      let baseFacts ← collectLocalNatFacts
      let simpThms? ← if unfoldOpaqueDefs then Pure.pure none else some <$> Meta.getSimpTheorems
      let facts : LocalNatFacts := {
        baseFacts with
        unfoldOpaqueDefs := unfoldOpaqueDefs
        simpThms? := simpThms?
      }
      let prf? ←
        if isLt then
          match ← proveShiftLe? facts extraUnfold 1 lhs 0 rhs with
          | some h =>
            let h' := mkApp4 (mkConst ``natMaxLe_peel_lhs0_r) (mkNatLit 1) lhs rhs h
            Pure.pure (some (mkApp3 (mkConst ``natMaxLe_of_lt_goal) lhs rhs h'))
          | none => Pure.pure none
        else
          proveShiftLe? facts extraUnfold 0 lhs 0 rhs
      let some prf := prf? | return false
      if ← isDefEq (← inferType prf) tgt then
        g.assign prf
        return true
      restoreState saved
      return false
  catch _ =>
    restoreState saved
    return false

/-- Close a `Nat` `max`-tree inequality (`≤`, `<`, `≥`, `>`) with additive constants in `O(depth)`
    kernel proof size without `omega`'s `O(2^N)` `max` case splits. Optionally accepts
    `nat_max_le [def1, def2]` to force unfolding specific definitions. -/
syntax (name := natMaxLeStx) "nat_max_le" (" [" ident,* "]")? : tactic

elab_rules : tactic
  | `(tactic| nat_max_le $[ [ $ids,* ] ]?) => do
    let g ← getMainGoal
    let extra ← match ids with
      | none => Pure.pure #[]
      | some idArr =>
        let mut names : Array Name := #[]
        for id in idArr.getElems do
          let nm ← resolveGlobalConstNoOverload id
          names := names.push nm
        Pure.pure names
    if ← tryCloseNatMaxLe? g extra then
      replaceMainGoal []
    else
      throwError "nat_max_le: could not prove goal `{← g.getType}` algebraically"

end AtomSep.Solvers

end
