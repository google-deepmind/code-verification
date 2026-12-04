/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import Computational.Proofs.WordRAM.Compile.AutoCompileMiscCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineTblBnd  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroExtDet  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.BitCopy  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble  -- proof-setup: allow-public-import

/-!
# Shared Proof Automation for `Inline*` Modules (`AutoCompileMiscInline`)

Untrusted proof helpers and proof-producing tactics (`std3` axioms only):
* **§1. `SmallP` / `wideSum` reflection & structural automation** (`smallp_auto`, `widesum_auto`):
  memoized recursive DAG decomposition of `List (RAMInstr numRegs)` programs into `SmallP` /
  `wideSum` bounds, replacing per-block `sp_*` lemmas and manual `wideSum_iteCode` /
  `wideSum_closeClamp` scripts across `Inline*`.
* **§2. `DetB` straight-line execution helpers & tactics** (`det_straight_both`, `det_fits`;
  re-exports `blk_r`, `blk_cast` and brings in `blk_get`, `det_ite_omega`, `exec_simp` via
  `AutoCompileMiscCore`): shared block-slicing, single-pass `SafeAll ∧ Post` discharge, and
  automatic `Fits` / `Function.update` elimination.
* **§3. Single-op `InlineTbl` / `GenOK` combinators** (`finPost_cast_base`, `singleTbl_OK`,
  `singleTbl_bnd`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits
  natFieldBits)
open Computational.Proofs.WordRAM.Compile.DescBits (natToBits_length_le_iff)
open _root_.ReductionDsl (Sig Ty Env Ops Expr bits)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  exec_queries execs_queries)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSize (fmax wideBits wideSum wideSum_append
  wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append
  instrFieldsLe_of_smallF wideSum_of_smallP wideBits_const fin_le FinW GenW)
open Computational.Proofs.WordRAM.Compile.AutoCompileMiscCore (blk_cast blk_r proveByOmega?)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroExt (opReq)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length)

/-! ## §1. `SmallP` / `wideSum` Structural Lemmas & Tactics -/

section SmallWideLemmas

/-- Maximum non-register numeric field of a single instruction (`0` if none). -/
@[expose] def maxConstF : RAMInstr numRegs → Nat
  | .const _ v => v
  | .jump t => t
  | .branch _ t => t
  | .macro m _ _ _ _ => m
  | _ => 0

/-- Maximum non-register numeric field across a program. -/
@[expose] def maxConstP : List (RAMInstr numRegs) → Nat
  | [] => 0
  | i :: p => max (maxConstF i) (maxConstP p)

theorem smallF_of_maxConstF {N : Nat} {i : RAMInstr numRegs} (h : maxConstF i ≤ N) :
    SmallF N i := by
  cases i <;> simp only [SmallF, maxConstF] at h ⊢ <;> exact h

theorem smallP_of_maxConstP {N : Nat} {p : List (RAMInstr numRegs)} (h : maxConstP p ≤ N) :
    SmallP N p := by
  induction p with
  | nil => trivial
  | cons i p ih =>
    simp only [maxConstP, Nat.max_le] at h
    exact ⟨smallF_of_maxConstF h.1, ih h.2⟩

theorem smallP_nil {N : Nat} : SmallP N [] := trivial

theorem smallP_cons_mk {N : Nat} {i : RAMInstr numRegs} {p : List (RAMInstr numRegs)}
    (hi : SmallF N i) (hp : SmallP N p) : SmallP N (i :: p) := ⟨hi, hp⟩

theorem smallP_append_mk {N : Nat} {a b : List (RAMInstr numRegs)}
    (ha : SmallP N a) (hb : SmallP N b) : SmallP N (a ++ b) :=
  smallP_append.mpr ⟨ha, hb⟩

theorem smallP_iteCode {N o : Nat} (c : RAMCond numRegs) {e t : List (RAMInstr numRegs)}
    (he : SmallP N e) (ht : SmallP N t)
    (h1 : o + e.length + 2 ≤ N) (h2 : o + (e.length + 2 + t.length) ≤ N) :
    SmallP N (iteCode c e t o) := by
  simp only [iteCode, SmallP, SmallF, smallP_append]
  exact ⟨h1, he, h2, ht⟩

theorem wideSum_nil_zero (N : Nat) : wideSum N ([] : List (RAMInstr numRegs)) = 0 := rfl

theorem wideBits_zero_of_smallF {N : Nat} (hN : 15 ≤ N) {i : RAMInstr numRegs} (hi : SmallF N i) :
    wideBits N i = 0 :=
  CodeSize.wideBits_eq_zero (instrFieldsLe_of_smallF hN hi)

theorem wideSum_append_zero_left {N : Nat} {a b : List (RAMInstr numRegs)} {kb : Nat}
    (ha : wideSum N a = 0) (hb : wideSum N b ≤ kb) : wideSum N (a ++ b) ≤ kb := by
  rw [wideSum_append, ha, Nat.zero_add]; exact hb

theorem wideSum_append_zero_right {N : Nat} {a b : List (RAMInstr numRegs)} {ka : Nat}
    (ha : wideSum N a ≤ ka) (hb : wideSum N b = 0) : wideSum N (a ++ b) ≤ ka := by
  rw [wideSum_append, hb, Nat.add_zero]; exact ha

theorem wideSum_append_zero_both {N : Nat} {a b : List (RAMInstr numRegs)}
    (ha : wideSum N a = 0) (hb : wideSum N b = 0) : wideSum N (a ++ b) = 0 := by
  rw [wideSum_append, ha, hb]

theorem wideSum_append_le {N : Nat} {a b : List (RAMInstr numRegs)} {ka kb : Nat}
    (ha : wideSum N a ≤ ka) (hb : wideSum N b ≤ kb) : wideSum N (a ++ b) ≤ ka + kb := by
  rw [wideSum_append]; exact Nat.add_le_add ha hb

theorem wideSum_cons_zero_head {N : Nat} {i : RAMInstr numRegs} {p : List (RAMInstr numRegs)}
    {kp : Nat} (hi : wideBits N i = 0) (hp : wideSum N p ≤ kp) : wideSum N (i :: p) ≤ kp := by
  rw [wideSum_cons, hi, Nat.zero_add]; exact hp

theorem wideSum_cons_zero_tail {N : Nat} {i : RAMInstr numRegs} {p : List (RAMInstr numRegs)}
    {ki : Nat} (hi : wideBits N i ≤ ki) (hp : wideSum N p = 0) : wideSum N (i :: p) ≤ ki := by
  rw [wideSum_cons, hp, Nat.add_zero]; exact hi

theorem wideSum_cons_zero_both {N : Nat} {i : RAMInstr numRegs} {p : List (RAMInstr numRegs)}
    (hi : wideBits N i = 0) (hp : wideSum N p = 0) : wideSum N (i :: p) = 0 := by
  rw [wideSum_cons, hi, hp]

theorem wideSum_cons_le {N : Nat} {i : RAMInstr numRegs} {p : List (RAMInstr numRegs)}
    {ki kp : Nat} (hi : wideBits N i ≤ ki) (hp : wideSum N p ≤ kp) :
    wideSum N (i :: p) ≤ ki + kp := by
  rw [wideSum_cons]; exact Nat.add_le_add hi hp

theorem wideSum_iteCode_eq {N o : Nat} (hN : 15 ≤ N) {c : RAMCond numRegs}
    {e t : List (RAMInstr numRegs)}
    (h1 : o + e.length + 2 ≤ N) (h2 : o + (e.length + 2 + t.length) ≤ N) :
    wideSum N (iteCode c e t o) = wideSum N e + wideSum N t := by
  have hb0 : wideBits N (RAMInstr.branch c (o + e.length + 2)) = 0 :=
    wideBits_zero_of_smallF hN (by exact h1)
  have hj0 : wideBits N (RAMInstr.jump (o + (e.length + 2 + t.length))) = 0 :=
    wideBits_zero_of_smallF hN (by exact h2)
  rw [iteCode, wideSum_cons, hb0, Nat.zero_add, wideSum_append, wideSum_cons, hj0, Nat.zero_add]

theorem wideSum_iteCode_zero_both {N o : Nat} (hN : 15 ≤ N) (c : RAMCond numRegs)
    {e t : List (RAMInstr numRegs)}
    (he : wideSum N e = 0) (ht : wideSum N t = 0)
    (h1 : o + e.length + 2 ≤ N) (h2 : o + (e.length + 2 + t.length) ≤ N) :
    wideSum N (iteCode c e t o) = 0 := by
  rw [wideSum_iteCode_eq hN h1 h2, he, ht]

theorem wideSum_iteCode_zero_left {N o : Nat} (hN : 15 ≤ N) (c : RAMCond numRegs)
    {e t : List (RAMInstr numRegs)} {kt : Nat}
    (he : wideSum N e = 0) (ht : wideSum N t ≤ kt)
    (h1 : o + e.length + 2 ≤ N) (h2 : o + (e.length + 2 + t.length) ≤ N) :
    wideSum N (iteCode c e t o) ≤ kt := by
  rw [wideSum_iteCode_eq hN h1 h2, he, Nat.zero_add]; exact ht

theorem wideSum_iteCode_zero_right {N o : Nat} (hN : 15 ≤ N) (c : RAMCond numRegs)
    {e t : List (RAMInstr numRegs)} {ke : Nat}
    (he : wideSum N e ≤ ke) (ht : wideSum N t = 0)
    (h1 : o + e.length + 2 ≤ N) (h2 : o + (e.length + 2 + t.length) ≤ N) :
    wideSum N (iteCode c e t o) ≤ ke := by
  rw [wideSum_iteCode_eq hN h1 h2, ht, Nat.add_zero]; exact he

theorem wideSum_iteCode_le {N o : Nat} (hN : 15 ≤ N) (c : RAMCond numRegs)
    {e t : List (RAMInstr numRegs)} {ke kt : Nat}
    (he : wideSum N e ≤ ke) (ht : wideSum N t ≤ kt)
    (h1 : o + e.length + 2 ≤ N) (h2 : o + (e.length + 2 + t.length) ≤ N) :
    wideSum N (iteCode c e t o) ≤ ke + kt := by
  rw [wideSum_iteCode_eq hN h1 h2]; exact Nat.add_le_add he ht

theorem wideBits_const_le_of_lt {N m : Nat} (hN : 15 ≤ N) (d : Fin numRegs) {v : Nat}
    (hv : v < 2 ^ m) : wideBits N (.const d v : RAMInstr numRegs) ≤ 2 * m + 2 := by
  have hd : d.val ≤ N := fin_le hN d
  unfold wideBits
  split
  · exact Nat.zero_le _
  · rename_i h
    simp only [fmax] at h ⊢
    have hmax : max d.val v = v := by omega
    rw [hmax]
    unfold natFieldBits
    have hl := (natToBits_length_le_iff v m).mpr hv
    omega

theorem wideBits_const_le_of_ble {N m : Nat} (hN : 15 ≤ N) (d : Fin numRegs) {v : Nat}
    (hv : Nat.ble (v + 1) (2 ^ m) = true) : wideBits N (.const d v : RAMInstr numRegs) ≤ 2 * m + 2 :=
  wideBits_const_le_of_lt hN d (Nat.le_of_ble_eq_true hv)

theorem wideSum_le_of_eq_zero {N : Nat} {p : List (RAMInstr numRegs)} (K : Nat)
    (h : wideSum N p = 0) : wideSum N p ≤ K := by
  rw [h]; exact Nat.zero_le K

theorem le_of_eq_nat {a b N : Nat} (heq : a = b) (hb : b ≤ N) : a ≤ N :=
  heq ▸ hb

theorem le_of_eq_add_le {e base k M N : Nat} (heq : e = base + k)
    (hM : base + M ≤ N) (hk : k ≤ M) : e ≤ N := by
  rw [heq]; omega

theorem add_zero_le_of_le {x N : Nat} (h : x ≤ N) : x + 0 ≤ N := h

theorem eq_add_of_eq_add_eq {a b base ka kb kc : Nat} (ha : a = base + ka) (hb : b = kb)
    (hc : ka + kb = kc) : a + b = base + kc := by omega

theorem eq_add_of_eq_eq_add {a b base ka kb kc : Nat} (ha : a = ka) (hb : b = base + kb)
    (hc : ka + kb = kc) : a + b = base + kc := by omega

theorem eq_add_const_of_eq {a b ka kb kc : Nat} (ha : a = ka) (hb : b = kb)
    (hc : ka + kb = kc) : a + b = kc := by omega

theorem length_nil_eq (α : Type) : ([] : List α).length = 0 := rfl

theorem length_cons_eq {α : Type} (x : α) {xs : List α} {n m : Nat}
    (h : xs.length = n) (hm : n + 1 = m) : (x :: xs).length = m := by simp [h, hm]

theorem length_append_eq {α : Type} {a b : List α} {na nb nc : Nat}
    (ha : a.length = na) (hb : b.length = nb) (hc : na + nb = nc) :
    (a ++ b).length = nc := by simp [ha, hb, hc]

theorem length_iteCode_eq (c : RAMCond numRegs) {e t : List (RAMInstr numRegs)}
    (o : Nat) {ne nt nc : Nat} (he : e.length = ne) (ht : t.length = nt) (hc : ne + 2 + nt = nc) :
    (iteCode c e t o).length = nc := by
  rw [iteCode_length, he, ht, hc]

theorem pin_sp (N : Nat) (p : List (RAMInstr numRegs)) (h : SmallP N p) : SmallP N p := h
theorem pin_ws_zero (N : Nat) (p : List (RAMInstr numRegs)) (h : wideSum N p = 0) :
    wideSum N p = 0 := h
theorem pin_ws_le (N : Nat) (p : List (RAMInstr numRegs)) (b : Nat) (h : wideSum N p ≤ b) :
    wideSum N p ≤ b := h
theorem pin_len {α : Type} (p : List α) (n : Nat) (h : p.length = n) : p.length = n := h

end SmallWideLemmas

/-! ### Proof-producing `smallp_auto` & `widesum_auto` tactics -/

section SmallWideTactics

open Lean Meta Elab Tactic

/-- Linear upper bounds on `N` extracted from the local context. -/
meta structure BoundCtx where
  nExpr : Expr
  constBound : Nat := 0
  constProof : Option Expr := none
  h15 : Option Expr := none
  /-- Maps symbolic base `Expr` to `(M, proof : base + M ≤ N)`. -/
  baseBounds : Std.HashMap Expr (Nat × Expr) := {}
  /-- User-supplied lemmas (names) for `SmallP` / `wideSum`. -/
  extraLemmas : Array Name := #[]

/-- Mutable memoization state for DAG-shared length, `SmallP`, and `wideSum` proofs. -/
meta structure WalkState where
  lenCache : Std.HashMap Expr (Nat × Expr) := {}
  spCache : Std.HashMap Expr Expr := {}
  /-- Maps `p` to `(Option (boundExpr), proof)` where `none` means `wideSum N p = 0`. -/
  wsCache : Std.HashMap Expr (Option Expr × Expr) := {}
  /-- Cache for concrete `k ≤ N` proofs. -/
  natLeCache : Std.HashMap Nat Expr := {}

meta def evalNatLit? (e : Expr) : MetaM (Option Nat) := do
  let e ← instantiateMVars e
  if let some n := e.rawNatLit? then return some n
  if e.isAppOfArity ``OfNat.ofNat 3 then
    if let some n := e.appFn!.appArg!.rawNatLit? then return some n
  if !e.hasFVar && !e.hasMVar then
    try
      let ty ← inferType e
      if (← isDefEq ty (mkConst ``Nat)) then
        let e' ← whnf e
        if let some n := e'.rawNatLit? then return some n
    catch _ => pure ()
  return none

/-- Prove `k ≤ M` for concrete literals `k ≤ M` using `Nat.le_of_ble_eq_true rfl`. -/
meta def mkNatLitLeProof (k M : Nat) : MetaM Expr := do
  let ke := mkNatLit k
  let Me := mkNatLit M
  let eqProof ← mkEqRefl (mkConst ``true)
  return mkApp3 (mkConst ``Nat.le_of_ble_eq_true) ke Me eqProof

/-- Prove `Nat.ble (v + 1) (2 ^ m) = true` by `rfl` for concrete `v < 2 ^ m`. -/
meta def mkNatLitBlePowProof (_vExpr : Expr) (_m : Nat) : MetaM Expr :=
  mkEqRefl (mkConst ``true)

meta def parseLe? (ty : Expr) : MetaM (Option (Expr × Expr)) := do
  let ty ← whnfR ty
  if ty.isAppOfArity ``LE.le 4 then
    let lhs := ty.appFn!.appArg!
    let rhs := ty.appArg!
    if ← isDefEq ty.appFn!.appFn!.appFn!.appArg! (mkConst ``Nat) then
      return some (lhs, rhs)
  return none

/-- Collect linear upper bounds `c ≤ N` and `x + M ≤ N` from the local context. -/
meta def buildBoundCtx (nExpr : Expr) (extraLemmas : Array Name) : MetaM BoundCtx := do
  let mut ctx : BoundCtx := { nExpr, extraLemmas }
  let lctx ← getLCtx
  let mut varLower : Std.HashMap Expr (Nat × Expr) := {}
  -- Pass 1: direct bounds `c ≤ N`, `x ≤ N`, `x + M ≤ N`, and lower bounds `c ≤ x`.
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    let some (lhs, rhs) ← parseLe? ty | continue
    let fvar := decl.toExpr
    if ← isDefEq rhs nExpr then
      if let some c ← evalNatLit? lhs then
        if c == 15 && ctx.h15.isNone then
          ctx := { ctx with h15 := some fvar }
        if c > ctx.constBound then
          ctx := { ctx with constBound := c, constProof := some fvar }
      else
        let lhs' ← whnfR lhs
        if lhs'.isAppOfArity ``HAdd.hAdd 6 then
          let a := lhs'.appFn!.appArg!
          let b := lhs'.appArg!
          if let some m ← evalNatLit? b then
            let prev := ctx.baseBounds[a]?.map (·.1) |>.getD 0
            if m ≥ prev then
              ctx := { ctx with baseBounds := ctx.baseBounds.insert a (m, fvar) }
          else if let some m ← evalNatLit? a then
            let prev := ctx.baseBounds[b]?.map (·.1) |>.getD 0
            if m ≥ prev then
              let p ← mkAppM ``le_of_eq_nat #[← mkAppM ``Nat.add_comm #[b, a], fvar]
              ctx := { ctx with baseBounds := ctx.baseBounds.insert b (m, p) }
        else
          if !ctx.baseBounds.contains lhs then
            let p ← mkAppM ``add_zero_le_of_le #[fvar]
            ctx := { ctx with baseBounds := ctx.baseBounds.insert lhs (0, p) }
    else
      if let some c ← evalNatLit? lhs then
        let prev := varLower[rhs]?.map (·.1) |>.getD 0
        if c > prev then
          varLower := varLower.insert rhs (c, fvar)
  -- Pass 2: transitivity `c ≤ x` and `x + M ≤ N` → `c + M ≤ N` (specifically `c ≤ N`).
  for (v, (c, hcv)) in varLower.toList do
    if let some (_, hvN) := ctx.baseBounds[v]? then
      if c > ctx.constBound then
        let hvN0 ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.le_add_right #[v, ← pure (mkNatLit 0)], hvN]
        -- Even simpler: if `hvN : v + M ≤ N`, then `v ≤ v + M ≤ N`, so `c ≤ N`.
        let _ := hvN0
        let tyHvN ← inferType hvN
        let some (vPlusM, _) ← parseLe? tyHvN | continue
        let vLeVM ← mkAppM ``Nat.le_add_right #[v, vPlusM.appArg!]
        let hCN ← mkAppM ``Nat.le_trans #[hcv, ← mkAppM ``Nat.le_trans #[vLeVM, hvN]]
        ctx := { ctx with constBound := c, constProof := some hCN }
  -- Derive `h15 : 15 ≤ N` if not directly in context and `constBound ≥ 15`.
  if ctx.h15.isNone then
    if let some cp := ctx.constProof then
      if ctx.constBound ≥ 15 then
        let h15 ←
          if ctx.constBound == 15 then pure cp
          else mkAppM ``Nat.le_trans #[← mkNatLitLeProof 15 ctx.constBound, cp]
        ctx := { ctx with h15 := some h15 }
  return ctx

/-- Check if `p` is an application of a user-defined `List (RAMInstr numRegs)` function
    (not `nil`, `cons`, `append`, `iteCode`). -/
meta def isUnfoldableProg (p : Expr) : MetaM Bool := do
  let fn := p.getAppFn
  let some name := fn.constName? | return false
  if name ∈ [``List.nil, ``List.cons, ``List.append, ``HAppend.hAppend,
             ``iteCode, ``List.replicate] then
    return false
  let some ci := (← getEnv).find? name | return false
  unless ci matches .defnInfo _ do return false
  return true

/-- Recursively compute `(n, proof : p.length = n)` for any program expression `p`,
    memoizing intermediate definitions. -/
meta partial def proveLength (p : Expr) : StateRefT WalkState TermElabM (Nat × Expr) := do
  let p := (← instantiateMVars p).headBeta
  if let some res := (← get).lenCache[p]? then return res
  let res ← do
    if p.isAppOfArity ``List.nil 1 then
      pure (0, mkApp (mkConst ``length_nil_eq) p.appArg!)
    else if p.isAppOfArity ``List.cons 3 then
      let hd := p.appFn!.appArg!
      let rest := p.appArg!
      let (nr, pr) ← proveLength rest
      let m := nr + 1
      let pf ← mkAppM ``length_cons_eq #[hd, pr, ← mkEqRefl (mkNatLit m)]
      pure (m, pf)
    else if p.isAppOfArity ``HAppend.hAppend 6 || p.isAppOfArity ``List.append 3 then
      let a := p.appFn!.appArg!
      let b := p.appArg!
      let (na, pa) ← proveLength a
      let (nb, pb) ← proveLength b
      let nc := na + nb
      let pf ← mkAppM ``length_append_eq #[pa, pb, ← mkEqRefl (mkNatLit nc)]
      pure (nc, pf)
    else if p.isAppOfArity ``iteCode 4 then
      let c := p.appFn!.appFn!.appFn!.appArg!
      let e := p.appFn!.appFn!.appArg!
      let t := p.appFn!.appArg!
      let o := p.appArg!
      let (ne, pe) ← proveLength e
      let (nt, pt) ← proveLength t
      let nc := ne + 2 + nt
      let pf ← mkAppM ``length_iteCode_eq #[c, o, pe, pt, ← mkEqRefl (mkNatLit nc)]
      pure (nc, pf)
    else if p.isLet then
      let p' := p.letBody!.instantiate1 p.letValue!
      let (n, pf') ← proveLength p'
      pure (n, ← mkAppM ``pin_len #[p, mkNatLit n, pf'])
    else if ← isUnfoldableProg p then
      let some p' ← unfoldDefinition? p | throwError "proveLength: cannot unfold {p}"
      let (n, pf') ← proveLength p'
      let pf ← mkAppM ``pin_len #[p, mkNatLit n, pf']
      pure (n, pf)
    else
      let p' ← whnfR p
      if p' != p then
        let (n, pf') ← proveLength p'
        let pf ← mkAppM ``pin_len #[p, mkNatLit n, pf']
        pure (n, pf)
      else throwError "proveLength: unsupported program {p}"
  modify fun s => { s with lenCache := s.lenCache.insert p res }
  return res

/-- Decompose a `Nat` expression `e` into either a concrete numeral `(none, k, proof : e = k)`
    or `(some base, k, proof : e = base + k)`. -/
meta partial def decomposeLinear (e : Expr) :
    StateRefT WalkState TermElabM (Option (Option Expr × Nat × Expr)) := do
  let e ← instantiateMVars e
  if let some k ← evalNatLit? e then
    let ty ← mkEq e (mkNatLit k)
    return some (none, k, ← mkExpectedTypeHint (← mkEqRefl (mkNatLit k)) ty)
  if e.isAppOfArity ``List.length 2 then
    try
      let (n, pf) ← proveLength e.appArg!
      return some (none, n, pf)
    catch _ => return none
  if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``Nat.add 2 then
    let a := e.appFn!.appArg!
    let b := e.appArg!
    let ra ← decomposeLinear a
    let rb ← decomposeLinear b
    match ra, rb with
    | some (none, ka, pa), some (none, kb, pb) =>
      let kc := ka + kb
      let pf ← mkAppM ``eq_add_const_of_eq #[pa, pb, ← mkEqRefl (mkNatLit kc)]
      return some (none, kc, pf)
    | some (some base, ka, pa), some (none, kb, pb) =>
      let kc := ka + kb
      let pf ← mkAppM ``eq_add_of_eq_add_eq #[pa, pb, ← mkEqRefl (mkNatLit kc)]
      return some (some base, kc, pf)
    | some (none, ka, pa), some (some base, kb, pb) =>
      let kc := ka + kb
      let pf ← mkAppM ``eq_add_of_eq_eq_add #[pa, pb, ← mkEqRefl (mkNatLit kc)]
      return some (some base, kc, pf)
    | _, _ => return none
  -- Bare variable (FVar) or arbitrary base expression
  if e.isFVar then
    let pf ← mkEqSymm (← mkAppM ``Nat.add_zero #[e])
    return some (some e, 0, pf)
  return none

/-- Prove `v ≤ ctx.nExpr` rapidly using `ctx` bounds, falling back to `omega`. -/
meta def proveLeN (ctx : BoundCtx) (v : Expr) : StateRefT WalkState TermElabM (Option Expr) := do
  let v ← instantiateMVars v
  if let some (base?, k, heq) ← decomposeLinear v then
    match base? with
    | none =>
      if let some cp := ctx.constProof then
        if k ≤ ctx.constBound then
          let hle ← match (← get).natLeCache[k]? with
            | some h => pure h
            | none =>
              let h ←
                if k == ctx.constBound then pure cp
                else mkAppM ``Nat.le_trans #[← mkNatLitLeProof k ctx.constBound, cp]
              modify fun s => { s with natLeCache := s.natLeCache.insert k h }
              pure h
          if k == 0 then
            let p ← mkAppM ``le_of_eq_nat #[heq, ← mkAppM ``Nat.zero_le #[ctx.nExpr]]
            return some p
          let p ← mkAppM ``le_of_eq_nat #[heq, hle]
          return some p
    | some base =>
      if let some (M, hM) := ctx.baseBounds[base]? then
        if k ≤ M then
          let hk ← mkNatLitLeProof k M
          let p ← mkAppM ``le_of_eq_add_le #[heq, hM, hk]
          return some p
  -- Fallback: omega on `v ≤ N`
  let goalTy ← mkAppM ``LE.le #[v, ctx.nExpr]
  proveByOmega? goalTy

/-- Prove `SmallF ctx.nExpr i` (returns `none` if `i` has a wide constant/target). -/
meta def proveSmallF? (ctx : BoundCtx) (i : Expr) : StateRefT WalkState TermElabM (Option Expr) := do
  let i ← whnfR i
  let fn := i.getAppFn
  let some cname := fn.constName? | return none
  if cname ∈ [``RAMInstr.copy, ``RAMInstr.bin, ``RAMInstr.load, ``RAMInstr.store,
              ``RAMInstr.rand, ``RAMInstr.query, ``RAMInstr.halt] then
    return some (mkConst ``True.intro)
  let args := i.getAppArgs
  if cname == ``RAMInstr.const && args.size == 3 then
    return ← proveLeN ctx args[2]!
  if cname == ``RAMInstr.jump && args.size == 2 then
    return ← proveLeN ctx args[1]!
  if cname == ``RAMInstr.branch && args.size == 3 then
    return ← proveLeN ctx args[2]!
  if cname == ``RAMInstr.macro && args.size == 6 then
    return ← proveLeN ctx args[1]!
  -- Fallback for symbolic `i : RAMInstr numRegs`
  let goalTy ← mkAppM ``SmallF #[ctx.nExpr, i]
  proveByOmega? goalTy

/-- Prove a goal `ty` using `proveLeN` if it's `v ≤ N`, otherwise `omega` / `assumption`. -/
meta def dischargePremise? (ctx : BoundCtx) (ty : Expr) : StateRefT WalkState TermElabM (Option Expr) := do
  let ty ← instantiateMVars ty
  if let some (lhs, rhs) ← parseLe? ty then
    if ← isDefEq rhs ctx.nExpr then
      if let some p ← proveLeN ctx lhs then return some p
  -- Try exact local hypothesis
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    if ← isDefEq decl.type ty then return some decl.toExpr
  if let some h15 := ctx.h15 then
    if ← isDefEq (← inferType h15) ty then return some h15
  proveByOmega? ty

/-- Try applying one of `ctx.extraLemmas` to prove `SmallP N p`. -/
meta def tryExtraSmallP? (ctx : BoundCtx) (p : Expr) : StateRefT WalkState TermElabM (Option Expr) := do
  if ctx.extraLemmas.isEmpty then return none
  let pHead := p.getAppFn.constName?
  let goalTy ← mkAppM ``SmallP #[ctx.nExpr, p]
  for nm in ctx.extraLemmas do
    let s ← (Meta.saveState : MetaM _)
    let ws ← get
    try
      let c ← mkConstWithFreshMVarLevels nm
      let (mvars, _, concl) ← forallMetaTelescope (← inferType c)
      let matchHead :=
        if concl.isAppOfArity ``SmallP 2 then
          let cp := concl.appArg!
          cp.isMVar || cp.getAppFn.constName? == pHead
        else false
      if matchHead && (← withTransparency .reducible (isDefEq concl goalTy)) then
        let mut ok := true
        for mv in mvars do
          let mv ← instantiateMVars mv
          if mv.isMVar then
            let mty ← instantiateMVars (← inferType mv)
            if (← isProp mty) then
              match ← dischargePremise? ctx mty with
              | some pf => mv.mvarId!.assign pf
              | none => ok := false; break
        if ok then
          let pf ← instantiateMVars (mkAppN c mvars)
          if !(pf.hasMVar) then return some pf
    catch _ => pure ()
    (s.restore : MetaM _)
    set ws
  return none

/-- Prove `SmallP ctx.nExpr p`, memoizing sub-programs. Returns `none` if any instruction is wide. -/
meta partial def proveSmallP? (ctx : BoundCtx) (p : Expr) :
    StateRefT WalkState TermElabM (Option Expr) := do
  let p := (← instantiateMVars p).headBeta
  if let some pf := (← get).spCache[p]? then return some pf
  let res? ← do
    if let some pf ← tryExtraSmallP? ctx p then
      pure (some pf)
    else if p.isAppOfArity ``List.nil 1 then
      pure (some (mkApp (mkConst ``smallP_nil) ctx.nExpr))
    else if p.isAppOfArity ``List.cons 3 then
      let hd := p.appFn!.appArg!
      let tl := p.appArg!
      let some ph ← proveSmallF? ctx hd | pure none
      let some pt ← proveSmallP? ctx tl | pure none
      pure (some (← mkAppOptM ``smallP_cons_mk #[some ctx.nExpr, some hd, some tl, some ph, some pt]))
    else if p.isAppOfArity ``HAppend.hAppend 6 || p.isAppOfArity ``List.append 3 then
      let a := p.appFn!.appArg!
      let b := p.appArg!
      let some pa ← proveSmallP? ctx a | pure none
      let some pb ← proveSmallP? ctx b | pure none
      pure (some (← mkAppM ``smallP_append_mk #[pa, pb]))
    else if p.isAppOfArity ``iteCode 4 then
      let c := p.appFn!.appFn!.appFn!.appArg!
      let e := p.appFn!.appFn!.appArg!
      let t := p.appFn!.appArg!
      let o := p.appArg!
      let some pe ← proveSmallP? ctx e | pure none
      let some pt ← proveSmallP? ctx t | pure none
      let leLen ← mkAppM ``List.length #[e]
      let ltLen ← mkAppM ``List.length #[t]
      let t1 ← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[o, leLen], mkNatLit 2]
      let t2 ← mkAppM ``HAdd.hAdd #[o, ← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[leLen, mkNatLit 2], ltLen]]
      let some h1 ← proveLeN ctx t1 | pure none
      let some h2 ← proveLeN ctx t2 | pure none
      pure (some (← mkAppM ``smallP_iteCode #[c, pe, pt, h1, h2]))
    else if p.isLet then
      let p' := p.letBody!.instantiate1 p.letValue!
      let some pf' ← proveSmallP? ctx p' | pure none
      pure (some (← mkAppM ``pin_sp #[ctx.nExpr, p, pf']))
    else if ← isUnfoldableProg p then
      let some p' ← unfoldDefinition? p | pure none
      let some pf' ← proveSmallP? ctx p' | pure none
      pure (some (← mkAppM ``pin_sp #[ctx.nExpr, p, pf']))
    else
      -- Check local hypotheses for `SmallP N p`
      let goalTy ← mkAppM ``SmallP #[ctx.nExpr, p]
      let mut found : Option Expr := none
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        if ← isDefEq decl.type goalTy then
          found := some decl.toExpr; break
      pure found
  if let some pf := res? then
    modify fun s => { s with spCache := s.spCache.insert p pf }
  return res?

/-- Bound a single wide instruction `i`, returning `(Option boundExpr, proof)` where
    `none` means `proof : wideBits N i = 0` and `some b` means `proof : wideBits N i ≤ b`. -/
meta def proveWideBits (ctx : BoundCtx) (h15 : Expr) (i : Expr) :
    StateRefT WalkState TermElabM (Option Expr × Expr) := do
  if let some sf ← proveSmallF? ctx i then
    let pf ← mkAppOptM ``wideBits_zero_of_smallF #[some ctx.nExpr, some h15, some i, some sf]
    return (none, pf)
  let i' ← whnfR i
  if i'.isAppOfArity ``RAMInstr.const 3 then
    let d := i'.appFn!.appArg!
    let v := i'.appArg!
    if let some vn ← evalNatLit? v then
      let m := if vn == 0 then 1 else Nat.log2 vn + 1
      let bnd := 2 * m + 2
      let hv ← mkNatLitBlePowProof v m
      let pf ← mkAppOptM ``wideBits_const_le_of_ble #[some ctx.nExpr, some (mkNatLit m), some h15, some d, some v, some hv]
      return (some (mkNatLit bnd), pf)
    else
      let pf ← mkAppM ``wideBits_const #[h15, d, v]
      let bnd ← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[mkNatLit 2, ← mkAppM ``bits #[v]], mkNatLit 2]
      return (some bnd, pf)
  throwError "widesum_auto: cannot bound non-small instruction {i}"

/-- Try applying one of `ctx.extraLemmas` to prove `wideSum N p ≤ b` or `SmallP N p`. -/
meta def tryExtraWideSum? (ctx : BoundCtx) (h15 : Expr) (p : Expr) :
    StateRefT WalkState TermElabM (Option (Option Expr × Expr)) := do
  if ctx.extraLemmas.isEmpty then return none
  let pHead := p.getAppFn.constName?
  let wsTarget ← mkAppM ``wideSum #[ctx.nExpr, p]
  let spTarget ← mkAppM ``SmallP #[ctx.nExpr, p]
  for nm in ctx.extraLemmas do
    let s ← (Meta.saveState : MetaM _)
    let ws ← get
    try
      let c ← mkConstWithFreshMVarLevels nm
      let (mvars, _, concl) ← forallMetaTelescope (← inferType c)
      -- Case 1: `wideSum N p ≤ B`
      if let some (lhs, rhs) ← parseLe? concl then
        let matchHead :=
          if lhs.isAppOfArity ``wideSum 3 then
            let lp := lhs.appArg!
            lp.isMVar || lp.getAppFn.constName? == pHead
          else false
        if matchHead && (← withTransparency .reducible (isDefEq lhs wsTarget)) then
          let mut ok := true
          for mv in mvars do
            let mv ← instantiateMVars mv
            if mv.isMVar then
              let mty ← instantiateMVars (← inferType mv)
              if (← isProp mty) then
                match ← dischargePremise? ctx mty with
                | some pf => mv.mvarId!.assign pf
                | none => ok := false; break
          if ok then
            let pf ← instantiateMVars (mkAppN c mvars)
            let bnd ← instantiateMVars rhs
            if !(pf.hasMVar) && !(bnd.hasMVar) then return some (some bnd, pf)
      -- Case 2: `SmallP N p`
      else if concl.isAppOfArity ``SmallP 2 then
        let cp := concl.appArg!
        if (cp.isMVar || cp.getAppFn.constName? == pHead) &&
           (← withTransparency .reducible (isDefEq concl spTarget)) then
          let mut ok := true
          for mv in mvars do
            let mv ← instantiateMVars mv
            if mv.isMVar then
              let mty ← instantiateMVars (← inferType mv)
              if (← isProp mty) then
                match ← dischargePremise? ctx mty with
                | some pf => mv.mvarId!.assign pf
                | none => ok := false; break
          if ok then
            let spPf ← instantiateMVars (mkAppN c mvars)
            if !(spPf.hasMVar) then
              let pf ← mkAppM ``wideSum_of_smallP #[h15, spPf]
              return some (none, pf)
    catch _ => pure ()
    (s.restore : MetaM _)
    set ws
  return none

/-- Recursively bound `wideSum ctx.nExpr p`, returning `(none, proof : wideSum N p = 0)`
    or `(some b, proof : wideSum N p ≤ b)`. Memoized on `p`. -/
meta partial def proveWideSum (ctx : BoundCtx) (h15 : Expr) (p : Expr) :
    StateRefT WalkState TermElabM (Option Expr × Expr) := do
  let p := (← instantiateMVars p).headBeta
  if let some res := (← get).wsCache[p]? then return res
  let res ← do
    if let some r ← tryExtraWideSum? ctx h15 p then
      pure r
    else if p.isAppOfArity ``List.nil 1 then
      pure (none, mkApp (mkConst ``wideSum_nil_zero) ctx.nExpr)
    else if p.isAppOfArity ``List.cons 3 then
      let hd := p.appFn!.appArg!
      let tl := p.appArg!
      let (bh, ph) ← proveWideBits ctx h15 hd
      let (bt, pt) ← proveWideSum ctx h15 tl
      match bh, bt with
      | none, none => pure (none, ← mkAppM ``wideSum_cons_zero_both #[ph, pt])
      | none, some b => pure (some b, ← mkAppM ``wideSum_cons_zero_head #[ph, pt])
      | some b, none => pure (some b, ← mkAppM ``wideSum_cons_zero_tail #[ph, pt])
      | some ba, some bb =>
        pure (some (← mkAppM ``HAdd.hAdd #[ba, bb]), ← mkAppM ``wideSum_cons_le #[ph, pt])
    else if p.isAppOfArity ``HAppend.hAppend 6 || p.isAppOfArity ``List.append 3 then
      let a := p.appFn!.appArg!
      let b := p.appArg!
      let (ba, pa) ← proveWideSum ctx h15 a
      let (bb, pb) ← proveWideSum ctx h15 b
      match ba, bb with
      | none, none => pure (none, ← mkAppM ``wideSum_append_zero_both #[pa, pb])
      | none, some x => pure (some x, ← mkAppM ``wideSum_append_zero_left #[pa, pb])
      | some x, none => pure (some x, ← mkAppM ``wideSum_append_zero_right #[pa, pb])
      | some x, some y =>
        pure (some (← mkAppM ``HAdd.hAdd #[x, y]), ← mkAppM ``wideSum_append_le #[pa, pb])
    else if p.isAppOfArity ``iteCode 4 then
      let c := p.appFn!.appFn!.appFn!.appArg!
      let e := p.appFn!.appFn!.appArg!
      let t := p.appFn!.appArg!
      let o := p.appArg!
      let (be, pe) ← proveWideSum ctx h15 e
      let (bt, pt) ← proveWideSum ctx h15 t
      let leLen ← mkAppM ``List.length #[e]
      let ltLen ← mkAppM ``List.length #[t]
      let t1 ← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[o, leLen], mkNatLit 2]
      let t2 ← mkAppM ``HAdd.hAdd #[o, ← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[leLen, mkNatLit 2], ltLen]]
      let some h1 ← proveLeN ctx t1 | throwError "widesum_auto: cannot prove ite branch bound {t1}"
      let some h2 ← proveLeN ctx t2 | throwError "widesum_auto: cannot prove ite jump bound {t2}"
      match be, bt with
      | none, none => pure (none, ← mkAppM ``wideSum_iteCode_zero_both #[h15, c, pe, pt, h1, h2])
      | none, some x => pure (some x, ← mkAppM ``wideSum_iteCode_zero_left #[h15, c, pe, pt, h1, h2])
      | some x, none => pure (some x, ← mkAppM ``wideSum_iteCode_zero_right #[h15, c, pe, pt, h1, h2])
      | some x, some y =>
        pure (some (← mkAppM ``HAdd.hAdd #[x, y]),
          ← mkAppM ``wideSum_iteCode_le #[h15, c, pe, pt, h1, h2])
    else if p.isLet then
      let p' := p.letBody!.instantiate1 p.letValue!
      let (b?, pf') ← proveWideSum ctx h15 p'
      match b? with
      | none => pure (none, ← mkAppM ``pin_ws_zero #[ctx.nExpr, p, pf'])
      | some b => pure (some b, ← mkAppM ``pin_ws_le #[ctx.nExpr, p, b, pf'])
    else if ← isUnfoldableProg p then
      let some p' ← unfoldDefinition? p | throwError "widesum_auto: cannot unfold {p}"
      let (b?, pf') ← proveWideSum ctx h15 p'
      match b? with
      | none => pure (none, ← mkAppM ``pin_ws_zero #[ctx.nExpr, p, pf'])
      | some b => pure (some b, ← mkAppM ``pin_ws_le #[ctx.nExpr, p, b, pf'])
    else
      -- Check local hypotheses for `SmallP N p` or `wideSum N p ≤ B`
      let spTy ← mkAppM ``SmallP #[ctx.nExpr, p]
      let wsLhs ← mkAppM ``wideSum #[ctx.nExpr, p]
      let mut found : Option (Option Expr × Expr) := none
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        if ← isDefEq decl.type spTy then
          found := some (none, ← mkAppM ``wideSum_of_smallP #[h15, decl.toExpr]); break
        if let some (lhs, rhs) ← parseLe? decl.type then
          if ← isDefEq lhs wsLhs then
            found := some (some rhs, decl.toExpr); break
      match found with
      | some r => pure r
      | none => throwError "widesum_auto: stuck on program {p}"
  modify fun s => { s with wsCache := s.wsCache.insert p res }
  return res

meta def runSmallPAuto (extras : Array Name) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let ty ← whnfR (← instantiateMVars (← g.getType))
  unless ty.isAppOfArity ``SmallP 2 do
    throwError "smallp_auto: expected `SmallP N p`, got {ty}"
  let nExpr := ty.appFn!.appArg!
  let pExpr := ty.appArg!
  let ctx ← buildBoundCtx nExpr extras
  let (res?, _) ← (proveSmallP? ctx pExpr).run {}
  match res? with
  | some pf => g.assign pf
  | none => throwError "smallp_auto: failed to prove {ty}"

meta def runWideSumAuto (extras : Array Name) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  -- Support `wideSum N p = 0` as well as `wideSum N p ≤ K`
  let tyW ← whnfR ty
  if tyW.isAppOfArity ``Eq 3 then
    let lhs ← whnfR tyW.appFn!.appArg!
    let rhs := tyW.appArg!
    if lhs.isAppOfArity ``wideSum 3 && (← evalNatLit? rhs) == some 0 then
      let nExpr := lhs.appFn!.appArg!
      let pExpr := lhs.appArg!
      let ctx ← buildBoundCtx nExpr extras
      let some h15 := ctx.h15 | throwError "widesum_auto: could not derive `15 ≤ N` from context"
      let ((bnd?, pf), _) ← (proveWideSum ctx h15 pExpr).run {}
      match bnd? with
      | none => g.assign pf; return
      | some b => throwError "widesum_auto: expected `wideSum = 0`, but found wide bound `{b}`"
  let some (lhs, rhs) ← parseLe? ty
    | throwError "widesum_auto: expected `wideSum N p ≤ K` or `wideSum N p = 0`, got {ty}"
  let lhs ← whnfR lhs
  unless lhs.isAppOfArity ``wideSum 3 do
    throwError "widesum_auto: expected `wideSum N p ≤ K`, got {ty}"
  let nExpr := lhs.appFn!.appArg!
  let pExpr := lhs.appArg!
  let ctx ← buildBoundCtx nExpr extras
  let some h15 := ctx.h15 | throwError "widesum_auto: could not derive `15 ≤ N` from context"
  let ((bnd?, pf), _) ← (proveWideSum ctx h15 pExpr).run {}
  match bnd? with
  | none =>
    g.assign (← mkAppM ``wideSum_le_of_eq_zero #[rhs, pf])
  | some b =>
    if ← isDefEq b rhs then
      g.assign pf
    else
      let leTy ← mkAppM ``LE.le #[b, rhs]
      let some hle ← proveByOmega? leTy
        | throwError "widesum_auto: computed bound `{b}` could not be shown ≤ `{rhs}`"
      g.assign (← mkAppM ``Nat.le_trans #[pf, hle])

/-- `smallp_auto` or `smallp_auto [lem1, lem2]`: proves `SmallP N p` by memoized structural
    decomposition and linear field bounds. -/
syntax "smallp_auto" (" [" ident,* "]")? : tactic
elab_rules : tactic
  | `(tactic| smallp_auto) => runSmallPAuto #[]
  | `(tactic| smallp_auto [ $xs,* ]) => do
    let mut extras : Array Name := #[]
    for x in xs.getElems do
      extras := extras.push (← realizeGlobalConstNoOverloadWithInfo x)
    runSmallPAuto extras

/-- `widesum_auto` or `widesum_auto [lem1, lem2]`: proves `wideSum N p ≤ K` by memoized
    structural decomposition, discharging small sub-blocks with `0` and bounding wide constants. -/
syntax "widesum_auto" (" [" ident,* "]")? : tactic
elab_rules : tactic
  | `(tactic| widesum_auto) => runWideSumAuto #[]
  | `(tactic| widesum_auto [ $xs,* ]) => do
    let mut extras : Array Name := #[]
    for x in xs.getElems do
      extras := extras.push (← realizeGlobalConstNoOverloadWithInfo x)
    runWideSumAuto extras

end SmallWideTactics

/-! ## §2. `DetB` Straight-Line Execution Helpers & Tactics -/

section DetHelpers

export Computational.Proofs.WordRAM.Compile.AutoCompileMiscCore (blk_r blk_cast)

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

/-- Single-pass `det_straight`: proves both `SafeAll` and postcondition `Q` under one
    destructuring of `P c` (eliminating duplicate `have hm_*` / `have hne_*` blocks). -/
theorem det_straight_both (code : List (RAMInstr numRegs)) (o : Nat) (hb : BlockAt p o code)
    {P : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (h : ∀ c, P c → SafeAll w code c ∧ Q c (execs code c)) :
    DetB (spec := spec) w M p o code.length P (execs code) Q code.length :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) code o hb).mono'
    (fun c hc => (h c hc).1) (fun c _ hc _ => (h c hc).2) le_rfl

/-- `det_fits`: discharge `Fits w e` or `e < 2 ^ w` conjuncts from `fits_two_pow_le`, `fits_mono`,
    and local hypotheses. -/
macro "det_fits" : tactic => `(tactic| (
  repeat' constructor
  all_goals first
    | assumption
    | (apply fits_two_pow_le; assumption; omega)
    | (apply fits_mono; assumption; omega)
    | omega))

end DetHelpers

/-! ## §3. Single-Op `InlineTbl` & `GenOK` Combinators -/

section TableHelpers

theorem finPost_cast_base {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb dst k : Nat} {tc : Ty S} {c : S.Base} (h : tc = .base c) (v : tc.denote)
    (cc cc' : RAMCfg numRegs) :
    FinPost w enc (.base c) hb dst k (h ▸ v) cc cc' → FinPost w enc tc hb dst k v cc cc' := by
  cases h; exact id

/-- `InlineTbl.OK` for a single-op table `fun o => if h : o = o₀ then some (h ▸ op₀) else none`
    or match-based table supported only on `o₀`. -/
theorem singleTbl_OK {S : Sig} {O : Ops S} {w B : Nat}
    {enc : (b : S.Base) → S.den b → List Bool}
    {tbl : InlineTbl O} {o₀ : O.Op} {op₀ : InlineOp O o₀}
    (hsupp : ∀ o io, tbl o = some io → ∃ h : o = o₀, h ▸ io = op₀)
    (hok : op₀.OK w enc B) : tbl.OK w enc B := by
  intro o io h
  obtain ⟨rfl, rfl⟩ := hsupp o io h
  exact hok

/-- `TblBnd` for a single-op table supported only on `o₀`. -/
theorem singleTbl_bnd {S : Sig} {O : Ops S} {tbl : InlineTbl O} {o₀ : O.Op} {op₀ : InlineOp O o₀}
    {X : (o : O.Op) → (O.dom o).denote → Nat} {R L N : Nat} {W : O.Op → Nat}
    (hsupp : ∀ o io, tbl o = some io → ∃ h : o = o₀, h ▸ io = op₀)
    (hx : ∀ v, op₀.x v ≤ X o₀ v)
    (hreq : ∀ ra, op₀.req ra ≤ ra + R)
    (hlen : ∀ la, op₀.len la ≤ la + L)
    (hgenW : ∀ ga la ra La, GenW N ga la ra La →
      GenW N (op₀.code ga la) (op₀.len la) (op₀.req ra) (W o₀ + La)) :
    TblBnd tbl X R L N W where
  x_le o io h v := by obtain ⟨rfl, rfl⟩ := hsupp o io h; exact hx v
  req_le o io h ra := by obtain ⟨rfl, rfl⟩ := hsupp o io h; exact hreq ra
  len_le o io h la := by obtain ⟨rfl, rfl⟩ := hsupp o io h; exact hlen la
  genW o io h ga la ra La hA := by obtain ⟨rfl, rfl⟩ := hsupp o io h; exact hgenW ga la ra La hA

end TableHelpers

end Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline
