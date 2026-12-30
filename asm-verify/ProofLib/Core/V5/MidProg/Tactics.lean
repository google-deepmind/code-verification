/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
meta import ProofLib.Core.BV.Addr
public import ProofLib.Core.V5.MidProg.Rules
public import ProofLib.Core.V5.CorePureEval
public import ProofLib.Core.V4.Tactics.ErasedStep

/-!
# Compositional Lifted-Call, Stepping, Framing, & Alloca Tactics (`ProofLib.Core.V5.MidProg.Tactics`)

- **Layer / Role**: ISA-agnostic tactic library (`prooflib-core`, `Role::Proof`, ZERO target-ISA
  imports, ZERO TCB edits).
- **Design**:
  - Reuses `CorePureEval` (`evalCorePureOpSafe` / `evalV5PureDefEq`, `whnfDefault`,
    `evalEnvGetPf`, `evalEnvGetListPf`, `unpackListPrefix`, `packListPrefix`, `unpackNatList?`,
    `evalNatLit?`, `extractBvLit?`) with ZERO duplicated pure-op evaluator.
  - Preserves concrete backend entailment heads (`AtomSep.Entails` `⊢`) across all `prog_*`
    tactics via `restoreConcreteEntailsGoal`.
  - Bounds `whnf` / `isDefEq` transparency (`withTransparency .reducible` + head-only
    `whnfDefault`) in `autoFramePre?` so `prog_call!` stays `O(1)` on large dependent multi-block
    specs without heartbeat blowup.
  - Handles BOTH abstract `IpmLogic.ptsToUninit` / `midAllocaRes` AND concrete
    `AtomSep.ptsToUninit` / `allocaRes` in `prog_reclaim` (`prog_alloca_reclaim`) and
    `prog_alloca_split ... into [...]`.
- **Exports**:
  - Stepping & entry: `prog_enter`, `prog_steps`, `prog_steps_block`, `prog_pure`, `prog_pure_n`,
    `prog_term`.
  - Compositional calls: `prog_inline`, `prog_call`, `prog_call!`, `prog_ext_call`,
    `prog_ext_call!`.
  - Memory, alloca & branching: `prog_load`, `prog_load_uninit`, `prog_store`, `prog_reclaim`,
    `prog_alloca_reclaim`, `prog_alloca_split`, `prog_branch`, `prog_branch_true`,
    `prog_branch_false`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Core.V5

open AtomSep AtomSep.IPM
open ProofLib.V4
open ProofLib.V4.Tactics

/-! ## 1. Argument-Substitution Helper, Stepper Lemmas, & Offset-Flat Alloca Layout -/

theorem subst_arg {α : Type} {P : α → Prop} {a b : α} (h : a = b) (hp : P b) : P a :=
  h ▸ hp

theorem wpTerm_condBr_erased_eq {Prop_ : Type} {A : V4Arch Prop_} {envCtx : A.EnvCtx}
    {blkId tTgt fTgt : BlockId} {jump : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    {cVar : VarId} {tVars fVars : List VarId} {env tVals fVals : List Val} {cond : Bool}
    {inst : Decidable (cond = true)} {Pre T F : Prop_}
    (hCond : (envGet env cVar).asBool = cond) (hT : envGetList env tVars = tVals)
    (hF : envGetList env fVars = fVals) (hTNext : jump tTgt tVals = T) (hFNext : jump fTgt fVals = F)
    (hNext : A.logic.Entails Pre (@ite Prop_ (cond = true) inst T F)) :
    A.logic.Entails Pre
      (wpTerm A .erased envCtx blkId jump post tailPost (.condBr cVar tTgt tVars fTgt fVars) env) := by
  have hSub : inst = instDecidableEqBool cond true := Subsingleton.elim _ _
  rw [hSub, ← hTNext, ← hFNext, ← hCond, ← hT, ← hF] at hNext
  exact wpTerm_condBr_erased hNext

theorem wpBlockTerm_enter_erased_eq {Prop_ : Type} {A : V4Arch Prop_} {envCtx : A.EnvCtx}
    {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → Prop_}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {blkId : BlockId} {args revArgs : List Val} {blk : V4Block} {Pre : Prop_}
    (hBlk : fn.blocks[blkId]? = some blk) (hRev : args.reverse = revArgs)
    (hNext : A.logic.Entails Pre
      (wpOps A .erased envCtx cfg ab onExit blk.ops revArgs
        (fun env' => wpTerm A .erased envCtx blkId
          (wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit)
          post tailPost blk.term env'))) :
    A.logic.Entails Pre (wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit blkId args) := by
  letI : IpmLogic Prop_ := A.logic
  refine A.logic.entails_trans ?_ (wpBlockTerm_unfold A .erased envCtx cfg fn ab post tailPost onExit blkId args)
  unfold wpBlockStep; rw [hBlk]; dsimp only
  rw [hRev, A.emitLeak_erased, A.logic.emp_sepConj]; exact hNext

theorem wpFnTerm_enter_erased_eq {Prop_ : Type} {A : V4Arch Prop_} {envCtx : A.EnvCtx}
    {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → Prop_}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {args revArgs : List Val} {blk : V4Block} {Pre : Prop_}
    (hBlk : fn.blocks[fn.entry]? = some blk) (hRev : args.reverse = revArgs)
    (hNext : A.logic.Entails Pre
      (wpOps A .erased envCtx cfg ab onExit blk.ops revArgs
        (fun env' => wpTerm A .erased envCtx fn.entry
          (wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit)
          post tailPost blk.term env'))) :
    A.logic.Entails Pre (wpFnTerm A .erased envCtx cfg fn ab post tailPost onExit args) :=
  wpBlockTerm_enter_erased_eq hBlk hRev hNext

theorem entails_pure_sepConj_left {Prop_ : Type} (L : IpmLogic Prop_) (lhs : Prop_) {φ : Prop}
    (h : φ) : L.Entails lhs (L.sepConj (L.pure φ) lhs) :=
  L.pure_sepConj_intro_left h (L.entails_refl lhs)

theorem entails_bupd_sepConj_frame_step {Prop_ : Type} (L : IpmLogic Prop_)
    (lhs a r1 b f : Prop_)
    (h1 : L.Entails lhs (L.bupd (L.sepConj a r1)))
    (h2 : L.Entails r1 (L.bupd (L.sepConj b f))) :
    L.Entails lhs (L.bupd (L.sepConj (L.sepConj a b) f)) := by
  letI : IpmLogic Prop_ := L
  refine L.entails_trans h1 (L.entails_trans (L.bupd_mono ?_) (L.bupd_idemp _))
  refine L.entails_trans (L.sepConj_mono (L.entails_refl a) h2) ?_
  refine L.entails_trans (bupd_frame_l a (L.sepConj b f)) (L.bupd_mono ?_)
  rw [L.sepConj_assoc]; exact L.entails_refl _

theorem entails_bupd_wrap_left {Prop_ : Type} (L : IpmLogic Prop_) (lhs inner f : Prop_)
    (h : L.Entails lhs (L.sepConj inner f)) :
    L.Entails lhs (L.sepConj (L.bupd inner) f) :=
  L.entails_trans h (L.sepConj_mono (L.bupd_intro inner) (L.entails_refl f))

theorem entails_bupd_wrap_left_bupd {Prop_ : Type} (L : IpmLogic Prop_) (lhs inner f : Prop_)
    (h : L.Entails lhs (L.bupd (L.sepConj inner f))) :
    L.Entails lhs (L.bupd (L.sepConj (L.bupd inner) f)) :=
  L.entails_trans h (L.bupd_mono (L.sepConj_mono (L.bupd_intro inner) (L.entails_refl f)))

theorem entails_bupd_peel_lhs {Prop_ : Type} (L : IpmLogic Prop_) (inner q : Prop_)
    (h : L.Entails inner (L.bupd q)) :
    L.Entails (L.bupd inner) (L.bupd q) :=
  L.entails_trans (L.bupd_mono h) (L.bupd_idemp q)

theorem entails_ptsTo_to_uninit_frame {Prop_ : Type} (L : IpmLogic Prop_)
    (lhs f : Prop_) (a : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (hPull : lhs = L.sepConj (L.ptsTo a .full bs) f) (hLen : bs.length = n) :
    L.Entails lhs (L.bupd (L.sepConj (L.ptsToUninit a n) f)) := by
  subst hLen; rw [hPull]
  exact L.entails_trans (L.sepConj_mono (L.ptsTo_uninit_of_full a bs) (L.entails_refl f))
    (L.bupd_frame_r _ f)

theorem entails_sepExists_intro_frame {Prop_ α : Type} (L : IpmLogic Prop_)
    (lhs f : Prop_) (Φ : α → Prop_) (x : α)
    (h : L.Entails lhs (L.sepConj (Φ x) f)) :
    L.Entails lhs (L.sepConj (L.sepExistsT Φ) f) :=
  L.entails_trans h (L.sepConj_mono (L.sepExistsT_intro Φ x) (L.entails_refl f))

theorem entails_sepExists_intro_frame_bupd {Prop_ α : Type} (L : IpmLogic Prop_)
    (lhs f : Prop_) (Φ : α → Prop_) (x : α)
    (h : L.Entails lhs (L.bupd (L.sepConj (Φ x) f))) :
    L.Entails lhs (L.bupd (L.sepConj (L.sepExistsT Φ) f)) :=
  L.entails_trans h (L.bupd_mono (L.sepConj_mono (L.sepExistsT_intro Φ x) (L.entails_refl f)))

theorem entails_pers_dup_pull {Prop_ : Type} (L : IpmLogic Prop_)
    (lhs p rest : Prop_) [IsPersistent (L := L) p]
    (hPull : lhs = L.sepConj p rest) :
    L.Entails lhs (L.sepConj p lhs) := by
  rw [hPull]
  refine L.entails_trans (L.sepConj_mono (IsPersistent.dup (L := L) p) (L.entails_refl rest)) ?_
  rw [L.sepConj_assoc]; exact L.entails_refl _

theorem entails_bupd_pull_uninit_materialize {Prop_ : Type} (L : IpmLogic Prop_)
    (lhs f rhs : Prop_) (addr : BitVec 64) (len : Nat)
    (hPull : lhs = L.sepConj (L.ptsToUninit addr len) f)
    (hMat : L.Entails (L.sepConj (L.ptsToUninit addr len) f) rhs) :
    L.Entails lhs rhs := by
  rwa [hPull]

theorem entails_uninitBupd_intro {Prop_ : Type} (L : IpmLogic Prop_) (P Q : Prop_)
    (h : L.Entails P Q) : L.Entails P (ProofLib.V4.uninitBupd L Q) :=
  L.entails_trans h (ProofLib.V4.uninitBupd_intro L Q)

theorem bupd_reclaim_match_atom {Prop_ : Type} (L : IpmLogic Prop_)
    (lhs fL rhsBody fR a : Prop_)
    (hL : lhs = L.sepConj a fL) (hR : rhsBody = L.sepConj a fR)
    (hRest : L.Entails fL (L.bupd fR)) :
    L.Entails lhs (L.bupd rhsBody) := by
  rw [hL, hR]
  exact L.entails_trans (L.sepConj_mono (L.entails_refl a) hRest) (bupd_frame_l a fR)

theorem entails_pull_pure_elim {Prop_ : Type} (L : IpmLogic Prop_)
    (lhs rest rhs : Prop_) (φ : Prop)
    (hPull : lhs = L.sepConj (L.pure φ) rest)
    (hCont : φ → L.Entails rest rhs) :
    L.Entails lhs rhs := by
  rw [hPull]; exact L.pure_sepConj_elim_left hCont

theorem bv64_reclaim_add_zero (base : BitVec 64) : base = base + BitVec.ofNat 64 0 := by
  simp

theorem bv64_reclaim_add_combine {a base : BitVec 64} {k1 k2 kSum : Nat} {lit : BitVec 64}
    (hA : a = base + BitVec.ofNat 64 k1) (hLit : lit = BitVec.ofNat 64 k2) (hSum : k1 + k2 = kSum) :
    a + lit = base + BitVec.ofNat 64 kSum := by
  rw [hA, hLit, BitVec.add_assoc, ← BitVec.ofNat_add, hSum]

theorem bv64_reclaim_addr_step {a1 a2 base : BitVec 64} {k1 k2 d : Nat}
    (h1 : a1 = base + BitVec.ofNat 64 k1) (h2 : a2 = base + BitVec.ofNat 64 k2) (hSum : k1 + d = k2) :
    a2 = a1 + BitVec.ofNat 64 d := by
  rw [h1, h2, BitVec.add_assoc, ← BitVec.ofNat_add, hSum]

theorem bupd_reclaim_ptsToUninit_eq {Prop_ : Type} (L : IpmLogic Prop_)
    (lhs : Prop_) (a1 a2 : BitVec 64) (n1 n2 : Nat)
    (hRec : L.Entails lhs (L.bupd (L.ptsToUninit a1 n1)))
    (hA : a1 = a2) (hN : n1 = n2) :
    L.Entails lhs (L.bupd (L.ptsToUninit a2 n2)) := by
  rwa [← hA, ← hN]

theorem list_length_set_eq {α : Type} {xs : List α} {i n : Nat} {x : α} (h : xs.length = n) :
    (xs.set i x).length = n := by
  rw [List.length_set, h]

/-- Offset-accumulating uninitialized layout with flat `base + BitVec.ofNat 64 off` addresses and
    no trailing `emp` on non-empty layouts (works for both abstract `IpmLogic` and concrete
    `AtomSep` backends). -/
@[expose] def allocaLayoutAt {Prop_ : Type} (L : IpmLogic Prop_) (base : BitVec 64) :
    Nat → List Nat → Prop_
  | _, [] => L.emp
  | 0, [n] => L.ptsToUninit base n
  | off, [n] => L.ptsToUninit (base + BitVec.ofNat 64 off) n
  | 0, n :: m :: rest =>
      L.sepConj (L.ptsToUninit base n) (allocaLayoutAt L base n (m :: rest))
  | off, n :: m :: rest =>
      L.sepConj (L.ptsToUninit (base + BitVec.ofNat 64 off) n)
        (allocaLayoutAt L base (off + n) (m :: rest))

theorem ptsToUninit_eq_layoutAt_aux {Prop_ : Type} (L : IpmLogic Prop_) (base : BitVec 64)
    (off : Nat) (ns : List Nat) (hSum : ns.sum ≤ 2 ^ 64) :
    L.ptsToUninit (base + BitVec.ofNat 64 off) ns.sum = allocaLayoutAt L base off ns := by
  induction ns generalizing off with
  | nil => simpa [allocaLayoutAt] using L.ptsToUninit_zero (base + BitVec.ofNat 64 off)
  | cons n rest ih =>
      cases rest with
      | nil => cases off <;> simp [allocaLayoutAt]
      | cons m rest' =>
          simp only [List.sum_cons] at hSum ih ⊢
          have hSplit : L.ptsToUninit (base + BitVec.ofNat 64 off) (n + (m + rest'.sum)) =
              L.sepConj (L.ptsToUninit (base + BitVec.ofNat 64 off) n)
                (L.ptsToUninit ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 n) (m + rest'.sum)) :=
            L.ptsToUninit_add hSum
          have hAddr : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 n = base + BitVec.ofNat 64 (off + n) := by
            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]
          rw [hSplit, hAddr, ih (off + n) (by omega)]
          cases off with | zero => simp [allocaLayoutAt] | succ _ => rfl

theorem ptsToUninit_eq_layoutAt {Prop_ : Type} (L : IpmLogic Prop_) (base : BitVec 64)
    {total : Nat} (ns : List Nat) (hEq : total = ns.sum) (hSum : ns.sum ≤ 2 ^ 64) :
    L.ptsToUninit base total = allocaLayoutAt L base 0 ns := by
  subst hEq
  simpa [bv_add_zero] using ptsToUninit_eq_layoutAt_aux L base 0 ns hSum

/-! ## 2. Concrete-Entailment & Alloca-Container MetaM Infrastructure -/

meta section

open Lean Meta Elab Tactic

def mkEntailsExpr (ops : IpmOps) (lhs rhs : Expr) : Expr :=
  ops.entailsFn?.elim (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs rhs) (mkApp2 · lhs rhs)

def mkSepConjExpr (ops : IpmOps) (p q : Expr) : Expr :=
  ops.sepConjFn?.elim (mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic p q) (mkApp2 · p q)

def mkConcreteEntailsMVar (ops : IpmOps) (lhs rhs : Expr) (tag : Name) : MetaM Expr :=
  mkFreshExprSyntheticOpaqueMVar (mkEntailsExpr ops lhs rhs) tag

/-- Extended `extractIpmEntails?` recognizing `wpProgCall` RHSs and concrete backend entailments
    (`AtomSep.Entails`) when `IpmLogic` is imported privately under Lean 4.35 `module`. -/
def extractProgEntails? (goal : Expr) : MetaM (Option (IpmOps × Expr × Expr)) := do
  let g := (← instantiateMVars goal).consumeMData
  if let some res ← extractIpmEntails? g then return some res
  let args := g.getAppArgs
  if args.size ≥ 2 then
    let (lhs, rhs) := (args[args.size - 2]!, args[args.size - 1]!)
    let (lhsTy, rhsTy) := (← inferType lhs, ← inferType rhs)
    if ← isDefEq lhsTy rhsTy then
      let rhsW ← whnfR rhs
      let archPair? := extractArchFromWp? rhsW <|> (matchApp? rhsW ``wpProgCall 11).map (fun ca => (ca[1]!, ca[0]!))
      let mut logic? : Option Expr := none
      if let some (arch, propTy) := archPair? then
        if ← isDefEq propTy lhsTy then logic? := some (mkApp2 (mkConst ``ProofLib.V4.V4Arch.logic) propTy arch)
      if logic?.isNone then
        if let some ua := matchApp? rhsW ``ProofLib.V4.uninitBupd 3 then
          if ← isDefEq ua[0]! lhsTy then logic? := some ua[1]!
      if logic?.isNone then logic? ← synthInstance? (mkApp (mkConst ``IpmLogic) lhsTy)
      if let some logic := logic? then
        let expected := mkApp4 (mkConst ``IpmLogic.Entails) lhsTy logic lhs rhs
        if ← withoutExporting <| withTransparency .all <| isDefEq g expected then
          return some (← mkIpmOps lhsTy logic, lhs, rhs)
  return none

/-- Strip outer `Expr.mdata` and convert a concrete backend entailment (`AtomSep.Entails P Q`)
    into `IpmLogic.Entails P Q` when `extractIpmEntails?` would otherwise fail. -/
def ensureIpmEntailsGoal : TacticM Unit := do
  if (← getGoals).isEmpty then return
  withMainContext do
    let goal ← getMainGoal
    let target ← instantiateMVars (← goal.getType)
    if (← extractIpmEntails? target).isSome then return
    let targetClean := target.consumeMData
    if (← extractIpmEntails? targetClean).isSome then replaceMainGoal [← goal.change targetClean]; return
    if let some (ops, lhs, rhs) ← extractProgEntails? targetClean then
      replaceMainGoal [← goal.change (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs rhs)]

/-- Quick syntactic check for leaked `IpmLogic.*` constants so `restoreConcreteEntailsGoal`
    skips `denormalizeIpmExpr` on already-concrete expressions. -/
private def exprHasIpmLogicConst (e : Expr) : Bool :=
  (e.find? fun sub =>
    match sub.constName? with
    | some n => n.getPrefix == ``IpmLogic
    | none => false).isSome

/-- Restore concrete backend entailment notation (`AtomSep.Entails` `⊢`) across all remaining
    goals (safe no-op when all goals are closed). -/
def restoreConcreteEntailsGoal : TacticM Unit := do
  setGoals <| ← (← getGoals).mapM fun g => g.withContext do
    let target ← instantiateMVars (← g.getType)
    if let some (ops, lhs, rhs) ← extractProgEntails? target then
      if ops.entailsFn?.isSome then
        let lhs' ← if exprHasIpmLogicConst lhs then denormalizeIpmExpr ops lhs else pure lhs
        let rhsW ← whnfR rhs
        let isWpHead := rhsW.isAppOf ``wpOps || rhsW.isAppOf ``wpTerm ||
          rhsW.isAppOf ``wpBlockTerm || rhsW.isAppOf ``wpFnTerm ||
          rhsW.isAppOf ``wpProgCall || rhsW.isAppOf ``wpProgCallN ||
          rhsW.isAppOf ``ProofLib.V4.uninitBupd
        let rhs' ← if isWpHead || !exprHasIpmLogicConst rhs then pure rhs else denormalizeIpmExpr ops rhs
        let concrete := mkEntailsExpr ops lhs' rhs'
        if concrete != target then return ← try g.change concrete catch _ => pure g
    return g

private def extractProgArch? (archExpr : Expr) :
    MetaM (Option (Expr × Expr × Expr × Expr × Expr × Expr × Option Expr)) := do
  let archW ← whnfR archExpr
  if let some pa := matchApp? archW ``progArch 7 then
    return some (pa[1]!, pa[2]!, pa[3]!, pa[4]!, pa[5]!, pa[6]!, none)
  if let some pa := matchApp? archW ``progArchN 8 then
    return some (pa[1]!, pa[2]!, pa[3]!, pa[4]!, pa[5]!, pa[6]!, some pa[7]!)
  if let some ma := matchApp? archW ``midArch 3 then
    if let some ca := matchApp? ma[2]! ``wpProgCall 7 then
      return some (ca[1]!, ca[2]!, ca[3]!, ca[4]!, ca[5]!, ca[6]!, none)
    if let some ca := matchApp? ma[2]! ``wpProgCallN 8 then
      return some (ca[1]!, ca[2]!, ca[3]!, ca[4]!, ca[5]!, ca[6]!, some ca[7]!)
  return none

private def isAllocaContainerName (n : Name) : Bool :=
  n.getString! ∈ ["midAllocaRes", "midAllocaResAux", "allocaRes", "allocaResAux", "allocasUninit"]

/-- Recursively expand alloca containers (`midAllocaRes`, `allocaRes`, `allocasUninit`, ...)
    inside `sepConj` / `bupd` trees without unfolding `SepProp` or `wp*`. -/
partial def expandAllocaContainersInExpr (ops : IpmOps) (e : Expr) (fuel : Nat := 16) :
    MetaM (Expr × Bool) := do
  if fuel == 0 then return (e, false)
  let eC := e.consumeMData
  if let some fnName := eC.getAppFn.constName? then
    if isAllocaContainerName fnName then
      let e' ← whnfDefault eC
      if e' != eC then
        let eClean ← if ops.entailsFn?.isSome then denormalizeIpmExpr ops e' else pure e'
        return ((← expandAllocaContainersInExpr ops eClean (fuel - 1)).1, true)
  if let some (a, b) := matchSepConj? ops eC then
    let ((a', ca), (b', cb)) := (← expandAllocaContainersInExpr ops a (fuel - 1), ← expandAllocaContainersInExpr ops b (fuel - 1))
    if ca || cb then
      let combined := if !eC.getAppFn.isConstOf ``IpmLogic.sepConj && ops.sepConjFn?.isSome then mkSepConjExpr ops a' b'
        else mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic a' b'
      return (combined, true)
  if let some (uAddr, uLen) := matchPtsToUninit? ops eC then
    let uLenW ← whnfDefault uLen
    if uLenW != uLen then
      let rebuilt := match ops.ptsToUninitFn? with
        | some fn => if !eC.getAppFn.isConstOf ``IpmLogic.ptsToUninit then mkApp2 fn uAddr uLenW
                     else mkApp4 (mkConst ``IpmLogic.ptsToUninit) ops.propTy ops.logic uAddr uLenW
        | none => mkApp4 (mkConst ``IpmLogic.ptsToUninit) ops.propTy ops.logic uAddr uLenW
      return (rebuilt, true)
  if let some body := matchBupd? ops eC then
    let (body', cb) ← expandAllocaContainersInExpr ops body (fuel - 1)
    if cb then
      let wrapped := if !eC.getAppFn.isConstOf ``IpmLogic.bupd && ops.bupdFn?.isSome then mkApp ops.bupdFn?.get! body'
        else mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic body'
      return (wrapped, true)
  return (e, false)

private def isIpmEmp (ops : IpmOps) (e : Expr) : Bool :=
  let fn := e.consumeMData.getAppFn
  fn.isConstOf ``IpmLogic.emp || ops.empHead?.any fn.isConstOf

private def tryCloseGoalWith (mv : MVarId) (tac : Syntax) : TacticM Bool := do
  let gs ← getGoals
  let st ← saveState
  try
    setGoals [mv]; evalTactic tac
    let rem ← getGoals
    if rem.isEmpty then
      setGoals gs; return true
    else
      restoreState st; return false
  catch _ =>
    restoreState st; return false

/-- Evaluate `envGetList env argVars` in O(N) without unfolding `env` via `isDefEq`; falls back to
    prefix normalization only when `env` has non-standard append/reverse wrappers. -/
private def evalEnvGetListNorm (envExpr argVarsExpr : Expr) : MetaM (Expr × Expr) := do
  let (vals0, pf0) ← evalEnvGetListPf envExpr argVarsExpr
  let hasUnreducedEnvGet := (vals0.find? fun sub => sub.isAppOf ``ProofLib.V4.envGet).isSome
  if !hasUnreducedEnvGet then
    return (vals0, pf0)
  let (elems, tail?) ← unpackListPrefix envExpr
  let normEnv := packListPrefix (mkConst ``Val) elems tail?
  if normEnv == envExpr then
    return (vals0, pf0)
  let (vals, pf) ← evalEnvGetListPf normEnv argVarsExpr
  let rawTy ← mkEq (mkApp2 (mkConst ``envGetList) envExpr argVarsExpr) vals
  if ← isDefEq (← inferType pf) rawTy then return (vals, pf)
  return (vals0, pf0)

/-- Call-site variant of `evalEnvGetListNorm` that also recovers `args` from
    `envGetList args.reverse [n-1, ..., 1, 0]` whenever `args.length = n` (including
    unreduced `(xs.map (Val.int .w64)).reverse` with `xs.length = n`). -/
private def evalEnvGetListCallNorm (envExpr argVarsExpr : Expr) : TacticM (Expr × Expr) := do
  let (_, tail?) ← unpackListPrefix envExpr
  if tail?.isNone then
    return ← evalEnvGetListNorm envExpr argVarsExpr
  if let some revA := matchApp? (← whnfR envExpr) ``List.reverse 2 then
    let argsExpr := revA[1]!
    if let some idxs ← unpackNatList? argVarsExpr then
      if idxs == (List.range idxs.length).reverse then
        let lenTy ← mkEq (mkApp2 (mkConst ``List.length [Level.zero]) (mkConst ``Val) argsExpr) (mkNatLit idxs.length)
        let lenMv ← mkFreshExprMVar (some lenTy)
        let closed ← tryCloseGoalWith lenMv.mvarId! (← `(tactic|
          first | assumption | rfl | omega
                | (simp only [List.length_map]; first | assumption | rfl | omega)
                | simp [*]))
        if closed then
          let hLen ← instantiateMVars lenMv
          let pf := mkApp3 (mkConst ``envGetList_reverse_range) argsExpr (mkNatLit idxs.length) hLen
          let rawTy ← mkEq (mkApp2 (mkConst ``envGetList) envExpr argVarsExpr) argsExpr
          if ← isDefEq (← inferType pf) rawTy then
            return (argsExpr, pf)
  evalEnvGetListNorm envExpr argVarsExpr

private def valListTy : Expr := mkApp (mkConst ``List [Level.zero]) (mkConst ``Val)

private def bv64Ty : Expr := mkApp (mkConst ``BitVec) (mkNatLit 64)

private def mkSubstArgPf (a b hEq pfB : Expr) (mkPred : Expr → MetaM Expr) : MetaM Expr := do
  let pred ← withLocalDeclD `vs valListTy fun vs => do mkLambdaFVars #[vs] (← mkPred vs)
  return mkApp6 (mkConst ``subst_arg) valListTy pred a b hEq pfB

private def mkSubstBv64Pf (a b hEq pfB : Expr) (mkPred : Expr → MetaM Expr) : MetaM Expr := do
  let pred ← withLocalDeclD `tgt bv64Ty fun tgt => do mkLambdaFVars #[tgt] (← mkPred tgt)
  return mkApp6 (mkConst ``subst_arg) bv64Ty pred a b hEq pfB

/-- Normalize `(envGet env targetVar).as64`, eagerly unpacking `[v].reverse ++ env` prefixes and
    reducing `(Val.int .w64 fnPtr).as64` directly to `fnPtr`. -/
private def evalEnvGetAs64Norm (envExpr targetVar : Expr) : MetaM (Expr × Expr) := do
  let raw := mkApp (mkConst ``Val.as64) (mkApp2 (mkConst ``envGet) envExpr targetVar)
  let (elems, tail?) ← unpackListPrefix envExpr
  let normEnv := packListPrefix (mkConst ``Val) elems tail?
  let (valExpr0, hGet0) ← evalEnvGetPf normEnv targetVar
  let rawGetTy ← mkEq (mkApp2 (mkConst ``envGet) envExpr targetVar) valExpr0
  let (valExpr, hGet) ←
    if ← isDefEq (← inferType hGet0) rawGetTy then pure (valExpr0, hGet0)
    else evalEnvGetPf envExpr targetVar
  let valW ← whnfR valExpr
  let tgt :=
    match matchApp? valW ``Val.int 2 with
    | some a => if a[0]!.isConstOf ``W.w64 then a[1]! else mkApp (mkConst ``Val.as64) valExpr
    | none => mkApp (mkConst ``Val.as64) valExpr
  let hAs64 ← mkCongrArg (mkConst ``Val.as64) hGet
  let expected ← mkEq raw tgt
  if ← isDefEq (← inferType hAs64) expected then
    return (tgt, hAs64)
  return (raw, ← mkEqRefl raw)

/-! ## 3. Shared `CallSite` Extraction & `prog_inline` Tactic (Rule 1) -/

private structure CallSite where
  isTail : Bool
  archExpr : Expr
  archArgs : Array Expr -- #[A, lm, P, ext, cfg, onExit]
  depth? : Option Expr
  sym : Expr
  cc : Expr
  argVars : Expr
  env : Expr
  argVals : Expr
  rawArgs : Expr
  hArgs : Expr
  extra : Array Expr -- #[ab, rest, k] if !isTail, else #[blkId, jump, post, tailPost]

private def extractCallSite? (rhsW : Expr) (tacName : String) : TacticM (Option CallSite) := do
  let parsed? : Option (Bool × Expr × Array Expr × Option Expr × Expr × Expr × Expr × Expr × Array Expr) ←
    if let some wa := matchApp? rhsW ``wpOps 10 then
      let some (A, lm, P, ext, cfg, onExit, depth?) ← extractProgArch? wa[1]!
        | throwError "{tacName}: `wpOps` architecture must be `progArch` or `progArchN`"
      let some (opHead, rest) ← matchOpCons? wa[7]!
        | throwError "{tacName}: expected non-empty ops list"
      let some ca := matchApp? (← whnfR opHead) ``Op.call 3
        | throwError "{tacName}: head op is not `Op.call`"
      pure (some (false, wa[1]!, #[A, lm, P, ext, cfg, onExit], depth?, ca[0]!, ca[1]!, ca[2]!, wa[8]!, #[wa[5]!, rest, wa[9]!]))
    else if let some ta := matchApp? rhsW ``wpTerm 10 then
      let some (A, lm, P, ext, cfg, onExit, depth?) ← extractProgArch? ta[1]!
        | throwError "{tacName}: `wpTerm` architecture must be `progArch` or `progArchN`"
      let some ca := matchApp? (← whnfR ta[8]!) ``Term.tailCall 3
        | throwError "{tacName}: terminator is not `Term.tailCall`"
      pure (some (true, ta[1]!, #[A, lm, P, ext, cfg, onExit], depth?, ca[0]!, ca[1]!, ca[2]!, ta[9]!, #[ta[4]!, ta[5]!, ta[6]!, ta[7]!]))
    else pure none
  let some (isTail, archExpr, archArgs, depth?, sym, cc, argVars, env, extra) := parsed? | return none
  let (argVals, hArgs) ← evalEnvGetListCallNorm env argVars
  let rawArgs := mkApp2 (mkConst ``envGetList) env argVars
  return some { isTail, archExpr, archArgs, depth?, sym, cc, argVars, env, argVals, rawArgs, hArgs, extra }

private def mkCallContRhs (ops : IpmOps) (s : CallSite) (rets : Expr) : MetaM Expr := do
  if s.isTail then return mkApp s.extra[3]! rets
  let nextEnv ← mkAppM ``HAppend.hAppend #[← mkAppM ``List.reverse #[rets], s.env]
  return mkApp10 (mkConst ``wpOps) ops.propTy s.archExpr s.archArgs[1]! s.archArgs[3]! s.archArgs[4]! s.extra[0]! s.archArgs[5]! s.extra[1]! nextEnv s.extra[2]!

private def resolveMidFn? (P sym : Expr) : MetaM (Option (Expr × Expr × Bool)) := do
  let reduced ← whnfDefault (mkApp2 (mkConst ``MidProg.fns) P sym)
  let some someArgs := matchApp? reduced ``Option.some 2 | return none
  let mf := someArgs[1]!
  let optTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``MidFn)
  let lookupPf := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) optTy reduced
  let allocasExpr ← whnfDefault (mkApp (mkConst ``V4Fn.allocas) (mkApp (mkConst ``MidFn.fn) mf))
  return some (mf, lookupPf, (matchApp? allocasExpr ``List.nil 1).isSome)

private def mkInlineBodyTy (ops : IpmOps) (archExpr lm ext cfg onExit mf pre post tailPost : Expr)
    (noAllocas : Bool) (argVals : Expr) : MetaM Expr := do
  let abTy ← mkArrow (mkConst ``AllocaId) (mkApp (mkConst ``BitVec) (mkNatLit 64))
  withLocalDeclD `ab abTy fun ab => do
    let predTy := mkApp2 (mkConst ``MidFn.abPred) mf ab
    let fnExpr ← whnfR (mkApp (mkConst ``MidFn.fn) mf)
    if noAllocas then
      let wpRhs := mkApp (mkApp10 (mkConst ``wpFnTerm) ops.propTy archExpr lm ext cfg fnExpr ab post tailPost onExit) argVals
      mkForallFVars #[ab] (← mkArrow predTy (mkEntailsExpr ops pre wpRhs))
    else
      let allocaR := mkApp4 (mkConst ``midAllocaRes) ops.propTy ops.logic (mkApp (mkConst ``V4Fn.allocas) fnExpr) ab
      let bupdFn := ops.bupdFn?.getD (mkApp2 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic)
      let wrapPost (p : Expr) : MetaM Expr :=
        withLocalDeclD `rets valListTy fun rets =>
          mkLambdaFVars #[rets] (mkApp bupdFn (mkSepConjExpr ops allocaR (mkApp p rets)))
      let wpRhs := mkApp (mkApp10 (mkConst ``wpFnTerm) ops.propTy archExpr lm ext cfg fnExpr ab
        (← wrapPost post) (← wrapPost tailPost) onExit) argVals
      mkForallFVars #[ab] (← mkArrow predTy (mkEntailsExpr ops (mkSepConjExpr ops pre allocaR) wpRhs))

private def runProgInline : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let some (ops, pre, rhs) ← extractProgEntails? (← instantiateMVars (← goal.getType))
    | throwError "prog_inline: goal must be an entailment `P ⊢ Q`"
  let rhsW ← whnfR rhs
  let nilAlloca := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``AllocaSlot)
  if let some ca := matchApp? rhsW ``wpProgCall 11 then
    let (A, lm, P, ext, cfg, onExit, sym, cc, args, k) :=
      (ca[1]!, ca[2]!, ca[3]!, ca[4]!, ca[5]!, ca[6]!, ca[7]!, ca[8]!, ca[9]!, ca[10]!)
    let some (mf, lookupPf, noAllocas) ← resolveMidFn? P sym
      | throwError "prog_inline: `{P}.fns {sym}` did not reduce to `some mf`"
    let pArch := mkApp7 (mkConst ``progArch) ops.propTy A lm P ext cfg onExit
    let bodyMVar ← mkFreshExprSyntheticOpaqueMVar (← mkInlineBodyTy ops pArch lm ext cfg onExit mf pre k k noAllocas args) `inline
    let pf ← if noAllocas then
      mkAppOptM ``wpProgCall_enter_noAllocas
        #[none, some A, some lm, some P, some ext, some cfg, some onExit, some sym, some cc,
          some mf, some args, some pre, some k, some lookupPf, some (← mkEqRefl cc), some (← mkEqRefl nilAlloca), some bodyMVar]
    else
      mkAppOptM ``wpProgCall_enter
        #[none, some A, some lm, some P, some ext, some cfg, some onExit, some sym, some cc,
          some mf, some args, some pre, some k, some lookupPf, some (← mkEqRefl cc), some bodyMVar]
    goal.assign pf; replaceMainGoal [bodyMVar.mvarId!]; return
  if let some ca := matchApp? rhsW ``wpProgCallN 12 then
    let (A, lm, P, ext, cfg, onExit, dExpr, sym, cc, args, k) :=
      (ca[1]!, ca[2]!, ca[3]!, ca[4]!, ca[5]!, ca[6]!, ca[7]!, ca[8]!, ca[9]!, ca[10]!, ca[11]!)
    let dPred? : Option Expr ← do
      let dW ← whnfR dExpr
      if let some sa := matchApp? dW ``Nat.succ 1 then pure (some sa[0]!)
      else if let some aa := matchApp? dW ``HAdd.hAdd 6 then
        if (← evalNatLit? aa[5]!) == some 1 then pure (some aa[4]!) else pure none
      else if let some n ← evalNatLit? dW then
        if n > 0 then pure (some (mkNatLit (n - 1))) else pure none
      else pure none
    let some dPred := dPred?
      | throwError "prog_inline: `wpProgCallN` depth `{dExpr}` must be a successor `d + 1`"
    let some (mf, lookupPf, noAllocas) ← resolveMidFn? P sym
      | throwError "prog_inline: `{P}.fns {sym}` did not reduce to `some mf`"
    let pArch := mkApp8 (mkConst ``progArchN) ops.propTy A lm P ext cfg onExit dPred
    let bodyMVar ← mkFreshExprSyntheticOpaqueMVar (← mkInlineBodyTy ops pArch lm ext cfg onExit mf pre k k noAllocas args) `inline
    let pf ← if noAllocas then
      mkAppOptM ``wpProgCallN_enter_noAllocas
        #[none, some A, some lm, some P, some ext, some cfg, some onExit, some dPred, some sym, some cc,
          some args, some k, some mf, some pre, some lookupPf, some (← mkEqRefl cc), some (← mkEqRefl nilAlloca), some bodyMVar]
    else
      mkAppOptM ``wpProgCallN_enter
        #[none, some A, some lm, some P, some ext, some cfg, some onExit, some dPred, some sym, some cc,
          some args, some k, some mf, some pre, some lookupPf, some (← mkEqRefl cc), some bodyMVar]
    goal.assign pf; replaceMainGoal [bodyMVar.mvarId!]; return
  let some s ← extractCallSite? rhsW "prog_inline"
    | throwError "prog_inline: unsupported goal head (expected `wpProgCall`, `wpOps (.call :: _)`, or `wpTerm (.tailCall _)`)"
  let (A, lm, P, ext, cfg, onExit) := (s.archArgs[0]!, s.archArgs[1]!, s.archArgs[2]!, s.archArgs[3]!, s.archArgs[4]!, s.archArgs[5]!)
  let some (mf, lookupPf, noAllocas) ← resolveMidFn? P s.sym
    | throwError "prog_inline: `{P}.fns {s.sym}` did not reduce to `some mf`"
  let ccPf ← mkEqRefl s.cc
  let pArch := mkApp7 (mkConst ``progArch) ops.propTy A lm P ext cfg onExit
  let contFn ← if s.isTail then pure s.extra[3]!
    else withLocalDeclD `rets valListTy fun rets => do mkLambdaFVars #[rets] (← mkCallContRhs ops s rets)
  let mkBody := mkInlineBodyTy ops pArch lm ext cfg onExit mf pre contFn contFn noAllocas
  let bodyMVar ← mkFreshExprSyntheticOpaqueMVar (← mkBody s.argVals) `inline
  let hBody ← mkSubstArgPf s.rawArgs s.argVals s.hArgs bodyMVar mkBody
  let headArgs : Array (Option Expr) :=
    if !s.isTail then
      #[none, some A, some lm, some P, some ext, some cfg, some s.extra[0]!, some onExit,
        some s.sym, some s.cc, some mf, some s.argVars, some s.extra[1]!, some s.env, some s.extra[2]!, some pre]
    else
      #[none, some A, some lm, some P, some ext, some cfg, some s.extra[0]!, some onExit,
        some s.extra[1]!, some s.extra[2]!, some s.extra[3]!, some s.sym, some s.cc, some mf, some s.argVars, some s.env, some pre]
  let tailArgs : Array (Option Expr) ←
    if noAllocas then pure #[some lookupPf, some ccPf, some (← mkEqRefl nilAlloca), some hBody]
    else pure #[some lookupPf, some ccPf, some hBody]
  let lem := match s.isTail, noAllocas with
    | false, true  => ``wpProgOps_call_inline_noAllocas
    | false, false => ``wpProgOps_call_inline
    | true,  true  => ``wpProgTerm_tailCall_inline_noAllocas
    | true,  false => ``wpProgTerm_tailCall_inline
  goal.assign (← mkAppOptM lem (headArgs ++ tailArgs)); replaceMainGoal [bodyMVar.mvarId!]

elab "prog_inline" : tactic => runProgInline

/-! ## 4. Bounded-Transparency Auto-Framing & `prog_call` / `prog_ext_call` Tactics -/

/-- Reduce only reducible heads, `let`s, and known spec wrappers (`MidSpec.pre`, `V4CallSpec.pre`,
    `matchGprList`, `mkV4GprSpec`, `v4SpecExact`, `ofCallSpecExact`) via `whnfDefault` — never
    unfolding arbitrary user `SepProp` definitions. -/
private partial def whnfPreHead (ops : IpmOps) (e : Expr) (fuel : Nat := 24) : MetaM Expr := do
  if fuel == 0 then return e
  let e1 ← withTransparency .reducible <| whnf e
  if isIpmEmp ops e1 || (matchSepConj? ops e1).isSome ||
     (matchPure? ops e1).isSome || (matchBupd? ops e1).isSome ||
     (e1.getAppFn.constName?.any fun nm => let s := nm.getString!; s == "sepExists" || s == "sepExistsT") then
    return e1
  match e1.getAppFn with
  | .proj nm _ _ =>
      if nm == ``MidSpec || nm == ``V4CallSpec || nm.getString! == "GenericCallSpec" then
        let e2 ← whnfDefault e1
        if e2 == e1 then return e1 else whnfPreHead ops e2 (fuel - 1)
      else return e1
  | .const ``MidSpec.pre _ | .const ``MidSpec.post _
  | .const ``V4CallSpec.pre _ | .const ``V4CallSpec.post _ =>
      let e2 ← whnfDefault e1
      if e2 == e1 then return e1 else whnfPreHead ops e2 (fuel - 1)
  | .const nm _ =>
      let s := nm.getString!
      if s == "matchGprList" || s == "mkV4GprSpec" || s == "mkV4SretSpec" ||
         s == "mkV4SretFirstSpec" || s == "ofCallSpecSretFirst" ||
         s == "v4SpecExact" || s == "ofCallSpecExact" || s == "ofCallSpecSret" ||
         s == "ofCallSpecExactWithSp" || s == "ofCallSpecSretWithSp" ||
         s == "ofCallSpecSretFirstWithSp" ||
         s == "ofAbiSpecGpr" || s == "pre" || s == "post" || s == "a64" || s == "listGetD" ||
         s == "as64" || s == "fnN" || s.startsWith "fn" && s.length == 3 ||
         s.startsWith "sret" && s.length == 5 || (← isMatcher nm) then
        let e2 ← whnfDefault e1
        if e2 == e1 then return e1 else whnfPreHead ops e2 (fuel - 1)
      else return e1
  | _ => return e1

private def matchSepExists? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e' := e.consumeMData
  if let some a := matchApp? e' ``IpmLogic.sepExistsT 4 then
    return some (a[2]!, a[3]!)
  let fn := e'.getAppFn
  if let some nm := fn.constName? then
    let s := nm.getString!
    if (s == "sepExists" || s == "sepExistsT") && e'.getAppNumArgs ≥ 2 then
      let args := e'.getAppArgs
      return some (args[args.size - 2]!, args[args.size - 1]!)
  return none

private def isPtsToHead (ops : IpmOps) (e : Expr) : Bool :=
  let fn := e.consumeMData.getAppFn
  fn.isConstOf ``IpmLogic.ptsTo ||
    match ops.ptsToHead? with | some h => fn.isConstOf h | none => false

private def isScalarPtsToHead (e : Expr) : Bool :=
  match e.consumeMData.getAppFn.constName? with
  | some n =>
      let s := n.getString!
      s == "ptsToU8" || s == "ptsToU16" || s == "ptsToU32" || s == "ptsToU64" ||
      s == "ptsToU128" || s == "ptsToV128"
  | none => false

/-- Check whether an address expression is headed by a `CallSpec` argument projection
    (`CallSpec.a64` / `AbiVal.as64` / `CallSpec.listGetD`) that needs default-transparency
    reduction to match a caller address in `autoFramePre?`. -/
private def hasCallSpecArgHead (e : Expr) : Bool :=
  match e.consumeMData.getAppFn.constName? with
  | some nm =>
      let s := nm.getString!
      s == "a64" || s == "as64" || s == "listGetD"
  | none => false

/-- Bounded leaf-atom matcher at `.reducible` transparency: skips composite `sepConj` nodes,
    short-circuits exact equality and incompatible head categories, and compares IPM atoms
    (`ptsTo`, `ptsToUninit`, `pure`, scalar `ptsToU*`) component-wise at `.reducible` only
    (allowing default transparency solely on `CallSpec.a64`/`as64`/`listGetD` target addresses). -/
private def matchLeafAtomBounded (ops : IpmOps) (atom target : Expr) : MetaM Bool := do
  let (a, t) := (atom.consumeMData, target.consumeMData)
  if (matchSepConj? ops a).isSome then return false
  if a == t then return true
  if let (some (a1, l1), some (a2, l2)) := (matchPtsToUninit? ops a, matchPtsToUninit? ops t) then
    let addrOk ← if hasCallSpecArgHead a2 then isDefEq a1 a2 else withTransparency .reducible <| isDefEq a1 a2
    return addrOk && (← withTransparency .reducible <| isDefEq l1 l2)
  if (matchPtsToUninit? ops a).isSome || (matchPtsToUninit? ops t).isSome then return false
  if let (some p1, some p2) := (matchPure? ops a, matchPure? ops t) then
    return ← withTransparency .reducible <| isDefEq p1 p2
  if (matchPure? ops a).isSome || (matchPure? ops t).isSome then return false
  let (aPts, tPts) := (isPtsToHead ops a || isScalarPtsToHead a, isPtsToHead ops t || isScalarPtsToHead t)
  if aPts && tPts then
    if let (some (aa, adq, abs, _), some (ta, tdq, tbs, _)) :=
        (← matchPtsTo? ops a, ← matchPtsTo? ops t) then
      let addrOk ← if hasCallSpecArgHead ta then isDefEq aa ta else withTransparency .reducible <| isDefEq aa ta
      if addrOk && (← withTransparency .reducible <| (isDefEq adq tdq <&&> isDefEq abs tbs)) then
        return true
    return ← withTransparency .reducible <| isDefEq a t
  if aPts || tPts then return false
  match a.getAppFn.constName?, t.getAppFn.constName? with
  | some na, some nt =>
      if na != nt && !(← isReducible na) && !(← isReducible nt) then return false
  | _, _ => pure ()
  withTransparency .reducible <| isDefEq a t

private def pullAtomBounded? (ops : IpmOps) (lhs target : Expr) : MetaM (Option (Expr × Expr)) := do
  match ← buildSepPullBy? ops lhs (fun atom => matchLeafAtomBounded ops atom target) with
  | some (_, rest, pf) => return some (rest, pf)
  | none => return none

/-- Recursively pull every conjunct of `pCallee` out of `lhs`, returning `(frame, hPre, pureGoals, needsBupd)`
    where `hPre : L.Entails lhs (L.sepConj pCallee frame)` (or wrapped in `L.bupd` when `needsBupd = true`).
    Handles unfolded `spec.pre`, pure guards `⌜φ⌝`, `|==>` modalities, `∃ₛ` existentials, and
    `ptsTo a .full bs ⊢ |==> ptsToUninit a n` reclamation cleanly. -/
private partial def exposeMatchGprList? (e : Expr) (fuel : Nat := 8) : MetaM (Option (Expr × Expr × Expr)) := do
  if fuel == 0 then return none
  let e1 ← withTransparency .reducible <| whnf e
  let fn := e1.getAppFn
  let args := e1.getAppArgs
  if fn.constName?.any (·.getString! == "matchGprList") && args.size == 3 then
    return some (args[0]!, args[1]!, args[2]!)
  match fn with
  | .proj ``V4CallSpec _ _ | .const ``V4CallSpec.pre _ | .const ``V4CallSpec.post _ =>
      let e2 ← whnfDefault e1
      if e2 == e1 then return none else exposeMatchGprList? e2 (fuel - 1)
  | .const nm _ =>
      let s := nm.getString!
      if s == "mkV4GprSpec" || s == "mkV4SretSpec" || s == "mkV4SretFirstSpec" ||
         s == "v4SpecExact" || s == "ofCallSpecExact" || s == "ofCallSpecSret" ||
         s == "ofCallSpecSretFirst" || s == "ofCallSpecExactWithSp" ||
         s == "ofCallSpecSretWithSp" || s == "ofCallSpecSretFirstWithSp" then
        let e2 ← whnfDefault e1
        if e2 == e1 then return none else exposeMatchGprList? e2 (fuel - 1)
      else return none
  | _ => return none

/-- If `e` exposes `matchGprList n (xs.map (Val.int .w64)) k` and `xs.length = n` holds in the
    local context, return `(k xs, hEq : e = k xs)`. -/
private def reduceMatchGprListMapEq? (e : Expr) : TacticM (Option (Expr × Expr)) := do
  let lemName := `ProofLib.Arm64.V5.matchGprList_map_int64_eq
  if !(← getEnv).contains lemName then return none
  let some (nExpr, vsExpr, kExpr) ← exposeMatchGprList? e | return none
  let some mapA := matchApp? (← whnfR vsExpr) ``List.map 4 | return none
  let valInt64 := mkApp (mkConst ``Val.int) (mkConst ``W.w64)
  if !(← withTransparency .reducible <| isDefEq mapA[2]! valInt64) then return none
  let xsExpr := mapA[3]!
  let bv64Ty := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let lenTy ← mkEq (mkApp2 (mkConst ``List.length [Level.zero]) bv64Ty xsExpr) nExpr
  let lenMv ← mkFreshExprMVar (some lenTy)
  let closed ← tryCloseGoalWith lenMv.mvarId! (← `(tactic| first | assumption | rfl | omega | simp [*]))
  if !closed then return none
  let hLen ← instantiateMVars lenMv
  let hEq ← mkAppOptM lemName #[some nExpr, some xsExpr, some hLen, some kExpr]
  let kXs := Expr.beta kExpr #[xsExpr]
  if ← isDefEq (← inferType hEq) (← mkEq e kXs) then
    return some (kXs, hEq)
  return none

private partial def autoFramePreWithGoals? (ops : IpmOps) (lhs pCallee : Expr) :
    TacticM (Option (Expr × Expr × List MVarId × Bool)) := do
  if let some lhsInner := matchBupd? ops lhs then
    let some (f, hIn, gs, bIn) ← autoFramePreWithGoals? ops lhsInner pCallee | return none
    let sepPf := mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic pCallee f
    let hInB := if bIn then hIn else
      mkAppN (mkConst ``IpmLogic.entails_trans)
        #[ops.propTy, ops.logic, lhsInner, sepPf, mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic sepPf,
          hIn, mkApp3 (mkConst ``IpmLogic.bupd_intro) ops.propTy ops.logic sepPf]
    let hPf := mkAppN (mkConst ``entails_bupd_peel_lhs) #[ops.propTy, ops.logic, lhsInner, sepPf, hInB]
    return some (f, hPf, gs, true)
  if let some (pRed, hEq) ← reduceMatchGprListMapEq? pCallee then
    if let some (f, hIn, gs, bIn) ← autoFramePreWithGoals? ops lhs pRed then
      let hEqSym ← mkEqSymm hEq
      let hMono := mkAppN (mkConst ``IpmLogic.sepConj_mono_left)
        #[ops.propTy, ops.logic, pRed, pCallee, f,
          mkAppN (mkConst ``entails_of_eq) #[ops.propTy, ops.logic, pRed, pCallee, hEqSym]]
      let sepRed := mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic pRed f
      let sepCal := mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic pCallee f
      let hPf := if !bIn then
          mkAppN (mkConst ``IpmLogic.entails_trans) #[ops.propTy, ops.logic, lhs, sepRed, sepCal, hIn, hMono]
        else
          mkAppN (mkConst ``IpmLogic.entails_trans)
            #[ops.propTy, ops.logic, lhs,
              mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic sepRed,
              mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic sepCal,
              hIn,
              mkAppN (mkConst ``IpmLogic.bupd_mono) #[ops.propTy, ops.logic, sepRed, sepCal, hMono]]
      return some (f, hPf, gs, bIn)
  let p ← whnfPreHead ops pCallee
  if isIpmEmp ops p then
    return some (lhs, mkApp3 (mkConst ``entails_emp_sepConj_self) ops.propTy ops.logic lhs, [], false)
  if let some (a, b) := matchSepConj? ops p then
    let some (r1, h1, g1, b1) ← autoFramePreWithGoals? ops lhs a | return none
    let some (f, h2, g2, b2) ← autoFramePreWithGoals? ops r1 b | return none
    if !b1 && !b2 then
      return some (f, mkAppN (mkConst ``entails_sepConj_frame_step)
        #[ops.propTy, ops.logic, lhs, a, r1, b, f, h1, h2], g1 ++ g2, false)
    let liftB (src dst h : Expr) (already : Bool) : Expr :=
      if already then h else
        mkAppN (mkConst ``IpmLogic.entails_trans)
          #[ops.propTy, ops.logic, src, dst, mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic dst,
            h, mkApp3 (mkConst ``IpmLogic.bupd_intro) ops.propTy ops.logic dst]
    let h1b := liftB lhs (mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic a r1) h1 b1
    let h2b := liftB r1 (mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic b f) h2 b2
    let hPf := mkAppN (mkConst ``entails_bupd_sepConj_frame_step)
      #[ops.propTy, ops.logic, lhs, a, r1, b, f, h1b, h2b]
    return some (f, hPf, g1 ++ g2, true)
  if let some φ := matchPure? ops p then
    let φInst ← instantiateMVars φ
    if !φInst.hasExprMVar then
      if let some (f, hPull) ← pullAtomBounded? ops lhs p then
        let pf := mkAppN (mkConst ``entails_of_eq)
          #[ops.propTy, ops.logic, lhs, mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic p f, hPull]
        return some (f, pf, [], false)
    let hPhi ← mkFreshExprMVar (some φ) (userName := `pure_guard)
    -- Defer pure-guard closing when `φ` mentions an unassigned existential metavariable `?x`
    -- from an enclosing `sepExists`: otherwise `assumption` can spuriously unify `?x` with an
    -- unrelated local hypothesis before the spatial `ptsTo` conjunct pins `?x`.
    let closed ← if φInst.hasExprMVar then pure false else
      tryCloseGoalWith hPhi.mvarId! (← `(tactic| first | rfl | trivial | assumption | decide | omega))
    let pf := mkAppN (mkConst ``entails_pure_sepConj_left) #[ops.propTy, ops.logic, lhs, φ, hPhi]
    return some (lhs, pf, if closed then [] else [hPhi.mvarId!], false)
  if let some inner := matchBupd? ops p then
    let some (f, hIn, gs, bIn) ← autoFramePreWithGoals? ops lhs inner | return none
    let lem := if bIn then ``entails_bupd_wrap_left_bupd else ``entails_bupd_wrap_left
    let pf := mkAppN (mkConst lem) #[ops.propTy, ops.logic, lhs, inner, f, hIn]
    return some (f, pf, gs, bIn)
  if let some (α, Φ) ← matchSepExists? p then
    let xMv ← mkFreshExprMVar (some α)
    let instBody := Expr.beta Φ #[xMv]
    let some (f, hIn, gs, bIn) ← autoFramePreWithGoals? ops lhs instBody | return none
    let αSort ← whnf (← inferType α)
    if αSort.isProp then
      let closedX ← tryCloseGoalWith xMv.mvarId! (← `(tactic| first | rfl | trivial | assumption | decide | omega))
      let gs' := if closedX then gs else xMv.mvarId! :: gs
      -- Concrete `SepProp` `sepExists` over `Prop` (`Sort 0`): use `<ns>.sepExists_intro` when available.
      let introName? : Option Name := match p.consumeMData.getAppFn.constName? with
        | some (.str ns "sepExists") => some (.str ns "sepExists_intro")
        | _ => none
      if let some introNm := introName? then
        if (← getEnv).contains introNm then
          let hIntro ← mkAppOptM introNm #[some α, some Φ, some xMv]
          let hMono := mkAppN (mkConst ``IpmLogic.sepConj_mono)
            #[ops.propTy, ops.logic, instBody, p, f, f, hIntro,
              mkApp3 (mkConst ``IpmLogic.entails_refl) ops.propTy ops.logic f]
          let pf := if bIn then
            mkAppN (mkConst ``IpmLogic.entails_trans)
              #[ops.propTy, ops.logic, lhs,
                mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic (mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic instBody f),
                mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic (mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic p f),
                hIn,
                mkAppN (mkConst ``IpmLogic.bupd_mono)
                  #[ops.propTy, ops.logic,
                    mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic instBody f,
                    mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic p f, hMono]]
          else
            mkAppN (mkConst ``IpmLogic.entails_trans)
              #[ops.propTy, ops.logic, lhs,
                mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic instBody f,
                mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic p f, hIn, hMono]
          return some (f, pf, gs', bIn)
      return none
    let lem := if bIn then ``entails_sepExists_intro_frame_bupd else ``entails_sepExists_intro_frame
    let pf := mkAppN (mkConst lem) #[ops.propTy, α, ops.logic, lhs, f, Φ, xMv, hIn]
    return some (f, pf, gs, bIn)
  if let some (f, hPull) ← pullAtomBounded? ops lhs p then
    let persInst? ← try
      -- Direct fast path for `.discarded` read-only `ptsTo` (`.rodata`), independent of backend `IpmLogic` alias
      let directDisc? : Option Expr ← do
        if let some (pAddr, dq, bs, _) ← matchPtsTo? ops p then
          if ← withTransparency .reducible <| isDefEq dq (mkConst ``Dfrac.discarded) then
            let inst := mkApp4 (mkConst ``instIsPersistentPtsToDiscarded) ops.propTy ops.logic pAddr bs
            if ← isDefEq (← inferType inst) (mkApp3 (mkConst ``IsPersistent) ops.propTy ops.logic p) then
              pure (some inst)
            else pure none
          else pure none
        else pure none
      match directDisc? with
      | some inst => pure (some inst)
      | none =>
          let logicW ← whnfDefault ops.logic
          let cur ← IO.getNumHeartbeats
          withTheReader Core.Context (fun ctx =>
            let cap := 5000 * 1000
            let rem := if ctx.maxHeartbeats == 0 then cap else min cap (ctx.maxHeartbeats - (cur - ctx.initHeartbeats))
            { ctx with initHeartbeats := cur, maxHeartbeats := rem }) do
            if let some i ← synthInstance? (mkApp3 (mkConst ``IsPersistent) ops.propTy ops.logic p) then
              pure (some i)
            else
              synthInstance? (mkApp3 (mkConst ``IsPersistent) ops.propTy logicW p)
    catch _ => pure none
    if let some inst := persInst? then
      let pf := mkAppN (mkConst ``entails_pers_dup_pull) #[ops.propTy, ops.logic, lhs, p, f, inst, hPull]
      if ← isDefEq (← inferType pf) (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs
          (mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic p lhs)) then
        return some (lhs, pf, [], false)
    let pf := mkAppN (mkConst ``entails_of_eq)
      #[ops.propTy, ops.logic, lhs, mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic p f, hPull]
    return some (f, pf, [], false)
  if let some (uAddr, uLen) := matchPtsToUninit? ops p then
    for atom in flattenSepConj ops lhs do
      if let some (pAddr, dq, bs, _) ← matchPtsTo? ops atom then
        if ← (withTransparency .reducible <| isDefEq pAddr uAddr) <&&>
             (withTransparency .reducible <| isDefEq dq (mkConst ``Dfrac.full)) then
          let bv8Ty := mkApp (mkConst ``BitVec) (mkNatLit 8)
          let lenTy ← mkEq (mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty bs) uLen
          let hLenMv ← mkFreshExprMVar (some lenTy)
          let ok ← tryCloseGoalWith hLenMv.mvarId! (← `(tactic|
            first | rfl | assumption
                  | (simp only [List.length_cons, List.length_nil, ProofLib.V4.Val.encodeLE_length,
                      ProofLib.V4.MemW.bytes, AsmCore.leBytes16, AsmCore.leBytes32,
                      AsmCore.leBytes64, AsmCore.leBytes128]; try rfl)
                  | decide | omega))
          if let some (f, hPull) ← buildSepPullExact? ops lhs atom then
            let pf := mkAppN (mkConst ``entails_ptsTo_to_uninit_frame)
              #[ops.propTy, ops.logic, lhs, f, uAddr, bs, uLen, hPull, ← instantiateMVars hLenMv]
            return some (f, pf, if ok then [] else [hLenMv.mvarId!], true)
  return none

/-- Recursively pull every conjunct of `pCallee` out of `lhs`, returning `(frame, hPre)` where
    `hPre : L.Entails lhs (L.sepConj pCallee frame)` in `O(N)` time with strictly bounded
    transparency (`withTransparency .reducible` + head-only `whnfDefault`). -/
partial def autoFramePre? (ops : IpmOps) (lhs pCallee : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let p ← whnfPreHead ops pCallee
  if isIpmEmp ops p then
    return some (lhs, mkApp3 (mkConst ``entails_emp_sepConj_self) ops.propTy ops.logic lhs)
  if let some (a, b) := matchSepConj? ops p then
    let some (r1, h1) ← autoFramePre? ops lhs a | return none
    let some (f, h2) ← autoFramePre? ops r1 b | return none
    return some (f, mkAppN (mkConst ``entails_sepConj_frame_step)
      #[ops.propTy, ops.logic, lhs, a, r1, b, f, h1, h2])
  if let some (f, hPull) ← pullAtomBounded? ops lhs p then
    let pf := mkAppN (mkConst ``entails_of_eq)
      #[ops.propTy, ops.logic, lhs, mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic p f, hPull]
    return some (f, pf)
  return none

private def buildCallFrame (ops : IpmOps) (pre pCallee : Expr) (frameOpt? : Option Syntax)
    (autoFrame : Bool) (hTerm : Syntax) (tacName : String) :
    TacticM (Expr × Expr × List MVarId × Bool) := do
  if autoFrame then
    let some (f, hp, pureGs, needsBupd) ← autoFramePreWithGoals? ops pre pCallee
      | throwError "{tacName}: could not automatically pull callee precondition\n  {pCallee}\nfrom LHS\n  {pre}\n(pass explicit `with F` for `{hTerm}` instead)"
    let mut remPureGs : List MVarId := []
    for g in pureGs do
      if !(← g.isAssigned) then
        let closed ← tryCloseGoalWith g (← `(tactic| first | rfl | trivial | assumption | decide | omega))
        if !closed then remPureGs := remPureGs ++ [g]
    return (← denormalizeIpmExpr ops f, hp, remPureGs, needsBupd)
  let f ← match frameOpt? with
    | some fStx => elabTerm fStx (some ops.propTy)
    | none => mkFreshExprMVar (some ops.propTy)
  let preGoal ← mkConcreteEntailsMVar ops pre (mkSepConjExpr ops pCallee f) `pre
  return (f, preGoal, [preGoal.mvarId!], false)

private def resolveCallSpecExpr (hTerm : Syntax) (argValsExpr : Expr) (depth? : Option Expr) (tacName : String) :
    TacticM (Expr × Expr × Expr) := do
  let hSpecRaw ← elabTerm hTerm none
  let hSpecTy ← whnfR (← inferType hSpecRaw)
  let hSpec := if (matchApp? hSpecTy ``MidSpecOk 10).isSome then mkApp hSpecRaw argValsExpr else hSpecRaw
  let some (_, pCallee, wpRhs) ← extractProgEntails? (← instantiateMVars (← inferType hSpec))
    | throwError "{tacName}: `{hTerm}` must prove `P_callee ⊢ wpProgCall ...` or `wpProgCallN ...` or `MidSpecOk ...`"
  let wpRhsW ← whnfR wpRhs
  if depth?.isSome then
    if let some ca := matchApp? wpRhsW ``wpProgCallN 12 then
      return (hSpec, pCallee, ca[11]!)
    throwError "{tacName}: `{hTerm}` RHS must be `wpProgCallN ...` (matching `progArchN`)"
  let some ca := matchApp? wpRhsW ``wpProgCall 11
    | throwError "{tacName}: `{hTerm}` RHS must be `wpProgCall ...`"
  return (hSpec, pCallee, ca[10]!)

/-- Auto-resolve `A.hasCall ext sym cc spec` by walking `*.withCall` chains in `ext`
    (unfolding user wrapper `def`s like `myEnv` without unfolding `withCall` itself).
    Uses O(N) single-pass traversal with fast `Nat`-literal comparison and a single top-level
    defeq check so large (40–200+ entry) external-call environments resolve without `O(N²)` `whnf`. -/
private partial def autoResolveWithCall? (ops : IpmOps) (A ext sym cc : Expr) (fuel : Nat := 256) :
    MetaM (Option (Expr × Expr)) := do
  let symLit? ← evalNatLit? sym
  let ccLit? ← evalNatLit? cc
  let natTy := mkConst ``Nat
  let specTy := mkApp (mkConst ``V4CallSpec) ops.propTy
  let mkEqNat (a b : Expr) := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) natTy a b
  let mkEqSpec (a b : Expr) := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) specTy a b
  let mkHasCall (e sp : Expr) := mkApp6 (mkConst ``V4Arch.hasCall) ops.propTy A e sym cc sp
  let matchNatOrDefEq (e target : Expr) (targetLit? : Option Nat) : MetaM Bool := do
    if let some tl := targetLit? then
      if let some el ← evalNatLit? e then
        return el == tl
    withTransparency .default <| isDefEq e target
  let rec go (curExt : Expr) (f : Nat) : MetaM (Option (Expr × Expr)) := do
    if f == 0 then return none
    let extW ← whnfR curExt
    let fn := extW.getAppFn
    let args := extW.getAppArgs
    if let some nm := fn.constName? then
      if nm.getString! == "withCall" && args.size == 4 then
        let (baseEnv, sym', cc', spec') := (args[0]!, args[1]!, args[2]!, args[3]!)
        let mkBranchProps (sp : Expr) : Expr × Expr :=
          let pLeft := mkApp2 (mkConst ``And) (mkEqNat sym sym')
            (mkApp2 (mkConst ``And) (mkEqNat cc cc') (mkEqSpec sp spec'))
          let pRight := mkHasCall baseEnv sp
          (pLeft, pRight)
        if ← (matchNatOrDefEq sym' sym symLit?) <&&> (matchNatOrDefEq cc' cc ccLit?) then
          let (pLeft, pRight) := mkBranchProps spec'
          let hSym := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) natTy sym
          let hCc := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) natTy cc
          let hSp := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) specTy spec'
          let hAnd2 := mkApp4 (mkConst ``And.intro) (mkEqNat cc cc') (mkEqSpec spec' spec') hCc hSp
          let hAnd := mkApp4 (mkConst ``And.intro) (mkEqNat sym sym')
            (mkApp2 (mkConst ``And) (mkEqNat cc cc') (mkEqSpec spec' spec')) hSym hAnd2
          let pf := mkApp3 (mkConst ``Or.inl) pLeft pRight hAnd
          return some (pf, spec')
        if let some (prevPf, prevSpec) ← go baseEnv (f - 1) then
          let (pLeft, pRight) := mkBranchProps prevSpec
          let pf := mkApp3 (mkConst ``Or.inr) pLeft pRight prevPf
          return some (pf, prevSpec)
        return none
      if nm.getString! == "withCallInd" && args.size == 4 then
        return ← go args[0]! (f - 1)
      if let some extUnf ← unfoldDefinition? extW then
        if extUnf != extW then
          return ← go extUnf (f - 1)
    return none
  let some (pf, sp) ← go ext fuel | return none
  let expected := mkHasCall ext sp
  if ← isDefEq (← inferType pf) expected then
    return some (pf, sp)
  return none

private def resolveExtSpec (ops : IpmOps) (A ext sym cc : Expr) (hTerm? : Option Syntax) (tacName : String) :
    TacticM (Expr × Expr) := do
  match hTerm? with
  | none =>
      if let some hit ← autoResolveWithCall? ops A ext sym cc then
        return hit
      throwError "{tacName}: could not auto-resolve external callee `(sym={sym}, cc={cc})` from `withCall` chain in `{ext}`; pass `hExt` explicitly"
  | some hTerm =>
      let hExt ← elabTerm hTerm none
      let specMVar ← mkFreshExprMVar (some (mkApp (mkConst ``V4CallSpec) ops.propTy))
      let hExtTy ← inferType hExt
      let extExpected ← mkAppOptM ``V4Arch.hasCall #[some ops.propTy, some A, some ext, some sym, some cc, some specMVar]
      unless ← isDefEq hExtTy extExpected do
        throwError "{tacName}: `{hTerm}` has type\n  {hExtTy}\nexpected\n  {extExpected}"
      return (hExt, ← instantiateMVars specMVar)

/-- Auto-resolve `A.hasCallInd ext tgt cc spec` by walking `*.withCallInd` chains in `ext`
    (peeling `*.withCall` / `*.withCallFam` layers and unfolding user wrapper `def`s). -/
private partial def autoResolveWithCallInd? (ops : IpmOps) (A ext tgt cc : Expr) (fuel : Nat := 64) :
    MetaM (Option (Expr × Expr)) := do
  if fuel == 0 then return none
  let extW ← whnfR ext
  let fn := extW.getAppFn
  let args := extW.getAppArgs
  if let some nm := fn.constName? then
    if nm.getString! == "withCallInd" && args.size == 4 then
      let (baseEnv, tgt', cc', spec') := (args[0]!, args[1]!, args[2]!, args[3]!)
      let mkBranchProps (sp : Expr) : MetaM (Expr × Expr) := do
        let eqT ← mkEq tgt tgt'
        let eqC ← mkEq cc cc'
        let eqSp ← mkEq sp spec'
        let pLeft ← mkAppM ``And #[eqT, ← mkAppM ``And #[eqC, eqSp]]
        let pRight ← mkAppOptM ``V4Arch.hasCallInd #[some ops.propTy, some A, some baseEnv, some tgt, some cc, some sp]
        pure (pLeft, pRight)
      if ← (withTransparency .default <| isDefEq tgt' tgt) <&&>
           (withTransparency .default <| isDefEq cc' cc) then
        let expected ← mkAppOptM ``V4Arch.hasCallInd #[some ops.propTy, some A, some ext, some tgt, some cc, some spec']
        let (pLeft, pRight) ← mkBranchProps spec'
        let hAnd ← mkAppM ``And.intro #[← mkEqRefl tgt, ← mkAppM ``And.intro #[← mkEqRefl cc, ← mkEqRefl spec']]
        let pf := mkApp3 (mkConst ``Or.inl) pLeft pRight hAnd
        if ← isDefEq (← inferType pf) expected then
          return some (pf, spec')
      if let some (prevPf, prevSpec) ← autoResolveWithCallInd? ops A baseEnv tgt cc (fuel - 1) then
        let expected ← mkAppOptM ``V4Arch.hasCallInd #[some ops.propTy, some A, some ext, some tgt, some cc, some prevSpec]
        let (pLeft, pRight) ← mkBranchProps prevSpec
        let pf := mkApp3 (mkConst ``Or.inr) pLeft pRight prevPf
        if ← isDefEq (← inferType pf) expected then
          return some (pf, prevSpec)
      return none
    if (nm.getString! == "withCall" && args.size == 4) ||
       (nm.getString! == "withCallFam" && args.size == 5) then
      let baseEnv := if nm.getString! == "withCall" then args[0]! else args[1]!
      if let some (prevPf, prevSpec) ← autoResolveWithCallInd? ops A baseEnv tgt cc (fuel - 1) then
        let expected ← mkAppOptM ``V4Arch.hasCallInd #[some ops.propTy, some A, some ext, some tgt, some cc, some prevSpec]
        if ← isDefEq (← inferType prevPf) expected then
          return some (prevPf, prevSpec)
      return none
    if let some extUnf ← unfoldDefinition? extW then
      if extUnf != extW then
        if let some (pf, sp) ← autoResolveWithCallInd? ops A extUnf tgt cc (fuel - 1) then
          let expected ← mkAppOptM ``V4Arch.hasCallInd #[some ops.propTy, some A, some ext, some tgt, some cc, some sp]
          if ← isDefEq (← inferType pf) expected then
            return some (pf, sp)
  return none

private def resolveIndSpec (ops : IpmOps) (A ext tgt cc : Expr) (hTerm? : Option Syntax) (tacName : String) :
    TacticM (Expr × Expr) := do
  match hTerm? with
  | none =>
      if let some hit ← autoResolveWithCallInd? ops A ext tgt cc then
        return hit
      throwError "{tacName}: could not auto-resolve indirect callee `(tgt={tgt}, cc={cc})` from `withCallInd` chain in `{ext}`; pass `hInd` explicitly"
  | some hTerm =>
      let hInd ← elabTerm hTerm none
      let specMVar ← mkFreshExprMVar (some (mkApp (mkConst ``V4CallSpec) ops.propTy))
      let hIndTy ← inferType hInd
      let indExpected ← mkAppOptM ``V4Arch.hasCallInd #[some ops.propTy, some A, some ext, some tgt, some cc, some specMVar]
      unless ← isDefEq hIndTy indExpected do
        throwError "{tacName}: `{hTerm}` has type\n  {hIndTy}\nexpected\n  {indExpected}"
      return (hInd, ← instantiateMVars specMVar)

private structure IndCallSite where
  isTail : Bool
  archExpr : Expr
  envCtx : Expr
  targetVar : Expr
  cc : Expr
  argVars : Expr
  env : Expr
  tgtVal : Expr
  rawTgt : Expr
  hTgt : Expr
  argVals : Expr
  rawArgs : Expr
  hArgs : Expr
  extra : Array Expr -- #[cfg, ab, onExit, rest, k] if !isTail, else #[blkId, jump, post, tailPost]

private def extractIndCallSite? (rhsW : Expr) (tacName : String) : TacticM (Option IndCallSite) := do
  let parsed? : Option (Bool × Expr × Expr × Expr × Expr × Expr × Expr × Array Expr) ←
    if let some wa := matchApp? rhsW ``wpOps 10 then
      unless (← whnfR wa[2]!).isConstOf ``LeakModel.erased do
        throwError "{tacName}: only `.erased` leak model is supported"
      let some (opHead, rest) ← matchOpCons? wa[7]!
        | throwError "{tacName}: expected non-empty ops list"
      let some ca := matchApp? (← whnfR opHead) ``Op.callInd 3
        | throwError "{tacName}: head op is not `Op.callInd`"
      pure (some (false, wa[1]!, wa[3]!, ca[0]!, ca[1]!, ca[2]!, wa[8]!, #[wa[4]!, wa[5]!, wa[6]!, rest, wa[9]!]))
    else if let some ta := matchApp? rhsW ``wpTerm 10 then
      unless (← whnfR ta[2]!).isConstOf ``LeakModel.erased do
        throwError "{tacName}: only `.erased` leak model is supported"
      let some ca := matchApp? (← whnfR ta[8]!) ``Term.tailCallInd 3
        | throwError "{tacName}: terminator is not `Term.tailCallInd`"
      pure (some (true, ta[1]!, ta[3]!, ca[0]!, ca[1]!, ca[2]!, ta[9]!, #[ta[4]!, ta[5]!, ta[6]!, ta[7]!]))
    else pure none
  let some (isTail, archExpr, envCtx, targetVar, cc, argVars, env, extra) := parsed? | return none
  let (tgtVal, hTgt) ← evalEnvGetAs64Norm env targetVar
  let rawTgt := mkApp (mkConst ``Val.as64) (mkApp2 (mkConst ``envGet) env targetVar)
  let (argVals, hArgs) ← evalEnvGetListCallNorm env argVars
  let rawArgs := mkApp2 (mkConst ``envGetList) env argVars
  return some { isTail, archExpr, envCtx, targetVar, cc, argVars, env, tgtVal, rawTgt, hTgt, argVals, rawArgs, hArgs, extra }

private def mkIndCallContRhs (ops : IpmOps) (s : IndCallSite) (rets : Expr) : MetaM Expr := do
  if s.isTail then return mkApp s.extra[3]! rets
  let nextEnv ← mkAppM ``HAppend.hAppend #[← mkAppM ``List.reverse #[rets], s.env]
  return mkApp10 (mkConst ``wpOps) ops.propTy s.archExpr (mkConst ``LeakModel.erased)
    s.envCtx s.extra[0]! s.extra[1]! s.extra[2]! s.extra[3]! nextEnv s.extra[4]!

/-- Structurally reduce concrete `[v₀, ..., vₖ₋₁].reverse ++ tail` / `[v₀, ...]` `++ tail` wrappers
    in `env` (in particular `[].reverse ++ tail` → `tail`) without unfolding `tail`. -/
private partial def stripConcreteReverseAppend (e : Expr) : MetaM (Option Expr) := do
  let e' ← whnfR e
  let some (lhs, rhs) :=
    if let some a := matchApp? e' ``HAppend.hAppend 6 then some (a[4]!, a[5]!)
    else if let some a := matchApp? e' ``List.append 3 then some (a[1]!, a[2]!)
    else none
    | return none
  let rec collectLit? (l : Expr) : MetaM (Option (List Expr)) := do
    let l' ← whnfR l
    if (matchApp? l' ``List.nil 1).isSome then return some []
    if let some c := matchApp? l' ``List.cons 3 then
      return (← collectLit? c[2]!).map (c[1]! :: ·)
    return none
  let lhs' ← whnfR lhs
  let elems? ←
    if let some ra := matchApp? lhs' ``List.reverse 2 then
      pure ((← collectLit? ra[1]!).map List.reverse)
    else
      collectLit? lhs'
  let some elems := elems? | return none
  let rhsNorm := (← stripConcreteReverseAppend rhs).getD rhs
  return some (packListPrefix (mkConst ``Val) elems (some rhsNorm))

/-- Unpack `∀ rets, (spec.post args rets ∗ F) ⊢ ...` according to optional `=>` binders (`_`,
    `r0`, `(r0, r1)`, `(r0, r1, r2)`, `(r0, r1, r2, r3)`), closing impossible `Val`/length
    branches (`⌜False⌝ ∗ F ⊢ _`) automatically. -/
private def unpackCallRetsGoal (contMv : MVarId) (binders : Array (Option Ident)) : TacticM Unit := do
  let gs ← getGoals
  setGoals [contMv]
  let st ← saveState
  try
    let closeFalse : TacticM Unit := withMainContext do
      let g ← getMainGoal
      let gTy ← instantiateMVars (← g.getType)
      let some (ops, lhs, rhs) ← extractProgEntails? gTy
        | throwError "not entails"
      let lhsW ← whnfPreHead ops lhs
      if let some (a, b) := matchSepConj? ops lhsW then
        let aW ← whnfPreHead ops a
        if let some φ := matchPure? ops aW then
          if (← whnfR φ).isConstOf ``False then
            let lam ← withLocalDeclD `hF φ fun hF =>
              mkLambdaFVars #[hF] (mkApp2 (mkConst ``False.elim [Level.zero]) (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic b rhs) hF)
            let pf ← mkAppOptM ``IpmLogic.pure_sepConj_elim_left #[some ops.propTy, some ops.logic, some φ, some b, some rhs, some lam]
            if ← isDefEq (← inferType pf) gTy then
              g.assign pf; setGoals []; return
        -- Also handle any contradictory pure conjunct (e.g. `⌜r :: rs = []⌝`) inside nested `sepConj`.
        let lhsExp := if aW != a then mkSepConjExpr ops aW b else lhsW
        for atom in flattenSepConj ops lhsExp do
          if let some φ := matchPure? ops (← whnfPreHead ops atom) then
            if let some (rest, hPull) ← buildSepPullExact? ops lhsExp atom then
              let contMv ← mkFreshExprMVar (← mkArrow φ (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic rest rhs))
              if ← tryCloseGoalWith contMv.mvarId! (← `(tactic| (intro hFalse; cases hFalse))) then
                let pf := mkAppN (mkConst ``entails_pull_pure_elim)
                  #[ops.propTy, ops.logic, lhsExp, rest, rhs, φ, hPull, ← instantiateMVars contMv]
                if ← isDefEq (← inferType pf) gTy then
                  g.assign pf; setGoals []; return
      ensureIpmEntailsGoal
      evalTactic (← `(tactic|
        first | exact IpmLogic.pure_sepConj_elim_left _ False.elim
              | (refine IpmLogic.entails_trans _ (IpmLogic.sepConj_mono_left _ (by dsimp only; exact IpmLogic.entails_refl _ _)) ?_; exact IpmLogic.pure_sepConj_elim_left _ False.elim)))
    let reducePostHead : TacticM Unit := withMainContext do
      let g ← getMainGoal
      let some (ops, lhs, rhs) ← extractProgEntails? (← instantiateMVars (← g.getType)) | return
      if let some (a, b) := matchSepConj? ops lhs then
        let a' ← whnfPreHead ops a
        if a' != a then
          let newLhs := mkSepConjExpr ops a' b
          replaceMainGoal [← g.change (mkEntailsExpr ops newLhs rhs)]
    -- Strip trivial reflexive pure guards (`⌜[] = []⌝`) left after unpacking void `⌜rets = []⌝` posts.
    let stripTrivialNilEq : TacticM Unit := withMainContext do
      let g ← getMainGoal
      let gTy ← instantiateMVars (← g.getType)
      let some (ops, lhs, rhs) ← extractProgEntails? gTy | return
      for atom in flattenSepConj ops lhs do
        if let some φ := matchPure? ops atom then
          if let some (_, l, r) := (← whnfR φ).eq? then
            if ← withTransparency .reducible <| isDefEq l r then
              if let some (rest, hPull) ← buildSepPullExact? ops lhs atom then
                let contMv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic rest rhs)
                let lam ← withLocalDeclD `_hEq φ fun hEq => mkLambdaFVars #[hEq] contMv
                let pf := mkAppN (mkConst ``entails_pull_pure_elim)
                  #[ops.propTy, ops.logic, lhs, rest, rhs, φ, hPull, lam]
                if ← isDefEq (← inferType pf) gTy then
                  g.assign pf; replaceMainGoal [contMv.mvarId!]; return
    let rec unpackList (g : MVarId) (listFVar : FVarId) (rem : List Name) : TacticM MVarId := do
      match rem with
      | [] =>
          let #[nilSg, consSg] ← g.cases listFVar | throwError "unexpected list split"
          setGoals [consSg.mvarId]; closeFalse
          setGoals [nilSg.mvarId]; reducePostHead; stripTrivialNilEq
          return ← getMainGoal
      | rName :: rest =>
          let #[nilSg, consSg] ← g.cases listFVar | throwError "unexpected list split"
          setGoals [nilSg.mvarId]; closeFalse
          if consSg.fields.size < 2 then throwError "unexpected cons fields"
          let vFVar := consSg.fields[0]!.fvarId!
          let tlFVar := consSg.fields[1]!.fvarId!
          let #[intSg, v128Sg, boolSg] ← consSg.mvarId.cases vFVar #[⟨false, [`wRet, rName]⟩, ⟨false, []⟩, ⟨false, []⟩]
            | throwError "unexpected Val split"
          setGoals [v128Sg.mvarId]; closeFalse
          setGoals [boolSg.mvarId]; closeFalse
          let wFVar := intSg.fields[0]!.fvarId!
          let tlAfterV := (intSg.subst.apply (mkFVar tlFVar)).fvarId!
          let #[w8Sg, w16Sg, w32Sg, w64Sg] ← intSg.mvarId.cases wFVar | throwError "unexpected W split"
          setGoals [w8Sg.mvarId]; closeFalse
          setGoals [w16Sg.mvarId]; closeFalse
          setGoals [w32Sg.mvarId]; closeFalse
          let tlAfterW := (w64Sg.subst.apply (mkFVar tlAfterV)).fvarId!
          unpackList w64Sg.mvarId tlAfterW rest
    let normalizeContEnv : TacticM Unit := withMainContext do
      let g ← getMainGoal
      let some (ops, lhs, rhs) ← extractProgEntails? (← instantiateMVars (← g.getType)) | return
      let rhsW ← whnfR rhs
      if let some wa := matchApp? rhsW ``wpOps 10 then
        if let some normEnv ← stripConcreteReverseAppend wa[8]! then
          if normEnv != wa[8]! then
            let newRhs := mkAppN (mkConst ``wpOps) (wa.set! 8 normEnv)
            replaceMainGoal [← g.change (mkEntailsExpr ops lhs newRhs)]
    let (retsFVar, g0) ← contMv.intro `rets
    let finalG ← match binders.toList with
      | [none] => unpackList g0 retsFVar []
      | [some r0] => unpackList g0 retsFVar [r0.getId]
      | [some r0, some r1] => unpackList g0 retsFVar [r0.getId, r1.getId]
      | [some r0, some r1, some r2] => unpackList g0 retsFVar [r0.getId, r1.getId, r2.getId]
      | [some r0, some r1, some r2, some r3] =>
          unpackList g0 retsFVar [r0.getId, r1.getId, r2.getId, r3.getId]
      | _ => throwError "unsupported binder arity"
    setGoals [finalG]
    reducePostHead; normalizeContEnv; restoreConcreteEntailsGoal
    let finalCont ← getGoals
    setGoals (gs.filter (· != contMv) ++ finalCont)
  catch _ =>
    restoreState st
    setGoals gs

private def runProgCallCore (isExt : Bool) (hTerm? : Option Syntax) (frameOpt? : Option Syntax)
    (autoFrame : Bool) (asBinders? : Option (Array (Option Ident)) := none) :
    TacticM Unit :=
  withOptions (fun o => maxRecDepth.set o (Nat.max (maxRecDepth.get o) 65536)) <| withMainContext do
  let tacName := match isExt, autoFrame with
    | false, true  => "prog_call!"
    | false, false => "prog_call"
    | true,  true  => "prog_ext_call!"
    | true,  false => "prog_ext_call"
  let goal ← getMainGoal
  let some (ops, pre, rhs) ← extractProgEntails? (← instantiateMVars (← goal.getType))
    | throwError "{tacName}: goal must be an entailment `P ⊢ Q`"
  let some s ← extractCallSite? (← whnfR rhs) tacName
    | throwError "{tacName}: unsupported goal head (expected `wpOps (.call :: _)` or `wpTerm (.tailCall _)`)"
  let (A, lm, P, ext, cfg, onExit) := (s.archArgs[0]!, s.archArgs[1]!, s.archArgs[2]!, s.archArgs[3]!, s.archArgs[4]!, s.archArgs[5]!)
  let depthHead : Array (Option Expr) := match s.depth? with | some d => #[some d] | none => #[]
  let headArgs : Array (Option Expr) :=
    if !s.isTail then
      #[none, some A, some lm, some P, some ext, some cfg, some s.extra[0]!, some onExit] ++ depthHead ++
      #[some s.sym, some s.cc, some s.argVars, some s.extra[1]!, some s.env, some s.extra[2]!]
    else
      #[none, some A, some lm, some P, some ext, some cfg, some s.extra[0]!, some onExit,
        some s.extra[1]!, some s.extra[2]!, some s.extra[3]!] ++ depthHead ++
      #[some s.sym, some s.cc, some s.argVars, some s.env]
  let hTermDisplay : Syntax := hTerm?.getD (← `(term| _))
  if !isExt then
    let some hTerm := hTerm? | throwError "{tacName}: missing callee lemma argument"
    let (hSpecRaw, pCallee, qCallee) ← resolveCallSpecExpr hTerm s.argVals s.depth? tacName
    let (frameExpr, hPre, extraGoals, needsBupd) ← buildCallFrame ops pre pCallee frameOpt? autoFrame hTerm tacName
    let contTy ← withLocalDeclD `rets valListTy fun rets => do
      mkForallFVars #[rets] (mkEntailsExpr ops (mkSepConjExpr ops (Expr.beta qCallee #[rets]) frameExpr) (← mkCallContRhs ops s rets))
    let contGoal ← mkFreshExprSyntheticOpaqueMVar contTy `cont
    let hSpec ← mkSubstArgPf s.rawArgs s.argVals s.hArgs hSpecRaw fun vs => do
      let wp := match s.depth? with
        | some d => mkAppN (mkConst ``wpProgCallN) #[ops.propTy, A, lm, P, ext, cfg, onExit, d, s.sym, s.cc, vs, qCallee]
        | none   => mkAppN (mkConst ``wpProgCall) #[ops.propTy, A, lm, P, ext, cfg, onExit, s.sym, s.cc, vs, qCallee]
      return mkEntailsExpr ops pCallee wp
    let lem := match s.depth?.isSome, s.isTail, needsBupd with
      | false, false, false => ``wpProgOps_call_lemma
      | false, false, true  => ``wpProgOps_call_lemma_bupd
      | false, true,  false => ``wpProgTerm_tailCall_lemma
      | false, true,  true  => ``wpProgTerm_tailCall_lemma_bupd
      | true,  false, false => ``wpProgOps_call_depth_lemma
      | true,  false, true  => ``wpProgOps_call_depth_lemma_bupd
      | true,  true,  false => ``wpProgTerm_tailCall_depth_lemma
      | true,  true,  true  => ``wpProgTerm_tailCall_depth_lemma_bupd
    let pf ← mkAppOptM lem (headArgs ++ #[some pre, some pCallee, some frameExpr, some qCallee, none, some hSpec, some hPre, some contGoal])
    goal.assign pf; replaceMainGoal (extraGoals ++ [contGoal.mvarId!])
    if let some bs := asBinders? then unpackCallRetsGoal contGoal.mvarId! bs
    restoreConcreteEntailsGoal
  else
    let noneExpr := mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``MidFn)
    let fnsEqTy ← mkEq (mkApp2 (mkConst ``MidProg.fns) P s.sym) noneExpr
    let (hNone, noneGoals) ← do
      let reflPf := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero])
        (mkApp (mkConst ``Option [Level.zero]) (mkConst ``MidFn)) noneExpr
      if ← isDefEq (← inferType reflPf) fnsEqTy then
        pure (reflPf, ([] : List MVarId))
      else
        let mv ← mkFreshExprMVar (some fnsEqTy) (userName := `ext_none)
        let ok ← tryCloseGoalWith mv.mvarId! (← `(tactic|
          first | assumption | rfl
                | (simp only [MidProg.lookup_add_ne, MidProg.lookup_empty, MidProg.fns]; first | assumption | rfl)
                | simp [*]))
        pure (← instantiateMVars mv, if ok then [] else [mv.mvarId!])
    let (hExt, spec) ← resolveExtSpec ops A ext s.sym s.cc hTerm? tacName
    let specPre (vs : Expr) := mkApp3 (mkConst ``V4CallSpec.pre) ops.propTy spec vs
    let (frameExpr, hPreRaw, extraGoals, needsBupd) ← buildCallFrame ops pre (specPre s.argVals) frameOpt? autoFrame hTermDisplay tacName
    let mkContTy (vs : Expr) : MetaM Expr :=
      withLocalDeclD `rets valListTy fun rets => do
        let specPost := mkApp4 (mkConst ``V4CallSpec.post) ops.propTy spec vs rets
        mkForallFVars #[rets] (mkEntailsExpr ops (mkSepConjExpr ops specPost frameExpr) (← mkCallContRhs ops s rets))
    let (contGoal, contArg) ← do
      let redOpt? ← withLocalDeclD `rets valListTy fun rets => do
        let specPostRaw := mkApp4 (mkConst ``V4CallSpec.post) ops.propTy spec s.argVals rets
        if let some (specPostRed, hPostEq) ← reduceMatchGprListMapEq? specPostRaw then
          let contRhs ← mkCallContRhs ops s rets
          let redTy ← mkForallFVars #[rets] (mkEntailsExpr ops (mkSepConjExpr ops specPostRed frameExpr) contRhs)
          let hPostEqLam ← mkLambdaFVars #[rets] hPostEq
          let specPostRedLam ← mkLambdaFVars #[rets] specPostRed
          pure (some (redTy, specPostRedLam, hPostEqLam))
        else pure none
      match redOpt? with
      | some (redTy, specPostRedLam, hPostEqLam) =>
          let redMv ← mkFreshExprSyntheticOpaqueMVar redTy `cont
          let wrapped ← withLocalDeclD `rets valListTy fun rets => do
            let specPostRaw := mkApp4 (mkConst ``V4CallSpec.post) ops.propTy spec s.argVals rets
            let specPostRed := Expr.beta specPostRedLam #[rets]
            let hPostEq := Expr.beta hPostEqLam #[rets]
            let contRhs ← mkCallContRhs ops s rets
            let hMono := mkAppN (mkConst ``IpmLogic.sepConj_mono_left)
              #[ops.propTy, ops.logic, specPostRaw, specPostRed, frameExpr,
                mkAppN (mkConst ``entails_of_eq) #[ops.propTy, ops.logic, specPostRaw, specPostRed, hPostEq]]
            let body := mkAppN (mkConst ``IpmLogic.entails_trans)
              #[ops.propTy, ops.logic,
                mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic specPostRaw frameExpr,
                mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic specPostRed frameExpr,
                contRhs, hMono, mkApp redMv rets]
            mkLambdaFVars #[rets] body
          pure (redMv, wrapped)
      | none =>
          let mv ← mkFreshExprSyntheticOpaqueMVar (← mkContTy s.argVals) `cont
          pure (mv, mv)
    let hPre ← mkSubstArgPf s.rawArgs s.argVals s.hArgs hPreRaw fun vs => do
      let rhsPre := mkSepConjExpr ops (specPre vs) frameExpr
      let rhsPre := if needsBupd then mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic rhsPre else rhsPre
      pure (mkEntailsExpr ops pre rhsPre)
    let hCont ← mkSubstArgPf s.rawArgs s.argVals s.hArgs contArg mkContTy
    let lem := match s.depth?.isSome, s.isTail, needsBupd with
      | false, false, false => ``wpProgOps_call_ext
      | false, false, true  => ``wpProgOps_call_ext_bupd
      | false, true,  false => ``wpProgTerm_tailCall_ext
      | false, true,  true  => ``wpProgTerm_tailCall_ext_bupd
      | true,  false, false => ``wpProgOps_call_depth_ext
      | true,  false, true  => ``wpProgOps_call_depth_ext_bupd
      | true,  true,  false => ``wpProgTerm_tailCall_depth_ext
      | true,  true,  true  => ``wpProgTerm_tailCall_depth_ext_bupd
    let pf ← mkAppOptM lem (headArgs ++ #[some spec, some pre, some frameExpr, some hNone, some hExt, some hPre, some hCont])
    goal.assign pf; replaceMainGoal (noneGoals ++ extraGoals ++ [contGoal.mvarId!])
    if let some bs := asBinders? then unpackCallRetsGoal contGoal.mvarId! bs
    restoreConcreteEntailsGoal

private def runProgIndCallCore (hTerm? : Option Syntax) (frameOpt? : Option Syntax)
    (autoFrame : Bool) (asBinders? : Option (Array (Option Ident)) := none) :
    TacticM Unit :=
  withOptions (fun o => maxRecDepth.set o (Nat.max (maxRecDepth.get o) 65536)) <| withMainContext do
  let tacName := if autoFrame then "prog_ind_call!" else "prog_ind_call"
  let goal ← getMainGoal
  let some (ops, pre, rhs) ← extractProgEntails? (← instantiateMVars (← goal.getType))
    | throwError "{tacName}: goal must be an entailment `P ⊢ Q`"
  let some s ← extractIndCallSite? (← whnfR rhs) tacName
    | throwError "{tacName}: unsupported goal head (expected `wpOps (.callInd :: _)` or `wpTerm (.tailCallInd _)`)"
  let hTermDisplay : Syntax := hTerm?.getD (← `(term| _))
  let (hIndRaw, spec) ← resolveIndSpec ops s.archExpr s.envCtx s.tgtVal s.cc hTerm? tacName
  let hInd ← mkSubstBv64Pf s.rawTgt s.tgtVal s.hTgt hIndRaw fun t =>
    mkAppOptM ``V4Arch.hasCallInd #[some ops.propTy, some s.archExpr, some s.envCtx, some t, some s.cc, some spec]
  let specPre (vs : Expr) := mkApp3 (mkConst ``V4CallSpec.pre) ops.propTy spec vs
  let (frameExpr, hPreRaw, extraGoals, needsBupd) ← buildCallFrame ops pre (specPre s.argVals) frameOpt? autoFrame hTermDisplay tacName
  let mkContTy (vs : Expr) : MetaM Expr :=
    withLocalDeclD `rets valListTy fun rets => do
      let specPost := mkApp4 (mkConst ``V4CallSpec.post) ops.propTy spec vs rets
      mkForallFVars #[rets] (mkEntailsExpr ops (mkSepConjExpr ops specPost frameExpr) (← mkIndCallContRhs ops s rets))
  let (contGoal, contArg) ← do
    let redOpt? ← withLocalDeclD `rets valListTy fun rets => do
      let specPostRaw := mkApp4 (mkConst ``V4CallSpec.post) ops.propTy spec s.argVals rets
      if let some (specPostRed, hPostEq) ← reduceMatchGprListMapEq? specPostRaw then
        let contRhs ← mkIndCallContRhs ops s rets
        let redTy ← mkForallFVars #[rets] (mkEntailsExpr ops (mkSepConjExpr ops specPostRed frameExpr) contRhs)
        let hPostEqLam ← mkLambdaFVars #[rets] hPostEq
        let specPostRedLam ← mkLambdaFVars #[rets] specPostRed
        pure (some (redTy, specPostRedLam, hPostEqLam))
      else pure none
    match redOpt? with
    | some (redTy, specPostRedLam, hPostEqLam) =>
        let redMv ← mkFreshExprSyntheticOpaqueMVar redTy `cont
        let wrapped ← withLocalDeclD `rets valListTy fun rets => do
          let specPostRaw := mkApp4 (mkConst ``V4CallSpec.post) ops.propTy spec s.argVals rets
          let specPostRed := Expr.beta specPostRedLam #[rets]
          let hPostEq := Expr.beta hPostEqLam #[rets]
          let contRhs ← mkIndCallContRhs ops s rets
          let hMono := mkAppN (mkConst ``IpmLogic.sepConj_mono_left)
            #[ops.propTy, ops.logic, specPostRaw, specPostRed, frameExpr,
              mkAppN (mkConst ``entails_of_eq) #[ops.propTy, ops.logic, specPostRaw, specPostRed, hPostEq]]
          let body := mkAppN (mkConst ``IpmLogic.entails_trans)
            #[ops.propTy, ops.logic,
              mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic specPostRaw frameExpr,
              mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic specPostRed frameExpr,
              contRhs, hMono, mkApp redMv rets]
          mkLambdaFVars #[rets] body
        pure (redMv, wrapped)
    | none =>
        let mv ← mkFreshExprSyntheticOpaqueMVar (← mkContTy s.argVals) `cont
        pure (mv, mv)
  let hPre ← mkSubstArgPf s.rawArgs s.argVals s.hArgs hPreRaw fun vs => do
    let rhsPre := mkSepConjExpr ops (specPre vs) frameExpr
    let rhsPre := if needsBupd then mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic rhsPre else rhsPre
    pure (mkEntailsExpr ops pre rhsPre)
  let hCont ← mkSubstArgPf s.rawArgs s.argVals s.hArgs contArg mkContTy
  let headArgs : Array (Option Expr) :=
    if !s.isTail then
      #[none, some s.archExpr, some s.envCtx, some s.extra[0]!, some s.extra[1]!, some s.extra[2]!,
        some s.targetVar, some s.cc, some s.argVars, some s.extra[3]!, some s.env, some s.extra[4]!]
    else
      #[none, some s.archExpr, some s.envCtx, some s.extra[0]!, some s.extra[1]!, some s.extra[2]!,
        some s.extra[3]!, some s.targetVar, some s.cc, some s.argVars, some s.env]
  let lem := match s.isTail, needsBupd with
    | false, false => ``wpOps_callInd_mid
    | false, true  => ``wpOps_callInd_mid_bupd
    | true,  false => ``wpTerm_tailCallInd_mid
    | true,  true  => ``wpTerm_tailCallInd_mid_bupd
  let pf ← mkAppOptM lem (headArgs ++ #[some spec, some pre, some frameExpr, some hInd, some hPre, some hCont])
  goal.assign pf; replaceMainGoal (extraGoals ++ [contGoal.mvarId!])
  if let some bs := asBinders? then unpackCallRetsGoal contGoal.mvarId! bs
  restoreConcreteEntailsGoal

/-- Materialize a `ptsToUninit addr len` atom in the LHS into `∀ bs, bs.length = len → ptsTo addr .full bs`
    at any `wpProgCall`, `wpProgCallN`, `uninitBupd`, `wpOps (.call :: _)`, `wpOps (.load :: _)`, or
    `wpTerm (.tailCall _)` goal head. Automatically expands `midAllocaRes` / `midAllocaResAux` /
    `allocaRes` containers on the LHS when no matching `ptsToUninit` is immediately visible. -/
private def runProgMaterialize (addrOpt? : Option Syntax) : TacticM Unit :=
  withOptions (fun o => maxRecDepth.set o (Nat.max (maxRecDepth.get o) 65536)) <| withMainContext do
  let mut curGoal ← getMainGoal
  let target0 ← instantiateMVars (← curGoal.getType)
  let some (ops, pre0, rhs) ← extractProgEntails? target0
    | throwError "prog_materialize: goal must be an entailment `P ⊢ Q`"
  let targetAddr? ← addrOpt?.mapM (fun stx => elabTerm stx (some (mkApp (mkConst ``BitVec) (mkNatLit 64))))
  let findMatch (preCur : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
    for atom in flattenSepConj ops preCur do
      if let some (uAddr, uLen) := matchPtsToUninit? ops atom then
        let addrOk ← match targetAddr? with
          | some ta =>
              if ← withTransparency .reducible <| isDefEq uAddr ta then pure true
              else if uAddr.consumeMData.getAppFn == ta.consumeMData.getAppFn then
                withTransparency .default <| isDefEq uAddr ta
              else pure false
          | none => pure true
        if addrOk then
          if let some (frame, hPull) ← buildSepPullExact? ops preCur atom then
            return some (uAddr, uLen, frame, hPull)
    return none
  let mut curPre := pre0
  let mut matched? ← findMatch curPre
  if matched?.isNone then
    let (preExp, expanded) ← expandAllocaContainersInExpr ops curPre
    if expanded then
      let newTy := mkEntailsExpr ops preExp rhs
      if ← isDefEq newTy target0 then
        if let some m ← findMatch preExp then
          curGoal ← curGoal.change newTy
          curPre := preExp
          matched? := some m
  let some (uAddr, uLen, frame, hPull) := matched?
    | throwError "prog_materialize: no matching `ptsToUninit` atom found in LHS"
  let bv8Ty := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let mkPts (bs : Expr) := match ops.ptsToFn? with
    | some fn => mkApp3 fn uAddr (mkConst ``Dfrac.full) bs
    | none => mkApp5 (mkConst ``IpmLogic.ptsTo) ops.propTy ops.logic uAddr (mkConst ``Dfrac.full) bs
  let frameClean ← denormalizeIpmExpr ops frame
  let contTy ← withLocalDeclD `bs (mkApp (mkConst ``List [Level.zero]) bv8Ty) fun bs => do
    let lenEq ← mkEq (mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty bs) uLen
    mkForallFVars #[bs] (← mkArrow lenEq (mkEntailsExpr ops (mkSepConjExpr ops (mkPts bs) frameClean) rhs))
  let contMv ← mkFreshExprSyntheticOpaqueMVar contTy `materialize
  let rhsW ← whnfR rhs
  let matPf ← do
    if let some ca := matchApp? rhsW ``wpProgCall 11 then
      pure (mkAppN (mkConst ``wpProgCall_materialize_uninit)
        #[ops.propTy, ca[1]!, ca[2]!, ca[3]!, ca[4]!, ca[5]!, ca[6]!, ca[7]!, ca[8]!, ca[9]!, ca[10]!,
          uAddr, uLen, frame, contMv])
    else if let some ca := matchApp? rhsW ``wpProgCallN 12 then
      pure (mkAppN (mkConst ``wpProgCallN_materialize_uninit)
        #[ops.propTy, ca[1]!, ca[2]!, ca[3]!, ca[4]!, ca[5]!, ca[6]!, ca[7]!, ca[8]!, ca[9]!, ca[10]!, ca[11]!,
          uAddr, uLen, frame, contMv])
    else if let some ua := matchApp? rhsW ``ProofLib.V4.uninitBupd 3 then
      if ← isDefEq ua[1]! ops.logic then
        pure (mkAppN (mkConst ``ProofLib.V4.uninitBupd_materialize)
          #[ops.propTy, ua[1]!, uAddr, uLen, frame, ua[2]!, contMv])
      else
        let elimInst ← synthInstance (mkApp3 (mkConst ``ElimUninit) ops.propTy ops.logic rhs)
        pure (mkAppN (mkConst ``ElimUninit.elim_uninit) #[ops.propTy, ops.logic, rhs, elimInst, uAddr, uLen, frame, contMv])
    else
      let elimInst ← do
        if let some inst ← synthInstance? (mkApp3 (mkConst ``ElimUninit) ops.propTy ops.logic rhs) then
          pure inst
        else if let some concreteLogic ← synthInstance? (mkApp (mkConst ``IpmLogic) ops.propTy) then
          if ← isDefEq concreteLogic ops.logic then
            if let some inst ← synthInstance? (mkApp3 (mkConst ``ElimUninit) ops.propTy concreteLogic rhs) then
              pure inst
            else
              synthInstance (mkApp3 (mkConst ``ElimUninit) ops.propTy ops.logic rhs)
          else
            synthInstance (mkApp3 (mkConst ``ElimUninit) ops.propTy ops.logic rhs)
        else
          synthInstance (mkApp3 (mkConst ``ElimUninit) ops.propTy ops.logic rhs)
      pure (mkAppN (mkConst ``ElimUninit.elim_uninit) #[ops.propTy, ops.logic, rhs, elimInst, uAddr, uLen, frame, contMv])
  let pf := mkAppN (mkConst ``entails_bupd_pull_uninit_materialize) #[ops.propTy, ops.logic, curPre, frame, rhs, uAddr, uLen, hPull, matPf]
  curGoal.assign pf; replaceMainGoal [contMv.mvarId!]; restoreConcreteEntailsGoal

syntax "prog_call" ppSpace colGt term (" with " term)? : tactic
syntax "prog_call!" ppSpace colGt term : tactic
syntax "prog_call!" ppSpace colGt term " => " "_" : tactic
syntax "prog_call!" ppSpace colGt term " => " ident : tactic
syntax "prog_call!" ppSpace colGt term " => " "(" ident ", " ident ")" : tactic
syntax "prog_call!" ppSpace colGt term " => " "(" ident ", " ident ", " ident ")" : tactic
syntax "prog_call!" ppSpace colGt term " => " "(" ident ", " ident ", " ident ", " ident ")" : tactic
syntax "prog_ext_call" ppSpace colGt term (" with " term)? : tactic
syntax "prog_ext_call!" : tactic
syntax "prog_ext_call! " "=>" " _" : tactic
syntax "prog_ext_call! " "=>" ident : tactic
syntax "prog_ext_call! " "=>" "(" ident ", " ident ")" : tactic
syntax "prog_ext_call! " "=>" "(" ident ", " ident ", " ident ")" : tactic
syntax "prog_ext_call! " "=>" "(" ident ", " ident ", " ident ", " ident ")" : tactic
syntax "prog_ext_call!" ppSpace colGt term : tactic
syntax "prog_ext_call!" ppSpace colGt term " => " "_" : tactic
syntax "prog_ext_call!" ppSpace colGt term " => " ident : tactic
syntax "prog_ext_call!" ppSpace colGt term " => " "(" ident ", " ident ")" : tactic
syntax "prog_ext_call!" ppSpace colGt term " => " "(" ident ", " ident ", " ident ")" : tactic
syntax "prog_ext_call!" ppSpace colGt term " => " "(" ident ", " ident ", " ident ", " ident ")" : tactic
syntax "prog_ind_call" ppSpace colGt term (" with " term)? : tactic
syntax "prog_ind_call!" : tactic
syntax "prog_ind_call! " "=>" " _" : tactic
syntax "prog_ind_call! " "=>" ident : tactic
syntax "prog_ind_call! " "=>" "(" ident ", " ident ")" : tactic
syntax "prog_ind_call! " "=>" "(" ident ", " ident ", " ident ")" : tactic
syntax "prog_ind_call! " "=>" "(" ident ", " ident ", " ident ", " ident ")" : tactic
syntax "prog_ind_call!" ppSpace colGt term : tactic
syntax "prog_ind_call!" ppSpace colGt term " => " "_" : tactic
syntax "prog_ind_call!" ppSpace colGt term " => " ident : tactic
syntax "prog_ind_call!" ppSpace colGt term " => " "(" ident ", " ident ")" : tactic
syntax "prog_ind_call!" ppSpace colGt term " => " "(" ident ", " ident ", " ident ")" : tactic
syntax "prog_ind_call!" ppSpace colGt term " => " "(" ident ", " ident ", " ident ", " ident ")" : tactic
syntax "prog_materialize" (ppSpace colGt term)? : tactic

elab_rules : tactic
  | `(tactic| prog_call $h $[with $f]?) => runProgCallCore false (some h) f false
  | `(tactic| prog_call! $h) => runProgCallCore false (some h) none true
  | `(tactic| prog_call! $h => _) => runProgCallCore false (some h) none true (some #[none])
  | `(tactic| prog_call! $h => $r0:ident) => runProgCallCore false (some h) none true (some #[some r0])
  | `(tactic| prog_call! $h => ($r0:ident, $r1:ident)) => runProgCallCore false (some h) none true (some #[some r0, some r1])
  | `(tactic| prog_call! $h => ($r0:ident, $r1:ident, $r2:ident)) =>
      runProgCallCore false (some h) none true (some #[some r0, some r1, some r2])
  | `(tactic| prog_call! $h => ($r0:ident, $r1:ident, $r2:ident, $r3:ident)) =>
      runProgCallCore false (some h) none true (some #[some r0, some r1, some r2, some r3])
  | `(tactic| prog_ext_call $h $[with $f]?) => runProgCallCore true (some h) f false
  | `(tactic| prog_ext_call!) => runProgCallCore true none none true
  | `(tactic| prog_ext_call! => _) => runProgCallCore true none none true (some #[none])
  | `(tactic| prog_ext_call! => $r0:ident) => runProgCallCore true none none true (some #[some r0])
  | `(tactic| prog_ext_call! => ($r0:ident, $r1:ident)) => runProgCallCore true none none true (some #[some r0, some r1])
  | `(tactic| prog_ext_call! => ($r0:ident, $r1:ident, $r2:ident)) =>
      runProgCallCore true none none true (some #[some r0, some r1, some r2])
  | `(tactic| prog_ext_call! => ($r0:ident, $r1:ident, $r2:ident, $r3:ident)) =>
      runProgCallCore true none none true (some #[some r0, some r1, some r2, some r3])
  | `(tactic| prog_ext_call! $h) => runProgCallCore true (some h) none true
  | `(tactic| prog_ext_call! $h => _) => runProgCallCore true (some h) none true (some #[none])
  | `(tactic| prog_ext_call! $h => $r0:ident) => runProgCallCore true (some h) none true (some #[some r0])
  | `(tactic| prog_ext_call! $h => ($r0:ident, $r1:ident)) => runProgCallCore true (some h) none true (some #[some r0, some r1])
  | `(tactic| prog_ext_call! $h => ($r0:ident, $r1:ident, $r2:ident)) =>
      runProgCallCore true (some h) none true (some #[some r0, some r1, some r2])
  | `(tactic| prog_ext_call! $h => ($r0:ident, $r1:ident, $r2:ident, $r3:ident)) =>
      runProgCallCore true (some h) none true (some #[some r0, some r1, some r2, some r3])
  | `(tactic| prog_ind_call $h $[with $f]?) => runProgIndCallCore (some h) f false
  | `(tactic| prog_ind_call!) => runProgIndCallCore none none true
  | `(tactic| prog_ind_call! => _) => runProgIndCallCore none none true (some #[none])
  | `(tactic| prog_ind_call! => $r0:ident) => runProgIndCallCore none none true (some #[some r0])
  | `(tactic| prog_ind_call! => ($r0:ident, $r1:ident)) => runProgIndCallCore none none true (some #[some r0, some r1])
  | `(tactic| prog_ind_call! => ($r0:ident, $r1:ident, $r2:ident)) =>
      runProgIndCallCore none none true (some #[some r0, some r1, some r2])
  | `(tactic| prog_ind_call! => ($r0:ident, $r1:ident, $r2:ident, $r3:ident)) =>
      runProgIndCallCore none none true (some #[some r0, some r1, some r2, some r3])
  | `(tactic| prog_ind_call! $h) => runProgIndCallCore (some h) none true
  | `(tactic| prog_ind_call! $h => _) => runProgIndCallCore (some h) none true (some #[none])
  | `(tactic| prog_ind_call! $h => $r0:ident) => runProgIndCallCore (some h) none true (some #[some r0])
  | `(tactic| prog_ind_call! $h => ($r0:ident, $r1:ident)) => runProgIndCallCore (some h) none true (some #[some r0, some r1])
  | `(tactic| prog_ind_call! $h => ($r0:ident, $r1:ident, $r2:ident)) =>
      runProgIndCallCore (some h) none true (some #[some r0, some r1, some r2])
  | `(tactic| prog_ind_call! $h => ($r0:ident, $r1:ident, $r2:ident, $r3:ident)) =>
      runProgIndCallCore (some h) none true (some #[some r0, some r1, some r2, some r3])
  | `(tactic| prog_materialize $[$a]?) => runProgMaterialize a

/-! ## 5. `remapV4Fn` Reduction, `CorePureEval` Pure Prefix, & `.erased` Block Stepping -/

private partial def evalRemapOpList (opsExpr : Expr) (fuel : Nat := 256) : MetaM Expr := do
  if fuel == 0 then return opsExpr
  let w ← whnfDefault opsExpr
  if (matchApp? w ``List.nil 1).isSome then return w
  if let some c := matchApp? w ``List.cons 3 then
    let hd ← whnfDefault c[1]!
    let hd ←
      if let some pa := matchApp? hd ``Op.pure 2 then
        let p' ← whnfDefault pa[0]!
        let p' ←
          if let some sa := matchApp? p' ``CorePureOp.symAddr 2 then
            pure (mkApp2 (mkConst ``CorePureOp.symAddr) (← whnfDefault sa[0]!) sa[1]!)
          else pure p'
        pure (mkApp2 (mkConst ``Op.pure) p' pa[1]!)
      else if let some ca := matchApp? hd ``Op.call 3 then
        pure (mkApp3 (mkConst ``Op.call) (← whnfDefault ca[0]!) (← whnfDefault ca[1]!) ca[2]!)
      else pure hd
    return mkApp3 (mkConst ``List.cons [Level.zero]) c[0]! hd (← evalRemapOpList c[2]! (fuel - 1))
  return opsExpr

def normalizeRemapInGoal : TacticM Bool := withMainContext do
  let goal ← getMainGoal
  let some (ops, pre, rhs) ← extractProgEntails? (← instantiateMVars (← goal.getType)) | return false
  let rhsW := rhs.consumeMData
  if let some wa := matchApp? rhsW ``wpOps 10 then
    let opList := wa[7]!
    let needsRemap :=
      (matchApp? opList ``List.map 4).isSome ||
      (match matchApp? opList ``List.cons 3 with | some c => (matchApp? c[1]! ``remapOp 3).isSome | none => false)
    if needsRemap then
      let opList' ← evalRemapOpList opList
      let k' ← match wa[9]! with
        | .lam n ty body bi =>
          if let some ta := matchApp? body ``wpTerm 10 then
            if (matchApp? ta[8]! ``remapTerm 3).isSome then
              pure (.lam n ty (mkAppN (mkConst ``wpTerm) (ta.set! 8 (← whnfDefault ta[8]!))) bi)
            else pure wa[9]!
          else pure wa[9]!
        | other => pure other
      if opList' == opList && k' == wa[9]! then return false
      replaceMainGoal [← goal.change (mkEntailsExpr ops pre (mkAppN (mkConst ``wpOps) ((wa.set! 7 opList').set! 9 k')))]
      return true
  if let some ta := matchApp? rhsW ``wpTerm 10 then
    if (matchApp? ta[8]! ``remapTerm 3).isSome then
      let term' ← whnfDefault ta[8]!
      if term' == ta[8]! then return false
      replaceMainGoal [← goal.change (mkEntailsExpr ops pre (mkAppN (mkConst ``wpTerm) (ta.set! 8 term')))]
      return true
  return false

/-- Linear `O(N)` pure-prefix stepper powered by `CorePureEval.evalCorePureOpSafe`. -/
def runProgPurePrefix (maxSteps : Nat := 512) : TacticM Bool := withMainContext do
  let goal ← getMainGoal
  let some (ops, pre, rhs) ← extractProgEntails? (← instantiateMVars (← goal.getType)) | return false
  let some wa := matchApp? rhs ``wpOps 10 | return false
  if !(← whnfR wa[2]!).isConstOf ``LeakModel.erased then return false
  let (arch, envCtx, cfg, ab, onExit, k) := (wa[1]!, wa[3]!, wa[4]!, wa[5]!, wa[6]!, wa[9]!)
  let symAddr := mkApp3 (mkConst ``V4Arch.symAddr) ops.propTy arch envCtx
  let tlsBase := mkApp3 (mkConst ``V4Arch.tlsBase) ops.propTy arch cfg
  let valTy := mkConst ``Val
  let (initElems, tail?) ← unpackListPrefix wa[8]!
  let mut curOps := wa[7]!
  let mut curElems := initElems
  let mut steps : Array (Expr × Expr × Expr × Expr × Expr × Expr) := #[]
  for _ in [:maxSteps] do
    let some ca := matchApp? (← whnfR curOps) ``List.cons 3 | break
    let some pa := matchApp? (← whnfR ca[1]!) ``Op.pure 2 | break
    let some argIdxs ← unpackNatList? pa[1]! | break
    let curEnvExpr := packListPrefix valTy curElems tail?
    let argVals := argIdxs.map (lookupEnvVal curElems curEnvExpr)
    let (newVal, hVal) ← evalCorePureOpSafe symAddr ab tlsBase pa[0]! argVals
    steps := steps.push (pa[0]!, pa[1]!, ca[2]!, curEnvExpr, newVal, hVal)
    curElems := newVal :: curElems
    curOps := ca[2]!
  if steps.isEmpty then return false
  let contWp := mkAppN (mkConst ``wpOps)
    #[ops.propTy, arch, mkConst ``LeakModel.erased, envCtx, cfg, ab, onExit, curOps,
      packListPrefix valTy curElems tail?, k]
  let mv ← mkFreshExprMVar (mkEntailsExpr ops pre contWp)
  let mut pf : Expr := mv
  for idx in [:steps.size] do
    let (pop, argVarsExpr, nextOps, curEnvExpr, newVal, hVal) := steps[steps.size - 1 - idx]!
    pf := mkAppN (mkConst ``wpOps_pure_erased_step_val)
      #[ops.propTy, arch, envCtx, cfg, ab, onExit, pop, argVarsExpr, nextOps,
        curEnvExpr, newVal, k, pre, hVal, pf]
  goal.assign pf; replaceMainGoal [mv.mvarId!]; return true

private def defaultValExpr : Expr :=
  mkApp2 (mkConst ``Val.int) (mkConst ``W.w64) (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0))

private def extractInt64Val? (v : Expr) : MetaM (Option Expr) := do
  if let some a := matchApp? (← whnfR v) ``Val.int 2 then
    if ← withTransparency .reducible <| isDefEq a[0]! (mkConst ``W.w64) then return some a[1]!
  return none

private def extractBoolVal? (v : Expr) : MetaM (Option Expr) := do
  if let some a := matchApp? (← whnfR v) ``Val.bool 1 then return some a[0]!
  return none

private def evalEnvGetListFast? (envExpr varsExpr : Expr) : MetaM (Option (Expr × Expr)) := do
  let some idxs ← unpackNatList? varsExpr | return none
  let (elems, tail?) ← unpackListPrefix envExpr
  if tail?.isSome then
    for idx in idxs do if idx ≥ elems.length then return none
  return some (← evalEnvGetListNorm envExpr varsExpr)

/-- Peel `MidFn.fn` projections from a `V4Fn` expression without unfolding `L2.raiseFn`
    or `MidBlockCtx.fn` (so existing `MidBlockCtx` proofs keep their exact L2 block shape). -/
private def peelFnProjection (fnExpr : Expr) : MetaM Expr := do
  let mut cur := fnExpr.consumeMData
  for _ in [:6] do
    cur := (← whnfR cur).consumeMData
    if let .proj ``MidFn idx structExpr := cur then
      let structW ← withTransparency .default <| whnf structExpr
      if let some projVal ← reduceProj? (.proj ``MidFn idx structW) then
        cur := projVal.consumeMData
        continue
    if cur.isAppOfArity ``MidFn.fn 1 then
      let argW ← withTransparency .default <| whnf cur.appArg!
      let rebuilt := mkApp cur.appFn! argW
      let reduced ← withTransparency .reducible <| whnf rebuilt
      if reduced != rebuilt then
        cur := reduced.consumeMData
        continue
    break
  return cur

/-- Check whether `f : Nat → Nat` is definitionally `id` (`fun x => x`). -/
private def isDefEqNatId (f : Expr) : MetaM Bool := do
  let natId := mkApp (mkConst ``id [Level.succ Level.zero]) (mkConst ``Nat)
  withTransparency .default <| isDefEq f natId

/-- Normalize `fn` (`MidFn.fn` projections + `remapV4Fn id id`) and `List.map` `args` in
    `wpFnTerm` / `wpBlockTerm` goals so `matchRaiseFn?` and `unpackListPrefix` always fire
    without exponential `L2.raiseFn` / `Fact.resolveAlias` blowup. -/
private def normalizeFnAndArgsInGoal : TacticM Bool := withMainContext do
  let goal ← getMainGoal
  let some (ops, pre, rhs0) ← extractProgEntails? (← instantiateMVars (← goal.getType)) | return false
  let rhs := (← whnfR rhs0).consumeMData
  let (isFn, fnIdx, argsIdx, headConst, appArgs) ←
    if let some fa := matchApp? rhs ``wpFnTerm 11 then
      pure (true, 5, 10, ``wpFnTerm, fa)
    else if let some ba := matchApp? rhs ``wpBlockTerm 12 then
      pure (false, 5, 11, ``wpBlockTerm, ba)
    else
      return false
  let fn0 := appArgs[fnIdx]!
  let args0 := appArgs[argsIdx]!
  let mut curGoal := goal
  let mut curArgs := appArgs
  let mut changed := false
  if isFn then
    -- 1. Peel `MidFn.fn` projection on `wpFnTerm` entry (defeq). For `wpBlockTerm`, preserve
    --    the goal's `fn` term so loop induction hypotheses stay syntactically aligned while
    --    `reduceL2RaiseFnBlockProofSafe?` still peels `MidFn.fn` internally.
    let fnPeeled ← peelFnProjection fn0
    if fnPeeled != fn0 then
      curArgs := curArgs.set! fnIdx fnPeeled
      curGoal ← curGoal.change (mkEntailsExpr ops pre (mkAppN (mkConst headConst) curArgs))
      changed := true
    -- 2. Rewrite `remapV4Fn id id inner` to `inner` via `remapV4Fn_id` (propositional).
    let fnNow := curArgs[fnIdx]!
    if let some ra := matchApp? (← whnfR fnNow) ``remapV4Fn 3 then
      if (← isDefEqNatId ra[0]!) && (← isDefEqNatId ra[1]!) then
        let inner := ra[2]!
        let hRemapEq := mkApp (mkConst ``remapV4Fn_id) inner
        let eqTy ← mkEq fnNow inner
        if ← isDefEq (← inferType hRemapEq) eqTy then
          let newArgs := curArgs.set! fnIdx inner
          let newTy := mkEntailsExpr ops pre (mkAppN (mkConst headConst) newArgs)
          let mv ← mkFreshExprMVar newTy
          let motive ← withLocalDeclD `fnVar (mkConst ``V4Fn) fun fnVar =>
            mkLambdaFVars #[fnVar] (mkEntailsExpr ops pre (mkAppN (mkConst headConst) (curArgs.set! fnIdx fnVar)))
          let pf := mkApp6 (mkConst ``subst_arg) (mkConst ``V4Fn) motive fnNow inner hRemapEq mv
          if ← isDefEq (← inferType pf) (← curGoal.getType) then
            curGoal.assign pf
            curGoal := mv.mvarId!
            curArgs := newArgs
            changed := true
  -- 3. Reduce `List.map` in `args` (defeq).
  let argsW ← whnfR args0
  if argsW.isAppOfArity ``List.map 4 then
    let (elems, tail?) ← unpackListPrefix argsW
    if tail?.isNone then
      let newArgsList := packListPrefix (mkConst ``Val) elems none
      if newArgsList != args0 then
        curArgs := curArgs.set! argsIdx newArgsList
        curGoal ← curGoal.change (mkEntailsExpr ops pre (mkAppN (mkConst headConst) curArgs))
        changed := true
  if changed then
    replaceMainGoal [curGoal]
  return changed

/-- Run `reduceL2RaiseFnBlockProof?` with `maxRecDepth` raised to at least `65536` so 40–100+ op
    `L2.raiseFn` blocks reduce cleanly on block entry without per-file `set_option maxRecDepth`.
    Also peels `MidFn.fn` projections and handles `remapV4Fn symMap ccMap` wrappers linearly. -/
private def reduceL2RaiseFnBlockProofSafe? (fnExpr blkIdExpr : Expr) (isEntry : Bool) :
    MetaM (Option (Expr × Expr)) :=
  withOptions (fun o => maxRecDepth.set o (Nat.max (maxRecDepth.get o) 65536)) do
    let fnPeeled ← peelFnProjection fnExpr
    if let some ra := matchApp? (← whnfR fnPeeled) ``remapV4Fn 3 then
      let (symMap, ccMap, inner) := (ra[0]!, ra[1]!, ra[2]!)
      let innerBlkId := if isEntry then mkApp (mkConst ``V4Fn.entry) inner else blkIdExpr
      if let some (bInner, hInner) ← ProofLib.V4.Tactics.reduceL2RaiseFnBlockProof? inner innerBlkId isEntry then
        let hRemapped := mkAppN (mkConst ``remapV4Fn_blocks_getElem?_of_some)
          #[symMap, ccMap, inner, innerBlkId, bInner, hInner]
        let (paramsExpr, opsInner, termInner) ←
          if bInner.isAppOfArity ``V4Block.mk 3 then
            pure (bInner.getAppArgs[0]!, bInner.getAppArgs[1]!, bInner.getAppArgs[2]!)
          else
            pure (← whnfDefault (mkApp (mkConst ``V4Block.params) bInner),
                  ← whnfDefault (mkApp (mkConst ``V4Block.ops) bInner),
                  ← whnfDefault (mkApp (mkConst ``V4Block.term) bInner))
        let opsMapped ← evalRemapOpList (mkApp4 (mkConst ``List.map [Level.zero, Level.zero])
          (mkConst ``Op) (mkConst ``Op) (mkApp2 (mkConst ``remapOp) symMap ccMap) opsInner)
        let termMapped ← whnfDefault (mkApp3 (mkConst ``remapTerm) symMap ccMap termInner)
        let bOut := mkApp3 (mkConst ``V4Block.mk) paramsExpr opsMapped termMapped
        let expected ← mkEq
          (← mkAppM ``GetElem?.getElem? #[mkApp (mkConst ``V4Fn.blocks) fnExpr, blkIdExpr])
          (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``V4Block) bOut)
        if ← isDefEq (← inferType hRemapped) expected then
          return some (bOut, hRemapped)
    ProofLib.V4.Tactics.reduceL2RaiseFnBlockProof? fnPeeled blkIdExpr isEntry

/-- Fast `O(1)` `.erased` block/function entry (with linear `L2.raiseFn` block reduction) +
    `wpOps []` + `wpTerm.{ret,br,condBr}` stepper. -/
def runProgFastStep (allowBlockEnter : Bool := true) : TacticM Bool := withMainContext do
  let goal ← getMainGoal
  let some (ops, pre, rhs0) ← extractProgEntails? (← instantiateMVars (← goal.getType)) | return false
  let rhs ← whnfR rhs0
  if let some fa := matchApp? rhs ``wpFnTerm 11 then
    if (← whnfR fa[2]!).isConstOf ``LeakModel.erased then
      let (fn, args) := (fa[5]!, fa[10]!)
      if allowBlockEnter then
        let (argElems, tail?) ← unpackListPrefix args
        if tail?.isNone then
          let entryExpr := mkApp (mkConst ``V4Fn.entry) fn
          if let some (blk, hBlk) ← reduceL2RaiseFnBlockProofSafe? fn entryExpr true then
            let revArgs := packListPrefix (mkConst ``Val) argElems.reverse none
            let (opsExpr, termExpr) ←
              if blk.isAppOfArity ``V4Block.mk 3 then
                pure (blk.getAppArgs[1]!, blk.getAppArgs[2]!)
              else
                pure (← whnfDefault (mkApp (mkConst ``V4Block.ops) blk),
                      ← whnfDefault (mkApp (mkConst ``V4Block.term) blk))
            let jumpFn := mkAppN (mkConst ``wpBlockTerm)
              #[ops.propTy, fa[1]!, fa[2]!, fa[3]!, fa[4]!, fn, fa[6]!, fa[7]!, fa[8]!, fa[9]!]
            let kLam ← withLocalDeclD `env' valListTy fun env' =>
              mkLambdaFVars #[env'] (mkAppN (mkConst ``wpTerm)
                #[ops.propTy, fa[1]!, fa[2]!, fa[3]!, entryExpr, jumpFn, fa[7]!, fa[8]!, termExpr, env'])
            let nextWp := mkAppN (mkConst ``wpOps)
              #[ops.propTy, fa[1]!, fa[2]!, fa[3]!, fa[4]!, fa[6]!, fa[9]!, opsExpr, revArgs, kLam]
            let mv ← mkFreshExprMVar (mkEntailsExpr ops pre nextWp)
            goal.assign (mkAppN (mkConst ``wpFnTerm_enter_erased_eq)
              #[ops.propTy, fa[1]!, fa[3]!, fa[4]!, fn, fa[6]!, fa[7]!, fa[8]!, fa[9]!,
                args, revArgs, blk, pre, hBlk, ← mkEqRefl revArgs, mv])
            replaceMainGoal [mv.mvarId!]; return true
      let entry ← whnfDefault (mkApp (mkConst ``V4Fn.entry) fn)
      let nextWp := mkAppN (mkConst ``wpBlockTerm)
        #[ops.propTy, fa[1]!, fa[2]!, fa[3]!, fa[4]!, fn, fa[6]!, fa[7]!, fa[8]!, fa[9]!, entry, args]
      let mv ← mkFreshExprMVar (mkEntailsExpr ops pre nextWp)
      goal.assign mv; replaceMainGoal [mv.mvarId!]; return true
  if allowBlockEnter then
    if let some ba := matchApp? rhs ``wpBlockTerm 12 then
      if (← whnfR ba[2]!).isConstOf ``LeakModel.erased then
        let (fn, blkId, args) := (ba[5]!, ba[10]!, ba[11]!)
        let some blkIdx ← evalNatLit? blkId | return false
        let (argElems, tail?) ← unpackListPrefix args
        if tail?.isSome then return false
        let (blk, hBlk) ← do
          if let some (bOut, hL2) ← reduceL2RaiseFnBlockProofSafe? fn blkId false then
            pure (bOut, hL2)
          else
            let lookupW ← whnfDefault (← mkAppM ``GetElem?.getElem? #[mkApp (mkConst ``V4Fn.blocks) fn, mkNatLit blkIdx])
            let some someA := matchApp? lookupW ``Option.some 2 | return false
            pure (someA[1]!, ← mkEqRefl lookupW)
        let revArgs := packListPrefix (mkConst ``Val) argElems.reverse none
        let (opsExpr, termExpr) ←
          if blk.isAppOfArity ``V4Block.mk 3 then
            pure (blk.getAppArgs[1]!, blk.getAppArgs[2]!)
          else
            pure (← whnfDefault (mkApp (mkConst ``V4Block.ops) blk),
                  ← whnfDefault (mkApp (mkConst ``V4Block.term) blk))
        let jumpFn := mkAppN (mkConst ``wpBlockTerm)
          #[ops.propTy, ba[1]!, ba[2]!, ba[3]!, ba[4]!, fn, ba[6]!, ba[7]!, ba[8]!, ba[9]!]
        let kLam ← withLocalDeclD `env' valListTy fun env' =>
          mkLambdaFVars #[env'] (mkAppN (mkConst ``wpTerm)
            #[ops.propTy, ba[1]!, ba[2]!, ba[3]!, blkId, jumpFn, ba[7]!, ba[8]!, termExpr, env'])
        let nextWp := mkAppN (mkConst ``wpOps)
          #[ops.propTy, ba[1]!, ba[2]!, ba[3]!, ba[4]!, ba[6]!, ba[9]!, opsExpr, revArgs, kLam]
        let mv ← mkFreshExprMVar (mkEntailsExpr ops pre nextWp)
        goal.assign (mkAppN (mkConst ``wpBlockTerm_enter_erased_eq)
          #[ops.propTy, ba[1]!, ba[3]!, ba[4]!, fn, ba[6]!, ba[7]!, ba[8]!, ba[9]!,
            blkId, args, revArgs, blk, pre, hBlk, ← mkEqRefl revArgs, mv])
        replaceMainGoal [mv.mvarId!]; return true
  if let some wa := matchApp? rhs ``wpOps 10 then
    if (← whnfR wa[2]!).isConstOf ``LeakModel.erased && (matchApp? (← whnfR wa[7]!) ``List.nil 1).isSome then
      let mv ← mkFreshExprMVar (mkEntailsExpr ops pre (Expr.beta wa[9]! #[wa[8]!]))
      goal.assign (mkAppN (mkConst ``wpOps_nil_erased)
        #[ops.propTy, wa[1]!, wa[3]!, wa[4]!, wa[5]!, wa[6]!, wa[8]!, wa[9]!, pre, mv])
      replaceMainGoal [mv.mvarId!]; return true
  if let some ta := matchApp? rhs ``wpTerm 10 then
    if (← whnfR ta[2]!).isConstOf ``LeakModel.erased then
      let (termW, env) := (← whnfR ta[8]!, ta[9]!)
      if let some ra := matchApp? termW ``Term.ret 1 then
        if let some (vals, hVals) ← evalEnvGetListFast? env ra[0]! then
          let postBeta ← Lean.Core.betaReduce (Expr.beta ta[6]! #[vals])
          let mv ← mkFreshExprMVar (mkEntailsExpr ops pre postBeta)
          let hPost ← mkSubstArgPf (mkApp2 (mkConst ``envGetList) env ra[0]!) vals hVals mv fun vs =>
            pure (mkEntailsExpr ops pre (mkApp ta[6]! vs))
          goal.assign (mkAppN (mkConst ``wpTerm_ret_erased)
            #[ops.propTy, ta[1]!, ta[3]!, ta[4]!, ta[5]!, ta[6]!, ta[7]!, ra[0]!, env, pre, hPost])
          replaceMainGoal [mv.mvarId!]; return true
      if let some ba := matchApp? termW ``Term.br 2 then
        if let some (vals, hVals) ← evalEnvGetListFast? env ba[1]! then
          let mv ← mkFreshExprMVar (mkEntailsExpr ops pre (Expr.beta ta[5]! #[ba[0]!, vals]))
          let hJump ← mkSubstArgPf (mkApp2 (mkConst ``envGetList) env ba[1]!) vals hVals mv fun vs =>
            pure (mkEntailsExpr ops pre (mkApp2 ta[5]! ba[0]! vs))
          goal.assign (mkAppN (mkConst ``wpTerm_br_erased)
            #[ops.propTy, ta[1]!, ta[3]!, ta[4]!, ta[5]!, ta[6]!, ta[7]!, ba[0]!, ba[1]!, env, pre, hJump])
          replaceMainGoal [mv.mvarId!]; return true
      if let some ca := matchApp? termW ``Term.condBr 5 then
        let some cIdx ← evalNatLit? ca[0]! | return false
        let (elems, tail?) ← unpackListPrefix env
        if tail?.isSome && cIdx ≥ elems.length then return false
        let some cond ← extractBoolVal? ((elems[cIdx]?).getD defaultValExpr) | return false
        let hCond ← do
          let fast? ← if cIdx == 0 then
            pure ((matchApp? (← whnfR env) ``List.cons 3).map (mkApp2 (mkConst ``envGet_zero_asBool) cond ·[2]!))
          else pure none
          match fast? with
          | some pf => pure pf
          | none =>
              let (_, hGet) ← evalEnvGetPf env ca[0]!
              mkEqTrans (← mkAppM ``congrArg #[mkConst ``Val.asBool, hGet]) (mkApp (mkConst ``val_asBool_bool) cond)
        let condW := cond.consumeMData
        if condW.isConstOf ``Bool.true || condW.isConstOf ``Bool.false then
          let isT := condW.isConstOf ``Bool.true
          let (tgt, argVs, lem) := if isT then (ca[1]!, ca[2]!, ``wpTerm_condBr_true_erased)
            else (ca[3]!, ca[4]!, ``wpTerm_condBr_false_erased)
          if let some (vals, hVs) ← evalEnvGetListFast? env argVs then
            let mv ← mkFreshExprMVar (mkEntailsExpr ops pre (Expr.beta ta[5]! #[tgt, vals]))
            let hNext ← mkSubstArgPf (mkApp2 (mkConst ``envGetList) env argVs) vals hVs mv fun vs =>
              pure (mkEntailsExpr ops pre (mkApp2 ta[5]! tgt vs))
            goal.assign (mkAppN (mkConst lem)
              #[ops.propTy, ta[1]!, ta[3]!, ta[4]!, ta[5]!, ta[6]!, ta[7]!,
                ca[0]!, ca[1]!, ca[2]!, ca[3]!, ca[4]!, env, pre, hCond, hNext])
            replaceMainGoal [mv.mvarId!]; return true
        if let (some (tVals, hT), some (fVals, hF)) :=
            (← evalEnvGetListFast? env ca[2]!, ← evalEnvGetListFast? env ca[4]!) then
          let (tNext, fNext) := (Expr.beta ta[5]! #[ca[1]!, tVals], Expr.beta ta[5]! #[ca[3]!, fVals])
          let eqCond := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkConst ``Bool) cond (mkConst ``Bool.true)
          let decInst := mkApp2 (mkConst ``instDecidableEqBool) cond (mkConst ``Bool.true)
          let mv ← mkFreshExprMVar (mkEntailsExpr ops pre (mkApp5 (mkConst ``ite [Level.succ Level.zero]) ops.propTy eqCond decInst tNext fNext))
          goal.assign (mkAppN (mkConst ``wpTerm_condBr_erased_eq)
            #[ops.propTy, ta[1]!, ta[3]!, ta[4]!, ca[1]!, ca[3]!, ta[5]!, ta[6]!, ta[7]!,
              ca[0]!, ca[2]!, ca[4]!, env, tVals, fVals, cond, decInst, pre, tNext, fNext,
              hCond, hT, hF, ← mkEqRefl tNext, ← mkEqRefl fNext, mv])
          replaceMainGoal [mv.mvarId!]; return true
      if let some sw := matchApp? termW ``Term.switch 3 then
        let some sIdx ← evalNatLit? sw[0]! | return false
        let (elems, tail?) ← unpackListPrefix env
        if tail?.isSome && sIdx ≥ elems.length then return false
        let scrutVal := (elems[sIdx]?).getD defaultValExpr
        let idxOpt? : Option Nat ← do
          let vW ← whnfR scrutVal
          if let some ia := matchApp? vW ``Val.int 2 then
            if let some (_, k) ← extractBvLit? ia[1]! then
              if k < 2 ^ 16 then pure (some k) else pure none
            else pure none
          else pure none
        if let some idxVal := idxOpt? then
          let idxExpr := mkNatLit idxVal
          let (_, hGet) ← evalEnvGetPf env sw[0]!
          let scrutNat := mkApp (mkConst ``Val.asNat) scrutVal
          let hAsNatEq ← mkEqRefl idxExpr
          if ← isDefEq (← inferType hAsNatEq) (← mkEq scrutNat idxExpr) then
            let hScrut ← mkEqTrans (← mkAppM ``congrArg #[mkConst ``Val.asNat, hGet]) hAsNatEq
            let defThunk := Expr.lam `_ (mkConst ``Unit) sw[2]! .default
            let armLookup ← whnfDefault (← mkAppM ``HOrElse.hOrElse
              #[← mkAppM ``GetElem?.getElem? #[sw[1]!, idxExpr], defThunk])
            if let some someA := matchApp? armLookup ``Option.some 2 then
              if let some pairA := matchApp? (← whnfDefault someA[1]!) ``Prod.mk 4 then
                let (tgt, argVs) := (pairA[2]!, pairA[3]!)
                if let some (vals, hVals) ← evalEnvGetListFast? env argVs then
                  let mv ← mkFreshExprMVar (mkEntailsExpr ops pre (Expr.beta ta[5]! #[tgt, vals]))
                  let hTarget := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (← inferType armLookup) armLookup
                  goal.assign (mkAppN (mkConst ``wpTerm_switch_erased)
                    #[ops.propTy, ta[1]!, ta[3]!, ta[4]!, ta[5]!, ta[6]!, ta[7]!,
                      sw[0]!, sw[1]!, sw[2]!, env, pre, idxExpr, tgt, argVs, vals,
                      hScrut, hTarget, hVals, mv])
                  replaceMainGoal [mv.mvarId!]; return true
  return false

structure ErasedLoadSite where
  goal : MVarId
  target : Expr
  ops : IpmOps
  pre : Expr
  wa : Array Expr
  memW : Expr
  addrVar : Expr
  rest : Expr
  addrExpr : Expr
  hGetAs64 : Expr

def extractErasedLoad? (onlyW8 : Bool := false) : TacticM (Option ErasedLoadSite) := withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some (ops, pre, rhs) ← extractProgEntails? target | return none
  let some wa := matchApp? (← whnfR rhs) ``wpOps 10 | return none
  if !(← whnfR wa[2]!).isConstOf ``LeakModel.erased then return none
  let some (opHead, rest) ← matchOpCons? wa[7]! | return none
  let some la := matchApp? (← whnfR opHead) ``Op.load 2 | return none
  if onlyW8 && !(← whnfR la[0]!).isConstOf ``MemW.w8 then return none
  let (memW, addrVar, env) := (la[0]!, la[1]!, wa[8]!)
  let some addrIdx ← evalNatLit? addrVar | return none
  let (elems, tail?) ← unpackListPrefix env
  if tail?.isSome && addrIdx ≥ elems.length then return none
  let (_, hGet) ← evalEnvGetPf env addrVar
  let some addrExpr ← extractInt64Val? ((elems[addrIdx]?).getD defaultValExpr) | return none
  let hGetAs64 ← mkEqTrans (← mkAppM ``congrArg #[mkConst ``Val.as64, hGet]) (mkApp (mkConst ``val_as64_int) addrExpr)
  return some { goal, target, ops, pre, wa, memW, addrVar, rest, addrExpr, hGetAs64 }

private def bv64Mod : Nat := 1 <<< 64

/-- Decompose `base ± k1#64 ± k2#64 ± ...` into `(root, sumOfOffsets mod 2^64, didWrap)`, where
    `didWrap = true` iff an addition wrapped modulo `2^64` (e.g. `(ab 0 + 1840#64) + (-32)#64`)
    or a subtraction reduced a non-zero inner offset (e.g. `(ab 0 + 1840#64) - 32#64`). -/
private partial def peelBv64ConstOffsetWrapped (e : Expr) : MetaM (Expr × Nat × Bool) := do
  let eC := e.consumeMData
  if let some addA := matchApp? eC ``HAdd.hAdd 6 then
    if let some (_, kOff) ← extractBvLit? addA[5]! then
      let (root, rest, w) ← peelBv64ConstOffsetWrapped addA[4]!
      let sum := rest + kOff
      return (root, sum % bv64Mod, w || sum ≥ bv64Mod)
    if let some ofn := matchApp? addA[5]!.consumeMData ``BitVec.ofNat 2 then
      if let some kOff ← evalNatLit? ofn[1]! then
        let (root, rest, w) ← peelBv64ConstOffsetWrapped addA[4]!
        let sum := rest + kOff
        return (root, sum % bv64Mod, w || sum ≥ bv64Mod)
  if let some subA := matchApp? eC ``HSub.hSub 6 then
    if let some (_, kOff) ← extractBvLit? subA[5]! then
      let (root, rest, w) ← peelBv64ConstOffsetWrapped subA[4]!
      if rest > 0 || w then
        return (root, (rest + (bv64Mod - (kOff % bv64Mod))) % bv64Mod, true)
    if let some ofn := matchApp? subA[5]!.consumeMData ``BitVec.ofNat 2 then
      if let some kOff ← evalNatLit? ofn[1]! then
        let (root, rest, w) ← peelBv64ConstOffsetWrapped subA[4]!
        if rest > 0 || w then
          return (root, (rest + (bv64Mod - (kOff % bv64Mod))) % bv64Mod, true)
  return (eC, 0, false)

/-- Decompose `base ± k1#64 ± k2#64 ± ...` into `(root, sumOfOffsets mod 2^64)`. -/
private def peelBv64ConstOffset (e : Expr) : MetaM (Expr × Nat) := do
  let (root, off, _) ← peelBv64ConstOffsetWrapped e
  return (root, off)

/-- Fast `< 1 ms` `BitVec 64` equality bridge: returns `some none` when `lhs` and `rhs` are
    reducibly defeq, `some (some pf)` when `AtomSep.BV.Addr.tryCloseBvAffineEq?` closes
    `lhs = rhs`, and `none` otherwise. -/
private def proveBv64EqBridgeFast? (lhs rhs : Expr) : MetaM (Option (Option Expr)) := do
  if ← withTransparency .reducible <| isDefEq lhs rhs then
    return some none
  let eqTy ← mkEq lhs rhs
  let mv ← mkFreshExprMVar (some eqTy)
  if ← AtomSep.BV.Addr.tryCloseBvAffineEq? mv.mvarId! then
    return some (some (← instantiateMVars mv))
  return none

/-- Compose `hBase : lhs0 = mid` with an optional equality bridge `mid = target`. -/
private def composeEqBridge (hBase : Expr) (bridge? : Option Expr) : MetaM Expr :=
  match bridge? with
  | none => pure hBase
  | some hEq => mkEqTrans hBase hEq

/-- Prove a `BitVec 64` address equality using only bitvector arithmetic and local `List.length`
    hypotheses (never `simp only [*]`, which can diverge on non-terminating local equalities). -/
private def proveBv64AddrEq? (lhs rhs : Expr) : TacticM (Option Expr) := do
  let eqTy ← mkEq lhs rhs
  let mv ← mkFreshExprMVar (some eqTy)
  let mut lenHyps : Array Ident := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    if let some (_, l, _) := decl.type.eq? then
      if (matchApp? l ``List.length 2).isSome then
        lenHyps := lenHyps.push (mkIdent decl.userName)
  let ok ← if lenHyps.isEmpty then
    tryCloseGoalWith mv.mvarId! (← `(tactic| first
      | rfl
      | (simp only [List.length_append, List.length_drop, List.length_take, List.length_cons,
          List.length_nil, List.length_replicate, ProofLib.V4.Val.encodeLE_length, ProofLib.V4.MemW.bytes,
          BitVec.add_assoc, ← BitVec.ofNat_add];
          first | rfl | bv_omega)
      | bv_omega))
  else
    let args : Array (TSyntax `Lean.Parser.Tactic.simpLemma) ← lenHyps.mapM fun id =>
      `(Lean.Parser.Tactic.simpLemma| $id:ident)
    tryCloseGoalWith mv.mvarId! (← `(tactic| first
      | rfl
      | (simp only [$args,*, List.length_append, List.length_drop, List.length_take, List.length_cons,
          List.length_nil, List.length_replicate, ProofLib.V4.Val.encodeLE_length, ProofLib.V4.MemW.bytes,
          BitVec.add_assoc, ← BitVec.ofNat_add];
          first | rfl | bv_omega)
      | bv_omega))
  if ok then
    return some (← instantiateMVars mv)
  return none

/-- Prove a `Nat` side condition using local hypotheses and `omega` / `decide`. -/
private def proveNatProp? (propTy : Expr) : TacticM (Option Expr) := do
  let mv ← mkFreshExprMVar (some propTy)
  if ← tryCloseGoalWith mv.mvarId! (← `(tactic| first
      | omega
      | decide
      | (simp only [ProofLib.V4.MemW.bytes, List.length_append, List.length_drop, List.length_take,
          List.length_cons, List.length_nil, List.length_replicate, ProofLib.V4.Val.encodeLE_length] at *; omega))) then
    return some (← instantiateMVars mv)
  return none

/-- Pull two distinct atoms `a1, a2` out of `pre`: `pre = a1 ∗ (a2 ∗ frame)`. -/
private def buildSepPullTwoExact? (ops : IpmOps) (pre a1 a2 : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let some (rem1, h1) ← buildSepPullExact? ops pre a1 | return none
  let some (frame, h2) ← buildSepPullExact? ops rem1 a2 | return none
  let sepFn := mkApp2 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic
  let hPull ← mkEqTrans h1 (← mkAppM ``congrArg #[mkApp sepFn a1, h2])
  return some (frame, hPull)

/-- Evaluate `MemW.bytes` for concrete memory widths so generated lengths/offsets are concrete `Nat` literals. -/
private def evalMemWBytes? (memW : Expr) : MetaM (Option Nat) := do
  match (← whnfR memW).constName? with
  | some ``MemW.w8 => return some 1
  | some ``MemW.w16 => return some 2
  | some ``MemW.w32 => return some 4
  | some ``MemW.w64 => return some 8
  | some ``MemW.w128 => return some 16
  | _ => return none

/-- Reduce `a - b` or `a + b` to a `Nat` literal when both operands are concrete `Nat` literals. -/
private def mkNatSubNorm (a b : Expr) : MetaM Expr := do
  if let (some na, some nb) := (← evalNatLit? a, ← evalNatLit? b) then
    return mkNatLit (na - nb)
  mkAppM ``HSub.hSub #[a, b]

/-- Pure syntactic match of a direct `ptsTo addr dq bs` atom (zero unfolding / `whnf`). -/
private def matchPtsToDirect? (ops : IpmOps) (e : Expr) : Option (Expr × Expr × Expr) :=
  let x := e.consumeMData
  let args := x.getAppArgs
  if matchesHead ops.ptsToHead? ``IpmLogic.ptsTo 12 x && args.size ≥ 3 then
    some (args[args.size - 3]!, args[args.size - 2]!, args[args.size - 1]!)
  else
    none

/-- Step a leading `Op.load` against an exact `ptsToUninit a w.bytes` or the prefix of a larger
    `ptsToUninit a uLen` (`w.bytes ≤ uLen`) in the LHS, preserving concrete `⊢` and automatically
    introducing the materialized byte list and its length hypothesis. -/
def runProgLoadUninit (site? : Option ErasedLoadSite := none) : TacticM Bool := withMainContext do
  let some s ← (match site? with | some s => pure (some s) | none => extractErasedLoad?) | return false
  let atoms := flattenSepConj s.ops s.pre
  let mut uninitAtoms : Array (Expr × Expr × Expr × Expr × Nat) := #[]
  for atom in atoms do
    if let some (uAddr, uLen) := matchPtsToUninit? s.ops atom then
      let (uRoot, uOff) ← peelBv64ConstOffset uAddr
      uninitAtoms := uninitAtoms.push (atom, uAddr, uLen, uRoot, uOff)
  if uninitAtoms.isEmpty then return false
  let (addrRoot, addrOff) ← peelBv64ConstOffset s.addrExpr
  let (arch, envCtx, cfg, ab, onExit, env, k) := (s.wa[1]!, s.wa[3]!, s.wa[4]!, s.wa[5]!, s.wa[6]!, s.wa[8]!, s.wa[9]!)
  let wBytesNat? ← evalMemWBytes? s.memW
  let wBytes := match wBytesNat? with
    | some n => mkNatLit n
    | none => mkApp (mkConst ``MemW.bytes) s.memW
  let bv8Ty := mkApp (mkConst ``BitVec) (mkNatLit 8)
  -- Pass 1: exact `ptsToUninit a w.bytes`
  for (atom, uAddr, uLen, uRoot, uOff) in uninitAtoms do
    if uOff != addrOff then continue
    if ← (withTransparency .reducible <| isDefEq uRoot addrRoot) <&&>
         (withTransparency .reducible <| isDefEq uAddr s.addrExpr) <&&>
         (withTransparency .default <| isDefEq uLen wBytes) then
      if let some (frame, hPull) ← buildSepPullExact? s.ops s.pre atom then
        let contTy ← withLocalDeclD `bs (mkApp (mkConst ``List [Level.zero]) bv8Ty) fun bs => do
          let lenEq ← mkEq (mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty bs) wBytes
          let pts := match s.ops.ptsToFn? with
            | some fn => mkApp3 fn uAddr (mkConst ``Dfrac.full) bs
            | none => mkApp5 (mkConst ``IpmLogic.ptsTo) s.ops.propTy s.ops.logic uAddr (mkConst ``Dfrac.full) bs
          let lhs' := mkSepConjExpr s.ops pts (← denormalizeIpmExpr s.ops frame)
          let env' := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Val) (mkApp2 (mkConst ``Val.decodeLE) s.memW bs) env
          let rhs' := mkApp10 (mkConst ``wpOps) s.ops.propTy arch (mkConst ``LeakModel.erased) envCtx cfg ab onExit s.rest env' k
          mkForallFVars #[bs] (← mkArrow lenEq (mkEntailsExpr s.ops lhs' rhs'))
        let contGoal ← mkFreshExprSyntheticOpaqueMVar contTy `uninit_load
        s.goal.assign (← mkAppOptM ``wpOps_load_uninit_pulled_erased
          #[none, some arch, some envCtx, some cfg, some ab, some onExit, some s.memW, some s.addrVar,
            some s.rest, some env, some k, some s.pre, some frame, some uAddr, some hPull, some s.hGetAs64, some contGoal])
        let (_, mvarId') ← contGoal.mvarId!.introN 2
        replaceMainGoal [mvarId']; restoreConcreteEntailsGoal; return true
  -- Pass 2: prefix of strictly larger `ptsToUninit a uLen` (`w.bytes < uLen`)
  for (atom, uAddr, uLen, uRoot, uOff) in uninitAtoms do
    if uOff != addrOff then continue
    if ← withTransparency .default <| isDefEq uLen wBytes then continue
    if !(← withTransparency .reducible <| isDefEq uRoot addrRoot) then continue
    if let some hAddrEq ← proveBv64AddrEq? s.addrExpr uAddr then
      if let some hBound ← proveNatProp? (← mkAppM ``LE.le #[wBytes, uLen]) then
        if let some (frame, hPull) ← buildSepPullExact? s.ops s.pre atom then
          let hAddr ← mkEqTrans s.hGetAs64 hAddrEq
          let remAddr ← mkAppM ``HAdd.hAdd #[uAddr, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) wBytes]
          let remLen ← mkNatSubNorm uLen wBytes
          let mkUninit (ad ln : Expr) := match s.ops.ptsToUninitFn? with
            | some fn => mkApp2 fn ad ln
            | none => mkApp4 (mkConst ``IpmLogic.ptsToUninit) s.ops.propTy s.ops.logic ad ln
          let contTy ← withLocalDeclD `bs (mkApp (mkConst ``List [Level.zero]) bv8Ty) fun bs => do
            let lenEq ← mkEq (mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty bs) wBytes
            let pts := match s.ops.ptsToFn? with
              | some fn => mkApp3 fn uAddr (mkConst ``Dfrac.full) bs
              | none => mkApp5 (mkConst ``IpmLogic.ptsTo) s.ops.propTy s.ops.logic uAddr (mkConst ``Dfrac.full) bs
            let lhs' := mkSepConjExpr s.ops pts (mkSepConjExpr s.ops (mkUninit remAddr remLen) (← denormalizeIpmExpr s.ops frame))
            let env' := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Val) (mkApp2 (mkConst ``Val.decodeLE) s.memW bs) env
            let rhs' := mkApp10 (mkConst ``wpOps) s.ops.propTy arch (mkConst ``LeakModel.erased) envCtx cfg ab onExit s.rest env' k
            mkForallFVars #[bs] (← mkArrow lenEq (mkEntailsExpr s.ops lhs' rhs'))
          let contGoal ← mkFreshExprSyntheticOpaqueMVar contTy `uninit_load
          s.goal.assign (← mkAppOptM ``wpOps_load_uninit_prefix_pulled_erased
            #[none, some arch, some envCtx, some cfg, some ab, some onExit, some s.memW, some s.addrVar,
              some s.rest, some env, some k, some s.pre, some frame, some uAddr, some uLen,
              some hPull, some hAddr, some hBound, some contGoal])
          let (_, mvarId') ← contGoal.mvarId!.introN 2
          replaceMainGoal [mvarId']; restoreConcreteEntailsGoal; return true
  return false

/-- Step a leading `Op.load` straddling adjacent initialized `ptsTo pBase .full bsInit` and
    uninitialized `ptsToUninit uBase uLen` regions (in either order), materializing only the
    needed uninitialized bytes, merging the contiguous initialized region, and automatically
    introducing the materialized byte list and its length hypothesis. -/
def runProgLoadMixed (site? : Option ErasedLoadSite := none) : TacticM Bool := withMainContext do
  let some s ← (match site? with | some s => pure (some s) | none => extractErasedLoad?) | return false
  let atoms := flattenSepConj s.ops s.pre
  -- Fast syntactic scan for `ptsToUninit` and direct full `ptsTo` (zero `whnf` / `isDefEq`).
  let mut uninitAtoms : Array (Expr × Expr × Expr × Expr × Nat) := #[]
  let mut ptsAtoms : Array (Expr × Expr × Expr × Expr × Nat) := #[]
  for atom in atoms do
    if let some (uBase, uLen) := matchPtsToUninit? s.ops atom then
      let (uRoot, uOff) ← peelBv64ConstOffset uBase
      uninitAtoms := uninitAtoms.push (atom, uBase, uLen, uRoot, uOff)
    else if let some (pBase, dq, bs) := matchPtsToDirect? s.ops atom then
      if dq.consumeMData.isConstOf ``Dfrac.full then
        let (pRoot, pOff) ← peelBv64ConstOffset pBase
        ptsAtoms := ptsAtoms.push (atom, pBase, bs, pRoot, pOff)
  if ptsAtoms.isEmpty || uninitAtoms.isEmpty then return false
  let (addrRoot, addrOff) ← peelBv64ConstOffset s.addrExpr
  let (arch, envCtx, cfg, ab, onExit, env, k) := (s.wa[1]!, s.wa[3]!, s.wa[4]!, s.wa[5]!, s.wa[6]!, s.wa[8]!, s.wa[9]!)
  let wBytesNat? ← evalMemWBytes? s.memW
  let wBytes := match wBytesNat? with
    | some n => mkNatLit n
    | none => mkApp (mkConst ``MemW.bytes) s.memW
  let bv8Ty := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let listBv8Ty := mkApp (mkConst ``List [Level.zero]) bv8Ty
  let mkPts (ad bs : Expr) := match s.ops.ptsToFn? with
    | some fn => mkApp3 fn ad (mkConst ``Dfrac.full) bs
    | none => mkApp5 (mkConst ``IpmLogic.ptsTo) s.ops.propTy s.ops.logic ad (mkConst ``Dfrac.full) bs
  let mkUninit (ad ln : Expr) := match s.ops.ptsToUninitFn? with
    | some fn => mkApp2 fn ad ln
    | none => mkApp4 (mkConst ``IpmLogic.ptsToUninit) s.ops.propTy s.ops.logic ad ln
  -- Case 1: `ptsTo pBase .full bsInit` followed by adjacent `ptsToUninit uBase uLen`
  for (atomPts, pBase, bsInit, pRoot, pOff) in ptsAtoms do
    if pOff > addrOff then continue
    let initOffNat := addrOff - pOff
    for (atomU, uBase, uLen, uRoot, uOff) in uninitAtoms do
      if uOff < pOff then continue
      let uOffFromP := uOff - pOff
      if let some wN := wBytesNat? then
        if !(initOffNat < uOffFromP && uOffFromP < initOffNat + wN) then continue
      if !(← withTransparency .reducible <| isDefEq pRoot addrRoot) then continue
      if !(← withTransparency .reducible <| isDefEq pRoot uRoot) then continue
      let initOff := mkNatLit initOffNat
      let bsLen := mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty bsInit
      let offPlusW ← mkAppM ``HAdd.hAdd #[initOff, wBytes]
      let needU ← mkAppM ``HSub.hSub #[offPlusW, bsLen]
      let expectedU ← mkAppM ``HAdd.hAdd #[pBase, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) bsLen]
      let some hU ← proveBv64AddrEq? uBase expectedU | continue
      let expectedAddr ← mkAppM ``HAdd.hAdd #[pBase, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) initOff]
      let some hAddrStep ← proveBv64AddrEq? s.addrExpr expectedAddr | continue
      let some hOff ← proveNatProp? (← mkAppM ``LE.le #[initOff, bsLen]) | continue
      let some hOverlap ← proveNatProp? (← mkAppM ``LE.le #[bsLen, offPlusW]) | continue
      let some hNeed ← proveNatProp? (← mkAppM ``LE.le #[needU, uLen]) | continue
      let some (frame, hPull) ← buildSepPullTwoExact? s.ops s.pre atomPts atomU | continue
      let hAddr ← mkEqTrans s.hGetAs64 hAddrStep
      let frameClean ← denormalizeIpmExpr s.ops frame
      if let some hExact ← proveNatProp? (← mkEq needU uLen) then
        let contTy ← withLocalDeclD `bsU listBv8Ty fun bsU => do
          let lenEq ← mkEq (mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty bsU) uLen
          let merged ← mkAppM ``HAppend.hAppend #[bsInit, bsU]
          let slice ← mkAppM ``HAppend.hAppend #[mkApp3 (mkConst ``List.drop [Level.zero]) bv8Ty initOff bsInit, bsU]
          let lhs' := mkSepConjExpr s.ops (mkPts pBase merged) frameClean
          let env' := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Val) (mkApp2 (mkConst ``Val.decodeLE) s.memW slice) env
          let rhs' := mkApp10 (mkConst ``wpOps) s.ops.propTy arch (mkConst ``LeakModel.erased) envCtx cfg ab onExit s.rest env' k
          mkForallFVars #[bsU] (← mkArrow lenEq (mkEntailsExpr s.ops lhs' rhs'))
        let contGoal ← mkFreshExprSyntheticOpaqueMVar contTy `mixed_load
        s.goal.assign (← mkAppOptM ``wpOps_load_mixed_ptsTo_uninit_exact_pulled_erased
          #[none, some arch, some envCtx, some cfg, some ab, some onExit, some s.memW, some s.addrVar,
            some s.rest, some env, some k, some s.pre, some frame, some pBase, some uBase, some bsInit,
            some initOff, some uLen, some hPull, some hU, some hAddr, some hOff, some hOverlap, some hExact, some contGoal])
        let (_, mvarId') ← contGoal.mvarId!.introN 2
        replaceMainGoal [mvarId']; restoreConcreteEntailsGoal; return true
      else
        let remAddr ← mkAppM ``HAdd.hAdd #[uBase, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) needU]
        let remLen ← mkAppM ``HSub.hSub #[uLen, needU]
        let contTy ← withLocalDeclD `bsU listBv8Ty fun bsU => do
          let lenEq ← mkEq (mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty bsU) needU
          let merged ← mkAppM ``HAppend.hAppend #[bsInit, bsU]
          let slice ← mkAppM ``HAppend.hAppend #[mkApp3 (mkConst ``List.drop [Level.zero]) bv8Ty initOff bsInit, bsU]
          let lhs' := mkSepConjExpr s.ops (mkPts pBase merged) (mkSepConjExpr s.ops (mkUninit remAddr remLen) frameClean)
          let env' := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Val) (mkApp2 (mkConst ``Val.decodeLE) s.memW slice) env
          let rhs' := mkApp10 (mkConst ``wpOps) s.ops.propTy arch (mkConst ``LeakModel.erased) envCtx cfg ab onExit s.rest env' k
          mkForallFVars #[bsU] (← mkArrow lenEq (mkEntailsExpr s.ops lhs' rhs'))
        let contGoal ← mkFreshExprSyntheticOpaqueMVar contTy `mixed_load
        s.goal.assign (← mkAppOptM ``wpOps_load_mixed_ptsTo_uninit_pulled_erased
          #[none, some arch, some envCtx, some cfg, some ab, some onExit, some s.memW, some s.addrVar,
            some s.rest, some env, some k, some s.pre, some frame, some pBase, some uBase, some bsInit,
            some initOff, some uLen, some hPull, some hU, some hAddr, some hOff, some hOverlap, some hNeed, some contGoal])
        let (_, mvarId') ← contGoal.mvarId!.introN 2
        replaceMainGoal [mvarId']; restoreConcreteEntailsGoal; return true
  -- Case 2: `ptsToUninit uBase uLen` followed by adjacent `ptsTo pBase .full bsInit`
  for (atomU, uBase, uLen, uRoot, uOff) in uninitAtoms do
    if uOff > addrOff then continue
    let uOffNat := addrOff - uOff
    for (atomPts, pBase, bsInit, pRoot, pOff) in ptsAtoms do
      if pOff < uOff then continue
      let pOffFromU := pOff - uOff
      if let some wN := wBytesNat? then
        if !(uOffNat < pOffFromU && pOffFromU < uOffNat + wN) then continue
      if !(← withTransparency .reducible <| isDefEq uRoot addrRoot) then continue
      if !(← withTransparency .reducible <| isDefEq uRoot pRoot) then continue
      let uOffExpr := mkNatLit uOffNat
      let offPlusW ← mkAppM ``HAdd.hAdd #[uOffExpr, wBytes]
      let needU ← mkNatSubNorm uLen uOffExpr
      let takeLen ← mkNatSubNorm wBytes needU
      let bsLen := mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty bsInit
      let expectedP ← mkAppM ``HAdd.hAdd #[uBase, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) uLen]
      let some hP ← proveBv64AddrEq? pBase expectedP | continue
      let some hOff ← proveNatProp? (← mkAppM ``LE.le #[uOffExpr, uLen]) | continue
      let some hOverlap ← proveNatProp? (← mkAppM ``LE.le #[uLen, offPlusW]) | continue
      let some hNeed ← proveNatProp? (← mkAppM ``LE.le #[offPlusW, ← mkAppM ``HAdd.hAdd #[uLen, bsLen]]) | continue
      let some (frame, hPull) ← buildSepPullTwoExact? s.ops s.pre atomU atomPts | continue
      let frameClean ← denormalizeIpmExpr s.ops frame
      if uOffNat == 0 then
        let some hAddrStep ← proveBv64AddrEq? s.addrExpr uBase | continue
        let hAddr ← mkEqTrans s.hGetAs64 hAddrStep
        let some hOverlap0 ← proveNatProp? (← mkAppM ``LE.le #[uLen, wBytes]) | continue
        let some hNeed0 ← proveNatProp? (← mkAppM ``LE.le #[wBytes, ← mkAppM ``HAdd.hAdd #[uLen, bsLen]]) | continue
        let takeLen0 ← mkNatSubNorm wBytes uLen
        let contTy ← withLocalDeclD `bsU listBv8Ty fun bsU => do
          let lenEq ← mkEq (mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty bsU) uLen
          let merged ← mkAppM ``HAppend.hAppend #[bsU, bsInit]
          let slice ← mkAppM ``HAppend.hAppend #[bsU, mkApp3 (mkConst ``List.take [Level.zero]) bv8Ty takeLen0 bsInit]
          let lhs' := mkSepConjExpr s.ops (mkPts uBase merged) frameClean
          let env' := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Val) (mkApp2 (mkConst ``Val.decodeLE) s.memW slice) env
          let rhs' := mkApp10 (mkConst ``wpOps) s.ops.propTy arch (mkConst ``LeakModel.erased) envCtx cfg ab onExit s.rest env' k
          mkForallFVars #[bsU] (← mkArrow lenEq (mkEntailsExpr s.ops lhs' rhs'))
        let contGoal ← mkFreshExprSyntheticOpaqueMVar contTy `mixed_load
        s.goal.assign (← mkAppOptM ``wpOps_load_mixed_uninit_ptsTo_exact_pulled_erased
          #[none, some arch, some envCtx, some cfg, some ab, some onExit, some s.memW, some s.addrVar,
            some s.rest, some env, some k, some s.pre, some frame, some uBase, some pBase, some uLen,
            some bsInit, some hPull, some hP, some hAddr, some hOverlap0, some hNeed0, some contGoal])
        let (_, mvarId') ← contGoal.mvarId!.introN 2
        replaceMainGoal [mvarId']; restoreConcreteEntailsGoal; return true
      else
        let expectedAddr ← mkAppM ``HAdd.hAdd #[uBase, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) uOffExpr]
        let some hAddrStep ← proveBv64AddrEq? s.addrExpr expectedAddr | continue
        let hAddr ← mkEqTrans s.hGetAs64 hAddrStep
        let contTy ← withLocalDeclD `bsU listBv8Ty fun bsU => do
          let lenEq ← mkEq (mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty bsU) needU
          let merged ← mkAppM ``HAppend.hAppend #[bsU, bsInit]
          let slice ← mkAppM ``HAppend.hAppend #[bsU, mkApp3 (mkConst ``List.take [Level.zero]) bv8Ty takeLen bsInit]
          let lhs' := mkSepConjExpr s.ops (mkPts expectedAddr merged) (mkSepConjExpr s.ops (mkUninit uBase uOffExpr) frameClean)
          let env' := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Val) (mkApp2 (mkConst ``Val.decodeLE) s.memW slice) env
          let rhs' := mkApp10 (mkConst ``wpOps) s.ops.propTy arch (mkConst ``LeakModel.erased) envCtx cfg ab onExit s.rest env' k
          mkForallFVars #[bsU] (← mkArrow lenEq (mkEntailsExpr s.ops lhs' rhs'))
        let contGoal ← mkFreshExprSyntheticOpaqueMVar contTy `mixed_load
        s.goal.assign (← mkAppOptM ``wpOps_load_mixed_uninit_ptsTo_pulled_erased
          #[none, some arch, some envCtx, some cfg, some ab, some onExit, some s.memW, some s.addrVar,
            some s.rest, some env, some k, some s.pre, some frame, some uBase, some pBase, some uOffExpr,
            some uLen, some bsInit, some hPull, some hP, some hAddr, some hOff, some hOverlap, some hNeed, some contGoal])
        let (_, mvarId') ← contGoal.mvarId!.introN 2
        replaceMainGoal [mvarId']; restoreConcreteEntailsGoal; return true
  return false

/-- Run `x` under a local heartbeat cap (`budget` in Lean option units = `budget * 1000` raw
    heartbeats), catching errors and local `maxHeartbeat` runtime exceptions via
    `tryCatchRuntimeEx`, restoring `TacticM` state on failure, and returning `false` cleanly. -/
private def tryWithBoundedHeartbeats (budget : Nat) (x : TacticM Bool) : TacticM Bool := do
  let st ← saveState
  let cur ← IO.getNumHeartbeats
  let ctx0 ← readThe Core.Context
  let outerMax := ctx0.toCold.maxHeartbeats
  let outerInit := ctx0.toCold.initHeartbeats
  if outerMax > 0 && cur - outerInit ≥ outerMax then
    return false
  let localLim := budget * 1000
  let rem := if outerMax == 0 then localLim else outerMax - (cur - outerInit)
  let cappedLocally := outerMax == 0 || localLim < rem
  let cap := Nat.min rem localLim
  if cap == 0 then
    return false
  MonadRuntimeException.tryCatchRuntimeEx
    (do
      let ok ← withTheReader Core.Context
        (fun ctx => { ctx with toCold := { ctx.toCold with initHeartbeats := cur, maxHeartbeats := cap } })
        x
      if ok then return true
      restoreState st
      return false)
    (fun ex => do
      restoreState st
      if ex.isInterrupt then throw ex
      if ex.isMaxHeartbeat && !cappedLocally then throw ex
      return false)

/-- Step a leading `Op.load .w8` directly from byte 0 of a scalar `ptsToU64` / `ptsToU32` /
    `ptsToU16` cell (preserving the scalar `ptsToU*` atom intact on the LHS). -/
def runProgLoadScalarByte0 (site? : Option ErasedLoadSite := none) : TacticM Bool := withMainContext do
  let some s ← (match site? with
    | some s => do if (← whnfR s.memW).isConstOf ``MemW.w8 then pure (some s) else pure none
    | none => extractErasedLoad? true) | return false
  let (arch, envCtx, cfg, ab, onExit, env, k) := (s.wa[1]!, s.wa[3]!, s.wa[4]!, s.wa[5]!, s.wa[6]!, s.wa[8]!, s.wa[9]!)
  for atom in flattenSepConj s.ops s.pre do
    if isScalarPtsToHead atom then
      if let some (pBase, dq, bs, true) ← matchPtsTo? s.ops atom then
        if ← withTransparency .reducible <| isDefEq pBase s.addrExpr then
          let bsC := bs.consumeMData
          let headInfo? : Option (Expr × Expr × Expr) ← do
            if let some a := matchApp? bsC ``AsmCore.leBytes64 1 then
              let v := a[0]!
              let b0 := mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 64) (mkNatLit 8) v
              let hCons := mkApp (mkConst ``leBytes64_head_eq) v
              pure (some (b0, hCons, (← inferType hCons)))
            else if let some a := matchApp? bsC ``AsmCore.leBytes32 1 then
              let v := a[0]!
              let b0 := mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 32) (mkNatLit 8) v
              let hCons := mkApp (mkConst ``leBytes32_head_eq) v
              pure (some (b0, hCons, (← inferType hCons)))
            else if let some a := matchApp? bsC ``AsmCore.leBytes16 1 then
              let v := a[0]!
              let b0 := mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 16) (mkNatLit 8) v
              let hCons := mkApp (mkConst ``leBytes16_head_eq) v
              pure (some (b0, hCons, (← inferType hCons)))
            else pure none
          if let some (b0, hCons, hConsTy) := headInfo? then
            if let some (_, _, rhsEq) := hConsTy.eq? then
              if let some consA := matchApp? rhsEq ``List.cons 3 then
                if let some (frame, hPull) ← buildSepPullExact? s.ops s.pre atom then
                  let env' := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Val)
                    (mkApp2 (mkConst ``Val.int) (mkConst ``W.w8) b0) env
                  let rhs' := mkApp10 (mkConst ``wpOps) s.ops.propTy arch (mkConst ``LeakModel.erased)
                    envCtx cfg ab onExit s.rest env' k
                  let contGoal ← mkConcreteEntailsMVar s.ops s.pre rhs' `byte0_load
                  let pf ← mkAppOptM ``wpOps_load_byte0_eq_pulled_erased
                    #[none, some arch, some envCtx, some cfg, some ab, some onExit, some s.addrVar,
                      some s.rest, some env, some k, some s.pre, some frame, some pBase, some dq,
                      some bs, some consA[2]!, some b0, some hPull, some s.hGetAs64, some hCons, some contGoal]
                  let ok ← tryWithBoundedHeartbeats 25000 (isDefEq (← inferType pf) s.target)
                  if ok then
                    s.goal.assign pf; replaceMainGoal [contGoal.mvarId!]; restoreConcreteEntailsGoal; return true
  return false

/-- Step a leading `Op.load .w32` directly from a scalar `ptsToU64` cell at offset 0
    (`v.truncate 32`) or offset 4 (`v.extractLsb' 32 32`), preserving `ptsToU64` intact. -/
def runProgLoadScalarW32 (site? : Option ErasedLoadSite := none) : TacticM Bool := withMainContext do
  let some s ← (match site? with | some s => pure (some s) | none => extractErasedLoad? false) | return false
  if !(← whnfR s.memW).isConstOf ``MemW.w32 then return false
  let (arch, envCtx, cfg, ab, onExit, env, k) := (s.wa[1]!, s.wa[3]!, s.wa[4]!, s.wa[5]!, s.wa[6]!, s.wa[8]!, s.wa[9]!)
  let bv4 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 4)
  let addrAdd? : Option (Expr × Option Nat) ← do
    if let some addA := matchApp? s.addrExpr.consumeMData ``HAdd.hAdd 6 then
      let off? ← do
        if let some (_, kOff) ← extractBvLit? addA[5]! then pure (some kOff)
        else if let some ofn := matchApp? addA[5]!.consumeMData ``BitVec.ofNat 2 then evalNatLit? ofn[1]!
        else pure none
      pure (some (addA[4]!, off?))
    else pure none
  for atom in flattenSepConj s.ops s.pre do
    if isScalarPtsToHead atom then
      if let some (pBase, dq, bs, true) ← matchPtsTo? s.ops atom then
        if let some a := matchApp? bs.consumeMData ``AsmCore.leBytes64 1 then
          let v := a[0]!
          -- Offset 0: `addr == pBase` or `addr == pBase + 0#64`
          let hAddr0? : Option Expr ← do
            if ← withTransparency .reducible <| isDefEq pBase s.addrExpr then
              pure (some s.hGetAs64)
            else if let some (candBase, some 0) := addrAdd? then
              if ← withTransparency .reducible <| isDefEq pBase candBase then
                pure (some (← mkEqTrans s.hGetAs64 (← mkAppM ``bv_add_zero #[candBase])))
              else pure none
            else pure none
          if let some hAddr0 := hAddr0? then
            if let some (frame, hPull) ← buildSepPullExact? s.ops s.pre atom then
              let lo32 := mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 64) (mkNatLit 32) v
              let env' := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Val)
                (mkApp2 (mkConst ``Val.int) (mkConst ``W.w32) lo32) env
              let rhs' := mkApp10 (mkConst ``wpOps) s.ops.propTy arch (mkConst ``LeakModel.erased)
                envCtx cfg ab onExit s.rest env' k
              let contGoal ← mkConcreteEntailsMVar s.ops s.pre rhs' `w32_u64_lo
              let pf ← mkAppOptM ``wpOps_load_w32_lo_u64_pulled_erased
                #[none, some arch, some envCtx, some cfg, some ab, some onExit, some s.addrVar,
                  some s.rest, some env, some k, some s.pre, some frame, some pBase, some dq,
                  some v, some hPull, some hAddr0, some contGoal]
              let ok ← tryWithBoundedHeartbeats 25000 (isDefEq (← inferType pf) s.target)
              if ok then
                s.goal.assign pf; replaceMainGoal [contGoal.mvarId!]; restoreConcreteEntailsGoal; return true
          -- Offset 4: `addr == pBase + 4#64`, or `pBase = b + k` and `addr = b + (k + 4)`
          let hAddr4? : Option Expr ← do
            if let some (candBase, some kOff) := addrAdd? then
              let direct? ←
                if kOff == 4 then
                  if ← withTransparency .reducible <| isDefEq pBase candBase then
                    pure (some s.hGetAs64)
                  else pure none
                else pure none
              if direct?.isSome then
                pure direct?
              else if let some pAdd := matchApp? pBase.consumeMData ``HAdd.hAdd 6 then
                let pOff? ← do
                  if let some (_, kp) ← extractBvLit? pAdd[5]! then pure (some kp)
                  else if let some ofn := matchApp? pAdd[5]!.consumeMData ``BitVec.ofNat 2 then evalNatLit? ofn[1]!
                  else pure none
                if let some kp := pOff? then
                  if kOff == kp + 4 then
                    if ← withTransparency .reducible <| isDefEq pAdd[4]! candBase then
                      let pPlus4 ← mkAppM ``HAdd.hAdd #[pBase, bv4]
                      let eqMv ← mkFreshExprMVar (some (← mkEq s.addrExpr pPlus4))
                      if ← tryCloseGoalWith eqMv.mvarId! (← `(tactic| (rw [BitVec.add_assoc]; rfl))) then
                        pure (some (← mkEqTrans s.hGetAs64 (← instantiateMVars eqMv)))
                      else pure none
                    else pure none
                  else pure none
                else pure none
              else pure none
            else pure none
          if let some hAddr4 := hAddr4? then
            if let some (frame, hPull) ← buildSepPullExact? s.ops s.pre atom then
              let hi32 ← mkAppM ``BitVec.extractLsb' #[mkNatLit 32, mkNatLit 32, v]
              let env' := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Val)
                (mkApp2 (mkConst ``Val.int) (mkConst ``W.w32) hi32) env
              let rhs' := mkApp10 (mkConst ``wpOps) s.ops.propTy arch (mkConst ``LeakModel.erased)
                envCtx cfg ab onExit s.rest env' k
              let contGoal ← mkConcreteEntailsMVar s.ops s.pre rhs' `w32_u64_hi
              let pf ← mkAppOptM ``wpOps_load_w32_hi_u64_pulled_erased
                #[none, some arch, some envCtx, some cfg, some ab, some onExit, some s.addrVar,
                  some s.rest, some env, some k, some s.pre, some frame, some pBase, some dq,
                  some v, some hPull, some hAddr4, some contGoal]
              let ok ← tryWithBoundedHeartbeats 25000 (isDefEq (← inferType pf) s.target)
              if ok then
                s.goal.assign pf; replaceMainGoal [contGoal.mvarId!]; restoreConcreteEntailsGoal; return true
  return false

/-- Try stepping a leading `Op.load w` directly from a whole-buffer `ptsTo base dq bs` at
    `base + BitVec.ofNat 64 off` or `base`, discharging `off + w.bytes ≤ bs.length` via `omega`/`decide`.
    Specializes `.w8` to `Val.int .w8 bs[off]`. -/
def runProgLoadSlice (normalizeWords : Bool := false) (site? : Option ErasedLoadSite := none) : TacticM Bool := withMainContext do
  let some s ← (match site? with | some s => pure (some s) | none => extractErasedLoad? false) | return false
  let (arch, envCtx, cfg, ab, onExit, env, k) := (s.wa[1]!, s.wa[3]!, s.wa[4]!, s.wa[5]!, s.wa[6]!, s.wa[8]!, s.wa[9]!)
  let isW8 := (← whnfR s.memW).isConstOf ``MemW.w8
  let mut candidates : Array (Expr × Expr × Option Expr) := #[]
  if let some addA := matchApp? s.addrExpr.consumeMData ``HAdd.hAdd 6 then
    if let some (_, kOff) ← extractBvLit? addA[5]! then
      candidates := candidates.push (addA[4]!, mkNatLit kOff, none)
    else if let some ofn := matchApp? addA[5]!.consumeMData ``BitVec.ofNat 2 then
      candidates := candidates.push (addA[4]!, ofn[1]!, none)
  candidates := candidates.push (s.addrExpr, mkNatLit 0, some (← mkAppM ``bv_add_zero #[s.addrExpr]))
  let bv8Ty := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let bsListTy := mkApp (mkConst ``List [Level.zero]) bv8Ty
  let getInst := mkApp (mkConst ``List.instGetElemNatLtLength [Level.zero]) bv8Ty
  let wBytes := mkApp (mkConst ``MemW.bytes) s.memW
  let (addrRoot, addrOff, addrWrapped) ← peelBv64ConstOffsetWrapped s.addrExpr
  let candPeeled ← candidates.mapM fun (candBase, offExpr, hZero?) => do
    let (cRoot, cOff, cWrapped) ← peelBv64ConstOffsetWrapped candBase
    pure (candBase, offExpr, hZero?, cRoot, cOff, cWrapped)
  -- Helper attempting to step a `.load` from `atom = ptsTo pBase dq bs` at `offExpr` given
  -- a proof builder for `(envGet env addrVar).as64 = pBase + BitVec.ofNat 64 offExpr` (or `= pBase`
  -- when `isZeroOff` and `bs = [b]` for `.w8`).
  let trySliceAt (atom pBase dq bs offExpr : Expr) (isZeroOff preferSingletonDirect allowConsLen : Bool)
      (mkHAddrSlice : MetaM (Option Expr)) (mkHAddrExact : MetaM (Option Expr)) : TacticM Bool := do
    if isW8 then
      -- For `.w8` singleton `[b]` at offset 0 bridged via affine peeling, return `b` directly
      -- without `[b][0]` (matching V4 fallback while keeping exact-base non-bridged `[b]` slices
      -- returning `[b][0]` for existing proofs).
      if isZeroOff && preferSingletonDirect then
        let bsC := bs.consumeMData
        if let some consA := matchApp? bsC ``List.cons 3 then
          if (matchApp? (← whnfR consA[2]!) ``List.nil 1).isSome then
            if let some hAddrExact ← mkHAddrExact then
              if let some (frame, hPull) ← buildSepPullExact? s.ops s.pre atom then
                let b := consA[1]!
                let resVal := mkApp2 (mkConst ``Val.int) (mkConst ``W.w8) b
                let hLen ← mkEqRefl (mkNatLit 1)
                let hDec := mkApp (mkConst ``val_decodeLE_w8_singleton) b
                let env' := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Val) resVal env
                let rhs' := mkApp10 (mkConst ``wpOps) s.ops.propTy arch (mkConst ``LeakModel.erased) envCtx cfg ab onExit s.rest env' k
                let contGoal ← mkConcreteEntailsMVar s.ops s.pre rhs' `slice_load
                let pf ← mkAppOptM ``wpOps_load_ptsTo_val_pulled_erased
                  #[none, some arch, some envCtx, some cfg, some ab, some onExit, some s.memW,
                    some s.addrVar, some s.rest, some env, some k, some s.pre, some frame,
                    some pBase, some dq, some bs, some resVal, some hPull, some hAddrExact,
                    some hLen, some hDec, some contGoal]
                let ok ← tryWithBoundedHeartbeats 25000 (isDefEq (← inferType pf) s.target)
                if ok then
                  s.goal.assign pf; replaceMainGoal [contGoal.mvarId!]; restoreConcreteEntailsGoal; return true
      let ltMv ← mkFreshExprMVar (some (← mkAppM ``LT.lt #[offExpr, mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty bs]))
      let ltClosed ←
        if allowConsLen then
          tryCloseGoalWith ltMv.mvarId! (← `(tactic| first | omega | decide | (simp only [List.length_cons, List.length_nil]; omega)))
        else
          tryCloseGoalWith ltMv.mvarId! (← `(tactic| first | omega | decide))
      if ltClosed then
        if let some hAddr ← mkHAddrSlice then
          if let some (frame, hPull) ← buildSepPullExact? s.ops s.pre atom then
            let hLt ← instantiateMVars ltMv
            let byteExpr ← mkAppOptM ``GetElem.getElem
              #[some bsListTy, some (mkConst ``Nat), some bv8Ty, none, some getInst, some bs, some offExpr, some hLt]
            let env' := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Val) (mkApp2 (mkConst ``Val.int) (mkConst ``W.w8) byteExpr) env
            let rhs' := mkApp10 (mkConst ``wpOps) s.ops.propTy arch (mkConst ``LeakModel.erased) envCtx cfg ab onExit s.rest env' k
            let contGoal ← mkConcreteEntailsMVar s.ops s.pre rhs' `slice_load
            let pf ← mkAppOptM ``wpOps_load_slice_u8_pulled_erased
              #[none, some arch, some envCtx, some cfg, some ab, some onExit, some s.addrVar,
                some s.rest, some env, some k, some s.pre, some frame, some pBase, some dq, some bs,
                some offExpr, some hPull, some hAddr, some hLt, some contGoal]
            let ok ← tryWithBoundedHeartbeats 25000 (isDefEq (← inferType pf) s.target)
            if ok then
              s.goal.assign pf; replaceMainGoal [contGoal.mvarId!]; restoreConcreteEntailsGoal; return true
    else
      let boundTy ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offExpr, wBytes],
        mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty bs]
      let boundMv ← mkFreshExprMVar (some boundTy)
      let boundClosed ←
        if bs.hasFVar || offExpr.hasFVar then
          tryCloseGoalWith boundMv.mvarId! (← `(tactic| (simp only [ProofLib.V4.MemW.bytes]; omega)))
        else
          tryCloseGoalWith boundMv.mvarId! (← `(tactic| first | (simp only [ProofLib.V4.MemW.bytes]; omega) | decide))
      if boundClosed then
        let memWW ← whnfR s.memW
        let bsC := bs.consumeMData
        -- For affine-bridged zero-offset exact scalar `leBytes*` loads, decode directly to the
        -- scalar `Val` instead of emitting `List.take w.bytes (List.drop 0 (leBytes* v))`.
        if preferSingletonDirect && isZeroOff then
          let directScalar? : Option (Expr × Expr × Expr) :=
            match memWW.constName?, bsC.getAppFn.constName?, bsC.getAppArgs with
            | some ``MemW.w16, some ``AsmCore.leBytes16, #[v] =>
                some (mkApp (mkConst ``leBytes16_len_eq) v,
                  mkApp2 (mkConst ``Val.int) (mkConst ``W.w16) v,
                  mkApp (mkConst ``val_decodeLE_leBytes16) v)
            | some ``MemW.w32, some ``AsmCore.leBytes32, #[v] =>
                some (mkApp (mkConst ``leBytes32_len_eq) v,
                  mkApp2 (mkConst ``Val.int) (mkConst ``W.w32) v,
                  mkApp (mkConst ``val_decodeLE_leBytes32) v)
            | some ``MemW.w64, some ``AsmCore.leBytes64, #[v] =>
                some (mkApp (mkConst ``leBytes64_len_eq) v,
                  mkApp2 (mkConst ``Val.int) (mkConst ``W.w64) v,
                  mkApp (mkConst ``val_decodeLE_leBytes64) v)
            | some ``MemW.w128, some ``AsmCore.leBytes128, #[v] =>
                some (mkApp (mkConst ``leBytes128_len_eq) v,
                  mkApp (mkConst ``Val.v128) v,
                  mkApp (mkConst ``val_decodeLE_leBytes128) v)
            | _, _, _ => none
          if let some (hLen, resVal, hDec) := directScalar? then
            if let some hAddrExact ← mkHAddrExact then
              if let some (frame, hPull) ← buildSepPullExact? s.ops s.pre atom then
                let env' := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Val) resVal env
                let rhs' := mkApp10 (mkConst ``wpOps) s.ops.propTy arch (mkConst ``LeakModel.erased) envCtx cfg ab onExit s.rest env' k
                let contGoal ← mkConcreteEntailsMVar s.ops s.pre rhs' `slice_load
                let pf ← mkAppOptM ``wpOps_load_ptsTo_val_pulled_erased
                  #[none, some arch, some envCtx, some cfg, some ab, some onExit, some s.memW,
                    some s.addrVar, some s.rest, some env, some k, some s.pre, some frame,
                    some pBase, some dq, some bs, some resVal, some hPull, some hAddrExact,
                    some hLen, some hDec, some contGoal]
                let ok ← tryWithBoundedHeartbeats 25000 (isDefEq (← inferType pf) s.target)
                if ok then
                  s.goal.assign pf; replaceMainGoal [contGoal.mvarId!]; restoreConcreteEntailsGoal; return true
        let isExactScalarZero := (normalizeWords || preferSingletonDirect) && isZeroOff &&
          (bsC.isAppOfArity ``Val.encodeLE 2 ||
           (memWW.isConstOf ``MemW.w16 && bsC.isAppOfArity ``AsmCore.leBytes16 1) ||
           (memWW.isConstOf ``MemW.w32 && bsC.isAppOfArity ``AsmCore.leBytes32 1) ||
           (memWW.isConstOf ``MemW.w64 && bsC.isAppOfArity ``AsmCore.leBytes64 1) ||
           (memWW.isConstOf ``MemW.w128 && bsC.isAppOfArity ``AsmCore.leBytes128 1))
        if isExactScalarZero then return false
        if let some hAddr ← mkHAddrSlice then
          if let some (frame, hPull) ← buildSepPullExact? s.ops s.pre atom then
            let hBound ← instantiateMVars boundMv
            let specSlice? : Option (Name × Expr) :=
              if !normalizeWords then none
              else match memWW.constName? with
                | some ``MemW.w16 => some (``wpOps_load_slice_u16_pulled_erased,
                    mkApp2 (mkConst ``Val.int) (mkConst ``W.w16)
                      (mkApp2 (mkConst ``AsmCore.word16OfBytesLE) bs offExpr))
                | some ``MemW.w32 => some (``wpOps_load_slice_u32_pulled_erased,
                    mkApp2 (mkConst ``Val.int) (mkConst ``W.w32)
                      (mkApp2 (mkConst ``AsmCore.word32OfBytesLE) bs offExpr))
                | some ``MemW.w64 => some (``wpOps_load_slice_u64_pulled_erased,
                    mkApp2 (mkConst ``Val.int) (mkConst ``W.w64)
                      (mkApp2 (mkConst ``AsmCore.word64OfBytesLE) bs offExpr))
                | some ``MemW.w128 => some (``wpOps_load_slice_u128_pulled_erased,
                    mkApp (mkConst ``Val.v128)
                      (mkApp2 (mkConst ``AsmCore.word128OfBytesLE) bs offExpr))
                | _ => none
            let (pf, contGoal) ← match specSlice? with
              | some (ruleName, decVal) =>
                  let env' := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Val) decVal env
                  let rhs' := mkApp10 (mkConst ``wpOps) s.ops.propTy arch (mkConst ``LeakModel.erased) envCtx cfg ab onExit s.rest env' k
                  let cg ← mkConcreteEntailsMVar s.ops s.pre rhs' `slice_load
                  let p ← mkAppOptM ruleName
                    #[none, some arch, some envCtx, some cfg, some ab, some onExit, some s.addrVar,
                      some s.rest, some env, some k, some s.pre, some frame, some pBase, some dq, some bs,
                      some offExpr, some hPull, some hAddr, some hBound, some cg]
                  pure (p, cg)
              | none =>
                  let dropBs := mkApp3 (mkConst ``List.drop [Level.zero]) bv8Ty offExpr bs
                  let sliceBs := mkApp3 (mkConst ``List.take [Level.zero]) bv8Ty wBytes dropBs
                  let decoded := mkApp2 (mkConst ``Val.decodeLE) s.memW sliceBs
                  let env' := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Val) decoded env
                  let rhs' := mkApp10 (mkConst ``wpOps) s.ops.propTy arch (mkConst ``LeakModel.erased) envCtx cfg ab onExit s.rest env' k
                  let cg ← mkConcreteEntailsMVar s.ops s.pre rhs' `slice_load
                  let p ← mkAppOptM ``wpOps_load_slice_pulled_erased
                    #[none, some arch, some envCtx, some cfg, some ab, some onExit, some s.memW, some s.addrVar,
                      some s.rest, some env, some k, some s.pre, some frame, some pBase, some dq, some bs,
                      some offExpr, some hPull, some hAddr, some hBound, some cg]
                  pure (p, cg)
            let ok ← tryWithBoundedHeartbeats 25000 (isDefEq (← inferType pf) s.target)
            if ok then
              s.goal.assign pf; replaceMainGoal [contGoal.mvarId!]; restoreConcreteEntailsGoal; return true
    return false
  for atom in flattenSepConj s.ops s.pre do
    if let some (pBase, dq, bs) := matchPtsToDirect? s.ops atom then
      let (pRoot, pOff, pWrapped) ← peelBv64ConstOffsetWrapped pBase
      for (candBase, offExpr, hZero?, cRoot, cOff, cWrapped) in candPeeled do
        if pOff != cOff then continue
        if !(← withTransparency .reducible <| isDefEq pRoot cRoot) then continue
        let hBridgeOpt? : Option (Option Expr) ←
          if ← withTransparency .reducible <| isDefEq candBase pBase then
            pure (some none)
          else if cWrapped || pWrapped then
            proveBv64EqBridgeFast? candBase pBase
          else
            pure none
        let some hBridge? := hBridgeOpt? | continue
        let isZeroOff := hZero?.isSome || (← evalNatLit? offExpr) == some 0
        let mkHAddrExact : MetaM (Option Expr) := do
          if hZero?.isSome then
            return some (← composeEqBridge s.hGetAs64 hBridge?)
          else if let some hEx? ← proveBv64EqBridgeFast? s.addrExpr pBase then
            return some (← composeEqBridge s.hGetAs64 hEx?)
          else
            return none
        let mkHAddrSlice : MetaM (Option Expr) := do
          match hZero?, hBridge? with
          | some hZ, none => return some (← mkEqTrans s.hGetAs64 (← mkEqSymm hZ))
          | some _, some hEq =>
              let hAtBase ← mkEqTrans s.hGetAs64 hEq
              let hZeroBase ← mkEqSymm (← mkAppM ``bv_add_zero #[pBase])
              return some (← mkEqTrans hAtBase hZeroBase)
          | none, none => return some s.hGetAs64
          | none, some _ =>
              let targetAddr ← mkAppM ``HAdd.hAdd #[pBase, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) offExpr]
              let some hFull? ← proveBv64EqBridgeFast? s.addrExpr targetAddr | return none
              return some (← composeEqBridge s.hGetAs64 hFull?)
        if ← trySliceAt atom pBase dq bs offExpr isZeroOff hBridge?.isSome hBridge?.isSome mkHAddrSlice mkHAddrExact then
          return true
      -- Also handle wrapped affine peeled slice offsets: e.g. `pBase = ab 0 + 1808#64` and
      -- `addrExpr = (ab 0 + 1840#64) + (-31)#64` (`relOff = 1`). Skip exact scalar payloads
      -- (`Val.encodeLE` / `leBytes*`) and non-wrapped offsets so callers that explicitly split
      -- cells or step `wpProgOps_load_slice_val` manually keep stopping at the expected point.
      let bsC := bs.consumeMData
      let isScalarEncodedBs :=
        bsC.isAppOfArity ``Val.encodeLE 2 ||
        bsC.isAppOfArity ``AsmCore.leBytes16 1 ||
        bsC.isAppOfArity ``AsmCore.leBytes32 1 ||
        bsC.isAppOfArity ``AsmCore.leBytes64 1 ||
        bsC.isAppOfArity ``AsmCore.leBytes128 1
      if !isScalarEncodedBs && ((isW8 && pOff > 0) || addrWrapped || pWrapped) && pOff != addrOff &&
          (← withTransparency .reducible <| isDefEq pRoot addrRoot) then
        let relOff := (addrOff + bv64Mod - pOff) % bv64Mod
        if 0 < relOff && relOff < (1 <<< 20) then
          let offExpr := mkNatLit relOff
          let mkHAddrSlice : MetaM (Option Expr) := do
            let targetAddr ← mkAppM ``HAdd.hAdd #[pBase, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) offExpr]
            let some hFull? ← proveBv64EqBridgeFast? s.addrExpr targetAddr | return none
            return some (← composeEqBridge s.hGetAs64 hFull?)
          if ← trySliceAt atom pBase dq bs offExpr false false true mkHAddrSlice (pure none) then
            return true
  return false

/-- Fast exact `Op.load` stepper for `.w8`/`.w16`/`.w32`/`.w64`/`.w128` against matching scalar
    `ptsToU*` / `ptsToV128` atoms on the LHS (mirroring `runProgStoreExact` for scalar cells
    skipped by `runProgLoadSlice`). Constructs `O(1)` structural length & `Val.decodeLE`
    normalization proofs (`leBytes*`, `[b]`) without falling back to `wp_erased_load` `whnf`. -/
def runProgLoadExact (site? : Option ErasedLoadSite := none) : TacticM Bool := withMainContext do
  let some s ← (match site? with | some s => pure (some s) | none => extractErasedLoad? false) | return false
  let (arch, envCtx, cfg, ab, onExit, env, k) :=
    (s.wa[1]!, s.wa[3]!, s.wa[4]!, s.wa[5]!, s.wa[6]!, s.wa[8]!, s.wa[9]!)
  let bv8Ty := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let wBytes := mkApp (mkConst ``MemW.bytes) s.memW
  let memWW ← whnfR s.memW
  let isW8 := memWW.isConstOf ``MemW.w8
  let (addrRoot, addrOff, addrWrapped) ← peelBv64ConstOffsetWrapped s.addrExpr
  for atom in flattenSepConj s.ops s.pre do
    if !isScalarPtsToHead atom then continue
    if let some (pBase, dq, bs, true) ← matchPtsTo? s.ops atom then
      let (pRoot, pOff, pWrapped) ← peelBv64ConstOffsetWrapped pBase
      if pOff != addrOff then continue
      if !(← withTransparency .reducible <| isDefEq pRoot addrRoot) then continue
      let hBridgeOpt? : Option (Option Expr) ←
        if ← withTransparency .reducible <| isDefEq s.addrExpr pBase then
          pure (some none)
        else if isW8 && (addrWrapped || pWrapped) then
          proveBv64EqBridgeFast? s.addrExpr pBase
        else
          pure none
      let some hBridge? := hBridgeOpt? | continue
      do
        let bsC := bs.consumeMData
        -- Fast structural `(hLen, decoded?, hDec?)` for exact scalar/encodeLE payloads (zero tactics).
        let fastInfo? : Option (Expr × Option (Expr × Expr)) ← do
          match memWW.constName?, bsC.getAppFn.constName?, bsC.getAppArgs with
          | some ``MemW.w8, some ``List.cons, #[_, b, tl] =>
              if (matchApp? (← whnfR tl) ``List.nil 1).isSome then
                pure (some (← mkEqRefl (mkNatLit 1),
                  some (mkApp2 (mkConst ``Val.int) (mkConst ``W.w8) b,
                    mkApp (mkConst ``val_decodeLE_w8_singleton) b)))
              else pure none
          | some ``MemW.w16, some ``AsmCore.leBytes16, #[v] =>
              pure (some (mkApp (mkConst ``leBytes16_len_eq) v,
                some (mkApp2 (mkConst ``Val.int) (mkConst ``W.w16) v,
                  mkApp (mkConst ``val_decodeLE_leBytes16) v)))
          | some ``MemW.w32, some ``AsmCore.leBytes32, #[v] =>
              pure (some (mkApp (mkConst ``leBytes32_len_eq) v,
                some (mkApp2 (mkConst ``Val.int) (mkConst ``W.w32) v,
                  mkApp (mkConst ``val_decodeLE_leBytes32) v)))
          | some ``MemW.w64, some ``AsmCore.leBytes64, #[v] =>
              pure (some (mkApp (mkConst ``leBytes64_len_eq) v,
                some (mkApp2 (mkConst ``Val.int) (mkConst ``W.w64) v,
                  mkApp (mkConst ``val_decodeLE_leBytes64) v)))
          | some ``MemW.w128, some ``AsmCore.leBytes128, #[v] =>
              pure (some (mkApp (mkConst ``leBytes128_len_eq) v,
                some (mkApp (mkConst ``Val.v128) v,
                  mkApp (mkConst ``val_decodeLE_leBytes128) v)))
          | _, some ``Val.encodeLE, #[wEnc, valEnc] =>
              if ← withTransparency .reducible <| isDefEq wEnc s.memW then
                let hLen := mkApp2 (mkConst ``Val.encodeLE_length) s.memW valEnc
                let valW ← whnfR valEnc
                let decOpt? : Option (Expr × Expr) :=
                  match memWW.constName?, valW.getAppFn.constName?, valW.getAppArgs with
                  | some ``MemW.w8, some ``Val.int, #[wTy, x] =>
                      if wTy.isConstOf ``W.w8 then some (valW, mkApp (mkConst ``normStoreVal_w8) x) else none
                  | some ``MemW.w16, some ``Val.int, #[wTy, x] =>
                      if wTy.isConstOf ``W.w16 then some (valW, mkApp (mkConst ``normStoreVal_w16) x) else none
                  | some ``MemW.w32, some ``Val.int, #[wTy, x] =>
                      if wTy.isConstOf ``W.w32 then some (valW, mkApp (mkConst ``normStoreVal_w32) x) else none
                  | some ``MemW.w64, some ``Val.int, #[wTy, x] =>
                      if wTy.isConstOf ``W.w64 then some (valW, mkApp (mkConst ``normStoreVal_w64) x) else none
                  | some ``MemW.w128, some ``Val.v128, #[x] =>
                      some (valW, mkApp (mkConst ``normStoreVal_w128) x)
                  | _, _, _ => none
                pure (some (hLen, decOpt?))
              else pure none
          | _, _, _ => pure none
        let lenAndDec? : Option (Expr × Option (Expr × Expr)) ← match fastInfo? with
          | some info => pure (some info)
          | none =>
              let lenTy ← mkEq (mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty bs) wBytes
              let hLenMv ← mkFreshExprMVar (some lenTy)
              if ← tryCloseGoalWith hLenMv.mvarId! (← `(tactic|
                  first | rfl | assumption
                        | (simp only [List.length_cons, List.length_nil, List.length_replicate,
                            ProofLib.V4.Val.encodeLE_length, ProofLib.V4.MemW.bytes,
                            AsmCore.leBytes16, AsmCore.leBytes32,
                            AsmCore.leBytes64, AsmCore.leBytes128]; try rfl)
                        | decide | omega)) then
                pure (some (← instantiateMVars hLenMv, none))
              else pure none
        if let some (hLen, decOpt?) := lenAndDec? then
          if let some (frame, hPull) ← buildSepPullExact? s.ops s.pre atom then
            let hAddrExact ← composeEqBridge s.hGetAs64 hBridge?
            let decoded := match decOpt? with
              | some (v, _) => v
              | none => mkApp2 (mkConst ``Val.decodeLE) s.memW bs
            let env' := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Val) decoded env
            let rhs' := mkApp10 (mkConst ``wpOps) s.ops.propTy arch (mkConst ``LeakModel.erased)
              envCtx cfg ab onExit s.rest env' k
            let contGoal ← mkConcreteEntailsMVar s.ops s.pre rhs' `load_exact
            let pf ← match decOpt? with
              | some (v, hDec) =>
                  mkAppOptM ``wpOps_load_ptsTo_val_pulled_erased
                    #[none, some arch, some envCtx, some cfg, some ab, some onExit, some s.memW,
                      some s.addrVar, some s.rest, some env, some k, some s.pre, some frame,
                      some pBase, some dq, some bs, some v, some hPull, some hAddrExact,
                      some hLen, some hDec, some contGoal]
              | none =>
                  mkAppOptM ``wpOps_load_ptsTo_pulled_erased
                    #[none, some arch, some envCtx, some cfg, some ab, some onExit, some s.memW,
                      some s.addrVar, some s.rest, some env, some k, some s.pre, some frame,
                      some pBase, some dq, some bs, some hPull, some hAddrExact,
                      some hLen, some contGoal]
            let ok ← tryWithBoundedHeartbeats 25000 (isDefEq (← inferType pf) s.target)
            if ok then
              s.goal.assign pf; replaceMainGoal [contGoal.mvarId!]; restoreConcreteEntailsGoal; return true
  return false

/-- Fast native `.store w addrVar valVar` stepper against exact `ptsTo a .full bs` (including scalar
    `ptsToU*`) or exact `ptsToUninit a w.bytes`, avoiding `wp_erased_step` heartbeat/recDepth blowup. -/
def runProgStoreExact : TacticM Bool := withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some (ops, pre, rhs) ← extractProgEntails? target | return false
  let some wa := matchApp? (← whnfR rhs) ``wpOps 10 | return false
  if !(← whnfR wa[2]!).isConstOf ``LeakModel.erased then return false
  let some (opHead, rest) ← matchOpCons? wa[7]! | return false
  let some sa := matchApp? (← whnfR opHead) ``Op.store 3 | return false
  let (memW, addrVar, valVar, env) := (sa[0]!, sa[1]!, sa[2]!, wa[8]!)
  let (arch, envCtx, cfg, ab, onExit, k) := (wa[1]!, wa[3]!, wa[4]!, wa[5]!, wa[6]!, wa[9]!)
  let some addrIdx ← evalNatLit? addrVar | return false
  let some valIdx ← evalNatLit? valVar | return false
  let (elems, tail?) ← unpackListPrefix env
  if tail?.isSome && (addrIdx ≥ elems.length || valIdx ≥ elems.length) then return false
  let (_, hGetA) ← evalEnvGetPf env addrVar
  let some addrExpr ← extractInt64Val? ((elems[addrIdx]?).getD defaultValExpr) | return false
  let hAddr ← mkEqTrans (← mkAppM ``congrArg #[mkConst ``Val.as64, hGetA]) (mkApp (mkConst ``val_as64_int) addrExpr)
  let (valExpr, hVal) ← evalEnvGetPf env valVar
  let wBytes := mkApp (mkConst ``MemW.bytes) memW
  let bv8Ty := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let encVal := mkApp2 (mkConst ``Val.encodeLE) memW valExpr
  let mkPtsFull (a bs : Expr) := match ops.ptsToFn? with
    | some fn => mkApp3 fn a (mkConst ``Dfrac.full) bs
    | none => mkApp5 (mkConst ``IpmLogic.ptsTo) ops.propTy ops.logic a (mkConst ``Dfrac.full) bs
  -- For affine-bridged stores (`hBridge?.isSome`), normalize `Val.encodeLE w v` to `[x]` / `leBytes*`
  -- matching what V4 `wp_erased_store` produces, while keeping reducible exact stores as `Val.encodeLE`.
  let normStoreBytes? : MetaM (Option (Expr × Expr)) := do
    let memWW ← whnfR memW
    let valW ← whnfR valExpr
    let bsOut? : Option Expr :=
      match memWW.constName?, valW.getAppFn.constName?, valW.getAppArgs with
      | some ``MemW.w8, some ``Val.int, #[wTy, x] =>
          if wTy.isConstOf ``W.w8 then
            some (mkApp3 (mkConst ``List.cons [Level.zero]) bv8Ty x (mkApp (mkConst ``List.nil [Level.zero]) bv8Ty))
          else none
      | some ``MemW.w16, some ``Val.int, #[wTy, x] =>
          if wTy.isConstOf ``W.w16 then some (mkApp (mkConst ``AsmCore.leBytes16) x) else none
      | some ``MemW.w32, some ``Val.int, #[wTy, x] =>
          if wTy.isConstOf ``W.w32 then some (mkApp (mkConst ``AsmCore.leBytes32) x) else none
      | some ``MemW.w64, some ``Val.int, #[wTy, x] =>
          if wTy.isConstOf ``W.w64 then some (mkApp (mkConst ``AsmCore.leBytes64) x) else none
      | some ``MemW.w128, some ``Val.v128, #[x] =>
          some (mkApp (mkConst ``AsmCore.leBytes128) x)
      | _, _, _ => none
    match bsOut? with
    | some bsOut => pure (some (bsOut, ← mkEqRefl bsOut))
    | none => pure none
  let rhs' := mkApp10 (mkConst ``wpOps) ops.propTy arch (mkConst ``LeakModel.erased) envCtx cfg ab onExit rest env k
  let memWW ← whnfR memW
  let isW8 := memWW.isConstOf ``MemW.w8
  let (addrRoot, addrOff, addrWrapped) ← peelBv64ConstOffsetWrapped addrExpr
  for atom in flattenSepConj ops pre do
    if let some (uAddr, uLen) := matchPtsToUninit? ops atom then
      let (uRoot, uOff, uWrapped) ← peelBv64ConstOffsetWrapped uAddr
      if uOff != addrOff then continue
      if !(← withTransparency .reducible <| isDefEq uRoot addrRoot) then continue
      if !(← withTransparency .default <| isDefEq uLen wBytes) then continue
      let hBridgeOpt? : Option (Option Expr) ←
        if ← withTransparency .reducible <| isDefEq addrExpr uAddr then
          pure (some none)
        else if isW8 && (addrWrapped || uWrapped) then
          proveBv64EqBridgeFast? addrExpr uAddr
        else
          pure none
      let some hBridge? := hBridgeOpt? | continue
      if let some (frame, hPull) ← buildSepPullExact? ops pre atom then
        let hAddr' ← composeEqBridge hAddr hBridge?
        let frameClean ← denormalizeIpmExpr ops frame
        let normOpt? ← if hBridge?.isSome then normStoreBytes? else pure none
        let (contGoal, pf) ← match normOpt? with
          | some (bsOut, hEnc) =>
              let cg ← mkConcreteEntailsMVar ops (mkSepConjExpr ops (mkPtsFull uAddr bsOut) frameClean) rhs' `store_uninit
              let p ← mkAppOptM ``wpOps_store_uninit_bytes_pulled_erased
                #[none, some arch, some envCtx, some cfg, some ab, some onExit, some memW, some addrVar,
                  some valVar, some rest, some env, some k, some pre, some frame, some uAddr, some bsOut,
                  some valExpr, some hPull, some hAddr', some hVal, some hEnc, some cg]
              pure (cg, p)
          | none =>
              let cg ← mkConcreteEntailsMVar ops (mkSepConjExpr ops (mkPtsFull uAddr encVal) frameClean) rhs' `store_uninit
              let p ← mkAppOptM ``wpOps_store_uninit_exact_pulled_erased
                #[none, some arch, some envCtx, some cfg, some ab, some onExit, some memW, some addrVar,
                  some valVar, some rest, some env, some k, some pre, some frame, some uAddr, some valExpr,
                  some hPull, some hAddr', some hVal, some cg]
              pure (cg, p)
        let ok ← tryWithBoundedHeartbeats 25000 (isDefEq (← inferType pf) target)
        if ok then
          goal.assign pf; replaceMainGoal [contGoal.mvarId!]; restoreConcreteEntailsGoal; return true
    else
      let ptsMatch? : Option (Expr × Expr × Expr) ←
        if let some r := matchPtsToDirect? ops atom then pure (some r)
        else if isScalarPtsToHead atom then
          match ← matchPtsTo? ops atom with
          | some (a, dq, bs, _) => pure (some (a, dq, bs))
          | none => pure none
        else pure none
      if let some (pAddr, dq, oldBs) := ptsMatch? then
        let (pRoot, pOff, pWrapped) ← peelBv64ConstOffsetWrapped pAddr
        if pOff != addrOff then continue
        if !(← (withTransparency .reducible <| isDefEq pRoot addrRoot) <&&>
               (withTransparency .reducible <| isDefEq dq (mkConst ``Dfrac.full))) then continue
        let hBridgeOpt? : Option (Option Expr) ←
          if ← withTransparency .reducible <| isDefEq addrExpr pAddr then
            pure (some none)
          else if isW8 && (addrWrapped || pWrapped) then
            proveBv64EqBridgeFast? addrExpr pAddr
          else
            pure none
        let some hBridge? := hBridgeOpt? | continue
        do
          let memWW ← whnfR memW
          let oldBsC := oldBs.consumeMData
          let fastLen? : Option Expr ← do
            match memWW.constName?, oldBsC.getAppFn.constName?, oldBsC.getAppArgs with
            | some ``MemW.w8, some ``List.cons, #[_, _, tl] =>
                if (matchApp? (← whnfR tl) ``List.nil 1).isSome then
                  pure (some (← mkEqRefl (mkNatLit 1)))
                else pure none
            | some ``MemW.w16, some ``AsmCore.leBytes16, #[v] =>
                pure (some (mkApp (mkConst ``leBytes16_len_eq) v))
            | some ``MemW.w32, some ``AsmCore.leBytes32, #[v] =>
                pure (some (mkApp (mkConst ``leBytes32_len_eq) v))
            | some ``MemW.w64, some ``AsmCore.leBytes64, #[v] =>
                pure (some (mkApp (mkConst ``leBytes64_len_eq) v))
            | some ``MemW.w128, some ``AsmCore.leBytes128, #[v] =>
                pure (some (mkApp (mkConst ``leBytes128_len_eq) v))
            | _, some ``Val.encodeLE, #[wEnc, valEnc] =>
                if ← withTransparency .reducible <| isDefEq wEnc memW then
                  pure (some (mkApp2 (mkConst ``Val.encodeLE_length) memW valEnc))
                else pure none
            | _, _, _ => pure none
          let hLen? : Option Expr ← match fastLen? with
            | some h => pure (some h)
            | none =>
                let lenTy ← mkEq (mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty oldBs) wBytes
                let hLenMv ← mkFreshExprMVar (some lenTy)
                if ← tryCloseGoalWith hLenMv.mvarId! (← `(tactic|
                    first | rfl | assumption
                          | (simp only [List.length_cons, List.length_nil, ProofLib.V4.Val.encodeLE_length,
                              ProofLib.V4.MemW.bytes, AsmCore.leBytes16, AsmCore.leBytes32,
                              AsmCore.leBytes64, AsmCore.leBytes128]; try rfl)
                          | decide | omega)) then
                  pure (some (← instantiateMVars hLenMv))
                else pure none
          if let some hLenPf := hLen? then
            if let some (frame, hPull) ← buildSepPullExact? ops pre atom then
              let hAddr' ← composeEqBridge hAddr hBridge?
              let frameClean ← denormalizeIpmExpr ops frame
              let normOpt? ← if hBridge?.isSome then normStoreBytes? else pure none
              let (contGoal, pf) ← match normOpt? with
                | some (bsOut, hEnc) =>
                    let cg ← mkConcreteEntailsMVar ops (mkSepConjExpr ops (mkPtsFull pAddr bsOut) frameClean) rhs' `store_full
                    let p ← mkAppOptM ``wpOps_store_full_bytes_pulled_erased
                      #[none, some arch, some envCtx, some cfg, some ab, some onExit, some memW, some addrVar,
                        some valVar, some rest, some env, some k, some pre, some frame, some pAddr, some oldBs,
                        some bsOut, some valExpr, some hPull, some hAddr', some hVal, some hLenPf, some hEnc, some cg]
                    pure (cg, p)
                | none =>
                    let cg ← mkConcreteEntailsMVar ops (mkSepConjExpr ops (mkPtsFull pAddr encVal) frameClean) rhs' `store_full
                    let p ← mkAppOptM ``wpOps_store_full_pulled_erased
                      #[none, some arch, some envCtx, some cfg, some ab, some onExit, some memW, some addrVar,
                        some valVar, some rest, some env, some k, some pre, some frame, some pAddr, some oldBs, some valExpr,
                        some hPull, some hAddr', some hVal, some hLenPf, some cg]
                    pure (cg, p)
              let ok ← tryWithBoundedHeartbeats 25000 (isDefEq (← inferType pf) target)
              if ok then
                goal.assign pf; replaceMainGoal [contGoal.mvarId!]; restoreConcreteEntailsGoal; return true
  return false

/-! ### Extensible `Op.isaRaw` Stepper Registry (`@[prog_isa_raw]` / `prog_isa_raw`) -/

/-- Persistent environment registry mapping optional numeric `RawId` (`some id` for exact opcode
    steppers, `none` for generic fallbacks) to `Op.isaRaw` stepper theorem names (deterministic
    or universally quantified non-deterministic continuations). -/
initialize progIsaRawExt :
    SimplePersistentEnvExtension (Option Nat × Name) (Std.HashMap (Option Nat) (Array Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (key, decl) =>
      m.insert key ((m.getD key #[]).push decl)
    addImportedFn := fun arr =>
      arr.foldl (init := {}) fun m entries =>
        entries.foldl (init := m) fun m' (key, decl) =>
          m'.insert key ((m'.getD key #[]).push decl)
  }

/-- Register an `Op.isaRaw` stepper theorem for `prog_isa_raw` / `prog_steps`. -/
def registerProgIsaRaw (key : Option Nat) (decl : Name) : CoreM Unit :=
  modifyEnv fun env => progIsaRawExt.addEntry env (key, decl)

syntax (name := progIsaRawAttr) "prog_isa_raw" (ppSpace num)? : attr

initialize registerBuiltinAttribute {
  name := `progIsaRawAttr
  descr := "Register an `Op.isaRaw` stepper theorem for `prog_isa_raw` and `prog_steps`"
  add := fun decl stx _ => do
    let key? : Option Nat ← match stx with
      | `(attr| prog_isa_raw $n:num) => pure (some n.getNat)
      | `(attr| prog_isa_raw) => pure none
      | _ => throwError "invalid `prog_isa_raw` attribute syntax"
    registerProgIsaRaw key? decl
}

/-- Count leading `∀` binders before an `IpmLogic` / concrete entailment continuation goal.
    Returns `some 0` for a deterministic continuation `P ⊢ wpOps ...`, `some k` for a
    `k`-binder non-deterministic continuation (e.g. `∀ v', ... → P ⊢ wpOps ...`), or `none`. -/
private partial def progEntailsContBinders? (ty : Expr) (acc : Nat := 0) : MetaM (Option Nat) := do
  let ty ← instantiateMVars ty
  if (← extractProgEntails? ty).isSome then
    return some acc
  match ty.consumeMData with
  | .forallE n d b bi =>
      withLocalDecl n bi d fun x =>
        progEntailsContBinders? (b.instantiate1 x) (acc + 1)
  | _ => return none

/-- Try stepping a leading `Op.isaRaw id argVars` via registered `@[prog_isa_raw]`
    stepper theorems (exact `RawId` hits first, then generic fallbacks). Non-deterministic
    steppers whose continuation goal is universally quantified automatically introduce their
    quantified binders into the local context so `prog_steps` continues seamlessly. -/
def runProgIsaRaw : TacticM Bool := withMainContext do
  let goal ← getMainGoal
  let target0 ← instantiateMVars (← goal.getType)
  let some (ops, pre, rhs0) ← extractProgEntails? target0 | return false
  let some wa := matchApp? (← whnfR rhs0) ``wpOps 10 | return false
  if !(← whnfR wa[2]!).isConstOf ``LeakModel.erased then return false
  let some (opHead, _) ← matchOpCons? wa[7]! | return false
  let some ra := matchApp? (← whnfR opHead) ``Op.isaRaw 2 | return false
  let some rawId ← evalNatLit? ra[0]! | return false
  let extMap := progIsaRawExt.getState (← getEnv)
  let cands := (extMap.getD (some rawId) #[]) ++ (extMap.getD none #[])
  if cands.isEmpty then return false
  let (insExpr, hIns) ← match ← evalEnvGetListFast? wa[8]! ra[1]! with
    | some p => pure p
    | none => evalEnvGetListNorm wa[8]! ra[1]!
  let ipmTarget := mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic pre rhs0
  for thmName in cands do
    let ok ← tryWithBoundedHeartbeats 40000 do
        let thm ← mkConstWithFreshMVarLevels thmName
        let thmTy ← inferType thm
        let (mvars, bis, concl) ← forallMetaTelescopeReducing thmTy
        let matched ← (isDefEq concl target0) <||> (isDefEq concl ipmTarget)
        if !matched then return false
        -- Pass 1: synthesize typeclass instances and match `hIns : envGetList env argVars = ...`
        -- FIRST so value binders (`xn`, `vn`, `vm`, `w`, ...) are instantiated before checking
        -- remaining side conditions.
        let synthInstWithProgArchUnfold (mvTy : Expr) : MetaM (Option Expr) := do
          if let some inst ← synthInstance? mvTy then
            return some inst
          -- Unfold `progArch` → `midArch` in the last argument so typeclass instances keyed on
          -- `midArch` match regardless of `A.EnvCtx`/`A.DivW` vs concrete alias types.
          let args := mvTy.getAppArgs
          if args.size > 0 then
            let last := args[args.size - 1]!.consumeMData
            if last.isAppOfArity ``progArch 7 then
              let lastUnf ← whnfDefault last
              let mvTy' := mkAppN mvTy.getAppFn (args.set! (args.size - 1) lastUnf)
              if let some inst ← synthInstance? mvTy' then
                return some inst
          return none
        for i in [:mvars.size] do
          if bis[i]!.isInstImplicit && !(← mvars[i]!.mvarId!.isAssigned) then
            let mvTy ← instantiateMVars (← mvars[i]!.mvarId!.getType)
            if let some inst ← synthInstWithProgArchUnfold mvTy then
              let _ ← isDefEq mvars[i]! inst
        for i in [:mvars.size] do
          let mv := mvars[i]!
          if ← mv.mvarId!.isAssigned then continue
          let mvTy ← instantiateMVars (← mv.mvarId!.getType)
          if let some (_, lhsEq, rhsEq) := mvTy.eq? then
            if (matchApp? lhsEq.consumeMData ``envGetList 2).isSome then
              let hInsTy ← inferType hIns
              if ← isDefEq mvTy hInsTy then
                let _ ← isDefEq mv hIns
              else if ← isDefEq insExpr rhsEq then
                let _ ← isDefEq mv hIns
        for i in [:mvars.size] do
          if bis[i]!.isInstImplicit && !(← mvars[i]!.mvarId!.isAssigned) then
            let mvTy ← instantiateMVars (← mvars[i]!.mvarId!.getType)
            if let some inst ← synthInstWithProgArchUnfold mvTy then
              let _ ← isDefEq mvars[i]! inst
        -- Pass 2a: solve equality side conditions (`hTab`, `hEv`, ...) FIRST so output value
        -- metavars (`eff`, `timing`, `retTys`, `outs`, ...) get instantiated before checking
        -- remaining propositional side conditions and collecting the continuation goal.
        -- Normalize ground raw-ID decode arithmetic (`Nat`/`Bool`, closed `ite`/`match`/`let`)
        -- inside the reduced LHS so `wpOps_isaRaw_arm64_simd_eval` never leaves stuck inner `if`s.
        for i in [:mvars.size] do
          let mv := mvars[i]!
          if ← mv.mvarId!.isAssigned then continue
          let mvTy ← instantiateMVars (← mv.mvarId!.getType)
          if let some (_, lhsEq, rhsEq) := mvTy.eq? then
            let lhs0 := lhsEq.consumeMData
            let lhsRed ← if lhs0.isAppOfArity ``BitVec.ofNat 2 then pure lhs0 else whnfDefault lhs0
            let lhsNorm ← normGroundRawExpr lhsRed
            let lhsUse ← if (← isDefEq lhsEq lhsNorm) then pure lhsNorm else pure lhsRed
            if ← isDefEq lhsUse rhsEq then
              mv.mvarId!.assign (← mkEqRefl lhsUse)
        -- Pass 2b: collect continuation goal and discharge remaining propositional side conditions.
        let mut contGoals : List (MVarId × Nat) := []
        let mut allOk := true
        for i in [:mvars.size] do
          let mv := mvars[i]!
          if ← mv.mvarId!.isAssigned then continue
          let mvTy ← instantiateMVars (← mv.mvarId!.getType)
          if let some nBinders ← progEntailsContBinders? mvTy then
            contGoals := contGoals ++ [(mv.mvarId!, nBinders)]
            continue
          if !(← isProp mvTy) then
            allOk := false
            break
          if ← tryCloseGoalWith mv.mvarId! (← `(tactic| first | rfl | decide)) then
            continue
          allOk := false
          break
        if !allOk || contGoals.length > 1 then return false
        let pf ← instantiateMVars (mkAppN thm mvars)
        if ← isDefEq (← inferType pf) target0 then
          goal.assign pf
          let finalGoals ← contGoals.mapM fun (g, nBinders) =>
            if nBinders == 0 then pure g
            else do
              let (_, g') ← g.introN nBinders
              return g'
          replaceMainGoal finalGoals
          restoreConcreteEntailsGoal
          return true
        return false
    if ok then return true
  return false

def inspectProgGoal : TacticM (Nat × Option Nat × Bool) := withMainContext do
  match ← extractProgEntails? (← instantiateMVars (← (← getMainGoal).getType)) with
  | some (_, _, r) =>
      let rW ← whnfR r
      if let some ba := matchApp? rW ``wpBlockTerm 12 then
        let isEr := (← whnfR ba[2]!).isConstOf ``LeakModel.erased
        pure (2, ← evalNatLit? ba[10]!, isEr)
      else if let some ta := matchApp? rW ``wpTerm 10 then
        pure (1, none, (← whnfR ta[2]!).isConstOf ``LeakModel.erased)
      else if let some wa := matchApp? rW ``wpOps 10 then
        pure (3, none, (← whnfR wa[2]!).isConstOf ``LeakModel.erased)
      else if let some fa := matchApp? rW ``wpFnTerm 11 then
        pure (4, none, (← whnfR fa[2]!).isConstOf ``LeakModel.erased)
      else pure (0, none, false)
  | none => pure (0, none, false)

def isNonSteppableHead : TacticM Bool := withMainContext do
  let some (_, _, rhs0) ← extractProgEntails? (← instantiateMVars (← (← getMainGoal).getType)) | return true
  let rhs ← whnfR rhs0
  if let some wa := matchApp? rhs ``wpOps 10 then
    if let some (opHead, _) ← matchOpCons? wa[7]! then
      let h ← whnfR opHead
      return (matchApp? h ``Op.call 3).isSome || (matchApp? h ``Op.callInd 3).isSome ||
             (matchApp? h ``Op.syscall 2).isSome || (matchApp? h ``Op.isaRaw 2).isSome
  if let some ta := matchApp? rhs ``wpTerm 10 then
    let t ← whnfR ta[8]!
    return (matchApp? t ``Term.tailCall 3).isSome || (matchApp? t ``Term.tailCallInd 3).isSome ||
           (matchApp? t ``Term.switch 3).isSome || t.isConstOf ``Term.unreachable
  return false

/-- Classify the head op of a `wpOps` goal: `1 = isaRaw`, `2 = load`, `3 = store`, `0 = other`. -/
private def inspectHeadOpTag : TacticM Nat := withMainContext do
  let some (_, _, rhs0) ← extractProgEntails? (← instantiateMVars (← (← getMainGoal).getType)) | return 0
  if let some wa := matchApp? (← whnfR rhs0) ``wpOps 10 then
    if let some (opHead, _) ← matchOpCons? wa[7]! then
      let h ← whnfR opHead
      if (matchApp? h ``Op.isaRaw 2).isSome then return 1
      if (matchApp? h ``Op.load 2).isSome then return 2
      if (matchApp? h ``Op.store 3).isSome then return 3
  return 0

private def isNonEmptyWpOps : TacticM Bool := withMainContext do
  let some (_, _, rhs0) ← extractProgEntails? (← instantiateMVars (← (← getMainGoal).getType)) | return false
  if let some wa := matchApp? (← whnfR rhs0) ``wpOps 10 then
    return (← matchOpCons? wa[7]!).isSome
  return false

/-- Peel a leading `ProofLib.V4.uninitBupd L inner` on the RHS via `uninitBupd_intro`, optionally
    requiring `inner` to be an `.erased` WP (`wpFnTerm` / `wpBlockTerm` / `wpOps` / `wpTerm`). -/
def peelUninitBupdInGoal (requireErasedWp : Bool := false) : TacticM Bool := withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some (ops, pre, rhs0) ← extractProgEntails? target | return false
  let rhs ← whnfR rhs0
  let some ua := matchApp? rhs ``ProofLib.V4.uninitBupd 3 | return false
  let inner := ua[2]!
  if requireErasedWp then
    let innerW ← whnfR inner
    let isWp ← do
      if let some fa := matchApp? innerW ``wpFnTerm 11 then
        pure ((← whnfR fa[2]!).isConstOf ``LeakModel.erased)
      else if let some ba := matchApp? innerW ``wpBlockTerm 12 then
        pure ((← whnfR ba[2]!).isConstOf ``LeakModel.erased)
      else if let some wa := matchApp? innerW ``wpOps 10 then
        pure ((← whnfR wa[2]!).isConstOf ``LeakModel.erased)
      else if let some ta := matchApp? innerW ``wpTerm 10 then
        pure ((← whnfR ta[2]!).isConstOf ``LeakModel.erased)
      else pure false
    if !isWp then return false
  let mv ← mkFreshExprMVar (mkEntailsExpr ops pre inner)
  let pf := mkApp5 (mkConst ``entails_uninitBupd_intro) ops.propTy ua[1]! pre inner mv
  if ← isDefEq (← inferType pf) target then
    goal.assign pf
    replaceMainGoal [mv.mvarId!]
    return true
  return false

private def runProgEnter : TacticM Unit := do
  let _ ← peelUninitBupdInGoal false
  let _ ← normalizeFnAndArgsInGoal
  if !(← runProgFastStep true) then
    ensureIpmEntailsGoal
    if !(← ProofLib.V4.Tactics.runWpErasedEnter none true) then
      evalTactic (← `(tactic| wp_erased_enter))
  let _ ← normalizeRemapInGoal; restoreConcreteEntailsGoal

private def runProgStepsLoop (stopAtBr : Bool) (maxSteps : Nat := 128) : TacticM Unit :=
  withOptions (fun o => maxRecDepth.set o (Nat.max (maxRecDepth.get o) 65536)) <| withMainContext do
  let mut didProgress := false
  let mut enteredBlock ← if (← getGoals).isEmpty then pure false else isNonEmptyWpOps
  let mut hitBr := false
  let mut visitedBlocks : Array Nat := #[]
  for _ in [:maxSteps] do
    if (← getGoals).isEmpty then break
    let oldGoal ← getMainGoal
    let oldGoalType ← instantiateMVars (← oldGoal.getType)
    let nUninit ← peelUninitBupdInGoal true
    let (goalKind, blkId?, isErasedWp) ← inspectProgGoal
    if !isErasedWp then
      if nUninit then didProgress := true
      break
    let isCycleBlk := goalKind == 2 && match blkId? with | some b => visitedBlocks.contains b | none => false
    if isCycleBlk then
      if nUninit then didProgress := true
      break
    let n0 ← normalizeFnAndArgsInGoal
    let n1 ← if (← getGoals).isEmpty then pure false else normalizeRemapInGoal
    let n2 ← if (← getGoals).isEmpty then pure false else runProgPurePrefix
    let (goalKind', blkId'?, _) ← if (← getGoals).isEmpty then pure (0, none, false) else inspectProgGoal
    let isCycleNow := goalKind' == 2 && match blkId'? with | some b => visitedBlocks.contains b | none => false
    let canEnterBlk := !isCycleNow && (if stopAtBr then !enteredBlock && !hitBr else true)
    let n3 ← if (← getGoals).isEmpty then pure false else runProgFastStep canEnterBlk
    if n3 && (goalKind' == 2 || goalKind' == 4) && !(← getGoals).isEmpty then
      let (postKind, _, _) ← inspectProgGoal
      if postKind == 3 then
        enteredBlock := true
        if let some b := blkId'? then visitedBlocks := visitedBlocks.push b
    if n3 && goalKind' == 1 && !(← getGoals).isEmpty then
      let (postKind, _, _) ← inspectProgGoal
      if postKind == 2 && stopAtBr && enteredBlock then hitBr := true
    let mut n4 := false
    if !(n0 || n1 || n2 || n3) && !hitBr && !(← getGoals).isEmpty then
      let skipFallback := isCycleNow || (stopAtBr && (goalKind' == 2 && enteredBlock))
      if !skipFallback then
        let opTag ← if goalKind' == 3 then inspectHeadOpTag else pure 0
        if opTag == 1 then
          n4 ← runProgIsaRaw
        else if opTag == 2 then
          if let some s ← extractErasedLoad? false then
            n4 ← runProgLoadScalarByte0 (some s)
            if !n4 then n4 ← runProgLoadScalarW32 (some s)
            if !n4 then n4 ← runProgLoadSlice false (some s)
            if !n4 then n4 ← runProgLoadExact (some s)
            if !n4 then n4 ← runProgLoadUninit (some s)
            if !n4 then n4 ← runProgLoadMixed (some s)
        else if opTag == 3 then
          n4 ← runProgStoreExact
      if !n4 && !skipFallback && goalKind' != 0 && !(← isNonSteppableHead) then
        let preFallbackTy ← instantiateMVars (← (← getMainGoal).getType)
        n4 ← tryWithBoundedHeartbeats 50000 do
          ensureIpmEntailsGoal; evalTactic (← `(tactic| wp_erased_step))
          restoreConcreteEntailsGoal
          if (← getGoals).isEmpty then
            return true
          else
            let postFallbackTy ← instantiateMVars (← (← getMainGoal).getType)
            return postFallbackTy != preFallbackTy
    if !(nUninit || n0 || n1 || n2 || n3 || n4) then break
    didProgress := true
    if (← getGoals).isEmpty then break
    let newGoal ← getMainGoal
    let newGoalType ← instantiateMVars (← newGoal.getType)
    if newGoal == oldGoal && newGoalType == oldGoalType then break
    if newGoalType == oldGoalType then break
  restoreConcreteEntailsGoal
  if !didProgress then
    throwError (if stopAtBr then "prog_steps_block: no `.erased` WP step applies in current block"
                else "prog_steps: no `.erased` WP step applies at the goal head")

syntax "prog_steps" (ppSpace num)? : tactic
syntax "prog_steps_block" (ppSpace num)? : tactic
syntax "prog_pure_n" num : tactic
syntax "prog_term" : tactic
syntax "prog_enter" : tactic
syntax "prog_pure" : tactic
syntax "prog_isa_raw" : tactic

elab_rules : tactic
  | `(tactic| prog_steps) => runProgStepsLoop false
  | `(tactic| prog_steps $n:num) => runProgStepsLoop false n.getNat
  | `(tactic| prog_steps_block) => runProgStepsLoop true
  | `(tactic| prog_steps_block $n:num) => runProgStepsLoop true n.getNat
  | `(tactic| prog_pure_n $n:num) => do
      if !(← runProgPurePrefix n.getNat) then throwError "prog_pure_n: no leading `Op.pure`"
      restoreConcreteEntailsGoal
  | `(tactic| prog_term) => do
      if !(← runProgFastStep false) then ensureIpmEntailsGoal; evalTactic (← `(tactic| wp_erased_term))
      restoreConcreteEntailsGoal
  | `(tactic| prog_enter) => runProgEnter
  | `(tactic| prog_pure) => do
      if !(← runProgPurePrefix 1) then ensureIpmEntailsGoal; evalTactic (← `(tactic| wp_erased_pure1))
      restoreConcreteEntailsGoal
  | `(tactic| prog_isa_raw) => do
      if !(← runProgIsaRaw) then throwError "prog_isa_raw: no registered `Op.isaRaw` stepper matches the goal head"
      restoreConcreteEntailsGoal

/-! ## 6. Memory, Concrete+Abstract Alloca Reclaim & Split, & Branch Tactics -/

syntax "prog_load" : tactic
syntax "prog_load_uninit" : tactic
syntax "prog_load_mixed" : tactic
syntax "prog_store" : tactic

elab_rules : tactic
  | `(tactic| prog_load) =>
      withOptions (fun o => maxRecDepth.set o (Nat.max (maxRecDepth.get o) 65536)) do
        if ← runProgLoadScalarByte0 then return
        if ← runProgLoadScalarW32 then return
        if ← runProgLoadExact then return
        try
          ensureIpmEntailsGoal; evalTactic (← `(tactic| wp_erased_load)); restoreConcreteEntailsGoal; return
        catch _ => pure ()
        if ← runProgLoadSlice then return
        if ← runProgLoadUninit then return
        if ← runProgLoadMixed then return
        throwError "prog_load: no matching `ptsTo` (exact, byte-0/.w32 scalar, or slice), `ptsToUninit`, or mixed `ptsTo + ptsToUninit` found for load address"
  | `(tactic| prog_load_uninit) =>
      withOptions (fun o => maxRecDepth.set o (Nat.max (maxRecDepth.get o) 65536)) do
        if !(← runProgLoadUninit) then throwError "prog_load_uninit: no matching `ptsToUninit` found for load address"
  | `(tactic| prog_load_mixed) =>
      withOptions (fun o => maxRecDepth.set o (Nat.max (maxRecDepth.get o) 65536)) do
        if !(← runProgLoadMixed) then throwError "prog_load_mixed: no adjacent mixed `ptsTo` + `ptsToUninit` region found for load address"
  | `(tactic| prog_store) =>
      withOptions (fun o => maxRecDepth.set o (Nat.max (maxRecDepth.get o) 65536)) do
        if ← runProgStoreExact then return
        ensureIpmEntailsGoal; evalTactic (← `(tactic| wp_erased_store)); restoreConcreteEntailsGoal

/-- Extract the base pointer of a `base + off` address or return `e` unchanged. -/
private def stripAddOffset (e : Expr) : Expr :=
  let eC := e.consumeMData
  if let some a := matchApp? eC ``HAdd.hAdd 6 then a[4]!.consumeMData else eC

/-- Expand scalar `ptsToU*` wrappers in `sepConj` trees ONLY when their base pointer matches one of
    the target `ptsToUninit` base addresses (leaving user-frame `ptsToU64` untouched). -/
private partial def expandTargetedScalarPtsToInExpr (ops : IpmOps) (targetBases : Array Expr)
    (e : Expr) (fuel : Nat := 24) : MetaM (Expr × Bool) := do
  if fuel == 0 || targetBases.isEmpty then return (e, false)
  let eC := e.consumeMData
  if isScalarPtsToHead eC then
    if let some (pAddr, _, _, true) ← matchPtsTo? ops eC then
      let pBase := stripAddOffset pAddr
      let mut hit := false
      for tb in targetBases do
        if ← withTransparency .reducible <| isDefEq pBase tb then
          hit := true; break
      if hit then
        if let some e' ← unfoldScalarPtsTo? eC then
          return (e', true)
  if let some (a, b) := matchSepConj? ops eC then
    let ((a', ca), (b', cb)) :=
      (← expandTargetedScalarPtsToInExpr ops targetBases a (fuel - 1),
       ← expandTargetedScalarPtsToInExpr ops targetBases b (fuel - 1))
    if ca || cb then
      let combined := if !eC.getAppFn.isConstOf ``IpmLogic.sepConj && ops.sepConjFn?.isSome then mkSepConjExpr ops a' b'
        else mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic a' b'
      return (combined, true)
  return (e, false)

/-- Reclaim stack allocas for BOTH abstract `IpmLogic.ptsToUninit` / `midAllocaRes` AND concrete
    `AtomSep.ptsToUninit` / `allocaRes` (cancelling `midAllocaRes` pure bounds and reclaiming
    targeted scalar `ptsToU*` stack slots), preserving concrete `⊢`. -/
private def evalBv64ReclaimConst? (e : Expr) : MetaM (Option (Nat × Expr)) := do
  let eC := e.consumeMData
  if let some (w, k) ← extractBvLit? eC then
    if w == 64 then
      let rhs := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit k)
      if ← withTransparency .default <| isDefEq eC rhs then
        return some (k, ← mkEqRefl rhs)
  if eC.isAppOfArity ``BitVec.ofNat 2 then
    if (← evalNatLit? eC.getAppArgs[0]!) == some 64 then
      if let some k ← evalNatLit? eC.getAppArgs[1]! then
        let rhs := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit k)
        if ← withTransparency .default <| isDefEq eC rhs then
          return some (k, ← mkEqRefl rhs)
  return none

private partial def fastParseAddrConst? (e : Expr) : MetaM (Expr × Nat × Expr) := do
  let eC := e.consumeMData
  if eC.isAppOfArity ``HAdd.hAdd 6 then
    let lhs := eC.getAppArgs[4]!.consumeMData
    let rhs := eC.getAppArgs[5]!.consumeMData
    if let some (kR, hR) ← evalBv64ReclaimConst? rhs then
      let (base, kL, hL) ← fastParseAddrConst? lhs
      let kSum := kL + kR
      let pf := mkApp9 (mkConst ``bv64_reclaim_add_combine)
        lhs base (mkNatLit kL) (mkNatLit kR) (mkNatLit kSum) rhs hL hR (← mkEqRefl (mkNatLit kSum))
      return (base, kSum, pf)
  return (eC, 0, mkApp (mkConst ``bv64_reclaim_add_zero) eC)

private partial def fastInferByteLen? (bs : Expr) : MetaM (Option (Nat × Expr)) := do
  let bsC := bs.consumeMData
  if bsC.isAppOfArity ``Val.encodeLE 2 then
    let w := bsC.getAppArgs[0]!
    let v := bsC.getAppArgs[1]!
    let wW ← whnfR w
    let n? := match wW.constName? with
      | some ``MemW.w8 => some 1 | some ``MemW.w16 => some 2
      | some ``MemW.w32 => some 4 | some ``MemW.w64 => some 8
      | some ``MemW.w128 => some 16 | _ => none
    if let some n := n? then
      return some (n, mkApp2 (mkConst ``Val.encodeLE_length) w v)
  match bsC.getAppFn.constName?, bsC.getAppArgs with
  | some ``AsmCore.leBytes16, #[_] => return some (2, ← mkEqRefl (mkNatLit 2))
  | some ``AsmCore.leBytes32, #[_] => return some (4, ← mkEqRefl (mkNatLit 4))
  | some ``AsmCore.leBytes64, #[_] => return some (8, ← mkEqRefl (mkNatLit 8))
  | some ``AsmCore.leBytes128, #[_] => return some (16, ← mkEqRefl (mkNatLit 16))
  | some ``List.set, #[α, xs, i, x] =>
      if let some (n, pf) ← fastInferByteLen? xs then
        return some (n, mkApp6 (mkConst ``list_length_set_eq) α xs i (mkNatLit n) x pf)
  | some ``List.nil, _ => return some (0, ← mkEqRefl (mkNatLit 0))
  | some ``List.cons, #[_, _, tl] =>
      if let some (nTl, pfTl) ← fastInferByteLen? tl then
        let n := nTl + 1
        let pf ← mkAppM ``congrArg #[mkConst ``Nat.succ, pfTl]
        return some (n, pf)
  | some ``HAppend.hAppend, #[_, _, _, _, a, b] =>
      if let some (na, pfa) ← fastInferByteLen? a then
        if let some (nb, pfb) ← fastInferByteLen? b then
          let n := na + nb
          let hApp ← mkAppOptM ``List.length_append #[none, some a, some b]
          let hCongr ← mkCongr (← mkCongrArg (mkConst ``Nat.add) pfa) pfb
          return some (n, ← mkEqTrans hApp hCongr)
  | _, _ => pure ()
  inferByteListLen? bs

private partial def buildSepPullPtr? (ops : IpmOps) (e target : Expr) : MetaM (Option (Expr × Expr)) := do
  if e == target then
    let emp := mkApp2 (mkConst ``IpmLogic.emp) ops.propTy ops.logic
    return some (emp, mkApp3 (mkConst ``sepConj_pull_here) ops.propTy ops.logic e)
  match matchSepConj? ops e with
  | some (a, b) =>
      if a == target then
        return some (b, mkApp4 (mkConst ``sepConj_pull_left_atom) ops.propTy ops.logic a b)
      if b == target then
        return some (a, mkApp4 (mkConst ``sepConj_pull_right_atom) ops.propTy ops.logic a b)
      if let some (r, hA) ← buildSepPullPtr? ops a target then
        let rest := mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic r b
        return some (rest, mkApp7 (mkConst ``sepConj_pull_left_eq) ops.propTy ops.logic a target r b hA)
      if let some (r, hB) ← buildSepPullPtr? ops b target then
        let rest := mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic a r
        return some (rest, mkApp7 (mkConst ``sepConj_pull_right_eq) ops.propTy ops.logic a b target r hB)
      return none
  | none => return none

private def buildSepPullFast? (ops : IpmOps) (e target : Expr) : MetaM (Option (Expr × Expr)) := do
  if let some hit ← buildSepPullPtr? ops e target then return some hit
  buildSepPullExact? ops e target

private structure FastReclaimChunk where
  atom : Expr
  addr : Expr
  off : Nat
  len : Nat
  hAddrFlat : Expr -- `addr = base + BitVec.ofNat 64 (baseOff + off)`
  absOff : Nat
  reclaimPf : Expr -- `L.Entails atom (L.bupd (L.ptsToUninit addr len))`
  deriving Inhabited

/-- Fast O(N) contiguous stack reclaimer avoiding `bv_omega`, `simp`, and default-transparency
    `SepProp` `isDefEq` when merging mixed `ptsTo`/`ptsToUninit` stack pieces into `ptsToUninit base total`. -/
private def fastBuildContiguousReclaim? (ops : IpmOps) (lhs base totalExpr : Expr) :
    MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let some total ← evalNatLit? totalExpr | return none
  if total == 0 then return none
  let (rootBase, baseOff, hBaseFlat) ← fastParseAddrConst? base
  let atoms := flattenSepConj ops lhs
  let mut chunks : Array FastReclaimChunk := #[]
  for atom in atoms do
    if let some (addr, lenExpr) := matchPtsToUninit? ops atom then
      let (aBase, aOff, hAFlat) ← fastParseAddrConst? addr
      if aOff ≥ baseOff && (aBase == rootBase || (← withTransparency .reducible <| isDefEq aBase rootBase)) then
        if let some len ← evalNatLit? lenExpr then
          let pf := mkApp4 (mkConst ``bupd_reclaim_uninit) ops.propTy ops.logic addr (mkNatLit len)
          let okLen ← pure (lenExpr == mkNatLit len) <||> (withTransparency .default <| isDefEq lenExpr (mkNatLit len))
          if okLen then
            chunks := chunks.push { atom, addr, off := aOff - baseOff, len, hAddrFlat := hAFlat, absOff := aOff, reclaimPf := pf }
    else if let some (addr, dq, bs, unfolded) ← matchPtsTo? ops atom then
      if (← whnfR dq).isConstOf ``Dfrac.full then
        let (aBase, aOff, hAFlat) ← fastParseAddrConst? addr
        if aOff ≥ baseOff && (aBase == rootBase || (← withTransparency .reducible <| isDefEq aBase rootBase)) then
          if let some (len, lenPf) ← fastInferByteLen? bs then
            let pf :=
              if unfolded then
                mkApp8 (mkConst ``bupd_reclaim_of_eq_ptsTo_len)
                  ops.propTy ops.logic atom addr bs (mkNatLit len) (mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) ops.propTy atom) lenPf
              else
                mkApp6 (mkConst ``bupd_reclaim_ptsTo_len)
                  ops.propTy ops.logic addr bs (mkNatLit len) lenPf
            chunks := chunks.push { atom, addr, off := aOff - baseOff, len, hAddrFlat := hAFlat, absOff := aOff, reclaimPf := pf }
  -- Greedy contiguous cover of `[0, total)`.
  let mut used : Array Bool := Array.replicate chunks.size false
  let mut cover : Array FastReclaimChunk := #[]
  let mut cur : Nat := 0
  while cur < total do
    let mut bestIdx? : Option Nat := none
    let mut bestLen : Nat := 0
    for i in [:chunks.size] do
      if !used[i]! then
        let c := chunks[i]!
        if c.off == cur && c.len > 0 && cur + c.len ≤ total then
          if c.len > bestLen then
            bestIdx? := some i; bestLen := c.len
    match bestIdx? with
    | some i =>
        used := used.set! i true
        cover := cover.push chunks[i]!
        cur := cur + chunks[i]!.len
    | none => return none
  if cover.isEmpty then return none
  let first := cover[0]!
  let some (rest0, pull0) ← buildSepPullFast? ops lhs first.atom | return none
  let mut curC : Expr := first.atom
  let mut curR : Expr := rest0
  let mut curPull : Expr := pull0
  let mut curRec : Expr := first.reclaimPf
  let mut curLen : Nat := first.len
  for i in [1:cover.size] do
    let c := cover[i]!
    let some (nextR, pullStep) ← buildSepPullFast? ops curR c.atom | return none
    let nextPull := mkApp9 (mkConst ``sepConj_pull_group_cons)
      ops.propTy ops.logic lhs curC curR c.atom nextR curPull pullStep
    let hAddr := mkApp9 (mkConst ``bv64_reclaim_addr_step)
      first.addr c.addr rootBase (mkNatLit first.absOff) (mkNatLit c.absOff) (mkNatLit curLen)
      first.hAddrFlat c.hAddrFlat (← mkEqRefl (mkNatLit c.absOff))
    let nextLen := curLen + c.len
    let hSum ← mkEqRefl (mkNatLit nextLen)
    let nextRec := mkAppN (mkConst ``bupd_reclaim_merge)
      #[ops.propTy, ops.logic, curC, c.atom, first.addr, c.addr,
        mkNatLit curLen, mkNatLit c.len, mkNatLit nextLen,
        curRec, c.reclaimPf, hAddr, hSum]
    curC := mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic curC c.atom
    curR := nextR; curPull := nextPull; curRec := nextRec; curLen := nextLen
  -- Align `first.addr` with `base` and `mkNatLit total` with `totalExpr` if needed (O(1) proof!).
  let hA ← if first.addr == base then mkEqRefl base else mkEqTrans first.hAddrFlat (← mkEqSymm hBaseFlat)
  let hN ← if mkNatLit total == totalExpr then mkEqRefl totalExpr else mkEqRefl (mkNatLit total)
  let finalRec :=
    if first.addr == base && mkNatLit total == totalExpr then curRec
    else mkAppN (mkConst ``bupd_reclaim_ptsToUninit_eq)
      #[ops.propTy, ops.logic, curC, first.addr, base, mkNatLit total, totalExpr, curRec, hA, hN]
  let hSplit := mkApp5 (mkConst ``IpmLogic.entails_of_eq)
    ops.propTy ops.logic lhs (mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic curC curR) curPull
  return some (curC, curR, hSplit, finalRec)

private def stepFastProgReclaim (goal : MVarId) : TacticM Bool := do
  goal.withContext do
    let gType ← instantiateMVars (← goal.getType)
    let some (ops, lhs, rhs) ← extractProgEntails? gType | return false
    let some body := matchBupd? ops rhs | return false
    if isIpmEmp ops body then
      goal.assign (mkApp3 (mkConst ``bupd_reclaim_emp) ops.propTy ops.logic lhs)
      replaceMainGoal []; return true
    if let some (base, total) := matchPtsToUninit? ops body then
      if let some (c, r, hSplit, hRec) ← fastBuildContiguousReclaim? ops lhs base total then
        let pf := mkApp9 (mkConst ``bupd_reclaim_solo_entails)
          ops.propTy ops.logic lhs c r base total hSplit hRec
        goal.assign pf; replaceMainGoal []; return true
      return false
    if let some (a, b) := matchSepConj? ops body then
      if let some (x, y) := matchSepConj? ops a then
        let rhs' := mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic x
          (mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic y b)
        let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs
          (mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic rhs'))
        goal.assign (mkApp7 (mkConst ``bupd_reclaim_rhs_assoc) ops.propTy ops.logic lhs x y b mv)
        replaceMainGoal [mv.mvarId!]; return true
      if isIpmEmp ops a then
        let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs
          (mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic b))
        goal.assign (mkApp5 (mkConst ``bupd_reclaim_emp_left) ops.propTy ops.logic lhs b mv)
        replaceMainGoal [mv.mvarId!]; return true
      if isIpmEmp ops b then
        let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs
          (mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic a))
        goal.assign (mkApp5 (mkConst ``bupd_reclaim_emp_right) ops.propTy ops.logic lhs a mv)
        replaceMainGoal [mv.mvarId!]; return true
      if let some phi := matchPure? ops a then
        if let some (rest, hPull) ← buildSepPullFast? ops lhs a then
          let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic rest
            (mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic b))
          goal.assign (mkApp8 (mkConst ``bupd_reclaim_pure_cancel) ops.propTy ops.logic lhs rest b phi hPull mv)
          replaceMainGoal [mv.mvarId!]; return true
        if let some hPhi ← tryProvePure? phi then
          let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs
            (mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic b))
          goal.assign (mkApp7 (mkConst ``bupd_reclaim_pure_conj) ops.propTy ops.logic lhs b phi hPhi mv)
          replaceMainGoal [mv.mvarId!]; return true
        return false
      if let some (base, total) := matchPtsToUninit? ops a then
        if let some (c, r, hSplit, hRec) ← fastBuildContiguousReclaim? ops lhs base total then
          let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic r
            (mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic b))
          let pf := mkAppN (mkConst ``bupd_reclaim_frame_entails)
            #[ops.propTy, ops.logic, lhs, c, r, b, base, total, hSplit, hRec, mv]
          goal.assign pf; replaceMainGoal [mv.mvarId!]; return true
        return false
      if (matchPtsToUninit? ops b).isSome then
        let rhs' := mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic b a
        let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs
          (mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic rhs'))
        goal.assign (mkApp6 (mkConst ``bupd_reclaim_rhs_comm) ops.propTy ops.logic lhs a b mv)
        replaceMainGoal [mv.mvarId!]; return true
    return false

private def runFastProgReclaim : TacticM Bool := do
  let mut madeProgress := false
  for _ in [:32] do
    let gs ← getGoals
    if gs.isEmpty then return true
    if ← stepFastProgReclaim gs.head! then
      madeProgress := true
    else break
  if !madeProgress then return false
  let gs ← getGoals
  if gs.isEmpty then return true
  -- Strip outer `|==>` if no `ptsToUninit` target remains on RHS and no `|==>` remains on LHS.
  let g := gs.head!
  g.withContext do
    let gType ← instantiateMVars (← g.getType)
    if let some (ops, lhs, rhs) ← extractProgEntails? gType then
      if let some body := matchBupd? ops rhs then
        let rhsHasUninit := (flattenSepConj ops body).any fun a => (matchPtsToUninit? ops a).isSome
        let lhsHasBupd := (flattenSepConj ops lhs).any fun a => (matchBupd? ops a).isSome
        if !rhsHasUninit && !lhsHasBupd then
          let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs body)
          g.assign (mkApp5 (mkConst ``bupd_reclaim_intro) ops.propTy ops.logic lhs body mv)
          replaceMainGoal [mv.mvarId!]
          if ← withTransparency .reducible <| isDefEq lhs body then
            mv.mvarId!.assign (mkApp3 (mkConst ``IpmLogic.entails_refl) ops.propTy ops.logic lhs)
            replaceMainGoal []
  return true

def runProgReclaim : TacticM Unit :=
  withOptions (fun o => maxRecDepth.set o (Nat.max (maxRecDepth.get o) 65536)) <| withMainContext do
  ensureIpmEntailsGoal
  let g0 ← getMainGoal
  if let some (_, _, rhs0) ← extractProgEntails? (← instantiateMVars (← g0.getType)) then
    if let some ta := matchApp? (← whnfR rhs0) ``wpTerm 10 then
      if (matchApp? (← whnfR ta[8]!) ``Term.ret 1).isSome then
        if !(← runProgFastStep false) then
          evalTactic (← `(tactic| refine ProofLib.V4.Tactics.wpTerm_ret_erased_step ?_))
  let goal ← getMainGoal
  if let some (ops, lhs, rhs) ← extractProgEntails? (← instantiateMVars (← goal.getType)) then
    let (lhs1, cl1) ← expandAllocaContainersInExpr ops lhs
    let (rhs1, cr1) ← expandAllocaContainersInExpr ops rhs
    let mut targetBases : Array Expr := #[]
    if let some rhsBody := matchBupd? ops rhs1 then
      for ra in flattenSepConj ops rhsBody do
        if let some (uAddr, _) := matchPtsToUninit? ops ra then
          targetBases := targetBases.push (stripAddOffset uAddr)
    let (lhs2, cl2) ← expandTargetedScalarPtsToInExpr ops targetBases lhs1
    if cl1 || cl2 || cr1 then
      replaceMainGoal [← goal.change (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs2 rhs1)]
  -- Cancel matching pure bounds conjuncts (`⌜(ab i).toNat + sz ≤ 2^64⌝`) from `midAllocaRes` before
  -- reclaiming so `ptsToUninit` sits directly under `|==>`.
  for _ in [:16] do
    let gCur ← getMainGoal
    let some (ops, lhs, rhs) ← extractProgEntails? (← instantiateMVars (← gCur.getType)) | break
    let some rhsBody := matchBupd? ops rhs | break
    let mut matched := false
    for ra in flattenSepConj ops rhsBody do
      if (matchPure? ops ra).isSome then
        if let some (fL, hL) ← pullAtomBounded? ops lhs ra then
          if let some (fR, hR) ← pullAtomBounded? ops rhsBody ra then
            let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic fL
              (mkApp3 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic fR))
            let pf := mkAppN (mkConst ``bupd_reclaim_match_atom)
              #[ops.propTy, ops.logic, lhs, fL, rhsBody, fR, ra, hL, hR, mv]
            if ← isDefEq (← inferType pf) (← gCur.getType) then
              gCur.assign pf
              replaceMainGoal [mv.mvarId!]
              matched := true
              break
    if !matched then break
  -- Fast O(N) path for mixed `ptsTo`/`ptsToUninit` contiguous stack pieces; fall back to `runWpAllocaReclaim` only if needed.
  let fastOk ← runFastProgReclaim
  let needsFallback ← do
    let gs ← getGoals
    if gs.isEmpty then pure false
    else if !fastOk then pure true
    else
      gs.head!.withContext do
        let some (ops, _, rhs) ← extractProgEntails? (← instantiateMVars (← gs.head!.getType)) | return false
        return (matchBupd? ops rhs).isSome
  if needsFallback then
    runWpAllocaReclaim false
  restoreConcreteEntailsGoal

syntax "prog_alloca_reclaim" : tactic
syntax "prog_reclaim" : tactic
elab_rules : tactic
  | `(tactic| prog_alloca_reclaim) => runProgReclaim
  | `(tactic| prog_reclaim) => runProgReclaim

private def resolveGoalIpmOps? (target : Expr) : MetaM (Option IpmOps) := do
  if let some (ops, _, _) ← extractProgEntails? target then return some ops
  if let some (ty, _, _) := target.eq? then
    if let some logic ← synthInstance? (mkApp (mkConst ``IpmLogic) ty) then
      return some (← mkIpmOps ty logic)
  return none

private partial def findMatchingPtsToUninit? (ops : IpmOps) (e baseExpr : Expr)
    (expectedSum? : Option Nat) : MetaM (Option (Expr × Expr × Expr)) := do
  let eC := e.consumeMData
  if let some (subBase, subLen) := matchPtsToUninit? ops eC then
    if ← withTransparency .reducible <| isDefEq subBase baseExpr then
      let lenOk ← match expectedSum?, ← evalNatLit? subLen with
        | some s, some l => pure (s == l)
        | _, _ => pure true
      if lenOk then return some (eC, subBase, subLen)
  if let some (a, b) := matchSepConj? ops eC then
    if let some hit ← findMatchingPtsToUninit? ops a baseExpr expectedSum? then return some hit
    return ← findMatchingPtsToUninit? ops b baseExpr expectedSum?
  if let some body := matchBupd? ops eC then
    return ← findMatchingPtsToUninit? ops body baseExpr expectedSum?
  return none

private def buildFlatLayoutExpr (ops : IpmOps) (_sub subBase : Expr) (sizeExprs : Array Expr) :
    MetaM (Option Expr) := do
  let useC := ops.ptsToUninitFn?.isSome && ops.sepConjFn?.isSome
  let mkPts (a l : Expr) := if useC then mkApp2 ops.ptsToUninitFn?.get! a l else mkApp4 (mkConst ``IpmLogic.ptsToUninit) ops.propTy ops.logic a l
  let mkSep (p q : Expr) := if useC then mkSepConjExpr ops p q else mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic p q
  if sizeExprs.isEmpty then
    return some (if useC then ops.empFn?.getD (mkApp2 (mkConst ``IpmLogic.emp) ops.propTy ops.logic)
                 else mkApp2 (mkConst ``IpmLogic.emp) ops.propTy ops.logic)
  let mut pieces : Array Expr := #[]
  let mut off : Nat := 0
  for s in sizeExprs do
    let some n ← evalNatLit? s | return none
    let addr ← if off == 0 then pure subBase
      else mkAppM ``HAdd.hAdd #[subBase, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit off)]
    pieces := pieces.push (mkPts addr s)
    off := off + n
  return some (pieces.pop.foldr mkSep pieces.back!)

/-- Split `ptsToUninit base total` (abstract `IpmLogic.ptsToUninit` OR concrete
    `AtomSep.ptsToUninit`, automatically unfolding `midAllocaRes` / `allocaRes` first) into flat
    contiguous slices `[n₁, n₂, ...]` without trailing `emp` or nested `(base + n₁) + n₂`. -/
private def runProgAllocaSplit (baseStx : Syntax) (sizesStx : Array Syntax) : TacticM Unit :=
  withMainContext do
    let goal ← getMainGoal
    let target0 ← instantiateMVars (← goal.getType)
    let some ops ← resolveGoalIpmOps? target0
      | throwError "prog_alloca_split: goal must be an `IpmLogic` entailment or equality"
    let mut g := goal
    if let some (_, lhs, rhs) ← extractProgEntails? target0 then
      let (lhs', changed) ← expandAllocaContainersInExpr ops lhs
      if changed then g ← g.change (mkEntailsExpr ops lhs' rhs); replaceMainGoal [g]
    else if let some (_, lhs, rhs) := target0.eq? then
      let (lhs', changed) ← expandAllocaContainersInExpr ops lhs
      if changed then g ← g.change (← mkEq lhs' rhs); replaceMainGoal [g]
    g.withContext do
      let target ← instantiateMVars (← g.getType)
      let baseExpr ← elabTerm baseStx (some (mkApp (mkConst ``BitVec) (mkNatLit 64)))
      let sizeExprs ← sizesStx.mapM (fun s => elabTerm s (some (mkConst ``Nat)))
      let nsExpr := packListPrefix (mkConst ``Nat) sizeExprs.toList none
      let searchRoot := match ← extractProgEntails? target, target.eq? with
        | some (_, lhs, _), _ => lhs
        | _, some (_, lhs, _) => lhs
        | _, _ => target
      let expectedSum? ← sizeExprs.foldlM (init := some 0) fun acc s => do
        match acc, ← evalNatLit? s with | some k, some n => pure (some (k + n)) | _, _ => pure none
      let some (sub, subBase, subLen) ← findMatchingPtsToUninit? ops searchRoot baseExpr expectedSum?
        | throwError "prog_alloca_split: no matching `ptsToUninit` found at base `{baseExpr}`"
      let sumExpr ← mkAppM ``List.sum #[nsExpr]
      let proveArith (ty : Expr) (msg : MessageData) : TacticM Expr := do
        let mv ← mkFreshExprMVar (some ty)
        if ← tryCloseGoalWith mv.mvarId! (← `(tactic| first | decide | omega)) then instantiateMVars mv
        else throwError msg
      let hEq ← if ← withTransparency .default <| isDefEq subLen sumExpr then mkEqRefl subLen
        else proveArith (← mkEq subLen sumExpr) m!"prog_alloca_split: could not prove `{subLen} = {nsExpr}.sum`"
      let hSum ← proveArith (← mkAppM ``LE.le #[sumExpr, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]])
        m!"prog_alloca_split: could not prove `{nsExpr}.sum ≤ 2 ^ 64`"
      let pfRaw ← mkAppOptM ``ptsToUninit_eq_layoutAt
        #[some ops.propTy, some ops.logic, some subBase, some subLen, some nsExpr, some hEq, some hSum]
      let tryCast (rhs : Expr) : MetaM (Option Expr) := do
        let eqTy ← mkEq sub rhs
        if ← withTransparency .default <| isDefEq (← inferType pfRaw) eqTy then
          return some (mkApp2 (mkConst ``id [Level.zero]) eqTy pfRaw)
        return none
      let cleanFlat? ← match ← buildFlatLayoutExpr ops sub subBase sizeExprs with
        | some r => tryCast r
        | none => pure none
      let eqPf ← match cleanFlat? with
        | some pf => pure pf
        | none =>
            let r ← denormalizeIpmExpr ops (mkApp5 (mkConst ``allocaLayoutAt) ops.propTy ops.logic subBase (mkNatLit 0) nsExpr)
            pure ((← tryCast r).getD pfRaw)
      let rwRes ← g.rewrite target eqPf
      replaceMainGoal [← g.replaceTargetEq rwRes.eNew rwRes.eqProof]
    restoreConcreteEntailsGoal

syntax "prog_alloca_split " term " into " "[" term,* "]" : tactic
elab_rules : tactic
  | `(tactic| prog_alloca_split $base into [$sizes,*]) =>
      runProgAllocaSplit base sizes.getElems

end

/-- Resolve or split an `if c = true then t else f` goal (produced by `Term.condBr`).
    - `prog_branch_true [by tac]`: resolves the true branch (`c = true`).
    - `prog_branch_false [by tac]`: resolves the false branch (`c = false`).
    - `prog_branch`: tries `prog_branch_true`, then `prog_branch_false`, else `split`. -/
syntax "prog_branch" : tactic
syntax "prog_branch_true" (" by " tacticSeq)? : tactic
syntax "prog_branch_false" (" by " tacticSeq)? : tactic
macro_rules
  | `(tactic| prog_branch_true) =>
      `(tactic| rw [ProofLib.Core.V5.ite_true_branch (by
        first | assumption | decide |
          (try simp only [ProofLib.V4.evalCmpPred,
            ProofLib.Core.V5.cmp_hi_iff, ProofLib.Core.V5.cmp_ls_iff,
            ProofLib.Core.V5.cmp_sub_eq_zero_iff, ProofLib.Core.V5.cmp_lt_signed_iff,
            ProofLib.Core.V5.cmp_ge_signed_iff, ProofLib.Core.V5.cmp_gt_signed_iff,
            ProofLib.Core.V5.cmp_le_signed_iff]
           try simp only [BitVec.ult, BitVec.ule, BitVec.slt, BitVec.sle, beq_iff_eq, bne_iff_ne, decide_eq_true_eq]
           first | omega | grind))])
  | `(tactic| prog_branch_true by $tac) =>
      `(tactic| rw [ProofLib.Core.V5.ite_true_branch (by $tac)])
  | `(tactic| prog_branch_false) =>
      `(tactic| rw [ProofLib.Core.V5.ite_false_branch (by
        first | assumption | decide |
          (rw [Bool.eq_false_iff]; intro hBrC
           try simp only [ProofLib.V4.evalCmpPred,
            ProofLib.Core.V5.cmp_hi_iff, ProofLib.Core.V5.cmp_ls_iff,
            ProofLib.Core.V5.cmp_sub_eq_zero_iff, ProofLib.Core.V5.cmp_lt_signed_iff,
            ProofLib.Core.V5.cmp_ge_signed_iff, ProofLib.Core.V5.cmp_gt_signed_iff,
            ProofLib.Core.V5.cmp_le_signed_iff] at hBrC
           try simp only [BitVec.ult, BitVec.ule, BitVec.slt, BitVec.sle, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hBrC
           first
           | omega
           | grind
           | (have hToNat := congrArg BitVec.toNat hBrC
              simp only [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_and] at hToNat
              omega)))])
  | `(tactic| prog_branch_false by $tac) =>
      `(tactic| rw [ProofLib.Core.V5.ite_false_branch (by $tac)])
  | `(tactic| prog_branch) =>
      `(tactic| first | prog_branch_true | prog_branch_false | split)

end ProofLib.Core.V5
