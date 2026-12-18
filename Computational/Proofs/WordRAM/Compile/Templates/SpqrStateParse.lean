/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SignalMsgParse -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.AutoCodec.Micro -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble
import Computational.Proofs.WordRAM.Compile.AutoCodec.Tactic
import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec
meta import Lean

/-!
# Macro-free SPQR State `prost` Wire Parser (`SpqrStateParse`, lane L1d)

Untrusted. Macro-free Word-RAM parser block `spqrParseBlock` executing `spqrMDecode bs` from
`BlobAt w m0 hb0 hp x (BitCodec.encode bs)` into `SpqrParseMPost fp hp x q0 m0 bs c'` (plus
`c'.data.regs rHpBase = hp`) within `spqrParseTimeBound bs` steps and `0` wide bits.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits wordsFor)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_queries)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec (SymRegs)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode fits_64 DetTAt
  DetTB detTAt_mono detTAt_ite_true1 detTAt_ite_false csym_reg_keep detTAt_csym_end)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes (SliceRef FlatPqState
  slotsToFlat setSlot clearRange v1MaxBytesTag v1EncTag v1DecTag SpqrMState spqrMInit
  spqrMFail spqrSkipNonEnd spqrEnterSub spqrFinishVal spqrDispatchSchema spqrFinishKey
  spqrMStep spqrMMeasure spqrMRunAux spqrMDecode rSpqrOk SliceChain FlatSpqrSlots
  SpqrParseMPost)
open Computational.Proofs.WordRAM.Compile.Templates.SignalMsgParse (rW rMask rPtr rBuf rRem
  rEnd rPos rDepth rMode rAcc rShift t1 t2 t3 fastReadCode slowReadCode readByteBlock
  readByteBlock_length smallP_iteCode SmBufSync smBufSync_of_eq SmRegKeep)
open Computational.Proofs.WordRAM.Compile.AutoCodec.Micro (AvoidRegs RegOnlyAvoid execs_avoidRegs
  execs_regOnly)

local notation "RIs" => List (RAMInstr numRegs)

public section

private meta def isNatLikeType (ty : Lean.Expr) : Bool :=
  let h := ty.cleanupAnnotations.getAppFn
  h.isConstOf ``Nat || h.isConstOf ``Int || h.isConstOf ``Fin

private meta partial def isArithProp (ty : Lean.Expr) : Bool :=
  let ty := ty.cleanupAnnotations
  let h := ty.getAppFn
  if h.isConstOf ``Eq || h.isConstOf ``Ne || h.isConstOf ``LE.le ||
     h.isConstOf ``LT.lt || h.isConstOf ``GE.ge || h.isConstOf ``GT.gt then
    let args := ty.getAppArgs
    args.size >= 1 && isNatLikeType args[0]!
  else if h.isConstOf ``Not then
    let args := ty.getAppArgs
    args.size == 1 && isArithProp args[0]!
  else if h.isConstOf ``And || h.isConstOf ``Or then
    let args := ty.getAppArgs
    args.size == 2 && (isArithProp args[0]! || isArithProp args[1]!)
  else false

private meta def hasRamAccess (e : Lean.Expr) : Bool :=
  (e.find? fun t => match t with
    | .const n _ => let s := n.getString!; s == "mem" || s == "regs" || s == "update"
    | _ => false).isSome

private meta def fvarsOverlap (a b : Lean.FVarIdSet) : Bool :=
  a.any fun fv => b.contains fv

private meta def fvarsSubset (a b : Lean.FVarIdSet) : Bool :=
  a.all fun fv => b.contains fv

private meta def pmOmegaCore (g : Lean.MVarId) : Lean.MetaM Unit := do
  if (← Lean.Meta.withReducibleAndInstances do
      let saved ← Lean.saveState
      try g.assumption; return true
      catch _ => Lean.restoreState saved; return false) then
    return
  if (← Lean.Meta.withReducible do
      let saved ← Lean.saveState
      try g.refl; return true
      catch _ => Lean.restoreState saved; return false) then
    return
  let isFalseGoal := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations.isConstOf ``False
  let g ← if isFalseGoal then pure g else do
    let some g' ← g.falseOrByContra | return
    pure g'
  g.withContext do
    let type ← g.getType
    let lctx ← Lean.getLCtx
    let tryFacts (facts : List Lean.Expr) : Lean.MetaM Bool := do
      let saved ← Lean.saveState
      try
        let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar type
        Lean.Elab.Tactic.Omega.omega facts g'.mvarId! {}
        let prf ← Lean.instantiateMVars g'
        g.assign prf
        return true
      catch _ =>
        Lean.restoreState saved
        return false
    let mut negFVar? : Option Lean.FVarId := none
    if !isFalseGoal then
      for decl in lctx do
        if decl.isImplementationDetail then continue
        negFVar? := some decl.fvarId
    let mut cands : Array (Lean.Expr × Lean.FVarIdSet × Bool × Bool) := #[]
    for decl in lctx do
      if decl.isImplementationDetail then continue
      if some decl.fvarId == negFVar? then continue
      let ty ← Lean.instantiateMVars decl.type
      if !isArithProp ty then continue
      if !(← Lean.Meta.isProp ty) then continue
      let fvs := (Lean.collectFVars {} ty).fvarSet
      let isAnd := ty.cleanupAnnotations.getAppFn.isConstOf ``And
      let isRam := hasRamAccess ty
      cands := cands.push (decl.toExpr, fvs, !isAnd, !isRam)
    if let some negFVar := negFVar? then
      let negExpr := Lean.mkFVar negFVar
      let negTy ← Lean.instantiateMVars (← Lean.Meta.inferType negExpr)
      if (← tryFacts [negExpr]) then return
      let goalRam := hasRamAccess negTy
      let seed0 := (Lean.collectFVars {} negTy).fvarSet
      let mut t1s : Array Lean.Expr := #[negExpr]
      let mut t1a : Array Lean.Expr := #[negExpr]
      let mut t1b : Array Lean.Expr := #[negExpr]
      let mut fvs1 := seed0
      for (e, fvs, nonAnd, nonRam) in cands do
        if (nonRam || goalRam) && fvarsOverlap fvs seed0 then
          t1b := t1b.push e
          if nonAnd then
            t1a := t1a.push e
            if fvarsSubset fvs seed0 then t1s := t1s.push e
          fvs1 := fvs.foldl (init := fvs1) fun acc fv => acc.insert fv
      if t1s.size > 1 && t1s.size < t1a.size && (← tryFacts t1s.toList) then return
      if t1a.size > 1 && (← tryFacts t1a.toList) then return
      if t1b.size > t1a.size && (← tryFacts t1b.toList) then return
      let mut t2 : Array Lean.Expr := #[negExpr]
      for (e, fvs, _, nonRam) in cands do
        if (nonRam || goalRam) && fvarsOverlap fvs fvs1 then
          t2 := t2.push e
      if t2.size > t1b.size && (← tryFacts t2.toList) then return
      let mut t3 : Array Lean.Expr := #[negExpr]
      for (e, _, _, nonRam) in cands do
        if nonRam then t3 := t3.push e
      if t3.size > t2.size && (← tryFacts t3.toList) then return
      let mut t4 : Array Lean.Expr := #[negExpr]
      for (e, _, _, _) in cands do
        t4 := t4.push e
      if (← tryFacts t4.toList) then return
    else
      let mut t3 : Array Lean.Expr := #[]
      for (e, _, _, nonRam) in cands do
        if nonRam then t3 := t3.push e
      if t3.size > 0 && (← tryFacts t3.toList) then return
      let mut t4 : Array Lean.Expr := #[]
      for (e, _, _, _) in cands do
        t4 := t4.push e
      if t4.size > 0 && (← tryFacts t4.toList) then return
    let allHyps := (← Lean.getLocalHyps).toList
    let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar type
    Lean.Elab.Tactic.Omega.omega allHyps g'.mvarId! {}
    let prf ← Lean.instantiateMVars g'
    g.assign prf

local syntax (name := pmOmegaTac) "pm_omega" : tactic

@[local tactic pmOmegaTac]
private meta def elabPmOmega : Lean.Elab.Tactic.Tactic
  | `(tactic| pm_omega) => Lean.Elab.Tactic.liftMetaFinishingTactic pmOmegaCore
  | _ => Lean.Elab.throwUnsupportedSyntax


/-! ## 1. Exported cost reservations, pure invariants, and `spqrMacroStep` equivalence -/

/-- Register (`xF = ⟨10, _⟩`) preserving the initial scratch frame base `hp` across `spqrParseBlock`. -/
abbrev rHpBase : Fin numRegs := ⟨10, by decide⟩

/-- List-reversal and payload-sum step reservation for downstream `SpqrStateSplitOut`. -/
@[expose] def spqrV1ListCost (st : FlatPqState) : Nat :=
  17 * (st.v1.encPts.length + st.v1.encPolys.length + st.v1.decPts.length) +
  (st.v1.encPts.map SliceRef.len).sum +
  (st.v1.encPolys.map SliceRef.len).sum +
  (st.v1.decPts.map SliceRef.len).sum

/-- Total step bound of `spqrParseBlock` on input `bs`. -/
@[expose] def spqrParseTimeBound (bs : CryptoVerification.E2E.Bytes) : Nat :=
  43 * bs.length + 50000 -
  match spqrMDecode bs with
  | some st => spqrV1ListCost st
  | none => 0

section PureInvariants

@[expose] def spqrStateListCost (s : SpqrMState) : Nat :=
  17 * (s.encPtsRev.length + s.encPolysRev.length + s.decPtsRev.length) +
  (s.encPtsRev.map SliceRef.len).sum +
  (s.encPolysRev.map SliceRef.len).sum +
  (s.decPtsRev.map SliceRef.len).sum

theorem spqrV1ListCost_slotsToFlat (slots : Nat → Nat) (ep epo dp : List SliceRef) :
    spqrV1ListCost (slotsToFlat slots ep epo dp) =
      17 * (ep.length + epo.length + dp.length) +
      (ep.map SliceRef.len).sum + (epo.map SliceRef.len).sum + (dp.map SliceRef.len).sum := by
  simp [spqrV1ListCost, slotsToFlat]

@[expose] def spqrUcSliceSum (s : SpqrMState) : Nat :=
  s.slots 85 + s.slots 87 + s.slots 89 + s.slots 91 + s.slots 93

@[expose] def ctxTier (c : Nat) : Nat :=
  if c = 0 then 0 else if c ≤ 3 then 1 else if c ≤ 7 then 2 else if c ≤ 12 then 3 else 4

theorem ctxTier_le_four (c : Nat) : ctxTier c ≤ 4 := by unfold ctxTier; split_ifs <;> pm_omega

@[expose] def OrderedEnds (lo topEnd : Nat) : List (Nat × Nat) → Prop
  | [] => lo = topEnd
  | (pCtx, pEnd) :: rest => lo ≤ pEnd ∧ pCtx ≤ 13 ∧ OrderedEnds pEnd topEnd rest

theorem orderedEnds_le_top : ∀ {lo topEnd : Nat} {stk : List (Nat × Nat)},
    OrderedEnds lo topEnd stk → lo ≤ topEnd
  | _, _, [], h => le_of_eq h
  | _, _, _ :: _, ⟨h1, _, h2⟩ => le_trans h1 (orderedEnds_le_top h2)

@[expose] def ValidParent (child pCtx : Nat) : Prop :=
  ctxTier child = ctxTier pCtx + 1 ∧
  (pCtx = 6 → child = 8 ∨ child = 9) ∧ (pCtx = 10 → child = 13) ∧
  pCtx ≠ 8 ∧ pCtx ≠ 9 ∧ pCtx ≠ 11 ∧ pCtx ≠ 12 ∧ pCtx ≠ 13

@[expose] def ValidMsgTiers : Nat → Nat → List (Nat × Nat) → Prop
  | d, _, [] => d = 0
  | d + 1, child, (pCtx, _) :: rest =>
    ctxTier pCtx = d ∧ ValidParent child pCtx ∧ ValidMsgTiers d pCtx rest
  | 0, _, _ :: _ => False

theorem validMsgTiers_len : ∀ {d c : Nat} {stk : List (Nat × Nat)},
    ValidMsgTiers d c stk → stk.length = d
  | 0, _, [], _ => rfl | _ + 1, _, [], h => nomatch h | 0, _, _ :: _, h => h.elim
  | _ + 1, _, _ :: _, ⟨_, _, h⟩ => by simp [validMsgTiers_len h]

/-- Slot-target & link-offset invariant when `s.mode ∈ 1 .. 8`. -/
@[expose] def ValidModeTarget (s : SpqrMState) : Prop :=
  s.mode ≤ 8 ∧ (3 ≤ s.mode → s.grpDepth = 0) ∧
  (s.mode = 3 → 1 ≤ s.target ∧ s.target ≤ 13 ∧ ValidParent s.target s.ctx ∧
    (s.target = 5 → s.ctx = 2) ∧
    (s.target = 7 → 1 ≤ s.nextVarTag ∧ s.nextVarTag ≤ 11) ∧
    (s.target = 8 ∨ s.target = 9 → s.curLinkIdx ≤ 4 ∧
      (s.curLinkIdx < 4 → s.curLinkIdx + 1 ≤ s.slots 19)) ∧
    (s.target = 13 → s.slots 82 = 1)) ∧
  (s.mode = 4 →
    (s.target = 4 ∨ s.target = 5 ∨ s.target = 7 ∨ s.target = 8 ∨
     s.target = 11 ∨ s.target = 17 ∨ s.target = 18 ∨
     (21 ≤ s.target ∧ s.target < 20 + 12 * s.slots 19) ∨ (68 ≤ s.target ∧ s.target ≤ 79) ∨
     (s.target = 96 ∧ s.slots 95 = 1) ∨ ((s.target = 100 ∨ s.target = 101) ∧ s.slots 99 = 1)) ∧
    (20 ≤ s.target → s.target < 80 →
      s.target = 21 + 12 * s.curLinkIdx ∨ s.target = 27 + 12 * s.curLinkIdx)) ∧
  (s.mode = 5 → s.target = 12 ∨ s.target = 15 ∨ (s.target = 83 ∧ s.slots 82 = 1)) ∧
  (s.mode = 6 → s.target = 103 ∧ s.slots 99 = 1) ∧
  (s.mode = 7 →
    (s.target = 2 ∨ s.target = 13 ∨
     (22 ≤ s.target ∧ s.target + 1 < 20 + 12 * s.slots 19) ∨ (68 ≤ s.target ∧ s.target ≤ 78) ∨
     ((s.target = 85 ∨ s.target = 87 ∨ s.target = 89 ∨ s.target = 91 ∨ s.target = 93) ∧
       s.slots 82 = 1)) ∧
    (20 ≤ s.target → s.target < 80 →
      s.target = 22 + 12 * s.curLinkIdx ∨ s.target = 24 + 12 * s.curLinkIdx ∨
      s.target = 28 + 12 * s.curLinkIdx ∨ s.target = 30 + 12 * s.curLinkIdx) ∧
    ((s.target = 85 ∨ s.target = 87) → s.slots 84 = 1)) ∧
  (s.mode = 8 → (s.target ≤ 1 ∧ s.slots 95 = 1) ∨ (s.target = 2 ∧ s.slots 99 = 1))

theorem validModeTarget_zero {s : SpqrMState} (hm : s.mode = 0) : ValidModeTarget s := by
  unfold ValidModeTarget; rw [hm]; pm_omega

/-- Unified structural invariant of `SpqrMState` (incorporating auth, UC-slice, and target-ctx). -/
structure SpqrMInv (topEnd : Nat) (s : SpqrMState) : Prop where
  pos_le     : s.pos ≤ s.curEnd
  ends_ord   : OrderedEnds s.curEnd topEnd s.msgStk
  tiers_ok   : ValidMsgTiers s.msgDepth s.ctx s.msgStk
  err_le     : s.err ≤ 1
  ctx_ok     : s.err = 0 → s.ctx ≤ 13 ∧ ctxTier s.ctx = s.msgDepth
  fail_state : s.err = 1 → s.pos = topEnd ∧ s.curEnd = topEnd ∧ s.msgDepth = 0 ∧
    s.msgStk = [] ∧ s.mode = 0 ∧ s.acc = 0 ∧ s.shift = 0
  depth_le   : s.msgDepth + s.grpDepth ≤ 100
  grp_len    : s.grpStk.length = s.grpDepth
  grp_tags   : ∀ g ∈ s.grpStk, 1 ≤ g ∧ g < 2 ^ 29
  shift_ok   : ∃ vi ≤ 9, s.shift = 7 * vi ∧ (vi = 0 → s.acc = 0)
  acc_lt     : s.acc < 2 ^ 64
  mt_ok      : ValidModeTarget s
  link_cnt   : s.slots 19 ≤ 4 ∧ s.curLinkIdx ≤ 4 ∧
    ((s.ctx = 6 ∨ s.ctx = 8 ∨ s.ctx = 9) → s.curLinkIdx < 4 → s.curLinkIdx + 1 ≤ s.slots 19) ∧
    (∀ k, 20 + 12 * s.slots 19 ≤ k → k < 68 → s.slots k = 0)
  var_tag    : s.slots 81 ≤ 11 ∧ s.nextVarTag ≤ 11
  v1_flags   : s.slots 82 ≤ 1 ∧ s.slots 95 ≤ 1 ∧ s.slots 99 ≤ 1 ∧
    ((s.ctx = 10 ∨ s.ctx = 13) → s.slots 82 = 1) ∧
    (s.ctx = 11 → s.slots 95 = 1) ∧ (s.ctx = 12 → s.slots 99 = 1) ∧
    (s.ctx = 13 → s.slots 84 = 1)
  uc_zero    : s.slots 82 = 0 → ∀ k, 82 ≤ k → k ≤ 94 → s.slots k = 0
  auth_zero  : s.slots 84 = 0 → ∀ k, 85 ≤ k → k ≤ 88 → s.slots k = 0
  uc_slice   : spqrUcSliceSum s = 0 → ∀ k, 85 ≤ k → k ≤ 94 → s.slots k = 0
  enc_zero   : s.slots 95 = 0 → s.slots 96 = 0 ∧ s.encPtsRev = [] ∧ s.encPolysRev = []
  dec_zero   : s.slots 99 = 0 → (∀ k, 99 ≤ k → k ≤ 103 → s.slots k = 0) ∧ s.decPtsRev = []

theorem spqrMInv_curEnd_le {topEnd : Nat} {s : SpqrMState} (h : SpqrMInv topEnd s) :
    s.curEnd ≤ topEnd := orderedEnds_le_top h.ends_ord

theorem spqrMInv_msgDepth_le {topEnd : Nat} {s : SpqrMState} (h : SpqrMInv topEnd s) :
    s.msgDepth ≤ 4 := by
  by_cases he : s.err = 0
  · rw [← (h.ctx_ok he).2]; exact ctxTier_le_four s.ctx
  · rw [(h.fail_state (by have := h.err_le; pm_omega)).2.2.1]; decide

theorem spqrMInit_inv (topEnd : Nat) : SpqrMInv topEnd (spqrMInit topEnd) where
  pos_le := Nat.zero_le _; ends_ord := rfl; tiers_ok := rfl; err_le := Nat.zero_le _
  ctx_ok _ := ⟨Nat.zero_le _, rfl⟩; fail_state h := nomatch h; depth_le := Nat.zero_le _
  grp_len := rfl; grp_tags _ h := nomatch h; shift_ok := ⟨0, by decide, rfl, fun _ => rfl⟩
  acc_lt := by dsimp [spqrMInit]; exact Nat.two_pow_pos 64
  mt_ok := validModeTarget_zero rfl
  link_cnt := ⟨Nat.zero_le _, Nat.zero_le _, by simp [spqrMInit], fun _ _ _ => rfl⟩
  var_tag := ⟨Nat.zero_le _, Nat.zero_le _⟩
  v1_flags := ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, by simp [spqrMInit],
    by simp [spqrMInit], by simp [spqrMInit], by simp [spqrMInit]⟩
  uc_zero _ _ _ _ := rfl; auth_zero _ _ _ _ := rfl; uc_slice _ _ _ _ := rfl
  enc_zero _ := ⟨rfl, rfl, rfl⟩; dec_zero _ := ⟨fun _ _ _ => rfl, rfl⟩

theorem spqrMFail_inv {topEnd : Nat} {s : SpqrMState} (h : SpqrMInv topEnd s) :
    SpqrMInv topEnd (spqrMFail topEnd s) where
  pos_le := le_rfl; ends_ord := rfl; tiers_ok := rfl; err_le := le_rfl
  ctx_ok h0 := nomatch h0; fail_state _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  depth_le := by have := h.depth_le; dsimp only [spqrMFail]; pm_omega
  grp_len := h.grp_len; grp_tags := h.grp_tags; shift_ok := ⟨0, by decide, rfl, fun _ => rfl⟩
  acc_lt := by dsimp [spqrMFail]; exact Nat.two_pow_pos 64
  mt_ok := validModeTarget_zero rfl
  link_cnt := h.link_cnt; var_tag := h.var_tag; v1_flags := h.v1_flags
  uc_zero := h.uc_zero; auth_zero := h.auth_zero; uc_slice := h.uc_slice
  enc_zero := h.enc_zero; dec_zero := h.dec_zero

theorem ite_apply {P : Prop} [Decidable P] {α : Type} (Q : α → Prop) {a b : α}
    (ha : Q a) (hb : Q b) : Q (if P then a else b) := by split <;> assumption

theorem spqrEnterSub_fields {p1 val : Nat} {s0 : SpqrMState} :
    let s1 := spqrEnterSub p1 val s0
    s1.err = s0.err ∧ s1.pos = p1 ∧ s1.curEnd = p1 + val ∧ s1.mode = s0.mode ∧
      s1.shift = s0.shift ∧ s1.grpDepth = s0.grpDepth ∧ s1.msgDepth = s0.msgDepth + 1 ∧
      s1.msgStk = (s0.ctx, s0.curEnd) :: s0.msgStk ∧ spqrStateListCost s1 ≤ spqrStateListCost s0 := by
  let Q (s1 : SpqrMState) :=
    s1.err = s0.err ∧ s1.pos = p1 ∧ s1.curEnd = p1 + val ∧ s1.mode = s0.mode ∧
      s1.shift = s0.shift ∧ s1.grpDepth = s0.grpDepth ∧ s1.msgDepth = s0.msgDepth + 1 ∧
      s1.msgStk = (s0.ctx, s0.curEnd) :: s0.msgStk ∧ spqrStateListCost s1 ≤ spqrStateListCost s0
  change Q (spqrEnterSub p1 val s0); unfold spqrEnterSub; dsimp only
  repeat first
    | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_rfl⟩
    | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [spqrStateListCost]⟩
    | apply ite_apply Q

theorem spqrEnterSub_slot19 {p1 val : Nat} {s0 : SpqrMState} (h19 : s0.slots 19 ≤ 4) :
    let s1 := spqrEnterSub p1 val s0
    if s0.target = 6 ∧ s0.slots 19 < 4 then 16 * (4 - s1.slots 19) + 16 = 16 * (4 - s0.slots 19)
    else s1.slots 19 = s0.slots 19 := by
  let Q (s1 : SpqrMState) :=
    if s0.target = 6 ∧ s0.slots 19 < 4 then 16 * (4 - s1.slots 19) + 16 = 16 * (4 - s0.slots 19)
    else s1.slots 19 = s0.slots 19
  have hne (k : Nat) (hk : k ≠ 19) (h6 : s0.target ≠ 6) :
      Q { s0 with
          pos := p1, curEnd := p1 + val, ctx := s0.target, msgDepth := s0.msgDepth + 1,
          msgStk := (s0.ctx, s0.curEnd) :: s0.msgStk, slots := setSlot s0.slots k 1 } := by
    simp [Q, h6, setSlot, Function.update_of_ne hk.symm]
  have hite : ∀ {c : Prop} [Decidable c] {a b : SpqrMState}, (c → Q a) → (¬ c → Q b) → Q (if c then a else b) :=
    fun ha hb => by split_ifs with h <;> [exact ha h; exact hb h]
  change Q (spqrEnterSub p1 val s0); unfold spqrEnterSub; dsimp only
  refine hite (fun _ => hne 1 (by decide) (by pm_omega)) fun _ =>
    hite (fun _ => hne 10 (by decide) (by pm_omega)) fun _ =>
    hite (fun _ => hne 80 (by decide) (by pm_omega)) fun _ =>
    hite (fun _ => hne 6 (by decide) (by pm_omega)) fun _ =>
    hite (fun _ => hne 16 (by decide) (by pm_omega)) fun _ =>
    hite (fun h6 => by simp only [Q, h6, true_and, clearRange, setSlot, Function.update_apply]; split_ifs <;> pm_omega) fun h6 =>
    hite (fun _ => hite (fun _ => by simp [Q, h6]) (fun _ => by simp [Q, h6, setSlot, clearRange])) fun _ =>
    hite (fun _ => hne (20 + 12 * s0.curLinkIdx) (by pm_omega) h6) fun _ =>
    hite (fun _ => hne (26 + 12 * s0.curLinkIdx) (by pm_omega) h6) fun _ =>
    hite (fun _ => hne 82 (by decide) h6) fun _ =>
    hite (fun _ => hne 95 (by decide) h6) fun _ =>
    hite (fun _ => hne 99 (by decide) h6) fun _ => hne 84 (by decide) h6

private theorem ite_elim {P : Prop} [Decidable P] {α : Type} (Q : α → Prop) {a b : α}
    (ha : P → Q a) (hb : ¬ P → Q b) : Q (if P then a else b) := by
  split_ifs with h <;> [exact ha h; exact hb h]

private theorem no_err {err : Nat} (herr : err = 0) {P : Prop} : err = 1 → P :=
  fun h1 => absurd (herr.symm.trans h1) (by decide)

private theorem spqrErr_zero_of_act {topEnd : Nat} {s : SpqrMState}
    (h : SpqrMInv topEnd s) (hact : s.pos < s.curEnd ∨ 0 < s.msgDepth) : s.err = 0 := by
  by_contra hne; obtain ⟨_, _, _, _⟩ := h.fail_state (by have := h.err_le; pm_omega); pm_omega

private theorem spqrMInv_sameSlots {topEnd : Nat} {s s' : SpqrMState} (h : SpqrMInv topEnd s)
    (pos_le : s'.pos ≤ s.curEnd) (herr : s.err = 0)
    (mt_ok : ValidModeTarget s' := by exact validModeTarget_zero rfl)
    (hce : s'.curEnd = s.curEnd := by rfl) (hms : s'.msgStk = s.msgStk := by rfl)
    (hmd : s'.msgDepth = s.msgDepth := by rfl) (hctx : s'.ctx = s.ctx := by rfl)
    (herr' : s'.err = s.err := by rfl) (hsl : s'.slots = s.slots := by rfl)
    (hidx : s'.curLinkIdx = s.curLinkIdx := by rfl)
    (depth_le : s'.msgDepth + s'.grpDepth ≤ 100 := by exact h.depth_le)
    (grp_len : s'.grpStk.length = s'.grpDepth := by exact h.grp_len)
    (grp_tags : ∀ g ∈ s'.grpStk, 1 ≤ g ∧ g < 2 ^ 29 := by exact h.grp_tags)
    (shift_ok : ∃ vi ≤ 9, s'.shift = 7 * vi ∧ (vi = 0 → s'.acc = 0) := by
      exact ⟨0, by decide, rfl, fun _ => rfl⟩)
    (acc_lt : s'.acc < 2 ^ 64 := by exact Nat.two_pow_pos 64)
    (vt_le : s'.nextVarTag ≤ 11 := by exact h.var_tag.2)
    (enc_zero : s'.slots 95 = 0 → s'.slots 96 = 0 ∧ s'.encPtsRev = [] ∧ s'.encPolysRev = [] := by
      exact h.enc_zero)
    (dec_zero : s'.slots 99 = 0 → (∀ k, 99 ≤ k → k ≤ 103 → s'.slots k = 0) ∧ s'.decPtsRev = [] := by
      exact h.dec_zero) :
    SpqrMInv topEnd s' where
  pos_le := hce ▸ pos_le; ends_ord := hce ▸ hms ▸ h.ends_ord
  tiers_ok := hmd ▸ hctx ▸ hms ▸ h.tiers_ok; err_le := herr' ▸ h.err_le
  ctx_ok := hctx ▸ hmd ▸ herr' ▸ h.ctx_ok; fail_state := no_err (herr'.trans herr)
  depth_le := depth_le; grp_len := grp_len; grp_tags := grp_tags
  shift_ok := shift_ok; acc_lt := acc_lt; mt_ok := mt_ok
  link_cnt := hctx ▸ hsl ▸ hidx ▸ h.link_cnt; var_tag := ⟨hsl ▸ h.var_tag.1, vt_le⟩
  v1_flags := hctx ▸ hsl ▸ h.v1_flags; uc_zero := hsl ▸ h.uc_zero
  auth_zero := hsl ▸ h.auth_zero; uc_slice := by unfold spqrUcSliceSum; rw [hsl]; exact h.uc_slice
  enc_zero := enc_zero; dec_zero := dec_zero

private theorem spqrSkipNonEnd_preserves {topEnd p1 tag wt : Nat} {s : SpqrMState}
    (h : SpqrMInv topEnd s) (herr : s.err = 0) (hp1 : p1 = s.pos + 1) (hlt : s.pos < s.curEnd)
    (htag1 : 1 ≤ tag) (htag29 : tag < 2 ^ 29) (hd100 : s.msgDepth + s.grpDepth < 100) :
    let s' := spqrSkipNonEnd topEnd p1 tag wt { s with pos := p1, acc := 0, shift := 0, mode := 0 }
    SpqrMInv topEnd s' ∧ p1 ≤ s'.pos ∧ s'.msgDepth ≤ s.msgDepth := by
  have hce := spqrMInv_curEnd_le h
  have hs0 := spqrMInv_sameSlots (s' := { s with pos := p1, acc := 0, shift := 0, mode := 0 })
    h (by dsimp; pm_omega) herr
  dsimp only; unfold spqrSkipNonEnd; split_ifs
  · exact ⟨spqrMInv_sameSlots h (by dsimp; pm_omega) herr (by unfold ValidModeTarget; dsimp; pm_omega),
      le_rfl, le_rfl⟩
  · exact ⟨spqrMInv_sameSlots h (by dsimp; pm_omega) herr (by unfold ValidModeTarget; dsimp; pm_omega),
      le_rfl, le_rfl⟩
  · exact ⟨spqrMInv_sameSlots h (by dsimp; pm_omega) herr (depth_le := by dsimp; pm_omega)
      (grp_len := by simp [h.grp_len])
      (grp_tags := fun g hg => (List.mem_cons.mp hg).elim (· ▸ ⟨htag1, htag29⟩) (h.grp_tags g)),
      le_rfl, le_rfl⟩
  · exact ⟨spqrMFail_inv hs0, by dsimp [spqrMFail]; pm_omega, Nat.zero_le _⟩
  · exact ⟨spqrMInv_sameSlots h (by dsimp at *; pm_omega) herr, by dsimp; pm_omega, le_rfl⟩
  · exact ⟨spqrMFail_inv hs0, by dsimp [spqrMFail]; pm_omega, Nat.zero_le _⟩
  · exact ⟨spqrMInv_sameSlots h (by dsimp at *; pm_omega) herr, by dsimp; pm_omega, le_rfl⟩

private theorem setSlot_preserve_inv {topEnd pos' : Nat} {s : SpqrMState}
    (h : SpqrMInv topEnd s) (herr : s.err = 0) (hpos'_le : pos' ≤ s.curEnd) (slot v : Nat)
    (hne : slot ≠ 19 ∧ slot ≠ 81 ∧ slot ≠ 82 ∧ slot ≠ 84 ∧ slot ≠ 95 ∧ slot ≠ 99 := by pm_omega)
    (hlink : 20 + 12 * s.slots 19 ≤ slot → slot < 68 → False := by pm_omega)
    (huc : 82 ≤ slot → slot ≤ 94 → s.slots 82 = 1 := by pm_omega)
    (hauth : 85 ≤ slot → slot ≤ 88 → s.slots 84 = 1 := by pm_omega)
    (hucS : (slot < 85 ∨ 94 < slot) ∨
      ((slot = 85 ∨ slot = 87 ∨ slot = 89 ∨ slot = 91 ∨ slot = 93) ∧ 0 < v) ∨
      (spqrUcSliceSum s ≠ 0 ∧ slot ≠ 85 ∧ slot ≠ 87 ∧ slot ≠ 89 ∧ slot ≠ 91 ∧ slot ≠ 93) := by
      exact Or.inl (by pm_omega))
    (henc : slot = 96 → s.slots 95 = 1 := by pm_omega)
    (hdec : 99 ≤ slot → slot ≤ 103 → s.slots 99 = 1 := by pm_omega) :
    SpqrMInv topEnd { s with pos := pos', acc := 0, shift := 0, mode := 0, slots := setSlot s.slots slot v } := by
  have hsne : ∀ k, k ≠ slot → setSlot s.slots slot v k = s.slots k :=
    fun _ hk => Function.update_of_ne hk _ _
  have h19 := hsne 19 hne.1.symm; have h81 := hsne 81 hne.2.1.symm
  have h82 := hsne 82 hne.2.2.1.symm; have h84 := hsne 84 hne.2.2.2.1.symm
  have h95 := hsne 95 hne.2.2.2.2.1.symm; have h99 := hsne 99 hne.2.2.2.2.2.symm
  refine
    { pos_le := hpos'_le, ends_ord := h.ends_ord, tiers_ok := h.tiers_ok, err_le := h.err_le,
      ctx_ok := h.ctx_ok, fail_state := no_err herr, depth_le := h.depth_le, grp_len := h.grp_len,
      grp_tags := h.grp_tags, shift_ok := ⟨0, by decide, rfl, fun _ => rfl⟩,
      acc_lt := Nat.two_pow_pos 64, mt_ok := validModeTarget_zero rfl,
      link_cnt := ⟨by simpa [h19] using h.link_cnt.1, h.link_cnt.2.1,
        fun hc hi => by simpa [h19] using h.link_cnt.2.2.1 hc hi,
        fun k hk1 hk2 => by
          dsimp only at hk1 ⊢; rw [h19] at hk1
          if hk : k = slot then exact (hlink (hk ▸ hk1) (hk ▸ hk2)).elim
          else rw [hsne k hk]; exact h.link_cnt.2.2.2 k hk1 hk2⟩,
      var_tag := ⟨by simpa [h81] using h.var_tag.1, h.var_tag.2⟩,
      v1_flags := ⟨by simpa [h82] using h.v1_flags.1, by simpa [h95] using h.v1_flags.2.1,
        by simpa [h99] using h.v1_flags.2.2.1,
        fun hc => by simpa [h82] using h.v1_flags.2.2.2.1 hc,
        fun hc => by simpa [h95] using h.v1_flags.2.2.2.2.1 hc,
        fun hc => by simpa [h99] using h.v1_flags.2.2.2.2.2.1 hc,
        fun hc => by simpa [h84] using h.v1_flags.2.2.2.2.2.2 hc⟩,
      uc_zero := fun hz k h1 h2 => by
        dsimp only at hz ⊢; rw [h82] at hz
        if hk : k = slot then have := huc (hk ▸ h1) (hk ▸ h2); pm_omega
        else rw [hsne k hk]; exact h.uc_zero hz k h1 h2,
      auth_zero := fun hz k h1 h2 => by
        dsimp only at hz ⊢; rw [h84] at hz
        if hk : k = slot then have := hauth (hk ▸ h1) (hk ▸ h2); pm_omega
        else rw [hsne k hk]; exact h.auth_zero hz k h1 h2,
      uc_slice := fun hz k h1 h2 => ?_,
      enc_zero := fun hz => by
        dsimp only at hz ⊢; rw [h95] at hz
        exact ⟨by rw [hsne 96 (fun e => by have := henc e.symm; pm_omega)]; exact (h.enc_zero hz).1,
          (h.enc_zero hz).2.1, (h.enc_zero hz).2.2⟩,
      dec_zero := fun hz => by
        dsimp only at hz ⊢; rw [h99] at hz; refine ⟨fun k h1 h2 => ?_, (h.dec_zero hz).2⟩
        if hk : k = slot then have := hdec (hk ▸ h1) (hk ▸ h2); pm_omega
        else rw [hsne k hk]; exact (h.dec_zero hz).1 k h1 h2 }
  dsimp only [spqrUcSliceSum] at hz ⊢
  rcases hucS with ho | ⟨hs, hv⟩ | ⟨hnz, hns⟩
  · simp (discharger := pm_omega) only [hsne] at hz ⊢; exact h.uc_slice hz k h1 h2
  · rcases hs with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [setSlot, Function.update_self] at hz; pm_omega)
  · simp (discharger := pm_omega) only [hsne] at hz; exact absurd hz hnz

private theorem mkEnterSubInv {topEnd p1 val : Nat} {s s' : SpqrMState}
    (h : SpqrMInv topEnd s) (herr : s.err = 0) (hm3 : s.mode = 3)
    (hp1 : p1 = s.pos + 1) (hlt : s.pos < s.curEnd) (hval : ¬ s.curEnd - p1 < val)
    (hpos : s'.pos = p1 := by rfl) (hce : s'.curEnd = p1 + val := by rfl) (hctx : s'.ctx = s.target := by rfl)
    (hmd : s'.msgDepth = s.msgDepth + 1 := by rfl) (hms : s'.msgStk = (s.ctx, s.curEnd) :: s.msgStk := by rfl)
    (herr' : s'.err = s.err := by rfl) (hgd : s'.grpDepth = s.grpDepth := by rfl) (hgs : s'.grpStk = s.grpStk := by rfl)
    (hsh : s'.shift = 0 := by rfl) (hacc : s'.acc = 0 := by rfl) (hmode : s'.mode = 0 := by rfl)
    (hvt : s'.nextVarTag = s.nextVarTag := by rfl)
    (hlc : s'.slots 19 ≤ 4 ∧ s'.curLinkIdx ≤ 4 ∧
      ((s.target = 6 ∨ s.target = 8 ∨ s.target = 9) → s'.curLinkIdx < 4 → s'.curLinkIdx + 1 ≤ s'.slots 19) ∧
      (∀ k, 20 + 12 * s'.slots 19 ≤ k → k < 68 → s'.slots k = 0))
    (hvt1 : s'.slots 81 ≤ 11)
    (hv1 : s'.slots 82 ≤ 1 ∧ s'.slots 95 ≤ 1 ∧ s'.slots 99 ≤ 1 ∧
      ((s.target = 10 ∨ s.target = 13) → s'.slots 82 = 1) ∧
      (s.target = 11 → s'.slots 95 = 1) ∧ (s.target = 12 → s'.slots 99 = 1) ∧
      (s.target = 13 → s'.slots 84 = 1))
    (huc : s'.slots 82 = 0 → ∀ k, 82 ≤ k → k ≤ 94 → s'.slots k = 0)
    (hauth : s'.slots 84 = 0 → ∀ k, 85 ≤ k → k ≤ 88 → s'.slots k = 0)
    (hucS : spqrUcSliceSum s' = 0 → ∀ k, 85 ≤ k → k ≤ 94 → s'.slots k = 0)
    (henc : s'.slots 95 = 0 → s'.slots 96 = 0 ∧ s'.encPtsRev = [] ∧ s'.encPolysRev = [])
    (hdec : s'.slots 99 = 0 → (∀ k, 99 ≤ k → k ≤ 103 → s'.slots k = 0) ∧ s'.decPtsRev = []) :
    SpqrMInv topEnd s' := by
  obtain ⟨hctx_le, htier⟩ := h.ctx_ok herr; have hgrp0 : s.grpDepth = 0 := h.mt_ok.2.1 (by pm_omega)
  obtain ⟨_, htgt13, hvpar, _⟩ := h.mt_ok.2.2.1 hm3
  have hd_le3 : s.msgDepth ≤ 3 := by have := ctxTier_le_four s.target; have := hvpar.1; pm_omega
  exact
    { pos_le := by rw [hpos, hce]; exact Nat.le_add_right _ _
      ends_ord := by rw [hce, hms]; exact ⟨by clear * - hp1 hlt hval; pm_omega, hctx_le, h.ends_ord⟩
      tiers_ok := by rw [hmd, hctx, hms]; exact ⟨htier, hvpar, h.tiers_ok⟩
      err_le := herr' ▸ h.err_le
      ctx_ok := fun _ => ⟨hctx ▸ htgt13, by rw [hctx, hmd, hvpar.1, htier]⟩
      fail_state := no_err (herr'.trans herr), depth_le := by rw [hmd, hgd]; pm_omega
      grp_len := hgd ▸ hgs ▸ h.grp_len, grp_tags := hgs ▸ h.grp_tags
      shift_ok := ⟨0, by decide, hsh, fun _ => hacc⟩, acc_lt := hacc ▸ Nat.two_pow_pos 64
      mt_ok := validModeTarget_zero hmode, link_cnt := hctx ▸ hlc, var_tag := ⟨hvt1, hvt ▸ h.var_tag.2⟩
      v1_flags := hctx ▸ hv1, uc_zero := huc, auth_zero := hauth, uc_slice := hucS,
      enc_zero := henc, dec_zero := hdec }

private theorem spqrEnterSub_preserves {topEnd p1 val : Nat} {s : SpqrMState}
    (h : SpqrMInv topEnd s) (herr : s.err = 0) (hm3 : s.mode = 3)
    (hp1 : p1 = s.pos + 1) (hlt : s.pos < s.curEnd) (hval : ¬ s.curEnd - p1 < val) :
    let s' := spqrEnterSub p1 val { s with pos := p1, acc := 0, shift := 0, mode := 0 }
    SpqrMInv topEnd s' ∧ s'.pos = p1 ∧ s'.msgDepth = s.msgDepth + 1 := by
  dsimp only; obtain ⟨htgt1, htgt13, _, _, ht7, ht89, ht13⟩ := h.mt_ok.2.2.1 hm3
  have hi4 := h.link_cnt.2.1
  have hSimple (slot : Nat)
      (h19 : slot ≠ 19 := by pm_omega) (h81 : slot ≠ 81 := by pm_omega) (h83 : slot ≠ 83 := by pm_omega)
      (h96 : slot ≠ 96 := by pm_omega) (hne6 : s.target ≠ 6 := by pm_omega)
      (h82i : slot = 82 ↔ s.target = 10 := by pm_omega) (h84i : slot = 84 ↔ s.target = 13 := by pm_omega)
      (h95i : slot = 95 ↔ s.target = 11 := by pm_omega) (h99i : slot = 99 ↔ s.target = 12 := by pm_omega)
      (h8594 : slot < 85 ∨ 94 < slot := by pm_omega) (h9903 : slot < 100 ∨ 103 < slot := by pm_omega)
      (hlnk : 20 ≤ slot → slot < 68 →
        (s.target = 8 ∨ s.target = 9) ∧ slot < 20 + 12 * (s.curLinkIdx + 1) ∧ s.curLinkIdx < 4 :=
        by pm_omega) :
      SpqrMInv topEnd { s with
          pos := p1, curEnd := p1 + val, ctx := s.target, msgDepth := s.msgDepth + 1,
          msgStk := (s.ctx, s.curEnd) :: s.msgStk, acc := 0, shift := 0, mode := 0,
          slots := setSlot s.slots slot 1 } ∧ p1 = p1 ∧ s.msgDepth + 1 = s.msgDepth + 1 := by
    have hsne : ∀ k, k ≠ slot → setSlot s.slots slot 1 k = s.slots k :=
      fun _ hk => Function.update_of_ne hk _ _
    have hs19 := hsne 19 h19.symm
    refine ⟨mkEnterSubInv h herr hm3 hp1 hlt hval
      (hlc := ⟨by simpa [hs19] using h.link_cnt.1, hi4,
        fun hc hi => by simpa [hs19] using hc.elim (fun h6 => absurd h6 hne6) (fun h89 => (ht89 h89).2 hi),
        fun k hk1 hk2 => by
          dsimp only at hk1 ⊢; rw [hs19] at hk1
          if hk : k = slot then
            subst hk; obtain ⟨h89, hltS, hlt4⟩ := hlnk (by pm_omega) hk2; have := (ht89 h89).2 hlt4; pm_omega
          else rw [hsne k hk]; exact h.link_cnt.2.2.2 k hk1 hk2⟩)
      (hvt1 := by simpa [hsne 81 h81.symm] using h.var_tag.1)
      (hv1 := ⟨by dsimp [setSlot]; rw [Function.update_apply]; split_ifs <;> [decide; exact h.v1_flags.1],
        by dsimp [setSlot]; rw [Function.update_apply]; split_ifs <;> [decide; exact h.v1_flags.2.1],
        by dsimp [setSlot]; rw [Function.update_apply]; split_ifs <;> [decide; exact h.v1_flags.2.2.1],
        fun hc => hc.elim (fun h10 => by dsimp [setSlot]; rw [h82i.mpr h10, Function.update_self])
          (fun h13 => by simpa [hsne 82 (by have := h84i.mpr h13; pm_omega)] using ht13 h13),
        fun h11 => by dsimp [setSlot]; rw [h95i.mpr h11, Function.update_self],
        fun h12 => by dsimp [setSlot]; rw [h99i.mpr h12, Function.update_self],
        fun h13 => by dsimp [setSlot]; rw [h84i.mpr h13, Function.update_self]⟩)
      (huc := fun hz k h1 h2 => by
        dsimp only at hz ⊢
        if h82 : 82 = slot then subst h82; simp [setSlot] at hz
        else
          rw [hsne 82 h82] at hz
          if hk : k = slot then
            subst hk; have := ht13 (h84i.mp (by clear * - h1 h2 h82 h83 h8594; pm_omega)); pm_omega
          else rw [hsne k hk]; exact h.uc_zero hz k h1 h2)
      (hauth := fun hz k h1 h2 => by
        dsimp only at hz ⊢
        if h84 : 84 = slot then subst h84; simp [setSlot] at hz
        else rw [hsne 84 h84] at hz; rw [hsne k (by pm_omega)]; exact h.auth_zero hz k h1 h2)
      (hucS := fun hz k h1 h2 => by
        dsimp only [spqrUcSliceSum] at hz ⊢; simp (discharger := pm_omega) only [hsne] at hz ⊢
        exact h.uc_slice hz k h1 h2)
      (henc := fun hz => by
        dsimp only at hz ⊢
        if h95 : 95 = slot then subst h95; simp [setSlot] at hz
        else rw [hsne 95 h95] at hz
             exact ⟨by simpa [hsne 96 h96.symm] using (h.enc_zero hz).1, (h.enc_zero hz).2.1, (h.enc_zero hz).2.2⟩)
      (hdec := fun hz => by
        dsimp only at hz ⊢
        if h99 : 99 = slot then subst h99; simp [setSlot] at hz
        else rw [hsne 99 h99] at hz
             exact ⟨fun k h1 h2 => by rw [hsne k (by pm_omega)]; exact (h.dec_zero hz).1 k h1 h2, (h.dec_zero hz).2⟩),
      rfl, rfl⟩
  unfold spqrEnterSub; dsimp only
  have hts : s.target = 1 ∨ s.target = 2 ∨ s.target = 3 ∨ s.target = 4 ∨ s.target = 5 ∨ s.target = 6 ∨
      s.target = 7 ∨ s.target = 8 ∨ s.target = 9 ∨ s.target = 10 ∨ s.target = 11 ∨ s.target = 12 ∨ s.target = 13 := by pm_omega
  rcases hts with ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht | ht
  all_goals simp only [ht, Nat.reduceEqDiff, ↓reduceIte]
  · simpa only [ht] using hSimple 1
  · simpa only [ht] using hSimple 10
  · simpa only [ht] using hSimple 80
  · simpa only [ht] using hSimple 6
  · simpa only [ht] using hSimple 16
  · have hcnt4 := h.link_cnt.1
    set idx := if s.slots 19 < 4 then s.slots 19 else 4
    set cnt' := if s.slots 19 < 4 then s.slots 19 + 1 else 4
    have hidx4 : idx ≤ 4 := by dsimp [idx]; split_ifs <;> pm_omega
    have hcnt'4 : cnt' ≤ 4 := by dsimp [cnt']; split_ifs <;> pm_omega
    have h19e : clearRange (setSlot s.slots 19 cnt') (20 + 12 * idx) 12 19 = cnt' := by
      simp only [clearRange, setSlot, Function.update_self]; rw [ite_eq_right (by pm_omega)]
    have hge80 : ∀ k, 80 ≤ k → clearRange (setSlot s.slots 19 cnt') (20 + 12 * idx) 12 k = s.slots k :=
      fun k hk => by simp only [clearRange, setSlot, Function.update_of_ne (by pm_omega : k ≠ 19)]; rw [ite_eq_right (by pm_omega)]
    exact ⟨mkEnterSubInv h herr hm3 hp1 hlt hval (hctx := ht.symm)
      (hlc := ⟨by simpa [h19e] using hcnt'4, hidx4,
        fun _ hi => by dsimp at hi ⊢; rw [h19e]; dsimp [idx, cnt'] at hi ⊢; split_ifs at hi ⊢ <;> pm_omega,
        fun k hk1 hk2 => by
          dsimp at hk1 ⊢; rw [h19e] at hk1; dsimp [clearRange, setSlot]
          if hcr : 20 + 12 * idx ≤ k ∧ k < 20 + 12 * idx + 12 then rw [ite_eq_left hcr]
          else rw [ite_eq_right hcr, Function.update_of_ne (by pm_omega)]
               refine h.link_cnt.2.2.2 k ?_ hk2; dsimp [idx, cnt'] at hk1 hcr; split_ifs at hk1 hcr <;> pm_omega⟩)
      (hvt1 := by simpa [hge80 81 (by decide)] using h.var_tag.1)
      (hv1 := ⟨by simpa [hge80 82 (by decide)] using h.v1_flags.1,
        by simpa [hge80 95 (by decide)] using h.v1_flags.2.1,
        by simpa [hge80 99 (by decide)] using h.v1_flags.2.2.1, by pm_omega, by pm_omega, by pm_omega, by pm_omega⟩)
      (huc := fun hz k h1 h2 => by dsimp at hz ⊢; simp (discharger := pm_omega) only [hge80] at hz ⊢; exact h.uc_zero hz k h1 h2)
      (hauth := fun hz k h1 h2 => by dsimp at hz ⊢; simp (discharger := pm_omega) only [hge80] at hz ⊢; exact h.auth_zero hz k h1 h2)
      (hucS := fun hz k h1 h2 => by dsimp only [spqrUcSliceSum] at hz ⊢; simp (discharger := pm_omega) only [hge80] at hz ⊢; exact h.uc_slice hz k h1 h2)
      (henc := fun hz => by dsimp at hz ⊢; simp (discharger := pm_omega) only [hge80] at hz ⊢; exact h.enc_zero hz)
      (hdec := fun hz => by dsimp at hz ⊢; simp (discharger := pm_omega) only [hge80] at hz ⊢
                            exact ⟨fun k h1 h2 => by rw [hge80 k (by pm_omega)]; exact (h.dec_zero hz).1 k h1 h2, (h.dec_zero hz).2⟩),
      trivial, trivial⟩
  · obtain ⟨_, hvt11⟩ := ht7 ht; split_ifs with heq
    · exact ⟨mkEnterSubInv h herr hm3 hp1 hlt hval (hctx := ht.symm)
        (hlc := ⟨h.link_cnt.1, hi4, by pm_omega, h.link_cnt.2.2.2⟩) (hvt1 := h.var_tag.1)
        (hv1 := ⟨h.v1_flags.1, h.v1_flags.2.1, h.v1_flags.2.2.1, by pm_omega, by pm_omega, by pm_omega, by pm_omega⟩)
        (huc := h.uc_zero) (hauth := h.auth_zero) (hucS := h.uc_slice) (henc := h.enc_zero) (hdec := h.dec_zero), rfl, rfl⟩
    · have hlo : ∀ k, k < 81 → setSlot (clearRange s.slots 82 22) 81 s.nextVarTag k = s.slots k := fun k hk => by
        simp only [setSlot, clearRange, Function.update_of_ne (by pm_omega : k ≠ 81)]; rw [ite_eq_right (by pm_omega)]
      have hclr : ∀ k, 82 ≤ k → k ≤ 103 → setSlot (clearRange s.slots 82 22) 81 s.nextVarTag k = 0 := fun k h1 h2 => by
        simp only [setSlot, clearRange, Function.update_of_ne (by pm_omega : k ≠ 81)]; rw [ite_eq_left (by pm_omega)]
      exact ⟨mkEnterSubInv h herr hm3 hp1 hlt hval (hctx := ht.symm)
        (hlc := ⟨by simpa [hlo 19 (by decide)] using h.link_cnt.1, hi4, by pm_omega,
          fun k hk1 hk2 => by dsimp at hk1 ⊢; rw [hlo 19 (by decide)] at hk1; rw [hlo k (by pm_omega)]; exact h.link_cnt.2.2.2 k hk1 hk2⟩)
        (hvt1 := by dsimp [setSlot]; rw [Function.update_self]; exact hvt11)
        (hv1 := ⟨by dsimp; rw [hclr 82 (by decide) (by decide)]; decide,
          by dsimp; rw [hclr 95 (by decide) (by decide)]; decide,
          by dsimp; rw [hclr 99 (by decide) (by decide)]; decide, by pm_omega, by pm_omega, by pm_omega, by pm_omega⟩)
        (huc := fun _ k h1 h2 => hclr k h1 (by pm_omega)) (hauth := fun _ k h1 h2 => hclr k (by pm_omega) (by pm_omega))
        (hucS := fun _ k h1 h2 => hclr k (by pm_omega) (by pm_omega))
        (henc := fun _ => ⟨hclr 96 (by decide) (by decide), rfl, rfl⟩)
        (hdec := fun _ => ⟨fun k h1 h2 => hclr k (by pm_omega) h2, rfl⟩), rfl, rfl⟩
  · simpa only [ht] using hSimple (20 + 12 * s.curLinkIdx) (hlnk := fun _ _ => ⟨Or.inl ht, by pm_omega, by pm_omega⟩)
  · simpa only [ht] using hSimple (26 + 12 * s.curLinkIdx) (hlnk := fun _ _ => ⟨Or.inr ht, by pm_omega, by pm_omega⟩)
  · simpa only [ht] using hSimple 82
  · simpa only [ht] using hSimple 95
  · simpa only [ht] using hSimple 99
  · simpa only [ht] using hSimple 84

private theorem spqrFinishVal_preserves {topEnd p1 val : Nat} {s : SpqrMState}
    (h : SpqrMInv topEnd s) (herr : s.err = 0) (hm0 : s.mode ≠ 0)
    (hp1 : p1 = s.pos + 1) (hlt : s.pos < s.curEnd) :
    let s' := spqrFinishVal topEnd p1 val s
    SpqrMInv topEnd s' ∧ p1 ≤ s'.pos ∧ s'.msgDepth ≤ s.msgDepth + 1 := by
  have hm_le8 := h.mt_ok.1; have hce := spqrMInv_curEnd_le h; have h19 := h.link_cnt.1
  have hs0 := spqrMInv_sameSlots (s' := { s with pos := p1, acc := 0, shift := 0, mode := 0 }) h (by dsimp; pm_omega) herr
  dsimp only; unfold spqrFinishVal; dsimp only
  by_cases hm1 : s.mode = 1
  · rw [ite_eq_left hm1]; exact ⟨hs0, le_rfl, by dsimp; pm_omega⟩
  rw [ite_eq_right hm1]
  by_cases hm4 : s.mode = 4
  · rw [ite_eq_left hm4]; have := (h.mt_ok.2.2.2.1 hm4).1
    exact ⟨setSlot_preserve_inv h herr (by pm_omega) s.target (val % 2 ^ 32), le_rfl, by dsimp; pm_omega⟩
  rw [ite_eq_right hm4]
  by_cases hm5 : s.mode = 5
  · rw [ite_eq_left hm5]; have := h.mt_ok.2.2.2.2.1 hm5
    exact ⟨setSlot_preserve_inv h herr (by pm_omega) s.target val, le_rfl, by dsimp; pm_omega⟩
  rw [ite_eq_right hm5]
  by_cases hm6 : s.mode = 6
  · rw [ite_eq_left hm6]; have := h.mt_ok.2.2.2.2.2.1 hm6
    exact ⟨setSlot_preserve_inv h herr (by pm_omega) s.target (if val = 0 then 0 else 1), le_rfl, by dsimp; pm_omega⟩
  rw [ite_eq_right hm6]
  by_cases hr : s.curEnd - p1 < val
  · rw [ite_eq_left hr]; exact ⟨spqrMFail_inv hs0, by dsimp [spqrMFail]; pm_omega, Nat.zero_le _⟩
  rw [ite_eq_right hr]
  by_cases hm2 : s.mode = 2
  · rw [ite_eq_left hm2]; exact ⟨spqrMInv_sameSlots h (by dsimp; pm_omega) herr, by dsimp; pm_omega, by dsimp; pm_omega⟩
  rw [ite_eq_right hm2]
  by_cases hm3 : s.mode = 3
  · rw [ite_eq_left hm3]; obtain ⟨hi, hp, hd⟩ := spqrEnterSub_preserves h herr hm3 hp1 hlt hr; exact ⟨hi, by pm_omega, by pm_omega⟩
  rw [ite_eq_right hm3]
  by_cases hm7 : s.mode = 7
  · rw [ite_eq_left hm7]; obtain ⟨ht7, _, h84⟩ := h.mt_ok.2.2.2.2.2.2.1 hm7
    have h1 := setSlot_preserve_inv (pos' := p1) h herr (by pm_omega) s.target p1
      (hauth := fun _ _ => h84 (by pm_omega))
      (hucS := if hlt85 : s.target < 85 then Or.inl (Or.inl hlt85) else Or.inr (Or.inl ⟨by pm_omega, by pm_omega⟩))
    have hsum1 : 85 ≤ s.target → spqrUcSliceSum { s with pos := p1, acc := 0, shift := 0, mode := 0, slots := setSlot s.slots s.target p1 } ≠ 0 := fun hge => by
      dsimp only [spqrUcSliceSum]
      rcases (show s.target = 85 ∨ s.target = 87 ∨ s.target = 89 ∨ s.target = 91 ∨ s.target = 93 by pm_omega) with
        ht | ht | ht | ht | ht <;> (rw [ht]; simp only [setSlot, Function.update_self]; pm_omega)
    refine ⟨setSlot_preserve_inv h1 herr (by dsimp; pm_omega) (s.target + 1) val
      (hlink := fun a b => by dsimp [setSlot] at a; rw [Function.update_of_ne (by pm_omega)] at a; pm_omega)
      (huc := fun _ _ => by dsimp [setSlot]; rw [Function.update_of_ne (by pm_omega)]; pm_omega)
      (hauth := fun _ _ => by dsimp [setSlot]; rw [Function.update_of_ne (by pm_omega)]; exact h84 (by pm_omega))
      (hucS := if hlt85 : s.target < 85 then Or.inl (Or.inl (by pm_omega)) else Or.inr (Or.inr ⟨hsum1 (by pm_omega), by pm_omega⟩)),
      by dsimp; pm_omega, by dsimp; pm_omega⟩
  · rw [ite_eq_right hm7]; have ht8 := h.mt_ok.2.2.2.2.2.2.2 (by pm_omega : s.mode = 8)
    split_ifs <;>
      first
      | exact ⟨spqrMInv_sameSlots h (by dsimp; pm_omega) herr (enc_zero := fun hz => by dsimp at hz; pm_omega), by dsimp; pm_omega, by dsimp; pm_omega⟩
      | exact ⟨spqrMInv_sameSlots h (by dsimp; pm_omega) herr (dec_zero := fun hz => by dsimp at hz; pm_omega), by dsimp; pm_omega, by dsimp; pm_omega⟩

private abbrev DispatchPost (topEnd p1 tag wt : Nat) (s0 s' : SpqrMState) : Prop :=
  s' = spqrMFail topEnd s0 ∨
  (s' = spqrSkipNonEnd topEnd p1 tag wt s0 ∧ wt ≠ 4 ∧ s0.msgDepth + s0.grpDepth ≠ 100) ∨
  ∃ m tgt vt, s' = { s0 with mode := m, target := tgt, nextVarTag := vt } ∧
    (vt = s0.nextVarTag ∨ (s0.ctx = 3 ∧ m = 3 ∧ tgt = 7 ∧ 1 ≤ vt ∧ vt ≤ 11)) ∧
    (s0.grpDepth = 0 → s0.slots 19 ≤ 4 → s0.curLinkIdx ≤ 4 →
      ((s0.ctx = 6 ∨ s0.ctx = 8 ∨ s0.ctx = 9) → s0.curLinkIdx < 4 → s0.curLinkIdx + 1 ≤ s0.slots 19) →
      ((s0.ctx = 10 ∨ s0.ctx = 13) → s0.slots 82 = 1) → (s0.ctx = 11 → s0.slots 95 = 1) →
      (s0.ctx = 12 → s0.slots 99 = 1) → (s0.ctx = 13 → s0.slots 84 = 1) →
      ValidModeTarget { s0 with mode := m, target := tgt, nextVarTag := vt })

private theorem spqrDispatchSchema_spec {topEnd p1 tag wt : Nat} {s0 : SpqrMState}
    (hctx : s0.ctx ≤ 13) : DispatchPost topEnd p1 tag wt s0 (spqrDispatchSchema topEnd p1 tag wt s0) := by
  let P := DispatchPost topEnd p1 tag wt s0
  have hFail : P (spqrMFail topEnd s0) := Or.inl rfl
  have hSkip : P (if wt = 4 then spqrMFail topEnd s0 else if s0.msgDepth + s0.grpDepth = 100 then spqrMFail topEnd s0 else spqrSkipNonEnd topEnd p1 tag wt s0) := by
    split_ifs with h1 h2; exact Or.inl rfl; exact Or.inl rfl; exact Or.inr (Or.inl ⟨rfl, h1, h2⟩)
  unfold spqrDispatchSchema; dsimp only
  have hcs : s0.ctx = 0 ∨ s0.ctx = 1 ∨ s0.ctx = 2 ∨ s0.ctx = 3 ∨ s0.ctx = 4 ∨ s0.ctx = 5 ∨ s0.ctx = 6 ∨
      s0.ctx = 7 ∨ s0.ctx = 8 ∨ s0.ctx = 9 ∨ s0.ctx = 10 ∨ s0.ctx = 11 ∨ s0.ctx = 12 ∨ s0.ctx = 13 := by pm_omega
  rcases hcs with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
  all_goals
    repeat (first | rw [ite_eq_left hc] | rw [ite_eq_right (show s0.ctx ≠ _ by pm_omega)])
    repeat first
      | exact hFail | exact hSkip
      | (refine ite_elim P (fun ht => ite_apply P (Or.inr (Or.inr ⟨3, 7, tag, rfl, Or.inr ⟨hc, rfl, rfl, ht.1, ht.2⟩,
          fun hgd _ _ _ _ _ _ _ => by simp [ValidModeTarget, ValidParent, ctxTier, hc, hgd]; pm_omega⟩)) hFail) (fun _ => hSkip))
      | apply ite_apply P
      | (refine Or.inr (Or.inr ⟨_, _, _, rfl, Or.inl rfl, fun hgd h19 hi4 hlnk h82 h95 h99 h84 => ?_⟩);
         simp only [ValidModeTarget, ValidParent, ctxTier, hc, hgd, Nat.reduceEqDiff, Nat.reduceLeDiff,
           ↓reduceIte, ne_eq, not_false_eq_true, eq_self, le_refl, implies_true, false_implies,
           true_implies, and_self, and_true, true_and, false_and, and_false, or_self, false_or, or_false, or_true];
         first | done | pm_omega)

private theorem spqrFinishKey_preserves {topEnd p1 key : Nat} {s : SpqrMState}
    (h : SpqrMInv topEnd s) (herr : s.err = 0) (hp1 : p1 = s.pos + 1) (hlt : s.pos < s.curEnd) :
    let s' := spqrFinishKey topEnd p1 key s
    SpqrMInv topEnd s' ∧ p1 ≤ s'.pos ∧ s'.msgDepth ≤ s.msgDepth := by
  have hce := spqrMInv_curEnd_le h
  let s0 : SpqrMState := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
  have hs0 := spqrMInv_sameSlots (s' := s0) h (by dsimp [s0]; pm_omega) herr
  have hfail : SpqrMInv topEnd (spqrMFail topEnd s0) ∧ p1 ≤ (spqrMFail topEnd s0).pos ∧ (spqrMFail topEnd s0).msgDepth ≤ s.msgDepth :=
    ⟨spqrMFail_inv hs0, by dsimp [spqrMFail]; pm_omega, Nat.zero_le _⟩
  dsimp only; unfold spqrFinishKey; dsimp only
  split_ifs with hk8 hk32 hwt5 hgrp0 hw4 hmatch hd100
  · exact hfail
  · exact hfail
  · exact hfail
  · rcases spqrDispatchSchema_spec (topEnd := topEnd) (p1 := p1) (tag := key >>> 3) (wt := key &&& 7) (s0 := s0) (h.ctx_ok herr).1 with
      hEq | ⟨hEq, _, hd⟩ | ⟨m, tgt, vt, hEq, hvt, hmt⟩
    · rw [hEq]; exact hfail
    · rw [hEq]; exact spqrSkipNonEnd_preserves h herr hp1 hlt (by rw [Nat.shiftRight_eq_div_pow]; pm_omega)
        (by rw [Nat.shiftRight_eq_div_pow] at hk32 ⊢; pm_omega) (by have := h.depth_le; dsimp [s0] at hd; pm_omega)
    · rw [hEq]; exact ⟨spqrMInv_sameSlots h (by dsimp [s0]; pm_omega) herr
        (hmt hgrp0 h.link_cnt.1 h.link_cnt.2.1 h.link_cnt.2.2.1 h.v1_flags.2.2.2.1
          h.v1_flags.2.2.2.2.1 h.v1_flags.2.2.2.2.2.1 h.v1_flags.2.2.2.2.2.2)
        (vt_le := by dsimp [s0]; rcases hvt with rfl | ⟨_, _, _, _, h11⟩; exact h.var_tag.2; exact h11), le_rfl, le_rfl⟩
  · cases hgs : s.grpStk with
    | nil => exact absurd (hgs ▸ h.grp_len).symm hgrp0
    | cons g rest =>
      exact ⟨spqrMInv_sameSlots h (by dsimp; pm_omega) herr (depth_le := by have := h.depth_le; dsimp; pm_omega)
        (grp_len := by have := h.grp_len; rw [hgs] at this; dsimp; simp at this; pm_omega)
        (grp_tags := fun g' hg' => h.grp_tags g' (hgs ▸ List.mem_cons_of_mem g hg')), le_rfl, le_rfl⟩
  · exact hfail
  · exact hfail
  · exact spqrSkipNonEnd_preserves h herr hp1 hlt (by rw [Nat.shiftRight_eq_div_pow]; pm_omega)
      (by rw [Nat.shiftRight_eq_div_pow] at hk32 ⊢; pm_omega) (by have := h.depth_le; pm_omega)

/-- Active step of `spqrMStep` preserves `SpqrMInv` and strictly decreases `spqrMMeasure`. -/
theorem spqrMStep_preserves (bs : Bytes) {topEnd : Nat} {s : SpqrMState}
    (h : SpqrMInv topEnd s) (hact : s.pos < s.curEnd ∨ 0 < s.msgDepth) :
    SpqrMInv topEnd (spqrMStep bs topEnd s) ∧
    spqrMMeasure topEnd (spqrMStep bs topEnd s) < spqrMMeasure topEnd s := by
  have herr := spqrErr_zero_of_act h hact; have hce := spqrMInv_curEnd_le h
  obtain ⟨vi, hvi9, hsh_vi, _⟩ := h.shift_ok
  have hF : SpqrMInv topEnd (spqrMFail topEnd s) ∧ spqrMMeasure topEnd (spqrMFail topEnd s) < spqrMMeasure topEnd s :=
    ⟨spqrMFail_inv h, by unfold spqrMMeasure spqrMFail; dsimp; pm_omega⟩
  have hKey : s.pos < s.curEnd → ∀ key, SpqrMInv topEnd (spqrFinishKey topEnd (s.pos + 1) key s) ∧
      spqrMMeasure topEnd (spqrFinishKey topEnd (s.pos + 1) key s) < spqrMMeasure topEnd s := fun hlt key => by
    obtain ⟨hi, hp, hd⟩ := spqrFinishKey_preserves h herr rfl hlt (key := key); exact ⟨hi, by unfold spqrMMeasure; pm_omega⟩
  have hVal : s.pos < s.curEnd → s.mode ≠ 0 → ∀ val, SpqrMInv topEnd (spqrFinishVal topEnd (s.pos + 1) val s) ∧
      spqrMMeasure topEnd (spqrFinishVal topEnd (s.pos + 1) val s) < spqrMMeasure topEnd s := fun hlt hm0 val => by
    obtain ⟨hi, hp, hd⟩ := spqrFinishVal_preserves h herr hm0 rfl hlt (val := val); exact ⟨hi, by unfold spqrMMeasure; pm_omega⟩
  unfold spqrMStep
  by_cases hlt : s.pos < s.curEnd
  · rw [ite_eq_left hlt]; dsimp only
    by_cases hb : (bs.getD s.pos 0#8).toNat < 128
    · rw [ite_eq_left hb]
      by_cases hs0 : s.shift = 0
      · rw [ite_eq_left hs0]; by_cases hm0 : s.mode = 0 <;> [rw [ite_eq_left hm0]; rw [ite_eq_right hm0]] <;> [exact hKey hlt _; exact hVal hlt hm0 _]
      · rw [ite_eq_right hs0]; by_cases hovf : s.shift = 63 ∧ 1 < (bs.getD s.pos 0#8).toNat
        · rw [ite_eq_left hovf]; exact hF
        · rw [ite_eq_right hovf]; by_cases hm0 : s.mode = 0 <;> [rw [ite_eq_left hm0]; rw [ite_eq_right hm0]] <;> [exact hKey hlt _; exact hVal hlt hm0 _]
    · rw [ite_eq_right hb]; by_cases hs63 : s.shift = 63
      · rw [ite_eq_left hs63]; exact hF
      · rw [ite_eq_right hs63]
        have h7f : (bs.getD s.pos 0#8).toNat &&& 127 < 128 := by
          rw [show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
        have hchunk_lt : (((bs.getD s.pos 0#8).toNat &&& 127) <<< s.shift) < 2 ^ 64 := by
          rw [hsh_vi, Nat.shiftLeft_eq]
          calc ((bs.getD s.pos 0#8).toNat &&& 127) * 2 ^ (7 * vi) < 2 ^ 7 * 2 ^ (7 * 8) :=
              Nat.mul_lt_mul_of_lt_of_le h7f (Nat.pow_le_pow_right (by decide) (by pm_omega)) (by decide)
            _ < 2 ^ 64 := by decide
        exact ⟨spqrMInv_sameSlots h (by dsimp; pm_omega) herr h.mt_ok
          (shift_ok := ⟨vi + 1, by pm_omega, by dsimp; pm_omega, by pm_omega⟩) (acc_lt := Nat.or_lt_two_pow h.acc_lt hchunk_lt),
          by unfold spqrMMeasure; dsimp; pm_omega⟩
  · rw [ite_eq_right hlt]; by_cases hok : s.shift = 0 ∧ s.mode = 0 ∧ s.grpDepth = 0
    · rw [ite_eq_left hok]
      have hpos_eq : s.pos = s.curEnd := by have := h.pos_le; pm_omega
      obtain ⟨d', hd_eq⟩ : ∃ d', s.msgDepth = d' + 1 := ⟨s.msgDepth - 1, by pm_omega⟩
      cases hms : s.msgStk with
      | nil => have ht := h.tiers_ok; rw [hd_eq, hms] at ht; nomatch ht
      | cons hd tl =>
        rcases hd with ⟨pCtx, pEnd⟩
        have hord := h.ends_ord; rw [hms] at hord; obtain ⟨hce_pEnd, hpCtx13, hord_tl⟩ := hord
        have htier := h.tiers_ok; rw [hd_eq, hms] at htier; obtain ⟨hpCtx_tier, hvpar, htier_tl⟩ := htier
        simp only [List.headD_cons, List.tail_cons, orderedEnds_le_top hord_tl, ↓reduceIte]
        exact ⟨{
          pos_le := by dsimp; pm_omega, ends_ord := hord_tl, tiers_ok := by rw [show s.msgDepth - 1 = d' by pm_omega]; exact htier_tl,
          err_le := h.err_le, ctx_ok := fun _ => ⟨hpCtx13, by rw [show s.msgDepth - 1 = d' by pm_omega]; exact hpCtx_tier⟩,
          fail_state := no_err herr, depth_le := by dsimp; have := h.depth_le; pm_omega,
          grp_len := h.grp_len, grp_tags := h.grp_tags, shift_ok := h.shift_ok, acc_lt := h.acc_lt,
          mt_ok := validModeTarget_zero hok.2.1,
          link_cnt := ⟨h.link_cnt.1, h.link_cnt.2.1, fun hc hi => hc.elim (fun h6 => (hvpar.2.1 h6).elim
            (fun h8 => h.link_cnt.2.2.1 (Or.inr (Or.inl h8)) hi) (fun h9 => h.link_cnt.2.2.1 (Or.inr (Or.inr h9)) hi))
            (fun h89 => h89.elim (fun h8 => absurd h8 hvpar.2.2.2.1) (fun h9 => absurd h9 hvpar.2.2.2.2.1)), h.link_cnt.2.2.2⟩,
          var_tag := h.var_tag,
          v1_flags := ⟨h.v1_flags.1, h.v1_flags.2.1, h.v1_flags.2.2.1,
            fun hc => hc.elim (fun h10 => h.v1_flags.2.2.2.1 (Or.inr (hvpar.2.2.1 h10))) (fun h13 => absurd h13 hvpar.2.2.2.2.2.2.2),
            fun hc => absurd hc hvpar.2.2.2.2.2.1, fun hc => absurd hc hvpar.2.2.2.2.2.2.1,
            fun hc => absurd hc hvpar.2.2.2.2.2.2.2⟩,
          uc_zero := h.uc_zero, auth_zero := h.auth_zero, uc_slice := h.uc_slice,
          enc_zero := h.enc_zero, dec_zero := h.dec_zero }, by unfold spqrMMeasure; dsimp; pm_omega⟩
    · rw [ite_eq_right hok]; exact hF

theorem spqrMRunAux_fuel_irrel (bs : Bytes) (topEnd : Nat) :
    ∀ (f1 f2 : Nat) (s : SpqrMState), SpqrMInv topEnd s →
      spqrMMeasure topEnd s ≤ f1 → spqrMMeasure topEnd s ≤ f2 →
      spqrMRunAux bs topEnd f1 s = spqrMRunAux bs topEnd f2 s ∧
      SpqrMInv topEnd (spqrMRunAux bs topEnd f1 s) ∧
      ¬ ((spqrMRunAux bs topEnd f1 s).pos < (spqrMRunAux bs topEnd f1 s).curEnd ∨
         0 < (spqrMRunAux bs topEnd f1 s).msgDepth)
  | 0, f2, s, hinv, hf1, _ => by
    have hn : ¬ (s.pos < s.curEnd ∨ 0 < s.msgDepth) := by have := spqrMInv_curEnd_le hinv; unfold spqrMMeasure at hf1; pm_omega
    cases f2 with | zero => exact ⟨rfl, hinv, hn⟩ | succ _ => simp [spqrMRunAux, hn, hinv]
  | _ + 1, 0, s, hinv, _, hf2 => by
    have hn : ¬ (s.pos < s.curEnd ∨ 0 < s.msgDepth) := by have := spqrMInv_curEnd_le hinv; unfold spqrMMeasure at hf2; pm_omega
    simp [spqrMRunAux, hn, hinv]
  | f1 + 1, f2 + 1, s, hinv, hf1, hf2 => by
    simp only [spqrMRunAux]; by_cases hact : s.pos < s.curEnd ∨ 0 < s.msgDepth
    · rw [ite_eq_left hact, ite_eq_left hact]; obtain ⟨hinv', hlt⟩ := spqrMStep_preserves bs hinv hact
      exact spqrMRunAux_fuel_irrel bs topEnd f1 f2 _ hinv' (by pm_omega) (by pm_omega)
    · rw [ite_eq_right hact, ite_eq_right hact]; exact ⟨rfl, hinv, hact⟩

@[expose] def spqrMRun (bs : Bytes) (topEnd : Nat) (s : SpqrMState) : SpqrMState :=
  spqrMRunAux bs topEnd (spqrMMeasure topEnd s) s

private theorem spqrMRun_step (bs : Bytes) {topEnd : Nat} {s : SpqrMState}
    (hinv : SpqrMInv topEnd s) (hact : s.pos < s.curEnd ∨ 0 < s.msgDepth) :
    spqrMRun bs topEnd (spqrMStep bs topEnd s) = spqrMRun bs topEnd s := by
  obtain ⟨hinv', hlt⟩ := spqrMStep_preserves bs hinv hact
  obtain ⟨m, hm⟩ : ∃ m, spqrMMeasure topEnd s = m + 1 := ⟨spqrMMeasure topEnd s - 1, by pm_omega⟩
  unfold spqrMRun; conv_rhs => rw [hm, spqrMRunAux, ite_eq_left hact]
  exact (spqrMRunAux_fuel_irrel bs topEnd _ m _ hinv' le_rfl (by pm_omega)).1

@[expose] def spqrPopAll (bs : Bytes) (topEnd : Nat) : Nat → SpqrMState → SpqrMState
  | 0, s => s
  | k + 1, s => if ¬ s.pos < s.curEnd ∧ 0 < s.msgDepth then spqrPopAll bs topEnd k (spqrMStep bs topEnd s) else s

private theorem spqrPopAll_preserves (bs : Bytes) {topEnd : Nat} :
    ∀ (k : Nat) {s : SpqrMState}, SpqrMInv topEnd s →
      SpqrMInv topEnd (spqrPopAll bs topEnd k s) ∧ spqrMMeasure topEnd (spqrPopAll bs topEnd k s) ≤ spqrMMeasure topEnd s ∧
      spqrMRun bs topEnd (spqrPopAll bs topEnd k s) = spqrMRun bs topEnd s ∧
      (s.msgDepth ≤ k → (spqrPopAll bs topEnd k s).pos = (spqrPopAll bs topEnd k s).curEnd →
        (spqrPopAll bs topEnd k s).msgDepth = 0)
  | 0, _, hinv => ⟨hinv, le_rfl, rfl, fun hd _ => by simp only [spqrPopAll]; pm_omega⟩
  | k + 1, s, hinv => by
    simp only [spqrPopAll]; by_cases hp : ¬ s.pos < s.curEnd ∧ 0 < s.msgDepth
    · rw [ite_eq_left hp]; obtain ⟨hinv1, hlt1⟩ := spqrMStep_preserves bs hinv (Or.inr hp.2)
      have hsd : (spqrMStep bs topEnd s).msgDepth ≤ s.msgDepth - 1 := by
        unfold spqrMStep; rw [ite_eq_right hp.1]; split_ifs <;> dsimp [spqrMFail] <;> pm_omega
      obtain ⟨hinv2, hle2, hrun2, hdone2⟩ := spqrPopAll_preserves bs k hinv1
      exact ⟨hinv2, le_trans hle2 (le_of_lt hlt1), hrun2.trans (spqrMRun_step bs hinv (Or.inr hp.2)), fun hd heq => hdone2 (by pm_omega) heq⟩
    · rw [ite_eq_right hp]; have := hinv.pos_le; exact ⟨hinv, le_rfl, rfl, fun _ heq => by pm_omega⟩

@[expose] def spqrMacroStep (bs : Bytes) (topEnd : Nat) (s : SpqrMState) : SpqrMState :=
  let s1 := spqrMStep bs topEnd s
  spqrPopAll bs topEnd 4 (if s.mode = 0 ∧ s1.mode ≠ 0 ∧ s1.pos < s1.curEnd then spqrMStep bs topEnd s1 else s1)

theorem spqrMacroStep_preserves (bs : Bytes) {topEnd : Nat} {s : SpqrMState}
    (hinv : SpqrMInv topEnd s) (hlt : s.pos < s.curEnd) :
    let s' := spqrMacroStep bs topEnd s
    SpqrMInv topEnd s' ∧ spqrMMeasure topEnd s' < spqrMMeasure topEnd s ∧
    spqrMRun bs topEnd s' = spqrMRun bs topEnd s ∧ (s'.pos = s'.curEnd → s'.msgDepth = 0) := by
  dsimp only [spqrMacroStep]; obtain ⟨hinv1, hlt1⟩ := spqrMStep_preserves bs hinv (Or.inl hlt)
  have hr1 := spqrMRun_step bs hinv (Or.inl hlt); split_ifs with hf
  · obtain ⟨hinv2, hlt2⟩ := spqrMStep_preserves bs hinv1 (Or.inl hf.2.2)
    obtain ⟨hinvP, hleP, hrunP, hdoneP⟩ := spqrPopAll_preserves bs 4 hinv2
    exact ⟨hinvP, lt_of_le_of_lt hleP (lt_trans hlt2 hlt1), hrunP.trans ((spqrMRun_step bs hinv1 (Or.inl hf.2.2)).trans hr1), hdoneP (spqrMInv_msgDepth_le hinv2)⟩
  · obtain ⟨hinvP, hleP, hrunP, hdoneP⟩ := spqrPopAll_preserves bs 4 hinv1
    exact ⟨hinvP, lt_of_le_of_lt hleP hlt1, hrunP.trans hr1, hdoneP (spqrMInv_msgDepth_le hinv1)⟩

@[expose] def spqrMacroRem (bs : Bytes) (topEnd : Nat) (s : SpqrMState) : Nat :=
  if h : s.pos < s.curEnd ∧ spqrMMeasure topEnd (spqrMacroStep bs topEnd s) < spqrMMeasure topEnd s then
    have _ := h.2; spqrMacroRem bs topEnd (spqrMacroStep bs topEnd s) + 1
  else 0
termination_by spqrMMeasure topEnd s
decreasing_by exact h.2

theorem spqrMacroRem_step (bs : Bytes) {topEnd : Nat} {s : SpqrMState}
    (hinv : SpqrMInv topEnd s) (hlt : s.pos < s.curEnd) :
    spqrMacroRem bs topEnd s = spqrMacroRem bs topEnd (spqrMacroStep bs topEnd s) + 1 := by
  have hm := (spqrMacroStep_preserves bs hinv hlt).2.1; conv_lhs => rw [spqrMacroRem]; simp [hlt, hm]

@[expose] def spqrMacroIter (bs : Bytes) (topEnd : Nat) : Nat → SpqrMState → SpqrMState
  | 0, s => s | n + 1, s => spqrMacroIter bs topEnd n (spqrMacroStep bs topEnd s)

theorem spqrMacroIter_succ_right (bs : Bytes) (topEnd : Nat) :
    ∀ (n : Nat) (s : SpqrMState), spqrMacroIter bs topEnd (n + 1) s = spqrMacroStep bs topEnd (spqrMacroIter bs topEnd n s)
  | 0, _ => rfl | n + 1, s => spqrMacroIter_succ_right bs topEnd n (spqrMacroStep bs topEnd s)

theorem spqrMacroIter_spec (bs : Bytes) {topEnd : Nat} (n : Nat) {s : SpqrMState}
    (hinv : SpqrMInv topEnd s) (hnorm : s.pos = s.curEnd → s.msgDepth = 0)
    (hn : n ≤ spqrMacroRem bs topEnd s) :
    let sn := spqrMacroIter bs topEnd n s
    SpqrMInv topEnd sn ∧ (sn.pos = sn.curEnd → sn.msgDepth = 0) ∧
    spqrMRun bs topEnd sn = spqrMRun bs topEnd s ∧ spqrMacroRem bs topEnd sn = spqrMacroRem bs topEnd s - n ∧
    (n < spqrMacroRem bs topEnd s → sn.pos < sn.curEnd) := by
  have hdone : ∀ {s0 : SpqrMState}, ¬ s0.pos < s0.curEnd → spqrMacroRem bs topEnd s0 = 0 := fun h => by rw [spqrMacroRem]; simp [h]
  induction n generalizing s with
  | zero => exact ⟨hinv, hnorm, rfl, by simp [spqrMacroIter], fun hn0 =>
      Classical.byContradiction fun hnl => by dsimp only [spqrMacroIter] at hnl; rw [hdone hnl] at hn0; pm_omega⟩
  | succ k ih =>
    have hlt : s.pos < s.curEnd := Classical.byContradiction fun hnl => by rw [hdone hnl] at hn; pm_omega
    have hst := spqrMacroRem_step bs hinv hlt; rw [hst] at hn
    obtain ⟨hinv1, _, hrun1, hnorm1⟩ := spqrMacroStep_preserves bs hinv hlt
    obtain ⟨hinvN, hnormN, hrunN, hremN, hltN⟩ := ih hinv1 hnorm1 (by pm_omega)
    exact ⟨hinvN, hnormN, hrunN.trans hrun1, by rw [spqrMacroIter, hremN, hst]; pm_omega, fun hn' => hltN (by rw [hst] at hn'; pm_omega)⟩

theorem spqrMacroIter_full_eq (bs : Bytes) :
    let K := spqrMacroRem bs bs.length (spqrMInit bs.length)
    spqrMacroIter bs bs.length K (spqrMInit bs.length) =
      spqrMRunAux bs bs.length (6 * bs.length) (spqrMInit bs.length) := by
  dsimp only; set s0 := spqrMInit bs.length; set K := spqrMacroRem bs bs.length s0
  have hinv0 := spqrMInit_inv bs.length
  obtain ⟨hinvK, hnormK, hrunK, hremK, _⟩ := spqrMacroIter_spec bs K hinv0 (fun _ => rfl) le_rfl
  set sK := spqrMacroIter bs bs.length K s0
  have hnlt : ¬ sK.pos < sK.curEnd := fun hlt => by have := spqrMacroRem_step bs hinvK hlt; rw [Nat.sub_self] at hremK; pm_omega
  have hd0 : sK.msgDepth = 0 := hnormK (by have := hinvK.pos_le; pm_omega)
  have hdone : spqrMRun bs bs.length sK = sK := by
    unfold spqrMRun; cases spqrMMeasure bs.length sK with | zero => rfl | succ _ => simp [spqrMRunAux, hnlt, hd0]
  exact hdone.symm.trans (hrunK.trans (spqrMRunAux_fuel_irrel bs bs.length _ (6 * bs.length) s0 hinv0 le_rfl (by simp [s0, spqrMInit, spqrMMeasure])).1)

@[expose] def spqrFusedInv (s : SpqrMState) : Prop := s.pos < s.curEnd → s.mode ≠ 0 → s.shift ≠ 0

theorem spqrMInit_fusedInv (topEnd : Nat) : spqrFusedInv (spqrMInit topEnd) := by simp [spqrFusedInv, spqrMInit]

private theorem spqrFinishVal_mode_zero {topEnd p1 val : Nat} {s : SpqrMState} :
    (spqrFinishVal topEnd p1 val s).mode = 0 := by
  have hite : ∀ {c : Prop} [Decidable c] {a b : SpqrMState}, a.mode = 0 → b.mode = 0 → (if c then a else b).mode = 0 :=
    fun ha hb => by split <;> assumption
  unfold spqrFinishVal; dsimp only
  split_ifs <;> first | rfl | (unfold spqrEnterSub; dsimp only; repeat (first | rfl | apply hite))

private theorem spqrPopAll_fusedInv (bs : Bytes) {topEnd : Nat} :
    ∀ (k : Nat) {s : SpqrMState}, SpqrMInv topEnd s → spqrFusedInv s → spqrFusedInv (spqrPopAll bs topEnd k s)
  | 0, _, _, hf => hf
  | k + 1, s, hinv, hf => by
    simp only [spqrPopAll]; split_ifs with hp
    · exact spqrPopAll_fusedInv bs k (spqrMStep_preserves bs hinv (Or.inr hp.2)).1 (by
        unfold spqrMStep; rw [ite_eq_right hp.1]; split_ifs with hok
        · intro _ hm; exact absurd hok.2.1 hm
        · simp [spqrFusedInv, spqrMFail])
    · exact hf

theorem spqrMacroStep_fusedInv (bs : Bytes) {topEnd : Nat} {s : SpqrMState}
    (hinv : SpqrMInv topEnd s) (hlt : s.pos < s.curEnd) : spqrFusedInv (spqrMacroStep bs topEnd s) := by
  have hvs : ∀ {s0 : SpqrMState}, s0.pos < s0.curEnd → s0.mode ≠ 0 →
      (spqrMStep bs topEnd s0).mode = 0 ∨ (spqrMStep bs topEnd s0).shift ≠ 0 := fun hlt0 _ => by
    unfold spqrMStep; rw [ite_eq_left hlt0]; dsimp only
    split_ifs <;> first | exact Or.inl rfl | exact Or.inl spqrFinishVal_mode_zero | exact Or.inr (by dsimp; pm_omega)
  dsimp only [spqrMacroStep]; have hinv1 := (spqrMStep_preserves bs hinv (Or.inl hlt)).1; split_ifs with hf
  · exact spqrPopAll_fusedInv bs 4 (spqrMStep_preserves bs hinv1 (Or.inl hf.2.2)).1
      (fun _ hm2 => (hvs hf.2.2 hf.2.1).elim (fun hz => absurd hz hm2) id)
  · exact spqrPopAll_fusedInv bs 4 hinv1 (fun hlt1 hm1 => by
      by_cases hm0 : s.mode = 0; exact absurd ⟨hm0, hm1, hlt1⟩ hf; exact (hvs hlt hm0).elim (fun hz => absurd hz hm1) id)

theorem spqrMacroIter_fusedInv (bs : Bytes) {topEnd : Nat} :
    ∀ (n : Nat) {s : SpqrMState}, SpqrMInv topEnd s → spqrFusedInv s → n ≤ spqrMacroRem bs topEnd s →
      spqrFusedInv (spqrMacroIter bs topEnd n s)
  | 0, _, _, hf, _ => hf
  | n + 1, s, hinv, _, hn => by
    have hlt : s.pos < s.curEnd := Classical.byContradiction fun hnl => by
      rw [show spqrMacroRem bs topEnd s = 0 by rw [spqrMacroRem]; simp [hnl]] at hn; pm_omega
    rw [spqrMacroRem_step bs hinv hlt] at hn
    exact spqrMacroIter_fusedInv bs n (spqrMacroStep_preserves bs hinv hlt).1 (spqrMacroStep_fusedInv bs hinv hlt) (by pm_omega)

end PureInvariants

/-! ## 2. Potential function helper bounds -/

section PotentialBounds

theorem word_cross_step {w topEnd pos : Nat} (hw : 64 ≤ w) (hpos : pos < topEnd) :
    (if 9 < w - (9 * pos) % w then 10 else 20) + 10 * ((9 * topEnd) / w - (9 * (pos + 1)) / w) ≤
    10 + 10 * ((9 * topEnd) / w - (9 * pos) / w) := by
  have hw0 : 0 < w := by pm_omega
  have := Nat.div_add_mod (9 * pos) w; have := Nat.mod_lt (9 * pos) hw0
  have : (9 * (pos + 1)) / w ≤ (9 * topEnd) / w := Nat.div_le_div_right (by pm_omega)
  by_cases hfast : 9 < w - (9 * pos) % w
  · rw [ite_eq_left hfast, show (9 * (pos + 1)) / w = (9 * pos) / w by
      rw [show 9 * (pos + 1) = ((9 * pos) % w + 9) + ((9 * pos) / w) * w by rw [Nat.mul_comm _ w]; pm_omega,
        Nat.add_mul_div_right _ _ hw0, Nat.div_eq_of_lt (by pm_omega), Nat.zero_add]]
  · rw [ite_eq_right hfast]
    have : (9 * pos) / w + 1 ≤ (9 * (pos + 1)) / w :=
      calc (9 * pos) / w + 1 = (((9 * pos) / w + 1) * w) / w := (Nat.mul_div_cancel _ hw0).symm
        _ ≤ (9 * (pos + 1)) / w := Nat.div_le_div_right (by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; pm_omega)
    pm_omega

theorem word_cross_mono {w topEnd p1 p2 : Nat} (hle : p1 ≤ p2) :
    10 * ((9 * topEnd) / w - (9 * p2) / w) ≤ 10 * ((9 * topEnd) / w - (9 * p1) / w) := by
  have := Nat.div_le_div_right (c := w) (show 9 * p1 ≤ 9 * p2 by pm_omega); pm_omega

end PotentialBounds

/-! ## 3. Uniform `21 × 128` macro-free Word-RAM parser blocks and `SmallP` (`0` wide bits) -/

section RamCode

/-- Relocatable `while ¬ exitCnd` loop wrapper `[.branch exitCnd (o + body.length + 2)] ++ body ++ [.jump o]`. -/
@[expose] def loopCode (exitCnd : RAMCond numRegs) (body : RIs) (o : Nat) :
    RIs :=
  .branch exitCnd (o + body.length + 2) :: (body ++ [.jump o])

@[simp] theorem loopCode_length (exitCnd : RAMCond numRegs) (body : RIs)
    (o : Nat) : (loopCode exitCnd body o).length = body.length + 2 := by
  simp [loopCode]

theorem smallP_loopCode {N : Nat} (exitCnd : RAMCond numRegs) (body : RIs)
    (o : Nat) (hb : SmallP N body) (ho : o + (body.length + 2) ≤ N) :
    SmallP N (loopCode exitCnd body o) := by
  simp only [loopCode, smallP_append, SmallP, SmallF]; exact ⟨by pm_omega, hb, by pm_omega, trivial⟩

/-- Fail transition `spqrMFail` (14 instrs). -/
@[expose] def spqrFailCode : RIs :=
  [.const t2 112, .bin .add t2 regHp t2, .const t3 1, .store t2 t3, .const t3 2, .bin .add t2 t2 t3, .load rPos t2, .copy rDepth rPos, .const t3 10,
   .bin .sub rEnd t2 t3, .const rMode 0, .const rShift 0, .const t1 0, .const t2 0]

/-- Bit-buffer synchronization to `9 * rPos` from `mem[hp + 117] = x + 1` (15 instrs). -/
@[expose] def spqrSyncCode : RIs :=
  [.const t1 9, .bin .mul t1 t1 rPos, .bin .div t2 t1 rW, .bin .mod t1 t1 rW, .bin .sub rRem rW t1, .const rPtr 117, .bin .add rPtr regHp rPtr,
   .load rPtr rPtr, .bin .add rPtr rPtr t2, .load rBuf rPtr, .bin .and rBuf rBuf rMask, .bin .shiftRight rBuf rBuf t1, .const t3 1, .bin .add rPtr rPtr t3]
@[expose] def spqrContOkCode : RIs :=
  [.const t2 128, .bin .sub t1 t1 t2, .bin .shiftLeft t1 t1 rShift, .const t2 9, .bin .add t2 regHp t2, .load t3 t2, .bin .or t3 t3 t1, .store t2 t3,
   .const t2 7, .bin .add rShift rShift t2]
@[expose] def c63_t3 : RIs := [.const t3 63]
@[expose] def spqrContIte (o : Nat) : RIs := iteCode (.eq rShift t3) (spqrContOkCode) (spqrFailCode) o
@[expose] def spqrContArm (o : Nat) : RIs := c63_t3 ++ (spqrContIte (o + 1))
@[expose] def spqrMergeOkCode : RIs :=
  [.bin .shiftLeft t1 t1 rShift, .const t2 9, .bin .add t2 regHp t2, .load t3 t2, .bin .or t1 t3 t1, .const rShift 0, .store t2 rShift]
@[expose] def c1_t3 : RIs := [.const t3 1]
@[expose] def spqrMerge63Ite (o : Nat) : RIs := iteCode (.lt t3 t1) (spqrMergeOkCode) (spqrFailCode) o
@[expose] def spqrMerge63Disp (o : Nat) : RIs := c1_t3 ++ (spqrMerge63Ite (o + 1))
@[expose] def spqrMergeShiftIte (o : Nat) : RIs := iteCode (.lt rShift t3) (spqrMerge63Disp (o + 1)) (spqrMergeOkCode) o
@[expose] def spqrMergeShiftBlock (o : Nat) : RIs := c63_t3 ++ (spqrMergeShiftIte (o + 1))
@[expose] def popOneCode : RIs := [.bin .sub rEnd rEnd t1, .load rDepth rEnd, .bin .sub rEnd rEnd t1, .load rAcc rEnd]
@[expose] def popLvl3Inner (o : Nat) : RIs := iteCode (.lt t3 rEnd) ([]) (popOneCode) o
@[expose] def popLvl3Ite (o : Nat) : RIs := iteCode (.eq rPos rDepth) ([]) (popLvl3Inner (o + 2)) o
@[expose] def popLvl3 (o : Nat) : RIs := popOneCode ++ (popLvl3Ite (o + 4))
@[expose] def popLvl2Inner (o : Nat) : RIs := iteCode (.lt t3 rEnd) ([]) (popLvl3 (o + 2)) o
@[expose] def popLvl2Ite (o : Nat) : RIs := iteCode (.eq rPos rDepth) ([]) (popLvl2Inner (o + 2)) o
@[expose] def popLvl2 (o : Nat) : RIs := popOneCode ++ (popLvl2Ite (o + 4))
@[expose] def popLvl1Inner (o : Nat) : RIs := iteCode (.lt t3 rEnd) ([]) (popLvl2 (o + 2)) o
@[expose] def popLvl1Ite (o : Nat) : RIs := iteCode (.eq rPos rDepth) ([]) (popLvl1Inner (o + 2)) o
@[expose] def popLvl1 (o : Nat) : RIs := popOneCode ++ (popLvl1Ite (o + 4))
@[expose] def spqrPopGuardPre : RIs := [.const t1 1, .const t2 254, .bin .sub t2 t2 rAcc, .bin .or t2 t2 rShift, .bin .or t2 t2 rMode]
@[expose] def spqrPopGuardIte (o : Nat) : RIs := iteCode (.lt t2 t1) (spqrFailCode) (popLvl1 (o + 16)) o
@[expose] def spqrPopActive (o : Nat) : RIs := spqrPopGuardPre ++ (spqrPopGuardIte (o + 5))
@[expose] def spqrPopSlowPre : RIs := [.const t3 104, .bin .add t3 regHp t3]
@[expose] def spqrPopSlowIte (o : Nat) : RIs := iteCode (.lt t3 rEnd) ([]) (spqrPopActive (o + 2)) o
@[expose] def spqrPopSlow (o : Nat) : RIs := spqrPopSlowPre ++ (spqrPopSlowIte (o + 2))
@[expose] def spqrPopTail (o : Nat) : RIs := iteCode (.lt rPos rDepth) (spqrPopSlow (o + 1)) ([]) o
@[expose] def unkLookupCode : RIs :=
  [.const t2 7, .bin .and t3 t1 t2, .const t2 254, .bin .add t2 regHp t2, .load t2 t2, .bin .add t2 t2 t3, .load rMode t2]
@[expose] def contFirstCode : RIs := [.bin .sub t1 t1 t2, .const t2 9, .bin .add t2 regHp t2, .store t2 t1, .const rShift 7, .const t2 0]
@[expose] def c128_t2 : RIs := [.const t2 128]
@[expose] def fuseContIte (o : Nat) : RIs := iteCode (.lt t1 t2) (contFirstCode) ([]) o
@[expose] def fuseRead2Inner (o : Nat) : RIs := (readByteBlock o) ++ c128_t2 ++ (fuseContIte (o + 27))
@[expose] def c0_t2 : RIs := [.const t2 0]
@[expose] def fusePosChk (o : Nat) : RIs := iteCode (.lt rPos rDepth) (c0_t2) (fuseRead2Inner (o + 3)) o
@[expose] def subPosPre : RIs := [.bin .sub t3 rDepth rPos]
@[expose] def addPosT2 : RIs := [.bin .add rPos rPos t2]
@[expose] def clrModeT2 : RIs := [.const rMode 0, .const t2 0]
@[expose] def skipFixedOk : RIs :=
  [.bin .add rPos rPos t2, .const t1 9, .bin .mul t1 t1 rPos, .bin .div t2 t1 rW, .bin .mod t1 t1 rW, .bin .sub rRem rW t1, .const rPtr 117,
   .bin .add rPtr regHp rPtr, .load rPtr rPtr, .bin .add rPtr rPtr t2, .load rBuf rPtr, .bin .and rBuf rBuf rMask, .bin .shiftRight rBuf rBuf t1,
   .const t3 1, .bin .add rPtr rPtr t3, .const rMode 0, .const t2 0]
@[expose] def skipFixedIte (o : Nat) : RIs := iteCode (.lt t3 t2) (skipFixedOk) (spqrFailCode) o
@[expose] def skipFixedBy (o : Nat) : RIs := subPosPre ++ (skipFixedIte (o + 1))
@[expose] def keyStartGroup0 : RIs :=
  [.const t3 113, .bin .add t3 regHp t3, .store t3 rAcc, .const rAcc 153, .bin .add t1 t1 rMode, .bin .add t3 regHp rAcc, .store t3 t1,
   .copy rMode rShift, .const t2 0]
@[expose] def c2_t3 : RIs := [.const t3 2]
@[expose] def c8_t2 : RIs := [.const t2 8]
@[expose] def c4_t2 : RIs := [.const t2 4]
@[expose] def skipFixedChoose (o : Nat) : RIs := iteCode (.eq rMode t3) (c8_t2) (c4_t2) o
@[expose] def skipFixedArm (o : Nat) : RIs := c2_t3 ++ (skipFixedChoose (o + 1)) ++ (skipFixedBy (o + 5))
@[expose] def keyTailOtherIte (o : Nat) : RIs := iteCode (.eq rMode rShift) (skipFixedArm (o + 1)) (spqrFailCode) o
@[expose] def keyTailIte (o : Nat) : RIs := iteCode (.eq rMode t3) (keyTailOtherIte (o + 1)) (keyStartGroup0) o
@[expose] def keyTailSchema (o : Nat) : RIs := c1_t3 ++ (keyTailIte (o + 1))
@[expose] def shr32_t2 : RIs := [.const t2 32, .bin .shiftRight t2 t1 t2]
@[expose] def c0_rMode : RIs := [.const rMode 0]
@[expose] def keyGe128Ite (o : Nat) : RIs := iteCode (.eq t2 rShift) (c0_rMode) (unkLookupCode) o
@[expose] def keyGe128Check (o : Nat) : RIs := shr32_t2 ++ (keyGe128Ite (o + 2))
@[expose] def keyGe126Ite (o : Nat) : RIs := iteCode (.lt t1 t2) (keyGe128Check (o + 1)) (c0_rMode) o
@[expose] def keyGe126Schema (o : Nat) : RIs := c128_t2 ++ (keyGe126Ite (o + 1))
@[expose] def c126_t2 : RIs := [.const t2 126]
@[expose] def tblHitCode : RIs := [.bin .add rMode rAcc t1, .load rMode rMode]
@[expose] def schemaLookupIte (o : Nat) : RIs := iteCode (.lt t1 t2) (keyGe126Schema (o + 1)) (tblHitCode) o
@[expose] def c96_t2 : RIs := [.const t2 96]
@[expose] def schemaPostIte (o : Nat) : RIs := iteCode (.lt t2 rMode) (keyTailSchema (o + 1)) (fusePosChk (o + 69)) o
@[expose] def schemaDispBody (o : Nat) : RIs := c126_t2 ++ (schemaLookupIte (o + 1)) ++ c96_t2 ++ (schemaPostIte (o + 22))
@[expose] def c153_t3 : RIs := [.const t3 153]
@[expose] def endGrpSubCode : RIs := [.const t3 1, .bin .sub rAcc rAcc t3, .const t2 0]
@[expose] def endGrpTopCode : RIs := [.const t3 113, .bin .add t3 regHp t3, .load rAcc t3, .const t2 0]
@[expose] def endGrpIte (o : Nat) : RIs := iteCode (.eq rAcc t3) (endGrpSubCode) (endGrpTopCode) o
@[expose] def endGroupMatch (o : Nat) : RIs := c153_t3 ++ (endGrpIte (o + 1))
@[expose] def groupStartCode : RIs := [.const t3 1, .bin .add rAcc rAcc t3, .bin .add t1 t1 t3, .bin .add t3 regHp rAcc, .store t3 t1, .const t2 0]
@[expose] def groupOtherTailIte (o : Nat) : RIs := iteCode (.eq rMode rShift) (skipFixedArm (o + 1)) (spqrFailCode) o
@[expose] def groupOtherPostIte (o : Nat) : RIs := iteCode (.lt t2 rMode) (groupOtherTailIte (o + 1)) (fusePosChk (o + 57)) o
@[expose] def groupOtherWt (o : Nat) : RIs := unkLookupCode ++ c96_t2 ++ (groupOtherPostIte (o + 8))
@[expose] def wt3Pre : RIs := [.const t2 7, .bin .and t3 t1 t2, .const t2 3]
@[expose] def groupNonEndIte (o : Nat) : RIs := iteCode (.eq t3 t2) (groupOtherWt (o + 1)) (groupStartCode) o
@[expose] def groupNonEndOk (o : Nat) : RIs := wt3Pre ++ (groupNonEndIte (o + 3))
@[expose] def grpDepthPre : RIs := [.bin .sub t2 rEnd regHp, .bin .add t2 t2 rAcc, .bin .add t2 t2 rAcc, .const t3 608]
@[expose] def grpDepthIte (o : Nat) : RIs := iteCode (.lt t2 t3) (spqrFailCode) (groupNonEndOk (o + 16)) o
@[expose] def grpDepthCheck (o : Nat) : RIs := grpDepthPre ++ (grpDepthIte (o + 4))
@[expose] def grpHi32Ite (o : Nat) : RIs := iteCode (.eq t2 rShift) (spqrFailCode) (grpDepthCheck (o + 16)) o
@[expose] def grpHi32Check (o : Nat) : RIs := shr32_t2 ++ (grpHi32Ite (o + 2))
@[expose] def c7_t2 : RIs := [.const t2 7]
@[expose] def grpMinKeyIte (o : Nat) : RIs := iteCode (.lt t2 t1) (spqrFailCode) (grpHi32Check (o + 16)) o
@[expose] def groupNotEnd (o : Nat) : RIs := c7_t2 ++ (grpMinKeyIte (o + 1))
@[expose] def grpLoadTop : RIs := [.bin .add t2 regHp rAcc, .load t2 t2]
@[expose] def groupDispIte (o : Nat) : RIs := iteCode (.eq t1 t2) (groupNotEnd (o + 1)) (endGroupMatch (o + 171)) o
@[expose] def groupDispBody (o : Nat) : RIs := grpLoadTop ++ (groupDispIte (o + 2))
@[expose] def c253_t2 : RIs := [.const t2 253]
@[expose] def keyDispIte (o : Nat) : RIs := iteCode (.lt t2 rAcc) (groupDispBody (o + 1)) (schemaDispBody (o + 185)) o
@[expose] def keyDisp (o : Nat) : RIs := c253_t2 ++ (keyDispIte (o + 1))
@[expose] def c1_t1 : RIs := [.const t1 1]
@[expose] def valBoolClamp (o : Nat) : RIs := iteCode (.lt rShift t1) ([]) (c1_t1) o
@[expose] def valBoolStore : RIs :=
  [.const t3 103, .bin .add t3 regHp t3, .store t3 t1, .load t1 regHp, .const t2 49, .bin .add t3 t3 t2, .store t3 t1, .const rMode 0]
@[expose] def valBoolCode (o : Nat) : RIs := (valBoolClamp o) ++ valBoolStore
@[expose] def valU64_12 : RIs := [.const t3 12, .bin .add t3 regHp t3, .store t3 t1, .const rMode 0]
@[expose] def valU64_15 : RIs := [.const t3 15, .bin .add t3 regHp t3, .store t3 t1, .const rMode 0]
@[expose] def valU64_83 : RIs :=
  [.const t3 83, .bin .add t3 regHp t3, .store t3 t1, .load t1 regHp, .const t2 49, .bin .add t3 t3 t2, .store t3 t1, .const rMode 0]
@[expose] def c106_t2 : RIs := [.const t2 106]
@[expose] def valU64HiIte (o : Nat) : RIs := iteCode (.eq rMode t2) (valU64_83) (valU64_15) o
@[expose] def valU64Hi (o : Nat) : RIs := c106_t2 ++ (valU64HiIte (o + 1))
@[expose] def c105_t2 : RIs := [.const t2 105]
@[expose] def valU64Ite (o : Nat) : RIs := iteCode (.eq rMode t2) (valU64Hi (o + 1)) (valU64_12) o
@[expose] def valU64Disp (o : Nat) : RIs := c105_t2 ++ (valU64Ite (o + 1))
@[expose] def c103_t2 : RIs := [.const t2 103]
@[expose] def val103orU64Ite (o : Nat) : RIs := iteCode (.eq rMode t2) (valU64Disp (o + 1)) (c0_rMode) o
@[expose] def val103orU64 (o : Nat) : RIs := c103_t2 ++ (val103orU64Ite (o + 1))
@[expose] def c104_t2 : RIs := [.const t2 104]
@[expose] def val103to107Ite (o : Nat) : RIs := iteCode (.eq rMode t2) (val103orU64 (o + 1)) (valBoolCode (o + 28)) o
@[expose] def val103to107 (o : Nat) : RIs := c104_t2 ++ (val103to107Ite (o + 1))
@[expose] def valU32MaskPre : RIs := [.const t3 1, .const t2 32, .bin .shiftLeft t2 t3 t2, .bin .sub t2 t2 t3, .bin .and t1 t1 t2, .const t3 211]
@[expose] def valU32DirectPre : RIs := [.const t2 110, .bin .sub t2 rMode t2, .bin .add t2 regHp t2, .store t2 t1, .const t3 205]
@[expose] def valU32StampTail : RIs := [.load t3 regHp, .const rMode 49, .bin .add t2 t2 rMode, .store t2 t3, .const rMode 0]
@[expose] def valU32StampIte (o : Nat) : RIs := iteCode (.lt t3 rMode) (c0_rMode) (valU32StampTail) o
@[expose] def valU32Direct (o : Nat) : RIs := valU32DirectPre ++ (valU32StampIte (o + 5))
@[expose] def valU32LinkCode : RIs :=
  [.const t2 116, .bin .add t2 regHp t2, .load t2 t2, .const t3 191, .bin .sub rMode rMode t3, .bin .add t2 t2 rMode, .store t2 t1, .const rMode 0]
@[expose] def valU32KindIte (o : Nat) : RIs := iteCode (.lt t3 rMode) (valU32Direct (o + 1)) (valU32LinkCode) o
@[expose] def valU32Code (o : Nat) : RIs := valU32MaskPre ++ (valU32KindIte (o + 6))
@[expose] def enterSub7Push : RIs :=
  [.store rEnd rAcc, .const t3 1, .bin .add rEnd rEnd t3, .store rEnd rDepth, .bin .add rEnd rEnd t3, .bin .add rDepth rPos t1, .const t3 102,
   .bin .sub t3 rMode t3, .bin .add t3 regHp t3, .load rAcc t3]
@[expose] def enterSub7PushIte (o : Nat) : RIs := iteCode (.lt rShift t1) ([]) (enterSub7Push) o
@[expose] def enterSub7VtPre : RIs := [.const t2 220, .bin .sub rMode rMode t2, .const t3 81, .bin .add t3 regHp t3, .load t2 t3]
@[expose] def enterSub7FlipCode : RIs := [.store t3 rMode, .load t1 regHp, .const t2 1, .bin .add t1 t1 t2, .store regHp t1, .const rMode 0]
@[expose] def enterSub7FlipIte (o : Nat) : RIs := iteCode (.eq t2 rMode) (enterSub7FlipCode) (c0_rMode) o
@[expose] def enterSub7Ok (o : Nat) : RIs := (enterSub7PushIte o) ++ enterSub7VtPre ++ (enterSub7FlipIte (o + 17))
@[expose] def enterSub7DispIte (o : Nat) : RIs := iteCode (.lt t3 t1) (enterSub7Ok (o + 1)) (spqrFailCode) o
@[expose] def enterSub7Disp (o : Nat) : RIs := subPosPre ++ (enterSub7DispIte (o + 1))
@[expose] def c113_t2 : RIs := [.const t2 113]
@[expose] def val103to218Ite (o : Nat) : RIs := iteCode (.lt t2 rMode) (val103to107 (o + 1)) (valU32Code (o + 42)) o
@[expose] def val103to218 (o : Nat) : RIs := c113_t2 ++ (val103to218Ite (o + 1))
@[expose] def c220_t2 : RIs := [.const t2 220]
@[expose] def val103to231Ite (o : Nat) : RIs := iteCode (.lt t2 rMode) (val103to218 (o + 1)) (enterSub7Disp (o + 74)) o
@[expose] def val103to231 (o : Nat) : RIs := c220_t2 ++ (val103to231Ite (o + 1))
@[expose] def mode8WriteCode : RIs :=
  [.bin .add t3 regHp rMode, .load t2 t3, .store t3 regFp, .store regFp rPos, .const t3 1, .bin .add regFp regFp t3, .store regFp t1,
   .bin .add regFp regFp t3, .store regFp t2, .bin .add regFp regFp t3, .const rMode 0]
@[expose] def skipBytesAdvSync : RIs :=
  [.bin .add rPos rPos t1, .const t1 9, .bin .mul t1 t1 rPos, .bin .div t2 t1 rW, .bin .mod t1 t1 rW, .bin .sub rRem rW t1, .const rPtr 117,
   .bin .add rPtr regHp rPtr, .load rPtr rPtr, .bin .add rPtr rPtr t2, .load rBuf rPtr, .bin .and rBuf rBuf rMask, .bin .shiftRight rBuf rBuf t1,
   .const t3 1, .bin .add rPtr rPtr t3]
@[expose] def skipBytesTail (o : Nat) : RIs := iteCode (.eq t1 rMode) (skipBytesAdvSync) ([]) o
@[expose] def mode8OkBlock (o : Nat) : RIs := mode8WriteCode ++ (skipBytesTail (o + 11))
@[expose] def mode8DispIte (o : Nat) : RIs := iteCode (.lt t3 t1) (mode8OkBlock (o + 1)) (spqrFailCode) o
@[expose] def mode8Disp (o : Nat) : RIs := subPosPre ++ (mode8DispIte (o + 1))
@[expose] def valLt232Ite (o : Nat) : RIs := iteCode (.lt rMode t2) (val103to231 (o + 1)) (mode8Disp (o + 120)) o
@[expose] def valLt232 (o : Nat) : RIs := c103_t2 ++ (valLt232Ite (o + 1))
@[expose] def enterSub10Push : RIs :=
  [.store rEnd rAcc, .const t3 1, .bin .add rEnd rEnd t3, .store rEnd rDepth, .bin .add rEnd rEnd t3, .bin .add rDepth rPos t1, .const t2 81,
   .bin .add t2 regHp t2, .load t2 t2, .const t3 255, .bin .add t3 regHp t3, .load t3 t3, .bin .add t3 t3 t2, .load rAcc t3]
@[expose] def enterSub10PushIte (o : Nat) : RIs := iteCode (.lt rShift t1) ([]) (enterSub10Push) o
@[expose] def enterSub10Tail : RIs :=
  [.const t1 1, .const t3 82, .bin .add t3 regHp t3, .store t3 t1, .load t1 regHp, .const rMode 49, .bin .add t3 t3 rMode, .store t3 t1, .const rMode 0]
@[expose] def enterSub10Ok (o : Nat) : RIs := (enterSub10PushIte o) ++ enterSub10Tail
@[expose] def enterSub5Push : RIs :=
  [.store rEnd rAcc, .const t3 1, .bin .add rEnd rEnd t3, .store rEnd rDepth, .bin .add rEnd rEnd t3, .bin .add rDepth rPos t1, .const t3 384,
   .bin .add rAcc rAcc t3]
@[expose] def enterSub5PushIte (o : Nat) : RIs := iteCode (.lt rShift t1) ([]) (enterSub5Push) o
@[expose] def enterSub5Tail : RIs := [.const t1 1, .const t3 16, .bin .add t3 regHp t3, .store t3 t1, .const rMode 0]
@[expose] def enterSub5Ok (o : Nat) : RIs := (enterSub5PushIte o) ++ enterSub5Tail
@[expose] def c350_t3 : RIs := [.const t3 350]
@[expose] def valSliceDirectPre : RIs :=
  [.const t2 250, .bin .sub t2 rMode t2, .bin .add t2 regHp t2, .store t2 rPos, .const t3 1, .bin .add t3 t2 t3, .store t3 t1, .const t3 334]
@[expose] def valSliceStampTail : RIs :=
  [.load t3 regHp, .const rMode 49, .bin .add t2 t2 rMode, .store t2 t3, .const rMode 1, .bin .add t2 t2 rMode, .store t2 t3, .const rMode 0]
@[expose] def valSliceStampIte (o : Nat) : RIs := iteCode (.lt t3 rMode) (c0_rMode) (valSliceStampTail) o
@[expose] def valSliceDirect (o : Nat) : RIs := valSliceDirectPre ++ (valSliceStampIte (o + 8))
@[expose] def valSliceLinkCode : RIs :=
  [.const t2 116, .bin .add t2 regHp t2, .load t2 t2, .const t3 330, .bin .sub rMode rMode t3, .bin .add t2 t2 rMode, .store t2 rPos, .const t3 1,
   .bin .add t3 t2 t3, .store t3 t1, .const rMode 0]
@[expose] def valSliceKindIte (o : Nat) : RIs := iteCode (.lt t3 rMode) (valSliceDirect (o + 1)) (valSliceLinkCode) o
@[expose] def valSliceWrite (o : Nat) : RIs := c350_t3 ++ (valSliceKindIte (o + 1))
@[expose] def c361_t2 : RIs := [.const t2 361]
@[expose] def valGe250Choose (o : Nat) : RIs := iteCode (.lt rMode t2) (c0_rMode) (valSliceWrite (o + 3)) o
@[expose] def valGe250Ok (o : Nat) : RIs := c361_t2 ++ (valGe250Choose (o + 1)) ++ (skipBytesTail (o + 37))
@[expose] def c233_t2 : RIs := [.const t2 233]
@[expose] def val233to361Ite (o : Nat) : RIs := iteCode (.lt t2 rMode) (enterSub5Ok (o + 1)) (valGe250Ok (o + 17)) o
@[expose] def val233to361Ok (o : Nat) : RIs := c233_t2 ++ (val233to361Ite (o + 1))
@[expose] def valGe232Ok (o : Nat) : RIs := iteCode (.eq rMode t2) (val233to361Ok (o + 1)) (enterSub10Ok (o + 74)) o
@[expose] def valGe232Ite (o : Nat) : RIs := iteCode (.lt t3 t1) (valGe232Ok (o + 1)) (spqrFailCode) o
@[expose] def valGe232 (o : Nat) : RIs := subPosPre ++ (valGe232Ite (o + 1))
@[expose] def c232_t2 : RIs := [.const t2 232]
@[expose] def valLt400Ite (o : Nat) : RIs := iteCode (.lt rMode t2) (valGe232 (o + 1)) (valLt232 (o + 118)) o
@[expose] def valLt400 (o : Nat) : RIs := c232_t2 ++ (valLt400Ite (o + 1))
@[expose] def enterRowPushCode : RIs :=
  [.store rEnd rAcc, .const t3 1, .bin .add rEnd rEnd t3, .store rEnd rDepth, .bin .add rEnd rEnd t3, .bin .add rDepth rPos t1, .copy rAcc rMode]
@[expose] def enterRowPushIte (o : Nat) : RIs := iteCode (.lt rShift t1) ([]) (enterRowPushCode) o
@[expose] def enterRowLoadMeta : RIs := [.const t3 126, .bin .add t3 rMode t3, .load t2 t3]
@[expose] def enterKind1Pre : RIs := [.load t1 regHp, .const t3 95, .bin .add t3 regHp t3, .load rMode t3]
@[expose] def enterKind1Init : RIs :=
  [.store t3 t1, .const rMode 0, .bin .add t3 t3 t2, .bin .add t3 t3 t2, .store t3 rMode, .bin .add t3 t3 t2, .store t3 rMode]
@[expose] def enterKind1Ite (o : Nat) : RIs := iteCode (.eq rMode t1) (enterKind1Init) (c0_rMode) o
@[expose] def enterKind1 (o : Nat) : RIs := enterKind1Pre ++ (enterKind1Ite (o + 4))
@[expose] def enterKind2Pre : RIs := [.load t1 regHp, .const t3 99, .bin .add t3 regHp t3, .load t2 t3]
@[expose] def enterKind2Init : RIs := [.store t3 t1, .const rMode 0, .const t1 3, .bin .add t3 t3 t1, .store t3 rMode]
@[expose] def enterKind2Ite (o : Nat) : RIs := iteCode (.eq t2 t1) (enterKind2Init) (c0_rMode) o
@[expose] def enterKind2 (o : Nat) : RIs := enterKind2Pre ++ (enterKind2Ite (o + 4))
@[expose] def enterKind3 : RIs :=
  [.const t1 1, .const t3 84, .bin .add t3 regHp t3, .store t3 t1, .load t1 regHp, .const rMode 49, .bin .add t3 t3 rMode, .store t3 t1, .const rMode 0]
@[expose] def enterKind8Pre : RIs := [.const t3 19, .bin .add t3 regHp t3, .load t1 t3, .const t2 4]
@[expose] def enterKind8Ge : RIs := [.const t1 48, .bin .add t1 regHp t1, .const t3 116, .bin .add t3 regHp t3, .store t3 t1, .const rMode 0]
@[expose] def enterKind8Lt : RIs :=
  [.const t2 1, .bin .add t2 t1 t2, .store t3 t2, .const t2 12, .bin .mul t1 t1 t2, .bin .add t1 regHp t1, .const t3 116, .bin .add t3 regHp t3,
   .store t3 t1, .const rMode 0]
@[expose] def enterKind8Ite (o : Nat) : RIs := iteCode (.lt t1 t2) (enterKind8Ge) (enterKind8Lt) o
@[expose] def enterKind8 (o : Nat) : RIs := enterKind8Pre ++ (enterKind8Ite (o + 4))
@[expose] def enterOneFlag : RIs := [.const t3 127, .bin .add t3 rMode t3, .load t3 t3, .const t1 1, .store t3 t1, .const rMode 0]
@[expose] def enterKindDir : RIs := [.const t3 116, .bin .add t3 regHp t3, .load t1 t3, .bin .add t1 t1 t2, .const t3 1, .store t1 t3, .const rMode 0]
@[expose] def c8_t3 : RIs := [.const t3 8]
@[expose] def enterKindGe8Ite (o : Nat) : RIs := iteCode (.lt t3 t2) (enterOneFlag) (enterKindDir) o
@[expose] def enterKindGe8 (o : Nat) : RIs := c8_t3 ++ (enterKindGe8Ite (o + 1))
@[expose] def enterKind1or2Ite (o : Nat) : RIs := iteCode (.eq t2 t3) (enterKind2 (o + 1)) (enterKind1 (o + 14)) o
@[expose] def enterKind1or2 (o : Nat) : RIs := c1_t3 ++ (enterKind1or2Ite (o + 1))
@[expose] def c3_t3 : RIs := [.const t3 3]
@[expose] def enterKindLt7Ite (o : Nat) : RIs := iteCode (.lt t2 t3) (enterKind8 (o + 1)) (enterKind1or2 (o + 24)) o
@[expose] def enterKindLt7 (o : Nat) : RIs := c3_t3 ++ (enterKindLt7Ite (o + 1))
@[expose] def c7_t3 : RIs := [.const t3 7]
@[expose] def enterKindNot3Ite (o : Nat) : RIs := iteCode (.lt t3 t2) (enterKindLt7 (o + 1)) (enterKindGe8 (o + 56)) o
@[expose] def enterKindNot3 (o : Nat) : RIs := c7_t3 ++ (enterKindNot3Ite (o + 1))
@[expose] def enterKindTreeIte (o : Nat) : RIs := iteCode (.eq t2 t3) (enterKindNot3 (o + 1)) (enterKind3) o
@[expose] def enterKindTree (o : Nat) : RIs := c3_t3 ++ (enterKindTreeIte (o + 1))
@[expose] def enterRowOk (o : Nat) : RIs := (enterRowPushIte o) ++ enterRowLoadMeta ++ (enterKindTree (o + 12))
@[expose] def enterRowSubIte (o : Nat) : RIs := iteCode (.lt t3 t1) (enterRowOk (o + 1)) (spqrFailCode) o
@[expose] def enterRowSub (o : Nat) : RIs := subPosPre ++ (enterRowSubIte (o + 1))
@[expose] def c399_t2 : RIs := [.const t2 399]
@[expose] def valDispIte (o : Nat) : RIs := iteCode (.lt t2 rMode) (valLt400 (o + 1)) (enterRowSub (o + 287)) o
@[expose] def valDisp (o : Nat) : RIs := c399_t2 ++ (valDispIte (o + 1))
@[expose] def c0_t3 : RIs := [.const t3 0]
@[expose] def termMergeIte (o : Nat) : RIs := iteCode (.eq rShift t3) (spqrMergeShiftBlock (o + 1)) ([]) o
@[expose] def termKeyIte (o : Nat) : RIs := iteCode (.eq rMode rShift) ([]) (keyDisp (o + 2)) o
@[expose] def termValIte (o : Nat) : RIs := iteCode (.lt rShift t2) ([]) (valDisp (o + 2)) o
@[expose] def spqrTermArm (o : Nat) : RIs := c0_t3 ++ (termMergeIte (o + 1)) ++ (termKeyIte (o + 37)) ++ (termValIte (o + 354))
@[expose] def spqrByteIte (o : Nat) : RIs := iteCode (.lt t1 t2) (spqrContArm (o + 1)) (spqrTermArm (o + 29)) o
@[expose] def spqrBody (o : Nat) : RIs := (readByteBlock o) ++ c128_t2 ++ (spqrByteIte (o + 27)) ++ (spqrPopTail (o + 814))
@[expose] def spqrLoop (o : Nat) : RIs := loopCode (.eq rPos rDepth) (spqrBody (o + 1)) o
@[expose] def proHdr (w dst : Nat) : RIs :=
  [.const t1 1, .const t2 dst, .bin .add t2 regFp t2, .bin .add t2 t2 t1, .load t1 t2, .load rDepth t1, .const t2 1, .bin .sub rDepth rDepth t2,
   .const t3 9, .bin .div rDepth rDepth t3, .bin .add t1 t1 t2, .const rW w, .bin .sub rMask rW t2, .bin .shiftLeft t3 t2 rMask, .bin .sub rMask t3 t2,
   .bin .add rMask t3 rMask, .store regHp t2, .copy rEnd regFp, .copy rPos t1, .const rShift 1, .bin .add t1 regHp rShift, .const rRem 19, .const rBuf 0]
@[expose] def proZ8 : RIs :=
  [.store t1 rBuf, .bin .add t1 t1 rShift, .store t1 rBuf, .bin .add t1 t1 rShift, .store t1 rBuf, .bin .add t1 t1 rShift, .store t1 rBuf,
   .bin .add t1 t1 rShift, .store t1 rBuf, .bin .add t1 t1 rShift, .store t1 rBuf, .bin .add t1 t1 rShift, .store t1 rBuf, .bin .add t1 t1 rShift,
   .store t1 rBuf, .bin .add t1 t1 rShift]
@[expose] def proZ9 : RIs :=
  [.store t1 rBuf, .bin .add t1 t1 rShift, .store t1 rBuf, .bin .add t1 t1 rShift, .store t1 rBuf, .bin .add t1 t1 rShift, .store t1 rBuf,
   .bin .add t1 t1 rShift, .store t1 rBuf, .bin .add t1 t1 rShift, .store t1 rBuf, .bin .add t1 t1 rShift, .store t1 rBuf, .bin .add t1 t1 rShift,
   .store t1 rBuf, .bin .add t1 t1 rShift, .bin .sub rRem rRem rShift]
@[expose] def proZLoop (o : Nat) : RIs := loopCode (.eq rRem rBuf) (proZ9) o
@[expose] def proMeta : RIs :=
  [.const t2 114, .bin .add t2 regHp t2, .store t2 rDepth, .bin .add t2 t2 rShift, .store t2 rEnd, .bin .add t2 t2 rShift, .store t2 regHp,
   .bin .add t2 t2 rShift, .store t2 rPos, .const t3 3, .bin .mul rAcc rDepth t3, .const t3 400, .bin .add rAcc rAcc t3, .bin .add rAcc regHp rAcc,
   .bin .add t2 t2 rShift, .store t2 rAcc, .const t2 254, .bin .add t2 regHp t2, .const t3 912, .bin .add t3 rAcc t3, .store t2 t3,
   .bin .add t2 t2 rShift, .const t3 21, .const rMode 128, .bin .mul t3 t3 rMode, .bin .add t3 rAcc t3, .store t2 t3]
@[expose] def proMaskSetupA : RIs :=
  [.const t1 200, .bin .add t1 regHp t1, .const rPos 15, .const rEnd 7, .const rPtr 3, .store t1 rEnd, .bin .add t1 t1 rShift, .store t1 rPos,
   .bin .add t1 t1 rShift, .const t2 63, .store t1 t2, .bin .add t1 t1 rShift, .const t2 11, .bin .shiftLeft t2 rShift t2, .bin .sub t2 t2 rShift,
   .store t1 t2, .bin .add t1 t1 rShift, .store t1 rPtr, .bin .add t1 t1 rShift, .store t1 rPtr, .bin .add t1 t1 rShift, .store t1 rPtr,
   .bin .add t1 t1 rShift, .store t1 rShift]
@[expose] def proMaskSetupB : RIs :=
  [.bin .add t1 t1 rShift, .store t1 rPtr, .bin .add t1 t1 rShift, .store t1 rPtr, .bin .add t1 t1 rShift, .const t2 5, .store t1 t2,
   .bin .add t1 t1 rShift, .store t1 rEnd, .bin .add t1 t1 rShift, .store t1 rEnd, .bin .add t1 t1 rShift, .store t1 rEnd, .bin .add t1 t1 rShift,
   .store t1 rPtr, .bin .add t1 t1 rShift, .store t1 rEnd, .bin .add t1 t1 rShift, .store t1 rPos, .bin .add t1 t1 rShift, .const t2 31, .store t1 t2,
   .bin .add t1 t1 rShift, .store t1 rEnd, .bin .add t1 t1 rShift, .store t1 rPos, .bin .add t1 t1 rShift, .store t1 rPtr]
@[expose] def proMaskInit : RIs :=
  [.const rMode 200, .bin .add rMode regHp rMode, .copy t1 rAcc, .const rPos 103, .const rEnd 3, .const rPtr 361, .const regFp 2, .const rRem 21]
@[expose] def proWriteUnk : RIs :=
  [.store t1 rPos, .bin .add t1 t1 rShift, .store t1 rEnd, .bin .add t1 t1 rShift, .store t1 rPtr, .bin .add t1 t1 rShift, .store t1 rShift,
   .bin .add t1 t1 rShift, .store t1 rBuf, .bin .add t1 t1 rShift, .store t1 regFp, .bin .add t1 t1 rShift, .store t1 rBuf, .bin .add t1 t1 rShift,
   .store t1 rBuf, .bin .add t1 t1 rShift]
@[expose] def proInnerPre : RIs := [.bin .and t3 t2 rShift]
@[expose] def proInnerIte (o : Nat) : RIs := iteCode (.eq t3 rBuf) (proZ8) (proWriteUnk) o
@[expose] def proInnerPost : RIs := [.bin .shiftRight t2 t2 rShift, .bin .sub rW rW rShift]
@[expose] def proInnerBody (o : Nat) : RIs := proInnerPre ++ (proInnerIte (o + 1)) ++ proInnerPost
@[expose] def proInner15 (o : Nat) : RIs := loopCode (.eq rW rBuf) (proInnerBody (o + 1)) o
@[expose] def proOuterMid : RIs := [.load t2 rMode, .const rW 15]
@[expose] def proOuterPost : RIs := [.bin .add rMode rMode rShift, .bin .sub rRem rRem rShift]
@[expose] def proOuterBody (o : Nat) : RIs := proZ8 ++ proOuterMid ++ (proInner15 (o + 18)) ++ proOuterPost
@[expose] def proOuter21 (o : Nat) : RIs := loopCode (.eq rRem rBuf) (proOuterBody (o + 1)) o
@[expose] def proRow3Pre : RIs := [.const t2 394, .bin .add t2 rAcc t2, .const t3 221, .const rPos 8, .const rRem 11]
@[expose] def proRow3Body : RIs := [.store t2 t3, .bin .add t2 t2 rPos, .bin .add t3 t3 rShift, .bin .sub rRem rRem rShift]
@[expose] def proRow3Lp (o : Nat) : RIs := loopCode (.eq rRem rBuf) (proRow3Body) o
@[expose] def proRow3 (o : Nat) : RIs := proRow3Pre ++ (proRow3Lp (o + 5))
@[expose] def proFin (w : Nat) : RIs :=
  [.const rW w, .const t2 256, .bin .add regFp regHp t2, .const t2 114, .bin .add t2 regHp t2, .load rDepth t2, .const t3 10, .bin .sub rEnd t2 t3,
   .const rPos 0, .const rMode 0, .const rShift 0, .const t1 9, .bin .mul t1 t1 rPos, .bin .div t2 t1 rW, .bin .mod t1 t1 rW, .bin .sub rRem rW t1,
   .const rPtr 117, .bin .add rPtr regHp rPtr, .load rPtr rPtr, .bin .add rPtr rPtr t2, .load rBuf rPtr, .bin .and rBuf rBuf rMask,
   .bin .shiftRight rBuf rBuf t1, .const t3 1, .bin .add rPtr rPtr t3]
@[expose] def proPatch1 : RIs :=
  [.const rMode 128, .const rBuf 8, .const rPos 2, .const rEnd 6, .const rPtr 10, .const t3 8, .const t2 254, .bin .add t2 rAcc t2, .store t2 t3,
   .bin .add t2 t2 rMode, .store t2 t3, .bin .add t2 t2 rMode, .store t2 t3, .bin .add t2 t2 rMode, .store t2 t3, .bin .add t2 t2 rMode, .store t2 t3,
   .const t3 107, .const t2 14, .bin .mul t2 t2 rMode, .bin .add t2 rAcc t2, .const t1 8, .bin .add t2 t2 t1, .store t2 t3]
@[expose] def proPatch2 : RIs :=
  [.bin .add t2 t2 rMode, .store t2 t3, .bin .add t2 t2 rMode, .store t2 t3, .bin .add t2 t2 rMode, .store t2 t3, .const t3 232, .const t2 7,
   .bin .mul t2 t2 rMode, .bin .add t2 rAcc t2, .const t1 10, .bin .add t2 t2 t1, .store t2 t3, .bin .add t2 t2 rMode, .store t2 t3,
   .bin .add t2 t2 rMode, .store t2 t3, .bin .add t2 t2 rMode, .store t2 t3, .bin .add t2 t2 rMode, .store t2 t3, .const t3 339, .const t2 15,
   .bin .mul t2 t2 rMode]
@[expose] def proPatch3 : RIs :=
  [.bin .add t2 rAcc t2, .const t1 26, .bin .add t2 t2 t1, .store t2 t3, .bin .add t2 t2 rMode, .store t2 t3, .bin .add t2 t2 rMode, .store t2 t3,
   .const t3 341, .const t2 16, .bin .mul t2 t2 rMode, .bin .add t2 rAcc t2, .const t1 34, .bin .add t2 t2 t1, .store t2 t3, .bin .add t2 t2 rMode,
   .store t2 t3, .const t3 7, .bin .mul t3 t3 rMode, .bin .add t3 rAcc t3, .const t2 119, .bin .add t2 regHp t2, .store t2 t3, .const t3 8]
@[expose] def proPatch4 : RIs :=
  [.bin .mul t3 t3 rMode, .bin .add t3 rAcc t3, .const t2 120, .bin .add t2 regHp t2, .store t2 t3, .bin .add t2 t2 rPos, .store t2 t3, .const t1 5,
   .bin .add t2 t2 t1, .store t2 t3, .bin .add t2 t2 rPos, .store t2 t3, .const t3 9, .bin .mul t3 t3 rMode, .bin .add t3 rAcc t3, .const t2 124,
   .bin .add t2 regHp t2, .store t2 t3, .bin .add t2 t2 rShift, .store t2 t3, .const t1 3, .bin .add t2 t2 t1, .store t2 t3, .const t3 10]
@[expose] def proPatch5 : RIs :=
  [.bin .mul t3 t3 rMode, .bin .add t3 rAcc t3, .const t2 123, .bin .add t2 regHp t2, .store t2 t3, .const t3 11, .bin .mul t3 t3 rMode,
   .bin .add t3 rAcc t3, .const t2 121, .bin .add t2 regHp t2, .store t2 t3, .const t1 5, .bin .add t2 t2 t1, .store t2 t3, .const t3 14,
   .bin .mul t3 t3 rMode, .bin .add t3 rAcc t3, .const t2 21, .bin .mul t2 t2 rMode, .bin .add t2 rAcc t2, .store t2 t3, .bin .add t2 t2 rShift,
   .store t2 t3, .const t1 5]
@[expose] def proPatch6 : RIs :=
  [.bin .add t2 t2 t1, .store t2 t3, .const t1 5, .bin .add t2 t2 t1, .store t2 t3, .const t3 15, .bin .mul t3 t3 rMode, .bin .add t3 rAcc t3,
   .const t2 21, .bin .mul t2 t2 rMode, .bin .add t2 rAcc t2, .const t1 3, .bin .add t2 t2 t1, .store t2 t3, .const t1 4, .bin .add t2 t2 t1,
   .store t2 t3, .const t3 16, .bin .mul t3 t3 rMode, .bin .add t3 rAcc t3, .const t2 21, .bin .mul t2 t2 rMode, .bin .add t2 rAcc t2, .const t1 2]
@[expose] def proPatch7 : RIs :=
  [.bin .add t2 t2 t1, .store t2 t3, .bin .add t2 t2 rPos, .store t2 t3, .bin .add t2 t2 rShift, .store t2 t3, .const t3 17, .bin .mul t3 t3 rMode,
   .bin .add t3 rAcc t3, .const t2 21, .bin .mul t2 t2 rMode, .bin .add t2 rAcc t2, .const t1 8, .bin .add t2 t2 t1, .store t2 t3, .bin .add t2 t2 rShift,
   .store t2 t3, .bin .add t2 t2 rShift, .store t2 t3, .const t3 18, .bin .mul t3 t3 rMode, .bin .add t3 rAcc t3, .const t2 8, .bin .mul t2 t2 rMode]
@[expose] def proPatch8 : RIs :=
  [.bin .add t2 rAcc t2, .const t1 18, .bin .add t2 t2 t1, .store t2 t3, .const t1 384, .bin .add t2 t2 t1, .store t2 t3, .const t3 19,
   .bin .mul t3 t3 rMode, .bin .add t3 rAcc t3, .const t2 9, .bin .mul t2 t2 rMode, .bin .add t2 rAcc t2, .const t1 18, .bin .add t2 t2 t1, .store t2 t3,
   .const t1 136, .bin .add t2 t2 t1, .store t2 t3, .bin .add t2 t2 rMode, .store t2 t3, .const t3 20, .bin .mul t3 t3 rMode, .bin .add t3 rAcc t3]
@[expose] def proPatch9 : RIs :=
  [.const t2 14, .bin .mul t2 t2 rMode, .bin .add t2 rAcc t2, .const t1 18, .bin .add t2 t2 t1, .store t2 t3, .bin .add t2 t2 rMode, .store t2 t3,
   .bin .add t2 t2 rMode, .store t2 t3, .bin .add t2 t2 rMode, .store t2 t3, .const t2 10, .bin .add t2 rAcc t2, .const t3 128, .bin .add t3 rAcc t3,
   .store t2 t3, .bin .add t2 t2 rBuf, .const t3 256, .bin .add t3 rAcc t3, .store t2 t3, .bin .add t2 t2 rBuf, .const t3 384, .bin .add t3 rAcc t3]
@[expose] def proPatch10 : RIs :=
  [.store t2 t3, .const t1 112, .bin .add t2 t2 t1, .const t3 252, .store t2 t3, .bin .add t2 t2 rEnd, .const t3 114, .store t2 t3, .bin .add t2 t2 rBuf,
   .bin .add t3 t3 rShift, .store t2 t3, .bin .add t2 t2 rPtr, .const t3 512, .bin .add t3 rAcc t3, .store t2 t3, .const t1 93, .bin .add t2 t2 t1,
   .const t3 1, .bin .add t3 regHp t3, .store t2 t3, .const t1 9, .bin .add t2 t2 t1, .const t3 121, .store t2 t3]
@[expose] def proPatch11 : RIs :=
  [.bin .add t2 t2 rBuf, .const t3 105, .store t2 t3, .bin .add t2 t2 rPtr, .const t3 6, .bin .mul t3 t3 rMode, .bin .add t3 rAcc t3, .store t2 t3,
   .bin .add t2 t2 rBuf, .const t3 263, .store t2 t3, .bin .add t2 t2 rEnd, .const t3 106, .store t2 t3, .bin .add t2 t2 rPtr, .const t3 233,
   .store t2 t3, .const t1 77, .bin .add t2 t2 t1, .const t3 10, .bin .add t3 regHp t3, .store t2 t3, .bin .add t2 t2 rMode, .const t3 80]
@[expose] def proPatch12 : RIs :=
  [.bin .add t3 regHp t3, .store t2 t3, .const t1 9, .bin .add t2 t2 t1, .const t3 117, .store t2 t3, .bin .add t2 t2 rBuf, .bin .add t3 t3 rShift,
   .store t2 t3, .const t1 111, .bin .add t2 t2 t1, .const t3 6, .bin .add t3 regHp t3, .store t2 t3, .const t1 9, .bin .add t2 t2 t1, .const t3 127,
   .store t2 t3, .bin .add t2 t2 rBuf, .bin .add t3 t3 rShift, .store t2 t3, .const t1 111, .bin .add t2 t2 t1, .const t3 16]
@[expose] def proPatch13 : RIs :=
  [.bin .add t3 regHp t3, .store t2 t3, .const t1 11, .bin .add t2 t2 t1, .const t3 12, .bin .mul t3 t3 rMode, .bin .add t3 rAcc t3, .store t2 t3,
   .bin .add t2 t2 rBuf, .const t3 13, .bin .mul t3 t3 rMode, .bin .add t3 rAcc t3, .store t2 t3, .const t1 108, .bin .add t2 t2 t1, .const t3 4,
   .store t2 t3, .const t1 5, .bin .mul t1 t1 rMode, .bin .add t2 t2 t1, .const t1 10, .bin .add t2 t2 t1, .const t3 212, .store t2 t3]
@[expose] def proPatch14 : RIs :=
  [.bin .add t2 t2 rPtr, .const t3 352, .store t2 t3, .bin .add t2 t2 rBuf, .bin .add t3 t3 rPos, .store t2 t3, .const t1 100, .bin .add t2 t2 t1,
   .const t3 20, .store t2 t3, .bin .add t2 t2 rPtr, .const t3 218, .store t2 t3, .bin .add t2 t2 rPtr, .const t3 358, .store t2 t3, .bin .add t2 t2 rBuf,
   .bin .add t3 t3 rPos, .store t2 t3, .const t1 100, .bin .add t2 t2 t1, .const t3 26, .store t2 t3, .const t1 428]
@[expose] def proPatch15 : RIs :=
  [.bin .add t2 t2 t1, .const t3 343, .store t2 t3, .const t1 94, .bin .add t2 t2 t1, .const t3 206, .store t2 t3, .bin .add t2 t2 rPtr, .const t3 97,
   .store t2 t3, .bin .add t2 t2 rBuf, .bin .add t3 t3 rShift, .store t2 t3, .const t1 100, .bin .add t2 t2 t1, .const t3 1, .store t2 t3,
   .bin .add t2 t2 rPtr, .const t3 210, .store t2 t3, .bin .add t2 t2 rBuf, .bin .add t3 t3 rShift, .store t2 t3, .bin .add t2 t2 rPtr]
@[expose] def proPatch16 : RIs :=
  [.const t3 102, .store t2 t3, .bin .add t2 t2 rEnd, .bin .add t3 t3 rPos, .store t2 t3, .const t1 94, .bin .add t2 t2 t1, .const t3 2, .store t2 t3,
   .const t1 12, .bin .add t2 t2 t1, .const t3 335, .store t2 t3, .bin .add t2 t2 rBuf, .bin .add t3 t3 rPos, .store t2 t3, .const t1 108,
   .bin .add t2 t2 t1, .const t3 3, .store t2 t3]
@[expose] def proSetup (w dst o : Nat) : RIs := (proHdr w dst) ++ (proZLoop (o + 23)) ++ proMeta ++ proMaskSetupA ++ proMaskSetupB ++ proMaskInit ++ (proOuter21 (o + 129)) ++ (proRow3 (o + 190))
@[expose] def proPatchAll : RIs := proPatch1 ++ proPatch2 ++ proPatch3 ++ proPatch4 ++ proPatch5 ++ proPatch6 ++ proPatch7 ++ proPatch8
@[expose] def proPatchRest : RIs := proPatch9 ++ proPatch10 ++ proPatch11 ++ proPatch12 ++ proPatch13 ++ proPatch14 ++ proPatch15 ++ proPatch16

/-- Full `21 × 128` table & scratch initialization prologue (606 instrs). -/
@[expose] def spqrPrologue (w dst o : Nat) : RIs := (proSetup w dst o) ++ proPatchAll ++ proPatchRest ++ (proFin w)
@[expose] def postChk : RIs :=
  [.const t2 112, .bin .add t2 regHp t2, .load t1 t2, .bin .or t1 t1 rShift, .bin .or t1 t1 rMode, .const t2 254, .bin .sub t2 t2 rAcc, .bin .or t1 t1 t2,
   .const t2 104, .bin .add t2 regHp t2, .bin .xor t2 rEnd t2, .bin .or t1 t1 t2, .const t2 114, .bin .add t2 regHp t2, .load t2 t2, .bin .xor t2 rPos t2,
   .bin .or t1 t1 t2, .const t3 0]
@[expose] def postErr : RIs :=
  [.const t2 115, .bin .add t2 regHp t2, .load t2 t2, .copy rMode regHp, .copy regHp regFp, .copy regFp t2, .const rAcc 0]
@[expose] def postNorm95Pre : RIs := [.const t2 95, .bin .add t2 regHp t2, .load rShift t2]
@[expose] def postNorm95Clr : RIs :=
  [.store t2 t3, .const rShift 2, .bin .add t2 t2 rShift, .store t2 t3, .const rShift 1, .bin .add t2 t2 rShift, .store t2 t3]
@[expose] def postNormSet1 : RIs := [.const rShift 1, .store t2 rShift]
@[expose] def postNorm95Ite (o : Nat) : RIs := iteCode (.eq rShift t1) (postNorm95Clr) (postNormSet1) o
@[expose] def postNorm95 (o : Nat) : RIs := postNorm95Pre ++ (postNorm95Ite (o + 3))
@[expose] def postNorm99Pre : RIs := [.const t2 99, .bin .add t2 regHp t2, .load rShift t2]
@[expose] def postNorm99Clr : RIs := [.store t2 t3, .const rShift 3, .bin .add t2 t2 rShift, .store t2 t3]
@[expose] def postNorm99Ite (o : Nat) : RIs := iteCode (.eq rShift t1) (postNorm99Clr) (postNormSet1) o
@[expose] def postNorm99 (o : Nat) : RIs := postNorm99Pre ++ (postNorm99Ite (o + 3))
@[expose] def postProtect : RIs :=
  [.const t2 144, .bin .add t2 regHp t2, .store t2 t1, .const rShift 2, .bin .add t2 t2 rShift, .store t2 t1, .const rShift 1, .bin .add t2 t2 rShift,
   .store t2 t1, .bin .add t2 t2 rShift, .store t2 t1, .const rShift 3, .bin .add t2 t2 rShift, .store t2 t1]
@[expose] def postLoop82Init : RIs := [.const rPtr 82, .bin .add rPtr regHp rPtr, .const rRem 22, .const rBuf 49]
@[expose] def postLoop82Pre : RIs := [.bin .add t2 rPtr rBuf, .load rShift t2]
@[expose] def postLoop82Clr : RIs := [.store rPtr t3]
@[expose] def postLoop82Ite (o : Nat) : RIs := iteCode (.eq rShift t1) (postLoop82Clr) ([]) o
@[expose] def postLoop82Adv : RIs := [.const rShift 1, .bin .add rPtr rPtr rShift, .bin .sub rRem rRem rShift]
@[expose] def postLoop82Body (o : Nat) : RIs := postLoop82Pre ++ (postLoop82Ite (o + 2)) ++ postLoop82Adv
@[expose] def postLoop82Lp (o : Nat) : RIs := loopCode (.eq rRem t3) (postLoop82Body (o + 1)) o
@[expose] def postLoop82 (o : Nat) : RIs := postLoop82Init ++ (postLoop82Lp (o + 4))
@[expose] def postGenGt1 (o : Nat) : RIs := (postNorm95 o) ++ (postNorm99 (o + 14)) ++ postProtect ++ (postLoop82 (o + 39))
@[expose] def postOkPre : RIs := [.load t1 regHp, .const t3 0, .const t2 1]
@[expose] def postOkGenIte (o : Nat) : RIs := iteCode (.lt t2 t1) ([]) (postGenGt1 (o + 2)) o
@[expose] def postFinOk : RIs :=
  [.const t2 117, .bin .add t2 regHp t2, .load t1 t2, .store regHp t1, .const t2 115, .bin .add t2 regHp t2, .load t2 t2, .copy rMode regHp,
   .copy regHp regFp, .copy regFp t2, .const rAcc 1]
@[expose] def postOkBody (o : Nat) : RIs := postOkPre ++ (postOkGenIte (o + 3)) ++ postFinOk
@[expose] def postTopIte (o : Nat) : RIs := iteCode (.eq t1 t3) (postErr) (postOkBody (o + 9)) o

/-- Post-loop validity check, V1 generation normalization, and epilogue (96 instrs). -/
@[expose] def spqrPostCheck (o : Nat) : RIs := postChk ++ (postTopIte (o + 18))

/-- Complete macro-free SPQR state wire parser block (1,573 instrs, 0 wide bits). -/
@[expose] def spqrParseBlock (w dst o : Nat) : RIs := (spqrPrologue w dst o) ++ (spqrLoop (o + 606)) ++ (spqrPostCheck (o + 1477))

@[simp] theorem spqrFailCode_length : (spqrFailCode).length = 14 := rfl
@[simp] theorem spqrContOkCode_length : (spqrContOkCode).length = 10 := rfl
@[simp] theorem spqrContArm_length (o : Nat) : (spqrContArm o).length = 27 := rfl
@[simp] theorem spqrMergeOkCode_length : (spqrMergeOkCode).length = 7 := rfl
@[simp] theorem spqrMerge63Disp_length (o : Nat) : (spqrMerge63Disp o).length = 24 := rfl
@[simp] theorem spqrMergeShiftBlock_length (o : Nat) : (spqrMergeShiftBlock o).length = 34 := rfl
@[simp] theorem popOneCode_length : (popOneCode).length = 4 := rfl
@[simp] theorem popLvl3Inner_length (o : Nat) : (popLvl3Inner o).length = 6 := rfl
@[simp] theorem popLvl3_length (o : Nat) : (popLvl3 o).length = 12 := rfl
@[simp] theorem popLvl2Inner_length (o : Nat) : (popLvl2Inner o).length = 14 := rfl
@[simp] theorem popLvl2_length (o : Nat) : (popLvl2 o).length = 20 := rfl
@[simp] theorem popLvl1Inner_length (o : Nat) : (popLvl1Inner o).length = 22 := rfl
@[simp] theorem popLvl1_length (o : Nat) : (popLvl1 o).length = 28 := rfl
@[simp] theorem spqrPopActive_length (o : Nat) : (spqrPopActive o).length = 49 := rfl
@[simp] theorem spqrPopSlow_length (o : Nat) : (spqrPopSlow o).length = 53 := rfl
@[simp] theorem unkLookupCode_length : (unkLookupCode).length = 7 := rfl
@[simp] theorem contFirstCode_length : (contFirstCode).length = 6 := rfl
@[simp] theorem fuseRead2Inner_length (o : Nat) : (fuseRead2Inner o).length = 35 := rfl
@[simp] theorem c0_t2_length : (c0_t2).length = 1 := rfl
@[simp] theorem fusePosChk_length (o : Nat) : (fusePosChk o).length = 38 := rfl
@[simp] theorem skipFixedOk_length : (skipFixedOk).length = 17 := rfl
@[simp] theorem keyStartGroup0_length : (keyStartGroup0).length = 9 := rfl
@[simp] theorem c8_t2_length : (c8_t2).length = 1 := rfl
@[simp] theorem c4_t2_length : (c4_t2).length = 1 := rfl
@[simp] theorem skipFixedArm_length (o : Nat) : (skipFixedArm o).length = 39 := rfl
@[simp] theorem keyTailOtherIte_length (o : Nat) : (keyTailOtherIte o).length = 55 := rfl
@[simp] theorem keyTailSchema_length (o : Nat) : (keyTailSchema o).length = 67 := rfl
@[simp] theorem c0_rMode_length : (c0_rMode).length = 1 := rfl
@[simp] theorem keyGe128Check_length (o : Nat) : (keyGe128Check o).length = 12 := rfl
@[simp] theorem keyGe126Schema_length (o : Nat) : (keyGe126Schema o).length = 16 := rfl
@[simp] theorem tblHitCode_length : (tblHitCode).length = 2 := rfl
@[simp] theorem schemaDispBody_length (o : Nat) : (schemaDispBody o).length = 129 := by simp [schemaDispBody, c126_t2, schemaLookupIte, c96_t2, schemaPostIte, keyTailSchema, keyTailIte, c1_t3]
@[simp] theorem endGrpSubCode_length : (endGrpSubCode).length = 3 := rfl
@[simp] theorem endGrpTopCode_length : (endGrpTopCode).length = 4 := rfl
@[simp] theorem endGroupMatch_length (o : Nat) : (endGroupMatch o).length = 10 := rfl
@[simp] theorem groupStartCode_length : (groupStartCode).length = 6 := rfl
@[simp] theorem groupOtherTailIte_length (o : Nat) : (groupOtherTailIte o).length = 55 := rfl
@[simp] theorem groupOtherWt_length (o : Nat) : (groupOtherWt o).length = 103 := by simp [groupOtherWt, groupOtherPostIte, c96_t2]
@[simp] theorem groupNonEndOk_length (o : Nat) : (groupNonEndOk o).length = 114 := by simp [groupNonEndOk, wt3Pre, groupNonEndIte]
@[simp] theorem grpDepthCheck_length (o : Nat) : (grpDepthCheck o).length = 134 := by simp [grpDepthCheck, grpDepthPre, grpDepthIte]
@[simp] theorem grpHi32Check_length (o : Nat) : (grpHi32Check o).length = 152 := by simp [grpHi32Check, shr32_t2, grpHi32Ite]
@[simp] theorem groupNotEnd_length (o : Nat) : (groupNotEnd o).length = 169 := by simp [groupNotEnd, c7_t2, grpMinKeyIte]
@[simp] theorem groupDispBody_length (o : Nat) : (groupDispBody o).length = 183 := by simp [groupDispBody, grpLoadTop, groupDispIte]
@[simp] theorem keyDisp_length (o : Nat) : (keyDisp o).length = 315 := by simp [keyDisp, c253_t2, keyDispIte]
@[simp] theorem c1_t1_length : (c1_t1).length = 1 := rfl
@[simp] theorem valBoolCode_length (o : Nat) : (valBoolCode o).length = 11 := rfl
@[simp] theorem valU64_12_length : (valU64_12).length = 4 := rfl
@[simp] theorem valU64_15_length : (valU64_15).length = 4 := rfl
@[simp] theorem valU64_83_length : (valU64_83).length = 8 := rfl
@[simp] theorem valU64Hi_length (o : Nat) : (valU64Hi o).length = 15 := rfl
@[simp] theorem valU64Disp_length (o : Nat) : (valU64Disp o).length = 22 := rfl
@[simp] theorem val103orU64_length (o : Nat) : (val103orU64 o).length = 26 := rfl
@[simp] theorem val103to107_length (o : Nat) : (val103to107 o).length = 40 := rfl
@[simp] theorem valU32StampTail_length : (valU32StampTail).length = 5 := rfl
@[simp] theorem valU32Direct_length (o : Nat) : (valU32Direct o).length = 13 := rfl
@[simp] theorem valU32LinkCode_length : (valU32LinkCode).length = 8 := rfl
@[simp] theorem valU32Code_length (o : Nat) : (valU32Code o).length = 29 := rfl
@[simp] theorem enterSub7Push_length : (enterSub7Push).length = 10 := rfl
@[simp] theorem enterSub7FlipCode_length : (enterSub7FlipCode).length = 6 := rfl
@[simp] theorem enterSub7Ok_length (o : Nat) : (enterSub7Ok o).length = 26 := rfl
@[simp] theorem enterSub7Disp_length (o : Nat) : (enterSub7Disp o).length = 43 := rfl
@[simp] theorem val103to218_length (o : Nat) : (val103to218 o).length = 72 := rfl
@[simp] theorem val103to231_length (o : Nat) : (val103to231 o).length = 118 := rfl
@[simp] theorem skipBytesAdvSync_length : (skipBytesAdvSync).length = 15 := rfl
@[simp] theorem skipBytesTail_length (o : Nat) : (skipBytesTail o).length = 17 := rfl
@[simp] theorem mode8OkBlock_length (o : Nat) : (mode8OkBlock o).length = 28 := rfl
@[simp] theorem mode8Disp_length (o : Nat) : (mode8Disp o).length = 45 := rfl
@[simp] theorem valLt232_length (o : Nat) : (valLt232 o).length = 166 := by simp [valLt232, c103_t2, valLt232Ite]
@[simp] theorem enterSub10Push_length : (enterSub10Push).length = 14 := rfl
@[simp] theorem enterSub10Ok_length (o : Nat) : (enterSub10Ok o).length = 25 := rfl
@[simp] theorem enterSub5Push_length : (enterSub5Push).length = 8 := rfl
@[simp] theorem enterSub5Ok_length (o : Nat) : (enterSub5Ok o).length = 15 := rfl
@[simp] theorem valSliceStampTail_length : (valSliceStampTail).length = 8 := rfl
@[simp] theorem valSliceDirect_length (o : Nat) : (valSliceDirect o).length = 19 := rfl
@[simp] theorem valSliceLinkCode_length : (valSliceLinkCode).length = 11 := rfl
@[simp] theorem valSliceWrite_length (o : Nat) : (valSliceWrite o).length = 33 := rfl
@[simp] theorem valGe250Ok_length (o : Nat) : (valGe250Ok o).length = 54 := rfl
@[simp] theorem val233to361Ok_length (o : Nat) : (val233to361Ok o).length = 72 := rfl
@[simp] theorem valGe232Ok_length (o : Nat) : (valGe232Ok o).length = 99 := rfl
@[simp] theorem valGe232_length (o : Nat) : (valGe232 o).length = 116 := rfl
@[simp] theorem valLt400_length (o : Nat) : (valLt400 o).length = 285 := by simp [valLt400, c232_t2, valLt400Ite]
@[simp] theorem enterRowPushCode_length : (enterRowPushCode).length = 7 := rfl
@[simp] theorem enterKind1Init_length : (enterKind1Init).length = 7 := rfl
@[simp] theorem enterKind1_length (o : Nat) : (enterKind1 o).length = 14 := rfl
@[simp] theorem enterKind2Init_length : (enterKind2Init).length = 5 := rfl
@[simp] theorem enterKind2_length (o : Nat) : (enterKind2 o).length = 12 := rfl
@[simp] theorem enterKind3_length : (enterKind3).length = 9 := rfl
@[simp] theorem enterKind8Ge_length : (enterKind8Ge).length = 6 := rfl
@[simp] theorem enterKind8Lt_length : (enterKind8Lt).length = 10 := rfl
@[simp] theorem enterKind8_length (o : Nat) : (enterKind8 o).length = 22 := rfl
@[simp] theorem enterOneFlag_length : (enterOneFlag).length = 6 := rfl
@[simp] theorem enterKindDir_length : (enterKindDir).length = 7 := rfl
@[simp] theorem enterKindGe8_length (o : Nat) : (enterKindGe8 o).length = 16 := rfl
@[simp] theorem enterKind1or2_length (o : Nat) : (enterKind1or2 o).length = 29 := rfl
@[simp] theorem enterKindLt7_length (o : Nat) : (enterKindLt7 o).length = 54 := rfl
@[simp] theorem enterKindNot3_length (o : Nat) : (enterKindNot3 o).length = 73 := rfl
@[simp] theorem enterRowOk_length (o : Nat) : (enterRowOk o).length = 97 := rfl
@[simp] theorem enterRowSub_length (o : Nat) : (enterRowSub o).length = 114 := rfl
@[simp] theorem valDisp_length (o : Nat) : (valDisp o).length = 402 := by simp [valDisp, c399_t2, valDispIte]
@[simp] theorem spqrTermArm_length (o : Nat) : (spqrTermArm o).length = 758 := by simp [spqrTermArm, c0_t3, termMergeIte, termKeyIte, termValIte]
@[simp] theorem spqrBody_length (o : Nat) : (spqrBody o).length = 869 := by simp [spqrBody, c128_t2, spqrByteIte, spqrPopTail, spqrPopSlow, spqrPopSlowPre, spqrPopSlowIte]
@[simp] theorem spqrLoop_length (o : Nat) : (spqrLoop o).length = 871 := by simp [spqrLoop]
@[simp] theorem proHdr_length (w dst : Nat) : (proHdr w dst).length = 23 := rfl
@[simp] theorem proZ8_length : (proZ8).length = 16 := rfl
@[simp] theorem proZ9_length : (proZ9).length = 17 := rfl
@[simp] theorem proZLoop_length (o : Nat) : (proZLoop o).length = 19 := rfl
@[simp] theorem proWriteUnk_length : (proWriteUnk).length = 16 := rfl
@[simp] theorem proInnerBody_length (o : Nat) : (proInnerBody o).length = 37 := rfl
@[simp] theorem proOuterBody_length (o : Nat) : (proOuterBody o).length = 59 := rfl
@[simp] theorem proOuter21_length (o : Nat) : (proOuter21 o).length = 61 := rfl
@[simp] theorem proRow3Body_length : (proRow3Body).length = 4 := rfl
@[simp] theorem proRow3_length (o : Nat) : (proRow3 o).length = 11 := rfl
@[simp] theorem proFin_length (w : Nat) : (proFin w).length = 25 := rfl
@[simp] theorem proSetup_length (w dst o : Nat) : (proSetup w dst o).length = 201 := by simp [proSetup, proMeta, proMaskSetupA, proMaskSetupB, proMaskInit]
@[simp] theorem proPatchAll_length : (proPatchAll).length = 192 := by simp only [proPatchAll, List.length_append]; rfl
@[simp] theorem proPatchRest_length : (proPatchRest).length = 188 := by simp only [proPatchRest, List.length_append]; rfl
@[simp] theorem spqrPrologue_length (w dst o : Nat) : (spqrPrologue w dst o).length = 606 := by simp [spqrPrologue]
@[simp] theorem postErr_length : (postErr).length = 7 := rfl
@[simp] theorem postNorm95Clr_length : (postNorm95Clr).length = 7 := rfl
@[simp] theorem postNormSet1_length : (postNormSet1).length = 2 := rfl
@[simp] theorem postNorm99Clr_length : (postNorm99Clr).length = 4 := rfl
@[simp] theorem postLoop82Clr_length : (postLoop82Clr).length = 1 := rfl
@[simp] theorem postLoop82Body_length (o : Nat) : (postLoop82Body o).length = 8 := rfl
@[simp] theorem postGenGt1_length (o : Nat) : (postGenGt1 o).length = 53 := rfl
@[simp] theorem postOkBody_length (o : Nat) : (postOkBody o).length = 69 := rfl
@[simp] theorem spqrPostCheck_length (o : Nat) : (spqrPostCheck o).length = 96 := rfl
@[simp] theorem spqrParseBlock_length (w dst o : Nat) : (spqrParseBlock w dst o).length = 1573 := by simp [spqrParseBlock]

section SmallProofs

private theorem sp_spqrPrologue {N w dst o : Nat} (hN : 912 ≤ N) (hwN : w ≤ N) (hd : dst ≤ N)
    (ho : o + 606 ≤ N) : SmallP N (spqrPrologue w dst o) := by smallP_auto

private theorem sp_keyDisp {N o : Nat} (hN : 912 ≤ N) (ho : o + 315 ≤ N) :
    SmallP N (keyDisp o) := by smallP_auto

private theorem sp_valDisp {N o : Nat} (hN : 912 ≤ N) (ho : o + 402 ≤ N) :
    SmallP N (valDisp o) := by smallP_auto

private theorem sp_spqrPostCheck {N o : Nat} (hN : 912 ≤ N) (ho : o + 96 ≤ N) :
    SmallP N (spqrPostCheck o) := by smallP_auto

private theorem sp_spqrLoop {N o : Nat} (hN : 912 ≤ N) (ho : o + 871 ≤ N) :
    SmallP N (spqrLoop o) := by
  refine smallP_loopCode _ _ _ ?_ (by simp; pm_omega)
  refine smallP_append.mpr ⟨smallP_append.mpr ⟨smallP_append.mpr ⟨by smallP_auto, by smallP_auto⟩, ?_⟩, by smallP_auto⟩
  refine smallP_iteCode _ _ _ _ (by smallP_auto) ?_ (by simp; pm_omega)
  exact smallP_append.mpr ⟨smallP_append.mpr ⟨smallP_append.mpr ⟨by smallP_auto, by smallP_auto⟩,
    smallP_iteCode _ _ _ _ trivial (sp_keyDisp hN (by pm_omega)) (by simp; pm_omega)⟩,
    smallP_iteCode _ _ _ _ trivial (sp_valDisp hN (by pm_omega)) (by simp; pm_omega)⟩

theorem sp_spqrParseBlock {N w dst o : Nat} (hwN : w ≤ N) (hd : dst ≤ N)
    (ho : o + 1573 ≤ N) : SmallP N (spqrParseBlock w dst o) :=
  smallP_append.mpr ⟨smallP_append.mpr
    ⟨sp_spqrPrologue (by pm_omega) hwN hd (by pm_omega), sp_spqrLoop (by pm_omega) (by pm_omega)⟩,
    sp_spqrPostCheck (by pm_omega) (by pm_omega)⟩

end SmallProofs

end RamCode

/-! ## 4. Shared Word-RAM state, `21 × 128` `KeyTableAt`, and unified `csym` / `ite` helpers -/

section RamInv

@[expose] def rowOf (ctx vt : Nat) : Nat :=
  if ctx ≤ 6 then ctx
  else if ctx = 7 then
    let e := v1EncTag vt; let d := v1DecTag vt
    if e = 0 ∧ d = 0 then 7 else if e = 2 ∧ d = 0 then 8
    else if e = 0 ∧ d = 2 then 9 else if e = 0 ∧ d = 3 then 10 else 11
  else if ctx = 8 ∨ ctx = 9 then ctx + 4
  else if ctx = 10 then
    let mb := v1MaxBytesTag vt
    if mb ≤ 2 then 14 else if mb = 3 then 15 else if mb = 4 then 16 else 17
  else ctx + 7

theorem rowOf_le_twenty {ctx vt : Nat} (hc : ctx ≤ 13) : rowOf ctx vt ≤ 20 := by
  unfold rowOf; dsimp only; split_ifs <;> pm_omega

theorem rowOf_lt_seven {ctx vt1 vt2 : Nat} (hc : ctx ≤ 6) : rowOf ctx vt1 = rowOf ctx vt2 := by
  simp [rowOf, hc]

@[expose] def encMTMode3 (auxBase tgt vt : Nat) : Nat :=
  if tgt ≤ 6 then
    if tgt = 1 then auxBase + 128 * 1 else if tgt = 2 then auxBase + 128 * 2
    else if tgt = 3 then auxBase + 128 * 3 else if tgt = 4 then auxBase + 128 * 4
    else if tgt = 5 then 233 else auxBase + 128 * 6
  else
    if tgt = 7 then 220 + vt else if tgt = 8 then auxBase + 128 * 12
    else if tgt = 9 then auxBase + 128 * 13 else if tgt = 10 then 232
    else if tgt = 11 then auxBase + 128 * 18 else if tgt = 12 then auxBase + 128 * 19
    else auxBase + 128 * 20

@[expose] def encMT (auxBase : Nat) (s : SpqrMState) : Nat :=
  if s.mode = 0 then 0 else if s.mode = 1 then 103 else if s.mode = 2 then 361
  else if s.mode = 3 then encMTMode3 auxBase s.target s.nextVarTag
  else if s.mode = 4 then
    if 20 ≤ s.target ∧ s.target < 80 then (if (s.target - 20) % 12 = 1 then 212 else 218)
    else 110 + s.target
  else if s.mode = 5 then if s.target = 12 then 105 else if s.target = 15 then 106 else 107
  else if s.mode = 6 then 104
  else if s.mode = 7 then
    if 20 ≤ s.target ∧ s.target < 80 then 350 + (s.target - 20) % 12 else 250 + s.target
  else if s.target = 0 then 97 else if s.target = 1 then 98 else 102

theorem encMT_pos_of_ne_zero {auxBase : Nat} {s : SpqrMState} (h0 : s.mode ≠ 0) : 0 < encMT auxBase s := by
  have hm3 : 0 < encMTMode3 auxBase s.target s.nextVarTag := by unfold encMTMode3; split_ifs <;> pm_omega
  unfold encMT; split_ifs <;> pm_omega

theorem encMT_eq_zero_iff {auxBase : Nat} {s : SpqrMState} (_hm : s.mode ≤ 8) :
    encMT auxBase s = 0 ↔ s.mode = 0 := by
  by_cases h0 : s.mode = 0; simp [encMT, h0]; have := encMT_pos_of_ne_zero (auxBase := auxBase) h0; pm_omega

theorem encMT_le_bound {topEnd auxBase : Nat} {s : SpqrMState} (hinv : SpqrMInv topEnd s) :
    encMT auxBase s ≤ auxBase + 2600 := by
  have hm3 : encMTMode3 auxBase s.target s.nextVarTag ≤ auxBase + 2600 := by
    have := hinv.var_tag.2; unfold encMTMode3; split_ifs <;> pm_omega
  have ht := hinv.mt_ok; have := hinv.link_cnt.1
  have : s.mode = 4 → s.target ≤ 101 := fun h => by have := (ht.2.2.2.1 h).1; pm_omega
  have : s.mode = 7 → s.target ≤ 93 := fun h => by have := (ht.2.2.2.2.2.2.1 h).1; pm_omega
  unfold encMT; split_ifs <;> first | exact hm3 | pm_omega

@[expose] def encCtx (auxBase : Nat) (s : SpqrMState) : Nat :=
  if s.grpDepth = 0 then auxBase + 128 * rowOf s.ctx (s.slots 81) else 152 + s.grpDepth

@[expose] def unkWtEntry (wt : Nat) : Nat :=
  if wt = 0 then 103 else if wt = 1 then 3 else if wt = 2 then 361
  else if wt = 3 then 1 else if wt = 5 then 2 else 0

@[expose] def keyTableCell (auxBase r key : Nat) : Nat :=
  if key < 8 then 0
  else
    let tag := key >>> 3; let wt := key &&& 7; let unk := unkWtEntry wt
    let reqVar (v : Nat) := if wt = 0 then v else 0
    let reqLen (v : Nat) := if wt = 2 then v else 0
    if r = 0 then if tag = 1 then reqLen (auxBase + 128 * 1) else if tag = 2 then reqLen (auxBase + 128 * 2) else if tag = 3 then reqLen (auxBase + 128 * 3) else unk
    else if r = 1 then if tag = 1 then reqLen 252 else if tag = 2 then reqVar 114 else if tag = 3 then reqVar 115 else if tag = 4 then reqLen (auxBase + 128 * 4) else unk
    else if r = 2 then if tag = 1 then reqVar 121 else if tag = 2 then reqVar 105 else if tag = 3 then reqLen (auxBase + 128 * 6) else if tag = 4 then reqLen 263 else if tag = 5 then reqVar 106 else if tag = 6 then reqLen 233 else unk
    else if r = 3 then if tag ≤ 11 then reqLen (220 + tag) else unk
    else if r = 4 then if tag = 1 then reqVar 117 else if tag = 2 then reqVar 118 else unk
    else if r = 5 then if tag = 1 then reqVar 127 else if tag = 2 then reqVar 128 else unk
    else if r = 6 then if tag = 1 then reqLen (auxBase + 128 * 12) else if tag = 2 then reqLen (auxBase + 128 * 13) else unk
    else if r = 7 then if tag = 1 then reqLen 232 else unk
    else if r = 8 then if tag = 1 then reqLen 232 else if tag = 2 then reqLen (auxBase + 128 * 18) else unk
    else if r = 9 then if tag = 1 then reqLen 232 else if tag = 2 then reqLen (auxBase + 128 * 19) else unk
    else if r = 10 then if tag = 1 then reqLen 232 else if tag = 3 then reqLen (auxBase + 128 * 19) else unk
    else if r = 11 then if tag = 1 then reqLen 232 else if tag = 2 then reqLen (auxBase + 128 * 18) else if tag = 3 then reqLen (auxBase + 128 * 19) else unk
    else if r = 12 then if tag = 1 then reqVar 212 else if tag = 2 then reqLen 352 else if tag = 3 then reqLen 354 else unk
    else if r = 13 then if tag = 1 then reqVar 218 else if tag = 2 then reqLen 358 else if tag = 3 then reqLen 360 else unk
    else if r = 14 then if tag = 1 then reqVar 107 else if tag = 2 then reqLen (auxBase + 128 * 20) else unk
    else if r = 15 then if tag = 1 then reqVar 107 else if tag = 2 then reqLen (auxBase + 128 * 20) else if tag = 3 then reqLen 339 else unk
    else if r = 16 then if tag = 1 then reqVar 107 else if tag = 2 then reqLen (auxBase + 128 * 20) else if tag = 3 then reqLen 339 else if tag = 4 then reqLen 341 else unk
    else if r = 17 then if tag = 1 then reqVar 107 else if tag = 2 then reqLen (auxBase + 128 * 20) else if tag = 3 then reqLen 339 else if tag = 4 then reqLen 341 else if tag = 5 then reqLen 343 else unk
    else if r = 18 then if tag = 1 then reqVar 206 else if tag = 2 then reqLen 97 else if tag = 3 then reqLen 98 else unk
    else if r = 19 then if tag = 1 then reqVar 210 else if tag = 2 then reqVar 211 else if tag = 3 then reqLen 102 else if tag = 4 then reqVar 104 else unk
    else if tag = 1 then reqLen 335 else if tag = 2 then reqLen 337 else unk

@[expose] def rowMeta126 (r : Nat) : Nat :=
  if r = 18 then 1 else if r = 19 then 2 else if r = 20 then 3 else if r = 6 then 4
  else if 1 ≤ r ∧ r ≤ 5 then 8 else if r = 12 then 20 else if r = 13 then 26 else 0

@[expose] def rowFlagSlot (r : Nat) : Nat :=
  if r = 1 then 1 else if r = 2 then 10 else if r = 3 then 80 else if r = 4 then 6 else 16

structure KeyTableAt (mem : Nat → Nat) (hp auxBase : Nat) : Prop where
  aux_cached : mem (hp + 118) = auxBase
  unk_cached : mem (hp + 254) = auxBase + 912
  uc_cached  : mem (hp + 255) = auxBase + 2688
  unk_cells  : ∀ wt, wt < 8 → mem (auxBase + 912 + wt) = unkWtEntry wt
  key_cells  : ∀ r key, r ≤ 20 → key < 126 → mem (auxBase + 128 * r + key) = keyTableCell auxBase r key
  meta_cells : ∀ r, r ≤ 20 → mem (auxBase + 128 * r + 126) = rowMeta126 r
  flag_cells : ∀ r, 1 ≤ r → r ≤ 5 → mem (auxBase + 128 * r + 127) = hp + rowFlagSlot r
  chk_ptrs   : ∀ vt, 1 ≤ vt → vt ≤ 11 → mem (hp + 118 + vt) = auxBase + 128 * rowOf 7 vt
  uc_ptrs    : ∀ vt, vt ≤ 11 → mem (auxBase + 2688 + vt) = auxBase + 128 * rowOf 10 vt

theorem KeyTableAt_of_agree {m1 m2 : Nat → Nat} {hp auxBase : Nat} (htbl : KeyTableAt m1 hp auxBase)
    (hag : ∀ a, (hp + 118 ≤ a ∧ a ≤ hp + 129) ∨ a = hp + 254 ∨ a = hp + 255 ∨ auxBase ≤ a → m2 a = m1 a) :
    KeyTableAt m2 hp auxBase where
  aux_cached := (hag _ (Or.inl ⟨le_rfl, by pm_omega⟩)).trans htbl.aux_cached
  unk_cached := (hag _ (Or.inr (Or.inl rfl))).trans htbl.unk_cached
  uc_cached  := (hag _ (Or.inr (Or.inr (Or.inl rfl)))).trans htbl.uc_cached
  unk_cells wt hwt := (hag _ (Or.inr (Or.inr (Or.inr (by pm_omega))))).trans (htbl.unk_cells wt hwt)
  key_cells r key hr hk := (hag _ (Or.inr (Or.inr (Or.inr (by pm_omega))))).trans (htbl.key_cells r key hr hk)
  meta_cells r hr := (hag _ (Or.inr (Or.inr (Or.inr (by pm_omega))))).trans (htbl.meta_cells r hr)
  flag_cells r h1 h5 := (hag _ (Or.inr (Or.inr (Or.inr (by pm_omega))))).trans (htbl.flag_cells r h1 h5)
  chk_ptrs vt h1 h11 := (hag _ (Or.inl ⟨by pm_omega, by pm_omega⟩)).trans (htbl.chk_ptrs vt h1 h11)
  uc_ptrs vt h11 := (hag _ (Or.inr (Or.inr (Or.inr (by pm_omega))))).trans (htbl.uc_ptrs vt h11)

@[expose] def MsgStkMem (mem : Nat → Nat) (hp auxBase vt : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (pCtx, pEnd) :: rest =>
    mem (hp + 104 + 2 * rest.length) = auxBase + 128 * rowOf pCtx vt ∧
    mem (hp + 104 + 2 * rest.length + 1) = pEnd ∧ MsgStkMem mem hp auxBase vt rest

theorem MsgStkMem_of_agree {m1 m2 : Nat → Nat} {hp auxBase vt : Nat} :
    ∀ {stk : List (Nat × Nat)}, MsgStkMem m1 hp auxBase vt stk →
      (∀ a, hp + 104 ≤ a → a < hp + 104 + 2 * stk.length → m2 a = m1 a) → MsgStkMem m2 hp auxBase vt stk
  | [], _, _ => trivial
  | (_, _) :: _, ⟨h1, h2, h3⟩, hag =>
    ⟨(hag _ (by pm_omega) (by simp)).trans h1, (hag _ (by pm_omega) (by simp; pm_omega)).trans h2,
     MsgStkMem_of_agree h3 (fun a ha1 ha2 => hag a ha1 (by simp; pm_omega))⟩

theorem MsgStkMem_upd {mem : Nat → Nat} {hp auxBase vt a v : Nat} {stk : List (Nat × Nat)}
    (hms : MsgStkMem mem hp auxBase vt stk) (ha : a < hp + 104 ∨ hp + 104 + 2 * stk.length ≤ a) :
    MsgStkMem (Function.update mem a v) hp auxBase vt stk :=
  MsgStkMem_of_agree hms fun _ h1 h2 => Function.update_of_ne (by pm_omega) _ _

theorem MsgStkMem_vt_irrel {mem : Nat → Nat} {hp auxBase vt1 vt2 : Nat} :
    ∀ {stk : List (Nat × Nat)}, MsgStkMem mem hp auxBase vt1 stk →
      (∀ pCtx pEnd, (pCtx, pEnd) ∈ stk → pCtx ≤ 6) → MsgStkMem mem hp auxBase vt2 stk
  | [], _, _ => trivial
  | (pCtx, pEnd) :: _, ⟨h1, h2, h3⟩, hctx =>
    ⟨rowOf_lt_seven (hctx pCtx pEnd (List.Mem.head _)) (vt2 := vt2) ▸ h1, h2,
     MsgStkMem_vt_irrel h3 (fun c e hm => hctx c e (List.Mem.tail _ hm))⟩

theorem SliceChain_mono_hi {mem : Nat → Nat} {lo hi1 hi2 : Nat} (hle : hi1 ≤ hi2) :
    ∀ {ptr : Nat} {xs : List SliceRef}, SliceChain mem lo hi1 ptr xs → SliceChain mem lo hi2 ptr xs
  | _, [], h => h
  | _, _ :: _, ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, by pm_omega, h3, h4, SliceChain_mono_hi hle h5⟩

theorem SliceChain_of_agree {m1 m2 : Nat → Nat} {lo hi : Nat} (hag : ∀ a, lo ≤ a → a < hi → m2 a = m1 a) :
    ∀ {ptr : Nat} {xs : List SliceRef}, SliceChain m1 lo hi ptr xs → SliceChain m2 lo hi ptr xs
  | _, [], h => h
  | ptr, _ :: _, ⟨h1, h2, h3, h4, h5⟩ =>
    ⟨h1, h2, (hag _ h1 (by pm_omega)).trans h3, (hag _ (by pm_omega) (by pm_omega)).trans h4,
     by rw [hag (ptr + 2) (by pm_omega) (by pm_omega)]; exact SliceChain_of_agree hag h5⟩

theorem SliceChain_upd_out {mem : Nat → Nat} {lo hi a v : Nat} (ha : a < lo ∨ hi ≤ a) :
    ∀ {ptr : Nat} {xs : List SliceRef}, SliceChain mem lo hi ptr xs → SliceChain (Function.update mem a v) lo hi ptr xs :=
  SliceChain_of_agree fun _ h1 h2 => Function.update_of_ne (by pm_omega) _ _

@[expose] def isV1ScalarSlot (k : Nat) : Prop :=
  (82 ≤ k ∧ k ≤ 94) ∨ k = 96 ∨ k = 100 ∨ k = 101 ∨ k = 103

structure SpqrV1MemRel (mem : Nat → Nat) (hp hpDyn : Nat) (s : SpqrMState) : Prop where
  gen_pos   : 1 ≤ mem hp ∧ mem hp ≤ 1 + s.pos
  slot80    : mem (hp + 80) = s.slots 80
  slot81    : mem (hp + 81) = s.slots 81
  stamps_le : ∀ k, 82 ≤ k → k ≤ 103 → mem (hp + 49 + k) ≤ mem hp
  scalars   : ∀ k, isV1ScalarSlot k →
                (mem (hp + 49 + k) = mem hp → mem (hp + k) = s.slots k) ∧
                (mem (hp + 49 + k) < mem hp → s.slots k = 0 ∧ (mem hp = 1 → mem (hp + k) = 0))
  enc_le    : mem (hp + 95) ≤ mem hp
  enc_on    : s.slots 95 = 1 → mem (hp + 95) = mem hp ∧
                SliceChain mem (hp + 256) hpDyn (mem (hp + 97)) s.encPtsRev ∧
                SliceChain mem (hp + 256) hpDyn (mem (hp + 98)) s.encPolysRev
  enc_off   : s.slots 95 = 0 → mem (hp + 95) < mem hp ∧
                (mem hp = 1 → mem (hp + 95) = 0 ∧ mem (hp + 97) = 0 ∧ mem (hp + 98) = 0)
  dec_le    : mem (hp + 99) ≤ mem hp
  dec_on    : s.slots 99 = 1 → mem (hp + 99) = mem hp ∧
                SliceChain mem (hp + 256) hpDyn (mem (hp + 102)) s.decPtsRev
  dec_off   : s.slots 99 = 0 → mem (hp + 99) < mem hp ∧
                (mem hp = 1 → mem (hp + 99) = 0 ∧ mem (hp + 102) = 0)

theorem SpqrV1MemRel_of_agree {m1 m2 : Nat → Nat} {hp hpDyn : Nat} {s1 s2 : SpqrMState}
    (hv1 : SpqrV1MemRel m1 hp hpDyn s1)
    (hag : ∀ a, a = hp ∨ (hp + 80 ≤ a ∧ a ≤ hp + 103) ∨
        (hp + 131 ≤ a ∧ a ≤ hp + 152) ∨ (hp + 256 ≤ a ∧ a < hpDyn) → m2 a = m1 a)
    (hpos : s1.pos ≤ s2.pos := by exact le_rfl)
    (hsl80 : s2.slots 80 = s1.slots 80 := by rfl) (hsl81 : s2.slots 81 = s1.slots 81 := by rfl)
    (hslSc : ∀ k, isV1ScalarSlot k → s2.slots k = s1.slots k := by intros; rfl)
    (hsl95 : s2.slots 95 = s1.slots 95 := by rfl) (hsl99 : s2.slots 99 = s1.slots 99 := by rfl)
    (hep : s2.encPtsRev = s1.encPtsRev := by rfl) (hepo : s2.encPolysRev = s1.encPolysRev := by rfl)
    (hdp : s2.decPtsRev = s1.decPtsRev := by rfl) : SpqrV1MemRel m2 hp hpDyn s2 := by
  have hhp := hag hp (Or.inl rfl)
  have hsc : ∀ a, hp + 80 ≤ a → a ≤ hp + 103 → m2 a = m1 a := fun a h1 h2 => hag a (Or.inr (Or.inl ⟨h1, h2⟩))
  have hst : ∀ a, hp + 131 ≤ a → a ≤ hp + 152 → m2 a = m1 a := fun a h1 h2 => hag a (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
  have hch : ∀ a, hp + 256 ≤ a → a < hpDyn → m2 a = m1 a := fun a h1 h2 => hag a (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))
  exact
    { gen_pos := by rw [hhp]; exact ⟨hv1.gen_pos.1, le_trans hv1.gen_pos.2 (by pm_omega)⟩
      slot80 := by rw [hsc _ (by pm_omega) (by pm_omega), hsl80]; exact hv1.slot80
      slot81 := by rw [hsc _ (by pm_omega) (by pm_omega), hsl81]; exact hv1.slot81
      stamps_le := fun k hk1 hk2 => by rw [hst _ (by pm_omega) (by pm_omega), hhp]; exact hv1.stamps_le k hk1 hk2
      scalars := fun k hk => by
        have : 82 ≤ k ∧ k ≤ 103 := by unfold isV1ScalarSlot at hk; pm_omega
        rw [hst _ (by pm_omega) (by pm_omega), hhp, hsc _ (by pm_omega) (by pm_omega), hslSc k hk]; exact hv1.scalars k hk
      enc_le := by rw [hsc _ (by pm_omega) (by pm_omega), hhp]; exact hv1.enc_le
      enc_on := fun h95 => by
        obtain ⟨he, hc1, hc2⟩ := hv1.enc_on (hsl95 ▸ h95)
        rw [hsc _ (by pm_omega) (by pm_omega), hhp, hsc _ (by pm_omega) (by pm_omega), hsc _ (by pm_omega) (by pm_omega), hep, hepo]
        exact ⟨he, SliceChain_of_agree hch hc1, SliceChain_of_agree hch hc2⟩
      enc_off := fun h95 => by rw [hsc _ (by pm_omega) (by pm_omega), hhp, hsc _ (by pm_omega) (by pm_omega), hsc _ (by pm_omega) (by pm_omega)]; exact hv1.enc_off (hsl95 ▸ h95)
      dec_le := by rw [hsc _ (by pm_omega) (by pm_omega), hhp]; exact hv1.dec_le
      dec_on := fun h99 => by
        obtain ⟨hd, hc3⟩ := hv1.dec_on (hsl99 ▸ h99)
        rw [hsc _ (by pm_omega) (by pm_omega), hhp, hsc _ (by pm_omega) (by pm_omega), hdp]; exact ⟨hd, SliceChain_of_agree hch hc3⟩
      dec_off := fun h99 => by rw [hsc _ (by pm_omega) (by pm_omega), hhp, hsc _ (by pm_omega) (by pm_omega)]; exact hv1.dec_off (hsl99 ▸ h99) }

structure SpqrCoreInv (w fp hp x topEnd q0 : Nat) (m0 : Nat → Nat) (s : SpqrMState)
    (queries : Nat) (regs : Fin numRegs → Nat) (mem : Nat → Nat) : Prop where
  queries_eq : queries = q0
  reg_hp     : regs regHp = hp
  hp_dyn_lo  : hp + 256 ≤ regs regFp
  hp_dyn_hi  : regs regFp ≤ hp + 256 + 3 * s.pos
  reg_w      : regs rW = w
  reg_mask   : regs rMask = 2 ^ w - 1
  reg_end    : regs rEnd = hp + 104 + 2 * s.msgDepth
  reg_pos    : regs rPos = s.pos
  reg_depth  : regs rDepth = s.curEnd
  reg_mode   : regs rMode = encMT (hp + 400 + 3 * topEnd) s
  reg_acc    : regs rAcc = encCtx (hp + 400 + 3 * topEnd) s
  reg_shift  : regs rShift = s.shift
  mem_low    : ∀ addr, addr < hp → mem addr = m0 addr
  vn_slots   : ∀ k, 1 ≤ k → k ≤ 8 → mem (hp + k) = s.slots k
  ch_slots   : ∀ k, 10 ≤ k → k ≤ 67 → mem (hp + k) = s.slots k
  acc_slot   : mem (hp + 9) = s.acc
  err_slot   : mem (hp + 112) = s.err
  saved_ctx  : s.grpDepth ≠ 0 → mem (hp + 113) = (hp + 400 + 3 * topEnd) + 128 * rowOf s.ctx (s.slots 81)
  top_slot   : mem (hp + 114) = topEnd
  fp_slot    : mem (hp + 115) = fp
  link_slot  : mem (hp + 116) = hp + 12 * s.curLinkIdx
  x1_slot    : mem (hp + 117) = x + 1
  msg_stk    : MsgStkMem mem hp (hp + 400 + 3 * topEnd) (s.slots 81) s.msgStk
  grp_stk    : ∀ j, 1 ≤ j → j ≤ s.grpDepth → mem (hp + 152 + j) = ((s.grpStk.getD (s.grpDepth - j) 0) <<< 3) ||| 4
  v1_rel     : SpqrV1MemRel mem hp (regs regFp) s
  tbl_rel    : KeyTableAt mem hp (hp + 400 + 3 * topEnd)

@[expose] def SpqrStateInv (w fp hp x topEnd q0 : Nat) (m0 : Nat → Nat) (s : SpqrMState)
    (c : RAMCfg numRegs) : Prop :=
  SpqrMInv topEnd s ∧ spqrFusedInv s ∧
  SpqrCoreInv w fp hp x topEnd q0 m0 s c.queries c.data.regs c.data.mem ∧
  (s.pos < topEnd → SmBufSync w x m0 s.pos c)

/-- Minimal loop-exit invariant established after `spqrFailCode` sets `err = 1`. -/
structure SpqrErrInv (w fp hp topEnd q0 : Nat) (m0 : Nat → Nat)
    (queries : Nat) (regs : Fin numRegs → Nat) (mem : Nat → Nat) : Prop where
  queries_eq : queries = q0
  reg_hp     : regs regHp = hp
  hp_dyn_lo  : hp + 256 ≤ regs regFp
  hp_dyn_hi  : regs regFp ≤ hp + 256 + 3 * topEnd
  reg_w      : regs rW = w
  reg_mask   : regs rMask = 2 ^ w - 1
  reg_end    : regs rEnd = hp + 104
  reg_pos    : regs rPos = topEnd
  reg_depth  : regs rDepth = topEnd
  reg_mode   : regs rMode = 0
  reg_shift  : regs rShift = 0
  mem_low    : ∀ addr, addr < hp → mem addr = m0 addr
  err_slot   : mem (hp + 112) = 1
  top_slot   : mem (hp + 114) = topEnd
  fp_slot    : mem (hp + 115) = fp

/-- Unified core invariant across both `s.err = 0` and `s.err = 1`. -/
@[expose] def SpqrCoreOrErr (w fp hp x topEnd q0 : Nat) (m0 : Nat → Nat) (s : SpqrMState)
    (queries : Nat) (regs : Fin numRegs → Nat) (mem : Nat → Nat) : Prop :=
  if s.err = 0 then SpqrCoreInv w fp hp x topEnd q0 m0 s queries regs mem
  else SpqrCoreInv w fp hp x topEnd q0 m0 { s with acc := mem (hp + 9) } queries regs mem

theorem spqrCoreOrErr_of_core {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {s : SpqrMState}
    {queries : Nat} {regs : Fin numRegs → Nat} {mem : Nat → Nat}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 s queries regs mem) :
    SpqrCoreOrErr w fp hp x topEnd q0 m0 s queries regs mem := by
  unfold SpqrCoreOrErr; split_ifs; exact hc; rw [hc.acc_slot]; exact hc

theorem spqrErrInv_of_err {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {s : SpqrMState}
    {queries : Nat} {regs : Fin numRegs → Nat} {mem : Nat → Nat}
    (hinv : SpqrMInv topEnd s) (herr : s.err ≠ 0)
    (hc : SpqrCoreOrErr w fp hp x topEnd q0 m0 s queries regs mem) :
    SpqrErrInv w fp hp topEnd q0 m0 queries regs mem := by
  have he1 : s.err = 1 := by have := hinv.err_le; pm_omega
  obtain ⟨hpos, hce, hmd, _, hmo, _, hsh⟩ := hinv.fail_state he1
  unfold SpqrCoreOrErr at hc; rw [ite_eq_right herr] at hc
  exact ⟨hc.queries_eq, hc.reg_hp, hc.hp_dyn_lo, by simpa [hpos] using hc.hp_dyn_hi, hc.reg_w,
    hc.reg_mask, by simpa [hmd] using hc.reg_end, by simpa [hpos] using hc.reg_pos,
    by simpa [hce] using hc.reg_depth, by simpa [encMT, hmo] using hc.reg_mode,
    by simpa [hsh] using hc.reg_shift, hc.mem_low, by simpa [he1] using hc.err_slot, hc.top_slot, hc.fp_slot⟩

/-! ### Unified `KeepReg`, `SpqrCoreInv` frame patchers, and `csym`/`ite` combinators -/

@[expose] def spqrCoreRegL : List (Fin numRegs) :=
  [regHp, regFp, rW, rMask, rEnd, rPos, rDepth, rMode, rAcc, rShift]
@[expose] def spqrNoModeRegL : List (Fin numRegs) :=
  [regHp, regFp, rW, rMask, rEnd, rPos, rDepth, rAcc, rShift]
@[expose] def spqrNoShiftRegL : List (Fin numRegs) :=
  [regHp, regFp, rW, rMask, rEnd, rPos, rDepth, rMode, rAcc]
@[expose] def spqrBufRegL : List (Fin numRegs) := [rPtr, rBuf, rRem]
@[expose] def spqrLt13RegL : List (Fin numRegs) :=
  [regHp, regFp, rW, rMask, rPtr, rBuf, rRem, rEnd, rPos, rDepth, rMode, rAcc, rShift]
@[expose] def spqrNeModeRegL : List (Fin numRegs) :=
  [regHp, regFp, rW, rMask, rPtr, rBuf, rRem, rEnd, rPos, rDepth, rAcc, rShift]
@[expose] def spqrPushRegL : List (Fin numRegs) :=
  [regHp, regFp, rW, rMask, rPtr, rBuf, rRem, rPos, rMode, rShift]

@[expose] def KeepReg (rs : List (Fin numRegs)) (r1 r2 : Fin numRegs → Nat) : Prop :=
  ∀ u ∈ rs, r1 u = r2 u

theorem KeepReg.get {rs : List (Fin numRegs)} {r1 r2 : Fin numRegs → Nat}
    (h : KeepReg rs r1 r2) (u : Fin numRegs) (hu : u ∈ rs := by decide) : r1 u = r2 u := h u hu

theorem keepReg_csym {rs : List (Fin numRegs)} {regs : SymRegs numRegs} {c c1 : RAMCfg numRegs}
    (hr : c1.data.regs = SymRegs.eval regs c.data)
    (hk : rs.all (fun u => !SymRegs.hasReg regs u) = true := by rfl) :
    KeepReg rs c1.data.regs c.data.regs :=
  fun u hu => csym_reg_keep hr u (by simpa using List.all_eq_true.mp hk u hu)

theorem keepReg_trans {rs : List (Fin numRegs)} {r2 r1 r0 : Fin numRegs → Nat}
    (h21 : KeepReg rs r2 r1) (h10 : KeepReg rs r1 r0) : KeepReg rs r2 r0 :=
  fun u hu => (h21 u hu).trans (h10 u hu)

theorem keepReg_upd_ne {rs : List (Fin numRegs)} {r : Fin numRegs} {v : Nat}
    {regs : Fin numRegs → Nat} (hr : r ∉ rs := by decide) :
    KeepReg rs (Function.update regs r v) regs :=
  fun u hu => Function.update_of_ne (fun h => hr (by rwa [← h])) _ _

theorem keepReg_buf {w x p1 : Nat} {m0 : Nat → Nat} {rs : List (Fin numRegs)} {c c1 : RAMCfg numRegs}
    (hsync : SmBufSync w x m0 p1 c) (hk : KeepReg rs c1.data.regs c.data.regs)
    (h : rPtr ∈ rs ∧ rBuf ∈ rs ∧ rRem ∈ rs := by decide) : SmBufSync w x m0 p1 c1 :=
  smBufSync_of_eq hsync (hk rPtr h.1) (hk rBuf h.2.1) (hk rRem h.2.2)

theorem smBufSync_sym {w x p1 : Nat} {m0 : Nat → Nat} {regs : SymRegs numRegs} {c c1 : RAMCfg numRegs}
    (hsync : SmBufSync w x m0 p1 c) (hr : c1.data.regs = SymRegs.eval regs c.data)
    (h : spqrBufRegL.all (fun u => !SymRegs.hasReg regs u) = true := by rfl) : SmBufSync w x m0 p1 c1 :=
  keepReg_buf hsync (keepReg_csym (rs := spqrBufRegL) hr h)

theorem smBufSync_avoid {w x pos : Nat} {m0 : Nat → Nat} {code : RIs}
    {c : RAMCfg numRegs} (hs : SmBufSync w x m0 pos c) (hA : AvoidRegs spqrBufRegL code = true) :
    SmBufSync w x m0 pos (execs code c) :=
  smBufSync_of_eq hs (execs_avoidRegs _ code c hA rPtr (by decide))
    (execs_avoidRegs _ code c hA rBuf (by decide)) (execs_avoidRegs _ code c hA rRem (by decide))

theorem spqrCore_sameMem {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {s s' : SpqrMState}
    {q q' : Nat} {r r' : Fin numRegs → Nat} {m m' : Nat → Nat}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 s q r m) (hq : q' = q) (hm : m' = m)
    (hHp : r' regHp = r regHp) (hFp : r' regFp = r regFp) (hW : r' rW = r rW) (hMask : r' rMask = r rMask)
    (hEnd : r' rEnd = hp + 104 + 2 * s'.msgDepth) (hPos : r' rPos = s'.pos) (hDep : r' rDepth = s'.curEnd)
    (hMode : r' rMode = encMT (hp + 400 + 3 * topEnd) s') (hAcc : r' rAcc = encCtx (hp + 400 + 3 * topEnd) s')
    (hSh : r' rShift = s'.shift) (hPosLe : s.pos ≤ s'.pos := by exact le_rfl)
    (hSl : s'.slots = s.slots := by rfl) (hAccV : s'.acc = s.acc := by rfl) (hErr : s'.err = s.err := by rfl)
    (hSaved : s'.grpDepth ≠ 0 → m (hp + 113) = (hp + 400 + 3 * topEnd) + 128 * rowOf s'.ctx (s'.slots 81) := by
      exact hc.saved_ctx)
    (hLink : s'.curLinkIdx = s.curLinkIdx := by rfl)
    (hMsg : MsgStkMem m hp (hp + 400 + 3 * topEnd) (s'.slots 81) s'.msgStk := by exact hc.msg_stk)
    (hGrp : ∀ j, 1 ≤ j → j ≤ s'.grpDepth → m (hp + 152 + j) = ((s'.grpStk.getD (s'.grpDepth - j) 0) <<< 3) ||| 4 := by
      exact hc.grp_stk)
    (hep : s'.encPtsRev = s.encPtsRev := by rfl) (hepo : s'.encPolysRev = s.encPolysRev := by rfl)
    (hdp : s'.decPtsRev = s.decPtsRev := by rfl) : SpqrCoreInv w fp hp x topEnd q0 m0 s' q' r' m' :=
  { queries_eq := hq.trans hc.queries_eq, reg_hp := hHp.trans hc.reg_hp
    hp_dyn_lo := hFp.symm ▸ hc.hp_dyn_lo, hp_dyn_hi := by rw [hFp]; exact le_trans hc.hp_dyn_hi (by pm_omega)
    reg_w := hW.trans hc.reg_w, reg_mask := hMask.trans hc.reg_mask
    reg_end := hEnd, reg_pos := hPos, reg_depth := hDep, reg_mode := hMode, reg_acc := hAcc, reg_shift := hSh
    mem_low := hm.symm ▸ hc.mem_low, vn_slots := hm.symm ▸ hSl ▸ hc.vn_slots, ch_slots := hm.symm ▸ hSl ▸ hc.ch_slots
    acc_slot := hm.symm ▸ hAccV ▸ hc.acc_slot, err_slot := hm.symm ▸ hErr ▸ hc.err_slot
    saved_ctx := hm.symm ▸ hSaved, top_slot := hm.symm ▸ hc.top_slot, fp_slot := hm.symm ▸ hc.fp_slot
    link_slot := hm.symm ▸ hLink ▸ hc.link_slot, x1_slot := hm.symm ▸ hc.x1_slot
    msg_stk := hm.symm ▸ hMsg, grp_stk := hm.symm ▸ hGrp
    v1_rel := by
      rw [hm, hFp]; exact SpqrV1MemRel_of_agree hc.v1_rel (fun _ _ => rfl) hPosLe
        (congrFun hSl 80) (congrFun hSl 81) (fun k _ => congrFun hSl k) (congrFun hSl 95) (congrFun hSl 99) hep hepo hdp
    tbl_rel := hm.symm ▸ hc.tbl_rel }

theorem spqrCore_regOnly {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {s : SpqrMState}
    {code : RIs} {c : RAMCfg numRegs}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 s c.queries c.data.regs c.data.mem)
    (hR : RegOnlyAvoid spqrCoreRegL code = true) :
    SpqrCoreInv w fp hp x topEnd q0 m0 s (execs code c).queries (execs code c).data.regs (execs code c).data.mem :=
  let ⟨hm, hr⟩ := execs_regOnly spqrCoreRegL code c hR
  spqrCore_sameMem hc (execs_queries code c) hm (hr regHp (by decide)) (hr regFp (by decide))
    (hr rW (by decide)) (hr rMask (by decide)) ((hr rEnd (by decide)).trans hc.reg_end)
    ((hr rPos (by decide)).trans hc.reg_pos) ((hr rDepth (by decide)).trans hc.reg_depth)
    ((hr rMode (by decide)).trans hc.reg_mode) ((hr rAcc (by decide)).trans hc.reg_acc)
    ((hr rShift (by decide)).trans hc.reg_shift)

theorem spqrCore_sameMem_sym {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {s s' : SpqrMState}
    {regs : SymRegs numRegs} {c c' : RAMCfg numRegs}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 s c.queries c.data.regs c.data.mem)
    (hq : c'.queries = c.queries) (hr : c'.data.regs = SymRegs.eval regs c.data) (hm : c'.data.mem = c.data.mem)
    (hHp : c'.data.regs regHp = c.data.regs regHp := by exact csym_reg_keep hr regHp)
    (hFp : c'.data.regs regFp = c.data.regs regFp := by exact csym_reg_keep hr regFp)
    (hW : c'.data.regs rW = c.data.regs rW := by exact csym_reg_keep hr rW)
    (hMask : c'.data.regs rMask = c.data.regs rMask := by exact csym_reg_keep hr rMask)
    (hEnd : c'.data.regs rEnd = hp + 104 + 2 * s'.msgDepth := by exact (csym_reg_keep hr rEnd).trans hc.reg_end)
    (hPos : c'.data.regs rPos = s'.pos := by exact (csym_reg_keep hr rPos).trans hc.reg_pos)
    (hDep : c'.data.regs rDepth = s'.curEnd := by exact (csym_reg_keep hr rDepth).trans hc.reg_depth)
    (hMode : c'.data.regs rMode = encMT (hp + 400 + 3 * topEnd) s' := by exact (csym_reg_keep hr rMode).trans hc.reg_mode)
    (hAcc : c'.data.regs rAcc = encCtx (hp + 400 + 3 * topEnd) s' := by exact (csym_reg_keep hr rAcc).trans hc.reg_acc)
    (hSh : c'.data.regs rShift = s'.shift := by exact (csym_reg_keep hr rShift).trans hc.reg_shift)
    (hPosLe : s.pos ≤ s'.pos := by exact le_rfl) (hSl : s'.slots = s.slots := by rfl)
    (hAccV : s'.acc = s.acc := by rfl) (hErr : s'.err = s.err := by rfl)
    (hSaved : s'.grpDepth ≠ 0 → c.data.mem (hp + 113) = (hp + 400 + 3 * topEnd) + 128 * rowOf s'.ctx (s'.slots 81) := by
      exact hc.saved_ctx)
    (hLink : s'.curLinkIdx = s.curLinkIdx := by rfl)
    (hMsg : MsgStkMem c.data.mem hp (hp + 400 + 3 * topEnd) (s'.slots 81) s'.msgStk := by exact hc.msg_stk)
    (hGrp : ∀ j, 1 ≤ j → j ≤ s'.grpDepth → c.data.mem (hp + 152 + j) = ((s'.grpStk.getD (s'.grpDepth - j) 0) <<< 3) ||| 4 := by
      exact hc.grp_stk)
    (hep : s'.encPtsRev = s.encPtsRev := by rfl) (hepo : s'.encPolysRev = s.encPolysRev := by rfl)
    (hdp : s'.decPtsRev = s.decPtsRev := by rfl) :
    SpqrCoreInv w fp hp x topEnd q0 m0 s' c'.queries c'.data.regs c'.data.mem :=
  let _ := hr
  spqrCore_sameMem hc hq hm hHp hFp hW hMask hEnd hPos hDep hMode hAcc hSh hPosLe hSl hAccV hErr hSaved hLink hMsg hGrp hep hepo hdp

theorem spqrCore_sym_ns {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {s : SpqrMState}
    {regs : SymRegs numRegs} {c c1 : RAMCfg numRegs}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 s c.queries c.data.regs c.data.mem)
    (hq : c1.queries = c.queries) (hr : c1.data.regs = SymRegs.eval regs c.data) (hm : c1.data.mem = c.data.mem)
    (hk : spqrCoreRegL.all (fun u => !SymRegs.hasReg regs u) = true := by rfl) :
    SpqrCoreInv w fp hp x topEnd q0 m0 s c1.queries c1.data.regs c1.data.mem :=
  let h := keepReg_csym (rs := spqrCoreRegL) hr hk
  spqrCore_sameMem hc hq hm (h.get regHp) (h.get regFp) (h.get rW) (h.get rMask)
    ((h.get rEnd).trans hc.reg_end) ((h.get rPos).trans hc.reg_pos) ((h.get rDepth).trans hc.reg_depth)
    ((h.get rMode).trans hc.reg_mode) ((h.get rAcc).trans hc.reg_acc) ((h.get rShift).trans hc.reg_shift)

theorem spqrCoreOrErr_sym_ns {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {s : SpqrMState}
    {regs : SymRegs numRegs} {c c1 : RAMCfg numRegs}
    (hc : SpqrCoreOrErr w fp hp x topEnd q0 m0 s c.queries c.data.regs c.data.mem)
    (hq : c1.queries = c.queries) (hr : c1.data.regs = SymRegs.eval regs c.data) (hm : c1.data.mem = c.data.mem)
    (hk : spqrCoreRegL.all (fun u => !SymRegs.hasReg regs u) = true := by rfl) :
    SpqrCoreOrErr w fp hp x topEnd q0 m0 s c1.queries c1.data.regs c1.data.mem := by
  unfold SpqrCoreOrErr at hc ⊢; split_ifs at hc ⊢
  · exact spqrCore_sym_ns hc hq hr hm hk
  · have hc' := spqrCore_sym_ns hc hq hr hm hk; rwa [← congrFun hm (hp + 9)] at hc'

theorem spqrCore_of_advPos {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {s : SpqrMState}
    {c c' : RAMCfg numRegs} {pos' : Nat}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 s c.queries c.data.regs c.data.mem)
    (hq : c'.queries = c.queries) (hm : c'.data.mem = c.data.mem)
    (hpos : c'.data.regs rPos = pos') (hle : s.pos ≤ pos') (hk : SmRegKeep c c') :
    SpqrCoreInv w fp hp x topEnd q0 m0 { s with pos := pos' } c'.queries c'.data.regs c'.data.mem :=
  spqrCore_sameMem hc hq hm hk.1 hk.2.1 hk.2.2.1 hk.2.2.2.1 (hk.2.2.2.2.1.trans hc.reg_end) hpos
    (hk.2.2.2.2.2.1.trans hc.reg_depth) (hk.2.2.2.2.2.2.1.trans hc.reg_mode)
    (hk.2.2.2.2.2.2.2.1.trans hc.reg_acc) (hk.2.2.2.2.2.2.2.2.trans hc.reg_shift) (hPosLe := hle)

theorem spqrCore_updMem {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat} {s s' : SpqrMState}
    {q q' : Nat} {r r' : Fin numRegs → Nat} {m m' : Nat → Nat}
    (hc : SpqrCoreInv w fp hp x topEnd q0 m0 s q r m)
    (Mod : Nat → Prop) (hag : ∀ a, ¬ Mod a → m' a = m a)
    (hMod_hi : ∀ a, Mod a → hp ≤ a) (hMod_fixed : ∀ a, Mod a → a ≠ hp + 114 ∧ a ≠ hp + 115 ∧ a ≠ hp + 117)
    (hMod_tbl : ∀ a, Mod a → ¬ ((hp + 118 ≤ a ∧ a ≤ hp + 129) ∨ a = hp + 254 ∨ a = hp + 255 ∨ hp + 400 + 3 * topEnd ≤ a))
    (hq : q' = q) (hHp : r' regHp = hp) (hFpLo : hp + 256 ≤ r' regFp) (hFpHi : r' regFp ≤ hp + 256 + 3 * s'.pos)
    (hW : r' rW = w) (hMask : r' rMask = 2 ^ w - 1)
    (hEnd : r' rEnd = hp + 104 + 2 * s'.msgDepth) (hPos : r' rPos = s'.pos) (hDep : r' rDepth = s'.curEnd)
    (hMode : r' rMode = encMT (hp + 400 + 3 * topEnd) s') (hAcc : r' rAcc = encCtx (hp + 400 + 3 * topEnd) s')
    (hSh : r' rShift = s'.shift) (hVn : ∀ k, 1 ≤ k → k ≤ 8 → m' (hp + k) = s'.slots k)
    (hCh : ∀ k, 10 ≤ k → k ≤ 67 → m' (hp + k) = s'.slots k) (hAccS : m' (hp + 9) = s'.acc)
    (hErrS : m' (hp + 112) = s'.err)
    (hSaved : s'.grpDepth ≠ 0 → m' (hp + 113) = (hp + 400 + 3 * topEnd) + 128 * rowOf s'.ctx (s'.slots 81))
    (hLink : m' (hp + 116) = hp + 12 * s'.curLinkIdx)
    (hMsg : MsgStkMem m' hp (hp + 400 + 3 * topEnd) (s'.slots 81) s'.msgStk)
    (hGrp : ∀ j, 1 ≤ j → j ≤ s'.grpDepth → m' (hp + 152 + j) = ((s'.grpStk.getD (s'.grpDepth - j) 0) <<< 3) ||| 4)
    (hV1 : SpqrV1MemRel m' hp (r' regFp) s') : SpqrCoreInv w fp hp x topEnd q0 m0 s' q' r' m' :=
  { queries_eq := hq.trans hc.queries_eq, reg_hp := hHp, hp_dyn_lo := hFpLo, hp_dyn_hi := hFpHi
    reg_w := hW, reg_mask := hMask, reg_end := hEnd, reg_pos := hPos, reg_depth := hDep, reg_mode := hMode
    reg_acc := hAcc, reg_shift := hSh
    mem_low := fun a ha => (hag a (fun hm => absurd (hMod_hi a hm) (by pm_omega))).trans (hc.mem_low a ha)
    vn_slots := hVn, ch_slots := hCh, acc_slot := hAccS, err_slot := hErrS, saved_ctx := hSaved
    top_slot := (hag _ (fun hm => (hMod_fixed _ hm).1 rfl)).trans hc.top_slot
    fp_slot := (hag _ (fun hm => (hMod_fixed _ hm).2.1 rfl)).trans hc.fp_slot
    link_slot := hLink, x1_slot := (hag _ (fun hm => (hMod_fixed _ hm).2.2 rfl)).trans hc.x1_slot
    msg_stk := hMsg, grp_stk := hGrp, v1_rel := hV1
    tbl_rel := KeyTableAt_of_agree hc.tbl_rel (fun a ha => hag a (fun hm => hMod_tbl a hm ha)) }

theorem spqrCore_updScratch {w fp hp x n q0 : Nat} {m0 : Nat → Nat} {s s' : SpqrMState}
    {q q' : Nat} {r r' : Fin numRegs → Nat} {m m' : Nat → Nat}
    (hc : SpqrCoreInv w fp hp x n q0 m0 s q r m)
    (Mod : Nat → Prop) (hag : ∀ a, ¬ Mod a → m' a = m a)
    (hMod : ∀ a, Mod a → a = hp + 9 ∨ a = hp + 112 ∨ a = hp + 113 ∨ (hp + 153 ≤ a ∧ a ≤ hp + 253))
    (hq : q' = q) (hHp : r' regHp = r regHp) (hFp : r' regFp = r regFp)
    (hW : r' rW = r rW) (hMask : r' rMask = r rMask)
    (hEnd : r' rEnd = hp + 104 + 2 * s'.msgDepth) (hPos : r' rPos = s'.pos)
    (hDep : r' rDepth = s'.curEnd) (hMode : r' rMode = encMT (hp + 400 + 3 * n) s')
    (hAcc : r' rAcc = encCtx (hp + 400 + 3 * n) s') (hSh : r' rShift = s'.shift)
    (hAccS : m' (hp + 9) = s'.acc) (hErrS : m' (hp + 112) = s'.err)
    (hSaved : s'.grpDepth ≠ 0 → m' (hp + 113) = (hp + 400 + 3 * n) + 128 * rowOf s'.ctx (s'.slots 81))
    (hMsg : MsgStkMem m' hp (hp + 400 + 3 * n) (s'.slots 81) s'.msgStk)
    (hGrp : ∀ j, 1 ≤ j → j ≤ s'.grpDepth → m' (hp + 152 + j) = ((s'.grpStk.getD (s'.grpDepth - j) 0) <<< 3) ||| 4)
    (hPosLe : s.pos ≤ s'.pos := by exact le_rfl) (hSl : s'.slots = s.slots := by rfl)
    (hLink : s'.curLinkIdx = s.curLinkIdx := by rfl) (hep : s'.encPtsRev = s.encPtsRev := by rfl)
    (hepo : s'.encPolysRev = s.encPolysRev := by rfl) (hdp : s'.decPtsRev = s.decPtsRev := by rfl) :
    SpqrCoreInv w fp hp x n q0 m0 s' q' r' m' :=
  have hn : ∀ a, ¬ (a = hp + 9 ∨ a = hp + 112 ∨ a = hp + 113 ∨ (hp + 153 ≤ a ∧ a ≤ hp + 253)) → m' a = m a :=
    fun a ha => hag a (fun hm => ha (hMod a hm))
  spqrCore_updMem hc Mod hag (fun a hm => by have := hMod a hm; pm_omega) (fun a hm => by have := hMod a hm; pm_omega)
    (fun a hm => by have := hMod a hm; pm_omega) hq (hHp.trans hc.reg_hp) (hFp.symm ▸ hc.hp_dyn_lo)
    (by rw [hFp]; exact le_trans hc.hp_dyn_hi (by pm_omega)) (hW.trans hc.reg_w) (hMask.trans hc.reg_mask)
    hEnd hPos hDep hMode hAcc hSh
    (fun k h1 h8 => hSl ▸ (hn _ (by pm_omega)).trans (hc.vn_slots k h1 h8))
    (fun k h10 h67 => hSl ▸ (hn _ (by pm_omega)).trans (hc.ch_slots k h10 h67))
    hAccS hErrS hSaved (hLink ▸ (hn _ (by pm_omega)).trans hc.link_slot) hMsg hGrp
    (by rw [hFp]; exact SpqrV1MemRel_of_agree hc.v1_rel
          (fun a ha => hn a (by rcases ha with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> pm_omega))
          hPosLe (congrFun hSl 80) (congrFun hSl 81) (fun k _ => congrFun hSl k)
          (congrFun hSl 95) (congrFun hSl 99) hep hepo hdp)

theorem spqrCore_updScratch_sym {w fp hp x n q0 : Nat} {m0 : Nat → Nat} {s s' : SpqrMState}
    {regs : SymRegs numRegs} {c c' : RAMCfg numRegs}
    (hc : SpqrCoreInv w fp hp x n q0 m0 s c.queries c.data.regs c.data.mem)
    (Mod : Nat → Prop) (hag : ∀ a, ¬ Mod a → c'.data.mem a = c.data.mem a)
    (hMod : ∀ a, Mod a → a = hp + 9 ∨ a = hp + 112 ∨ a = hp + 113 ∨ (hp + 153 ≤ a ∧ a ≤ hp + 253))
    (hq : c'.queries = c.queries) (hr : c'.data.regs = SymRegs.eval regs c.data)
    (hEnd : c'.data.regs rEnd = hp + 104 + 2 * s'.msgDepth := by exact (csym_reg_keep hr rEnd).trans hc.reg_end)
    (hPos : c'.data.regs rPos = s'.pos := by exact (csym_reg_keep hr rPos).trans hc.reg_pos)
    (hDep : c'.data.regs rDepth = s'.curEnd := by exact (csym_reg_keep hr rDepth).trans hc.reg_depth)
    (hMode : c'.data.regs rMode = encMT (hp + 400 + 3 * n) s' := by exact (csym_reg_keep hr rMode).trans hc.reg_mode)
    (hAcc : c'.data.regs rAcc = encCtx (hp + 400 + 3 * n) s' := by exact (csym_reg_keep hr rAcc).trans hc.reg_acc)
    (hSh : c'.data.regs rShift = s'.shift := by exact (csym_reg_keep hr rShift).trans hc.reg_shift)
    (hAccS : c'.data.mem (hp + 9) = s'.acc) (hErrS : c'.data.mem (hp + 112) = s'.err)
    (hSaved : s'.grpDepth ≠ 0 → c'.data.mem (hp + 113) = (hp + 400 + 3 * n) + 128 * rowOf s'.ctx (s'.slots 81))
    (hMsg : MsgStkMem c'.data.mem hp (hp + 400 + 3 * n) (s'.slots 81) s'.msgStk)
    (hGrp : ∀ j, 1 ≤ j → j ≤ s'.grpDepth → c'.data.mem (hp + 152 + j) = ((s'.grpStk.getD (s'.grpDepth - j) 0) <<< 3) ||| 4)
    (hHp : c'.data.regs regHp = c.data.regs regHp := by exact csym_reg_keep hr regHp)
    (hFp : c'.data.regs regFp = c.data.regs regFp := by exact csym_reg_keep hr regFp)
    (hW : c'.data.regs rW = c.data.regs rW := by exact csym_reg_keep hr rW)
    (hMask : c'.data.regs rMask = c.data.regs rMask := by exact csym_reg_keep hr rMask)
    (hPosLe : s.pos ≤ s'.pos := by exact le_rfl) (hSl : s'.slots = s.slots := by rfl)
    (hLink : s'.curLinkIdx = s.curLinkIdx := by rfl) (hep : s'.encPtsRev = s.encPtsRev := by rfl)
    (hepo : s'.encPolysRev = s.encPolysRev := by rfl) (hdp : s'.decPtsRev = s.decPtsRev := by rfl) :
    SpqrCoreInv w fp hp x n q0 m0 s' c'.queries c'.data.regs c'.data.mem :=
  let _ := hr
  spqrCore_updScratch hc Mod hag hMod hq hHp hFp hW hMask hEnd hPos hDep hMode hAcc hSh
    hAccS hErrS hSaved hMsg hGrp hPosLe hSl hLink hep hepo hdp

theorem spqrFailCode_sym {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    {fp hp x n q0 o L T : Nat} {m0 : Nat → Nat} {s0 : SpqrMState} {c : RAMCfg numRegs}
    {r0 : Fin numRegs → Nat} {Post : RAMCfg numRegs → Prop} (hb : BlockAt p o spqrFailCode)
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * n + 3200)) (hpos : s0.pos ≤ n)
    (hc : SpqrCoreInv w fp hp x n q0 m0 s0 c.queries r0 c.data.mem)
    (hneq : ∀ u, u ≠ rMode → c.data.regs u = r0 u)
    (hCont : ∀ c', SpqrCoreOrErr w fp hp x n q0 m0 (spqrMFail n s0) c'.queries c'.data.regs c'.data.mem →
      c'.data.regs rMode = 0 → c'.data.regs rShift = 0 → c'.data.regs t1 = 0 → c'.data.regs t2 = 0 → Post c')
    (hL : 14 = L := by omega) (hT : 14 ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T (hp + 9 * n + 3200) := by
  have _ := hw; have hH : c.data.regs regHp = hp := (hneq regHp (by decide)).trans hc.reg_hp
  refine detTAt_csym_end hb (by csym_run_d spqrFailCode)
    (by csym_eval [hH, hc.top_slot]; repeat' with_reducible refine And.intro ?_ ?_
        all_goals first | exact True.intro | (apply fits_mono hfit; pm_omega))
    (by csym_eval [hH]; repeat' with_reducible refine And.intro ?_ ?_
        all_goals first | exact True.intro | pm_omega)
    (fun c' hq hr hm => ?_) hL rfl (by pm_omega)
  csym_eval [hH] at hm
  have hag : ∀ a, a ≠ hp + 112 → c'.data.mem a = c.data.mem a := fun a ha => by rw [hm, Function.update_of_ne ha]
  refine hCont c' ?_ (by csym_reg hr []) (by csym_reg hr []) (by csym_reg hr []) (by csym_reg hr [])
  unfold SpqrCoreOrErr; rw [ite_eq_right (by simp [spqrMFail])]
  exact spqrCore_updScratch hc (· = hp + 112) hag (fun _ h => Or.inr (Or.inl h)) hq
    ((csym_reg_keep hr regHp).trans (hneq regHp (by decide)))
    ((csym_reg_keep hr regFp).trans (hneq regFp (by decide)))
    ((csym_reg_keep hr rW).trans (hneq rW (by decide)))
    ((csym_reg_keep hr rMask).trans (hneq rMask (by decide)))
    (by csym_reg hr [hH]; simp [spqrMFail]) (by csym_reg hr [hH, hc.top_slot]; rfl)
    (by csym_reg hr [hH, hc.top_slot]; rfl) (by csym_reg hr []; simp [spqrMFail, encMT])
    ((csym_reg_keep hr rAcc).trans ((hneq rAcc (by decide)).trans hc.reg_acc)) (by csym_reg hr []; rfl)
    rfl (by rw [hm, Function.update_self]; rfl)
    (fun hgd => (hag _ (by pm_omega)).trans (hc.saved_ctx hgd)) trivial
    (fun j h1 h2 => (hag _ (by pm_omega)).trans (hc.grp_stk j h1 h2)) (hPosLe := by simp [spqrMFail]; exact hpos)

theorem spqr_split {p : RAMProgram numRegs} {o oB la : Nat} {a b : RIs}
    (hb : BlockAt p o (a ++ b)) (hl : a.length = la := by rfl) (ho : o + la = oB := by omega) :
    BlockAt p o a ∧ BlockAt p oB b := ⟨hb.left, by rw [← ho, ← hl]; exact hb.right⟩

theorem spqr_iteT {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    {cnd : RAMCond numRegs} {e t : RIs} {o o1 L T B : Nat} {c : RAMCfg numRegs}
    {Post : RAMCfg numRegs → Prop} (hb : BlockAt p o1 (iteCode cnd e t o1)) (hcnd : condHolds c cnd = true)
    (hT : BlockAt p (o1 + e.length + 2) t → DetTAt (spec := spec) w M p (o1 + e.length + 2) t.length (goto c (o1 + e.length + 2)) Post (T - 1) B)
    (ho : o1 = o := by omega) (hL : e.length + 2 + t.length = L := by rfl) (hT1 : 1 ≤ T := by omega) :
    DetTAt (spec := spec) w M p o L c Post T B := by
  subst ho; exact detTAt_ite_true1 hb hcnd hT rfl hL hT1

theorem spqr_iteF {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    {cnd : RAMCond numRegs} {e t : RIs} {o o1 L T B : Nat} {c : RAMCfg numRegs}
    {Post : RAMCfg numRegs → Prop} (hb : BlockAt p o1 (iteCode cnd e t o1)) (hcnd : condHolds c cnd = false)
    (hE : BlockAt p (o1 + 1) e → DetTAt (spec := spec) w M p (o1 + 1) e.length (goto c (o1 + 1)) Post (T - 2) B)
    (ho : o1 = o := by omega) (hL : e.length + 2 + t.length = L := by rfl) (hT2 : 2 ≤ T := by omega)
    (hGoto : ∀ c1 pc, Post c1 → Post (goto c1 pc) := by intro _ _ h; exact h) :
    DetTAt (spec := spec) w M p o L c Post T B := by
  subst ho; exact detTAt_ite_false hb hcnd (fun hbE => detTAt_mono (hE hbE) (fun c1 h1 => hGoto c1 _ h1) rfl le_rfl le_rfl) hL hT2

end RamInv

end -- public section

end Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse
