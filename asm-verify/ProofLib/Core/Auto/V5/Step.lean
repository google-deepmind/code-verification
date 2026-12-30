/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V5.MidProg.Tactics
public import ProofLib.Core.V5.MidProg.IpmBridge
public import ProofLib.Core.V5.CorePureEval
public import ProofLib.Core.Auto.SL.Engine
public import ProofLib.Core.Auto.V5.Rules
public meta import Lean
public meta import ProofLib.Core.IPM.Engine
public meta import ProofLib.Core.V5.MidProg.Tactics
public meta import ProofLib.Core.V5.CorePureEval
public meta import ProofLib.Core.V4.Tactics.ErasedStep
public meta import ProofLib.Core.Auto.Solvers.AutoPure
public meta import ProofLib.Core.Auto.SL.Hints
public meta import ProofLib.Core.Auto.SL.MemAbduct
public meta import ProofLib.Core.Auto.SL.Engine

/-!
# Native-IPM V5 Stepper, Unified `v5_call!`, & `v5_auto` (`ProofLib.Core.Auto.V5.Step`)

- **Layer / Role**: Untrusted ISA-agnostic V5 symbolic-execution & call automation
  (`ProofLibCoreAuto`, zero extra axioms).
- **Purpose**:
  1. `liftRhsOnlyStep?`: lifts existing `MidProg` pure/block-entry/terminator/`isaRaw` steppers
     directly onto `EnvsEntails Δp Δs Q` in `O(1)` using an opaque LHS `FVar` — zero `Env.interp`
     unfolding, zero `□ Δp.interp` hiding, and zero hypothesis renaming.
  2. `v5StepLoad?` / `v5StepStore?`: native-IPM memory steppers with affine & context-aware
     address matching, immediate `Val.decodeLE`/`Val.encodeLE` normalization, whole-buffer slice
     load/store, `ptsToUninit` carving/coalescing/reclamation, and speculative on-demand
     `@[sl_unfold]`/`@[sl_split]`/`@[sl_pers]` opening.
  3. `v5_call!` (also handles `Op.callInd`, `Term.tailCall`, `Term.tailCallInd`, `progArch`,
     `progArchN`, raw `V4Arch`, and internal `wpProgCall` lemmas): auto-normalizes `CallSpec` /
     `V4CallSpec` wrappers, bi-abducts the precondition via `slAbductCore` (with `|==>` when
     supported), unpacks `rets` and `spec.post` directly into `Δs`/`LCtx`, and reduces
     `rets.reverse ++ env`.
  4. `v5_branch` / `v5_branch_true` / `v5_branch_false` / `v5_jump!` / `v5_steps` / `v5_auto`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Core.Auto.V5

/-- `O(1)` `symAddr` projection for `progArch` (used inside `v5_call!` spec normalization). -/
@[sl_call_simp]
theorem progArch_symAddr_norm {Prop_ : Type} (A : ProofLib.V4.V4Arch Prop_)
    (lm : ProofLib.V4.LeakModel) (P : ProofLib.Core.V5.MidProg) (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop) :
    (ProofLib.Core.V5.progArch A lm P ext cfg onExit).symAddr = A.symAddr := rfl

/-- `O(1)` `symAddr` projection for `progArchN` (used inside `v5_call!` spec normalization). -/
@[sl_call_simp]
theorem progArchN_symAddr_norm {Prop_ : Type} (A : ProofLib.V4.V4Arch Prop_)
    (lm : ProofLib.V4.LeakModel) (P : ProofLib.Core.V5.MidProg) (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop) (d : Nat) :
    (ProofLib.Core.V5.progArchN A lm P ext cfg onExit d).symAddr = A.symAddr := rfl

@[sl_call_simp]
theorem list_reverseAux_nil_norm {α : Type _} (r : List α) : List.reverseAux [] r = r := rfl

@[sl_call_simp]
theorem list_reverseAux_cons_norm {α : Type _} (a : α) (l r : List α) :
    List.reverseAux (a :: l) r = List.reverseAux l (a :: r) := rfl

attribute [sl_call_simp]
  List.map_cons List.map_nil
  List.getD_cons_zero List.getD_cons_succ List.getD_nil
  List.getElem?_cons_zero List.getElem?_cons_succ
  Option.getD_some Option.getD_none
  List.reverse_nil List.reverse_cons List.reverse_singleton List.reverse_reverse
  List.nil_append List.cons_append List.append_nil

end ProofLib.Core.Auto.V5

end

public meta section

namespace ProofLib.Core.Auto.V5

open Lean Meta Elab Tactic
open AtomSep AtomSep.IPM AtomSep.IPM.Engine
open ProofLib.V4 ProofLib.Core.V5
open ProofLib.Core.Auto ProofLib.Core.Auto.SL

/-! ## 1. `O(1)` Opaque-LHS Lift for Pure / Block-Entry / Terminator / `isaRaw` Steps -/

/-- Run a `TacticM Bool` on `mvarId` inside `MetaM` with a heartbeat cap, returning `some gs`
    iff it returns `true`. Restores state and messages otherwise. -/
private def tryRunTacticBool? (mvarId : MVarId) (budgetOpt : Nat) (tac : TacticM Bool) :
    MetaM (Option (List MVarId)) :=
  withCappedMeta? budgetOpt do
    let ref ← IO.mkRef false
    let gs ← Lean.Elab.Term.TermElabM.run' <| Lean.Elab.Tactic.run mvarId do
      ref.set (← tac)
    if ← ref.get then return some gs else return none

/-- Lift an RHS-only `P ⊢ Q` tactic (such as `runProgPurePrefix`, `runProgFastStep`, or
    `runProgIsaRaw`) onto `g : EnvsEntails Δp Δs Q` without touching `Δp` or `Δs`. -/
def liftRhsOnlyStep? (g : MVarId) (tac : TacticM Bool) (budgetOpt : Nat := 60000) :
    MetaM (Option (List MVarId)) := do
  let st ← saveState
  let msgs ← Core.getMessageLog
  try
    let some (ctx, Δp, Δs, Q) ← g.withContext do
      parseEnvsEntailsCtx? (← instantiateMVars (← g.getType))
      | return none
    let prf := ctx.mkApp ``envs_with_opaque_lhs #[Δp, Δs, Q]
    let some (some g0) ← applyExactOrOne? g prf false | do restoreState st; return none
    let (rFv, g1) ← g0.intro `_v5R
    let (hEqFv, g2) ← g1.intro `_v5REq
    let rExpr := mkFVar rFv
    let g2 ← g2.withContext do g2.replaceTargetDefEq (ctx.mkEntails rExpr (← instantiateMVars Q))
    let some subGs ← tryRunTacticBool? g2 budgetOpt tac
      | do Core.setMessageLog msgs; restoreState st; return none
    let mut out : List MVarId := []
    for sg in subGs do
      if ← sg.isAssigned then continue
      let sgTy ← sg.withContext do instantiateMVars (← sg.getType)
      if let some (lhs, qNew) := ctx.isEntails? sgTy then
        if lhs.consumeMData != rExpr then
          Core.setMessageLog msgs; restoreState st; return none
        let rPrf := ctx.mkApp ``envs_restore_opaque_lhs #[Δp, Δs, rExpr, qNew, mkFVar hEqFv]
        let some (some sgIpm) ← applyExactOrOne? sg rPrf false
          | do Core.setMessageLog msgs; restoreState st; return none
        let sgClean ← (← sgIpm.tryClear hEqFv).tryClear rFv
        out := out ++ [sgClean]
      else
        let sgClean ← (← sg.tryClear hEqFv).tryClear rFv
        out := out ++ [sgClean]
    Core.setMessageLog msgs
    return some out
  catch _ =>
    Core.setMessageLog msgs
    restoreState st
    return none

/-! ## 2. `envGet` & `envGetList` Helpers -/

/-- Evaluate `(envGet env varIdx).as64` into `(addrExpr, h : (envGet env varIdx).as64 = addrExpr)`. -/
private def evalEnvGetAs64 (env varIdx : Expr) : MetaM (Expr × Expr) := do
  let (rawVal, hGet) ← evalEnvGetPf env varIdx
  let rawW ← whnfR rawVal
  let hAs ← mkCongrArg (mkConst ``Val.as64) hGet
  if rawW.isAppOfArity ``Val.int 2 then
    if (← whnfR (rawW.getArg! 0)).isConstOf ``W.w64 then
      let a := rawW.getArg! 1
      let hInt := mkApp (mkConst ``val_as64_int) a
      return (a, ← mkEqTrans hAs hInt)
  return (mkApp (mkConst ``Val.as64) rawVal, hAs)

/-- Speculatively open one `@[sl_unfold]`/`@[sl_split]` leaf in `Δs` (or `@[sl_pers]` in `Δp`)
    that shares an `FVar` with `addrExpr`, and re-run `cont`. Commits only if `cont` succeeds. -/
private partial def withSpeculativeOpen? (ctx : IpmCtx) (g : MVarId) (Δp Δs Q addrExpr : Expr)
    (extraUnfolds : Array Name) (depth : Nat)
    (cont : MVarId → MetaM (Option MVarId)) : MetaM (Option MVarId) := do
  if depth == 0 then return none
  let stHints ← getSlHintState
  -- 1. Try `@[sl_pers]` on `Δp` (e.g. `RODataAtomLoaded` → `ptsTo .discarded`).
  let pLeaves ← g.withContext (envLeaves Δp)
  for (nm, leaf) in pLeaves do
    let some lHead := leaf.consumeMData.getAppFn.constName? | continue
    for h in getHintsFor stHints .pers lHead do
      let st ← saveState
      try
        let ok? ← g.withContext do
          let hConst ← mkConstWithFreshMVarLevels h.declName
          let (mvars, bis, body) ← forallMetaTelescopeReducing (← inferType hConst)
          let some (lhs, rhs, isB) ← parseEntailsOrBupd? ctx body | return none
          if isB then return none
          if !(← withTransparency .reducible (isDefEq lhs leaf)) then return none
          for i in [:mvars.size] do
            let mv := mvars[i]!.mvarId!
            if ← mv.isAssigned then continue
            let ty ← instantiateMVars (← mv.getType)
            if bis[i]!.isInstImplicit then
              let some inst ← synthInstance? ty | return none
              mv.assign inst
            else if ← isProp ty then
              if !(← tryAutoPure mv .fast) then return none
            else return none
          let rhs ← instantiateMVars rhs
          let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δp nm | return none
          let tmpNm ← freshName Δp Δs "hro"
          let prf := ctx.mkApp ``EnvsEntails.copy_pers_entails
            #[mkStrLit tmpNm, Δp, rem, Δs, leaf, rhs, Q, hpull, mkAppN hConst mvars]
          let some (some g1) ← applyExactOrOne? g prf false | return none
          cont (← normIpmGoal g1)
        if let some gOut := ok? then return some gOut
        restoreState st
      catch _ => restoreState st
  -- 2. Try `@[sl_split]` / `@[sl_unfold]` on `Δs` (shared `FVar` with `addrExpr` first).
  let sLeaves ← g.withContext (envLeaves Δs)
  let addrFvs := (collectFVars {} addrExpr).fvarSet
  let mut shared : Array (String × Expr) := #[]
  let mut other : Array (String × Expr) := #[]
  for (nm, leaf) in sLeaves do
    let some lHead := leaf.consumeMData.getAppFn.constName? | continue
    let hasSplit := !(getHintsFor stHints .split lHead).isEmpty
    let hasUnf := canUnfoldConst stHints extraUnfolds lHead true
    if !hasSplit && !hasUnf then continue
    let lfFvs := (collectFVars {} leaf).fvarSet
    if lfFvs.any addrFvs.contains then shared := shared.push (nm, leaf)
    else other := other.push (nm, leaf)
  for (nm, leaf) in shared ++ other do
    let lHead := leaf.consumeMData.getAppFn.constName?.getD .anonymous
    for h in getHintsFor stHints .split lHead do
      let st ← saveState
      try
        let ok? ← g.withContext do
          let hConst ← mkConstWithFreshMVarLevels h.declName
          let (mvars, bis, body) ← forallMetaTelescopeReducing (← inferType hConst)
          let some (lhs, rhs, isB) ← parseEntailsOrBupd? ctx body | return none
          if isB then return none
          if !(← withTransparency .reducible (isDefEq lhs leaf)) then return none
          for i in [:mvars.size] do
            let mv := mvars[i]!.mvarId!
            if ← mv.isAssigned then continue
            let ty ← instantiateMVars (← mv.getType)
            if bis[i]!.isInstImplicit then
              let some inst ← synthInstance? ty | return none
              mv.assign inst
            else if ← isProp ty then
              if !(← tryAutoPure mv .fast) then return none
            else return none
          let rhs ← instantiateMVars rhs
          let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δs nm | return none
          let prf := ctx.mkApp ``EnvsEntails.elim_spatial_entails
            #[mkStrLit nm, Δp, Δs, rem, leaf, rhs, Q, hpull, mkAppN hConst mvars]
          let some (some g1) ← applyExactOrOne? g prf false | return none
          let some g2 ← unpackIpmCtxCore g1 true | return none
          if let some r ← cont g2 then return some r
          if depth > 1 then
            let some (_, dp2, ds2, q2) ← g2.withContext do parseEnvsEntailsCtx? (← g2.getType)
              | return none
            return ← withSpeculativeOpen? ctx g2 dp2 ds2 q2 addrExpr extraUnfolds (depth - 1) cont
          return none
        if let some gOut := ok? then return some gOut
        restoreState st
      catch _ => restoreState st
    if canUnfoldConst stHints extraUnfolds lHead true then
      let st ← saveState
      try
        let ok? ← g.withContext do
          let some leaf' ← unfoldPred? leaf | return none
          let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δs nm | return none
          let prf := ctx.mkApp ``EnvsEntails.elim_spatial_entails
            #[mkStrLit nm, Δp, Δs, rem, leaf, leaf', Q, hpull, ctx.mkEntailsRefl leaf']
          let some (some g1) ← applyExactOrOne? g prf false | return none
          let some g2 ← unpackIpmCtxCore g1 true | return none
          if let some r ← cont g2 then return some r
          if depth > 1 then
            let some (_, dp2, ds2, q2) ← g2.withContext do parseEnvsEntailsCtx? (← g2.getType)
              | return none
            return ← withSpeculativeOpen? ctx g2 dp2 ds2 q2 addrExpr extraUnfolds (depth - 1) cont
          return none
        if let some gOut := ok? then return some gOut
        restoreState st
      catch _ => restoreState st
  return none

/-! ## 3. Native-IPM `Op.load` and `Op.store` Steppers -/

/-- Direct (no struct-opening) native-IPM `Op.load` step. -/
private def v5StepLoadDirect? (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let some (ctx, Δp, Δs, Q0) ← parseEnvsEntailsCtx? (← instantiateMVars (← g.getType))
    | return none
  let Q ← whnfR (← instantiateMVars Q0)
  let some wa := matchApp? Q ``wpOps 10 | return none
  if !(← whnfR wa[2]!).isConstOf ``LeakModel.erased then return none
  let some (opHead, rest) ← ProofLib.V4.Tactics.matchOpCons? wa[7]! | return none
  let some la := matchApp? (← whnfR opHead) ``Op.load 2 | return none
  let (arch, envCtx, cfg, ab, onExit, env, k) :=
    (wa[1]!, wa[3]!, wa[4]!, wa[5]!, wa[6]!, wa[8]!, wa[9]!)
  let (memW, addrVar) := (la[0]!, la[1]!)
  let (addrExpr, hGetAs64) ← evalEnvGetAs64 env addrVar
  let wBytesRaw := mkApp (mkConst ``MemW.bytes) memW
  let memWW ← whnfR memW
  let wBytes := match evalFastNat? (mkApp (mkConst ``MemW.bytes) memWW) with
    | some n => mkNatLit n
    | none => wBytesRaw
  let isW8 := memWW.isConstOf ``MemW.w8
  let pLeaves ← envLeaves Δp
  let sLeaves ← envLeaves Δs
  let tryExact (allowCtx : Bool) (isP : Bool) (nm : String) (leaf : Expr) :
      MetaM (Option MVarId) := do
    let some (.ptsTo pAddr dq bs _) ← matchMemAtom? ctx leaf | return none
    let some hEq ← proveBv64Eq? addrExpr pAddr allowCtx 6000 | return none
    let some hLen ← proveNatProp? (← mkEq (mkByteListLen bs) wBytes) 10000 | return none
    let (resVal, hDec) ← normDecodeLE memW bs
    let hAddr ← mkEqTrans hGetAs64 hEq
    let envSrc := if isP then Δp else Δs
    let some (_, rem, hpull) ← pullEnvNameCtx? ctx envSrc nm | return none
    let lem := if isP then ``envs_wpOps_load_pers else ``envs_wpOps_load_spatial
    let prf ← if isP then
      mkAppOptM lem #[some ctx.propTy, some arch, some envCtx, some cfg, some ab, some onExit,
        some Δp, some rem, some Δs, some memW, some addrVar, some rest, some env, some k,
        some pAddr, some dq, some bs, some resVal, some hpull, some hAddr, some hLen, some hDec]
    else
      mkAppOptM lem #[some ctx.propTy, some arch, some envCtx, some cfg, some ab, some onExit,
        some Δp, some Δs, some rem, some memW, some addrVar, some rest, some env, some k,
        some pAddr, some dq, some bs, some resVal, some hpull, some hAddr, some hLen, some hDec]
    match ← applyExactOrOne? g prf false with
    | some (some g') => return some (← canonIpmGoal g')
    | _ => return none
  let trySlice (allowCtx allowScalar : Bool) (isP : Bool) (nm : String) (leaf : Expr) :
      MetaM (Option MVarId) := do
    let some (.ptsTo base dq bs isScalar) ← matchMemAtom? ctx leaf | return none
    if isScalar != allowScalar then return none
    for (offE, hOff) in (← resolveAddrDiff? addrExpr base allowCtx) do
      let sumE ← mkAppM ``HAdd.hAdd #[offE, wBytes]
      let some hBnd ← proveNatProp? (← mkAppM ``LE.le #[sumE, mkByteListLen bs]) 15000 | continue
      let (resVal, hDec) ← do
        if isW8 then
          if let some hLt ← proveNatProp? (← mkAppM ``LT.lt #[offE, mkByteListLen bs]) 10000 then
            let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
            let bsTy := mkApp (mkConst ``List [Level.zero]) bv8
            let inst := mkApp (mkConst ``List.instGetElemNatLtLength [Level.zero]) bv8
            let bE ← mkAppOptM ``GetElem.getElem
              #[some bsTy, some (mkConst ``Nat), some bv8, none, some inst, some bs, some offE, some hLt]
            let rv := mkApp2 (mkConst ``Val.int) (mkConst ``W.w8) bE
            let hd := mkApp3 (mkConst ``decodeLE_w8_slice_getElem) bs offE hLt
            pure (rv, hd)
          else
            let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
            let sl := mkApp3 (mkConst ``List.take [Level.zero]) bv8 wBytes
              (mkApp3 (mkConst ``List.drop [Level.zero]) bv8 offE bs)
            normDecodeLE memW sl
        else
          let sliceLem? := match memWW.constName? with
            | some ``MemW.w16 => some (``W.w16, ``AsmCore.word16OfBytesLE, ``ProofLib.Core.V5.val_decodeLE_w16_slice, false)
            | some ``MemW.w32 => some (``W.w32, ``AsmCore.word32OfBytesLE, ``ProofLib.Core.V5.val_decodeLE_w32_slice, false)
            | some ``MemW.w64 => some (``W.w64, ``AsmCore.word64OfBytesLE, ``ProofLib.Core.V5.val_decodeLE_w64_slice, false)
            | some ``MemW.w128 => some (``W.w64, ``AsmCore.word128OfBytesLE, ``ProofLib.Core.V5.val_decodeLE_w128_slice, true)
            | _ => none
          if let some (wNm, wordFn, sLem, isV128) := sliceLem? then
            let stS ← saveState
            try
              let wE := mkApp2 (mkConst wordFn) bs offE
              let rv := if isV128 then mkApp (mkConst ``Val.v128) wE
                        else mkApp2 (mkConst ``Val.int) (mkConst wNm) wE
              let hd ← mkAppOptM sLem #[some bs, some offE]
              pure (rv, hd)
            catch _ =>
              restoreState stS
              let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
              let sl := mkApp3 (mkConst ``List.take [Level.zero]) bv8 wBytes
                (mkApp3 (mkConst ``List.drop [Level.zero]) bv8 offE bs)
              normDecodeLE memW sl
          else
            let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
            let sl := mkApp3 (mkConst ``List.take [Level.zero]) bv8 wBytes
              (mkApp3 (mkConst ``List.drop [Level.zero]) bv8 offE bs)
            normDecodeLE memW sl
      let hAddr ← mkEqTrans hGetAs64 hOff
      let envSrc := if isP then Δp else Δs
      let some (_, rem, hpull) ← pullEnvNameCtx? ctx envSrc nm | continue
      let lem := if isP then ``envs_wpOps_load_slice_pers else ``envs_wpOps_load_slice_spatial
      let prf ← if isP then
        mkAppOptM lem #[some ctx.propTy, some arch, some envCtx, some cfg, some ab, some onExit,
          some Δp, some rem, some Δs, some memW, some addrVar, some rest, some env, some k,
          some base, some dq, some bs, some offE, some resVal, some hpull, some hAddr, some hBnd, some hDec]
      else
        mkAppOptM lem #[some ctx.propTy, some arch, some envCtx, some cfg, some ab, some onExit,
          some Δp, some Δs, some rem, some memW, some addrVar, some rest, some env, some k,
          some base, some dq, some bs, some offE, some resVal, some hpull, some hAddr, some hBnd, some hDec]
      if let some (some g') ← applyExactOrOne? g prf false then
        return some (← canonIpmGoal g')
    return none
  for allowCtx in #[false, true] do
    for (nm, lf) in pLeaves do
      if let some g' ← tryExact allowCtx true nm lf then return some g'
    for (nm, lf) in sLeaves do
      if let some g' ← tryExact allowCtx false nm lf then return some g'
  for allowCtx in #[false, true] do
    for (nm, lf) in pLeaves do
      if let some g' ← trySlice allowCtx false true nm lf then return some g'
    for (nm, lf) in sLeaves do
      if let some g' ← trySlice allowCtx false false nm lf then return some g'
  -- Fallback: sub-word load from a wider typed scalar alias (e.g. `w8`/`w32` from `ptsToU64`).
  for allowCtx in #[false, true] do
    for (nm, lf) in pLeaves do
      if let some g' ← trySlice allowCtx true true nm lf then return some g'
    for (nm, lf) in sLeaves do
      if let some g' ← trySlice allowCtx true false nm lf then return some g'
  return none

/-- Native-IPM `Op.load` from an exact or prefix `ptsToUninit` leaf (e.g. padded struct copies),
    introducing inaccessible `bs` / `hbs` binders and normalizing `Val.decodeLE w bs`. -/
def v5StepLoadUninit? (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let some (ctx, Δp, Δs, Q0) ← parseEnvsEntailsCtx? (← instantiateMVars (← g.getType))
    | return none
  let Q ← whnfR (← instantiateMVars Q0)
  let some wa := matchApp? Q ``wpOps 10 | return none
  if !(← whnfR wa[2]!).isConstOf ``LeakModel.erased then return none
  let some (opHead, rest) ← ProofLib.V4.Tactics.matchOpCons? wa[7]! | return none
  let some la := matchApp? (← whnfR opHead) ``Op.load 2 | return none
  let (arch, envCtx, cfg, ab, onExit, env, k) :=
    (wa[1]!, wa[3]!, wa[4]!, wa[5]!, wa[6]!, wa[8]!, wa[9]!)
  let (memW, addrVar) := (la[0]!, la[1]!)
  let memWW ← whnfR memW
  let some wN := evalFastNat? (mkApp (mkConst ``MemW.bytes) memWW) | return none
  let wLenE := mkNatLit wN
  let (addrExpr, hGetAs64) ← evalEnvGetAs64 env addrVar
  let sLeaves ← envLeaves Δs
  let finishUninit (g1 : MVarId) : MetaM MVarId := do
    let (bsFv, g2) ← g1.intro (← mkFreshUserName `bs)
    let (_, g3) ← g2.intro (← mkFreshUserName `hbs)
    let g4 ← g3.withContext do
      let rawDec := mkApp2 (mkConst ``Val.decodeLE) memW (mkFVar bsFv)
      let (resVal, hDec) ← normDecodeLE memW (mkFVar bsFv)
      if resVal == rawDec then return g3
      let some (_, dp3, ds3, _) ← parseEnvsEntailsCtx? (← instantiateMVars (← g3.getType))
        | return g3
      let prf ← mkAppOptM ``envs_wpOps_env_head_eq
        #[some ctx.propTy, some arch, some envCtx, some cfg, some ab, some onExit,
          some dp3, some ds3, some rest, some rawDec, some resVal, some env, some k, some hDec]
      match ← applyExactOrOne? g3 prf false with
      | some (some gn) => return gn
      | _ => return g3
    canonIpmGoal g4
  for allowCtx in #[false, true] do
    for (nm, leaf) in sLeaves do
      let some (.uninit uAddr uLen) ← matchMemAtom? ctx leaf | continue
      let some hEq ← proveBv64Eq? addrExpr uAddr allowCtx 6000 | continue
      let hAddr ← mkEqTrans hGetAs64 hEq
      let hWLen ← mkEqRefl wLenE
      if let some hLen ← proveNatProp? (← mkEq uLen wLenE) 8000 then
        let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δs nm | continue
        let prf ← mkAppOptM ``envs_wpOps_load_uninit_spatial
          #[some ctx.propTy, some arch, some envCtx, some cfg, some ab, some onExit,
            some (mkStrLit nm), some Δp, some Δs, some rem, some memW, some addrVar,
            some rest, some env, some k, some uAddr, some uLen, some wLenE,
            some hpull, some hAddr, some hWLen, some hLen]
        if let some (some g1) ← applyExactOrOne? g prf false then
          return some (← finishUninit g1)
      else if let some hBnd ← proveNatProp? (← mkAppM ``LE.le #[wLenE, uLen]) 8000 then
        let remLenE ← mkNatSubSmart uLen wLenE
        let rawSub ← mkAppM ``HSub.hSub #[uLen, wLenE]
        let some hRem ← proveNatProp? (← mkEq rawSub remLenE) 8000 | continue
        let rawARem ← mkBv64Add uAddr (mkBv64OfNat wLenE)
        let (aRem, hARem) ← canonizeAddr rawARem
        let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δs nm | continue
        let nmRem ← freshName Δp Δs nm
        let prf ← mkAppOptM ``envs_wpOps_load_uninit_prefix_spatial
          #[some ctx.propTy, some arch, some envCtx, some cfg, some ab, some onExit,
            some (mkStrLit nm), some (mkStrLit nmRem), some Δp, some Δs, some rem,
            some memW, some addrVar, some rest, some env, some k, some uAddr, some aRem,
            some uLen, some wLenE, some remLenE, some hpull, some hAddr, some hWLen,
            some hBnd, some hRem, some hARem]
        if let some (some g1) ← applyExactOrOne? g prf false then
          return some (← finishUninit g1)
  return none

/-- Native-IPM `Op.load` step with on-demand `@[sl_pers]`/`@[sl_split]`/`@[sl_unfold]` opening. -/
def v5StepLoad? (g : MVarId) (extraUnfolds : Array Name := #[]) (openDepth : Nat := 3) :
    MetaM (Option MVarId) := do
  if let some g' ← v5StepLoadDirect? g then return some g'
  let info? ← g.withContext do
    let some (ctx, Δp, Δs, Q0) ← parseEnvsEntailsCtx? (← instantiateMVars (← g.getType))
      | return none
    let Q ← whnfR (← instantiateMVars Q0)
    let some wa := matchApp? Q ``wpOps 10 | return none
    if !(← whnfR wa[2]!).isConstOf ``LeakModel.erased then return none
    let some (opHead, _) ← ProofLib.V4.Tactics.matchOpCons? wa[7]! | return none
    let some la := matchApp? (← whnfR opHead) ``Op.load 2 | return none
    let (addrExpr, _) ← evalEnvGetAs64 wa[8]! la[1]!
    return some (ctx, Δp, Δs, Q0, addrExpr)
  let some (ctx, Δp, Δs, Q0, addrExpr) := info? | return none
  withSpeculativeOpen? ctx g Δp Δs Q0 addrExpr extraUnfolds openDepth v5StepLoadDirect?

/-- Direct (no struct-opening) native-IPM `Op.store` step, normalizing `Val.encodeLE` immediately. -/
private def v5StepStoreDirect? (g : MVarId) (extraUnfolds : Array Name := #[]) :
    MetaM (Option MVarId) := g.withContext do
  let some (ctx, Δp, Δs, Q0) ← parseEnvsEntailsCtx? (← instantiateMVars (← g.getType))
    | return none
  let Q ← whnfR (← instantiateMVars Q0)
  let some wa := matchApp? Q ``wpOps 10 | return none
  if !(← whnfR wa[2]!).isConstOf ``LeakModel.erased then return none
  let some (opHead, rest) ← ProofLib.V4.Tactics.matchOpCons? wa[7]! | return none
  let some sa := matchApp? (← whnfR opHead) ``Op.store 3 | return none
  let (arch, envCtx, cfg, ab, onExit, env, k) :=
    (wa[1]!, wa[3]!, wa[4]!, wa[5]!, wa[6]!, wa[8]!, wa[9]!)
  let (memW, addrVar, valVar) := (sa[0]!, sa[1]!, sa[2]!)
  let (addrExpr, hGetAs64) ← evalEnvGetAs64 env addrVar
  let (rawVal, hGetVal) ← evalEnvGetPf env valVar
  let (newBs, hEncNorm) ← normEncodeLE memW rawVal
  let hEnc ← mkEqTrans (← mkCongrArg (mkApp (mkConst ``Val.encodeLE) memW) hGetVal) hEncNorm
  let wBytes := mkApp (mkConst ``MemW.bytes) memW
  let some wN := evalFastNat? wBytes | return none
  let wLenE := mkNatLit wN
  let isW8 := (← whnfR memW).isConstOf ``MemW.w8
  let sLeaves ← envLeaves Δs
  -- 1. Fast in-place exact `ptsTo _ .full _` update (preserves leaf name & canonical address!).
  for allowCtx in #[false, true] do
    for (nm, leaf) in sLeaves do
      let some (.ptsTo pAddr dq oldBs _) ← matchMemAtom? ctx leaf | continue
      if !(← isDfracFull dq) then continue
      let some hEq ← proveBv64Eq? addrExpr pAddr allowCtx 6000 | continue
      let some hOldLen ← proveNatProp? (← mkEq (mkByteListLen oldBs) wLenE) 10000 | continue
      let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δs nm | continue
      let hAddr ← mkEqTrans hGetAs64 hEq
      let prf ← mkAppOptM ``envs_wpOps_store_full_spatial
        #[some ctx.propTy, some arch, some envCtx, some cfg, some ab, some onExit,
          some (mkStrLit nm), some Δp, some Δs, some rem, some memW, some addrVar, some valVar,
          some rest, some env, some k, some pAddr, some oldBs, some newBs,
          some hpull, some hAddr, some hOldLen, some hEnc]
      if let some (some g') ← applyExactOrOne? g prf false then
        return some (← canonIpmGoal g')
  -- 2. In-place whole-buffer slice store into a larger non-scalar `ptsTo base .full bs`.
  for allowCtx in #[false, true] do
    for (nm, leaf) in sLeaves do
      let some (.ptsTo base dq oldBs isScalar) ← matchMemAtom? ctx leaf | continue
      if isScalar || !(← isDfracFull dq) then continue
      for (offE, hOff) in (← resolveAddrDiff? addrExpr base allowCtx) do
        if isW8 && newBs.isAppOfArity ``List.cons 3 then
          let b := newBs.getArg! 1
          let some hLt ← proveNatProp? (← mkAppM ``LT.lt #[offE, mkByteListLen oldBs]) 15000 | continue
          let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δs nm | continue
          let hAddr ← mkEqTrans hGetAs64 hOff
          let prf ← mkAppOptM ``envs_wpOps_store_slice_u8_spatial
            #[some ctx.propTy, some arch, some envCtx, some cfg, some ab, some onExit,
              some (mkStrLit nm), some Δp, some Δs, some rem, some addrVar, some valVar,
              some rest, some env, some k, some base, some oldBs, some offE, some b,
              some hpull, some hAddr, some hLt, some hEnc]
          if let some (some g') ← applyExactOrOne? g prf false then
            return some (← canonIpmGoal g')
        else
          let sumE ← mkAppM ``HAdd.hAdd #[offE, wLenE]
          let some hBnd ← proveNatProp? (← mkAppM ``LE.le #[sumE, mkByteListLen oldBs]) 12000 | continue
          let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δs nm | continue
          let hAddr ← mkEqTrans hGetAs64 hOff
          let prf ← mkAppOptM ``envs_wpOps_store_writeSlice_spatial
            #[some ctx.propTy, some arch, some envCtx, some cfg, some ab, some onExit,
              some (mkStrLit nm), some Δp, some Δs, some rem, some memW, some addrVar, some valVar,
              some rest, some env, some k, some base, some oldBs, some newBs, some offE,
              some hpull, some hAddr, some hEnc, some hBnd]
          if let some (some g') ← applyExactOrOne? g prf false then
            return some (← canonIpmGoal g')
  -- 3. General `ptsToUninit` carve / reclaim / multi-chunk coalesce / struct-open store via Diaframe!
  let st ← saveState
  let (canonA, hCanon) ← canonizeAddr addrExpr
  let hAddr ← mkEqTrans hGetAs64 hCanon
  let hWLen ← mkEqRefl wLenE
  let prf ← mkAppOptM ``envs_wpOps_store_uninit_wand
    #[some ctx.propTy, some arch, some envCtx, some cfg, some ab, some onExit,
      some Δp, some Δs, some memW, some addrVar, some valVar, some rest, some env, some k,
      some canonA, some newBs, some wLenE, some hAddr, some hWLen, some hEnc]
  if let some (some gWand) ← applyExactOrOne? g prf false then
    let slCfg : SlConfig := {
      allowBupd := true, peelExists := false, allowBacktrack := false,
      introWands := false, maxRhsDepth := 0, maxLhsDepth := 3,
      fastPure := true, extraUnfolds := extraUnfolds
    }
    let res ← slAbductCore gWand slCfg #[] #[] (unpackFirst := false)
    if res.pureGoals.isEmpty && res.witnessGoals.isEmpty then
      if let some gr := res.ipmGoal? then
        if let some gCont ← stripSlCont? gr then
          let ok? ← gCont.withContext do
            let some (c2, dp2, ds2, _, qw) ← parseSlGoal? gCont | return none
            let some (qa, qb) := c2.isSepImp? qw | return none
            let nm ← freshName dp2 ds2 "hm"
            let wPrf := c2.mkApp ``EnvsEntails.wand_intro_spatial #[mkStrLit nm, dp2, ds2, qa, qb]
            let some (some gIn) ← applyExactOrOne? gCont wPrf false | return none
            return some (← canonIpmGoal gIn)
          if let some gIn := ok? then return some gIn
  restoreState st
  return none

/-- Native-IPM `Op.store` step. -/
def v5StepStore? (g : MVarId) (extraUnfolds : Array Name := #[]) : MetaM (Option MVarId) :=
  v5StepStoreDirect? g extraUnfolds

/-! ## 4. `CallSpec` / `V4CallSpec` Normalization & Return-Value Unpacking -/

/-- Unfold a local `let`-bound `FVar` or a single global definition step on a `CallSpec` /
    `V4CallSpec` expression. -/
private def unfoldSpecOnce? (e : Expr) : MetaM (Option Expr) := do
  let eC := stripHeadLets e.consumeMData
  if eC != e.consumeMData then return some eC
  let fn := eC.getAppFn.consumeMData
  if let .fvar fv := fn then
    if let some d := (← getLCtx).find? fv then
      if let some v := d.value? then
        return some (Expr.beta v eC.getAppArgs)
  if let some e' ← unfoldDefinition? eC then return some e'
  let eR ← whnfR eC
  if eR != eC then return some eR
  return none

/-- Return `true` when `nm` is a call-spec structure (`V4CallSpec`/`CallSpec`/`GenericCallSpec`/
    `MidSpec`/`AbiSpec`). -/
private def isCallSpecStructName (nm : Name) : Bool :=
  let s := nm.toString
  nm == ``V4CallSpec || s.endsWith ".CallSpec" || s.endsWith ".GenericCallSpec" ||
  s.endsWith ".MidSpec" || s.endsWith ".AbiSpec"

/-- Head-unfold `V4CallSpec.pre`/`post`, `CallSpec.pre`/`post`, and registered wrapper constants
    without unfolding user `SepProp` ownership predicates, turning user named projections
    (`u.Heap`, `u.Block`) into raw `Expr.proj` (`u.3`, `u.5`), or reducing symbolic
    `matchGprList n rets k`. Also descends into top-level `∗` (e.g. `V4CallSpec.withTailAlloca`). -/
private partial def whnfCallSpecHead (e : Expr) (unfoldSet : Array Name)
    (matchGprNames : Array Name) (fuel : Nat := 24) (inConj : Bool := false) : MetaM Expr := do
  if fuel == 0 then return e
  let e0 := stripHeadLets (← instantiateMVars e)
  let fn := e0.getAppFn.consumeMData
  let args := e0.getAppArgs
  -- Case 1: `.pre` / `.post` projection of a `V4CallSpec` or `CallSpec` (or `Expr.proj`).
  if let some nm := fn.constName? then
    let s := nm.toString
    if (nm == ``V4CallSpec.pre && args.size >= 2) ||
       (nm == ``V4CallSpec.post && args.size >= 2) then
      let specE := args[1]!.consumeMData
      if specE.isAppOfArity ``V4CallSpec.mk 4 then
        let field := if nm == ``V4CallSpec.pre then specE.getArg! 2 else specE.getArg! 3
        let next := Expr.beta field (args.extract 2 args.size)
        return ← whnfCallSpecHead next unfoldSet matchGprNames (fuel - 1)
      if let some spec' ← unfoldSpecOnce? specE then
        let next := mkAppN fn (args.set! 1 spec')
        return ← whnfCallSpecHead next unfoldSet matchGprNames (fuel - 1)
    if (s.endsWith ".CallSpec.pre" || s.endsWith ".CallSpec.post" ||
        s.endsWith ".GenericCallSpec.pre" || s.endsWith ".GenericCallSpec.post") && args.size >= 1 then
      -- Find the `CallSpec` struct argument (last before `argVals` / `retVals`).
      let idx := if s.endsWith ".post" then
        (if args.size >= 3 then args.size - 3 else 0)
      else
        (if args.size >= 2 then args.size - 2 else 0)
      let specE := args[idx]!.consumeMData
      if specE.getAppFn.constName?.any (fun c => c.toString.endsWith ".mk") then
        let red ← whnfR e0
        if red != e0 then
          return ← whnfCallSpecHead red unfoldSet matchGprNames (fuel - 1)
      if let some spec' ← unfoldSpecOnce? specE then
        let next := mkAppN fn (args.set! idx spec')
        return ← whnfCallSpecHead next unfoldSet matchGprNames (fuel - 1)
    -- Case 1b: descend into top-level `∗` (e.g. `(|==> allocaRes ...) ∗ callee.pre args` from
    -- `V4CallSpec.withTailAlloca`) so nested `callee.pre` / `matchGprList` still normalize.
    if (nm == ``IpmLogic.sepConj && args.size == 4) ||
       (s.endsWith ".sepConj" && args.size == 2) then
      let iL := args.size - 2
      let iR := args.size - 1
      let a' ← whnfCallSpecHead args[iL]! unfoldSet matchGprNames (fuel - 1) true
      let b' ← whnfCallSpecHead args[iR]! unfoldSet matchGprNames (fuel - 1) true
      if a' == args[iL]! && b' == args[iR]! then return e0
      return mkAppN fn ((args.set! iL a').set! iR b')
    -- Case 2: `matchGprList n vals k` — only reduce when `vals` is a concrete `cons`/`nil`!
    if matchGprNames.contains nm && args.size == 3 then
      let vals := (← whnfR args[1]!).consumeMData
      if vals.isAppOfArity ``List.nil 1 || vals.isAppOfArity ``List.cons 3 then
        if let some e' ← unfoldDefinition? e0 then
          let e'' ← whnfR e'
          if e'' != e0 then
            return ← whnfCallSpecHead e'' unfoldSet matchGprNames (fuel - 1)
      return e0
    -- Case 3: registered wrapper constant (`V4CallSpec.ofCallSpec*`, `mkV4GprSpec`, `CallSpec.fn*`,
    -- `CallSpec.sret*`, `V4CallSpec.withTailAlloca`, or user `@[sl_call_unfold]`).
    if unfoldSet.contains nm then
      if let some e' ← unfoldDefinition? e0 then
        return ← whnfCallSpecHead e' unfoldSet matchGprNames (fuel - 1)
  -- Case 4: `Expr.proj` on `V4CallSpec` / `CallSpec` / `MidSpec` / `AbiSpec`.
  if let .proj sName _ structE := fn then
    if isCallSpecStructName sName then
      if let some s' ← unfoldSpecOnce? structE then
        let next := mkAppN (fn.updateProj! s') args
        return ← whnfCallSpecHead next unfoldSet matchGprNames (fuel - 1)
  -- Case 5: beta/iota on reducible head (e.g. `match [.int .w64 x] with ...`).
  -- Inside a `∗`-conjunct (`inConj = true`), avoid unfolding arbitrary user `abbrev` predicates
  -- so their head constants stay aligned with spatial context leaves.
  if e0.isHeadBetaTarget then
    return ← whnfCallSpecHead e0.headBeta unfoldSet matchGprNames (fuel - 1) inConj
  if inConj then
    if let some nm := fn.constName? then
      let allowWhnf ← do
        if nm == ``ite || nm == ``dite then pure true
        else if nm.isStr && (nm.getString! == "casesOn" || nm.getString! == "rec") then pure true
        else if isCallSpecStructName nm.getPrefix then pure true
        else isMatcher nm
      if !allowWhnf then return e0
  let eR ← whnfR e0
  if eR != e0 then
    -- Preserve named user projections if `whnfR` only turned `S.f x` into `x.idx`.
    if fn.isConst && eR.getAppFn.consumeMData.isProj then
      if let .proj sName _ _ := eR.getAppFn.consumeMData then
        if !isCallSpecStructName sName then return e0
    return ← whnfCallSpecHead eR unfoldSet matchGprNames (fuel - 1) inConj
  return e0

/-- Collect all registered `CallSpec` unfold constants and `matchGprList` names. -/
private def getCallNormConfig : CoreM (Array Name × Array Name × Array (Nat × Name) × Array Name) := do
  let entries ← getCallNormEntries
  let st ← getSlHintState
  let mut unfolds := st.callUnfolds
  let mut mgNames : Array Name := #[]
  let mut mgElims : Array (Nat × Name) := #[]
  let mut mgMaps : Array Name := #[]
  for e in entries do
    for c in e.unfoldConsts do
      if !unfolds.contains c then unfolds := unfolds.push c
    if let some m := e.matchGprListName? then
      if !mgNames.contains m then mgNames := mgNames.push m
    mgElims := mgElims ++ e.matchGprElims
    if let some mp := e.matchGprMapEq? then
      mgMaps := mgMaps.push mp
  return (unfolds, mgNames, mgElims, mgMaps)

/-- Normalize a `spec.pre argVals` or `spec.post argVals rets` expression into `(e', h : e = e')`,
    reducing `V4CallSpec`/`CallSpec` wrappers, `List.map`, `CallSpec.a64`, `listGetD`, `valToAbiVal`,
    and `AbiVal.as64` without unfolding `SepProp` ownership predicates. -/
private def normCallSpecExpr (e : Expr) : MetaM (Expr × Expr) := do
  let (unfolds, mgNames, _, mgMaps) ← getCallNormConfig
  let e1 ← whnfCallSpecHead e unfolds mgNames
  -- Handle `matchGprList n (xs.map (Val.int .w64)) k` if present.
  let mut cur := e1
  let mut hCur ← mkEqRefl e1
  if let some nm := cur.consumeMData.getAppFn.constName? then
    if mgNames.contains nm && cur.getAppNumArgs == 3 then
      let nE := cur.getArg! 0
      let vsE := cur.getArg! 1
      let kE := cur.getArg! 2
      if vsE.consumeMData.isAppOfArity ``List.map 4 then
        let xsE := vsE.consumeMData.getArg! 3
        let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
        let lenTy ← mkEq (mkApp2 (mkConst ``List.length [Level.zero]) bv64 xsE) nE
        if let some hLen ← proveNatProp? lenTy 10000 then
          for mp in mgMaps do
            let st ← saveState
            try
              let hEq ← mkAppOptM mp #[some nE, some xsE, some hLen, some kE]
              let next := Expr.beta kE #[xsE]
              if ← isDefEq (← inferType hEq) (← mkEq cur next) then
                cur ← whnfCallSpecHead next unfolds mgNames
                hCur ← mkEqTrans hCur hEq
                break
              restoreState st
            catch _ => restoreState st
  -- Fast `O(1)`-indexed `Meta.simp` reduction using the pre-built `sl_call_simp` extension plus any
  -- module-local `@[sl_call_unfold]` constants (skipping `Meta.simp` entirely on plain leaves).
  let needsCallSimp (x : Expr) : Bool :=
    (x.find? fun sub =>
      match sub with
      | .letE .. => true
      | .app f _ => f.consumeMData.isLambda
      | .const nm _ =>
        nm == ``List.map || nm == ``List.getD || nm == ``GetElem?.getElem? ||
        nm == ``Option.getD || nm == ``List.reverse || nm == ``List.reverseAux ||
        nm == ``ProofLib.V4.envGetList || nm == ``ProofLib.V4.envGet ||
        nm == ``ProofLib.V4.V4Arch.symAddr ||
        nm.toString.endsWith ".regsOfVals" ||
        unfolds.contains nm
      | _ => false).isSome
  if !needsCallSimp cur then
    if ← isDefEq (← inferType hCur) (← mkEq e cur) then
      return (cur, hCur)
    return (e, ← mkEqRefl e)
  let baseThms ← match ← getSimpExtension? `sl_call_simp with
    | some ext => ext.getTheorems
    | none => pure {}
  let st ← getSlHintState
  let mut extraThms : SimpTheorems := {}
  let mut hasExtra := false
  let env ← getEnv
  -- Unfold `envGet`/`envGetList`, registered `CallNormEntry` definitions (theorems live in
  -- `sl_call_simp`), and module-local `@[sl_call_unfold]` declarations.
  for d in #[``ProofLib.V4.envGetList, ``ProofLib.V4.envGet] ++ unfolds do
    if !mgNames.contains d && env.contains d then
      if let some ci := env.find? d then
        if ci.isDefinition then
          extraThms ← try extraThms.addDeclToUnfold d catch _ => pure extraThms
          hasExtra := true
        else if st.callUnfolds.contains d then
          extraThms ← try extraThms.addConst d catch _ => pure extraThms
          hasExtra := true
  let simpThmArr := if hasExtra then #[baseThms, extraThms] else #[baseThms]
  let simpCtx ← Simp.mkContext
    (config := { zeta := true, beta := true, iota := true, dsimp := true, maxSteps := 2000 })
    (simpTheorems := simpThmArr)
    (congrTheorems := ← Meta.getSimpCongrTheorems)
  let mut finalE := cur
  let mut hTotal := hCur
  for _ in [:2] do
    let (res, _) ← try Meta.simp finalE simpCtx catch _ => pure ({ expr := finalE }, {})
    let hSimp ← res.getProof
    let nextE ← whnfCallSpecHead res.expr unfolds mgNames 12
    hTotal ← mkEqTrans hTotal hSimp
    let changedByWhnf := nextE != res.expr
    finalE := nextE
    if !changedByWhnf || !needsCallSimp finalE then break
  -- Note: `e ≡ e1` and `res.expr ≡ nextE` definitionally!
  if ← isDefEq (← inferType hTotal) (← mkEq e finalE) then
    return (finalE, hTotal)
  return (cur, hCur)

/-- Reduce a concrete `[v₀, ..., vₖ₋₁].reverse ++ tail` in a `wpOps` goal's `env` argument
    without unfolding `tail`. -/
private def reduceWpOpsEnvRevAppend (g : MVarId) : MetaM MVarId := g.withContext do
  let some (ctx, Δp, Δs, Q0) ← parseEnvsEntailsCtx? (← instantiateMVars (← g.getType))
    | return g
  let Q := (← instantiateMVars Q0).consumeMData
  let some wa := matchApp? Q ``wpOps 10 | return g
  let envE := wa[8]!.consumeMData
  let some (lhs, rhs) :=
    if envE.isAppOfArity ``HAppend.hAppend 6 then some (envE.getArg! 4, envE.getArg! 5)
    else if envE.isAppOfArity ``List.append 3 then some (envE.getArg! 1, envE.getArg! 2)
    else none
    | return g
  let lhsC := lhs.consumeMData
  if !lhsC.isAppOfArity ``List.reverse 2 then return g
  let (elems, tail?) ← unpackListPrefix (lhsC.getArg! 1)
  if tail?.isSome then return g
  let newEnv := packListPrefix (mkConst ``Val) elems.reverse (some rhs)
  let newQ := mkAppN Q.getAppFn (wa.set! 8 newEnv)
  let newTy := ctx.mkEnvsEntails Δp Δs newQ
  let st ← saveState
  try
    g.replaceTargetDefEq newTy
  catch _ =>
    restoreState st
    return g

/-- Find a hypothesis `h : rets = rhs` or `rhs = rets` in `LCtx` (where `rhs` does not contain
    `rets`) and extract any `BitVec 64` / `BitVec 128` return-value `FVarId`s inside `rhs`. -/
private def findRetsEqHyp? (retsFv : FVarId) : MetaM (Option (FVarId × Bool × Array FVarId)) := do
  let retsE := mkFVar retsFv
  for decl in (← getLCtx) do
    if decl.isImplementationDetail then continue
    let ty := (← instantiateMVars decl.type).consumeMData
    let some (_, l0, r0) := ty.eq? | continue
    let l := l0.consumeMData
    let r := r0.consumeMData
    let matchSide (sym : Bool) (other : Expr) : MetaM (Option (FVarId × Bool × Array FVarId)) := do
      if other.containsFVar retsFv then return none
      let (elems, tail?) ← unpackListPrefix other
      if tail?.isSome then return some (decl.fvarId, sym, #[])
      let mut rfvs : Array FVarId := #[]
      for el in elems do
        let elC := el.consumeMData
        if elC.isAppOfArity ``Val.int 2 && (elC.getArg! 1).consumeMData.isFVar then
          rfvs := rfvs.push (elC.getArg! 1).consumeMData.fvarId!
        else if elC.isAppOfArity ``Val.v128 1 && (elC.getArg! 0).consumeMData.isFVar then
          rfvs := rfvs.push (elC.getArg! 0).consumeMData.fvarId!
        else if elC.isAppOfArity ``Val.bool 1 && (elC.getArg! 0).consumeMData.isFVar then
          rfvs := rfvs.push (elC.getArg! 0).consumeMData.fvarId!
      return some (decl.fvarId, sym, rfvs)
    if l == retsE then
      if let some res ← matchSide false r then return some res
    if r == retsE then
      if let some res ← matchSide true l then return some res
  return none

/-- Unpack the post-call continuation goal `g : EnvsEntails Δp Δs (∀ₛ rets, post rets -∗ K rets)`
    (after `stripSlCont?`), normalizing `post`, eliminating `matchGprList` (or `rets = [...]`),
    substituting `rets`, reducing `rets.reverse ++ env`, renaming return binders, and unpacking
    `post` into `Δs`/`LCtx`. -/
private def unpackCallCont (gCont : MVarId) (retNames : Array (Option Name)) :
    MetaM (List MVarId) := gCont.withContext do
  let some (ctx, Δp, Δs, _, qCont) ← parseSlGoal? gCont | return [gCont]
  let oldNames := (← envLeaves Δs).map (·.1)
  let postNm ← freshName Δp Δs "hpost"
  let some (_, _, Φ) := ctx.isSepForall? qCont | return [gCont]
  let some (postFn, kFn) ← lambdaBoundedTelescope Φ 1 (fun xs body => do
      let some (a, b) := ctx.isSepImp? (stripHeadLets body) | return none
      return some (← mkLambdaFVars xs a, ← mkLambdaFVars xs b))
    | return [gCont]
  let prf := ctx.mkApp ``envs_intro_call_cont #[mkStrLit postNm, Δp, Δs, postFn, kFn]
  let some (some gForall) ← applyExactOrOne? gCont prf false | return [gCont]
  let (retsFv, g1) ← gForall.intro `rets
  let g1 ← normIpmGoal g1
  -- Normalize `post` leaf and eliminate `matchGprList n rets k` if applicable.
  let (_, mgNames, mgElims, _) ← getCallNormConfig
  let g2 ← g1.withContext do
    let some (c1, dp1, ds1, q1) ← parseEnvsEntailsCtx? (← g1.getType) | return g1
    let some (pLeaf, rem, hpull) ← pullEnvNameCtx? c1 ds1 postNm | return g1
    let (pNorm, hEq) ← normCallSpecExpr pLeaf
    let mut curG := g1
    let mut curP := pLeaf
    if pNorm != pLeaf then
      let he := c1.mkEntailsOfEq pLeaf pNorm hEq
      let ep := c1.mkApp ``EnvsEntails.elim_spatial_entails
        #[mkStrLit postNm, dp1, ds1, rem, pLeaf, pNorm, q1, hpull, he]
      if let some (some gn) ← applyExactOrOne? g1 ep false then
        curG ← normIpmGoal gn
        curP := pNorm
    -- Check `matchGprList n rets k`.
    let pC := curP.consumeMData
    if let some nm := pC.getAppFn.constName? then
      if mgNames.contains nm && pC.getAppNumArgs == 3 then
        if let some n := evalFastNat? (pC.getArg! 0) then
          if let some (_, elimLem) := mgElims.find? (·.1 == n) then
            let stE ← saveState
            try
              let some (c2, dp2, ds2, q2) ← curG.withContext do parseEnvsEntailsCtx? (← curG.getType)
                | return curG
              let some (_, rem2, hp2) ← pullEnvNameCtx? c2 ds2 postNm | return curG
              let hElim ← mkAppOptM elimLem #[some (pC.getArg! 1), some (pC.getArg! 2)]
              let some (_, rhsE, _) ← parseEntailsOrBupd? c2 (← inferType hElim) | return curG
              let (rhsNorm, hRhsEq) ← normCallSpecExpr rhsE
              let he := if rhsNorm == rhsE then hElim
                        else c2.mkEntailsTrans curP rhsE rhsNorm hElim (c2.mkEntailsOfEq rhsE rhsNorm hRhsEq)
              let ep := c2.mkApp ``EnvsEntails.elim_spatial_entails
                #[mkStrLit postNm, dp2, ds2, rem2, curP, rhsNorm, q2, hp2, he]
              if let some (some ge) ← applyExactOrOne? curG ep false then
                curG ← normIpmGoal ge
              else restoreState stE
            catch _ => restoreState stE
    return curG
  -- Unpack `∃ₛ`, `⌜φ⌝`, `∗`, `emp` from `hpost`!
  let some g3 ← unpackIpmCtxCore g2 true | return []
  -- Substitute `rets = [...]` if exposed, and rename return-value `FVar`s.
  let (g4, didSubst) ← g3.withContext do
    if let some (hEqFv, sym, rfvs) ← findRetsEqHyp? retsFv then
      let mut gCur := g3
      for i in [:min retNames.size rfvs.size] do
        if let some nm := retNames[i]! then
          gCur ← gCur.rename rfvs[i]! nm
      let gSub ← match ← Lean.Meta.substCore? gCur hEqFv (symm := sym) with
        | some (_, gs) => pure gs
        | none => pure gCur
      return (gSub, true)
    return (g3, false)
  let g5 ← if didSubst then
    let gR ← reduceWpOpsEnvRevAppend g4
    -- Re-normalize any `CallSpec.post` / `V4CallSpec.ofCallSpec` / `CallSpec.a64` in newly added
    -- postcondition leaves now that `rets` is concrete, then unpack again.
    let gRN ← gR.withContext do
      let some (_, _, ds0, _) ← parseEnvsEntailsCtx? (← gR.getType) | return gR
      let newNms := (← envLeaves ds0).filterMap fun (nm, _) =>
        if oldNames.contains nm then none else some nm
      let mut curG := gR
      for nm in newNms do
        curG ← curG.withContext do
          let some (cn, dpn, dsn, qn) ← parseEnvsEntailsCtx? (← curG.getType) | return curG
          let some (lf, rem, hp) ← pullEnvNameCtx? cn dsn nm | return curG
          let (lfN, hEq) ← normCallSpecExpr lf
          if lfN == lf then return curG
          let ep := cn.mkApp ``EnvsEntails.elim_spatial_entails
            #[mkStrLit nm, dpn, dsn, rem, lf, lfN, qn, hp, cn.mkEntailsOfEq lf lfN hEq]
          match ← applyExactOrOne? curG ep false with
          | some (some gn) => normIpmGoal gn
          | _ => return curG
      return curG
    match ← unpackIpmCtxCore gRN true with
    | none => return []
    | some gu => pure gu
  else
    -- Fallback: if user passed `=> r0` (single return) or `=> _` (void) on a custom `match rets`,
    -- try `cases rets` closing `⌜False⌝` branches!
    if retNames.size == 1 && retNames[0]!.isSome then
      let rNm := retNames[0]!.get!
      let stC ← saveState
      let res? ← tryRunTactic? g4 30000 do
        let g0 ← getMainGoal
        let sub1 ← g0.cases retsFv
        let mut live : List MVarId := []
        for s1 in sub1 do
          let gm := s1.mvarId
          if s1.fields.isEmpty then
            -- `nil`
            let gm' ← try gm.withContext do
              let some (c, dp, ds, q) ← parseEnvsEntailsCtx? (← gm.getType) | return gm
              let some (pl, rem, hp) ← pullEnvNameCtx? c ds postNm | return gm
              let (pn, heq) ← normCallSpecExpr pl
              let ep := c.mkApp ``EnvsEntails.elim_spatial_entails
                #[mkStrLit postNm, dp, ds, rem, pl, pn, q, hp, c.mkEntailsOfEq pl pn heq]
              match ← applyExactOrOne? gm ep false with | some (some x) => return x | _ => return gm
            catch _ => pure gm
            if let some u ← unpackIpmCtxCore gm' true then live := live ++ [u]
          else
            -- `r0 :: rs`
            let r0Fv := s1.fields[0]!.fvarId!
            let rsFv := s1.fields[1]!.fvarId!
            for s2 in (← gm.cases r0Fv) do
              let rsFv' := (s2.subst.apply (mkFVar rsFv)).fvarId!
              if s2.fields.size == 2 then
                -- `Val.int w x`
                let wFv := s2.fields[0]!.fvarId!
                let xFv := s2.fields[1]!.fvarId!
                for s3 in (← s2.mvarId.cases wFv) do
                  let rsFv'' := (s3.subst.apply (mkFVar rsFv')).fvarId!
                  let xFv' := (s3.subst.apply (mkFVar xFv)).fvarId!
                  for s4 in (← s3.mvarId.cases rsFv'') do
                    let gm4 ← s4.mvarId.withContext do
                      let some (c, dp, ds, q) ← parseEnvsEntailsCtx? (← s4.mvarId.getType) | return s4.mvarId
                      let some (pl, rem, hp) ← pullEnvNameCtx? c ds postNm | return s4.mvarId
                      let (pn, heq) ← normCallSpecExpr pl
                      let ep := c.mkApp ``EnvsEntails.elim_spatial_entails
                        #[mkStrLit postNm, dp, ds, rem, pl, pn, q, hp, c.mkEntailsOfEq pl pn heq]
                      match ← applyExactOrOne? s4.mvarId ep false with | some (some x) => return x | _ => return s4.mvarId
                    if let some u ← unpackIpmCtxCore gm4 true then
                      let u ← if s4.fields.isEmpty then
                        try u.rename (s4.subst.apply (mkFVar xFv')).fvarId! rNm catch _ => pure u
                      else pure u
                      live := live ++ [← reduceWpOpsEnvRevAppend u]
              else
                let gm2 ← s2.mvarId.withContext do
                  let some (c, dp, ds, q) ← parseEnvsEntailsCtx? (← s2.mvarId.getType) | return s2.mvarId
                  let some (pl, rem, hp) ← pullEnvNameCtx? c ds postNm | return s2.mvarId
                  let (pn, heq) ← normCallSpecExpr pl
                  let ep := c.mkApp ``EnvsEntails.elim_spatial_entails
                    #[mkStrLit postNm, dp, ds, rem, pl, pn, q, hp, c.mkEntailsOfEq pl pn heq]
                  match ← applyExactOrOne? s2.mvarId ep false with | some (some x) => return x | _ => return s2.mvarId
                if let some u ← unpackIpmCtxCore gm2 true then live := live ++ [u]
        if live.length <= 1 then setGoals live
        else throwError "multiple live return branches"
      match res? with
      | some [u] => pure u
      | some [] => return []
      | _ => restoreState stC; pure g4
    else pure g4
  return [← normIpmGoal g5]

/-! ## 5. Unified Native-IPM `v5_call!` -/

/-- Prove `P.fns sym = none` for an external call on `progArch` / `progArchN`. -/
private def proveFnsNone (P sym : Expr) : MetaM (Expr × List MVarId) := do
  let noneE := mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``MidFn)
  let ty ← mkEq (mkApp2 (mkConst ``MidProg.fns) P sym) noneE
  let mv ← mkFreshExprSyntheticOpaqueMVar ty `ext_none
  if ← tryFastAssumption mv.mvarId! then return (← instantiateMVars mv, [])
  let ok ← tryCloseWithTactic mv.mvarId! 15000 do
    evalTactic (← `(tactic|
      first | rfl | assumption
            | (simp only [MidProg.lookup_add_ne, MidProg.lookup_empty, MidProg.fns]; first | rfl | assumption)
            | simp [*]))
  if ok then return (← instantiateMVars mv, [])
  return (mv, [mv.mvarId!])

/-- Try to match a candidate callee spec expression `hExpr` (opening `∀` binders into MVars)
    against `A.hasCall ext sym cc ?spec` (or `A.hasCallInd ext tgt cc ?spec`). -/
private def matchHasCall? (propTy A ext key cc hExpr : Expr) (isInd : Bool) :
    MetaM (Option (Expr × Expr × List MVarId × List MVarId)) := do
  let st ← saveState
  try
    let (mvars, bis, body) ← forallMetaTelescopeReducing (← inferType hExpr)
    let specTy := mkApp (mkConst ``V4CallSpec) propTy
    let specMv ← mkFreshExprMVar (some specTy)
    let expected :=
      if isInd then mkApp5 (mkConst ``V4Arch.hasCallInd) propTy A ext key cc |> (mkApp · specMv)
      else mkApp5 (mkConst ``V4Arch.hasCall) propTy A ext key cc |> (mkApp · specMv)
    if !(← isDefEq body expected) then
      restoreState st; return none
    let mut props : List MVarId := []
    let mut data : List MVarId := []
    for i in [:mvars.size] do
      let mv := mvars[i]!.mvarId!
      if ← mv.isAssigned then continue
      let ty ← instantiateMVars (← mv.getType)
      if bis[i]!.isInstImplicit then
        let some inst ← synthInstance? ty | do restoreState st; return none
        mv.assign inst
      else if ← isProp ty then props := props ++ [mv]
      else data := data ++ [mv]
    let spec ← instantiateMVars specMv
    return some (mkAppN hExpr mvars, spec, props, data)
  catch _ =>
    restoreState st
    return none

/-- Try to match `hExpr` against an internal `MidProg` lemma
    `pCallee ⊢ wpProgCall A lm P ext cfg onExit sym cc argVals qCallee` or directly against
    `MidSpecOk A lm P ext cfg onExit sym cc S`. -/
private def matchMidCallLemma? (ctx : IpmCtx) (A lm P ext cfg onExit sym cc argVals hExpr : Expr) :
    MetaM (Option (Expr × Expr × Expr × List MVarId × List MVarId)) := do
  let st ← saveState
  try
    let (mvars, bis, body) ← forallMetaTelescopeReducing (← inferType hExpr)
    let collectUnassigned : MetaM (Option (List MVarId × List MVarId)) := do
      let mut props : List MVarId := []
      let mut data : List MVarId := []
      for i in [:mvars.size] do
        let mv := mvars[i]!.mvarId!
        if ← mv.isAssigned then continue
        let ty ← instantiateMVars (← mv.getType)
        if bis[i]!.isInstImplicit then
          let some inst ← synthInstance? ty | return none
          mv.assign inst
        else if ← isProp ty then props := props ++ [mv]
        else data := data ++ [mv]
      return some (props, data)
    let bodyW ← whnfR body
    -- Case A: direct `MidSpecOk A lm P ext cfg onExit sym cc S`.
    if bodyW.isAppOf ``MidSpecOk then
      let sTy := mkApp (mkConst ``MidSpec) ctx.propTy
      let sMv ← mkFreshExprMVar (some sTy)
      let expected := mkAppN (mkConst ``MidSpecOk)
        #[ctx.propTy, A, lm, P, ext, cfg, onExit, sym, cc, sMv]
      if ← isDefEq bodyW expected then
        let some (props, data) ← collectUnassigned | do restoreState st; return none
        let sVal ← instantiateMVars sMv
        let pCallee ← whnfR (mkApp (mkApp2 (mkConst ``MidSpec.pre) ctx.propTy sVal) argVals)
        let qCallee ← whnfR (mkApp (mkApp2 (mkConst ``MidSpec.post) ctx.propTy sVal) argVals)
        let hSpec := mkApp (mkAppN hExpr mvars) argVals
        return some (hSpec, pCallee, qCallee, props, data)
      restoreState st; return none
    -- Case B: direct entailment `pCallee ⊢ wpProgCall ... sym cc argVals qCallee`.
    let some (pCallee, rhs) := ctx.isEntails? bodyW | do restoreState st; return none
    let qTy ← mkArrow (mkApp (mkConst ``List [Level.zero]) (mkConst ``Val)) ctx.propTy
    let qMv ← mkFreshExprMVar (some qTy)
    let expected := mkAppN (mkConst ``wpProgCall)
      #[ctx.propTy, A, lm, P, ext, cfg, onExit, sym, cc, argVals, qMv]
    if !(← isDefEq rhs expected) then restoreState st; return none
    let some (props, data) ← collectUnassigned | do restoreState st; return none
    return some (mkAppN hExpr mvars, ← instantiateMVars pCallee, ← instantiateMVars qMv, props, data)
  catch _ =>
    restoreState st
    return none

/-- Try to match `hExpr` against a depth-indexed internal `MidProg` lemma
    `pCallee ⊢ wpProgCallN A lm P ext cfg onExit d sym cc argVals qCallee`. -/
private def matchMidCallDepthLemma? (ctx : IpmCtx)
    (A lm P ext cfg onExit d sym cc argVals hExpr : Expr) :
    MetaM (Option (Expr × Expr × Expr × List MVarId × List MVarId)) := do
  let st ← saveState
  try
    let (mvars, bis, body) ← forallMetaTelescopeReducing (← inferType hExpr)
    let some (pCallee, rhs) := ctx.isEntails? (← whnfR body) | do restoreState st; return none
    let qTy ← mkArrow (mkApp (mkConst ``List [Level.zero]) (mkConst ``Val)) ctx.propTy
    let qMv ← mkFreshExprMVar (some qTy)
    let expected := mkAppN (mkConst ``wpProgCallN)
      #[ctx.propTy, A, lm, P, ext, cfg, onExit, d, sym, cc, argVals, qMv]
    if !(← isDefEq rhs expected) then restoreState st; return none
    let mut props : List MVarId := []
    let mut data : List MVarId := []
    for i in [:mvars.size] do
      let mv := mvars[i]!.mvarId!
      if ← mv.isAssigned then continue
      let ty ← instantiateMVars (← mv.getType)
      if bis[i]!.isInstImplicit then
        let some inst ← synthInstance? ty | do restoreState st; return none
        mv.assign inst
      else if ← isProp ty then props := props ++ [mv]
      else data := data ++ [mv]
    return some (mkAppN hExpr mvars, ← instantiateMVars pCallee, ← instantiateMVars qMv, props, data)
  catch _ =>
    restoreState st
    return none

/-- Auto-resolve `A.hasCall ext sym cc spec` by walking `*.withCall`, `*.withCallInd`,
    `*.withCallFam`, `List.foldr` (e.g. `Arm64ExtCallee.envCtxOf`), and user wrapper `def`s
    inside `ext` when no explicit hypothesis was supplied. -/
private def autoResolveWithCall? (propTy A ext sym cc : Expr) (fuel : Nat := 64) :
    MetaM (Option (Expr × Expr)) := do
  let symLit? := evalFastNat? sym
  let ccLit? := evalFastNat? cc
  let natTy := mkConst ``Nat
  let specTy := mkApp (mkConst ``V4CallSpec) propTy
  let mkEqNat (a b : Expr) := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) natTy a b
  let mkEqSpec (a b : Expr) := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) specTy a b
  let mkHasCall (e sp : Expr) := mkApp6 (mkConst ``V4Arch.hasCall) propTy A e sym cc sp
  let matchNatOrDefEq (e target : Expr) (targetLit? : Option Nat) : MetaM Bool := do
    if let some tl := targetLit? then
      let ew ← withTransparency .default (whnf e)
      if let some el := evalFastNat? ew then
        return el == tl
    withTransparency .default <| isDefEq e target
  let rec go (curExt : Expr) : Nat → MetaM (Option (Expr × Expr))
    | 0 => return none
    | f' + 1 => do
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
          if let some (prevPf, prevSpec) ← go baseEnv f' then
            let (pLeft, pRight) := mkBranchProps prevSpec
            let pf := mkApp3 (mkConst ``Or.inr) pLeft pRight prevPf
            return some (pf, prevSpec)
          return none
        if nm.getString! == "withCallInd" && args.size == 4 then
          return ← go args[0]! f'
        if nm.getString! == "withCallFam" && args.size == 5 then
          let (α, baseEnv, sym', cc', specFam) := (args[0]!, args[1]!, args[2]!, args[3]!, args[4]!)
          if let some (prevPf, prevSpec) ← go baseEnv f' then
            let exPred ← withLocalDeclD `x α fun x =>
              mkLambdaFVars #[x] (mkEqSpec prevSpec (mkApp specFam x))
            let exTy ← mkAppM ``Exists #[exPred]
            let pLeft := mkApp2 (mkConst ``And) (mkEqNat sym sym')
              (mkApp2 (mkConst ``And) (mkEqNat cc cc') exTy)
            let pRight := mkHasCall baseEnv prevSpec
            let pf := mkApp3 (mkConst ``Or.inr) pLeft pRight prevPf
            return some (pf, prevSpec)
          return none
        if nm == ``List.foldr && args.size == 5 then
          let xsW ← withTransparency .default (whnf args[4]!)
          if xsW.isAppOfArity ``List.cons 3 then
            let hd := xsW.getArg! 1
            let tl := xsW.getArg! 2
            let tailFold := mkAppN fn (args.set! 4 tl)
            let step := Expr.beta args[2]! #[hd, tailFold]
            return ← go step f'
          if xsW.isAppOfArity ``List.nil 1 then
            return ← go args[3]! f'
        if let some extUnf ← unfoldDefinition? extW then
          if extUnf != extW then
            return ← go extUnf f'
      return none
  let some (pf, sp) ← go ext fuel | return none
  let expected := mkHasCall ext sp
  if ← isDefEq (← inferType pf) expected then
    return some (pf, sp)
  return none

/-- Auto-resolve `A.hasCallInd ext tgt cc spec` by walking `*.withCallInd` chains in `ext`
    (peeling `*.withCall`, `*.withCallFam`, `List.foldr`, and wrapper `def`s). -/
private partial def autoResolveWithCallInd? (propTy A ext tgt cc : Expr) (fuel : Nat := 64) :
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
        let pRight ← mkAppOptM ``V4Arch.hasCallInd #[some propTy, some A, some baseEnv, some tgt, some cc, some sp]
        pure (pLeft, pRight)
      if ← (withTransparency .default <| isDefEq tgt' tgt) <&&>
           (withTransparency .default <| isDefEq cc' cc) then
        let expected ← mkAppOptM ``V4Arch.hasCallInd #[some propTy, some A, some ext, some tgt, some cc, some spec']
        let (pLeft, pRight) ← mkBranchProps spec'
        let hAnd ← mkAppM ``And.intro #[← mkEqRefl tgt, ← mkAppM ``And.intro #[← mkEqRefl cc, ← mkEqRefl spec']]
        let pf := mkApp3 (mkConst ``Or.inl) pLeft pRight hAnd
        if ← isDefEq (← inferType pf) expected then
          return some (pf, spec')
      if let some (prevPf, prevSpec) ← autoResolveWithCallInd? propTy A baseEnv tgt cc (fuel - 1) then
        let expected ← mkAppOptM ``V4Arch.hasCallInd #[some propTy, some A, some ext, some tgt, some cc, some prevSpec]
        let (pLeft, pRight) ← mkBranchProps prevSpec
        let pf := mkApp3 (mkConst ``Or.inr) pLeft pRight prevPf
        if ← isDefEq (← inferType pf) expected then
          return some (pf, prevSpec)
      return none
    if (nm.getString! == "withCall" && args.size == 4) ||
       (nm.getString! == "withCallFam" && args.size == 5) then
      let baseEnv := if nm.getString! == "withCall" then args[0]! else args[1]!
      if let some (prevPf, prevSpec) ← autoResolveWithCallInd? propTy A baseEnv tgt cc (fuel - 1) then
        let expected ← mkAppOptM ``V4Arch.hasCallInd #[some propTy, some A, some ext, some tgt, some cc, some prevSpec]
        if ← isDefEq (← inferType prevPf) expected then
          return some (prevPf, prevSpec)
      return none
    if let some extUnf ← unfoldDefinition? extW then
      if extUnf != extW then
        if let some (pf, sp) ← autoResolveWithCallInd? propTy A extUnf tgt cc (fuel - 1) then
          let expected ← mkAppOptM ``V4Arch.hasCallInd #[some propTy, some A, some ext, some tgt, some cc, some sp]
          if ← isDefEq (← inferType pf) expected then
            return some (pf, sp)
  return none

/-- Core unified native-IPM call/tail-call stepper.
    Returns `(pureAndWitnessGoals, contGoals, preFullyFramed)`. -/
def v5CallCore (g0 : MVarId) (specExpr? : Option Expr) (retNames : Array (Option Name) := #[])
    (slCfg : SlConfig := {}) : MetaM (List MVarId × List MVarId × Bool) := do
  let (g1, _) ← ensureIpmGoal g0
  let some g ← unpackIpmCtxCore g1 true | return ([], [], true)
  g.withContext do
    let some (ctx, Δp, Δs, Q0) ← parseEnvsEntailsCtx? (← instantiateMVars (← g.getType))
      | throwError "v5_call!: expected an IPM or entailment goal"
    let Q ← whnfR (← instantiateMVars Q0)
    -- Parse `wpOps (.call / .callInd :: rest)` or `wpTerm (.tailCall / .tailCallInd)`.
    let parsed? : Option (Bool × Bool × Expr × Expr × Expr × Expr × Expr × Expr × Array Expr) ← do
      -- (isTail, isInd, arch, envCtx, keyVarOrSym, cc, argVars, env, extra)
      if let some wa := matchApp? Q ``wpOps 10 then
        let some (opHead, rest) ← ProofLib.V4.Tactics.matchOpCons? wa[7]! | pure none
        let opW ← whnfR opHead
        if let some ca := matchApp? opW ``Op.call 3 then
          pure (some (false, false, wa[1]!, wa[3]!, ca[0]!, ca[1]!, ca[2]!, wa[8]!,
            #[wa[4]!, wa[5]!, wa[6]!, rest, wa[9]!]))
        else if let some ca := matchApp? opW ``Op.callInd 3 then
          pure (some (false, true, wa[1]!, wa[3]!, ca[0]!, ca[1]!, ca[2]!, wa[8]!,
            #[wa[4]!, wa[5]!, wa[6]!, rest, wa[9]!]))
        else pure none
      else if let some ta := matchApp? Q ``wpTerm 10 then
        let tW ← whnfR ta[8]!
        if let some ca := matchApp? tW ``Term.tailCall 3 then
          pure (some (true, false, ta[1]!, ta[3]!, ca[0]!, ca[1]!, ca[2]!, ta[9]!,
            #[ta[4]!, ta[5]!, ta[6]!, ta[7]!]))
        else if let some ca := matchApp? tW ``Term.tailCallInd 3 then
          pure (some (true, true, ta[1]!, ta[3]!, ca[0]!, ca[1]!, ca[2]!, ta[9]!,
            #[ta[4]!, ta[5]!, ta[6]!, ta[7]!]))
        else pure none
      else pure none
    let some (isTail, isInd, arch, envCtx, keyRaw, cc, argVars, env, extra) := parsed?
      | throwError "v5_call!: goal is not an `Op.call`, `Op.callInd`, `Term.tailCall`, or `Term.tailCallInd`"
    let (argVals, hArgs) ← evalEnvGetListPf env argVars
    let archW ← whnfR arch
    -- Gather candidate spec expressions (explicit, or scan `LCtx`).
    let cands : Array Expr ← match specExpr? with
      | some e => pure #[e]
      | none =>
        let mut arr : Array Expr := #[]
        for decl in (← getLCtx) do
          if decl.isImplementationDetail then continue
          let s := decl.type
          if (s.find? fun x =>
              match x.constName? with
              | some nm =>
                let ns := nm.toString
                ns.endsWith ".hasCall" || ns.endsWith ".hasCallInd" ||
                ns.endsWith ".calls" || ns.endsWith ".callsInd" || ns.endsWith ".indCalls" ||
                nm == ``wpProgCall || nm == ``wpProgCallN || nm == ``MidSpecOk
              | none => false).isSome then
            arr := arr.push decl.toExpr
        pure arr
    -- Apply the appropriate `envs_*_wand` rule.
    let (gWand, initProps, initData, noneGoals, inBupd) ← do
      if isInd then
        let (tgt, hTgt) ← evalEnvGetAs64 env keyRaw
        let mut hit? := none
        for c in cands do
          if let some h ← matchHasCall? ctx.propTy arch envCtx tgt cc c true then
            hit? := some h; break
        if hit?.isNone && specExpr?.isNone then
          if let some (hInd, spec) ← autoResolveWithCallInd? ctx.propTy arch envCtx tgt cc then
            hit? := some (hInd, spec, [], [])
        let some (hInd, spec, props, data) := hit?
          | throwError "v5_call!: no matching `hasCallInd` spec for target `{tgt}` (cc `{cc}`)"
        let prf ← if !isTail then
          mkAppOptM ``envs_wpOps_callInd_wand
            #[some ctx.propTy, some arch, some envCtx, some extra[0]!, some extra[1]!, some extra[2]!,
              some Δp, some Δs, some keyRaw, some tgt, some cc, some argVars,
              some extra[3]!, some env, some argVals, some extra[4]!, some spec,
              some hTgt, some hInd, some hArgs]
        else
          mkAppOptM ``envs_wpTerm_tailCallInd_wand
            #[some ctx.propTy, some arch, some envCtx, some extra[0]!, some extra[1]!,
              some extra[2]!, some extra[3]!, some Δp, some Δs, some keyRaw, some tgt, some cc,
              some argVars, some env, some argVals, some spec, some hTgt, some hInd, some hArgs]
        let some (some gw) ← applyExactOrOne? g prf false
          | throwError "v5_call!: failed to apply indirect call wand rule"
        pure (gw, props, data, ([] : List MVarId), true)
      else if let some pa := matchApp? archW ``progArch 7 then
        let (A, lm, P, ext, cfg, onExit) := (pa[1]!, pa[2]!, pa[3]!, pa[4]!, pa[5]!, pa[6]!)
        -- Try external `A.hasCall` first, then internal `wpProgCall` lemma.
        let mut extHit? := none
        let mut midHit? := none
        for c in cands do
          if let some h ← matchHasCall? ctx.propTy A ext keyRaw cc c false then
            extHit? := some h; break
          if let some h ← matchMidCallLemma? ctx A lm P ext cfg onExit keyRaw cc argVals c then
            midHit? := some h; break
        if extHit?.isNone && midHit?.isNone && specExpr?.isNone then
          if let some (hExt, spec) ← autoResolveWithCall? ctx.propTy A ext keyRaw cc then
            extHit? := some (hExt, spec, [], [])
        if let some (hExt, spec, props, data) := extHit? then
          let (hNone, nGs) ← proveFnsNone P keyRaw
          let prf ← if !isTail then
            mkAppOptM ``envs_wpProgOps_call_ext_wand
              #[some ctx.propTy, some A, some lm, some P, some ext, some cfg, some extra[1]!,
                some onExit, some Δp, some Δs, some keyRaw, some cc, some argVars,
                some extra[3]!, some env, some argVals, some extra[4]!, some spec,
                some hNone, some hExt, some hArgs]
          else
            mkAppOptM ``envs_wpProgTerm_tailCall_ext_wand
              #[some ctx.propTy, some A, some lm, some P, some ext, some cfg, some extra[0]!,
                some onExit, some extra[1]!, some extra[2]!, some extra[3]!,
                some Δp, some Δs, some keyRaw, some cc, some argVars,
                some env, some argVals, some spec, some hNone, some hExt, some hArgs]
          let some (some gw) ← applyExactOrOne? g prf false
            | throwError "v5_call!: failed to apply `progArch` external call wand rule"
          pure (gw, props, data, nGs, true)
        else if let some (hSpec, pCal, qCal, props, data) := midHit? then
          let prf ← if !isTail then
            mkAppOptM ``envs_wpProgOps_call_lemma_wand
              #[some ctx.propTy, some A, some lm, some P, some ext, some cfg, some extra[1]!,
                some onExit, some Δp, some Δs, some keyRaw, some cc, some argVars,
                some extra[3]!, some env, some argVals, some extra[4]!, some pCal, some qCal,
                none, some hArgs, some hSpec]
          else
            mkAppOptM ``envs_wpProgTerm_tailCall_lemma_wand
              #[some ctx.propTy, some A, some lm, some P, some ext, some cfg, some extra[0]!,
                some onExit, some extra[1]!, some extra[2]!, some extra[3]!,
                some Δp, some Δs, some keyRaw, some cc, some argVars,
                some env, some argVals, some pCal, some qCal, none, some hArgs, some hSpec]
          let some (some gw) ← applyExactOrOne? g prf false
            | throwError "v5_call!: failed to apply `progArch` internal call wand rule"
          pure (gw, props, data, [], true)
        else
          throwError "v5_call!: no matching callee spec for sym `{keyRaw}`, cc `{cc}`"
      else if let some pa := matchApp? archW ``progArchN 8 then
        let (A, lm, P, ext, cfg, onExit, d) := (pa[1]!, pa[2]!, pa[3]!, pa[4]!, pa[5]!, pa[6]!, pa[7]!)
        let mut extHit? := none
        let mut midHit? := none
        for c in cands do
          if let some h ← matchHasCall? ctx.propTy A ext keyRaw cc c false then
            extHit? := some h; break
          if let some h ← matchMidCallDepthLemma? ctx A lm P ext cfg onExit d keyRaw cc argVals c then
            midHit? := some h; break
        if extHit?.isNone && midHit?.isNone && specExpr?.isNone then
          if let some (hExt, spec) ← autoResolveWithCall? ctx.propTy A ext keyRaw cc then
            extHit? := some (hExt, spec, [], [])
        if let some (hExt, spec, props, data) := extHit? then
          let (hNone, nGs) ← proveFnsNone P keyRaw
          let prf ← if !isTail then
            mkAppOptM ``envs_wpProgOps_call_depth_ext_wand
              #[some ctx.propTy, some A, some lm, some P, some ext, some cfg, some extra[1]!,
                some onExit, some d, some Δp, some Δs, some keyRaw, some cc, some argVars,
                some extra[3]!, some env, some argVals, some extra[4]!, some spec,
                some hNone, some hExt, some hArgs]
          else
            mkAppOptM ``envs_wpProgTerm_tailCall_depth_ext_wand
              #[some ctx.propTy, some A, some lm, some P, some ext, some cfg, some extra[0]!,
                some onExit, some extra[1]!, some extra[2]!, some extra[3]!, some d,
                some Δp, some Δs, some keyRaw, some cc, some argVars,
                some env, some argVals, some spec, some hNone, some hExt, some hArgs]
          let some (some gw) ← applyExactOrOne? g prf false
            | throwError "v5_call!: failed to apply `progArchN` external call wand rule"
          pure (gw, props, data, nGs, true)
        else if let some (hSpec, pCal, qCal, props, data) := midHit? then
          let prf ← if !isTail then
            mkAppOptM ``envs_wpProgOps_call_depth_lemma_wand
              #[some ctx.propTy, some A, some lm, some P, some ext, some cfg, some extra[1]!,
                some onExit, some d, some Δp, some Δs, some keyRaw, some cc, some argVars,
                some extra[3]!, some env, some argVals, some extra[4]!, some pCal, some qCal,
                none, some hArgs, some hSpec]
          else
            mkAppOptM ``envs_wpProgTerm_tailCall_depth_lemma_wand
              #[some ctx.propTy, some A, some lm, some P, some ext, some cfg, some extra[0]!,
                some onExit, some extra[1]!, some extra[2]!, some extra[3]!, some d,
                some Δp, some Δs, some keyRaw, some cc, some argVars,
                some env, some argVals, some pCal, some qCal, none, some hArgs, some hSpec]
          let some (some gw) ← applyExactOrOne? g prf false
            | throwError "v5_call!: failed to apply `progArchN` internal call wand rule"
          pure (gw, props, data, [], true)
        else
          throwError "v5_call!: no matching `progArchN` spec for sym `{keyRaw}`, cc `{cc}`"
      else
        -- Raw `V4Arch` (e.g. `arm64V4Arch`): no outer `|==>`.
        let mut hit? := none
        for c in cands do
          if let some h ← matchHasCall? ctx.propTy arch envCtx keyRaw cc c false then
            hit? := some h; break
        if hit?.isNone && specExpr?.isNone then
          if let some (hCall, spec) ← autoResolveWithCall? ctx.propTy arch envCtx keyRaw cc then
            hit? := some (hCall, spec, [], [])
        let some (hCall, spec, props, data) := hit?
          | throwError "v5_call!: no matching `hasCall` spec for sym `{keyRaw}`, cc `{cc}`"
        let prf ← if !isTail then
          mkAppOptM ``envs_wpOps_call_raw_wand
            #[some ctx.propTy, some arch, some envCtx, some extra[0]!, some extra[1]!, some extra[2]!,
              some Δp, some Δs, some keyRaw, some cc, some argVars,
              some extra[3]!, some env, some argVals, some extra[4]!, some spec,
              some hCall, some hArgs]
        else
          mkAppOptM ``envs_wpTerm_tailCall_raw_wand
            #[some ctx.propTy, some arch, some envCtx, some extra[0]!, some extra[1]!,
              some extra[2]!, some extra[3]!, some Δp, some Δs, some keyRaw, some cc,
              some argVars, some env, some argVals, some spec, some hCall, some hArgs]
        let some (some gw) ← applyExactOrOne? g prf false
          | throwError "v5_call!: failed to apply raw `V4Arch` call wand rule"
        pure (gw, props, data, [], false)
    -- Canonicalize `IpmLogic` instance (e.g. `A.logic` → `instIpmLogicAtomSep`) and normalize
    -- `spec.pre argVals` in `gWand`!
    let gWand ← canonIpmGoal gWand
    let gNorm ← gWand.withContext do
      let some (cw, dpw, dsw, isBw, qw) ← parseSlGoal? gWand | return gWand
      let some (preRaw, kPart) := cw.isSepConj? qw | return gWand
      let (preNorm, hPreEq) ← normCallSpecExpr preRaw
      if preNorm == preRaw then return gWand
      let lem := if isBw then ``envs_call_pre_eq_bupd else ``envs_call_pre_eq
      let prf := cw.mkApp lem #[dpw, dsw, preRaw, preNorm, kPart, hPreEq]
      match ← applyExactOrOne? gWand prf false with
      | some (some gn) => return gn
      | _ => return gWand
    -- Bi-abduct `preNorm` via Diaframe (stopping at `SlCont`)!
    let cfg' := { slCfg with allowBupd := inBupd, introWands := false }
    let res ← slAbductCore gNorm cfg' initProps.toArray initData.toArray (unpackFirst := false)
    let sideGoals := noneGoals ++ res.pureGoals ++ res.witnessGoals
    match res.ipmGoal? with
    | none => return (sideGoals, [], true)
    | some gr =>
      match ← stripSlCont? gr with
      | some gCont =>
        let contGs ← unpackCallCont gCont retNames
        return (sideGoals, contGs, true)
      | none =>
        -- Partial spatial residual remains cleanly inside IPM!
        return (sideGoals, [gr], false)

/-! ## 6. Native-IPM Branching & `v5_steps` / `v5_auto` Loop -/

/-- Resolve (and optionally split) an `EnvsEntails Δp Δs (if c then T else E)` goal.
    When `tryPrune = true`, probes `c` / `¬ c` using `pruneCfg` (default `.branchPrune`, capped at
    `10000` total heartbeats with no `grind`, `bv_smt`, or `byte_slice_solve`). -/
def v5StepBranch? (g : MVarId) (allowSplit : Bool) (hName : Name := `hCond)
    (tryPrune : Bool := true) (pruneCfg : AutoPureConfig := .branchPrune) :
    MetaM (Option (List MVarId × Bool)) := g.withContext do
  let some (ctx, Δp, Δs, Q0) ← parseEnvsEntailsCtx? (← instantiateMVars (← g.getType))
    | return none
  let Q := (stripHeadLets (← instantiateMVars Q0)).consumeMData
  if !Q.isAppOfArity ``ite 5 then return none
  let cond := Q.getArg! 1
  let decInst := Q.getArg! 2
  let tBr := Q.getArg! 3
  let eBr := Q.getArg! 4
  -- Special case: `if c = true then T else E` (`Term.condBr`).
  if let some (_, bExpr, rhs) := cond.consumeMData.eq? then
    if rhs.consumeMData.isConstOf ``Bool.true then
      if tryPrune then
        if let some (isT, hc) ← withCappedMeta? 10000 (decideBool? bExpr pruneCfg) then
          let lem := if isT then ``envs_ite_bool_true else ``envs_ite_bool_false
          let prf := ctx.mkApp lem #[Δp, Δs, bExpr, tBr, eBr, hc]
          if let some (some g') ← applyExactOrOne? g prf false then
            return some ([g'], false)
      if !allowSplit then return none
      let prf := ctx.mkApp ``envs_ite_bool_split #[Δp, Δs, bExpr, tBr, eBr]
      let st ← saveState
      match ← try g.apply prf catch _ => pure [] with
      | [gt, gf] =>
        let (_, gt') ← gt.intro hName
        let (_, gf') ← gf.intro hName
        return some ([gt', gf'], true)
      | _ => restoreState st; return none
  -- General `Prop` `ite`.
  if tryPrune then
    if let some (isT, hc) ← withCappedMeta? 10000 (decideProp? cond pruneCfg) then
      let lem := if isT then ``envs_ite_prop_true else ``envs_ite_prop_false
      let prf := ctx.mkApp lem #[Δp, Δs, cond, decInst, tBr, eBr, hc]
      if let some (some g') ← applyExactOrOne? g prf false then
        return some ([g'], false)
  if !allowSplit then return none
  let prf := ctx.mkApp ``envs_ite_prop_split #[Δp, Δs, cond, decInst, tBr, eBr]
  let st ← saveState
  match ← try g.apply prf catch _ => pure [] with
  | [gt, gf] =>
    let (_, gt') ← gt.intro hName
    let (_, gf') ← gf.intro hName
    return some ([gt', gf'], true)
  | _ => restoreState st; return none

/-- Evaluate a `BlockId` expression (including `@OfNat.ofNat BlockId n _` and `let`-bound IDs). -/
private def evalBlockId? (e : Expr) : MetaM (Option Nat) := do
  if let some n := evalFastNat? e then return some n
  let eC := e.consumeMData
  if eC.isAppOfArity ``OfNat.ofNat 3 then
    let α := (eC.getArg! 0).consumeMData
    if α.isConstOf ``BlockId || α.isConstOf ``Nat then
      if let some n := evalFastNat? (eC.getArg! 1) then return some n
  let eW ← whnfR eC
  if let some n := evalFastNat? eW then return some n
  getNatValue? eW

/-- Extract the `BlockId` if `Q` is `wpBlockTerm ... bid args`. -/
private def getWpBlockId? (Q : Expr) : MetaM (Option Nat) := do
  let qW ← whnfR Q
  let some ba := matchApp? qW ``wpBlockTerm 12 | return none
  evalBlockId? ba[10]!

/-- Configuration for `v5AutoLoop`. -/
structure V5AutoConfig where
  /-- Stop at `wpBlockTerm` transitions after entering the first block (`prog_steps_block` style). -/
  stopAtBlock : Bool := false
  /-- Explicit block IDs to stop before entering (cutpoints / loop headers). -/
  stopBlocks : Array Nat := #[]
  /-- Split undecided `condBr`s up to `maxSplits` times along each path. -/
  maxSplits : Nat := 0
  /-- Automatically prune decidable `condBr`s using `auto_pure_fast`. -/
  pruneBranches : Bool := true
  /-- Automatically step across `call` / `callInd` / `tailCall` using `callSpecs`. -/
  callSpecs : Array Expr := #[]
  /-- Try closing non-WP return goals with `sl_auto` (committing only if completely closed). -/
  closeRet : Bool := false
  /-- Maximum steps per path. -/
  maxSteps : Nat := 128
  /-- SL configuration (extra unfolds, lemmas, etc.). -/
  slCfg : SlConfig := {}
  deriving Inhabited

/-- Check whether `Q` is a V4/V5 WP goal (`wpOps`, `wpTerm`, `wpBlockTerm`, `wpFnTerm`, or `ite`). -/
private def isWpOrIte (Q : Expr) : MetaM Bool := do
  let qW ← whnfR Q
  return qW.isAppOf ``wpOps || qW.isAppOf ``wpTerm || qW.isAppOf ``wpBlockTerm ||
    qW.isAppOf ``wpFnTerm || qW.isAppOfArity ``ite 5

/-- Per-process cache of closed `L2.raiseFn` block-lookup proofs `(bOut, hBlk)` keyed by
    `(mainModule, fnContentHash, blkIdx, isEntry)` so repeated entries into the same block across
    branches and theorems take `O(1)` instead of re-running the 6-pass L2 reducer. -/
private initialize l2BlockCache :
    IO.Ref (Std.HashMap (Name × UInt64 × Nat × Bool) (Expr × Expr)) ←
  IO.mkRef {}

/-- Unpack a closed `List Val` (`[v₀, ..., vₖ₋₁]`) into `some #[v₀, ..., vₖ₋₁]`. -/
private partial def unpackClosedValList? (e : Expr) (acc : Array Expr := #[]) :
    MetaM (Option (Array Expr)) := do
  let eW := (← whnfR e).consumeMData
  if eW.isAppOfArity ``List.nil 1 then return some acc
  if eW.isAppOfArity ``List.cons 3 then
    return ← unpackClosedValList? (eW.getArg! 2) (acc.push (eW.getArg! 1))
  return none

/-- Pack `#[v₀, ..., vₖ₋₁]` into a `List Val` expression. -/
private def packValList (elems : Array Expr) : Expr :=
  let valTy := mkConst ``Val
  elems.foldr (fun v acc => mkApp3 (mkConst ``List.cons [Level.zero]) valTy v acc)
    (mkApp (mkConst ``List.nil [Level.zero]) valTy)

/-- Unpack a concrete `List.cons`/`List.nil` chain into its elements (without `whnf`). -/
private partial def unpackConcreteList? (e : Expr) (acc : Array Expr := #[]) : Option (Array Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``List.nil 1 then some acc
  else if e.isAppOfArity ``List.cons 3 then
    unpackConcreteList? (e.getArg! 2) (acc.push (e.getArg! 1))
  else none

/-- Pack elements into a concrete `List.cons`/`List.nil` chain of element type `elemTy` at universe `u`. -/
private def packConcreteList (u : Level) (elemTy : Expr) (elems : Array Expr) : Expr :=
  elems.foldr (fun v acc => mkApp3 (mkConst ``List.cons [u]) elemTy v acc)
    (mkApp (mkConst ``List.nil [u]) elemTy)

/-- Rebox `BitVec.ofFin w (Fin.mk _ n _)` produced by `Meta.reduce` back into `BitVec.ofNat w n`,
    and reduce concrete `List.reverse` / `List.reverseAux` chains emitted by `L2.raiseFn` so
    `CorePureEval.unpackNatList?` never stalls on `[...].reverse`. -/
private def reboxBitVecLits (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun sub => do
    if sub.isAppOfArity ``BitVec.ofFin 2 then
      let fin := (sub.getArg! 1).consumeMData
      if fin.isAppOfArity ``Fin.mk 3 then
        if let some n := evalFastNat? (fin.getArg! 1) then
          let wE := match evalFastNat? (sub.getArg! 0) with
            | some w => mkNatLit w
            | none => sub.getArg! 0
          return .done (mkApp2 (mkConst ``BitVec.ofNat) wE (mkNatLit n))
    if sub.isAppOfArity ``List.reverse 2 then
      if let some elems := unpackConcreteList? (sub.getArg! 1) then
        let u := match sub.getAppFn with | .const _ (u :: _) => u | _ => Level.zero
        return .visit (packConcreteList u (sub.getArg! 0) elems.reverse)
    if sub.isAppOfArity ``List.reverseAux 3 then
      if let (some xs, some acc) :=
          (unpackConcreteList? (sub.getArg! 1), unpackConcreteList? (sub.getArg! 2)) then
        let u := match sub.getAppFn with | .const _ (u :: _) => u | _ => Level.zero
        return .visit (packConcreteList u (sub.getArg! 0) (xs.reverse ++ acc))
    return .continue)

/-- Peel `MidFn.fn`, `MidBlockCtx.fn`, `let`-bindings, and up to 12 `def` layers to recognize
    `L2.raiseFn lm fn1 hints`. -/
private def matchRaiseFnDeep? (fnExpr : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let mut cur := fnExpr.consumeMData
  for _ in [:12] do
    cur := (← whnfR cur).consumeMData
    if cur.isAppOfArity ``ProofLib.V4.L2.raiseFn 3 then
      return some (cur.getArg! 0, cur.getArg! 1, cur.getArg! 2)
    if cur.isAppOfArity ``ProofLib.V4.V4Fn.mk 4 || cur.isAppOfArity ``remapV4Fn 3 then
      return none
    if cur.isAppOfArity ``MidFn.fn 1 || cur.isAppOfArity ``MidBlockCtx.fn 4 then
      let argW ← withTransparency .default (whnf cur.appArg!)
      let red ← whnfR (mkApp cur.appFn! argW)
      if red != cur then cur := red.consumeMData; continue
    if let .proj ``MidFn idx sE := cur then
      let sW ← withTransparency .default (whnf sE)
      if let some pv ← reduceProj? (.proj ``MidFn idx sW) then
        cur := pv.consumeMData; continue
    if let .proj ``MidBlockCtx idx sE := cur then
      let sW ← withTransparency .default (whnf sE)
      if let some pv ← reduceProj? (.proj ``MidBlockCtx idx sW) then
        cur := pv.consumeMData; continue
    match ← unfoldDefinition? cur with
    | some next => cur := next.consumeMData
    | none => break
  return none

/-- Compute a content-sensitive hash for a closed `L2.raiseFn` key (safe across LSP edits of
    same-file `private def`s). -/
private def raiseFnCacheHash (env : Environment) (fnExpr lm fn1 hints : Expr) : UInt64 :=
  let constValHash (e : Expr) : UInt64 :=
    match e.consumeMData.constName? with
    | some c =>
      if (env.getModuleIdxFor? c).isSome then hash c
      else match env.find? c with
        | some ci => mixHash (hash c) (hash ci.value?)
        | none => hash c
    | none => hash e
  mixHash (constValHash fnExpr)
    (mixHash (constValHash lm) (mixHash (constValHash fn1) (constValHash hints)))

/-- Fast cached `L2.raiseFn` single-block lookup proof `(bOut, hBlk)` using
    `reduceL2RaiseFnBlockProof?` (with `raiseFn_blocks_getElem?_eq_of_raiseBlock` + `Meta.reduce`
    fallback so a single block never reduces `L2.raiseFn` across all blocks). -/
private def lookupL2BlockCached? (fnExpr : Expr) (blkIdx : Nat) (isEntry : Bool) :
    MetaM (Option (Expr × Expr)) := do
  let some (lm, fn1, hints) ← matchRaiseFnDeep? fnExpr | return none
  let env ← getEnv
  let cacheable := !fnExpr.hasFVar && !fnExpr.hasExprMVar &&
    !lm.hasFVar && !fn1.hasFVar && !hints.hasFVar &&
    !lm.hasExprMVar && !fn1.hasExprMVar && !hints.hasExprMVar
  let key := (env.header.mainModule, raiseFnCacheHash env fnExpr lm fn1 hints, blkIdx, isEntry)
  if cacheable then
    if let some hit := (← l2BlockCache.get).get? key then
      return some hit
  let raiseExpr := mkApp3 (mkConst ``ProofLib.V4.L2.raiseFn) lm fn1 hints
  let blkIdE := if isEntry then mkApp (mkConst ``V4Fn.entry) fn1 else mkNatLit blkIdx
  let res? ← withOptions (fun o => maxRecDepth.set o (Nat.max (maxRecDepth.get o) 65536)) do
    if let some (bRaw, hBlk) ← ProofLib.V4.Tactics.reduceL2RaiseFnBlockProof? raiseExpr blkIdE isEntry then
      let bClean ← reboxBitVecLits bRaw
      if bClean != bRaw then
        let st ← saveState
        let ok ← try isDefEq bClean bRaw catch _ => pure false
        restoreState st
        if ok then return some (bClean, hBlk)
      return some (bRaw, hBlk)
    -- Fallback: single-block `raiseFn_blocks_getElem?_eq_of_raiseBlock` via `Meta.reduce`.
    let nilRo := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``ProofLib.V4.L2.RodataEntry)
    let roExpr := mkApp (mkConst ``ProofLib.V4.L2.L2Hints.rodata) hints
    let roW := (← withTransparency .default (whnf roExpr)).consumeMData
    if !roW.isAppOfArity ``List.nil 1 then return none
    let roProp ← mkEq roExpr nilRo
    let noSysProp ← mkEq (mkApp (mkConst ``ProofLib.V4.L2.fnHasSyscall) fn1) (mkConst ``Bool.false)
    let hRo := mkApp3 (mkConst ``Or.inl) roProp noSysProp (← mkEqRefl nilRo)
    let lk ← mkAppM ``GetElem?.getElem? #[mkApp (mkConst ``V4Fn.blocks) fn1, blkIdE]
    let lkW := (← withTransparency .default (whnf lk)).consumeMData
    if !lkW.isAppOfArity ``Option.some 2 then return none
    let b0 := lkW.getArg! 1
    let hGet ← mkEqRefl (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``V4Block) b0)
    let rb := mkApp3 (mkConst ``ProofLib.V4.L2.raiseBlock) lm hints b0
    let bRed ← withTransparency .default
      (Meta.reduce rb (explicitOnly := false) (skipProofs := true) (skipTypes := true))
    let bOut ← reboxBitVecLits bRed
    if !bOut.isAppOfArity ``V4Block.mk 3 then return none
    let hRaise ← mkEqRefl bOut
    let hBlk :=
      if isEntry then
        mkAppN (mkConst ``ProofLib.V4.L2.raiseFn_entry_block_eq_of_raiseBlock)
          #[lm, fn1, hints, b0, bOut, hRo, hGet, hRaise]
      else
        mkAppN (mkConst ``ProofLib.V4.L2.raiseFn_blocks_getElem?_eq_of_raiseBlock)
          #[lm, fn1, hints, blkIdE, b0, bOut, hRo, hGet, hRaise]
    return some (bOut, hBlk)
  if let some (bOut, hBlk) := res? then
    if cacheable && !bOut.hasFVar && !bOut.hasExprMVar && !hBlk.hasFVar && !hBlk.hasExprMVar then
      l2BlockCache.modify (·.insert key (bOut, hBlk))
    return some (bOut, hBlk)
  return none

/-- Direct native-IPM entry into an `L2.raiseFn` `wpBlockTerm` or `wpFnTerm` goal (bypasses
    `liftRhsOnlyStep?` and caches the single-block `raiseFn_blocks_getElem?_eq_of_raiseBlock`
    proof across branches and theorems, preserving the canonical `IpmLogic` instance). -/
private def v5StepBlockEnter? (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let some (ctx, Δp, Δs, Q0) ← parseEnvsEntailsCtx? (← instantiateMVars (← g.getType))
    | return none
  let qW ← whnfR (← instantiateMVars Q0)
  let valListTy := mkApp (mkConst ``List [Level.zero]) (mkConst ``Val)
  let canonInst ← match ctx.ops with
    | some ops =>
      if ctx.inst.consumeMData.isConstOf ops.ipmInst then pure ctx.inst
      else
        let cInst := mkConst ops.ipmInst
        let st ← saveState
        let ok ← try isDefEq ctx.inst cInst catch _ => pure false
        restoreState st
        pure (if ok then cInst else ctx.inst)
    | none => pure ctx.inst
  if let some ba := matchApp? qW ``wpBlockTerm 12 then
    if !(← whnfR ba[2]!).isConstOf ``LeakModel.erased then return none
    let (fn, blkId, args) := (ba[5]!, ba[10]!, ba[11]!)
    let some blkIdx ← evalBlockId? blkId | return none
    let some argElems ← unpackClosedValList? args | return none
    let some (blk, hBlk) ← lookupL2BlockCached? fn blkIdx false | return none
    if !blk.isAppOfArity ``V4Block.mk 3 then return none
    let (opsExpr, termExpr) := (blk.getArg! 1, blk.getArg! 2)
    let revArgs := packValList argElems.reverse
    let jumpFn := mkAppN (mkConst ``wpBlockTerm)
      #[ctx.propTy, ba[1]!, ba[2]!, ba[3]!, ba[4]!, fn, ba[6]!, ba[7]!, ba[8]!, ba[9]!]
    let kLam ← withLocalDeclD `env' valListTy fun env' =>
      mkLambdaFVars #[env'] (mkAppN (mkConst ``wpTerm)
        #[ctx.propTy, ba[1]!, ba[2]!, ba[3]!, blkId, jumpFn, ba[7]!, ba[8]!, termExpr, env'])
    let nextWp := mkAppN (mkConst ``wpOps)
      #[ctx.propTy, ba[1]!, ba[2]!, ba[3]!, ba[4]!, ba[6]!, ba[9]!, opsExpr, revArgs, kLam]
    let mv ← mkFreshExprSyntheticOpaqueMVar
      (mkApp5 (mkConst ``EnvsEntails) ctx.propTy canonInst Δp Δs nextWp) (← g.getTag)
    let pf := mkAppN (mkConst ``envs_wpBlockTerm_enter_erased)
      #[ctx.propTy, ba[1]!, ba[3]!, ba[4]!, ba[6]!, ba[9]!, Δp, Δs, fn, ba[7]!, ba[8]!,
        blkId, args, revArgs, blk, hBlk, ← mkEqRefl revArgs, mv]
    g.assign pf
    return some mv.mvarId!
  if let some fa := matchApp? qW ``wpFnTerm 11 then
    if !(← whnfR fa[2]!).isConstOf ``LeakModel.erased then return none
    let (fn, args) := (fa[5]!, fa[10]!)
    let some argElems ← unpackClosedValList? args | return none
    let some (blk, hBlk) ← lookupL2BlockCached? fn 0 true | return none
    if !blk.isAppOfArity ``V4Block.mk 3 then return none
    let (opsExpr, termExpr) := (blk.getArg! 1, blk.getArg! 2)
    let revArgs := packValList argElems.reverse
    let entryExpr := mkApp (mkConst ``V4Fn.entry) fn
    let jumpFn := mkAppN (mkConst ``wpBlockTerm)
      #[ctx.propTy, fa[1]!, fa[2]!, fa[3]!, fa[4]!, fn, fa[6]!, fa[7]!, fa[8]!, fa[9]!]
    let kLam ← withLocalDeclD `env' valListTy fun env' =>
      mkLambdaFVars #[env'] (mkAppN (mkConst ``wpTerm)
        #[ctx.propTy, fa[1]!, fa[2]!, fa[3]!, entryExpr, jumpFn, fa[7]!, fa[8]!, termExpr, env'])
    let nextWp := mkAppN (mkConst ``wpOps)
      #[ctx.propTy, fa[1]!, fa[2]!, fa[3]!, fa[4]!, fa[6]!, fa[9]!, opsExpr, revArgs, kLam]
    let mv ← mkFreshExprSyntheticOpaqueMVar
      (mkApp5 (mkConst ``EnvsEntails) ctx.propTy canonInst Δp Δs nextWp) (← g.getTag)
    let pf := mkAppN (mkConst ``envs_wpFnTerm_enter_erased)
      #[ctx.propTy, fa[1]!, fa[3]!, fa[4]!, fa[6]!, fa[9]!, Δp, Δs, fn, fa[7]!, fa[8]!,
        args, revArgs, blk, hBlk, ← mkEqRefl revArgs, mv]
    g.assign pf
    return some mv.mvarId!
  return none

/-- Main native-IPM V5 symbolic execution loop. -/
partial def v5AutoLoop (g0 : MVarId) (cfg : V5AutoConfig)
    (visited : Array Nat := #[]) (entered : Bool := false)
    (splitsUsed : Nat := 0) (steps : Nat := cfg.maxSteps) : MetaM (List MVarId) := do
  if ← g0.isAssigned then return []
  if steps == 0 then return [← canonIpmGoal g0]
  let some (_, _, _, Q0) ← g0.withContext do
    parseEnvsEntailsCtx? (← instantiateMVars (← g0.getType))
    | return [g0]
  let (Q, qW) ← g0.withContext do
    let q ← instantiateMVars Q0
    return (q, ← whnfR q)
  -- Check `wpBlockTerm` loop-back / stop-block guard.
  let bid? ← g0.withContext (getWpBlockId? qW)
  if let some bid := bid? then
    if entered && (cfg.stopAtBlock || cfg.stopBlocks.contains bid || visited.contains bid) then
      return [← canonIpmGoal g0]
  let visited' := match bid? with
    | some b => if visited.contains b then visited else visited.push b
    | none => visited
  let isWpOps := qW.isAppOf ``wpOps
  let isWpTerm := qW.isAppOf ``wpTerm
  -- 1. `ite` branch (`Term.condBr`); stepping an `ite` marks `entered := true` so `v5_steps until [B]`
  --    and `v5_steps_block` stop cleanly at the branch target `B` instead of overshooting it.
  if (stripHeadLets Q).consumeMData.isAppOfArity ``ite 5 then
    if cfg.pruneBranches || splitsUsed < cfg.maxSplits then
      if let some (gs, didSplit) ←
          v5StepBranch? g0 (splitsUsed < cfg.maxSplits) `hCond cfg.pruneBranches then
        let su := if didSplit then splitsUsed + 1 else splitsUsed
        let mut out : List MVarId := []
        for sg in gs do
          out := out ++ (← v5AutoLoop sg cfg visited' true su (steps - 1))
        return out
    return [← canonIpmGoal g0]
  -- 2. Pure prefix (`Op.pure` batch) in `O(1)` without touching `Δp`/`Δs`.
  if isWpOps then
    if let some gs ← liftRhsOnlyStep? g0 (runProgPurePrefix 512) then
      let mut out : List MVarId := []
      for sg in gs do
        out := out ++ (← v5AutoLoop sg cfg visited' true splitsUsed (steps - 1))
      return out
  -- 2b. Cached native-IPM `L2.raiseFn` block/function entry (avoids `liftRhsOnlyStep?` and
  --     repeated per-block L2 reduction across branches/theorems).
  let allowEnter := !entered || !cfg.stopAtBlock
  let isWpBlk := qW.isAppOf ``wpBlockTerm
  if allowEnter && (isWpBlk || qW.isAppOf ``wpFnTerm) then
    if let some gE ← v5StepBlockEnter? g0 then
      return ← v5AutoLoop gE cfg visited' true splitsUsed (steps - 1)
  -- 3. Fast step (`wpFnTerm`, `wpBlockTerm`, `wpOps []`, `Term.br`, `Term.condBr`, `Term.ret`).
  if isWpOps || isWpTerm || (allowEnter && (isWpBlk || qW.isAppOf ``wpFnTerm)) then
    if let some gs ← liftRhsOnlyStep? g0 (runProgFastStep allowEnter) then
      let mut out : List MVarId := []
      for sg in gs do
        out := out ++ (← v5AutoLoop sg cfg visited' true splitsUsed (steps - 1))
      return out
  -- 3b. Native-IPM `Op.undef` step (uses inaccessible binder names so user `v` is never shadowed).
  let undefNext? ← g0.withContext do
    if !isWpOps then return none
    let some (ctx, Δp, Δs, _) ← parseEnvsEntailsCtx? (← instantiateMVars (← g0.getType))
      | return none
    let some wa := matchApp? qW ``wpOps 10 | return none
    if !(← whnfR wa[2]!).isConstOf ``LeakModel.erased then return none
    let some (opHead, rest) ← ProofLib.V4.Tactics.matchOpCons? wa[7]! | return none
    let some ua := matchApp? (← whnfR opHead) ``Op.undef 1 | return none
    let prf ← mkAppOptM ``envs_wpOps_undef
      #[some ctx.propTy, some wa[1]!, some wa[3]!, some wa[4]!, some wa[5]!, some wa[6]!,
        some Δp, some Δs, some ua[0]!, some rest, some wa[8]!, some wa[9]!]
    let some (some g1) ← applyExactOrOne? g0 prf false | return none
    let (_, g2) ← g1.intro (← mkFreshUserName `v)
    let (_, g3) ← g2.intro (← mkFreshUserName `hv)
    return some (← canonIpmGoal g3)
  if let some gU := undefNext? then
    return ← v5AutoLoop gU cfg visited' true splitsUsed (steps - 1)
  -- 3c. Native-IPM `Op.assert` step (discharging `(envGet env cond).asBool = true` via `auto_pure`).
  let assertNext? ← g0.withContext do
    let some (ctx, Δp, Δs, _) ← parseEnvsEntailsCtx? (← instantiateMVars (← g0.getType))
      | return none
    let qW ← whnfR Q
    let some wa := matchApp? qW ``wpOps 10 | return none
    if !(← whnfR wa[2]!).isConstOf ``LeakModel.erased then return none
    let some (opHead, rest) ← ProofLib.V4.Tactics.matchOpCons? wa[7]! | return none
    let some aa := matchApp? (← whnfR opHead) ``Op.assert 1 | return none
    let (rawVal, hGet) ← evalEnvGetPf wa[8]! aa[0]!
    let rawW ← whnfR rawVal
    let hAs ← mkCongrArg (mkConst ``Val.asBool) hGet
    let (bExpr, hEval) :=
      if rawW.isAppOfArity ``Val.bool 1 then (rawW.getArg! 0, hAs)
      else (mkApp (mkConst ``Val.asBool) rawW, hAs)
    let trueTy ← mkEq bExpr (mkConst ``Bool.true)
    let hTrue? ← match ← autoPureProve? trueTy .fast with
      | some pf => pure (some pf)
      | none => autoPureProve? trueTy .full
    let some hTrue := hTrue? | return none
    let prf ← mkAppOptM ``envs_wpOps_assert
      #[some ctx.propTy, some wa[1]!, some wa[3]!, some wa[4]!, some wa[5]!, some wa[6]!,
        some Δp, some Δs, some aa[0]!, some bExpr, some rest, some wa[8]!, some wa[9]!,
        some hEval, some hTrue]
    let some (some g1) ← applyExactOrOne? g0 prf false | return none
    return some (← canonIpmGoal g1)
  if let some gA := assertNext? then
    return ← v5AutoLoop gA cfg visited' true splitsUsed (steps - 1)
  if isWpOps then
    -- 4. Native-IPM `Op.load` (affine match, slice, `decodeLE` norm, on-demand struct open,
    --    and `ptsToUninit` exact/prefix fallback for padded struct copies).
    if let some g' ← v5StepLoad? g0 cfg.slCfg.extraUnfolds cfg.slCfg.maxLhsDepth then
      return ← v5AutoLoop g' cfg visited' true splitsUsed (steps - 1)
    if let some g' ← v5StepLoadUninit? g0 then
      return ← v5AutoLoop g' cfg visited' true splitsUsed (steps - 1)
    -- 5. Native-IPM `Op.store` (with affine match, `encodeLE` norm, `ptsToUninit` carve/coalesce).
    if let some g' ← v5StepStore? g0 cfg.slCfg.extraUnfolds then
      return ← v5AutoLoop g' cfg visited' true splitsUsed (steps - 1)
    -- 6. `Op.isaRaw` (if registered).
    if let some gs ← liftRhsOnlyStep? g0 runProgIsaRaw then
      let mut out : List MVarId := []
      for sg in gs do
        out := out ++ (← v5AutoLoop sg cfg visited' true splitsUsed (steps - 1))
      return out
  -- 7. Step across `Op.call` / `Op.callInd` / `Term.tailCall` if a matching `callSpec` was supplied!
  if !cfg.callSpecs.isEmpty then
    for cs in cfg.callSpecs do
      let st ← saveState
      let msgs ← Core.getMessageLog
      try
        let (sideGs, contGs, framed) ← v5CallCore g0 (some cs) #[] cfg.slCfg
        if framed then
          Core.setMessageLog msgs
          let mut out := sideGs
          for cg in contGs do
            out := out ++ (← v5AutoLoop cg cfg visited' true splitsUsed (steps - 1))
          return out
        Core.setMessageLog msgs
        restoreState st
      catch _ =>
        Core.setMessageLog msgs
        restoreState st
  -- 8. Speculative return closing (when `closeRet` and goal is no longer a WP/ite).
  if cfg.closeRet && !(← g0.withContext (isWpOrIte Q)) then
    let st ← saveState
    let gRet ← g0.withContext do
      let some (ctx, Δp, Δs, qr) ← parseEnvsEntailsCtx? (← g0.getType) | return g0
      let qrC := (← instantiateMVars qr).consumeMData
      if qrC.isAppOfArity ``uninitBupd 3 then
        let prf := ctx.mkApp ``envs_uninitBupd_of_bupd #[Δp, Δs, qrC.getArg! 2]
        if let some (some gb) ← applyExactOrOne? g0 prf false then return gb
      return g0
    let res ← slAbductCore gRet cfg.slCfg #[] #[] (unpackFirst := false)
    if res.ipmGoal?.isNone && res.pureGoals.isEmpty && res.witnessGoals.isEmpty then
      return []
    restoreState st
  return [← canonIpmGoal g0]

/-! ## 7. User-Facing Tactics -/

/-- Single return-value binder (`r` or `_`) for `v5_call!`. -/
syntax v5RetItem := ident <|> "_"

/-- Return-value binder pattern (`r`, `_`, or `(r0, r1, ...)`) for `v5_call!`. -/
syntax v5RetPat := v5RetItem <|> ("(" v5RetItem,* ")")

private def parseRetItem (stx : TSyntax ``v5RetItem) : Option Name :=
  match stx with
  | `(v5RetItem| $id:ident) => some id.getId
  | _ => none

private def parseRetPat (stx? : Option (TSyntax ``v5RetPat)) : Array (Option Name) :=
  match stx? with
  | none => #[]
  | some s =>
    match s with
    | `(v5RetPat| $it:v5RetItem) => #[parseRetItem it]
    | `(v5RetPat| ( $[$its:v5RetItem],* )) => its.map parseRetItem
    | _ => #[]

/-- Unified native-IPM V5 call / indirect-call / tail-call tactic.
    Normalizes `CallSpec`/`V4CallSpec`, bi-abducts the precondition via Diaframe (including
    `ptsTo .full → |==> ptsToUninit` on `progArch`/`progArchN`/`callInd`), unpacks `rets` and
    `spec.post` into `Δs`/`LCtx`, and preserves all untouched hypothesis names. -/
syntax (name := v5CallBangTac) "v5_call!" (colGt term)? (" => " v5RetPat)? (" with " "[" term,* "]")? : tactic
elab_rules : tactic
  | `(tactic| v5_call! $[$spec?:term]? $[=> $ret?:v5RetPat]? $[with [ $[$hs],* ]]?) => withMainContext do
    let specE? ← match spec? with
      | some t => some <$> elabTerm t none
      | none => pure none
    let retNames := parseRetPat ret?
    let (unfs, lems) ← match hs with
      | some ts => elabSlHints ts
      | none => pure (#[], #[])
    let (sideGs, contGs, _) ← v5CallCore (← getMainGoal) specE? retNames
      { extraUnfolds := unfs, extraLemmas := lems }
    replaceMainGoal (sideGs ++ contGs)

/-- Alias for `v5_call!` on `Term.tailCall` / `Term.tailCallInd` (supports `=> retPat` and
    `with [hints]`). -/
syntax (name := v5TailCallBangTac) "v5_tailcall!" (colGt term)? (" => " v5RetPat)? (" with " "[" term,* "]")? : tactic
macro_rules
  | `(tactic| v5_tailcall! $[$spec?:term]? $[=> $ret?:v5RetPat]? $[with [ $[$hs],* ]]?) =>
    `(tactic| v5_call! $[$spec?]? $[=> $ret?]? $[with [ $[$hs],* ]]?)

/-- Native-IPM `Op.load` from an exact or prefix `ptsToUninit` leaf (preserving all other IPM leaf
    names and normalizing `Val.decodeLE`). -/
elab "v5_load_uninit" : tactic => do
  let (g0, _) ← ensureIpmGoal (← getMainGoal)
  let g1 ← canonIpmGoal g0
  let some g' ← v5StepLoadUninit? g1
    | throwError "v5_load_uninit: no matching `ptsToUninit` leaf found for load address"
  replaceMainGoal [g']

/-- Native-IPM branch tactic: silently prunes a dead branch via `AutoPureConfig.branchPrune`
    (capped, no `grind`/`bv_smt`), or splits into true/false subgoals introducing `hCond` (or the
    given identifier). -/
syntax (name := v5BranchTac) "v5_branch" (" as " ident)? : tactic
elab_rules : tactic
  | `(tactic| v5_branch $[as $nm:ident]?) => do
    let (g, _) ← ensureIpmGoal (← getMainGoal)
    let hNm := match nm with | some id => id.getId | none => `hCond
    let some (gs, _) ← v5StepBranch? g true hNm true
      | throwError "v5_branch: goal is not an `if ... then ... else ...`"
    replaceMainGoal gs

/-- Native-IPM branch split without speculative branch-pruning probes (use on genuinely symbolic
    branches to avoid spending any solver heartbeats). -/
syntax (name := v5BranchSplitTac) "v5_branch_split" (" as " ident)? : tactic
elab_rules : tactic
  | `(tactic| v5_branch_split $[as $nm:ident]?) => do
    let (g, _) ← ensureIpmGoal (← getMainGoal)
    let hNm := match nm with | some id => id.getId | none => `hCond
    let some (gs, _) ← v5StepBranch? g true hNm false
      | throwError "v5_branch_split: goal is not an `if ... then ... else ...`"
    replaceMainGoal gs

/-- Take the `true` branch of a native-IPM `if c = true then T else E`, discharging `c = true`
    via `auto_pure` (or leaving it as a subgoal if unsolved). -/
elab "v5_branch_true" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  g.withContext do
    let some (ctx, Δp, Δs, Q0) ← parseEnvsEntailsCtx? (← instantiateMVars (← g.getType))
      | throwError "v5_branch_true: expected an IPM goal"
    let Q := (stripHeadLets (← instantiateMVars Q0)).consumeMData
    unless Q.isAppOfArity ``ite 5 do throwError "v5_branch_true: expected `ite` goal"
    let (cond, dec, tBr, eBr) := (Q.getArg! 1, Q.getArg! 2, Q.getArg! 3, Q.getArg! 4)
    let cMv ← mkFreshExprSyntheticOpaqueMVar cond `branch_cond
    let prf := ctx.mkApp ``envs_ite_prop_true #[Δp, Δs, cond, dec, tBr, eBr, cMv]
    let some (some g') ← applyExactOrOne? g prf false
      | throwError "v5_branch_true: failed to apply rule"
    let rem ← autoPurePartial cMv.mvarId! .full
    replaceMainGoal (rem ++ [g'])

/-- Take the `false` branch of a native-IPM `if c = true then T else E`, discharging `¬ c`
    via `auto_pure` (or leaving it as a subgoal if unsolved). -/
elab "v5_branch_false" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  g.withContext do
    let some (ctx, Δp, Δs, Q0) ← parseEnvsEntailsCtx? (← instantiateMVars (← g.getType))
      | throwError "v5_branch_false: expected an IPM goal"
    let Q := (stripHeadLets (← instantiateMVars Q0)).consumeMData
    unless Q.isAppOfArity ``ite 5 do throwError "v5_branch_false: expected `ite` goal"
    let (cond, dec, tBr, eBr) := (Q.getArg! 1, Q.getArg! 2, Q.getArg! 3, Q.getArg! 4)
    let nc := mkApp (mkConst ``Not) cond
    let cMv ← mkFreshExprSyntheticOpaqueMVar nc `branch_cond
    let prf := ctx.mkApp ``envs_ite_prop_false #[Δp, Δs, cond, dec, tBr, eBr, cMv]
    let some (some g') ← applyExactOrOne? g prf false
      | throwError "v5_branch_false: failed to apply rule"
    let rem ← autoPurePartial cMv.mvarId! .full
    replaceMainGoal (rem ++ [g'])

/-- Native-IPM straight-line V5 stepper (stops at undecided branches, calls, revisited blocks, and
    any block IDs listed in `until [b1, ...]`; automatically prunes cheaply decidable branches and
    handles affine loads/stores + `ptsToUninit` carving/loading + `Val.encodeLE`/`decodeLE`
    normalization + on-demand struct opening). -/
syntax (name := v5StepsTac) "v5_steps" (" [" term,* "]")? (" until " "[" num,* "]")? : tactic
elab_rules : tactic
  | `(tactic| v5_steps $[ [ $[$hs],* ] ]? $[until [ $[$bs:num],* ]]?) => withMainContext do
    let (unfs, lems) ← match hs with
      | some ts => elabSlHints ts
      | none => pure (#[], #[])
    let stops := match bs with
      | some ns => ns.map (·.getNat)
      | none => #[]
    let (g0, _) ← ensureIpmGoal (← getMainGoal)
    let some g1 ← unpackIpmCtxCore g0 true | do replaceMainGoal []; return
    let gs ← v5AutoLoop g1 {
      stopAtBlock := false, stopBlocks := stops, maxSplits := 0, pruneBranches := true,
      callSpecs := lems, closeRet := false,
      slCfg := { extraUnfolds := unfs }
    }
    replaceMainGoal gs

/-- Single-block variant of `v5_steps` (stops before entering a subsequent `wpBlockTerm`, including
    when started mid-block at `wpOps`/`wpTerm`; steps across supplied call specs `[h1, ...]`). -/
syntax (name := v5StepsBlockTac) "v5_steps_block" (" [" term,* "]")? : tactic
elab_rules : tactic
  | `(tactic| v5_steps_block $[ [ $[$hs],* ] ]?) => withMainContext do
    let (unfs, lems) ← match hs with
      | some ts => elabSlHints ts
      | none => pure (#[], #[])
    let (g0, _) ← ensureIpmGoal (← getMainGoal)
    let some g1 ← unpackIpmCtxCore g0 true | do replaceMainGoal []; return
    let gs ← v5AutoLoop g1 {
      stopAtBlock := true, maxSplits := 0, pruneBranches := true,
      callSpecs := lems, closeRet := false, slCfg := { extraUnfolds := unfs }
    }
    replaceMainGoal gs

/-- Full native-IPM V5 VCGen: steps straight-line code, prunes cheaply decidable branches, splits
    live branches (up to 4 per path), steps across supplied callee specs `[h1, ...]`, stops before
    any block IDs in `until [b1, ...]`, and attempts to close finished return goals via `sl_auto`. -/
syntax (name := v5AutoTac) "v5_auto" (" [" term,* "]")? (" until " "[" num,* "]")? : tactic
elab_rules : tactic
  | `(tactic| v5_auto $[ [ $[$hs],* ] ]? $[until [ $[$bs:num],* ]]?) => withMainContext do
    let (unfs, lems) ← match hs with
      | some ts => elabSlHints ts
      | none => pure (#[], #[])
    let stops := match bs with
      | some ns => ns.map (·.getNat)
      | none => #[]
    let (g0, _) ← ensureIpmGoal (← getMainGoal)
    let some g1 ← unpackIpmCtxCore g0 true | do replaceMainGoal []; return
    let gs ← v5AutoLoop g1 {
      stopAtBlock := false, stopBlocks := stops, maxSplits := 4, pruneBranches := true,
      callSpecs := lems, closeRet := true,
      slCfg := { extraUnfolds := unfs }
    }
    replaceMainGoal gs

/-- Apply a block-continuation or postcondition lemma `h` (matching `wpBlockTerm` arguments modulo
    `auto_pure`, absorbing `|==>` when `ElimBupd` holds, and framing the precondition with
    `sl_auto`). -/
syntax (name := v5JumpBangTac) "v5_jump! " term (" with " "[" term,* "]")? : tactic
macro_rules
  | `(tactic| v5_jump! $e:term $[with [ $[$hs],* ]]?) =>
    `(tactic| sl_apply $e $[with [ $[$hs],* ]]?)

-- Register the extended `blockAbsorbsBupdAuto` solver so `trySynthElimBupdFull?` handles
-- `.load`, `.store`, `.storeAtm`, `.callInd`, `.tailCallInd`, `.undef`, and raw `V4Arch`
-- `wpBlockTerm` / `wpFnTerm` goals automatically.
run_meta do
  ProofLib.Core.Auto.SL.registerAutoWpBlockElimBupd {
    wpBlockTermName := ``ProofLib.V4.wpBlockTerm
    wpFnTermName := ``ProofLib.V4.wpFnTerm
    progArchName := ``ProofLib.Core.V5.progArch
    progArchNName := ``ProofLib.Core.V5.progArchN
    erasedName := ``ProofLib.V4.LeakModel.erased
    hasSyscallFrameName := ``ProofLib.Core.V5.HasSyscallFrame
    valTyName := ``ProofLib.V4.Val
    blockAbsorbsBupdAutoName := ``blockAbsorbsBupdAuto
    wpBlockTermBupdProgName := ``wpBlockTerm_bupd_of_absorbsAuto_prog
    wpBlockTermBupdProgFalseName := ``wpBlockTerm_bupd_of_absorbsAuto_prog_false
    wpBlockTermBupdProgNName := ``wpBlockTerm_bupd_of_absorbsAuto_progN
    wpBlockTermBupdProgNFalseName := ``wpBlockTerm_bupd_of_absorbsAuto_progN_false
    wpBlockTermBupdRawName := ``wpBlockTerm_bupd_of_absorbsAuto_raw
    wpBlockTermBupdRawFalseName := ``wpBlockTerm_bupd_of_absorbsAuto_raw_false
  }

end ProofLib.Core.Auto.V5
