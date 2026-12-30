/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Auto.SL.Rules
public import ProofLib.Core.Auto.SL.Hints
public import ProofLib.Core.Auto.Solvers.AutoPure
public meta import Lean
public meta import ProofLib.Core.IPM.Engine
public meta import ProofLib.Core.Auto.SL.Hints
public meta import ProofLib.Core.Auto.Solvers.AutoPure

/-!
# Native-IPM Arithmetic-Aware Memory Bi-Abductor (`ProofLib.Core.Auto.SL.MemAbduct`)

- **Layer / Role**: Untrusted ISA-agnostic separation-logic engine (`ProofLibCoreAuto`, zero extra
  axioms).
- **Purpose**: Satisfies a single head target `ptsTo dstAddr dstDq dstBs` or
  `ptsToUninit dstAddr dstLen` (including registered `ptsToU*` aliases) directly inside an
  `EnvsEntails Δp Δs (|==>? (target ∗ rest))` (or exact `|==>? target`) goal — without exiting IPM,
  without losing hypothesis names, and without all-or-nothing rollback:
  1. Empty/zero-length fast paths (`ptsTo a dq []`, `ptsToUninit a 0`).
  2. Exact & affine-address matching (including `p + 0xffffffffffffffff#64 = p - 1#64`,
     `p + 40#64 + 8#64 = p + 48#64`, `Val.encodeLE` ↔ `leBytes*`, scalar MVar pinning, and
     `byte_slice_solve` content equality). Non-consuming for `Δp` and `.discarded` leaves in `Δs`.
  3. Single-chunk carving (prefix / suffix / mid) with canonical `base + k#64` residual addresses
     and simplified `Nat` lengths (`mkNatSubSmart`), plus non-consuming `ptsTo_carve_pers`.
  4. Single-chunk `ptsTo .full → |==> ptsToUninit` reclamation (exact or partial slice, keeping
     untouched prefix/suffix initialized) when `inBupd = true`.
  5. Multi-chunk greedy coalescing (both concrete and symbolic lengths, e.g. `key` + `[0#8]` →
     `key ++ [0#8]`, `take`/`readSlice`/`drop` → `input`, and mixed `ptsTo .full` + `ptsToUninit`
     chains → `|==> ptsToUninit dstAddr dstLen` when `inBupd = true`).
-/

set_option autoImplicit false

public meta section

namespace ProofLib.Core.Auto.SL

open Lean Meta Elab Tactic
open AtomSep AtomSep.IPM AtomSep.IPM.Engine

/-- Apply a proof term `prf` whose type matches `mvarId` (or leaves one continuation subgoal),
    returning the new `MVarId?` (`none` when closed, `some g'` when one subgoal remains).
    Unlike `MVarId.apply`, does NOT return pre-existing metavariables embedded inside `prf`
    (such as tracked existential witnesses or deferred pure side-condition MVars). -/
def applyExactOrOne? (mvarId : MVarId) (prf : Expr) (expectClosed : Bool) :
    MetaM (Option (Option MVarId)) := mvarId.withContext do
  let st ← saveState
  try
    if ← mvarId.isAssigned then return none
    let targetType ← mvarId.getType
    let eType ← inferType prf
    if expectClosed then
      if ← approxDefEq (isDefEq eType targetType) then
        mvarId.assign (← instantiateMVars prf)
        return some none
      restoreState st; return none
    else
      let (mvs, _, cod) ← forallMetaBoundedTelescope eType 1 .syntheticOpaque
      if mvs.size == 1 then
        if ← approxDefEq (isDefEq cod targetType) then
          let g' := mvs[0]!.mvarId!
          g'.setTag (← mvarId.getTag)
          mvarId.assign (mkApp (← instantiateMVars prf) mvs[0]!)
          g'.headBetaType
          return some (some g')
      restoreState st; return none
  catch _ =>
    restoreState st
    return none

/-- Rename duplicate `Env.leaf` names in-place (preserving the first occurrence of every name).
    Sound definitionally because `Env.interp (.leaf _ P) = P`. -/
private partial def dedupEnvExpr (env : Expr) (seen allUsed : Std.HashSet String) :
    Expr × Std.HashSet String × Std.HashSet String × Bool :=
  match env.consumeMData.getAppFnArgs with
  | (``Env.leaf, #[propTy, nmE, p]) =>
    match nmE with
    | .lit (.strVal s) =>
      if !seen.contains s then
        (env, seen.insert s, allUsed, false)
      else
        let rec pick (i : Nat) (fuel : Nat) : String :=
          if fuel == 0 then s!"{s}_dup"
          else
            let cand := s!"{s}{i}"
            if allUsed.contains cand then pick (i + 1) (fuel - 1) else cand
        let cand := pick 1 4096
        (mkApp3 (mkConst ``Env.leaf) propTy (mkStrLit cand) p,
          seen.insert cand, allUsed.insert cand, true)
    | _ => (env, seen, allUsed, false)
  | (``Env.node, #[propTy, l, r]) =>
    let (l', s1, u1, c1) := dedupEnvExpr l seen allUsed
    let (r', s2, u2, c2) := dedupEnvExpr r s1 u1
    if c1 || c2 then
      (mkApp3 (mkConst ``Env.node) propTy l' r', s2, u2, true)
    else
      (env, s2, u2, false)
  | _ => (env, seen, allUsed, false)

/-- Normalize an `EnvsEntails` goal via `normIpmGoal`, canonicalize its `IpmLogic` instance to the
    registered carrier instance (e.g. replacing `arm64V4Arch.logic` or `(progArch ...).logic` with
    `instIpmLogicAtomSep` so `ElimBupd` / `ipm update` synthesis always matches), and deduplicate
    any colliding `Env.leaf` names across `Δp`/`Δs` (preventing `pullEnvNameCtx?` from grabbing the
    wrong leaf after external IPM round-trips). -/
def canonIpmGoal (g0 : MVarId) : MetaM MVarId := do
  let g ← normIpmGoal g0
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? ty | return g
    let inst' ← match ctx.ops with
      | some ops =>
        if ctx.inst.consumeMData.isConstOf ops.ipmInst then pure ctx.inst
        else
          let cInst := mkConst ops.ipmInst
          let st ← saveState
          let ok ← try isDefEq ctx.inst cInst catch _ => pure false
          restoreState st
          pure (if ok then cInst else ctx.inst)
      | none => pure ctx.inst
    let pLeaves ← envLeaves Δp
    let sLeaves ← envLeaves Δs
    let mut allUsed : Std.HashSet String := {}
    let mut hasDup := false
    for (nm, _) in pLeaves do
      if allUsed.contains nm then hasDup := true else allUsed := allUsed.insert nm
    for (nm, _) in sLeaves do
      if allUsed.contains nm then hasDup := true else allUsed := allUsed.insert nm
    let (Δp', Δs', dedupChanged) :=
      if !hasDup then (Δp, Δs, false)
      else
        let (dp', s1, u1, c1) := dedupEnvExpr Δp {} allUsed
        let (ds', _, _, c2) := dedupEnvExpr Δs s1 u1
        (dp', ds', c1 || c2)
    if inst' == ctx.inst && !dedupChanged then return g
    let newTy := mkApp5 (mkConst ``EnvsEntails) ctx.propTy inst' Δp' Δs' Q
    try g.replaceTargetDefEq newTy catch _ => return g

/-- Recognize `|==> inner`, unfolding reducible `abbrev`s at the head when needed. -/
def isBupdR? (ctx : IpmCtx) (q : Expr) : MetaM (Option Expr) := do
  if let some inner := ctx.isBupd? q then return some inner
  let qW := (← whnfR q).consumeMData
  if qW != q.consumeMData then return ctx.isBupd? qW
  return none

/-- Fast `O(1)` `ElimBupd Q` synthesis via typeclass search only (never invokes the registered
    `wpBlockTerm` `blockAbsorbsBupd` `whnf` fallback). Tries the canonical registered `IpmLogic`
    instance, `ctx.inst`, and (for V4/V5 WP goals) `A.logic` when definitionally equal to `ctx.inst`. -/
def trySynthElimBupdFast? (ctx : IpmCtx) (q : Expr) : MetaM (Option Expr) := do
  let tryInst (c : IpmCtx) (checkEq : Bool) : MetaM (Option Expr) := do
    if checkEq && c.inst != ctx.inst then
      let st ← saveState
      let ok ← try isDefEq c.inst ctx.inst catch _ => pure false
      restoreState st
      if !ok then return none
    let goalTy := mkApp3 (mkConst ``AtomSep.IPM.ElimBupd) c.propTy c.inst q
    withCtxIpmLogicExpr c do
      try synthInstance? goalTy catch _ => return none
  if let some ops := ctx.ops then
    if !ctx.inst.consumeMData.isConstOf ops.ipmInst then
      if let some eb ← tryInst (IpmCtx.ofOps ops) true then return some eb
  if let some eb ← tryInst ctx false then return some eb
  -- Also probe `A.logic` (and underlying base arch of `progArch`/`progArchN`) for polymorphic
  -- V5 `ElimBupd` instances keyed on `A.logic`.
  let qW := (← whnfR q).consumeMData
  if let some nm := qW.getAppFn.constName? then
    let s := nm.toString
    if (s == "ProofLib.V4.wpOps" || s == "ProofLib.V4.wpTerm" ||
        s == "ProofLib.V4.wpBlockTerm" || s == "ProofLib.V4.wpFnTerm") &&
        qW.getAppNumArgs >= 2 && (← getEnv).contains `ProofLib.V4.V4Arch.logic then
      let arch := qW.getArg! 1
      let aLogic := mkApp2 (mkConst `ProofLib.V4.V4Arch.logic) ctx.propTy arch
      if let some eb ← tryInst { ctx with inst := aLogic } true then return some eb
      let archW := (← whnfR arch).consumeMData
      if let some an := archW.getAppFn.constName? then
        let ans := an.toString
        if (ans == "ProofLib.Core.V5.progArch" || ans == "ProofLib.Core.V5.progArchN") &&
            archW.getAppNumArgs >= 2 then
          let bLogic := mkApp2 (mkConst `ProofLib.V4.V4Arch.logic) ctx.propTy (archW.getArg! 1)
          if let some eb ← tryInst { ctx with inst := bLogic } true then return some eb
  return none

/-- Names for extended `wpBlockTerm` / `wpFnTerm` `ElimBupd` synthesis (supports `.load`, `.store`,
    `.storeAtm`, `.callInd`, `.tailCallInd`, `.undef`, `.pure`, plus raw `V4Arch`, `progArch`,
    and `progArchN`). -/
structure AutoWpBlockElimBupdNames where
  wpBlockTermName : Name
  wpFnTermName : Name
  progArchName : Name
  progArchNName : Name
  erasedName : Name
  hasSyscallFrameName : Name
  valTyName : Name
  blockAbsorbsBupdAutoName : Name
  wpBlockTermBupdProgName : Name
  wpBlockTermBupdProgFalseName : Name
  wpBlockTermBupdProgNName : Name
  wpBlockTermBupdProgNFalseName : Name
  wpBlockTermBupdRawName : Name
  wpBlockTermBupdRawFalseName : Name
  deriving Inhabited

/-- Environment extension registering extended `ElimBupd` solvers for `wpBlockTerm` / `wpFnTerm`. -/
initialize autoWpBlockElimBupdExt :
    SimplePersistentEnvExtension AutoWpBlockElimBupdNames (Array AutoWpBlockElimBupdNames) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun as => as.foldl (· ++ ·) #[]
    addEntryFn := fun s e => s.push e
  }

/-- Register an extended `wpBlockTerm` `ElimBupd` solver for `trySynthElimBupdFull?`. -/
def registerAutoWpBlockElimBupd (cfg : AutoWpBlockElimBupdNames) : MetaM Unit :=
  modifyEnv (autoWpBlockElimBupdExt.addEntry · cfg)

/-- Try synthesizing `ElimBupd q` via a registered extended `AutoWpBlockElimBupdNames` entry
    (covering `progArch`, `progArchN`, AND raw `V4Arch` with `.load`/`.store`/`.storeAtm`/
    `.callInd`/`.tailCallInd`/`.undef`). -/
private def trySynthAutoWpBlockElimBupd? (ctx : IpmCtx) (q : Expr)
    (cfg : AutoWpBlockElimBupdNames) : MetaM (Option Expr) := do
  let mut qW ← whnfR q
  if qW.isAppOfArity cfg.wpFnTermName 11 then
    if let some qU ← unfoldDefinition? qW then
      qW ← whnfR qU
  if !qW.isAppOfArity cfg.wpBlockTermName 12 then return none
  let ba := qW.getAppArgs
  if !(← whnfR ba[2]!).isConstOf cfg.erasedName then return none
  let archW ← whnfR ba[1]!
  let (mode, baseArch, P?, ext, callCfg, onExit, dOpt) :
      Nat × Expr × Option Expr × Expr × Expr × Expr × Option Expr ←
    if archW.isAppOfArity cfg.progArchName 7 then
      let pa := archW.getAppArgs
      if !(← whnfR pa[2]!).isConstOf cfg.erasedName then return none
      pure (1, pa[1]!, some pa[3]!, pa[4]!, pa[5]!, pa[6]!, none)
    else if archW.isAppOfArity cfg.progArchNName 8 then
      let pa := archW.getAppArgs
      if !(← whnfR pa[2]!).isConstOf cfg.erasedName then return none
      pure (2, pa[1]!, some pa[3]!, pa[4]!, pa[5]!, pa[6]!, some pa[7]!)
    else
      pure (0, ba[1]!, none, ba[3]!, ba[4]!, ba[9]!, none)
  let (fn, ab, post, tailPost, blkId, args) := (ba[5]!, ba[6]!, ba[7]!, ba[8]!, ba[10]!, ba[11]!)
  let sysInst? ← if mode == 0 then pure none else do
    let sysTy ← mkAppOptM cfg.hasSyscallFrameName
      #[some ctx.propTy, some baseArch, some (mkConst cfg.erasedName)]
    synthInstance? sysTy
  if mode != 0 && sysInst?.isNone then return none
  let allowDirect := mkConst (if mode == 0 then ``Bool.false else ``Bool.true)
  let valListTy := mkApp (mkConst ``List [Level.zero]) (mkConst cfg.valTyName)
  let tryWithPost (postBupd : Bool) : MetaM (Option Expr) := do
    let bConst := mkConst (if postBupd then ``Bool.true else ``Bool.false)
    let checkExpr := mkApp5 (mkConst cfg.blockAbsorbsBupdAutoName)
      allowDirect fn (mkNatLit 16) blkId bConst
    let reduced ← withTransparency .default <| whnf checkExpr
    if !reduced.isConstOf ``Bool.true then return none
    let hOk := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Bool) (mkConst ``Bool.true)
    let hOkTy ← mkEq checkExpr (mkConst ``Bool.true)
    if !(← isDefEq (← inferType hOk) hOkTy) then return none
    let elimPf ← if postBupd then
      let allElimTy ← withLocalDeclD `vs valListTy fun vs =>
        mkForallFVars #[vs] (mkApp3 (mkConst ``AtomSep.IPM.ElimBupd) ctx.propTy ctx.inst (Expr.beta post #[vs]))
      let some postInst ← withCtxIpmLogicExpr ctx (synthInstance? allElimTy) | return none
      let hPost ← withLocalDeclD `hTrue (← mkEq (mkConst ``Bool.true) (mkConst ``Bool.true)) fun hTrue =>
        withLocalDeclD `vs valListTy fun vs => do
          let eInst := mkApp postInst vs
          let pf := mkApp4 (mkConst ``AtomSep.IPM.ElimBupd.elim_bupd) ctx.propTy ctx.inst (Expr.beta post #[vs]) eInst
          mkLambdaFVars #[hTrue, vs] pf
      if mode == 2 then
        mkAppOptM cfg.wpBlockTermBupdProgNName
          #[some ctx.propTy, some baseArch, P?, some ext, some callCfg, some fn, some ab,
            some post, some tailPost, some onExit, dOpt, sysInst?,
            some (mkNatLit 16), some blkId, some args, some bConst, some hPost, some hOk]
      else if mode == 1 then
        mkAppOptM cfg.wpBlockTermBupdProgName
          #[some ctx.propTy, some baseArch, P?, some ext, some callCfg, some fn, some ab,
            some post, some tailPost, some onExit, sysInst?,
            some (mkNatLit 16), some blkId, some args, some bConst, some hPost, some hOk]
      else
        mkAppOptM cfg.wpBlockTermBupdRawName
          #[some ctx.propTy, some baseArch, some ext, some callCfg, some fn, some ab,
            some post, some tailPost, some onExit,
            some (mkNatLit 16), some blkId, some args, some bConst, some hPost, some hOk]
    else
      if mode == 2 then
        mkAppOptM cfg.wpBlockTermBupdProgNFalseName
          #[some ctx.propTy, some baseArch, P?, some ext, some callCfg, some fn, some ab,
            some post, some tailPost, some onExit, dOpt, sysInst?,
            some (mkNatLit 16), some blkId, some args, some hOk]
      else if mode == 1 then
        mkAppOptM cfg.wpBlockTermBupdProgFalseName
          #[some ctx.propTy, some baseArch, P?, some ext, some callCfg, some fn, some ab,
            some post, some tailPost, some onExit, sysInst?,
            some (mkNatLit 16), some blkId, some args, some hOk]
      else
        mkAppOptM cfg.wpBlockTermBupdRawFalseName
          #[some ctx.propTy, some baseArch, some ext, some callCfg, some fn, some ab,
            some post, some tailPost, some onExit,
            some (mkNatLit 16), some blkId, some args, some hOk]
    let instPf ← mkAppOptM ``AtomSep.IPM.ElimBupd.mk #[some ctx.propTy, some ctx.inst, some qW, some elimPf]
    let goalTy := mkApp3 (mkConst ``AtomSep.IPM.ElimBupd) ctx.propTy ctx.inst q
    if ← isDefEq (← inferType instPf) goalTy then
      return some instPf
    return none
  if let some pf ← tryWithPost false then return some pf
  tryWithPost true

/-- Full `ElimBupd Q` synthesis: tries `trySynthElimBupdFast?` first, then falls back (under a
    heartbeat cap) to registered extended `AutoWpBlockElimBupdNames` solvers and `trySynthElimBupdCtx?`
    using the canonical `IpmLogic` instance when available. -/
def trySynthElimBupdFull? (ctx : IpmCtx) (q : Expr) (budgetOpt : Nat := 20000) :
    MetaM (Option Expr) := do
  if let some eb ← trySynthElimBupdFast? ctx q then return some eb
  let canonCtx ← match ctx.ops with
    | some ops =>
      if ctx.inst.consumeMData.isConstOf ops.ipmInst then pure ctx
      else
        let cInst := mkConst ops.ipmInst
        let st ← saveState
        let ok ← try isDefEq ctx.inst cInst catch _ => pure false
        restoreState st
        pure (if ok then { ctx with inst := cInst } else ctx)
    | none => pure ctx
  withCappedMeta? budgetOpt do
    for cfg in autoWpBlockElimBupdExt.getState (← getEnv) do
      if let some eb ← (try trySynthAutoWpBlockElimBupd? canonCtx q cfg catch _ => pure none) then
        return some eb
    trySynthElimBupdCtx? canonCtx q

/-- Apply a `frame_spatial_*` (exact or left-of-`rest?`, plain or `inBupd`) lemma given:
    - `hpull : Δs.interp = P ∗ Δrem.interp`
    - `he : P ⊢ target` (if `res? = none, heBupd = false`),
      `P ⊢ |==> target` (if `res? = none, heBupd = true`),
      `P ⊢ target ∗ R` (if `res? = some (nm, R), heBupd = false`),
      `P ⊢ |==> (target ∗ R)` (if `res? = some (nm, R), heBupd = true`). -/
def applySpatialFrame? (ctx : IpmCtx) (mvarId : MVarId)
    (Δp Δs Δrem p target : Expr) (rest? : Option Expr) (inBupd heBupd : Bool)
    (hpull he : Expr) (res? : Option (String × Expr)) : MetaM (Option (Option MVarId)) := do
  if heBupd && !inBupd then return none
  match rest?, res?, inBupd, heBupd with
  | none, none, false, false =>
    let prf := ctx.mkApp ``EnvsEntails.elim_spatial_exact #[Δp, Δs, Δrem, p, target, hpull, he]
    applyExactOrOne? mvarId prf true
  | none, none, true, false =>
    let prf := ctx.mkApp ``frame_spatial_exact_into_bupd #[Δp, Δs, Δrem, p, target, hpull, he]
    applyExactOrOne? mvarId prf true
  | none, none, true, true =>
    let prf := ctx.mkApp ``frame_spatial_exact_bupd #[Δp, Δs, Δrem, p, target, hpull, he]
    applyExactOrOne? mvarId prf true
  | none, some (_, r), false, false =>
    let prf := ctx.mkApp ``frame_spatial_biabduct_exact #[Δp, Δs, Δrem, p, target, r, hpull, he]
    applyExactOrOne? mvarId prf true
  | none, some (_, r), true, false =>
    let prf := ctx.mkApp ``frame_spatial_biabduct_into_bupd_exact #[Δp, Δs, Δrem, p, target, r, hpull, he]
    applyExactOrOne? mvarId prf true
  | none, some (_, r), true, true =>
    let prf := ctx.mkApp ``frame_spatial_biabduct_bupd_exact #[Δp, Δs, Δrem, p, target, r, hpull, he]
    applyExactOrOne? mvarId prf true
  | some q2, none, false, false =>
    let prf := ctx.mkApp ``EnvsEntails.frame_spatial_left #[Δp, Δs, Δrem, p, target, q2, hpull, he]
    applyExactOrOne? mvarId prf false
  | some q2, none, true, false =>
    let prf := ctx.mkApp ``EnvsEntails.frame_spatial_into_bupd_left #[Δp, Δs, Δrem, p, target, q2, hpull, he]
    applyExactOrOne? mvarId prf false
  | some q2, none, true, true =>
    let prf := ctx.mkApp ``EnvsEntails.frame_spatial_bupd_left #[Δp, Δs, Δrem, p, target, q2, hpull, he]
    applyExactOrOne? mvarId prf false
  | some q2, some (nm, r), false, false =>
    let prf := ctx.mkApp ``frame_spatial_biabduct_left #[mkStrLit nm, Δp, Δs, Δrem, p, target, r, q2, hpull, he]
    applyExactOrOne? mvarId prf false
  | some q2, some (nm, r), true, false =>
    let prf := ctx.mkApp ``frame_spatial_biabduct_into_bupd_left #[mkStrLit nm, Δp, Δs, Δrem, p, target, r, q2, hpull, he]
    applyExactOrOne? mvarId prf false
  | some q2, some (nm, r), true, true =>
    let prf := ctx.mkApp ``frame_spatial_biabduct_bupd_left #[mkStrLit nm, Δp, Δs, Δrem, p, target, r, q2, hpull, he]
    applyExactOrOne? mvarId prf false
  | _, _, false, true => return none

/-- Apply a non-consuming persistent frame from `Δp` (`he : P ⊢ target`). -/
def applyPersFrame? (ctx : IpmCtx) (mvarId : MVarId)
    (Δp ΔpRem Δs p target : Expr) (rest? : Option Expr) (inBupd : Bool)
    (hpull he : Expr) : MetaM (Option (Option MVarId)) := do
  match rest?, inBupd with
  | none, false =>
    applyExactOrOne? mvarId (ctx.mkApp ``EnvsEntails.elim_pers_exact #[Δp, ΔpRem, Δs, p, target, hpull, he]) true
  | none, true =>
    applyExactOrOne? mvarId (ctx.mkApp ``frame_pers_bupd_exact #[Δp, ΔpRem, Δs, p, target, hpull, he]) true
  | some q2, false =>
    applyExactOrOne? mvarId (ctx.mkApp ``EnvsEntails.frame_pers_left #[Δp, ΔpRem, Δs, p, target, q2, hpull, he]) false
  | some q2, true =>
    applyExactOrOne? mvarId (ctx.mkApp ``frame_pers_bupd_left #[Δp, ΔpRem, Δs, p, target, q2, hpull, he]) false

/-- Apply a non-consuming frame of a persistent leaf in `Δs` (`hpers : L.Persistent P`, `he : P ⊢ target`). -/
def applySpatialPersFrame? (ctx : IpmCtx) (mvarId : MVarId)
    (Δp Δs Δrem p target : Expr) (rest? : Option Expr) (inBupd : Bool)
    (hpull hpers he : Expr) : MetaM (Option (Option MVarId)) := do
  match rest?, inBupd with
  | none, false =>
    applyExactOrOne? mvarId (ctx.mkApp ``EnvsEntails.elim_spatial_exact #[Δp, Δs, Δrem, p, target, hpull, he]) true
  | none, true =>
    applyExactOrOne? mvarId (ctx.mkApp ``frame_spatial_exact_into_bupd #[Δp, Δs, Δrem, p, target, hpull, he]) true
  | some q2, false =>
    applyExactOrOne? mvarId (ctx.mkApp ``frame_spatial_pers_left #[Δp, Δs, Δrem, p, target, q2, hpull, hpers, he]) false
  | some q2, true =>
    applyExactOrOne? mvarId (ctx.mkApp ``frame_spatial_pers_bupd_left #[Δp, Δs, Δrem, p, target, q2, hpull, hpers, he]) false

/-- Apply an `emp ⊢ target` frame (for `ptsTo _ _ []` and `ptsToUninit _ 0`). -/
private def applyEmpFrame? (ctx : IpmCtx) (mvarId : MVarId)
    (Δp Δs target : Expr) (rest? : Option Expr) (inBupd : Bool) (he : Expr) :
    MetaM (Option (Option MVarId)) := do
  match rest?, inBupd with
  | none, false => applyExactOrOne? mvarId (ctx.mkApp ``frame_emp_entails_exact #[Δp, Δs, target, he]) true
  | none, true => applyExactOrOne? mvarId (ctx.mkApp ``frame_emp_entails_bupd_exact #[Δp, Δs, target, he]) true
  | some q2, false => applyExactOrOne? mvarId (ctx.mkApp ``frame_emp_entails_left #[Δp, Δs, target, q2, he]) false
  | some q2, true => applyExactOrOne? mvarId (ctx.mkApp ``frame_emp_entails_bupd_left #[Δp, Δs, target, q2, he]) false

/-- Split a newly pushed `∗` residual leaf `nm` (produced by a 3-way mid carve) into two clean
    leaves in `Δs` and normalize `Env.mkNode`. -/
private def splitResidualIfConj (mvarId : MVarId) (nm : String) : MetaM MVarId := do
  let g ← normIpmGoal mvarId
  autoSplitSpatial g nm

/-- Match two `Dfrac` expressions up to reducible `isDefEq` (pins MVar `?dq`). -/
private def matchDfrac? (dq1 dq2 : Expr) : MetaM (Option Expr) := do
  let d1 ← instantiateMVars dq1
  let d2 ← instantiateMVars dq2
  if d1 == d2 then return some (← mkEqRefl d1)
  let st ← saveState
  if ← (try withTransparency .reducible (isDefEq d1 d2) catch _ => pure false) then
    return some (← mkEqRefl d1)
  restoreState st
  return none

/-- Build `List.take n bs` and `List.drop n bs` for `List (BitVec 8)`. -/
private def mkByteTake (n bs : Expr) : Expr :=
  mkApp3 (mkConst ``List.take [Level.zero]) (mkApp (mkConst ``BitVec) (mkNatLit 8)) n bs

private def mkByteDrop (n bs : Expr) : Expr :=
  mkApp3 (mkConst ``List.drop [Level.zero]) (mkApp (mkConst ``BitVec) (mkNatLit 8)) n bs

/-- Best-effort length expression for a target `dstBs : List (BitVec 8)` (used during carving). -/
private def targetByteLenExpr (dstBs : Expr) (reqLen? : Option Expr) : Option Expr :=
  match reqLen? with
  | some l => some l
  | none =>
    if let some l := fastByteListLen? dstBs then some l
    else
      let d := dstBs.consumeMData
      if d.isAppOfArity ``AtomSep.Pure.readSlice 3 then some (d.getArg! 2)
      else if d.isAppOfArity ``List.take 3 then some (d.getArg! 1)
      else if d.hasExprMVar then none
      else some (mkByteListLen dstBs)

/-- Compute a clean canonical `tailN` for `total - used` plus proof `total - used = tailN`. -/
private def mkTailLen (total used : Expr) : MetaM (Expr × Expr) := do
  let raw ← mkAppM ``HSub.hSub #[total, used]
  let smart ← mkNatSubSmart total used
  if smart == raw then return (raw, ← mkEqRefl raw)
  if let some h ← proveNatProp? (← mkEq raw smart) 12000 then
    return (smart, h)
  return (raw, ← mkEqRefl raw)

/-- Compute a clean canonical `sum` for `a + b` plus proof `a + b = sum`. -/
private def mkSumLen (a b : Expr) : MetaM (Expr × Expr) := do
  let raw ← mkAppM ``HAdd.hAdd #[a, b]
  let smart ← mkNatAddSmart a b
  if smart == raw then return (raw, ← mkEqRefl raw)
  if let some h ← proveNatProp? (← mkEq raw smart) 12000 then
    return (smart, h)
  return (raw, ← mkEqRefl raw)

/-- Check if `target` is empty `ptsTo _ _ []` (or `bs.length = 0`) and close/frame it from `emp`. -/
private def tryFrameEmptyPtsTo? (ctx : IpmCtx) (mvarId : MVarId)
    (Δp Δs target dstAddr dstDq dstBs : Expr) (rest? : Option Expr) (inBupd : Bool) :
    MetaM (Option (Option MVarId)) := do
  let bs ← instantiateMVars dstBs
  if bs.hasExprMVar then return none
  if bs.consumeMData.isAppOfArity ``List.nil 1 then
    let he := ctx.mkApp ``emp_to_ptsTo_nil #[dstAddr, dstDq, bs, ← mkEqRefl bs]
    return ← applyEmpFrame? ctx mvarId Δp Δs target rest? inBupd he
  if let some l := fastByteListLen? bs >>= evalFastNat? then
    if l != 0 then return none
    let hLen ← proveNatProp? (← mkEq (mkByteListLen bs) (mkNatLit 0)) 8000
    let some hl := hLen | return none
    let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
    let hNil := mkApp3 (mkConst ``ByteSlice.list_eq_nil_of_length_zero [Level.zero]) bv8 bs hl
    let he := ctx.mkApp ``emp_to_ptsTo_nil #[dstAddr, dstDq, bs, hNil]
    return ← applyEmpFrame? ctx mvarId Δp Δs target rest? inBupd he
  return none

/-- Try to frame `ptsTo dstAddr dstDq dstBs` by exact/affine-address match against a single leaf
    in `Δp` or `Δs`. `allowCtx` enables `bv_nat` for aliased pointers. -/
private def tryExactPtsTo? (ctx : IpmCtx) (mvarId : MVarId)
    (Δp Δs target dstAddr dstDq dstBs : Expr) (rest? : Option Expr) (inBupd allowCtx : Bool)
    (useSmt : Bool) : MetaM (Option (Option MVarId)) := do
  let pLeaves ← envLeaves Δp
  let sLeaves ← envLeaves Δs
  let tryLeaf (isPersEnv : Bool) (nm : String) (leaf : Expr) : MetaM (Option (Option MVarId)) := do
    let some (.ptsTo pAddr pDq pBs _) ← matchMemAtom? ctx leaf | return none
    let st ← saveState
    let some hAddr ← proveBv64Eq? pAddr dstAddr allowCtx 6000 | do restoreState st; return none
    let some hDq ← matchDfrac? pDq dstDq | do restoreState st; return none
    let some hBs ← proveByteListEq? pBs dstBs useSmt 20000 | do restoreState st; return none
    let he := ctx.mkApp ``ptsTo_eq_entails #[pAddr, dstAddr, pDq, dstDq, pBs, dstBs, hAddr, hDq, hBs]
    if isPersEnv then
      let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δp nm | do restoreState st; return none
      if let some r ← applyPersFrame? ctx mvarId Δp rem Δs leaf target rest? inBupd hpull he then
        return some r
    else
      let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δs nm | do restoreState st; return none
      if ← isDfracDiscarded pDq then
        let hpers := ctx.mkApp ``ptsTo_discarded_persistent #[pAddr, pBs]
        if let some r ← applySpatialPersFrame? ctx mvarId Δp Δs rem leaf target rest? inBupd hpull hpers he then
          return some r
      if let some r ← applySpatialFrame? ctx mvarId Δp Δs rem leaf target rest? inBupd false hpull he none then
        return some r
    restoreState st
    return none
  for (nm, leaf) in pLeaves do
    if let some r ← tryLeaf true nm leaf then return some r
  for (nm, leaf) in sLeaves do
    if let some r ← tryLeaf false nm leaf then return some r
  return none

/-- Try to carve `ptsTo dstAddr dstDq dstBs` out of a single larger `ptsTo base dq bs` leaf in
    `Δp` (non-consuming) or `Δs` (prefix / suffix / 3-way mid split with canonical addresses). -/
private def tryCarvePtsTo? (ctx : IpmCtx) (mvarId : MVarId)
    (Δp Δs target dstAddr dstDq dstBs : Expr) (rest? : Option Expr) (inBupd allowCtx : Bool)
    (reqLen? : Option Expr) (useSmt : Bool) : MetaM (Option (Option MVarId)) := do
  let some lenE := targetByteLenExpr dstBs reqLen? | return none
  let pLeaves ← envLeaves Δp
  let sLeaves ← envLeaves Δs
  let tryLeaf (isPersEnv : Bool) (nm : String) (leaf : Expr) : MetaM (Option (Option MVarId)) := do
    let some (.ptsTo base dq bs isScalar) ← matchMemAtom? ctx leaf | return none
    -- Avoid splitting a typed scalar cell unless target is strictly smaller and concrete.
    if isScalar then
      match fastByteListLen? bs >>= evalFastNat?, evalFastNat? lenE with
      | some bl, some tl => if tl >= bl then return none
      | _, _ => return none
    let cands ← resolveAddrDiff? dstAddr base allowCtx
    for (offE, hOff) in cands do
      let st ← saveState
      let some hDq ← matchDfrac? dq dstDq | do restoreState st; continue
      let bsLen := mkByteListLen bs
      let isZeroOff := evalFastNat? offE == some 0
      let sumRaw ← mkAppM ``HAdd.hAdd #[offE, lenE]
      let some hBnd ← proveNatProp? (← mkAppM ``LE.le #[sumRaw, bsLen]) 15000
        | do restoreState st; continue
      let isDisc ← isDfracDiscarded dq
      if isPersEnv || isDisc then
        let sliceBs := mkByteTake lenE (mkByteDrop offE bs)
        let some hBs ← proveByteListEq? sliceBs dstBs useSmt 20000 | do restoreState st; continue
        let he := ctx.mkApp ``ptsTo_carve_pers
          #[base, dstAddr, dq, dstDq, bs, dstBs, offE, lenE, hOff, hDq, hBnd, hBs]
        if isPersEnv then
          let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δp nm | do restoreState st; continue
          if let some r ← applyPersFrame? ctx mvarId Δp rem Δs leaf target rest? inBupd hpull he then
            return some r
        else
          let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δs nm | do restoreState st; continue
          let hpers := ctx.mkApp ``ptsTo_discarded_persistent #[base, bs]
          if let some r ← applySpatialPersFrame? ctx mvarId Δp Δs rem leaf target rest? inBupd hpull hpers he then
            return some r
        restoreState st; continue
      -- Spatial (consuming) carve: prefix, suffix, or mid.
      let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δs nm | do restoreState st; continue
      let resNm ← freshName Δp rem nm
      if isZeroOff then
        let some hBaseEq ← proveBv64Eq? base dstAddr true 12000 | do restoreState st; continue
        let some hLe ← proveNatProp? (← mkAppM ``LE.le #[lenE, bsLen]) 12000 | do restoreState st; continue
        let some hBs ← proveByteListEq? (mkByteTake lenE bs) dstBs useSmt 20000 | do restoreState st; continue
        let (tailA, hTailA) ← mkCanonAddr base lenE
        let he := ctx.mkApp ``ptsTo_carve_prefix
          #[base, dstAddr, tailA, dq, dstDq, bs, dstBs, lenE, hBaseEq, hDq, hLe, hBs, hTailA]
        let rExpr := ctx.mkPtsTo tailA dq (mkByteDrop lenE bs)
        if let some r ← applySpatialFrame? ctx mvarId Δp Δs rem leaf target rest? inBupd false hpull he (some (resNm, rExpr)) then
          match r with
          | some g' => return some (some (← normIpmGoal g'))
          | none => return some none
      else if let some hEndEq ← proveNatProp? (← mkEq sumRaw bsLen) 10000 then
        let sliceBs := mkByteTake lenE (mkByteDrop offE bs)
        let some hBs ← proveByteListEq? sliceBs dstBs useSmt 20000 | do restoreState st; continue
        let he := ctx.mkApp ``ptsTo_carve_suffix
          #[base, dstAddr, dq, dstDq, bs, dstBs, offE, lenE, hOff, hDq, hEndEq, hBs]
        let rExpr := ctx.mkPtsTo base dq (mkByteTake offE bs)
        if let some r ← applySpatialFrame? ctx mvarId Δp Δs rem leaf target rest? inBupd false hpull he (some (resNm, rExpr)) then
          match r with
          | some g' => return some (some (← normIpmGoal g'))
          | none => return some none
      else
        let sliceBs := mkByteTake lenE (mkByteDrop offE bs)
        let some hBs ← proveByteListEq? sliceBs dstBs useSmt 20000 | do restoreState st; continue
        let (endOff, hEnd) ← mkSumLen offE lenE
        let (tailA, hTailA) ← mkCanonAddr base endOff
        let he := ctx.mkApp ``ptsTo_carve_mid
          #[base, dstAddr, tailA, dq, dstDq, bs, dstBs, offE, lenE, endOff,
            hOff, hDq, hBnd, hEnd, hBs, hTailA]
        let rExpr := ctx.mkSepConj (ctx.mkPtsTo base dq (mkByteTake offE bs))
          (ctx.mkPtsTo tailA dq (mkByteDrop endOff bs))
        if let some r ← applySpatialFrame? ctx mvarId Δp Δs rem leaf target rest? inBupd false hpull he (some (resNm, rExpr)) then
          match r with
          | some g' => return some (some (← splitResidualIfConj g' resNm))
          | none => return some none
      restoreState st
    return none
  for (nm, leaf) in pLeaves do
    if let some r ← tryLeaf true nm leaf then return some r
  for (nm, leaf) in sLeaves do
    if let some r ← tryLeaf false nm leaf then return some r
  return none

/-- Try to coalesce 2+ adjacent `ptsTo` leaves in `Δs` starting at `dstAddr` to satisfy
    `ptsTo dstAddr dstDq dstBs` (e.g. `key` + `[0#8]` → `key ++ [0#8]`, or reassembling
    `input.take off` + `readSlice input off len` + `input.drop (off + len)` → `input`). -/
private def tryCoalescePtsTo? (ctx : IpmCtx) (mvarId : MVarId)
    (Δp Δs target dstAddr dstDq dstBs : Expr) (rest? : Option Expr) (inBupd useSmt : Bool)
    (reqLen? : Option Expr) (maxChain : Nat := 12) : MetaM (Option (Option MVarId)) := do
  let sLeaves ← envLeaves Δs
  let mut chunks : Array (String × Expr × Expr × Expr × Expr) := #[] -- (nm, leaf, addr, dq, bs)
  for (nm, leaf) in sLeaves do
    if let some (.ptsTo a dq bs _) ← matchMemAtom? ctx leaf then
      chunks := chunks.push (nm, leaf, a, dq, bs)
  if chunks.size < 2 then return none
  let dstLen? := targetByteLenExpr dstBs reqLen?
  -- Find a starting chunk at `dstAddr` with matching `dq`.
  let mut startIdx? : Option Nat := none
  for i in [:chunks.size] do
    let (_, _, a, dq, _) := chunks[i]!
    let st ← saveState
    let ok := (← matchDfrac? dq dstDq).isSome && (← proveBv64Eq? a dstAddr true 6000).isSome
    restoreState st
    if ok then startIdx? := some i; break
  let some startIdx := startIdx? | return none
  let stAll ← saveState
  let (nm0, _, a0, dq0, bs0) := chunks[startIdx]!
  let some _ ← matchDfrac? dq0 dstDq | do restoreState stAll; return none
  let mut used : Array Nat := #[startIdx]
  let mut curGoal := mvarId
  let mut curNm := nm0
  let mut curBs := bs0
  let mut curLen := (fastByteListLen? bs0).getD (mkByteListLen bs0)
  for _ in [:maxChain] do
    -- Find next chunk whose address equals `a0 + ofNat curBs.length`.
    let endAddr ← mkBv64Add a0 (mkBv64OfNat (mkByteListLen curBs))
    let endAddrFast ← mkBv64Add a0 (mkBv64OfNat curLen)
    let mut next? : Option (Nat × Expr) := none
    for j in [:chunks.size] do
      if used.contains j then continue
      let (_, _, aj, dqj, _) := chunks[j]!
      let stD ← saveState
      let dqOk := (← matchDfrac? dq0 dqj).isSome
      restoreState stD
      if !dqOk then continue
      if let some hAdj ← proveBv64Eq? aj endAddr false 8000 then
        next? := some (j, hAdj); break
      if endAddrFast != endAddr then
        if (← proveBv64Eq? aj endAddrFast false 8000).isSome then
          if let some hAdj ← proveBv64Eq? aj endAddr true 12000 then
            next? := some (j, hAdj); break
    if next?.isNone then
      for j in [:chunks.size] do
        if used.contains j then continue
        let (_, _, aj, dqj, _) := chunks[j]!
        let stD ← saveState
        let dqOk := (← matchDfrac? dq0 dqj).isSome
        restoreState stD
        if !dqOk then continue
        if let some hAdj ← proveBv64Eq? aj endAddr true 12000 then
          next? := some (j, hAdj); break
    let some (j, hAdj) := next? | break
    let (nmj, _, aj, _, bsj) := chunks[j]!
    -- Merge `curNm` and `nmj` inside `curGoal`.
    let some (_, cΔp, cΔs, cQ) ← curGoal.withContext do parseEnvsEntailsCtx? (← curGoal.getType)
      | do restoreState stAll; return none
    let some (p1, rem1, hp1) ← pullEnvNameCtx? ctx cΔs curNm | do restoreState stAll; return none
    let some (p2, rem2, hp2) ← pullEnvNameCtx? ctx rem1 nmj | do restoreState stAll; return none
    let mergedBs ← mkAppM ``HAppend.hAppend #[curBs, bsj]
    let he := ctx.mkApp ``ptsTo_merge_norm #[a0, aj, dq0, curBs, bsj, mergedBs, hAdj, ← mkEqRefl mergedBs]
    let pNew := ctx.mkPtsTo a0 dq0 mergedBs
    let prf := ctx.mkApp ``replace_spatial_pair #[mkStrLit curNm, cΔp, cΔs, rem1, rem2, p1, p2, pNew, cQ, hp1, hp2, he]
    let some (some gNext) ← applyExactOrOne? curGoal prf false | do restoreState stAll; return none
    curGoal ← normIpmGoal gNext
    curBs := mergedBs
    let lenj := (fastByteListLen? bsj).getD (mkByteListLen bsj)
    curLen ← mkNatAddSmart curLen lenj
    used := used.push j
    -- Check if we now satisfy `target` (exact or carve)!
    let some (_, nΔp, nΔs, _) ← curGoal.withContext do parseEnvsEntailsCtx? (← curGoal.getType)
      | do restoreState stAll; return none
    if let some r ← tryExactPtsTo? ctx curGoal nΔp nΔs target dstAddr dstDq dstBs rest? inBupd true useSmt then
      return some r
    if let some dl := dstLen? then
      if (← proveNatProp? (← mkAppM ``LE.le #[dl, mkByteListLen curBs]) 10000).isSome then
        if let some r ← tryCarvePtsTo? ctx curGoal nΔp nΔs target dstAddr dstDq dstBs rest? inBupd true reqLen? useSmt then
          return some r
        break
  let _ := Δp
  restoreState stAll
  return none

/-- Try to frame `ptsToUninit dstAddr dstLen` from a single `ptsToUninit` leaf (exact or carve),
    or (when `inBupd = true`) from a single `ptsTo _ .full _` leaf (exact or partial reclaim). -/
private def trySingleUninit? (ctx : IpmCtx) (mvarId : MVarId)
    (Δp Δs target dstAddr dstLen : Expr) (rest? : Option Expr)
    (inBupd allowCtx allowReclaim : Bool) : MetaM (Option (Option MVarId)) := do
  let sLeaves ← envLeaves Δs
  -- Pass A: exact `ptsToUninit` match.
  for (nm, leaf) in sLeaves do
    let some (.uninit pAddr pLen) ← matchMemAtom? ctx leaf | continue
    let st ← saveState
    let some hAddr ← proveBv64Eq? pAddr dstAddr allowCtx 6000 | do restoreState st; continue
    let hLen? ←
      if dstLen.hasExprMVar then
        if ← (try withTransparency .reducible (isDefEq pLen dstLen) catch _ => pure false) then
          pure (some (← mkEqRefl pLen))
        else pure none
      else proveNatProp? (← mkEq pLen dstLen) 15000
    let some hLen := hLen? | do restoreState st; continue
    let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δs nm | do restoreState st; continue
    let he := ctx.mkApp ``ptsToUninit_eq_entails #[pAddr, dstAddr, pLen, dstLen, hAddr, hLen]
    if let some r ← applySpatialFrame? ctx mvarId Δp Δs rem leaf target rest? inBupd false hpull he none then
      return some r
    restoreState st
  if dstLen.hasExprMVar then return none
  -- Pass B: carve from a single larger `ptsToUninit`.
  for (nm, leaf) in sLeaves do
    let some (.uninit base total) ← matchMemAtom? ctx leaf | continue
    let cands ← resolveAddrDiff? dstAddr base allowCtx
    for (offE, hOff) in cands do
      let st ← saveState
      let isZeroOff := evalFastNat? offE == some 0
      let sumRaw ← mkAppM ``HAdd.hAdd #[offE, dstLen]
      let some hBnd ← proveNatProp? (← mkAppM ``LE.le #[sumRaw, total]) 15000
        | do restoreState st; continue
      let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δs nm | do restoreState st; continue
      let resNm ← freshName Δp rem nm
      if isZeroOff then
        let some hBaseEq ← proveBv64Eq? base dstAddr true 12000 | do restoreState st; continue
        -- Check exact length first (no 0-byte tail).
        if let some hEq ← proveNatProp? (← mkEq total dstLen) 8000 then
          let he := ctx.mkApp ``ptsToUninit_eq_entails #[base, dstAddr, total, dstLen, hBaseEq, hEq]
          if let some r ← applySpatialFrame? ctx mvarId Δp Δs rem leaf target rest? inBupd false hpull he none then
            return some r
        let some hLe ← proveNatProp? (← mkAppM ``LE.le #[dstLen, total]) 12000 | do restoreState st; continue
        let (tailA, hTailA) ← mkCanonAddr base dstLen
        let (tailN, hTailN) ← mkTailLen total dstLen
        let he := ctx.mkApp ``ptsToUninit_carve_prefix
          #[base, dstAddr, tailA, total, dstLen, tailN, hBaseEq, hLe, hTailA, hTailN]
        let rExpr := ctx.mkPtsToUninit tailA tailN
        if let some r ← applySpatialFrame? ctx mvarId Δp Δs rem leaf target rest? inBupd false hpull he (some (resNm, rExpr)) then
          match r with
          | some g' => return some (some (← normIpmGoal g'))
          | none => return some none
      else if let some hEndEq ← proveNatProp? (← mkEq sumRaw total) 10000 then
        let he := ctx.mkApp ``ptsToUninit_carve_suffix
          #[base, dstAddr, total, offE, dstLen, hOff, hEndEq]
        let rExpr := ctx.mkPtsToUninit base offE
        if let some r ← applySpatialFrame? ctx mvarId Δp Δs rem leaf target rest? inBupd false hpull he (some (resNm, rExpr)) then
          match r with
          | some g' => return some (some (← normIpmGoal g'))
          | none => return some none
      else
        let (tailA, hTailA) ← mkCanonAddr base sumRaw
        let (tailN, hTailN) ← mkTailLen total sumRaw
        let he := ctx.mkApp ``ptsToUninit_carve_mid
          #[base, dstAddr, tailA, total, offE, dstLen, tailN, hOff, hBnd, hTailA, hTailN]
        let rExpr := ctx.mkSepConj (ctx.mkPtsToUninit base offE) (ctx.mkPtsToUninit tailA tailN)
        if let some r ← applySpatialFrame? ctx mvarId Δp Δs rem leaf target rest? inBupd false hpull he (some (resNm, rExpr)) then
          match r with
          | some g' => return some (some (← splitResidualIfConj g' resNm))
          | none => return some none
      restoreState st
  -- Pass C: reclaim from a single `ptsTo _ .full _` leaf (when `inBupd && allowReclaim`).
  if !inBupd || !allowReclaim then return none
  for (nm, leaf) in sLeaves do
    let some (.ptsTo base dq bs _) ← matchMemAtom? ctx leaf | continue
    if !(← isDfracFull dq) then continue
    let st ← saveState
    if let some hAddr ← proveBv64Eq? base dstAddr allowCtx 6000 then
      if let some hLen ← proveNatProp? (← mkEq (mkByteListLen bs) dstLen) 15000 then
        if let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δs nm then
          let he := ctx.mkApp ``ptsTo_to_uninit_eq #[base, dstAddr, bs, dstLen, hAddr, hLen]
          if let some r ← applySpatialFrame? ctx mvarId Δp Δs rem leaf target rest? true true hpull he none then
            return some r
    restoreState st
  for (nm, leaf) in sLeaves do
    let some (.ptsTo base dq bs _) ← matchMemAtom? ctx leaf | continue
    if !(← isDfracFull dq) then continue
    let cands ← resolveAddrDiff? dstAddr base allowCtx
    for (offE, hOff) in cands do
      let st ← saveState
      let bsLen := mkByteListLen bs
      let isZeroOff := evalFastNat? offE == some 0
      let sumRaw ← mkAppM ``HAdd.hAdd #[offE, dstLen]
      let some hBnd ← proveNatProp? (← mkAppM ``LE.le #[sumRaw, bsLen]) 15000
        | do restoreState st; continue
      let some (_, rem, hpull) ← pullEnvNameCtx? ctx Δs nm | do restoreState st; continue
      let resNm ← freshName Δp rem nm
      if isZeroOff then
        let some hBaseEq ← proveBv64Eq? base dstAddr true 12000 | do restoreState st; continue
        let some hLe ← proveNatProp? (← mkAppM ``LE.le #[dstLen, bsLen]) 12000 | do restoreState st; continue
        let (tailA, hTailA) ← mkCanonAddr base dstLen
        let he := ctx.mkApp ``ptsTo_to_uninit_prefix #[base, dstAddr, tailA, bs, dstLen, hBaseEq, hLe, hTailA]
        let rExpr := ctx.mkPtsTo tailA (mkConst ``AtomSep.Dfrac.full) (mkByteDrop dstLen bs)
        if let some r ← applySpatialFrame? ctx mvarId Δp Δs rem leaf target rest? true true hpull he (some (resNm, rExpr)) then
          match r with
          | some g' => return some (some (← normIpmGoal g'))
          | none => return some none
      else if let some hEndEq ← proveNatProp? (← mkEq sumRaw bsLen) 10000 then
        let he := ctx.mkApp ``ptsTo_to_uninit_suffix #[base, dstAddr, bs, offE, dstLen, hOff, hEndEq]
        let rExpr := ctx.mkPtsTo base (mkConst ``AtomSep.Dfrac.full) (mkByteTake offE bs)
        if let some r ← applySpatialFrame? ctx mvarId Δp Δs rem leaf target rest? true true hpull he (some (resNm, rExpr)) then
          match r with
          | some g' => return some (some (← normIpmGoal g'))
          | none => return some none
      else
        let (endOff, hEnd) ← mkSumLen offE dstLen
        let (tailA, hTailA) ← mkCanonAddr base endOff
        let he := ctx.mkApp ``ptsTo_to_uninit_mid
          #[base, dstAddr, tailA, bs, offE, dstLen, endOff, hOff, hBnd, hEnd, hTailA]
        let fullE := mkConst ``AtomSep.Dfrac.full
        let rExpr := ctx.mkSepConj (ctx.mkPtsTo base fullE (mkByteTake offE bs))
          (ctx.mkPtsTo tailA fullE (mkByteDrop endOff bs))
        if let some r ← applySpatialFrame? ctx mvarId Δp Δs rem leaf target rest? true true hpull he (some (resNm, rExpr)) then
          match r with
          | some g' => return some (some (← splitResidualIfConj g' resNm))
          | none => return some none
      restoreState st
  return none

/-- A writable chunk candidate for multi-chunk `ptsToUninit` coalescing. -/
private structure WritableChunk where
  nm : String
  addr : Expr
  len : Expr
  /-- `some bs` when the chunk is `ptsTo addr .full bs` (needs `|==>` reclaim); `none` for `ptsToUninit`. -/
  initBs? : Option Expr
  deriving Inhabited

/-- Convert a `WritableChunk` leaf `c.nm` inside `g : EnvsEntails Δp Δs (|==> Q)` into
    `ptsToUninit c.addr c.len` if it was `ptsTo .full`. -/
private def ensureChunkUninit? (ctx : IpmCtx) (g : MVarId) (c : WritableChunk) :
    MetaM (Option MVarId) := do
  let some bs := c.initBs? | return some g
  let some (_, Δp, Δs, Q) ← g.withContext do parseEnvsEntailsCtx? (← g.getType) | return none
  let some qInner := ctx.isBupd? (← instantiateMVars Q) | return none
  let some (p, rem, hpull) ← pullEnvNameCtx? ctx Δs c.nm | return none
  let some hLen ← proveNatProp? (← mkEq (mkByteListLen bs) c.len) 12000 | return none
  let he := ctx.mkApp ``ptsTo_to_uninit_eq #[c.addr, c.addr, bs, c.len, ← mkEqRefl c.addr, hLen]
  let pNew := ctx.mkPtsToUninit c.addr c.len
  let prf := ctx.mkApp ``replace_spatial_bupd #[mkStrLit c.nm, Δp, Δs, rem, p, pNew, qInner, hpull, he]
  let some (some g') ← applyExactOrOne? g prf false | return none
  return some (← normIpmGoal g')

/-- Reclaim ONLY the suffix `[startOff, c.len)` of an initialized `ptsTo c.addr .full bs` leaf
    into `ptsToUninit dstAddr remLen` under `c.nm`, preserving untouched prefix bytes
    `ptsTo c.addr .full (bs.take startOff)` under a fresh name. -/
private def reclaimChunkSuffix? (ctx : IpmCtx) (g : MVarId) (c : WritableChunk)
    (startOff dstAddr remLen : Expr) : MetaM (Option MVarId) := do
  let some bs := c.initBs? | return none
  let some (_, Δp, Δs, Q) ← g.withContext do parseEnvsEntailsCtx? (← g.getType) | return none
  let some qInner := ctx.isBupd? (← instantiateMVars Q) | return none
  let some (p, rem, hpull) ← pullEnvNameCtx? ctx Δs c.nm | return none
  let some hOff ← proveBv64Eq? dstAddr (← mkBv64Add c.addr (mkBv64OfNat startOff)) true 12000
    | return none
  let sumE ← mkAppM ``HAdd.hAdd #[startOff, remLen]
  let some hEnd ← proveNatProp? (← mkEq sumE (mkByteListLen bs)) 12000 | return none
  let keepNm ← freshName Δp Δs c.nm
  let he := ctx.mkApp ``ptsTo_to_uninit_suffix #[c.addr, dstAddr, bs, startOff, remLen, hOff, hEnd]
  let p1 := ctx.mkPtsToUninit dstAddr remLen
  let p2 := ctx.mkPtsTo c.addr (mkConst ``AtomSep.Dfrac.full) (mkByteTake startOff bs)
  let prf := ctx.mkApp ``replace_spatial_bupd_split
    #[mkStrLit c.nm, mkStrLit keepNm, Δp, Δs, rem, p, p1, p2, qInner, hpull, he]
  let some (some g') ← applyExactOrOne? g prf false | return none
  return some (← normIpmGoal g')

/-- Reclaim ONLY the prefix `[0, takeLen)` of an initialized `ptsTo c.addr .full bs` leaf into
    `ptsToUninit c.addr takeLen` under `c.nm`, preserving untouched suffix bytes
    `ptsTo tailA .full (bs.drop takeLen)` under a fresh name. -/
private def reclaimChunkPrefix? (ctx : IpmCtx) (g : MVarId) (c : WritableChunk)
    (takeLen : Expr) : MetaM (Option MVarId) := do
  let some bs := c.initBs? | return none
  let some (_, Δp, Δs, Q) ← g.withContext do parseEnvsEntailsCtx? (← g.getType) | return none
  let some qInner := ctx.isBupd? (← instantiateMVars Q) | return none
  let some (p, rem, hpull) ← pullEnvNameCtx? ctx Δs c.nm | return none
  let some hLe ← proveNatProp? (← mkAppM ``LE.le #[takeLen, mkByteListLen bs]) 12000 | return none
  let (tailA, hTailA) ← mkCanonAddr c.addr takeLen
  let keepNm ← freshName Δp Δs c.nm
  let he := ctx.mkApp ``ptsTo_to_uninit_prefix
    #[c.addr, c.addr, tailA, bs, takeLen, ← mkEqRefl c.addr, hLe, hTailA]
  let p1 := ctx.mkPtsToUninit c.addr takeLen
  let p2 := ctx.mkPtsTo tailA (mkConst ``AtomSep.Dfrac.full) (mkByteDrop takeLen bs)
  let prf := ctx.mkApp ``replace_spatial_bupd_split
    #[mkStrLit c.nm, mkStrLit keepNm, Δp, Δs, rem, p, p1, p2, qInner, hpull, he]
  let some (some g') ← applyExactOrOne? g prf false | return none
  return some (← normIpmGoal g')

/-- Greedily coalesce 2+ adjacent `ptsToUninit` (and, when `inBupd`, `ptsTo .full`) leaves in `Δs`
    covering `[dstAddr, dstAddr + dstLen)` (handles both `off = 0` start and interior start,
    and trims any trailing excess via `trySingleUninit?`). -/
private def tryCoalesceUninit? (ctx : IpmCtx) (mvarId : MVarId)
    (Δs target dstAddr dstLen : Expr) (rest? : Option Expr) (inBupd : Bool)
    (maxChain : Nat := 24) : MetaM (Option (Option MVarId)) := do
  if dstLen.hasExprMVar then return none
  let sLeaves ← envLeaves Δs
  let mut chunks : Array WritableChunk := #[]
  for (nm, leaf) in sLeaves do
    match ← matchMemAtom? ctx leaf with
    | some (.uninit a n) => chunks := chunks.push { nm, addr := a, len := n, initBs? := none }
    | some (.ptsTo a dq bs _) =>
      if inBupd && (← isDfracFull dq) then
        let l := (fastByteListLen? bs).getD (mkByteListLen bs)
        chunks := chunks.push { nm, addr := a, len := l, initBs? := some bs }
    | none => pure ()
  if chunks.size < 2 then return none
  -- Find a starting chunk containing `dstAddr` (prefer exact `addr = dstAddr`, then `off < len`).
  let mut start? : Option (Nat × Expr) := none -- (idx, startOff)
  for i in [:chunks.size] do
    let c := chunks[i]!
    if (← proveBv64Eq? c.addr dstAddr false 8000).isSome then
      start? := some (i, mkNatLit 0); break
  if start?.isNone then
    for i in [:chunks.size] do
      let c := chunks[i]!
      if (← proveBv64Eq? c.addr dstAddr true 5000).isSome then
        start? := some (i, mkNatLit 0); break
  if start?.isNone then
    for i in [:chunks.size] do
      let c := chunks[i]!
      for (offE, _) in (← resolveAddrDiff? dstAddr c.addr false) do
        if (← proveNatProp? (← mkAppM ``LT.lt #[offE, c.len]) 10000).isSome then
          start? := some (i, offE); break
      if start?.isSome then break
  let some (startIdx, startOff) := start? | return none
  -- First plan the chain purely (no goal mutation until we know it covers `dstLen`!).
  let c0 := chunks[startIdx]!
  let mut used : Array Nat := #[startIdx]
  let mut plan : Array (Nat × Expr × Expr × Expr) := #[] -- (idx, hAdj, newSum, hSum)
  let mut curLen := c0.len
  let needTotal ← mkNatAddSmart startOff dstLen
  let mut covered := false
  for _ in [:maxChain] do
    let endAddr ← mkBv64Add c0.addr (mkBv64OfNat curLen)
    let mut next? : Option (Nat × Expr) := none
    for j in [:chunks.size] do
      if used.contains j then continue
      if let some hAdj ← proveBv64Eq? chunks[j]!.addr endAddr false 8000 then
        next? := some (j, hAdj); break
    if next?.isNone then
      for j in [:chunks.size] do
        if used.contains j then continue
        if let some hAdj ← proveBv64Eq? chunks[j]!.addr endAddr true 12000 then
          next? := some (j, hAdj); break
    let some (j, hAdj) := next? | break
    let (newSum, hSum) ← mkSumLen curLen chunks[j]!.len
    plan := plan.push (j, hAdj, newSum, hSum)
    used := used.push j
    curLen := newSum
    if (← proveNatProp? (← mkAppM ``LE.le #[needTotal, curLen]) 12000).isSome then
      covered := true
      break
  if !covered || plan.isEmpty then return none
  -- Execute the planned reclaim + merge chain directly in `mvarId` while preserving any untouched
  -- live prefix bytes of `c0` (when `startOff > 0` and `c0` is `ptsTo .full`) and any untouched
  -- live suffix bytes of the final chunk (when the final chunk is `ptsTo .full` and extends past
  -- `dstAddr + dstLen`).
  let stAll ← saveState
  let isInteriorInit := evalFastNat? startOff != some 0 && c0.initBs?.isSome
  let (g0, mergeBase, initAccLen, targetNeed) ← do
    if isInteriorInit then
      let (remLen, _) ← mkTailLen c0.len startOff
      let some g0 ← reclaimChunkSuffix? ctx mvarId c0 startOff dstAddr remLen
        | do restoreState stAll; return none
      pure (g0, dstAddr, remLen, dstLen)
    else
      let some g0 ← ensureChunkUninit? ctx mvarId c0
        | do restoreState stAll; return none
      pure (g0, c0.addr, c0.len, needTotal)
  let mut curGoal := g0
  let mut accLen := initAccLen
  for k in [:plan.size] do
    let (j, hAdjOrig, newSumOrig, hSumOrig) := plan[k]!
    let cj := chunks[j]!
    let isLast := k + 1 == plan.size
    -- Preserve untouched trailing live bytes when the final chunk is initialized and exceeds `targetNeed`.
    let (g1, mergeLen) ← do
      if isLast && cj.initBs?.isSome then
        let (needFromLast, _) ← mkTailLen targetNeed accLen
        let isPartial ← do
          let gt0 ← proveNatProp? (← mkAppM ``LT.lt #[mkNatLit 0, needFromLast]) 8000
          let ltLen ← proveNatProp? (← mkAppM ``LT.lt #[needFromLast, cj.len]) 10000
          pure (gt0.isSome && ltLen.isSome)
        if isPartial then
          let some gTrim ← reclaimChunkPrefix? ctx curGoal cj needFromLast
            | do restoreState stAll; return none
          pure (gTrim, needFromLast)
        else
          let some gFull ← ensureChunkUninit? ctx curGoal cj
            | do restoreState stAll; return none
          pure (gFull, cj.len)
      else
        let some gFull ← ensureChunkUninit? ctx curGoal cj
          | do restoreState stAll; return none
        pure (gFull, cj.len)
    let (hAdj, newSum, hSum) ← do
      if !isInteriorInit && mergeLen == cj.len then
        pure (hAdjOrig, newSumOrig, hSumOrig)
      else
        let endA ← mkBv64Add mergeBase (mkBv64OfNat accLen)
        let some hA ← proveBv64Eq? cj.addr endA true 12000
          | do restoreState stAll; return none
        let (ns, hs) ← mkSumLen accLen mergeLen
        pure (hA, ns, hs)
    let some (_, cΔp, cΔs, cQ) ← g1.withContext do parseEnvsEntailsCtx? (← g1.getType)
      | do restoreState stAll; return none
    let some (p1, rem1, hp1) ← pullEnvNameCtx? ctx cΔs c0.nm | do restoreState stAll; return none
    let some (p2, rem2, hp2) ← pullEnvNameCtx? ctx rem1 cj.nm | do restoreState stAll; return none
    let he := ctx.mkApp ``ptsToUninit_merge_norm #[mergeBase, cj.addr, accLen, mergeLen, newSum, hAdj, hSum]
    let pNew := ctx.mkPtsToUninit mergeBase newSum
    let prf := ctx.mkApp ``replace_spatial_pair #[mkStrLit c0.nm, cΔp, cΔs, rem1, rem2, p1, p2, pNew, cQ, hp1, hp2, he]
    let some (some g2) ← applyExactOrOne? g1 prf false | do restoreState stAll; return none
    curGoal ← normIpmGoal g2
    accLen := newSum
  let some (_, nΔp, nΔs, _) ← curGoal.withContext do parseEnvsEntailsCtx? (← curGoal.getType)
    | do restoreState stAll; return none
  if let some r ← trySingleUninit? ctx curGoal nΔp nΔs target dstAddr dstLen rest? inBupd true false then
    return some r
  restoreState stAll
  return none

/-- Main entry point: attempt to bi-abduct a memory target `target` (already at the head of
    `mvarId : EnvsEntails Δp Δs (|==>? (target ∗ rest))` or `|==>? target`).
    Returns `some none` if `mvarId` closed, `some (some g')` if `target` was framed leaving `g'`,
    or `none` if `target` is not a memory atom or could not be satisfied. -/
def tryMemAbduct? (ctx : IpmCtx) (mvarId : MVarId)
    (Δp Δs target : Expr) (rest? : Option Expr) (inBupd : Bool)
    (useSmt : Bool := false) (reqLen? : Option Expr := none) :
    MetaM (Option (Option MVarId)) := mvarId.withContext do
  let some mem ← matchMemAtom? ctx target | return none
  match mem with
  | .ptsTo dstAddr dstDq dstBs _ =>
    let dstAddr ← instantiateMVars dstAddr
    if dstAddr.hasExprMVar then return none
    if let some r ← tryFrameEmptyPtsTo? ctx mvarId Δp Δs target dstAddr dstDq dstBs rest? inBupd then
      return some r
    -- Tier 1: fast syntactic/affine exact match (no `LCtx` `bv_nat` spam).
    if let some r ← tryExactPtsTo? ctx mvarId Δp Δs target dstAddr dstDq dstBs rest? inBupd false useSmt then
      return some r
    -- Tier 2: context-aware exact match (aliased pointers).
    if let some r ← tryExactPtsTo? ctx mvarId Δp Δs target dstAddr dstDq dstBs rest? inBupd true useSmt then
      return some r
    -- Tier 3: single-chunk carve (fast affine first, then context-aware).
    if let some r ← tryCarvePtsTo? ctx mvarId Δp Δs target dstAddr dstDq dstBs rest? inBupd false reqLen? useSmt then
      return some r
    if let some r ← tryCarvePtsTo? ctx mvarId Δp Δs target dstAddr dstDq dstBs rest? inBupd true reqLen? useSmt then
      return some r
    -- Tier 4: multi-chunk coalesce (and optional carve).
    tryCoalescePtsTo? ctx mvarId Δp Δs target dstAddr dstDq dstBs rest? inBupd useSmt reqLen?
  | .uninit dstAddr dstLen =>
    let dstAddr ← instantiateMVars dstAddr
    let dstLen ← instantiateMVars dstLen
    if !dstLen.hasExprMVar && evalFastNat? dstLen == some 0 then
      let he := ctx.mkApp ``emp_to_ptsToUninit_zero #[dstAddr, dstLen, ← mkEqRefl dstLen]
      if let some r ← applyEmpFrame? ctx mvarId Δp Δs target rest? inBupd he then
        return some r
    if dstAddr.hasExprMVar then return none
    -- Tier 1: fast affine single `ptsToUninit` (exact/carve) without reclaiming initialized bytes.
    if let some r ← trySingleUninit? ctx mvarId Δp Δs target dstAddr dstLen rest? inBupd false false then
      return some r
    -- Tier 2: context-aware single `ptsToUninit` (exact/carve).
    if let some r ← trySingleUninit? ctx mvarId Δp Δs target dstAddr dstLen rest? inBupd true false then
      return some r
    -- Tier 3: single `ptsTo .full` reclaim (when `inBupd`).
    if inBupd then
      if let some r ← trySingleUninit? ctx mvarId Δp Δs target dstAddr dstLen rest? true false true then
        return some r
      if let some r ← trySingleUninit? ctx mvarId Δp Δs target dstAddr dstLen rest? true true true then
        return some r
    -- Tier 4: multi-chunk coalesce (with `ptsTo .full` reclaim when `inBupd`).
    tryCoalesceUninit? ctx mvarId Δs target dstAddr dstLen rest? inBupd

end ProofLib.Core.Auto.SL
