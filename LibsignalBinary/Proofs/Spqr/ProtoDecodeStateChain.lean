/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import Lean
public import ProofLib
public import ProofLib.VDec.V2
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateEpilogue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpoch -- proof-setup: allow-public-import
public import GeneratedLean.VDec.SpqrDecodeStateDecomp -- proof-setup: allow-public-import
import ProofLib.IPM
import ProofLib.ABI.V2
import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
import LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs
import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame
import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop
import LibsignalBinary.Proofs.Spqr.ProtoMergeLeaf
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs
import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase

/-!
# SPQR v1.6.0 Inlined `ChainPB::merge` Loop & Tag 2 Step (`ProtoDecodeStateChain`)

ProofLib V2 (`wpBlock` + `IPM` + `ABI.V2`) proof of Tag 2
(`PqRatchetState.mergeField curM 2#32 wt rest 100`, inlined `ChainPB::merge` at `depth = 99`)
inside `_RNvCs9vWyNfiRYgx_4spqr12decode_state`: blocks `B15..B20`, `B29..B38`, `B44..B67`,
`B86..B87`, `B127`. Delegates Tag 3 (`Chain.links`) and all `Chain` error funnels to
`ProtoDecodeStateChainEpoch`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChain

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails emp
  ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_assoc sepConj_emp emp_sepConj
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  bupd_mono bupd_frame_l bupd_frame_r bupd_intro length_leBytes64 length_leBytes32
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (CallSpec FnSpecAt)
open VDec.IR (AllocaId Val AllocaBaseBoundsOk)
open CryptoVerification.LibsignalSpqrV1 (ChainParamsPB ChainEpochPB ChainPB PqRatchetState spqrDecodeState)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType DecodeErr RECURSION_LIMIT
  decodeVarint decodeKey skipField mergeBytes mergeMessage
)
open CryptoVerification.SpqrV1.Prost.MessageMerge (mergeLoopBin)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn OptVersionNegotiationPBOwn
  OptChainPBOwn OptChainParamsPBOwn ChainPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word PqRatchetStatePBOwn OptPqRatchetInnerPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (
  ChainParamsPBOwn ProstSubCursorOwn prostErrStepPhys prostErrStepSlots
  mergePhysNeed mergeSlotsNeed
  decodeVarint_suffix skipField_suffix mergeBytes_suffix mergeMessage_suffix
  decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6 decodeKey_err_of_zero_tag decodeKey_ok_of_checks
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (
  wt_not_lt6 wt_lt6 ofNat_eq_iff err_ptr_ne_zero cap_add_one_ne_zero
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (
  mergeOptMessage_ok mergeOptMessage_err
  mergeInt32_ne mergeInt32_err mergeInt32_ok
  mergeUint64_ne mergeUint64_err mergeUint64_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLeaf (merge_chain_params_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (
  BudgetMode mergeMsgCanon msgPhysNeedU msgSlotsNeedU bytesCostP bytesCostS
  MaybeZeroCapByteVecOwn msgCanon_entry_props
  sub_decode_varint_u_ok sub_skip_field_u_ok sub_bytes_merge_u_ok sub_message_merge_u_ok
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (chainParamsStepCanon)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (
  SpqrDecodeStateDepsU TopLoopBudgetU pqMaxVecLen pqChainLinksLen
  spqrDecodeState_err_of_loopBin topLoopBin_err_of_field topLoopBin_step_ok
  topLoopBudgetU_step_peel
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs (
  fnSpecAt_atom_add_zero
  subDecodeVarintV2Spec fnSpecAt_subDecodeVarint
  subSkipFieldV2Spec fnSpecAt_subSkipField
  subBytesMergeV2Spec fnSpecAt_subBytesMerge
  subMessageMergeV2Spec fnSpecAt_subMessageMerge
  ptsToUninit_split_len ptsTo_u64_to_uninit add_bnd_v2 v8_after_call
)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateEpilogue (
  dsCfg ds_alloca_bounds
  ds_chk_skipField ds_chk_bytesMerge ds_chk_decodeVarint ds_chk_mergeCp
  ds_symAddr_7 ds_symAddr_8 ds_symAddr_9 ds_symAddr_10
  forget_sub_cursor_v2 DsB2Cont wp_ds_123 wp_ds_167
)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase (
  u_split0 u_split pts_split_at pts_join0 bupd_uninit_pts
  top_linear_slack sub_len_bv
  ChainFlexOwn chainFlexOwn_to_own chainPBOwn_to_flex_false
  chainFlex_default_of_writes chainParams_init_of_d8_wzr chainPB_expose_cap
  chainFlex_lens_direction chainFlex_lens_currentEpoch chainFlex_lens_sendEpoch
  chainFlex_lens_nextRoot chainFlex_lens_params
  subCursor_expose_len sub_cursor_eq_drop and7_eq2_iff_truncate8
  protoPrefixStep_chainPB_mergeField
  mergeMessage_err_of_wt mergeMessage_err_of_dv mergeMessage_err_of_underflow
  mergeMessage_err_of_eof mergeMessage_ok_of_exit mergeMessage_err_of_dk
  mergeMessage_err_of_field mergeLoopBin_step_ok
  top_chain_canon_peel ChLoopBudgetU chLoopBudgetU_enter chLoopBudgetU_exit
  chLoopBudgetU_lin_of_eof chLoopBudgetU_has_varint chLoopBudgetU_lin_of_dk_err
  chLoopBudgetU_lin_of_skip chLoopBudgetU_lin_of_field_err
  chLoopBudgetU_varint_field_has_dv chLoopBudgetU_varint_advance
  chLoopBudgetU_bytes_step chLoopBudgetU_bytes_advance
  chLoopBudgetU_params_step chLoopBudgetU_params_advance chLoopBudgetU_links_enter
)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpoch (
  DsWp ChErrPre ChLivePre ChainB30Cont pq_reclose_chain_flex
  wp_ds_128 wp_ds_142 wp_ds_143 wp_ds_144 wp_ds_145 wp_ds_164
  wp_ds_chain_push wp_ds_chain_wt0 wp_ds_39
)
open GeneratedLean.VDec.SpqrDecodeStateDecomp (
  spqrDecodeStateIR
  spqrDecodeState_ir_15 spqrDecodeState_ir_16 spqrDecodeState_ir_17 spqrDecodeState_ir_18
  spqrDecodeState_ir_19 spqrDecodeState_ir_20 spqrDecodeState_ir_29 spqrDecodeState_ir_30
  spqrDecodeState_ir_31 spqrDecodeState_ir_32 spqrDecodeState_ir_33 spqrDecodeState_ir_34
  spqrDecodeState_ir_35 spqrDecodeState_ir_36 spqrDecodeState_ir_37 spqrDecodeState_ir_38
  spqrDecodeState_ir_44 spqrDecodeState_ir_45 spqrDecodeState_ir_46 spqrDecodeState_ir_47
  spqrDecodeState_ir_48 spqrDecodeState_ir_49 spqrDecodeState_ir_50 spqrDecodeState_ir_51
  spqrDecodeState_ir_52 spqrDecodeState_ir_53 spqrDecodeState_ir_54 spqrDecodeState_ir_55
  spqrDecodeState_ir_56 spqrDecodeState_ir_57 spqrDecodeState_ir_58 spqrDecodeState_ir_59
  spqrDecodeState_ir_60 spqrDecodeState_ir_61 spqrDecodeState_ir_62 spqrDecodeState_ir_63
  spqrDecodeState_ir_64 spqrDecodeState_ir_65 spqrDecodeState_ir_66 spqrDecodeState_ir_67
  spqrDecodeState_ir_86 spqrDecodeState_ir_87 spqrDecodeState_ir_127
)


private meta def isArithProp (ty : Lean.Expr) : Bool :=
  let h := ty.cleanupAnnotations.getAppFn
  h.isConstOf ``LE.le || h.isConstOf ``LT.lt || h.isConstOf ``GE.ge ||
  h.isConstOf ``GT.gt || h.isConstOf ``Eq || h.isConstOf ``Ne ||
  h.isConstOf ``Not || h.isConstOf ``And || h.isConstOf ``Or

private meta def fvarsOverlap (a b : Lean.FVarIdSet) : Bool :=
  a.any fun fv => b.contains fv


private meta partial def pmNatVal? (e : Lean.Expr) : Option Nat :=
  let e := e.cleanupAnnotations
  if let some n := e.rawNatLit? then some n
  else if e.isAppOfArity ``OfNat.ofNat 3 then (e.getArg! 1).rawNatLit?
  else if e.isAppOfArity ``HAdd.hAdd 6 then
    match pmNatVal? (e.getArg! 4), pmNatVal? (e.getArg! 5) with
    | some a, some b => some (a + b) | _, _ => none
  else if e.isAppOfArity ``HSub.hSub 6 then
    match pmNatVal? (e.getArg! 4), pmNatVal? (e.getArg! 5) with
    | some a, some b => some (a - b) | _, _ => none
  else if e.isAppOfArity ``HMul.hMul 6 then
    match pmNatVal? (e.getArg! 4), pmNatVal? (e.getArg! 5) with
    | some a, some b => some (a * b) | _, _ => none
  else if e.isAppOfArity ``Min.min 4 then
    match pmNatVal? (e.getArg! 2), pmNatVal? (e.getArg! 3) with
    | some a, some b => some (min a b) | _, _ => none
  else if e.isAppOfArity ``Max.max 4 then
    match pmNatVal? (e.getArg! 2), pmNatVal? (e.getArg! 3) with
    | some a, some b => some (max a b) | _, _ => none
  else none

private meta def tryClosedNat (g : Lean.MVarId) : Lean.MetaM Bool := g.withContext do
  let ty := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations
  let tryClose (prf : Lean.Expr) : Lean.MetaM Bool := do
    let saved ← Lean.saveState
    try
      if ← Lean.Meta.isDefEq (← Lean.Meta.inferType prf) ty then
        g.assign prf; return true
      else Lean.restoreState saved; return false
    catch _ => Lean.restoreState saved; return false
  let rflTrue ← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.true)
  if ty.isAppOfArity ``LE.le 4 then
    if let (some a, some b) := (pmNatVal? (ty.getArg! 2), pmNatVal? (ty.getArg! 3)) then
      if a ≤ b then
        let prf := Lean.mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) (ty.getArg! 2) (ty.getArg! 3) rflTrue
        if (← tryClose prf) then return true
  else if ty.isAppOfArity ``LT.lt 4 then
    if let (some a, some b) := (pmNatVal? (ty.getArg! 2), pmNatVal? (ty.getArg! 3)) then
      if a < b then
        let prf := Lean.mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) (Lean.mkApp (Lean.mkConst ``Nat.succ) (ty.getArg! 2)) (ty.getArg! 3) rflTrue
        if (← tryClose prf) then return true
  else if let some (_, l, r) := ty.eq? then
    if let (some a, some b) := (pmNatVal? l, pmNatVal? r) then
      if a == b then
        if (← tryClose (← Lean.Meta.mkEqRefl l)) then return true
  return false

private meta def tryRewriteEqAndClose (g : Lean.MVarId) : Lean.MetaM Bool := g.withContext do
  if (← tryClosedNat g) then return true
  let ty := (← Lean.instantiateMVars (← g.getType)).cleanupAnnotations
  let seed := (Lean.collectFVars {} ty).fvarSet
  if seed.isEmpty then return false
  let lctx ← Lean.getLCtx
  let mut eqs : Array Lean.Expr := #[]
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let dty := (← Lean.instantiateMVars decl.type).cleanupAnnotations
    if let some (_, dl, dr) := dty.eq? then
      if (pmNatVal? dr).isSome then
        let dfvs := (Lean.collectFVars {} dl).fvarSet
        if fvarsOverlap dfvs seed then
          eqs := eqs.push decl.toExpr
  if eqs.isEmpty then return false
  let saved ← Lean.saveState
  try
    let mut curG := g
    for heq in eqs do
      let res? ← curG.withContext do
        try
          let res ← curG.rewrite (← curG.getType) heq false
          let g' ← curG.replaceTargetEq res.eNew res.eqProof
          return some g'
        catch _ => return none
      if let some g' := res? then
        curG := g'
        if (← tryClosedNat curG) then return true
    Lean.restoreState saved
    return false
  catch _ =>
    Lean.restoreState saved
    return false

private meta def pmOmegaCore (g : Lean.MVarId) : Lean.MetaM Unit := do
  if (← tryRewriteEqAndClose g) then return
  if (← Lean.Meta.withReducibleAndInstances do
      let saved ← Lean.saveState
      try g.assumption; return true
      catch _ => Lean.restoreState saved; return false) then
    return
  let some g ← g.falseOrByContra | return
  g.withContext do
    let type ← g.getType
    let lctx ← Lean.getLCtx
    let mut negFVar? : Option Lean.FVarId := none
    let mut cands : Array (Lean.Expr × Lean.Expr × Lean.FVarIdSet × Bool) := #[]
    for decl in lctx do
      if decl.isImplementationDetail then continue
      negFVar? := some decl.fvarId
    let some negFVar := negFVar? | throwError "pm_omega: empty context"
    let negExpr := Lean.mkFVar negFVar
    let negTy ← Lean.instantiateMVars (← Lean.Meta.inferType negExpr)
    let seed0 := (Lean.collectFVars {} negTy).fvarSet
    let mut ignoreSet : Lean.FVarIdSet := {}
    for decl in lctx do
      if decl.isImplementationDetail then continue
      let s := decl.userName.toString
      if s == "bs" || s == "deps" || s == "pl" || s == "ctx" || s == "mode" || s == "heap" || s == "block" || s == "onExit" || s == "dq" || s == "vecHdrPtr" || s == "sretPtr" || s == "dataPtr" || s == "VecShell" || s == "ab" || s == "tailPost" || s == "physAvail" || s == "slotsAvail" || s == "curM" || s == "cur" || s == "rest" || s == "rest0" || s == "curIn" || s == "restIn" || s == "vnCur" || s == "chCur" || s == "epCur" || s == "fuel" || s == "chFuel" || s == "epFuel" || s == "R" || s == "F" || s == "K" || s == "m" || s == "B" then
        ignoreSet := ignoreSet.insert decl.fvarId
    let seedTight := seed0.foldl (init := ({} : Lean.FVarIdSet)) fun acc fv =>
      if ignoreSet.contains fv then acc else acc.insert fv
    for decl in lctx do
      if decl.isImplementationDetail || decl.fvarId == negFVar then continue
      let nmStr := decl.userName.toString
      if nmStr.startsWith "hcb_sc" then continue
      let ty ← Lean.instantiateMVars decl.type
      if !(← Lean.Meta.isProp ty) then continue
      if !isArithProp ty then continue
      let fvs := (Lean.collectFVars {} ty).fvarSet
      let isAnd := ty.cleanupAnnotations.getAppFn.isConstOf ``And
      cands := cands.push (decl.toExpr, ty, fvs, !isAnd)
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
    if (← tryFacts [negExpr]) then return
    let mut t1aRaw : Array (Lean.Expr × Lean.FVarIdSet × Nat) := #[]
    let mut t1b : Array Lean.Expr := #[negExpr]
    let mut fvs1 := seedTight
    for (e, ty, fvs, nonAnd) in cands do
      if fvarsOverlap fvs seedTight then
        t1b := t1b.push e
        if nonAnd then t1aRaw := t1aRaw.push (e, fvs, ty.approxDepth.toNat)
        fvs1 := fvs.foldl (init := fvs1) fun acc fv => if ignoreSet.contains fv then acc else acc.insert fv
    let t1aSorted := t1aRaw.qsort (fun a b => a.2.2 < b.2.2)
    -- Tier 0.5: single-fact omega (minimal kernel certificate!)
    for (e, _, _) in t1aSorted do
      if (← tryFacts [negExpr, e]) then return
    -- Tier 0.6: facts whose non-ignored fvars are a subset of seedTight
    let mut tSub : Array Lean.Expr := #[negExpr]
    for (e, fvs, _) in t1aSorted do
      let allIn := fvs.all fun fv => ignoreSet.contains fv || seedTight.contains fv
      if allIn then tSub := tSub.push e
    if tSub.size > 2 && tSub.size ≤ t1aSorted.size && (← tryFacts tSub.toList) then return
    -- Tier 0.75: 2-fact omega (bounded to first 10 simplest facts -> at most 45 pairs)
    let lim := min t1aSorted.size 6
    for i in [:lim] do
      for j in [i+1:lim] do
        if (← tryFacts [negExpr, t1aSorted[i]!.1, t1aSorted[j]!.1]) then return
    let t1a := #[negExpr] ++ t1aSorted.map (·.1)
    if t1a.size > 1 && (← tryFacts t1a.toList) then return
    if t1b.size > t1a.size && (← tryFacts t1b.toList) then return
    let mut t2 : Array Lean.Expr := #[negExpr]
    for (e, _, fvs, _) in cands do
      if fvarsOverlap fvs fvs1 then
        t2 := t2.push e
    if t2.size > t1b.size && (← tryFacts t2.toList) then return
    let mut t3 : Array Lean.Expr := #[negExpr]
    for (e, _, fvs, _) in cands do
      if fvarsOverlap fvs seed0 || fvarsOverlap fvs fvs1 then
        t3 := t3.push e
    if t3.size > 1 && (← tryFacts t3.toList) then return
    let allFacts := #[negExpr] ++ cands.map (·.1)
    if (← tryFacts allFacts.toList) then return
    let allHyps := (← Lean.getLocalHyps).toList
    let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar type
    Lean.Elab.Tactic.Omega.omega allHyps g'.mvarId! {}
    g.assign (← Lean.instantiateMVars g')

local elab "pm_omega" : tactic => Lean.Elab.Tactic.liftMetaFinishingTactic pmOmegaCore

/-! ## 1. Pure Helpers & V2 View-Shifts -/

private theorem optChain_none_prep_bupd (ab0 : BitVec 64) {tail : List (BitVec 8)}
    (htail : tail.length = 72) :
    (ptsTo (ab0 + 0x190#64) .full (leBytes64 vecNoneNicheWord) ∗
     ptsTo (ab0 + BitVec.ofNat 64 (0x190 + 8)) .full tail) ⊢
      |==> (ptsToUninit (ab0 + 0x190#64) 16 ∗
        ptsToUninit (ab0 + BitVec.ofNat 64 (352 + 64)) 16 ∗
        ptsToUninit (ab0 + 0x1b0#64) 8 ∗
        ptsToUninit (ab0 + BitVec.ofNat 64 (352 + 88)) 8 ∗
        ptsToUninit (ab0 + BitVec.ofNat 64 (352 + 96)) 16 ∗
        ptsToUninit (ab0 + BitVec.ofNat 64 (352 + 112)) 4 ∗
        ptsTo (ab0 + 0x1d4#64) .full ((tail.drop 60).take 8) ∗
        ptsToUninit (ab0 + 0x1dc#64) 4) := by
  let ptr := ab0 + 0x190#64
  have ha8 : ab0 + BitVec.ofNat 64 (0x190 + 8) = ptr + 8#64 := by
    dsimp only [ptr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [ha8, pts_split_at (ptr + 8#64) 60 tail (by pm_omega),
      show (ptr + 8#64) + BitVec.ofNat 64 60 = ptr + 0x44#64 by rw [BitVec.add_assoc]; rfl,
      pts_split_at (ptr + 0x44#64) 8 (tail.drop 60) (by simp [htail]) (by simp [htail]),
      show (ptr + 0x44#64) + BitVec.ofNat 64 8 = ptr + 0x4c#64 by rw [BitVec.add_assoc]; rfl,
      ← sepConj_assoc]
  rw [pts_join0 ptr 8 _ _ (length_leBytes64 _) (by simp [htail])]
  have hb1 : ptsTo ptr .full (leBytes64 vecNoneNicheWord ++ tail.take 60) ⊢ |==> ptsToUninit ptr 68 :=
    bupd_uninit_pts ptr _ 68 (by simp [htail])
  have hb2 : ptsTo (ptr + 0x4c#64) .full ((tail.drop 60).drop 8) ⊢ |==> ptsToUninit (ptr + 0x4c#64) 4 :=
    bupd_uninit_pts _ _ 4 (by simp [htail])
  have hcomb : (ptsTo ptr .full (leBytes64 vecNoneNicheWord ++ tail.take 60) ∗
      ptsTo (ptr + 0x44#64) .full ((tail.drop 60).take 8) ∗
      ptsTo (ptr + 0x4c#64) .full ((tail.drop 60).drop 8)) ⊢
      |==> (ptsToUninit ptr 68 ∗ ptsTo (ptr + 0x44#64) .full ((tail.drop 60).take 8) ∗
        ptsToUninit (ptr + 0x4c#64) 4) := by
    iStart as [h1 h2 h3]
    iMod (hb1) with [h1] as hu68
    iMod (hb2) with [h3] as hu4
    iModIntro; iFrame
  refine Entails.trans hcomb (bupd_mono ?_)
  rw [u_split0 ptr 16 52 68, u_split ptr 0x10 16 36 52, u_split ptr 0x20 8 28 36,
      u_split ptr 0x28 8 20 28, u_split ptr 0x30 16 4 20]
  dsimp only [ptr]
  rw [show (ab0 + 0x190#64) + 0x10#64 = ab0 + BitVec.ofNat 64 (352 + 64) by rw [BitVec.add_assoc]; rfl,
      show (ab0 + 0x190#64) + 0x20#64 = ab0 + 0x1b0#64 by rw [BitVec.add_assoc]; rfl,
      show (ab0 + 0x190#64) + 0x28#64 = ab0 + BitVec.ofNat 64 (352 + 88) by rw [BitVec.add_assoc]; rfl,
      show (ab0 + 0x190#64) + 0x30#64 = ab0 + BitVec.ofNat 64 (352 + 96) by rw [BitVec.add_assoc]; rfl,
      show (ab0 + 0x190#64) + 0x40#64 = ab0 + BitVec.ofNat 64 (352 + 112) by rw [BitVec.add_assoc]; rfl,
      show (ab0 + 0x190#64) + 0x44#64 = ab0 + 0x1d4#64 by rw [BitVec.add_assoc]; rfl,
      show (ab0 + 0x190#64) + 0x4c#64 = ab0 + 0x1dc#64 by rw [BitVec.add_assoc]; rfl]
  iStart as [[h0 [h1 [h2 [h3 [h4 h5]]]]] [h6 h7]]; iFrame

private theorem chainFlex_default_of_b16 (exactCap fr : Bool) (block : BitVec 64 → Nat → SepProp)
    (ab0 : BitVec 64) {tail8 : List (BitVec 8)}
    (hb : (ab0 + 0x190#64).toNat + 0x50 ≤ 2 ^ 64) (htail8 : tail8.length = 8) :
    (ptsTo (ab0 + 0x190#64) .full (leBytes64 0#64) ∗
     ptsTo (ab0 + BitVec.ofNat 64 (400 + 8)) .full (leBytes64 8#64) ∗
     ptsTo (ab0 + BitVec.ofNat 64 (352 + 64)) .full (leBytes64 0#64) ∗
     ptsTo (ab0 + BitVec.ofNat 64 (352 + 64 + 8)) .full (leBytes64 0#64) ∗
     ptsTo (ab0 + 0x1b0#64) .full (leBytes64 1#64) ∗
     ptsTo (ab0 + BitVec.ofNat 64 (352 + 88)) .full (leBytes64 0#64) ∗
     ptsTo (ab0 + BitVec.ofNat 64 (352 + 96)) .full (leBytes64 0#64) ∗
     ptsTo (ab0 + BitVec.ofNat 64 (352 + 96 + 8)) .full (leBytes64 0#64) ∗
     ptsTo (ab0 + BitVec.ofNat 64 (352 + 112)) .full (leBytes32 0#32) ∗
     ptsTo (ab0 + 0x1d4#64) .full tail8 ∗
     ptsTo (ab0 + 0x1dc#64) .full (leBytes32 0#32)) ⊢
    ChainFlexOwn exactCap fr block (ab0 + 0x190#64) default := by
  have h := chainFlex_default_of_writes exactCap fr block (ab0 + 0x190#64) hb htail8
  have j0 := (pts_join0 (ab0 + 0x190#64) 8 (leBytes64 0#64) (leBytes64 8#64) (length_leBytes64 _) (by decide)).symm
  have j10 := (pts_join0 (ab0 + 0x1a0#64) 8 (leBytes64 0#64) (leBytes64 0#64) (length_leBytes64 _) (by decide)).symm
  have j30 := (pts_join0 (ab0 + 0x1c0#64) 8 (leBytes64 0#64) (leBytes64 0#64) (length_leBytes64 _) (by decide)).symm
  rw [show (ab0 + 0x190#64) + 8#64 = ab0 + BitVec.ofNat 64 (400 + 8) by rw [BitVec.add_assoc]; rfl] at j0
  rw [show (ab0 + 0x1a0#64) + 8#64 = ab0 + BitVec.ofNat 64 (352 + 64 + 8) by rw [BitVec.add_assoc]; rfl,
      show ab0 + 0x1a0#64 = ab0 + BitVec.ofNat 64 (352 + 64) from rfl] at j10
  rw [show (ab0 + 0x1c0#64) + 8#64 = ab0 + BitVec.ofNat 64 (352 + 96 + 8) by rw [BitVec.add_assoc]; rfl,
      show ab0 + 0x1c0#64 = ab0 + BitVec.ofNat 64 (352 + 96) from rfl] at j30
  rw [show (ab0 + 0x190#64) + 0x10#64 = ab0 + BitVec.ofNat 64 (352 + 64) by rw [BitVec.add_assoc]; rfl,
      show (ab0 + 0x190#64) + 0x20#64 = ab0 + 0x1b0#64 by rw [BitVec.add_assoc]; rfl,
      show (ab0 + 0x190#64) + 0x28#64 = ab0 + BitVec.ofNat 64 (352 + 88) by rw [BitVec.add_assoc]; rfl,
      show (ab0 + 0x190#64) + 0x30#64 = ab0 + BitVec.ofNat 64 (352 + 96) by rw [BitVec.add_assoc]; rfl,
      show (ab0 + 0x190#64) + 0x40#64 = ab0 + BitVec.ofNat 64 (352 + 112) by rw [BitVec.add_assoc]; rfl,
      show (ab0 + 0x190#64) + 0x44#64 = ab0 + 0x1d4#64 by rw [BitVec.add_assoc]; rfl,
      show (ab0 + 0x190#64) + 0x4c#64 = ab0 + 0x1dc#64 by rw [BitVec.add_assoc]; rfl,
      j0, j10, j30] at h
  simpa only [sepConj_assoc] using h

private theorem optChainParams_none_prep_bupd (ab0 : BitVec 64) {tail8 : List (BitVec 8)}
    (htail8 : tail8.length = 8) :
    (ptsTo (ab0 + 0x1d0#64) .full (leBytes32 0#32) ∗
     ptsTo (ab0 + BitVec.ofNat 64 (0x1d0 + 4)) .full tail8) ⊢
      |==> (ptsToUninit (ab0 + 0x1d0#64) 8 ∗ ptsToUninit (ab0 + 0x1d8#64) 4) := by
  have ha4 : ab0 + BitVec.ofNat 64 (0x1d0 + 4) = (ab0 + 0x1d0#64) + 4#64 := by
    rw [BitVec.add_assoc]; rfl
  have ha8 : (ab0 + 0x1d0#64) + 8#64 = ab0 + 0x1d8#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha4, pts_join0 (ab0 + 0x1d0#64) 4 _ _ (length_leBytes32 _) (by simp [htail8]),
      ← ha8, ← u_split0 (ab0 + 0x1d0#64) 8 4 12]
  exact bupd_uninit_pts (ab0 + 0x1d0#64) _ 12 (by simp [htail8])

private theorem topLoopBudgetU_lin_of_field_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs cur rest : List (BitVec 8)} {physAvail slotsAvail curPhys curSlots : Nat}
    {curM : PqRatchetState} {tag : BitVec 32} {wt : WireType} {e : DecodeErr}
    (hne : cur ≠ []) (hdk : decodeKey cur = .ok ((tag, wt), rest))
    (herr : PqRatchetState.mergeField curM tag wt rest RECURSION_LIMIT = .error e)
    (hb : TopLoopBudgetU d bs physAvail slotsAvail curM cur curPhys curSlots) : mode = .linear := by
  cases mode with
  | linear => rfl
  | canon =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hmf, _, _, _, _, _⟩ := topLoopBudgetU_step_peel hne hdk hb
    dsimp only [RECURSION_LIMIT] at herr; rw [herr] at hmf; cases hmf

private theorem signed_gt3_iff {x : BitVec 32} (hlt : x.toNat < 2 ^ 29) :
    (3#32 : BitVec 32).slt x = true ↔ 3 < x.toNat := by
  rw [BitVec.slt_iff_toInt_lt]
  have hx : x.toInt = ↑x.toNat := BitVec.toInt_eq_toNat_of_lt (by pm_omega)
  have h3 : (3#32 : BitVec 32).toInt = 3 := by decide
  rw [hx, h3]; pm_omega

private theorem ch_bud_bytes2 {avail need S n E e1 c pa pa' : Nat}
    (he : e1 ≤ E) (hc : c ≤ S) (hn : 1 ≤ n)
    (hs : avail - need + S * n + 6 * E ≤ pa) (hpa' : pa - c ≤ pa') :
    2 * e1 ≤ pa' ∧ avail - need ≤ pa' - 2 * e1 := by
  have := Nat.le_mul_of_pos_right S hn; omega

private theorem ch_bud_cp2 {avail need S C m n E e1 pa pa' : Nat}
    (he : e1 ≤ E) (hm : C * m + C ≤ S * n)
    (hs : avail - need + S * n + 6 * E ≤ pa) (hpa' : pa - (C * m + (1 + 1) * E) ≤ pa') :
    2 * e1 ≤ pa' ∧ avail - need ≤ pa' - 2 * e1 := by omega

private theorem ch_bud_skip1 {avail need S n E e1 v pa pa' : Nat}
    (he : e1 ≤ E) (hv : v ≤ E)
    (hs : avail - need + S * n + 6 * E ≤ pa) (hpa' : pa - v ≤ pa') :
    e1 ≤ pa' ∧ avail - need ≤ pa' - e1 := by omega

private theorem ch_bud_eof2 {avail need S n E e1 pa : Nat}
    (he : e1 ≤ E)
    (hs : avail - need + S * n + 6 * E ≤ pa) :
    2 * e1 ≤ pa ∧ avail - need ≤ pa - 2 * e1 := by omega

private theorem ch_bud_top_err {avail need S n E e1 v pa : Nat}
    (he : e1 ≤ E) (hv : v ≤ E)
    (hs : avail - need + S * n + 6 * E ≤ pa) :
    2 * e1 ≤ pa ∧ v + e1 ≤ pa ∧ avail - need ≤ pa - 2 * e1 ∧ avail - need ≤ pa - v - e1 := by omega

private theorem ch_bud_dv1 {avail need e1 v pa pa' : Nat}
    (hv : v + 2 * e1 ≤ pa) (hrem : avail - need ≤ pa - v - 2 * e1) (hpa' : pa - v ≤ pa') :
    e1 ≤ pa' ∧ avail - need ≤ pa' - e1 := by omega

private theorem ch_bud_dv1_exact {avail need e1 v pa pa' : Nat}
    (hv : v + e1 ≤ pa) (hrem : avail - need ≤ pa - v - e1) (hpa' : pa - v ≤ pa') :
    e1 ≤ pa' ∧ avail - need ≤ pa' - e1 := by omega

private theorem ch_bud_dk2 {avail need e1 pa : Nat}
    (h3 : 3 * e1 ≤ pa) (hrem : avail - need ≤ pa - 3 * e1) :
    2 * e1 ≤ pa ∧ avail - need ≤ pa - 2 * e1 := by omega

private theorem ab0_bnd {p : BitVec 64} (hp : p.toNat + 1296 ≤ 2 ^ 64) {off sz : Nat}
    (hle : Nat.ble (off + sz) 1296 = true := by rfl) :
    (p + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 :=
  add_bnd_v2 (p := p) (off := off) (sz := sz) (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_ble_eq_true hle) _) hp)

/-- Shared error budget extractor for `ChainPB` field handlers. -/
private theorem ch_lin_err_slack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {deps : SpqrDecodeStateDepsU onExit pl ctx .linear heap block}
    {bs rest_ch0 cur_ch : List (BitVec 8)} {len_ch : BitVec 64}
    {physAvail slotsAvail paBase saBase pa_ch sa_ch : Nat} {fr : Bool} {curCh : ChainPB}
    (hcur_le_bs : cur_ch.length ≤ bs.length)
    (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
    (hbud : ChLoopBudgetU deps bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    3 * prostErrStepPhys ≤ pa_ch ∧ 3 * prostErrStepSlots ≤ sa_ch ∧
    deps.codec.varintPhys + 2 * prostErrStepPhys ≤ pa_ch ∧
    deps.codec.varintSlots + 2 * prostErrStepSlots ≤ sa_ch ∧
    physAvail - deps.physNeedU bs ≤ pa_ch - 3 * prostErrStepPhys ∧
    slotsAvail - deps.slotsNeedU bs ≤ sa_ch - 3 * prostErrStepSlots ∧
    physAvail - deps.physNeedU bs ≤ pa_ch - deps.codec.varintPhys - 2 * prostErrStepPhys ∧
    slotsAvail - deps.slotsNeedU bs ≤ sa_ch - deps.codec.varintSlots - 2 * prostErrStepSlots := by
  rcases hbud with ⟨hp_in, hs_in, hpa, hsa⟩
  have := top_linear_slack hcur_le_bs hp_in hpa
  have := top_linear_slack hcur_le_bs hs_in hsa
  have := deps.codec.errPhys_bounds; have := deps.codec.errSlots_bounds
  have := deps.codec.stepPhys_bounds; have := deps.codec.stepSlots_bounds
  have hm1 : deps.topStepPhys * 1 ≤ deps.topStepPhys * cur_ch.length := Nat.mul_le_mul_left _ (by pm_omega)
  have hm2 : deps.topStepSlots * 1 ≤ deps.topStepSlots * cur_ch.length := Nat.mul_le_mul_left _ (by pm_omega)
  dsimp only [SpqrDecodeStateDepsU.physNeedU, SpqrDecodeStateDepsU.slotsNeedU,
    SpqrDecodeStateDepsU.topStepPhys, SpqrDecodeStateDepsU.topStepSlots] at *
  pm_omega

/-! ## 2. `ChainPB::merge` Loop Body & Field Handlers (`B30..B38`, `B44..B67`, `B86..B87`, `B127`) -/

section ChainBlocks

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
  (vecHdrPtr sretPtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
  (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) (VecShell : SepProp)
  {tailPost : List Val → SepProp}

/-- Inductive continuation for `B30` (`ChainPB::merge` loop head). -/
private abbrev ChB30IH (curM : PqRatchetState) (paBase saBase : Nat)
    (rest_ch0 : List (BitVec 8)) (len_ch : BitVec 64) (ch0 : ChainPB) (chFuel : Nat) : Prop :=
  ∀ (fr : Bool) (curCh : ChainPB) (cur_ch : List (BitVec 8)) (pa_ch sa_ch : Nat) (v8' : BitVec 128),
    cur_ch.length - (rest_ch0.length - len_ch.toNat) ≤ chFuel →
    cur_ch.length ≤ rest_ch0.length →
    curCh.links.length + cur_ch.length ≤ deps.maxEpochCap →
    v8'.truncate 64 = 1#64 →
    mergeLoopBin ChainPB.mergeField (rest_ch0.length - (rest_ch0.length - len_ch.toNat))
        ch0 rest_ch0 (rest_ch0.length - len_ch.toNat) 99 =
      mergeLoopBin ChainPB.mergeField (cur_ch.length - (rest_ch0.length - len_ch.toNat))
        curCh cur_ch (rest_ch0.length - len_ch.toNat) 99 →
    ChLoopBudgetU deps bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch →
    (ChLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr curCh cur_ch pa_ch sa_ch ∗
      ptsToUninit (ab 0 + 0x2c0#64) 0x250) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      30 [.i64 (BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat)),
          .i64 0x8000000000000006#64, .i64 sretPtr, .i64 nicheMinus2Word,
          .i64 8#64, .i64 1#64, .v128 v8', .i64 vecNoneNicheWord]

section ChInner

variable (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
  (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab)
  (hbs_max : bs.length ≤ deps.codec.maxWireLen) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
  (curM : PqRatchetState) (paBase saBase : Nat) (rest rest_ch0 : List (BitVec 8))
  (len_ch : BitVec 64) (ch0 : ChainPB) (chFuel : Nat)
  (ih : ChB30IH deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
    (tailPost := tailPost) curM paBase saBase rest_ch0 len_ch ch0 chFuel)
  (herr_to_dec : ∀ e, mergeMessage ChainPB.mergeField .lengthDelimited ch0 rest 100 = .error e →
    spqrDecodeState bs = .error .stateDecode)
  (hr0_le_bs : rest_ch0.length ≤ bs.length)
  (hdv0 : decodeVarint rest = .ok (len_ch, rest_ch0)) (hlen_le : len_ch.toNat ≤ rest_ch0.length)

include hreclose_vec hab hbs_max hsret_b curM paBase saBase rest rest_ch0 len_ch ch0 chFuel ih
  herr_to_dec hr0_le_bs hdv0 hlen_le

set_option hygiene false in
/-- Unified V2 generator for varint `ChainPB` field handlers (`B51` direction, `B59` currentEpoch, `B63` sendEpoch). -/
local macro "def_ds_ch_varint" name:ident kind:num : command => do
  let k := kind.getNat
  let tagVal ← match k with | 0 => `(term| 1#32) | 1 => `(term| 2#32) | _ => `(term| 5#32)
  let bidLit := Lean.Syntax.mkNumLit (if k == 0 then "51" else if k == 1 then "59" else "63")
  let wt0Bid := Lean.Syntax.mkNumLit (if k == 0 then "195" else if k == 1 then "198" else "193")
  let pushBid := Lean.Syntax.mkNumLit (if k == 0 then "196" else if k == 1 then "199" else "194")
  let wt0Pf ← match k with
    | 0 => `(term| Or.inr (Or.inl rfl))
    | 1 => `(term| Or.inr (Or.inr rfl))
    | _ => `(term| Or.inl rfl)
  let pushPf ← match k with
    | 0 => `(term| Or.inr (Or.inr (Or.inl rfl)))
    | 1 => `(term| Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | _ => `(term| Or.inr (Or.inl rfl))
  let tagPf ← match k with
    | 0 => `(term| Or.inl rfl)
    | 1 => `(term| Or.inr (Or.inl rfl))
    | _ => `(term| Or.inr (Or.inr rfl))
  let irErr ← match k with
    | 0 => `(ident| spqrDecodeState_ir_53)
    | 1 => `(ident| spqrDecodeState_ir_61)
    | _ => `(ident| spqrDecodeState_ir_65)
  let irOk ← match k with
    | 0 => `(ident| spqrDecodeState_ir_67)
    | 1 => `(ident| spqrDecodeState_ir_86)
    | _ => `(ident| spqrDecodeState_ir_87)
  let mNe ← if k == 0 then `(ident| mergeInt32_ne) else `(ident| mergeUint64_ne)
  let mErr ← if k == 0 then `(ident| mergeInt32_err) else `(ident| mergeUint64_err)
  let mOk ← if k == 0 then `(ident| mergeInt32_ok) else `(ident| mergeUint64_ok)
  let lens ← match k with
    | 0 => `(ident| chainFlex_lens_direction)
    | 1 => `(ident| chainFlex_lens_currentEpoch)
    | _ => `(ident| chainFlex_lens_sendEpoch)
  let fldOff ← match k with
    | 0 => `(term| 0x4c#64)
    | 1 => `(term| 0x30#64)
    | _ => `(term| 0x38#64)
  let absOff ← match k with
    | 0 => `(term| 0x1dc#64)
    | 1 => `(term| 0x1c0#64)
    | _ => `(term| 0x1c8#64)
  let setArg ← if k == 0 then `(term| v64.truncate 32) else `(term| v64)
  let updCh ← match k with
    | 0 => `(term| { curCh with direction := v64.truncate 32 })
    | 1 => `(term| { curCh with currentEpoch := v64 })
    | _ => `(term| { curCh with sendEpoch := v64 })
  `(
    private theorem $name
        (fr : Bool) (curCh : ChainPB) (cur_ch rest_f : List (BitVec 8)) (wt_f : WireType)
        (keyVal : BitVec 64) (pa_ch sa_ch : Nat) (v8' : BitVec 128)
        (hfuel : rest_f.length - (rest_ch0.length - len_ch.toNat) ≤ chFuel)
        (hcur_le : cur_ch.length ≤ rest_ch0.length) (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
        (hlt_dv : rest_f.length < cur_ch.length) (hlinks : curCh.links.length + cur_ch.length ≤ deps.maxEpochCap)
        (hv8' : v8'.truncate 64 = 1#64) (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
        (hwt_lt : (keyVal &&& 7#64).toNat < 6)
        (hdk : decodeKey cur_ch = .ok (($tagVal, wt_f), rest_f))
        (hloop_eq : mergeLoopBin ChainPB.mergeField (rest_ch0.length - (rest_ch0.length - len_ch.toNat))
            ch0 rest_ch0 (rest_ch0.length - len_ch.toNat) 99 =
          mergeLoopBin ChainPB.mergeField (cur_ch.length - (rest_ch0.length - len_ch.toNat))
            curCh cur_ch (rest_ch0.length - len_ch.toNat) 99)
        (hbud : ChLoopBudgetU deps bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
        (ChLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr curCh rest_f pa_ch sa_ch ∗
          ptsToUninit (ab 0 + 0x2c0#64) 0x250) ⊢
        DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
          $bidLit [.i64 (keyVal &&& 7#64), .i64 0x8000000000000006#64,
              .i64 (BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat)),
              .i64 sretPtr, .i64 nicheMinus2Word, .i64 8#64, .i64 1#64, .v128 v8', .i64 vecNoneNicheWord] := by
      have ⟨hab0, _, _, _⟩ := ds_alloca_bounds hab
      have hstk := deps.calleeStackU_bounds
      have hchk_dv := ds_chk_decodeVarint pl deps.calleeStackU deps.codec.varintStack hstk.2.2.1
      have hsym_dv := ds_symAddr_9 pl deps.calleeStackU
      dsimp only [ChLivePre]
      iStart as [[#hctx hu150 hcur hdata hvs hvn hch hin hsret hh] hu2c0]
      wp_steps; wp_branch hne0
      · have hwt_ne : wt_f ≠ .varint := by
          intro h; subst h
          have htr : (keyVal &&& 7#64).truncate 8 = 0#8 := by simpa [WireType.toU32] using hwt_tr8.symm
          have h0 : keyVal &&& 7#64 = 0#64 := by
            apply BitVec.eq_of_toNat_eq
            have h1 := congrArg BitVec.toNat htr
            rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by pm_omega)] at h1; exact h1
          rw [h0] at hne0; simp at hne0
        have hmf : ChainPB.mergeField curCh $tagVal wt_f rest_f 99 = .error (.unexpectedWireType .varint wt_f) := by
          simp [ChainPB.mergeField, ($mNe rest_f hwt_ne), Bind.bind, Except.bind]
        have hlin : mode = .linear := chLoopBudgetU_lin_of_field_err hgt hdk hmf hbud
        subst hlin
        have ⟨hp3, hs3, _, _, hpa_rem, hsa_rem, _, _⟩ := ch_lin_err_slack (by pm_omega) hgt hbud
        obtain ⟨em, hem⟩ := mergeMessage_err_of_field protoPrefixStep_chainPB_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq
        iMod (forget_sub_cursor_v2 ab dataPtr bs rest_f) with [hu150 hcur] as [hu160 ha1]
        iDestruct (hreclose_vec) with [hdata hvs] as hvec
        iDestruct (pq_reclose_chain_flex false fr block (ab 0) curM curCh
          (add_bnd_v2 (p := ab 0) (off := 0x160) (sz := 0x160) (by pm_omega))) with [hvn hch hin] as hpq
        iApply (wp_ds_chain_wt0 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab $wt0Bid $wt0Pf
          { curM with chain := some curCh } (keyVal &&& 7#64) pa_ch sa_ch rfl (herr_to_dec em hem)
          hab hsret_b hp3 hs3 hpa_rem hsa_rem)
        dsimp only [ChErrPre]; iFrame
      · have hwt0 : wt_f = .varint := by
          have heq0 : keyVal &&& 7#64 = 0#64 := by simpa using hne0
          have htr : wt_f.toU32.truncate 8 = 0#8 := hwt_tr8.trans (by rw [heq0]; rfl)
          cases wt_f <;> first | rfl | (exfalso; revert htr; decide)
        subst hwt0
        have ⟨hdv_p, hdv_s, hdv_ok⟩ := chLoopBudgetU_varint_field_has_dv (by pm_omega) hgt $tagPf hdk hbud
        have hdv_spec := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
          (sub_decode_varint_u_ok deps.codec (ab 1) (ab 0 + 0x150#64) dataPtr dq bs rest_f pa_ch sa_ch (by pm_omega) hdv_ok))
        rw [← hsym_dv] at hdv_spec
        iDestruct (hdv_spec) with [#hctx] as #hdv
        wp_steps
        wp_call (subDecodeVarintV2Spec heap block (ab 1) (ab 0 + 0x150#64) dataPtr dq bs rest_f pa_ch sa_ch
          deps.codec.varintPhys deps.codec.varintSlots deps.codec.varintStack)
        dsimp only [subDecodeVarintV2Spec, CallSpec.fn1_pair, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
        iSplitL [hcur hdata hh]
        · iSplit; · exact ⟨rfl, hdv_p, hdv_s⟩
          · iFrame
        · iIntros %ret0 %ret1 hpostDv; iClear hdv
          rcases hdv_v : decodeVarint rest_f with edv | ⟨v64, rest_f'⟩
          · dsimp only
            iDestruct hpostDv as ⟨%pa', %sa', %hpe, h1_p, hu150_16, hdata', herr, hh'⟩
            rcases hpe with ⟨hret0_1, hpa', hsa'⟩
            iDestruct (err_ptr_ne_zero (block := block) (errPtr := ret1) (k := 0)) with [herr] as [%hne_box herr]
            have hmf : ChainPB.mergeField curCh $tagVal .varint rest_f 99 = .error edv := by
              simp [ChainPB.mergeField, ($mErr hdv_v), Bind.bind, Except.bind]
            have hlin : mode = .linear := chLoopBudgetU_lin_of_field_err hgt hdk hmf hbud
            subst hlin
            have ⟨_, _, hp_v2, hs_v2, _, _, hpa_v, hsa_v⟩ := ch_lin_err_slack (by pm_omega) hgt hbud
            obtain ⟨em, hem⟩ := mergeMessage_err_of_field protoPrefixStep_chainPB_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq
            wp_steps; wp_branch hbz
            · exfalso; simp [hret0_1] at hbz
            · wp_block; dsimp only [$irErr:ident]; wp_branch hnz
              · iMod (ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)) with [h1_p] as ha1
                have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) =
                    ptsToUninit (ab 0) 0x160 := (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
                iDestruct (hreclose_vec) with [hdata' hvs] as hvec
                iDestruct (pq_reclose_chain_flex false fr block (ab 0) curM curCh
                  (add_bnd_v2 (p := ab 0) (off := 0x160) (sz := 0x160) (by pm_omega))) with [hvn hch hin] as hpq
                iApply (wp_ds_chain_push deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab $pushBid
                  $pushPf { curM with chain := some curCh } ret1 0 pa' sa' rfl (by decide)
                  (herr_to_dec em hem) hab hsret_b (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega))
                dsimp only [ChErrPre]; rw [← hu160_m]; iFrame
              · exfalso; exact hne_box (by simpa using hnz)
          · dsimp only
            iDestruct hpostDv as ⟨%hpok, hcur', hdata', hh'⟩
            rcases hpok with ⟨hret0_0, hret1_v⟩
            have ⟨hlt_v, _⟩ := decodeVarint_suffix hdv_v
            have hmf : ChainPB.mergeField curCh $tagVal .varint rest_f 99 = .ok ($updCh, rest_f') := by
              simp [ChainPB.mergeField, ($mOk hdv_v), Bind.bind, Except.bind]
            have hloop' := mergeLoopBin_step_ok protoPrefixStep_chainPB_mergeField hgt hdk hmf hloop_eq
            have hbud' := chLoopBudgetU_varint_advance (by pm_omega) hgt (by pm_omega) $tagPf hdk hmf hbud
            wp_steps; wp_branch hbz
            · iDestruct ($lens (mode == .canon) fr block (ab 0 + 0x190#64) curCh) with [hch] as
                ⟨%R_f, hfld, hRf, %hset⟩
              have ha_f : (ab 0 + 0x190#64) + $fldOff = ab 0 + $absOff := by rw [BitVec.add_assoc]; rfl
              rw [ha_f] at hset ⊢
              wp_steps; dsimp only [$irOk:ident]; wp_jump
              rw [hret1_v]
              iDestruct (hset $setArg) with [hfld hRf] as hch'
              iApply (ih fr $updCh rest_f' pa_ch sa_ch _
                (by pm_omega) (by pm_omega) (by simp; pm_omega) (v8_after_call hv8') hloop' hbud')
              dsimp only [ChLivePre]; iFrame
            · exfalso; simp [hret0_0] at hbz
  )

def_ds_ch_varint wp_ds_51 0
def_ds_ch_varint wp_ds_59 1
def_ds_ch_varint wp_ds_63 2

/-- `B55 -> B56 / B200`: Tag 4 (`nextRoot : bytes`). -/
private theorem wp_ds_55
    (fr : Bool) (curCh : ChainPB) (cur_ch rest_f : List (BitVec 8)) (wt_f : WireType)
    (keyVal : BitVec 64) (pa_ch sa_ch : Nat) (v8' : BitVec 128)
    (hfuel : rest_f.length - (rest_ch0.length - len_ch.toNat) ≤ chFuel)
    (hcur_le : cur_ch.length ≤ rest_ch0.length) (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
    (hlt_dv : rest_f.length < cur_ch.length) (hlinks : curCh.links.length + cur_ch.length ≤ deps.maxEpochCap)
    (hv8' : v8'.truncate 64 = 1#64) (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur_ch = .ok ((4#32, wt_f), rest_f))
    (hloop_eq : mergeLoopBin ChainPB.mergeField (rest_ch0.length - (rest_ch0.length - len_ch.toNat))
        ch0 rest_ch0 (rest_ch0.length - len_ch.toNat) 99 =
      mergeLoopBin ChainPB.mergeField (cur_ch.length - (rest_ch0.length - len_ch.toNat))
        curCh cur_ch (rest_ch0.length - len_ch.toNat) 99)
    (hbud : ChLoopBudgetU deps bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    (ChLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr curCh rest_f pa_ch sa_ch ∗
      ptsToUninit (ab 0 + 0x2c0#64) 0x250) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      55 [.i64 (keyVal &&& 7#64), .i64 (BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat)),
          .i64 0x8000000000000006#64, .i64 sretPtr, .i64 nicheMinus2Word,
          .i64 8#64, .i64 1#64, .v128 v8', .i64 vecNoneNicheWord] := by
  have ⟨hab0, _, _, _⟩ := ds_alloca_bounds hab
  have hstk := deps.calleeStackU_bounds
  have hchk_bm := ds_chk_bytesMerge pl deps.calleeStackU deps.codec.bytesStack hstk.2.2.2.1
  have hsym_bm := ds_symAddr_8 pl deps.calleeStackU
  have hmax_lt := deps.codec.h_maxWireLen_lt
  have ⟨hbm_p, hbm_s, hbm_can⟩ := chLoopBudgetU_bytes_step (by pm_omega) hgt hdk hbud
  dsimp only [ChLivePre]
  iStart as [[#hctx hu150 hcur hdata hvs hvn hch hin hsret hh] hu2c0]
  iDestruct (chainFlex_lens_nextRoot (mode == .canon) fr block (ab 0 + 0x190#64) curCh) with [hch] as
    ⟨%R_f, hnr, hRf, %hset⟩
  have ha1a8 : (ab 0 + 0x190#64) + 0x18#64 = ab 0 + 424#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha1a8] at hset ⊢
  have hbm_spec := fnSpecAt_atom_add_zero (fnSpecAt_subBytesMerge
    (sub_bytes_merge_u_ok deps.codec fr wt_f (ab 0 + 424#64) (ab 1) (ab 0 + 0x150#64) dataPtr dq
      curCh.nextRoot bs rest_f pa_ch sa_ch (by pm_omega) hbm_can))
  rw [← hsym_bm] at hbm_spec
  iDestruct (hbm_spec) with [#hctx] as #hbm
  wp_steps
  wp_call (subBytesMergeV2Spec fr heap block wt_f (ab 0 + 424#64) (ab 1) (ab 0 + 0x150#64) dataPtr dq
    curCh.nextRoot bs rest_f pa_ch sa_ch
    (bytesCostP mode deps.codec.bytesPhys wt_f rest_f)
    (bytesCostS mode deps.codec.bytesSlots wt_f rest_f) deps.codec.bytesStack)
  dsimp only [subBytesMergeV2Spec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hnr hcur hdata hh]
  · iSplit; · exact ⟨hwt_tr8.symm, rfl, rfl, by pm_omega, hbm_p, hbm_s⟩
    · iFrame
  · iIntros %retBm hpostBm; iClear hbm
    rcases hmb : mergeBytes wt_f rest_f with e_bm | ⟨newBs, rest_f'⟩
    · dsimp only
      iDestruct hpostBm as ⟨%pa', %sa', %hpe, hnr_e, h1_p, hu150_16, hdata', herr, hh'⟩
      rcases hpe with ⟨hpa_sub, hsa_sub⟩
      iDestruct (err_ptr_ne_zero (block := block) (errPtr := retBm) (k := 0)) with [herr] as [%hne_box herr]
      have hmf : ChainPB.mergeField curCh 4#32 wt_f rest_f 99 = .error e_bm := by
        simp [ChainPB.mergeField, hmb, Bind.bind, Except.bind]
      have hlin : mode = .linear := chLoopBudgetU_lin_of_field_err hgt hdk hmf hbud
      subst hlin
      rcases hbud with ⟨hp_in, hs_in, hpa_ch, hsa_ch⟩
      have hslack_p := top_linear_slack (show cur_ch.length ≤ bs.length by pm_omega) hp_in hpa_ch
      have hslack_s := top_linear_slack (show cur_ch.length ≤ bs.length by pm_omega) hs_in hsa_ch
      dsimp only [bytesCostP, bytesCostS] at hpa_sub hsa_sub
      have ⟨hp2, hpa_rem⟩ := ch_bud_bytes2 deps.codec.errPhys_bounds.1
        (Nat.le_trans deps.codec.stepPhys_bounds.2.1 (Nat.le_add_right _ _)) (by pm_omega) hslack_p hpa_sub
      have ⟨hs2, hsa_rem⟩ := ch_bud_bytes2 deps.codec.errSlots_bounds.1
        (Nat.le_trans deps.codec.stepSlots_bounds.2.1 (Nat.le_add_right _ _)) (by pm_omega) hslack_s hsa_sub
      obtain ⟨em, hem⟩ := mergeMessage_err_of_field protoPrefixStep_chainPB_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq
      wp_steps; wp_branch hnz
      · iMod (ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)) with [h1_p] as ha1
        have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) =
            ptsToUninit (ab 0) 0x160 := (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
        iDestruct (hreclose_vec) with [hdata' hvs] as hvec
        iDestruct (hset false curCh.nextRoot) with [hnr_e hRf] as hch_e
        iDestruct (pq_reclose_chain_flex false false block (ab 0) curM curCh
          (ab0_bnd hab0)) with [hvn hch_e hin] as hpq
        iApply (wp_ds_chain_push deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 200
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) { curM with chain := some curCh } retBm 0 pa' sa'
          rfl (by decide) (herr_to_dec em hem) hab hsret_b hp2 hs2 hpa_rem hsa_rem)
        dsimp only [ChErrPre]; rw [← hu160_m]; iFrame
      · exfalso; exact hne_box (by simpa using hnz)
    · dsimp only
      iDestruct hpostBm as ⟨%pa', %sa', %hpok, hnr', hcur', hdata', hh'⟩
      rcases hpok with ⟨hret0, hpa_sub, hsa_sub⟩
      have ⟨hle_mb, _⟩ := mergeBytes_suffix hmb
      have hmf : ChainPB.mergeField curCh 4#32 wt_f rest_f 99 =
          .ok ({ curCh with nextRoot := newBs }, rest_f') := by
        simp [ChainPB.mergeField, hmb, Bind.bind, Except.bind]
      have hloop' := mergeLoopBin_step_ok protoPrefixStep_chainPB_mergeField hgt hdk hmf hloop_eq
      have hbud' := chLoopBudgetU_bytes_advance (by pm_omega) hgt (by pm_omega) hdk hmb hpa_sub hsa_sub hbud
      wp_steps; wp_branch hnz
      · exfalso; simp [hret0] at hnz
      · wp_steps; dsimp only [spqrDecodeState_ir_56]; wp_jump
        iDestruct (hset false newBs) with [hnr' hRf] as hch'
        iApply (ih false { curCh with nextRoot := newBs } rest_f' pa' sa' _
          (by pm_omega) (by pm_omega) (by simp; pm_omega) (v8_after_call hv8') hloop' hbud')
        dsimp only [ChLivePre]; iFrame

/-- `B47..50`: Tag 6 (`params : Option ChainParamsPB`) -> `ih` or `B202`. -/
private theorem wp_ds_47
    (fr : Bool) (curCh : ChainPB) (cur_ch rest_f : List (BitVec 8)) (wt_f : WireType)
    (keyVal : BitVec 64) (pa_ch sa_ch : Nat) (v8' : BitVec 128)
    (hfuel : rest_f.length - (rest_ch0.length - len_ch.toNat) ≤ chFuel)
    (hcur_le : cur_ch.length ≤ rest_ch0.length) (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
    (hlt_dv : rest_f.length < cur_ch.length) (hlinks : curCh.links.length + cur_ch.length ≤ deps.maxEpochCap)
    (hv8' : v8'.truncate 64 = 1#64) (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur_ch = .ok ((6#32, wt_f), rest_f))
    (hloop_eq : mergeLoopBin ChainPB.mergeField (rest_ch0.length - (rest_ch0.length - len_ch.toNat))
        ch0 rest_ch0 (rest_ch0.length - len_ch.toNat) 99 =
      mergeLoopBin ChainPB.mergeField (cur_ch.length - (rest_ch0.length - len_ch.toNat))
        curCh cur_ch (rest_ch0.length - len_ch.toNat) 99)
    (hbud : ChLoopBudgetU deps bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    (ChLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr curCh rest_f pa_ch sa_ch ∗
      ptsToUninit (ab 0 + 0x2c0#64) 0x250) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      47 [.i64 (keyVal &&& 7#64), .v128 v8',
          .i64 (BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat)),
          .i64 0x8000000000000006#64, .i64 sretPtr, .i64 nicheMinus2Word,
          .i64 8#64, .i64 1#64, .i64 vecNoneNicheWord] := by
  have ⟨hab0, _, _, _⟩ := ds_alloca_bounds hab
  have hstk := deps.calleeStackU_bounds
  have hchk_cp := ds_chk_mergeCp pl deps.calleeStackU (deps.codec.stackNeedU 0 5136) hstk.1
  have hsym_cp := ds_symAddr_10 pl deps.calleeStackU
  have hmax_lt := deps.codec.h_maxWireLen_lt
  let cp0 := curCh.params.getD default
  have ⟨hcp_p, hcp_s, hcp_can⟩ := chLoopBudgetU_params_step (cp0 := cp0) rfl (by pm_omega) hgt hlt_dv hdk hbud
  have hcp_can' : mode = .canon →
      (mergeMsgCanon ChainParamsPB.mergeField chainParamsStepCanon wt_f () cp0 rest_f 99).isSome = true :=
    fun hm => (hcp_can hm).2
  have cont_49 :
      (ctx ∗ ptsToUninit (ab 0) 0x150 ∗ ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) dataPtr bs rest_f ∗
       ptsTo dataPtr dq bs ∗ VecShell ∗ OptVersionNegotiationPBOwn block (ab 0 + 0x160#64) .full curM.versionNegotiation ∗
       OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
       ptsToUninit sretPtr 0x160 ∗ heap pa_ch sa_ch ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗
       ptsToU32 (ab 0 + 0x1d0#64) .full 1#32 ∗ ChainParamsPBOwn block (ab 0 + 468#64) .full cp0 ∗
       (∃ₛ R_f : SepProp, R_f ∗
         ⌜∀ v : Option ChainParamsPB, (OptChainParamsPBOwn (ab 0 + 0x1d0#64) .full v ∗ R_f) ⊢
           ChainFlexOwn (mode == .canon) fr block (ab 0 + 0x190#64) { curCh with params := v }⌝)) ⊢
      DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
        49 [.i64 (keyVal &&& 7#64), .i64 (BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat)),
            .i64 0x8000000000000006#64, .i64 sretPtr, .i64 nicheMinus2Word,
            .i64 8#64, .i64 1#64, .v128 v8', .i64 vecNoneNicheWord] := by
    iStart as [#hctx hu150 hcur hdata hvs hvn hin hsret hh hu2c0 htag1 hcp ⟨%R_f, hRf, %hset⟩]
    have hcp_spec := fnSpecAt_atom_add_zero (fnSpecAt_subMessageMerge
      (sub_message_merge_u_ok (basePtr := dataPtr) (baseBs := bs)
        (merge_chain_params_unified_atom_ok deps.codec
          (ab 0 + 468#64) (ab 1) (ab 0 + 0x150#64)
          (dataPtr + BitVec.ofNat 64 (bs.length - rest_f.length)) dq cp0 rest_f pa_ch sa_ch wt_f
          (by pm_omega) hcp_can' deps.h_code_cp deps.h_ven_cp)))
    rw [← hsym_cp] at hcp_spec
    iDestruct (hcp_spec) with [#hctx] as #hcpc
    wp_steps
    wp_call (subMessageMergeV2Spec ChainParamsPBOwn ChainParamsPBOwn ChainParamsPB.mergeField heap block
      wt_f 99 1 (ab 0 + 468#64) (ab 1) (ab 0 + 0x150#64) dataPtr dq cp0 bs rest_f pa_ch sa_ch
      (msgPhysNeedU mode ChainParamsPB.mergeField chainParamsStepCanon deps.codec.stepPhys deps.codec.errPhys 1 wt_f () cp0 rest_f 99)
      (msgSlotsNeedU mode ChainParamsPB.mergeField chainParamsStepCanon deps.codec.stepSlots deps.codec.errSlots 1 wt_f () cp0 rest_f 99)
      (deps.codec.stackNeedU 0 5136))
    dsimp only [subMessageMergeV2Spec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hcp hcur hdata hh]
    · iSplit; · exact ⟨hwt_tr8.symm, rfl, rfl, by decide, by pm_omega, hcp_p, hcp_s⟩
      · iFrame
    · iIntros %retCp hpostCp; iClear hcpc
      have hfold_opt : ∀ cp : ChainParamsPB,
          (ptsToU32 (ab 0 + 0x1d0#64) .full 1#32 ∗ ChainParamsPBOwn block (ab 0 + 468#64) .full cp) ⊢
          OptChainParamsPBOwn (ab 0 + 0x1d0#64) .full (some cp) := by
        intro cp; unfold OptChainParamsPBOwn ChainParamsPBOwn; dsimp only
        rw [show (ab 0 + 0x1d0#64) + 4#64 = ab 0 + 468#64 by rw [BitVec.add_assoc]; rfl,
            show (ab 0 + 0x1d0#64) + 8#64 = (ab 0 + 468#64) + 4#64 by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
        iStart as [ht [%hb [h4 h8]]]; iSplit; · exact add_bnd_v2 (p := ab 0) (off := 0x1d0) (sz := 12) (by pm_omega)
        · iFrame
      rcases hm_cp : mergeMessage ChainParamsPB.mergeField wt_f cp0 rest_f 99 with e_cp | ⟨cp', rest_f'⟩
      · dsimp only
        iDestruct hpostCp as ⟨%cpErr, %pa', %sa', %hpe, hcpErr, h1_p, hu150_16, hdata', herr, hh'⟩
        rcases hpe with ⟨hpa_sub, hsa_sub⟩
        iDestruct (err_ptr_ne_zero (block := block) (errPtr := retCp) (k := 1)) with [herr] as [%hne_box herr]
        have hmf : ChainPB.mergeField curCh 6#32 wt_f rest_f 99 = .error e_cp := by
          simp [ChainPB.mergeField, mergeOptMessage_err hm_cp, Bind.bind, Except.bind]
        have hlin : mode = .linear := chLoopBudgetU_lin_of_field_err hgt hdk hmf hbud
        clear hcp_can hcp_can'; subst hlin
        rcases hbud with ⟨hp_in, hs_in, hpa_ch, hsa_ch⟩
        have hslack_p := top_linear_slack (show cur_ch.length ≤ bs.length by pm_omega) hp_in hpa_ch
        have hslack_s := top_linear_slack (show cur_ch.length ≤ bs.length by pm_omega) hs_in hsa_ch
        have hm1 : deps.codec.stepPhys * rest_f.length + deps.codec.stepPhys ≤ deps.topStepPhys * cur_ch.length := by
          have h := Nat.mul_le_mul_left deps.codec.stepPhys (show rest_f.length + 1 ≤ cur_ch.length by pm_omega)
          rw [Nat.mul_add, Nat.mul_one] at h; exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
        have hm2 : deps.codec.stepSlots * rest_f.length + deps.codec.stepSlots ≤ deps.topStepSlots * cur_ch.length := by
          have h := Nat.mul_le_mul_left deps.codec.stepSlots (show rest_f.length + 1 ≤ cur_ch.length by pm_omega)
          rw [Nat.mul_add, Nat.mul_one] at h; exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
        dsimp only [msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed] at hpa_sub hsa_sub
        rw [hm_cp] at hpa_sub hsa_sub; dsimp only at hpa_sub hsa_sub
        have ⟨hp2, hpa_rem⟩ := ch_bud_cp2 deps.codec.errPhys_bounds.1 hm1 hslack_p hpa_sub
        have ⟨hs2, hsa_rem⟩ := ch_bud_cp2 deps.codec.errSlots_bounds.1 hm2 hslack_s hsa_sub
        obtain ⟨em, hem⟩ := mergeMessage_err_of_field protoPrefixStep_chainPB_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq
        wp_steps; wp_branch hnz
        · iMod (ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)) with [h1_p] as ha1
          have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) =
              ptsToUninit (ab 0) 0x160 := (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
          iDestruct (hreclose_vec) with [hdata' hvs] as hvec
          iDestruct (hfold_opt cpErr) with [htag1 hcpErr] as hopt_e
          iDestruct (hset (some cpErr)) with [hopt_e hRf] as hch_e
          iDestruct (pq_reclose_chain_flex false fr block (ab 0) curM { curCh with params := some cpErr }
            (ab0_bnd hab0)) with [hvn hch_e hin] as hpq
          iApply (wp_ds_chain_push deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 202
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
            { curM with chain := some { curCh with params := some cpErr } } retCp 1 pa' sa'
            rfl (by decide) (herr_to_dec em hem) hab hsret_b hp2 hs2 hpa_rem hsa_rem)
          dsimp only [ChErrPre]; rw [← hu160_m]; iFrame
        · exfalso; exact hne_box (by simpa using hnz)
      · dsimp only
        iDestruct hpostCp as ⟨%pa', %sa', %hpok, hcp', hcur', hdata', hh'⟩
        rcases hpok with ⟨hret0, hpa_sub, hsa_sub⟩
        have ⟨hlt_cp, _⟩ := mergeMessage_suffix hm_cp
        have hmf : ChainPB.mergeField curCh 6#32 wt_f rest_f 99 =
            .ok ({ curCh with params := some cp' }, rest_f') := by
          simp [ChainPB.mergeField, mergeOptMessage_ok hm_cp, Bind.bind, Except.bind]
        have hloop' := mergeLoopBin_step_ok protoPrefixStep_chainPB_mergeField hgt hdk hmf hloop_eq
        have hbud' := chLoopBudgetU_params_advance (cp0 := cp0) rfl (by pm_omega) hgt hlt_dv (Nat.le_of_lt hlt_cp)
          hdk hm_cp hpa_sub hsa_sub hbud
        wp_steps; wp_branch hnz
        · exfalso; simp [hret0] at hnz
        · wp_steps; dsimp only [spqrDecodeState_ir_50]; wp_jump
          iDestruct (hfold_opt cp') with [htag1 hcp'] as hopt'
          iDestruct (hset (some cp')) with [hopt' hRf] as hch'
          iApply (ih fr { curCh with params := some cp' } rest_f' pa' sa' _
            (by pm_omega) (by pm_omega) (by simp; pm_omega) (v8_after_call hv8') hloop' hbud')
          dsimp only [ChLivePre]; iFrame
  dsimp only [ChLivePre]
  iStart as [[#hctx hu150 hcur hdata hvs hvn hch hin hsret hh] hu2c0]
  iDestruct (chainFlex_lens_params (mode == .canon) fr block (ab 0 + 0x190#64) curCh) with [hch] as
    ⟨%R_f, hpar, hRf, %hset⟩
  have ha1d0 : (ab 0 + 0x190#64) + 0x40#64 = ab 0 + 0x1d0#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha1d0] at hset ⊢
  rcases hopt : curCh.params with _ | cp
  · have hcp0_def : cp0 = default := by dsimp only [cp0]; rw [hopt]; rfl
    dsimp only [OptChainParamsPBOwn, ptsToU32]
    iDestruct hpar as ⟨%tail8, %ht8, h0, h4⟩; rcases ht8 with ⟨_, htail8⟩
    rw [show (ab 0 + 0x1d0#64) + 4#64 = ab 0 + BitVec.ofNat 64 (0x1d0 + 4) by rw [BitVec.add_assoc]; rfl]
    wp_steps; wp_branch hb1
    · exfalso; revert hb1; decide
    · iMod (optChainParams_none_prep_bupd (ab 0) htail8) with [h0 h4] as [hu8 hu4]
      wp_steps; dsimp only [spqrDecodeState_ir_48]; wp_jump
      rw [hv8']
      have hinit := chainParams_init_of_d8_wzr block (ab 0 + 0x1d0#64)
        (by rw [show (ab 0 + 0x1d0#64) + 4#64 = ab 0 + 0x1d4#64 by rw [BitVec.add_assoc]; rfl]
            exact add_bnd_v2 (p := ab 0) (off := 0x1d4) (sz := 8) (by pm_omega))
      rw [show (ab 0 + 0x1d0#64) + 8#64 = ab 0 + 0x1d8#64 by rw [BitVec.add_assoc]; rfl,
          show (ab 0 + 0x1d0#64) + 4#64 = ab 0 + 468#64 by rw [BitVec.add_assoc]; rfl] at hinit
      iDestruct (hinit) with [hu8 hu4] as [htag1 hcp_def]
      iApply (cont_49); rw [hcp0_def]; iFrame; iExists R_f; iSplitL [hRf]; · iFrame
      · iPureIntro; exact hset
  · have hcp0_eq : cp0 = cp := by dsimp only [cp0]; rw [hopt]; rfl
    dsimp only [OptChainParamsPBOwn, ptsToU32]
    iDestruct hpar as [%hb12 h0 h4 h8]
    wp_steps; wp_branch hb1
    · have hcp_pack : (ptsTo (ab 0 + BitVec.ofNat 64 (464 + 4)) .full (leBytes32 cp.maxJump) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (464 + 8)) .full (leBytes32 cp.maxOooKeys)) ⊢
          ChainParamsPBOwn block (ab 0 + 468#64) .full cp := by
        unfold ChainParamsPBOwn ptsToU32
        rw [show (ab 0 + 468#64) + 4#64 = ab 0 + BitVec.ofNat 64 (464 + 8) by rw [BitVec.add_assoc]; rfl,
            show ab 0 + 468#64 = ab 0 + BitVec.ofNat 64 (464 + 4) from rfl]
        exact pure_sepConj_intro_left (add_bnd_v2 (p := ab 0) (off := 0x1d4) (sz := 8) (by pm_omega)) Entails.rfl
      iDestruct (hcp_pack) with [h4 h8] as hcp_own
      iApply (cont_49); rw [hcp0_eq]; dsimp only [ptsToU32]; iFrame; iExists R_f; iSplitL [hRf]; · iFrame
      · iPureIntro; exact hset
    · exfalso; revert hb1; decide

/-- `B57 -> B30 / B58 -> B167`: unknown tag in `ChainPB::merge`, calls `skip_field(depth=99)`. -/
private theorem wp_ds_57
    (fr : Bool) (curCh : ChainPB) (cur_ch rest_f : List (BitVec 8)) (tag : BitVec 32)
    (wt_f : WireType) (keyVal : BitVec 64) (pa_ch sa_ch : Nat) (v8' : BitVec 128)
    (hfuel : rest_f.length - (rest_ch0.length - len_ch.toNat) ≤ chFuel)
    (hcur_le : cur_ch.length ≤ rest_ch0.length) (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
    (hlt_dv : rest_f.length < cur_ch.length) (hlinks : curCh.links.length + cur_ch.length ≤ deps.maxEpochCap)
    (hv8' : v8'.truncate 64 = 1#64) (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur_ch = .ok ((tag, wt_f), rest_f))
    (hne : tag ≠ 1#32 ∧ tag ≠ 2#32 ∧ tag ≠ 3#32 ∧ tag ≠ 4#32 ∧ tag ≠ 5#32 ∧ tag ≠ 6#32)
    (hloop_eq : mergeLoopBin ChainPB.mergeField (rest_ch0.length - (rest_ch0.length - len_ch.toNat))
        ch0 rest_ch0 (rest_ch0.length - len_ch.toNat) 99 =
      mergeLoopBin ChainPB.mergeField (cur_ch.length - (rest_ch0.length - len_ch.toNat))
        curCh cur_ch (rest_ch0.length - len_ch.toNat) 99)
    (hbud : ChLoopBudgetU deps bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    (ChLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr curCh rest_f pa_ch sa_ch ∗
      ptsToUninit (ab 0 + 0x2c0#64) 0x250) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      57 [.i64 (keyVal &&& 7#64), .i64 (BitVec.zeroExtend 64 tag),
          .i64 (BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat)),
          .i64 0x8000000000000006#64, .i64 sretPtr, .i64 nicheMinus2Word,
          .i64 8#64, .i64 1#64, .v128 v8', .i64 vecNoneNicheWord] := by
  have hlin : mode = .linear := chLoopBudgetU_lin_of_skip hgt hdk hne hbud
  subst hlin
  have ⟨hab0, _, _, _⟩ := ds_alloca_bounds hab
  have hsk_stk : deps.codec.skipStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 rfl
    have h2 := deps.codec.baseCalleeStack_bounds.2.1; pm_omega
  have hchk_sk := ds_chk_skipField pl deps.calleeStackU _ hsk_stk
  have hsym_sk := ds_symAddr_7 pl deps.calleeStackU
  rcases hbud with ⟨hphys_in, hslots_in, hpa_ch, hsa_ch⟩
  have hmax_lt := deps.codec.h_maxWireLen_lt
  have hslack_p := top_linear_slack (show cur_ch.length ≤ bs.length by pm_omega) hphys_in hpa_ch
  have hslack_s := top_linear_slack (show cur_ch.length ≤ bs.length by pm_omega) hslots_in hsa_ch
  have hsp_b := deps.codec.stepPhys_bounds; have hss_b := deps.codec.stepSlots_bounds
  have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
  dsimp only [ChLivePre]
  iStart as [[#hctx hu150 hcur hdata hvs hvn hch hin hsret hh] hu2c0]
  have hsk_spec := fnSpecAt_atom_add_zero (fnSpecAt_subSkipField
    (sub_skip_field_u_ok deps.codec rfl wt_f tag 99 (ab 1) (ab 0 + 0x150#64) dataPtr dq bs rest_f pa_ch sa_ch (by pm_omega)))
  rw [← hsym_sk] at hsk_spec
  iDestruct (hsk_spec) with [#hctx] as #hsk
  wp_steps
  wp_call (subSkipFieldV2Spec heap block wt_f tag 99 (ab 1) (ab 0 + 0x150#64) dataPtr dq bs rest_f pa_ch sa_ch
    deps.codec.skipPhys deps.codec.skipSlots deps.codec.skipStack)
  dsimp only [subSkipFieldV2Spec, CallSpec.fn4, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hcur hdata hh]
  · iSplit
    · exact ⟨hwt_tr8.symm, by bv_omega, rfl, by decide, by decide, by pm_omega, by pm_omega⟩
    · iFrame
  · iIntros %retSk hpostSk; iClear hsk
    rcases hne with ⟨ht1, ht2, ht3, ht4, ht5, ht6⟩
    rcases hsk_r : skipField wt_f tag rest_f 99 with e_sk | rest_f'
    · dsimp only
      iDestruct hpostSk as ⟨%pa', %sa', %hpe, h1_p, hu150_16, hdata', herr, hh'⟩
      rcases hpe with ⟨hpa', hsa'⟩
      iDestruct (err_ptr_ne_zero (block := block) (errPtr := retSk) (k := 0)) with [herr] as [%hne0 herr]
      have hmf : ChainPB.mergeField curCh tag wt_f rest_f 99 = .error e_sk := by
        simp [ChainPB.mergeField, beq_false_of_ne ht1, beq_false_of_ne ht2, beq_false_of_ne ht3,
          beq_false_of_ne ht4, beq_false_of_ne ht5, beq_false_of_ne ht6, hsk_r, Bind.bind, Except.bind]
      obtain ⟨em, hem⟩ := mergeMessage_err_of_field protoPrefixStep_chainPB_mergeField hdv0 hlen_le hgt hdk hmf hloop_eq
      wp_steps; wp_branch hcz
      · exfalso; exact hne0 (by simpa using hcz)
      · wp_block; dsimp only [spqrDecodeState_ir_58]; wp_jump
        iMod (ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)) with [h1_p] as ha1
        have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) =
            ptsToUninit (ab 0) 0x160 := (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
        iDestruct (hreclose_vec) with [hdata' hvs] as hvec
        iDestruct (pq_reclose_chain_flex false fr block (ab 0) curM curCh
          (ab0_bnd hab0)) with [hvn hch hin] as hpq
        have ⟨hp1, hpa_rem⟩ := ch_bud_skip1 hep_b.1 hep_b.2.2 hslack_p hpa'
        have ⟨hs1, hsa_rem⟩ := ch_bud_skip1 hes_b.1 hes_b.2.2 hslack_s hsa'
        iApply (wp_ds_167 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
          { curM with chain := some curCh } retSk 0 pa' sa' rfl (by decide)
          (herr_to_dec em hem) hab hsret_b hp1 hs1 hpa_rem hsa_rem)
        rw [← hu160_m]; iFrame
    · dsimp only
      iDestruct hpostSk as ⟨%hret0, hcur', hdata', hh'⟩
      have ⟨hle_sk, _⟩ := skipField_suffix hsk_r
      have hmf : ChainPB.mergeField curCh tag wt_f rest_f 99 = .ok (curCh, rest_f') := by
        simp [ChainPB.mergeField, beq_false_of_ne ht1, beq_false_of_ne ht2, beq_false_of_ne ht3,
          beq_false_of_ne ht4, beq_false_of_ne ht5, beq_false_of_ne ht6, hsk_r, Bind.bind, Except.bind]
      have hloop' := mergeLoopBin_step_ok protoPrefixStep_chainPB_mergeField hgt hdk hmf hloop_eq
      have hbud' : ChLoopBudgetU deps bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh rest_f' pa_ch sa_ch := by
        have hm1 := Nat.mul_le_mul_left deps.topStepPhys (show bs.length - cur_ch.length ≤ bs.length - rest_f'.length by pm_omega)
        have hm2 := Nat.mul_le_mul_left deps.topStepSlots (show bs.length - cur_ch.length ≤ bs.length - rest_f'.length by pm_omega)
        exact ⟨hphys_in, hslots_in, by pm_omega, by pm_omega⟩
      wp_steps; wp_branch hcz
      · iApply (ih fr curCh rest_f' pa_ch sa_ch _ (by pm_omega) (by pm_omega) (by pm_omega) (v8_after_call hv8') hloop' hbud')
        dsimp only [ChLivePre]; iFrame
      · exfalso; simp [hret0] at hcz

set_option hygiene false in
local macro "ch_dk_err_close" hdk:term:max wpFn:ident "[" extraArg:term:max* "]" : tactic =>
  `(tactic| (
    have hlin : mode = .linear := chLoopBudgetU_lin_of_dk_err hgt $hdk hbud
    subst hlin
    have ⟨hp3, hs3, _, _, hpa_rem, hsa_rem, _, _⟩ := ch_lin_err_slack (by pm_omega) hgt hbud
    obtain ⟨em, hem⟩ := mergeMessage_err_of_dk protoPrefixStep_chainPB_mergeField hdv0 hlen_le hgt $hdk hloop_eq
    iMod (forget_sub_cursor_v2 ab dataPtr bs rest_f) with [hu150 hcur] as [hu160 ha1]
    iDestruct (hreclose_vec) with [hdata hvs] as hvec
    iDestruct (pq_reclose_chain_flex false fr block (ab 0) curM curCh
      (ab0_bnd hab0)) with [hvn hch hin] as hpq
    iApply ($wpFn deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      { curM with chain := some curCh } $extraArg* pa_ch sa_ch rfl (herr_to_dec em hem) hab hsret_b
      (ch_bud_dk2 hp3 hpa_rem).1 (ch_bud_dk2 hs3 hsa_rem).1
      (ch_bud_dk2 hp3 hpa_rem).2 (ch_bud_dk2 hs3 hsa_rem).2)
    dsimp only [ChErrPre]; iFrame))

set_option hygiene false in
local macro "ch_dispatch" fn:ident "[" preArgs:term:max* "]" : tactic =>
  `(tactic| (
    iApply ($fn deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
      hreclose_vec hab hbs_max hsret_b curM paBase saBase rest rest_ch0 len_ch ch0 chFuel ih
      herr_to_dec hr0_le_bs hdv0 hlen_le fr curCh cur_ch rest_f $preArgs*)
    dsimp only [ChLivePre]; iFrame))

/-- `B32..B38, B44..B46`: validate decoded `Chain` key and dispatch to Tags 1..6 or `skipField`. -/
private theorem wp_ds_32
    (fr : Bool) (curCh : ChainPB) (cur_ch rest_f : List (BitVec 8)) (keyVal : BitVec 64)
    (pa_ch sa_ch : Nat) (v8' : BitVec 128)
    (hfuel : rest_f.length - (rest_ch0.length - len_ch.toNat) ≤ chFuel)
    (hcur_le : cur_ch.length ≤ rest_ch0.length) (hgt : rest_ch0.length - len_ch.toNat < cur_ch.length)
    (hdv_k : decodeVarint cur_ch = .ok (keyVal, rest_f)) (hlt_dv : rest_f.length < cur_ch.length)
    (hlinks : curCh.links.length + cur_ch.length ≤ deps.maxEpochCap) (hv8' : v8'.truncate 64 = 1#64)
    (hloop_eq : mergeLoopBin ChainPB.mergeField (rest_ch0.length - (rest_ch0.length - len_ch.toNat))
        ch0 rest_ch0 (rest_ch0.length - len_ch.toNat) 99 =
      mergeLoopBin ChainPB.mergeField (cur_ch.length - (rest_ch0.length - len_ch.toNat))
        curCh cur_ch (rest_ch0.length - len_ch.toNat) 99)
    (hbud : ChLoopBudgetU deps bs physAvail slotsAvail paBase saBase rest_ch0 len_ch fr curCh cur_ch pa_ch sa_ch) :
    (ChLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr curCh rest_f pa_ch sa_ch ∗
      ptsToUninit (ab 0 + 0x2c0#64) 0x250) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      32 [.i64 keyVal, .i64 0x8000000000000006#64,
          .i64 (BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat)),
          .v128 v8', .i64 vecNoneNicheWord, .i64 sretPtr,
          .i64 nicheMinus2Word, .i64 8#64, .i64 1#64] := by
  have ⟨hab0, _, _, _⟩ := ds_alloca_bounds hab
  dsimp only [ChLivePre]
  iStart as [[#hctx hu150 hcur hdata hvs hvn hch hin hsret hh] hu2c0]
  wp_steps; wp_branch hhi
  · ch_dk_err_close (decodeKey_err_of_hi32 hdv_k (bne_iff_ne.mp hhi)) wp_ds_142 [keyVal]
  · have hhi_eq : keyVal >>> 32 = 0#64 := bne_eq_false_iff_eq.mp hhi
    wp_steps; wp_branch hwt6
    · ch_dk_err_close (decodeKey_err_of_wt_ge6 hdv_k hhi_eq (wt_not_lt6 (by simpa using hwt6))) wp_ds_143 [(keyVal &&& 7#64)]
    · have hwt_lt : (keyVal &&& 7#64).toNat < 6 := wt_lt6 (by simpa using hwt6)
      wp_steps; wp_branch htag0
      · ch_dk_err_close (decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt (by simpa using htag0)) wp_ds_144 []
      · have htag_ne0 : (keyVal.truncate 32) >>> 3 ≠ 0#32 := by simpa using htag0
        obtain ⟨wt_f, hwt_tr8, _, _, hdk⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0
        let tag : BitVec 32 := (keyVal.truncate 32) >>> 3
        have htag_tr : (BitVec.zeroExtend 64 tag).truncate 32 = tag := by bv_omega
        have htag_tr64 : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 keyVal) >>> 3) = tag := by
          dsimp only [tag]; bv_omega
        have htag_lt29 : tag.toNat < 2 ^ 29 := by dsimp only [tag]; bv_omega
        wp_steps; wp_branch hgt3
        · have hgt3_n : 3 < tag.toNat := (signed_gt3_iff htag_lt29).mp (by simpa [htag_tr64] using hgt3)
          wp_steps; wp_branch ht4
          · have ht4_eq : tag = 4#32 := htag_tr.symm.trans (by simpa [tag] using ht4)
            ch_dispatch wp_ds_55 [wt_f keyVal pa_ch sa_ch v8' hfuel hcur_le hgt hlt_dv hlinks hv8' hwt_tr8 (by rwa [← ht4_eq]) hloop_eq hbud]
          · have ht4_ne : tag ≠ 4#32 := fun h => by
              have h' : (BitVec.zeroExtend 64 tag).truncate 32 ≠ 4#32 := by simpa [tag] using ht4
              exact h' (htag_tr.trans h)
            wp_steps; wp_branch ht5
            · have ht5_eq : tag = 5#32 := htag_tr.symm.trans (by simpa [tag] using ht5)
              ch_dispatch wp_ds_63 [wt_f keyVal pa_ch sa_ch v8' hfuel hcur_le hgt hlt_dv hlinks hv8' hwt_tr8 hwt_lt (by rwa [← ht5_eq]) hloop_eq hbud]
            · have ht5_ne : tag ≠ 5#32 := fun h => by
                have h' : (BitVec.zeroExtend 64 tag).truncate 32 ≠ 5#32 := by simpa [tag] using ht5
                exact h' (htag_tr.trans h)
              wp_steps; wp_branch ht6
              · have ht6_ne : tag ≠ 6#32 := fun h => by
                  have h' : (BitVec.zeroExtend 64 tag).truncate 32 ≠ 6#32 := by simpa [tag] using ht6
                  exact h' (htag_tr.trans h)
                have hne : tag ≠ 1#32 ∧ tag ≠ 2#32 ∧ tag ≠ 3#32 ∧ tag ≠ 4#32 ∧ tag ≠ 5#32 ∧ tag ≠ 6#32 :=
                  ⟨fun h => by rw [h] at hgt3_n; exact absurd hgt3_n (by decide),
                   fun h => by rw [h] at hgt3_n; exact absurd hgt3_n (by decide),
                   fun h => by rw [h] at hgt3_n; exact absurd hgt3_n (by decide), ht4_ne, ht5_ne, ht6_ne⟩
                ch_dispatch wp_ds_57 [tag wt_f keyVal pa_ch sa_ch v8' hfuel hcur_le hgt hlt_dv hlinks hv8' hwt_tr8 hdk hne hloop_eq hbud]
              · have ht6_eq : tag = 6#32 := htag_tr.symm.trans (by simpa [tag] using ht6)
                ch_dispatch wp_ds_47 [wt_f keyVal pa_ch sa_ch v8' hfuel hcur_le hgt hlt_dv hlinks hv8' hwt_tr8 (by rwa [← ht6_eq]) hloop_eq hbud]
        · have hle3_n : tag.toNat ≤ 3 := by
            have h := mt (signed_gt3_iff htag_lt29).mpr (by simpa [htag_tr64] using hgt3); pm_omega
          wp_steps; wp_branch ht1
          · have ht1_eq : tag = 1#32 := htag_tr.symm.trans (by simpa [tag] using ht1)
            ch_dispatch wp_ds_51 [wt_f keyVal pa_ch sa_ch v8' hfuel hcur_le hgt hlt_dv hlinks hv8' hwt_tr8 hwt_lt (by rwa [← ht1_eq]) hloop_eq hbud]
          · have ht1_ne : tag ≠ 1#32 := fun h => by
              have h' : (BitVec.zeroExtend 64 tag).truncate 32 ≠ 1#32 := by simpa [tag] using ht1
              exact h' (htag_tr.trans h)
            wp_steps; wp_branch ht2
            · have ht2_eq : tag = 2#32 := htag_tr.symm.trans (by simpa [tag] using ht2)
              ch_dispatch wp_ds_59 [wt_f keyVal pa_ch sa_ch v8' hfuel hcur_le hgt hlt_dv hlinks hv8' hwt_tr8 hwt_lt (by rwa [← ht2_eq]) hloop_eq hbud]
            · have ht2_ne : tag ≠ 2#32 := fun h => by
                have h' : (BitVec.zeroExtend 64 tag).truncate 32 ≠ 2#32 := by simpa [tag] using ht2
                exact h' (htag_tr.trans h)
              wp_steps; wp_branch ht3
              · have ht3_ne : tag ≠ 3#32 := fun h => by
                  have h' : (BitVec.zeroExtend 64 tag).truncate 32 ≠ 3#32 := by simpa [tag] using ht3
                  exact h' (htag_tr.trans h)
                have hne : tag ≠ 1#32 ∧ tag ≠ 2#32 ∧ tag ≠ 3#32 ∧ tag ≠ 4#32 ∧ tag ≠ 5#32 ∧ tag ≠ 6#32 :=
                  ⟨ht1_ne, ht2_ne, ht3_ne,
                   fun h => by rw [h] at hle3_n; exact absurd hle3_n (by decide),
                   fun h => by rw [h] at hle3_n; exact absurd hle3_n (by decide),
                   fun h => by rw [h] at hle3_n; exact absurd hle3_n (by decide)⟩
                ch_dispatch wp_ds_57 [tag wt_f keyVal pa_ch sa_ch v8' hfuel hcur_le hgt hlt_dv hlinks hv8' hwt_tr8 hdk hne hloop_eq hbud]
              · have ht3_eq : tag = 3#32 := htag_tr.symm.trans (by simpa [tag] using ht3)
                have hdk3 : decodeKey cur_ch = .ok ((3#32, wt_f), rest_f) := by rwa [← ht3_eq]
                obtain ⟨epBaseP, epBaseS, hlinks_bud, hlinks_adv⟩ :=
                  chLoopBudgetU_links_enter (by pm_omega) hgt hlt_dv hdk3 hbud
                have herr_ep : ∀ e, mergeMessage ChainEpochPB.mergeField wt_f default rest_f 99 = .error e →
                    spqrDecodeState bs = .error .stateDecode := by
                  intro e he
                  have hmf : ChainPB.mergeField curCh 3#32 wt_f rest_f 99 = .error e := by
                    simp [ChainPB.mergeField, CryptoVerification.LibsignalSpqrV1.Proto.mergeRepeatedMessage,
                      he, Bind.bind, Except.bind]
                  obtain ⟨em, hem⟩ := mergeMessage_err_of_field protoPrefixStep_chainPB_mergeField
                    hdv0 hlen_le hgt hdk3 hmf hloop_eq
                  exact herr_to_dec em hem
                have hok30 : wt_f = .lengthDelimited →
                    ChainB30Cont deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
                      (tailPost := tailPost) curM epBaseP epBaseS fr curCh rest_f
                      (BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat)) := by
                  rintro rfl ep rest_f' pa' sa' v8'' hmf hlt_rf hv8'' hlin_b hcan_b
                  have hloop' := mergeLoopBin_step_ok protoPrefixStep_chainPB_mergeField hgt hdk3 hmf hloop_eq
                  have hbud' := hlinks_adv ep rest_f' pa' sa' hmf hlin_b hcan_b
                  exact ih fr { curCh with links := curCh.links ++ [ep] } rest_f' pa' sa' v8''
                    (by pm_omega) (by pm_omega) (by simp; pm_omega) hv8'' hloop' hbud'
                iApply (wp_ds_39 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
                  hreclose_vec hab hbs_max hsret_b curM epBaseP epBaseS fr curCh rest_f wt_f keyVal
                  (BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat)) pa_ch sa_ch v8'
                  (by pm_omega) hv8' hwt_tr8 (by pm_omega) hlinks_bud herr_ep hok30)
                dsimp only [ChLivePre]; iFrame

end ChInner

/-- `B30`: inductive `ChainPB::merge` loop (`B30 -> B31 -> B32` / `B127 -> wp_ds_123` or `B128`). -/
private theorem wp_ds_30 (topFuel : Nat)
    (hB2 : DsB2Cont deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      dataPtr VecShell topFuel)
    (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab)
    (hbs_ne : bs ≠ []) (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (curM : PqRatchetState) (cur rest rest_ch0 : List (BitVec 8))
    (len_ch : BitVec 64) (ch0 : ChainPB) (paBase saBase : Nat)
    (hch0 : ch0 = curM.chain.getD default)
    (hne_cur : cur ≠ []) (hcur_fuel : cur.length - 1 ≤ topFuel) (hcur_le_bs : cur.length ≤ bs.length)
    (hr_lt_cur : rest.length < cur.length) (hr0_lt : rest_ch0.length < rest.length)
    (hr0_drop : rest_ch0 = bs.drop (bs.length - rest_ch0.length))
    (hvec_cur : pqMaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hdk_top : decodeKey cur = .ok ((2#32, .lengthDelimited), rest))
    (hloop_top : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
      mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT)
    (hdv0 : decodeVarint rest = .ok (len_ch, rest_ch0)) (hlen_le : len_ch.toNat ≤ rest_ch0.length)
    (hbud_exit : ∀ ch' pa_ch sa_ch,
      mergeMessage ChainPB.mergeField .lengthDelimited ch0 rest 100 = .ok (ch', rest_ch0.drop len_ch.toNat) →
      (mode = .linear →
        physAvail - deps.topStepPhys * (bs.length - (rest_ch0.drop len_ch.toNat).length) ≤ pa_ch ∧
        slotsAvail - deps.topStepSlots * (bs.length - (rest_ch0.drop len_ch.toNat).length) ≤ sa_ch) →
      (mode = .canon → paBase ≤ pa_ch ∧ saBase ≤ sa_ch) →
      TopLoopBudgetU deps bs physAvail slotsAvail { curM with chain := some ch' }
        (rest_ch0.drop len_ch.toNat) pa_ch sa_ch) :
    ∀ chFuel : Nat,
      ChB30IH deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
        (tailPost := tailPost) curM paBase saBase rest_ch0 len_ch ch0 chFuel := by
  have herr_to_dec : ∀ e, mergeMessage ChainPB.mergeField .lengthDelimited ch0 rest 100 = .error e →
      spqrDecodeState bs = .error .stateDecode := by
    intro e he
    have hm_opt : mergeMessage ChainPB.mergeField .lengthDelimited (curM.chain.getD default) rest 100 = .error e := by
      rwa [← hch0]
    have hmf_top : PqRatchetState.mergeField curM 2#32 .lengthDelimited rest 100 = .error e := by
      simp [PqRatchetState.mergeField, mergeOptMessage_err hm_opt, Bind.bind, Except.bind]
    exact spqrDecodeState_err_of_loopBin hbs_ne (hloop_top.trans (topLoopBin_err_of_field hne_cur hdk_top hmf_top))
  intro chFuel
  induction chFuel using Nat.strongRecOn with
  | ind chFuel ih_strong =>
    intro fr curCh cur_ch pa_ch sa_ch v8' hfuel hcur_le hlinks hv8' hloop_eq hbud
    have ⟨hab0, _, _, _⟩ := ds_alloca_bounds hab
    have hstk := deps.calleeStackU_bounds
    have hchk_dv := ds_chk_decodeVarint pl deps.calleeStackU deps.codec.varintStack hstk.2.2.1
    have hsym_dv := ds_symAddr_9 pl deps.calleeStackU
    have hmax_lt := deps.codec.h_maxWireLen_lt
    dsimp only [ChLivePre]
    iStart as [[#hctx hu150 hcur hdata hvs hvn hch hin hsret hh] hu2c0]
    iDestruct (subCursor_expose_len (ab 1) (ab 0 + 0x150#64) dataPtr bs cur_ch) with [hcur] as
      ⟨%R_cur, %hcur_drop, h158, hRcur, %hcur_back⟩
    have ha158 : (ab 0 + 0x150#64) + 8#64 = ab 0 + 0x158#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha158] at hcur_back ⊢
    wp_steps; wp_branch hls
    · have hle_lim : cur_ch.length ≤ rest_ch0.length - len_ch.toNat := by
        have h : BitVec.ofNat 64 cur_ch.length ≤ BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat) := by
          simpa [BitVec.le_def] using hls
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by pm_omega), Nat.mod_eq_of_lt (by pm_omega)] at h; exact h
      wp_block; dsimp only [spqrDecodeState_ir_127]; wp_branch heq
      · have heq_lim : cur_ch.length = rest_ch0.length - len_ch.toNat :=
          (ofNat_eq_iff (by pm_omega) (by pm_omega)).mp (by simpa using heq)
        have hcur_eq_drop : cur_ch = rest_ch0.drop len_ch.toNat :=
          sub_cursor_eq_drop hcur_drop hr0_drop (by pm_omega) hlen_le heq_lim
        have hmm := mergeMessage_ok_of_exit protoPrefixStep_chainPB_mergeField hdv0 hlen_le heq_lim hloop_eq
        have hm_opt : mergeMessage ChainPB.mergeField .lengthDelimited (curM.chain.getD default) rest 100 =
            .ok (curCh, rest_ch0.drop len_ch.toNat) := by rwa [← hch0]
        have hmf_top : PqRatchetState.mergeField curM 2#32 .lengthDelimited rest 100 =
            .ok ({ curM with chain := some curCh }, rest_ch0.drop len_ch.toNat) := by
          simp [PqRatchetState.mergeField, mergeOptMessage_ok hm_opt, Bind.bind, Except.bind]
        have hloop_next := hloop_top.trans (topLoopBin_step_ok hne_cur hdk_top hmf_top)
        have ⟨hlin_ex, hcan_ex⟩ := chLoopBudgetU_exit hlen_le heq_lim hbud
        have hbud_next := hbud_exit curCh pa_ch sa_ch hmm hlin_ex hcan_ex
        have hdrop_len : (rest_ch0.drop len_ch.toNat).length = rest_ch0.length - len_ch.toNat := List.length_drop
        iDestruct (hcur_back) with [h158 hRcur] as hcur'
        iDestruct (pq_reclose_chain_flex (mode == .canon) fr block (ab 0) curM curCh
          (add_bnd_v2 (p := ab 0) (off := 0x160) (sz := 0x160) (by pm_omega))) with [hvn hch hin] as hpq
        rw [hcur_eq_drop] at hcur_drop ⊢
        rw [← hdrop_len]
        iApply (wp_ds_123 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab dataPtr VecShell topFuel
          hB2 hreclose_vec hab hbs_ne (by pm_omega) hsret_b { curM with chain := some curCh }
          (rest_ch0.drop len_ch.toNat) pa_ch sa_ch v8' (by pm_omega) (by pm_omega) hcur_drop
          (by dsimp only [pqMaxVecLen] at hvec_cur ⊢; pm_omega)
          (by dsimp only [pqChainLinksLen]; pm_omega) hv8' hbud_next hloop_next)
        iFrame
      · have hne_lim : cur_ch.length ≠ rest_ch0.length - len_ch.toNat := fun h => by rw [h] at heq; simp at heq
        have hlin : mode = .linear := chLoopBudgetU_lin_of_eof hle_lim hne_lim hbud
        subst hlin; rcases hbud with ⟨hp_in, hs_in, hpa_ch, hsa_ch⟩
        have hslack_p := top_linear_slack (show cur_ch.length ≤ bs.length by pm_omega) hp_in hpa_ch
        have hslack_s := top_linear_slack (show cur_ch.length ≤ bs.length by pm_omega) hs_in hsa_ch
        have ⟨hp2, hpa_rem⟩ := ch_bud_eof2 deps.codec.errPhys_bounds.1 hslack_p
        have ⟨hs2, hsa_rem⟩ := ch_bud_eof2 deps.codec.errSlots_bounds.1 hslack_s
        obtain ⟨em, hem⟩ := mergeMessage_err_of_eof protoPrefixStep_chainPB_mergeField
          hdv0 hlen_le hle_lim hne_lim hloop_eq
        iDestruct (hcur_back) with [h158 hRcur] as hcur'
        iMod (forget_sub_cursor_v2 ab dataPtr bs cur_ch) with [hu150 hcur'] as [hu160 ha1]
        iDestruct (hreclose_vec) with [hdata hvs] as hvec
        iDestruct (pq_reclose_chain_flex false fr block (ab 0) curM curCh
          (ab0_bnd hab0)) with [hvn hch hin] as hpq
        iApply (wp_ds_128 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
          { curM with chain := some curCh } pa_ch sa_ch rfl (herr_to_dec em hem) hab hsret_b
          hp2 hs2 hpa_rem hsa_rem)
        dsimp only [ChErrPre]; iFrame
    · have hgt : rest_ch0.length - len_ch.toNat < cur_ch.length := by
        have h : ¬ (BitVec.ofNat 64 cur_ch.length ≤ BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat)) := by
          simpa [BitVec.le_def] using hls
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by pm_omega), Nat.mod_eq_of_lt (by pm_omega)] at h; pm_omega
      iDestruct (hcur_back) with [h158 hRcur] as hcur'
      have ⟨hdv_p, hdv_s, hdv_ok⟩ := chLoopBudgetU_has_varint (by pm_omega) hgt hbud
      have hdv_spec := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
        (sub_decode_varint_u_ok deps.codec (ab 1) (ab 0 + 0x150#64) dataPtr dq bs cur_ch
          pa_ch sa_ch (by pm_omega) hdv_ok))
      rw [← hsym_dv] at hdv_spec
      iDestruct (hdv_spec) with [#hctx] as #hdv
      wp_steps
      wp_call (subDecodeVarintV2Spec heap block (ab 1) (ab 0 + 0x150#64) dataPtr dq bs cur_ch
        pa_ch sa_ch deps.codec.varintPhys deps.codec.varintSlots deps.codec.varintStack)
      dsimp only [subDecodeVarintV2Spec, CallSpec.fn1_pair, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
      iSplitL [hcur' hdata hh]
      · iSplit; · exact ⟨rfl, hdv_p, hdv_s⟩
        · iFrame
      · iIntros %ret0 %ret1 hpostDv; iClear hdv
        rcases hdv_k : decodeVarint cur_ch with edv | ⟨keyVal, rest_f⟩
        · dsimp only
          iDestruct hpostDv as ⟨%pa', %sa', %hpe, h1_p, hu150_16, hdata', herr, hh'⟩
          rcases hpe with ⟨hret0_1, hpa', hsa'⟩
          have hdk_none : (decodeKey cur_ch).toOption = none := by
            unfold decodeKey; simp [hdv_k, Bind.bind, Except.bind, Except.toOption]
          have hlin : mode = .linear := chLoopBudgetU_lin_of_dk_err hgt hdk_none hbud
          subst hlin
          have ⟨_, _, hp_v2, hs_v2, _, _, hpa_v, hsa_v⟩ := ch_lin_err_slack (by pm_omega) hgt hbud
          obtain ⟨em, hem⟩ := mergeMessage_err_of_dk protoPrefixStep_chainPB_mergeField hdv0 hlen_le hgt hdk_none hloop_eq
          wp_steps; wp_branch hbit
          · iMod (ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)) with [h1_p] as ha1
            have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) =
                ptsToUninit (ab 0) 0x160 := (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
            iDestruct (hreclose_vec) with [hdata' hvs] as hvec
            iDestruct (pq_reclose_chain_flex false fr block (ab 0) curM curCh
              (ab0_bnd hab0)) with [hvn hch hin] as hpq
            have ⟨hp1, hpa_rem⟩ := ch_bud_dv1 hp_v2 hpa_v hpa'
            have ⟨hs1, hsa_rem⟩ := ch_bud_dv1 hs_v2 hsa_v hsa'
            iApply (wp_ds_167 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
              { curM with chain := some curCh } ret1 0 pa' sa' rfl (by decide)
              (herr_to_dec em hem) hab hsret_b hp1 hs1 hpa_rem hsa_rem)
            rw [← hu160_m]; iFrame
          · exfalso; simp [hret0_1] at hbit
        · dsimp only
          iDestruct hpostDv as ⟨%hpok, hcur'', hdata', hh'⟩
          rcases hpok with ⟨hret0_0, hret1_kv⟩
          have ⟨hlt_dv, _⟩ := decodeVarint_suffix hdv_k
          wp_steps; wp_branch hbit
          · exfalso; simp [hret0_0] at hbit
          · rw [hret1_kv]
            have ih' := ih_strong (cur_ch.length - (rest_ch0.length - len_ch.toNat) - 1) (by pm_omega)
            iApply (wp_ds_32 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
              hreclose_vec hab hbs_max hsret_b curM paBase saBase rest rest_ch0 len_ch ch0
              (cur_ch.length - (rest_ch0.length - len_ch.toNat) - 1) ih' herr_to_dec (by pm_omega) hdv0 hlen_le
              fr curCh cur_ch rest_f keyVal pa_ch sa_ch _ (by pm_omega) hcur_le hgt hdv_k hlt_dv hlinks
              (v8_after_call hv8') hloop_eq hbud)
            dsimp only [ChLivePre]; iFrame

/-! ## 3. Exported Tag 2 Entry (`wp_ds_15`: `B15..B20`, `B29` -> `wp_ds_30`) -/

/-- `B15`: Tag 2 (`PqRatchetState.chain`) entry -> optional `ChainPB` init (`B16`),
wire-type check (`B17 -> B145`), length varint (`B18 -> B19 -> B20 -> B167`),
underflow check (`B29 -> B164`), and `ChainPB::merge` loop (`wp_ds_30`). -/
public theorem wp_ds_15 (topFuel : Nat)
    (hB2 : DsB2Cont deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      dataPtr VecShell topFuel)
    (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab)
    (hbs_ne : bs ≠ []) (hbs_max : bs.length ≤ deps.codec.maxWireLen)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (curM : PqRatchetState) (cur rest : List (BitVec 8)) (wt : WireType) (keyVal : BitVec 64)
    (curPhys curSlots : Nat) (v8 : BitVec 128)
    (hne_cur : cur ≠ []) (hcur_fuel : cur.length - 1 ≤ topFuel) (hcur_le_bs : cur.length ≤ bs.length)
    (hr_lt_cur : rest.length < cur.length)
    (hvec_cur : pqMaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hlinks_cur : pqChainLinksLen curM + cur.length ≤ deps.maxEpochCap)
    (hv8 : v8.truncate 64 = 1#64) (hwt_tr8 : wt.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk_top : decodeKey cur = .ok ((2#32, wt), rest))
    (hbud : TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots)
    (hloop_top : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
      mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT) :
    (ctx ∗
     ptsToUninit (ab 0) 0x150 ∗
     ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) dataPtr bs rest ∗
     ptsTo dataPtr dq bs ∗ VecShell ∗
     PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full curM ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗
     ptsToUninit sretPtr 0x160 ∗
     heap curPhys curSlots) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      15 [.i64 (keyVal &&& 7#64), .i64 8#64, .i64 1#64, .i64 0x8000000000000006#64,
          .i64 sretPtr, .i64 nicheMinus2Word, .v128 v8, .i64 vecNoneNicheWord] := by
  have ⟨hab0, _, _, _⟩ := ds_alloca_bounds hab
  have hstk := deps.calleeStackU_bounds
  have hchk_dv := ds_chk_decodeVarint pl deps.calleeStackU deps.codec.varintStack hstk.2.2.1
  have hsym_dv := ds_symAddr_9 pl deps.calleeStackU
  have hmax_lt := deps.codec.h_maxWireLen_lt
  let ch0 := curM.chain.getD default
  have hlinks0 : ch0.links.length + rest.length ≤ deps.maxEpochCap := by
    dsimp only [ch0, pqChainLinksLen] at hlinks_cur ⊢
    rcases h : curM.chain with _ | c
    · change ([] : List ChainEpochPB).length + rest.length ≤ deps.maxEpochCap
      rw [h] at hlinks_cur; simp at hlinks_cur ⊢; pm_omega
    · rw [h] at hlinks_cur; simp at hlinks_cur ⊢; pm_omega
  have hlin_err : mode = .linear →
      2 * prostErrStepPhys ≤ curPhys ∧ 2 * prostErrStepSlots ≤ curSlots ∧
      deps.codec.varintPhys + prostErrStepPhys ≤ curPhys ∧
      deps.codec.varintSlots + prostErrStepSlots ≤ curSlots ∧
      physAvail - deps.physNeedU bs ≤ curPhys - 2 * prostErrStepPhys ∧
      slotsAvail - deps.slotsNeedU bs ≤ curSlots - 2 * prostErrStepSlots ∧
      physAvail - deps.physNeedU bs ≤ curPhys - deps.codec.varintPhys - prostErrStepPhys ∧
      slotsAvail - deps.slotsNeedU bs ≤ curSlots - deps.codec.varintSlots - prostErrStepSlots := by
    intro hm; subst hm; rcases hbud with ⟨hp_in, hs_in, hpa, hsa⟩
    have hslack_p := top_linear_slack hcur_le_bs hp_in hpa
    have hslack_s := top_linear_slack hcur_le_bs hs_in hsa
    have ⟨hp2, hp_v1, hpa_rem, hpa_v⟩ :=
      ch_bud_top_err deps.codec.errPhys_bounds.1 deps.codec.errPhys_bounds.2.1 hslack_p
    have ⟨hs2, hs_v1, hsa_rem, hsa_v⟩ :=
      ch_bud_top_err deps.codec.errSlots_bounds.1 deps.codec.errSlots_bounds.2.1 hslack_s
    exact ⟨hp2, hs2, hp_v1, hs_v1, hpa_rem, hsa_rem, hpa_v, hsa_v⟩
  have herr_top : ∀ e, mergeMessage ChainPB.mergeField wt ch0 rest 100 = .error e →
      spqrDecodeState bs = .error .stateDecode := by
    intro e he
    have hmf : PqRatchetState.mergeField curM 2#32 wt rest 100 = .error e := by
      simp [PqRatchetState.mergeField, mergeOptMessage_err he, Bind.bind, Except.bind]
    exact spqrDecodeState_err_of_loopBin hbs_ne (hloop_top.trans (topLoopBin_err_of_field hne_cur hdk_top hmf))
  have cont_17 :
      (ChLivePre deps sretPtr dataPtr dq bs ab VecShell curM (mode == .canon) ch0 rest curPhys curSlots ∗
       ptsToUninit (ab 0 + 0x2c0#64) 0x250) ⊢
      DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
        17 [.i64 (keyVal &&& 7#64), .i64 0x8000000000000006#64, .i64 sretPtr,
            .i64 nicheMinus2Word, .i64 8#64, .i64 1#64, .v128 v8, .i64 vecNoneNicheWord] := by
    dsimp only [ChLivePre]
    iStart as [[#hctx hu150 hcur hdata hvs hvn hch hin hsret hh] hu2c0]
    wp_steps; wp_branch hne2
    · have hwt_ne : wt ≠ .lengthDelimited := by
        intro h; subst h
        have htr : (keyVal &&& 7#64).truncate 8 = 2#8 := by simpa [WireType.toU32] using hwt_tr8.symm
        have heq2 : (keyVal &&& 7#64) = 2#64 := (and7_eq2_iff_truncate8 keyVal).mpr htr
        rw [heq2] at hne2; simp at hne2
      have hmf : PqRatchetState.mergeField curM 2#32 wt rest 100 =
          .error (.unexpectedWireType .lengthDelimited wt) := by
        simp [PqRatchetState.mergeField,
          mergeOptMessage_err (mergeMessage_err_of_wt ChainPB.mergeField (curM.chain.getD default) rest 100 hwt_ne),
          Bind.bind, Except.bind]
      have hlin : mode = .linear := topLoopBudgetU_lin_of_field_err hne_cur hdk_top hmf hbud
      subst hlin; have ⟨hp2, hs2, _, _, hpa_rem, hsa_rem, _, _⟩ := hlin_err rfl
      have hdec := herr_top _ (mergeMessage_err_of_wt ChainPB.mergeField ch0 rest 100 hwt_ne)
      iMod (forget_sub_cursor_v2 ab dataPtr bs rest) with [hu150 hcur] as [hu160 ha1]
      iDestruct (hreclose_vec) with [hdata hvs] as hvec
      iDestruct (pq_reclose_chain_flex false false block (ab 0) curM ch0
        (add_bnd_v2 (p := ab 0) (off := 0x160) (sz := 0x160) (by pm_omega))) with [hvn hch hin] as hpq
      iApply (wp_ds_145 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
        { curM with chain := some ch0 } (keyVal &&& 7#64) curPhys curSlots rfl hdec hab hsret_b
        hp2 hs2 hpa_rem hsa_rem)
      dsimp only [ChErrPre]; iFrame
    · have heq2 : keyVal &&& 7#64 = 2#64 := by simpa using hne2
      have hwt_ld : wt = .lengthDelimited := by
        have htr : wt.toU32.truncate 8 = 2#8 := hwt_tr8.trans ((and7_eq2_iff_truncate8 keyVal).mp heq2)
        cases wt <;> first | rfl | (exfalso; revert htr; decide)
      subst hwt_ld
      have ⟨hdv_p, hdv_s, hdv_ok⟩ :
          deps.codec.varintPhys ≤ curPhys ∧ deps.codec.varintSlots ≤ curSlots ∧
          (mode = .linear ∨ ∃ len r0, decodeVarint rest = .ok (len, r0)) := by
        cases mode with
        | linear => have ⟨_, _, hp, hs, _, _, _, _⟩ := hlin_err rfl; exact ⟨by pm_omega, by pm_omega, Or.inl rfl⟩
        | canon =>
          have ⟨hvp, hvs⟩ := deps.codec.h_canon_varint rfl
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmc, _, _, _, _, _, _⟩ := top_chain_canon_peel hne_cur hdk_top hbud
          obtain ⟨_, len, r0, _, _, _, hdv, _, _, _⟩ := msgCanon_entry_props (by rw [hmc]; rfl)
          exact ⟨by pm_omega, by pm_omega, Or.inr ⟨len, r0, hdv⟩⟩
      have hdv_spec := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
        (sub_decode_varint_u_ok deps.codec (ab 1) (ab 0 + 0x150#64) dataPtr dq bs rest
          curPhys curSlots (by pm_omega) hdv_ok))
      rw [← hsym_dv] at hdv_spec
      iDestruct (hdv_spec) with [#hctx] as #hdv
      wp_steps
      wp_call (subDecodeVarintV2Spec heap block (ab 1) (ab 0 + 0x150#64) dataPtr dq bs rest
        curPhys curSlots deps.codec.varintPhys deps.codec.varintSlots deps.codec.varintStack)
      dsimp only [subDecodeVarintV2Spec, CallSpec.fn1_pair, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
      iSplitL [hcur hdata hh]
      · iSplit; · exact ⟨rfl, hdv_p, hdv_s⟩
        · iFrame
      · iIntros %ret0 %ret1 hpostDv; iClear hdv
        rcases hdv0 : decodeVarint rest with edv | ⟨len_ch, rest_ch0⟩
        · dsimp only
          iDestruct hpostDv as ⟨%pa', %sa', %hpe, h1_p, hu150_16, hdata', herr, hh'⟩
          rcases hpe with ⟨hret0_1, hpa', hsa'⟩
          iDestruct (err_ptr_ne_zero (block := block) (errPtr := ret1) (k := 0)) with [herr] as [%hne0 herr]
          have hmf : PqRatchetState.mergeField curM 2#32 .lengthDelimited rest 100 = .error edv := by
            simp [PqRatchetState.mergeField,
              mergeOptMessage_err (mergeMessage_err_of_dv ChainPB.mergeField (curM.chain.getD default) 99 hdv0),
              Bind.bind, Except.bind]
          have hlin : mode = .linear := topLoopBudgetU_lin_of_field_err hne_cur hdk_top hmf hbud
          subst hlin; have ⟨_, _, hp_v1, hs_v1, _, _, hpa_v, hsa_v⟩ := hlin_err rfl
          have hdec := herr_top edv (mergeMessage_err_of_dv ChainPB.mergeField ch0 99 hdv0)
          wp_steps; wp_branch hbz
          · exfalso; simp [hret0_1] at hbz
          · wp_block; dsimp only [spqrDecodeState_ir_19]; wp_branch hcz
            · exfalso; exact hne0 (by simpa using hcz)
            · wp_block; dsimp only [spqrDecodeState_ir_20]; wp_jump
              iMod (ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)) with [h1_p] as ha1
              have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) =
                  ptsToUninit (ab 0) 0x160 := (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
              iDestruct (hreclose_vec) with [hdata' hvs] as hvec
              iDestruct (pq_reclose_chain_flex false false block (ab 0) curM ch0
                (ab0_bnd hab0)) with [hvn hch hin] as hpq
              have ⟨hp1, hpa_rem⟩ := ch_bud_dv1_exact hp_v1 hpa_v hpa'
              have ⟨hs1, hsa_rem⟩ := ch_bud_dv1_exact hs_v1 hsa_v hsa'
              iApply (wp_ds_167 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
                { curM with chain := some ch0 } ret1 0 pa' sa' rfl (by decide) hdec hab hsret_b
                hp1 hs1 hpa_rem hsa_rem)
              rw [← hu160_m]; iFrame
        · dsimp only
          iDestruct hpostDv as ⟨%hpok, hcur', hdata', hh'⟩
          rcases hpok with ⟨hret0_0, hret1_len⟩
          have ⟨hr0_lt, _⟩ := decodeVarint_suffix hdv0
          rw [hret1_len]
          wp_steps; wp_branch hbz
          · iDestruct (subCursor_expose_len (ab 1) (ab 0 + 0x150#64) dataPtr bs rest_ch0) with [hcur'] as
              ⟨%R_cur, %hr0_drop, h158, hRcur, %hcur_back⟩
            have ha158 : (ab 0 + 0x150#64) + 8#64 = ab 0 + 0x158#64 := by rw [BitVec.add_assoc]; rfl
            rw [ha158] at hcur_back ⊢
            wp_steps; wp_branch hcc
            · have hgt_len : rest_ch0.length < len_ch.toNat := by
                have h : BitVec.ofNat 64 rest_ch0.length < len_ch := by simpa [BitVec.lt_def] using hcc
                rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega)] at h; exact h
              have hmf : PqRatchetState.mergeField curM 2#32 .lengthDelimited rest 100 = .error .bufferUnderflow := by
                simp [PqRatchetState.mergeField,
                  mergeOptMessage_err (mergeMessage_err_of_underflow ChainPB.mergeField (curM.chain.getD default) 99 hdv0 hgt_len),
                  Bind.bind, Except.bind]
              have hlin : mode = .linear := topLoopBudgetU_lin_of_field_err hne_cur hdk_top hmf hbud
              subst hlin; have ⟨hp2, hs2, _, _, hpa_rem, hsa_rem, _, _⟩ := hlin_err rfl
              have hdec := herr_top .bufferUnderflow
                (mergeMessage_err_of_underflow ChainPB.mergeField ch0 99 hdv0 hgt_len)
              iDestruct (hcur_back) with [h158 hRcur] as hcur''
              iMod (forget_sub_cursor_v2 ab dataPtr bs rest_ch0) with [hu150 hcur''] as [hu160 ha1]
              iDestruct (hreclose_vec) with [hdata' hvs] as hvec
              iDestruct (pq_reclose_chain_flex false false block (ab 0) curM ch0
                (add_bnd_v2 (p := ab 0) (off := 0x160) (sz := 0x160) (by pm_omega))) with [hvn hch hin] as hpq
              iApply (wp_ds_164 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
                { curM with chain := some ch0 } curPhys curSlots rfl hdec hab hsret_b
                hp2 hs2 hpa_rem hsa_rem)
              dsimp only [ChErrPre]; iFrame
            · have hlen_le : len_ch.toNat ≤ rest_ch0.length := by
                have h : ¬ (BitVec.ofNat 64 rest_ch0.length < len_ch) := by simpa [BitVec.lt_def] using hcc
                rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega)] at h; pm_omega
              have hsub_eq : BitVec.ofNat 64 rest_ch0.length - len_ch =
                  BitVec.ofNat 64 (rest_ch0.length - len_ch.toNat) := sub_len_bv (by pm_omega) hlen_le
              rw [hsub_eq]
              obtain ⟨paBase, saBase, hch_bud0, hbud_exit⟩ :=
                chLoopBudgetU_enter (ch0 := ch0) rfl hne_cur hdk_top hr_lt_cur hdv0 hr0_lt hlen_le hbud
              iDestruct (hcur_back) with [h158 hRcur] as hcur''
              iApply (wp_ds_30 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
                topFuel hB2 hreclose_vec hab hbs_ne hbs_max hsret_b curM cur rest rest_ch0 len_ch ch0
                paBase saBase rfl hne_cur hcur_fuel hcur_le_bs hr_lt_cur hr0_lt hr0_drop hvec_cur
                hdk_top hloop_top hdv0 hlen_le hbud_exit
                (rest_ch0.length - (rest_ch0.length - len_ch.toNat))
                (mode == .canon) ch0 rest_ch0 curPhys curSlots _
                (Nat.le_refl _) (Nat.le_refl _) (by pm_omega) (v8_after_call hv8) rfl hch_bud0)
              dsimp only [ChLivePre]; iFrame
          · exfalso; simp [hret0_0] at hbz
  iStart as [#hctx hu150 hcur hdata hvs hpq hu2c0 hsret hh]
  dsimp only [PqRatchetStatePBOwn]
  iDestruct hpq as [%hbpq hvn hopt_ch hin]
  rw [show (ab 0 + 0x160#64) + 0x30#64 = ab 0 + 0x190#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 0x160#64) + 0x80#64 = ab 0 + 0x1e0#64 by rw [BitVec.add_assoc]; rfl]
  rcases hch_opt : curM.chain with _ | ch
  · have hch0_def : ch0 = default := by dsimp only [ch0]; rw [hch_opt]; rfl
    dsimp only [OptChainPBOwn, ptsToU64]
    iDestruct hopt_ch as ⟨%tail, %htp, h0, h8⟩; rcases htp with ⟨hb80, htail⟩
    rw [show (ab 0 + 0x190#64) + 8#64 = ab 0 + BitVec.ofNat 64 (0x190 + 8) by rw [BitVec.add_assoc]; rfl]
    wp_steps; wp_branch hne
    · exfalso; revert hne; decide
    · iMod (optChain_none_prep_bupd (ab 0) htail) with [h0 h8] as
        [hu190 [hu1a0 [hu1b0 [hu1b8 [hu1c0 [hu1d0 [ht8 hu1dc]]]]]]]
      wp_steps; dsimp only [spqrDecodeState_ir_16]; wp_jump
      iApply (cont_17); rw [hch0_def]; dsimp only [ChLivePre]; iFrame
      iApply (chainFlex_default_of_b16 (mode == .canon) (mode == .canon) block (ab 0)
        (tail8 := (tail.drop 60).take 8) hb80 (by simp [htail]))
      iFrame
  · have hlin : mode = .linear := by
      cases hm : mode with
      | linear => rfl
      | canon =>
        subst hm; obtain ⟨hnone, _⟩ := top_chain_canon_peel hne_cur hdk_top hbud
        rw [hch_opt] at hnone; cases hnone
    subst hlin
    have hch0_eq : ch0 = ch := by dsimp only [ch0]; rw [hch_opt]; rfl
    dsimp only [OptChainPBOwn]
    iDestruct (chainPB_expose_cap block (ab 0 + 0x190#64) ch) with [hopt_ch] as
      ⟨%cap, %R_c, %hcap63, h0, hRc, %hback⟩
    wp_steps; wp_branch hne
    · iDestruct (hback) with [h0 hRc] as hch_own
      iDestruct (chainPBOwn_to_flex_false block (ab 0 + 0x190#64) ch) with [hch_own] as hch_fl
      iApply (cont_17); rw [hch0_eq]; dsimp only [ChLivePre]; iFrame
    · exfalso; exact cap_add_one_ne_zero hcap63 (by simpa using hne)

end ChainBlocks

end LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChain
