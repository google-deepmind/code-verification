/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import Lean
public import ProofLib
public import ProofLib.ABI.V2
public import ProofLib.VDec.V2
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateEpilogue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase -- proof-setup: allow-public-import
public import GeneratedLean.VDec.SpqrDecodeStateDecomp -- proof-setup: allow-public-import
import ProofLib.IPM
import LibsignalBinary.Proofs.Wire.Prost
import LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs
import LibsignalBinary.Proofs.Spqr.ProtoMergeStep
import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame
import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop
import LibsignalBinary.Proofs.Spqr.ProtoMergeEpoch
import LibsignalBinary.Proofs.Spqr.ProtoMergeReloc
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b

/-!
# SPQR v1.6.0 Tag 2 Error Funnels & Inlined `ChainEpochPB::merge` (`ProtoDecodeStateChainEpoch`)

ProofLib V2 (`wpBlock` + `IPM` + `ABI.V2`) proofs for:
- All `ChainPB` error funnels (`B128`, `B142..B145`, `B162..B166`, `B193..B202`) -> `wp_ds_167`
- All `ChainEpochPB` drop & error funnels (`B148..B161`, `B197`, `B203..B207`, `B209`)
- `ChainEpochPB` `RawVec::grow_one` + 112-byte NEON append copy (`B42..B43`, `B90`)
- Inlined `ChainEpochPB::merge` loop & `links` entry (`B39..B41`, `B68..B85`, `B88..B89`)
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpoch

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_assoc sepConj_emp emp_sepConj
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_zero
  bupd_mono bupd_frame_l bupd_frame_r length_leBytes64 length_leBytes32 length_leBytes128
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (CallSpec FnSpecAt)
open VDec.IR (AllocaId Val AllocaBaseBoundsOk)
open VDec.V2 (wpBlock)
open CryptoVerification.LibsignalSpqrV1 (
  EpochDirectionPB ChainEpochPB ChainPB PqRatchetState spqrDecodeState
)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType DecodeErr RECURSION_LIMIT
  decodeVarint decodeKey skipField mergeMessage mergeOptMessage
)
open CryptoVerification.SpqrV1.Prost.MessageMerge (mergeLoopBin)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn OptVersionNegotiationPBOwn
  EpochDirectionPBOwn OptEpochDirectionPBOwn ChainEpochPBOwn ChainEpochPBSliceOwn
  OptChainPBOwn OptChainParamsPBOwn ChainPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word PqRatchetStatePBOwn OptPqRatchetInnerPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (
  ProstSubCursorOwn prostErrStepPhys prostErrStepSlots mergePhysNeed mergeSlotsNeed
  decodeVarint_suffix skipField_suffix mergeMessage_suffix
  decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6 decodeKey_err_of_zero_tag decodeKey_ok_of_checks
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (mergeOptMessage_ok mergeOptMessage_err)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (
  wt_not_lt6 wt_lt6 ofNat_eq_iff err_ptr_ne_zero cap_add_one_ne_zero
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeEpoch (merge_epoch_direction_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeReloc (relocatable_chainEpochPBOwn)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (
  BudgetMode mergeMsgCanon msgPhysNeedU msgSlotsNeedU
  EpochDirFlexOwn MaybeZeroCapByteVecOwn
  sub_decode_varint_u_ok sub_skip_field_u_ok sub_message_merge_u_ok
  err_from_uninit_u_ok err_push_wrap_u_ok
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (epochDirStepCanon)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (
  SpqrDecodeStateDepsU growEpochCostP growEpochCostS chainEpochGrowOneSpecU chainEpochPBSliceOwn_append_singleton
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs (
  fnSpecAt_atom_add_zero
  freeBlockNoRefundV2Spec fnSpecAt_freeBlockNoRefund
  prostErrFromUninitV2Spec fnSpecAt_errFromUninit
  prostErrPushWrapV2Spec fnSpecAt_errPushWrap
  subDecodeVarintV2Spec fnSpecAt_subDecodeVarint
  subSkipFieldV2Spec fnSpecAt_subSkipField
  subMessageMergeV2Spec fnSpecAt_subMessageMerge
  ptsToUninit_split_len ptsTo_u64_to_uninit add_bnd_v2 v8_after_call
)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateEpilogue (
  dsCfg dsPost ds_alloca_bounds
  ds_chk_dealloc ds_chk_errPush ds_chk_growEpoch ds_chk_errFrom
  ds_chk_skipField ds_chk_decodeVarint ds_chk_mergeEd
  ds_symAddr_0 ds_symAddr_1 ds_symAddr_2 ds_symAddr_3
  ds_symAddr_7 ds_symAddr_9 ds_symAddr_12
  forget_sub_cursor_v2 wp_ds_167
)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase (
  add_off_bnd u_split0 u_split pts_split_at pts_join0 bupd_uninit_pts
  top_linear_slack sub_len_bv ptsTo_112_q128 uninit_112_q128
  epochDirectionFlex_default_of_writes epochDirection_drop_bupd epochDirection_hdrs_to_uninit
  optEpochDirection_none_to_uninit cap_eq_zero_of_cbz cap_ne_zero_of_not_cbz
  ChainFlexOwn chainFlexOwn_to_own epochDirection_expose_cap
  subCursor_expose_len sub_cursor_eq_drop and7_eq2_iff_truncate8
  protoPrefixStep_chainEpochPB_mergeField
  mergeMessage_err_of_wt mergeMessage_err_of_dv mergeMessage_err_of_underflow
  mergeMessage_err_of_eof mergeMessage_ok_of_exit mergeMessage_err_of_dk
  mergeMessage_err_of_field mergeLoopBin_step_ok
  LinksEntryBudgetU EpLoopBudgetU ep_linear_slack_k
  linksEntryBudgetU_lin_of_wt linksEntryBudgetU_has_dv linksEntryBudgetU_lin_of_dv_err
  linksEntryBudgetU_lin_of_underflow linksEntryBudgetU_to_epLoop
  epLoopBudgetU_exit epLoopBudgetU_lin_of_eof epLoopBudgetU_has_varint
  epLoopBudgetU_lin_of_dk_err epLoopBudgetU_lin_of_skip epLoopBudgetU_lin_of_field_err
  epLoopBudgetU_ed_step epLoopBudgetU_ed_advance
)

private def chainEpochGrowOneV2Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (links : List ChainEpochPB)
    (pa sa growPhys growSlots stackNeed : Nat) : CallSpec :=
  CallSpec.fn1_void (stackNeed := stackNeed)
    (pre := fun x0 =>
      ⌜x0 = hdrPtr ∧ hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
        bufPtr ≠ 0#64 ∧ bufPtr.toNat + links.length * 112 ≤ 2 ^ 64 ∧
        growPhys ≤ pa ∧ growSlots ≤ sa⌝ ∗
      ptsToU64 hdrPtr .full (BitVec.ofNat 64 links.length) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      (if links.length = 0 then emp
       else ChainEpochPBSliceOwn block bufPtr .full links ∗ block bufPtr (links.length * 112)) ∗
      heap pa sa)
    (post := fun _ =>
      ∃ₛ newCap : Nat, ∃ₛ newPtr : BitVec 64, ∃ₛ pa' sa' : Nat,
        ⌜links.length < newCap ∧ (links.length = 0 → newCap = 4) ∧
          newCap * 112 < 2 ^ 63 ∧ newPtr ≠ 0#64 ∧ newPtr.toNat % 8 = 0 ∧
          newPtr.toNat + newCap * 112 ≤ 2 ^ 64 ∧ pa - growPhys ≤ pa' ∧ sa - growSlots ≤ sa'⌝ ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (hdrPtr + 8#64) .full newPtr ∗
        ChainEpochPBSliceOwn block newPtr .full links ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 (links.length * 112)) ((newCap - links.length) * 112) ∗
        block newPtr (newCap * 112) ∗ heap pa' sa')

private theorem fnSpecAt_chainEpochGrowOne {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {hdrPtr bufPtr : BitVec 64} {links : List ChainEpochPB}
    {pa sa growPhys growSlots stackNeed : Nat}
    (hok : AtomSep.AbiCallOk onExit entry ctx
      (chainEpochGrowOneSpecU heap block hdrPtr bufPtr links pa sa growPhys growSlots stackNeed)) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit entry
      (chainEpochGrowOneV2Spec heap block hdrPtr bufPtr links pa sa growPhys growSlots stackNeed) :=
  AtomSep.ABI.V2.fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) hok
open GeneratedLean.VDec.SpqrDecodeStateDecomp (
  spqrDecodeStateIR
  spqrDecodeState_ir_39 spqrDecodeState_ir_40 spqrDecodeState_ir_41 spqrDecodeState_ir_42
  spqrDecodeState_ir_43 spqrDecodeState_ir_68 spqrDecodeState_ir_69 spqrDecodeState_ir_70
  spqrDecodeState_ir_71 spqrDecodeState_ir_72 spqrDecodeState_ir_73 spqrDecodeState_ir_74
  spqrDecodeState_ir_75 spqrDecodeState_ir_76 spqrDecodeState_ir_77 spqrDecodeState_ir_78
  spqrDecodeState_ir_79 spqrDecodeState_ir_80 spqrDecodeState_ir_81 spqrDecodeState_ir_82
  spqrDecodeState_ir_83 spqrDecodeState_ir_84 spqrDecodeState_ir_85 spqrDecodeState_ir_88
  spqrDecodeState_ir_89 spqrDecodeState_ir_90
  spqrDecodeState_ir_128 spqrDecodeState_ir_142 spqrDecodeState_ir_143 spqrDecodeState_ir_144
  spqrDecodeState_ir_145 spqrDecodeState_ir_148 spqrDecodeState_ir_149 spqrDecodeState_ir_150
  spqrDecodeState_ir_151 spqrDecodeState_ir_152 spqrDecodeState_ir_153 spqrDecodeState_ir_154
  spqrDecodeState_ir_155 spqrDecodeState_ir_156 spqrDecodeState_ir_157 spqrDecodeState_ir_158
  spqrDecodeState_ir_159 spqrDecodeState_ir_160 spqrDecodeState_ir_161 spqrDecodeState_ir_162
  spqrDecodeState_ir_163 spqrDecodeState_ir_164 spqrDecodeState_ir_165 spqrDecodeState_ir_166
  spqrDecodeState_ir_193 spqrDecodeState_ir_194 spqrDecodeState_ir_195 spqrDecodeState_ir_196
  spqrDecodeState_ir_197 spqrDecodeState_ir_198 spqrDecodeState_ir_199 spqrDecodeState_ir_200
  spqrDecodeState_ir_201 spqrDecodeState_ir_202 spqrDecodeState_ir_203 spqrDecodeState_ir_204
  spqrDecodeState_ir_205 spqrDecodeState_ir_206 spqrDecodeState_ir_207 spqrDecodeState_ir_209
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

/-! ## 1. Pure Helpers, 112B NEON Chunks, & Shared State Abbreviations -/

private abbrev kindWord (k : Nat) : BitVec 64 := 0x8000000000000000#64 + BitVec.ofNat 64 k

private abbrev q128Pts7 (base : BitVec 64) (off : Nat) (qs : Fin 7 → BitVec 128) : SepProp :=
  ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 (qs 0)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 16)) .full (leBytes128 (qs 1)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 32)) .full (leBytes128 (qs 2)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 48)) .full (leBytes128 (qs 3)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 64)) .full (leBytes128 (qs 4)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 80)) .full (leBytes128 (qs 5)) ∗
  ptsTo (base + BitVec.ofNat 64 (off + 96)) .full (leBytes128 (qs 6))

private theorem ptsTo_112_exists_q128 (raw : List (BitVec 8)) (hlen : raw.length = 112) :
    ∃ qs : Fin 7 → BitVec 128,
      ∀ (base : BitVec 64) (off : Nat),
        q128Pts7 base off qs = ptsTo (base + BitVec.ofNat 64 off) .full raw := by
  refine ⟨fun i => word128OfBytesLE (raw.drop (i.val * 16)) 0, fun base off => ?_⟩
  rw [ptsTo_112_q128 (base + BitVec.ofNat 64 off) raw hlen]
  dsimp only [q128Pts7]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl

private theorem uninit_2c0_split4 (ab0 : BitVec 64) :
    ptsToUninit (ab0 + 0x2c0#64) 0x250 =
      (ptsToUninit (ab0 + 0x2c0#64) 0x70 ∗ ptsToUninit (ab0 + 0x330#64) 0xf8 ∗
       ptsToUninit (ab0 + 0x428#64) 0x30 ∗ ptsToUninit (ab0 + 0x458#64) 0xb8) := by
  rw [u_split ab0 0x2c0 0x70 0x1e0 0x250, u_split ab0 0x330 0xf8 0xe8 0x1e0,
      u_split ab0 0x428 0x30 0xb8 0xe8]

private theorem uninit_2c0_err48 (ab0 : BitVec 64) :
    ptsToUninit (ab0 + 0x2c0#64) 0x250 =
      (ptsToUninit (ab0 + 0x2c0#64) 8 ∗ ptsToUninit (ab0 + 0x2c8#64) 40 ∗
       ptsToUninit (ab0 + 0x2f0#64) 0x220) := by
  rw [u_split ab0 0x2c0 48 0x220 0x250, u_split ab0 0x2c0 8 40 48, sepConj_assoc]

private theorem uninit_428_err48 (ab0 : BitVec 64) :
    ptsToUninit (ab0 + 0x428#64) 0x30 =
      (ptsToUninit (ab0 + 0x428#64) 8 ∗ ptsToUninit (ab0 + 0x430#64) 40) :=
  u_split ab0 0x428 8 40 0x30

private theorem join_init_err (p : BitVec 64) (w : BitVec 64) (pay : List (BitVec 8))
    (hpl : pay.length ≤ 40) :
    (ptsTo p .full (leBytes64 w) ∗ ptsTo (p + 8#64) .full pay) =
      ptsTo p .full (leBytes64 w ++ pay) := by
  have h := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w) (bs2 := pay)
    (by rw [length_leBytes64]; pm_omega)).symm
  rwa [length_leBytes64] at h

private theorem optEpochDirection_none_prep_bupd (ptr : BitVec 64) {tail : List (BitVec 8)}
    (htail : tail.length = 48) :
    (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail) ⊢
      |==> (ptsToUninit ptr 8 ∗ ptsToUninit (ptr + 8#64) 8 ∗ ptsToUninit (ptr + 0x10#64) 16 ∗
        ptsToUninit (ptr + 0x20#64) 8 ∗ ptsToUninit (ptr + 0x28#64) 8 ∗
        ptsToUninit (ptr + 0x30#64) 4 ∗ ptsTo (ptr + 0x34#64) .full (tail.drop 44)) := by
  rw [pts_split_at (ptr + 8#64) 44 tail (by pm_omega), BitVec.add_assoc, ← sepConj_assoc]
  dsimp only [ptsToU64]; rw [pts_join0 ptr 8 _ _ (length_leBytes64 _) (by simp [htail])]
  refine Entails.trans (sepConj_mono_left _ (bupd_uninit_pts ptr _ 52 (by simp [htail])))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
  rw [u_split0 ptr 8 44 52, u_split ptr 8 8 36 44, u_split ptr 0x10 16 20 36,
      u_split ptr 0x20 8 12 20, u_split ptr 0x28 8 4 12]
  iStart as [[h0 [h1 [h2 [h3 [h4 h5]]]]] h6]; iFrame

private theorem optEd_none_open (block : BitVec 64 → Nat → SepProp) (base : BitVec 64) (off : Nat) :
    OptEpochDirectionPBOwn block (base + BitVec.ofNat 64 off) .full none ⊢
      ∃ₛ tail : List (BitVec 8),
        ⌜(base + BitVec.ofNat 64 off).toNat + 56 ≤ 2 ^ 64 ∧ tail.length = 48⌝ ∗
        ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 vecNoneNicheWord) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 8)) .full tail := by
  unfold OptEpochDirectionPBOwn ptsToU64
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact Entails.rfl

private theorem optEd_some_open (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (pb : EpochDirectionPB) :
    OptEpochDirectionPBOwn block ptr .full (some pb) ⊢ EpochDirectionPBOwn block ptr .full pb :=
  Entails.rfl

private theorem optEd_none_to_uninit_at (base : BitVec 64) (off : Nat) {tail : List (BitVec 8)}
    (htail : tail.length = 48) :
    (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 vecNoneNicheWord) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 8)) .full tail) ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 off) 0x38 := by
  have h := optEpochDirection_none_to_uninit (base + BitVec.ofNat 64 off) htail
  dsimp only [ptsToU64] at h
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h

private theorem optEd_none_prep_bupd_at (base : BitVec 64) (off : Nat) {tail : List (BitVec 8)}
    (htail : tail.length = 48) :
    (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 vecNoneNicheWord) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 8)) .full tail) ⊢
      |==> (ptsToUninit (base + BitVec.ofNat 64 off) 8 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 8)) 8 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 0x10)) 16 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 0x20)) 8 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 0x28)) 8 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 0x30)) 4 ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x34)) .full (tail.drop 44)) := by
  have h := optEpochDirection_none_prep_bupd (base + BitVec.ofNat 64 off) htail
  dsimp only [ptsToU64] at h
  simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using h

private theorem ed_hdrs_to_uninit_at (base : BitVec 64) (off : Nat) (w0 w1 w2 w3 w4 w5 : BitVec 64) :
    (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 w0) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 8)) .full (leBytes64 w1) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 16)) .full (leBytes64 w2) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0x18)) .full (leBytes64 w3) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0x20)) .full (leBytes64 w4) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 0x28)) .full (leBytes64 w5) ∗
     ptsToUninit (base + BitVec.ofNat 64 (off + 0x30)) 8) ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 off) 0x38 := by
  have h := epochDirection_hdrs_to_uninit (base + BitVec.ofNat 64 off) w0 w1 w2 w3 w4 w5
  dsimp only [ptsToU64] at h
  simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using h

private theorem chainEpoch_fold_dir (isSend : Bool) {block : BitVec 64 → Nat → SepProp} (sp : BitVec 64)
    (sendOpt recvOpt : Option EpochDirectionPB) (ed : EpochDirectionPB)
    (hb : (sp + 0x2c0#64).toNat + 0x70 ≤ 2 ^ 64) :
    (EpochDirectionPBOwn block (sp + (if isSend then 0x2c0#64 else 0x2f8#64)) .full ed ∗
     OptEpochDirectionPBOwn block (sp + (if isSend then 0x2f8#64 else 0x2c0#64)) .full
       (if isSend then recvOpt else sendOpt)) ⊢
    ChainEpochPBOwn block (sp + 0x2c0#64) .full
      (if isSend then { send := some ed, recv := recvOpt } else { send := sendOpt, recv := some ed }) := by
  unfold ChainEpochPBOwn OptEpochDirectionPBOwn
  rw [show (sp + 0x2c0#64) + 0x38#64 = sp + 0x2f8#64 by rw [BitVec.add_assoc]; rfl]
  cases isSend <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iStart as [h1 h2]; iSplit; · exact hb
    · iFrame
  · exact pure_sepConj_intro_left hb Entails.rfl

public theorem pq_reclose_chain_flex (exactCap fr : Bool) (block : BitVec 64 → Nat → SepProp)
    (ab0 : BitVec 64) (curM : PqRatchetState) (ch : ChainPB)
    (hb : (ab0 + 0x160#64).toNat + 0x160 ≤ 2 ^ 64) :
    (OptVersionNegotiationPBOwn block (ab0 + 0x160#64) .full curM.versionNegotiation ∗
     ChainFlexOwn exactCap fr block (ab0 + 0x190#64) ch ∗
     OptPqRatchetInnerPBOwn block (ab0 + 0x1e0#64) .full curM.inner) ⊢
    PqRatchetStatePBOwn block (ab0 + 0x160#64) .full { curM with chain := some ch } := by
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (chainFlexOwn_to_own exactCap fr block _ ch))) ?_
  unfold PqRatchetStatePBOwn OptChainPBOwn
  rw [show (ab0 + 0x160#64) + 0x30#64 = ab0 + 0x190#64 by rw [BitVec.add_assoc]; rfl,
      show (ab0 + 0x160#64) + 0x80#64 = ab0 + 0x1e0#64 by rw [BitVec.add_assoc]; rfl]
  exact pure_sepConj_intro_left hb Entails.rfl

/-- Shorthand for `wpBlock` on `spqrDecodeStateIR` with the canonical `dsPost`. -/
public abbrev DsWp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)
    {tailPost : List Val → SepProp} (bid : Nat) (args : List Val) : SepProp :=
  wpBlock onExit (dsCfg pl deps.calleeStackU) spqrDecodeStateIR ab
    (dsPost heap block vecHdrPtr sretPtr dq bs physAvail slotsAvail
      (deps.physNeedU bs) (deps.slotsNeedU bs) ab) bid args tailPost

/-- Shorthand for error-funnel common resources (alloca 0/1 uninit, `PqRatchetState`, `sret`, vec, heap). -/
public abbrev ChErrPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (_deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (ab : AllocaId → BitVec 64) (stErr : PqRatchetState) (pa sa : Nat) : SepProp :=
  ctx ∗ PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗
  ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 1) 8 ∗ ptsToUninit sretPtr 0x160 ∗
  SpqrByteVecOwn block vecHdrPtr dq bs ∗ heap pa sa

/-- Shorthand for live `Chain` loop resources (without the `0x2c0..0x510` scratch block). -/
public abbrev ChLivePre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (_deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (sretPtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (ab : AllocaId → BitVec 64) (VecShell : SepProp)
    (curM : PqRatchetState) (fr : Bool) (curCh : ChainPB)
    (cur : List (BitVec 8)) (pa sa : Nat) : SepProp :=
  ctx ∗ ptsToUninit (ab 0) 0x150 ∗ ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) dataPtr bs cur ∗
  ptsTo dataPtr dq bs ∗ VecShell ∗
  OptVersionNegotiationPBOwn block (ab 0 + 0x160#64) .full curM.versionNegotiation ∗
  ChainFlexOwn (mode == .canon) fr block (ab 0 + 0x190#64) curCh ∗
  OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
  ptsToUninit sretPtr 0x160 ∗ heap pa sa

section ChainEpochBlocks

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
  (vecHdrPtr sretPtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
  (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) (VecShell : SepProp)
  {tailPost : List Val → SepProp}

/-- Shorthand for the `0x2c0..0x510` scratch block holding a live `ChainEpochPB` at `0x2c0`. -/
private abbrev EpScratch (ep : ChainEpochPB) : SepProp :=
  ChainEpochPBOwn block (ab 0 + 0x2c0#64) .full ep ∗
  ptsToUninit (ab 0 + 0x330#64) 0xf8 ∗
  ptsToUninit (ab 0 + 0x428#64) 0x30 ∗
  ptsToUninit (ab 0 + 0x458#64) 0xb8

/-- Continuation back to the `ChainPB` loop head `B30` after `links` append succeeds. -/
@[expose] public def ChainB30Cont (curM : PqRatchetState) (epBaseP epBaseS : Nat) (fr : Bool)
    (curCh : ChainPB) (rest_f : List (BitVec 8)) (limit_ch : BitVec 64) : Prop :=
  ∀ (ep : ChainEpochPB) (rest_f' : List (BitVec 8)) (pa' sa' : Nat) (v8' : BitVec 128),
    ChainPB.mergeField curCh 3#32 .lengthDelimited rest_f 99 =
      .ok ({ curCh with links := curCh.links ++ [ep] }, rest_f') →
    rest_f'.length < rest_f.length → v8'.truncate 64 = 1#64 →
    (mode = .linear →
      physAvail - deps.topStepPhys * (bs.length - rest_f'.length) ≤ pa' ∧
      slotsAvail - deps.topStepSlots * (bs.length - rest_f'.length) ≤ sa') →
    (mode = .canon → epBaseP ≤ pa' ∧ epBaseS ≤ sa') →
    (ChLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr
        { curCh with links := curCh.links ++ [ep] } rest_f' pa' sa' ∗
      ptsToUninit (ab 0 + 0x2c0#64) 0x250) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      30 [.i64 limit_ch, .i64 0x8000000000000006#64, .i64 sretPtr,
          .i64 nicheMinus2Word, .i64 8#64, .i64 1#64, .v128 v8', .i64 vecNoneNicheWord]

/-- Continuation at `B71` for the inlined `ChainEpochPB::merge` inner loop. -/
private def EpB71Cont (curM : PqRatchetState) (epBaseP epBaseS : Nat) (fr : Bool)
    (curCh : ChainPB) (rest_f rest_ep0 : List (BitVec 8)) (len_ep limit_ch : BitVec 64)
    (epFuel : Nat) : Prop :=
  ∀ (curEp : ChainEpochPB) (cur_ep : List (BitVec 8)) (pa_ep sa_ep : Nat) (v8' : BitVec 128),
    cur_ep.length - (rest_ep0.length - len_ep.toNat) ≤ epFuel →
    cur_ep.length ≤ rest_ep0.length → v8'.truncate 64 = 1#64 →
    mergeLoopBin ChainEpochPB.mergeField (rest_ep0.length - (rest_ep0.length - len_ep.toNat))
        default rest_ep0 (rest_ep0.length - len_ep.toNat) 98 =
      mergeLoopBin ChainEpochPB.mergeField (cur_ep.length - (rest_ep0.length - len_ep.toNat))
        curEp cur_ep (rest_ep0.length - len_ep.toNat) 98 →
    EpLoopBudgetU deps bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS
      curCh curEp cur_ep pa_ep sa_ep →
    (ChLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr curCh cur_ep pa_ep sa_ep ∗
      EpScratch (block := block) ab curEp) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      71 [.i64 (BitVec.ofNat 64 (rest_ep0.length - len_ep.toNat)),
          .i64 0x8000000000000006#64, .i64 limit_ch, .i64 1#64, .i64 sretPtr,
          .i64 nicheMinus2Word, .v128 v8', .i64 vecNoneNicheWord]

/-! ## 2. `ChainPB` Error Funnels (`B166`, `B165`, `B164`, `B128`, `B142..B145`, `B163`, `B162`, `B193..B202`) -/

/-- `B166`: `DecodeError::from(ab 0 + 0x2c0)` -> `wp_ds_167` (`PqRatchetState.chain`). -/
private theorem wp_ds_166 (stErr : PqRatchetState) (tag : Nat) (payload : List (BitVec 8)) (pa sa : Nat)
    (hlin : mode = .linear) (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (htag : tag < 9) (hpl : payload.length ≤ 40)
    (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
    (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗
     ptsTo (ab 0 + 0x2c0#64) .full (leBytes64 (kindWord tag)) ∗
     ptsTo (ab 0 + 0x2c8#64) .full payload ∗
     ptsToUninit (ab 0 + 0x2c8#64 + BitVec.ofNat 64 payload.length) (40 - payload.length) ∗
     ptsToUninit (ab 0 + 0x2f0#64) 0x220) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost) 166 [.i64 sretPtr] := by
  have ⟨hab0, _, _, _⟩ := ds_alloca_bounds hab
  have hef_stk : 32 + deps.codec.allocStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 hlin
    have h2 := deps.codec.baseCalleeStack_bounds.2.2.2.2.1; pm_omega
  have hchk_ef := ds_chk_errFrom pl deps.calleeStackU _ hef_stk
  have hsym_ef := ds_symAddr_3 pl deps.calleeStackU
  let initBs := leBytes64 (kindWord tag) ++ payload
  dsimp only [ChErrPre]
  iStart as [[#hctx hpq hu160 ha1 hsret hvec hh] htagw hpay hrem40 hu2f0]
  have hef_spec := fnSpecAt_errFromUninit (err_from_uninit_u_ok deps.codec hlin (ab 0 + 0x2c0#64) initBs 0 pa sa)
  rw [← hsym_ef] at hef_spec
  iDestruct (hef_spec) with [#hctx] as #hef
  wp_steps
  wp_call (prostErrFromUninitV2Spec heap block (ab 0 + 0x2c0#64) initBs 0 pa sa deps.codec.allocStack)
  dsimp only [prostErrFromUninitV2Spec, CallSpec.fn1, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [htagw hpay hrem40 hh]
  · iSplit
    · refine ⟨rfl, add_bnd_v2 (p := ab 0) (off := 0x2c0) (sz := 48) (by pm_omega),
        by simp [initBs]; pm_omega, by simp [initBs], ?_, by pm_omega, by pm_omega⟩
      exact ⟨tag, by pm_omega, by
        dsimp only [initBs]
        rw [List.take_append_of_le_length (by rw [length_leBytes64]),
            List.take_of_length_le (by rw [length_leBytes64])]⟩
    · have hj := join_init_err (ab 0 + 0x2c0#64) (kindWord tag) payload hpl
      rw [show (ab 0 + 0x2c0#64) + 8#64 = ab 0 + 0x2c8#64 by rw [BitVec.add_assoc]; rfl] at hj
      have hu : (ab 0 + 0x2c0#64) + BitVec.ofNat 64 initBs.length =
          ab 0 + BitVec.ofNat 64 (712 + payload.length) := by
        simp only [initBs, List.length_append, length_leBytes64, BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2; pm_omega
      rw [← hj, hu, show 48 - initBs.length = 40 - payload.length by simp [initBs]; pm_omega]; iFrame
  · iIntros %boxPtr [hu48 herr hh1]
    iClear hef
    wp_steps; dsimp only [spqrDecodeState_ir_166]; wp_jump
    have hm250 : (ptsToUninit (ab 0 + 0x2c0#64) 48 ∗ ptsToUninit (ab 0 + 0x2f0#64) 0x220) =
        ptsToUninit (ab 0 + 0x2c0#64) 0x250 := (u_split (ab 0) 0x2c0 48 0x220 0x250).symm
    iApply (wp_ds_167 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr boxPtr 0
      (pa - prostErrStepPhys) (sa - prostErrStepSlots) hlin (by decide) hdec hab hsret_b
      (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega))
    rw [← hm250]; iFrame

/-- `B165`: store `kindWord tag` at `ab 0 + 0x2c0` -> `wp_ds_166`. -/
private theorem wp_ds_165 (stErr : PqRatchetState) (tag : Nat) (payload : List (BitVec 8)) (pa sa : Nat)
    (hlin : mode = .linear) (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (htag : tag < 9) (hpl : payload.length ≤ 40)
    (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
    (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗
     ptsToUninit (ab 0 + 0x2c0#64) 8 ∗
     ptsTo (ab 0 + 0x2c8#64) .full payload ∗
     ptsToUninit (ab 0 + 0x2c8#64 + BitVec.ofNat 64 payload.length) (40 - payload.length) ∗
     ptsToUninit (ab 0 + 0x2f0#64) 0x220) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      165 [.i64 (kindWord tag), .i64 sretPtr] := by
  iStart as [hpre hu8 hpay hrem40 hu2f0]
  wp_steps; dsimp only [spqrDecodeState_ir_165]; wp_jump
  iApply (wp_ds_166 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr tag payload pa sa
    hlin hdec hab hsret_b htag hpl hp2 hs2 hpa_rem hsa_rem)
  rw [show ab 0 + 0x2c8#64 + BitVec.ofNat 64 payload.length =
      ab 0 + BitVec.ofNat 64 (712 + payload.length) by rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
  iFrame

local macro "def_ds_ch_err_wrap" name:ident bid:num ir:ident tagNum:num isU64:num args:term : command => do
  let u64 := isU64.getNat != 0
  if !u64 then
    `(
      public theorem $name (stErr : PqRatchetState) (pa sa : Nat)
          (hlin : mode = .linear) (hdec : spqrDecodeState bs = .error .stateDecode)
          (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
          (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
          (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
          (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
          (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x250) ⊢
          DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost) $bid $args := by
        rw [uninit_2c0_err48 (ab 0)]
        iStart as [hpre [hu8 [hu40 hu2f0]]]
        wp_steps; dsimp only [$ir:ident]; wp_jump
        iApply (wp_ds_165 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr $tagNum [] pa sa
          hlin hdec hab hsret_b (by decide) (by decide) hp2 hs2 hpa_rem hsa_rem)
        simp only [AtomSep.ptsTo_nil, List.length_nil, BitVec.add_zero, Nat.sub_zero]; iFrame
    )
  else
    let payId := Lean.mkIdent `payWord
    `(
      public theorem $name (stErr : PqRatchetState) ($payId:ident : BitVec 64) (pa sa : Nat)
          (hlin : mode = .linear) (hdec : spqrDecodeState bs = .error .stateDecode)
          (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
          (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
          (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
          (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
          (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x250) ⊢
          DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost) $bid $args := by
        rw [uninit_2c0_err48 (ab 0), u_split (ab 0) 0x2c8 8 32 40]
        iStart as [hpre [hu8 [[hu8w hu32] hu2f0]]]
        wp_steps; dsimp only [$ir:ident]; wp_jump
        iApply (wp_ds_165 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr $tagNum (leBytes64 $payId)
          pa sa hlin hdec hab hsret_b (by decide) (by rw [length_leBytes64]; decide) hp2 hs2 hpa_rem hsa_rem)
        rw [length_leBytes64, show (ab 0 + 0x2c8#64) + BitVec.ofNat 64 8 = ab 0 + 0x2d0#64 by rw [BitVec.add_assoc]; rfl]; iFrame
    )

def_ds_ch_err_wrap wp_ds_164 164 spqrDecodeState_ir_164 7 0 [.i64 sretPtr]
def_ds_ch_err_wrap wp_ds_128 128 spqrDecodeState_ir_128 8 0 [.i64 0x8000000000000006#64, .i64 sretPtr]
def_ds_ch_err_wrap wp_ds_142 142 spqrDecodeState_ir_142 4 1 [.i64 0x8000000000000006#64, .i64 payWord, .i64 sretPtr]
def_ds_ch_err_wrap wp_ds_143 143 spqrDecodeState_ir_143 3 1 [.i64 payWord, .i64 sretPtr]
def_ds_ch_err_wrap wp_ds_144 144 spqrDecodeState_ir_144 5 0 [.i64 0x8000000000000006#64, .i64 sretPtr]

public theorem wp_ds_145 (stErr : PqRatchetState) (wtWord : BitVec 64) (pa sa : Nat)
    (hlin : mode = .linear) (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
    (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x250) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      145 [.i64 wtWord, .i64 0x8000000000000006#64, .i64 sretPtr] := by
  rw [uninit_2c0_err48 (ab 0), u_split (ab 0) 0x2c8 1 39 40, u_split (ab 0) 0x2c9 1 38 39]
  iStart as [hpre [hu8 [[hu1a [hu1b hu38]] hu2f0]]]
  wp_steps; dsimp only [spqrDecodeState_ir_145]; wp_jump
  have hj : (ptsTo (ab 0 + 0x2c8#64) .full [wtWord.truncate 8] ∗
      ptsTo (ab 0 + 0x2c9#64) .full [2#8]) =
      ptsTo (ab 0 + 0x2c8#64) .full [wtWord.truncate 8, 2#8] := by
    have h := pts_join0 (ab 0 + 0x2c8#64) 1 [wtWord.truncate 8] [2#8] rfl (by simp)
    simp only [List.cons_append, List.nil_append] at h
    rwa [show (ab 0 + 0x2c8#64) + BitVec.ofNat 64 1 = ab 0 + 0x2c9#64 by rw [BitVec.add_assoc]; rfl] at h
  iApply (wp_ds_166 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr 6
    [wtWord.truncate 8, 2#8] pa sa hlin hdec hab hsret_b
    (by decide) (by simp) hp2 hs2 hpa_rem hsa_rem)
  simp only [List.length_cons, List.length_nil, Nat.zero_add]
  rw [show ab 0 + 0x2c8#64 + BitVec.ofNat 64 2 = ab 0 + BitVec.ofNat 64 (713 + 1) by rw [BitVec.add_assoc]; rfl, ← hj]
  iFrame

/-- `B163`: push `("Chain", field)` onto `boxPtr` at `ab 0 + 0x2c0` -> `wp_ds_167`. -/
private theorem wp_ds_163 (stErr : PqRatchetState) (boxPtr msgPtr msgLen fieldPtr fieldLen : BitVec 64)
    (k pa sa : Nat) (hlin : mode = .linear) (hk : k ≤ 4)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
    (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗
     ptsTo (ab 0 + 0x2c0#64) .full (leBytes64 boxPtr) ∗
     ProstDecodeErrOwn block boxPtr k ∗
     ptsToUninit (ab 0 + 0x2c8#64) 0x248) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      163 [.i64 msgPtr, .i64 msgLen, .i64 fieldPtr, .i64 fieldLen, .i64 sretPtr] := by
  have hpush_stk : 176 + Nat.max deps.codec.allocStack deps.codec.reallocStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 hlin
    have h2 := deps.codec.baseCalleeStack_bounds.2.2.2.2.2.2.2; pm_omega
  have hchk_ep := ds_chk_errPush pl deps.calleeStackU _ hpush_stk
  have hsym_ep := ds_symAddr_1 pl deps.calleeStackU
  dsimp only [ChErrPre]
  iStart as [[#hctx hpq hu160 ha1 hsret hvec hh] h2c0 herr hu2c8]
  let entry : ProstStackEntry := ⟨msgPtr, msgLen, fieldPtr, fieldLen⟩
  have hep_spec := fnSpecAt_errPushWrap (err_push_wrap_u_ok deps.codec hlin (ab 0 + 0x2c0#64) boxPtr
    entry k pa sa)
  rw [← hsym_ep] at hep_spec
  iDestruct (hep_spec) with [#hctx] as #hep_c
  wp_steps
  wp_call (prostErrPushWrapV2Spec heap block (ab 0 + 0x2c0#64) boxPtr entry k pa sa
    deps.codec.allocStack deps.codec.reallocStack)
  dsimp only [prostErrPushWrapV2Spec, CallSpec.fn5_void, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64, entry]
  iSplitL [h2c0 herr hh]
  · iSplit; · exact ⟨rfl, rfl, rfl, rfl, rfl, by pm_omega, by pm_omega, by pm_omega⟩
    · dsimp only [ptsToU64]; iFrame
  · iIntros ⟨%pa1, %sa1, %hpe, h2c0', herr', hh1⟩
    iClear hep_c
    rcases hpe with ⟨hpa1, hsa1⟩
    dsimp only [ptsToU64]
    wp_steps; dsimp only [spqrDecodeState_ir_163]; wp_jump
    iMod (ptsTo_u64_to_uninit (ab 0 + 0x2c0#64) boxPtr) with [h2c0'] as hu2c0
    have hm250 : (ptsToUninit (ab 0 + 0x2c0#64) 8 ∗ ptsToUninit (ab 0 + 0x2c8#64) 0x248) =
        ptsToUninit (ab 0 + 0x2c0#64) 0x250 := (u_split (ab 0) 0x2c0 8 0x248 0x250).symm
    iApply (wp_ds_167 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr boxPtr (k + 1)
      pa1 sa1 hlin (by pm_omega) hdec hab hsret_b (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega))
    rw [← hm250]; iFrame

private theorem wp_ds_201 (stErr : PqRatchetState) (boxPtr msgPtr fieldPtr : BitVec 64)
    (k pa sa : Nat) (hlin : mode = .linear) (hk : k ≤ 4)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
    (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗
     ptsTo (ab 0 + 0x2c0#64) .full (leBytes64 boxPtr) ∗
     ProstDecodeErrOwn block boxPtr k ∗ ptsToUninit (ab 0 + 0x2c8#64) 0x248) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      201 [.i64 msgPtr, .i64 fieldPtr, .i64 sretPtr] := by
  iStart as [hpre h2c0 herr hu2c8]
  wp_steps; dsimp only [spqrDecodeState_ir_201]; wp_jump
  iApply (wp_ds_163 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr boxPtr _ _ _ _
    k pa sa hlin hk hdec hab hsret_b hp2 hs2 hpa_rem hsa_rem); iFrame

/-- Shared `Chain` field push wrapper for `B162`, `B194`, `B196`, `B199`, `B200`, `B202`. -/
public theorem wp_ds_chain_push (bid : Nat)
    (hbid : bid = 162 ∨ bid = 194 ∨ bid = 196 ∨ bid = 199 ∨ bid = 200 ∨ bid = 202)
    (stErr : PqRatchetState) (boxPtr : BitVec 64) (k pa sa : Nat)
    (hlin : mode = .linear) (hk : k ≤ 4) (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
    (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗
     ProstDecodeErrOwn block boxPtr k ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x250) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      bid [.i64 boxPtr, .i64 sretPtr] := by
  rw [u_split (ab 0) 0x2c0 8 0x248 0x250]
  iStart as [hpre herr [hu8 hu2c8]]
  rcases hbid with rfl | rfl | rfl | rfl | rfl | rfl
  · wp_steps; dsimp only [spqrDecodeState_ir_162]; wp_jump
    iApply (wp_ds_163 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr boxPtr _ _ _ _
      k pa sa hlin hk hdec hab hsret_b hp2 hs2 hpa_rem hsa_rem); iFrame
  · wp_steps; dsimp only [spqrDecodeState_ir_194]; wp_jump
    iApply (wp_ds_163 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr boxPtr _ _ _ _
      k pa sa hlin hk hdec hab hsret_b hp2 hs2 hpa_rem hsa_rem); iFrame
  · wp_steps; dsimp only [spqrDecodeState_ir_196]; wp_jump
    iApply (wp_ds_201 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr boxPtr _ _
      k pa sa hlin hk hdec hab hsret_b hp2 hs2 hpa_rem hsa_rem); iFrame
  · wp_steps; dsimp only [spqrDecodeState_ir_199]; wp_jump
    iApply (wp_ds_163 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr boxPtr _ _ _ _
      k pa sa hlin hk hdec hab hsret_b hp2 hs2 hpa_rem hsa_rem); iFrame
  · wp_steps; dsimp only [spqrDecodeState_ir_200]; wp_jump
    iApply (wp_ds_201 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr boxPtr _ _
      k pa sa hlin hk hdec hab hsret_b hp2 hs2 hpa_rem hsa_rem); iFrame
  · wp_steps; dsimp only [spqrDecodeState_ir_202]; wp_jump
    iApply (wp_ds_163 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr boxPtr _ _ _ _
      k pa sa hlin hk hdec hab hsret_b hp2 hs2 hpa_rem hsa_rem); iFrame

/-- Shared `UnexpectedWireType(expected=Varint)` handler for `B193`, `B195`, `B198`. -/
public theorem wp_ds_chain_wt0 (bid : Nat) (hbid : bid = 193 ∨ bid = 195 ∨ bid = 198)
    (stErr : PqRatchetState) (wtWord : BitVec 64) (pa sa : Nat)
    (hlin : mode = .linear) (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp3 : 3 * prostErrStepPhys ≤ pa) (hs3 : 3 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 3 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 3 * prostErrStepSlots) :
    (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x250) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      bid [.i64 wtWord, .i64 0x8000000000000006#64, .i64 sretPtr] := by
  have ⟨hab0, _, _, _⟩ := ds_alloca_bounds hab
  have hef_stk : 32 + deps.codec.allocStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 hlin
    have h2 := deps.codec.baseCalleeStack_bounds.2.2.2.2.1; pm_omega
  have hchk_ef := ds_chk_errFrom pl deps.calleeStackU _ hef_stk
  have hsym_ef := ds_symAddr_3 pl deps.calleeStackU
  let pl2 : List (BitVec 8) := [wtWord.truncate 8, 0#8]
  let initBs := leBytes64 (kindWord 6) ++ pl2
  have hlen10 : initBs.length = 10 := by simp [initBs, pl2]
  have htake6 : initBs.take 8 = leBytes64 (kindWord 6) := by
    dsimp only [initBs]
    rw [List.take_append_of_le_length (by rw [length_leBytes64]),
        List.take_of_length_le (by rw [length_leBytes64])]
  have hj1 := pts_join0 (ab 0 + 0x2c8#64) 1 [wtWord.truncate 8] [0#8] rfl (by simp)
  simp only [List.cons_append, List.nil_append] at hj1
  rw [show (ab 0 + 0x2c8#64) + BitVec.ofNat 64 1 = ab 0 + 0x2c9#64 by rw [BitVec.add_assoc]; rfl] at hj1
  have hj2 := join_init_err (ab 0 + 0x2c0#64) (kindWord 6) pl2 (by simp [pl2])
  rw [show (ab 0 + 0x2c0#64) + 8#64 = ab 0 + 0x2c8#64 by rw [BitVec.add_assoc]; rfl] at hj2
  have hu10 : (ab 0 + 0x2c0#64) + BitVec.ofNat 64 initBs.length = ab 0 + BitVec.ofNat 64 (713 + 1) := by
    rw [hlen10, BitVec.add_assoc]; rfl
  have hm250 : (ptsToUninit (ab 0 + 0x2c0#64) 48 ∗ ptsToUninit (ab 0 + 0x2f0#64) 0x220) =
      ptsToUninit (ab 0 + 0x2c0#64) 0x250 := (u_split (ab 0) 0x2c0 48 0x220 0x250).symm
  rw [uninit_2c0_err48 (ab 0), u_split (ab 0) 0x2c8 1 39 40, u_split (ab 0) 0x2c9 1 38 39]
  dsimp only [ChErrPre]
  iStart as [[#hctx hpq hu160 ha1 hsret hvec hh] [hu8 [[hu1a [hu1b hu38]] hu2f0]]]
  have hef_spec := fnSpecAt_errFromUninit (err_from_uninit_u_ok deps.codec hlin (ab 0 + 0x2c0#64) initBs 0 pa sa)
  rw [← hsym_ef] at hef_spec
  iDestruct (hef_spec) with [#hctx] as #hef
  rcases hbid with rfl | rfl | rfl
  · wp_steps
    wp_call (prostErrFromUninitV2Spec heap block (ab 0 + 0x2c0#64) initBs 0 pa sa deps.codec.allocStack)
    dsimp only [prostErrFromUninitV2Spec, CallSpec.fn1, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hu8 hu1a hu1b hu38 hh]
    · iSplit
      · exact ⟨rfl, add_bnd_v2 (p := ab 0) (off := 0x2c0) (sz := 48) (by pm_omega),
          by pm_omega, by pm_omega, ⟨6, by decide, htake6⟩, by pm_omega, by pm_omega⟩
      · rw [← hj2, ← hj1, hu10, show 48 - initBs.length = 38 by pm_omega]; iFrame
    · iIntros %boxPtr [hu48 herr hh1]; iClear hef
      wp_steps; dsimp only [spqrDecodeState_ir_193]; wp_jump
      iApply (wp_ds_chain_push deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 194
        (Or.inr (Or.inl rfl)) stErr boxPtr 0 (pa - prostErrStepPhys) (sa - prostErrStepSlots)
        hlin (by decide) hdec hab hsret_b (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega))
      dsimp only [ChErrPre]; rw [← hm250]; iFrame
  · wp_steps
    wp_call (prostErrFromUninitV2Spec heap block (ab 0 + 0x2c0#64) initBs 0 pa sa deps.codec.allocStack)
    dsimp only [prostErrFromUninitV2Spec, CallSpec.fn1, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hu8 hu1a hu1b hu38 hh]
    · iSplit
      · exact ⟨rfl, add_bnd_v2 (p := ab 0) (off := 0x2c0) (sz := 48) (by pm_omega),
          by pm_omega, by pm_omega, ⟨6, by decide, htake6⟩, by pm_omega, by pm_omega⟩
      · rw [← hj2, ← hj1, hu10, show 48 - initBs.length = 38 by pm_omega]; iFrame
    · iIntros %boxPtr [hu48 herr hh1]; iClear hef
      wp_steps; dsimp only [spqrDecodeState_ir_195]; wp_jump
      iApply (wp_ds_chain_push deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 196
        (Or.inr (Or.inr (Or.inl rfl))) stErr boxPtr 0 (pa - prostErrStepPhys) (sa - prostErrStepSlots)
        hlin (by decide) hdec hab hsret_b (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega))
      dsimp only [ChErrPre]; rw [← hm250]; iFrame
  · wp_steps
    wp_call (prostErrFromUninitV2Spec heap block (ab 0 + 0x2c0#64) initBs 0 pa sa deps.codec.allocStack)
    dsimp only [prostErrFromUninitV2Spec, CallSpec.fn1, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hu8 hu1a hu1b hu38 hh]
    · iSplit
      · exact ⟨rfl, add_bnd_v2 (p := ab 0) (off := 0x2c0) (sz := 48) (by pm_omega),
          by pm_omega, by pm_omega, ⟨6, by decide, htake6⟩, by pm_omega, by pm_omega⟩
      · rw [← hj2, ← hj1, hu10, show 48 - initBs.length = 38 by pm_omega]; iFrame
    · iIntros %boxPtr [hu48 herr hh1]; iClear hef
      wp_steps; dsimp only [spqrDecodeState_ir_198]; wp_jump
      iApply (wp_ds_chain_push deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 199
        (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) stErr boxPtr 0 (pa - prostErrStepPhys) (sa - prostErrStepSlots)
        hlin (by decide) hdec hab hsret_b (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega))
      dsimp only [ChErrPre]; rw [← hm250]; iFrame

/-! ## 3. `ChainEpochPB` Drop & Error Funnels (`B157`, `B153`, `B152`, `B151`, `B205`, `B197`) -/

set_option hygiene false in
local macro "ds_free_ed_buf" buf:ident cap:ident hnz:ident hbu:ident hbl:ident ir:ident : tactic =>
  `(tactic| (
    have hde_spec := fnSpecAt_freeBlockNoRefund (deps.codec.dealloc_ok hlin $buf $cap pa sa)
    rw [← hsym_de] at hde_spec
    iDestruct (hde_spec) with [#hctx] as #hde
    wp_steps
    wp_call (freeBlockNoRefundV2Spec heap block $buf $cap pa sa deps.codec.freeStack)
    dsimp only [freeBlockNoRefundV2Spec, CallSpec.fn3_void, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [$hbu $hbl hh]
    · iSplit; · exact ⟨rfl, $hnz⟩
      · iFrame
    iIntros hh_done; iClear hde
    wp_steps; dsimp only [$ir:ident]; wp_jump))

/-- `B157`: drop `recv` (`OptEpochDirectionPBOwn` at `ab 0 + 0x2f8`) -> `B162`. -/
private theorem wp_ds_157 (stErr : PqRatchetState) (recvOpt : Option EpochDirectionPB)
    (boxPtr : BitVec 64) (k pa sa : Nat) (hlin : mode = .linear) (hk : k ≤ 4)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
    (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗
     ProstDecodeErrOwn block boxPtr k ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x38 ∗
     OptEpochDirectionPBOwn block (ab 0 + 0x2f8#64) .full recvOpt ∗
     ptsToUninit (ab 0 + 0x330#64) 0xf8 ∗ ptsToUninit (ab 0 + 0x428#64) 0x30 ∗
     ptsToUninit (ab 0 + 0x458#64) 0xb8) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      157 [.i64 boxPtr, .i64 boxPtr, .i64 sretPtr] := by
  have hde_stk : deps.codec.freeStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 hlin
    have h2 := deps.codec.baseCalleeStack_bounds.2.2.2.1; pm_omega
  have hchk_de := ds_chk_dealloc pl deps.calleeStackU _ hde_stk
  have hsym_de := ds_symAddr_0 pl deps.calleeStackU
  have hm70 : (ptsToUninit (ab 0 + 0x2c0#64) 0x38 ∗ ptsToUninit (ab 0 + 0x2f8#64) 0x38) =
      ptsToUninit (ab 0 + 0x2c0#64) 0x70 := (u_split (ab 0) 0x2c0 0x38 0x38 0x70).symm
  cases recvOpt with
  | none =>
    iStart as [hpre herr hu2c0 hrecv hu330 hu428 hu458]
    dsimp only [OptEpochDirectionPBOwn, ptsToU64]
    iDestruct hrecv as ⟨%tail, %htp, h0, h8⟩
    rcases htp with ⟨_, htail⟩
    wp_steps; wp_branch heq
    · iMod (optEd_none_to_uninit_at (ab 0) 0x2f8 htail) with [h0 h8] as hu2f8
      iApply (wp_ds_chain_push deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 162 (Or.inl rfl)
        stErr boxPtr k pa sa hlin hk hdec hab hsret_b hp2 hs2 hpa_rem hsa_rem)
      rw [uninit_2c0_split4 (ab 0), ← hm70]; iFrame
    · exfalso; revert heq; decide
  | some rpb =>
    dsimp only [ChErrPre]
    iStart as [[#hctx hpq hu160 ha1 hsret hvec hh] herr hu2c0 hrecv hu330 hu428 hu458]
    dsimp only [OptEpochDirectionPBOwn]
    iMod (epochDirection_drop_bupd block (ab 0 + 0x2f8#64) rpb) with [hrecv] as
      ⟨%cap1, %buf1, %cap2, %buf2, %hcap_p, h0, h8, h10, hb1, h18, h20, h28, hb2, hu30⟩
    rcases hcap_p with ⟨hc1, hnz1, hc2, hnz2⟩
    dsimp only [ptsToU64]
    rw [show (ab 0 + 0x2f8#64) + 8#64 = ab 0 + 0x300#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 0x2f8#64) + 16#64 = ab 0 + 0x308#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 0x2f8#64) + 0x18#64 = ab 0 + 0x310#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 0x2f8#64) + 0x20#64 = ab 0 + 0x318#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 0x2f8#64) + 0x28#64 = ab 0 + 0x320#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 0x2f8#64) + 0x30#64 = ab 0 + 0x328#64 by rw [BitVec.add_assoc]; rfl]
    wp_steps; wp_branch heq
    · exfalso; exact cap_add_one_ne_zero hc1 (by simpa using heq)
    · have cont_160 :
          (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗
           ProstDecodeErrOwn block boxPtr k ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x38 ∗
           ptsTo (ab 0 + 0x2f8#64) .full (leBytes64 (BitVec.ofNat 64 cap1)) ∗
           ptsTo (ab 0 + 0x300#64) .full (leBytes64 buf1) ∗
           ptsTo (ab 0 + 0x308#64) .full (leBytes64 (BitVec.ofNat 64 rpb.next.length)) ∗
           ptsTo (ab 0 + 0x310#64) .full (leBytes64 (BitVec.ofNat 64 cap2)) ∗
           ptsTo (ab 0 + 0x318#64) .full (leBytes64 buf2) ∗
           ptsTo (ab 0 + 0x320#64) .full (leBytes64 (BitVec.ofNat 64 rpb.prev.length)) ∗
           (if cap2 = 0 then emp else ptsToUninit buf2 cap2 ∗ block buf2 cap2) ∗
           ptsToUninit (ab 0 + 0x328#64) 8 ∗
           ptsToUninit (ab 0 + 0x330#64) 0xf8 ∗ ptsToUninit (ab 0 + 0x428#64) 0x30 ∗
           ptsToUninit (ab 0 + 0x458#64) 0xb8) ⊢
          DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
            160 [.i64 boxPtr, .i64 boxPtr, .i64 sretPtr] := by
        dsimp only [ChErrPre]
        iStart as [[#hctx hpq hu160 ha1 hsret hvec hh] herr hu2c0 h0 h8 h10 h18 h20 h28 hb2 hu30 hu330 hu428 hu458]
        wp_steps; wp_branch hcbz2
        · have hc20 := cap_eq_zero_of_cbz hc2 hcbz2
          simp only [hc20, ↓reduceIte]
          iDestruct hb2 as h_emp
          iMod (ed_hdrs_to_uninit_at (ab 0) 0x2f8 (BitVec.ofNat 64 cap1) buf1
            (BitVec.ofNat 64 rpb.next.length) 0#64 buf2 (BitVec.ofNat 64 rpb.prev.length))
            with [h0 h8 h10 h18 h20 h28 hu30] as hu2f8
          iApply (wp_ds_chain_push deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 162 (Or.inl rfl)
            stErr boxPtr k pa sa hlin hk hdec hab hsret_b hp2 hs2 hpa_rem hsa_rem)
          dsimp only [ChErrPre]; rw [uninit_2c0_split4 (ab 0), ← hm70]; iFrame
        · have hc2nz := cap_ne_zero_of_not_cbz hcbz2
          simp only [hc2nz, ↓reduceIte]
          iDestruct hb2 as [hbu2 hbl2]
          ds_free_ed_buf buf2 cap2 hnz2 hbu2 hbl2 spqrDecodeState_ir_161
          iMod (ed_hdrs_to_uninit_at (ab 0) 0x2f8 (BitVec.ofNat 64 cap1) buf1
            (BitVec.ofNat 64 rpb.next.length) (BitVec.ofNat 64 cap2) buf2 (BitVec.ofNat 64 rpb.prev.length))
            with [h0 h8 h10 h18 h20 h28 hu30] as hu2f8
          iApply (wp_ds_chain_push deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 162 (Or.inl rfl)
            stErr boxPtr k pa sa hlin hk hdec hab hsret_b hp2 hs2 hpa_rem hsa_rem)
          dsimp only [ChErrPre]; rw [uninit_2c0_split4 (ab 0), ← hm70]; iFrame
      wp_block; dsimp only [spqrDecodeState_ir_158]; wp_branch hcbz1
      · have hc10 := cap_eq_zero_of_cbz hc1 hcbz1
        simp only [hc10, ↓reduceIte] at cont_160 ⊢; iDestruct hb1 as h_emp
        iApply (cont_160); dsimp only [ChErrPre]; iFrame
      · have hc1nz := cap_ne_zero_of_not_cbz hcbz1
        simp only [hc1nz, ↓reduceIte]; iDestruct hb1 as [hbu1 hbl1]
        ds_free_ed_buf buf1 cap1 hnz1 hbu1 hbl1 spqrDecodeState_ir_159
        iApply (cont_160); dsimp only [ChErrPre]; iFrame

/-- `B153`: drop `send` (`EpochDirectionPBOwn` at `ab 0 + 0x2c0`) -> `wp_ds_157`. -/
private theorem wp_ds_153 (stErr : PqRatchetState) (spb : EpochDirectionPB)
    (recvOpt : Option EpochDirectionPB) (cap1 cap2 : Nat) (buf1 buf2 boxPtr : BitVec 64)
    (k pa sa : Nat) (hlin : mode = .linear) (hk : k ≤ 4)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hc1 : cap1 < 2 ^ 63) (hnz1 : buf1 ≠ 0#64) (hc2 : cap2 < 2 ^ 63) (hnz2 : buf2 ≠ 0#64)
    (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
    (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗
     ProstDecodeErrOwn block boxPtr k ∗
     ptsTo (ab 0 + 0x2c0#64) .full (leBytes64 (BitVec.ofNat 64 cap1)) ∗
     ptsTo (ab 0 + 0x2c8#64) .full (leBytes64 buf1) ∗
     ptsTo (ab 0 + 0x2d0#64) .full (leBytes64 (BitVec.ofNat 64 spb.next.length)) ∗
     (if cap1 = 0 then emp else ptsToUninit buf1 cap1 ∗ block buf1 cap1) ∗
     ptsTo (ab 0 + 0x2d8#64) .full (leBytes64 (BitVec.ofNat 64 cap2)) ∗
     ptsTo (ab 0 + 0x2e0#64) .full (leBytes64 buf2) ∗
     ptsTo (ab 0 + 0x2e8#64) .full (leBytes64 (BitVec.ofNat 64 spb.prev.length)) ∗
     (if cap2 = 0 then emp else ptsToUninit buf2 cap2 ∗ block buf2 cap2) ∗
     ptsToUninit (ab 0 + 0x2f0#64) 8 ∗
     OptEpochDirectionPBOwn block (ab 0 + 0x2f8#64) .full recvOpt ∗
     ptsToUninit (ab 0 + 0x330#64) 0xf8 ∗ ptsToUninit (ab 0 + 0x428#64) 0x30 ∗
     ptsToUninit (ab 0 + 0x458#64) 0xb8) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      153 [.i64 (BitVec.ofNat 64 cap1), .i64 boxPtr, .i64 boxPtr, .i64 sretPtr] := by
  have hde_stk : deps.codec.freeStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 hlin
    have h2 := deps.codec.baseCalleeStack_bounds.2.2.2.1; pm_omega
  have hchk_de := ds_chk_dealloc pl deps.calleeStackU _ hde_stk
  have hsym_de := ds_symAddr_0 pl deps.calleeStackU
  have cont_155 :
      (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗
       ProstDecodeErrOwn block boxPtr k ∗
       ptsTo (ab 0 + 0x2c0#64) .full (leBytes64 (BitVec.ofNat 64 cap1)) ∗
       ptsTo (ab 0 + 0x2c8#64) .full (leBytes64 buf1) ∗
       ptsTo (ab 0 + 0x2d0#64) .full (leBytes64 (BitVec.ofNat 64 spb.next.length)) ∗
       ptsTo (ab 0 + 0x2d8#64) .full (leBytes64 (BitVec.ofNat 64 cap2)) ∗
       ptsTo (ab 0 + 0x2e0#64) .full (leBytes64 buf2) ∗
       ptsTo (ab 0 + 0x2e8#64) .full (leBytes64 (BitVec.ofNat 64 spb.prev.length)) ∗
       (if cap2 = 0 then emp else ptsToUninit buf2 cap2 ∗ block buf2 cap2) ∗
       ptsToUninit (ab 0 + 0x2f0#64) 8 ∗
       OptEpochDirectionPBOwn block (ab 0 + 0x2f8#64) .full recvOpt ∗
       ptsToUninit (ab 0 + 0x330#64) 0xf8 ∗ ptsToUninit (ab 0 + 0x428#64) 0x30 ∗
       ptsToUninit (ab 0 + 0x458#64) 0xb8) ⊢
      DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
        155 [.i64 boxPtr, .i64 boxPtr, .i64 sretPtr] := by
    dsimp only [ChErrPre]
    iStart as [[#hctx hpq hu160 ha1 hsret hvec hh] herr h0 h8 h10 h18 h20 h28 hb2 hu30 hrecv hu330 hu428 hu458]
    wp_steps; wp_branch hcbz2
    · have hc20 := cap_eq_zero_of_cbz hc2 hcbz2
      simp only [hc20, ↓reduceIte]; iDestruct hb2 as h_emp
      iMod (ed_hdrs_to_uninit_at (ab 0) 0x2c0 (BitVec.ofNat 64 cap1) buf1
        (BitVec.ofNat 64 spb.next.length) 0#64 buf2 (BitVec.ofNat 64 spb.prev.length))
        with [h0 h8 h10 h18 h20 h28 hu30] as hu2c0
      iApply (wp_ds_157 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr recvOpt boxPtr
        k pa sa hlin hk hdec hab hsret_b hp2 hs2 hpa_rem hsa_rem)
      dsimp only [ChErrPre]; iFrame
    · have hc2nz := cap_ne_zero_of_not_cbz hcbz2
      simp only [hc2nz, ↓reduceIte]; iDestruct hb2 as [hbu2 hbl2]
      ds_free_ed_buf buf2 cap2 hnz2 hbu2 hbl2 spqrDecodeState_ir_156
      iMod (ed_hdrs_to_uninit_at (ab 0) 0x2c0 (BitVec.ofNat 64 cap1) buf1
        (BitVec.ofNat 64 spb.next.length) (BitVec.ofNat 64 cap2) buf2 (BitVec.ofNat 64 spb.prev.length))
        with [h0 h8 h10 h18 h20 h28 hu30] as hu2c0
      iApply (wp_ds_157 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr recvOpt boxPtr
        k pa sa hlin hk hdec hab hsret_b hp2 hs2 hpa_rem hsa_rem)
      dsimp only [ChErrPre]; iFrame
  dsimp only [ChErrPre]
  iStart as [[#hctx hpq hu160 ha1 hsret hvec hh] herr h0 h8 h10 hb1 h18 h20 h28 hb2 hu30 hrecv hu330 hu428 hu458]
  wp_block; dsimp only [spqrDecodeState_ir_153]; wp_branch hcbz1
  · have hc10 := cap_eq_zero_of_cbz hc1 hcbz1
    simp only [hc10, ↓reduceIte] at cont_155 ⊢; iDestruct hb1 as h_emp
    iApply (cont_155); dsimp only [ChErrPre]; iFrame
  · have hc1nz := cap_ne_zero_of_not_cbz hcbz1
    simp only [hc1nz, ↓reduceIte]; iDestruct hb1 as [hbu1 hbl1]
    ds_free_ed_buf buf1 cap1 hnz1 hbu1 hbl1 spqrDecodeState_ir_154
    iApply (cont_155); dsimp only [ChErrPre]; iFrame

private theorem ep_bud_sub2 {avail need C n k E e1 v pa pa' : Nat}
    (he : e1 ≤ E) (hv : v ≤ E)
    (hs : avail - need + C * n + k * C + 6 * E ≤ pa) (hpa' : pa - v ≤ pa') :
    2 * e1 ≤ pa' ∧ avail - need ≤ pa' - 2 * e1 := by omega

private theorem ep_bud_ed3 {avail need C n E e1 pa pa' : Nat}
    (he : e1 ≤ E)
    (hs : avail - need + C * n + 3 * C + 6 * E ≤ pa)
    (hpa' : pa - (C * n + (1 + 1) * E) ≤ pa') :
    3 * e1 ≤ pa' ∧ avail - need ≤ pa' - 3 * e1 := by omega

private theorem ep_bud_3 {avail need C n k E e1 pa : Nat}
    (he : e1 ≤ E)
    (hs : avail - need + C * n + k * C + 6 * E ≤ pa) :
    3 * e1 ≤ pa ∧ avail - need ≤ pa - 3 * e1 := by omega

private theorem ep_bud_top_err {avail need S n E e1 v pa : Nat}
    (he : e1 ≤ E) (hv : v ≤ E)
    (hs : avail - need + S * n + 6 * E ≤ pa) :
    3 * e1 ≤ pa ∧ v + 2 * e1 ≤ pa ∧ avail - need ≤ pa - 3 * e1 ∧ avail - need ≤ pa - v - 2 * e1 := by omega

private theorem ep_bud_dv2 {avail need e1 v pa pa' : Nat}
    (hv : v + 2 * e1 ≤ pa) (hrem : avail - need ≤ pa - v - 2 * e1) (hpa' : pa - v ≤ pa') :
    2 * e1 ≤ pa' ∧ avail - need ≤ pa' - 2 * e1 := by omega

private theorem ab0_bnd {p : BitVec 64} (hp : p.toNat + 1296 ≤ 2 ^ 64) {off sz : Nat}
    (hle : Nat.ble (off + sz) 1296 = true := by rfl) :
    (p + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 :=
  add_bnd_v2 (p := p) (off := off) (sz := sz) (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_ble_eq_true hle) _) hp)

/-- `B152`: drop `ChainEpochPBOwn` at `ab 0 + 0x2c0` -> `wp_ds_157` / `wp_ds_153`. -/
private theorem wp_ds_152 (stErr : PqRatchetState) (epErr : ChainEpochPB)
    (boxPtr : BitVec 64) (k pa sa : Nat) (hlin : mode = .linear) (hk : k ≤ 4)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
    (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗
     ProstDecodeErrOwn block boxPtr k ∗ EpScratch (block := block) ab epErr) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      152 [.i64 boxPtr, .i64 sretPtr] := by
  dsimp only [EpScratch]
  iStart as [hpre herr [hep hu330 hu428 hu458]]
  dsimp only [ChainEpochPBOwn]
  iDestruct hep as [%hbp hsend hrecv]
  rw [show (ab 0 + 0x2c0#64) + 0x38#64 = ab 0 + 0x2f8#64 by rw [BitVec.add_assoc]; rfl]
  rcases epErr with ⟨sendOpt, recvOpt⟩
  cases sendOpt with
  | none =>
    iDestruct (optEd_none_open block (ab 0) 0x2c0) with [hsend] as ⟨%tail, %htp, h0, h8⟩
    rcases htp with ⟨_, htail⟩
    wp_steps; wp_branch heq
    · iMod (optEd_none_to_uninit_at (ab 0) 0x2c0 htail) with [h0 h8] as hu2c0
      iApply (wp_ds_157 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr recvOpt boxPtr
        k pa sa hlin hk hdec hab hsret_b hp2 hs2 hpa_rem hsa_rem); iFrame
    · exfalso; revert heq; decide
  | some spb =>
    iDestruct (optEd_some_open block (ab 0 + 0x2c0#64) spb) with [hsend] as hsend_ed
    iMod (epochDirection_drop_bupd block (ab 0 + 0x2c0#64) spb) with [hsend_ed] as
      ⟨%cap1, %buf1, %cap2, %buf2, %hcap_p, h0, h8, h10, hb1, h18, h20, h28, hb2, hu30⟩
    rcases hcap_p with ⟨hc1, hnz1, hc2, hnz2⟩
    dsimp only [ptsToU64]
    rw [show (ab 0 + 0x2c0#64) + 8#64 = ab 0 + 0x2c8#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 0x2c0#64) + 16#64 = ab 0 + 0x2d0#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 0x2c0#64) + 0x18#64 = ab 0 + 0x2d8#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 0x2c0#64) + 0x20#64 = ab 0 + 0x2e0#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 0x2c0#64) + 0x28#64 = ab 0 + 0x2e8#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 0x2c0#64) + 0x30#64 = ab 0 + 0x2f0#64 by rw [BitVec.add_assoc]; rfl]
    wp_steps; wp_branch heq
    · exfalso; exact cap_add_one_ne_zero hc1 (by simpa using heq)
    · iApply (wp_ds_153 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr spb recvOpt
        cap1 cap2 buf1 buf2 boxPtr k pa sa hlin hk hdec hab hsret_b hc1 hnz1 hc2 hnz2
        hp2 hs2 hpa_rem hsa_rem); iFrame

/-- `B151`: store tag at `ab 0 + 0x428`, call `errFrom` -> `wp_ds_152`. -/
private theorem wp_ds_151 (stErr : PqRatchetState) (epErr : ChainEpochPB)
    (tag : Nat) (payload : List (BitVec 8)) (pa sa : Nat)
    (hlin : mode = .linear) (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (htag : tag < 9) (hpl : payload.length ≤ 40)
    (hp3 : 3 * prostErrStepPhys ≤ pa) (hs3 : 3 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 3 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 3 * prostErrStepSlots) :
    (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗
     ChainEpochPBOwn block (ab 0 + 0x2c0#64) .full epErr ∗
     ptsToUninit (ab 0 + 0x330#64) 0xf8 ∗ ptsToUninit (ab 0 + 0x428#64) 8 ∗
     ptsTo (ab 0 + 0x430#64) .full payload ∗
     ptsToUninit (ab 0 + 0x430#64 + BitVec.ofNat 64 payload.length) (40 - payload.length) ∗
     ptsToUninit (ab 0 + 0x458#64) 0xb8) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      151 [.i64 (kindWord tag), .i64 sretPtr] := by
  have ⟨hab0, _, _, _⟩ := ds_alloca_bounds hab
  have hef_stk : 32 + deps.codec.allocStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 hlin
    have h2 := deps.codec.baseCalleeStack_bounds.2.2.2.2.1; pm_omega
  have hchk_ef := ds_chk_errFrom pl deps.calleeStackU _ hef_stk
  have hsym_ef := ds_symAddr_3 pl deps.calleeStackU
  let initBs := leBytes64 (kindWord tag) ++ payload
  dsimp only [ChErrPre]
  iStart as [[#hctx hpq hu160 ha1 hsret hvec hh] hep hu330 hu8 hpay hrem40 hu458]
  have hef_spec := fnSpecAt_errFromUninit (err_from_uninit_u_ok deps.codec hlin (ab 0 + 0x428#64) initBs 0 pa sa)
  rw [← hsym_ef] at hef_spec
  iDestruct (hef_spec) with [#hctx] as #hef
  wp_steps
  wp_call (prostErrFromUninitV2Spec heap block (ab 0 + 0x428#64) initBs 0 pa sa deps.codec.allocStack)
  dsimp only [prostErrFromUninitV2Spec, CallSpec.fn1, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hu8 hpay hrem40 hh]
  · iSplit
    · refine ⟨rfl, add_bnd_v2 (p := ab 0) (off := 0x428) (sz := 48) (by pm_omega),
        by simp [initBs]; pm_omega, by simp [initBs], ?_, by pm_omega, by pm_omega⟩
      exact ⟨tag, by pm_omega, by
        dsimp only [initBs]
        rw [List.take_append_of_le_length (by rw [length_leBytes64]),
            List.take_of_length_le (by rw [length_leBytes64])]⟩
    · have hj := join_init_err (ab 0 + 0x428#64) (kindWord tag) payload hpl
      rw [show (ab 0 + 0x428#64) + 8#64 = ab 0 + 0x430#64 by rw [BitVec.add_assoc]; rfl] at hj
      have hu : (ab 0 + 0x428#64) + BitVec.ofNat 64 initBs.length =
          ab 0 + BitVec.ofNat 64 (1072 + payload.length) := by
        simp only [initBs, List.length_append, length_leBytes64, BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2; pm_omega
      rw [← hj, hu, show 48 - initBs.length = 40 - payload.length by simp [initBs]; pm_omega]; iFrame
  · iIntros %boxPtr [hu48 herr hh1]; iClear hef
    wp_steps; dsimp only [spqrDecodeState_ir_151]; wp_jump
    iApply (wp_ds_152 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr epErr boxPtr 0
      (pa - prostErrStepPhys) (sa - prostErrStepSlots) hlin (by decide) hdec hab hsret_b
      (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega))
    dsimp only [ChErrPre, EpScratch]; iFrame

/-- `B205`: push `"ChainEpoch".field` at `ab 0 + 0x428`, then drop `ChainEpochPB`. -/
private theorem wp_ds_205 (stErr : PqRatchetState) (epErr : ChainEpochPB)
    (boxPtr msgPtr fieldPtr : BitVec 64) (k pa sa : Nat)
    (hlin : mode = .linear) (hk : k ≤ 3) (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp3 : 3 * prostErrStepPhys ≤ pa) (hs3 : 3 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 3 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 3 * prostErrStepSlots) :
    (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗
     ChainEpochPBOwn block (ab 0 + 0x2c0#64) .full epErr ∗
     ptsToUninit (ab 0 + 0x330#64) 0xf8 ∗
     ptsTo (ab 0 + 0x428#64) .full (leBytes64 boxPtr) ∗
     ProstDecodeErrOwn block boxPtr k ∗
     ptsToUninit (ab 0 + 0x430#64) 40 ∗ ptsToUninit (ab 0 + 0x458#64) 0xb8) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      205 [.i64 msgPtr, .i64 fieldPtr, .i64 sretPtr] := by
  have hpush_stk : 176 + Nat.max deps.codec.allocStack deps.codec.reallocStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 hlin
    have h2 := deps.codec.baseCalleeStack_bounds.2.2.2.2.2.2.2; pm_omega
  have hchk_ep := ds_chk_errPush pl deps.calleeStackU _ hpush_stk
  have hsym_ep := ds_symAddr_1 pl deps.calleeStackU
  dsimp only [ChErrPre]
  iStart as [[#hctx hpq hu160 ha1 hsret hvec hh] hep hu330 h428 herr hu40 hu458]
  let entry : ProstStackEntry := ⟨msgPtr, 5#64, fieldPtr, 4#64⟩
  have hep_spec := fnSpecAt_errPushWrap (err_push_wrap_u_ok deps.codec hlin (ab 0 + 0x428#64) boxPtr
    entry k pa sa)
  rw [← hsym_ep] at hep_spec
  iDestruct (hep_spec) with [#hctx] as #hep_c
  wp_steps
  wp_call (prostErrPushWrapV2Spec heap block (ab 0 + 0x428#64) boxPtr entry k pa sa
    deps.codec.allocStack deps.codec.reallocStack)
  dsimp only [prostErrPushWrapV2Spec, CallSpec.fn5_void, CallSpec.a64, CallSpec.listGetD,
    AtomSep.ABI.V2.AbiVal.as64, entry]
  iSplitL [h428 herr hh]
  · iSplit; · exact ⟨rfl, rfl, rfl, rfl, rfl, by pm_omega, by pm_omega, by pm_omega⟩
    · dsimp only [ptsToU64]; iFrame
  · iIntros ⟨%pa1, %sa1, %hpe, h428', herr', hh1⟩
    iClear hep_c
    rcases hpe with ⟨hpa1, hsa1⟩
    dsimp only [ChainEpochPBOwn, ptsToU64]
    iDestruct hep as [%hbp hsend hrecv]
    rw [show (ab 0 + 0x2c0#64) + 0x38#64 = ab 0 + 0x2f8#64 by rw [BitVec.add_assoc]; rfl]
    rcases epErr with ⟨sendOpt, recvOpt⟩
    cases sendOpt with
    | none =>
      iDestruct (optEd_none_open block (ab 0) 0x2c0) with [hsend] as ⟨%tail, %htp, h0, h8⟩
      rcases htp with ⟨_, htail⟩
      wp_steps; wp_branch hne
      · exfalso; revert hne; decide
      · wp_block; dsimp only [spqrDecodeState_ir_206]; wp_jump
        iMod (ptsTo_u64_to_uninit (ab 0 + 0x428#64) boxPtr) with [h428'] as hu428_8
        iMod (optEd_none_to_uninit_at (ab 0) 0x2c0 htail) with [h0 h8] as hu2c0
        have hm48 : (ptsToUninit (ab 0 + 0x428#64) 8 ∗ ptsToUninit (ab 0 + 0x430#64) 40) =
            ptsToUninit (ab 0 + 0x428#64) 0x30 := (uninit_428_err48 (ab 0)).symm
        iApply (wp_ds_157 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr recvOpt boxPtr
          (k + 1) pa1 sa1 hlin (by pm_omega) hdec hab hsret_b (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega))
        dsimp only [ChErrPre]; rw [← hm48]; iFrame
    | some spb =>
      iDestruct (optEd_some_open block (ab 0 + 0x2c0#64) spb) with [hsend] as hsend_ed
      iMod (epochDirection_drop_bupd block (ab 0 + 0x2c0#64) spb) with [hsend_ed] as
        ⟨%cap1, %buf1, %cap2, %buf2, %hcap_p, h0, h8, h10, hb1, h18, h20, h28, hb2, hu30⟩
      rcases hcap_p with ⟨hc1, hnz1, hc2, hnz2⟩
      dsimp only [ptsToU64]
      rw [show (ab 0 + 0x2c0#64) + 8#64 = ab 0 + 0x2c8#64 by rw [BitVec.add_assoc]; rfl,
          show (ab 0 + 0x2c0#64) + 16#64 = ab 0 + 0x2d0#64 by rw [BitVec.add_assoc]; rfl,
          show (ab 0 + 0x2c0#64) + 0x18#64 = ab 0 + 0x2d8#64 by rw [BitVec.add_assoc]; rfl,
          show (ab 0 + 0x2c0#64) + 0x20#64 = ab 0 + 0x2e0#64 by rw [BitVec.add_assoc]; rfl,
          show (ab 0 + 0x2c0#64) + 0x28#64 = ab 0 + 0x2e8#64 by rw [BitVec.add_assoc]; rfl,
          show (ab 0 + 0x2c0#64) + 0x30#64 = ab 0 + 0x2f0#64 by rw [BitVec.add_assoc]; rfl]
      wp_steps; wp_branch hne
      · iMod (ptsTo_u64_to_uninit (ab 0 + 0x428#64) boxPtr) with [h428'] as hu428_8
        have hm48 : (ptsToUninit (ab 0 + 0x428#64) 8 ∗ ptsToUninit (ab 0 + 0x430#64) 40) =
            ptsToUninit (ab 0 + 0x428#64) 0x30 := (uninit_428_err48 (ab 0)).symm
        iApply (wp_ds_153 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr spb recvOpt
          cap1 cap2 buf1 buf2 boxPtr (k + 1) pa1 sa1 hlin (by pm_omega) hdec hab hsret_b
          hc1 hnz1 hc2 hnz2 (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega))
        dsimp only [ChErrPre]; rw [← hm48]; iFrame
      · exfalso; exact cap_add_one_ne_zero hc1 (by simpa using hne)

/-- `B197`: unexpected wire type for `links` (`tag = 6`, `[wt_tr8, 2]`) -> `errFrom` -> `B162`. -/
private theorem wp_ds_197 (stErr : PqRatchetState) (wtWord : BitVec 64) (pa sa : Nat)
    (hlin : mode = .linear) (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp3 : 3 * prostErrStepPhys ≤ pa) (hs3 : 3 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 3 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 3 * prostErrStepSlots) :
    (ChErrPre deps vecHdrPtr sretPtr dq bs ab stErr pa sa ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x250) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      197 [.i64 wtWord, .i64 0x8000000000000006#64, .i64 sretPtr] := by
  have ⟨hab0, _, _, _⟩ := ds_alloca_bounds hab
  have hef_stk : 32 + deps.codec.allocStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 hlin
    have h2 := deps.codec.baseCalleeStack_bounds.2.2.2.2.1; pm_omega
  have hchk_ef := ds_chk_errFrom pl deps.calleeStackU _ hef_stk
  have hsym_ef := ds_symAddr_3 pl deps.calleeStackU
  let pl2 : List (BitVec 8) := [wtWord.truncate 8, 2#8]
  let initBs := leBytes64 (kindWord 6) ++ pl2
  have hlen10 : initBs.length = 10 := by simp [initBs, pl2]
  have htake6 : initBs.take 8 = leBytes64 (kindWord 6) := by
    dsimp only [initBs]
    rw [List.take_append_of_le_length (by rw [length_leBytes64]),
        List.take_of_length_le (by rw [length_leBytes64])]
  rw [uninit_2c0_split4 (ab 0), uninit_428_err48 (ab 0),
      u_split (ab 0) 0x430 1 39 40, u_split (ab 0) 0x431 1 38 39]
  dsimp only [ChErrPre]
  iStart as [[#hctx hpq hu160 ha1 hsret hvec hh] [hu70 [hu330 [[hu8 [hu1a [hu1b hu38]]] hu458]]]]
  have hef_spec := fnSpecAt_errFromUninit (err_from_uninit_u_ok deps.codec hlin (ab 0 + 0x428#64) initBs 0 pa sa)
  rw [← hsym_ef] at hef_spec
  iDestruct (hef_spec) with [#hctx] as #hef
  wp_steps
  wp_call (prostErrFromUninitV2Spec heap block (ab 0 + 0x428#64) initBs 0 pa sa deps.codec.allocStack)
  dsimp only [prostErrFromUninitV2Spec, CallSpec.fn1, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hu8 hu1a hu1b hu38 hh]
  · iSplit
    · exact ⟨rfl, add_bnd_v2 (p := ab 0) (off := 0x428) (sz := 48) (by pm_omega),
        by pm_omega, by pm_omega, ⟨6, by decide, htake6⟩, by pm_omega, by pm_omega⟩
    · have hj1 := pts_join0 (ab 0 + 0x430#64) 1 [wtWord.truncate 8] [2#8] rfl (by simp)
      simp only [List.cons_append, List.nil_append] at hj1
      rw [show (ab 0 + 0x430#64) + BitVec.ofNat 64 1 = ab 0 + 0x431#64 by rw [BitVec.add_assoc]; rfl] at hj1
      have hj2 := join_init_err (ab 0 + 0x428#64) (kindWord 6) pl2 (by simp [pl2])
      rw [show (ab 0 + 0x428#64) + 8#64 = ab 0 + 0x430#64 by rw [BitVec.add_assoc]; rfl] at hj2
      have hu : (ab 0 + 0x428#64) + BitVec.ofNat 64 initBs.length = ab 0 + BitVec.ofNat 64 (1073 + 1) := by
        rw [hlen10, BitVec.add_assoc]; rfl
      rw [← hj2, ← hj1, hu, show 48 - initBs.length = 38 by pm_omega]; iFrame
  · iIntros %boxPtr [hu48 herr hh1]; iClear hef
    wp_steps; dsimp only [spqrDecodeState_ir_197]; wp_jump
    iApply (wp_ds_chain_push deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 162 (Or.inl rfl)
      stErr boxPtr 0 (pa - prostErrStepPhys) (sa - prostErrStepSlots) hlin (by decide) hdec
      hab hsret_b (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega))
    dsimp only [ChErrPre]; rw [uninit_2c0_split4 (ab 0)]; iFrame

/-! ## 4. `ChainEpochPB` Push: 112B NEON Append (`B43`), `grow_one` (`B90`), & Cap Check (`B42`) -/

/-- `B43`: copy 112-byte `ChainEpochPB` from `ab 0 + 0x2c0` into `bufPtr + links.length * 112` -> `B30`. -/
private theorem wp_ds_43 (curM : PqRatchetState) (epBaseP epBaseS : Nat) (fr : Bool)
    (curCh : ChainPB) (ep : ChainEpochPB) (rest_f rest_f' : List (BitVec 8))
    (limit_ch : BitVec 64) (cap' : Nat) (bufPtr' : BitVec 64) (pa' sa' : Nat) (v8' : BitVec 128)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab) (hv8' : v8'.truncate 64 = 1#64)
    (hmf : ChainPB.mergeField curCh 3#32 .lengthDelimited rest_f 99 =
      .ok ({ curCh with links := curCh.links ++ [ep] }, rest_f'))
    (hlt_rf : rest_f'.length < rest_f.length)
    (hcap_lt : curCh.links.length < cap') (hcap63 : cap' * 112 < 2 ^ 63)
    (hbnz : bufPtr' ≠ 0#64) (hbal : bufPtr'.toNat % 8 = 0)
    (hbbnd : bufPtr'.toNat + cap' * 112 ≤ 2 ^ 64)
    (hexact' : (mode == .canon) = true → cap' = 4)
    (hlin_bud : mode = .linear →
      physAvail - deps.topStepPhys * (bs.length - rest_f'.length) ≤ pa' ∧
      slotsAvail - deps.topStepSlots * (bs.length - rest_f'.length) ≤ sa')
    (hcan_bud : mode = .canon → epBaseP ≤ pa' ∧ epBaseS ≤ sa')
    (hok30 : ChainB30Cont deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
      (tailPost := tailPost) curM epBaseP epBaseS fr curCh rest_f limit_ch) :
    (ctx ∗ ptsToUninit (ab 0) 0x150 ∗ ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) dataPtr bs rest_f' ∗
     ptsTo dataPtr dq bs ∗ VecShell ∗
     OptVersionNegotiationPBOwn block (ab 0 + 0x160#64) .full curM.versionNegotiation ∗
     ptsToU64 (ab 0 + 0x190#64) .full (BitVec.ofNat 64 cap') ∗
     ptsToU64 (ab 0 + 0x198#64) .full bufPtr' ∗
     ptsToU64 (ab 0 + 0x1a0#64) .full (BitVec.ofNat 64 curCh.links.length) ∗
     ChainEpochPBSliceOwn block bufPtr' .full curCh.links ∗
     ptsToUninit (bufPtr' + BitVec.ofNat 64 (curCh.links.length * 112))
       ((cap' - curCh.links.length) * 112) ∗
     block bufPtr' (cap' * 112) ∗
     MaybeZeroCapByteVecOwn fr block (ab 0 + 0x1a8#64) curCh.nextRoot ∗
     ptsToU64 (ab 0 + 0x1c0#64) .full curCh.currentEpoch ∗
     ptsToU64 (ab 0 + 0x1c8#64) .full curCh.sendEpoch ∗
     OptChainParamsPBOwn (ab 0 + 0x1d0#64) .full curCh.params ∗
     ptsToU32 (ab 0 + 0x1dc#64) .full curCh.direction ∗
     OptPqRatchetInnerPBOwn block (ab 0 + 0x1e0#64) .full curM.inner ∗
     EpScratch (block := block) ab ep ∗ ptsToUninit sretPtr 0x160 ∗ heap pa' sa') ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      43 [.i64 (BitVec.ofNat 64 curCh.links.length), .i64 limit_ch,
          .i64 0x8000000000000006#64, .i64 sretPtr, .i64 nicheMinus2Word,
          .i64 1#64, .v128 v8', .i64 vecNoneNicheWord] := by
  have ⟨hab0, _, _, _⟩ := ds_alloca_bounds hab
  dsimp only [EpScratch]
  iStart as [#hctx hu150 hcur hdata hvs hvn hcap hbuf hlen hslice hrem hblk hnr hce hse hcp hdir
    hin [hep hu330 hu428 hu458] hsret hh]
  iDestruct (relocatable_chainEpochPBOwn block ep (ab 0 + 0x2c0#64)
    (add_bnd_v2 (p := ab 0) (off := 0x2c0) (sz := 112) (by pm_omega))) with [hep] as
    ⟨%epBytes, %H_ep, %hrel, hsrc, hH⟩
  rcases hrel with ⟨hep_len, hmk_ep⟩
  obtain ⟨qs, hqs_eq⟩ := ptsTo_112_exists_q128 epBytes hep_len
  let dst : BitVec 64 := bufPtr' + BitVec.ofNat 64 curCh.links.length * BitVec.zeroExtend 64 0x70#32
  have hmadd : dst = bufPtr' + BitVec.ofNat 64 (curCh.links.length * 112) := by
    dsimp only [dst]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat,
      show (BitVec.zeroExtend 64 0x70#32).toNat = 112 from rfl]; pm_omega
  have hdst_bnd : dst.toNat + 112 ≤ 2 ^ 64 := by
    rw [hmadd]
    have : curCh.links.length * 112 + 112 ≤ cap' * 112 := by
      calc curCh.links.length * 112 + 112 = (curCh.links.length + 1) * 112 := by pm_omega
        _ ≤ cap' * 112 := Nat.mul_le_mul_right 112 hcap_lt
    exact add_off_bnd hbbnd this
  have hrem_split : ptsToUninit (bufPtr' + BitVec.ofNat 64 (curCh.links.length * 112))
      ((cap' - curCh.links.length) * 112) =
      (ptsToUninit dst 112 ∗ ptsToUninit (dst + BitVec.ofNat 64 112)
        ((cap' - (curCh.links.length + 1)) * 112)) := by
    rw [← hmadd]
    have hmul : (cap' - curCh.links.length) * 112 = 112 + (cap' - (curCh.links.length + 1)) * 112 := by
      have : cap' - curCh.links.length = 1 + (cap' - (curCh.links.length + 1)) := by pm_omega
      rw [this, Nat.add_mul, Nat.one_mul]
    rw [hmul]; exact ptsToUninit_split_len dst 112 _ (by pm_omega)
  rw [← hqs_eq (ab 0) 0x2c0, hrem_split, uninit_112_q128 dst]
  dsimp only [q128Pts7, ptsToU64]
  iDestruct hsrc as [hq0 [hq1 [hq2 [hq3 [hq4 [hq5 hq6]]]]]]
  iDestruct hrem as [[hd0 [hd1 [hd2 [hd3 [hd4 [hd5 hd6]]]]]] hremTail]
  wp_steps
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  dsimp only [spqrDecodeState_ir_43]
  wp_jump
  iDestruct (Entails.of_eq (hqs_eq (ab 0) 0x2c0)) with [hq0 hq1 hq2 hq3 hq4 hq5 hq6] as hsrc_raw
  iMod (bupd_uninit_pts (ab 0 + 0x2c0#64) epBytes 112 hep_len) with [hsrc_raw] as hu70
  have hdst_eq : (ptsTo dst .full (leBytes128 (qs 0)) ∗
      ptsTo (dst + 0x10#64) .full (leBytes128 (qs 1)) ∗
      ptsTo (dst + 0x20#64) .full (leBytes128 (qs 2)) ∗
      ptsTo (dst + 0x30#64) .full (leBytes128 (qs 3)) ∗
      ptsTo (dst + 0x40#64) .full (leBytes128 (qs 4)) ∗
      ptsTo (dst + 0x50#64) .full (leBytes128 (qs 5)) ∗
      ptsTo (dst + 0x60#64) .full (leBytes128 (qs 6))) = ptsTo dst .full epBytes := by
    simpa only [q128Pts7, BitVec.add_zero, Nat.zero_add] using hqs_eq dst 0
  iDestruct (Entails.of_eq hdst_eq) with [hd0 hd1 hd2 hd3 hd4 hd5 hd6] as hdst_raw
  iDestruct (hmk_ep dst hdst_bnd) with [hdst_raw hH] as hep_dst
  rw [hmadd]
  iDestruct (chainEpochPBSliceOwn_append_singleton block .full curCh.links ep bufPtr')
    with [hslice hep_dst] as hslice'
  have hlen_inc : BitVec.ofNat 64 curCh.links.length + 1#64 =
      BitVec.ofNat 64 (curCh.links ++ [ep]).length := by
    rw [List.length_append, List.length_singleton]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; pm_omega
  have hdst_next : (bufPtr' + BitVec.ofNat 64 (curCh.links.length * 112)) + BitVec.ofNat 64 112 =
      bufPtr' + BitVec.ofNat 64 ((curCh.links ++ [ep]).length * 112) := by
    rw [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul, BitVec.add_assoc]
    congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; pm_omega
  iApply (hok30 ep rest_f' pa' sa' v8' hmf hlt_rf hv8' hlin_bud hcan_bud)
  dsimp only [ChLivePre]; rw [uninit_2c0_split4 (ab 0)]; iFrame
  dsimp only [ChainFlexOwn]
  iExists cap', bufPtr'
  have hcap_nz : cap' ≠ 0 := by pm_omega
  have hlen_app : (curCh.links ++ [ep]).length = curCh.links.length + 1 := by simp
  simp only [hcap_nz, ↓reduceIte, hlen_app]
  iSplit
  · exact ⟨add_bnd_v2 (p := ab 0) (off := 0x190) (sz := 0x50) (by pm_omega),
      by pm_omega, hcap63, hbnz, hbal, hbbnd, fun hc => by simp [hexact' hc]⟩
  · rw [← hlen_app, ← hlen_inc, ← hdst_next,
        show (ab 0 + 0x190#64) + 8#64 = ab 0 + 0x198#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 0x190#64) + 0x10#64 = ab 0 + 0x1a0#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 0x190#64) + 0x18#64 = ab 0 + 0x1a8#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 0x190#64) + 0x30#64 = ab 0 + 0x1c0#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 0x190#64) + 0x38#64 = ab 0 + 0x1c8#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 0x190#64) + 0x40#64 = ab 0 + 0x1d0#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 0x190#64) + 0x4c#64 = ab 0 + 0x1dc#64 by rw [BitVec.add_assoc]; rfl]
    simp only [hlen_app]; iFrame

/-- `B42` + `B90`: check `links.len == links.cap`, grow if full, then `wp_ds_43`. -/
private theorem wp_ds_42 (curM : PqRatchetState) (epBaseP epBaseS : Nat) (fr : Bool)
    (curCh : ChainPB) (ep : ChainEpochPB) (rest_f rest_f' : List (BitVec 8))
    (limit_ch : BitVec 64) (pa_ep sa_ep : Nat) (v8' : BitVec 128)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab) (hv8' : v8'.truncate 64 = 1#64)
    (hmf : ChainPB.mergeField curCh 3#32 .lengthDelimited rest_f 99 =
      .ok ({ curCh with links := curCh.links ++ [ep] }, rest_f'))
    (hlt_rf : rest_f'.length < rest_f.length) (hmax_cap : curCh.links.length ≤ deps.maxEpochCap)
    (hlin_bud : mode = .linear →
      deps.growEpochPhys ≤ pa_ep ∧ deps.growEpochSlots ≤ sa_ep ∧
      physAvail - deps.topStepPhys * (bs.length - rest_f'.length) ≤ pa_ep - deps.growEpochPhys ∧
      slotsAvail - deps.topStepSlots * (bs.length - rest_f'.length) ≤ sa_ep - deps.growEpochSlots)
    (hcan_bud : mode = .canon →
      curCh.links.length < 4 ∧
      epBaseP + (if curCh.links.length = 0 then poolAllocPhys 448 else 0) ≤ pa_ep ∧
      epBaseS + (if curCh.links.length = 0 then poolAllocSlots6400 448 else 0) ≤ sa_ep)
    (hok30 : ChainB30Cont deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
      (tailPost := tailPost) curM epBaseP epBaseS fr curCh rest_f limit_ch) :
    (ChLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr curCh rest_f' pa_ep sa_ep ∗
      EpScratch (block := block) ab ep) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      42 [.i64 limit_ch, .i64 0x8000000000000006#64, .i64 sretPtr,
          .i64 nicheMinus2Word, .i64 1#64, .v128 v8', .i64 vecNoneNicheWord] := by
  have ⟨hab0, _, _, _⟩ := ds_alloca_bounds hab
  have hstk := deps.calleeStackU_bounds
  have hchk_gr := ds_chk_growEpoch pl deps.calleeStackU deps.growEpochStack hstk.2.2.2.2.1
  have hsym_gr := ds_symAddr_2 pl deps.calleeStackU
  dsimp only [ChLivePre]
  iStart as [[#hctx hu150 hcur hdata hvs hvn hch hin hsret hh] hsc]
  dsimp only [ChainFlexOwn]
  iDestruct hch as ⟨%cap, %bufPtr, %hchp, hcap, hbuf, hlen, hbody, hnr, hce, hse, hcp, hdir⟩
  rcases hchp with ⟨hb190, hle_cap, hcap63, hbnz, hbal, hbbnd, hexact⟩
  rw [show (ab 0 + 0x190#64) + 8#64 = ab 0 + 0x198#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 0x190#64) + 0x10#64 = ab 0 + 0x1a0#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 0x190#64) + 0x18#64 = ab 0 + 0x1a8#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 0x190#64) + 0x30#64 = ab 0 + 0x1c0#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 0x190#64) + 0x38#64 = ab 0 + 0x1c8#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 0x190#64) + 0x40#64 = ab 0 + 0x1d0#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 0x190#64) + 0x4c#64 = ab 0 + 0x1dc#64 by rw [BitVec.add_assoc]; rfl]
  dsimp only [ptsToU64]
  wp_steps; wp_branch heq
  · have hcap_eq : curCh.links.length = cap :=
      (ofNat_eq_iff (by pm_omega) (by pm_omega)).mp (by simpa using heq)
    subst hcap_eq
    have hcan_nil : mode = .canon → curCh.links = [] := by
      intro hm; subst hm
      have hcap0 := hexact rfl; have hlt4 := (hcan_bud rfl).1
      exact List.eq_nil_of_length_eq_zero (by split_ifs at hcap0 <;> pm_omega)
    have ⟨hgp, hgs⟩ : growEpochCostP mode deps.growEpochPhys ≤ pa_ep ∧
        growEpochCostS mode deps.growEpochSlots ≤ sa_ep := by
      cases mode with
      | linear => exact ⟨(hlin_bud rfl).1, (hlin_bud rfl).2.1⟩
      | canon =>
        have hlen0 : curCh.links.length = 0 := by rw [hcan_nil rfl]; rfl
        have ⟨_, hp, hs⟩ := hcan_bud rfl; simp only [hlen0, ↓reduceIte] at hp hs
        dsimp only [growEpochCostP, growEpochCostS]; exact ⟨by pm_omega, by pm_omega⟩
    simp only [↓reduceIte, Nat.sub_self, Nat.zero_mul, ptsToUninit_zero, emp_sepConj]
    have hgr_spec := fnSpecAt_chainEpochGrowOne (deps.grow_epoch_ok (ab 0 + 0x190#64) bufPtr
      curCh.links pa_ep sa_ep hmax_cap hcan_nil)
    rw [← hsym_gr] at hgr_spec
    iDestruct (hgr_spec) with [#hctx] as #hgr
    wp_steps
    wp_call (chainEpochGrowOneV2Spec heap block (ab 0 + 0x190#64) bufPtr curCh.links pa_ep sa_ep
      (growEpochCostP mode deps.growEpochPhys) (growEpochCostS mode deps.growEpochSlots)
      deps.growEpochStack)
    dsimp only [chainEpochGrowOneV2Spec, CallSpec.fn1_void, CallSpec.a64, CallSpec.listGetD,
      AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hcap hbuf hbody hh]
    · iSplit
      · exact ⟨rfl, add_bnd_v2 (p := ab 0) (off := 0x190) (sz := 24) (by pm_omega), hbnz, hbbnd, hgp, hgs⟩
      · dsimp only [ptsToU64]
        rw [show (ab 0 + 0x190#64) + 8#64 = ab 0 + 0x198#64 by rw [BitVec.add_assoc]; rfl]; iFrame
    · iIntros ⟨%newCap, %newPtr, %pa', %sa', %hgp', hcap', hbuf', hslice', hrem', hblk', hh'⟩
      iClear hgr
      rcases hgp' with ⟨hlt_new, hnew_eq4, hnew63, hnz_new, hal_new, hbnd_new, hpa_sub, hsa_sub⟩
      wp_steps; dsimp only [spqrDecodeState_ir_90]; wp_jump
      have hexact' : (mode == .canon) = true → newCap = 4 := by
        cases mode with
        | linear => intro h; cases h
        | canon => intro _; exact hnew_eq4 (by rw [hcan_nil rfl]; rfl)
      have hlin' : mode = .linear →
          physAvail - deps.topStepPhys * (bs.length - rest_f'.length) ≤ pa' ∧
          slotsAvail - deps.topStepSlots * (bs.length - rest_f'.length) ≤ sa' := by
        intro hm; subst hm; have ⟨_, _, hp, hs⟩ := hlin_bud rfl
        dsimp only [growEpochCostP, growEpochCostS] at hpa_sub hsa_sub; exact ⟨by pm_omega, by pm_omega⟩
      have hcan' : mode = .canon → epBaseP ≤ pa' ∧ epBaseS ≤ sa' := by
        intro hm; subst hm; have hlen0 : curCh.links.length = 0 := by rw [hcan_nil rfl]; rfl
        have ⟨_, hp, hs⟩ := hcan_bud rfl; simp only [hlen0, ↓reduceIte] at hp hs
        dsimp only [growEpochCostP, growEpochCostS] at hpa_sub hsa_sub; exact ⟨by pm_omega, by pm_omega⟩
      iApply (wp_ds_43 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
        curM epBaseP epBaseS fr curCh ep rest_f rest_f' limit_ch newCap newPtr pa' sa' _
        hab (v8_after_call hv8') hmf hlt_rf hlt_new hnew63 hnz_new hal_new hbnd_new
        hexact' hlin' hcan' hok30)
      dsimp only [ptsToU64]; iFrame
  · have hcap_ne : curCh.links.length ≠ cap := by rintro rfl; simp at heq
    have hcap_lt : curCh.links.length < cap := by pm_omega
    have hcap_nz : cap ≠ 0 := by pm_omega
    simp only [hcap_nz, ↓reduceIte]
    iDestruct hbody as [hslice [hrem hblk]]
    have hexact' : (mode == .canon) = true → cap = 4 := by
      cases mode with
      | linear => intro h; cases h
      | canon =>
        intro hc; have hcap0 := hexact hc
        split_ifs at hcap0 with h0
        · exact absurd hcap0 hcap_nz
        · exact hcap0
    have hlin' : mode = .linear →
        physAvail - deps.topStepPhys * (bs.length - rest_f'.length) ≤ pa_ep ∧
        slotsAvail - deps.topStepSlots * (bs.length - rest_f'.length) ≤ sa_ep := by
      intro hm; subst hm; have ⟨_, _, hp, hs⟩ := hlin_bud rfl; exact ⟨by pm_omega, by pm_omega⟩
    have hcan' : mode = .canon → epBaseP ≤ pa_ep ∧ epBaseS ≤ sa_ep := by
      intro hm; subst hm; have hcap0 := hexact rfl
      have hlen_nz : curCh.links.length ≠ 0 := by intro h0; simp [h0] at hcap0; exact hcap_nz hcap0
      have ⟨_, hp, hs⟩ := hcan_bud rfl; simp only [hlen_nz, ↓reduceIte] at hp hs; exact ⟨by pm_omega, by pm_omega⟩
    iApply (wp_ds_43 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
      curM epBaseP epBaseS fr curCh ep rest_f rest_f' limit_ch cap bufPtr pa_ep sa_ep v8'
      hab hv8' hmf hlt_rf hcap_lt hcap63 hbnz hbal hbbnd hexact' hlin' hcan' hok30)
    dsimp only [ptsToU64]; iFrame

/-! ## 5. Inlined `ChainEpochPB::merge` Field Handlers & Loop (`B70..B89`, `B39..B41`, `B68..B69`) -/

section EpInner

variable (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
  (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab)
  (hbs_max : bs.length ≤ deps.codec.maxWireLen) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
  (curM : PqRatchetState) (epBaseP epBaseS : Nat) (fr : Bool) (curCh : ChainPB)
  (rest_f rest_ep0 : List (BitVec 8)) (len_ep limit_ch : BitVec 64) (epFuel : Nat)
  (ih : EpB71Cont deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
    (tailPost := tailPost) curM epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep limit_ch epFuel)
  (herr_to_dec : ∀ e, mergeMessage ChainEpochPB.mergeField .lengthDelimited default rest_f 99 = .error e →
    spqrDecodeState bs = .error .stateDecode)
  (hrf_lt_bs : rest_f.length < bs.length) (hr0_lt : rest_ep0.length < rest_f.length)
  (hdv0 : decodeVarint rest_f = .ok (len_ep, rest_ep0)) (hlen_le : len_ep.toNat ≤ rest_ep0.length)

include hreclose_vec hab hbs_max hsret_b curM epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep
  limit_ch epFuel ih herr_to_dec hrf_lt_bs hr0_lt hdv0 hlen_le

/-- `B70`: unknown `ChainEpoch` field -> `skipField(..., 98)` -> `B71` / `B152`. -/
private theorem wp_ds_70
    (curEp : ChainEpochPB) (cur_ep rest_e : List (BitVec 8)) (tag : BitVec 32)
    (wt_e : WireType) (keyVal : BitVec 64) (pa_ep sa_ep : Nat) (v8' : BitVec 128)
    (hfuel : rest_e.length - (rest_ep0.length - len_ep.toNat) ≤ epFuel)
    (hcur_le : cur_ep.length ≤ rest_ep0.length) (hgt : rest_ep0.length - len_ep.toNat < cur_ep.length)
    (hlt_dv : rest_e.length < cur_ep.length) (hv8' : v8'.truncate 64 = 1#64)
    (hwt_tr8 : wt_e.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur_ep = .ok ((tag, wt_e), rest_e)) (ht1 : tag ≠ 1#32) (ht2 : tag ≠ 2#32)
    (hloop_eq : mergeLoopBin ChainEpochPB.mergeField (rest_ep0.length - (rest_ep0.length - len_ep.toNat))
        default rest_ep0 (rest_ep0.length - len_ep.toNat) 98 =
      mergeLoopBin ChainEpochPB.mergeField (cur_ep.length - (rest_ep0.length - len_ep.toNat))
        curEp cur_ep (rest_ep0.length - len_ep.toNat) 98)
    (hbud : EpLoopBudgetU deps bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS
      curCh curEp cur_ep pa_ep sa_ep) :
    (ChLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr curCh rest_e pa_ep sa_ep ∗
      EpScratch (block := block) ab curEp) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      70 [.i64 (keyVal &&& 7#64), .i64 (BitVec.zeroExtend 64 tag),
          .i64 (BitVec.ofNat 64 (rest_ep0.length - len_ep.toNat)),
          .i64 0x8000000000000006#64, .i64 limit_ch, .i64 1#64, .i64 sretPtr,
          .i64 nicheMinus2Word, .v128 v8', .i64 vecNoneNicheWord] := by
  have ⟨hab0, _, _, _⟩ := ds_alloca_bounds hab
  have hlin : mode = .linear := epLoopBudgetU_lin_of_skip hgt hdk ht1 ht2 hbud
  subst hlin
  have hsk_stk : deps.codec.skipStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 rfl
    have h2 := deps.codec.baseCalleeStack_bounds.2.1; pm_omega
  have hchk_sk := ds_chk_skipField pl deps.calleeStackU _ hsk_stk
  have hsym_sk := ds_symAddr_7 pl deps.calleeStackU
  have hre_max : rest_e.length ≤ deps.codec.maxWireLen := by pm_omega
  rcases hbud with ⟨hphys_in, hslots_in, hpa_ep, hsa_ep⟩
  have hslack_p := ep_linear_slack_k (C := deps.codec.stepPhys) (G := deps.growEpochPhys)
    (E := deps.codec.errPhys) (remLen := rest_e.length) (k := 2) hrf_lt_bs hr0_lt hcur_le (by pm_omega)
    hphys_in hpa_ep
  have hslack_s := ep_linear_slack_k (C := deps.codec.stepSlots) (G := deps.growEpochSlots)
    (E := deps.codec.errSlots) (remLen := rest_e.length) (k := 2) hrf_lt_bs hr0_lt hcur_le (by pm_omega)
    hslots_in hsa_ep
  have hsp_b := deps.codec.stepPhys_bounds; have hss_b := deps.codec.stepSlots_bounds
  have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
  dsimp only [ChLivePre]
  iStart as [[#hctx hu150 hcur hdata hvs hvn hch hin hsret hh] hsc]
  have hsk_spec := fnSpecAt_atom_add_zero (fnSpecAt_subSkipField
    (sub_skip_field_u_ok deps.codec rfl wt_e tag 98 (ab 1) (ab 0 + 0x150#64) dataPtr dq bs rest_e
      pa_ep sa_ep hre_max))
  rw [← hsym_sk] at hsk_spec
  iDestruct (hsk_spec) with [#hctx] as #hsk
  wp_steps
  wp_call (subSkipFieldV2Spec heap block wt_e tag 98 (ab 1) (ab 0 + 0x150#64) dataPtr dq bs rest_e
    pa_ep sa_ep deps.codec.skipPhys deps.codec.skipSlots deps.codec.skipStack)
  dsimp only [subSkipFieldV2Spec, CallSpec.fn4, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hcur hdata hh]
  · iSplit; · exact ⟨hwt_tr8.symm, by bv_omega, rfl, by decide, by decide, by pm_omega, by pm_omega⟩
    · iFrame
  · iIntros %retSk hpostSk; iClear hsk
    rcases hsk_r : skipField wt_e tag rest_e 98 with e_sk | rest_e'
    · dsimp only
      iDestruct hpostSk as ⟨%pa', %sa', %hpe, h1_p, hu150_16, hdata', herr, hh'⟩
      rcases hpe with ⟨hpa', hsa'⟩
      iDestruct (err_ptr_ne_zero (block := block) (errPtr := retSk) (k := 0)) with [herr] as [%hne0 herr]
      have hmf : ChainEpochPB.mergeField curEp tag wt_e rest_e 98 = .error e_sk := by
        simp [ChainEpochPB.mergeField, beq_false_of_ne ht1, beq_false_of_ne ht2, hsk_r, Bind.bind, Except.bind]
      obtain ⟨em, hem⟩ := mergeMessage_err_of_field protoPrefixStep_chainEpochPB_mergeField
        hdv0 hlen_le hgt hdk hmf hloop_eq
      wp_steps; wp_branch hnz
      · iMod (ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)) with [h1_p] as ha1
        have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) =
            ptsToUninit (ab 0) 0x160 := (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
        iDestruct (hreclose_vec) with [hdata' hvs] as hvec
        iDestruct (pq_reclose_chain_flex false fr block (ab 0) curM curCh
          (ab0_bnd hab0)) with [hvn hch hin] as hpq
        have ⟨hp2, hpa_rem⟩ := ep_bud_sub2 hep_b.1 hep_b.2.2 hslack_p hpa'
        have ⟨hs2, hsa_rem⟩ := ep_bud_sub2 hes_b.1 hes_b.2.2 hslack_s hsa'
        iApply (wp_ds_152 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
          { curM with chain := some curCh } curEp retSk 0 pa' sa' rfl (by decide)
          (herr_to_dec em hem) hab hsret_b hp2 hs2 hpa_rem hsa_rem)
        dsimp only [ChErrPre, EpScratch]; rw [← hu160_m]; iFrame
      · exfalso; exact hne0 (by simpa using hnz)
    · dsimp only
      iDestruct hpostSk as ⟨%hret0, hcur', hdata', hh'⟩
      have ⟨hle_sk, _⟩ := skipField_suffix hsk_r
      have hmf : ChainEpochPB.mergeField curEp tag wt_e rest_e 98 = .ok (curEp, rest_e') := by
        simp [ChainEpochPB.mergeField, beq_false_of_ne ht1, beq_false_of_ne ht2, hsk_r, Bind.bind, Except.bind]
      have hloop' := mergeLoopBin_step_ok protoPrefixStep_chainEpochPB_mergeField hgt hdk hmf hloop_eq
      have hbud' : EpLoopBudgetU deps bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS
          curCh curEp rest_e' pa_ep sa_ep := by
        have hm1 := Nat.mul_le_mul_left deps.codec.stepPhys (show rest_ep0.length - cur_ep.length ≤ rest_ep0.length - rest_e'.length by pm_omega)
        have hm2 := Nat.mul_le_mul_left deps.codec.stepSlots (show rest_ep0.length - cur_ep.length ≤ rest_ep0.length - rest_e'.length by pm_omega)
        exact ⟨hphys_in, hslots_in, by pm_omega, by pm_omega⟩
      wp_steps; wp_branch hnz
      · exfalso; simp [hret0] at hnz
      · iApply (ih curEp rest_e' pa_ep sa_ep _ (by pm_omega) (by pm_omega) (v8_after_call hv8') hloop' hbud')
        dsimp only [ChLivePre]; iFrame

/-- Unified V2 generator for `B80` (`recv`) & `B84` (`send`) `EpochDirection::merge` calls. -/
local macro "def_ds_ed_merge" name:ident isSendNum:num : command => do
  let isSend := isSendNum.getNat != 0
  let tagVal ← if isSend then `(term| 1#32) else `(term| 2#32)
  let bidLit := Lean.Syntax.mkNumLit (if isSend then "84" else "80")
  let isSendTerm ← if isSend then `(term| true) else `(term| false)
  let fldOff ← if isSend then `(term| 0x2c0#64) else `(term| 0x2f8#64)
  let othOff ← if isSend then `(term| 0x2f8#64) else `(term| 0x2c0#64)
  let irErr ← if isSend then `(ident| spqrDecodeState_ir_203) else `(ident| spqrDecodeState_ir_204)
  let depsId := Lean.mkIdent `deps
  `(
    private theorem $name
        (sendOpt recvOpt : Option EpochDirectionPB) (ed0 : EpochDirectionPB)
        (cur_ep rest_e : List (BitVec 8)) (wt_e : WireType) (keyVal : BitVec 64)
        (pa_ep sa_ep : Nat) (v8' : BitVec 128)
        (hed0 : ed0 = (if $isSendTerm then sendOpt else recvOpt).getD default)
        (hfuel : rest_e.length - (rest_ep0.length - len_ep.toNat) ≤ epFuel)
        (hcur_le : cur_ep.length ≤ rest_ep0.length) (hgt : rest_ep0.length - len_ep.toNat < cur_ep.length)
        (hlt_dv : rest_e.length < cur_ep.length) (hv8' : v8'.truncate 64 = 1#64)
        (hwt_tr8 : wt_e.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
        (hdk : decodeKey cur_ep = .ok (($tagVal, wt_e), rest_e))
        (hloop_eq : mergeLoopBin ChainEpochPB.mergeField (rest_ep0.length - (rest_ep0.length - len_ep.toNat))
            default rest_ep0 (rest_ep0.length - len_ep.toNat) 98 =
          mergeLoopBin ChainEpochPB.mergeField (cur_ep.length - (rest_ep0.length - len_ep.toNat))
            ⟨sendOpt, recvOpt⟩ cur_ep (rest_ep0.length - len_ep.toNat) 98)
        (hbud : EpLoopBudgetU deps bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS
          curCh ⟨sendOpt, recvOpt⟩ cur_ep pa_ep sa_ep) :
        (ChLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr curCh rest_e pa_ep sa_ep ∗
         EpochDirFlexOwn (mode == .canon, mode == .canon) block (ab 0 + $fldOff) ed0 ∗
         OptEpochDirectionPBOwn block (ab 0 + $othOff) .full (if $isSendTerm then recvOpt else sendOpt) ∗
         ptsToUninit (ab 0 + 0x330#64) 0xf8 ∗ ptsToUninit (ab 0 + 0x428#64) 0x30 ∗
         ptsToUninit (ab 0 + 0x458#64) 0xb8) ⊢
        DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
          $bidLit [.i64 (keyVal &&& 7#64), .i64 (BitVec.ofNat 64 (rest_ep0.length - len_ep.toNat)),
              .i64 0x8000000000000006#64, .i64 limit_ch, .i64 1#64, .i64 sretPtr,
              .i64 nicheMinus2Word, .v128 v8', .i64 vecNoneNicheWord] := by
      have ⟨hab0, _, _, _⟩ := ds_alloca_bounds hab
      have hstk := deps.calleeStackU_bounds
      have hchk_ed := ds_chk_mergeEd pl deps.calleeStackU (deps.codec.stackNeedU 0 5360) hstk.2.1
      have hsym_ed := ds_symAddr_12 pl deps.calleeStackU
      have hmax_lt := deps.codec.h_maxWireLen_lt
      have hre_max : rest_e.length ≤ deps.codec.maxWireLen := by pm_omega
      have ⟨hp_need, hs_need, hcan_ed⟩ :=
        epLoopBudgetU_ed_step $isSendTerm hed0 hrf_lt_bs hr0_lt hcur_le hgt hlt_dv hdk hbud
      have hcan_ed' : mode = .canon →
          (mergeMsgCanon EpochDirectionPB.mergeField epochDirStepCanon wt_e
            (mode == .canon, mode == .canon) ed0 rest_e 98).isSome = true := by
        intro hm; subst hm; rw [show (BudgetMode.canon == BudgetMode.canon) = true from rfl]; exact (hcan_ed rfl).2
      dsimp only [ChLivePre]
      iStart as [[#hctx hu150 hcur hdata hvs hvn hch hin hsret hh] hed hother hu330 hu428 hu458]
      have hed_spec := fnSpecAt_atom_add_zero (fnSpecAt_subMessageMerge
        (sub_message_merge_u_ok (basePtr := dataPtr) (baseBs := bs)
          (merge_epoch_direction_unified_atom_ok deps.codec
            (ab 0 + $fldOff) (ab 1) (ab 0 + 0x150#64)
            (dataPtr + BitVec.ofNat 64 (bs.length - rest_e.length)) dq (mode == .canon, mode == .canon)
            ed0 rest_e pa_ep sa_ep wt_e hre_max hcan_ed' deps.h_code_ed deps.h_ven_ed)))
      rw [← hsym_ed] at hed_spec
      iDestruct (hed_spec) with [#hctx] as #hedc
      wp_steps
      wp_call (subMessageMergeV2Spec (fun b p _ m => EpochDirFlexOwn (mode == .canon, mode == .canon) b p m)
        EpochDirectionPBOwn EpochDirectionPB.mergeField heap block wt_e 98 1 (ab 0 + $fldOff) (ab 1)
        (ab 0 + 0x150#64) dataPtr dq ed0 bs rest_e pa_ep sa_ep
        (msgPhysNeedU mode EpochDirectionPB.mergeField epochDirStepCanon deps.codec.stepPhys deps.codec.errPhys 1
          wt_e (mode == .canon, mode == .canon) ed0 rest_e 98)
        (msgSlotsNeedU mode EpochDirectionPB.mergeField epochDirStepCanon deps.codec.stepSlots deps.codec.errSlots 1
          wt_e (mode == .canon, mode == .canon) ed0 rest_e 98)
        (deps.codec.stackNeedU 0 5360))
      dsimp only [subMessageMergeV2Spec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
      iSplitL [hed hcur hdata hh]
      · iSplit; · exact ⟨hwt_tr8.symm, rfl, rfl, by decide, Nat.lt_of_le_of_lt hre_max hmax_lt, hp_need, hs_need⟩
        · iFrame
      · iIntros %retEd hpostEd; iClear hedc
        rcases hm_ed : mergeMessage EpochDirectionPB.mergeField wt_e ed0 rest_e 98 with e_ed | ⟨ed', rest_e'⟩
        · dsimp only
          iDestruct hpostEd as ⟨%edErr, %pa', %sa', %hpe, hedErr, h1_p, hu150_16, hdata', herr, hh'⟩
          rcases hpe with ⟨hpa_sub, hsa_sub⟩
          iDestruct (err_ptr_ne_zero (block := block) (errPtr := retEd) (k := 1)) with [herr] as [%hbox_ne herr]
          have hm_ed' := hm_ed; rw [hed0] at hm_ed'; simp only [Bool.false_eq_true, ↓reduceIte] at hm_ed'
          have hmf : ChainEpochPB.mergeField ⟨sendOpt, recvOpt⟩ $tagVal wt_e rest_e 98 = .error e_ed := by
            simp [ChainEpochPB.mergeField, mergeOptMessage_err hm_ed', Bind.bind, Except.bind]
          have hlin : mode = .linear := epLoopBudgetU_lin_of_field_err hgt hdk hmf hbud
          clear hcan_ed hcan_ed'; subst hlin
          rcases hbud with ⟨hphys_in, hslots_in, hpa_ep, hsa_ep⟩
          have hep_b := ($depsId).codec.errPhys_bounds; have hes_b := ($depsId).codec.errSlots_bounds
          obtain ⟨em, hem⟩ := mergeMessage_err_of_field protoPrefixStep_chainEpochPB_mergeField
            hdv0 hlen_le hgt hdk hmf hloop_eq
          have hslack_p := ep_linear_slack_k (C := ($depsId).codec.stepPhys) (G := ($depsId).growEpochPhys)
            (E := ($depsId).codec.errPhys) (remLen := rest_e.length) (k := 3) hrf_lt_bs hr0_lt hcur_le (by pm_omega) hphys_in hpa_ep
          have hslack_s := ep_linear_slack_k (C := ($depsId).codec.stepSlots) (G := ($depsId).growEpochSlots)
            (E := ($depsId).codec.errSlots) (remLen := rest_e.length) (k := 3) hrf_lt_bs hr0_lt hcur_le (by pm_omega) hslots_in hsa_ep
          dsimp only [msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed] at hpa_sub hsa_sub
          rw [hm_ed] at hpa_sub hsa_sub; dsimp only at hpa_sub hsa_sub
          wp_steps; wp_branch hbr <;> first
          | (exfalso; exact hbox_ne (by simpa using hbr); done)
          | (try (wp_block; dsimp only [spqrDecodeState_ir_81]; wp_jump)
             rw [uninit_428_err48 (ab 0)]; iDestruct hu428 as [hu428_8 hu428_40]
             wp_steps; dsimp only [$irErr:ident]; wp_jump
             iMod (ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)) with [h1_p] as ha1
             have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) =
                 ptsToUninit (ab 0) 0x160 := (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
             iDestruct (hreclose_vec) with [hdata' hvs] as hvec
             iDestruct (pq_reclose_chain_flex false fr block (ab 0) curM curCh
               (ab0_bnd hab0)) with [hvn hch hin] as hpq
             iDestruct (chainEpoch_fold_dir $isSendTerm (ab 0) sendOpt recvOpt edErr
               (ab0_bnd hab0)) with [hedErr hother] as hep_err
             have ⟨hp3, hpa_rem⟩ := ep_bud_ed3 hep_b.1 hslack_p hpa_sub
             have ⟨hs3, hsa_rem⟩ := ep_bud_ed3 hes_b.1 hslack_s hsa_sub
             iApply (wp_ds_205 ($depsId) vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
               { curM with chain := some curCh }
               (if $isSendTerm then { send := some edErr, recv := recvOpt } else { send := sendOpt, recv := some edErr })
               retEd _ _ 1 pa' sa' rfl (by decide) (herr_to_dec em hem) hab hsret_b
               hp3 hs3 hpa_rem hsa_rem)
             dsimp only [ChErrPre]; rw [← hu160_m]; iFrame)
        · dsimp only
          iDestruct hpostEd as ⟨%pa', %sa', %hpok, hed', hcur', hdata', hh'⟩
          rcases hpok with ⟨hret0, hpa_sub, hsa_sub⟩
          have ⟨hlt_ed, _⟩ := mergeMessage_suffix hm_ed
          have hm_ed' := hm_ed; rw [hed0] at hm_ed'; simp only [Bool.false_eq_true, ↓reduceIte] at hm_ed'
          have hmf : ChainEpochPB.mergeField ⟨sendOpt, recvOpt⟩ $tagVal wt_e rest_e 98 =
              .ok (if $isSendTerm then ⟨some ed', recvOpt⟩ else ⟨sendOpt, some ed'⟩, rest_e') := by
            simp [ChainEpochPB.mergeField, mergeOptMessage_ok hm_ed', Bind.bind, Except.bind]
          have hloop' := mergeLoopBin_step_ok protoPrefixStep_chainEpochPB_mergeField hgt hdk hmf hloop_eq
          have hbud' := epLoopBudgetU_ed_advance (isSend := $isSendTerm) hed0 hcur_le hgt hlt_dv (Nat.le_of_lt hlt_ed)
            hdk hm_ed hpa_sub hsa_sub hbud
          wp_steps; wp_branch hbr <;> first
          | (exfalso; simp [hret0] at hbr; done)
          | (wp_steps; dsimp only [spqrDecodeState_ir_85]; wp_jump
             iDestruct (chainEpoch_fold_dir $isSendTerm (ab 0) sendOpt recvOpt ed'
               (add_bnd_v2 (p := ab 0) (off := 0x2c0) (sz := 0x70) (by pm_omega))) with [hed' hother] as hep'
             iApply (ih (if $isSendTerm then ⟨some ed', recvOpt⟩ else ⟨sendOpt, some ed'⟩)
               rest_e' pa' sa' _ (by pm_omega) (by pm_omega) (v8_after_call hv8') hloop' hbud')
             dsimp only [ChLivePre, EpScratch]; iFrame)
  )

def_ds_ed_merge wp_ds_80 0
def_ds_ed_merge wp_ds_84 1

/-- `B78..B79` (`isSend = false`) & `B82..B83` (`isSend = true`): optional init -> `wp_ds_ed_merge`. -/
private theorem wp_ds_ed_init (isSend : Bool)
    (curEp : ChainEpochPB) (cur_ep rest_e : List (BitVec 8)) (wt_e : WireType) (keyVal : BitVec 64)
    (pa_ep sa_ep : Nat) (v8' : BitVec 128)
    (hfuel : rest_e.length - (rest_ep0.length - len_ep.toNat) ≤ epFuel)
    (hcur_le : cur_ep.length ≤ rest_ep0.length) (hgt : rest_ep0.length - len_ep.toNat < cur_ep.length)
    (hlt_dv : rest_e.length < cur_ep.length) (hv8' : v8'.truncate 64 = 1#64)
    (hwt_tr8 : wt_e.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur_ep = .ok (((if isSend then 1#32 else 2#32), wt_e), rest_e))
    (hloop_eq : mergeLoopBin ChainEpochPB.mergeField (rest_ep0.length - (rest_ep0.length - len_ep.toNat))
        default rest_ep0 (rest_ep0.length - len_ep.toNat) 98 =
      mergeLoopBin ChainEpochPB.mergeField (cur_ep.length - (rest_ep0.length - len_ep.toNat))
        curEp cur_ep (rest_ep0.length - len_ep.toNat) 98)
    (hbud : EpLoopBudgetU deps bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS
      curCh curEp cur_ep pa_ep sa_ep) :
    (ChLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr curCh rest_e pa_ep sa_ep ∗
      EpScratch (block := block) ab curEp) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      (if isSend then 82 else 78)
      [.i64 (keyVal &&& 7#64), .i64 1#64, .i64 (BitVec.ofNat 64 (rest_ep0.length - len_ep.toNat)),
       .i64 0x8000000000000006#64, .i64 limit_ch, .i64 sretPtr,
       .i64 nicheMinus2Word, .v128 v8', .i64 vecNoneNicheWord] := by
  dsimp only [EpScratch]
  iStart as [hlive [hep hu330 hu428 hu458]]
  dsimp only [ChainEpochPBOwn]
  iDestruct hep as [%hbp hsend hrecv]
  rw [show (ab 0 + 0x2c0#64) + 0x38#64 = ab 0 + 0x2f8#64 by rw [BitVec.add_assoc]; rfl]
  rcases curEp with ⟨sendOpt, recvOpt⟩
  cases isSend with
  | false =>
    dsimp only [↓reduceIte, Bool.false_eq_true] at hdk ⊢
    cases recvOpt with
    | none =>
      iDestruct (optEd_none_open block (ab 0) 0x2f8) with [hrecv] as ⟨%tail, %htp, h0, h8⟩
      rcases htp with ⟨hb56, htail⟩
      wp_steps; wp_branch hne
      · exfalso; revert hne; decide
      · iMod (optEd_none_prep_bupd_at (ab 0) 0x2f8 htail) with [h0 h8] as [hu0 [hu8 [hu10 [hu20 [hu28 [hu30 hpad]]]]]]
        have hdef := epochDirectionFlex_default_of_writes (mode == .canon) block (ab 0 + 0x2f8#64) (pad := tail.drop 44) hb56 (by simp [htail])
        have hj10 := (pts_join0 (ab 0 + 0x308#64) 8 (leBytes64 0#64) (leBytes64 0#64) (length_leBytes64 _) (by decide)).symm
        rw [show (ab 0 + 0x2f8#64) + 0x10#64 = ab 0 + 0x308#64 by rw [BitVec.add_assoc]; rfl] at hdef
        rw [show (ab 0 + 0x308#64) + 8#64 = ab 0 + 0x310#64 by rw [BitVec.add_assoc]; rfl] at hj10
        rw [hj10, sepConj_assoc] at hdef
        rw [show ab 0 + BitVec.ofNat 64 (0x2f8 + 0x10) = ab 0 + BitVec.ofNat 64 (704 + 72) from rfl]
        wp_steps; dsimp only [spqrDecodeState_ir_79]; wp_jump
        iApply (wp_ds_80 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell hreclose_vec hab hbs_max hsret_b curM epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep limit_ch epFuel ih herr_to_dec hrf_lt_bs hr0_lt hdv0 hlen_le sendOpt none default cur_ep rest_e wt_e keyVal pa_ep sa_ep v8' rfl hfuel hcur_le hgt hlt_dv hv8' hwt_tr8 hdk hloop_eq hbud)
        simp only [Bool.false_eq_true, ↓reduceIte]; iFrame
        rw [show ab 0 + BitVec.ofNat 64 (704 + 72) = ab 0 + 0x308#64 from rfl,
            show ab 0 + BitVec.ofNat 64 (704 + 72 + 8) = ab 0 + 0x310#64 from rfl]
        iApply (hdef); simp only [BitVec.add_assoc]; iFrame
    | some rpb =>
      have hlin : mode = .linear := by cases hm : mode with | linear => rfl | canon => subst hm; have ⟨_, _, hcan⟩ := epLoopBudgetU_ed_step (isSend := false) rfl hrf_lt_bs hr0_lt hcur_le hgt hlt_dv hdk hbud; cases (hcan rfl).1
      subst hlin
      iDestruct (optEd_some_open block (ab 0 + 0x2f8#64) rpb) with [hrecv] as hrecv_ed
      iDestruct (epochDirection_expose_cap block (ab 0 + 0x2f8#64) rpb) with [hrecv_ed] as ⟨%cap, %R_ed, %hcap63, h0, hR, %hback⟩
      wp_steps; wp_branch hne
      · iDestruct (hback) with [h0 hR] as hrecv'
        iApply (wp_ds_80 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell hreclose_vec hab hbs_max hsret_b curM epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep limit_ch epFuel ih herr_to_dec hrf_lt_bs hr0_lt hdv0 hlen_le sendOpt (some rpb) rpb cur_ep rest_e wt_e keyVal pa_ep sa_ep v8' rfl hfuel hcur_le hgt hlt_dv hv8' hwt_tr8 hdk hloop_eq hbud)
        simp only [show (BudgetMode.linear == BudgetMode.canon) = false from rfl]
        change _ ⊢ _ ∗ EpochDirectionPBOwn block (ab 0 + 0x2f8#64) .full rpb ∗ _; iFrame
      · exfalso; exact cap_add_one_ne_zero hcap63 (by simpa using hne)
  | true =>
    dsimp only [↓reduceIte] at hdk ⊢
    cases sendOpt with
    | none =>
      iDestruct (optEd_none_open block (ab 0) 0x2c0) with [hsend] as ⟨%tail, %htp, h0, h8⟩
      rcases htp with ⟨hb56, htail⟩
      wp_steps; wp_branch hne
      · exfalso; revert hne; decide
      · iMod (optEd_none_prep_bupd_at (ab 0) 0x2c0 htail) with [h0 h8] as [hu0 [hu8 [hu10 [hu20 [hu28 [hu30 hpad]]]]]]
        have hdef := epochDirectionFlex_default_of_writes (mode == .canon) block (ab 0 + 0x2c0#64) (pad := tail.drop 44) hb56 (by simp [htail])
        have hj10 := (pts_join0 (ab 0 + 0x2d0#64) 8 (leBytes64 0#64) (leBytes64 0#64) (length_leBytes64 _) (by decide)).symm
        rw [show (ab 0 + 0x2c0#64) + 0x10#64 = ab 0 + 0x2d0#64 by rw [BitVec.add_assoc]; rfl] at hdef
        rw [show (ab 0 + 0x2d0#64) + 8#64 = ab 0 + 0x2d8#64 by rw [BitVec.add_assoc]; rfl] at hj10
        rw [hj10, sepConj_assoc] at hdef
        wp_steps; dsimp only [spqrDecodeState_ir_83]; wp_jump
        iApply (wp_ds_84 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell hreclose_vec hab hbs_max hsret_b curM epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep limit_ch epFuel ih herr_to_dec hrf_lt_bs hr0_lt hdv0 hlen_le none recvOpt default cur_ep rest_e wt_e keyVal pa_ep sa_ep v8' rfl hfuel hcur_le hgt hlt_dv hv8' hwt_tr8 hdk hloop_eq hbud)
        simp only [↓reduceIte]; iFrame
        rw [show ab 0 + BitVec.ofNat 64 (704 + 16) = ab 0 + 0x2d0#64 from rfl,
            show ab 0 + BitVec.ofNat 64 (704 + 16 + 8) = ab 0 + 0x2d8#64 from rfl]
        iApply (hdef); simp only [BitVec.add_assoc]; iFrame
    | some spb =>
      have hlin : mode = .linear := by cases hm : mode with | linear => rfl | canon => subst hm; have ⟨_, _, hcan⟩ := epLoopBudgetU_ed_step (isSend := true) rfl hrf_lt_bs hr0_lt hcur_le hgt hlt_dv hdk hbud; cases (hcan rfl).1
      subst hlin
      iDestruct (optEd_some_open block (ab 0 + 0x2c0#64) spb) with [hsend] as hsend_ed
      iDestruct (epochDirection_expose_cap block (ab 0 + 0x2c0#64) spb) with [hsend_ed] as ⟨%cap, %R_ed, %hcap63, h0, hR, %hback⟩
      wp_steps; wp_branch hne
      · iDestruct (hback) with [h0 hR] as hsend'
        iApply (wp_ds_84 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell hreclose_vec hab hbs_max hsret_b curM epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep limit_ch epFuel ih herr_to_dec hrf_lt_bs hr0_lt hdv0 hlen_le (some spb) recvOpt spb cur_ep rest_e wt_e keyVal pa_ep sa_ep v8' rfl hfuel hcur_le hgt hlt_dv hv8' hwt_tr8 hdk hloop_eq hbud)
        simp only [show (BudgetMode.linear == BudgetMode.canon) = false from rfl]
        change _ ⊢ _ ∗ EpochDirectionPBOwn block (ab 0 + 0x2c0#64) .full spb ∗ _; iFrame
      · exfalso; exact cap_add_one_ne_zero hcap63 (by simpa using hne)

/-- `B73..B77`: validate decoded `ChainEpoch` key and dispatch to `send` (`B82`), `recv` (`B78`), or `skipField` (`B70`). -/
private theorem wp_ds_73
    (curEp : ChainEpochPB) (cur_ep rest_e : List (BitVec 8)) (keyVal : BitVec 64)
    (pa_ep sa_ep : Nat) (v8' : BitVec 128)
    (hfuel : rest_e.length - (rest_ep0.length - len_ep.toNat) ≤ epFuel)
    (hcur_le : cur_ep.length ≤ rest_ep0.length) (hgt : rest_ep0.length - len_ep.toNat < cur_ep.length)
    (hdv_k : decodeVarint cur_ep = .ok (keyVal, rest_e)) (hlt_dv : rest_e.length < cur_ep.length)
    (hv8' : v8'.truncate 64 = 1#64)
    (hloop_eq : mergeLoopBin ChainEpochPB.mergeField (rest_ep0.length - (rest_ep0.length - len_ep.toNat))
        default rest_ep0 (rest_ep0.length - len_ep.toNat) 98 =
      mergeLoopBin ChainEpochPB.mergeField (cur_ep.length - (rest_ep0.length - len_ep.toNat))
        curEp cur_ep (rest_ep0.length - len_ep.toNat) 98)
    (hbud : EpLoopBudgetU deps bs rest_f rest_ep0 len_ep physAvail slotsAvail epBaseP epBaseS
      curCh curEp cur_ep pa_ep sa_ep) :
    (ChLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr curCh rest_e pa_ep sa_ep ∗
      EpScratch (block := block) ab curEp) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      73 [.i64 keyVal, .i64 0x8000000000000006#64, .i64 1#64,
          .i64 (BitVec.ofNat 64 (rest_ep0.length - len_ep.toNat)),
          .i64 limit_ch, .i64 sretPtr, .i64 nicheMinus2Word, .v128 v8',
          .i64 vecNoneNicheWord] := by
  have ⟨hab0, _, _, _⟩ := ds_alloca_bounds hab
  have hlin_err_bud : mode = .linear →
      3 * prostErrStepPhys ≤ pa_ep ∧ 3 * prostErrStepSlots ≤ sa_ep ∧
      physAvail - deps.physNeedU bs ≤ pa_ep - 3 * prostErrStepPhys ∧
      slotsAvail - deps.slotsNeedU bs ≤ sa_ep - 3 * prostErrStepSlots := by
    intro hm; subst hm; rcases hbud with ⟨hphys_in, hslots_in, hpa_ep, hsa_ep⟩
    have hslack_p := ep_linear_slack_k (C := deps.codec.stepPhys) (G := deps.growEpochPhys)
      (E := deps.codec.errPhys) (remLen := cur_ep.length) (k := 2) hrf_lt_bs hr0_lt hcur_le (by pm_omega) hphys_in hpa_ep
    have hslack_s := ep_linear_slack_k (C := deps.codec.stepSlots) (G := deps.growEpochSlots)
      (E := deps.codec.errSlots) (remLen := cur_ep.length) (k := 2) hrf_lt_bs hr0_lt hcur_le (by pm_omega) hslots_in hsa_ep
    have ⟨hp3, hpa_rem⟩ := ep_bud_3 deps.codec.errPhys_bounds.1 hslack_p
    have ⟨hs3, hsa_rem⟩ := ep_bud_3 deps.codec.errSlots_bounds.1 hslack_s
    exact ⟨hp3, hs3, hpa_rem, hsa_rem⟩
  dsimp only [ChLivePre, EpScratch]
  iStart as [[#hctx hu150 hcur hdata hvs hvn hch hin hsret hh] [hep hu330 hu428 hu458]]
  wp_steps; wp_branch hhi
  · have hdk_err := decodeKey_err_of_hi32 hdv_k (bne_iff_ne.mp hhi)
    have hlin : mode = .linear := epLoopBudgetU_lin_of_dk_err hgt hdk_err hbud
    subst hlin; have ⟨hp3, hs3, hpa_rem, hsa_rem⟩ := hlin_err_bud rfl
    obtain ⟨em, hem⟩ := mergeMessage_err_of_dk protoPrefixStep_chainEpochPB_mergeField hdv0 hlen_le hgt hdk_err hloop_eq
    rw [uninit_428_err48 (ab 0), u_split (ab 0) 0x430 8 32 40]; iDestruct hu428 as [hu428_8 [hu430_8 hu438_32]]
    wp_steps; dsimp only [spqrDecodeState_ir_148]; wp_jump
    iMod (forget_sub_cursor_v2 ab dataPtr bs rest_e) with [hu150 hcur] as [hu160 ha1]
    iDestruct (hreclose_vec) with [hdata hvs] as hvec
    iDestruct (pq_reclose_chain_flex false fr block (ab 0) curM curCh (add_bnd_v2 (p := ab 0) (off := 0x160) (sz := 0x160) (by pm_omega))) with [hvn hch hin] as hpq
    iApply (wp_ds_151 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab { curM with chain := some curCh } curEp 4 (leBytes64 keyVal) pa_ep sa_ep rfl (herr_to_dec em hem) hab hsret_b (by decide) (by rw [length_leBytes64]; decide) hp3 hs3 hpa_rem hsa_rem)
    dsimp only [ChErrPre]; rw [length_leBytes64, show (ab 0 + 0x430#64) + BitVec.ofNat 64 8 = ab 0 + 0x438#64 by rw [BitVec.add_assoc]; rfl]; iFrame
  · have hhi_eq : keyVal >>> 32 = 0#64 := bne_eq_false_iff_eq.mp hhi
    wp_steps; wp_branch hwt6
    · have hdk_err := decodeKey_err_of_wt_ge6 hdv_k hhi_eq (wt_not_lt6 (by simpa using hwt6))
      have hlin : mode = .linear := epLoopBudgetU_lin_of_dk_err hgt hdk_err hbud
      subst hlin; have ⟨hp3, hs3, hpa_rem, hsa_rem⟩ := hlin_err_bud rfl
      obtain ⟨em, hem⟩ := mergeMessage_err_of_dk protoPrefixStep_chainEpochPB_mergeField hdv0 hlen_le hgt hdk_err hloop_eq
      rw [uninit_428_err48 (ab 0), u_split (ab 0) 0x430 8 32 40]; iDestruct hu428 as [hu428_8 [hu430_8 hu438_32]]
      wp_steps; dsimp only [spqrDecodeState_ir_149]; wp_jump
      iMod (forget_sub_cursor_v2 ab dataPtr bs rest_e) with [hu150 hcur] as [hu160 ha1]
      iDestruct (hreclose_vec) with [hdata hvs] as hvec
      iDestruct (pq_reclose_chain_flex false fr block (ab 0) curM curCh (add_bnd_v2 (p := ab 0) (off := 0x160) (sz := 0x160) (by pm_omega))) with [hvn hch hin] as hpq
      iApply (wp_ds_151 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab { curM with chain := some curCh } curEp 3 (leBytes64 (keyVal &&& 7#64)) pa_ep sa_ep rfl (herr_to_dec em hem) hab hsret_b (by decide) (by rw [length_leBytes64]; decide) hp3 hs3 hpa_rem hsa_rem)
      dsimp only [ChErrPre]; rw [length_leBytes64, show (ab 0 + 0x430#64) + BitVec.ofNat 64 8 = ab 0 + 0x438#64 by rw [BitVec.add_assoc]; rfl]; iFrame
    · have hwt_lt : (keyVal &&& 7#64).toNat < 6 := wt_lt6 (by simpa using hwt6)
      wp_steps; wp_branch htag0
      · have hdk_err := decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt (by simpa using htag0)
        have hlin : mode = .linear := epLoopBudgetU_lin_of_dk_err hgt hdk_err hbud
        subst hlin; have ⟨hp3, hs3, hpa_rem, hsa_rem⟩ := hlin_err_bud rfl
        obtain ⟨em, hem⟩ := mergeMessage_err_of_dk protoPrefixStep_chainEpochPB_mergeField hdv0 hlen_le hgt hdk_err hloop_eq
        rw [uninit_428_err48 (ab 0)]; iDestruct hu428 as [hu428_8 hu430_40]
        wp_steps; dsimp only [spqrDecodeState_ir_150]; wp_jump
        iMod (forget_sub_cursor_v2 ab dataPtr bs rest_e) with [hu150 hcur] as [hu160 ha1]
        iDestruct (hreclose_vec) with [hdata hvs] as hvec
        iDestruct (pq_reclose_chain_flex false fr block (ab 0) curM curCh (add_bnd_v2 (p := ab 0) (off := 0x160) (sz := 0x160) (by pm_omega))) with [hvn hch hin] as hpq
        iApply (wp_ds_151 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab { curM with chain := some curCh } curEp 5 [] pa_ep sa_ep rfl (herr_to_dec em hem) hab hsret_b (by decide) (by decide) hp3 hs3 hpa_rem hsa_rem)
        dsimp only [ChErrPre]; simp only [AtomSep.ptsTo_nil, List.length_nil, BitVec.add_zero, Nat.sub_zero]; iFrame
      · have htag_ne0 : (keyVal.truncate 32) >>> 3 ≠ 0#32 := by simpa using htag0
        obtain ⟨wt_e, hwt_tr8, _, _, hdk⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0
        let tag : BitVec 32 := (keyVal.truncate 32) >>> 3
        have htag_tr : (BitVec.zeroExtend 64 tag).truncate 32 = tag := by bv_omega
        wp_steps; wp_branch ht1
        · have ht1_eq : tag = 1#32 := by
            have h1 : (BitVec.zeroExtend 64 tag).truncate 32 = 1#32 := by simpa [tag] using ht1
            exact htag_tr.symm.trans h1
          have hdk1 : decodeKey cur_ep = .ok ((1#32, wt_e), rest_e) := by rwa [← ht1_eq]
          iApply (wp_ds_ed_init deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
            hreclose_vec hab hbs_max hsret_b curM epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep
            limit_ch epFuel ih herr_to_dec hrf_lt_bs hr0_lt hdv0 hlen_le true curEp cur_ep rest_e wt_e
            keyVal pa_ep sa_ep v8' hfuel hcur_le hgt hlt_dv hv8' hwt_tr8 hdk1 hloop_eq hbud)
          dsimp only [ChLivePre, EpScratch]; iFrame
        · have ht1_ne : tag ≠ 1#32 := fun h => by
            have h' : (BitVec.zeroExtend 64 tag).truncate 32 ≠ 1#32 := by simpa [tag] using ht1
            exact h' (htag_tr.trans h)
          wp_steps; wp_branch ht2
          · have ht2_ne : tag ≠ 2#32 := fun h => by
              have h' : (BitVec.zeroExtend 64 tag).truncate 32 ≠ 2#32 := by simpa [tag] using ht2
              exact h' (htag_tr.trans h)
            iApply (wp_ds_70 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
              hreclose_vec hab hbs_max hsret_b curM epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep
              limit_ch epFuel ih herr_to_dec hrf_lt_bs hr0_lt hdv0 hlen_le curEp cur_ep rest_e tag wt_e
              keyVal pa_ep sa_ep v8' hfuel hcur_le hgt hlt_dv hv8' hwt_tr8 hdk ht1_ne ht2_ne hloop_eq hbud)
            dsimp only [ChLivePre, EpScratch]; iFrame
          · have ht2_eq : tag = 2#32 := by
              have h2 : (BitVec.zeroExtend 64 tag).truncate 32 = 2#32 := by simpa [tag] using ht2
              exact htag_tr.symm.trans h2
            have hdk2 : decodeKey cur_ep = .ok ((2#32, wt_e), rest_e) := by rwa [← ht2_eq]
            iApply (wp_ds_ed_init deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
              hreclose_vec hab hbs_max hsret_b curM epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep
              limit_ch epFuel ih herr_to_dec hrf_lt_bs hr0_lt hdv0 hlen_le false curEp cur_ep rest_e wt_e
              keyVal pa_ep sa_ep v8' hfuel hcur_le hgt hlt_dv hv8' hwt_tr8 hdk2 hloop_eq hbud)
            dsimp only [ChLivePre, EpScratch]; iFrame

end EpInner

/-- `B71`: inductive `ChainEpochPB::merge` loop (`B71 -> B72 -> B73` / `B88 -> B42` or `B89 -> B209`). -/
private theorem wp_ds_71 (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (curM : PqRatchetState) (epBaseP epBaseS : Nat) (fr : Bool) (curCh : ChainPB)
    (rest_f rest_ep0 : List (BitVec 8)) (len_ep limit_ch : BitVec 64)
    (herr_to_dec : ∀ e, mergeMessage ChainEpochPB.mergeField .lengthDelimited default rest_f 99 = .error e →
      spqrDecodeState bs = .error .stateDecode)
    (hrf_lt_bs : rest_f.length < bs.length) (hr0_lt : rest_ep0.length < rest_f.length)
    (hr0_drop : rest_ep0 = bs.drop (bs.length - rest_ep0.length))
    (hdv0 : decodeVarint rest_f = .ok (len_ep, rest_ep0)) (hlen_le : len_ep.toNat ≤ rest_ep0.length)
    (hmax_cap : curCh.links.length ≤ deps.maxEpochCap)
    (hok30 : ChainB30Cont deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
      (tailPost := tailPost) curM epBaseP epBaseS fr curCh rest_f limit_ch) :
    ∀ epFuel : Nat,
      EpB71Cont deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
        (tailPost := tailPost) curM epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep limit_ch epFuel := by
  intro epFuel
  induction epFuel using Nat.strongRecOn with
  | ind epFuel ih_strong =>
    intro curEp cur_ep pa_ep sa_ep v8' hfuel hcur_le hv8' hloop_eq hbud
    have ⟨hab0, _, _, _⟩ := ds_alloca_bounds hab
    have hstk := deps.calleeStackU_bounds
    have hchk_dv := ds_chk_decodeVarint pl deps.calleeStackU deps.codec.varintStack hstk.2.2.1
    have hsym_dv := ds_symAddr_9 pl deps.calleeStackU
    have hmax_lt := deps.codec.h_maxWireLen_lt
    have hcur_max : cur_ep.length ≤ deps.codec.maxWireLen := by pm_omega
    dsimp only [ChLivePre]
    iStart as [[#hctx hu150 hcur hdata hvs hvn hch hin hsret hh] hsc]
    iDestruct (subCursor_expose_len (ab 1) (ab 0 + 0x150#64) dataPtr bs cur_ep) with [hcur] as
      ⟨%R_cur, %hcur_drop, h158, hRcur, %hcur_back⟩
    have ha158 : (ab 0 + 0x150#64) + 8#64 = ab 0 + 0x158#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha158] at hcur_back ⊢
    wp_steps; wp_branch hls
    · have hle_lim : cur_ep.length ≤ rest_ep0.length - len_ep.toNat := by
        have h : (BitVec.ofNat 64 cur_ep.length ≤ BitVec.ofNat 64 (rest_ep0.length - len_ep.toNat)) := by
          simpa [BitVec.le_def] using hls
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by pm_omega), Nat.mod_eq_of_lt (by pm_omega)] at h; exact h
      wp_block; dsimp only [spqrDecodeState_ir_88]; wp_branch heq
      · have heq_lim : cur_ep.length = rest_ep0.length - len_ep.toNat :=
          (ofNat_eq_iff (by pm_omega) (by pm_omega)).mp (by simpa using heq)
        have hcur_eq_drop : cur_ep = rest_ep0.drop len_ep.toNat :=
          sub_cursor_eq_drop hcur_drop hr0_drop (by pm_omega) hlen_le heq_lim
        have hmm := mergeMessage_ok_of_exit protoPrefixStep_chainEpochPB_mergeField
          hdv0 hlen_le heq_lim hloop_eq
        have hmf : ChainPB.mergeField curCh 3#32 .lengthDelimited rest_f 99 =
            .ok ({ curCh with links := curCh.links ++ [curEp] }, rest_ep0.drop len_ep.toNat) := by
          simp [ChainPB.mergeField, CryptoVerification.LibsignalSpqrV1.Proto.mergeRepeatedMessage,
            hmm, Bind.bind, Except.bind]
        have ⟨hlin_bud, hcan_bud⟩ := epLoopBudgetU_exit hrf_lt_bs hr0_lt hlen_le heq_lim hbud
        iDestruct (hcur_back) with [h158 hRcur] as hcur'
        rw [hcur_eq_drop]
        iApply (wp_ds_42 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
          curM epBaseP epBaseS fr curCh curEp rest_f (rest_ep0.drop len_ep.toNat) limit_ch
          pa_ep sa_ep v8' hab hv8' hmf (by rw [List.length_drop]; pm_omega) hmax_cap
          hlin_bud hcan_bud hok30)
        dsimp only [ChLivePre]; iFrame
      · have hne_lim : cur_ep.length ≠ rest_ep0.length - len_ep.toNat := fun h => by rw [h] at heq; simp at heq
        have hlin : mode = .linear := epLoopBudgetU_lin_of_eof hle_lim hne_lim hbud
        subst hlin; rcases hbud with ⟨hphys_in, hslots_in, hpa_ep, hsa_ep⟩
        have hslack_p := ep_linear_slack_k (C := deps.codec.stepPhys) (G := deps.growEpochPhys)
          (E := deps.codec.errPhys) (remLen := cur_ep.length) (k := 2) hrf_lt_bs hr0_lt hcur_le (by pm_omega) hphys_in hpa_ep
        have hslack_s := ep_linear_slack_k (C := deps.codec.stepSlots) (G := deps.growEpochSlots)
          (E := deps.codec.errSlots) (remLen := cur_ep.length) (k := 2) hrf_lt_bs hr0_lt hcur_le (by pm_omega) hslots_in hsa_ep
        have ⟨hp3, hpa_rem⟩ := ep_bud_3 deps.codec.errPhys_bounds.1 hslack_p
        have ⟨hs3, hsa_rem⟩ := ep_bud_3 deps.codec.errSlots_bounds.1 hslack_s
        obtain ⟨em, hem⟩ := mergeMessage_err_of_eof protoPrefixStep_chainEpochPB_mergeField
          hdv0 hlen_le hle_lim hne_lim hloop_eq
        wp_block; dsimp only [spqrDecodeState_ir_89]; wp_jump
        wp_steps; dsimp only [spqrDecodeState_ir_209]; wp_jump
        iDestruct (hcur_back) with [h158 hRcur] as hcur'
        iMod (forget_sub_cursor_v2 ab dataPtr bs cur_ep) with [hu150 hcur'] as [hu160 ha1]
        iDestruct (hreclose_vec) with [hdata hvs] as hvec
        iDestruct (pq_reclose_chain_flex false fr block (ab 0) curM curCh
          (ab0_bnd hab0)) with [hvn hch hin] as hpq
        dsimp only [EpScratch]; iDestruct hsc as [hep hu330 hu428 hu458]
        rw [uninit_428_err48 (ab 0)]; iDestruct hu428 as [hu428_8 hu430_40]
        iApply (wp_ds_151 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
          { curM with chain := some curCh } curEp 8 [] pa_ep sa_ep rfl (herr_to_dec em hem)
          hab hsret_b (by decide) (by decide) hp3 hs3 hpa_rem hsa_rem)
        dsimp only [ChErrPre]
        simp only [AtomSep.ptsTo_nil, List.length_nil, BitVec.add_zero, Nat.sub_zero]; iFrame
    · have hgt : rest_ep0.length - len_ep.toNat < cur_ep.length := by
        have h : ¬ (BitVec.ofNat 64 cur_ep.length ≤ BitVec.ofNat 64 (rest_ep0.length - len_ep.toNat)) := by
          simpa [BitVec.le_def] using hls
        rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by pm_omega), Nat.mod_eq_of_lt (by pm_omega)] at h; pm_omega
      iDestruct (hcur_back) with [h158 hRcur] as hcur'
      have ⟨hdv_p, hdv_s, hdv_ok⟩ := epLoopBudgetU_has_varint hrf_lt_bs hr0_lt hcur_le hgt hbud
      have hdv_spec := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
        (sub_decode_varint_u_ok deps.codec (ab 1) (ab 0 + 0x150#64) dataPtr dq bs cur_ep
          pa_ep sa_ep hcur_max hdv_ok))
      rw [← hsym_dv] at hdv_spec
      iDestruct (hdv_spec) with [#hctx] as #hdv
      wp_steps
      wp_call (subDecodeVarintV2Spec heap block (ab 1) (ab 0 + 0x150#64) dataPtr dq bs cur_ep
        pa_ep sa_ep deps.codec.varintPhys deps.codec.varintSlots deps.codec.varintStack)
      dsimp only [subDecodeVarintV2Spec, CallSpec.fn1_pair, CallSpec.a64, CallSpec.listGetD,
        AtomSep.ABI.V2.AbiVal.as64]
      iSplitL [hcur' hdata hh]
      · iSplit; · exact ⟨rfl, hdv_p, hdv_s⟩
        · iFrame
      · iIntros %ret0 %ret1 hpostDv; iClear hdv
        rcases hdv_k : decodeVarint cur_ep with edv | ⟨keyVal, rest_e⟩
        · dsimp only
          iDestruct hpostDv as ⟨%pa', %sa', %hpe, h1_p, hu150_16, hdata', herr, hh'⟩
          rcases hpe with ⟨hret0_1, hpa', hsa'⟩
          have hdk_none : (decodeKey cur_ep).toOption = none := by
            unfold decodeKey; simp [hdv_k, Bind.bind, Except.bind, Except.toOption]
          have hlin : mode = .linear := epLoopBudgetU_lin_of_dk_err hgt hdk_none hbud
          subst hlin; rcases hbud with ⟨hphys_in, hslots_in, hpa_ep, hsa_ep⟩
          have hslack_p := ep_linear_slack_k (C := deps.codec.stepPhys) (G := deps.growEpochPhys)
            (E := deps.codec.errPhys) (remLen := cur_ep.length) (k := 2) hrf_lt_bs hr0_lt hcur_le (by pm_omega) hphys_in hpa_ep
          have hslack_s := ep_linear_slack_k (C := deps.codec.stepSlots) (G := deps.growEpochSlots)
            (E := deps.codec.errSlots) (remLen := cur_ep.length) (k := 2) hrf_lt_bs hr0_lt hcur_le (by pm_omega) hslots_in hsa_ep
          have ⟨hp2, hpa_rem⟩ := ep_bud_sub2 deps.codec.errPhys_bounds.1 deps.codec.errPhys_bounds.2.1 hslack_p hpa'
          have ⟨hs2, hsa_rem⟩ := ep_bud_sub2 deps.codec.errSlots_bounds.1 deps.codec.errSlots_bounds.2.1 hslack_s hsa'
          obtain ⟨em, hem⟩ := mergeMessage_err_of_dk protoPrefixStep_chainEpochPB_mergeField
            hdv0 hlen_le hgt hdk_none hloop_eq
          wp_steps; wp_branch hbit
          · iMod (ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)) with [h1_p] as ha1
            have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) =
                ptsToUninit (ab 0) 0x160 := (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
            iDestruct (hreclose_vec) with [hdata' hvs] as hvec
            iDestruct (pq_reclose_chain_flex false fr block (ab 0) curM curCh
              (ab0_bnd hab0)) with [hvn hch hin] as hpq
            iApply (wp_ds_152 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
              { curM with chain := some curCh } curEp ret1 0 pa' sa' rfl (by decide)
              (herr_to_dec em hem) hab hsret_b hp2 hs2 hpa_rem hsa_rem)
            dsimp only [ChErrPre]; rw [← hu160_m]; iFrame
          · exfalso; simp [hret0_1] at hbit
        · dsimp only
          iDestruct hpostDv as ⟨%hpok, hcur'', hdata', hh'⟩
          rcases hpok with ⟨hret0_0, hret1_kv⟩
          have ⟨hlt_dv, _⟩ := decodeVarint_suffix hdv_k
          wp_steps; wp_branch hbit
          · exfalso; simp [hret0_0] at hbit
          · rw [hret1_kv]
            have ih' := ih_strong (cur_ep.length - (rest_ep0.length - len_ep.toNat) - 1) (by pm_omega)
            iApply (wp_ds_73 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
              hreclose_vec hab hbs_max hsret_b curM epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep limit_ch
              (cur_ep.length - (rest_ep0.length - len_ep.toNat) - 1) ih' herr_to_dec
              hrf_lt_bs hr0_lt hdv0 hlen_le curEp cur_ep rest_e keyVal pa_ep sa_ep _
              (by pm_omega) hcur_le hgt hdv_k hlt_dv (v8_after_call hv8') hloop_eq hbud)
            dsimp only [ChLivePre]; iFrame

/-- `B39..B41`, `B68..B69`: Tag 3 (`Chain.links`) entry -> `wp_ds_71` (or `B197` / `B152` / `B207`). -/
public theorem wp_ds_39 (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hab : AllocaBaseBoundsOk spqrDecodeStateIR.allocas ab)
    (hbs_max : bs.length ≤ deps.codec.maxWireLen) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (curM : PqRatchetState) (epBaseP epBaseS : Nat) (fr : Bool) (curCh : ChainPB)
    (rest_f : List (BitVec 8)) (wt_f : WireType) (keyVal limit_ch : BitVec 64)
    (pa_ch sa_ch : Nat) (v8' : BitVec 128)
    (hrf_lt_bs : rest_f.length < bs.length) (hv8' : v8'.truncate 64 = 1#64)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hmax_cap : curCh.links.length ≤ deps.maxEpochCap)
    (hbud : LinksEntryBudgetU deps bs physAvail slotsAvail epBaseP epBaseS curCh wt_f rest_f pa_ch sa_ch)
    (herr_to_dec : ∀ e, mergeMessage ChainEpochPB.mergeField wt_f default rest_f 99 = .error e →
      spqrDecodeState bs = .error .stateDecode)
    (hok30 : wt_f = .lengthDelimited → ChainB30Cont deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
      (tailPost := tailPost) curM epBaseP epBaseS fr curCh rest_f limit_ch) :
    (ChLivePre deps sretPtr dataPtr dq bs ab VecShell curM fr curCh rest_f pa_ch sa_ch ∗
      ptsToUninit (ab 0 + 0x2c0#64) 0x250) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab (tailPost := tailPost)
      39 [.i64 (keyVal &&& 7#64), .i64 0x8000000000000006#64, .i64 vecNoneNicheWord,
          .i64 limit_ch, .i64 sretPtr, .i64 1#64, .i64 nicheMinus2Word, .v128 v8'] := by
  have ⟨hab0, _, _, _⟩ := ds_alloca_bounds hab
  have hstk := deps.calleeStackU_bounds
  have hchk_dv := ds_chk_decodeVarint pl deps.calleeStackU deps.codec.varintStack hstk.2.2.1
  have hsym_dv := ds_symAddr_9 pl deps.calleeStackU
  have hmax_lt := deps.codec.h_maxWireLen_lt
  have hrf_max : rest_f.length ≤ deps.codec.maxWireLen := by pm_omega
  have hlin_err : mode = .linear →
      3 * prostErrStepPhys ≤ pa_ch ∧ 3 * prostErrStepSlots ≤ sa_ch ∧
      deps.codec.varintPhys + 2 * prostErrStepPhys ≤ pa_ch ∧
      deps.codec.varintSlots + 2 * prostErrStepSlots ≤ sa_ch ∧
      physAvail - deps.physNeedU bs ≤ pa_ch - 3 * prostErrStepPhys ∧
      slotsAvail - deps.slotsNeedU bs ≤ sa_ch - 3 * prostErrStepSlots ∧
      physAvail - deps.physNeedU bs ≤ pa_ch - deps.codec.varintPhys - 2 * prostErrStepPhys ∧
      slotsAvail - deps.slotsNeedU bs ≤ sa_ch - deps.codec.varintSlots - 2 * prostErrStepSlots := by
    intro hm; subst hm; rcases hbud with ⟨hp_in, hs_in, hpa, hsa⟩
    have hslack_p := top_linear_slack (sLen := rest_f.length + 1) (by pm_omega) hp_in hpa
    have hslack_s := top_linear_slack (sLen := rest_f.length + 1) (by pm_omega) hs_in hsa
    have ⟨hp3, hp_v2, hpa_rem, hpa_v⟩ :=
      ep_bud_top_err deps.codec.errPhys_bounds.1 deps.codec.errPhys_bounds.2.1 hslack_p
    have ⟨hs3, hs_v2, hsa_rem, hsa_v⟩ :=
      ep_bud_top_err deps.codec.errSlots_bounds.1 deps.codec.errSlots_bounds.2.1 hslack_s
    exact ⟨hp3, hs3, hp_v2, hs_v2, hpa_rem, hsa_rem, hpa_v, hsa_v⟩
  dsimp only [ChLivePre]
  iStart as [[#hctx hu150 hcur hdata hvs hvn hch hin hsret hh] hu2c0]
  wp_steps; wp_branch hne2
  · have hwt_ne : wt_f ≠ .lengthDelimited := by
      intro h; subst h
      have htr : (keyVal &&& 7#64).truncate 8 = 2#8 := by simpa [WireType.toU32] using hwt_tr8.symm
      have heq2 : (keyVal &&& 7#64) = 2#64 := (and7_eq2_iff_truncate8 keyVal).mpr htr
      rw [heq2] at hne2; simp at hne2
    have hlin : mode = .linear := linksEntryBudgetU_lin_of_wt hwt_ne hbud
    subst hlin; have ⟨hp3, hs3, _, _, hpa_rem, hsa_rem, _, _⟩ := hlin_err rfl
    have hdec := herr_to_dec (.unexpectedWireType .lengthDelimited wt_f)
      (mergeMessage_err_of_wt ChainEpochPB.mergeField default rest_f 99 hwt_ne)
    iMod (forget_sub_cursor_v2 ab dataPtr bs rest_f) with [hu150 hcur] as [hu160 ha1]
    iDestruct (hreclose_vec) with [hdata hvs] as hvec
    iDestruct (pq_reclose_chain_flex false fr block (ab 0) curM curCh
      (add_bnd_v2 (p := ab 0) (off := 0x160) (sz := 0x160) (by pm_omega))) with [hvn hch hin] as hpq
    iApply (wp_ds_197 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      { curM with chain := some curCh } (keyVal &&& 7#64) pa_ch sa_ch rfl hdec hab hsret_b
      hp3 hs3 hpa_rem hsa_rem)
    dsimp only [ChErrPre]; iFrame
  · have heq2 : (keyVal &&& 7#64) = 2#64 := by simpa using hne2
    have hwt_ld : wt_f = .lengthDelimited := by
      have htr : wt_f.toU32.truncate 8 = 2#8 := hwt_tr8.trans ((and7_eq2_iff_truncate8 keyVal).mp heq2)
      cases wt_f <;> first | rfl | (exfalso; revert htr; decide)
    subst hwt_ld
    have ⟨hdv_p, hdv_s, hdv_ok⟩ := linksEntryBudgetU_has_dv hrf_lt_bs hbud
    rw [uninit_2c0_split4 (ab 0),
        u_split (ab 0) 0x2c0 8 0x68 0x70, u_split (ab 0) 0x2c8 48 0x38 0x68,
        u_split (ab 0) 0x2f8 8 48 0x38]
    iDestruct hu2c0 as [[hu2c0_8 [hu2c8_48 [hu2f8_8 hu300_48]]] [hu330 [hu428 hu458]]]
    have hdv_spec := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
      (sub_decode_varint_u_ok deps.codec (ab 1) (ab 0 + 0x150#64) dataPtr dq bs rest_f
        pa_ch sa_ch hrf_max hdv_ok))
    rw [← hsym_dv] at hdv_spec
    iDestruct (hdv_spec) with [#hctx] as #hdv
    wp_steps
    wp_call (subDecodeVarintV2Spec heap block (ab 1) (ab 0 + 0x150#64) dataPtr dq bs rest_f
      pa_ch sa_ch deps.codec.varintPhys deps.codec.varintSlots deps.codec.varintStack)
    dsimp only [subDecodeVarintV2Spec, CallSpec.fn1_pair, CallSpec.a64, CallSpec.listGetD,
      AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [hcur hdata hh]
    · iSplit; · exact ⟨rfl, hdv_p, hdv_s⟩
      · iFrame
    · iIntros %ret0 %ret1 hpostDv; iClear hdv
      iMaterialize hu2c8_48 as ⟨%t1, %ht1, h2c8⟩
      iMaterialize hu300_48 as ⟨%t2, %ht2, h300⟩
      have hmk_ep0 :
          (ptsTo (ab 0 + 0x2c0#64) .full (leBytes64 vecNoneNicheWord) ∗
           ptsTo (ab 0 + 0x2c8#64) .full t1 ∗
           ptsTo (ab 0 + 0x2f8#64) .full (leBytes64 vecNoneNicheWord) ∗
           ptsTo (ab 0 + 0x300#64) .full t2) ⊢
          ChainEpochPBOwn block (ab 0 + 0x2c0#64) .full default := by
        have hdef_ep : (default : ChainEpochPB) = ⟨none, none⟩ := rfl
        rw [hdef_ep]
        dsimp only [ChainEpochPBOwn, OptEpochDirectionPBOwn, ptsToU64]
        rw [show (ab 0 + 0x2c0#64) + 8#64 = ab 0 + 0x2c8#64 by rw [BitVec.add_assoc]; rfl,
            show (ab 0 + 0x2c0#64) + 0x38#64 = ab 0 + 0x2f8#64 by rw [BitVec.add_assoc]; rfl,
            show (ab 0 + 0x2f8#64) + 8#64 = ab 0 + 0x300#64 by rw [BitVec.add_assoc]; rfl]
        iStart as [h0 h1 h2 h3]
        iSplit; · exact add_bnd_v2 (p := ab 0) (off := 0x2c0) (sz := 0x70) (by pm_omega)
        · iSplitL [h0 h1]
          · iExists t1; iSplit; · exact ⟨add_bnd_v2 (p := ab 0) (off := 0x2c0) (sz := 0x38) (by pm_omega), ht1⟩
            · iFrame
          · iExists t2; iSplit; · exact ⟨add_bnd_v2 (p := ab 0) (off := 0x2f8) (sz := 0x38) (by pm_omega), ht2⟩
            · iFrame
      iDestruct (hmk_ep0) with [hu2c0_8 h2c8 hu2f8_8 h300] as hep0
      rcases hdv0 : decodeVarint rest_f with edv | ⟨len_ep, rest_ep0⟩
      · dsimp only
        iDestruct hpostDv as ⟨%pa', %sa', %hpe, h1_p, hu150_16, hdata', herr, hh'⟩
        rcases hpe with ⟨hret0_1, hpa', hsa'⟩
        iDestruct (err_ptr_ne_zero (block := block) (errPtr := ret1) (k := 0)) with [herr] as [%hne0 herr]
        have hlin : mode = .linear := linksEntryBudgetU_lin_of_dv_err hdv0 hbud
        subst hlin; have ⟨_, _, hp_v2, hs_v2, _, _, hpa_v, hsa_v⟩ := hlin_err rfl
        have hdec := herr_to_dec edv (mergeMessage_err_of_dv ChainEpochPB.mergeField default 98 hdv0)
        wp_steps; wp_branch hbz
        · exfalso; simp [hret0_1] at hbz
        · wp_block; dsimp only [spqrDecodeState_ir_41]; wp_branch hnz
          · iMod (ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)) with [h1_p] as ha1
            have hu160_m : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 16) =
                ptsToUninit (ab 0) 0x160 := (ptsToUninit_split_len (ab 0) 0x150 16 (by decide)).symm
            iDestruct (hreclose_vec) with [hdata' hvs] as hvec
            iDestruct (pq_reclose_chain_flex false fr block (ab 0) curM curCh
              (ab0_bnd hab0)) with [hvn hch hin] as hpq
            have ⟨hp2, hpa_rem⟩ := ep_bud_dv2 hp_v2 hpa_v hpa'
            have ⟨hs2, hsa_rem⟩ := ep_bud_dv2 hs_v2 hsa_v hsa'
            iApply (wp_ds_152 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
              { curM with chain := some curCh } default ret1 0 pa' sa' rfl (by decide) hdec
              hab hsret_b hp2 hs2 hpa_rem hsa_rem)
            dsimp only [ChErrPre, EpScratch]; rw [← hu160_m]; iFrame
          · exfalso; exact hne0 (by simpa using hnz)
      · dsimp only
        iDestruct hpostDv as ⟨%hpok, hcur', hdata', hh'⟩
        rcases hpok with ⟨hret0_0, hret1_len⟩
        have ⟨hr0_lt, _⟩ := decodeVarint_suffix hdv0
        rw [hret1_len]
        wp_steps; wp_branch hbz
        · iDestruct (subCursor_expose_len (ab 1) (ab 0 + 0x150#64) dataPtr bs rest_ep0) with [hcur'] as
            ⟨%R_cur, %hr0_drop, h158, hRcur, %hcur_back⟩
          have ha158 : (ab 0 + 0x150#64) + 8#64 = ab 0 + 0x158#64 := by rw [BitVec.add_assoc]; rfl
          rw [ha158] at hcur_back ⊢
          wp_steps; wp_branch hcs
          · have hlen_le : len_ep.toNat ≤ rest_ep0.length := by
              have h : len_ep ≤ BitVec.ofNat 64 rest_ep0.length := by simpa [BitVec.le_def] using hcs
              rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega)] at h; exact h
            have hsub_eq : BitVec.ofNat 64 rest_ep0.length - len_ep =
                BitVec.ofNat 64 (rest_ep0.length - len_ep.toNat) := sub_len_bv (by pm_omega) hlen_le
            rw [hsub_eq]
            iDestruct (hcur_back) with [h158 hRcur] as hcur''
            iApply (wp_ds_71 deps vecHdrPtr sretPtr dataPtr dq bs physAvail slotsAvail ab VecShell
              hreclose_vec hab hbs_max hsret_b curM epBaseP epBaseS fr curCh rest_f rest_ep0 len_ep limit_ch
              herr_to_dec hrf_lt_bs hr0_lt hr0_drop hdv0 hlen_le hmax_cap (hok30 rfl)
              (rest_ep0.length - (rest_ep0.length - len_ep.toNat))
              default rest_ep0 pa_ch sa_ch _ (Nat.le_refl _) (Nat.le_refl _)
              (v8_after_call hv8') rfl (linksEntryBudgetU_to_epLoop hdv0 hbud))
            dsimp only [ChLivePre, EpScratch]; iFrame
          · have hgt_len : rest_ep0.length < len_ep.toNat := by
              have h : ¬ (len_ep ≤ BitVec.ofNat 64 rest_ep0.length) := by simpa [BitVec.le_def] using hcs
              rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega)] at h; pm_omega
            have hlin : mode = .linear := linksEntryBudgetU_lin_of_underflow hdv0 hgt_len hbud
            subst hlin; have ⟨hp3, hs3, _, _, hpa_rem, hsa_rem, _, _⟩ := hlin_err rfl
            have hdec := herr_to_dec .bufferUnderflow
              (mergeMessage_err_of_underflow ChainEpochPB.mergeField default 98 hdv0 hgt_len)
            wp_block; dsimp only [spqrDecodeState_ir_69]; wp_jump
            wp_steps; dsimp only [spqrDecodeState_ir_207]; wp_jump
            iDestruct (hcur_back) with [h158 hRcur] as hcur''
            iMod (forget_sub_cursor_v2 ab dataPtr bs rest_ep0) with [hu150 hcur''] as [hu160 ha1]
            iDestruct (hreclose_vec) with [hdata' hvs] as hvec
            iDestruct (pq_reclose_chain_flex false fr block (ab 0) curM curCh
              (add_bnd_v2 (p := ab 0) (off := 0x160) (sz := 0x160) (by pm_omega))) with [hvn hch hin] as hpq
            rw [uninit_428_err48 (ab 0)]; iDestruct hu428 as [hu428_8 hu430_40]
            iApply (wp_ds_151 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
              { curM with chain := some curCh } default 7 [] pa_ch sa_ch rfl hdec hab hsret_b
              (by decide) (by decide) hp3 hs3 hpa_rem hsa_rem)
            dsimp only [ChErrPre]
            simp only [AtomSep.ptsTo_nil, List.length_nil, BitVec.add_zero, Nat.sub_zero]; iFrame
        · exfalso; simp [hret0_0] at hbz

end ChainEpochBlocks

end LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpoch
