/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5StatesFromPbDecomp
import LibsignalBinary.Proofs.Common.FastSep
meta import Lean

/-!
# SPQR v1.6.0 `States::from_pb` V5 Group 4: Arm 1 (`KeysSampled`) & Arm 8 (`EkReceivedCt1Sampled`)

Native ProofLib V5 proofs for the two single-encoder `wp_ok_301` arms:
- **Arm 1 (`KeysSampled`, `B49`, 52 blocks)**: `states_from_pb_arm1_ok`
- **Arm 8 (`EkReceivedCt1Sampled`, `B78`, 61 blocks)**: `states_from_pb_arm8_ok`
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group4

open Arm64
open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Entails MachineRegs AbiCallOk
  emp ptsTo ptsToU64 ptsToUninit
  sepConj_assoc ptsTo_append
)
open AtomSep.Pure (readSlice readSlice_length writeSlice)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (V4Fn Val)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error PolyEncoder PolynomialEncoder ProtoAuthenticator Authenticator
  V1State States pbToProtoPolyEncoder spqrPolyApi spqrAuthApi
  DECAPSULATION_KEY_SIZE ENCAPSULATION_KEY_SIZE ENCAPSULATION_STATE_SIZE CIPHERTEXT1_SIZE
  encoderFromPbStateDecode StatesResult
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord ProtoPolyEncoderOwn ProtoAuthenticatorOwn AuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  V1StatePBOwn OptProtoAuthenticatorOwn polyEncoderFromPb_isOk
  ChunkedKeysSampledPBOwn OptUnchunkedHeaderSentPBOwn UnchunkedHeaderSentPBOwn
  ChunkedEkReceivedCt1SampledPBOwn OptUnchunkedCt1SentEkReceivedPBOwn UnchunkedCt1SentEkReceivedPBOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  statesFromPbSpec StatesResultOwn StatesOwn UnchunkedHeaderSentOwn UnchunkedCt1SentEkReceivedOwn
  ChunkedEkReceivedCt1SampledOwn PolyEncoderFromPbOutOwn
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  statesFromPbAtom ct1SentFromPbAtom ekSentCt1RecvFromPbAtom statesFromPbJtAtom
  SpqrStatesFromPbDeps SpqrStatesFromPbPlacement SpqrStatesFromPbCodeCtx
  OptAuthMaxOk V1StateAuthMaxOk
  optAllocPhysCost optAllocSlotsCost inlineAuthPhysCost inlineAuthSlotsCost req_le_max_of_phys_avail
  add_ofNat_bound leBytes64_length pack_byteVec_hdr
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  statesFromPbPhysNeed statesFromPbSlotsNeed statesFromPbStackNeed
  optEncPhys optEncSlots optInlineAuthPhys optInlineAuthSlots
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (
  PolyEncCoreHeap ProtoPolyEncHeap polyEncTag32 polyEncTag64 unpack_polyEncoderTag64
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (
  leBytes64_word64_readSlice8 readSlice_adj_append
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbPack (pack_tail_200 pack_tail_218 sretBytes010_190)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (
  ClonedVecBuf clonedVecBuf_empty clonedVecBuf_nonempty pack_cloned_byteVec reclaim_clonedVecBuf
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs (
  StatesV5Ctx StatesV5EpBlocks SWP sretInitOwn
  markDeadFn markDeadHints spqrStatesFromPbDeadIds raiseFn_markDead_getElem?
  spqrStatesFromPb_v5_ctx_sound wp_entry_b0_to_b2 wp_entry_b2_arm
  IteBuf OptEncHeap VecProps enc392_sretBytes_eq leBytes32_zext8_slice1 merge_pts_off
  polyEncTag64_ne_two polyEncTag64_trunc32 repack_optPolyEnc_some unpack_optPolyEncPB
  OptAuthFlatSpec V2OkStageOwn V2SretWritten addPState_eq_false_of_lt63
  bfi_lsr8_reassemble_v2 bfi_zero_trunc8_v2 copy24_b1_q16_u8
  dropGlueV5Spec polyEncFromPbV5Spec statesFromPbV5EnvCtx wpOps_call_ipm v5A64
  headD_readSlice1_eq_trunc8 iteBuf_close_ne iteBuf_open_ne
  iteBuf_to_uninit ite_emp_eq_zero ite_emp_ne_zero leBytes128_simdIns64_lo
  leBytes64_word64_exact list_headD_eq_getD0 mkOk429Regs ofNat64_beq_zero_false
  ofNat64_beq_zero_true ofNat64_bne_zero_true pack_enc56_copy_v2 pack_err_3u64_sd_p
  ptsToQChunks ptsToQChunks_entails
  ptsTo_bytes8_eq_u64 readSlice_append_left readSlice_append_right split_a0_240_stage
  subPState64_ne_true_of_ne v2_enc392_stage_finish_L v2_flatten_byteVec24
  v2_flatten_optAuth48 v2_repack_optPolyEnc_some v2_sret_pack_enc008 v2_x28_eq_v1_x28
  word64_readSlice_0_leBytes64 word64_readSlice_16_leBytes64 word64_readSlice_append_left
  word64_readSlice_append_right word64_readSlice_leBytes64_exact wp_err_441 wp_ok_301
  writeSlice_length_eq zext64_zext32_8
)
open GeneratedLean.VDec.SpqrV5StatesFromPbDecomp (
  spqrStatesFromPb_ccTable spqrStatesFromPb_hints spqrStatesFromPb_l1
  spqrStatesFromPb_atom_ok
)

/-! ## 0. Shared Group 4 Helpers & V5 Bridge -/

private abbrev U0 (a : BitVec 64) (off n : Nat) : SepProp :=
  ptsToUninit (a + BitVec.ofNat 64 off) n

private abbrev W0 (a : BitVec 64) (off : Nat) (w : BitVec 64) : SepProp :=
  ptsTo (a + BitVec.ofNat 64 off) .full (leBytes64 w)

private abbrev P0 (a : BitVec 64) (off : Nat) (bs : List (BitVec 8)) : SepProp :=
  ptsTo (a + BitVec.ofNat 64 off) .full bs

private abbrev spqrV5Fn : V4Fn :=
  ProofLib.V4.L2.raiseFn .erased (markDeadFn spqrStatesFromPb_l1 spqrStatesFromPbDeadIds) {}

private meta def spqrNatLit? (e : Lean.Expr) : Option Nat :=
  match e.cleanupAnnotations with
  | .lit (.natVal n) => some n
  | .const ``Nat.zero _ => some 0
  | e' =>
    if e'.isAppOfArity ``OfNat.ofNat 3 then
      match (e'.getArg! 1).cleanupAnnotations with
      | .lit (.natVal n) => some n
      | _ => none
    else none

private meta def spqrBlkEqName (ns : Lean.Name) (k : Nat) : Lean.CoreM Lean.Name := do
  return Lean.mkPrivateName (← Lean.getEnv) (ns ++ Lean.Name.mkSimple s!"spqrBlkEq_{k}")

private meta def spqrComputeBlockEq? (fn1 deadIds blkId : Lean.Expr) :
    Lean.MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let blocks1 := Lean.mkApp (Lean.mkConst ``ProofLib.V4.V4Fn.blocks) fn1
  let lookup1 ← Lean.Meta.mkAppM ``GetElem?.getElem? #[blocks1, blkId]
  let lookup1W ← Lean.Meta.withTransparency .default <| Lean.Meta.whnf lookup1
  let (``Option.some, #[_, b1Raw]) := lookup1W.consumeMData.getAppFnArgs | return none
  let lmE := Lean.mkConst ``ProofLib.V4.LeakModel.erased
  let hintsE := Lean.mkConst ``ProofLib.V4.L2.L2Hints.default
  let some (b2, h2) ← Lean.withOptions (fun o => Lean.maxRecDepth.set o (Nat.max (Lean.maxRecDepth.get o) 65536))
    (ProofLib.V4.Tactics.reduceL2BlockProof lmE hintsE b1Raw) | return none
  let b1 := if h2.isAppOfArity ``ProofLib.V4.L2.raiseBlock_eq 7 then h2.getAppArgs[3]! else b1Raw
  let hLive ← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.false)
  let h1 ← Lean.Meta.mkEqRefl (Lean.mkApp2 (Lean.mkConst ``Option.some [0]) (Lean.mkConst ``ProofLib.V4.V4Block) b1)
  let hBlk := Lean.mkAppN (Lean.mkConst ``raiseFn_markDead_getElem?)
    #[fn1, deadIds, blkId, b1, b2, hLive, h1, h2]
  return some (b2, hBlk)

private meta def spqrFastBlockEq? (fn1 deadIds blkId : Lean.Expr) :
    Lean.MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let bidW ← Lean.Meta.whnf blkId
  if let some k := spqrNatLit? bidW then
    let thmName ← spqrBlkEqName (← Lean.getCurrNamespace) k
    if let some ci := (← Lean.getEnv).find? thmName then
      if ci.type.isAppOfArity ``Eq 3 then
        let rhs := ci.type.getArg! 2
        if rhs.isAppOfArity ``Option.some 2 then
          return some (rhs.appArg!, Lean.mkConst thmName)
  spqrComputeBlockEq? fn1 deadIds blkId

local elab "declare_spqr_blk_cache " "[" ids:num,* "]" : command => do
  let ns ← Lean.getCurrNamespace
  let fn1 := Lean.mkConst ``GeneratedLean.VDec.SpqrV5StatesFromPbDecomp.spqrStatesFromPb_l1
  let deadIds := Lean.mkConst ``LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs.spqrStatesFromPbDeadIds
  for idStx in ids.getElems do
    let k := idStx.getNat
    let thmName ← Lean.Elab.Command.liftCoreM (spqrBlkEqName ns k)
    Lean.Elab.Command.liftTermElabM do
      let some (_, hBlk) ← spqrComputeBlockEq? fn1 deadIds (Lean.mkNatLit k)
        | throwError "declare_spqr_blk_cache: failed for block {k}"
      let ty ← Lean.Meta.inferType hBlk
      Lean.addDecl (.thmDecl { name := thmName, levelParams := [], type := ty, value := hBlk })

declare_spqr_blk_cache [49, 78, 80, 91, 102, 103, 145, 146, 148, 160, 169, 171, 276, 300, 301, 375, 478, 504, 509]

private meta partial def spqrValListToList : Lean.Expr → Option (List Lean.Expr)
  | e => match e.consumeMData.getAppFnArgs with
    | (``List.nil, _) => some []
    | (``List.cons, #[_, hd, tl]) => (spqrValListToList tl).map (hd :: ·)
    | _ => none

private meta partial def spqrSynthElimBupdFuel (fuel : Nat) (Q : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
  let elimTy := Lean.mkApp3 (Lean.mkConst ``AtomSep.IPM.ElimBupd) (Lean.mkConst ``AtomSep.SepProp)
    (Lean.mkConst ``AtomSep.IPM.instIpmLogicAtomSep) Q
  if let .some inst ← Lean.Meta.trySynthInstance elimTy then
    return some inst
  if fuel == 0 then return none
  let mut Qw := Q.consumeMData
  if Qw.isAppOf ``SWP then
    if let some q' ← Lean.Meta.unfoldDefinition? Qw then Qw := q'.consumeMData
  match Qw.getAppFnArgs with
  | (``ProofLib.V4.wpOps, #[_, arch, lm, envCtx, cfg, ab, onExit, ops, env, k]) =>
    if !arch.consumeMData.isAppOf ``ProofLib.Arm64.V4.arm64V4Arch then return none
    if !lm.consumeMData.isConstOf ``ProofLib.V4.LeakModel.erased then return none
    let opsW ← Lean.Meta.whnfR ops.consumeMData
    match opsW.getAppFnArgs with
    | (``List.nil, _) =>
      let some hK ← spqrSynthElimBupdFuel fuel (k.beta #[env]) | return none
      return some (Lean.mkAppN (Lean.mkConst ``ProofLib.Arm64.V4.Bridges.instElimBupd_wpOps_nil)
        #[arch, lm, envCtx, cfg, ab, onExit, env, k, hK])
    | (``List.cons, #[_, op, rest]) =>
      let opW ← Lean.Meta.whnfR op.consumeMData
      match opW.getAppFnArgs with
      | (``ProofLib.V4.Op.pure, #[pop, argVars]) =>
        let symAddrFn := Lean.mkApp2 (Lean.mkConst ``ProofLib.V4.V4Arch.symAddr) (Lean.mkConst ``AtomSep.SepProp) arch
        let tlsBaseFn := Lean.mkApp2 (Lean.mkConst ``ProofLib.V4.V4Arch.tlsBase) (Lean.mkConst ``AtomSep.SepProp) arch
        let argsVal := Lean.mkApp2 (Lean.mkConst ``ProofLib.V4.envGetList) env argVars
        let evalVal := Lean.mkAppN (Lean.mkConst ``ProofLib.V4.evalCorePureOp)
          #[Lean.mkApp symAddrFn envCtx, ab, Lean.mkApp tlsBaseFn cfg, pop, argsVal]
        let env' := Lean.mkApp3 (Lean.mkConst ``List.cons [0]) (Lean.mkConst ``ProofLib.V4.Val) evalVal env
        let restWp := Lean.mkAppN (Lean.mkConst ``ProofLib.V4.wpOps)
          #[Lean.mkConst ``AtomSep.SepProp, arch, lm, envCtx, cfg, ab, onExit, rest, env', k]
        let some hRest ← spqrSynthElimBupdFuel fuel restWp | return none
        return some (Lean.mkAppN (Lean.mkConst ``ProofLib.Arm64.V5.instElimBupdArm64BaseWpOpsPure)
          #[envCtx, cfg, ab, onExit, pop, argVars, rest, env, k, hRest])
      | (``ProofLib.V4.Op.undef, #[ty]) =>
        Lean.Meta.withLocalDeclD `_v (Lean.mkConst ``ProofLib.V4.Val) fun v => do
          let env' := Lean.mkApp3 (Lean.mkConst ``List.cons [0]) (Lean.mkConst ``ProofLib.V4.Val) v env
          let restWp := Lean.mkAppN (Lean.mkConst ``ProofLib.V4.wpOps)
            #[Lean.mkConst ``AtomSep.SepProp, arch, lm, envCtx, cfg, ab, onExit, rest, env', k]
          let some hRest ← spqrSynthElimBupdFuel fuel restWp | return none
          let hFun ← Lean.Meta.mkLambdaFVars #[v] hRest
          return some (Lean.mkAppN (Lean.mkConst ``ProofLib.Arm64.V5.instElimBupdArm64WpOpsUndef)
            #[envCtx, cfg, ab, onExit, ty, rest, env, k, hFun])
      | _ => return none
    | _ => return none
  | (``ProofLib.V4.wpTerm, #[propTy, arch, lm, envCtx, blkId, jump, post, tailPost, term, env]) =>
    if !lm.consumeMData.isConstOf ``ProofLib.V4.LeakModel.erased then return none
    let termW ← Lean.Meta.whnfR term.consumeMData
    match termW.getAppFnArgs with
    | (``ProofLib.V4.Term.br, #[tgt, argVars]) =>
      let argsExpr := Lean.mkApp2 (Lean.mkConst ``ProofLib.V4.envGetList) env argVars
      let some hJump ← spqrSynthElimBupdFuel fuel (jump.beta #[tgt, argsExpr]) | return none
      return some (Lean.mkAppN (Lean.mkConst ``ProofLib.Core.V5.instElimBupdWpTermBr)
        #[propTy, arch, envCtx, blkId, jump, post, tailPost, tgt, argVars, env, hJump])
    | (``ProofLib.V4.Term.condBr, #[condVar, tb, tArgs, eb, eArgs]) =>
      let tExpr := Lean.mkApp2 (Lean.mkConst ``ProofLib.V4.envGetList) env tArgs
      let eExpr := Lean.mkApp2 (Lean.mkConst ``ProofLib.V4.envGetList) env eArgs
      let some hT ← spqrSynthElimBupdFuel fuel (jump.beta #[tb, tExpr]) | return none
      let some hE ← spqrSynthElimBupdFuel fuel (jump.beta #[eb, eExpr]) | return none
      return some (Lean.mkAppN (Lean.mkConst ``ProofLib.Core.V5.instElimBupdWpTermCondBr)
        #[propTy, arch, envCtx, blkId, jump, post, tailPost, condVar, tb, tArgs, eb, eArgs, env, hT, hE])
    | (``ProofLib.V4.Term.ret, #[retVars]) =>
      let rExpr := Lean.mkApp2 (Lean.mkConst ``ProofLib.V4.envGetList) env retVars
      let some hPost ← spqrSynthElimBupdFuel fuel (post.beta #[rExpr]) | return none
      return some (Lean.mkAppN (Lean.mkConst ``ProofLib.Core.V5.instElimBupdWpTermRet)
        #[propTy, arch, envCtx, blkId, jump, post, tailPost, retVars, env, hPost])
    | _ => return none
  | (``ProofLib.V4.wpBlockTerm, #[_, arch, lm, envCtx, cfg, fnExpr, ab, post, tailPost, onExit, blkId, blkArgs]) =>
    if !arch.consumeMData.isAppOf ``ProofLib.Arm64.V4.arm64V4Arch then return none
    if !lm.consumeMData.isConstOf ``ProofLib.V4.LeakModel.erased then return none
    let fnW ← Lean.Meta.whnfR fnExpr.consumeMData
    let (``ProofLib.V4.L2.raiseFn, #[_, fn1Live, _]) := fnW.getAppFnArgs | return none
    let (fn1, deadIds) ← match fn1Live.consumeMData.getAppFnArgs with
      | (``markDeadFn, #[f1, dIds]) => pure (f1, dIds)
      | _ =>
        let fn1LiveW ← Lean.Meta.whnfR fn1Live.consumeMData
        let (``ProofLib.V4.V4Fn.mk, #[_, _, _, blocksLive]) := fn1LiveW.getAppFnArgs | return none
        let (_, #[_, _, fDead, _, blocks1]) := blocksLive.consumeMData.getAppFnArgs | return none
        let (_, #[dIds]) := fDead.consumeMData.getAppFnArgs | return none
        let (``ProofLib.V4.V4Fn.blocks, #[f1]) := blocks1.consumeMData.getAppFnArgs | return none
        pure (f1, dIds)
    let some (b2, hBlk) ← spqrFastBlockEq? fn1 deadIds blkId | return none
    let valTy := Lean.mkConst ``ProofLib.V4.Val
    let listValTy := Lean.mkApp (Lean.mkConst ``List [0]) valTy
    let revArgs := Lean.mkApp2 (Lean.mkConst ``List.reverse [0]) valTy blkArgs
    let jumpFn := Lean.mkAppN (Lean.mkConst ``ProofLib.V4.wpBlockTerm)
      #[Lean.mkConst ``AtomSep.SepProp, arch, lm, envCtx, cfg, fnExpr, ab, post, tailPost, onExit]
    let b2W ← Lean.Meta.whnfR b2
    let (``ProofLib.V4.V4Block.mk, #[_, ops2, term2]) := b2W.getAppFnArgs | return none
    let kExpr := Lean.Expr.lam `env' listValTy
      (Lean.mkAppN (Lean.mkConst ``ProofLib.V4.wpTerm)
        #[Lean.mkConst ``AtomSep.SepProp, arch, lm, envCtx, blkId, jumpFn, post, tailPost, term2, Lean.Expr.bvar 0]) .default
    let bodyWp := Lean.mkAppN (Lean.mkConst ``ProofLib.V4.wpOps)
      #[Lean.mkConst ``AtomSep.SepProp, arch, lm, envCtx, cfg, ab, onExit, ops2, revArgs, kExpr]
    let some hOps ← spqrSynthElimBupdFuel (fuel - 1) bodyWp | return none
    return some (Lean.mkAppN (Lean.mkConst ``LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs.v5_elimBupd_wpBlockTerm_of_blk)
      #[envCtx, cfg, fnExpr, ab, post, tailPost, onExit, blkId, blkArgs, b2, hBlk, hOps])
  | _ => return none

local macro "orig_v5_reclaim " "[" names:ident* "]" " => " out:ident : tactic =>
  `(tactic| v5_reclaim [$names*] => $out)

local syntax (priority := high) "v5_bupd_goal" : tactic
local syntax (priority := high) "v5_reclaim " "[" ident* "]" " => " ident : tactic

local elab_rules : tactic
  | `(tactic| v5_bupd_goal) => do
    let g ← Lean.Elab.Tactic.getMainGoal
    let g' ← g.withContext do
      let ty ← Lean.instantiateMVars (← g.getType)
      let (``AtomSep.IPM.EnvsEntails, #[propTy, inst, Δp, Δs, Q]) := ty.consumeMData.getAppFnArgs
        | throwError "v5_bupd_goal: not an IPM goal"
      let ops ← AtomSep.IPM.Engine.findIpmOpsForProp? propTy
      let ctx : AtomSep.IPM.Engine.IpmCtx := { propTy, inst, ops }
      let some hElim ← spqrSynthElimBupdFuel 6 Q
        | throwError "v5_bupd_goal: failed to synthesize ElimBupd for goal {Q}"
      let bupdQ := Lean.mkApp (Lean.mkConst ``AtomSep.bupd) Q
      let nextMv ← Lean.Meta.mkFreshExprMVar (ctx.mkEnvsEntails Δp Δs bupdQ)
      g.assign (Lean.mkAppN (Lean.mkConst ``LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs.v5_goal_intro_bupd)
        #[Δp, Δs, Q, hElim, nextMv])
      return nextMv.mvarId!
    Lean.Elab.Tactic.replaceMainGoal [g']
  | `(tactic| v5_reclaim [$names*] => $out) => do
    let g ← Lean.Elab.Tactic.getMainGoal
    let needWrap ← g.withContext do
      let ty ← Lean.instantiateMVars (← g.getType)
      let (``AtomSep.IPM.EnvsEntails, #[_, _, _, _, Q]) := ty.consumeMData.getAppFnArgs | return false
      let q := Q.consumeMData
      if q.isAppOf ``AtomSep.bupd then return false
      return (q.isAppOf ``SWP || q.isAppOf ``ProofLib.V4.wpBlockTerm ||
              q.isAppOf ``ProofLib.V4.wpOps || q.isAppOf ``ProofLib.V4.wpTerm)
    if needWrap then
      Lean.Elab.Tactic.evalTactic (← `(tactic| (v5_bupd_goal; orig_v5_reclaim [$names*] => $out; ipm goal apply by (AtomSep.bupd_intro _))))
    else
      Lean.Elab.Tactic.evalTactic (← `(tactic| orig_v5_reclaim [$names*] => $out))

local macro (priority := high) "v5_bupd_with " t:tactic : tactic =>
  `(tactic| (v5_bupd_goal; $t; ipm goal apply by (AtomSep.bupd_intro _)))

local elab "spqr_blk_eq%" bid:num : term => do
  let fn1 := Lean.mkConst ``GeneratedLean.VDec.SpqrV5StatesFromPbDecomp.spqrStatesFromPb_l1
  let deadIds := Lean.mkConst ``LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs.spqrStatesFromPbDeadIds
  let some (_, hBlk) ← spqrFastBlockEq? fn1 deadIds (Lean.mkNatLit bid.getNat)
    | throwError "spqr_blk_eq%: failed for block {bid.getNat}"
  return hBlk

local syntax (priority := high) "v5_enter" : tactic

local elab_rules : tactic
  | `(tactic| v5_enter) => do
    let g ← Lean.Elab.Tactic.getMainGoal
    let g' ← g.withContext do
      let ty ← Lean.instantiateMVars (← g.getType)
      let (``AtomSep.IPM.EnvsEntails, #[propTy, inst, Δp, Δs, Q0]) := ty.consumeMData.getAppFnArgs
        | throwError "v5_enter: goal is not an IPM EnvsEntails"
      let ops ← AtomSep.IPM.Engine.findIpmOpsForProp? propTy
      let ctx : AtomSep.IPM.Engine.IpmCtx := { propTy, inst, ops }
      let q0 := Q0.consumeMData
      let Q ← if q0.isAppOf ``LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs.SWP then
        match ← Lean.Meta.unfoldDefinition? q0 with | some q' => pure q' | none => Lean.Meta.whnfR q0
      else Lean.Meta.whnfR q0
      let (``ProofLib.V4.wpBlockTerm, #[_, arch, lm, envCtx, cfg, fnExpr, ab, post, tailPost, onExit, blkId, blkArgs]) :=
        Q.getAppFnArgs | throwError "v5_enter: target is not wpBlockTerm / SWP"
      let fnW ← Lean.Meta.whnfR fnExpr.consumeMData
      let (``ProofLib.V4.L2.raiseFn, #[_, fn1Live, _]) := fnW.getAppFnArgs
        | throwError "v5_enter: fn is not raiseFn"
      let (fn1, deadIds) ← match fn1Live.consumeMData.getAppFnArgs with
        | (``markDeadFn, #[f1, dIds]) => pure (f1, dIds)
        | _ =>
          let fn1LiveW ← Lean.Meta.whnfR fn1Live.consumeMData
          let (``ProofLib.V4.V4Fn.mk, #[_, _, _, blocksLive]) := fn1LiveW.getAppFnArgs
            | throwError "v5_enter: expected markDeadFn"
          let (_, #[_, _, fDead, _, blocks1]) := blocksLive.consumeMData.getAppFnArgs
            | throwError "v5_enter: expected mapIdxFast"
          let (_, #[dIds]) := fDead.consumeMData.getAppFnArgs
            | throwError "v5_enter: expected markDeadBlock"
          let (``ProofLib.V4.V4Fn.blocks, #[f1]) := blocks1.consumeMData.getAppFnArgs
            | throwError "v5_enter: expected fn1.blocks"
          pure (f1, dIds)
      let some (b2, hBlk) ← spqrFastBlockEq? fn1 deadIds blkId
        | throwError "v5_enter: linear L2 reduction failed"
      let b2W ← Lean.Meta.whnfR b2
      let (``ProofLib.V4.V4Block.mk, #[_, ops2, term2]) := b2W.getAppFnArgs
        | throwError "v5_enter: raiseBlock did not reduce to V4Block.mk"
      let valTy := Lean.mkConst ``ProofLib.V4.Val
      let env0 := match spqrValListToList blkArgs with
        | some xs => xs.reverse.foldr (fun x acc => Lean.mkApp3 (Lean.mkConst ``List.cons [0]) valTy x acc)
            (Lean.mkApp (Lean.mkConst ``List.nil [0]) valTy)
        | none => Lean.mkApp2 (Lean.mkConst ``List.reverse [0]) valTy blkArgs
      let hRev ← Lean.Meta.mkEqRefl env0
      let listValTy := Lean.mkApp (Lean.mkConst ``List [0]) valTy
      let jumpFn := Lean.mkAppN (Lean.mkConst ``ProofLib.V4.wpBlockTerm)
        #[Lean.mkConst ``AtomSep.SepProp, arch, lm, envCtx, cfg, fnExpr, ab, post, tailPost, onExit]
      let kExpr := Lean.Expr.lam `env' listValTy
        (Lean.mkAppN (Lean.mkConst ``ProofLib.V4.wpTerm)
          #[Lean.mkConst ``AtomSep.SepProp, arch, lm, envCtx, blkId, jumpFn, post, tailPost, term2, Lean.Expr.bvar 0]) .default
      let bodyWp := Lean.mkAppN (Lean.mkConst ``ProofLib.V4.wpOps)
        #[Lean.mkConst ``AtomSep.SepProp, arch, lm, envCtx, cfg, ab, onExit, ops2, env0, kExpr]
      let nextMv ← Lean.Meta.mkFreshExprMVar (ctx.mkEnvsEntails Δp Δs bodyWp)
      let pf := Lean.mkAppN (Lean.mkConst ``LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs.v5_enter_envs)
        #[envCtx, cfg, ab, onExit, Δp, Δs, fnExpr, post, tailPost, blkId, blkArgs, env0, b2, hBlk, hRev, nextMv]
      g.assign pf
      return nextMv.mvarId!
    Lean.Elab.Tactic.replaceMainGoal [g']

local macro (priority := high) "v5_auto_ops" : tactic => `(tactic| (v5_enter; v5_auto_steps))
local macro (priority := high) "v5_step_jmp" : tactic => `(tactic| (v5_enter; v5_auto_steps; v5_jump_fast))

private theorem spqrV5EpBlocks : StatesV5EpBlocks spqrV5Fn :=
  { h0 := spqr_blk_eq% 0
    h1 := spqr_blk_eq% 1
    h2 := spqr_blk_eq% 2
    h301 := spqr_blk_eq% 301
    h429 := spqr_blk_eq% 429
    h430 := spqr_blk_eq% 430
    h441 := spqr_blk_eq% 441
    h442 := spqr_blk_eq% 442 }

private theorem states_from_pb_v5_bridge
    {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (hpl : SpqrStatesFromPbPlacement pl)
    (pbPtr sretPtr : BitVec 64) (pb : V1State) (physAvail slotsAvail : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl)
    (hBody : ∀ (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) spqrV5Fn)
        (x1 x2 x3 x4 x5 x6 : BitVec 64) (v0 v1 v2 v3 v4 : BitVec 128),
      c.pb = pb →
      (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗
        sretInitOwn (F := F) c.sretPtr c.pb ∗ V1StatePBOwn m.Block c.pbPtr .full c.pb ∗
        m.Heap c.physAvail c.slotsAvail) ⊢
      SWP c 0 [.int .w64 c.sretPtr, .int .w64 c.pbPtr,
        .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4, .int .w64 x5, .int .w64 x6,
        .v128 v0, .v128 v1, .v128 v2, .v128 v3, .v128 v4]) :
    AbiCallOk onExit (pl.atomAddr statesFromPbAtom.id) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
        (statesFromPbStackNeed deps)) := by
  have hcode_ct1 : ctx ⊢ AtomSep.ObjLink.CodeAtomLoaded ct1SentFromPbAtom pl :=
    hctx.trans (by dsimp only [SpqrStatesFromPbCodeCtx]; exact AtomSep.sepConj_elim_left _ _)
  have hcode_ek : ctx ⊢ AtomSep.ObjLink.CodeAtomLoaded ekSentCt1RecvFromPbAtom pl :=
    hctx.trans (by dsimp only [SpqrStatesFromPbCodeCtx]; exact (AtomSep.sepConj_elim_right _ _).trans (AtomSep.sepConj_elim_left _ _))
  have hcode_main : ctx ⊢ AtomSep.ObjLink.CodeAtomLoaded statesFromPbAtom pl :=
    hctx.trans (by dsimp only [SpqrStatesFromPbCodeCtx]; exact (AtomSep.sepConj_elim_right _ _).trans ((AtomSep.sepConj_elim_right _ _).trans (AtomSep.sepConj_elim_left _ _)))
  exact spqrStatesFromPb_v5_ctx_sound deps hpl hcode_main hcode_ct1 hcode_ek
    spqrStatesFromPb_ccTable spqrStatesFromPb_hints spqrStatesFromPb_l1
    spqrStatesFromPb_atom_ok (by decide +kernel)
    (by decide +kernel) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by decide +kernel) rfl rfl rfl rfl rfl rfl rfl rfl
    spqrV5EpBlocks pbPtr sretPtr pb physAvail slotsAvail hmax_or hBody

private theorem ctx_ro_jt {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl) :
    ctx ⊢ AtomSep.ObjLink.RODataAtomLoaded statesFromPbJtAtom pl :=
  hctx.trans (by
    dsimp only [SpqrStatesFromPbCodeCtx]
    exact (AtomSep.sepConj_elim_right _ _).trans
      ((AtomSep.sepConj_elim_right _ _).trans (AtomSep.sepConj_elim_right _ _)))

local macro "v5_call_drop_enc " m:term "," ptr:term "," epb:term "," pa:term "," sa:term ","
    hproto:ident "," hheap:ident "," hbnd:term "," pa':ident "," hpa':ident "," hu:ident : tactic =>
  `(tactic| (
    ipm goal apply by (wpOps_call_ipm (sym := 9) (cc := 5)
      (spec := dropGlueV5Spec $m $ptr 0x38 (ProtoPolyEncoderOwn ($m).Block $ptr .full $epb) $pa $sa)
      ⟨$ptr, $epb, $pa, $sa, rfl⟩)
    ipm goal split left [$hproto:ident, $hheap:ident]
    · dsimp only [dropGlueV5Spec, v5A64, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
      ipm goal split left []
      · ipm goal pure; exact ⟨by dsimp only [StatesV5Ctx.a0]; bv_omega, $hbnd⟩
      · ipm frame!
    ipm intro pure _rets, _hPost
    dsimp only [dropGlueV5Spec]
    ipm have [pure _hrets, ⟨pure $pa':ident, pure $hpa':ident, $hu:ident, $hheap:ident⟩] from hyp _hPost
    subst _hrets
    dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]))

local macro "v5_call_drop_pb_ct1ek " m:term "," ptr:term "," u:term "," pa:term "," sa:term ","
    hown:ident "," hheap:ident "," hbnd:term "," pa':ident "," hpa':ident "," hu:ident : tactic =>
  `(tactic| (
    ipm goal apply by (wpOps_call_ipm (sym := 6) (cc := 5)
      (spec := dropGlueV5Spec $m $ptr 0x80 (UnchunkedCt1SentEkReceivedPBOwn ($m).Block $ptr .full $u) $pa $sa)
      ⟨$ptr, $u, $pa, $sa, rfl⟩)
    ipm goal split left [$hown:ident, $hheap:ident]
    · dsimp only [dropGlueV5Spec, v5A64, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
      ipm goal split left []
      · ipm goal pure; exact ⟨by dsimp only [StatesV5Ctx.a0]; bv_omega, $hbnd⟩
      · ipm frame!
    ipm intro pure _rets, _hPost
    dsimp only [dropGlueV5Spec]
    ipm have [pure _hrets, ⟨pure $pa':ident, pure $hpa':ident, $hu:ident, $hheap:ident⟩] from hyp _hPost
    subst _hrets
    dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]))

local macro "v5_call_poly_enc " m:term "," outPtr:term "," pbPtr:term "," epb:term "," res:term ","
    pa:term "," sa:term "," pNeed:term "," sNeed:term ","
    houtU:ident "," hproto:ident "," hheap:ident "," hresOk:term "," houtB:term "," hpbB:term ","
    hpaGe:term "," hsaGe:term ","
    pa':ident "," sa':ident "," hpa':ident "," hout:ident "," hpbU:ident : tactic =>
  `(tactic| (
    ipm goal apply by (wpOps_call_ipm (sym := 8) (cc := 6)
      (spec := polyEncFromPbV5Spec $m $outPtr $pbPtr $epb $res $pa $sa $pNeed $sNeed)
      ⟨$outPtr, $pbPtr, $epb, $res, $pa, $sa, rfl⟩)
    ipm goal split left [$houtU:ident, $hproto:ident, $hheap:ident]
    · dsimp only [polyEncFromPbV5Spec, v5A64, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
      ipm goal apply by (AtomSep.bupd_intro _)
      ipm goal split left []
      · ipm goal pure
        exact ⟨by dsimp only [StatesV5Ctx.a0]; bv_omega, by dsimp only [StatesV5Ctx.a0]; bv_omega,
          $hresOk, $houtB, $hpbB, $hpaGe, $hsaGe⟩
      · ipm frame!
    ipm intro pure _rets, _hPost
    dsimp only [polyEncFromPbV5Spec]
    ipm have [pure _hrets, ⟨pure $pa':ident, pure $sa':ident, pure $hpa':ident, $hout:ident, $hpbU:ident, $hheap:ident⟩] from hyp _hPost
    subst _hrets
    dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]))

private theorem merge_10x16_v2 (dst : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 160) :
    (ptsTo dst .full (leBytes128 (word128OfBytesLE (readSlice bs 0 16) 0)) ∗
      ptsTo (dst + 16#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 16 16) 0)) ∗
      ptsTo (dst + 32#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 32 16) 0)) ∗
      ptsTo (dst + 48#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 48 16) 0)) ∗
      ptsTo (dst + 64#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 64 16) 0)) ∗
      ptsTo (dst + 80#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 80 16) 0)) ∗
      ptsTo (dst + 96#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 96 16) 0)) ∗
      ptsTo (dst + 112#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 112 16) 0)) ∗
      ptsTo (dst + 128#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 128 16) 0)) ∗
      ptsTo (dst + 144#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 144 16) 0))) ⊢
      ptsTo dst .full bs := by
  have hq := ptsToQChunks_entails dst bs 0 10 (by decide) (by omega)
  simp only [ptsToQChunks, BitVec.add_zero, Nat.reduceAdd] at hq
  rw [show readSlice bs 0 160 = bs by unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h)]] at hq
  exact hq

private theorem pack_uc128_copy_v2 (dst : BitVec 64) (u128 u24 : List (BitVec 8))
    (h128 : u128.length = 128) (hu24 : u24.length = 24) :
    (ptsTo dst .full (leBytes64 (word64OfBytesLE (readSlice u128 0 8) 0)) ∗
      ptsTo (dst + 8#64) .full
        (writeSlice
          (writeSlice
            (writeSlice u24 0 [(readSlice (u128.drop 8) 0 1).headD 0#8])
            1 (leBytes128 (word128OfBytesLE (readSlice u128 9 16) 0)))
          16 (leBytes64 (word64OfBytesLE (readSlice u128 24 8) 0))) ∗
      ptsTo (dst + 32#64) .full (leBytes128 (word128OfBytesLE (readSlice u128 32 16) 0)) ∗
      ptsTo (dst + 48#64) .full (leBytes128 (word128OfBytesLE (readSlice u128 48 16) 0)) ∗
      ptsTo (dst + 64#64) .full (leBytes128 (word128OfBytesLE (readSlice u128 64 16) 0)) ∗
      ptsTo (dst + 80#64) .full (leBytes128 (word128OfBytesLE (readSlice u128 80 16) 0)) ∗
      ptsTo (dst + 96#64) .full (leBytes128 (word128OfBytesLE (readSlice u128 96 16) 0)) ∗
      ptsTo (dst + 112#64) .full (leBytes128 (word128OfBytesLE (readSlice u128 112 16) 0))) ⊢
      ptsTo dst .full u128 := by
  have hd8_len : (u128.drop 8).length = 120 := by simp [h128]
  have hs1 : readSlice u128 9 16 = readSlice (u128.drop 8) 1 16 := by unfold readSlice; rw [List.drop_drop]
  have hs16 : readSlice u128 24 8 = readSlice (u128.drop 8) 16 8 := by unfold readSlice; rw [List.drop_drop]
  have h24 : writeSlice
      (writeSlice (writeSlice u24 0 [(readSlice (u128.drop 8) 0 1).headD 0#8])
        1 (leBytes128 (word128OfBytesLE (readSlice u128 9 16) 0)))
      16 (leBytes64 (word64OfBytesLE (readSlice u128 24 8) 0)) = readSlice u128 8 24 := by
    rw [headD_readSlice1_eq_trunc8 (u128.drop 8) (by omega), hs1, hs16,
      copy24_b1_q16_u8 u24 (u128.drop 8) hu24 (by omega)]; rfl
  have hq := ptsToQChunks_entails dst u128 32 6 (by decide) (by omega)
  simp only [ptsToQChunks, Nat.reduceAdd] at hq
  rw [leBytes64_word64_readSlice8 u128 0 (by omega), h24]
  ipm enter as [h0, [h8, h32]]
  ipm have h32P consuming [h32] by hq
  have m1 := merge_pts_off (base := dst) (o1 := 8) (o2 := 32) (n1 := 24) (n2 := 96)
    (readSlice u128 8 24) (readSlice u128 32 96) (readSlice_length (by omega)) (readSlice_length (by omega))
  have m0 := merge_pts_off (base := dst) (o1 := 0) (o2 := 8) (n1 := 8) (n2 := 120)
    (readSlice u128 0 8) (readSlice u128 8 120) (readSlice_length (by omega)) (readSlice_length (by omega))
  rw [readSlice_adj_append u128 8 24 96 (by omega)] at m1
  rw [BitVec.add_zero, readSlice_adj_append u128 0 8 120 (by omega),
    show readSlice u128 0 128 = u128 by unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h128)]] at m0
  ipm have h8P consuming [h8, h32P] by (Entails.of_eq m1)
  ipm have hall consuming [h0, h8P] by (Entails.of_eq m0)
  ipm goal exact hall

/-! ## 1. Arm 1: `KeysSampled` (`B49`, 52 blocks) -/

section Arm1

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) spqrV5Fn)

private abbrev Arm1UcSpec (m : MallocngIface onExit pl) (v : V1State.Chunked.KeysSampled)
    (u104 : List (BitVec 8)) (ucHeap : SepProp) : Prop :=
  u104.length = 104 ∧
    (match v.uc with
     | none => word64OfBytesLE (readSlice u104 0 8) 0 = vecNoneNicheWord ∧ ucHeap = emp
     | some u => ∃ (cEk cDk : Nat) (bEk bDk : BitVec 64),
         VecProps bEk u.ek cEk ∧ VecProps bDk u.dk cDk ∧
         word64OfBytesLE (readSlice u104 0 8) 0 = BitVec.ofNat 64 cEk ∧
         word64OfBytesLE (readSlice u104 8 8) 0 = bEk ∧
         word64OfBytesLE (readSlice u104 16 8) 0 = BitVec.ofNat 64 u.ek.length ∧
         word64OfBytesLE (readSlice u104 24 8) 0 = BitVec.ofNat 64 cDk ∧
         word64OfBytesLE (readSlice u104 32 8) 0 = bDk ∧
         word64OfBytesLE (readSlice u104 40 8) 0 = BitVec.ofNat 64 u.dk.length ∧
         word64OfBytesLE (readSlice u104 96 8) 0 = u.epoch ∧
         (match u.auth with
          | none => word64OfBytesLE (readSlice u104 48 8) 0 = vecNoneNicheWord ∧
              ucHeap = (IteBuf m bEk u.ek cEk ∗ IteBuf m bDk u.dk cDk)
          | some a => ∃ (cRk cMk : Nat) (bRk bMk : BitVec 64),
              VecProps bRk a.rootKey cRk ∧ VecProps bMk a.macKey cMk ∧
              word64OfBytesLE (readSlice u104 48 8) 0 = BitVec.ofNat 64 cRk ∧
              word64OfBytesLE (readSlice u104 56 8) 0 = bRk ∧
              word64OfBytesLE (readSlice u104 64 8) 0 = BitVec.ofNat 64 a.rootKey.length ∧
              word64OfBytesLE (readSlice u104 72 8) 0 = BitVec.ofNat 64 cMk ∧
              word64OfBytesLE (readSlice u104 80 8) 0 = bMk ∧
              word64OfBytesLE (readSlice u104 88 8) 0 = BitVec.ofNat 64 a.macKey.length ∧
              ucHeap = ((IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk) ∗
                IteBuf m bEk u.ek cEk ∗ IteBuf m bDk u.dk cDk)))

private theorem arm1_flatten_uc (v : V1State.Chunked.KeysSampled) :
    OptUnchunkedHeaderSentPBOwn m.Block (c.pbPtr + 8#64) .full v.uc ⊢
      ∃ₛ u104 : List (BitVec 8), ∃ₛ ucHeap : SepProp,
        ⌜Arm1UcSpec m v u104 ucHeap⌝ ∗ ptsTo (c.pbPtr + 8#64) .full u104 ∗ ucHeap := by
  cases huc : v.uc with
  | none =>
    dsimp only [OptUnchunkedHeaderSentPBOwn]; ipm enter as ⟨pure t96, pure ht, hn, htP⟩
    ipm goal exists (leBytes64 vecNoneNicheWord ++ t96); ipm goal exists emp; ipm goal split left []
    · ipm goal pure; dsimp only [Arm1UcSpec]; simp only [huc]
      exact ⟨by simp [ht.2], word64_readSlice_0_leBytes64 _ _, trivial⟩
    · have hm := merge_pts_off (base := c.pbPtr) (o1 := 8) (o2 := 16) (n1 := 8) (n2 := 96)
        (leBytes64 vecNoneNicheWord) t96 (leBytes64_length _) ht.2
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hm ⊢
      ipm have hall consuming [hn, htP] by (Entails.of_eq hm); ipm frame!
  | some u =>
    dsimp only [OptUnchunkedHeaderSentPBOwn, UnchunkedHeaderSentPBOwn]
    ipm enter as [pure _huB, [hek, [hdk, [hauth, hepoch]]]]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at *
    ipm have ⟨pure ek24, pure cEk, pure bEk, pure hekP, hekP, hekB⟩ consuming [hek] by
      (v2_flatten_byteVec24 m (c.pbPtr + 8#64) u.ek)
    ipm have ⟨pure dk24, pure cDk, pure bDk, pure hdkP, hdkP, hdkB⟩ consuming [hdk] by
      (v2_flatten_byteVec24 m (c.pbPtr + 32#64) u.dk)
    ipm have ⟨pure a48, pure aH, pure haP, haP, haB⟩ consuming [hauth] by
      (v2_flatten_optAuth48 m (c.pbPtr + 56#64) u.auth)
    rcases hekP with ⟨hek24, vek, _, hek0, hek8, hek16⟩
    rcases hdkP with ⟨hdk24, vdk, _, hdk0, hdk8, hdk16⟩
    rcases haP with ⟨ha48, haSpec⟩
    set u104 := ek24 ++ dk24 ++ a48 ++ leBytes64 u.epoch
    have h104 : u104.length = 104 := by simp [u104, hek24, hdk24, ha48]
    have hmerg : (ptsTo (c.pbPtr + 8#64) .full ek24 ∗ ptsTo (c.pbPtr + 32#64) .full dk24 ∗
        ptsTo (c.pbPtr + 56#64) .full a48 ∗ ptsTo (c.pbPtr + 104#64) .full (leBytes64 u.epoch)) =
        ptsTo (c.pbPtr + 8#64) .full u104 := by
      rw [merge_pts_off (base := c.pbPtr) (o1 := 56) (o2 := 104) (n1 := 48) (n2 := 8)
            a48 _ ha48 (leBytes64_length _),
          merge_pts_off (base := c.pbPtr) (o1 := 32) (o2 := 56) (n1 := 24) (n2 := 56)
            dk24 _ hdk24 (by simp [ha48]),
          merge_pts_off (base := c.pbPtr) (o1 := 8) (o2 := 32) (n1 := 24) (n2 := 80)
            ek24 _ hek24 (by simp [hdk24, ha48])]
      simp only [u104, List.append_assoc]
    have hek_r (o : Nat) (ho : o + 8 ≤ 24) : readSlice u104 o 8 = readSlice ek24 o 8 := by
      dsimp only [u104]; simp only [List.append_assoc]; rw [readSlice_append_left (by omega)]
    have hdk_r (o : Nat) (ho : o + 8 ≤ 24) : readSlice u104 (24 + o) 8 = readSlice dk24 o 8 := by
      dsimp only [u104]
      rw [List.append_assoc, List.append_assoc, readSlice_append_right (by omega), hek24,
        show 24 + o - 24 = o by omega, readSlice_append_left (by omega)]
    have ha_r (o : Nat) (ho : o + 8 ≤ 48) : readSlice u104 (48 + o) 8 = readSlice a48 o 8 := by
      dsimp only [u104]
      rw [readSlice_append_left (by simp [hek24, hdk24, ha48]; omega),
        readSlice_append_right (by simp [hek24, hdk24]),
        show (ek24 ++ dk24).length = 48 by simp [hek24, hdk24], show 48 + o - 48 = o by omega]
    have hep : word64OfBytesLE (readSlice u104 96 8) 0 = u.epoch := by
      dsimp only [u104]
      rw [word64_readSlice_append_right (by simp [hek24, hdk24, ha48]),
        show (ek24 ++ dk24 ++ a48).length = 96 by simp [hek24, hdk24, ha48], Nat.sub_self]
      exact word64_readSlice_leBytes64_exact _
    ipm have hall consuming [hekP, hdkP, haP, hepoch] by (Entails.of_eq hmerg)
    cases hau : u.auth with
    | none =>
      simp only [OptAuthFlatSpec, hau] at haSpec; rcases haSpec with ⟨hw48, rfl⟩
      ipm goal exists u104; ipm goal exists (IteBuf m bEk u.ek cEk ∗ IteBuf m bDk u.dk cDk); ipm goal split left []
      · ipm goal pure; dsimp only [Arm1UcSpec]; simp only [huc, hau]
        exact ⟨h104, cEk, cDk, bEk, bDk, vek, vdk,
          by rw [hek_r 0 (by decide)]; exact hek0, by rw [hek_r 8 (by decide)]; exact hek8,
          by rw [hek_r 16 (by decide)]; exact hek16, by rw [hdk_r 0 (by decide)]; exact hdk0,
          by rw [hdk_r 8 (by decide)]; exact hdk8, by rw [hdk_r 16 (by decide)]; exact hdk16,
          hep, by rw [ha_r 0 (by decide)]; exact hw48, rfl⟩
      · ipm frame!
    | some a =>
      simp only [OptAuthFlatSpec, hau] at haSpec
      rcases haSpec with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hrc, hrb, hrl, hmc, hmb, hml, rfl⟩
      ipm goal exists u104
      ipm goal exists ((IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk) ∗
        IteBuf m bEk u.ek cEk ∗ IteBuf m bDk u.dk cDk)
      ipm goal split left []
      · ipm goal pure; dsimp only [Arm1UcSpec]; simp only [huc, hau]
        exact ⟨h104, cEk, cDk, bEk, bDk, vek, vdk,
          by rw [hek_r 0 (by decide)]; exact hek0, by rw [hek_r 8 (by decide)]; exact hek8,
          by rw [hek_r 16 (by decide)]; exact hek16, by rw [hdk_r 0 (by decide)]; exact hdk0,
          by rw [hdk_r 8 (by decide)]; exact hdk8, by rw [hdk_r 16 (by decide)]; exact hdk16,
          hep, cRk, cMk, bRk, bMk, vrk, vmk,
          by rw [ha_r 0 (by decide)]; exact hrc, by rw [ha_r 8 (by decide)]; exact hrb,
          by rw [ha_r 16 (by decide)]; exact hrl, by rw [ha_r 24 (by decide)]; exact hmc,
          by rw [ha_r 32 (by decide)]; exact hmb, by rw [ha_r 40 (by decide)]; exact hml, rfl⟩
      · ipm frame!

private theorem val_eq_int64 {v : Val} (h : v.ty = .int .w64) : ∃ x : BitVec 64, v = .int .w64 x := by
  cases v with
  | int w x => cases w <;> simp [Val.ty] at h; exact ⟨x, rfl⟩
  | _ => simp [Val.ty] at h

private theorem add1_ofNat64_beq_zero_false {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n + 1#64 == 0#64) = false := by
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_add] at this; omega

private theorem ofNat64_ne_beq_false {n k : Nat} (hn : n < 2 ^ 63) (hk : k < 2 ^ 63) (hne : n ≠ k) :
    (BitVec.ofNat 64 n != BitVec.ofNat 64 k) = true := by
  simp only [bne_iff_ne, ne_eq]
  intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega

private theorem v5_reclaim_bupd_done {P : SepProp} :
    AtomSep.IPM.EnvsEntails (L := AtomSep.IPM.instIpmLogicAtomSep)
      .empty (.node .empty (.leaf "out" P)) (|==> P) := by
  change (AtomSep.pers AtomSep.emp ∗ (AtomSep.emp ∗ P)) ⊢ |==> P
  rw [AtomSep.pers_emp, AtomSep.emp_sepConj, AtomSep.emp_sepConj]
  exact AtomSep.bupd_intro P

private theorem bvInsertBits_8_56_0_trunc8 (w : BitVec 64) :
    (ProofLib.V4.bvInsertBits 8 56 0#64 w).truncate 8 = 0#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ProofLib.V4.bvInsertBits, BitVec.truncate, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero,
    hi, decide_true, Bool.true_and, Bool.false_and, Bool.false_or]
  simp

private theorem bvInsertBits_lsr8_reassemble (w : BitVec 64) :
    ProofLib.V4.bvInsertBits 8 56 (BitVec.zeroExtend 64 (w.truncate 32)) (w >>> 8) = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ProofLib.V4.bvInsertBits, BitVec.zeroExtend, BitVec.truncate,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · have h32 : i < 32 := by omega
    simp [h8, h32]
  · have hadd : 8 + (i - 8) = i := by omega
    have hmask : (72057594037927935#64).getLsbD (i - 8) = true := by
      have : (72057594037927935#64) = BitVec.allOnes 64 >>> 8 := by decide
      rw [this, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]; simp; omega
    simp [h8, hadd, hmask]

private theorem arm1_err_276 (x22 x8 x26 : BitVec 64) (pa sa : Nat)
    (he : c.errOk .stateDecode pa sa) (hx26 : x26.truncate 8 = 0#8) :
    (ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 276 [.int .w64 x8, .int .w64 c.sretPtr, .int .w64 x22, .int .w64 x26] := by
  ipm enter as [h8, hsretU, hpb, hheap, ha0, ha1]
  dsimp only [sretInitOwn]; rw [he.1]
  ipm have [hs20, ⟨pure tail, pure htl, hsTail⟩] from hyp hsretU
  v5_split_u hs20, c.sretPtr, [8, 8, 8, 8] => [hs0, [hs8, [hs10, hs18]]]
  v5_step_jmp
  v5_step_jmp
  ipm have herrO consuming [hs8, hs10, hs18] by (pack_err_3u64_sd_p c.sretPtr x26 x22 x8 c.hsret hx26)
  ipm goal apply by (wp_err_441 c .stateDecode tail pa sa he.1 htl he.2.1 he.2.2)
  ipm frame!

private theorem arm1_err_169 (optEnc : Option PolynomialEncoder) (encCap x22 x26 : BitVec 64)
    (enc48 : List (BitVec 8)) (pa sa : Nat) (h48 : enc48.length = 48)
    (he : c.errOk .stateDecode pa sa) (hx26 : x26.truncate 8 = 0#8) :
    (c.base pa sa ∗ ptsToUninit c.a0 1504 ∗ W0 c.a0 1504 encCap ∗ P0 c.a0 1512 enc48 ∗
      U0 c.a0 1560 752 ∗ ptsToUninit c.a1 8 ∗ OptEncHeap m.Block optEnc encCap enc48) ⊢
      SWP c 169 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 x22, .int .w64 x26] := by
  dsimp only [W0, P0, U0]
  ipm enter as [[pers hctx, [h8, [hsretU, [hpb, hheap]]]], hg0, h1504, h1512, hg1560, ha1, hencH]
  have h171 : ∀ (pa' : Nat), pa ≤ pa' →
      (ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        ptsToUninit c.pbPtr 0xe0 ∗ m.Heap pa' sa ∗
        ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 171 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 x22, .int .w64 x26] := by
    intro pa' hpa'
    ipm enter as [h8, hsretU, hpb, hheap, ha0, ha1]
    v5_auto_ops
    ipm update exists b8, [pure hb8, ha1] from hyp ha1
    rw [leBytes64_word64_exact b8 hb8]
    v5_auto_steps; v5_jump_fast
    dsimp only [sretInitOwn]; rw [he.1]
    ipm have [hs20, ⟨pure tail, pure htl, hsTail⟩] from hyp hsretU
    v5_split_u hs20, c.sretPtr, [8, 8, 8, 8] => [hs0, [hs8, [hs10, hs18]]]
    v5_step_jmp
    v5_step_jmp
    v5_reclaim [ha1] => ha1u
    ipm have herrO consuming [hs8, hs10, hs18] by
      (pack_err_3u64_sd_p c.sretPtr x26 x22 (word64OfBytesLE b8 0) c.hsret hx26)
    ipm goal apply by (wp_err_441 c .stateDecode tail pa' sa he.1 htl (by have := he.2.1; omega) he.2.2)
    ipm frame!
  v5_auto_ops
  cases optEnc with
  | none =>
    dsimp only [OptEncHeap]; ipm have pure hnone from hyp hencH; rw [hnone]; v5_br_t
    v5_reclaim [hg0 h1504 h1512 hg1560] => ha0
    ipm goal apply by (h171 pa (Nat.le_refl _)); ipm frame!
  | some epb =>
    dsimp only [OptEncHeap]; ipm have ⟨pure cap0, pure hcP, hcore⟩ from hyp hencH; rcases hcP with ⟨hc0, rfl⟩
    v5_br_false (add1_ofNat64_beq_zero_false hc0)
    have hr := v2_repack_optPolyEnc_some m (c.a0 + 1504#64) epb cap0 enc48
      (add_ofNat_bound c.hab (by decide)) hc0 h48
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hr
    ipm have hproto consuming [h1504, h1512, hcore] by hr
    v5_auto_ops
    v5_call_drop_enc m, (c.a0 + 1504#64), (pbToProtoPolyEncoder epb), pa, sa,
      hproto, hheap, add_ofNat_bound c.hab (by decide), pa', hpa', h1504u
    v5_auto_steps; v5_jump_fast
    v5_reclaim [hg0 h1504u hg1560] => ha0
    ipm goal apply by (h171 pa' hpa'); ipm frame!

private theorem arm1_err_141 (optEnc : Option PolynomialEncoder) (encCap : BitVec 64)
    (enc48 : List (BitVec 8)) (cEk cDk : Nat) (bEk bDk : BitVec 64) (ekBs dkBs : List (BitVec 8))
    (vek : VecProps bEk ekBs cEk) (vdk : VecProps bDk dkBs cDk) (h48 : enc48.length = 48)
    (Ppb P0_224 P232_1272 : SepProp)
    (hPpb : Ppb ⊢ |==> ptsToUninit c.pbPtr 0xe0)
    (hP0 : P0_224 ⊢ |==> ptsToUninit c.a0 224)
    (hP232 : P232_1272 ⊢ |==> U0 c.a0 232 1272)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode)) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      Ppb ∗ m.Heap c.physAvail c.slotsAvail ∗ IteBuf m bEk ekBs cEk ∗ IteBuf m bDk dkBs cDk ∗
      P0_224 ∗ W0 c.a0 224 bDk ∗ P232_1272 ∗ W0 c.a0 1504 encCap ∗
      P0 c.a0 1512 enc48 ∗ U0 c.a0 1560 752 ∗ ptsToUninit c.a1 8 ∗
      OptEncHeap m.Block optEnc encCap enc48) ⊢
      SWP c 141 [.int .w64 bDk, .int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 c.pbPtr, .int .w64 (BitVec.ofNat 64 cDk), .int .w64 bEk,
        .int .w64 (BitVec.ofNat 64 cEk)] := by
  dsimp only [W0, P0, U0] at hP232 ⊢
  ipm enter as [pers hctx, h8, hsretU, hpb, hheap, hekB, hdkB, hg0, h224, hg232, h1504, h1512, hg1560, ha1, hencH]
  have h168 : ∀ (x22' x1' : BitVec 64),
      (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        Ppb ∗ m.Heap c.physAvail c.slotsAvail ∗ P0_224 ∗
        ptsTo (c.a0 + 224#64) .full (leBytes64 bDk) ∗ P232_1272 ∗
        ptsTo (c.a0 + 1504#64) .full (leBytes64 encCap) ∗ ptsTo (c.a0 + 1512#64) .full enc48 ∗
        ptsToUninit (c.a0 + 1560#64) 752 ∗ ptsToUninit c.a1 8 ∗
        OptEncHeap m.Block optEnc encCap enc48) ⊢
      SWP c 168 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 x22', .int .w64 x1', .int .w64 0#64] := by
    intro x22' x1'
    ipm enter as [pers hctx, h8, hsretU, hpb, hheap, hg0, h224, hg232, h1504, h1512, hg1560, ha1, hencH]
    v5_step_jmp
    v5_bupd_with (ipm update hpbU consuming [hpb] by hPpb)
    v5_bupd_with (ipm update hg0U consuming [hg0] by hP0)
    v5_bupd_with (ipm update hg232U consuming [hg232] by hP232)
    v5_reclaim [hg0U h224 hg232U] => hg0_all
    ipm goal apply by (arm1_err_169 c optEnc encCap x22' (ProofLib.V4.bvInsertBits 8 56 0#64 x1') enc48
      c.physAvail c.slotsAvail h48 ⟨herr, Nat.sub_le _ _, Nat.sub_le _ _⟩
      (bvInsertBits_8_56_0_trunc8 x1'))
    dsimp only [StatesV5Ctx.base]; ipm frame!
  v5_auto_ops
  v5_opt_dealloc_ite m, bEk, ekBs, cEk, vek, c.physAvail, c.slotsAvail, hekB, hheap => (
    v5_auto_ops
    by_cases hc : cDk = 0
    · ipm have pure _hTriv consuming [hdkB] by
        ((show IteBuf m bDk dkBs cDk ⊢ emp by dsimp only [IteBuf]; simp only [hc, ↓reduceIte]; exact Entails.rfl).trans
          (Entails.of_eq (AtomSep.pure_true).symm))
      v5_br_true (ofNat64_beq_zero_true hc)
      ipm goal apply by (h168 _ _); ipm frame!
    · v5_br_false (ofNat64_beq_zero_false vdk.hc63 hc)
      v5_step_jmp
      v5_auto_ops
      ipm goal apply by (wpOps_call_ipm (sym := 5) (cc := 4)
        (spec := StatesFromPbV2Defs.deallocV5Spec m bDk cDk c.physAvail c.slotsAvail)
        ⟨bDk, cDk, c.physAvail, c.slotsAvail, rfl⟩)
      ipm goal split left [hdkB, hheap]
      · dsimp only [StatesFromPbV2Defs.deallocV5Spec, v5A64, ProofLib.V4.envGetList, ProofLib.V4.envGet,
          List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          ProofLib.V4.Val.as64]
        ipm update _hU consuming [hdkB] by (iteBuf_to_uninit m bDk dkBs cDk vdk)
        ipm have [_hu, _hblk] consuming [_hU] by (ite_emp_ne_zero hc)
        ipm goal apply by (AtomSep.bupd_intro _)
        ipm goal split left []
        · ipm goal pure; exact ⟨by bv_omega, vdk.hne⟩
        · ipm frame!
      ipm intro pure _rets, _hPost
      dsimp only [StatesFromPbV2Defs.deallocV5Spec]
      ipm have [pure _hrets, hheap] from hyp _hPost; subst _hrets
      dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
      v5_auto_steps; v5_jump_fast
      v5_auto_ops; v5_br_t
      ipm goal apply by (h168 _ _); ipm frame!)

private theorem arm1_err_272_273 (cDk : Nat) (bDk : BitVec 64) (dkBs : List (BitVec 8))
    (vdk : VecProps bDk dkBs cDk) (x22 : BitVec 64) (pa sa : Nat)
    (Ppb P0_224 P232_2080 Pa1 : SepProp)
    (hPpb : Ppb ⊢ |==> ptsToUninit c.pbPtr 0xe0)
    (hP0 : P0_224 ⊢ |==> ptsToUninit c.a0 224)
    (hP232 : P232_2080 ⊢ |==> U0 c.a0 232 2080)
    (hPa1 : Pa1 ⊢ |==> ptsToUninit c.a1 8)
    (he : c.errOk .stateDecode pa sa) :
    ∀ (x8 : ProofLib.V4.Val), (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        Ppb ∗ m.Heap pa sa ∗ IteBuf m bDk dkBs cDk ∗ P0_224 ∗
        W0 c.a0 224 bDk ∗ P232_2080 ∗ Pa1) ⊢
      SWP c 273 [x8, .int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 cDk),
        .int .w64 x22] := by
  intro x8
  dsimp only [W0, U0] at hP232 ⊢
  ipm enter as [pers hctx, h8, hsretU, hpb, hheap, hdkB, hg0, h224, hg232, ha1]
  v5_auto_ops
  v5_opt_dealloc_ite m, bDk, dkBs, cDk, vdk, pa, sa, hdkB, hheap => (
    v5_step_jmp
    dsimp only [sretInitOwn]; rw [he.1]
    ipm have [hs20, ⟨pure tail, pure htl, hsTail⟩] from hyp hsretU
    v5_split_u hs20, c.sretPtr, [8, 8, 8, 8] => [hs0, [hs8, [hs10, hs18]]]
    v5_step_jmp
    v5_step_jmp
    ipm update hpbU consuming [hpb] by hPpb
    ipm update hg0U consuming [hg0] by hP0
    ipm update hg232U consuming [hg232] by hP232
    ipm update ha1U consuming [ha1] by hPa1
    v5_reclaim [hg0U h224 hg232U] => ha0
    ipm have herrO consuming [hs8, hs10, hs18] by
      (pack_err_3u64_sd_p c.sretPtr 0#64 _ _ c.hsret rfl)
    ipm goal apply by (wp_err_441 c .stateDecode tail pa sa he.1 htl he.2.1 he.2.2)
    ipm frame!)

private theorem arm1_err_272_ek (cEk cDk : Nat) (bEk bDk : BitVec 64)
    (ekBs dkBs : List (BitVec 8)) (vek : VecProps bEk ekBs cEk) (vdk : VecProps bDk dkBs cDk)
    (x22 : BitVec 64) (pa sa : Nat)
    (Ppb P0_224 P232_2080 Pa1 : SepProp)
    (hPpb : Ppb ⊢ |==> ptsToUninit c.pbPtr 0xe0)
    (hP0 : P0_224 ⊢ |==> ptsToUninit c.a0 224)
    (hP232 : P232_2080 ⊢ |==> U0 c.a0 232 2080)
    (hPa1 : Pa1 ⊢ |==> ptsToUninit c.a1 8)
    (he : c.errOk .stateDecode pa sa) (hcEk : cEk ≠ 0) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      Ppb ∗ m.Heap pa sa ∗ IteBuf m bEk ekBs cEk ∗ IteBuf m bDk dkBs cDk ∗
      P0_224 ∗ W0 c.a0 224 bDk ∗ P232_2080 ∗ Pa1) ⊢
      SWP c 272 [.int .w64 bEk, .int .w64 (BitVec.ofNat 64 cEk), .int .w64 c.sretPtr,
        .int .w64 (BitVec.ofNat 64 cDk), .int .w64 x22] := by
  dsimp only [W0, U0] at hP232 ⊢
  ipm enter as [pers hctx, h8, hsretU, hpb, hheap, hekB, hdkB, hg0, h224, hg232, ha1]
  v5_auto_ops
  ipm goal apply by (wpOps_call_ipm (sym := 5) (cc := 4)
    (spec := StatesFromPbV2Defs.deallocV5Spec m bEk cEk pa sa) ⟨bEk, cEk, pa, sa, rfl⟩)
  ipm goal split left [hekB, hheap]
  · dsimp only [StatesFromPbV2Defs.deallocV5Spec, v5A64, ProofLib.V4.envGetList, ProofLib.V4.envGet,
      List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      ProofLib.V4.Val.as64]
    ipm update _hU consuming [hekB] by (iteBuf_to_uninit m bEk ekBs cEk vek)
    ipm have [_hu, _hblk] consuming [_hU] by (ite_emp_ne_zero hcEk)
    ipm goal apply by (AtomSep.bupd_intro _)
    ipm goal split left []
    · ipm goal pure; exact ⟨by bv_omega, vek.hne⟩
    · ipm frame!
  ipm intro pure _rets, _hPost
  dsimp only [StatesFromPbV2Defs.deallocV5Spec]
  ipm have [pure _hrets, hheap] from hyp _hPost; subst _hrets
  dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
  v5_auto_steps; v5_jump_fast
  ipm goal apply by (arm1_err_272_273 c cDk bDk dkBs vdk x22 pa sa Ppb P0_224 P232_2080 Pa1
    hPpb hP0 hP232 hPa1 he _); ipm frame!

private theorem arm1_err_266 (dstRk dstMk : BitVec 64) (a : ProtoAuthenticator)
    (cEk cDk : Nat) (bEk bDk : BitVec 64) (ekBs dkBs : List (BitVec 8))
    (vek : VecProps bEk ekBs cEk) (vdk : VecProps bDk dkBs cDk) (w208 x8 : BitVec 64) (pa sa : Nat)
    (Ppb P0_200 P248_2064 : SepProp)
    (hPpb : Ppb ⊢ |==> ptsToUninit c.pbPtr 0xe0)
    (hP0 : P0_200 ⊢ |==> ptsToUninit c.a0 200)
    (hP248 : P248_2064 ⊢ |==> U0 c.a0 248 2064)
    (he : c.errOk .stateDecode pa sa) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      Ppb ∗ m.Heap pa sa ∗ ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m bEk ekBs cEk ∗ IteBuf m bDk dkBs cDk ∗ P0_200 ∗ W0 c.a0 200 dstMk ∗
      W0 c.a0 208 w208 ∗ W0 c.a0 216 bEk ∗ W0 c.a0 224 bDk ∗ U0 c.a0 232 8 ∗
      W0 c.a0 240 (BitVec.ofNat 64 cEk) ∗ P248_2064 ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      SWP c 266 [.int .w64 x8, .int .w64 dstRk, .int .w64 c.sretPtr,
        .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 (BitVec.ofNat 64 cDk),
        .int .w64 (BitVec.ofNat 64 a.rootKey.length)] := by
  dsimp only [W0, U0] at hP248 ⊢
  ipm enter as [pers hctx, h8, hsretU, hpb, hheap, hrkC, hmkC, hekB, hdkB, hg0, h200, h208,
    h216, h224, hg232, h240, hg248, ha1]
  have hP232 : (ptsToUninit (c.a0 + 232#64) 8 ∗ ptsTo (c.a0 + 240#64) .full (leBytes64 (BitVec.ofNat 64 cEk)) ∗
      P248_2064) ⊢ |==> U0 c.a0 232 2080 := by
    dsimp only [U0]; ipm enter as [a0, [a1, a2]]
    ipm update a2u consuming [a2] by hP248
    v5_reclaim [a0 a1 a2u] => out
    exact v5_reclaim_bupd_done
  have hP0_224 : (P0_200 ∗ ptsTo (c.a0 + 200#64) .full (leBytes64 dstMk) ∗
      ptsTo (c.a0 + 208#64) .full (leBytes64 w208) ∗ ptsTo (c.a0 + 216#64) .full (leBytes64 bEk)) ⊢
      |==> ptsToUninit c.a0 224 := by
    ipm enter as [a0, [a1, [a2, a3]]]
    ipm update a0u consuming [a0] by hP0
    v5_reclaim [a0u a1 a2 a3] => out
    exact v5_reclaim_bupd_done
  have hPa1 : ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ⊢
      |==> ptsToUninit c.a1 8 := by
    ipm enter as a0; v5_reclaim [a0] => out
    exact v5_reclaim_bupd_done
  v5_auto_ops
  have h270 : ∀ (x8' : ProofLib.V4.Val),
      (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        Ppb ∗ m.Heap pa sa ∗ IteBuf m bEk ekBs cEk ∗ IteBuf m bDk dkBs cDk ∗
        P0_200 ∗ ptsTo (c.a0 + 200#64) .full (leBytes64 dstMk) ∗ ptsTo (c.a0 + 208#64) .full (leBytes64 w208) ∗
        ptsTo (c.a0 + 216#64) .full (leBytes64 bEk) ∗ ptsTo (c.a0 + 224#64) .full (leBytes64 bDk) ∗
        ptsToUninit (c.a0 + 232#64) 8 ∗ ptsTo (c.a0 + 240#64) .full (leBytes64 (BitVec.ofNat 64 cEk)) ∗
        P248_2064 ∗ ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      SWP c 270 [x8', .int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 cDk),
        .int .w64 (BitVec.ofNat 64 a.rootKey.length), .int .w64 (BitVec.ofNat 64 cEk)] := by
    intro x8'
    ipm enter as [pers hctx, h8, hsretU, hpb, hheap, hekB, hdkB, hg0, h200, h208, h216, h224,
      hg232, h240, hg248, ha1]
    v5_auto_ops
    by_cases hc : cEk = 0
    · ipm have pure _hTriv consuming [hekB] by
        ((show IteBuf m bEk ekBs cEk ⊢ emp by dsimp only [IteBuf]; simp only [hc, ↓reduceIte]; exact Entails.rfl).trans
          (Entails.of_eq (AtomSep.pure_true).symm))
      v5_br_true (ofNat64_beq_zero_true hc)
      ipm goal apply by (arm1_err_272_273 c cDk bDk dkBs vdk (BitVec.ofNat 64 a.rootKey.length) pa sa Ppb _ _ _
        hPpb hP0_224 hP232 hPa1 he x8'); ipm frame!
    · v5_br_false (ofNat64_beq_zero_false vek.hc63 hc)
      v5_step_jmp
      ipm goal apply by (arm1_err_272_ek c cEk cDk bEk bDk ekBs dkBs vek vdk (BitVec.ofNat 64 a.rootKey.length) pa sa Ppb _ _ _
        hPpb hP0_224 hP232 hPa1 he hc); ipm frame!
  have h268 : ∀ (x8' : ProofLib.V4.Val),
      (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        Ppb ∗ m.Heap pa sa ∗ ClonedVecBuf m dstMk a.macKey ∗
        IteBuf m bEk ekBs cEk ∗ IteBuf m bDk dkBs cDk ∗
        P0_200 ∗ ptsTo (c.a0 + 200#64) .full (leBytes64 dstMk) ∗ ptsTo (c.a0 + 208#64) .full (leBytes64 w208) ∗
        ptsTo (c.a0 + 216#64) .full (leBytes64 bEk) ∗ ptsTo (c.a0 + 224#64) .full (leBytes64 bDk) ∗
        ptsToUninit (c.a0 + 232#64) 8 ∗ ptsTo (c.a0 + 240#64) .full (leBytes64 (BitVec.ofNat 64 cEk)) ∗
        P248_2064 ∗ ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      SWP c 268 [x8', .int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (BitVec.ofNat 64 cDk), .int .w64 (BitVec.ofNat 64 a.rootKey.length),
        .int .w64 (BitVec.ofNat 64 cEk)] := by
    intro x8'
    ipm enter as [pers hctx, h8, hsretU, hpb, hheap, hmkC, hekB, hdkB, hg0, h200, h208, h216,
      h224, hg232, h240, hg248, ha1]
    v5_auto_ops
    v5_opt_dealloc_cloned m, dstMk, a.macKey, pa, sa, hmkC, hheap => (
      ipm goal apply by (h270 _); ipm frame!)
  v5_opt_dealloc_cloned m, dstRk, a.rootKey, pa, sa, hrkC, hheap => (
    ipm goal apply by (h268 _); ipm frame!)

private theorem arm1_err_149 (dstRk dstMk : BitVec 64) (a : ProtoAuthenticator)
    (cEk cDk : Nat) (bEk bDk : BitVec 64) (ekBs dkBs : List (BitVec 8))
    (vek : VecProps bEk ekBs cEk) (vdk : VecProps bDk dkBs cDk) (w208 : BitVec 64) (pa sa : Nat)
    (Ppb P96_104 P240_2072 : SepProp)
    (hPpb : Ppb ⊢ |==> ptsToUninit c.pbPtr 0xe0)
    (hP96 : P96_104 ⊢ |==> U0 c.a0 96 104)
    (hP240 : P240_2072 ⊢ |==> U0 c.a0 240 2072)
    (he : c.errOk .stateDecode pa sa) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      Ppb ∗ m.Heap pa sa ∗ ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m bEk ekBs cEk ∗ IteBuf m bDk dkBs cDk ∗ ptsToUninit c.a0 88 ∗
      W0 c.a0 88 (BitVec.ofNat 64 cDk) ∗ P96_104 ∗ W0 c.a0 200 dstMk ∗
      W0 c.a0 208 w208 ∗ W0 c.a0 216 bEk ∗ W0 c.a0 224 bDk ∗ W0 c.a0 232 dstRk ∗
      P240_2072 ∗ ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      SWP c 149 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (BitVec.ofNat 64 a.rootKey.length), .int .w64 (BitVec.ofNat 64 cEk)] := by
  dsimp only [W0, U0] at hP96 hP240 ⊢
  ipm enter as [pers hctx, h8, hsretU, hpb, hheap, hrkC, hmkC, hekB, hdkB, hg0, h88, hg96, h200,
    h208, h216, h224, h232, hg240, ha1]
  have hP0_224 : (ptsToUninit c.a0 88 ∗ ptsTo (c.a0 + 88#64) .full (leBytes64 (BitVec.ofNat 64 cDk)) ∗
      P96_104 ∗ ptsTo (c.a0 + 200#64) .full (leBytes64 dstMk) ∗ ptsTo (c.a0 + 208#64) .full (leBytes64 w208) ∗
      ptsTo (c.a0 + 216#64) .full (leBytes64 bEk)) ⊢ |==> ptsToUninit c.a0 224 := by
    ipm enter as [a0, [a1, [a2, [a3, [a4, a5]]]]]
    ipm update a2u consuming [a2] by hP96
    v5_reclaim [a0 a1 a2u a3 a4 a5] => out
    exact v5_reclaim_bupd_done
  have hP232 : (ptsTo (c.a0 + 232#64) .full (leBytes64 dstRk) ∗ P240_2072) ⊢
      |==> U0 c.a0 232 2080 := by
    dsimp only [U0]; ipm enter as [a0, a1]
    ipm update a1u consuming [a1] by hP240
    v5_reclaim [a0 a1u] => out
    exact v5_reclaim_bupd_done
  have hPa1 : ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ⊢
      |==> ptsToUninit c.a1 8 := by
    ipm enter as a0; v5_reclaim [a0] => out
    exact v5_reclaim_bupd_done
  v5_auto_ops
  have h153 :
      (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        Ppb ∗ m.Heap pa sa ∗ IteBuf m bEk ekBs cEk ∗ IteBuf m bDk dkBs cDk ∗
        ptsToUninit c.a0 88 ∗ ptsTo (c.a0 + 88#64) .full (leBytes64 (BitVec.ofNat 64 cDk)) ∗
        P96_104 ∗ ptsTo (c.a0 + 200#64) .full (leBytes64 dstMk) ∗ ptsTo (c.a0 + 208#64) .full (leBytes64 w208) ∗
        ptsTo (c.a0 + 216#64) .full (leBytes64 bEk) ∗ ptsTo (c.a0 + 224#64) .full (leBytes64 bDk) ∗
        ptsTo (c.a0 + 232#64) .full (leBytes64 dstRk) ∗ P240_2072 ∗
        ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      SWP c 153 [.int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 a.rootKey.length),
        .int .w64 (BitVec.ofNat 64 cEk)] := by
    ipm enter as [pers hctx, h8, hsretU, hpb, hheap, hekB, hdkB, hg0, h88, hg96, h200, h208,
      h216, h224, h232, hg240, ha1]
    v5_auto_ops
    by_cases hc : cEk = 0
    · ipm have pure _hTriv consuming [hekB] by
        ((show IteBuf m bEk ekBs cEk ⊢ emp by dsimp only [IteBuf]; simp only [hc, ↓reduceIte]; exact Entails.rfl).trans
          (Entails.of_eq (AtomSep.pure_true).symm))
      v5_br_true (ofNat64_beq_zero_true hc)
      ipm goal apply by (arm1_err_272_273 c cDk bDk dkBs vdk (BitVec.ofNat 64 a.rootKey.length) pa sa Ppb _ _ _
        hPpb hP0_224 hP232 hPa1 he _); ipm frame!
    · v5_br_false (ofNat64_beq_zero_false vek.hc63 hc)
      v5_step_jmp
      ipm goal apply by (arm1_err_272_ek c cEk cDk bEk bDk ekBs dkBs vek vdk (BitVec.ofNat 64 a.rootKey.length) pa sa Ppb _ _ _
        hPpb hP0_224 hP232 hPa1 he hc); ipm frame!
  have h151 :
      (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        Ppb ∗ m.Heap pa sa ∗ ClonedVecBuf m dstMk a.macKey ∗
        IteBuf m bEk ekBs cEk ∗ IteBuf m bDk dkBs cDk ∗
        ptsToUninit c.a0 88 ∗ ptsTo (c.a0 + 88#64) .full (leBytes64 (BitVec.ofNat 64 cDk)) ∗
        P96_104 ∗ ptsTo (c.a0 + 200#64) .full (leBytes64 dstMk) ∗ ptsTo (c.a0 + 208#64) .full (leBytes64 w208) ∗
        ptsTo (c.a0 + 216#64) .full (leBytes64 bEk) ∗ ptsTo (c.a0 + 224#64) .full (leBytes64 bDk) ∗
        ptsTo (c.a0 + 232#64) .full (leBytes64 dstRk) ∗ P240_2072 ∗
        ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      SWP c 151 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (BitVec.ofNat 64 a.rootKey.length), .int .w64 (BitVec.ofNat 64 cEk)] := by
    ipm enter as [pers hctx, h8, hsretU, hpb, hheap, hmkC, hekB, hdkB, hg0, h88, hg96, h200, h208,
      h216, h224, h232, hg240, ha1]
    v5_auto_ops
    v5_opt_dealloc_cloned m, dstMk, a.macKey, pa, sa, hmkC, hheap => (
      ipm goal apply by h153; ipm frame!)
  v5_opt_dealloc_cloned m, dstRk, a.rootKey, pa, sa, hrkC, hheap => (
    ipm goal apply by h151; ipm frame!)

private theorem arm1_ok_300 (dstRk dstMk : BitVec 64) (u : V1State.Unchunked.HeaderSent)
    (a : ProtoAuthenticator) (cEk cDk : Nat) (bEk bDk : BitVec 64)
    (vek : VecProps bEk u.ek cEk) (vdk : VecProps bDk u.dk cDk)
    (enc : PolyEncoder) (core388 pad4 : List (BitVec 8)) (pa sa : Nat)
    (hek1152 : u.ek.length = 0x480) (hcore : core388.length = 388) (hpad4 : pad4.length = 4)
    (hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
      .ok (.keysSampled { uc := { epoch := u.epoch, auth := Authenticator.fromPb a,
                                   ek := u.ek, dk := u.dk },
                          sending_hdr := enc }))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (c.base pa sa ∗ PolyEncCoreHeap m.Block enc core388 ∗ ClonedVecBuf m dstRk a.rootKey ∗
      ClonedVecBuf m dstMk a.macKey ∗ IteBuf m bEk u.ek cEk ∗ IteBuf m bDk u.dk cDk ∗
      ptsToUninit c.a0 88 ∗ W0 c.a0 88 (BitVec.ofNat 64 cDk) ∗ U0 c.a0 96 16 ∗ W0 c.a0 112 u.epoch ∗
      U0 c.a0 120 80 ∗ W0 c.a0 200 dstMk ∗ W0 c.a0 208 (BitVec.ofNat 64 u.dk.length) ∗
      W0 c.a0 216 bEk ∗ W0 c.a0 224 bDk ∗ W0 c.a0 232 dstRk ∗ U0 c.a0 240 1656 ∗
      W0 c.a0 1896 (polyEncTag64 enc) ∗ P0 c.a0 1904 (core388 ++ pad4) ∗ U0 c.a0 2296 16 ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      SWP c 300 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (c.allocaBase 0 + 864#64), .int .w64 (c.allocaBase 0 + 592#64),
        .int .w64 (BitVec.ofNat 64 a.rootKey.length), .int .w64 (BitVec.ofNat 64 cEk),
        .int .w64 (polyEncTag64 enc)] := by
  dsimp only [W0, P0, U0]
  ipm enter as [[pers hctx, [h8, [hsretU, [hpb, hheap]]]], hcore, hrkC, hmkC, hekB, hdkB, hg0, h88,
    hg96, h112, hg120, h200, h208, h216, h224, h232, hg240, h1896, hsrc, hg2296, ha1]
  dsimp only [sretInitOwn]; rw [hres]; dsimp only
  generalize hsrc_def : (core388 ++ pad4) = src392
  have h392 : src392.length = 392 := by rw [← hsrc_def]; simp [hcore, hpad4]
  v5_split_uo hg120, c.a0, 120, [20, 4, 16, 8, 12, 4, 8, 8] =>
    [hg120a, [hu140, [hg144, [hu160, [hg168, [hu180, [hu184, hg192]]]]]]]
  ipm have [hg240, [hu248, [hg576, [hu584, [hu616, [hu632, [hu648, [hu664, [hu680, [hu696, [hu712,
    [hu728, [hu744, [hu760, [hu776, [hu792, [hu808, [hu824, [hu840, [hg848, [hu856, [hu880,
    [hu888, hg904]]]]]]]]]]]]]]]]]]]]]]] consuming [hg240] by (Entails.of_eq (split_a0_240_stage c.a0))
  v5_enter
  ipm update exists u360lo, [pure hlo, h856] from hyp hu856
  ipm update exists u360hi, [pure hhi, h888] from hyp hu888
  ipm update exists u250, [pure hu250, h584] from hyp hu584
  ipm update exists u360m, [pure hu360m, h880] from hyp hu880
  ipm update exists b94, [pure hb94, hb94p] from hyp hu140
  ipm update exists ba8, [pure hba8, hba8p] from hyp hu160
  ipm update exists s100, [pure hs100, hs100p] from hyp hu248
  v5_auto_steps
  v5_reclaim [hg0 h88 hg96] => hg0_112
  v5_reclaim [h216] => u216
  ipm have hwa8p consuming [hba8p] by (ptsTo_bytes8_eq_u64 (c.a0 + 160#64) ba8 hba8)
  simp only [list_headD_eq_getD0]
  v5_bupd_with (ipm update ⟨pure s250, pure s360, pure s770, pure hsP, hs250p, hs360p, hs770p, hg1936⟩
    consuming [hu664, hu680, hu744, hu760, hu776, hu792, hu808, hu824, h856,
      h584, hu616, hu632, hu648, hu696, hu712, hu728, hu840, h880, h888, h1896, hsrc, hg2296] by
    (by
      have hfin := v2_enc392_stage_finish_L c.a0 (polyEncTag64 enc) u250 u360lo u360m u360hi src392
        hu250 hlo hu360m hhi h392
      simp only [sepConj_assoc] at hfin ⊢
      exact hfin))
  v5_jump_fast
  rcases hsP with ⟨hs250l, hs250d, hs360l, hs360t, hs360r, hs770l⟩
  have ha856 : c.allocaBase 0 + 864#64 = c.a0 + 856#64 := by dsimp only [StatesV5Ctx.a0]; bv_omega
  have ha584 : c.allocaBase 0 + 592#64 = c.a0 + 584#64 := by dsimp only [StatesV5Ctx.a0]; bv_omega
  rw [ha856, ha584]
  ipm goal apply by (wp_ok_301 c
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    u.epoch dstMk bDk b94 (word64OfBytesLE ba8 0)
    (leBytes32 (BitVec.zeroExtend 32 ((readSlice src392 0x80 1).getD 0 0#8)))
    (BitVec.ofNat 64 a.macKey.length) (BitVec.ofNat 64 u.dk.length) dstRk
    s100 s250 s360 s770 (BitVec.ofNat 64 a.macKey.length)
    (PolyEncCoreHeap m.Block enc core388 ∗ ClonedVecBuf m dstRk a.rootKey ∗
      ClonedVecBuf m dstMk a.macKey ∗ IteBuf m bEk u.ek cEk ∗ IteBuf m bDk u.dk cDk)
    pa sa hb94 (by simp) hs100 hs250l hs360l hs770l hpa hsa ?_)
  · dsimp only [V2OkStageOwn]; ipm frame!
  · rw [hres, ← sepConj_assoc]
    refine Entails.trans (AtomSep.sepConj_mono_left _
      (v2_sret_pack_enc008 m.Block c.sretPtr _ _ _ _ _ _ _ _ _ _ _ _ enc core388 pad4
        c.hsret hs250l hs360l hcore hpad4 (polyEncTag64_trunc32 enc) ?_)) ?_
    · rw [hsrc_def]
      refine enc392_sretBytes_eq _ _ s250 s360 src392 h392 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl (by dsimp only [mkOk429Regs]; exact v2_x28_eq_v1_x28 _ _ _)
        rfl rfl hs360r rfl
        (leBytes32_zext8_slice1 src392 0x80 (by omega)) hs360t hs250d rfl
    · have hrk := pack_cloned_byteVec m (c.sretPtr + 0x198#64) dstRk a.rootKey (add_ofNat_bound c.hsret (by decide))
      have hmk := pack_cloned_byteVec m (c.sretPtr + 0x1b0#64) dstMk a.macKey (add_ofNat_bound c.hsret (by decide))
      have hek := pack_byteVec_hdr m (c.sretPtr + 0x1c8#64) u.ek cEk bEk (add_ofNat_bound c.hsret (by decide))
        vek.hle vek.hc63 vek.hne vek.hbnd
      have hdk := pack_byteVec_hdr m (c.sretPtr + 0x1e0#64) u.dk cDk bDk (add_ofNat_bound c.hsret (by decide))
        vdk.hle vdk.hc63 vdk.hne vdk.hbnd
      let htail {v4} := pack_tail_200 c.sretPtr v4 (word64OfBytesLE ba8 0) b94 s100 s250 s770 hs100 (by omega) hs770l
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrk hmk hek hdk
      dsimp only [StatesResultOwn, StatesOwn, UnchunkedHeaderSentOwn, AuthenticatorOwn,
        Authenticator.fromPb, IteBuf, mkOk429Regs]
      ipm enter as [[hw0, [hEncO, [hw198, [hw1a0, [hw1a8, [hw1b0, [hw1b8, [hw1c0, [hw1c8, [hw1d0,
        [hw1d8, [hw1e0, [hw1e8, [hw1f0, [hw1f8, [hw200, [hw210, [hw218, [hw230, hw378]]]]]]]]]]]]]]]]]]],
        [hrkC, [hmkC, [hekB, hdkB]]]]
      simp only [hek1152, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hek ⊢
      ipm have ⟨pure tail, pure htl, htlP⟩ consuming [hw200, hw210, hw218, hw230, hw378] by htail
      ipm have hRkO consuming [hw198, hw1a0, hw1a8, hrkC] by hrk
      ipm have hMkO consuming [hw1b0, hw1b8, hw1c0, hmkC] by hmk
      ipm have hEkO consuming [hw1c8, hw1d0, hw1d8, hekB] by hek
      ipm have hDkO consuming [hw1e0, hw1e8, hw1f0, hdkB] by hdk
      ipm goal exists tail; ipm goal split left []
      · ipm goal pure; exact ⟨c.hsret, htl⟩
      ipm goal split left [hw0]; · ipm goal exact hw0
      ipm goal split left [hEncO]; · ipm goal exact hEncO
      ipm goal split right [htlP]; swap; · ipm goal exact htlP
      ipm goal split left []; · ipm goal pure; exact add_ofNat_bound c.hsret (by decide)
      ipm goal split left [hRkO, hMkO]
      · ipm goal split left []; · ipm goal pure; exact add_ofNat_bound c.hsret (by decide)
        ipm frame!
      ipm frame!

private theorem arm1_b146_enc (v : V1State.Chunked.KeysSampled) (u : V1State.Unchunked.HeaderSent)
    (a : ProtoAuthenticator) (cEk cDk : Nat) (bEk bDk dstRk dstMk encCap : BitVec 64)
    (vek : VecProps bEk u.ek cEk) (vdk : VecProps bDk u.dk cDk)
    (u104 pb160 enc48 : List (BitVec 8)) (pa2 sa2 : Nat)
    (hpb : c.pb.innerState = some (.keysSampled v))
    (huc_c : v.uc = some u) (hdk2400 : u.dk.length = 0x960) (hek1152 : u.ek.length = 0x480)
    (hau : u.auth = some a) (hrk63 : a.rootKey.length < 2 ^ 63)
    (hu104_len : u104.length = 104) (hpb160_len : pb160.length = 160) (h48 : enc48.length = 48)
    (hpb_enc : ∀ o n, o + n ≤ 48 → readSlice pb160 (112 + o) n = readSlice enc48 o n)
    (hpa2_ge : optEncPhys c.deps v.sendingHdr ≤ pa2)
    (hsa2_ge : optEncSlots c.deps v.sendingHdr ≤ sa2)
    (hpa2_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa2 - optEncPhys c.deps v.sendingHdr)
    (hsa2_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa2 - optEncSlots c.deps v.sendingHdr) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb160 ∗
      ptsToUninit (c.pbPtr + 0xa8#64) 0x38 ∗ m.Heap pa2 sa2 ∗
      ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m bEk u.ek cEk ∗ IteBuf m bDk u.dk cDk ∗ OptEncHeap m.Block v.sendingHdr encCap enc48 ∗
      ptsToUninit c.a0 88 ∗ U0 c.a0 88 8 ∗ U0 c.a0 96 16 ∗ W0 c.a0 112 u.epoch ∗ U0 c.a0 120 80 ∗
      W0 c.a0 200 dstMk ∗ W0 c.a0 208 (BitVec.ofNat 64 u.dk.length) ∗ W0 c.a0 216 bEk ∗
      W0 c.a0 224 bDk ∗ U0 c.a0 232 8 ∗ W0 c.a0 240 (BitVec.ofNat 64 cEk) ∗ U0 c.a0 248 1152 ∗
      P0 c.a0 1400 u104 ∗ W0 c.a0 1504 encCap ∗ P0 c.a0 1512 enc48 ∗ U0 c.a0 1560 752 ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      SWP c 146 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (c.allocaBase 0 + 592#64), .int .w64 c.pbPtr,
        .int .w64 (BitVec.ofNat 64 cDk), .int .w64 (BitVec.ofNat 64 a.rootKey.length),
        .int .w64 (dstRk >>> 8), .int .w64 dstRk] := by
  dsimp only [W0, P0, U0]
  ipm enter as [pers hctx, h8, hsretU, hpb0, hpb160P, hpbHi, hheap, hrkC, hmkC, hekB, hdkB, hencH,
    hg0, h88u, hg96, h112, hg120, h200, h208, h216, h224, h232u, h240, hg248, ha1400, ha1504,
    ha1512, hg1560, ha1]
  v5_auto_ops
  v5_br_false (add1_ofNat64_beq_zero_false hrk63)
  v5_auto_ops; rw [bvInsertBits_lsr8_reassemble dstRk]
  cases hsnd : v.sendingHdr with
  | none =>
    dsimp only [OptEncHeap, hsnd]; ipm have pure hnone from hyp hencH; rw [hnone]; v5_br_t
    have hPpb : (ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb160 ∗
        ptsToUninit (c.pbPtr + 0xa8#64) 0x38) ⊢ |==> ptsToUninit c.pbPtr 0xe0 := by
      ipm enter as [a, [b, d]]; v5_reclaim [a b d] => out
      exact v5_reclaim_bupd_done
    have hP0_200 : (ptsToUninit c.a0 88 ∗ ptsToUninit (c.a0 + 88#64) 8 ∗ ptsToUninit (c.a0 + 96#64) 16 ∗
        ptsTo (c.a0 + 112#64) .full (leBytes64 u.epoch) ∗ ptsToUninit (c.a0 + 120#64) 80) ⊢
        |==> ptsToUninit c.a0 200 := by
      ipm enter as [a0, [a1, [a2, [a3, a4]]]]; v5_reclaim [a0 a1 a2 a3 a4] => out
      exact v5_reclaim_bupd_done
    have hP248 : (ptsToUninit (c.a0 + 248#64) 1152 ∗ ptsTo (c.a0 + 1400#64) .full u104 ∗
        ptsTo (c.a0 + 1504#64) .full (leBytes64 vecNoneNicheWord) ∗
        ptsTo (c.a0 + 1512#64) .full enc48 ∗ ptsToUninit (c.a0 + 1560#64) 752) ⊢
        |==> U0 c.a0 248 2064 := by
      dsimp only [U0]; ipm enter as [a0, [a1, [a2, [a3, a4]]]]; v5_reclaim [a0 a1 a2 a3 a4] => out
      exact v5_reclaim_bupd_done
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.from_pb,
        huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent.from_pb,
        hdk2400, hek1152, DECAPSULATION_KEY_SIZE, ENCAPSULATION_KEY_SIZE, hau,
        encoderFromPbStateDecode, hsnd, Bind.bind, Except.bind, Functor.map, Except.map]
    simp only [hsnd, optEncPhys, optEncSlots] at hpa2_sub hsa2_sub
    ipm goal apply by (arm1_err_266 c dstRk dstMk a cEk cDk bEk bDk u.ek u.dk vek vdk
      (BitVec.ofNat 64 u.dk.length) _ pa2 sa2 _ _ _ hPpb hP0_200 hP248 ⟨herr_pb, by omega, by omega⟩)
    dsimp only [W0, U0]; ipm frame!
  | some epb =>
    dsimp only [OptEncHeap, hsnd]; ipm have ⟨pure cap0, pure hcP, hcoreE⟩ from hyp hencH; rcases hcP with ⟨hc0, rfl⟩
    v5_br_false (add1_ofNat64_beq_zero_false hc0)
    simp only [hsnd, optEncPhys, optEncSlots] at hpa2_ge hsa2_ge hpa2_sub hsa2_sub
    v5_reclaim [hg248 ha1400] => hg248_all
    v5_split_uo hg248_all, c.a0, 248, [656, 8, 24, 16, 8, 544] =>
      [hg248a, [h904u, [h912u, [h936u, [h952u, hg960]]]]]
    v5_split_uo hg1560, c.a0, 1560, [336, 400, 16] => [hg1560a, [h1896_400, hg2296]]
    v5_enter
    ipm update exists u24, [pure hu24, h912] from hyp h912u
    v5_auto_steps
    rw [show readSlice pb160 113 16 = readSlice enc48 1 16 from hpb_enc 1 16 (by decide),
      show readSlice pb160 128 8 = readSlice enc48 16 8 from hpb_enc 16 8 (by decide),
      show readSlice pb160 136 16 = readSlice enc48 24 16 from hpb_enc 24 16 (by decide),
      show readSlice pb160 152 8 = readSlice enc48 40 8 from hpb_enc 40 8 (by decide)]
    have hpk56 := pack_enc56_copy_v2 (c.a0 + 904#64) (BitVec.ofNat 64 cap0) u24 enc48 hu24 h48
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hpk56
    ipm have [h904c, h912e] consuming [h904u, h912, h936u, h952u] by hpk56
    have hr := v2_repack_optPolyEnc_some m (c.a0 + 904#64) epb cap0 enc48
      (add_ofNat_bound c.hab (by decide)) hc0 h48
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hr
    ipm have hproto904 consuming [h904c, h912e, hcoreE] by hr
    obtain ⟨encRes, hencRes⟩ := polyEncoderFromPb_isOk (pbToProtoPolyEncoder epb)
    v5_call_poly_enc m, (c.a0 + 1896#64), (c.a0 + 904#64), (pbToProtoPolyEncoder epb), encRes,
      pa2, sa2, (c.deps.encPhysNeed (pbToProtoPolyEncoder epb)),
      (c.deps.encSlotsNeed (pbToProtoPolyEncoder epb)),
      h1896_400, hproto904, hheap, hencRes,
      (add_ofNat_bound c.hab (by decide)), (add_ofNat_bound c.hab (by decide)), hpa2_ge, hsa2_ge,
      pa3, sa3, hpa3, hencOut, h904_56u
    v5_reclaim [hpb0 hpb160P hpbHi] => hpbAll
    v5_reclaim [hg960 ha1504 ha1512 hg1560a] => hg960_all
    cases encRes with
    | error errP =>
      dsimp only [PolyEncoderFromPbOutOwn]
      ipm have [pure _hb400, [htag2, [herrB, herrRest]]] from hyp hencOut
      dsimp only [ptsToU64, AtomSep.ptsToU8]
      v5_auto_steps; v5_br_f
      simp only [Nat.reduceSub]
      have hPpb : ptsToUninit c.pbPtr 0xe0 ⊢ |==> ptsToUninit c.pbPtr 0xe0 := AtomSep.bupd_intro _
      have hP96 : (ptsToUninit (c.a0 + 96#64) 16 ∗ ptsTo (c.a0 + 112#64) .full (leBytes64 u.epoch) ∗
          ptsToUninit (c.a0 + 120#64) 80) ⊢ |==> U0 c.a0 96 104 := by
        dsimp only [U0]; ipm enter as [a0, [a1, a2]]; v5_reclaim [a0 a1 a2] => out
        exact v5_reclaim_bupd_done
      have hP240 : (ptsTo (c.a0 + 240#64) .full (leBytes64 (BitVec.ofNat 64 cEk)) ∗
          ptsToUninit (c.a0 + 248#64) 656 ∗ ptsToUninit (c.a0 + 904#64) 56 ∗
          ptsToUninit (c.a0 + 960#64) 936 ∗ ptsTo (c.a0 + 1896#64) .full (leBytes64 2#64) ∗
          ptsTo (c.a0 + 1904#64) .full [StatesDefs.polyErrTagByte errP] ∗
          ptsToUninit (c.a0 + 1905#64) 391 ∗ ptsToUninit (c.a0 + 2296#64) 16) ⊢
          |==> U0 c.a0 240 2072 := by
        dsimp only [U0]; ipm enter as [a0, [a1, [a2, [a3, [a4, [a5, [a6, a7]]]]]]]
        v5_reclaim [a0 a1 a2 a3 a4 a5 a6 a7] => out
        exact v5_reclaim_bupd_done
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.from_pb,
          huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent.from_pb,
          hdk2400, hek1152, DECAPSULATION_KEY_SIZE, ENCAPSULATION_KEY_SIZE, hau,
          encoderFromPbStateDecode, hsnd, spqrPolyApi, hencRes, StatesResult.ofPanic,
          Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
      ipm goal apply by (arm1_err_149 c dstRk dstMk a cEk cDk bEk bDk u.ek u.dk vek vdk
        (BitVec.ofNat 64 u.dk.length) pa3 sa3 _ _ _ hPpb hP96 hP240 ⟨herr_pb, by omega, by omega⟩)
      dsimp only [W0, U0]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; ipm frame!
    | ok enc =>
      dsimp only [PolyEncoderFromPbOutOwn]
      ipm have ⟨pure core388, pure pad4, pure hcp, htagP, hcoreP, hpadP, hcoreH⟩ consuming [hencOut] by
        (unpack_polyEncoderTag64 m.Block (c.a0 + 1896#64) enc)
      rcases hcp with ⟨_, hcoreL, hpadL⟩
      have hsrc_m : (ptsTo ((c.a0 + 1896#64) + 8#64) .full core388 ∗
          ptsTo ((c.a0 + 1896#64) + 0x18c#64) .full pad4) =
          ptsTo (c.a0 + 1904#64) .full (core388 ++ pad4) := by
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        exact merge_pts_off (base := c.a0) (o1 := 1904) (o2 := 2292) (n1 := 388) (n2 := 4)
          core388 pad4 hcoreL hpadL
      ipm have hsrc392 consuming [hcoreP, hpadP] by (Entails.of_eq hsrc_m)
      dsimp only [ptsToU64]
      v5_auto_steps
      v5_br_true (polyEncTag64_ne_two enc)
      v5_reclaim [h240 hg248a h904_56u hg960_all] => hg240_1656
      have hres_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
          .ok (.keysSampled { uc := { epoch := u.epoch, auth := Authenticator.fromPb a,
                                       ek := u.ek, dk := u.dk }, sending_hdr := enc }) := by
        simp [States.from_pb, hpb,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.from_pb,
          huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent.from_pb,
          hdk2400, hek1152, DECAPSULATION_KEY_SIZE, ENCAPSULATION_KEY_SIZE, hau,
          encoderFromPbStateDecode, hsnd, spqrPolyApi, spqrAuthApi, hencRes, StatesResult.ofPanic,
          Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
      ipm goal apply by (arm1_ok_300 c dstRk dstMk u a cEk cDk bEk bDk vek vdk enc core388 pad4 pa3 sa3
        hek1152 hcoreL hpadL hres_pb (by omega) (by omega))
      dsimp only [StatesV5Ctx.base, W0, P0, U0]; ipm frame!

private theorem arm1_b415_free (v : V1State.Chunked.KeysSampled) (u : V1State.Unchunked.HeaderSent)
    (a : ProtoAuthenticator) (cEk cDk cRk cMk : Nat)
    (bEk bDk bRk bMk dstRk dstMk encCap : BitVec 64)
    (vek : VecProps bEk u.ek cEk) (vdk : VecProps bDk u.dk cDk)
    (vrk : VecProps bRk a.rootKey cRk) (vmk : VecProps bMk a.macKey cMk)
    (u104 pb160 enc48 : List (BitVec 8)) (pa2 sa2 : Nat)
    (hpb : c.pb.innerState = some (.keysSampled v))
    (huc_c : v.uc = some u) (hdk2400 : u.dk.length = 0x960) (hek1152 : u.ek.length = 0x480)
    (hau : u.auth = some a) (hu104_len : u104.length = 104)
    (hpb160_len : pb160.length = 160) (h48 : enc48.length = 48)
    (hpb_enc : ∀ o n, o + n ≤ 48 → readSlice pb160 (112 + o) n = readSlice enc48 o n)
    (hpa2_ge : optEncPhys c.deps v.sendingHdr ≤ pa2)
    (hsa2_ge : optEncSlots c.deps v.sendingHdr ≤ sa2)
    (hpa2_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa2 - optEncPhys c.deps v.sendingHdr)
    (hsa2_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa2 - optEncSlots c.deps v.sendingHdr) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb160 ∗
      ptsToUninit (c.pbPtr + 0xa8#64) 0x38 ∗ m.Heap pa2 sa2 ∗
      ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk ∗
      IteBuf m bEk u.ek cEk ∗ IteBuf m bDk u.dk cDk ∗ OptEncHeap m.Block v.sendingHdr encCap enc48 ∗
      ptsToUninit c.a0 88 ∗ U0 c.a0 88 8 ∗ U0 c.a0 96 16 ∗ W0 c.a0 112 u.epoch ∗ U0 c.a0 120 80 ∗
      W0 c.a0 200 dstMk ∗ W0 c.a0 208 (BitVec.ofNat 64 u.dk.length) ∗ W0 c.a0 216 bEk ∗
      W0 c.a0 224 bDk ∗ U0 c.a0 232 8 ∗ W0 c.a0 240 (BitVec.ofNat 64 cEk) ∗ U0 c.a0 248 1152 ∗
      P0 c.a0 1400 u104 ∗ W0 c.a0 1504 encCap ∗ P0 c.a0 1512 enc48 ∗ U0 c.a0 1560 752 ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      SWP c 415 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (BitVec.ofNat 64 cMk), .int .w64 (BitVec.ofNat 64 cRk),
        .int .w64 c.pbPtr, .int .w64 (BitVec.ofNat 64 cDk),
        .int .w64 (BitVec.ofNat 64 a.rootKey.length), .int .w64 bMk,
        .int .w64 bRk, .int .w64 dstRk] := by
  dsimp only [W0, P0, U0]
  ipm enter as [pers hctx, h8, hsretU, hpb0, hpb160P, hpbHi, hheap, hrkC, hmkC, hrkB, hmkB, hekB, hdkB,
    hencH, hg0, h88u, hg96, h112, hg120, h200, h208, h216, h224, h232u, h240, hg248, ha1400, ha1504,
    ha1512, hg1560, ha1]
  have hrk63 : a.rootKey.length < 2 ^ 63 := by have := vrk.hle; have := vrk.hc63; omega
  v5_auto_ops
  v5_opt_dealloc_ite m, bRk, a.rootKey, cRk, vrk, pa2, sa2, hrkB, hheap => (
    v5_auto_ops
    by_cases hc : cMk = 0
    · ipm have pure _hTriv consuming [hmkB] by
        ((show IteBuf m bMk a.macKey cMk ⊢ emp by dsimp only [IteBuf]; simp only [hc, ↓reduceIte]; exact Entails.rfl).trans
          (Entails.of_eq (AtomSep.pure_true).symm))
      rw [hc]; v5_br_f
      v5_step_jmp
      ipm goal apply by (arm1_b146_enc c v u a cEk cDk bEk bDk dstRk dstMk encCap vek vdk u104 pb160 enc48 pa2 sa2
        hpb huc_c hdk2400 hek1152 hau hrk63 hu104_len hpb160_len h48 hpb_enc hpa2_ge hsa2_ge hpa2_sub hsa2_sub)
      ipm frame!
    · v5_br_true (ofNat64_bne_zero_true vmk.hc63 hc)
      v5_auto_ops
      ipm goal apply by (wpOps_call_ipm (sym := 5) (cc := 4)
        (spec := StatesFromPbV2Defs.deallocV5Spec m bMk cMk pa2 sa2) ⟨bMk, cMk, pa2, sa2, rfl⟩)
      ipm goal split left [hmkB, hheap]
      · dsimp only [StatesFromPbV2Defs.deallocV5Spec, v5A64, ProofLib.V4.envGetList, ProofLib.V4.envGet,
          List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          ProofLib.V4.Val.as64]
        ipm update _hU consuming [hmkB] by (iteBuf_to_uninit m bMk a.macKey cMk vmk)
        ipm have [_hu, _hblk] consuming [_hU] by (ite_emp_ne_zero hc)
        ipm goal apply by (AtomSep.bupd_intro _)
        ipm goal split left []
        · ipm goal pure; exact ⟨by bv_omega, vmk.hne⟩
        · ipm frame!
      ipm intro pure _rets, _hPost
      dsimp only [StatesFromPbV2Defs.deallocV5Spec]
      ipm have [pure _hrets, hheap] from hyp _hPost; subst _hrets
      dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
      v5_auto_steps; v5_jump_fast
      ipm goal apply by (arm1_b146_enc c v u a cEk cDk bEk bDk dstRk dstMk encCap vek vdk u104 pb160 enc48 pa2 sa2
        hpb huc_c hdk2400 hek1152 hau hrk63 hu104_len hpb160_len h48 hpb_enc hpa2_ge hsa2_ge hpa2_sub hsa2_sub)
      ipm frame!)

private theorem arm1_b53_clone (v : V1State.Chunked.KeysSampled) (u : V1State.Unchunked.HeaderSent)
    (a : ProtoAuthenticator) (cEk cDk cRk cMk : Nat) (bEk bDk bRk bMk encCap : BitVec 64)
    (vek : VecProps bEk u.ek cEk) (vdk : VecProps bDk u.dk cDk)
    (vrk : VecProps bRk a.rootKey cRk) (vmk : VecProps bMk a.macKey cMk)
    (u104 pb160 enc48 : List (BitVec 8))
    (hpb : c.pb.innerState = some (.keysSampled v))
    (huc_c : v.uc = some u) (hdk2400 : u.dk.length = 0x960) (hek1152 : u.ek.length = 0x480)
    (hau : u.auth = some a) (hu104_len : u104.length = 104)
    (hpb160_len : pb160.length = 160) (h48 : enc48.length = 48)
    (hw64 : word64OfBytesLE (readSlice u104 64 8) 0 = BitVec.ofNat 64 a.rootKey.length)
    (hw88 : word64OfBytesLE (readSlice u104 88 8) 0 = BitVec.ofNat 64 a.macKey.length)
    (hw96 : word64OfBytesLE (readSlice u104 96 8) 0 = u.epoch)
    (hpb_enc : ∀ o n, o + n ≤ 48 → readSlice pb160 (112 + o) n = readSlice enc48 o n) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb160 ∗
      ptsToUninit (c.pbPtr + 0xa8#64) 0x38 ∗ m.Heap c.physAvail c.slotsAvail ∗
      IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk ∗
      IteBuf m bEk u.ek cEk ∗ IteBuf m bDk u.dk cDk ∗ OptEncHeap m.Block v.sendingHdr encCap enc48 ∗
      ptsToUninit c.a0 88 ∗ U0 c.a0 88 8 ∗ U0 c.a0 96 16 ∗ U0 c.a0 112 8 ∗ U0 c.a0 120 80 ∗
      U0 c.a0 200 8 ∗ W0 c.a0 208 (BitVec.ofNat 64 u.dk.length) ∗ U0 c.a0 216 8 ∗ W0 c.a0 224 bDk ∗
      U0 c.a0 232 8 ∗ W0 c.a0 240 (BitVec.ofNat 64 cEk) ∗ U0 c.a0 248 1152 ∗ P0 c.a0 1400 u104 ∗
      W0 c.a0 1504 encCap ∗ P0 c.a0 1512 enc48 ∗ U0 c.a0 1560 752 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 53 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (BitVec.ofNat 64 cMk), .int .w64 (BitVec.ofNat 64 cRk), .int .w64 c.pbPtr,
        .int .w64 (BitVec.ofNat 64 cDk), .int .w64 bEk, .int .w64 bMk, .int .w64 bRk] := by
  dsimp only [W0, P0, U0]
  ipm enter as [pers hctx, h8, hsretU, hpb0, hpb160P, hpbHi, hheap, hrkB, hmkB, hekB, hdkB, hencH,
    hg0, h88u, hg96, h112u, hg120, h200u, h208u, h216u, h224u, h232u, h240u, hg248, ha1400_u,
    ha1504, ha1512, hg1560, ha1]
  v5_auto_ops
  rw [hw64, hw88, hw96]
  have hpn_eq : statesFromPbPhysNeed c.deps c.pb =
      optAllocPhysCost a.rootKey.length + optAllocPhysCost a.macKey.length +
      optEncPhys c.deps v.sendingHdr := by
    simp [statesFromPbPhysNeed, hpb, huc_c, hau, optInlineAuthPhys, inlineAuthPhysCost]
  have hsn_eq : statesFromPbSlotsNeed c.deps c.pb =
      optAllocSlotsCost a.rootKey.length + optAllocSlotsCost a.macKey.length +
      optEncSlots c.deps v.sendingHdr := by
    simp [statesFromPbSlotsNeed, hpb, huc_c, hau, optInlineAuthSlots, inlineAuthSlotsCost]
  have hmaxA : OptAuthMaxOk u.auth := by
    simpa [V1StateAuthMaxOk, hpb, huc_c] using c.hmax
  have hrk_leMax : a.rootKey.length ≤ MAX_MALLOC_REQ := (by simpa [hau, OptAuthMaxOk] using hmaxA : _ ∧ _).1
  have hmk_leMax : a.macKey.length ≤ MAX_MALLOC_REQ := (by simpa [hau, OptAuthMaxOk] using hmaxA : _ ∧ _).2
  have hpa_ge := c.hphys; have hsa_ge := c.hslots
  have h381 : ∀ dstRk : BitVec 64,
      (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb160 ∗
        ptsToUninit (c.pbPtr + 0xa8#64) 0x38 ∗
        m.Heap (c.physAvail - optAllocPhysCost a.rootKey.length)
          (c.slotsAvail - optAllocSlotsCost a.rootKey.length) ∗
        ClonedVecBuf m dstRk a.rootKey ∗ IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk ∗
        IteBuf m bEk u.ek cEk ∗ IteBuf m bDk u.dk cDk ∗ OptEncHeap m.Block v.sendingHdr encCap enc48 ∗
        ptsToUninit c.a0 88 ∗ U0 c.a0 88 8 ∗ U0 c.a0 96 16 ∗ W0 c.a0 112 u.epoch ∗ U0 c.a0 120 80 ∗
        U0 c.a0 200 8 ∗ W0 c.a0 208 (BitVec.ofNat 64 u.dk.length) ∗ W0 c.a0 216 bEk ∗ W0 c.a0 224 bDk ∗
        U0 c.a0 232 8 ∗ W0 c.a0 240 (BitVec.ofNat 64 cEk) ∗ U0 c.a0 248 1152 ∗ P0 c.a0 1400 u104 ∗
        W0 c.a0 1504 encCap ∗ P0 c.a0 1512 enc48 ∗ U0 c.a0 1560 752 ∗
        ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      SWP c 381 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (BitVec.ofNat 64 cMk), .int .w64 (BitVec.ofNat 64 cRk), .int .w64 c.pbPtr,
        .int .w64 (BitVec.ofNat 64 cDk), .int .w64 (BitVec.ofNat 64 a.rootKey.length),
        .int .w64 bMk, .int .w64 bRk, .int .w64 dstRk] := by
    intro dstRk; dsimp only [W0, P0, U0]
    ipm enter as [pers hctx, h8, hsretU, hpb0, hpb160P, hpbHi, hheap, hrkC, hrkB, hmkB, hekB, hdkB,
      hencH, hg0, h88u, hg96, h112, hg120, h200u, h208, h216, h224, h232u, h240, hg248, ha1400,
      ha1504, ha1512, hg1560, ha1]
    v5_auto_ops
    v5_clone_vec_fast m, bMk, a.macKey, cMk, vmk,
      (c.physAvail - optAllocPhysCost a.rootKey.length),
      (c.slotsAvail - optAllocSlotsCost a.rootKey.length), hheap, hmkB,
      hmk_leMax, (by omega), (by omega), dstMk, hmkC => (
      ipm goal apply by (arm1_b415_free c v u a cEk cDk cRk cMk bEk bDk bRk bMk dstRk dstMk encCap
        vek vdk vrk vmk u104 pb160 enc48
        (c.physAvail - optAllocPhysCost a.rootKey.length - optAllocPhysCost a.macKey.length)
        (c.slotsAvail - optAllocSlotsCost a.rootKey.length - optAllocSlotsCost a.macKey.length)
        hpb huc_c hdk2400 hek1152 hau hu104_len hpb160_len h48 hpb_enc
        (by omega) (by omega) (by omega) (by omega))
      dsimp only [W0, P0, U0]; ipm frame!)
  v5_clone_vec_fast m, bRk, a.rootKey, cRk, vrk, c.physAvail, c.slotsAvail, hheap, hrkB,
    hrk_leMax, (by omega), (by omega), dstRk, hrkC => (
    ipm goal apply by (h381 dstRk); dsimp only [W0, P0, U0]; ipm frame!)

private theorem wp_arm1_keysSampled (v : V1State.Chunked.KeysSampled)
    (hpb : c.pb.innerState = some (.keysSampled v)) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 8 ∗ ChunkedKeysSampledPBOwn m.Block (c.pbPtr + 8#64) .full v ∗
      ptsToUninit (c.pbPtr + 0xa8#64) 0x38 ∗
      m.Heap c.physAvail c.slotsAvail ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 49 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 c.pbPtr] := by
  ipm enter as [pers hctx, h8, hsretU, hpb0, hchunk, hpbHi, hheap, ha0, ha1]
  dsimp only [ChunkedKeysSampledPBOwn]; ipm have [pure _hchunkB, [hucOwn, hencOwn]] from hyp hchunk
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  ipm have ⟨pure encCap, pure enc48, pure hencP, hencCapP, henc48P, hencH⟩ consuming [hencOwn] by
    (unpack_optPolyEncPB m.Block (c.pbPtr + 0x70#64) v.sendingHdr)
  have h48 : enc48.length = 48 := hencP.2
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  ipm have ⟨pure u104, pure ucHeap, pure hu104P, hu104P_pts, hucH⟩ consuming [hucOwn] by
    (arm1_flatten_uc c v)
  rcases hu104P with ⟨hu104_len, hucSpec⟩
  set pb160 := u104 ++ leBytes64 encCap ++ enc48
  have hpb160_len : pb160.length = 160 := by simp [pb160, hu104_len, h48]
  have hpb160_m : (ptsTo (c.pbPtr + 8#64) .full u104 ∗ ptsTo (c.pbPtr + 0x70#64) .full (leBytes64 encCap) ∗
      ptsTo (c.pbPtr + 0x78#64) .full enc48) = ptsTo (c.pbPtr + 8#64) .full pb160 := by
    rw [merge_pts_off (base := c.pbPtr) (o1 := 0x70) (o2 := 0x78) (n1 := 8) (n2 := 48)
          (leBytes64 encCap) enc48 (leBytes64_length _) h48,
        merge_pts_off (base := c.pbPtr) (o1 := 8) (o2 := 0x70) (n1 := 104) (n2 := 56)
          u104 _ hu104_len (by simp [h48])]
    simp only [pb160, List.append_assoc]
  dsimp only [ptsToU64]
  ipm have hpb160P consuming [hu104P_pts, hencCapP, henc48P] by (Entails.of_eq hpb160_m)
  v5_split_u ha0, c.a0, [1400, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 752] =>
    [hg0, [hq0, [hq1, [hq2, [hq3, [hq4, [hq5, [hq6, [hq7, [hq8, [hq9, hg1560]]]]]]]]]]]
  v5_auto_ops
  have hm160 := merge_10x16_v2 (c.a0 + 1400#64) pb160 hpb160_len
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm160
  ipm have ha1400P consuming [hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9] by hm160
  have hsp1400 : ptsTo (c.a0 + 1400#64) .full pb160 =
      (ptsTo (c.a0 + 1400#64) .full u104 ∗
       ptsTo (c.a0 + 1504#64) .full (leBytes64 encCap) ∗
       ptsTo (c.a0 + 1512#64) .full enc48) := by
    dsimp only [pb160]; simp only [List.append_assoc]
    rw [ptsTo_append (by simp [hu104_len, h48]), ptsTo_append (by simp [h48]),
      hu104_len, leBytes64_length]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  ipm have [ha1400_u, [ha1504, ha1512]] consuming [ha1400P] by (Entails.of_eq hsp1400)
  have hw0_eq : word64OfBytesLE (readSlice (leBytes128 (word128OfBytesLE (readSlice pb160 0 16) 0)) 0 8) 0 =
      word64OfBytesLE (readSlice u104 0 8) 0 := by
    have hl : (readSlice pb160 0 16).length = 16 := readSlice_length (by omega)
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
      List.take_of_length_le (by omega),
      show readSlice (readSlice pb160 0 16) 0 8 = readSlice pb160 0 8 by unfold readSlice; simp [List.take_take]]
    dsimp only [pb160]; simp only [List.append_assoc]; rw [readSlice_append_left (by omega)]
  rw [hw0_eq]
  cases huc_c : v.uc with
  | none =>
    simp only [huc_c] at hucSpec; rcases hucSpec with ⟨hw0, rfl⟩; rw [hw0]; v5_br_t
    ipm have pure _hTriv consuming [hucH] by (Entails.of_eq (AtomSep.pure_true).symm)
    v5_step_jmp
    obtain ⟨x22, hx22⟩ : ∃ x : BitVec 64, _v = .int .w64 x := val_eq_int64 (by assumption)
    subst hx22
    v5_reclaim [hpb0 hpb160P hpbHi] => hpbAll
    v5_reclaim [hg0 ha1400_u] => hg0_1504
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.from_pb,
        huc_c, Bind.bind, Except.bind, Functor.map, Except.map]
    ipm goal apply by (arm1_err_169 c v.sendingHdr encCap x22 0#64 enc48 c.physAvail c.slotsAvail h48
      ⟨herr_pb, Nat.sub_le _ _, Nat.sub_le _ _⟩ rfl); dsimp only [StatesV5Ctx.base, W0, P0, U0]; ipm frame!
  | some u =>
    simp only [huc_c] at hucSpec
    rcases hucSpec with ⟨cEk, cDk, bEk, bDk, vek, vdk, hw0, hw8, hw16, hw24, hw32, hw40, hw96, hauSpec⟩
    rw [hw0]; v5_br_false (add1_ofNat64_beq_zero_false vek.hc63)
    v5_split_u hg0, c.a0, [88, 8, 16, 8, 80, 8, 8, 8, 8, 8, 8, 1152] =>
      [hg0, [h88u, [hg96, [h112u, [hg120, [h200u, [h208u, [h216u, [h224u, [h232u, [h240u, hg248]]]]]]]]]]]
    v5_auto_ops
    rw [hw8, hw24, hw32, hw40]
    have hPpb : (ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb160 ∗
        ptsToUninit (c.pbPtr + 0xa8#64) 0x38) ⊢ |==> ptsToUninit c.pbPtr 0xe0 := by
      ipm enter as [a, [b, d]]; v5_reclaim [a b d] => out
      exact v5_reclaim_bupd_done
    have hP0_224 : (ptsToUninit c.a0 88 ∗ U0 c.a0 88 8 ∗ U0 c.a0 96 16 ∗ U0 c.a0 112 8 ∗
        U0 c.a0 120 80 ∗ U0 c.a0 200 8 ∗ W0 c.a0 208 (BitVec.ofNat 64 u.dk.length) ∗ U0 c.a0 216 8) ⊢
        |==> ptsToUninit c.a0 224 := by
      dsimp only [W0, U0]; ipm enter as [a0, [a1, [a2, [a3, [a4, [a5, [a6, a7]]]]]]]
      v5_reclaim [a0 a1 a2 a3 a4 a5 a6 a7] => out
      exact v5_reclaim_bupd_done
    have hP232 : (U0 c.a0 232 8 ∗ W0 c.a0 240 (BitVec.ofNat 64 cEk) ∗ U0 c.a0 248 1152 ∗
        P0 c.a0 1400 u104) ⊢ |==> U0 c.a0 232 1272 := by
      dsimp only [W0, P0, U0]; ipm enter as [a0, [a1, [a2, a3]]]
      v5_reclaim [a0 a1 a2 a3] => out
      exact v5_reclaim_bupd_done
    have hTo136 : ∀ (herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode)),
        (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
          ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb160 ∗
          ptsToUninit (c.pbPtr + 0xa8#64) 0x38 ∗ m.Heap c.physAvail c.slotsAvail ∗ ucHeap ∗
          OptEncHeap m.Block v.sendingHdr encCap enc48 ∗
          ptsToUninit c.a0 88 ∗ U0 c.a0 88 8 ∗ U0 c.a0 96 16 ∗
          U0 c.a0 112 8 ∗ U0 c.a0 120 80 ∗ U0 c.a0 200 8 ∗
          W0 c.a0 208 (BitVec.ofNat 64 u.dk.length) ∗ U0 c.a0 216 8 ∗
          W0 c.a0 224 bDk ∗ U0 c.a0 232 8 ∗
          W0 c.a0 240 (BitVec.ofNat 64 cEk) ∗ U0 c.a0 248 1152 ∗
          P0 c.a0 1400 u104 ∗ W0 c.a0 1504 encCap ∗
          P0 c.a0 1512 enc48 ∗ U0 c.a0 1560 752 ∗
          ptsToUninit c.a1 8) ⊢
        SWP c 136 [.int .w64 bDk, .int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
          .int .w64 (word64OfBytesLE (readSlice u104 72 8) 0),
          .int .w64 (word64OfBytesLE (readSlice u104 48 8) 0), .int .w64 c.pbPtr,
          .int .w64 (BitVec.ofNat 64 cDk), .int .w64 bEk, .int .w64 (BitVec.ofNat 64 cEk),
          .int .w64 (word64OfBytesLE (readSlice u104 80 8) 0),
          .int .w64 (word64OfBytesLE (readSlice u104 56 8) 0)] := by
      intro herr_pb
      dsimp only [W0, P0, U0]
      ipm enter as [pers hctx, h8, hsretU, hpb0, hpb160P, hpbHi, hheap, hucH, hencH, hg0, h88u,
        hg96, h112u, hg120, h200u, h208, h216u, h224, h232u, h240, hg248, ha1400, ha1504, ha1512,
        hg1560, ha1]
      v5_auto_ops
      cases hau : u.auth with
      | none =>
        simp only [hau] at hauSpec; rcases hauSpec with ⟨hw48, rfl⟩; rw [hw48]; v5_br_t
        ipm have [hekB, hdkB] from hyp hucH
        ipm goal apply by (arm1_err_141 c v.sendingHdr encCap enc48 cEk cDk bEk bDk u.ek u.dk vek vdk h48 _ _ _ hPpb hP0_224 hP232 herr_pb)
        ipm frame!
      | some a =>
        simp only [hau] at hauSpec
        rcases hauSpec with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hw48, hw56, _, hw72, hw80, _, rfl⟩
        rw [hw48, hw56, hw72, hw80]; v5_br_false (add1_ofNat64_beq_zero_false vrk.hc63)
        ipm have [[hrkB, hmkB], [hekB, hdkB]] from hyp hucH
        v5_auto_ops
        v5_opt_dealloc_ite m, bRk, a.rootKey, cRk, vrk, c.physAvail, c.slotsAvail, hrkB, hheap => (
          v5_auto_ops
          v5_opt_dealloc_ite m, bMk, a.macKey, cMk, vmk, c.physAvail, c.slotsAvail, hmkB, hheap => (
            ipm goal apply by (arm1_err_141 c v.sendingHdr encCap enc48 cEk cDk bEk bDk u.ek u.dk vek vdk h48 _ _ _ hPpb hP0_224 hP232 herr_pb)
            ipm frame!))
    by_cases hdk2400 : u.dk.length = 0x960
    · v5_br_false (show (BitVec.ofNat 64 u.dk.length != 0x960#64) = false by rw [hdk2400]; decide)
      v5_auto_ops; rw [hw16]
      by_cases hek1152 : u.ek.length = 0x480
      · v5_br_false (show (BitVec.ofNat 64 u.ek.length != 0x480#64) = false by rw [hek1152]; decide)
        v5_auto_ops
        cases hau : u.auth with
        | none =>
          simp only [hau] at hauSpec; rcases hauSpec with ⟨hw48, rfl⟩; rw [hw48]; v5_br_t
          ipm have [hekB, hdkB] from hyp hucH
          have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
            simp [States.from_pb, hpb,
              CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.from_pb,
              huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent.from_pb,
              hdk2400, hek1152, DECAPSULATION_KEY_SIZE, ENCAPSULATION_KEY_SIZE, hau,
              Bind.bind, Except.bind, Functor.map, Except.map]
          ipm goal apply by (arm1_err_141 c v.sendingHdr encCap enc48 cEk cDk bEk bDk u.ek u.dk vek vdk h48 _ _ _ hPpb hP0_224 hP232 herr_pb)
          ipm frame!
        | some a =>
          simp only [hau] at hauSpec
          rcases hauSpec with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hw48, hw56, hw64, hw72, hw80, hw88, rfl⟩
          rw [hw48, hw56, hw72, hw80]; v5_br_false (add1_ofNat64_beq_zero_false vrk.hc63)
          ipm have [[hrkB, hmkB], [hekB, hdkB]] from hyp hucH
          have hpb_enc (o n : Nat) (ho : o + n ≤ 48) : readSlice pb160 (112 + o) n = readSlice enc48 o n := by
            dsimp only [pb160]; unfold readSlice
            rw [List.drop_append, List.drop_of_length_le (by simp [hu104_len]),
              show (u104 ++ leBytes64 encCap).length = 112 by simp [hu104_len],
              show 112 + o - 112 = o by omega, List.nil_append]
          ipm goal apply by (arm1_b53_clone c v u a cEk cDk cRk cMk bEk bDk bRk bMk encCap vek vdk vrk vmk
            u104 pb160 enc48 hpb huc_c hdk2400 hek1152 hau hu104_len
            hpb160_len h48 hw64 hw88 hw96 hpb_enc)
          ipm frame!
      · v5_br_true (ofNat64_ne_beq_false (by have := vek.hle; have := vek.hc63; omega) (by decide) hek1152)
        have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
          simp [States.from_pb, hpb,
            CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.from_pb,
            huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent.from_pb,
            hek1152, ENCAPSULATION_KEY_SIZE, Bind.bind, Except.bind, Functor.map, Except.map]
        ipm goal apply by (hTo136 herr_pb); ipm frame!
    · v5_br_true (ofNat64_ne_beq_false (by have := vdk.hle; have := vdk.hc63; omega) (by decide) hdk2400)
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.from_pb,
          huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent.from_pb,
          hdk2400, DECAPSULATION_KEY_SIZE, Bind.bind, Except.bind, Functor.map, Except.map]
      ipm goal apply by (hTo136 herr_pb); ipm frame!

end Arm1

/-- Top-level V5 theorem for Arm 1 (`KeysSampled`, entry block `B49`). -/
public theorem states_from_pb_arm1_ok
    {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (hpl : SpqrStatesFromPbPlacement pl)
    (pbPtr sretPtr : BitVec 64) (pb : V1State) (v : V1State.Chunked.KeysSampled)
    (physAvail slotsAvail : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl)
    (hpb : pb.innerState = some (.keysSampled v)) :
    AbiCallOk onExit (pl.atomAddr statesFromPbAtom.id) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
        (statesFromPbStackNeed deps)) := by
  refine states_from_pb_v5_bridge m deps hpl pbPtr sretPtr pb physAvail slotsAvail hmax_or hctx ?_
  intro c x1 x2 x3 x4 x5 x6 v0 v1 v2 v3 v4 hcpb
  have hpb' : c.pb.innerState = some (.keysSampled v) := hcpb ▸ hpb
  have hdisc_ne : BitVec.ofNat 64 (0x8000000000000000 + 1) + 2#64 ≠ 0#64 := by decide
  ipm enter as [pers hctx', h8, ha0, ha1, hsretU, hpbOwn, hheap]
  dsimp only [V1StatePBOwn]; rw [hpb']
  ipm have ⟨pure tail56, pure hpbB, hdisc, hchunk, hpbHi⟩ from hyp hpbOwn
  ipm goal apply by (wp_entry_b0_to_b2 c x1 x2 x3 x4 x5 x6 v0 v1 v2 v3 v4
    (BitVec.ofNat 64 (0x8000000000000000 + 1))
    (ctx ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ChunkedKeysSampledPBOwn m.Block (c.pbPtr + 8#64) .full v ∗
      ptsTo (c.pbPtr + 0xa8#64) .full tail56 ∗ m.Heap c.physAvail c.slotsAvail)
    hdisc_ne ?_)
  · ipm frame!
  · ipm enter as [h8, [hdisc, [pers hctx2, [ha0, [ha1, [hsretU, [hchunk, [hpbHi, hheap]]]]]]]]
    ipm goal apply by (wp_entry_b2_arm c (ctx_ro_jt hctx) x1 x2 x3 x4 x5 x6 v3 v4 1 (by decide)
      49 _
      (ptsToUninit (c.allocaBase 0) 8 ∗ ptsToU64 c.pbPtr .full (BitVec.ofNat 64 (0x8000000000000000 + 1)) ∗
        ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        ChunkedKeysSampledPBOwn m.Block (c.pbPtr + 8#64) .full v ∗
        ptsTo (c.pbPtr + 0xa8#64) .full tail56 ∗ m.Heap c.physAvail c.slotsAvail)
      ⟨rfl, rfl⟩ ?_)
    · ipm frame!
    · ipm enter as [pers hctx3, [h8, [hdisc, [ha0, [ha1, [hsretU, [hchunk, [hpbHi, hheap]]]]]]]]
      dsimp only [ptsToU64]
      have htail56 : tail56.length = 56 := hpbB.2
      v5_reclaim [hdisc] => hpb0
      v5_reclaim [hpbHi] => hpbHiU
      ipm goal apply by (wp_arm1_keysSampled c v hpb'); ipm frame!

/-! ## 2. Arm 8: `EkReceivedCt1Sampled` (`B78`, 61 blocks) -/

private structure UcRaw where
  capEs : Nat
  ptrEs : BitVec 64
  capEk : Nat
  ptrEk : BitVec 64
  capCt1 : Nat
  ptrCt1 : BitVec 64
  w0 : BitVec 64
  w1 : BitVec 64
  w2 : BitVec 64
  w3 : BitVec 64
  w4 : BitVec 64
  w5 : BitVec 64

private structure UcRawProps (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) : Prop where
  ves : VecProps r.ptrEs u.es r.capEs
  vek : VecProps r.ptrEk u.ek r.capEk
  vct1 : VecProps r.ptrCt1 u.ct1 r.capCt1

private def UcRaw.bytes (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) : List (BitVec 8) :=
  leBytes64 (BitVec.ofNat 64 r.capEs) ++ leBytes64 r.ptrEs ++ leBytes64 (BitVec.ofNat 64 u.es.length) ++
  leBytes64 (BitVec.ofNat 64 r.capEk) ++ leBytes64 r.ptrEk ++ leBytes64 (BitVec.ofNat 64 u.ek.length) ++
  leBytes64 (BitVec.ofNat 64 r.capCt1) ++ leBytes64 r.ptrCt1 ++ leBytes64 (BitVec.ofNat 64 u.ct1.length) ++
  leBytes64 r.w0 ++ leBytes64 r.w1 ++ leBytes64 r.w2 ++
  leBytes64 r.w3 ++ leBytes64 r.w4 ++ leBytes64 r.w5 ++ leBytes64 u.epoch

private theorem UcRaw.bytes_len (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) :
    (r.bytes u).length = 128 := by simp [UcRaw.bytes]

private def UcRaw.Slots (ptr : BitVec 64) (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) :
    SepProp :=
  ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 r.capEs)) ∗ ptsTo (ptr + 8#64) .full (leBytes64 r.ptrEs) ∗
  ptsTo (ptr + 16#64) .full (leBytes64 (BitVec.ofNat 64 u.es.length)) ∗
  ptsTo (ptr + 24#64) .full (leBytes64 (BitVec.ofNat 64 r.capEk)) ∗
  ptsTo (ptr + 32#64) .full (leBytes64 r.ptrEk) ∗
  ptsTo (ptr + 40#64) .full (leBytes64 (BitVec.ofNat 64 u.ek.length)) ∗
  ptsTo (ptr + 48#64) .full (leBytes64 (BitVec.ofNat 64 r.capCt1)) ∗
  ptsTo (ptr + 56#64) .full (leBytes64 r.ptrCt1) ∗
  ptsTo (ptr + 64#64) .full (leBytes64 (BitVec.ofNat 64 u.ct1.length)) ∗
  ptsTo (ptr + 72#64) .full (leBytes64 r.w0) ∗ ptsTo (ptr + 80#64) .full (leBytes64 r.w1) ∗
  ptsTo (ptr + 88#64) .full (leBytes64 r.w2) ∗ ptsTo (ptr + 96#64) .full (leBytes64 r.w3) ∗
  ptsTo (ptr + 104#64) .full (leBytes64 r.w4) ∗ ptsTo (ptr + 112#64) .full (leBytes64 r.w5) ∗
  ptsTo (ptr + 120#64) .full (leBytes64 u.epoch)

private def UcRaw.OptAuthHeap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) :
    Option ProtoAuthenticator → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp
  | none, w0, _, _, _, _, _ => ⌜w0 = vecNoneNicheWord⌝
  | some a, w0, w1, w2, w3, w4, w5 =>
      ∃ₛ cRk : Nat, ∃ₛ cMk : Nat,
        ⌜VecProps w1 a.rootKey cRk ∧ VecProps w4 a.macKey cMk ∧
          w0 = BitVec.ofNat 64 cRk ∧ w2 = BitVec.ofNat 64 a.rootKey.length ∧
          w3 = BitVec.ofNat 64 cMk ∧ w5 = BitVec.ofNat 64 a.macKey.length⌝ ∗
        IteBuf m w1 a.rootKey cRk ∗ IteBuf m w4 a.macKey cMk

private def UcRaw.Heap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) : SepProp :=
  IteBuf m r.ptrEs u.es r.capEs ∗ IteBuf m r.ptrEk u.ek r.capEk ∗
  IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗ UcRaw.OptAuthHeap m u.auth r.w0 r.w1 r.w2 r.w3 r.w4 r.w5

private theorem ucSlots_eq_bytes (ptr : BitVec 64) (u : V1State.Unchunked.Ct1SentEkReceived)
    (r : UcRaw) : r.Slots ptr u = ptsTo ptr .full (r.bytes u) := by
  dsimp only [UcRaw.Slots, UcRaw.bytes]; simp only [List.append_assoc]
  iterate 15 rw [ptsTo_append (by simp), leBytes64_length]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

private theorem unpack_uc_arm8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (u : V1State.Unchunked.Ct1SentEkReceived) :
    UnchunkedCt1SentEkReceivedPBOwn m.Block ptr .full u ⊢
      ∃ₛ r : UcRaw, ⌜UcRawProps u r⌝ ∗ ptsTo ptr .full (r.bytes u) ∗ r.Heap m u := by
  dsimp only [UnchunkedCt1SentEkReceivedPBOwn, LibsignalBinary.Proofs.Spqr.Defs.SpqrByteVecOwn]
  simp only [↓reduceIte]
  ipm enter as [pure _hptr, [hes, [hek, [hct1, [hauth, hepoch]]]]]
  ipm have ⟨pure cEs, pure bEs, pure hEsP, hcEs, hbEs, hlEs, hEsB⟩ from hyp hes
  ipm have ⟨pure cEk, pure bEk, pure hEkP, hcEk, hbEk, hlEk, hEkB⟩ from hyp hek
  ipm have ⟨pure cCt, pure bCt, pure hCtP, hcCt, hbCt, hlCt, hCtB⟩ from hyp hct1
  rcases hEsP with ⟨_, hEsLe, hEs63, hEsNe, hEsBnd⟩
  rcases hEkP with ⟨_, hEkLe, hEk63, hEkNe, hEkBnd⟩
  rcases hCtP with ⟨_, hCtLe, hCt63, hCtNe, hCtBnd⟩
  cases hau : u.auth with
  | none =>
    dsimp only [OptProtoAuthenticatorOwn, hau]
    ipm have ⟨pure t40, pure ht40, haN, haTP⟩ from hyp hauth
    have h40 : t40.length = 40 := ht40.2
    have hsp40 : ptsTo (ptr + 0x48#64 + 8#64) .full t40 =
        (ptsTo (ptr + 80#64) .full (leBytes64 (word64OfBytesLE (readSlice t40 0 8) 0)) ∗
         ptsTo (ptr + 88#64) .full (leBytes64 (word64OfBytesLE (readSlice t40 8 8) 0)) ∗
         ptsTo (ptr + 96#64) .full (leBytes64 (word64OfBytesLE (readSlice t40 16 8) 0)) ∗
         ptsTo (ptr + 104#64) .full (leBytes64 (word64OfBytesLE (readSlice t40 24 8) 0)) ∗
         ptsTo (ptr + 112#64) .full (leBytes64 (word64OfBytesLE (readSlice t40 32 8) 0))) := by
      have ms (o a n : Nat) (hb : a + 8 + n ≤ 40 := by decide) :
          (ptsTo (ptr + BitVec.ofNat 64 o) .full (readSlice t40 a 8) ∗
           ptsTo (ptr + BitVec.ofNat 64 (o + 8)) .full (readSlice t40 (a + 8) n)) =
          ptsTo (ptr + BitVec.ofNat 64 o) .full (readSlice t40 a (8 + n)) := by
        rw [merge_pts_off _ _ (readSlice_length (by omega)) (readSlice_length (by omega)) rfl (by omega),
          readSlice_adj_append t40 a 8 n (by omega)]
      rw [leBytes64_word64_readSlice8 t40 0 (by omega), leBytes64_word64_readSlice8 t40 8 (by omega),
        leBytes64_word64_readSlice8 t40 16 (by omega), leBytes64_word64_readSlice8 t40 24 (by omega),
        leBytes64_word64_readSlice8 t40 32 (by omega), ms 104 24 8, ms 96 16 16, ms 88 8 24, ms 80 0 32,
        show readSlice t40 0 40 = t40 by unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h40)],
        show ptr + 0x48#64 + 8#64 = ptr + 80#64 by rw [BitVec.add_assoc]; rfl]
    ipm have [hw1, [hw2, [hw3, [hw4, hw5]]]] consuming [haTP] by (Entails.of_eq hsp40)
    let r : UcRaw := ⟨cEs, bEs, cEk, bEk, cCt, bCt, vecNoneNicheWord,
      word64OfBytesLE (readSlice t40 0 8) 0, word64OfBytesLE (readSlice t40 8 8) 0,
      word64OfBytesLE (readSlice t40 16 8) 0, word64OfBytesLE (readSlice t40 24 8) 0,
      word64OfBytesLE (readSlice t40 32 8) 0⟩
    ipm goal exists r; ipm goal split left []
    · ipm goal pure; exact ⟨⟨hEsLe, hEs63, hEsNe, hEsBnd⟩, ⟨hEkLe, hEk63, hEkNe, hEkBnd⟩,
        ⟨hCtLe, hCt63, hCtNe, hCtBnd⟩⟩
    rw [← ucSlots_eq_bytes ptr u r]
    dsimp only [UcRaw.Slots, UcRaw.Heap, UcRaw.OptAuthHeap, IteBuf, ptsToU64, r]
    simp only [hau, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; ipm frame!
  | some a =>
    dsimp only [OptProtoAuthenticatorOwn, hau, ProtoAuthenticatorOwn,
      LibsignalBinary.Proofs.Spqr.Defs.SpqrByteVecOwn]
    ipm have [pure _haB, [hrk, hmk]] from hyp hauth
    ipm have ⟨pure cRk, pure bRk, pure hRkP, hcR, hbR, hlR, hRkB⟩ from hyp hrk
    ipm have ⟨pure cMk, pure bMk, pure hMkP, hcM, hbM, hlM, hMkB⟩ from hyp hmk
    rcases hRkP with ⟨_, hRLe, hR63, hRNe, hRBnd⟩; rcases hMkP with ⟨_, hMLe, hM63, hMNe, hMBnd⟩
    let r : UcRaw := ⟨cEs, bEs, cEk, bEk, cCt, bCt, BitVec.ofNat 64 cRk, bRk,
      BitVec.ofNat 64 a.rootKey.length, BitVec.ofNat 64 cMk, bMk, BitVec.ofNat 64 a.macKey.length⟩
    ipm goal exists r; ipm goal split left []
    · ipm goal pure; exact ⟨⟨hEsLe, hEs63, hEsNe, hEsBnd⟩, ⟨hEkLe, hEk63, hEkNe, hEkBnd⟩,
        ⟨hCtLe, hCt63, hCtNe, hCtBnd⟩⟩
    rw [← ucSlots_eq_bytes ptr u r]
    ipm goal split right [hEsB, hEkB, hCtB, hRkB, hMkB]
    · dsimp only [UcRaw.Slots, ptsToU64, r]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; ipm frame!
    · dsimp only [UcRaw.Heap, UcRaw.OptAuthHeap, IteBuf, r]; simp only [hau]
      ipm goal split left [hEsB]; · ipm goal exact hEsB
      ipm goal split left [hEkB]; · ipm goal exact hEkB
      ipm goal split left [hCtB]; · ipm goal exact hCtB
      ipm goal exists cRk; ipm goal exists cMk
      ipm goal split left []; · ipm goal pure; exact ⟨⟨hRLe, hR63, hRNe, hRBnd⟩, ⟨hMLe, hM63, hMNe, hMBnd⟩,
        rfl, trivial, rfl, trivial⟩
      ipm frame!

private theorem repack_ucSlots_none_arm8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw)
    (hptr : ptr.toNat + 0x80 ≤ 2 ^ 64) (hp : UcRawProps u r)
    (hnone : u.auth = none) (hw0 : r.w0 = vecNoneNicheWord) :
    (r.Slots ptr u ∗ IteBuf m r.ptrEs u.es r.capEs ∗ IteBuf m r.ptrEk u.ek r.capEk ∗
      IteBuf m r.ptrCt1 u.ct1 r.capCt1) ⊢ UnchunkedCt1SentEkReceivedPBOwn m.Block ptr .full u := by
  dsimp only [UcRaw.Slots, UnchunkedCt1SentEkReceivedPBOwn]; rw [hnone, hw0]
  dsimp only [OptProtoAuthenticatorOwn]
  ipm enter as [[h0, [h8, [h10, [h18, [h20, [h28, [h30, [h38, [h40, [h48, [h50, [h58, [h60, [h68, [h70, h78]]]]]]]]]]]]]]],
    [hesB, [hekB, hctB]]]
  have hes := pack_byteVec_hdr m ptr u.es r.capEs r.ptrEs (by omega)
    hp.ves.hle hp.ves.hc63 hp.ves.hne hp.ves.hbnd
  have hek := pack_byteVec_hdr m (ptr + 0x18#64) u.ek r.capEk r.ptrEk
    (add_ofNat_bound hptr (by decide)) hp.vek.hle hp.vek.hc63 hp.vek.hne hp.vek.hbnd
  have hct := pack_byteVec_hdr m (ptr + 0x30#64) u.ct1 r.capCt1 r.ptrCt1
    (add_ofNat_bound hptr (by decide)) hp.vct1.hle hp.vct1.hc63 hp.vct1.hne hp.vct1.hbnd
  dsimp only [ptsToU64, IteBuf] at hes hek hct ⊢
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hes hek hct
  ipm have hEsO consuming [h0, h8, h10, hesB] by hes
  ipm have hEkO consuming [h18, h20, h28, hekB] by hek
  ipm have hCtO consuming [h30, h38, h40, hctB] by hct
  set t40 := leBytes64 r.w1 ++ leBytes64 r.w2 ++ leBytes64 r.w3 ++ leBytes64 r.w4 ++ leBytes64 r.w5
  have hm40 : (ptsTo (ptr + 80#64) .full (leBytes64 r.w1) ∗
      ptsTo (ptr + 88#64) .full (leBytes64 r.w2) ∗ ptsTo (ptr + 96#64) .full (leBytes64 r.w3) ∗
      ptsTo (ptr + 104#64) .full (leBytes64 r.w4) ∗ ptsTo (ptr + 112#64) .full (leBytes64 r.w5)) =
      ptsTo (ptr + 80#64) .full t40 := by
    dsimp only [t40]; simp only [List.append_assoc]
    iterate 4 rw [ptsTo_append (by simp), leBytes64_length]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  ipm have ht40P consuming [h50, h58, h60, h68, h70] by (Entails.of_eq hm40)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  ipm goal split left []; · ipm goal pure; exact hptr
  ipm goal split left [hEsO]; · ipm goal exact hEsO
  ipm goal split left [hEkO]; · ipm goal exact hEkO
  ipm goal split left [hCtO]; · ipm goal exact hCtO
  ipm goal split right [h78]; swap; · ipm goal exact h78
  ipm goal exists t40
  ipm goal split left []; · ipm goal pure; exact ⟨add_ofNat_bound hptr (by decide), by simp [t40]⟩
  ipm frame!

private theorem readSlice_u24_mid8 (u24 u128 : List (BitVec 8)) (hu24 : u24.length = 24)
    (h128 : u128.length = 128) :
    readSlice (writeSlice (writeSlice u24 0 [(readSlice (u128.drop 8) 0 1).headD 0#8]) 1
        (leBytes128 (word128OfBytesLE (readSlice u128 9 16) 0))) 8 8 = readSlice u128 16 8 := by
  have hl : (readSlice u128 9 16).length = 16 := readSlice_length (by omega)
  have h16 : leBytes128 (word128OfBytesLE (readSlice u128 9 16) 0) = readSlice u128 9 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
      List.take_of_length_le (by omega)]
  set w1 := writeSlice u24 0 [(readSlice (u128.drop 8) 0 1).headD 0#8]
  have hw1 : w1.length = 24 := (writeSlice_length_eq (by simp [hu24])).trans hu24
  rw [h16]; unfold writeSlice readSlice
  rw [List.append_assoc, List.drop_append, List.drop_of_length_le (by simp [hw1]), List.length_take,
    hw1, show min 1 24 = 1 from rfl, show 8 - 1 = 7 from rfl, List.nil_append, List.drop_append,
    List.take_append_of_le_length (by simp [List.length_drop, h128]),
    List.drop_take, List.drop_drop, List.take_take]; rfl

private theorem word64_readSlice0_of_leBytes128 (bs : List (BitVec 8)) (hbs : 16 ≤ bs.length) :
    word64OfBytesLE (readSlice (leBytes128 (word128OfBytesLE (readSlice bs 0 16) 0)) 0 8) 0 =
      word64OfBytesLE (readSlice bs 0 8) 0 := by
  have hl : (readSlice bs 0 16).length = 16 := readSlice_length (by omega)
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]
  unfold readSlice; rw [List.drop_zero, List.drop_zero, List.take_take]; rfl

section Arm8

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) spqrV5Fn)

private theorem arm8_err_162 (x20 x21 : BitVec 64) (pa sa : Nat)
    (Ppb Pa0 : SepProp)
    (hPpb : Ppb ⊢ |==> ptsToUninit c.pbPtr 0xe0)
    (hPa0 : Pa0 ⊢ |==> ptsToUninit c.a0 2312)
    (he : c.errOk .stateDecode pa sa) (hx20 : x20.truncate 8 = 0#8) :
    (ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      Ppb ∗ m.Heap pa sa ∗ Pa0 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 162 [.int .w64 c.sretPtr, .int .w64 x21, .int .w64 x20] := by
  ipm enter as [h8, hsretU, hpb, hheap, ha0, ha1]
  dsimp only [sretInitOwn]; rw [he.1]
  ipm have [hs20, ⟨pure tail, pure htl, hsTail⟩] from hyp hsretU
  v5_split_u hs20, c.sretPtr, [8, 8, 8, 8] => [hs0, [hs8, [hs10, hs18]]]
  v5_step_jmp
  ipm update hpbU consuming [hpb] by hPpb
  ipm update ha0U consuming [ha0] by hPa0
  ipm have herrO consuming [hs8, hs10, hs18] by
    (pack_err_3u64_sd_p c.sretPtr x20 0xffffffffffffffff#64 x21 c.hsret hx20)
  ipm goal apply by (wp_err_441 c .stateDecode tail pa sa he.1 htl he.2.1 he.2.2)
  ipm frame!

private theorem arm8_err_160 (optEnc : Option PolynomialEncoder) (encCap x20 x21 : BitVec 64)
    (enc48 : List (BitVec 8)) (pa sa : Nat) (h48 : enc48.length = 48)
    (Ppb P0_1528 : SepProp)
    (hPpb : Ppb ⊢ |==> ptsToUninit c.pbPtr 0xe0)
    (hP0 : P0_1528 ⊢ |==> ptsToUninit c.a0 1528)
    (he : c.errOk .stateDecode pa sa) (hx20 : x20.truncate 8 = 0#8) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      Ppb ∗ m.Heap pa sa ∗ P0_1528 ∗ W0 c.a0 1528 encCap ∗ P0 c.a0 1536 enc48 ∗
      U0 c.a0 1584 728 ∗ ptsToUninit c.a1 8 ∗ OptEncHeap m.Block optEnc encCap enc48) ⊢
      SWP c 160 [.int .w64 c.sretPtr, .int .w64 x21, .int .w64 x20] := by
  dsimp only [W0, P0, U0]
  ipm enter as [pers hctx, h8, hsretU, hpb, hheap, hg0, h1528, h1536, hg1584, ha1, hencH]
  v5_auto_ops
  cases optEnc with
  | none =>
    dsimp only [OptEncHeap]; ipm have pure hnone from hyp hencH; rw [hnone]; v5_br_t
    have hPa0 : (P0_1528 ∗ ptsTo (c.a0 + 1528#64) .full (leBytes64 vecNoneNicheWord) ∗
        ptsTo (c.a0 + 1536#64) .full enc48 ∗ ptsToUninit (c.a0 + 1584#64) 728) ⊢
        |==> ptsToUninit c.a0 2312 := by
      ipm enter as [a0, [a1, [a2, a3]]]; ipm update a0u consuming [a0] by hP0
      v5_reclaim [a0u a1 a2 a3] => out; exact v5_reclaim_bupd_done
    ipm goal apply by (arm8_err_162 c x20 x21 pa sa Ppb _ hPpb hPa0 he hx20); ipm frame!
  | some epb =>
    dsimp only [OptEncHeap]; ipm have ⟨pure cap0, pure hcP, hcore⟩ from hyp hencH; rcases hcP with ⟨hc0, rfl⟩
    v5_br_false (add1_ofNat64_beq_zero_false hc0)
    have hr := v2_repack_optPolyEnc_some m (c.a0 + 1528#64) epb cap0 enc48
      (add_ofNat_bound c.hab (by decide)) hc0 h48
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hr
    ipm have hproto consuming [h1528, h1536, hcore] by hr
    v5_auto_ops
    v5_call_drop_enc m, (c.a0 + 1528#64), (pbToProtoPolyEncoder epb), pa, sa,
      hproto, hheap, add_ofNat_bound c.hab (by decide), pa', hpa', h1528u
    v5_auto_steps; v5_jump_fast
    have hPa0 : (P0_1528 ∗ ptsToUninit (c.a0 + 1528#64) 56 ∗ ptsToUninit (c.a0 + 1584#64) 728) ⊢
        |==> ptsToUninit c.a0 2312 := by
      ipm enter as [a0, [a1, a2]]; ipm update a0u consuming [a0] by hP0
      v5_reclaim [a0u a1 a2] => out; exact v5_reclaim_bupd_done
    ipm goal apply by (arm8_err_162 c x20 x21 pa' sa Ppb _ hPpb hPa0
      ⟨he.1, by have := he.2.1; omega, he.2.2⟩ hx20)
    ipm frame!

private theorem arm8_err_505 (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw)
    (hp : UcRawProps u r) (x21 : BitVec 64) (pa sa : Nat)
    (Ppb P0_112 P120_2192 : SepProp)
    (hPpb : Ppb ⊢ |==> ptsToUninit c.pbPtr 0xe0)
    (hP0 : P0_112 ⊢ |==> ptsToUninit c.a0 112)
    (hP120 : P120_2192 ⊢ |==> U0 c.a0 120 2192)
    (he : c.errOk .stateDecode pa sa) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      Ppb ∗ m.Heap pa sa ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗ P0_112 ∗
      W0 c.a0 112 (BitVec.ofNat 64 r.capCt1) ∗ P120_2192 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 505 [.int .w64 c.sretPtr, .int .w64 x21, .int .w64 r.ptrCt1] := by
  dsimp only [W0, U0] at hP120 ⊢
  ipm enter as [pers hctx, h8, hsretU, hpb, hheap, hctB, hg0, h112, hg120, ha1]
  have hPa0 : (P0_112 ∗ ptsTo (c.a0 + 112#64) .full (leBytes64 (BitVec.ofNat 64 r.capCt1)) ∗
      P120_2192) ⊢ |==> ptsToUninit c.a0 2312 := by
    ipm enter as [a0, [a1, a2]]
    ipm update a0u consuming [a0] by hP0
    ipm update a2u consuming [a2] by hP120
    v5_reclaim [a0u a1 a2u] => out; exact v5_reclaim_bupd_done
  v5_auto_ops
  by_cases hc : r.capCt1 = 0
  · ipm have pure _hTriv consuming [hctB] by
      ((show IteBuf m r.ptrCt1 u.ct1 r.capCt1 ⊢ emp by dsimp only [IteBuf]; simp only [hc, ↓reduceIte]; exact Entails.rfl).trans
        (Entails.of_eq (AtomSep.pure_true).symm))
    v5_br_true (ofNat64_beq_zero_true hc)
    v5_step_jmp
    ipm goal apply by (arm8_err_162 c 0#64 x21 pa sa Ppb _ hPpb hPa0 he rfl); ipm frame!
  · v5_br_false (ofNat64_beq_zero_false hp.vct1.hc63 hc)
    v5_auto_ops
    ipm goal apply by (wpOps_call_ipm (sym := 5) (cc := 4)
      (spec := StatesFromPbV2Defs.deallocV5Spec m r.ptrCt1 r.capCt1 pa sa)
      ⟨r.ptrCt1, r.capCt1, pa, sa, rfl⟩)
    ipm goal split left [hctB, hheap]
    · dsimp only [StatesFromPbV2Defs.deallocV5Spec, v5A64, ProofLib.V4.envGetList, ProofLib.V4.envGet,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        ProofLib.V4.Val.as64]
      ipm update _hU consuming [hctB] by (iteBuf_to_uninit m r.ptrCt1 u.ct1 r.capCt1 hp.vct1)
      ipm have [_hu, _hblk] consuming [_hU] by (ite_emp_ne_zero hc)
      ipm goal apply by (AtomSep.bupd_intro _)
      ipm goal split left []
      · ipm goal pure; exact ⟨by bv_omega, hp.vct1.hne⟩
      · ipm frame!
    ipm intro pure _rets, _hPost
    dsimp only [StatesFromPbV2Defs.deallocV5Spec]
    ipm have [pure _hrets, hheap] from hyp _hPost; subst _hrets
    dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
    v5_auto_steps; v5_jump_fast
    ipm goal apply by (arm8_err_162 c 0#64 x21 pa sa Ppb _ hPpb hPa0 he rfl); ipm frame!

private theorem arm8_err_502 (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw)
    (hp : UcRawProps u r) (x21 : BitVec 64) (pa sa : Nat)
    (Ppb P0_112 P120_104 P232_2080 : SepProp)
    (hPpb : Ppb ⊢ |==> ptsToUninit c.pbPtr 0xe0)
    (hP0 : P0_112 ⊢ |==> ptsToUninit c.a0 112)
    (hP120 : P120_104 ⊢ |==> U0 c.a0 120 104)
    (hP232 : P232_2080 ⊢ |==> U0 c.a0 232 2080)
    (he : c.errOk .stateDecode pa sa) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      Ppb ∗ m.Heap pa sa ∗ IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗
      P0_112 ∗ W0 c.a0 112 (BitVec.ofNat 64 r.capCt1) ∗ P120_104 ∗
      W0 c.a0 224 r.ptrEk ∗ P232_2080 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 502 [.int .w64 c.sretPtr, .int .w64 x21, .int .w64 r.ptrCt1,
        .int .w64 (BitVec.ofNat 64 r.capEk)] := by
  dsimp only [W0, U0] at hP120 hP232 ⊢
  ipm enter as [pers hctx, h8, hsretU, hpb, hheap, hekB, hctB, hg0, h112, hg120, h224, hg232, ha1]
  have hP120_all : (P120_104 ∗ ptsTo (c.a0 + 224#64) .full (leBytes64 r.ptrEk) ∗ P232_2080) ⊢
      |==> U0 c.a0 120 2192 := by
    dsimp only [U0]; ipm enter as [a0, [a1, a2]]
    ipm update a0u consuming [a0] by hP120
    ipm update a2u consuming [a2] by hP232
    v5_reclaim [a0u a1 a2u] => out; exact v5_reclaim_bupd_done
  v5_auto_ops
  by_cases hc : r.capEk = 0
  · ipm have pure _hTriv consuming [hekB] by
      ((show IteBuf m r.ptrEk u.ek r.capEk ⊢ emp by dsimp only [IteBuf]; simp only [hc, ↓reduceIte]; exact Entails.rfl).trans
        (Entails.of_eq (AtomSep.pure_true).symm))
    v5_br_true (ofNat64_beq_zero_true hc)
    ipm goal apply by (arm8_err_505 c u r hp x21 pa sa Ppb P0_112 _ hPpb hP0 hP120_all he)
    dsimp only [W0]; ipm frame!
  · v5_br_false (ofNat64_beq_zero_false hp.vek.hc63 hc)
    v5_step_jmp
    v5_auto_ops
    ipm goal apply by (wpOps_call_ipm (sym := 5) (cc := 4)
      (spec := StatesFromPbV2Defs.deallocV5Spec m r.ptrEk r.capEk pa sa)
      ⟨r.ptrEk, r.capEk, pa, sa, rfl⟩)
    ipm goal split left [hekB, hheap]
    · dsimp only [StatesFromPbV2Defs.deallocV5Spec, v5A64, ProofLib.V4.envGetList, ProofLib.V4.envGet,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        ProofLib.V4.Val.as64]
      ipm update _hU consuming [hekB] by (iteBuf_to_uninit m r.ptrEk u.ek r.capEk hp.vek)
      ipm have [_hu, _hblk] consuming [_hU] by (ite_emp_ne_zero hc)
      ipm goal apply by (AtomSep.bupd_intro _)
      ipm goal split left []
      · ipm goal pure; exact ⟨by bv_omega, hp.vek.hne⟩
      · ipm frame!
    ipm intro pure _rets, _hPost
    dsimp only [StatesFromPbV2Defs.deallocV5Spec]
    ipm have [pure _hrets, hheap] from hyp _hPost; subst _hrets
    dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
    v5_auto_steps; v5_jump_fast
    ipm goal apply by (arm8_err_505 c u r hp x21 pa sa Ppb P0_112 _ hPpb hP0 hP120_all he)
    dsimp only [W0]; ipm frame!

private theorem arm8_err_496 (dstRk dstMk : BitVec 64) (a : ProtoAuthenticator)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (hp : UcRawProps u r) (pa sa : Nat)
    (Ppb P120_80 P240_2072 : SepProp)
    (hPpb : Ppb ⊢ |==> ptsToUninit c.pbPtr 0xe0)
    (hP120 : P120_80 ⊢ |==> U0 c.a0 120 80)
    (hP240 : P240_2072 ⊢ |==> U0 c.a0 240 2072)
    (he : c.errOk .stateDecode pa sa) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      Ppb ∗ m.Heap pa sa ∗ ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m r.ptrEs u.es r.capEs ∗ IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗
      ptsToUninit c.a0 112 ∗ W0 c.a0 112 (BitVec.ofNat 64 r.capCt1) ∗ P120_80 ∗
      W0 c.a0 200 dstMk ∗ U0 c.a0 208 8 ∗ W0 c.a0 216 r.ptrEs ∗ W0 c.a0 224 r.ptrEk ∗
      W0 c.a0 232 dstRk ∗ P240_2072 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 496 [.int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 a.macKey.length),
        .int .w64 (BitVec.ofNat 64 a.rootKey.length), .int .w64 r.ptrCt1,
        .int .w64 (BitVec.ofNat 64 r.capEk), .int .w64 (BitVec.ofNat 64 r.capEs)] := by
  dsimp only [W0, U0] at hP120 hP240 ⊢
  ipm enter as [pers hctx, h8, hsretU, hpb, hheap, hrkC, hmkC, hesB, hekB, hctB, hg0, h112, hg120,
    h200, hg208, h216, h224, h232, hg240, ha1]
  have hP0_112 : ptsToUninit c.a0 112 ⊢ |==> ptsToUninit c.a0 112 := AtomSep.bupd_intro _
  have hP120_104 : (P120_80 ∗ ptsTo (c.a0 + 200#64) .full (leBytes64 dstMk) ∗
      ptsToUninit (c.a0 + 208#64) 8 ∗ ptsTo (c.a0 + 216#64) .full (leBytes64 r.ptrEs)) ⊢
      |==> U0 c.a0 120 104 := by
    dsimp only [U0]; ipm enter as [a0, [a1, [a2, a3]]]
    ipm update a0u consuming [a0] by hP120
    v5_reclaim [a0u a1 a2 a3] => out; exact v5_reclaim_bupd_done
  have hP232_2080 : (ptsTo (c.a0 + 232#64) .full (leBytes64 dstRk) ∗ P240_2072) ⊢
      |==> U0 c.a0 232 2080 := by
    dsimp only [U0]; ipm enter as [a0, a1]
    ipm update a1u consuming [a1] by hP240
    v5_reclaim [a0 a1u] => out; exact v5_reclaim_bupd_done
  have h500 : ∀ (x21 : BitVec 64),
      (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        Ppb ∗ m.Heap pa sa ∗ IteBuf m r.ptrEs u.es r.capEs ∗ IteBuf m r.ptrEk u.ek r.capEk ∗
        IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗ ptsToUninit c.a0 112 ∗
        W0 c.a0 112 (BitVec.ofNat 64 r.capCt1) ∗ P120_80 ∗
        ptsTo (c.a0 + 200#64) .full (leBytes64 dstMk) ∗ ptsToUninit (c.a0 + 208#64) 8 ∗
        ptsTo (c.a0 + 216#64) .full (leBytes64 r.ptrEs) ∗
        ptsTo (c.a0 + 224#64) .full (leBytes64 r.ptrEk) ∗
        ptsTo (c.a0 + 232#64) .full (leBytes64 dstRk) ∗ P240_2072 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 500 [.int .w64 c.sretPtr, .int .w64 x21, .int .w64 r.ptrCt1,
        .int .w64 (BitVec.ofNat 64 r.capEk), .int .w64 (BitVec.ofNat 64 r.capEs)] := by
    intro x21; dsimp only [W0]
    ipm enter as [pers hctx, h8, hsretU, hpb, hheap, hesB, hekB, hctB, hg0, h112, hg120, h200,
      hg208, h216, h224, h232, hg240, ha1]
    v5_auto_ops
    v5_opt_dealloc_ite m, r.ptrEs, u.es, r.capEs, hp.ves, pa, sa, hesB, hheap => (
      ipm goal apply by (arm8_err_502 c u r hp x21 pa sa Ppb _ _ _ hPpb hP0_112 hP120_104 hP232_2080 he)
      dsimp only [W0]; ipm frame!)
  have h498 : (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      Ppb ∗ m.Heap pa sa ∗ ClonedVecBuf m dstMk a.macKey ∗ IteBuf m r.ptrEs u.es r.capEs ∗
      IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗ ptsToUninit c.a0 112 ∗
      W0 c.a0 112 (BitVec.ofNat 64 r.capCt1) ∗ P120_80 ∗
      ptsTo (c.a0 + 200#64) .full (leBytes64 dstMk) ∗ ptsToUninit (c.a0 + 208#64) 8 ∗
      ptsTo (c.a0 + 216#64) .full (leBytes64 r.ptrEs) ∗
      ptsTo (c.a0 + 224#64) .full (leBytes64 r.ptrEk) ∗
      ptsTo (c.a0 + 232#64) .full (leBytes64 dstRk) ∗ P240_2072 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 498 [.int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 a.macKey.length),
        .int .w64 r.ptrCt1, .int .w64 (BitVec.ofNat 64 r.capEk), .int .w64 (BitVec.ofNat 64 r.capEs)] := by
    dsimp only [W0]
    ipm enter as [pers hctx, h8, hsretU, hpb, hheap, hmkC, hesB, hekB, hctB, hg0, h112, hg120,
      h200, hg208, h216, h224, h232, hg240, ha1]
    v5_auto_ops
    v5_opt_dealloc_cloned m, dstMk, a.macKey, pa, sa, hmkC, hheap => (
      ipm goal apply by (h500 (BitVec.ofNat 64 a.macKey.length))
      dsimp only [W0]; ipm frame!)
  v5_auto_ops
  v5_opt_dealloc_cloned m, dstRk, a.rootKey, pa, sa, hrkC, hheap => (
    ipm goal apply by h498; dsimp only [W0]; ipm frame!)

private theorem arm8_err_479 (dstRk dstMk : BitVec 64) (a : ProtoAuthenticator)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (hp : UcRawProps u r) (pa sa : Nat)
    (Ppb P120_80 P240_2072 : SepProp)
    (hPpb : Ppb ⊢ |==> ptsToUninit c.pbPtr 0xe0)
    (hP120 : P120_80 ⊢ |==> U0 c.a0 120 80)
    (hP240 : P240_2072 ⊢ |==> U0 c.a0 240 2072)
    (he : c.errOk .stateDecode pa sa) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      Ppb ∗ m.Heap pa sa ∗ ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m r.ptrEs u.es r.capEs ∗ IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗
      ptsToUninit c.a0 112 ∗ W0 c.a0 112 (BitVec.ofNat 64 r.capCt1) ∗ P120_80 ∗
      W0 c.a0 200 dstMk ∗ U0 c.a0 208 8 ∗ W0 c.a0 216 r.ptrEs ∗ W0 c.a0 224 r.ptrEk ∗
      W0 c.a0 232 dstRk ∗ P240_2072 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 479 [.int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 a.macKey.length),
        .int .w64 (BitVec.ofNat 64 a.rootKey.length), .int .w64 r.ptrCt1,
        .int .w64 (BitVec.ofNat 64 r.capEk), .int .w64 (BitVec.ofNat 64 r.capEs)] := by
  dsimp only [W0, U0] at hP120 hP240 ⊢
  ipm enter as [pers hctx, h8, hsretU, hpb, hheap, hrkC, hmkC, hesB, hekB, hctB, hg0, h112, hg120,
    h200, hg208, h216, h224, h232, hg240, ha1]
  have hP0_112 : ptsToUninit c.a0 112 ⊢ |==> ptsToUninit c.a0 112 := AtomSep.bupd_intro _
  have hP120_2192 : (P120_80 ∗ ptsTo (c.a0 + 200#64) .full (leBytes64 dstMk) ∗
      ptsToUninit (c.a0 + 208#64) 8 ∗ ptsTo (c.a0 + 216#64) .full (leBytes64 r.ptrEs) ∗
      ptsTo (c.a0 + 224#64) .full (leBytes64 r.ptrEk) ∗
      ptsTo (c.a0 + 232#64) .full (leBytes64 dstRk) ∗ P240_2072) ⊢ |==> U0 c.a0 120 2192 := by
    dsimp only [U0]; ipm enter as [a0, [a1, [a2, [a3, [a4, [a5, a6]]]]]]
    ipm update a0u consuming [a0] by hP120
    ipm update a6u consuming [a6] by hP240
    v5_reclaim [a0u a1 a2 a3 a4 a5 a6u] => out; exact v5_reclaim_bupd_done
  have h485 : ∀ (x21 : BitVec 64),
      (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        Ppb ∗ m.Heap pa sa ∗ IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗
        ptsToUninit c.a0 112 ∗ W0 c.a0 112 (BitVec.ofNat 64 r.capCt1) ∗ P120_80 ∗
        ptsTo (c.a0 + 200#64) .full (leBytes64 dstMk) ∗ ptsToUninit (c.a0 + 208#64) 8 ∗
        ptsTo (c.a0 + 216#64) .full (leBytes64 r.ptrEs) ∗
        ptsTo (c.a0 + 224#64) .full (leBytes64 r.ptrEk) ∗
        ptsTo (c.a0 + 232#64) .full (leBytes64 dstRk) ∗ P240_2072 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 485 [.int .w64 c.sretPtr, .int .w64 x21, .int .w64 r.ptrCt1,
        .int .w64 (BitVec.ofNat 64 r.capEk)] := by
    intro x21; dsimp only [W0]
    ipm enter as [pers hctx, h8, hsretU, hpb, hheap, hekB, hctB, hg0, h112, hg120, h200, hg208,
      h216, h224, h232, hg240, ha1]
    v5_auto_ops
    by_cases hc : r.capEk = 0
    · ipm have pure _hTriv consuming [hekB] by
        ((show IteBuf m r.ptrEk u.ek r.capEk ⊢ emp by dsimp only [IteBuf]; simp only [hc, ↓reduceIte]; exact Entails.rfl).trans
          (Entails.of_eq (AtomSep.pure_true).symm))
      rw [hc]; v5_br_f
      v5_step_jmp
      ipm goal apply by (arm8_err_505 c u r hp x21 pa sa Ppb _ _ hPpb hP0_112 hP120_2192 he)
      dsimp only [W0]; ipm frame!
    · v5_br_true (ofNat64_bne_zero_true hp.vek.hc63 hc)
      v5_auto_ops
      ipm goal apply by (wpOps_call_ipm (sym := 5) (cc := 4)
        (spec := StatesFromPbV2Defs.deallocV5Spec m r.ptrEk r.capEk pa sa)
        ⟨r.ptrEk, r.capEk, pa, sa, rfl⟩)
      ipm goal split left [hekB, hheap]
      · dsimp only [StatesFromPbV2Defs.deallocV5Spec, v5A64, ProofLib.V4.envGetList, ProofLib.V4.envGet,
          List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          ProofLib.V4.Val.as64]
        ipm update _hU consuming [hekB] by (iteBuf_to_uninit m r.ptrEk u.ek r.capEk hp.vek)
        ipm have [_hu, _hblk] consuming [_hU] by (ite_emp_ne_zero hc)
        ipm goal apply by (AtomSep.bupd_intro _)
        ipm goal split left []
        · ipm goal pure; exact ⟨by bv_omega, hp.vek.hne⟩
        · ipm frame!
      ipm intro pure _rets, _hPost
      dsimp only [StatesFromPbV2Defs.deallocV5Spec]
      ipm have [pure _hrets, hheap] from hyp _hPost; subst _hrets
      dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
      v5_auto_steps; v5_jump_fast
      ipm goal apply by (arm8_err_505 c u r hp x21 pa sa Ppb _ _ hPpb hP0_112 hP120_2192 he)
      dsimp only [W0]; ipm frame!
  have h483 : ∀ (x21 : BitVec 64),
      (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        Ppb ∗ m.Heap pa sa ∗ IteBuf m r.ptrEs u.es r.capEs ∗ IteBuf m r.ptrEk u.ek r.capEk ∗
        IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗ ptsToUninit c.a0 112 ∗
        W0 c.a0 112 (BitVec.ofNat 64 r.capCt1) ∗ P120_80 ∗
        ptsTo (c.a0 + 200#64) .full (leBytes64 dstMk) ∗ ptsToUninit (c.a0 + 208#64) 8 ∗
        ptsTo (c.a0 + 216#64) .full (leBytes64 r.ptrEs) ∗
        ptsTo (c.a0 + 224#64) .full (leBytes64 r.ptrEk) ∗
        ptsTo (c.a0 + 232#64) .full (leBytes64 dstRk) ∗ P240_2072 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 483 [.int .w64 c.sretPtr, .int .w64 x21, .int .w64 r.ptrCt1,
        .int .w64 (BitVec.ofNat 64 r.capEk), .int .w64 (BitVec.ofNat 64 r.capEs)] := by
    intro x21; dsimp only [W0]
    ipm enter as [pers hctx, h8, hsretU, hpb, hheap, hesB, hekB, hctB, hg0, h112, hg120, h200,
      hg208, h216, h224, h232, hg240, ha1]
    v5_auto_ops
    v5_opt_dealloc_ite m, r.ptrEs, u.es, r.capEs, hp.ves, pa, sa, hesB, hheap => (
      ipm goal apply by (h485 x21); dsimp only [W0]; ipm frame!)
  have h481 : (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      Ppb ∗ m.Heap pa sa ∗ ClonedVecBuf m dstMk a.macKey ∗ IteBuf m r.ptrEs u.es r.capEs ∗
      IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗ ptsToUninit c.a0 112 ∗
      W0 c.a0 112 (BitVec.ofNat 64 r.capCt1) ∗ P120_80 ∗
      ptsTo (c.a0 + 200#64) .full (leBytes64 dstMk) ∗ ptsToUninit (c.a0 + 208#64) 8 ∗
      ptsTo (c.a0 + 216#64) .full (leBytes64 r.ptrEs) ∗
      ptsTo (c.a0 + 224#64) .full (leBytes64 r.ptrEk) ∗
      ptsTo (c.a0 + 232#64) .full (leBytes64 dstRk) ∗ P240_2072 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 481 [.int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 a.macKey.length),
        .int .w64 r.ptrCt1, .int .w64 (BitVec.ofNat 64 r.capEk), .int .w64 (BitVec.ofNat 64 r.capEs)] := by
    dsimp only [W0]
    ipm enter as [pers hctx, h8, hsretU, hpb, hheap, hmkC, hesB, hekB, hctB, hg0, h112, hg120,
      h200, hg208, h216, h224, h232, hg240, ha1]
    v5_auto_ops
    v5_opt_dealloc_cloned m, dstMk, a.macKey, pa, sa, hmkC, hheap => (
      ipm goal apply by (h483 (BitVec.ofNat 64 a.macKey.length)); dsimp only [W0]; ipm frame!)
  v5_auto_ops
  v5_opt_dealloc_cloned m, dstRk, a.rootKey, pa, sa, hrkC, hheap => (
    ipm goal apply by h481; dsimp only [W0]; ipm frame!)

private theorem arm8_ok_509 (dstRk dstMk : BitVec 64) (u : V1State.Unchunked.Ct1SentEkReceived)
    (r : UcRaw) (hp : UcRawProps u r) (a : ProtoAuthenticator)
    (enc : PolyEncoder) (core388 pad4 : List (BitVec 8)) (pa sa : Nat)
    (hes_len : u.es.length = 2080) (hct_len : u.ct1.length = 960) (hek_len : u.ek.length = 1152)
    (hcore : core388.length = 388) (hpad4 : pad4.length = 4)
    (hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
      .ok (.ekReceivedCt1Sampled
        { uc := { epoch := u.epoch, auth := Authenticator.fromPb a, es := u.es, ek := u.ek, ct1 := u.ct1 },
          sending_ct1 := enc }))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (c.base pa sa ∗ PolyEncCoreHeap m.Block enc core388 ∗ ClonedVecBuf m dstRk a.rootKey ∗
      ClonedVecBuf m dstMk a.macKey ∗ IteBuf m r.ptrEs u.es r.capEs ∗
      IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗
      ptsToUninit c.a0 112 ∗ W0 c.a0 112 (BitVec.ofNat 64 r.capCt1) ∗ U0 c.a0 120 40 ∗
      W0 c.a0 160 u.epoch ∗ U0 c.a0 168 32 ∗ W0 c.a0 200 dstMk ∗ U0 c.a0 208 8 ∗
      W0 c.a0 216 r.ptrEs ∗ W0 c.a0 224 r.ptrEk ∗ W0 c.a0 232 dstRk ∗ U0 c.a0 240 1656 ∗
      W0 c.a0 1896 (polyEncTag64 enc) ∗ P0 c.a0 1904 (core388 ++ pad4) ∗ U0 c.a0 2296 16 ∗
      ptsToUninit c.a1 8) ⊢
      SWP c 509 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (c.allocaBase 0 + 864#64), .int .w64 (c.allocaBase 0 + 592#64),
        .int .w64 (BitVec.ofNat 64 a.macKey.length), .int .w64 (BitVec.ofNat 64 a.rootKey.length),
        .int .w64 r.ptrCt1, .int .w64 (BitVec.ofNat 64 r.capEk),
        .int .w64 (BitVec.ofNat 64 r.capEs), .int .w64 (polyEncTag64 enc)] := by
  dsimp only [W0, P0, U0]
  ipm enter as [[pers hctx, [h8, [hsretU, [hpb, hheap]]]], hcore, hrkC, hmkC, hesB, hekB, hctB,
    hg0, h112, hg120, h160, hg168, h200, hu208, h216, h224, h232, hg240, h1896, hsrc, hg2296, ha1]
  dsimp only [sretInitOwn]; rw [hres]; dsimp only
  generalize hsrc_def : (core388 ++ pad4) = src392
  have h392 : src392.length = 392 := by rw [← hsrc_def]; simp [hcore, hpad4]
  v5_split_uo hg120, c.a0, 120, [20, 4, 16] => [hg120a, [hu140, hg144]]
  v5_split_uo hg168, c.a0, 168, [12, 4, 8, 8] => [hg168a, [hu180, [hu184, hg192]]]
  ipm have [hg240, [hu248, [hg576, [hu584, [hu616, [hu632, [hu648, [hu664, [hu680, [hu696, [hu712,
    [hu728, [hu744, [hu760, [hu776, [hu792, [hu808, [hu824, [hu840, [hg848, [hu856, [hu880,
    [hu888, hg904]]]]]]]]]]]]]]]]]]]]]]] consuming [hg240] by (Entails.of_eq (split_a0_240_stage c.a0))
  v5_enter
  ipm update exists u360lo, [pure hlo, h856] from hyp hu856
  ipm update exists u360hi, [pure hhi, h888] from hyp hu888
  ipm update exists u250, [pure hu250, h584] from hyp hu584
  ipm update exists u360m, [pure hu360m, h880] from hyp hu880
  ipm update exists b94, [pure hb94, hb94p] from hyp hu140
  ipm update exists s100, [pure hs100, hs100p] from hyp hu248
  v5_auto_steps; v5_jump_fast
  v5_enter
  v5_auto_steps
  v5_reclaim [h216] => u216
  simp only [list_headD_eq_getD0]
  v5_bupd_with (ipm update ⟨pure s250, pure s360, pure s770, pure hsP, hs250p, hs360p, hs770p, hg1936⟩
    consuming [hu664, hu680, hu744, hu760, hu776, hu792, hu808, hu824, h856,
      h584, hu616, hu632, hu648, hu696, hu712, hu728, hu840, h880, h888, h1896, hsrc, hg2296] by
    (by
      have hfin := v2_enc392_stage_finish_L c.a0 (polyEncTag64 enc) u250 u360lo u360m u360hi src392
        hu250 hlo hu360m hhi h392
      simp only [sepConj_assoc] at hfin ⊢
      exact hfin))
  v5_jump_fast
  rcases hsP with ⟨hs250l, hs250d, hs360l, hs360t, hs360r, hs770l⟩
  have ha856 : c.allocaBase 0 + 864#64 = c.a0 + 856#64 := by dsimp only [StatesV5Ctx.a0]; bv_omega
  have ha584 : c.allocaBase 0 + 592#64 = c.a0 + 584#64 := by dsimp only [StatesV5Ctx.a0]; bv_omega
  rw [ha856, ha584]
  ipm goal apply by (wp_ok_301 c
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (BitVec.ofNat 64 r.capCt1) dstMk r.ptrEk b94 u.epoch
    (leBytes32 (BitVec.zeroExtend 32 ((readSlice src392 0x80 1).getD 0 0#8)))
    (BitVec.ofNat 64 a.macKey.length) 0x480#64 dstRk
    s100 s250 s360 s770 (BitVec.ofNat 64 a.macKey.length)
    (PolyEncCoreHeap m.Block enc core388 ∗ ClonedVecBuf m dstRk a.rootKey ∗
      ClonedVecBuf m dstMk a.macKey ∗ IteBuf m r.ptrEs u.es r.capEs ∗
      IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1)
    pa sa hb94 (by simp) hs100 hs250l hs360l hs770l hpa hsa ?_)
  · dsimp only [V2OkStageOwn]; ipm frame!
  · rw [hres, ← sepConj_assoc]
    refine Entails.trans (AtomSep.sepConj_mono_left _
      (v2_sret_pack_enc008 m.Block c.sretPtr _ _ _ _ _ _ _ _ _ _ _ _ enc core388 pad4
        c.hsret hs250l hs360l hcore hpad4 (polyEncTag64_trunc32 enc) ?_)) ?_
    · rw [hsrc_def]
      refine enc392_sretBytes_eq _ _ s250 s360 src392 h392 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl (by dsimp only [mkOk429Regs]; exact v2_x28_eq_v1_x28 _ _ _)
        rfl rfl hs360r rfl
        (leBytes32_zext8_slice1 src392 0x80 (by omega)) hs360t hs250d rfl
    · have hv4_eq : leBytes128
          ((((0x3c0#64).zeroExtend 128 ||| ((0x3c0#64).zeroExtend 128 <<< 64)) &&&
            ~~~0xffffffffffffffff#128) ||| r.ptrCt1.zeroExtend 128) =
          leBytes64 r.ptrCt1 ++ leBytes64 0x3c0#64 :=
        leBytes128_simdIns64_lo _ r.ptrCt1 0x3c0#64 (by decide)
      have hv4_sp : ptsTo (c.sretPtr + 0x200#64) .full
          (leBytes128 ((((0x3c0#64).zeroExtend 128 ||| ((0x3c0#64).zeroExtend 128 <<< 64)) &&&
            ~~~0xffffffffffffffff#128) ||| r.ptrCt1.zeroExtend 128)) =
          (ptsToU64 (c.sretPtr + 0x200#64) .full r.ptrCt1 ∗ ptsToU64 (c.sretPtr + 0x208#64) .full 960#64) := by
        rw [hv4_eq, ptsTo_append (by simp), leBytes64_length, BitVec.add_assoc]; rfl
      have hrk := pack_cloned_byteVec m (c.sretPtr + 0x198#64) dstRk a.rootKey (add_ofNat_bound c.hsret (by decide))
      have hmk := pack_cloned_byteVec m (c.sretPtr + 0x1b0#64) dstMk a.macKey (add_ofNat_bound c.hsret (by decide))
      have hes := pack_byteVec_hdr m (c.sretPtr + 0x1c8#64) u.es r.capEs r.ptrEs
        (add_ofNat_bound c.hsret (by decide)) hp.ves.hle hp.ves.hc63 hp.ves.hne hp.ves.hbnd
      have hek := pack_byteVec_hdr m (c.sretPtr + 0x1e0#64) u.ek r.capEk r.ptrEk
        (add_ofNat_bound c.hsret (by decide)) hp.vek.hle hp.vek.hc63 hp.vek.hne hp.vek.hbnd
      have hct1 := pack_byteVec_hdr m (c.sretPtr + 0x1f8#64) u.ct1 r.capCt1 r.ptrCt1
        (add_ofNat_bound c.hsret (by decide)) hp.vct1.hle hp.vct1.hc63 hp.vct1.hne hp.vct1.hbnd
      rw [hes_len] at hes; rw [hek_len] at hek; rw [hct_len] at hct1
      have htail := pack_tail_218 c.sretPtr b94 s100 s250 s770 hs100 (by omega) hs770l
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrk hmk hes hek hct1 htail hv4_sp
      dsimp only [StatesResultOwn, StatesOwn, ChunkedEkReceivedCt1SampledOwn,
        UnchunkedCt1SentEkReceivedOwn, AuthenticatorOwn, Authenticator.fromPb, IteBuf, mkOk429Regs]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      ipm enter as [[hw0, [hEncO, [hw198, [hw1a0, [hw1a8, [hw1b0, [hw1b8, [hw1c0, [hw1c8, [hw1d0,
        [hw1d8, [hw1e0, [hw1e8, [hw1f0, [hw1f8, [hw200_128, [hw210, [hw218, [hw230, hw378]]]]]]]]]]]]]]]]]]],
        [hrkC, [hmkC, [hesB, [hekB, hctB]]]]]
      ipm have [hw200, hw208] consuming [hw200_128] by (Entails.of_eq hv4_sp)
      ipm have ⟨pure tail, pure htl, htlP⟩ consuming [hw218, hw230, hw378] by htail
      ipm have hRkO consuming [hw198, hw1a0, hw1a8, hrkC] by hrk
      ipm have hMkO consuming [hw1b0, hw1b8, hw1c0, hmkC] by hmk
      rw [hes_len, hek_len, hct_len]
      ipm have hEsO consuming [hw1c8, hw1d0, hw1d8, hesB] by hes
      ipm have hEkO consuming [hw1e0, hw1e8, hw1f0, hekB] by hek
      ipm have hCtO consuming [hw1f8, hw200, hw208, hctB] by hct1
      ipm goal exists tail; ipm goal split left []
      · ipm goal pure; exact ⟨c.hsret, htl⟩
      ipm goal split left [hw0]; · ipm goal exact hw0
      ipm goal split right [htlP]; swap; · ipm goal exact htlP
      ipm goal split left []; · ipm goal pure; exact add_ofNat_bound c.hsret (by decide)
      ipm goal split left [hEncO]; · ipm goal exact hEncO
      ipm goal split left []; · ipm goal pure; exact add_ofNat_bound c.hsret (by decide)
      ipm goal split left [hRkO, hMkO]
      · ipm goal split left []; · ipm goal pure; exact add_ofNat_bound c.hsret (by decide)
        ipm frame!
      ipm frame!

private theorem arm8_err_96 (optEnc : Option PolynomialEncoder) (encCap : BitVec 64)
    (enc48 : List (BitVec 8)) (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw)
    (hp : UcRawProps u r) (pa sa : Nat) (h48 : enc48.length = 48)
    (Ppb : SepProp) (hPpb : Ppb ⊢ |==> ptsToUninit c.pbPtr 0xe0)
    (he : c.errOk .stateDecode pa sa) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      Ppb ∗ m.Heap pa sa ∗ ptsToUninit c.a0 904 ∗ r.Slots (c.a0 + 904#64) u ∗ U0 c.a0 1032 496 ∗
      W0 c.a0 1528 encCap ∗ P0 c.a0 1536 enc48 ∗ U0 c.a0 1584 728 ∗ ptsToUninit c.a1 8 ∗
      IteBuf m r.ptrEs u.es r.capEs ∗ IteBuf m r.ptrEk u.ek r.capEk ∗
      IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗ OptEncHeap m.Block optEnc encCap enc48) ⊢
      SWP c 96 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 1408#64),
        .int .w64 (BitVec.ofNat 64 r.capEs)] := by
  dsimp only [W0, P0, U0]
  ipm enter as [pers hctx, h8, hsretU, hpb, hheap, hg0, hslots, hg1032, h1528, h1536, hg1584,
    ha1, hesB, hekB, hctB, hencH]
  dsimp only [UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  ipm have [s904, [s912, [s920, [s928, [s936, [s944, [s952, [s960, [s968, [s976, [s984, [s992,
    [s1000, [s1008, [s1016, s1024]]]]]]]]]]]]]]] from hyp hslots
  have hP0_1528 : (ptsToUninit c.a0 904 ∗
      ptsTo (c.a0 + 904#64) .full (leBytes64 (BitVec.ofNat 64 r.capEs)) ∗
      ptsTo (c.a0 + 912#64) .full (leBytes64 r.ptrEs) ∗
      ptsTo (c.a0 + 920#64) .full (leBytes64 (BitVec.ofNat 64 u.es.length)) ∗
      ptsTo (c.a0 + 928#64) .full (leBytes64 (BitVec.ofNat 64 r.capEk)) ∗
      ptsTo (c.a0 + 936#64) .full (leBytes64 r.ptrEk) ∗
      ptsTo (c.a0 + 944#64) .full (leBytes64 (BitVec.ofNat 64 u.ek.length)) ∗
      ptsTo (c.a0 + 952#64) .full (leBytes64 (BitVec.ofNat 64 r.capCt1)) ∗
      ptsTo (c.a0 + 960#64) .full (leBytes64 r.ptrCt1) ∗
      ptsTo (c.a0 + 968#64) .full (leBytes64 (BitVec.ofNat 64 u.ct1.length)) ∗
      ptsTo (c.a0 + 976#64) .full (leBytes64 r.w0) ∗
      ptsTo (c.a0 + 984#64) .full (leBytes64 r.w1) ∗
      ptsTo (c.a0 + 992#64) .full (leBytes64 r.w2) ∗
      ptsTo (c.a0 + 1000#64) .full (leBytes64 r.w3) ∗
      ptsTo (c.a0 + 1008#64) .full (leBytes64 r.w4) ∗
      ptsTo (c.a0 + 1016#64) .full (leBytes64 r.w5) ∗
      ptsTo (c.a0 + 1024#64) .full (leBytes64 u.epoch) ∗
      ptsToUninit (c.a0 + 1032#64) 496) ⊢ |==> ptsToUninit c.a0 1528 := by
    ipm enter as [a0, [a1, [a2, [a3, [a4, [a5, [a6, [a7, [a8, [a9, [a10, [a11, [a12, [a13, [a14, [a15, [a16, a17]]]]]]]]]]]]]]]]]
    v5_reclaim [a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17] => out
    exact v5_reclaim_bupd_done
  have h100 : (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      Ppb ∗ m.Heap pa sa ∗ ptsToUninit c.a0 904 ∗ r.Slots (c.a0 + 904#64) u ∗
      ptsToUninit (c.a0 + 1032#64) 496 ∗ ptsTo (c.a0 + 1528#64) .full (leBytes64 encCap) ∗
      ptsTo (c.a0 + 1536#64) .full enc48 ∗ ptsToUninit (c.a0 + 1584#64) 728 ∗
      ptsToUninit c.a1 8 ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗
      OptEncHeap m.Block optEnc encCap enc48) ⊢
      SWP c 100 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 1408#64)] := by
    ipm enter as [pers hctx, h8, hsretU, hpb, hheap, hg0, hslots, hg1032, h1528, h1536, hg1584,
      ha1, hctB, hencH]
    dsimp only [UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    ipm have [s904, [s912, [s920, [s928, [s936, [s944, [s952, [s960, [s968, [s976, [s984, [s992,
      [s1000, [s1008, [s1016, s1024]]]]]]]]]]]]]]] from hyp hslots
    v5_auto_ops
    v5_opt_dealloc_ite m, r.ptrCt1, u.ct1, r.capCt1, hp.vct1, pa, sa, hctB, hheap => (
      v5_step_jmp; v5_step_jmp
      ipm goal apply by (arm8_err_160 c optEnc encCap _ _ enc48 pa sa h48 Ppb _ hPpb hP0_1528 he rfl)
      dsimp only [W0, P0, U0]; ipm frame!)
  have h98 : (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      Ppb ∗ m.Heap pa sa ∗ ptsToUninit c.a0 904 ∗ r.Slots (c.a0 + 904#64) u ∗
      ptsToUninit (c.a0 + 1032#64) 496 ∗ ptsTo (c.a0 + 1528#64) .full (leBytes64 encCap) ∗
      ptsTo (c.a0 + 1536#64) .full enc48 ∗ ptsToUninit (c.a0 + 1584#64) 728 ∗
      ptsToUninit c.a1 8 ∗ IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗
      OptEncHeap m.Block optEnc encCap enc48) ⊢
      SWP c 98 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 1408#64)] := by
    ipm enter as [pers hctx, h8, hsretU, hpb, hheap, hg0, hslots, hg1032, h1528, h1536, hg1584,
      ha1, hekB, hctB, hencH]
    dsimp only [UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    ipm have [s904, [s912, [s920, [s928, [s936, [s944, [s952, [s960, [s968, [s976, [s984, [s992,
      [s1000, [s1008, [s1016, s1024]]]]]]]]]]]]]]] from hyp hslots
    v5_auto_ops
    v5_opt_dealloc_ite m, r.ptrEk, u.ek, r.capEk, hp.vek, pa, sa, hekB, hheap => (
      ipm goal apply by h100
      dsimp only [UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; ipm frame!)
  v5_auto_ops
  v5_opt_dealloc_ite m, r.ptrEs, u.es, r.capEs, hp.ves, pa, sa, hesB, hheap => (
    ipm goal apply by h98
    dsimp only [UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; ipm frame!)

private theorem arm8_b91_err (optEnc : Option PolynomialEncoder) (u : V1State.Unchunked.Ct1SentEkReceived)
    (r : UcRaw) (hp : UcRawProps u r) (encCap : BitVec 64) (pb184 enc48 : List (BitVec 8))
    (h184 : pb184.length = 184) (h48 : enc48.length = 48)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode)) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb184 ∗
      ptsToUninit (c.pbPtr + 0xc0#64) 0x20 ∗ m.Heap c.physAvail c.slotsAvail ∗
      ptsToUninit c.a0 904 ∗ r.Slots (c.a0 + 904#64) u ∗ U0 c.a0 1032 496 ∗
      W0 c.a0 1528 encCap ∗ P0 c.a0 1536 enc48 ∗ U0 c.a0 1584 728 ∗
      ptsToUninit c.a1 8 ∗ r.Heap m u ∗ OptEncHeap m.Block optEnc encCap enc48) ⊢
      SWP c 91 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 1408#64),
        .int .w64 (BitVec.ofNat 64 r.capEs)] := by
  dsimp only [W0, P0, U0]
  ipm enter as [pers hctx, h8, hsretU, hpb0, hpb184P, hpbHi, hheap, hg0a, hslots, hg1032,
    ha1528, ha1536, hg1584, ha1, hucH, hencH]
  have hPpb : (ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb184 ∗
      ptsToUninit (c.pbPtr + 0xc0#64) 0x20) ⊢ |==> ptsToUninit c.pbPtr 0xe0 := by
    ipm enter as [a, [b, d]]; v5_reclaim [a b d] => out; exact v5_reclaim_bupd_done
  dsimp only [UcRaw.Heap]; ipm have [hesB, [hekB, [hctB, hauthH]]] from hyp hucH
  dsimp only [UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  ipm have [s904, [s912, [s920, [s928, [s936, [s944, [s952, [s960, [s968, [s976, [s984, [s992,
    [s1000, [s1008, [s1016, s1024]]]]]]]]]]]]]]] from hyp hslots
  have he : c.errOk .stateDecode c.physAvail c.slotsAvail := ⟨herr, Nat.sub_le _ _, Nat.sub_le _ _⟩
  v5_auto_ops
  cases hau : u.auth with
  | none =>
    dsimp only [UcRaw.OptAuthHeap, hau]; ipm have pure hw0 from hyp hauthH; rw [hw0]; v5_br_t
    ipm goal apply by (arm8_err_96 c optEnc encCap enc48 u r hp c.physAvail c.slotsAvail h48 _ hPpb he)
    dsimp only [UcRaw.Slots, W0, P0, U0]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw0]; ipm frame!
  | some a =>
    dsimp only [UcRaw.OptAuthHeap, hau]
    ipm have ⟨pure cRk, pure cMk, pure haP, hrkB, hmkB⟩ from hyp hauthH
    rcases haP with ⟨vrk, vmk, hw0, _, hw3, _⟩
    rw [hw0, hw3]; v5_br_false (add1_ofNat64_beq_zero_false vrk.hc63)
    have h94 : (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        (ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb184 ∗ ptsToUninit (c.pbPtr + 0xc0#64) 0x20) ∗
        m.Heap c.physAvail c.slotsAvail ∗ ptsToUninit c.a0 904 ∗ r.Slots (c.a0 + 904#64) u ∗
        ptsToUninit (c.a0 + 1032#64) 496 ∗ ptsTo (c.a0 + 1528#64) .full (leBytes64 encCap) ∗
        ptsTo (c.a0 + 1536#64) .full enc48 ∗ ptsToUninit (c.a0 + 1584#64) 728 ∗
        ptsToUninit c.a1 8 ∗ IteBuf m r.ptrEs u.es r.capEs ∗ IteBuf m r.ptrEk u.ek r.capEk ∗
        IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗ IteBuf m r.w4 a.macKey cMk ∗
        OptEncHeap m.Block optEnc encCap enc48) ⊢
        SWP c 94 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 1408#64),
          .int .w64 (BitVec.ofNat 64 r.capEs)] := by
      ipm enter as [pers hctx, h8, hsretU, hpb, hheap, hg0a, hslots, hg1032, ha1528, ha1536, hg1584,
        ha1, hesB, hekB, hctB, hmkB, hencH]
      dsimp only [UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw0, hw3]
      ipm have [s904, [s912, [s920, [s928, [s936, [s944, [s952, [s960, [s968, [s976, [s984, [s992,
        [s1000, [s1008, [s1016, s1024]]]]]]]]]]]]]]] from hyp hslots
      v5_auto_ops
      v5_opt_dealloc_ite m, r.w4, a.macKey, cMk, vmk, c.physAvail, c.slotsAvail, hmkB, hheap => (
        ipm goal apply by (arm8_err_96 c optEnc encCap enc48 u r hp c.physAvail c.slotsAvail h48 _ hPpb he)
        dsimp only [UcRaw.Slots, W0, P0, U0]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw0, hw3]; ipm frame!)
    v5_auto_ops
    v5_opt_dealloc_ite m, r.w1, a.rootKey, cRk, vrk, c.physAvail, c.slotsAvail, hrkB, hheap => (
      ipm goal apply by h94
      dsimp only [UcRaw.Slots]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw0, hw3]; ipm frame!)

private theorem arm8_b476_enc (v : V1State.Chunked.EkReceivedCt1Sampled)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (hp : UcRawProps u r)
    (a : ProtoAuthenticator) (dstRk dstMk encCap : BitVec 64)
    (pb184 enc48 : List (BitVec 8)) (pa2 sa2 : Nat)
    (P240_1288 : SepProp) (hP240 : P240_1288 ⊢ |==> U0 c.a0 240 1288)
    (hpb : c.pb.innerState = some (.ekReceivedCt1Sampled v))
    (huc_c : v.uc = some u) (hes_len : u.es.length = 2080) (hct_len : u.ct1.length = 960)
    (hek_len : u.ek.length = 1152) (hau : u.auth = some a)
    (hrk63 : a.rootKey.length < 2 ^ 63) (h184 : pb184.length = 184) (h48 : enc48.length = 48)
    (hpb_enc : ∀ o n, o + n ≤ 48 → readSlice pb184 (136 + o) n = readSlice enc48 o n)
    (hpa2_ge : optEncPhys c.deps v.sendingCt1 ≤ pa2)
    (hsa2_ge : optEncSlots c.deps v.sendingCt1 ≤ sa2)
    (hpa2_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa2 - optEncPhys c.deps v.sendingCt1)
    (hsa2_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa2 - optEncSlots c.deps v.sendingCt1) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb184 ∗
      ptsToUninit (c.pbPtr + 0xc0#64) 0x20 ∗ m.Heap pa2 sa2 ∗
      ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m r.ptrEs u.es r.capEs ∗ IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗
      OptEncHeap m.Block v.sendingCt1 encCap enc48 ∗
      ptsToUninit c.a0 112 ∗ W0 c.a0 112 (BitVec.ofNat 64 r.capCt1) ∗ U0 c.a0 120 40 ∗
      W0 c.a0 160 u.epoch ∗ U0 c.a0 168 32 ∗ W0 c.a0 200 dstMk ∗ U0 c.a0 208 8 ∗
      W0 c.a0 216 r.ptrEs ∗ W0 c.a0 224 r.ptrEk ∗ W0 c.a0 232 dstRk ∗ P240_1288 ∗
      W0 c.a0 1528 encCap ∗ P0 c.a0 1536 enc48 ∗ U0 c.a0 1584 728 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 476 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 c.pbPtr,
        .int .w64 (BitVec.ofNat 64 a.macKey.length), .int .w64 (BitVec.ofNat 64 a.rootKey.length),
        .int .w64 r.ptrCt1, .int .w64 (BitVec.ofNat 64 r.capEk), .int .w64 (BitVec.ofNat 64 r.capEs)] := by
  dsimp only [W0, P0, U0] at hP240 ⊢
  ipm enter as [pers hctx, h8, hsretU, hpb0, hpb184P, hpbHi, hheap, hrkC, hmkC, hesB, hekB, hctB,
    hencH, hg0, h112, hg120, h160, hg168, h200, hg208, h216, h224, h232, hg240P, ha1528, ha1536,
    hg1584, ha1]
  v5_auto_ops
  v5_br_false (add1_ofNat64_beq_zero_false hrk63)
  v5_auto_ops
  cases hsnd : v.sendingCt1 with
  | none =>
    dsimp only [OptEncHeap, hsnd]; ipm have pure hnone from hyp hencH; rw [hnone]; v5_br_t
    have hPpb : (ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb184 ∗
        ptsToUninit (c.pbPtr + 0xc0#64) 0x20) ⊢ |==> ptsToUninit c.pbPtr 0xe0 := by
      ipm enter as [a, [b, d]]; v5_reclaim [a b d] => out; exact v5_reclaim_bupd_done
    have hP120 : (ptsToUninit (c.a0 + 120#64) 40 ∗ ptsTo (c.a0 + 160#64) .full (leBytes64 u.epoch) ∗
        ptsToUninit (c.a0 + 168#64) 32) ⊢ |==> U0 c.a0 120 80 := by
      dsimp only [U0]; ipm enter as [a0, [a1, a2]]; v5_reclaim [a0 a1 a2] => out; exact v5_reclaim_bupd_done
    have hP240_all : (P240_1288 ∗ ptsTo (c.a0 + 1528#64) .full (leBytes64 vecNoneNicheWord) ∗
        ptsTo (c.a0 + 1536#64) .full enc48 ∗ ptsToUninit (c.a0 + 1584#64) 728) ⊢
        |==> U0 c.a0 240 2072 := by
      dsimp only [U0]; ipm enter as [a0, [a1, [a2, a3]]]
      ipm update a0u consuming [a0] by hP240
      v5_reclaim [a0u a1 a2 a3] => out; exact v5_reclaim_bupd_done
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.from_pb,
        huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.from_pb,
        ENCAPSULATION_STATE_SIZE, CIPHERTEXT1_SIZE, ENCAPSULATION_KEY_SIZE, hes_len, hct_len, hek_len,
        hau, encoderFromPbStateDecode, hsnd, Bind.bind, Except.bind, Functor.map, Except.map]
    simp only [hsnd, optEncPhys, optEncSlots] at hpa2_sub hsa2_sub
    ipm goal apply by (arm8_err_496 c dstRk dstMk a u r hp pa2 sa2 _ _ _ hPpb hP120 hP240_all
      ⟨herr_pb, by omega, by omega⟩)
    dsimp only [W0, U0]; ipm frame!
  | some epb =>
    dsimp only [OptEncHeap, hsnd]; ipm have ⟨pure cap0, pure hcP, hcoreE⟩ from hyp hencH; rcases hcP with ⟨hc0, rfl⟩
    v5_br_false (add1_ofNat64_beq_zero_false hc0)
    simp only [hsnd, optEncPhys, optEncSlots] at hpa2_ge hsa2_ge hpa2_sub hsa2_sub
    v5_bupd_with (ipm update hg240 consuming [hg240P] by hP240)
    v5_split_uo hg240, c.a0, 240, [8, 8, 24, 16, 8, 1224] =>
      [hg240a, [h248u, [h256u, [h280u, [h296u, hg304]]]]]
    v5_split_uo hg1584, c.a0, 1584, [312, 400, 16] => [hg1584a, [h1896_400, hg2296]]
    v5_enter
    ipm update exists u24, [pure hu24, h256] from hyp h256u
    v5_auto_steps
    rw [show readSlice pb184 137 16 = readSlice enc48 1 16 from hpb_enc 1 16 (by decide),
      show readSlice pb184 152 8 = readSlice enc48 16 8 from hpb_enc 16 8 (by decide),
      show readSlice pb184 160 16 = readSlice enc48 24 16 from hpb_enc 24 16 (by decide),
      show readSlice pb184 176 8 = readSlice enc48 40 8 from hpb_enc 40 8 (by decide)]
    have hpk56 := pack_enc56_copy_v2 (c.a0 + 248#64) (BitVec.ofNat 64 cap0) u24 enc48 hu24 h48
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hpk56
    ipm have [h248c, h256e] consuming [h248u, h256, h280u, h296u] by hpk56
    have hr := v2_repack_optPolyEnc_some m (c.a0 + 248#64) epb cap0 enc48
      (add_ofNat_bound c.hab (by decide)) hc0 h48
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hr
    ipm have hproto248 consuming [h248c, h256e, hcoreE] by hr
    obtain ⟨encRes, hencRes⟩ := polyEncoderFromPb_isOk (pbToProtoPolyEncoder epb)
    v5_call_poly_enc m, (c.a0 + 1896#64), (c.a0 + 248#64), (pbToProtoPolyEncoder epb), encRes,
      pa2, sa2, (c.deps.encPhysNeed (pbToProtoPolyEncoder epb)),
      (c.deps.encSlotsNeed (pbToProtoPolyEncoder epb)),
      h1896_400, hproto248, hheap, hencRes,
      (add_ofNat_bound c.hab (by decide)), (add_ofNat_bound c.hab (by decide)), hpa2_ge, hsa2_ge,
      pa3, sa3, hpa3, hencOut, h248_56u
    v5_reclaim [hpb0 hpb184P hpbHi] => hpbAll
    v5_reclaim [hg304 ha1528 ha1536 hg1584a] => hg304_all
    cases encRes with
    | error errP =>
      dsimp only [PolyEncoderFromPbOutOwn]
      ipm have [pure _hb400, [htag2, [herrB, herrRest]]] from hyp hencOut
      dsimp only [ptsToU64, AtomSep.ptsToU8]
      v5_auto_steps; v5_br_f
      simp only [Nat.reduceSub]
      have hPpb : ptsToUninit c.pbPtr 0xe0 ⊢ |==> ptsToUninit c.pbPtr 0xe0 := AtomSep.bupd_intro _
      have hP120 : (ptsToUninit (c.a0 + 120#64) 40 ∗ ptsTo (c.a0 + 160#64) .full (leBytes64 u.epoch) ∗
          ptsToUninit (c.a0 + 168#64) 32) ⊢ |==> U0 c.a0 120 80 := by
        dsimp only [U0]; ipm enter as [a0, [a1, a2]]; v5_reclaim [a0 a1 a2] => out; exact v5_reclaim_bupd_done
      have hP240_all : (ptsToUninit (c.a0 + 240#64) 8 ∗ ptsToUninit (c.a0 + 248#64) 56 ∗
          ptsToUninit (c.a0 + 304#64) 1592 ∗ ptsTo (c.a0 + 1896#64) .full (leBytes64 2#64) ∗
          ptsTo (c.a0 + 1904#64) .full [StatesDefs.polyErrTagByte errP] ∗
          ptsToUninit (c.a0 + 1905#64) 391 ∗ ptsToUninit (c.a0 + 2296#64) 16) ⊢
          |==> U0 c.a0 240 2072 := by
        dsimp only [U0]; ipm enter as [a0, [a1, [a2, [a3, [a4, [a5, a6]]]]]]
        v5_reclaim [a0 a1 a2 a3 a4 a5 a6] => out; exact v5_reclaim_bupd_done
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.from_pb,
          huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.from_pb,
          ENCAPSULATION_STATE_SIZE, CIPHERTEXT1_SIZE, ENCAPSULATION_KEY_SIZE, hes_len, hct_len, hek_len,
          hau, encoderFromPbStateDecode, hsnd, spqrPolyApi, hencRes, StatesResult.ofPanic,
          Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
      ipm goal apply by (arm8_err_479 c dstRk dstMk a u r hp pa3 sa3 _ _ _ hPpb hP120 hP240_all
        ⟨herr_pb, by omega, by omega⟩)
      dsimp only [W0, U0]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; ipm frame!
    | ok enc =>
      dsimp only [PolyEncoderFromPbOutOwn]
      ipm have ⟨pure core388, pure pad4, pure hcp, htagP, hcoreP, hpadP, hcoreH⟩ consuming [hencOut] by
        (unpack_polyEncoderTag64 m.Block (c.a0 + 1896#64) enc)
      rcases hcp with ⟨_, hcoreL, hpadL⟩
      have hm392 : (ptsTo ((c.a0 + 1896#64) + 8#64) .full core388 ∗
          ptsTo ((c.a0 + 1896#64) + 0x18c#64) .full pad4) =
          ptsTo (c.a0 + 1904#64) .full (core388 ++ pad4) := by
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        exact merge_pts_off (base := c.a0) (o1 := 1904) (o2 := 2292) (n1 := 388) (n2 := 4)
          core388 pad4 hcoreL hpadL
      ipm have hsrc392 consuming [hcoreP, hpadP] by (Entails.of_eq hm392)
      dsimp only [ptsToU64]
      v5_auto_steps
      v5_br_true (polyEncTag64_ne_two enc)
      v5_reclaim [hg240a h248_56u hg304_all] => hg240_1656
      have hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
          .ok (.ekReceivedCt1Sampled
            { uc := { epoch := u.epoch, auth := Authenticator.fromPb a, es := u.es, ek := u.ek, ct1 := u.ct1 },
              sending_ct1 := enc }) := by
        simp [States.from_pb, hpb,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.from_pb,
          huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.from_pb,
          ENCAPSULATION_STATE_SIZE, CIPHERTEXT1_SIZE, ENCAPSULATION_KEY_SIZE, hes_len, hct_len, hek_len,
          hau, encoderFromPbStateDecode, hsnd, spqrPolyApi, spqrAuthApi, hencRes, Except.mapError,
          StatesResult.ofPanic, Bind.bind, Except.bind, Functor.map, Except.map]
      ipm goal apply by (arm8_ok_509 c dstRk dstMk u r hp a enc core388 pad4 pa3 sa3
        hes_len hct_len hek_len hcoreL hpadL hres (by omega) (by omega))
      dsimp only [StatesV5Ctx.base, W0, P0, U0]; ipm frame!

private theorem arm8_b472_drop (v : V1State.Chunked.EkReceivedCt1Sampled)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (hp : UcRawProps u r)
    (a : ProtoAuthenticator) (cRk cMk : Nat) (vrk : VecProps r.w1 a.rootKey cRk)
    (vmk : VecProps r.w4 a.macKey cMk) (dstRk dstMk encCap : BitVec 64)
    (pb184 enc48 : List (BitVec 8)) (pa2 sa2 : Nat)
    (hpb : c.pb.innerState = some (.ekReceivedCt1Sampled v))
    (huc_c : v.uc = some u) (hes_len : u.es.length = 2080) (hct_len : u.ct1.length = 960)
    (hek_len : u.ek.length = 1152) (hau : u.auth = some a)
    (hw0 : r.w0 = BitVec.ofNat 64 cRk) (hw2 : r.w2 = BitVec.ofNat 64 a.rootKey.length)
    (hw3 : r.w3 = BitVec.ofNat 64 cMk) (hw5 : r.w5 = BitVec.ofNat 64 a.macKey.length)
    (h184 : pb184.length = 184) (h48 : enc48.length = 48)
    (hpb_enc : ∀ o n, o + n ≤ 48 → readSlice pb184 (136 + o) n = readSlice enc48 o n)
    (hpa2_ge : optEncPhys c.deps v.sendingCt1 ≤ pa2)
    (hsa2_ge : optEncSlots c.deps v.sendingCt1 ≤ sa2)
    (hpa2_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa2 - optEncPhys c.deps v.sendingCt1)
    (hsa2_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa2 - optEncSlots c.deps v.sendingCt1) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb184 ∗
      ptsToUninit (c.pbPtr + 0xc0#64) 0x20 ∗ m.Heap pa2 sa2 ∗
      ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m r.ptrEs u.es r.capEs ∗ IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗
      IteBuf m r.w1 a.rootKey cRk ∗ IteBuf m r.w4 a.macKey cMk ∗
      OptEncHeap m.Block v.sendingCt1 encCap enc48 ∗
      ptsToUninit c.a0 112 ∗ U0 c.a0 112 8 ∗ U0 c.a0 120 40 ∗ W0 c.a0 160 u.epoch ∗ U0 c.a0 168 32 ∗
      W0 c.a0 200 dstMk ∗ U0 c.a0 208 8 ∗ U0 c.a0 216 8 ∗ U0 c.a0 224 8 ∗ W0 c.a0 232 dstRk ∗
      U0 c.a0 240 664 ∗ r.Slots (c.a0 + 904#64) u ∗ U0 c.a0 1032 496 ∗
      W0 c.a0 1528 encCap ∗ P0 c.a0 1536 enc48 ∗ U0 c.a0 1584 728 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 472 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (BitVec.ofNat 64 cRk), .int .w64 r.w1, .int .w64 c.pbPtr,
        .int .w64 (BitVec.ofNat 64 a.macKey.length), .int .w64 (BitVec.ofNat 64 a.rootKey.length),
        .int .w64 r.w4, .int .w64 (BitVec.ofNat 64 r.capEs)] := by
  dsimp only [W0, P0, U0]
  ipm enter as [pers hctx, h8, hsretU, hpb0, hpb184P, hpbHi, hheap, hrkC, hmkC, hesB, hekB, hctB,
    hrkB, hmkB, hencH, hg0a, h112u, hg120, h160, hg168, h200, hg208, h216u, h224u, h232, hg240,
    hslots, hg1032, ha1528, ha1536, hg1584, ha1]
  dsimp only [UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw0, hw2, hw3, hw5]
  ipm have [s904, [s912, [s920, [s928, [s936, [s944, [s952, [s960, [s968, [s976, [s984, [s992,
    [s1000, [s1008, [s1016, s1024]]]]]]]]]]]]]]] from hyp hslots
  have hrk63 : a.rootKey.length < 2 ^ 63 := by have := vrk.hle; have := vrk.hc63; omega
  have hP240 : (ptsToUninit (c.a0 + 240#64) 664 ∗
      ptsTo (c.a0 + 904#64) .full (leBytes64 (BitVec.ofNat 64 r.capEs)) ∗
      ptsTo (c.a0 + 912#64) .full (leBytes64 r.ptrEs) ∗
      ptsTo (c.a0 + 920#64) .full (leBytes64 (BitVec.ofNat 64 u.es.length)) ∗
      ptsTo (c.a0 + 928#64) .full (leBytes64 (BitVec.ofNat 64 r.capEk)) ∗
      ptsTo (c.a0 + 936#64) .full (leBytes64 r.ptrEk) ∗
      ptsTo (c.a0 + 944#64) .full (leBytes64 (BitVec.ofNat 64 u.ek.length)) ∗
      ptsTo (c.a0 + 952#64) .full (leBytes64 (BitVec.ofNat 64 r.capCt1)) ∗
      ptsTo (c.a0 + 960#64) .full (leBytes64 r.ptrCt1) ∗
      ptsTo (c.a0 + 968#64) .full (leBytes64 (BitVec.ofNat 64 u.ct1.length)) ∗
      ptsTo (c.a0 + 976#64) .full (leBytes64 (BitVec.ofNat 64 cRk)) ∗
      ptsTo (c.a0 + 984#64) .full (leBytes64 r.w1) ∗
      ptsTo (c.a0 + 992#64) .full (leBytes64 (BitVec.ofNat 64 a.rootKey.length)) ∗
      ptsTo (c.a0 + 1000#64) .full (leBytes64 (BitVec.ofNat 64 cMk)) ∗
      ptsTo (c.a0 + 1008#64) .full (leBytes64 r.w4) ∗
      ptsTo (c.a0 + 1016#64) .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
      ptsTo (c.a0 + 1024#64) .full (leBytes64 u.epoch) ∗
      ptsToUninit (c.a0 + 1032#64) 496) ⊢ |==> U0 c.a0 240 1288 := by
    dsimp only [U0]
    ipm enter as [a0, [a1, [a2, [a3, [a4, [a5, [a6, [a7, [a8, [a9, [a10, [a11, [a12, [a13, [a14, [a15, [a16, a17]]]]]]]]]]]]]]]]]
    v5_reclaim [a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17] => out
    exact v5_reclaim_bupd_done
  v5_auto_ops
  v5_opt_dealloc_ite m, r.w1, a.rootKey, cRk, vrk, pa2, sa2, hrkB, hheap => (
    v5_auto_ops
    v5_opt_dealloc_ite m, r.w4, a.macKey, cMk, vmk, pa2, sa2, hmkB, hheap => (
      ipm goal apply by (arm8_b476_enc c v u r hp a dstRk dstMk encCap pb184 enc48 pa2 sa2 _ hP240
        hpb huc_c hes_len hct_len hek_len hau hrk63 h184 h48 hpb_enc
        hpa2_ge hsa2_ge hpa2_sub hsa2_sub)
      dsimp only [W0, P0, U0]; ipm frame!))

private theorem arm8_b83_clone (v : V1State.Chunked.EkReceivedCt1Sampled)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (hp : UcRawProps u r)
    (a : ProtoAuthenticator) (cRk cMk : Nat) (vrk : VecProps r.w1 a.rootKey cRk)
    (vmk : VecProps r.w4 a.macKey cMk) (encCap : BitVec 64) (pb184 enc48 : List (BitVec 8))
    (hpb : c.pb.innerState = some (.ekReceivedCt1Sampled v))
    (huc_c : v.uc = some u) (hes_len : u.es.length = 2080) (hct_len : u.ct1.length = 960)
    (hek_len : u.ek.length = 1152) (hau : u.auth = some a)
    (hw0 : r.w0 = BitVec.ofNat 64 cRk) (hw2 : r.w2 = BitVec.ofNat 64 a.rootKey.length)
    (hw3 : r.w3 = BitVec.ofNat 64 cMk) (hw5 : r.w5 = BitVec.ofNat 64 a.macKey.length)
    (h184 : pb184.length = 184) (h48 : enc48.length = 48)
    (hpb_enc : ∀ o n, o + n ≤ 48 → readSlice pb184 (136 + o) n = readSlice enc48 o n) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb184 ∗
      ptsToUninit (c.pbPtr + 0xc0#64) 0x20 ∗ m.Heap c.physAvail c.slotsAvail ∗
      IteBuf m r.ptrEs u.es r.capEs ∗ IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗
      IteBuf m r.w1 a.rootKey cRk ∗ IteBuf m r.w4 a.macKey cMk ∗
      OptEncHeap m.Block v.sendingCt1 encCap enc48 ∗
      ptsToUninit c.a0 904 ∗ r.Slots (c.a0 + 904#64) u ∗ U0 c.a0 1032 496 ∗
      W0 c.a0 1528 encCap ∗ P0 c.a0 1536 enc48 ∗ U0 c.a0 1584 728 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 83 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (BitVec.ofNat 64 cRk), .int .w64 c.pbPtr,
        .int .w64 (c.allocaBase 0 + 1408#64), .int .w64 (BitVec.ofNat 64 r.capEs)] := by
  dsimp only [W0, P0, U0]
  ipm enter as [pers hctx, h8, hsretU, hpb0, hpb184P, hpbHi, hheap, hesB, hekB, hctB, hrkB, hmkB,
    hencH, hg0a, hslots, hg1032, ha1528, ha1536, hg1584, ha1]
  dsimp only [UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw0, hw2, hw3, hw5]
  ipm have [s904, [s912, [s920, [s928, [s936, [s944, [s952, [s960, [s968, [s976, [s984, [s992,
    [s1000, [s1008, [s1016, s1024]]]]]]]]]]]]]]] from hyp hslots
  v5_split_u hg0a, c.a0, [112, 8, 40, 8, 32, 8, 8, 8, 8, 8, 664] =>
    [hg0, [h112u, [hg120, [h160u, [hg168, [h200u, [hg208, [h216u, [h224u, [h232u, hg240]]]]]]]]]]
  have hpn_eq : statesFromPbPhysNeed c.deps c.pb =
      optAllocPhysCost a.rootKey.length + optAllocPhysCost a.macKey.length +
      optEncPhys c.deps v.sendingCt1 := by
    simp [statesFromPbPhysNeed, hpb, huc_c, hau, optInlineAuthPhys, inlineAuthPhysCost]
  have hsn_eq : statesFromPbSlotsNeed c.deps c.pb =
      optAllocSlotsCost a.rootKey.length + optAllocSlotsCost a.macKey.length +
      optEncSlots c.deps v.sendingCt1 := by
    simp [statesFromPbSlotsNeed, hpb, huc_c, hau, optInlineAuthSlots, inlineAuthSlotsCost]
  have hmaxA : OptAuthMaxOk u.auth := by
    simpa [V1StateAuthMaxOk, hpb, huc_c] using c.hmax
  have hrk_leMax : a.rootKey.length ≤ MAX_MALLOC_REQ := (by simpa [hau, OptAuthMaxOk] using hmaxA : _ ∧ _).1
  have hmk_leMax : a.macKey.length ≤ MAX_MALLOC_REQ := (by simpa [hau, OptAuthMaxOk] using hmaxA : _ ∧ _).2
  have hpa_ge := c.hphys; have hsa_ge := c.hslots
  have h468 : ∀ dstRk : BitVec 64,
      (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb184 ∗
        ptsToUninit (c.pbPtr + 0xc0#64) 0x20 ∗
        m.Heap (c.physAvail - optAllocPhysCost a.rootKey.length)
          (c.slotsAvail - optAllocSlotsCost a.rootKey.length) ∗
        ClonedVecBuf m dstRk a.rootKey ∗
        IteBuf m r.ptrEs u.es r.capEs ∗ IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗
        IteBuf m r.w1 a.rootKey cRk ∗ IteBuf m r.w4 a.macKey cMk ∗
        OptEncHeap m.Block v.sendingCt1 encCap enc48 ∗
        ptsToUninit c.a0 112 ∗ U0 c.a0 112 8 ∗ U0 c.a0 120 40 ∗ W0 c.a0 160 u.epoch ∗
        U0 c.a0 168 32 ∗ U0 c.a0 200 8 ∗ U0 c.a0 208 8 ∗ U0 c.a0 216 8 ∗ U0 c.a0 224 8 ∗
        W0 c.a0 232 dstRk ∗ U0 c.a0 240 664 ∗ r.Slots (c.a0 + 904#64) u ∗ U0 c.a0 1032 496 ∗
        W0 c.a0 1528 encCap ∗ P0 c.a0 1536 enc48 ∗ U0 c.a0 1584 728 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 468 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (BitVec.ofNat 64 cRk), .int .w64 r.w1, .int .w64 c.pbPtr,
        .int .w64 (BitVec.ofNat 64 a.rootKey.length), .int .w64 (BitVec.ofNat 64 r.capEs)] := by
    intro dstRk; dsimp only [W0, P0, U0]
    ipm enter as [pers hctx, h8, hsretU, hpb0, hpb184P, hpbHi, hheap, hrkC, hesB, hekB, hctB,
      hrkB, hmkB, hencH, hg0, h112u, hg120, h160, hg168, h200u, hg208, h216u, h224u, h232, hg240,
      hslots, hg1032, ha1528, ha1536, hg1584, ha1]
    dsimp only [UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw0, hw2, hw3, hw5]
    ipm have [s904, [s912, [s920, [s928, [s936, [s944, [s952, [s960, [s968, [s976, [s984, [s992,
      [s1000, [s1008, [s1016, s1024]]]]]]]]]]]]]]] from hyp hslots
    v5_auto_ops
    v5_clone_vec_fast m, r.w4, a.macKey, cMk, vmk,
      (c.physAvail - optAllocPhysCost a.rootKey.length),
      (c.slotsAvail - optAllocSlotsCost a.rootKey.length), hheap, hmkB,
      hmk_leMax, (by omega), (by omega), dstMk, hmkC => (
      ipm goal apply by (arm8_b472_drop c v u r hp a cRk cMk vrk vmk dstRk dstMk encCap pb184 enc48
        (c.physAvail - optAllocPhysCost a.rootKey.length - optAllocPhysCost a.macKey.length)
        (c.slotsAvail - optAllocSlotsCost a.rootKey.length - optAllocSlotsCost a.macKey.length)
        hpb huc_c hes_len hct_len hek_len hau hw0 hw2 hw3 hw5 h184 h48 hpb_enc
        (by omega) (by omega) (by omega) (by omega))
      dsimp only [UcRaw.Slots, W0, P0, U0]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw0, hw2, hw3, hw5]; ipm frame!)
  v5_auto_ops
  v5_clone_vec_fast m, r.w1, a.rootKey, cRk, vrk, c.physAvail, c.slotsAvail, hheap, hrkB,
    hrk_leMax, (by omega), (by omega), dstRk, hrkC => (
    ipm goal apply by (h468 dstRk)
    dsimp only [UcRaw.Slots, W0, P0, U0]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw0, hw2, hw3, hw5]; ipm frame!)

private theorem arm8_b79_check (v : V1State.Chunked.EkReceivedCt1Sampled)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (hp : UcRawProps u r)
    (encCap : BitVec 64) (pb184 enc48 : List (BitVec 8))
    (hpb : c.pb.innerState = some (.ekReceivedCt1Sampled v))
    (huc_c : v.uc = some u) (h48 : enc48.length = 48)
    (hpb184_def : r.bytes u ++ leBytes64 encCap ++ enc48 = pb184) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb184 ∗
      ptsToUninit (c.pbPtr + 0xc0#64) 0x20 ∗
      m.Heap c.physAvail c.slotsAvail ∗ r.Heap m u ∗ OptEncHeap m.Block v.sendingCt1 encCap enc48 ∗
      ptsToUninit c.a0 1400 ∗ P0 c.a0 1400 (r.bytes u) ∗ W0 c.a0 1528 encCap ∗ P0 c.a0 1536 enc48 ∗
      U0 c.a0 1584 728 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 79 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (c.allocaBase 0 + 864#64), .int .w64 c.pbPtr,
        .int .w64 (c.allocaBase 0 + 1408#64), .int .w64 (BitVec.ofNat 64 r.capEs)] := by
  dsimp only [W0, P0, U0]
  ipm enter as [pers hctx, h8, hsretU, hpb0, hpb184P, hpbHi, hheap, hucH, hencH, hg0, ha1400u,
    ha1528, ha1536, hg1584, ha1]
  have h184 : pb184.length = 184 := by rw [← hpb184_def]; simp [r.bytes_len u, h48]
  have hw0_eq : word64OfBytesLE (readSlice (r.bytes u) 0 8) 0 = BitVec.ofNat 64 r.capEs := by
    dsimp only [UcRaw.bytes]; simp only [List.append_assoc]; exact word64_readSlice_0_leBytes64 _ _
  v5_split_u hg0, c.a0, [904, 8, 24, 16, 16, 16, 16, 16, 16, 368] =>
    [hg0a, [h904u, [h912u, [h936u, [h952u, [h968u, [h984u, [h1000u, [h1016u, hg1032]]]]]]]]]
  generalize hrbytes_def : r.bytes u = uc128
  have huc128_len : uc128.length = 128 := by rw [← hrbytes_def]; exact r.bytes_len u
  v5_enter
  ipm update exists u24, [pure hu24, h912] from hyp h912u
  v5_auto_steps
  v5_reclaim [hg1032 ha1400u] => hg1032_496
  have hr_uc (o n : Nat) (ho : o + n ≤ 128) : readSlice pb184 o n = readSlice uc128 o n := by
    rw [← hpb184_def, ← hrbytes_def, List.append_assoc,
      readSlice_append_left (by rw [r.bytes_len u]; omega)]
  have hb8_eq : readSlice uc128 8 1 = readSlice (uc128.drop 8) 0 1 := by
    unfold readSlice; rw [List.drop_drop]
  rw [hb8_eq, hr_uc 9 16 (by decide), hr_uc 24 8 (by decide), hr_uc 32 16 (by decide),
    hr_uc 48 16 (by decide), hr_uc 64 16 (by decide), hr_uc 80 16 (by decide),
    hr_uc 96 16 (by decide), hr_uc 112 16 (by decide)]
  have hw920 : word64OfBytesLE (readSlice (writeSlice (writeSlice u24 0
      [(readSlice (uc128.drop 8) 0 1).headD 0#8]) 1
      (leBytes128 (word128OfBytesLE (readSlice uc128 9 16) 0))) 8 8) 0 = BitVec.ofNat 64 u.es.length := by
    rw [← hrbytes_def, readSlice_u24_mid8 u24 (r.bytes u) hu24 (r.bytes_len u)]
    dsimp only [UcRaw.bytes]; simp only [List.append_assoc]
    rw [← List.append_assoc (leBytes64 (BitVec.ofNat 64 r.capEs)),
      readSlice_append_right (by simp)]
    simp only [List.length_append, leBytes64_length, Nat.reduceAdd, Nat.sub_self]
    exact word64_readSlice_0_leBytes64 _ _
  rw [hw920]
  have hpk := pack_uc128_copy_v2 (c.a0 + 904#64) uc128 u24 huc128_len hu24
  rw [← hrbytes_def, hw0_eq] at hpk
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hrbytes_def] at hpk
  ipm have huc904_raw consuming [h904u, h912, h936u, h952u, h968u, h984u, h1000u, h1016u] by hpk
  have huc904_eq : ptsTo (c.a0 + 904#64) .full uc128 = r.Slots (c.a0 + 904#64) u := by
    rw [← hrbytes_def, ucSlots_eq_bytes]
  ipm have hslots consuming [huc904_raw] by (Entails.of_eq huc904_eq)
  by_cases hes2080 : u.es.length = 2080
  · v5_br_false (show (BitVec.ofNat 64 u.es.length != 0x820#64) = false by rw [hes2080]; decide)
    dsimp only [UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    ipm have [s904, [s912, [s920, [s928, [s936, [s944, [s952, [s960, [s968, [s976, [s984, [s992,
      [s1000, [s1008, [s1016, s1024]]]]]]]]]]]]]]] from hyp hslots
    v5_auto_ops
    by_cases hct960 : u.ct1.length = 960
    · v5_br_false (show (BitVec.ofNat 64 u.ct1.length != 0x3c0#64) = false by rw [hct960]; decide)
      v5_auto_ops
      by_cases hek1152 : u.ek.length = 1152
      · v5_br_false (show (BitVec.ofNat 64 u.ek.length != 0x480#64) = false by rw [hek1152]; decide)
        v5_auto_ops
        dsimp only [UcRaw.Heap]; ipm have [hesB, [hekB, [hctB, hauthH]]] from hyp hucH
        cases hau : u.auth with
        | none =>
          dsimp only [UcRaw.OptAuthHeap, hau]; ipm have pure hw0 from hyp hauthH; rw [hw0]; v5_br_t
          have hrep := repack_ucSlots_none_arm8 m (c.a0 + 904#64) u r
            (add_ofNat_bound c.hab (by decide)) hp hau hw0
          dsimp only [UcRaw.Slots] at hrep
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw0, sepConj_assoc] at hrep
          ipm have huc904 consuming [s904, s912, s920, s928, s936, s944, s952, s960, s968, s976,
            s984, s992, s1000, s1008, s1016, s1024, hesB, hekB, hctB] by hrep
          v5_auto_ops
          v5_call_drop_pb_ct1ek m, (c.a0 + 904#64), u, c.physAvail, c.slotsAvail,
            huc904, hheap, add_ofNat_bound c.hab (by decide), pa1, hpa1, u904
          v5_auto_steps; v5_jump_fast
          v5_step_jmp
          v5_step_jmp
          v5_reclaim [hpb0 hpb184P hpbHi] => hpbAll
          v5_reclaim [hg0a u904 hg1032_496] => hg0_1528
          have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
            simp [States.from_pb, hpb,
              CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.from_pb,
              huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.from_pb,
              ENCAPSULATION_STATE_SIZE, CIPHERTEXT1_SIZE, ENCAPSULATION_KEY_SIZE,
              hes2080, hct960, hek1152, hau, Bind.bind, Except.bind, Functor.map, Except.map]
          ipm goal apply by (arm8_err_160 c v.sendingCt1 encCap _ _ enc48 pa1 c.slotsAvail h48
            _ _ (AtomSep.bupd_intro _) (AtomSep.bupd_intro _)
            ⟨herr_pb, by omega, Nat.sub_le _ _⟩ rfl)
          dsimp only [W0, P0, U0]; ipm frame!
        | some a =>
          dsimp only [UcRaw.OptAuthHeap, hau]
          ipm have ⟨pure cRk, pure cMk, pure haP, hrkB, hmkB⟩ from hyp hauthH
          rcases haP with ⟨vrk, vmk, hw0, hw2, hw3, hw5⟩
          rw [hw0]; v5_br_false (add1_ofNat64_beq_zero_false vrk.hc63)
          have hpb_enc (o n : Nat) (ho : o + n ≤ 48) : readSlice pb184 (136 + o) n = readSlice enc48 o n := by
            rw [← hpb184_def]; unfold readSlice
            rw [List.drop_append, List.drop_of_length_le (by simp [r.bytes_len u]),
              show (r.bytes u ++ leBytes64 encCap).length = 136 by simp [r.bytes_len u],
              show 136 + o - 136 = o by omega, List.nil_append]
          ipm goal apply by (arm8_b83_clone c v u r hp a cRk cMk vrk vmk encCap pb184 enc48
            hpb huc_c hes2080 hct960 hek1152 hau hw0 hw2 hw3 hw5 h184 h48 hpb_enc)
          dsimp only [UcRaw.Slots, W0, P0, U0]
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw0]; ipm frame!
      · v5_br_true (ofNat64_ne_beq_false (by have := hp.vek.hle; have := hp.vek.hc63; omega) (by decide) hek1152)
        have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
          simp [States.from_pb, hpb,
            CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.from_pb,
            huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.from_pb,
            ENCAPSULATION_STATE_SIZE, CIPHERTEXT1_SIZE, ENCAPSULATION_KEY_SIZE,
            hes2080, hct960, hek1152, Bind.bind, Except.bind, Functor.map, Except.map]
        ipm goal apply by (arm8_b91_err c v.sendingCt1 u r hp encCap pb184 enc48 h184 h48 herr_pb)
        dsimp only [UcRaw.Slots, W0, P0, U0]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; ipm frame!
    · v5_br_true (ofNat64_ne_beq_false (by have := hp.vct1.hle; have := hp.vct1.hc63; omega) (by decide) hct960)
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.from_pb,
          huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.from_pb,
          ENCAPSULATION_STATE_SIZE, CIPHERTEXT1_SIZE, ENCAPSULATION_KEY_SIZE,
          hes2080, hct960, Bind.bind, Except.bind, Functor.map, Except.map]
      ipm goal apply by (arm8_b91_err c v.sendingCt1 u r hp encCap pb184 enc48 h184 h48 herr_pb)
      dsimp only [UcRaw.Slots, W0, P0, U0]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; ipm frame!
  · v5_br_true (ofNat64_ne_beq_false (by have := hp.ves.hle; have := hp.ves.hc63; omega) (by decide) hes2080)
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.from_pb,
        huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.from_pb,
        ENCAPSULATION_STATE_SIZE, hes2080, Bind.bind, Except.bind, Functor.map, Except.map]
    ipm goal apply by (arm8_b91_err c v.sendingCt1 u r hp encCap pb184 enc48 h184 h48 herr_pb)
    dsimp only [W0, P0, U0]; ipm frame!

private theorem wp_arm8_ekReceivedCt1Sampled (v : V1State.Chunked.EkReceivedCt1Sampled)
    (hpb : c.pb.innerState = some (.ekReceivedCt1Sampled v)) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 8 ∗ ChunkedEkReceivedCt1SampledPBOwn m.Block (c.pbPtr + 8#64) .full v ∗
      ptsToUninit (c.pbPtr + 0xc0#64) 0x20 ∗
      m.Heap c.physAvail c.slotsAvail ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 78 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (c.allocaBase 0 + 864#64), .int .w64 c.pbPtr,
        .int .w64 (c.allocaBase 0 + 1408#64)] := by
  ipm enter as [pers hctx, h8, hsretU, hpb0, hchunk, hpbHi, hheap, ha0, ha1]
  dsimp only [ChunkedEkReceivedCt1SampledPBOwn]
  ipm have [pure _hchunkB, [hucOwn, hencOwn]] from hyp hchunk
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  ipm have ⟨pure encCap, pure enc48, pure he48P, heCapP, he48P_pts, hencH⟩ consuming [hencOwn] by
    (unpack_optPolyEncPB m.Block (c.pbPtr + 0x88#64) v.sendingCt1)
  have h48 : enc48.length = 48 := he48P.2
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hucFlat : OptUnchunkedCt1SentEkReceivedPBOwn m.Block (c.pbPtr + 8#64) .full v.uc ⊢
      ∃ₛ u128 : List (BitVec 8), ∃ₛ ucHeap : SepProp,
        ⌜u128.length = 128 ∧
          (match v.uc with
           | none => word64OfBytesLE (readSlice u128 0 8) 0 = vecNoneNicheWord ∧ ucHeap = emp
           | some u => ∃ r : UcRaw, UcRawProps u r ∧ u128 = r.bytes u ∧ ucHeap = r.Heap m u)⌝ ∗
        ptsTo (c.pbPtr + 8#64) .full u128 ∗ ucHeap := by
    cases huc : v.uc with
    | none =>
      dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn]; ipm enter as ⟨pure t120, pure ht, hn, htP⟩
      ipm goal exists (leBytes64 vecNoneNicheWord ++ t120); ipm goal exists emp; ipm goal split left []
      · ipm goal pure; exact ⟨by simp [ht.2], word64_readSlice_0_leBytes64 _ _, rfl⟩
      · have hm := merge_pts_off (base := c.pbPtr) (o1 := 8) (o2 := 16) (n1 := 8) (n2 := 120)
          (leBytes64 vecNoneNicheWord) t120 (leBytes64_length _) ht.2
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hm ⊢
        ipm have hall consuming [hn, htP] by (Entails.of_eq hm); ipm frame!
    | some u =>
      dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn]; ipm enter as h
      ipm have ⟨pure r, pure hp, hbytes, hH⟩ consuming [h] by (unpack_uc_arm8 m (c.pbPtr + 8#64) u)
      ipm goal exists (r.bytes u); ipm goal exists (r.Heap m u)
      ipm goal split left []; · ipm goal pure; exact ⟨r.bytes_len u, r, hp, rfl, rfl⟩
      ipm frame!
  ipm have ⟨pure u128, pure ucHeap, pure hu128P, hu128P_pts, hucH⟩ consuming [hucOwn] by hucFlat
  rcases hu128P with ⟨hu128_len, hucSpec⟩
  set pb184 := u128 ++ leBytes64 encCap ++ enc48
  have h184 : pb184.length = 184 := by simp [pb184, hu128_len, h48]
  have hpb184_m : (ptsTo (c.pbPtr + 8#64) .full u128 ∗ ptsTo (c.pbPtr + 0x88#64) .full (leBytes64 encCap) ∗
      ptsTo (c.pbPtr + 0x90#64) .full enc48) = ptsTo (c.pbPtr + 8#64) .full pb184 := by
    rw [merge_pts_off (base := c.pbPtr) (o1 := 0x88) (o2 := 0x90) (n1 := 8) (n2 := 48)
          (leBytes64 encCap) enc48 (leBytes64_length _) h48,
        merge_pts_off (base := c.pbPtr) (o1 := 8) (o2 := 0x88) (n1 := 128) (n2 := 56)
          u128 _ hu128_len (by simp [h48])]
    simp only [pb184, List.append_assoc]
  dsimp only [ptsToU64]
  ipm have hpb184P consuming [hu128P_pts, heCapP, he48P_pts] by (Entails.of_eq hpb184_m)
  v5_split_u ha0, c.a0, [1400, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8, 728] =>
    [hg0, [a1400, [a1416, [a1432, [a1448, [a1464, [a1480, [a1496, [a1512, [a1528, [a1544, [a1560, [a1576, hg1584]]]]]]]]]]]]]
  v5_auto_ops
  have hq11 := ptsToQChunks_entails (c.a0 + 1400#64) pb184 0 11 (by decide) (by omega)
  simp only [ptsToQChunks, BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hq11
  ipm have h176P consuming [a1400, a1416, a1432, a1448, a1464, a1480, a1496, a1512, a1528, a1544, a1560] by hq11
  rw [leBytes64_word64_readSlice8 pb184 176 (by omega)]
  have hm184 : (ptsTo (c.a0 + 1400#64) .full (readSlice pb184 0 176) ∗
      ptsTo (c.a0 + 1576#64) .full (readSlice pb184 176 8)) = ptsTo (c.a0 + 1400#64) .full pb184 := by
    rw [merge_pts_off (base := c.a0) (o1 := 1400) (o2 := 1576) (n1 := 176) (n2 := 8) _ _
      (readSlice_length (by omega)) (readSlice_length (by omega)),
      readSlice_adj_append pb184 0 176 8 (by omega),
      show readSlice pb184 0 184 = pb184 by unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h184)]]
  ipm have ha1400_all consuming [h176P, a1576] by (Entails.of_eq hm184)
  have ha1400_sp : ptsTo (c.a0 + 1400#64) .full pb184 =
      (ptsTo (c.a0 + 1400#64) .full u128 ∗
       ptsTo (c.a0 + 1528#64) .full (leBytes64 encCap) ∗
       ptsTo (c.a0 + 1536#64) .full enc48) := by
    dsimp only [pb184]
    rw [ptsTo_append (by simp [hu128_len, h48]), ptsTo_append (by simp [hu128_len]),
      List.length_append, hu128_len, leBytes64_length, sepConj_assoc]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  ipm have [ha1400u, [ha1528, ha1536]] consuming [ha1400_all] by (Entails.of_eq ha1400_sp)
  have hw0_pb : word64OfBytesLE (readSlice (leBytes128 (word128OfBytesLE (readSlice pb184 0 16) 0)) 0 8) 0 =
      word64OfBytesLE (readSlice u128 0 8) 0 := by
    rw [word64_readSlice0_of_leBytes128 pb184 (by omega)]
    dsimp only [pb184]; rw [List.append_assoc, word64_readSlice_append_left (by omega)]
  rw [hw0_pb]
  cases huc_c : v.uc with
  | none =>
    simp only [huc_c] at hucSpec; rcases hucSpec with ⟨hw0, rfl⟩; rw [hw0]; v5_br_t
    ipm have pure _hTriv consuming [hucH] by (Entails.of_eq (AtomSep.pure_true).symm)
    v5_step_jmp
    v5_reclaim [hpb0 hpb184P hpbHi] => hpbAll
    v5_reclaim [hg0 ha1400u] => hg0_1528
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.from_pb,
        huc_c, Bind.bind, Except.bind, Functor.map, Except.map]
    ipm goal apply by (arm8_err_160 c v.sendingCt1 encCap _ _ enc48 c.physAvail c.slotsAvail h48
      _ _ (AtomSep.bupd_intro _) (AtomSep.bupd_intro _)
      ⟨herr_pb, Nat.sub_le _ _, Nat.sub_le _ _⟩ rfl)
    dsimp only [W0, P0, U0]; ipm frame!
  | some u =>
    simp only [huc_c] at hucSpec; rcases hucSpec with ⟨r, hp, rfl, rfl⟩
    have hw0_eq : word64OfBytesLE (readSlice (r.bytes u) 0 8) 0 = BitVec.ofNat 64 r.capEs := by
      dsimp only [UcRaw.bytes]; simp only [List.append_assoc]; exact word64_readSlice_0_leBytes64 _ _
    rw [hw0_eq]; v5_br_false (add1_ofNat64_beq_zero_false hp.ves.hc63)
    ipm goal apply by (arm8_b79_check c v u r hp encCap pb184 enc48 hpb huc_c h48 rfl)
    dsimp only [W0, P0, U0]; ipm frame!

end Arm8

/-- Top-level V5 ABI theorem for Arm 8 (`EkReceivedCt1Sampled`, entry block `B78`). -/
public theorem states_from_pb_arm8_ok
    {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (hpl : SpqrStatesFromPbPlacement pl)
    (pbPtr sretPtr : BitVec 64) (pb : V1State) (v : V1State.Chunked.EkReceivedCt1Sampled)
    (physAvail slotsAvail : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl)
    (hpb : pb.innerState = some (.ekReceivedCt1Sampled v)) :
    AbiCallOk onExit (pl.atomAddr statesFromPbAtom.id) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
        (statesFromPbStackNeed deps)) := by
  refine states_from_pb_v5_bridge m deps hpl pbPtr sretPtr pb physAvail slotsAvail hmax_or hctx ?_
  intro c x1 x2 x3 x4 x5 x6 v0 v1 v2 v3 v4 hcpb
  have hpb' : c.pb.innerState = some (.ekReceivedCt1Sampled v) := hcpb ▸ hpb
  have hdisc_ne : BitVec.ofNat 64 (0x8000000000000000 + 8) + 2#64 ≠ 0#64 := by decide
  ipm enter as [pers hctx', h8, ha0, ha1, hsretU, hpbOwn, hheap]
  dsimp only [V1StatePBOwn]; rw [hpb']
  ipm have ⟨pure tail32, pure hpbB, hdisc, hchunk, hpbHi⟩ from hyp hpbOwn
  ipm goal apply by (wp_entry_b0_to_b2 c x1 x2 x3 x4 x5 x6 v0 v1 v2 v3 v4
    (BitVec.ofNat 64 (0x8000000000000000 + 8))
    (ctx ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ChunkedEkReceivedCt1SampledPBOwn m.Block (c.pbPtr + 8#64) .full v ∗
      ptsTo (c.pbPtr + 0xc0#64) .full tail32 ∗ m.Heap c.physAvail c.slotsAvail)
    hdisc_ne ?_)
  · ipm frame!
  · ipm enter as [h8, [hdisc, [pers hctx2, [ha0, [ha1, [hsretU, [hchunk, [hpbHi, hheap]]]]]]]]
    ipm goal apply by (wp_entry_b2_arm c (ctx_ro_jt hctx) x1 x2 x3 x4 x5 x6 v3 v4 8 (by decide)
      78 _
      (ptsToUninit (c.allocaBase 0) 8 ∗ ptsToU64 c.pbPtr .full (BitVec.ofNat 64 (0x8000000000000000 + 8)) ∗
        ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        ChunkedEkReceivedCt1SampledPBOwn m.Block (c.pbPtr + 8#64) .full v ∗
        ptsTo (c.pbPtr + 0xc0#64) .full tail32 ∗ m.Heap c.physAvail c.slotsAvail)
      ⟨rfl, rfl⟩ ?_)
    · ipm frame!
    · ipm enter as [pers hctx3, [h8, [hdisc, [ha0, [ha1, [hsretU, [hchunk, [hpbHi, hheap]]]]]]]]
      dsimp only [ptsToU64]
      have htail32 : tail32.length = 32 := hpbB.2
      v5_reclaim [hdisc] => hpb0
      v5_reclaim [hpbHi] => hpbHiU
      ipm goal apply by (wp_arm8_ekReceivedCt1Sampled c v hpb'); ipm frame!

end LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group4
