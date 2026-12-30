/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5StatesFromPbDecomp
import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry
import LibsignalBinary.Proofs.Spqr.StatesFromPbOk
import LibsignalBinary.Proofs.Spqr.StatesFromPbPack
import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc
import LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunked
import LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs
import LibsignalBinary.Proofs.Common.FastSep
meta import Lean

/-!
# SPQR v1.6.0 `States::from_pb` V5 Group 5: Arm 2 (`HeaderSent`)

Proves Arm 2 (`HeaderSent`, entry block `B25`) of `States::from_pb` on ProofLib V5
(`GeneratedLean.VDec.SpqrV5StatesFromPbDecomp` + `StatesFromPbV2Defs`).
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group5

open Arm64
open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Entails MachineRegs AbiCallOk
  emp ptsTo ptsToU64 ptsToUninit
  sepConj_assoc ptsTo_append ptsTo_uninit_of_full
)
open AtomSep.Pure (readSlice readSlice_length writeSlice leBytes128_length leBytes32_length)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (V4Fn Val)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error Authenticator ProtoAuthenticator PolyEncoder PolyDecoder PolynomialEncoder PolynomialDecoder
  V1State States StatesResult pbToProtoPolyEncoder pbToProtoPolyDecoder spqrPolyApi spqrAuthApi
  DECAPSULATION_KEY_SIZE CIPHERTEXT1_SIZE encoderFromPbStateDecode decoderFromPbStateDecode
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk (EkSent)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn PolyEncoderOwn PolyDecoderOwn ProtoPolyEncoderOwn
  ProtoPolyDecoderOwn SpqrErrorOwn AuthenticatorOwn ProtoAuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  V1StatePBOwn ChunkedHeaderSentPBOwn OptUnchunkedEkSentPBOwn UnchunkedEkSentPBOwn
  OptProtoAuthenticatorOwn polyEncoderFromPb_isOk polyDecoderFromPb_isOk
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesResultOwn StatesOwn ChunkedHeaderSentOwn UnchunkedEkSentOwn
  PolyEncoderFromPbOutOwn PolyDecoderFromPbOutOwn statesFromPbSpec
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  SpqrStatesFromPbDeps SpqrStatesFromPbPlacement SpqrStatesFromPbCodeCtx statesFromPbAtom
  OptAuthMaxOk V1StateAuthMaxOk optAllocPhysCost optAllocSlotsCost
  inlineAuthPhysCost inlineAuthSlotsCost req_le_max_of_phys_avail
  add_ofNat_bound leBytes64_length pack_byteVec_hdr
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  statesFromPbPhysNeed statesFromPbSlotsNeed optInlineAuthPhys optInlineAuthSlots
  optEncPhys optEncSlots optDecPhys optDecSlots
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (
  ClonedVecBuf pack_cloned_byteVec reclaim_clonedVecBuf
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (
  leBytes64_word64_readSlice8 leBytes128_word128_readSlice16
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbPack (sretBytes010_190)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (
  polyEncTag64 polyEncTag32 polyEncPolys PolyEncCoreHeap PolyDecCoreHeap ProtoPolyEncHeap
  unpack_polyEncoderTag64 extract_polySlice_from_core388
)
open GeneratedLean.VDec.SpqrV5StatesFromPbDecomp (
  spqrStatesFromPb_ccTable spqrStatesFromPb_hints spqrStatesFromPb_l1
  spqrStatesFromPb_atom_ok spqrStatesFromPb_no_tpidr
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs (
  ErrBfmPack IteBuf OptAuthFlatSpec OptDecHeap OptEncHeap SWP StatesV5Ctx StatesV5EpBlocks
  V2OkStageGaps V2OkStageOwn V2SretWritten VecProps
  addPState_eq_false_of_lt63 copy23_q16_u8_ov15 dropGlueV5Spec
  iteBuf_to_uninit ite_emp_eq_zero ite_emp_ne_zero
  leBytes64_word64_exact markDeadFn markDeadHints merge_11x16_v2 mkOk429Regs mul24_shift_v2
  ofNat64_beq_zero_false ofNat64_beq_zero_true pack_err_3u64_md_p pack_err_3u64_sd_p
  pack_polyDecoder_from_sret_v2
  polyDecFromPbV5Spec polyEncFromPbV5Spec polyEncTag64_ne_two polyEncoderTag64_to_own
  ptsTo_merge_eq raiseFn_markDead_getElem? readSlice_append_left readSlice_append_right spqrStatesFromPbDeadIds
  spqrStatesFromPb_v5_ctx_sound sretInitOwn subPState32_eq_false subPState64_ne_true_of_ne
  unpack_optDecHeap_some unpack_optPolyDecPB unpack_optPolyEncPB unpack_polyDecFromPb_ok
  v2_copy15_rev v2_copy23_take23 v2_dec400_readSlice_mid v2_dec400_s100_eq v2_err_md_pack
  v2_err_sd_pack v2_flatten_byteVec24 v2_flatten_optAuth48 v2_leBytes32_getD0_readSlice1
  v2_merge_enc392_b24_368 v2_merge_s250_24_8_L v2_pack_optDecHeap_some v2_pack_protoPolyDec_copy
  v2_pack_protoPolyEnc_copy v2_polyDec_merge_400 v2_polyEnc_merge_392 v2_repack_optPolyEnc_some
  v2_split_enc392_24_368 v2_sretBytes010_190_of_enc392 v2_sret_pack_enc008 v2_stage_merge_s360
  v2_x28_take7_of_readSlice v2_x9_shl8_of_readSlice word64_readSlice_0_leBytes64
  wpOps_call_ipm wp_drop_byteVecSlice_loop wp_entry_b0_to_b2 wp_entry_b2_arm
  wp_err_441 wp_ok_429 write_u64_b1_w4_h2_b1
)

private abbrev P0 (base : BitVec 64) (off : Nat) (bs : List (BitVec 8)) : SepProp :=
  ptsTo (base + BitVec.ofNat 64 off) .full bs

private abbrev U0 (base : BitVec 64) (off n : Nat) : SepProp :=
  ptsToUninit (base + BitVec.ofNat 64 off) n

private abbrev W0 (base : BitVec 64) (off : Nat) (w : BitVec 64) : SepProp :=
  ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 w)

private abbrev spqrFn2Live : V4Fn :=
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

declare_spqr_blk_cache [26, 27, 35, 116, 184, 186, 187, 190, 194, 205, 377, 389, 392, 393, 396, 398, 399, 405, 406, 407, 408, 409, 410, 411, 412, 490]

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

private theorem spqrEpBlocks : StatesV5EpBlocks spqrFn2Live :=
  { h0 := spqr_blk_eq% 0
    h1 := spqr_blk_eq% 1
    h2 := spqr_blk_eq% 2
    h301 := spqr_blk_eq% 301
    h429 := spqr_blk_eq% 429
    h430 := spqr_blk_eq% 430
    h441 := spqr_blk_eq% 441
    h442 := spqr_blk_eq% 442 }

private theorem spqrDeadOk :
    (markDeadHints spqrStatesFromPb_hints spqrStatesFromPbDeadIds).blocks.all
      (fun b => b.dead || b.off + b.insnsLen * 4 <= 11480 || 11540 < b.off) = true := by
  decide +kernel

private theorem spqr_v5_run {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (hpl : SpqrStatesFromPbPlacement pl) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (physAvail slotsAvail : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl)
    (hBody : ∀ (c : StatesV5Ctx (F := F) (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) spqrFn2Live)
        (x1 x2 x3 x4 x5 x6 : BitVec 64) (v0 v1 v2 v3 v4 : BitVec 128),
        c.pb = pb →
        (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗
          sretInitOwn (F := F) c.sretPtr c.pb ∗ V1StatePBOwn m.Block c.pbPtr .full c.pb ∗
          m.Heap c.physAvail c.slotsAvail) ⊢
          SWP c 0 [.int .w64 c.sretPtr, .int .w64 c.pbPtr, .int .w64 x1, .int .w64 x2,
            .int .w64 x3, .int .w64 x4, .int .w64 x5, .int .w64 x6,
            .v128 v0, .v128 v1, .v128 v2, .v128 v3, .v128 v4]) :
    AbiCallOk onExit (pl.atomAddr statesFromPbAtom.id) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
        (StatesFromPbCommon.statesFromPbStackNeed deps)) := by
  have hcode_ct1 : ctx ⊢ AtomSep.ObjLink.CodeAtomLoaded StatesFromPbBase.ct1SentFromPbAtom pl :=
    hctx.trans (by
      dsimp only [SpqrStatesFromPbCodeCtx]
      exact AtomSep.sepConj_elim_left _ _)
  have hcode_ek : ctx ⊢ AtomSep.ObjLink.CodeAtomLoaded StatesFromPbBase.ekSentCt1RecvFromPbAtom pl :=
    hctx.trans (by
      dsimp only [SpqrStatesFromPbCodeCtx]
      exact (AtomSep.sepConj_elim_right _ _).trans (AtomSep.sepConj_elim_left _ _))
  have hcode_main : ctx ⊢ AtomSep.ObjLink.CodeAtomLoaded statesFromPbAtom pl :=
    hctx.trans (by
      dsimp only [SpqrStatesFromPbCodeCtx]
      exact (AtomSep.sepConj_elim_right _ _).trans
        ((AtomSep.sepConj_elim_right _ _).trans (AtomSep.sepConj_elim_left _ _)))
  exact spqrStatesFromPb_v5_ctx_sound deps hpl hcode_main hcode_ct1 hcode_ek
    spqrStatesFromPb_ccTable spqrStatesFromPb_hints spqrStatesFromPb_l1
    spqrStatesFromPb_atom_ok (by decide +kernel) spqrDeadOk
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl rfl
    spqrEpBlocks pbPtr sretPtr pb physAvail slotsAvail hmax_or hBody

section Arm2

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (c : StatesV5Ctx (F := F) (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) spqrFn2Live)

private abbrev Arm2Cloned (m : MallocngIface onExit pl) (u : V1State.Unchunked.EkSent)
    (a : ProtoAuthenticator) (dstRk dstMk ptrDk : BitVec 64) (capDk : Nat) : SepProp :=
  ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ IteBuf m ptrDk u.dk capDk

private abbrev Arm2Saved (a0 : BitVec 64) (u : V1State.Unchunked.EkSent)
    (a : ProtoAuthenticator) (dstMk ptrDk : BitVec 64) : SepProp :=
  W0 a0 152 (BitVec.ofNat 64 u.dk.length) ∗ U0 a0 160 32 ∗
  W0 a0 192 (BitVec.ofNat 64 a.rootKey.length) ∗ W0 a0 200 dstMk ∗ U0 a0 208 8 ∗ W0 a0 216 ptrDk

private abbrev Arm2UcSpec (m : MallocngIface onExit pl) (v : V1State.Chunked.HeaderSent)
    (u80 : List (BitVec 8)) (ucHeap : SepProp) : Prop :=
  match v.uc with
  | none => word64OfBytesLE (readSlice u80 0 8) 0 = vecNoneNicheWord ∧ ucHeap = emp
  | some u => ∃ (cDk : Nat) (bDk : BitVec 64) (aH : SepProp),
      VecProps bDk u.dk cDk ∧
      word64OfBytesLE (readSlice u80 0 8) 0 = BitVec.ofNat 64 cDk ∧
      word64OfBytesLE (readSlice u80 8 8) 0 = bDk ∧
      word64OfBytesLE (readSlice u80 16 8) 0 = BitVec.ofNat 64 u.dk.length ∧
      word64OfBytesLE (readSlice u80 72 8) 0 = u.epoch ∧
      OptAuthFlatSpec m u.auth (readSlice u80 24 48) aH ∧
      ucHeap = (aH ∗ IteBuf m bDk u.dk cDk)

private theorem readSlice_u80_auth (u80 : List (BitVec 8)) (o : Nat) (ho : o + 8 ≤ 48) :
    readSlice u80 (24 + o) 8 = readSlice (readSlice u80 24 48) o 8 := by
  unfold readSlice; rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]

private theorem arm2_flatten_uc (m : MallocngIface onExit pl) (pbPtr : BitVec 64)
    (v : V1State.Chunked.HeaderSent) :
    OptUnchunkedEkSentPBOwn m.Block (pbPtr + 8#64) .full v.uc ⊢
      ∃ₛ u80 : List (BitVec 8), ∃ₛ ucHeap : SepProp,
        ⌜u80.length = 80 ∧ Arm2UcSpec m v u80 ucHeap⌝ ∗ ptsTo (pbPtr + 8#64) .full u80 ∗ ucHeap := by
  cases huc : v.uc with
  | none =>
    simp only [OptUnchunkedEkSentPBOwn, Arm2UcSpec, huc]
    ipm enter as ⟨pure tail, pure hp, hnic, htlP⟩; dsimp only [ptsToU64]
    ipm have h80 consuming [hnic, htlP] by
      (Entails.of_eq (ptsTo_merge_eq (n1 := 8) (n2 := 72) _ _ (leBytes64_length _) hp.2))
    ipm goal exists (leBytes64 vecNoneNicheWord ++ tail); ipm goal exists emp
    ipm goal split left []
    · ipm goal pure; exact ⟨by simp [hp.2], word64_readSlice_0_leBytes64 _ _, rfl⟩
    · ipm frame!
  | some u =>
    dsimp only [OptUnchunkedEkSentPBOwn, UnchunkedEkSentPBOwn, huc]
    ipm enter as [pure _hb, [hdk, [hauth, hep]]]
    ipm have ⟨pure d24, pure cDk, pure bDk, pure hdP, hdP, hdkB⟩ consuming [hdk] by
      (v2_flatten_byteVec24 m (pbPtr + 8#64) u.dk)
    ipm have ⟨pure a48, pure aH, pure haP, haP, haB⟩ consuming [hauth] by
      (v2_flatten_optAuth48 m ((pbPtr + 8#64) + 24#64) u.auth)
    rcases hdP with ⟨hd24, vdk, _, hdc, hdb, hdl⟩; rcases haP with ⟨ha48, haspec⟩
    dsimp only [ptsToU64]
    ipm have h72 consuming [hdP, haP] by
      (Entails.of_eq (ptsTo_merge_eq (n1 := 24) (n2 := 48) _ _ hd24 ha48))
    have h72l : (d24 ++ a48).length = 72 := by simp [hd24, ha48]
    ipm have h80 consuming [h72, hep] by
      (Entails.of_eq (ptsTo_merge_eq (n1 := 72) (n2 := 8) _ _ h72l (leBytes64_length _)))
    ipm goal exists (d24 ++ a48 ++ leBytes64 u.epoch); ipm goal exists (aH ∗ IteBuf m bDk u.dk cDk)
    ipm goal split left []
    · ipm goal pure
      refine ⟨by simp [hd24, ha48], ?_⟩
      simp only [Arm2UcSpec, huc]
      refine ⟨cDk, bDk, aH, vdk, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · rw [List.append_assoc, readSlice_append_left (by omega)]; exact hdc
      · rw [List.append_assoc, readSlice_append_left (by omega)]; exact hdb
      · rw [List.append_assoc, readSlice_append_left (by omega)]; exact hdl
      · rw [readSlice_append_right (by omega), h72l, Nat.sub_self]
        exact word64_readSlice_0_leBytes64 _ []
      · rw [List.append_assoc, readSlice_append_right (by omega), hd24, Nat.sub_self,
          readSlice_append_left (by omega),
          show readSlice a48 0 48 = a48 by unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq ha48)]]
        exact haspec
    · ipm frame!

private theorem bvInsertBits_8_56_trunc8 (x y : BitVec 64) :
    (ProofLib.V4.bvInsertBits 8 56 x y).truncate 8 = x.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  rw [ProofLib.V4.bvInsertBits_getLsbD (hi := by omega)]
  split <;> [omega; rfl]

private abbrev Arm2ErrTag (x23 : BitVec 64) (err : Error) : Prop :=
  (err = .stateDecode ∧ x23.truncate 8 = 0#8) ∨ (err = .msgDecode ∧ x23.truncate 8 = 2#8)

private theorem arm2_err_194 (x23 x25 x26 : BitVec 64) (err : Error) (pa sa : Nat)
    (hok : c.errOk err pa sa) (htag : Arm2ErrTag x23 err) :
    (ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 194 [.int .w64 c.sretPtr, .int .w64 x23, .int .w64 x25, .int .w64 x26] := by
  ipm enter as [h8, [hsretI, [hpb, [hheap, [ha0, ha1]]]]]
  dsimp only [sretInitOwn]; rw [hok.1]
  ipm have [hsret32, ⟨pure tail, pure htail, hsretT⟩] from hyp hsretI
  v5_split_u hsret32, c.sretPtr, [8, 8, 8, 8] => [hs0, [hs8, [hs16, hs24]]]
  v5_split_u ha0, c.a0, [192, 8, 2112] => [ha0a, [ha192, ha200]]
  v5_auto_ops
  ipm update ⟨pure b192, pure hb192, ha192⟩ from hyp ha192
  v5_auto_steps; v5_jump_fast
  v5_reclaim [ha0a ha192 ha200] => ha0
  have herr_own : (ptsTo (c.sretPtr + 8#64) .full (leBytes64 (ProofLib.V4.bvInsertBits 8 56 x23 x26)) ∗
      ptsTo (c.sretPtr + 16#64) .full (leBytes64 (word64OfBytesLE b192 0)) ∗
      ptsTo (c.sretPtr + 24#64) .full (leBytes64 x25)) ⊢
      SpqrErrorOwn (c.sretPtr + 8#64) .full err := by
    rcases htag with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
    · exact pack_err_3u64_sd_p c.sretPtr _ _ _ c.hsret (by rw [bvInsertBits_8_56_trunc8, hx])
    · exact pack_err_3u64_md_p c.sretPtr _ _ _ c.hsret (by rw [bvInsertBits_8_56_trunc8, hx])
  ipm have herrO consuming [hs8, hs16, hs24] by herr_own
  ipm goal apply by (wp_err_441 c err tail pa sa hok.1 htail hok.2.1 hok.2.2)
  ipm frame!

private theorem add_ofNat_bv64_ne_zero {n : Nat} (hn : n < 2 ^ 63) (k : BitVec 64)
    (hk : k = 1#64 ∨ k = 2#64) : ((BitVec.ofNat 64 n + k) == 0#64) = false := by
  have hne : BitVec.ofNat 64 n + k ≠ 0#64 := by
    rcases hk with rfl | rfl <;> (
      intro h; have := congrArg BitVec.toNat h
      simp [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega)
  simp [hne]

private theorem add_ofNat_bv64_bne_zero {n : Nat} (hn : n < 2 ^ 63) (k : BitVec 64)
    (hk : k = 1#64 ∨ k = 2#64) : ((BitVec.ofNat 64 n + k) != 0#64) = true := by
  simp [bne, add_ofNat_bv64_ne_zero hn k hk]

private theorem arm2_drop_dec_187 (d : PolynomialDecoder) (dCap : BitVec 64)
    (dec32 : List (BitVec 8)) (x23 x25 x26 : BitVec 64) (err : Error) (pa sa : Nat)
    (hok : c.errOk err pa sa) (h32 : dec32.length = 32) (htag : Arm2ErrTag x23 err) :
    (c.base pa sa ∗ OptDecHeap m.Block (some d) dCap dec32 ∗
      ptsToUninit c.a0 1048 ∗ P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 1232 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 187 [.int .w64 c.sretPtr, .int .w64 x23, .int .w64 x25, .int .w64 dCap, .int .w64 x26] := by
  dsimp only [StatesV5Ctx.base, P0, U0]
  ipm enter as [[pers hctx, [h8, [hsretI, [hpb, hheap]]]], [hdecH, [hg0, [hd32P, [hg1080, ha1]]]]]
  ipm have ⟨pure capD, pure bufD, pure hdP, hnest⟩ consuming [hdecH] by
    (unpack_optDecHeap_some m d dCap dec32)
  rcases hdP with ⟨hc59, hleD, hneD, rfl, hd0, hd8, _, _⟩
  v5_auto_ops
  have h192 : (ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ptsToUninit c.a0 1048 ∗ P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 1232 ∗ ptsToUninit c.a1 8 ∗
      (if capD = 0 then emp else (|==> ptsToUninit bufD (24 * capD)) ∗ m.Block bufD (24 * capD))) ⊢
      SWP c 192 [.int .w64 c.sretPtr, .int .w64 x23, .int .w64 x25, .int .w64 (BitVec.ofNat 64 capD),
        .int .w64 bufD, .int .w64 x26] := by
    dsimp only [P0, U0]
    ipm enter as [h8, [hsretI, [hpb, [hheap, [hg0, [hd32P, [hg1080, [ha1, hbuf]]]]]]]]
    v5_auto_ops
    by_cases hc0 : capD = 0
    · simp only [hc0, ↓reduceIte]
      ipm have pure _hT consuming [hbuf] by (Entails.of_eq (AtomSep.pure_true).symm)
      v5_br_t
      v5_reclaim [hg0 hd32P hg1080] => ha0
      ipm goal apply by (arm2_err_194 c x23 x25 x26 err pa sa hok htag); ipm frame!
    · simp only [hc0, ↓reduceIte]
      ipm have [hu, hblk] from hyp hbuf
      v5_br_false (ofNat64_beq_zero_false (by omega) hc0)
      v5_auto_ops
      ipm goal apply by (wpOps_call_ipm (sym := 5) (cc := 4)
        (spec := StatesFromPbV2Defs.deallocV5Spec m bufD (24 * capD) pa sa)
        ⟨bufD, 24 * capD, pa, sa, rfl⟩)
      ipm goal split left [hu, hblk, hheap]
      · dsimp only [StatesFromPbV2Defs.deallocV5Spec, StatesFromPbV2Defs.v5A64, ProofLib.V4.envGetList,
          ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, ProofLib.V4.Val.as64]
        ipm update hu from hyp hu
        ipm goal apply by (AtomSep.bupd_intro _)
        ipm goal split left []
        · ipm goal pure; exact ⟨by bv_omega, hneD⟩
        · ipm frame!
      ipm intro pure _rets, _hPost
      dsimp only [StatesFromPbV2Defs.deallocV5Spec]
      ipm have [pure _hrets, hheap] from hyp _hPost; subst _hrets
      dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
      v5_auto_steps; v5_jump_fast
      v5_reclaim [hg0 hd32P hg1080] => ha0
      ipm goal apply by (arm2_err_194 c x23 x25 x26 err pa sa hok htag); ipm frame!
  rw [hd0, hd8]
  cases hpts : d.pts with
  | nil =>
    simp only [List.length_nil]
    v5_br_t
    ipm have hbuf consuming [hnest] by
      (show StatesFromPbV2Defs.IteNestedBuf m bufD [] capD ⊢
          (if capD = 0 then emp else (|==> ptsToUninit bufD (24 * capD)) ∗ m.Block bufD (24 * capD)) by
        dsimp only [StatesFromPbV2Defs.IteNestedBuf, StatesFromPbReloc.NestedVecHeap]
        simp only [List.length_nil, Nat.sub_zero]
        by_cases hc0 : capD = 0
        · simp only [hc0, ↓reduceIte]
          ipm enter as [pure _, hE]; ipm goal exact hE
        · simp only [hc0, ↓reduceIte]
          ipm enter as [pure _, [h0, [h1, h2]]]
          dsimp only [Defs.SpqrByteVecSliceOwn]
          ipm have pure _hE consuming [h0] by (Entails.of_eq (AtomSep.pure_true).symm)
          rw [show 0 * 24 = 0 by decide, show capD * 24 = 24 * capD by omega,
            show bufD + BitVec.ofNat 64 0 = bufD by bv_omega]
          ipm have h1b consuming [h1] by (AtomSep.bupd_intro _)
          ipm frame!)
    ipm goal apply by h192; dsimp only [P0, U0]; ipm frame!
  | cons v vs =>
    have hneLen : (v :: vs).length ≠ 0 := by simp
    have hlt63 : (v :: vs).length < 2 ^ 63 := by rw [← hpts]; omega
    v5_br_false (ofNat64_beq_zero_false hlt63 hneLen)
    have hcapNe : capD ≠ 0 := by rw [hpts] at hleD; simp at hleD; omega
    ipm have [hslice, [htail, hblk]] consuming [hnest] by
      (show StatesFromPbV2Defs.IteNestedBuf m bufD (v :: vs) capD ⊢
          Defs.SpqrByteVecSliceOwn m.Block bufD .full (v :: vs) ∗
          ptsToUninit (bufD + BitVec.ofNat 64 (24 * (v :: vs).length)) (24 * (capD - (v :: vs).length)) ∗
          m.Block bufD (24 * capD) by
        dsimp only [StatesFromPbV2Defs.IteNestedBuf, StatesFromPbReloc.NestedVecHeap]
        simp only [hcapNe, ↓reduceIte]
        ipm enter as [pure _, [h0, [h1, h2]]]
        rw [show (v :: vs).length * 24 = 24 * (v :: vs).length by omega,
          show (capD - (v :: vs).length) * 24 = 24 * (capD - (v :: vs).length) by omega,
          show capD * 24 = 24 * capD by omega]
        ipm frame!)
    v5_step_jmp
    have h190_ind : ∀ (xs : List (List (BitVec 8))) (x0 : List (BitVec 8))
        (base : BitVec 64) (R : SepProp),
        (x0 :: xs).length < 2 ^ 63 → 24 * (x0 :: xs).length < 2 ^ 64 →
        ((|==> ptsToUninit base (24 * (x0 :: xs).length)) ∗ R ∗ m.Heap pa sa ⊢
          SWP c 192 [.int .w64 c.sretPtr, .int .w64 x23, .int .w64 x25, .int .w64 (BitVec.ofNat 64 capD),
            .int .w64 bufD, .int .w64 x26]) →
        (Defs.SpqrByteVecSliceOwn m.Block base .full (x0 :: xs) ∗ R ∗ m.Heap pa sa) ⊢
          SWP c 190 [.int .w64 c.sretPtr, .int .w64 x23, .int .w64 x25,
            .int .w64 (BitVec.ofNat 64 (x0 :: xs).length),
            .int .w64 (BitVec.ofNat 64 capD), .int .w64 bufD, .int .w64 (base + 8#64), .int .w64 x26] := by
      intro xs
      induction xs with
      | nil =>
        intro x0 base R _ _ hfin
        dsimp only [Defs.SpqrByteVecSliceOwn]
        ipm enter as [[hx0, hnil], [hR, hheap]]
        ipm have pure _hE consuming [hnil] by (Entails.of_eq (AtomSep.pure_true).symm)
        ipm have ⟨pure u24, pure capE, pure ptrE, pure huP, hu24, heBuf⟩ consuming [hx0] by
          (v2_flatten_byteVec24 m base x0)
        rcases huP with ⟨hu24l, ve, _, hcapW, hptrW, _⟩
        v5_auto_ops
        rw [hcapW]
        v5_opt_dealloc_ite m, ptrE, x0, capE, ve, pa, sa, heBuf, hheap => (
          v5_auto_ops
          simp only [List.length_singleton]
          v5_br_t
          ipm have hb24 consuming [hu24] by (StatesFromPbV2Defs.v5_ptsTo_to_uninit_len base u24 24 hu24l)
          simp only [List.length_singleton, Nat.mul_one] at hfin
          ipm goal apply by hfin; ipm frame!)
      | cons x1 xs' ih =>
        intro x0 base R hlt h24 hfin
        dsimp only [Defs.SpqrByteVecSliceOwn]
        ipm enter as [[hx0, hrest], [hR, hheap]]
        ipm have ⟨pure u24, pure capE, pure ptrE, pure huP, hu24, heBuf⟩ consuming [hx0] by
          (v2_flatten_byteVec24 m base x0)
        rcases huP with ⟨hu24l, ve, _, hcapW, hptrW, _⟩
        v5_auto_ops
        rw [hcapW]
        v5_opt_dealloc_ite m, ptrE, x0, capE, ve, pa, sa, heBuf, hheap => (
          v5_auto_ops
          have hrem_eq : BitVec.ofNat 64 (x1 :: xs').length =
              BitVec.ofNat 64 (x0 :: x1 :: xs').length - 1#64 := by
            simp only [List.length_cons, BitVec.ofNat_add]
            bv_omega
          have hne1 : (BitVec.ofNat 64 (x0 :: x1 :: xs').length == 1#64) = false := by
            have hne : BitVec.ofNat 64 (x0 :: x1 :: xs').length ≠ 1#64 := by
              intro h; have := congrArg BitVec.toNat h
              simp only [BitVec.toNat_ofNat, List.length_cons] at this hlt ⊢; omega
            exact beq_false_of_ne hne
          v5_br_false hne1
          v5_reclaim [hu24] => hb24
          have hih := ih x1 (base + 24#64)
            (ptsToUninit base 24 ∗ R) (by simp at hlt ⊢; omega) (by simp at h24 ⊢; omega) (by
              ipm enter as [hxsU, [[hbU, hR'], hheap']]
              have hm : (ptsToUninit base 24 ∗ (|==> ptsToUninit (base + 24#64) (24 * (x1 :: xs').length))) ⊢
                  |==> ptsToUninit base (24 * (x0 :: x1 :: xs').length) := by
                rw [show 24 * (x0 :: x1 :: xs').length = 24 + 24 * (x1 :: xs').length by simp; omega]
                exact StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ base (base + 24#64) 24
                  (24 * (x1 :: xs').length) (24 + 24 * (x1 :: xs').length)
                  (AtomSep.bupd_intro _) Entails.rfl rfl rfl (by simp at h24 ⊢; omega)
              ipm have hallU consuming [hbU, hxsU] by hm
              ipm goal apply by hfin; ipm frame!)
          rw [hrem_eq, show (base + 24#64) + 8#64 = base + 32#64 by bv_omega] at hih
          ipm goal apply by hih
          dsimp only [Defs.SpqrByteVecSliceOwn]; ipm frame!)
    ipm goal apply by (h190_ind vs v bufD
      (ptsToUninit (bufD + BitVec.ofNat 64 (24 * (v :: vs).length)) (24 * (capD - (v :: vs).length)) ∗
        m.Block bufD (24 * capD) ∗
        ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        ptsToUninit c.pbPtr 0xe0 ∗ ptsToUninit c.a0 1048 ∗ P0 c.a0 1048 dec32 ∗
        U0 c.a0 1080 1232 ∗ ptsToUninit c.a1 8)
      hlt63 (by rw [hpts] at hleD; omega) (by
        dsimp only [P0, U0]
        ipm enter as [hprefU, [[htailU, [hblk, [h8, [hsretI, [hpb, [hg0, [hd32P, [hg1080, ha1]]]]]]]], hheap]]
        have hm : ((|==> ptsToUninit bufD (24 * (v :: vs).length)) ∗
            ptsToUninit (bufD + BitVec.ofNat 64 (24 * (v :: vs).length)) (24 * (capD - (v :: vs).length))) ⊢
            |==> ptsToUninit bufD (24 * capD) := by
          have hsum : 24 * (v :: vs).length + 24 * (capD - (v :: vs).length) = 24 * capD := by
            rw [hpts] at hleD; omega
          exact StatesFromPbV2Defs.v5_bupd_merge_uninit _ _ bufD
            (bufD + BitVec.ofNat 64 (24 * (v :: vs).length))
            (24 * (v :: vs).length) (24 * (capD - (v :: vs).length)) (24 * capD)
            Entails.rfl (AtomSep.bupd_intro _) rfl hsum (by omega)
        ipm have hallU consuming [hprefU, htailU] by hm
        ipm goal apply by h192; simp only [hcapNe, ↓reduceIte, P0, U0]; ipm frame!))
    dsimp only [P0, U0]; ipm frame!

private theorem arm2_err_184 (v : V1State.Chunked.HeaderSent) (encCap dCap x23 x25 x26 : BitVec 64)
    (enc48 dec32 : List (BitVec 8)) (err : Error) (pa sa : Nat)
    (hok : c.errOk err pa sa) (h48 : enc48.length = 48) (h32 : dec32.length = 32)
    (htag : Arm2ErrTag x23 err) :
    (c.base pa sa ∗ OptEncHeap m.Block v.sendingEk encCap enc48 ∗
      OptDecHeap m.Block v.receivingCt1 dCap dec32 ∗
      ptsToUninit c.a0 984 ∗ W0 c.a0 984 encCap ∗ P0 c.a0 992 enc48 ∗
      U0 c.a0 1040 8 ∗ P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 1232 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 184 [.int .w64 c.sretPtr, .int .w64 x23, .int .w64 x25, .int .w64 dCap, .int .w64 x26] := by
  dsimp only [StatesV5Ctx.base, W0, P0, U0]
  ipm enter as [[pers hctx, [h8, [hsretI, [hpb, hheap]]]],
    [hencH, [hdecH, [hg0, [heCap, [he48, [hg1040, [hd32, [hg1080, ha1]]]]]]]]]
  have h186 : ∀ pa' : Nat, pa ≤ pa' →
      (c.base pa' sa ∗ OptDecHeap m.Block v.receivingCt1 dCap dec32 ∗
        ptsToUninit c.a0 1048 ∗ P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 1232 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 186 [.int .w64 c.sretPtr, .int .w64 x23, .int .w64 x25, .int .w64 dCap, .int .w64 x26] := by
    intro pa' hpa'
    dsimp only [StatesV5Ctx.base, P0, U0]
    ipm enter as [[pers hctx, [h8, [hsretI, [hpb, hheap]]]], [hdecH, [hg0, [hd32, [hg1080, ha1]]]]]
    v5_auto_ops
    cases hdec : v.receivingCt1 with
    | none =>
      dsimp only [OptDecHeap]; ipm have pure hdNone from hyp hdecH; rw [hdNone]; v5_br_t
      v5_reclaim [hg0 hd32 hg1080] => ha0
      ipm goal apply by (arm2_err_194 c x23 x25 x26 err pa' sa ⟨hok.1, by have := hok.2.1; omega, hok.2.2⟩ htag)
      ipm frame!
    | some d =>
      ipm have ⟨pure capD, pure bufD, pure hdP, hnest⟩ consuming [hdecH] by
        (unpack_optDecHeap_some m d dCap dec32)
      rcases hdP with ⟨hc59, _, _, rfl, _, _, _, ht25⟩
      v5_br_false (add_ofNat_bv64_ne_zero (by omega) 1#64 (.inl rfl))
      ipm have hdecH consuming [hnest] by (v2_pack_optDecHeap_some m d capD bufD dec32 hc59 ht25)
      ipm goal apply by (arm2_drop_dec_187 c d (BitVec.ofNat 64 capD) dec32 x23 x25 x26 err pa' sa
        ⟨hok.1, by have := hok.2.1; omega, hok.2.2⟩ h32 htag)
      dsimp only [StatesV5Ctx.base, P0, U0]; ipm frame!
  v5_auto_ops
  cases henc : v.sendingEk with
  | none =>
    dsimp only [OptEncHeap]; ipm have pure heNone from hyp hencH; rw [heNone]; v5_br_t
    v5_reclaim [hg0 heCap he48 hg1040] => hg0_1048
    ipm goal apply by (h186 pa (Nat.le_refl _)); dsimp only [StatesV5Ctx.base, P0, U0]; ipm frame!
  | some epb =>
    dsimp only [OptEncHeap]
    ipm have ⟨pure capE, pure hcapE, hcoreE⟩ from hyp hencH; rcases hcapE with ⟨hc63, rfl⟩
    v5_br_false (add_ofNat_bv64_ne_zero hc63 1#64 (.inl rfl))
    have hre := v2_repack_optPolyEnc_some m (c.a0 + 984#64) epb capE enc48
      (add_ofNat_bound c.hab (by decide)) hc63 h48
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hre
    ipm have heOwn consuming [heCap, he48, hcoreE] by hre
    v5_auto_ops
    ipm goal apply by (wpOps_call_ipm (sym := 9) (cc := 5)
      (spec := dropGlueV5Spec m (c.a0 + 984#64) 0x38 (ProtoPolyEncoderOwn m.Block (c.a0 + 984#64) .full (pbToProtoPolyEncoder epb)) pa sa)
      ⟨c.a0 + 984#64, pbToProtoPolyEncoder epb, pa, sa, rfl⟩)
    ipm goal split left [heOwn, hheap]
    · dsimp only [dropGlueV5Spec, StatesFromPbV2Defs.v5A64, ProofLib.V4.envGetList, ProofLib.V4.envGet,
        List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        ProofLib.V4.Val.as64]
      ipm goal split left []
      · ipm goal pure; exact ⟨by dsimp only [StatesV5Ctx.a0]; bv_omega, add_ofNat_bound c.hab (by decide)⟩
      · ipm frame!
    ipm intro pure _rets, _hPost
    dsimp only [dropGlueV5Spec]
    ipm have [pure _hrets, ⟨pure pa', pure hpa', [heOwn, hheap]⟩] from hyp _hPost; subst _hrets
    dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
    v5_auto_steps; v5_jump_fast
    v5_reclaim [hg0 heOwn hg1040] => hg0_1048
    ipm goal apply by (h186 pa' hpa'); dsimp only [StatesV5Ctx.base, P0, U0]; ipm frame!

private theorem arm2_err_406 (v : V1State.Chunked.HeaderSent) (u : V1State.Unchunked.EkSent)
    (ptrDk dCap x25 : BitVec 64) (capDk : Nat) (dec32 : List (BitVec 8)) (pa sa : Nat)
    (hok : c.errOk .stateDecode pa sa) (vdk : VecProps ptrDk u.dk capDk) (h32 : dec32.length = 32) :
    (c.base pa sa ∗ IteBuf m ptrDk u.dk capDk ∗ OptDecHeap m.Block v.receivingCt1 dCap dec32 ∗
      ptsToUninit c.a0 216 ∗ W0 c.a0 216 ptrDk ∗ U0 c.a0 224 824 ∗
      P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 1232 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 406 [.int .w64 c.sretPtr, .int .w64 x25, .int .w64 dCap, .int .w64 (BitVec.ofNat 64 capDk)] := by
  dsimp only [StatesV5Ctx.base, W0, P0, U0]
  ipm enter as [[pers hctx, [h8, [hsretI, [hpb, hheap]]]],
    [hdkB, [hdecH, [hg0, [h216, [hg224, [hd32, [hg1080, ha1]]]]]]]]
  have h408 : (c.base pa sa ∗ OptDecHeap m.Block v.receivingCt1 dCap dec32 ∗
      ptsToUninit c.a0 1048 ∗ P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 1232 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 408 [.int .w64 c.sretPtr, .int .w64 x25, .int .w64 dCap, .int .w64 (BitVec.ofNat 64 capDk)] := by
    dsimp only [StatesV5Ctx.base, P0, U0]
    ipm enter as [[pers hctx, [h8, [hsretI, [hpb, hheap]]]], [hdecH, [hg0, [hd32, [hg1080, ha1]]]]]
    v5_auto_ops
    cases hdec : v.receivingCt1 with
    | none =>
      dsimp only [OptDecHeap]; ipm have pure hdNone from hyp hdecH; rw [hdNone]; v5_br_f
      v5_step_jmp
      v5_reclaim [hg0 hd32 hg1080] => ha0
      ipm goal apply by (arm2_err_194 c 0#64 x25 (BitVec.ofNat 64 capDk) .stateDecode pa sa hok (.inl ⟨rfl, rfl⟩))
      ipm frame!
    | some d =>
      ipm have ⟨pure capD, pure bufD, pure hdP, hnest⟩ consuming [hdecH] by
        (unpack_optDecHeap_some m d dCap dec32)
      rcases hdP with ⟨hc59, _, _, rfl, _, _, _, ht25⟩
      v5_br_true (add_ofNat_bv64_bne_zero (by omega) 1#64 (.inl rfl))
      ipm have hdecH consuming [hnest] by (v2_pack_optDecHeap_some m d capD bufD dec32 hc59 ht25)
      ipm goal apply by (arm2_drop_dec_187 c d (BitVec.ofNat 64 capD) dec32 0#64 x25 (BitVec.ofNat 64 capDk)
        .stateDecode pa sa hok h32 (.inl ⟨rfl, rfl⟩))
      dsimp only [StatesV5Ctx.base, P0, U0]; ipm frame!
  v5_auto_ops
  v5_opt_dealloc_ite m, ptrDk, u.dk, capDk, vdk, pa, sa, hdkB, hheap => (
    v5_reclaim [hg0 h216 hg224] => hg0_1048
    ipm goal apply by h408; dsimp only [StatesV5Ctx.base, P0, U0]; ipm frame!)

private theorem arm2_b205_err (v : V1State.Chunked.HeaderSent) (u : V1State.Unchunked.EkSent)
    (ptrDk encCap dCap x25 x26 : BitVec 64) (capDk : Nat) (enc48 dec32 : List (BitVec 8))
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode))
    (vdk : VecProps ptrDk u.dk capDk) (h48 : enc48.length = 48) (h32 : dec32.length = 32) :
    (c.base c.physAvail c.slotsAvail ∗ IteBuf m ptrDk u.dk capDk ∗
      OptEncHeap m.Block v.sendingEk encCap enc48 ∗ OptDecHeap m.Block v.receivingCt1 dCap dec32 ∗
      ptsToUninit c.a0 216 ∗ W0 c.a0 216 ptrDk ∗ U0 c.a0 224 16 ∗ W0 c.a0 240 (BitVec.ofNat 64 capDk) ∗
      U0 c.a0 248 736 ∗ W0 c.a0 984 encCap ∗ P0 c.a0 992 enc48 ∗ U0 c.a0 1040 8 ∗
      P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 1232 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 205 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 x25,
        .int .w64 c.pbPtr, .int .w64 (c.allocaBase 0 + 1408#64), .int .w64 dCap, .int .w64 x26] := by
  dsimp only [StatesV5Ctx.base, W0, P0, U0]
  ipm enter as [[pers hctx, [h8, [hsretI, [hpbAll, hheap]]]],
    [hdkB, [hencH, [hdecH, [hg0, [h216, [hg224, [h240, [hg248,
      [heCap, [he48, [hg1040, [hd32, [hg1080, ha1]]]]]]]]]]]]]]
  v5_bupd_with (ipm update hdkD consuming [hdkB] by (iteBuf_to_uninit m ptrDk u.dk capDk vdk))
  v5_auto_ops
  by_cases hc : capDk = 0
  · simp only [hc, ↓reduceIte]
    ipm have pure _hT consuming [hdkD] by (Entails.of_eq (AtomSep.pure_true).symm)
    v5_br_t
    v5_step_jmp
    v5_reclaim [hg0 h216 hg224 h240 hg248] => hg0_984
    ipm goal apply by (arm2_err_184 c v encCap dCap 0#64 x25 x26 enc48 dec32 .stateDecode c.physAvail c.slotsAvail
      ⟨herr, Nat.sub_le _ _, Nat.sub_le _ _⟩ h48 h32 (.inl ⟨rfl, rfl⟩))
    dsimp only [StatesV5Ctx.base, W0, P0, U0]; ipm frame!
  · simp only [hc, ↓reduceIte]
    ipm have [hu, hblk] from hyp hdkD
    v5_br_false (ofNat64_beq_zero_false vdk.hc63 hc)
    v5_split_u hg0, c.a0, [192, 8, 16] => [hg0a, [h192u, hg200]]
    v5_step_jmp
    v5_auto_ops
    v5_call_dealloc m, ptrDk, capDk, c.physAvail, c.slotsAvail, hu, hblk, hheap, vdk.hne
    v5_auto_steps; v5_jump_fast
    v5_auto_ops; v5_br_t
    v5_auto_ops
    ipm update ⟨pure a1bs, pure ha1len, ha1⟩ from hyp ha1
    v5_auto_steps; v5_jump_fast
    v5_reclaim [ha1] => ha1u
    v5_reclaim [hg0a h192u hg200 h216 hg224 h240 hg248] => hg0_984
    ipm goal apply by (arm2_err_184 c v encCap dCap 0#64 _ x26 enc48 dec32 .stateDecode c.physAvail c.slotsAvail
      ⟨herr, Nat.sub_le _ _, Nat.sub_le _ _⟩ h48 h32 (.inl ⟨rfl, rfl⟩))
    dsimp only [StatesV5Ctx.base, W0, P0, U0]; ipm frame!

private theorem arm2_err_401 (v : V1State.Chunked.HeaderSent) (u : V1State.Unchunked.EkSent)
    (a : ProtoAuthenticator) (dstRk dstMk ptrDk dCap x25 : BitVec 64) (capDk : Nat)
    (dec32 : List (BitVec 8)) (pa sa : Nat) (hok : c.errOk .stateDecode pa sa)
    (vdk : VecProps ptrDk u.dk capDk) (h32 : dec32.length = 32) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗ m.Heap pa sa ∗
      Arm2Cloned m u a dstRk dstMk ptrDk capDk ∗ OptDecHeap m.Block v.receivingCt1 dCap dec32 ∗
      W0 c.a0 200 dstMk ∗ U0 c.a0 208 8 ∗ W0 c.a0 216 ptrDk ∗ P0 c.a0 1048 dec32 ∗ W0 c.a0 1280 dstRk ∗
      (|==> (ptsToUninit c.pbPtr 0xe0 ∗ ptsToUninit c.a0 200 ∗ U0 c.a0 224 824 ∗
        U0 c.a0 1080 200 ∗ U0 c.a0 1288 1024 ∗ ptsToUninit c.a1 8))) ⊢
      SWP c 401 [.int .w64 dstMk, .int .w64 (BitVec.ofNat 64 a.rootKey.length),
        .int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 a.macKey.length),
        .int .w64 x25, .int .w64 dCap, .int .w64 (BitVec.ofNat 64 capDk)] := by
  have h403 :
      (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗ m.Heap pa sa ∗
        ClonedVecBuf m dstMk a.macKey ∗ IteBuf m ptrDk u.dk capDk ∗
        OptDecHeap m.Block v.receivingCt1 dCap dec32 ∗
        W0 c.a0 200 dstMk ∗ U0 c.a0 208 8 ∗ W0 c.a0 216 ptrDk ∗ P0 c.a0 1048 dec32 ∗ W0 c.a0 1280 dstRk ∗
        (|==> (ptsToUninit c.pbPtr 0xe0 ∗ ptsToUninit c.a0 200 ∗ U0 c.a0 224 824 ∗
          U0 c.a0 1080 200 ∗ U0 c.a0 1288 1024 ∗ ptsToUninit c.a1 8))) ⊢
      SWP c 403 [.int .w64 dstMk, .int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 a.macKey.length),
        .int .w64 x25, .int .w64 dCap, .int .w64 (BitVec.ofNat 64 capDk)] := by
    dsimp only [W0, P0, U0]
    ipm enter as [pers hctx, [h8, [hsretI, [hheap,
      [hmkC, [hdkB, [hdecH, [h200, [hg208, [h216, [hd32, [h1280, hbupd]]]]]]]]]]]]
    v5_auto_ops
    by_cases hm0 : a.macKey.length = 0
    · ipm have pure _hT consuming [hmkC] by
        ((show ClonedVecBuf m dstMk a.macKey ⊢ emp by
            dsimp only [ClonedVecBuf]; simp only [hm0, ↓reduceIte]
            exact AtomSep.pure_sepConj_elim_left fun _ => Entails.rfl).trans
          (Entails.of_eq (AtomSep.pure_true).symm))
      v5_br_true (ofNat64_beq_zero_true hm0)
      v5_bupd_with (ipm update [hpb, [hg0, [hg224, [hg1080, [hg1288, ha1]]]]] from hyp hbupd)
      v5_reclaim [hg0 h200 hg208] => hg0_216
      v5_reclaim [hg1080 h1280 hg1288] => hg1080_all
      ipm goal apply by (arm2_err_406 c v u ptrDk dCap x25 capDk dec32 pa sa hok vdk h32)
      dsimp only [StatesV5Ctx.base, W0, P0, U0]; ipm frame!
    · ipm have [pure hmkP, [hmkBs, hblk]] consuming [hmkC] by
        (show ClonedVecBuf m dstMk a.macKey ⊢
            ⌜dstMk ≠ 0#64 ∧ dstMk.toNat + a.macKey.length ≤ 2 ^ 64 ∧ a.macKey.length < 2 ^ 63⌝ ∗
              ptsTo dstMk .full a.macKey ∗ m.Block dstMk a.macKey.length by
          dsimp only [ClonedVecBuf]; simp only [hm0, ↓reduceIte]; exact Entails.rfl)
      v5_br_false (ofNat64_beq_zero_false hmkP.2.2 hm0)
      v5_step_jmp; v5_auto_ops
      ipm goal apply by (wpOps_call_ipm (sym := 5) (cc := 4)
        (spec := StatesFromPbV2Defs.deallocV5Spec m dstMk a.macKey.length pa sa)
        ⟨dstMk, a.macKey.length, pa, sa, rfl⟩)
      ipm goal split left [hmkBs, hblk, hheap]
      · dsimp only [StatesFromPbV2Defs.deallocV5Spec, StatesFromPbV2Defs.v5A64, ProofLib.V4.envGetList,
          ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, ProofLib.V4.Val.as64]
        ipm update hu consuming [hmkBs] by (ptsTo_uninit_of_full dstMk a.macKey)
        ipm goal apply by (AtomSep.bupd_intro _)
        ipm goal split left []
        · ipm goal pure; exact ⟨by bv_omega, hmkP.1⟩
        · ipm frame!
      ipm intro pure _rets, _hPost
      dsimp only [StatesFromPbV2Defs.deallocV5Spec]
      ipm have [pure _hrets, hheap] from hyp _hPost; subst _hrets
      dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
      v5_auto_steps; v5_jump_fast
      v5_bupd_with (ipm update [hpb, [hg0, [hg224, [hg1080, [hg1288, ha1]]]]] from hyp hbupd)
      v5_reclaim [hg0 h200 hg208] => hg0_216
      v5_reclaim [hg1080 h1280 hg1288] => hg1080_all
      ipm goal apply by (arm2_err_406 c v u ptrDk dCap x25 capDk dec32 pa sa hok vdk h32)
      dsimp only [StatesV5Ctx.base, W0, P0, U0]; ipm frame!
  dsimp only [Arm2Cloned, W0, P0, U0]
  ipm enter as [pers hctx, [h8, [hsretI, [hheap,
    [[hrkC, [hmkC, hdkB]], [hdecH, [h200, [hg208, [h216, [hd32, [h1280, hbupd]]]]]]]]]]]
  v5_auto_ops
  v5_opt_dealloc_cloned m, dstRk, a.rootKey, pa, sa, hrkC, hheap => (
    ipm goal apply by h403; dsimp only [W0, P0, U0]; ipm frame!)

private theorem arm2_err_396 (v : V1State.Chunked.HeaderSent) (u : V1State.Unchunked.EkSent)
    (a : ProtoAuthenticator) (dstRk dstMk ptrDk dCap x25 : BitVec 64) (capDk : Nat)
    (dec32 : List (BitVec 8)) (pa sa : Nat) (hok : c.errOk .stateDecode pa sa)
    (vdk : VecProps ptrDk u.dk capDk) (h32 : dec32.length = 32) :
    (c.base pa sa ∗ Arm2Cloned m u a dstRk dstMk ptrDk capDk ∗ OptDecHeap m.Block v.receivingCt1 dCap dec32 ∗
      ptsToUninit c.a0 192 ∗ W0 c.a0 192 (BitVec.ofNat 64 a.rootKey.length) ∗ W0 c.a0 200 dstMk ∗
      U0 c.a0 208 8 ∗ W0 c.a0 216 ptrDk ∗ U0 c.a0 224 824 ∗ P0 c.a0 1048 dec32 ∗
      U0 c.a0 1080 200 ∗ W0 c.a0 1280 dstRk ∗ U0 c.a0 1288 1024 ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      SWP c 396 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 x25,
        .int .w64 dCap, .int .w64 (BitVec.ofNat 64 capDk)] := by
  have h398 : (c.base pa sa ∗ ClonedVecBuf m dstMk a.macKey ∗ IteBuf m ptrDk u.dk capDk ∗
      OptDecHeap m.Block v.receivingCt1 dCap dec32 ∗
      ptsToUninit c.a0 200 ∗ W0 c.a0 200 dstMk ∗ U0 c.a0 208 8 ∗ W0 c.a0 216 ptrDk ∗
      U0 c.a0 224 824 ∗ P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 1232 ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      SWP c 398 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 x25,
        .int .w64 dCap, .int .w64 (BitVec.ofNat 64 capDk)] := by
    dsimp only [StatesV5Ctx.base, W0, P0, U0]
    ipm enter as [[pers hctx, [h8, [hsretI, [hpb, hheap]]]],
      [hmkC, [hdkB, [hdecH, [hg0, [h200, [hg208, [h216, [hg224, [hd32, [hg1080, ha1]]]]]]]]]]]
    v5_auto_ops
    v5_bupd_with (ipm update [pure hmkP, hmkD] consuming [hmkC] by (reclaim_clonedVecBuf m dstMk a.macKey))
    by_cases hm0 : a.macKey.length = 0
    · ipm have pure _hT consuming [hmkD] by
        ((ite_emp_eq_zero hm0).trans (Entails.of_eq (AtomSep.pure_true).symm))
      v5_br_true (ofNat64_beq_zero_true hm0)
      v5_reclaim [ha1] => ha1u
      v5_reclaim [hg0 h200 hg208] => hg0_216
      ipm goal apply by (arm2_err_406 c v u ptrDk dCap x25 capDk dec32 pa sa hok vdk h32)
      dsimp only [StatesV5Ctx.base, W0, P0, U0]; ipm frame!
    · ipm have [hu, hblk] consuming [hmkD] by (ite_emp_ne_zero hm0)
      v5_br_false (ofNat64_beq_zero_false hmkP.2.2 hm0)
      v5_step_jmp; v5_auto_ops
      v5_call_dealloc m, dstMk, a.macKey.length, pa, sa, hu, hblk, hheap, hmkP.1
      v5_auto_steps; v5_jump_fast
      v5_reclaim [ha1] => ha1u
      v5_reclaim [hg0 h200 hg208] => hg0_216
      ipm goal apply by (arm2_err_406 c v u ptrDk dCap x25 capDk dec32 pa sa hok vdk h32)
      dsimp only [StatesV5Ctx.base, W0, P0, U0]; ipm frame!
  dsimp only [Arm2Cloned, StatesV5Ctx.base, W0, P0, U0]
  ipm enter as [[pers hctx, [h8, [hsretI, [hpb, hheap]]]],
    [[hrkC, [hmkC, hdkB]], [hdecH, [hg0, [h192, [h200, [hg208, [h216, [hg224, [hd32, [hg1080, [h1280, [hg1288, ha1]]]]]]]]]]]]]
  v5_auto_ops
  v5_opt_dealloc_cloned m, dstRk, a.rootKey, pa, sa, hrkC, hheap => (
    v5_reclaim [hg0 h192] => hg0_200
    v5_reclaim [hg1080 h1280 hg1288] => hg1080_all
    ipm goal apply by h398; dsimp only [StatesV5Ctx.base, W0, P0, U0]; ipm frame!)

private theorem arm2_ok_412 (dstRk dstMk ptrDk : BitVec 64) (capDk cap0 : Nat)
    (a : ProtoAuthenticator) (u : V1State.Unchunked.EkSent)
    (enc : PolyEncoder) (core388 pad4 : List (BitVec 8))
    (dec : PolyDecoder) (mid376 : List (BitVec 8))
    (wDone : BitVec 64) (enc392 dec400 : List (BitVec 8)) (pa sa : Nat)
    (hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
      .ok (.headerSent ⟨{ epoch := u.epoch, auth := Authenticator.fromPb a, dk := u.dk }, enc, dec⟩))
    (vdk : VecProps ptrDk u.dk capDk)
    (hcore : core388.length = 388) (hpad4 : pad4.length = 4) (hmid : mid376.length = 376)
    (hwDone : wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8)
    (henc392_def : core388 ++ pad4 = enc392)
    (hdec400_def : leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++
      leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone = dec400)
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (c.base pa sa ∗ PolyEncCoreHeap m.Block enc core388 ∗ Arm2Cloned m u a dstRk dstMk ptrDk capDk ∗
      PolyDecCoreHeap m.Block dec cap0 mid376 ∗
      ptsToUninit c.a0 96 ∗ W0 c.a0 96 (polyEncTag64 enc) ∗ U0 c.a0 104 48 ∗
      Arm2Saved c.a0 u a dstMk ptrDk ∗ U0 c.a0 224 1056 ∗ W0 c.a0 1280 dstRk ∗
      U0 c.a0 1288 120 ∗ P0 c.a0 1408 enc392 ∗ U0 c.a0 1800 96 ∗
      P0 c.a0 1896 dec400 ∗ U0 c.a0 2296 16 ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      SWP c 412 [.int .w64 (BitVec.ofNat 64 cap0),
        .int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 (c.a0 + 856#64),
        .int .w64 (c.a0 + 1800#64),
        .int .w64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice enc392 0 1).headD 0#8))),
        .int .w64 (c.a0 + 1400#64), .int .w64 (c.a0 + 1896#64),
        .int .w64 u.epoch, .int .w64 (BitVec.ofNat 64 capDk)] := by
  dsimp only [StatesV5Ctx.base, Arm2Saved, W0, P0, U0]
  ipm enter as [[pers hctx, [h8, [hsretI, [hpb, hheap]]]],
    [hcoreE, [hcloned, [hcoreD, [hg0, [h96, [hg104,
      [[h152, [hg160, [h192, [h200, [hg208, h216]]]]],
      [hg224, [h1280, [hg1288, [henc392, [hg1800, [hdec400, [hg2296, ha1]]]]]]]]]]]]]]]
  dsimp only [sretInitOwn]; rw [hres]; dsimp only
  have henc392_len : enc392.length = 392 := by rw [← henc392_def]; simp [hcore, hpad4]
  have hdec400_len : dec400.length = 400 := by rw [← hdec400_def]; simp [hmid]
  v5_split_u hg0, c.a0, [8, 16, 72] => [hg0a, [h8u, hg24]]
  v5_split_uo hg104, c.a0, 104, [36, 4, 8] => [hg104a, [h140u, hg144]]
  v5_split_uo hg160, c.a0, 160, [8, 12, 4, 8] => [h160u, [hg168, [h180u, h184u]]]
  v5_split_uo hg224, c.a0, 224, [8, 8, 8, 328, 8, 24, 8, 224, 440] =>
    [hg224a, [h232u, [hg240, [hs100u, [hg576, [h584u, [h608u, [hg616, hg840]]]]]]]]
  v5_split_uo hg840, c.a0, 840, [8, 8, 24, 8, 16, 376] =>
    [h840u, [hg848, [h856u, [h880u, [h888u, hg904a]]]]]
  have hsp72 : ptsTo (c.a0 + 1896#64) .full dec400 =
      (ptsTo (c.a0 + 1896#64) .full (dec400.take 72) ∗
       ptsTo (c.a0 + 1968#64) .full (readSlice dec400 72 328)) := by
    have hcat : dec400.take 72 ++ readSlice dec400 72 328 = dec400 := by
      unfold readSlice
      rw [show (dec400.drop 72).take 328 = dec400.drop 72 from List.take_of_length_le (by simp [hdec400_len]),
        List.take_append_drop]
    conv_lhs => rw [← hcat, ptsTo_append (by simp [hdec400_len, readSlice_length (by omega : 72 + 328 ≤ dec400.length)])]
    rw [List.length_take, hdec400_len, Nat.min_eq_left (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  ipm have [hdec72, hdec_hi] consuming [hdec400] by (Entails.of_eq hsp72)
  generalize hdec72_def : dec400.take 72 = dec72
  have hdec72_len : dec72.length = 72 := by rw [← hdec72_def]; simp [hdec400_len]
  set_option maxRecDepth 4096 in v5_enter
  v5_step_one
  ipm update ⟨pure u250lo, pure hu250lo, h584⟩ from hyp h584u
  ipm update ⟨pure u250m, pure hu250m, h608⟩ from hyp h608u
  ipm update ⟨pure u360lo, pure hu360lo, h856⟩ from hyp h856u
  ipm update ⟨pure u360m, pure hu360m, h880⟩ from hyp h880u
  ipm update ⟨pure u360hi, pure hu360hi, h888⟩ from hyp h888u
  v5_auto_steps
  ipm have hs100u consuming [hs100u] by
    (Entails.of_eq (congrArg (fun a => ptsToUninit a 328)
      (show c.a0 + 248#64 = c.allocaBase 0 + 256#64 by dsimp only [StatesV5Ctx.a0]; bv_omega)))
  v5_call_memcpy (readSlice dec400 72 328), hs100u, hdec_hi,
    (by simp [readSlice_length (by omega : 72 + 328 ≤ dec400.length)]),
    (by have := c.ha0Full.1; bv_omega),
    (by have := c.hab; bv_omega)
  ipm have hs100u consuming [hs100u] by
    (Entails.of_eq (congrArg (fun a => ptsTo a .full (readSlice dec400 72 328))
      (show c.allocaBase 0 + 256#64 = c.a0 + 248#64 by dsimp only [StatesV5Ctx.a0]; bv_omega)))
  v5_split_uo hg616, c.a0, 616, [112, 112] => [hg616a, hg728a]
  v5_split_uo hg616a, c.a0, 616, [16, 16, 16, 16, 16, 16, 16] =>
    [h616u, [h632u, [h648u, [h664u, [h680u, [h696u, h712u]]]]]]
  v5_split_uo hg728a, c.a0, 728, [16, 16, 16, 16, 16, 16, 16] =>
    [h728u, [h744u, [h760u, [h776u, [h792u, [h808u, h824u]]]]]]
  v5_auto_steps; v5_jump_fast
  set_option maxRecDepth 4096 in v5_step_jmp
  have htk : ∀ o n, o + n ≤ 72 → readSlice dec72 o n = readSlice dec400 o n := fun o n ho => by
    rw [← hdec72_def]; unfold readSlice; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hsp40 : ptsTo (c.a0 + 1896#64) .full dec72 =
      (ptsTo (c.a0 + 1896#64) .full (dec400.take 40) ∗
       ptsTo (c.a0 + 1936#64) .full (dec72.drop 40)) := by
    rw [← hdec72_def]
    have hcat : dec400.take 40 ++ (dec400.take 72).drop 40 = dec400.take 72 := by
      have h1 : (dec400.take 72).take 40 = dec400.take 40 := by rw [List.take_take]; rfl
      rw [← h1, List.take_append_drop]
    conv_lhs => rw [← hcat, ptsTo_append (by simp [hdec400_len])]
    rw [List.length_take, hdec400_len, Nat.min_eq_left (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  ipm have [hs770, hdec_mid] consuming [hdec72] by (Entails.of_eq hsp40)
  generalize hdec_mid_def : dec72.drop 40 = dec_mid
  have hdec_mid_len : dec_mid.length = 32 := by rw [← hdec_mid_def]; simp [hdec72_len]
  have hdec_hi_len : (readSlice dec400 72 328).length = 328 := readSlice_length (by omega)
  v5_reclaim [hg0a h8u hg24 h96 hg104a] => hg0_140
  v5_reclaim [hg144 h152] => hg144_16
  v5_reclaim [h192 h200] => hg192_16
  v5_reclaim [h216 hg224a] => hg216_16
  v5_reclaim [hg904a h1280 hg1288 henc392 hg1800] => hg904_992
  v5_reclaim [hdec_mid hdec_hi hg2296] => hg1936_376
  have h584p := v2_copy23_take23 u250lo dec400 49 hu250lo (by omega)
  have h856p := v2_copy23_take23 u360lo enc392 129 hu360lo (by omega)
  have h888p := v2_copy15_rev u360hi enc392 105 hu360hi (by omega)
  set b584 := writeSlice (writeSlice u250lo 0 (leBytes128 (word128OfBytesLE (readSlice dec400 49 16) 0)))
    15 (leBytes64 (word64OfBytesLE (readSlice dec400 64 8) 0))
  set b856 := writeSlice (writeSlice u360lo 0 (leBytes128 (word128OfBytesLE (readSlice enc392 129 16) 0)))
    15 (leBytes64 (word64OfBytesLE (readSlice enc392 144 8) 0))
  set b888 := writeSlice (writeSlice u360hi 7 (leBytes64 (word64OfBytesLE (readSlice enc392 112 8) 0)))
    0 (leBytes64 (word64OfBytesLE (readSlice enc392 105 8) 0))
  set s250 := b584 ++ u250m ++ readSlice enc392 152 232
  set s360 := b856 ++ u360m ++ b888
  have hs250_l : s250.length = 264 := by
    simp [s250, h584p.1, hu250m, readSlice_length (by omega : 152 + 232 ≤ enc392.length)]
  have hs360_l : s360.length = 48 := by simp [s360, h856p.1, hu360m, h888p.1]
  have h584_eq : ptsTo (c.a0 + 584#64) .full
      (writeSlice (writeSlice u250lo 0 (leBytes128 (word128OfBytesLE (readSlice dec72 49 16) 0)))
        15 (leBytes64 (word64OfBytesLE (readSlice dec72 64 8) 0))) =
      ptsTo (c.a0 + 584#64) .full b584 := by
    rw [htk 49 16 (by decide), htk 64 8 (by decide)]
  ipm have h584b consuming [h584] by (Entails.of_eq h584_eq)
  have hm250 := v2_merge_s250_24_8_L c.a0 b584 u250m enc392 152 h584p.1 hu250m (by omega)
  simp only [sepConj_assoc, Nat.reduceAdd] at hm250
  ipm have hs250P consuming [h584b, h608, h616u, h632u, h648u, h664u, h680u, h696u,
      h712u, h728u, h744u, h760u, h776u, h792u, h808u, h824u, h840u] by hm250
  have hm360 := v2_stage_merge_s360 c.a0 b856 u360m b888 h856p.1 hu360m h888p.1
  ipm have hs360P consuming [h856, h880, h888] by hm360
  have hrm : ∀ o n, o + n ≤ 376 → readSlice dec400 (8 + o) n = readSlice mid376 o n := fun o n ho => by
    rw [← hdec400_def]; exact v2_dec400_readSlice_mid cap0 dec.ptsNeeded mid376 wDone hmid o n ho
  have hs100_eq : readSlice dec400 72 328 =
      mid376.drop 64 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone := by
    rw [← hdec400_def]; exact v2_dec400_s100_eq cap0 dec.ptsNeeded mid376 wDone hmid
  ipm have h140u consuming [h140u] by
    (Entails.of_eq (congrArg (fun bs => ptsTo (c.a0 + 140#64) .full (leBytes32 (BitVec.zeroExtend 32 (bs.headD 0#8))))
      (htk 48 1 (by decide))))
  ipm have h160u consuming [h160u] by
    (Entails.of_eq (congrArg (fun bs => ptsTo (c.a0 + 160#64) .full (leBytes64 (word64OfBytesLE bs 0)))
      (htk 40 8 (by decide))))
  ipm have hg208 consuming [hg208] by
    (Entails.of_eq (congrArg (fun bs => ptsTo (c.a0 + 208#64) .full (leBytes64 (word64OfBytesLE bs 0)))
      (htk 8 8 (by decide))))
  ipm have h180u consuming [h180u] by
    (Entails.of_eq (congrArg (fun w => ptsTo (c.a0 + 180#64) .full (leBytes32 w))
      (show BitVec.truncate 32 (BitVec.zeroExtend 64 ((readSlice enc392 128 1).headD 0#8)) =
        BitVec.zeroExtend 32 ((readSlice enc392 128 1).headD 0#8) by bv_omega)))
  have hok429 := wp_ok_429 c
    ((BitVec.zeroExtend 64 (word32OfBytesLE (readSlice enc392 1 4) 0) <<< 8 |||
      BitVec.zeroExtend 64
        (BitVec.zeroExtend 32 (word16OfBytesLE (readSlice enc392 5 2) 0) |||
          BitVec.zeroExtend 32 ((readSlice enc392 7 1).headD 0#8) <<< 16) <<< 40) |||
      BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice enc392 0 1).headD 0#8)))
    (BitVec.zeroExtend 64 (word32OfBytesLE (readSlice enc392 81 4) 0) |||
      BitVec.zeroExtend 64
        (BitVec.zeroExtend 32 (word16OfBytesLE (readSlice enc392 85 2) 0) |||
          BitVec.zeroExtend 32 ((readSlice enc392 87 1).headD 0#8) <<< 16) <<< 32)
    (word64OfBytesLE (readSlice enc392 56 8) 0)
    (word64OfBytesLE (readSlice enc392 64 8) 0)
    (BitVec.ofNat 64 (List.length u.dk))
    u.epoch
    4#64
    (polyEncTag64 enc)
    (word128OfBytesLE (readSlice enc392 88 16) 0)
    (word64OfBytesLE (readSlice enc392 8 8) 0)
    (word64OfBytesLE (readSlice enc392 16 8) 0)
    (word64OfBytesLE (readSlice enc392 24 8) 0)
    (word64OfBytesLE (readSlice enc392 32 8) 0)
    (word64OfBytesLE (readSlice enc392 40 8) 0)
    (word64OfBytesLE (readSlice enc392 48 8) 0)
    (word64OfBytesLE (readSlice enc392 120 8) 0)
    (word64OfBytesLE (readSlice enc392 384 8) 0)
    (BitVec.ofNat 64 (List.length a.rootKey))
    (BitVec.ofNat 64 (List.length a.rootKey))
    dstMk (BitVec.ofNat 64 cap0)
    (word64OfBytesLE (readSlice enc392 72 8) 0)
    (BitVec.zeroExtend 64 ((readSlice enc392 80 1).headD 0#8))
    (BitVec.zeroExtend 64 ((readSlice enc392 104 1).headD 0#8))
    (BitVec.ofNat 64 capDk)
    ptrDk
    (word64OfBytesLE (readSlice dec72 16 8) 0)
    (word128OfBytesLE (readSlice dec72 24 16) 0)
    (leBytes32 (BitVec.zeroExtend 32 ((readSlice dec400 48 1).headD 0#8)))
    (word64OfBytesLE (readSlice dec400 40 8) 0)
    (leBytes32 (BitVec.zeroExtend 32 ((readSlice enc392 128 1).headD 0#8)))
    (BitVec.ofNat 64 a.macKey.length) (word64OfBytesLE (readSlice dec400 8 8) 0) dstRk
    (readSlice dec400 72 328) s250 s360 (dec400.take 40) (BitVec.ofNat 64 a.macKey.length)
    (PolyEncCoreHeap m.Block enc core388 ∗ Arm2Cloned m u a dstRk dstMk ptrDk capDk ∗
      PolyDecCoreHeap m.Block dec cap0 mid376)
    pa sa
    (leBytes32_length _) (leBytes32_length _) (readSlice_length (by omega))
    hs250_l hs360_l (by simp [hdec400_len]) hpa hsa ?_
  · rw [show c.a0 + 584#64 = c.allocaBase 0 + 592#64 by dsimp only [StatesV5Ctx.a0]; bv_omega] at hok429
    ipm goal apply by hok429
    dsimp only [V2OkStageGaps, V2OkStageOwn, U0]
    ipm frame!
  · rw [hres, ← sepConj_assoc]
    refine Entails.trans (AtomSep.sepConj_mono_left _
      (v2_sret_pack_enc008 m.Block c.sretPtr _ _ _ _ _ _ _ _ _ _ _ _ enc core388 pad4
        c.hsret hs250_l hs360_l hcore hpad4
        (by dsimp only [mkOk429Regs]; cases h : enc.s <;> simp [polyEncTag64, polyEncTag32, h]) ?_)) ?_
    · rw [henc392_def]
      have hs250_d : s250.drop 32 = readSlice enc392 152 232 := by
        dsimp only [s250]
        rw [List.drop_append, List.drop_of_length_le (by simp [h584p.1, hu250m]),
          show (b584 ++ u250m).length = 32 by simp [h584p.1, hu250m], Nat.sub_self,
          List.drop_zero, List.nil_append]
      have hr23 : s360.take 23 = readSlice enc392 129 23 := by
        dsimp only [s360]; rw [List.append_assoc, List.take_append_of_le_length (by omega), h856p.2]
      have hr15 : readSlice s360 32 15 = readSlice enc392 105 15 := by
        dsimp only [s360]; unfold readSlice
        rw [List.drop_append, List.drop_of_length_le (by simp [h856p.1, hu360m]),
          show (b856 ++ u360m).length = 32 by simp [h856p.1, hu360m], Nat.sub_self,
          List.drop_zero, List.nil_append, h888p.2]; rfl
      exact v2_sretBytes010_190_of_enc392 _ enc392 s250 s360 henc392_len hs250_d hr23 hr15
        (by
          dsimp only [mkOk429Regs]
          exact v2_x9_shl8_of_readSlice enc392 (by omega))
        rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by dsimp only [mkOk429Regs]; bv_omega)
        (by
          dsimp only [mkOk429Regs]
          exact v2_x28_take7_of_readSlice enc392 80 (by omega))
        rfl
        (by dsimp only [mkOk429Regs]; bv_omega)
        rfl rfl
    · have hs250_t23 : s250.take 23 = readSlice mid376 41 23 := by
        dsimp only [s250]
        rw [List.append_assoc, List.take_append_of_le_length (by omega), h584p.2, hrm 41 23 (by decide)]
      have hrk := pack_cloned_byteVec m (c.sretPtr + 0x198#64) dstRk a.rootKey (add_ofNat_bound c.hsret (by decide))
      have hmk := pack_cloned_byteVec m (c.sretPtr + 0x1b0#64) dstMk a.macKey (add_ofNat_bound c.hsret (by decide))
      have hdk := pack_byteVec_hdr m (c.sretPtr + 0x1c8#64) u.dk capDk ptrDk
        (add_ofNat_bound c.hsret (by decide)) vdk.hle vdk.hc63 vdk.hne vdk.hbnd
      have hdec := pack_polyDecoder_from_sret_v2 m c.sretPtr 0x1e8 dec cap0 mid376
        (readSlice dec400 72 328) s250 (leBytes32 (BitVec.zeroExtend 32 ((readSlice dec400 48 1).headD 0#8)))
        (word64OfBytesLE (readSlice dec400 8 8) 0) (word64OfBytesLE (readSlice dec400 16 8) 0)
        (word64OfBytesLE (readSlice dec400 40 8) 0) wDone (word128OfBytesLE (readSlice dec400 24 16) 0)
        (add_ofNat_bound c.hsret (by decide)) hmid hwDone hs100_eq hs250_t23
        (by rw [hrm 0 8 (by decide), leBytes64_word64_readSlice8 mid376 0 (by omega)])
        (by rw [hrm 8 8 (by decide), leBytes64_word64_readSlice8 mid376 8 (by omega)])
        (by rw [hrm 16 16 (by decide), leBytes128_word128_readSlice16 mid376 16 (by omega)])
        (by rw [hrm 32 8 (by decide), leBytes64_word64_readSlice8 mid376 32 (by omega)])
        (by rw [hrm 40 1 (by decide)]; exact v2_leBytes32_getD0_readSlice1 mid376 40 (by omega))
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrk hmk hdk hdec
      dsimp only [Arm2Cloned, IteBuf, StatesResultOwn, StatesOwn,
        ChunkedHeaderSentOwn, UnchunkedEkSentOwn, AuthenticatorOwn, Authenticator.fromPb, mkOk429Regs]
      rw [htk 16 8 (by decide), htk 24 16 (by decide)]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      ipm enter as [[h00, [hencOwn, [h198, [h1a0, [h1a8, [h1b0, [h1b8, [h1c0, [h1c8, [h1d0, [h1d8, [h1e0,
        [h1e8, [h1f0, [h1f8, [h200, [h210, [h218, [h230, h378]]]]]]]]]]]]]]]]]]], [[hrkC, [hmkC, hdkB]], hcoreD]]
      ipm have hdecOwn consuming [h1e8, h1f0, h1f8, h200, h210, h218, h230, hcoreD] by hdec
      ipm have hrkOwn consuming [h198, h1a0, h1a8, hrkC] by hrk
      ipm have hmkOwn consuming [h1b0, h1b8, h1c0, hmkC] by hmk
      ipm have hdkOwn consuming [h1c8, h1d0, h1d8, hdkB] by hdk
      ipm goal exists (dec400.take 40)
      ipm goal split left []; · ipm goal pure; exact ⟨c.hsret, by simp [hdec400_len]⟩
      ipm goal split left [h00]; · ipm goal exact h00
      ipm goal split left [hencOwn, hdecOwn, hrkOwn, hmkOwn, hdkOwn, h1e0]
      · ipm goal split left []; · ipm goal pure; exact add_ofNat_bound c.hsret (by decide)
        ipm goal split left [hencOwn]; · ipm goal exact hencOwn
        ipm goal split left [hrkOwn, hmkOwn, hdkOwn, h1e0]
        · ipm goal split left []; · ipm goal pure; exact add_ofNat_bound c.hsret (by decide)
          ipm goal split left [hrkOwn, hmkOwn]
          · ipm goal split left []; · ipm goal pure; exact add_ofNat_bound c.hsret (by decide)
            ipm frame!
          · ipm frame!
        · ipm goal exact hdecOwn
      · ipm goal exact h378

private theorem arm2_b410_enc (v : V1State.Chunked.HeaderSent) (u : V1State.Unchunked.EkSent)
    (a : ProtoAuthenticator) (dstRk dstMk ptrDk dCap : BitVec 64) (capDk : Nat)
    (epb : PolynomialEncoder) (enc : PolyEncoder) (core388 pad4 enc392 dec32 : List (BitVec 8))
    (pa1 sa1 : Nat)
    (hpb : c.pb.innerState = some (.headerSent v)) (huc : v.uc = some u)
    (hdk2400 : u.dk.length = 2400) (hau : u.auth = some a)
    (henc_c : v.sendingEk = some epb) (hencRes : PolyEncoder.fromPb (pbToProtoPolyEncoder epb) = .ok (.ok enc))
    (hdecOk : match v.receivingCt1 with | none => True | some d => d.ptsNeeded = 0x1e0#32)
    (vdk : VecProps ptrDk u.dk capDk)
    (hcoreL : core388.length = 388) (hpadL : pad4.length = 4) (henc392_def : core388 ++ pad4 = enc392)
    (h32 : dec32.length = 32)
    (hpa_ge : optDecPhys c.deps v.receivingCt1 ≤ pa1) (hsa_ge : optDecSlots c.deps v.receivingCt1 ≤ sa1)
    (hpa_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa1 - optDecPhys c.deps v.receivingCt1)
    (hsa_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa1 - optDecSlots c.deps v.receivingCt1) :
    (c.base pa1 sa1 ∗ PolyEncCoreHeap m.Block enc core388 ∗ Arm2Cloned m u a dstRk dstMk ptrDk capDk ∗
      OptDecHeap m.Block v.receivingCt1 dCap dec32 ∗
      ptsToUninit c.a0 152 ∗ Arm2Saved c.a0 u a dstMk ptrDk ∗ U0 c.a0 224 824 ∗
      P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 192 ∗ W0 c.a0 1272 (BitVec.ofNat 64 a.rootKey.length) ∗
      W0 c.a0 1280 dstRk ∗ W0 c.a0 1288 (BitVec.ofNat 64 a.rootKey.length) ∗
      W0 c.a0 1296 (BitVec.ofNat 64 a.macKey.length) ∗ W0 c.a0 1304 dstMk ∗
      W0 c.a0 1312 (BitVec.ofNat 64 a.macKey.length) ∗ W0 c.a0 1320 (BitVec.ofNat 64 capDk) ∗
      W0 c.a0 1328 ptrDk ∗ W0 c.a0 1336 (BitVec.ofNat 64 u.dk.length) ∗ W0 c.a0 1344 u.epoch ∗
      U0 c.a0 1352 552 ∗ P0 c.a0 1904 enc392 ∗ U0 c.a0 2296 16 ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      SWP c 410 [.int .w64 (polyEncTag64 enc), .int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (c.a0 + 1800#64), .int .w64 (c.a0 + 1400#64), .int .w64 dCap,
        .int .w64 (c.a0 + 1272#64), .int .w64 (c.a0 + 1896#64), .int .w64 u.epoch,
        .int .w64 (BitVec.ofNat 64 capDk)] := by
  dsimp only [StatesV5Ctx.base, Arm2Cloned, Arm2Saved, W0, P0, U0]
  ipm enter as [[pers hctx, [h8, [hsretI, [hpbAll, hheap]]]],
    [hcoreE', [[hrkC, [hmkC, hdkB]], [hdecH,
      [hg0, [[h152, [hg160, [h192, [h200, [hg208, h216]]]]],
      [hg224_824, [hd32, [hg1080a, [h1272u, [h1280, [h1288u, [h1296u, [h1304u, [h1312u,
        [h1320u, [h1328u, [h1336u, [h1344u, [hg1352_552, [hencSrc, [hg2296, ha1]]]]]]]]]]]]]]]]]]]]]]
  have henc392_len : enc392.length = 392 := by rw [← henc392_def]; simp [hcoreL, hpadL]
  v5_split_u hg0, c.a0, [96, 8, 48] => [hg0a, [h96u, hg104]]
  v5_split_uo hg224_824, c.a0, 224, [24, 24, 776] => [hg224a, [h248u, hg272]]
  v5_split_uo hg1352_552, c.a0, 1352, [48, 8, 24, 368, 104] =>
    [hg1352b, [h1400u, [h1408u, [h1432u, hg1800a]]]]
  have hspE := v2_split_enc392_24_368 (c.a0 + 1904#64) enc392 henc392_len
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hspE
  ipm have [henc24, henc368] consuming [hencSrc] by (Entails.of_eq hspE)
  generalize henc24_def : enc392.take 24 = enc24
  have henc24_len : enc24.length = 24 := by rw [← henc24_def]; simp [henc392_len]
  set_option maxRecDepth 4096 in v5_enter
  v5_step_one
  ipm update ⟨pure u24s, pure hu24s, h248⟩ from hyp h248u
  ipm update ⟨pure u24d, pure hu24d, h1408⟩ from hyp h1408u
  have hov := copy23_q16_u8_ov15 u24s enc24 hu24s (by omega)
  v5_auto_steps
  ipm have h1432u consuming [h1432u] by
    (Entails.of_eq (congrArg (fun a => ptsToUninit a 368)
      (show c.a0 + 1432#64 = c.allocaBase 0 + 1440#64 by dsimp only [StatesV5Ctx.a0]; bv_omega)))
  have h368l : (readSlice enc392 24 368).length = 368 := readSlice_length (by omega)
  v5_call_memcpy (readSlice enc392 24 368), h1432u, henc368,
    (by simp [h368l]), (by have := c.ha0Full.1; bv_omega), (by have := c.hab; bv_omega)
  ipm have h1432u consuming [h1432u] by
    (Entails.of_eq (congrArg (fun a => ptsTo a .full (readSlice enc392 24 368))
      (show c.allocaBase 0 + 1440#64 = c.a0 + 1432#64 by dsimp only [StatesV5Ctx.a0]; bv_omega)))
  v5_auto_steps
  ipm have h1408 consuming [h1408] by
    (Entails.of_eq (congrArg (ptsTo (c.a0 + 1408#64) .full)
      (show writeSlice (writeSlice (writeSlice u24d 0 [(readSlice enc24 0 1).headD 0#8]) 1
          (leBytes128 (word128OfBytesLE (readSlice (writeSlice (writeSlice u24s 0
            (leBytes128 (word128OfBytesLE (readSlice enc24 1 16) 0))) 15
            (leBytes64 (word64OfBytesLE (readSlice enc24 16 8) 0))) 0 16) 0))) 16
          (leBytes64 (word64OfBytesLE (readSlice (writeSlice (writeSlice u24s 0
            (leBytes128 (word128OfBytesLE (readSlice enc24 1 16) 0))) 15
            (leBytes64 (word64OfBytesLE (readSlice enc24 16 8) 0))) 15 8) 0)) =
        writeSlice (writeSlice (writeSlice u24d 0 [(readSlice (enc392.take 24) 0 1).headD 0#8]) 1
          (leBytes128 (word128OfBytesLE (readSlice (enc392.take 24) 1 16) 0))) 16
          (leBytes64 (word64OfBytesLE (readSlice (enc392.take 24) 16 8) 0)) by
        rw [hov.2.1, hov.2.2, ← henc24_def])))
  have hm1408 := v2_merge_enc392_b24_368 (c.a0 + 1408#64) u24d enc392 hu24d henc392_len
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm1408
  ipm have henc1408 consuming [h1408, h1432u] by hm1408
  cases hdec_c : v.receivingCt1 with
  | none =>
    dsimp only [OptDecHeap]
    ipm have pure hdNone consuming [hdecH] by Entails.rfl
    subst hdNone
    v5_br_t
    set_option maxRecDepth 4096 in v5_auto_ops
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
        hdec_c, huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.from_pb,
        hdk2400, DECAPSULATION_KEY_SIZE, hau, encoderFromPbStateDecode, henc_c, spqrPolyApi,
        hencRes, decoderFromPbStateDecode, StatesResult.ofPanic, Except.mapError,
        Bind.bind, Except.bind, Functor.map, Except.map]
    simp only [hdec_c, optDecPhys, optDecSlots, Nat.sub_zero] at hpa_sub hsa_sub
    have hspE' := v2_polyEnc_merge_392 (c.a0 + 1408#64) core388 pad4 hcoreL hpadL
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hspE'
    ipm have [hcP, hp4] consuming [henc1408] by
      (Entails.of_eq ((congrArg (ptsTo (c.a0 + 1408#64) .full) henc392_def.symm).trans hspE'.symm))
    ipm have ⟨pure h16, [hpoly, hidx]⟩ consuming [hcP, hcoreE'] by
      (extract_polySlice_from_core388 m.Block (c.a0 + 1408#64) enc core388
        (add_ofNat_bound c.hab (by decide)) hcoreL)
    ipm goal apply by (wpOps_call_ipm (sym := 12) (cc := 5)
      (spec := StatesFromPbV2Defs.dropGlueV5Spec m (c.a0 + 1408#64) 0x180
        (Defs.PolySliceOwn m.Block (c.a0 + 1408#64) .full (polyEncPolys enc)) pa1 sa1)
      (hCall := show StatesFromPbV2Defs.statesFromPbV5Calls c.deps 12 5
        (StatesFromPbV2Defs.dropGlueV5Spec m (c.a0 + 1408#64) 0x180
          (Defs.PolySliceOwn m.Block (c.a0 + 1408#64) .full (polyEncPolys enc)) pa1 sa1) from
        ⟨c.a0 + 1408#64, polyEncPolys enc, pa1, sa1, h16, rfl⟩))
    ipm goal split left [hpoly, hheap]
    · dsimp only [StatesFromPbV2Defs.dropGlueV5Spec, StatesFromPbV2Defs.v5A64, ProofLib.V4.envGetList,
        ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, ProofLib.V4.Val.as64]
      ipm goal split left []
      · ipm goal pure; exact ⟨by dsimp only [StatesV5Ctx.a0]; bv_omega, add_ofNat_bound c.hab (by decide)⟩
      · ipm frame!
    ipm intro pure _rets, _hPost
    dsimp only [StatesFromPbV2Defs.dropGlueV5Spec]
    ipm have [pure _hrets, ⟨pure pa2, [pure hpa2, [hpoly, hheap]]⟩] from hyp _hPost; subst _hrets
    dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
    v5_step_one
    v5_reclaim [hg224a h248 hg272] => hg224_824b
    v5_reclaim [hg1800a henc24 henc368 hg2296] => hg1800_512
    v5_reclaim [hg0a h96u hg104 h152 hg160] => hg0_192
    v5_reclaim [hg224_824b hd32 hg1080a h1272u] => hg224_1056
    v5_reclaim [h1288u h1296u h1304u h1312u h1320u h1328u h1336u h1344u hg1352b h1400u] => hg1288_120
    v5_auto_steps
    have h492 : ∀ (x25' : BitVec 64),
        (c.base pa2 sa1 ∗ IteBuf m ptrDk u.dk capDk ∗
          ptsToUninit c.a0 200 ∗ W0 c.a0 200 dstMk ∗ U0 c.a0 208 8 ∗ W0 c.a0 216 ptrDk ∗
          U0 c.a0 224 2088 ∗ ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
        SWP c 492 [.int .w64 c.sretPtr, .int .w64 x25', .int .w64 ptrDk, .int .w64 (BitVec.ofNat 64 capDk)] := by
      intro x25'
      dsimp only [StatesV5Ctx.base, W0, U0]
      ipm enter as [[pers hctx', [h8', [hsretI', [hpb', hheap']]]],
        [hdkB', [hg0', [h200', [hg208', [h216', [hg224', ha1']]]]]]]
      set_option maxRecDepth 4096 in v5_auto_ops
      set_option maxRecDepth 4096 in
      v5_opt_dealloc_ite m, ptrDk, u.dk, capDk, vdk, pa2, sa1, hdkB', hheap' => (
        set_option maxRecDepth 4096 in v5_step_jmp
        v5_reclaim [ha1'] => ha1u
        v5_reclaim [hg0' h200' hg208' h216' hg224'] => ha0'
        ipm goal apply by (arm2_err_194 c 0#64 _ _ .stateDecode pa2 sa1 ⟨herr_pb, by omega, by omega⟩
          (Or.inl ⟨rfl, rfl⟩))
        ipm frame!)
    have h490 : ∀ (x25' : BitVec 64),
        (c.base pa2 sa1 ∗ ClonedVecBuf m dstMk a.macKey ∗ IteBuf m ptrDk u.dk capDk ∗
          ptsToUninit c.a0 200 ∗ W0 c.a0 200 dstMk ∗ U0 c.a0 208 8 ∗ W0 c.a0 216 ptrDk ∗
          U0 c.a0 224 2088 ∗ ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
        SWP c 490 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 x25',
          .int .w64 (BitVec.ofNat 64 capDk)] := by
      intro x25'
      dsimp only [StatesV5Ctx.base, W0, U0]
      ipm enter as [[pers hctx', [h8', [hsretI', [hpb', hheap']]]],
        [hmkC', [hdkB', [hg0', [h200', [hg208', [h216', [hg224', ha1']]]]]]]]
      set_option maxRecDepth 4096 in v5_auto_ops
      set_option maxRecDepth 4096 in
      v5_opt_dealloc_cloned m, dstMk, a.macKey, pa2, sa1, hmkC', hheap' => (
        ipm goal apply by (h492 _); dsimp only [StatesV5Ctx.base, W0, U0]; ipm frame!)
    set_option maxRecDepth 4096 in
    v5_opt_dealloc_cloned m, dstRk, a.rootKey, pa2, sa1, hrkC, hheap => (
      v5_reclaim [hg0_192 h192] => hg0_200
      v5_reclaim [hg224_1056 h1280 hg1288_120 hpoly hidx hp4 hg1800_512] => hg224_all
      ipm goal apply by (h490 _)
      dsimp only [StatesV5Ctx.base, W0, U0]; ipm frame!)
  | some d =>
    ipm have ⟨pure capD, pure bufD, pure hdP, hnest⟩ consuming [hdecH] by
      (unpack_optDecHeap_some m d dCap dec32)
    rcases hdP with ⟨hc59, _, _, rfl, _, _, _, ht25⟩
    have hne_m1 : (BitVec.ofNat 64 capD + 1#64 == 0#64) = false := by
      apply beq_false_of_ne
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      change (capD % 2 ^ 64 + 1) % 2 ^ 64 = 0 at this; omega
    v5_br_false hne_m1
    v5_reclaim [hg224a h248 hg272] => hg224_824b
    v5_reclaim [hg1800a henc24 henc368 hg2296] => hg1800_512
    have hpts1e0 : d.ptsNeeded = 0x1e0#32 := by simpa [hdec_c] using hdecOk
    v5_split_uo hg1800_512, c.a0, 1800, [56, 8, 24, 8, 400, 16] =>
      [hg1800b, [h1856u, [h1864u, [h1888u, [h1896u, hg2296b]]]]]
    set_option maxRecDepth 4096 in v5_enter
    v5_step_one
    ipm update ⟨pure u24, pure hu24, h1864⟩ from hyp h1864u
    v5_auto_steps
    have hpkD := v2_pack_protoPolyDec_copy m (c.a0 + 1856#64) d capD bufD u24 dec32
      (add_ofNat_bound c.hab (by decide)) hc59 hu24 h32 ht25
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hpkD
    ipm have hdec1856 consuming [h1856u, h1864, h1888u, hnest] by hpkD
    obtain ⟨decRes, hdecRes⟩ := polyDecoderFromPb_isOk (pbToProtoPolyDecoder d)
    simp only [hdec_c, optDecPhys, optDecSlots] at hpa_ge hsa_ge hpa_sub hsa_sub
    ipm goal apply by (wpOps_call_ipm (sym := 10) (cc := 7)
      (envCtx := StatesFromPbV2Defs.statesFromPbV5EnvCtx c.deps)
      (spec := StatesFromPbV2Defs.polyDecFromPbV5Spec m (c.a0 + 1896#64) (c.a0 + 1856#64)
        (pbToProtoPolyDecoder d) decRes pa1 sa1
        (c.deps.decPhysNeed (pbToProtoPolyDecoder d)) (c.deps.decSlotsNeed (pbToProtoPolyDecoder d)))
      ⟨c.a0 + 1896#64, c.a0 + 1856#64, pbToProtoPolyDecoder d, decRes, pa1, sa1, rfl⟩)
    ipm goal split left [h1896u, hdec1856, hheap]
    · dsimp only [StatesFromPbV2Defs.polyDecFromPbV5Spec, StatesFromPbV2Defs.v5A64, ProofLib.V4.envGetList,
        ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, ProofLib.V4.Val.as64]
      ipm goal apply by (AtomSep.bupd_intro _)
      ipm goal split left []
      · ipm goal pure
        exact ⟨by dsimp only [StatesV5Ctx.a0]; bv_omega, by dsimp only [StatesV5Ctx.a0]; bv_omega,
          hdecRes, add_ofNat_bound c.hab (by decide), add_ofNat_bound c.hab (by decide),
          by omega, by omega⟩
      · ipm frame!
    ipm intro pure _rets, _hPost
    dsimp only [StatesFromPbV2Defs.polyDecFromPbV5Spec]
    ipm have ⟨pure _v0, pure _v1, pure _v2, pure _v3, pure _v4, [pure _hrets,
      ⟨pure pa2, pure sa2, [pure hpa2, [hdecOut, [h1856_40, hheap]]]⟩]⟩ from hyp _hPost
    subst _hrets
    dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
    cases decRes with
    | error errP =>
      dsimp only [PolyDecoderFromPbOutOwn]
      ipm have [pure _hb400, [hneg1, [herrB, herrRest]]] from hyp hdecOut
      dsimp only [ptsToU64, AtomSep.ptsToU8]
      v5_auto_steps
      v5_br_t
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
          hdec_c, hpts1e0, CIPHERTEXT1_SIZE, huc,
          CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.from_pb,
          hdk2400, DECAPSULATION_KEY_SIZE, hau, encoderFromPbStateDecode, henc_c, spqrPolyApi, hencRes,
          decoderFromPbStateDecode, hdecRes, StatesResult.ofPanic, Except.mapError,
          Bind.bind, Except.bind, Functor.map, Except.map]
      have hencP := polyEncoderTag64_to_own m (c.a0 + 1400#64) enc core388 pad4
        (add_ofNat_bound c.hab (by decide)) hcoreL hpadL
      have hrk := pack_cloned_byteVec m (c.a0 + 1272#64) dstRk a.rootKey (add_ofNat_bound c.hab (by decide))
      have hmk := pack_cloned_byteVec m (c.a0 + 1296#64) dstMk a.macKey (add_ofNat_bound c.hab (by decide))
      have hdk := pack_byteVec_hdr m (c.a0 + 1320#64) u.dk capDk ptrDk
        (add_ofNat_bound c.hab (by decide)) vdk.hle vdk.hc63 vdk.hne vdk.hbnd
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hencP hrk hmk hdk
      ipm have henc1408 consuming [henc1408] by (Entails.of_eq (congrArg (ptsTo (c.a0 + 1408#64) .full) henc392_def.symm))
      ipm have hencOwn consuming [h1400u, henc1408, hcoreE'] by hencP
      ipm have hrkOwn consuming [h1272u, h1280, h1288u, hrkC] by hrk
      ipm have hmkOwn consuming [h1296u, h1304u, h1312u, hmkC] by hmk
      ipm have hdkOwn consuming [h1320u, h1328u, h1336u, hdkB] by hdk
      set uc : EkSent (spqrAuthApi F) := { epoch := u.epoch, auth := Authenticator.fromPb a, dk := u.dk }
      have hucOwn : (SpqrByteVecOwn m.Block (c.a0 + 1272#64) .full a.rootKey ∗
          SpqrByteVecOwn m.Block (c.a0 + 1296#64) .full a.macKey ∗
          SpqrByteVecOwn m.Block (c.a0 + 1320#64) .full u.dk ∗ ptsTo (c.a0 + 1344#64) .full (leBytes64 u.epoch)) ⊢
          UnchunkedEkSentOwn m.Block (c.a0 + 1272#64) .full uc := by
        dsimp only [uc, UnchunkedEkSentOwn, AuthenticatorOwn, Authenticator.fromPb, ptsToU64]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        ipm enter as [a1, [a2, [a3, a4]]]
        ipm goal split left []; · ipm goal pure; exact add_ofNat_bound c.hab (by decide)
        ipm goal split left [a1, a2]
        · ipm goal split left []; · ipm goal pure; exact add_ofNat_bound c.hab (by decide)
          ipm frame!
        · ipm frame!
      ipm have hucP consuming [hrkOwn, hmkOwn, hdkOwn, h1344u] by hucOwn
      set_option maxRecDepth 4096 in v5_auto_ops
      ipm goal apply by (wpOps_call_ipm (sym := 13) (cc := 5)
        (envCtx := StatesFromPbV2Defs.statesFromPbV5EnvCtx c.deps)
        (spec := StatesFromPbV2Defs.dropGlueV5Spec m (c.a0 + 1400#64) 0x190
          (PolyEncoderOwn m.Block (c.a0 + 1400#64) .full enc) pa2 sa2)
        ⟨c.a0 + 1400#64, enc, pa2, sa2, rfl⟩)
      ipm goal split left [hencOwn, hheap]
      · dsimp only [StatesFromPbV2Defs.dropGlueV5Spec, StatesFromPbV2Defs.v5A64, ProofLib.V4.envGetList,
          ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, ProofLib.V4.Val.as64]
        ipm goal split left []
        · ipm goal pure; exact ⟨by dsimp only [StatesV5Ctx.a0]; bv_omega, add_ofNat_bound c.hab (by decide)⟩
        · ipm frame!
      ipm intro pure _rets1, _hPost1
      dsimp only [StatesFromPbV2Defs.dropGlueV5Spec]
      ipm have [pure _hrets1, ⟨pure pa3, [pure hpa3, [hencOwn, hheap]]⟩] from hyp _hPost1; subst _hrets1
      dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
      v5_auto_steps
      ipm goal apply by (wpOps_call_ipm (sym := 15) (cc := 5)
        (envCtx := StatesFromPbV2Defs.statesFromPbV5EnvCtx c.deps)
        (spec := StatesFromPbV2Defs.dropGlueV5Spec m (c.a0 + 1272#64) 0x50
          (UnchunkedEkSentOwn (F := F) m.Block (c.a0 + 1272#64) .full uc) pa3 sa2)
        ⟨c.a0 + 1272#64, uc, pa3, sa2, rfl⟩)
      ipm goal split left [hucP, hheap]
      · dsimp only [StatesFromPbV2Defs.dropGlueV5Spec, StatesFromPbV2Defs.v5A64, ProofLib.V4.envGetList,
          ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, ProofLib.V4.Val.as64]
        ipm goal split left []
        · ipm goal pure; exact ⟨by dsimp only [StatesV5Ctx.a0]; bv_omega, add_ofNat_bound c.hab (by decide)⟩
        · ipm frame!
      ipm intro pure _rets2, _hPost2
      dsimp only [StatesFromPbV2Defs.dropGlueV5Spec]
      ipm have [pure _hrets2, ⟨pure pa4, [pure hpa4, [hucP, hheap]]⟩] from hyp _hPost2; subst _hrets2
      dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
      v5_auto_steps; v5_jump_fast
      set_option maxRecDepth 4096 in v5_step_jmp
      v5_reclaim [ha1] => ha1u
      v5_reclaim [hg0a h96u hg104 h152 hg160 h192 h200 hg208 h216 hg224_824b hd32 hg1080a] => hg0_1272
      v5_reclaim [hg1800b h1856_40 hneg1 herrB herrRest hg2296b] => hg1800_512b
      v5_reclaim [hg0_1272 hucP hg1352b hencOwn hg1800_512b] => ha0
      ipm goal apply by (arm2_err_194 c 0#64 _ _ .stateDecode pa4 sa2 ⟨herr_pb, by omega, by omega⟩
        (Or.inl ⟨rfl, rfl⟩))
      ipm frame!
    | ok dec =>
      ipm have ⟨pure cap0, pure mid376, pure wDone, pure hdecP, [hcap0P, [hmidP, [hptsP, [hdoneP, hcoreD]]]]⟩
        consuming [hdecOut] by (unpack_polyDecFromPb_ok m (c.a0 + 1896#64) dec)
      rcases hdecP with ⟨hcap0_63, hmid_len, hwDone⟩
      dsimp only [ptsToU64]
      v5_auto_steps
      have hne_c0 : (BitVec.ofNat 64 cap0 + 1#64 == 0#64) = false := by
        apply beq_false_of_ne
        intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
        change (cap0 % 2 ^ 64 + 1) % 2 ^ 64 = 0 at this; omega
      v5_br_false hne_c0
      have hdec400_m := v2_polyDec_merge_400 (c.a0 + 1896#64) cap0 mid376 dec.ptsNeeded wDone hmid_len
      dsimp only [ptsToU64] at hdec400_m
      ipm have hdec400 consuming [hcap0P, hmidP, hptsP, hdoneP] by hdec400_m
      set_option maxRecDepth 4096 in v5_reclaim [hg224_824b hd32 hg1080a h1272u] => hg224_1056
      set_option maxRecDepth 4096 in
      v5_reclaim [h1288u h1296u h1304u h1312u h1320u h1328u h1336u h1344u hg1352b h1400u] => hg1288_120
      set_option maxRecDepth 4096 in v5_reclaim [hg1800b h1856_40] => hg1800_96
      have hres_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
          .ok (.headerSent ⟨{ epoch := u.epoch, auth := Authenticator.fromPb a, dk := u.dk }, enc, dec⟩) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
          hdec_c, hpts1e0, CIPHERTEXT1_SIZE, huc,
          CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.from_pb,
          hdk2400, DECAPSULATION_KEY_SIZE, hau, encoderFromPbStateDecode, henc_c, spqrPolyApi,
          spqrAuthApi, hencRes, decoderFromPbStateDecode, hdecRes, StatesResult.ofPanic,
          Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
      have htk0 : readSlice enc24 0 1 = readSlice enc392 0 1 := by
        rw [← henc24_def]; unfold readSlice; rw [List.drop_zero, List.take_take]; rfl
      have h412 := arm2_ok_412 c dstRk dstMk ptrDk capDk cap0 a u enc core388 pad4 dec mid376 wDone
        enc392 _ pa2 sa2 hres_pb vdk hcoreL hpadL hmid_len hwDone henc392_def rfl (by omega) (by omega)
      rw [← htk0,
        show c.a0 + 856#64 = c.allocaBase 0 + 864#64 by dsimp only [StatesV5Ctx.a0]; bv_omega,
        show BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice enc24 0 1).headD 0#8)) =
          BitVec.zeroExtend 64 ((readSlice enc24 0 1).headD 0#8) by bv_omega,
        show c.a0 + 1896#64 = c.allocaBase 0 + 1904#64 by dsimp only [StatesV5Ctx.a0]; bv_omega] at h412
      ipm goal apply by h412
      dsimp only [StatesV5Ctx.base, Arm2Cloned, Arm2Saved, W0, P0, U0]
      ipm frame!

private theorem arm2_b394_main (v : V1State.Chunked.HeaderSent) (u : V1State.Unchunked.EkSent)
    (a : ProtoAuthenticator) (dstRk dstMk ptrDk encCap dCap x25 : BitVec 64) (capDk : Nat)
    (pb176 u80 enc48 dec32 : List (BitVec 8)) (pa sa : Nat)
    (hpb : c.pb.innerState = some (.headerSent v))
    (huc : v.uc = some u) (hdk2400 : u.dk.length = 2400) (hau : u.auth = some a)
    (hdecOk : match v.receivingCt1 with | none => True | some d => d.ptsNeeded = 0x1e0#32)
    (vdk : VecProps ptrDk u.dk capDk) (h80 : u80.length = 80) (h48 : enc48.length = 48) (h32 : dec32.length = 32)
    (hpb176_def : u80 ++ leBytes64 encCap ++ enc48 ++ leBytes64 dCap ++ dec32 = pb176)
    (hpa_ge : optEncPhys c.deps v.sendingEk + optDecPhys c.deps v.receivingCt1 ≤ pa)
    (hsa_ge : optEncSlots c.deps v.sendingEk + optDecSlots c.deps v.receivingCt1 ≤ sa)
    (hpa_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤
      pa - (optEncPhys c.deps v.sendingEk + optDecPhys c.deps v.receivingCt1))
    (hsa_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤
      sa - (optEncSlots c.deps v.sendingEk + optDecSlots c.deps v.receivingCt1)) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb176 ∗
      ptsToUninit (c.pbPtr + 0xb8#64) 0x28 ∗ m.Heap pa sa ∗
      Arm2Cloned m u a dstRk dstMk ptrDk capDk ∗
      OptEncHeap m.Block v.sendingEk encCap enc48 ∗ OptDecHeap m.Block v.receivingCt1 dCap dec32 ∗
      ptsToUninit c.a0 152 ∗ Arm2Saved c.a0 u a dstMk ptrDk ∗
      U0 c.a0 224 16 ∗ W0 c.a0 240 (BitVec.ofNat 64 capDk) ∗ U0 c.a0 248 736 ∗
      W0 c.a0 984 encCap ∗ P0 c.a0 992 enc48 ∗ U0 c.a0 1040 8 ∗ P0 c.a0 1048 dec32 ∗
      U0 c.a0 1080 1232 ∗ ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      SWP c 394 [.int .w64 (BitVec.ofNat 64 a.rootKey.length), .int .w64 c.sretPtr,
        .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 dstRk, .int .w64 x25,
        .int .w64 c.pbPtr, .int .w64 (c.a0 + 1400#64), .int .w64 dCap,
        .int .w64 u.epoch, .int .w64 (dstRk >>> 8)] := by
  dsimp only [Arm2Saved, Arm2Cloned, W0, P0, U0]
  ipm enter as [pers hctx, [h8, [hsretI, [hpb0, [hpb176P, [hpbHi, [hheap,
    [[hrkC, [hmkC, hdkB]], [hencH, [hdecH, [hg0,
      [[h152, [hg160, [h192, [h200, [hg208, h216]]]]],
      [hg224, [h240, [hg248, [heCap, [he48, [hg1040, [hd32, [hg1080, ha1]]]]]]]]]]]]]]]]]]]]
  have h176 : pb176.length = 176 := by rw [← hpb176_def]; simp [h80, h48, h32]
  v5_split_uo hg1080, c.a0, 1080, [192, 8, 8, 8, 8, 8, 8, 8, 984] =>
    [hg1080a, [h1272u, [h1280u, [h1288u, [h1296u, [h1304u, [h1312u, [h1320u, hg1328]]]]]]]]
  v5_split_uo hg1328, c.a0, 1328, [8, 8, 8, 960] =>
    [h1328u, [h1336u, [h1344u, hg1352]]]
  v5_split_uo h1280u, c.a0, 1280, [1, 4, 2, 1] => [h1280_0, [h1280_1, [h1280_5, h1280_7]]]
  set_option maxRecDepth 4096 in v5_auto_ops
  have hm1280 : (ptsTo (c.a0 + 1280#64) .full [BitVec.truncate 8 dstRk] ∗
      ptsTo (c.a0 + 1281#64) .full (leBytes32 (BitVec.truncate 32 (dstRk >>> 8))) ∗
      ptsTo (c.a0 + 1285#64) .full (leBytes16 (BitVec.truncate 16 (dstRk >>> 8 >>> ((32#64).toNat % 64)))) ∗
      ptsTo (c.a0 + 1287#64) .full [BitVec.truncate 8 (dstRk >>> 8 >>> ((48#64).toNat % 64))]) ⊢
      ptsTo (c.a0 + 1280#64) .full (leBytes64 dstRk) := by
    refine Entails.of_eq ?_
    have hcat : [BitVec.truncate 8 dstRk] ++ leBytes32 (BitVec.truncate 32 (dstRk >>> 8)) ++
        leBytes16 (BitVec.truncate 16 (dstRk >>> 8 >>> ((32#64).toNat % 64))) ++
        [BitVec.truncate 8 (dstRk >>> 8 >>> ((48#64).toNat % 64))] =
        leBytes64 dstRk := by
      simp only [leBytes64, leBytes32, leBytes16, List.cons_append, List.nil_append, List.cons.injEq, and_true,
        show (32#64).toNat % 64 = 32 from rfl, show (48#64).toNat % 64 = 48 from rfl]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (apply BitVec.eq_of_getLsbD_eq; intro i hi
         simp [BitVec.truncate_eq_setWidth, hi,
           show i < 16 by omega, show i < 32 by omega, show 8 + i < 16 by omega, show 8 + i < 32 by omega,
           show 16 + i < 32 by omega, show 24 + i < 32 by omega, ← Nat.add_assoc])
    rw [← hcat, ptsTo_append (by simp), ptsTo_append (by simp [leBytes16]), ptsTo_append (by simp)]
    simp only [List.length_append, List.length_cons, List.length_nil, leBytes32_length, leBytes16,
      Nat.reduceAdd, BitVec.add_assoc, ← BitVec.ofNat_add, sepConj_assoc]
  ipm have h1280 consuming [h1280_0, h1280_1, h1280_5, h1280_7] by hm1280
  cases henc_c : v.sendingEk with
  | none =>
    dsimp only [OptEncHeap]
    ipm have pure heNone consuming [hencH] by Entails.rfl
    subst heNone
    v5_br_t
    have hb401 : (ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb176 ∗
        ptsToUninit (c.pbPtr + 0xb8#64) 0x28 ∗ ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
        ptsToUninit c.a0 152 ∗ ptsTo (c.a0 + 152#64) .full (leBytes64 (BitVec.ofNat 64 u.dk.length)) ∗
        ptsToUninit (c.a0 + 160#64) 32 ∗ ptsTo (c.a0 + 192#64) .full (leBytes64 (BitVec.ofNat 64 a.rootKey.length)) ∗
        ptsToUninit (c.a0 + 224#64) 16 ∗ ptsTo (c.a0 + 240#64) .full (leBytes64 (BitVec.ofNat 64 capDk)) ∗
        ptsToUninit (c.a0 + 248#64) 736 ∗ ptsTo (c.a0 + 984#64) .full (leBytes64 vecNoneNicheWord) ∗
        ptsTo (c.a0 + 992#64) .full enc48 ∗ ptsToUninit (c.a0 + 1040#64) 8 ∗
        ptsToUninit (c.a0 + 1080#64) 192 ∗ ptsTo (c.a0 + 1272#64) .full (leBytes64 (BitVec.ofNat 64 a.rootKey.length)) ∗
        ptsTo (c.a0 + 1288#64) .full (leBytes64 (BitVec.ofNat 64 a.rootKey.length)) ∗
        ptsTo (c.a0 + 1296#64) .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
        ptsTo (c.a0 + 1304#64) .full (leBytes64 dstMk) ∗
        ptsTo (c.a0 + 1312#64) .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
        ptsTo (c.a0 + 1320#64) .full (leBytes64 (BitVec.ofNat 64 capDk)) ∗
        ptsTo (c.a0 + 1328#64) .full (leBytes64 ptrDk) ∗
        ptsTo (c.a0 + 1336#64) .full (leBytes64 (BitVec.ofNat 64 u.dk.length)) ∗
        ptsTo (c.a0 + 1344#64) .full (leBytes64 u.epoch) ∗ ptsToUninit (c.a0 + 1352#64) 960) ⊢
        |==> (ptsToUninit c.pbPtr 0xe0 ∗ ptsToUninit c.a0 200 ∗ U0 c.a0 224 824 ∗
          U0 c.a0 1080 200 ∗ U0 c.a0 1288 1024 ∗ ptsToUninit c.a1 8) := by
      dsimp only [U0]
      ipm enter as [p0, [p1, [p2, [a1, [g0, [g1, [g2, [g3, [g4, [g5, [g6, [g7, [g8, [g9,
        [g10, [g11, [g12, [g13, [g14, [g15, [g16, [g17, [g18, [g19, g20]]]]]]]]]]]]]]]]]]]]]]]]
      v5_reclaim [p0 p1 p2] => pbAll
      v5_reclaim [a1] => a1u
      v5_reclaim [g0 g1 g2 g3] => g0_200
      v5_reclaim [g4 g5 g6 g7 g8 g9] => g224_824
      v5_reclaim [g10 g11] => g1080_200
      v5_reclaim [g12 g13 g14 g15 g16 g17 g18 g19 g20] => g1288_1024
      ipm goal apply by (AtomSep.bupd_intro _); ipm frame!
    ipm have hbupd consuming [hpb0, hpb176P, hpbHi, ha1, hg0, h152, hg160, h192,
      hg224, h240, hg248, heCap, he48, hg1040, hg1080a, h1272u,
      h1288u, h1296u, h1304u, h1312u, h1320u, h1328u, h1336u, h1344u, hg1352] by hb401
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
        henc_c, huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.from_pb,
        hdk2400, DECAPSULATION_KEY_SIZE, hau, encoderFromPbStateDecode,
        Bind.bind, Except.bind, Functor.map, Except.map]
      cases hdc : v.receivingCt1 with
      | none => rfl
      | some d => simp [hdc] at hdecOk; simp [hdecOk, CIPHERTEXT1_SIZE]
    ipm goal apply by (arm2_err_401 c v u a dstRk dstMk ptrDk dCap x25 capDk dec32 pa sa
      ⟨herr_pb, by omega, by omega⟩ vdk h32)
    dsimp only [Arm2Cloned, W0, P0, U0]; ipm frame!
  | some epb =>
    dsimp only [OptEncHeap]
    ipm have ⟨pure capE, [pure hcapE, hcoreE]⟩ from hyp hencH
    rcases hcapE with ⟨hc63, rfl⟩
    have hne_m1 : (BitVec.ofNat 64 capE + 1#64 == 0#64) = false := by
      apply beq_false_of_ne
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      change (capE % 2 ^ 64 + 1) % 2 ^ 64 = 0 at this; omega
    v5_br_false hne_m1
    v5_split_uo hg1352, c.a0, 1352, [448, 8, 24, 16, 8, 40, 400, 16] =>
      [hg1352a, [h1800u, [h1808u, [h1832u, [h1848u, [hg1856, [h1896u, hg2296]]]]]]]
    have hr_enc (o n : Nat) (ho : o + n ≤ 48) : readSlice pb176 (88 + o) n = readSlice enc48 o n := by
      rw [← hpb176_def, List.append_assoc, List.append_assoc, List.append_assoc]
      have h88 : (u80 ++ leBytes64 (BitVec.ofNat 64 capE)).length = 88 := by simp [h80]
      rw [← List.append_assoc u80 (leBytes64 (BitVec.ofNat 64 capE)), readSlice_append_right (by omega),
        h88, show 88 + o - 88 = o by omega, readSlice_append_left (by omega)]
    set_option maxRecDepth 4096 in v5_enter
    v5_step_one
    ipm update ⟨pure u24e, pure hu24e, h1808⟩ from hyp h1808u
    v5_auto_steps
    ipm have h1808 consuming [h1808] by
      (Entails.of_eq (congrArg (ptsTo (c.a0 + 1808#64) .full)
        (show writeSlice (writeSlice (writeSlice u24e 0 [(readSlice enc48 0 1).headD 0#8]) 1
            (leBytes128 (word128OfBytesLE (readSlice pb176 89 16) 0))) 16
            (leBytes64 (word64OfBytesLE (readSlice pb176 104 8) 0)) =
          writeSlice (writeSlice (writeSlice u24e 0 [(readSlice enc48 0 1).headD 0#8]) 1
            (leBytes128 (word128OfBytesLE (readSlice enc48 1 16) 0))) 16
            (leBytes64 (word64OfBytesLE (readSlice enc48 16 8) 0)) by
          rw [hr_enc 1 16 (by decide), hr_enc 16 8 (by decide)])))
    ipm have h1832u consuming [h1832u] by
      (Entails.of_eq (congrArg (ptsTo (c.a0 + 1832#64) .full)
        (show leBytes128 (word128OfBytesLE (readSlice pb176 112 16) 0) =
          leBytes128 (word128OfBytesLE (readSlice enc48 24 16) 0) by
          rw [hr_enc 24 16 (by decide)])))
    ipm have h1848u consuming [h1848u] by
      (Entails.of_eq (congrArg (ptsTo (c.a0 + 1848#64) .full)
        (show leBytes64 (word64OfBytesLE (readSlice pb176 128 8) 0) =
          leBytes64 (word64OfBytesLE (readSlice enc48 40 8) 0) by
          rw [hr_enc 40 8 (by decide)])))
    have hpk := v2_pack_protoPolyEnc_copy m (c.a0 + 1800#64) epb capE u24e enc48
      (add_ofNat_bound c.hab (by decide)) hc63 hu24e h48
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hpk
    ipm have henc1800 consuming [h1800u, h1808, h1832u, h1848u, hcoreE] by hpk
    obtain ⟨encRes, hencRes⟩ := polyEncoderFromPb_isOk (pbToProtoPolyEncoder epb)
    simp only [henc_c, optEncPhys, optEncSlots] at hpa_ge hsa_ge hpa_sub hsa_sub
    ipm goal apply by (wpOps_call_ipm (sym := 8) (cc := 6)
      (envCtx := StatesFromPbV2Defs.statesFromPbV5EnvCtx c.deps)
      (spec := StatesFromPbV2Defs.polyEncFromPbV5Spec m (c.a0 + 1896#64) (c.a0 + 1800#64)
        (pbToProtoPolyEncoder epb) encRes pa sa
        (c.deps.encPhysNeed (pbToProtoPolyEncoder epb)) (c.deps.encSlotsNeed (pbToProtoPolyEncoder epb)))
      ⟨c.a0 + 1896#64, c.a0 + 1800#64, pbToProtoPolyEncoder epb, encRes, pa, sa, rfl⟩)
    ipm goal split left [h1896u, henc1800, hheap]
    · dsimp only [StatesFromPbV2Defs.polyEncFromPbV5Spec, StatesFromPbV2Defs.v5A64, ProofLib.V4.envGetList,
        ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, ProofLib.V4.Val.as64]
      ipm goal apply by (AtomSep.bupd_intro _)
      ipm goal split left []
      · ipm goal pure
        exact ⟨by dsimp only [StatesV5Ctx.a0]; bv_omega, by dsimp only [StatesV5Ctx.a0]; bv_omega,
          hencRes, add_ofNat_bound c.hab (by decide), add_ofNat_bound c.hab (by decide),
          by omega, by omega⟩
      · ipm frame!
    ipm intro pure _rets, _hPost
    dsimp only [StatesFromPbV2Defs.polyEncFromPbV5Spec]
    ipm have [pure _hrets, ⟨pure pa1, pure sa1, [pure hpa1, [hencOut, [h1800_56, hheap]]]⟩] from hyp _hPost
    subst _hrets
    dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
    cases encRes with
    | error errP =>
      dsimp only [PolyEncoderFromPbOutOwn]
      ipm have [pure _hb400, [htag2, [herrB, herrRest]]] from hyp hencOut
      dsimp only [ptsToU64, AtomSep.ptsToU8]
      v5_auto_steps
      v5_br_f
      v5_reclaim [hpb0 hpb176P hpbHi] => hpbAll
      v5_reclaim [hg0 h152 hg160] => hg0_192
      v5_reclaim [hg224 h240 hg248 heCap he48 hg1040] => hg224_824
      v5_reclaim [hg1080a h1272u] => hg1080_200
      v5_reclaim [h1288u h1296u h1304u h1312u h1320u h1328u h1336u h1344u hg1352a] => hg1288_a
      v5_reclaim [hg1288_a h1800_56 hg1856 htag2 herrB herrRest hg2296] => hg1288_1024
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
          henc_c, huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.from_pb,
          hdk2400, DECAPSULATION_KEY_SIZE, hau, encoderFromPbStateDecode, spqrPolyApi, hencRes,
          StatesResult.ofPanic, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
        cases hdc : v.receivingCt1 with
        | none => rfl
        | some d => simp [hdc] at hdecOk; simp [hdecOk, CIPHERTEXT1_SIZE]
      ipm goal apply by (arm2_err_396 c v u a dstRk dstMk ptrDk dCap _ capDk dec32 pa1 sa1
        ⟨herr_pb, by omega, by omega⟩ vdk h32)
      dsimp only [StatesV5Ctx.base, Arm2Cloned, W0, P0, U0]; ipm frame!
    | ok enc =>
      dsimp only [PolyEncoderFromPbOutOwn]
      ipm have ⟨pure core388, pure pad4, pure heP, [htagP, [hcoreP, [hpadP, hcoreE']]]⟩
        consuming [hencOut] by (unpack_polyEncoderTag64 m.Block (c.a0 + 1896#64) enc)
      rcases heP with ⟨_, hcoreL, hpadL⟩
      dsimp only [ptsToU64]
      v5_auto_steps
      v5_br_true (polyEncTag64_ne_two enc)
      set_option maxRecDepth 4096 in v5_reclaim [hpb0 hpb176P hpbHi] => hpbAll
      set_option maxRecDepth 4096 in v5_reclaim [hg224 h240 hg248 heCap he48 hg1040] => hg224_824
      set_option maxRecDepth 4096 in v5_reclaim [hg1352a h1800_56 hg1856 htagP] => hg1352_552
      have hmE := v2_polyEnc_merge_392 (c.a0 + 1904#64) core388 pad4 hcoreL hpadL
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hmE
      have hmE' : (ptsTo (c.a0 + 1896#64 + 8#64) .full core388 ∗
          ptsTo (c.a0 + 1896#64 + 396#64) .full pad4) =
          ptsTo (c.a0 + 1904#64) .full (core388 ++ pad4) := by
        rw [show c.a0 + 1896#64 + 8#64 = c.a0 + 1904#64 by bv_omega,
          show c.a0 + 1896#64 + 396#64 = c.a0 + 2292#64 by bv_omega]; exact hmE
      ipm have hencSrc consuming [hcoreP, hpadP] by (Entails.of_eq hmE')
      have h410 := arm2_b410_enc c v u a dstRk dstMk ptrDk dCap capDk epb enc core388 pad4
        (core388 ++ pad4) dec32 pa1 sa1 hpb huc hdk2400 hau henc_c hencRes hdecOk vdk
        hcoreL hpadL rfl h32 (by omega) (by omega) (by omega) (by omega)
      rw [show c.a0 + 1800#64 = c.allocaBase 0 + 1808#64 by dsimp only [StatesV5Ctx.a0]; bv_omega,
        show c.a0 + 1896#64 = c.allocaBase 0 + 1904#64 by dsimp only [StatesV5Ctx.a0]; bv_omega,
        show c.a0 + 1272#64 = c.allocaBase 0 + 1280#64 by dsimp only [StatesV5Ctx.a0]; bv_omega] at h410
      ipm goal apply by h410
      dsimp only [StatesV5Ctx.base, Arm2Cloned, Arm2Saved, W0, P0, U0]; ipm frame!

private theorem arm2_b389_free (v : V1State.Chunked.HeaderSent) (u : V1State.Unchunked.EkSent)
    (a : ProtoAuthenticator) (bRk bMk dstRk dstMk bDk encCap dCap : BitVec 64)
    (cRk cMk cDk : Nat) (pb176 u80 enc48 dec32 : List (BitVec 8)) (pa2 sa2 : Nat)
    (hpb : c.pb.innerState = some (.headerSent v)) (huc : v.uc = some u)
    (hdk2400 : u.dk.length = 2400) (hau : u.auth = some a)
    (hdecOk : match v.receivingCt1 with | none => True | some d => d.ptsNeeded = 0x1e0#32)
    (vrk : VecProps bRk a.rootKey cRk) (vmk : VecProps bMk a.macKey cMk) (vdk : VecProps bDk u.dk cDk)
    (h80 : u80.length = 80) (h48 : enc48.length = 48) (h32 : dec32.length = 32)
    (hpb176_def : u80 ++ leBytes64 encCap ++ enc48 ++ leBytes64 dCap ++ dec32 = pb176)
    (hpa_ge : optEncPhys c.deps v.sendingEk + optDecPhys c.deps v.receivingCt1 ≤ pa2)
    (hsa_ge : optEncSlots c.deps v.sendingEk + optDecSlots c.deps v.receivingCt1 ≤ sa2)
    (hpa_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤
      pa2 - (optEncPhys c.deps v.sendingEk + optDecPhys c.deps v.receivingCt1))
    (hsa_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤
      sa2 - (optEncSlots c.deps v.sendingEk + optDecSlots c.deps v.receivingCt1)) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb176 ∗
      ptsToUninit (c.pbPtr + 0xb8#64) 0x28 ∗ m.Heap pa2 sa2 ∗
      Arm2Cloned m u a dstRk dstMk bDk cDk ∗ IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk ∗
      OptEncHeap m.Block v.sendingEk encCap enc48 ∗ OptDecHeap m.Block v.receivingCt1 dCap dec32 ∗
      ptsToUninit c.a0 152 ∗ Arm2Saved c.a0 u a dstMk bDk ∗ U0 c.a0 224 8 ∗ W0 c.a0 232 bRk ∗
      W0 c.a0 240 (BitVec.ofNat 64 cDk) ∗ U0 c.a0 248 736 ∗ W0 c.a0 984 encCap ∗ P0 c.a0 992 enc48 ∗
      U0 c.a0 1040 8 ∗ P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 1232 ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      SWP c 389 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 dstRk,
        .int .w64 bMk, .int .w64 c.pbPtr, .int .w64 (c.a0 + 1400#64), .int .w64 dCap,
        .int .w64 (BitVec.ofNat 64 cMk), .int .w64 u.epoch, .int .w64 (BitVec.ofNat 64 cRk)] := by
  have h391 : (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb176 ∗
      ptsToUninit (c.pbPtr + 0xb8#64) 0x28 ∗ m.Heap pa2 sa2 ∗
      Arm2Cloned m u a dstRk dstMk bDk cDk ∗ IteBuf m bMk a.macKey cMk ∗
      OptEncHeap m.Block v.sendingEk encCap enc48 ∗ OptDecHeap m.Block v.receivingCt1 dCap dec32 ∗
      ptsToUninit c.a0 152 ∗ Arm2Saved c.a0 u a dstMk bDk ∗ U0 c.a0 224 8 ∗ W0 c.a0 232 bRk ∗
      W0 c.a0 240 (BitVec.ofNat 64 cDk) ∗ U0 c.a0 248 736 ∗ W0 c.a0 984 encCap ∗ P0 c.a0 992 enc48 ∗
      U0 c.a0 1040 8 ∗ P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 1232 ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      SWP c 391 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 dstRk,
        .int .w64 bMk, .int .w64 c.pbPtr, .int .w64 (c.a0 + 1400#64), .int .w64 dCap,
        .int .w64 (BitVec.ofNat 64 cMk), .int .w64 u.epoch] := by
    dsimp only [Arm2Cloned, Arm2Saved, W0, P0, U0]
    ipm enter as [pers hctx, [h8, [hsretI, [hpb0, [hpb176P, [hpbHi, [hheap,
      [[hrkC, [hmkC, hdkB]], [hmkB, [hencH, [hdecH, [hg0,
        [[h152, [hg160, [h192, [h200, [hg208, h216]]]]],
        [hg224a, [h232, [h240, [hg248, [heCap, [he48, [hg1040, [hd32, [hg1080, ha1]]]]]]]]]]]]]]]]]]]]]]
    set_option maxRecDepth 4096 in v5_auto_ops
    set_option maxRecDepth 4096 in
    v5_opt_dealloc_ite m, bMk, a.macKey, cMk, vmk, pa2, sa2, hmkB, hheap => (
      set_option maxRecDepth 4096 in v5_reclaim [hg224a h232] => hg224_16
      set_option maxRecDepth 4096 in v5_auto_ops
      have hne_rk : (BitVec.ofNat 64 a.rootKey.length + 1#64 == 0#64) = false := by
        apply beq_false_of_ne
        intro h; have ht := congrArg BitVec.toNat h
        have h1 := vrk.hle; have h2 := vrk.hc63
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht
        change (a.rootKey.length % 2 ^ 64 + 1) % 2 ^ 64 = 0 at ht; omega
      v5_br_false hne_rk
      have h394 := arm2_b394_main c v u a dstRk dstMk bDk encCap dCap bMk cDk pb176 u80 enc48 dec32
        pa2 sa2 hpb huc hdk2400 hau hdecOk vdk h80 h48 h32 hpb176_def hpa_ge hsa_ge hpa_sub hsa_sub
      rw [show (dstRk >>> 8) = (dstRk >>> ((8#64).toNat % 64)) from rfl] at h394
      ipm goal apply by h394
      dsimp only [Arm2Cloned, Arm2Saved, W0, P0, U0]; ipm frame!)
  dsimp only [Arm2Cloned, Arm2Saved, W0, P0, U0]
  ipm enter as [pers hctx, [h8, [hsretI, [hpb0, [hpb176P, [hpbHi, [hheap,
    [[hrkC, [hmkC, hdkB]], [hrkB, [hmkB, [hencH, [hdecH, [hg0,
      [[h152, [hg160, [h192, [h200, [hg208, h216]]]]],
      [hg224a, [h232, [h240, [hg248, [heCap, [he48, [hg1040, [hd32, [hg1080, ha1]]]]]]]]]]]]]]]]]]]]]]]
  set_option maxRecDepth 4096 in v5_auto_ops
  set_option maxRecDepth 4096 in
  v5_opt_dealloc_ite m, bRk, a.rootKey, cRk, vrk, pa2, sa2, hrkB, hheap => (
    ipm goal apply by h391
    dsimp only [Arm2Cloned, Arm2Saved, W0, P0, U0]; ipm frame!)

private theorem arm2_b119_clone (v : V1State.Chunked.HeaderSent) (u : V1State.Unchunked.EkSent)
    (a : ProtoAuthenticator) (bRk bMk bDk encCap dCap : BitVec 64)
    (cRk cMk cDk : Nat) (pb176 u80 enc48 dec32 : List (BitVec 8))
    (hpb : c.pb.innerState = some (.headerSent v))
    (hpa_ge : statesFromPbPhysNeed c.deps c.pb ≤ c.physAvail)
    (hsa_ge : statesFromPbSlotsNeed c.deps c.pb ≤ c.slotsAvail)
    (huc : v.uc = some u) (hdk2400 : u.dk.length = 2400) (hau : u.auth = some a)
    (hdecOk : match v.receivingCt1 with | none => True | some d => d.ptsNeeded = 0x1e0#32)
    (vrk : VecProps bRk a.rootKey cRk) (vmk : VecProps bMk a.macKey cMk) (vdk : VecProps bDk u.dk cDk)
    (h80 : u80.length = 80) (h48 : enc48.length = 48) (h32 : dec32.length = 32)
    (hpb176_def : u80 ++ leBytes64 encCap ++ enc48 ++ leBytes64 dCap ++ dec32 = pb176)
    (hlRk : word64OfBytesLE (readSlice (readSlice u80 24 48) 16 8) 0 = BitVec.ofNat 64 a.rootKey.length)
    (hlMk : word64OfBytesLE (readSlice (readSlice u80 24 48) 40 8) 0 = BitVec.ofNat 64 a.macKey.length)
    (hep : word64OfBytesLE (readSlice u80 72 8) 0 = u.epoch) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb176 ∗
      ptsToUninit (c.pbPtr + 0xb8#64) 0x28 ∗ m.Heap c.physAvail c.slotsAvail ∗
      IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk ∗ IteBuf m bDk u.dk cDk ∗
      OptEncHeap m.Block v.sendingEk encCap enc48 ∗ OptDecHeap m.Block v.receivingCt1 dCap dec32 ∗
      ptsToUninit c.a0 152 ∗ W0 c.a0 152 (BitVec.ofNat 64 u.dk.length) ∗ U0 c.a0 160 56 ∗
      W0 c.a0 216 bDk ∗ U0 c.a0 224 16 ∗ W0 c.a0 240 (BitVec.ofNat 64 cDk) ∗ U0 c.a0 248 656 ∗
      P0 c.a0 904 u80 ∗ W0 c.a0 984 encCap ∗ P0 c.a0 992 enc48 ∗ U0 c.a0 1040 8 ∗
      P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 1232 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 119 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 bMk,
        .int .w64 c.pbPtr, .int .w64 (c.a0 + 1400#64), .int .w64 dCap,
        .int .w64 bRk, .int .w64 (BitVec.ofNat 64 cMk), .int .w64 (BitVec.ofNat 64 cRk)] := by
  dsimp only [W0, P0, U0]
  ipm enter as [pers hctx, [h8, [hsretI, [hpb0, [hpb176P, [hpbHi, [hheap,
    [hrkB, [hmkB, [hdkB, [hencH, [hdecH, [hg0a, [h152u, [hg160, [h216u, [hg224, [h240u,
      [hg248, [hu80, [heCap, [he48, [hg1040, [hd32, [hg1080, ha1]]]]]]]]]]]]]]]]]]]]]]]]]
  have hpn_eq : statesFromPbPhysNeed c.deps c.pb = optAllocPhysCost a.rootKey.length +
      optAllocPhysCost a.macKey.length + optEncPhys c.deps v.sendingEk + optDecPhys c.deps v.receivingCt1 := by
    simp [statesFromPbPhysNeed, hpb, huc, hau, optInlineAuthPhys, inlineAuthPhysCost, Nat.add_assoc]
  have hsn_eq : statesFromPbSlotsNeed c.deps c.pb = optAllocSlotsCost a.rootKey.length +
      optAllocSlotsCost a.macKey.length + optEncSlots c.deps v.sendingEk + optDecSlots c.deps v.receivingCt1 := by
    simp [statesFromPbSlotsNeed, hpb, huc, hau, optInlineAuthSlots, inlineAuthSlotsCost, Nat.add_assoc]
  have hauthMax : a.rootKey.length ≤ MAX_MALLOC_REQ ∧ a.macKey.length ≤ MAX_MALLOC_REQ := by
    simpa [V1StateAuthMaxOk, hpb, huc, hau, OptAuthMaxOk] using c.hmax
  have hrkMax : a.rootKey.length ≠ 0 → a.rootKey.length ≤ MAX_MALLOC_REQ := fun _ => hauthMax.1
  have hmkMax : a.macKey.length ≠ 0 → a.macKey.length ≤ MAX_MALLOC_REQ := fun _ => hauthMax.2
  set pa1 := c.physAvail - optAllocPhysCost a.rootKey.length
  set sa1 := c.slotsAvail - optAllocSlotsCost a.rootKey.length
  set pa2 := pa1 - optAllocPhysCost a.macKey.length
  set sa2 := sa1 - optAllocSlotsCost a.macKey.length
  have h377 : ∀ dstRk : BitVec 64,
      (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb176 ∗
        ptsToUninit (c.pbPtr + 0xb8#64) 0x28 ∗ m.Heap pa1 sa1 ∗
        ClonedVecBuf m dstRk a.rootKey ∗ IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk ∗
        IteBuf m bDk u.dk cDk ∗ OptEncHeap m.Block v.sendingEk encCap enc48 ∗
        OptDecHeap m.Block v.receivingCt1 dCap dec32 ∗
        ptsToUninit c.a0 88 ∗ W0 c.a0 88 u.epoch ∗ U0 c.a0 96 56 ∗ W0 c.a0 152 (BitVec.ofNat 64 u.dk.length) ∗
        U0 c.a0 160 32 ∗ W0 c.a0 192 (BitVec.ofNat 64 a.rootKey.length) ∗ U0 c.a0 200 16 ∗
        W0 c.a0 216 bDk ∗ U0 c.a0 224 8 ∗ W0 c.a0 232 bRk ∗
        W0 c.a0 240 (BitVec.ofNat 64 cDk) ∗ U0 c.a0 248 736 ∗ W0 c.a0 984 encCap ∗ P0 c.a0 992 enc48 ∗
        U0 c.a0 1040 8 ∗ P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 1232 ∗
        ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      SWP c 377 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 dstRk,
        .int .w64 bMk, .int .w64 c.pbPtr, .int .w64 (c.a0 + 1400#64), .int .w64 dCap,
        .int .w64 (BitVec.ofNat 64 cMk), .int .w64 (BitVec.ofNat 64 cRk)] := by
    intro dstRk
    dsimp only [W0, P0, U0]
    ipm enter as [pers hctx', [h8', [hsretI', [hpb0', [hpb176P', [hpbHi', [hheap',
      [hrkC', [hrkB', [hmkB', [hdkB', [hencH', [hdecH',
        [hg0b, [h88u, [hg96, [h152u', [hg160a, [h192u, [hg200, [h216u', [hg224a, [h232u,
          [h240u', [hg248_736, [heCap', [he48', [hg1040', [hd32', [hg1080', ha1']]]]]]]]]]]]]]]]]]]]]]]]]]]]]]
    v5_split_uo hg200, c.a0, 200, [8, 8] => [h200u, hg208]
    set_option maxRecDepth 4096 in v5_auto_ops
    by_cases hm0 : a.macKey.length = 0
    · v5_br_true (ofNat64_beq_zero_true hm0)
      set_option maxRecDepth 4096 in v5_auto_ops
      v5_jump_fast
      set_option maxRecDepth 4096 in v5_reclaim [hg0b h88u hg96] => hg0_152
      have hpa2_eq : pa2 = pa1 := by simp [pa2, optAllocPhysCost, hm0]
      have hsa2_eq : sa2 = sa1 := by simp [sa2, optAllocSlotsCost, hm0]
      have hmkC : emp ⊢ ClonedVecBuf m 1#64 a.macKey := by
        dsimp only [ClonedVecBuf]; simp only [hm0, ↓reduceIte]
        exact AtomSep.pure_sepConj_intro_left (by decide) Entails.rfl
      ipm have hmkC' by hmkC
      ipm have hheap' consuming [hheap'] by
        (Entails.of_eq (show m.Heap pa1 sa1 = m.Heap pa2 sa2 by rw [hpa2_eq, hsa2_eq]))
      have h389 := arm2_b389_free c v u a bRk bMk dstRk 1#64 bDk encCap dCap cRk cMk cDk
        pb176 u80 enc48 dec32 pa2 sa2 hpb huc hdk2400 hau hdecOk vrk vmk vdk h80 h48 h32 hpb176_def
        (by omega) (by omega) (by omega) (by omega)
      ipm goal apply by h389
      dsimp only [Arm2Cloned, Arm2Saved, W0, P0, U0]; ipm frame!
    · have hmk63 : a.macKey.length < 2 ^ 63 := by have := vmk.hle; have := vmk.hc63; omega
      have hmk_tn : (BitVec.ofNat 64 a.macKey.length).toNat = a.macKey.length := by
        simp [BitVec.toNat_ofNat]; omega
      v5_br_false (ofNat64_beq_zero_false hmk63 hm0)
      set_option maxRecDepth 4096 in v5_auto_ops
      v5_call_shim
      v5_auto_steps
      v5_call_alloc m, pa1, sa1, hheap',
        (by
          simp only [hmk_tn]
          have hpn' : mallocPhysCost a.macKey.length ≤ pa1 := by
            dsimp only [pa1]; simp only [optAllocPhysCost, hm0, ↓reduceIte] at hpn_eq ⊢; omega
          have hsn' : mallocSlotsCost a.macKey.length ≤ sa1 := by
            dsimp only [sa1]; simp only [optAllocSlotsCost, hm0, ↓reduceIte] at hsn_eq ⊢; omega
          exact ⟨by omega, hmkMax hm0, by decide, by change 1 ≤ _; omega, hpn', hsn'⟩),
        dstMk, hdstMkP, hdstMkU, hdstMkBlk
      v5_auto_steps
      have hne0 : (dstMk == 0#64) = false := beq_false_of_ne hdstMkP.2.1
      v5_br_false hne0
      set_option maxRecDepth 4096 in v5_auto_ops
      have hcmk_ne : cMk ≠ 0 := by have := vmk.hle; omega
      ipm have [hmkBs, [hmkTail, hmkBlk]] consuming [hmkB'] by
        (show IteBuf m bMk a.macKey cMk ⊢
            ptsTo bMk .full a.macKey ∗ ptsToUninit (bMk + BitVec.ofNat 64 a.macKey.length) (cMk - a.macKey.length) ∗
              m.Block bMk cMk by
          dsimp only [IteBuf]; simp only [hcmk_ne, ↓reduceIte]; exact Entails.rfl)
      v5_call_memcpy a.macKey, hdstMkU, hmkBs, hmk_tn.symm, hdstMkP.2.2.2.2,
        (by have := vmk.hbnd; have := vmk.hle; omega)
      ipm have hmkB' consuming [hmkBs, hmkTail, hmkBlk] by
        (show ptsTo bMk .full a.macKey ∗ ptsToUninit (bMk + BitVec.ofNat 64 a.macKey.length) (cMk - a.macKey.length) ∗
            m.Block bMk cMk ⊢ IteBuf m bMk a.macKey cMk by
          dsimp only [IteBuf]; simp only [hcmk_ne, ↓reduceIte]; exact Entails.rfl)
      v5_auto_steps; v5_jump_fast
      set_option maxRecDepth 4096 in v5_reclaim [hg0b h88u hg96] => hg0_152
      ipm have hdstMkBlk consuming [hdstMkBlk] by (Entails.of_eq (congrArg (m.Block dstMk) hmk_tn))
      have hmkC : (ptsTo dstMk .full a.macKey ∗ m.Block dstMk a.macKey.length) ⊢
          ClonedVecBuf m dstMk a.macKey := by
        dsimp only [ClonedVecBuf]; simp only [hm0, ↓reduceIte]
        exact AtomSep.pure_sepConj_intro_left
          ⟨hdstMkP.2.1, by rw [← hmk_tn]; exact hdstMkP.2.2.2.2, hmk63⟩ Entails.rfl
      ipm have hmkC' consuming [hdstMkU, hdstMkBlk] by hmkC
      have hpa2_eq : pa1 - mallocPhysCost (BitVec.ofNat 64 a.macKey.length).toNat = pa2 := by
        rw [hmk_tn]; simp [pa2, optAllocPhysCost, hm0]
      have hsa2_eq : sa1 - mallocSlotsCost (BitVec.ofNat 64 a.macKey.length).toNat = sa2 := by
        rw [hmk_tn]; simp [sa2, optAllocSlotsCost, hm0]
      ipm have hheap' consuming [hheap'] by
        (Entails.of_eq (show m.Heap (pa1 - mallocPhysCost (BitVec.ofNat 64 a.macKey.length).toNat)
            (sa1 - mallocSlotsCost (BitVec.ofNat 64 a.macKey.length).toNat) = m.Heap pa2 sa2 by
          rw [hpa2_eq, hsa2_eq]))
      have h389 := arm2_b389_free c v u a bRk bMk dstRk dstMk bDk encCap dCap cRk cMk cDk
        pb176 u80 enc48 dec32 pa2 sa2 hpb huc hdk2400 hau hdecOk vrk vmk vdk h80 h48 h32 hpb176_def
        (by omega) (by omega) (by omega) (by omega)
      ipm goal apply by h389
      dsimp only [Arm2Cloned, Arm2Saved, W0, P0, U0]; ipm frame!
  v5_split_u hg0a, c.a0, [88, 8, 56] => [hg0b, [h88u, hg96]]
  v5_split_uo hg160, c.a0, 160, [32, 8, 16] => [hg160a, [h192u, hg200]]
  v5_split_uo hg224, c.a0, 224, [8, 8] => [hg224a, h232u]
  v5_auto_ops
  rw [readSlice_u80_auth u80 16 (by decide), readSlice_u80_auth u80 40 (by decide), hlRk, hlMk, hep]
  by_cases hr0 : a.rootKey.length = 0
  · v5_br_true (ofNat64_beq_zero_true hr0)
    set_option maxRecDepth 4096 in v5_auto_ops
    v5_jump_fast
    set_option maxRecDepth 4096 in v5_reclaim [hg248 hu80] => hg248_736
    have hpa1_eq : pa1 = c.physAvail := by simp [pa1, optAllocPhysCost, hr0]
    have hsa1_eq : sa1 = c.slotsAvail := by simp [sa1, optAllocSlotsCost, hr0]
    have hrkC : emp ⊢ ClonedVecBuf m 1#64 a.rootKey := by
      dsimp only [ClonedVecBuf]; simp only [hr0, ↓reduceIte]
      exact AtomSep.pure_sepConj_intro_left (by decide) Entails.rfl
    ipm have hrkC' by hrkC
    ipm have hheap consuming [hheap] by
      (Entails.of_eq (show m.Heap c.physAvail c.slotsAvail = m.Heap pa1 sa1 by rw [hpa1_eq, hsa1_eq]))
    ipm goal apply by (h377 1#64)
    dsimp only [W0, P0, U0]; ipm frame!
  · have hrk63 : a.rootKey.length < 2 ^ 63 := by have := vrk.hle; have := vrk.hc63; omega
    have hrk_tn : (BitVec.ofNat 64 a.rootKey.length).toNat = a.rootKey.length := by
      simp [BitVec.toNat_ofNat]; omega
    v5_br_false (ofNat64_beq_zero_false hrk63 hr0)
    v5_auto_ops
    v5_call_shim
    v5_auto_steps
    v5_call_alloc m, c.physAvail, c.slotsAvail, hheap,
      (by
        simp only [hrk_tn]
        have hpn' : mallocPhysCost a.rootKey.length ≤ c.physAvail := by
          simp only [optAllocPhysCost, hr0, ↓reduceIte] at hpn_eq; omega
        have hsn' : mallocSlotsCost a.rootKey.length ≤ c.slotsAvail := by
          simp only [optAllocSlotsCost, hr0, ↓reduceIte] at hsn_eq; omega
        exact ⟨by omega, hrkMax hr0, by decide, by change 1 ≤ _; omega, hpn', hsn'⟩),
      dstRk, hdstRkP, hdstRkU, hdstRkBlk
    v5_auto_steps
    have hne0 : (dstRk == 0#64) = false := beq_false_of_ne hdstRkP.2.1
    v5_br_false hne0
    v5_auto_ops
    have hcrk_ne : cRk ≠ 0 := by have := vrk.hle; omega
    ipm have [hrkBs, [hrkTail, hrkBlk]] consuming [hrkB] by
      (show IteBuf m bRk a.rootKey cRk ⊢
          ptsTo bRk .full a.rootKey ∗ ptsToUninit (bRk + BitVec.ofNat 64 a.rootKey.length) (cRk - a.rootKey.length) ∗
            m.Block bRk cRk by
        dsimp only [IteBuf]; simp only [hcrk_ne, ↓reduceIte]; exact Entails.rfl)
    v5_call_memcpy a.rootKey, hdstRkU, hrkBs, hrk_tn.symm, hdstRkP.2.2.2.2,
      (by have := vrk.hbnd; have := vrk.hle; omega)
    ipm have hrkB consuming [hrkBs, hrkTail, hrkBlk] by
      (show ptsTo bRk .full a.rootKey ∗ ptsToUninit (bRk + BitVec.ofNat 64 a.rootKey.length) (cRk - a.rootKey.length) ∗
          m.Block bRk cRk ⊢ IteBuf m bRk a.rootKey cRk by
        dsimp only [IteBuf]; simp only [hcrk_ne, ↓reduceIte]; exact Entails.rfl)
    v5_auto_steps; v5_jump_fast
    set_option maxRecDepth 4096 in v5_reclaim [hg248 hu80] => hg248_736
    ipm have hdstRkBlk consuming [hdstRkBlk] by (Entails.of_eq (congrArg (m.Block dstRk) hrk_tn))
    have hrkC : (ptsTo dstRk .full a.rootKey ∗ m.Block dstRk a.rootKey.length) ⊢
        ClonedVecBuf m dstRk a.rootKey := by
      dsimp only [ClonedVecBuf]; simp only [hr0, ↓reduceIte]
      exact AtomSep.pure_sepConj_intro_left
        ⟨hdstRkP.2.1, by rw [← hrk_tn]; exact hdstRkP.2.2.2.2, hrk63⟩ Entails.rfl
    ipm have hrkC' consuming [hdstRkU, hdstRkBlk] by hrkC
    have hpa1_eq : c.physAvail - mallocPhysCost (BitVec.ofNat 64 a.rootKey.length).toNat = pa1 := by
      rw [hrk_tn]; simp [pa1, optAllocPhysCost, hr0]
    have hsa1_eq : c.slotsAvail - mallocSlotsCost (BitVec.ofNat 64 a.rootKey.length).toNat = sa1 := by
      rw [hrk_tn]; simp [sa1, optAllocSlotsCost, hr0]
    ipm have hheap consuming [hheap] by
      (Entails.of_eq (show m.Heap (c.physAvail - mallocPhysCost (BitVec.ofNat 64 a.rootKey.length).toNat)
          (c.slotsAvail - mallocSlotsCost (BitVec.ofNat 64 a.rootKey.length).toNat) = m.Heap pa1 sa1 by
        rw [hpa1_eq, hsa1_eq]))
    ipm goal apply by (h377 dstRk)
    dsimp only [W0, P0, U0]; ipm frame!

private theorem val_eq_i64_of_ty {v : ProofLib.V4.Val} (h : v.ty = .int .w64) :
    ∃ x : BitVec 64, v = .int .w64 x := by
  cases v with
  | int w x =>
    cases (by simpa [ProofLib.V4.Val.ty] using h : w = .w64)
    exact ⟨x, rfl⟩
  | _ => simp [ProofLib.V4.Val.ty] at h

private theorem arm2_b116_check (v : V1State.Chunked.HeaderSent) (encCap dCap x25 : BitVec 64)
    (pb176 u80 enc48 dec32 : List (BitVec 8)) (ucHeap : SepProp)
    (hpb : c.pb.innerState = some (.headerSent v))
    (hpa_ge : statesFromPbPhysNeed c.deps c.pb ≤ c.physAvail)
    (hsa_ge : statesFromPbSlotsNeed c.deps c.pb ≤ c.slotsAvail)
    (hdecOk : match v.receivingCt1 with | none => True | some d => d.ptsNeeded = 0x1e0#32)
    (h80 : u80.length = 80) (h48 : enc48.length = 48) (h32 : dec32.length = 32)
    (hpb176_def : u80 ++ leBytes64 encCap ++ enc48 ++ leBytes64 dCap ++ dec32 = pb176)
    (hucS : Arm2UcSpec m v u80 ucHeap) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb176 ∗
      ptsToUninit (c.pbPtr + 0xb8#64) 0x28 ∗ m.Heap c.physAvail c.slotsAvail ∗ ucHeap ∗
      OptEncHeap m.Block v.sendingEk encCap enc48 ∗ OptDecHeap m.Block v.receivingCt1 dCap dec32 ∗
      ptsToUninit c.a0 904 ∗ P0 c.a0 904 u80 ∗ W0 c.a0 984 encCap ∗ P0 c.a0 992 enc48 ∗
      U0 c.a0 1040 8 ∗ P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 1232 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 116 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 x25,
        .int .w64 c.pbPtr, .int .w64 (c.allocaBase 0 + 1408#64), .int .w64 dCap] := by
  dsimp only [W0, P0, U0]
  ipm enter as [pers hctx, [h8, [hsretI, [hpb0, [hpb176P, [hpbHi, [hheap, [hucH, [hencH, [hdecH,
    [hg0, [hu80, [heCap, [he48, [hg1040, [hd32, [hg1080, ha1]]]]]]]]]]]]]]]]]
  have h176 : pb176.length = 176 := by rw [← hpb176_def]; simp [h80, h48, h32]
  v5_auto_ops
  cases huc : v.uc with
  | none =>
    simp only [Arm2UcSpec, huc] at hucS; rcases hucS with ⟨hnic, rfl⟩
    ipm have pure _hT consuming [hucH] by (Entails.of_eq (AtomSep.pure_true).symm)
    rw [hnic]; v5_br_t
    v5_step_jmp
    v5_reclaim [hpb0 hpb176P hpbHi] => hpbAll
    v5_reclaim [hg0 hu80] => hg0_984
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
        huc, Bind.bind, Except.bind, Functor.map, Except.map]
      cases hdc : v.receivingCt1 with
      | none => rfl
      | some d => simp [hdc] at hdecOk; simp [hdecOk, CIPHERTEXT1_SIZE]
    rcases val_eq_i64_of_ty ‹_› with ⟨x26, rfl⟩
    ipm goal apply by (arm2_err_184 c v encCap dCap 0#64 x25 x26 enc48 dec32 .stateDecode c.physAvail c.slotsAvail
      ⟨herr_pb, Nat.sub_le _ _, Nat.sub_le _ _⟩ h48 h32 (Or.inl ⟨rfl, rfl⟩))
    dsimp only [StatesV5Ctx.base, W0, P0, U0]; ipm frame!
  | some u =>
    simp only [Arm2UcSpec, huc] at hucS
    rcases hucS with ⟨cDk, bDk, aH, vdk, hcDk, hbDk, hlDk, hep, hauS, rfl⟩
    ipm have [haH, hdkB] from hyp hucH
    have hne_cDk : (word64OfBytesLE (readSlice u80 0 8) 0 + 1#64 == 0#64) = false := by
      rw [hcDk]; apply beq_false_of_ne
      intro h; have ht := congrArg BitVec.toNat h; have := vdk.hc63
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht
      change (cDk % 2 ^ 64 + 1) % 2 ^ 64 = 0 at ht; omega
    v5_br_false hne_cDk
    v5_split_u hg0, c.a0, [152, 8, 56, 8, 16, 8, 656] =>
      [hg0a, [h152u, [hg160, [h216u, [hg224, [h240u, hg248]]]]]]
    v5_auto_ops
    rw [hcDk, hlDk, hbDk]
    by_cases hdk2400 : u.dk.length = 2400
    · have hne2400 : (BitVec.ofNat 64 u.dk.length != 2400#64) = false := by
        rw [hdk2400]; rfl
      v5_br_false hne2400
      v5_auto_ops
      rw [readSlice_u80_auth u80 0 (by decide)]
      cases hau : u.auth with
      | none =>
        simp only [OptAuthFlatSpec, hau] at hauS; rcases hauS with ⟨haNic, rfl⟩
        ipm have pure _hT consuming [haH] by (Entails.of_eq (AtomSep.pure_true).symm)
        rw [haNic]; v5_br_t
        v5_reclaim [hpb0 hpb176P hpbHi] => hpbAll
        v5_reclaim [hg0a h152u hg160] => hg0_216
        v5_reclaim [hg248 hu80] => hg248_736
        have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
            huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.from_pb,
            hdk2400, DECAPSULATION_KEY_SIZE, hau, Bind.bind, Except.bind, Functor.map, Except.map]
          cases hdc : v.receivingCt1 with
          | none => rfl
          | some d => simp [hdc] at hdecOk; simp [hdecOk, CIPHERTEXT1_SIZE]
        ipm goal apply by (arm2_b205_err c v u bDk encCap dCap _ _ cDk enc48 dec32 herr_pb vdk h48 h32)
        dsimp only [StatesV5Ctx.base, W0, P0, U0]; ipm frame!
      | some a =>
        simp only [OptAuthFlatSpec, hau] at hauS
        rcases hauS with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hcRk, hbRk, hlRk, hcMk, hbMk, hlMk, rfl⟩
        ipm have [hrkB, hmkB] from hyp haH
        rw [readSlice_u80_auth u80 8 (by decide), readSlice_u80_auth u80 24 (by decide),
          readSlice_u80_auth u80 32 (by decide), hcRk, hbRk, hcMk, hbMk]
        have hne_rk : (BitVec.ofNat 64 cRk + 1#64 == 0#64) = false := by
          apply beq_false_of_ne
          intro h; have ht := congrArg BitVec.toNat h; have := vrk.hc63
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht
          change (cRk % 2 ^ 64 + 1) % 2 ^ 64 = 0 at ht; omega
        v5_br_false hne_rk
        have h119 := arm2_b119_clone c v u a bRk bMk bDk encCap dCap cRk cMk cDk
          pb176 u80 enc48 dec32 hpb hpa_ge hsa_ge huc hdk2400 hau hdecOk vrk vmk vdk
          h80 h48 h32 hpb176_def hlRk hlMk hep
        rw [show c.a0 + 1400#64 = c.allocaBase 0 + 1408#64 by dsimp only [StatesV5Ctx.a0]; bv_omega] at h119
        ipm goal apply by h119
        dsimp only [W0, P0, U0]; ipm frame!
    · have hne2400 : (BitVec.ofNat 64 u.dk.length != 2400#64) = true := by
        apply bne_iff_ne.mpr
        intro h; have ht := congrArg BitVec.toNat h; have := vdk.hle; have := vdk.hc63
        simp only [BitVec.toNat_ofNat] at ht
        change u.dk.length % 2 ^ 64 = 2400 at ht; omega
      v5_br_true hne2400
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
          huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.from_pb,
          hdk2400, DECAPSULATION_KEY_SIZE, Bind.bind, Except.bind, Functor.map, Except.map]
        cases hdc : v.receivingCt1 with
        | none => rfl
        | some d => simp [hdc] at hdecOk; simp [hdecOk, CIPHERTEXT1_SIZE]
      v5_auto_ops
      rw [readSlice_u80_auth u80 0 (by decide)]
      cases hau : u.auth with
      | none =>
        simp only [OptAuthFlatSpec, hau] at hauS; rcases hauS with ⟨haNic, rfl⟩
        ipm have pure _hT consuming [haH] by (Entails.of_eq (AtomSep.pure_true).symm)
        rw [haNic]; v5_br_t
        v5_reclaim [hpb0 hpb176P hpbHi] => hpbAll
        v5_reclaim [hg0a h152u hg160] => hg0_216
        v5_reclaim [hg248 hu80] => hg248_736
        ipm goal apply by (arm2_b205_err c v u bDk encCap dCap _ _ cDk enc48 dec32 herr_pb vdk h48 h32)
        dsimp only [StatesV5Ctx.base, W0, P0, U0]; ipm frame!
      | some a =>
        simp only [OptAuthFlatSpec, hau] at hauS
        rcases hauS with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hcRk, hbRk, _, hcMk, hbMk, _, rfl⟩
        ipm have [hrkB, hmkB] from hyp haH
        rw [readSlice_u80_auth u80 8 (by decide), readSlice_u80_auth u80 24 (by decide),
          readSlice_u80_auth u80 32 (by decide), hcRk, hbRk, hcMk, hbMk]
        have hne_rk : (BitVec.ofNat 64 cRk + 1#64 == 0#64) = false := by
          apply beq_false_of_ne
          intro h; have ht := congrArg BitVec.toNat h; have := vrk.hc63
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht
          change (cRk % 2 ^ 64 + 1) % 2 ^ 64 = 0 at ht; omega
        v5_br_false hne_rk
        v5_auto_ops
        v5_opt_dealloc_ite m, bRk, a.rootKey, cRk, vrk, c.physAvail, c.slotsAvail, hrkB, hheap => (
          v5_auto_ops
          v5_opt_dealloc_ite m, bMk, a.macKey, cMk, vmk, c.physAvail, c.slotsAvail, hmkB, hheap => (
            v5_reclaim [hpb0 hpb176P hpbHi] => hpbAll
            v5_reclaim [hg0a h152u hg160] => hg0_216
            v5_reclaim [hg248 hu80] => hg248_736
            ipm goal apply by (arm2_b205_err c v u bDk encCap dCap _ _ cDk enc48 dec32 herr_pb vdk h48 h32)
            dsimp only [StatesV5Ctx.base, W0, P0, U0]; ipm frame!))

private theorem wp_arm2_headerSent (v : V1State.Chunked.HeaderSent)
    (tail : List (BitVec 8)) (htail_len : tail.length = 40)
    (hpb : c.pb.innerState = some (.headerSent v))
    (hpa_ge : statesFromPbPhysNeed c.deps c.pb ≤ c.physAvail)
    (hsa_ge : statesFromPbSlotsNeed c.deps c.pb ≤ c.slotsAvail) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsTo c.pbPtr .full (leBytes64 0x8000000000000002#64) ∗
      ChunkedHeaderSentPBOwn m.Block (c.pbPtr + 8#64) .full v ∗
      ptsTo (c.pbPtr + 0xb8#64) .full tail ∗ m.Heap c.physAvail c.slotsAvail ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 25 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (c.allocaBase 0 + 592#64), .int .w64 c.pbPtr,
        .int .w64 (c.allocaBase 0 + 1408#64)] := by
  ipm enter as [pers hctx, [h8, [hsretI, [hpb0, [hcs, [hpbHi, [hheap, [ha0, ha1]]]]]]]]
  dsimp only [ChunkedHeaderSentPBOwn]
  ipm have [pure _hb176, [hucPB, [hencPB, hdecPB]]] from hyp hcs
  ipm have ⟨pure u80, pure ucHeap, pure hucP, [hu80P, hucH]⟩ consuming [hucPB] by
    (arm2_flatten_uc m c.pbPtr v)
  rcases hucP with ⟨h80, hucS⟩
  ipm have ⟨pure encCap, pure enc48, pure h48, [heCapP, [he48P, hencH]]⟩ consuming [hencPB] by
    (unpack_optPolyEncPB m.Block ((c.pbPtr + 8#64) + 0x50#64) v.sendingEk)
  ipm have ⟨pure dCap, pure dec32, pure h32, [hdCapP, [hd32P, hdecH]]⟩ consuming [hdecPB] by
    (unpack_optPolyDecPB m.Block ((c.pbPtr + 8#64) + 0x88#64) v.receivingCt1)
  dsimp only [ptsToU64]
  have hmPb : (ptsTo (c.pbPtr + 8#64) .full u80 ∗
      ptsTo ((c.pbPtr + 8#64) + 0x50#64) .full (leBytes64 encCap) ∗
      ptsTo (((c.pbPtr + 8#64) + 0x50#64) + 8#64) .full enc48 ∗
      ptsTo ((c.pbPtr + 8#64) + 0x88#64) .full (leBytes64 dCap) ∗
      ptsTo (((c.pbPtr + 8#64) + 0x88#64) + 8#64) .full dec32) =
      ptsTo (c.pbPtr + 8#64) .full (u80 ++ leBytes64 encCap ++ enc48 ++ leBytes64 dCap ++ dec32) := by
    simp only [List.append_assoc]
    rw [ptsTo_append (by simp [h80, h48.2, h32.2]), ptsTo_append (by simp [h48.2, h32.2]),
      ptsTo_append (by simp [h48.2, h32.2]), ptsTo_append (by simp [h32.2]),
      h80, leBytes64_length, h48.2, leBytes64_length]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  ipm have hpb176P consuming [hu80P, heCapP, he48P, hdCapP, hd32P] by (Entails.of_eq hmPb)
  generalize hpb176_def : u80 ++ leBytes64 encCap ++ enc48 ++ leBytes64 dCap ++ dec32 = pb176
  have h176 : pb176.length = 176 := by rw [← hpb176_def]; simp [h80, h48.2, h32.2]
  v5_split_u ha0, c.a0, [904, 96, 80, 1232] => [hg0, [h904a, [h1000a, hg1080]]]
  v5_split_uo h904a, c.a0, 904, [16, 16, 16, 16, 16, 16] =>
    [h904u, [h920u, [h936u, [h952u, [h968u, h984u]]]]]
  v5_split_uo h1000a, c.a0, 1000, [16, 16, 16, 16, 16] =>
    [h1000u, [h1016u, [h1032u, [h1048u, h1064u]]]]
  set_option maxRecDepth 4096 in v5_auto_ops
  have hm11 := merge_11x16_v2 (c.a0 + 904#64) pb176 h176
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm11
  ipm have h904_176 consuming [h904u, h920u, h936u, h952u, h968u, h984u,
    h1000u, h1016u, h1032u, h1048u, h1064u] by hm11
  have hsp904 : ptsTo (c.a0 + 904#64) .full pb176 =
      (P0 c.a0 904 u80 ∗ W0 c.a0 984 encCap ∗ P0 c.a0 992 enc48 ∗ W0 c.a0 1040 dCap ∗ P0 c.a0 1048 dec32) := by
    rw [← hpb176_def]; simp only [List.append_assoc]
    rw [ptsTo_append (by simp [h80, h48.2, h32.2]), ptsTo_append (by simp [h48.2, h32.2]),
      ptsTo_append (by simp [h48.2, h32.2]), ptsTo_append (by simp [h32.2]),
      h80, leBytes64_length, h48.2, leBytes64_length]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, P0, W0]
  ipm have [hu80, [heCap, [he48, [hdCap, hd32]]]] consuming [h904_176] by (Entails.of_eq hsp904)
  dsimp only [P0, W0]
  have hdCap_eq : word64OfBytesLE (readSlice (leBytes128 (word128OfBytesLE (readSlice pb176 128 16) 0)) 8 8) 0 = dCap := by
    rw [leBytes128_word128_readSlice16 pb176 128 (by omega)]
    have hr : readSlice (readSlice pb176 128 16) 8 8 = readSlice pb176 136 8 := by
      unfold readSlice; rw [List.drop_take, List.drop_drop, List.take_take]; rfl
    rw [hr, ← hpb176_def, show u80 ++ leBytes64 encCap ++ enc48 ++ leBytes64 dCap ++ dec32 =
      (u80 ++ leBytes64 encCap ++ enc48) ++ (leBytes64 dCap ++ dec32) by simp [List.append_assoc],
      readSlice_append_right (by simp [h80, h48.2]),
      show (u80 ++ leBytes64 encCap ++ enc48).length = 136 by simp [h80, h48.2], Nat.sub_self]
    exact word64_readSlice_0_leBytes64 _ _
  cases hdec_c : v.receivingCt1 with
  | none =>
    dsimp only [OptDecHeap]
    ipm have pure hdNone consuming [hdecH] by Entails.rfl
    have hbr_t : (word64OfBytesLE (readSlice (leBytes128 (word128OfBytesLE (readSlice pb176 128 16) 0)) 8 8) 0 +
        1#64 == 0#64) = true := by rw [hdCap_eq, hdNone]; rfl
    v5_br_true hbr_t
    v5_reclaim [hdCap] => hg1040
    v5_reclaim [hpb0] => hpb0
    v5_reclaim [hpbHi] => hpbHi
    have h116 := arm2_b116_check c v encCap vecNoneNicheWord (c.allocaBase 0 + 592#64) pb176 u80 enc48 dec32
      ucHeap hpb hpa_ge hsa_ge (by simp [hdec_c]) h80 h48.2 h32.2 (by rw [← hdNone]; exact hpb176_def) hucS
    rw [← hdNone, ← hdCap_eq] at h116
    ipm goal apply by h116
    dsimp only [W0, P0, U0]
    ipm have hdecH' by (show emp ⊢ OptDecHeap m.Block v.receivingCt1
        (word64OfBytesLE (readSlice (leBytes128 (word128OfBytesLE (readSlice pb176 128 16) 0)) 8 8) 0) dec32 by
      rw [hdec_c, hdCap_eq]; dsimp only [OptDecHeap]; exact AtomSep.pure_intro hdNone)
    ipm frame!
  | some d =>
    ipm have ⟨pure capD, pure bufD, pure hdP, hnest⟩ consuming [hdecH] by
      (unpack_optDecHeap_some m d dCap dec32)
    rcases hdP with ⟨hc59, _, _, rfl, _, _, hpts_sl, ht25⟩
    have hne_capD : (word64OfBytesLE (readSlice (leBytes128 (word128OfBytesLE (readSlice pb176 128 16) 0)) 8 8) 0 +
        1#64 == 0#64) = false := by
      rw [hdCap_eq]; apply beq_false_of_ne
      intro h; have ht := congrArg BitVec.toNat h
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht
      change (capD % 2 ^ 64 + 1) % 2 ^ 64 = 0 at ht; omega
    v5_br_false hne_capD
    v5_reclaim [hdCap] => hg1040
    v5_reclaim [hpb0] => hpb0
    v5_reclaim [hpbHi] => hpbHi
    have h32_len : dec32.length = 32 := h32.2
    v5_auto_ops
    have hpts_eq : word32OfBytesLE (readSlice dec32 16 4) 0 = d.ptsNeeded := by
      rw [hpts_sl]; exact AtomSep.Pure.word32OfBytesLE_leBytes32 _
    ipm have hdecH consuming [hnest] by (v2_pack_optDecHeap_some m d capD bufD dec32 hc59 ht25)
    ipm have hdecH consuming [hdecH] by
      (Entails.of_eq (show OptDecHeap m.Block (some d) (BitVec.ofNat 64 capD) dec32 =
          OptDecHeap m.Block v.receivingCt1 (BitVec.ofNat 64 capD) dec32 by rw [hdec_c]))
    by_cases hpts1e0 : d.ptsNeeded = 0x1e0#32
    · have hbr_eq : (word32OfBytesLE (readSlice dec32 16 4) 0 == 480#32) = true := by
        rw [hpts_eq, hpts1e0]; rfl
      v5_br_true hbr_eq
      have h116 := arm2_b116_check c v encCap (BitVec.ofNat 64 capD) (c.allocaBase 0 + 592#64)
        pb176 u80 enc48 dec32 ucHeap hpb hpa_ge hsa_ge (by simp [hdec_c, hpts1e0]) h80 h48.2 h32.2 hpb176_def hucS
      rw [← hdCap_eq] at h116
      ipm goal apply by h116
      dsimp only [W0, P0, U0]
      ipm have hdecH' consuming [hdecH] by
        (Entails.of_eq (show OptDecHeap m.Block v.receivingCt1 (BitVec.ofNat 64 capD) dec32 =
            OptDecHeap m.Block v.receivingCt1
              (word64OfBytesLE (readSlice (leBytes128 (word128OfBytesLE (readSlice pb176 128 16) 0)) 8 8) 0) dec32 by
          rw [hdCap_eq]))
      ipm frame!
    · have hbr_ne : (word32OfBytesLE (readSlice dec32 16 4) 0 == 480#32) = false := by
        rw [hpts_eq]; exact beq_false_of_ne hpts1e0
      v5_br_false hbr_ne
      v5_reclaim [hpb0 hpb176P hpbHi] => hpbAll
      have hptsNe : d.ptsNeeded.toNat ≠ 480 := fun h => hpts1e0 (BitVec.eq_of_toNat_eq (by simpa using h))
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .msgDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
          hdec_c, CIPHERTEXT1_SIZE, hptsNe, Bind.bind, Except.bind, Functor.map, Except.map]
      let dCapW := word64OfBytesLE (readSlice (leBytes128 (word128OfBytesLE (readSlice pb176 128 16) 0)) 8 8) 0
      have hdCapW : dCapW = BitVec.ofNat 64 capD := hdCap_eq
      have h35 : ∀ (v26 : ProofLib.V4.Val), v26.ty = .int .w64 →
          (c.base c.physAvail c.slotsAvail ∗ OptEncHeap m.Block v.sendingEk encCap enc48 ∗
            OptDecHeap m.Block v.receivingCt1 (BitVec.ofNat 64 capD) dec32 ∗
            ptsToUninit c.a0 984 ∗ W0 c.a0 984 encCap ∗ P0 c.a0 992 enc48 ∗
            U0 c.a0 1040 8 ∗ P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 1232 ∗ ptsToUninit c.a1 8) ⊢
          SWP c 35 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 592#64),
            .int .w64 dCapW, v26] := by
        intro v26 hv26
        rcases val_eq_i64_of_ty hv26 with ⟨x26', rfl⟩
        rw [hdCapW]
        dsimp only [StatesV5Ctx.base, W0, P0, U0]
        ipm enter as [[pers hctx', [h8', [hsretI', [hpbAll', hheap']]]],
          [hencH', [hdecH', [hg0', [heCap', [he48', [hg1040', [hd32', [hg1080', ha1']]]]]]]]]
        v5_step_jmp
        ipm goal apply by (arm2_err_184 c v encCap (BitVec.ofNat 64 capD) 2#64 _ _ enc48 dec32 .msgDecode
          c.physAvail c.slotsAvail ⟨herr_pb, Nat.sub_le _ _, Nat.sub_le _ _⟩ h48.2 h32.2 (Or.inr ⟨rfl, rfl⟩))
        dsimp only [StatesV5Ctx.base, W0, P0, U0]; ipm frame!
      v5_auto_ops
      cases huc : v.uc with
      | none =>
        simp only [Arm2UcSpec, huc] at hucS; rcases hucS with ⟨hnic, rfl⟩
        ipm have pure _hT consuming [hucH] by (Entails.of_eq (AtomSep.pure_true).symm)
        rw [hnic]; v5_br_t
        v5_reclaim [hg0 hu80] => hg0_984
        ipm goal apply by (h35 _ ‹_›)
        dsimp only [StatesV5Ctx.base, W0, P0, U0]; ipm frame!
      | some u =>
        simp only [Arm2UcSpec, huc] at hucS
        rcases hucS with ⟨cDk, bDk, aH, vdk, hcDk, hbDk, _, _, hauS, rfl⟩
        ipm have [haH, hdkB] from hyp hucH
        have hne_cDk : (word64OfBytesLE (readSlice u80 0 8) 0 + 1#64 == 0#64) = false := by
          rw [hcDk]; apply beq_false_of_ne
          intro h; have ht := congrArg BitVec.toNat h; have := vdk.hc63
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht
          change (cDk % 2 ^ 64 + 1) % 2 ^ 64 = 0 at ht; omega
        v5_br_false hne_cDk
        have h33 : ∀ (v26 : ProofLib.V4.Val), v26.ty = .int .w64 →
            (c.base c.physAvail c.slotsAvail ∗ IteBuf m bDk u.dk cDk ∗
              OptEncHeap m.Block v.sendingEk encCap enc48 ∗
              OptDecHeap m.Block v.receivingCt1 (BitVec.ofNat 64 capD) dec32 ∗
              ptsToUninit c.a0 904 ∗ P0 c.a0 904 u80 ∗ W0 c.a0 984 encCap ∗ P0 c.a0 992 enc48 ∗
              U0 c.a0 1040 8 ∗ P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 1232 ∗ ptsToUninit c.a1 8) ⊢
            SWP c 33 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 592#64),
              .int .w64 dCapW, .int .w64 (BitVec.ofNat 64 cDk), v26] := by
          intro v26 hv26
          dsimp only [StatesV5Ctx.base, W0, P0, U0]
          ipm enter as [[pers hctx', [h8', [hsretI', [hpbAll', hheap']]]],
            [hdkB', [hencH', [hdecH', [hg0', [hu80', [heCap', [he48', [hg1040', [hd32', [hg1080', ha1']]]]]]]]]]]
          v5_auto_ops
          by_cases hc : cDk = 0
          · ipm have pure _hT consuming [hdkB'] by
              ((show IteBuf m bDk u.dk cDk ⊢ emp by dsimp only [IteBuf]; simp only [hc, ↓reduceIte]; exact Entails.rfl).trans
                (Entails.of_eq (AtomSep.pure_true).symm))
            v5_br_true (ofNat64_beq_zero_true hc)
            v5_reclaim [hg0' hu80'] => hg0_984
            ipm goal apply by (h35 _ hv26); dsimp only [StatesV5Ctx.base, W0, P0, U0]; ipm frame!
          · v5_br_false (ofNat64_beq_zero_false vdk.hc63 hc)
            v5_auto_ops
            rw [hbDk]
            ipm goal apply by (wpOps_call_ipm (sym := 5) (cc := 4)
              (spec := StatesFromPbV2Defs.deallocV5Spec m bDk cDk c.physAvail c.slotsAvail)
              ⟨bDk, cDk, c.physAvail, c.slotsAvail, rfl⟩)
            ipm goal split left [hdkB', hheap']
            · dsimp only [StatesFromPbV2Defs.deallocV5Spec, StatesFromPbV2Defs.v5A64, ProofLib.V4.envGetList,
                ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Option.getD_some, ProofLib.V4.Val.as64]
              ipm update [hu, hblk] consuming [hdkB'] by
                ((iteBuf_to_uninit m bDk u.dk cDk vdk).trans (AtomSep.bupd_mono (ite_emp_ne_zero hc)))
              ipm goal apply by (AtomSep.bupd_intro _)
              ipm goal split left []
              · ipm goal pure; exact ⟨by bv_omega, vdk.hne⟩
              · ipm frame!
            ipm intro pure _rets, _hPost
            dsimp only [StatesFromPbV2Defs.deallocV5Spec]
            ipm have [pure _hrets, hheap'] from hyp _hPost; subst _hrets
            dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
            v5_auto_steps; v5_jump_fast
            v5_reclaim [hg0' hu80'] => hg0_984
            ipm goal apply by (h35 _ ‹_›); dsimp only [StatesV5Ctx.base, W0, P0, U0]; ipm frame!
        v5_auto_ops
        rw [hcDk, readSlice_u80_auth u80 0 (by decide)]
        cases hau : u.auth with
        | none =>
          simp only [OptAuthFlatSpec, hau] at hauS; rcases hauS with ⟨haNic, rfl⟩
          ipm have pure _hT consuming [haH] by (Entails.of_eq (AtomSep.pure_true).symm)
          rw [haNic]; v5_br_t
          ipm goal apply by (h33 _ ‹_›)
          dsimp only [StatesV5Ctx.base, W0, P0, U0]; ipm frame!
        | some a =>
          simp only [OptAuthFlatSpec, hau] at hauS
          rcases hauS with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hcRk, hbRk, _, hcMk, hbMk, _, rfl⟩
          ipm have [hrkB, hmkB] from hyp haH
          have hne_rk : (BitVec.ofNat 64 cRk + 1#64 == 0#64) = false := by
            apply beq_false_of_ne
            intro h; have ht := congrArg BitVec.toNat h; have := vrk.hc63
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht
            change (cRk % 2 ^ 64 + 1) % 2 ^ 64 = 0 at ht; omega
          rw [hcRk]; v5_br_false hne_rk
          have h31 : ∀ (v26 : ProofLib.V4.Val), v26.ty = .int .w64 →
              (c.base c.physAvail c.slotsAvail ∗ IteBuf m bMk a.macKey cMk ∗ IteBuf m bDk u.dk cDk ∗
                OptEncHeap m.Block v.sendingEk encCap enc48 ∗
                OptDecHeap m.Block v.receivingCt1 (BitVec.ofNat 64 capD) dec32 ∗
                ptsToUninit c.a0 904 ∗ P0 c.a0 904 u80 ∗ W0 c.a0 984 encCap ∗ P0 c.a0 992 enc48 ∗
                U0 c.a0 1040 8 ∗ P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 1232 ∗ ptsToUninit c.a1 8) ⊢
              SWP c 31 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 592#64),
                .int .w64 dCapW, .int .w64 (BitVec.ofNat 64 cDk), v26] := by
            intro v26 hv26
            dsimp only [StatesV5Ctx.base, W0, P0, U0]
            ipm enter as [[pers hctx', [h8', [hsretI', [hpbAll', hheap']]]],
              [hmkB', [hdkB', [hencH', [hdecH', [hg0', [hu80', [heCap', [he48', [hg1040', [hd32', [hg1080', ha1']]]]]]]]]]]]
            v5_auto_ops
            rw [readSlice_u80_auth u80 24 (by decide), hcMk]
            by_cases hc : cMk = 0
            · ipm have pure _hT consuming [hmkB'] by
                ((show IteBuf m bMk a.macKey cMk ⊢ emp by dsimp only [IteBuf]; simp only [hc, ↓reduceIte]; exact Entails.rfl).trans
                  (Entails.of_eq (AtomSep.pure_true).symm))
              v5_br_true (ofNat64_beq_zero_true hc)
              ipm goal apply by (h33 _ hv26); dsimp only [StatesV5Ctx.base, W0, P0, U0]; ipm frame!
            · v5_br_false (ofNat64_beq_zero_false vmk.hc63 hc)
              v5_auto_ops
              rw [readSlice_u80_auth u80 32 (by decide), hbMk]
              ipm goal apply by (wpOps_call_ipm (sym := 5) (cc := 4)
                (spec := StatesFromPbV2Defs.deallocV5Spec m bMk cMk c.physAvail c.slotsAvail)
                ⟨bMk, cMk, c.physAvail, c.slotsAvail, rfl⟩)
              ipm goal split left [hmkB', hheap']
              · dsimp only [StatesFromPbV2Defs.deallocV5Spec, StatesFromPbV2Defs.v5A64, ProofLib.V4.envGetList,
                  ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                  Option.getD_some, ProofLib.V4.Val.as64]
                ipm update [hu, hblk] consuming [hmkB'] by
                  ((iteBuf_to_uninit m bMk a.macKey cMk vmk).trans (AtomSep.bupd_mono (ite_emp_ne_zero hc)))
                ipm goal apply by (AtomSep.bupd_intro _)
                ipm goal split left []
                · ipm goal pure; exact ⟨by bv_omega, vmk.hne⟩
                · ipm frame!
              ipm intro pure _rets, _hPost
              dsimp only [StatesFromPbV2Defs.deallocV5Spec]
              ipm have [pure _hrets, hheap'] from hyp _hPost; subst _hrets
              dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
              v5_auto_steps; v5_jump_fast
              ipm goal apply by (h33 _ ‹_›); dsimp only [StatesV5Ctx.base, W0, P0, U0]; ipm frame!
          v5_auto_ops
          by_cases hc : cRk = 0
          · ipm have pure _hT consuming [hrkB] by
              ((show IteBuf m bRk a.rootKey cRk ⊢ emp by dsimp only [IteBuf]; simp only [hc, ↓reduceIte]; exact Entails.rfl).trans
                (Entails.of_eq (AtomSep.pure_true).symm))
            v5_br_true (ofNat64_beq_zero_true hc)
            ipm goal apply by (h31 _ ‹_›)
            dsimp only [StatesV5Ctx.base, W0, P0, U0]; ipm frame!
          · v5_br_false (ofNat64_beq_zero_false vrk.hc63 hc)
            v5_auto_ops
            rw [readSlice_u80_auth u80 8 (by decide), hbRk]
            ipm goal apply by (wpOps_call_ipm (sym := 5) (cc := 4)
              (spec := StatesFromPbV2Defs.deallocV5Spec m bRk cRk c.physAvail c.slotsAvail)
              ⟨bRk, cRk, c.physAvail, c.slotsAvail, rfl⟩)
            ipm goal split left [hrkB, hheap]
            · dsimp only [StatesFromPbV2Defs.deallocV5Spec, StatesFromPbV2Defs.v5A64, ProofLib.V4.envGetList,
                ProofLib.V4.envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Option.getD_some, ProofLib.V4.Val.as64]
              ipm update [hu, hblk] consuming [hrkB] by
                ((iteBuf_to_uninit m bRk a.rootKey cRk vrk).trans (AtomSep.bupd_mono (ite_emp_ne_zero hc)))
              ipm goal apply by (AtomSep.bupd_intro _)
              ipm goal split left []
              · ipm goal pure; exact ⟨by bv_omega, vrk.hne⟩
              · ipm frame!
            ipm intro pure _rets, _hPost
            dsimp only [StatesFromPbV2Defs.deallocV5Spec]
            ipm have [pure _hrets, hheap] from hyp _hPost; subst _hrets
            dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
            v5_auto_steps; v5_jump_fast
            ipm goal apply by (h31 _ ‹_›)
            dsimp only [StatesV5Ctx.base, W0, P0, U0]; ipm frame!

end Arm2

/-- Public ProofLib V5 theorem for Arm 2 (`HeaderSent`, entry block `B25`). -/
public theorem states_from_pb_arm2_ok {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (hpl : SpqrStatesFromPbPlacement pl)
    (pbPtr sretPtr : BitVec 64) (pb : V1State) (v : V1State.Chunked.HeaderSent)
    (physAvail slotsAvail : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl)
    (hpb : pb.innerState = some (.headerSent v)) :
    AbiCallOk onExit (pl.atomAddr statesFromPbAtom.id) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
        (StatesFromPbCommon.statesFromPbStackNeed deps)) := by
  refine spqr_v5_run m deps hpl pbPtr sretPtr pb physAvail slotsAvail hmax_or hctx ?_
  intro c x1 x2 x3 x4 x5 x6 v0 v1 v2 v3 v4 hcPb
  have hro : ctx ⊢ AtomSep.ObjLink.RODataAtomLoaded StatesFromPbBase.statesFromPbJtAtom pl :=
    hctx.trans (by
      dsimp only [SpqrStatesFromPbCodeCtx]
      ipm enter as [_h1, [_h2, [_h3, hjt]]]; ipm goal exact hjt)
  dsimp only [V1StatePBOwn]; rw [hcPb, hpb]
  ipm enter as [pers hctx', [h8, [ha0, [ha1, [hsretI, [⟨pure tail, [pure hpbB, [hdisc, [hcs, hpadP]]]⟩, hheap]]]]]]
  dsimp only [ptsToU64]
  let P : SepProp :=
    ctx ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ChunkedHeaderSentPBOwn m.Block (c.pbPtr + 8#64) .full v ∗
      ptsTo (c.pbPtr + 184#64) .full tail ∗ m.Heap c.physAvail c.slotsAvail
  ipm goal apply by (wp_entry_b0_to_b2 c x1 x2 x3 x4 x5 x6 v0 v1 v2 v3 v4 0x8000000000000002#64 P
    (by decide) ?_)
  · dsimp only [P, ptsToU64]; rw [hcPb]; ipm frame!
  · dsimp only [P, ptsToU64]
    ipm enter as [h8', [hdisc', [pers hctx'', [ha0', [ha1', [hsretI', [hcs', [hpadP', hheap']]]]]]]]
    let P2 : SepProp :=
      ptsToUninit (c.allocaBase 0) 8 ∗ ptsTo c.pbPtr .full (leBytes64 0x8000000000000002#64) ∗
        ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        ChunkedHeaderSentPBOwn m.Block (c.pbPtr + 8#64) .full v ∗
        ptsTo (c.pbPtr + 184#64) .full tail ∗ m.Heap c.physAvail c.slotsAvail
    ipm goal apply by (wp_entry_b2_arm c hro x1 x2 x3 x4 x5 x6 v3 v4 2 (by decide) 25
      [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (c.allocaBase 0 + 592#64), .int .w64 c.pbPtr,
        .int .w64 (c.allocaBase 0 + 1408#64)] P2
      ⟨rfl, rfl⟩ ?_)
    · dsimp only [P2]; ipm frame!
    · dsimp only [P2]
      ipm enter as [pers hctx''', [h8'', [hdisc'', [ha0'', [ha1'', [hsretI'', [hcs'', [hpadP'', hheap'']]]]]]]]
      ipm goal apply by (wp_arm2_headerSent c v tail hpbB.2 (by rw [hcPb]; exact hpb) c.hphys c.hslots)
      ipm frame!

end LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group5
