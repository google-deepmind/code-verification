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
import LibsignalBinary.Proofs.Spqr.StatesFromPbOk
import LibsignalBinary.Proofs.Spqr.StatesFromPbPack
import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc
import LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunkedCt
import LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs
import LibsignalBinary.Proofs.Common.FastSep
meta import Lean

/-!
# SPQR v1.6.0 `States::from_pb` V5 Group 6: Arm 7 (`Ct1Sampled`)

Proves the `AbiCallOk` contract on `spqrStatesFromPb_l1` / `spqrStatesFromPb_l2` for Arm 7
(`Ct1Sampled`, entry block `B44`, untagged) of `States::from_pb` on ProofLib V5.
-/

set_option autoImplicit false
set_option maxRecDepth 4000

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group6

open Arm64
open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiCallOk
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepConj_elim_right
  sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  ptsTo_append
)
open AtomSep.Pure (readSlice readSlice_length writeSlice)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open ProofLib.V4 (V4Fn V4Block Val BlockId AllocaId envGet envGetList)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error PolyEncoder PolyDecoder PolynomialEncoder PolynomialDecoder
  V1State States StatesResult pbToProtoPolyEncoder pbToProtoPolyDecoder spqrPolyApi spqrAuthApi
  ENCAPSULATION_KEY_SIZE encoderFromPbStateDecode decoderFromPbStateDecode
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open GeneratedLean.VDec.SpqrV5StatesFromPbDecomp (
  spqrStatesFromPb_ccTable spqrStatesFromPb_hints spqrStatesFromPb_l1
  spqrStatesFromPb_atom_ok spqrStatesFromPb_no_tpidr
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn SpqrByteVecSliceOwn SpqrErrorOwn AuthenticatorOwn
  ProtoPolyEncoderOwn PolySliceOwn PolyEncoderOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word OptPolyEncoderPBOwn OptPolyDecoderPBOwn ChunkedCt1SampledPBOwn
  OptUnchunkedCt1SentPBOwn UnchunkedCt1SentEkReceivedPBOwn V1StatePBOwn
  polyEncoderFromPb_isOk polyDecoderFromPb_isOk
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesResultOwn StatesOwn UnchunkedCt1SentOwn Ct1SentResultOwn
  PolyEncoderFromPbOutOwn PolyDecoderFromPbOutOwn statesFromPbSpec
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  OptAuthMaxOk SpqrStatesFromPbCodeCtx SpqrStatesFromPbDeps SpqrStatesFromPbPlacement
  V1StateAuthMaxOk add_ofNat_bound ct1SentFromPbAtom leBytes64_length pack_byteVec_hdr
  ptsTo_leBytes64_pair statesFromPbAtom statesFromPbJtAtom unchunkedCt1SentPB_eq_ct1SentEkRecvPB
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  SpqrErrWitness optCallAuthPhys optCallAuthSlots optDecPhys optDecSlots optEncPhys optEncSlots
  pack_spqrErr_3u64 statesFromPbPhysNeed statesFromPbSlotsNeed statesFromPbStackNeed
  unpack_spqrErr_3u64
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (
  leBytes128_word128_readSlice16 leBytes64_word64_readSlice8 readSlice_adj_append
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbPack (
  pack_polyDecoder_u64Done sretBytes010_190
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (
  PolyDecCoreHeap PolyEncCoreHeap ProtoPolyEncHeap extract_polySlice_from_core388 polyEncPolys
  polyEncTag64 unpack_polyEncoderTag64
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunkedCt (
  ct1SentFromPbPhysNeed ct1SentFromPbSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs (
  Ct1SentPBHeap Ct1SentUcParts IteNestedBuf OptDecHeap OptEncHeap SWP StatesV5Ctx StatesV5EpBlocks
  V2OkStageGaps V2OkStageOwn bfi_lsr8_reassemble bfi_zero_trunc8 bupd_sep copy23_q16_u8_ov15
  copy24_b1_q16_u8 ct1SentFromPbV5Spec deallocV5Spec dropGlueV5Spec headD_readSlice1_eq_trunc8
  ite_emp_eq_zero ite_emp_ne_zero leBytes128_word128_exact markDeadFn markDeadHints memcpyV5Spec
  merge_pts_off mkOk429Regs ofNat64_beq_zero_false ofNat64_beq_zero_true pack_err_3u64_md_p
  pack_err_3u64_sd_p polyDecFromPbV5Spec polyEncFromPbV5Spec polyEncTag64_ne_two
  polyEncoderTag64_to_own ptsToQChunks ptsToQChunks_entails raiseFn_markDead_getElem?
  readSlice_append_right repack_unchunkedCt1SentPB spqrStatesFromPbDeadIds
  spqrStatesFromPb_v5_ctx_sound sretInitOwn unpack_ct1SentUcOwn_v2 unpack_optDecHeap_some
  unpack_optPolyDecPB unpack_optPolyEncPB unpack_polyDecFromPb_ok unpack_unchunkedCt1SentPB
  v2_copy23_take23 v2_dec400_readSlice_mid v2_leBytes32_getD0_readSlice1 v2_merge_enc392_b24_368
  v2_merge_s250_24_8_L v2_pack_optDecHeap_some v2_pack_protoPolyDec_copy v2_pack_protoPolyEnc_copy
  v2_polyDec_merge_400 v2_polyEnc_merge_392 v2_repack_optPolyEnc_some v2_split_dec400_32_368
  v2_split_enc392_24_368 v2_sretBytes008_190_of_enc392 v2_sret_pack_enc000 v2_stage_merge_s360
  v2_unpack_byteVec v2_x28_take7_of_readSlice v5A64 v5_bupd_lift v5_bupd_merge_uninit
  v5_ptsTo_to_uninit_len wpOps_call_ipm wpOps_fast_undef wp_entry_b0_to_b2 wp_entry_b2_arm7 wp_err_441 wp_ok_429
  ws_s360_hi_take15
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

declare_spqr_blk_cache [123, 197, 321, 322, 323, 324, 326, 331, 332, 335, 339, 344, 345, 346, 347, 461, 495]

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
    let wrapped? ← g.withContext do
      let ty ← Lean.instantiateMVars (← g.getType)
      let (``AtomSep.IPM.EnvsEntails, #[propTy, inst, Δp, Δs, Q]) := ty.consumeMData.getAppFnArgs | return none
      let q := Q.consumeMData
      if q.isAppOf ``AtomSep.bupd then return none
      if !(q.isAppOf ``SWP || q.isAppOf ``ProofLib.V4.wpBlockTerm ||
           q.isAppOf ``ProofLib.V4.wpOps || q.isAppOf ``ProofLib.V4.wpTerm) then return none
      let some hElim ← spqrSynthElimBupdFuel 6 Q | return none
      let ops ← AtomSep.IPM.Engine.findIpmOpsForProp? propTy
      let ctx : AtomSep.IPM.Engine.IpmCtx := { propTy, inst, ops }
      let bupdQ := Lean.mkApp (Lean.mkConst ``AtomSep.bupd) Q
      let nextMv ← Lean.Meta.mkFreshExprMVar (ctx.mkEnvsEntails Δp Δs bupdQ)
      g.assign (Lean.mkAppN (Lean.mkConst ``LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs.v5_goal_intro_bupd)
        #[Δp, Δs, Q, hElim, nextMv])
      return some nextMv.mvarId!
    if let some g' := wrapped? then
      Lean.Elab.Tactic.replaceMainGoal [g']
      Lean.Elab.Tactic.evalTactic (← `(tactic| (orig_v5_reclaim [$names*] => $out; ipm goal apply by (AtomSep.bupd_intro _))))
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
  decide

private theorem spqrNoTls : ProofLib.Arm64.V4.fnUsesTlsBase spqrStatesFromPb_l1 = false := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 65536 in
private theorem spqr_v5_run {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (hpl : SpqrStatesFromPbPlacement pl)
    (pbPtr sretPtr : BitVec 64) (pb : V1State) (physAvail slotsAvail : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl)
    (hBody : ∀ (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) spqrFn2Live)
      (x1 x2 x3 x4 x5 x6 : BitVec 64) (v0 v1 v2 v3 v4 : BitVec 128),
      c.pb = pb →
      (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗
        sretInitOwn (F := F) c.sretPtr c.pb ∗ V1StatePBOwn m.Block c.pbPtr .full c.pb ∗
        m.Heap c.physAvail c.slotsAvail) ⊢
        SWP c 0
          [.int .w64 c.sretPtr, .int .w64 c.pbPtr, .int .w64 x1, .int .w64 x2, .int .w64 x3,
           .int .w64 x4, .int .w64 x5, .int .w64 x6,
           .v128 v0, .v128 v1, .v128 v2, .v128 v3, .v128 v4]) :
    AbiCallOk onExit (pl.atomAddr statesFromPbAtom.id) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
        (statesFromPbStackNeed deps)) := by
  refine spqrStatesFromPb_v5_ctx_sound deps hpl
    (hctx.trans ((sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans (sepConj_elim_left _ _))))
    (hctx.trans (sepConj_elim_left _ _))
    (hctx.trans ((sepConj_elim_right _ _).trans (sepConj_elim_left _ _)))
    spqrStatesFromPb_ccTable spqrStatesFromPb_hints spqrStatesFromPb_l1
    spqrStatesFromPb_atom_ok spqrNoTls spqrDeadOk
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    spqrEpBlocks pbPtr sretPtr pb physAvail slotsAvail hmax_or hBody
  all_goals rfl

/-! ## Arm 7 (`Ct1Sampled`, entry `B44`, untagged) -/

section Arm7

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (c : StatesV5Ctx (F := F) (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) spqrFn2Live)

private abbrev bfi8_56 (x21 x23 : BitVec 64) : BitVec 64 :=
  x21 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1) <<< 8) |||
    (x23 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1)) <<< 8

private theorem bfi_two_trunc8 (w : BitVec 64) :
    (bfi8_56 2#64 w).truncate 8 = 2#8 := by
  dsimp only [bfi8_56]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not,
    show i < 64 by omega, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false,
    Bool.not_false, Bool.and_true]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private theorem ofNat64_add1_eq_false {n : Nat} (hn : n < 2 ^ 63) :
    ((BitVec.ofNat 64 n + 1#64) == 0#64) = false := by
  simp only [beq_eq_false_iff_ne]
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  omega

private theorem ofNat64_add1_ne_true {n : Nat} (hn : n < 2 ^ 63) :
    ((BitVec.ofNat 64 n + 1#64) != 0#64) = true := by
  simp only [bne_iff_ne, ne_eq]
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  omega

private theorem val_eq_int64 {v : Val} (h : v.ty = .int .w64) : ∃ x : BitVec 64, v = .int .w64 x := by
  cases v with
  | int w x =>
    cases w <;> simp [ProofLib.V4.Val.ty] at h
    exact ⟨x, rfl⟩
  | v128 _ => simp [ProofLib.V4.Val.ty] at h
  | bool _ => simp [ProofLib.V4.Val.ty] at h

/-- 16-word `UnchunkedCt1Sent` staging block at `a0 + 1272..1400`. -/
private abbrev Arm7Uc1272 (a0 : BitVec 64) (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc) : SepProp :=
  W0 a0 1272 (BitVec.ofNat 64 up.capRk) ∗ W0 a0 1280 up.bufRk ∗
  W0 a0 1288 (BitVec.ofNat 64 uc.auth.rootKey.length) ∗
  W0 a0 1296 (BitVec.ofNat 64 up.capMk) ∗ W0 a0 1304 up.bufMk ∗
  W0 a0 1312 (BitVec.ofNat 64 uc.auth.macKey.length) ∗
  W0 a0 1320 (BitVec.ofNat 64 up.capHdr) ∗ W0 a0 1328 up.bufHdr ∗
  W0 a0 1336 (BitVec.ofNat 64 uc.hdr.length) ∗
  W0 a0 1344 (BitVec.ofNat 64 up.capEs) ∗ W0 a0 1352 up.bufEs ∗
  W0 a0 1360 (BitVec.ofNat 64 uc.es.length) ∗
  W0 a0 1368 (BitVec.ofNat 64 up.capCt1) ∗ W0 a0 1376 up.bufCt1 ∗
  W0 a0 1384 (BitVec.ofNat 64 uc.ct1.length) ∗ W0 a0 1392 uc.epoch

/-- Remaining 4-field `Ct1Sent` drop-staging words at `a0 + 1304..1384`. -/
private abbrev Arm7DropStack (a0 : BitVec 64) (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc) : SepProp :=
  W0 a0 1304 up.bufMk ∗ U0 a0 1312 8 ∗
  W0 a0 1320 (BitVec.ofNat 64 up.capHdr) ∗ W0 a0 1328 up.bufHdr ∗ U0 a0 1336 8 ∗
  W0 a0 1344 (BitVec.ofNat 64 up.capEs) ∗ W0 a0 1352 up.bufEs ∗ U0 a0 1360 8 ∗
  W0 a0 1368 (BitVec.ofNat 64 up.capCt1) ∗ W0 a0 1376 up.bufCt1

private theorem bupd_elim_339 (args : List Val) : (|==> SWP c 339 args) ⊢ SWP c 339 args := by
  dsimp only [SWP]
  refine Entails.trans (AtomSep.bupd_mono (ProofLib.V4.wpBlockTerm_elim ProofLib.Arm64.V4.arm64V4Arch .erased _ _ _ _ _ _ _ _ _)) ?_
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold ProofLib.Arm64.V4.arm64V4Arch .erased _ _ _ _ _ _ _ _ _)
  dsimp only [ProofLib.V4.wpBlockStep]
  rw [spqr_blk_eq% 339,
    ProofLib.Arm64.V4.arm64V4Arch.emitLeak_erased]
  change (|==> (emp ∗ _)) ⊢ (emp ∗ _); rw [AtomSep.emp_sepConj]
  exact (ProofLib.Arm64.V5.instElimBupdArm64BaseWpOpsPure _ _ _ _ _ _ _ _ _
    (hRest := ProofLib.Arm64.V5.instElimBupdArm64BaseWpOpsPure _ _ _ _ _ _ _ _ _
      (hRest := ProofLib.Arm64.V5.instElimBupdArm64BaseWpOpsPure _ _ _ _ _ _ _ _ _
        (hRest := ProofLib.Arm64.V4.Bridges.instElimBupd_wpOps_store_erased _ _ _ _ _ _ _ _ _ _)))).elim_bupd

private theorem bupd_elim_332 (args : List Val) : (|==> SWP c 332 args) ⊢ SWP c 332 args := by
  dsimp only [SWP]
  refine Entails.trans (AtomSep.bupd_mono (ProofLib.V4.wpBlockTerm_elim ProofLib.Arm64.V4.arm64V4Arch .erased _ _ _ _ _ _ _ _ _)) ?_
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold ProofLib.Arm64.V4.arm64V4Arch .erased _ _ _ _ _ _ _ _ _)
  dsimp only [ProofLib.V4.wpBlockStep]
  rw [spqr_blk_eq% 332,
    ProofLib.Arm64.V4.arm64V4Arch.emitLeak_erased]
  change (|==> (emp ∗ _)) ⊢ (emp ∗ _); rw [AtomSep.emp_sepConj]
  exact (ProofLib.Arm64.V5.instElimBupdArm64BaseWpOpsPure _ _ _ _ _ _ _ _ _
    (hRest := ProofLib.Arm64.V5.instElimBupdArm64BaseWpOpsPure _ _ _ _ _ _ _ _ _
      (hRest := ProofLib.Arm64.V5.instElimBupdArm64WpOpsLoad _ _ _ _ _ _ _ _ _))).elim_bupd

private theorem bupd_elim_331 (args : List Val) : (|==> SWP c 331 args) ⊢ SWP c 331 args := by
  dsimp only [SWP]
  refine Entails.trans (AtomSep.bupd_mono (ProofLib.V4.wpBlockTerm_elim ProofLib.Arm64.V4.arm64V4Arch .erased _ _ _ _ _ _ _ _ _)) ?_
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold ProofLib.Arm64.V4.arm64V4Arch .erased _ _ _ _ _ _ _ _ _)
  dsimp only [ProofLib.V4.wpBlockStep]
  rw [spqr_blk_eq% 331,
    ProofLib.Arm64.V4.arm64V4Arch.emitLeak_erased]
  change (|==> (emp ∗ _)) ⊢ (emp ∗ _); rw [AtomSep.emp_sepConj]
  exact (ProofLib.Arm64.V5.instElimBupdArm64BaseWpOpsPure _ _ _ _ _ _ _ _ _
    (hRest := ProofLib.Arm64.V5.instElimBupdArm64BaseWpOpsPure _ _ _ _ _ _ _ _ _
      (hRest := ProofLib.Arm64.V5.instElimBupdArm64BaseWpOpsPure _ _ _ _ _ _ _ _ _
        (hRest := ProofLib.Arm64.V5.instElimBupdArm64BaseWpOpsPure _ _ _ _ _ _ _ _ _
          (hRest := ProofLib.Arm64.V4.Bridges.instElimBupd_wpOps_nil _ _ _ _ _ _ _ _
            (h := ProofLib.Core.V5.instElimBupdWpTermCondBr _ _ _ _ _ _ _ _ _ _ _ _
              (hT := ⟨bupd_elim_339 c _⟩) (hE := ⟨bupd_elim_332 c _⟩))))))).elim_bupd

private theorem bupd_elim_335 (args : List Val) : (|==> SWP c 335 args) ⊢ SWP c 335 args := by
  dsimp only [SWP]
  refine Entails.trans (AtomSep.bupd_mono (ProofLib.V4.wpBlockTerm_elim ProofLib.Arm64.V4.arm64V4Arch .erased _ _ _ _ _ _ _ _ _)) ?_
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold ProofLib.Arm64.V4.arm64V4Arch .erased _ _ _ _ _ _ _ _ _)
  dsimp only [ProofLib.V4.wpBlockStep]
  rw [spqr_blk_eq% 335,
    ProofLib.Arm64.V4.arm64V4Arch.emitLeak_erased]
  change (|==> (emp ∗ _)) ⊢ (emp ∗ _); rw [AtomSep.emp_sepConj]
  exact (ProofLib.Arm64.V5.instElimBupdArm64BaseWpOpsPure _ _ _ _ _ _ _ _ _
    (hRest := ProofLib.Arm64.V5.instElimBupdArm64BaseWpOpsPure _ _ _ _ _ _ _ _ _
      (hRest := ProofLib.Arm64.V5.instElimBupdArm64WpOpsLoad _ _ _ _ _ _ _ _ _))).elim_bupd

private theorem bupd_elim_326 (args : List Val) : (|==> SWP c 326 args) ⊢ SWP c 326 args := by
  dsimp only [SWP]
  refine Entails.trans (AtomSep.bupd_mono (ProofLib.V4.wpBlockTerm_elim ProofLib.Arm64.V4.arm64V4Arch .erased _ _ _ _ _ _ _ _ _)) ?_
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold ProofLib.Arm64.V4.arm64V4Arch .erased _ _ _ _ _ _ _ _ _)
  dsimp only [ProofLib.V4.wpBlockStep]
  rw [spqr_blk_eq% 326,
    ProofLib.Arm64.V4.arm64V4Arch.emitLeak_erased]
  change (|==> (emp ∗ _)) ⊢ (emp ∗ _); rw [AtomSep.emp_sepConj]
  exact (ProofLib.Arm64.V5.instElimBupdArm64BaseWpOpsPure _ _ _ _ _ _ _ _ _
    (hRest := ProofLib.Arm64.V5.instElimBupdArm64WpOpsLoad _ _ _ _ _ _ _ _ _)).elim_bupd

private theorem arm7_err_339 (x21 x23 x26 x24 : BitVec 64) (err : Error) (R_wit : SepProp) (pa sa : Nat)
    (hok : c.errOk err pa sa)
    (hpack : (R_wit ∗ ptsTo (c.sretPtr + 8#64) .full (leBytes64 (bfi8_56 x21 x23)) ∗
      ptsTo (c.sretPtr + 16#64) .full (leBytes64 x26) ∗ ptsTo (c.sretPtr + 24#64) .full (leBytes64 x24)) ⊢
      SpqrErrorOwn (c.sretPtr + 8#64) .full err) :
    (c.base pa sa ∗ R_wit ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 339 [.int .w64 c.sretPtr, .int .w64 x23, .int .w64 x21, .int .w64 x24, .int .w64 x26] := by
  dsimp only [StatesV5Ctx.base, sretInitOwn]; rw [hok.1]
  ipm enter as [[pers hctx, [h8, [[hs20, ⟨pure tail, [pure htail, hsTail]⟩], [hpb, hheap]]]], [hR, [ha0, ha1]]]
  v5_split_u hs20, c.sretPtr, [8, 8, 8, 8] => [hs0, [hs8, [hs16, hs24]]]
  v5_step_jmp
  ipm have herrO consuming [hR, hs8, hs16, hs24] by hpack
  ipm goal apply by (wp_err_441 c err tail pa sa hok.1 htail hok.2.1 hok.2.2)
  ipm frame!

private theorem arm7_drop_vec_slice_335 (x23 x21 dCap bufD x24 x26 : BitVec 64)
    (pa sa : Nat) (R : SepProp)
    (vs : List (List (BitVec 8))) (base : BitVec 64)
    (hlen : 24 * vs.length < 2 ^ 64) (hne : vs ≠ [])
    (hExit : ((|==> ptsToUninit base (24 * vs.length)) ∗ R ∗ m.Heap pa sa) ⊢
      SWP c 337 [.int .w64 c.sretPtr, .int .w64 x23, .int .w64 x21, .int .w64 dCap,
        .int .w64 bufD, .int .w64 x24, .int .w64 x26]) :
    (SpqrByteVecSliceOwn m.Block base .full vs ∗ m.Heap pa sa ∗ R) ⊢
      SWP c 335 [.int .w64 c.sretPtr, .int .w64 x23, .int .w64 (BitVec.ofNat 64 vs.length),
        .int .w64 x21, .int .w64 dCap, .int .w64 bufD, .int .w64 x24,
        .int .w64 (base + 8#64), .int .w64 x26] := by
  induction vs generalizing base R with
  | nil => exact absurd rfl hne
  | cons v vs' ih =>
    dsimp only [SpqrByteVecSliceOwn, List.length_cons]
    ipm enter as [[hv, hrest], [hheap, hR]]
    ipm have ⟨pure cap, ⟨pure ptr, [pure hvp, [hcap, [hptr, [hlenP, hbuf]]]]⟩⟩ consuming [hv] by
      (v2_unpack_byteVec m base v)
    dsimp only [ptsToU64]
    have hrem_lt : vs'.length < 2 ^ 63 := by simp only [List.length_cons] at hlen; omega
    have hlen' : 24 * vs'.length < 2 ^ 64 := by simp only [List.length_cons] at hlen; omega
    have hbase_sub : (base + 8#64) + 0xfffffffffffffff8#64 = base := by bv_omega
    v5_auto_ops
    have h334 : ((|==> ptsToUninit base 24) ∗ m.Heap pa sa ∗ SpqrByteVecSliceOwn m.Block (base + 24#64) .full vs' ∗ R) ⊢
        SWP c 334 [.int .w64 c.sretPtr, .int .w64 x23, .int .w64 (BitVec.ofNat 64 (vs'.length + 1)),
          .int .w64 x21, .int .w64 dCap, .int .w64 bufD, .int .w64 x24,
          .int .w64 (base + 8#64), .int .w64 x26] := by
      ipm enter as [h24, [hheap, [hrest, hR]]]
      v5_auto_ops
      cases vs' with
      | nil =>
        dsimp only [SpqrByteVecSliceOwn]
        ipm have pure _hEmp consuming [hrest] by (Entails.of_eq (AtomSep.pure_true).symm)
        have h1 : (BitVec.ofNat 64 (0 + 1) == 1#64) = true := by decide
        v5_br_true h1
        ipm goal apply by hExit
        simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.mul_one]
        ipm frame!
      | cons v2 vs2 =>
        have hne1 : (BitVec.ofNat 64 (vs2.length + 1 + 1) == 1#64) = false := by
          simp only [beq_eq_false_iff_ne]
          intro h
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          simp only [List.length_cons] at hrem_lt
          omega
        v5_br_false hne1
        have hsub : BitVec.ofNat 64 (vs2.length + 1 + 1) - 1#64 =
            BitVec.ofNat 64 (vs2.length + 1) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          simp only [List.length_cons] at hrem_lt
          omega
        have hadd24 : base + 32#64 = (base + 24#64) + 8#64 := by bv_omega
        simp only [List.length_cons]
        rw [hsub, hadd24]
        ipm goal apply by (ih ((|==> ptsToUninit base 24) ∗ R) (base + 24#64) hlen' (List.cons_ne_nil _ _) ?_)
        · ipm frame!
        · ipm enter as [htail, [[hhead, hR], hheap]]
          have hm : ((|==> ptsToUninit base 24) ∗ (|==> ptsToUninit (base + 24#64) (24 * (v2 :: vs2).length))) ⊢
              |==> ptsToUninit base (24 * (v :: v2 :: vs2).length) := by
            refine (bupd_sep Entails.rfl Entails.rfl).trans (AtomSep.bupd_mono (Entails.of_eq ?_))
            rw [show 24 * (v :: v2 :: vs2).length = 24 + 24 * (v2 :: vs2).length by simp [List.length_cons]; omega,
              AtomSep.ptsToUninit_split base 24 (24 * (v2 :: vs2).length) (by simp only [List.length_cons] at hlen ⊢; omega)]
          ipm have hall consuming [hhead, htail] by hm
          ipm goal apply by hExit; ipm frame!
    have h24_bupd : (ptsTo base .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
        ptsTo (base + 8#64) .full (leBytes64 ptr) ∗
        ptsTo (base + 16#64) .full (leBytes64 (BitVec.ofNat 64 v.length))) ⊢ |==> ptsToUninit base 24 := by
      have hm1 : (ptsTo base .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
          ptsTo (base + 8#64) .full (leBytes64 ptr)) ⊢ |==> ptsToUninit base 16 :=
        v5_bupd_merge_uninit _ _ base (base + 8#64) 8 8 16
          (v5_ptsTo_to_uninit_len base (leBytes64 (BitVec.ofNat 64 cap)) 8 (leBytes64_length _))
          (v5_ptsTo_to_uninit_len (base + 8#64) (leBytes64 ptr) 8 (leBytes64_length _)) rfl rfl (by decide)
      have hm2 : ((ptsTo base .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
          ptsTo (base + 8#64) .full (leBytes64 ptr)) ∗
          ptsTo (base + 16#64) .full (leBytes64 (BitVec.ofNat 64 v.length))) ⊢ |==> ptsToUninit base 24 :=
        v5_bupd_merge_uninit _ _ base (base + 16#64) 16 8 24 hm1
          (v5_ptsTo_to_uninit_len (base + 16#64) (leBytes64 (BitVec.ofNat 64 v.length)) 8 (leBytes64_length _)) rfl rfl (by decide)
      exact (Entails.of_eq (sepConj_assoc _ _ _).symm).trans hm2
    v5_opt_dealloc_ite m, ptr, v, cap, hvp, pa, sa, hbuf, hheap => (
      ipm have h24 consuming [hcap, hptr, hlenP] by h24_bupd
      ipm goal apply by h334; ipm frame!)

private theorem arm7_drop_dec_331 (v : V1State.Chunked.Ct1Sampled)
    (dCap x21 x23 x26 x24 : BitVec 64) (dec32 : List (BitVec 8)) (err : Error) (R_wit : SepProp) (pa sa : Nat)
    (hok : c.errOk err pa sa) (h32 : dec32.length = 32)
    (hpack : (R_wit ∗ ptsTo (c.sretPtr + 8#64) .full (leBytes64 (bfi8_56 x21 x23)) ∗
      ptsTo (c.sretPtr + 16#64) .full (leBytes64 x26) ∗ ptsTo (c.sretPtr + 24#64) .full (leBytes64 x24)) ⊢
      SpqrErrorOwn (c.sretPtr + 8#64) .full err) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 0xc0 ∗ ptsTo (c.pbPtr + 0xc0#64) .full dec32 ∗
      m.Heap pa sa ∗ R_wit ∗ OptDecHeap m.Block v.receivingEk dCap dec32 ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 331 [.int .w64 c.sretPtr, .int .w64 x23, .int .w64 c.pbPtr, .int .w64 x21,
        .int .w64 dCap, .int .w64 x24, .int .w64 x26] := by
  ipm enter as [pers hctx, [h8, [hsret, [hpbLo, [hd32, [hheap, [hR, [hdecH, [ha0, ha1]]]]]]]]]
  v5_auto_ops
  cases hdec : v.receivingEk with
  | none =>
    dsimp only [OptDecHeap]; ipm have pure hdNone from hyp hdecH; rw [hdNone]
    v5_br_t
    ipm goal apply by (bupd_elim_339 c _)
    v5_reclaim [hpbLo hd32] => hpbAll
    ipm goal apply by (AtomSep.bupd_intro _)
    ipm goal apply by (arm7_err_339 c x21 x23 x26 x24 err R_wit pa sa hok hpack)
    dsimp only [StatesV5Ctx.base]; ipm frame!
  | some d =>
    ipm have ⟨pure capD, ⟨pure bufD, [pure hdP, hnest]⟩⟩ consuming [hdecH] by
      (unpack_optDecHeap_some m d dCap dec32)
    rcases hdP with ⟨hc59, hleD, hneD, rfl, hd0, hd8, _, _⟩
    v5_br_false (ofNat64_add1_eq_false (by omega : capD < 2 ^ 63))
    v5_auto_ops; rw [hd0, hd8]
    have hpb_bupd : (ptsToUninit c.pbPtr 0xc0 ∗ ptsTo (c.pbPtr + 0xc0#64) .full dec32) ⊢ |==> ptsToUninit c.pbPtr 0xe0 :=
      v5_bupd_merge_uninit _ _ c.pbPtr (c.pbPtr + 0xc0#64) 0xc0 32 0xe0
        (v5_bupd_lift _ _ Entails.rfl) (v5_ptsTo_to_uninit_len _ _ 32 h32) rfl rfl (by decide)
    ipm have hpbAllB consuming [hpbLo, hd32] by hpb_bupd
    have h337 : ((|==> ptsToUninit c.pbPtr 0xe0) ∗
        ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗ m.Heap pa sa ∗
        R_wit ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗
        (if capD = 0 then emp else (|==> ptsToUninit bufD (24 * capD)) ∗ m.Block bufD (24 * capD))) ⊢
        SWP c 337 [.int .w64 c.sretPtr, .int .w64 x23, .int .w64 x21,
          .int .w64 (BitVec.ofNat 64 capD), .int .w64 bufD, .int .w64 x24, .int .w64 x26] := by
      ipm enter as [hpbAllB, [pers hctx, [h8, [hsret, [hheap, [hR, [ha0, [ha1, hbufD]]]]]]]]
      v5_auto_ops
      by_cases hc : capD = 0
      · ipm have pure _hTriv consuming [hbufD] by ((ite_emp_eq_zero hc).trans (Entails.of_eq (AtomSep.pure_true).symm))
        v5_br_true (ofNat64_beq_zero_true hc)
        ipm goal apply by (bupd_elim_339 c _)
        ipm update hpbAll from hyp hpbAllB
        ipm goal apply by (AtomSep.bupd_intro _)
        ipm goal apply by (arm7_err_339 c x21 x23 x26 x24 err R_wit pa sa hok hpack)
        dsimp only [StatesV5Ctx.base]; ipm frame!
      · ipm have [huB, hblk] consuming [hbufD] by (ite_emp_ne_zero hc)
        v5_br_false (ofNat64_beq_zero_false (by omega : capD < 2 ^ 63) hc)
        v5_auto_ops
        ipm goal apply by (wpOps_call_ipm (sym := 5) (cc := 4)
          (spec := deallocV5Spec m bufD (24 * capD) pa sa) ⟨bufD, 24 * capD, pa, sa, rfl⟩)
        ipm goal split left [huB, hblk, hheap]
        · dsimp only [deallocV5Spec, v5A64, envGetList, envGet, List.map, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
          ipm update hu from hyp huB
          ipm goal apply by (AtomSep.bupd_intro _)
          ipm goal split left []
          · ipm goal pure; exact ⟨by bv_omega, hneD⟩
          · ipm frame!
        ipm intro pure _rets, _hPost
        dsimp only [deallocV5Spec]
        ipm have [pure _hrets, hheap] from hyp _hPost; subst _hrets
        dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
        v5_auto_steps; v5_jump_fast
        ipm goal apply by (bupd_elim_339 c _)
        ipm update hpbAll from hyp hpbAllB
        ipm goal apply by (AtomSep.bupd_intro _)
        ipm goal apply by (arm7_err_339 c x21 x23 x26 x24 err R_wit pa sa hok hpack)
        dsimp only [StatesV5Ctx.base]; ipm frame!
    by_cases hlen0 : d.pts.length = 0
    · v5_br_true (ofNat64_beq_zero_true hlen0)
      have hnil : d.pts = [] := List.eq_nil_of_length_eq_zero hlen0
      have htoBuf : IteNestedBuf m bufD d.pts capD ⊢
          (if capD = 0 then emp else (|==> ptsToUninit bufD (24 * capD)) ∗ m.Block bufD (24 * capD)) := by
        dsimp only [IteNestedBuf, StatesFromPbReloc.NestedVecHeap]; rw [hnil]
        by_cases hc : capD = 0
        · simp only [hc, ↓reduceIte]
          ipm enter as [pure _, h]; ipm goal exact h
        · simp only [hc, ↓reduceIte, SpqrByteVecSliceOwn, List.length_nil, Nat.zero_mul, Nat.sub_zero,
            BitVec.add_zero, show capD * 24 = 24 * capD by omega]
          ipm enter as [pure _, [_, [htail, hblk]]]
          ipm have htailB consuming [htail] by (AtomSep.bupd_intro _)
          ipm frame!
      ipm have hbufD consuming [hnest] by htoBuf
      ipm goal apply by h337; ipm frame!
    · v5_br_false (ofNat64_beq_zero_false (by omega : d.pts.length < 2 ^ 63) hlen0)
      have hcNe : capD ≠ 0 := by omega
      have hopen : IteNestedBuf m bufD d.pts capD ⊢
          SpqrByteVecSliceOwn m.Block bufD .full d.pts ∗
            ptsToUninit (bufD + BitVec.ofNat 64 (24 * d.pts.length)) (24 * (capD - d.pts.length)) ∗
            m.Block bufD (24 * capD) := by
        dsimp only [IteNestedBuf, StatesFromPbReloc.NestedVecHeap]
        simp only [hcNe, ↓reduceIte, show d.pts.length * 24 = 24 * d.pts.length by omega,
          show (capD - d.pts.length) * 24 = 24 * (capD - d.pts.length) by omega,
          show capD * 24 = 24 * capD by omega]
        ipm enter as [pure _, h]; ipm goal exact h
      ipm have [hslice, [htailU, hblk]] consuming [hnest] by hopen
      v5_step_jmp
      ipm goal apply by (arm7_drop_vec_slice_335 c x23 x21 (BitVec.ofNat 64 capD) bufD x24 x26
        pa sa ((|==> ptsToUninit c.pbPtr 0xe0) ∗
          ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
          R_wit ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗
          ptsToUninit (bufD + BitVec.ofNat 64 (24 * d.pts.length)) (24 * (capD - d.pts.length)) ∗
          m.Block bufD (24 * capD))
        d.pts bufD (by omega) (by intro h; simp [h] at hlen0) ?_)
      · ipm frame!
      · ipm enter as [hptsUB, [[hpbAllB, [pers hctx, [h8, [hsret, [hR, [ha0, [ha1, [htailU, hblk]]]]]]]], hheap]]
        have hm : ((|==> ptsToUninit bufD (24 * d.pts.length)) ∗
            ptsToUninit (bufD + BitVec.ofNat 64 (24 * d.pts.length)) (24 * (capD - d.pts.length))) ⊢
            |==> ptsToUninit bufD (24 * capD) := by
          refine (bupd_sep Entails.rfl (AtomSep.bupd_intro _)).trans (AtomSep.bupd_mono (Entails.of_eq ?_))
          rw [show 24 * capD = 24 * d.pts.length + 24 * (capD - d.pts.length) by omega,
            AtomSep.ptsToUninit_split bufD (24 * d.pts.length) (24 * (capD - d.pts.length)) (by omega)]
        ipm have hallUB consuming [hptsUB, htailU] by hm
        have hclose : ((|==> ptsToUninit bufD (24 * capD)) ∗ m.Block bufD (24 * capD)) ⊢
            (if capD = 0 then emp else (|==> ptsToUninit bufD (24 * capD)) ∗ m.Block bufD (24 * capD)) := by
          simp only [hcNe, ↓reduceIte]; exact Entails.rfl
        ipm have hbufD consuming [hallUB, hblk] by hclose
        ipm goal apply by h337; ipm frame!

private theorem arm7_err_198 (v : V1State.Chunked.Ct1Sampled)
    (epb : PolynomialEncoder) (dCap x21 x23 x26 x24 : BitVec 64)
    (dec32 : List (BitVec 8)) (err : Error) (R_wit : SepProp) (pa sa : Nat)
    (hok : c.errOk err pa sa) (h32 : dec32.length = 32)
    (hpack : (R_wit ∗ ptsTo (c.sretPtr + 8#64) .full (leBytes64 (bfi8_56 x21 x23)) ∗
      ptsTo (c.sretPtr + 16#64) .full (leBytes64 x26) ∗ ptsTo (c.sretPtr + 24#64) .full (leBytes64 x24)) ⊢
      SpqrErrorOwn (c.sretPtr + 8#64) .full err) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 0x80 ∗
      ProtoPolyEncoderOwn m.Block (c.pbPtr + 0x80#64) .full (pbToProtoPolyEncoder epb) ∗
      ptsToUninit (c.pbPtr + 0xb8#64) 8 ∗ ptsTo (c.pbPtr + 0xc0#64) .full dec32 ∗
      m.Heap pa sa ∗ R_wit ∗ OptDecHeap m.Block v.receivingEk dCap dec32 ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 198 [.int .w64 (c.pbPtr + 0x80#64), .int .w64 c.sretPtr, .int .w64 x23,
        .int .w64 c.pbPtr, .int .w64 x21, .int .w64 dCap, .int .w64 x24, .int .w64 x26] := by
  ipm enter as [pers hctx, [h8, [hsret, [hpb0, [heOwn, [hpbB8, [hd32, [hheap, [hR, [hdecH, [ha0, ha1]]]]]]]]]]]
  v5_auto_ops
  ipm goal apply by (wpOps_call_ipm (sym := 9) (cc := 5)
    (spec := dropGlueV5Spec m (c.pbPtr + 0x80#64) 0x38 (ProtoPolyEncoderOwn m.Block (c.pbPtr + 0x80#64) .full (pbToProtoPolyEncoder epb)) pa sa)
    ⟨c.pbPtr + 0x80#64, pbToProtoPolyEncoder epb, pa, sa, rfl⟩)
  ipm goal split left [heOwn, hheap]
  · dsimp only [dropGlueV5Spec, v5A64, envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
    ipm goal split left []
    · ipm goal pure; exact ⟨rfl, add_ofNat_bound c.hpbBnd (by decide)⟩
    · ipm frame!
  ipm intro pure rets, hPost
  dsimp only [dropGlueV5Spec]
  ipm have [pure hrets, ⟨pure pa1, [pure hpa1, [heU, hheap]]⟩] from hyp hPost; subst hrets
  dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
  v5_auto_steps; v5_jump_fast
  v5_reclaim [hpb0 heU hpbB8] => hpbLo
  have hpa_le := hok.2.1
  ipm goal apply by (arm7_drop_dec_331 c v dCap x21 x23 x26 x24 dec32 err R_wit pa1 sa
    ⟨hok.1, by omega, hok.2.2⟩ h32 hpack)
  ipm frame!

private theorem arm7_err_197 (v : V1State.Chunked.Ct1Sampled)
    (encCap dCap x21 : BitVec 64) (enc48 dec32 : List (BitVec 8)) (err : Error) (pa sa : Nat)
    (hok : c.errOk err pa sa)
    (h48 : enc48.length = 48) (h32 : dec32.length = 32)
    (hpack : ∀ x26 x24 : BitVec 64,
      (ptsTo (c.sretPtr + 8#64) .full (leBytes64 (bfi8_56 x21 (c.allocaBase 0 + 864#64))) ∗
       ptsTo (c.sretPtr + 16#64) .full (leBytes64 x26) ∗ ptsTo (c.sretPtr + 24#64) .full (leBytes64 x24)) ⊢
      SpqrErrorOwn (c.sretPtr + 8#64) .full err) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 0x80 ∗
      ptsTo (c.pbPtr + 0x80#64) .full (leBytes64 encCap) ∗ ptsTo (c.pbPtr + 0x88#64) .full enc48 ∗
      ptsToUninit (c.pbPtr + 0xb8#64) 8 ∗ ptsTo (c.pbPtr + 0xc0#64) .full dec32 ∗
      m.Heap pa sa ∗ OptEncHeap m.Block v.sendingCt1 encCap enc48 ∗ OptDecHeap m.Block v.receivingEk dCap dec32 ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 197 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 864#64),
        .int .w64 c.pbPtr, .int .w64 x21, .int .w64 dCap] := by
  ipm enter as [pers hctx, [h8, [hsret, [hpb0, [heCap, [he48, [hpbB8, [hd32, [hheap, [hencH, [hdecH, [ha0, ha1]]]]]]]]]]]]
  have hpk (x26 x24 : BitVec 64) : (emp ∗
      ptsTo (c.sretPtr + 8#64) .full (leBytes64 (bfi8_56 x21 (c.allocaBase 0 + 864#64))) ∗
      ptsTo (c.sretPtr + 16#64) .full (leBytes64 x26) ∗ ptsTo (c.sretPtr + 24#64) .full (leBytes64 x24)) ⊢
      SpqrErrorOwn (c.sretPtr + 8#64) .full err := by
    ipm enter as [_, [a, [b, d]]]; ipm goal apply by (hpack x26 x24); ipm frame!
  v5_enter
  apply wpOps_fast_undef; intro v24 hv24; obtain ⟨x24, rfl⟩ := val_eq_int64 hv24
  apply wpOps_fast_undef; intro v26 hv26; obtain ⟨x26, rfl⟩ := val_eq_int64 hv26
  v5_auto_steps
  cases henc : v.sendingCt1 with
  | none =>
    dsimp only [OptEncHeap]; ipm have pure heNone from hyp hencH; rw [heNone]
    v5_br_t
    ipm goal apply by (bupd_elim_331 c _)
    v5_reclaim [hpb0 heCap he48 hpbB8] => hpbLo
    ipm goal apply by (AtomSep.bupd_intro _)
    ipm goal apply by (arm7_drop_dec_331 c v dCap x21 (c.allocaBase 0 + 864#64) x26 x24 dec32 err emp pa sa hok h32 (hpk x26 x24))
    ipm frame!
  | some epb =>
    dsimp only [OptEncHeap]
    ipm have ⟨pure capE, [pure hcapE, hcoreE]⟩ consuming [hencH] by Entails.rfl
    rcases hcapE with ⟨hc63, rfl⟩
    v5_br_false (ofNat64_add1_eq_false hc63)
    have hre := v2_repack_optPolyEnc_some m (c.pbPtr + 0x80#64) epb capE enc48 (add_ofNat_bound c.hpbBnd (by decide)) hc63 h48
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hre
    ipm have heOwn consuming [heCap, he48, hcoreE] by hre
    ipm goal apply by (arm7_err_198 c v epb dCap x21 (c.allocaBase 0 + 864#64) x26 x24 dec32 err emp pa sa hok h32 (hpk x26 x24))
    ipm frame!

private theorem arm7_err_322 (v : V1State.Chunked.Ct1Sampled) (uc : Ct1Sent (spqrAuthApi F))
    (up : Ct1SentUcParts m uc) (dCap : BitVec 64) (dec32 : List (BitVec 8)) (pa sa : Nat)
    (hok : c.errOk .stateDecode pa sa) (h32 : dec32.length = 32) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 0xc0 ∗ ptsTo (c.pbPtr + 0xc0#64) .full dec32 ∗
      m.Heap pa sa ∗
      (if up.capMk = 0 then emp else ptsToUninit up.bufMk up.capMk ∗ m.Block up.bufMk up.capMk) ∗
      (if up.capHdr = 0 then emp else ptsToUninit up.bufHdr up.capHdr ∗ m.Block up.bufHdr up.capHdr) ∗
      (if up.capEs = 0 then emp else ptsToUninit up.bufEs up.capEs ∗ m.Block up.bufEs up.capEs) ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗
      OptDecHeap m.Block v.receivingEk dCap dec32 ∗
      ptsToUninit c.a0 1304 ∗ Arm7DropStack c.a0 uc up ∗ U0 c.a0 1384 928 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 322 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 864#64),
        .int .w64 c.pbPtr, .int .w64 dCap,
        .int .w64 (BitVec.ofNat 64 up.capMk), .int .w64 (BitVec.ofNat 64 uc.auth.rootKey.length)] := by
  dsimp only [Arm7DropStack, W0, U0]
  ipm enter as [pers hctx, [h8, [hsret, [hpbLo, [hd32, [hheap, [hmkD, [hhdrD, [hesD, [hctD, [hdecH,
    [hg0, [[h1304, [hg1312, [h1320, [h1328, [hg1336, [h1344, [h1352, [hg1360, [h1368, h1376]]]]]]]]], [hg1384, ha1]]]]]]]]]]]]]]
  have h326 : (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 0xc0 ∗ ptsTo (c.pbPtr + 0xc0#64) .full dec32 ∗
      m.Heap pa sa ∗
      (if up.capEs = 0 then emp else ptsToUninit up.bufEs up.capEs ∗ m.Block up.bufEs up.capEs) ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗
      OptDecHeap m.Block v.receivingEk dCap dec32 ∗ ptsToUninit c.a0 1344 ∗
      W0 c.a0 1344 (BitVec.ofNat 64 up.capEs) ∗ W0 c.a0 1352 up.bufEs ∗ U0 c.a0 1360 8 ∗
      W0 c.a0 1368 (BitVec.ofNat 64 up.capCt1) ∗ W0 c.a0 1376 up.bufCt1 ∗
      U0 c.a0 1384 928 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 326 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 864#64),
        .int .w64 c.pbPtr, .int .w64 dCap,
        .int .w64 (BitVec.ofNat 64 up.capMk), .int .w64 (BitVec.ofNat 64 uc.auth.rootKey.length)] := by
    dsimp only [W0, U0]
    ipm enter as [pers hctx, [h8, [hsret, [hpbLo, [hd32, [hheap, [hesD, [hctD, [hdecH,
      [hg0, [h1344, [h1352, [hg1360, [h1368, [h1376, [hg1384, ha1]]]]]]]]]]]]]]]]
    v5_auto_ops
    v5_opt_dealloc m, up.bufEs, up.capEs, pa, sa, hesD, hheap, up.es63, up.es_ne => (
      v5_auto_ops
      v5_opt_dealloc m, up.bufCt1, up.capCt1, pa, sa, hctD, hheap, up.ct63, up.ct_ne => (
        v5_step_jmp
        ipm goal apply by (bupd_elim_331 c _)
        v5_reclaim [hg0 h1344 h1352 hg1360 h1368 h1376 hg1384] => ha0
        ipm goal apply by (AtomSep.bupd_intro _)
        ipm goal apply by (arm7_drop_dec_331 c v dCap 0#64 (c.allocaBase 0 + 864#64)
          (BitVec.ofNat 64 uc.auth.rootKey.length) (BitVec.ofNat 64 up.capMk)
          dec32 .stateDecode emp pa sa hok h32
          (by
            ipm enter as [_, [a, [b, d]]]
            ipm goal apply by (pack_err_3u64_sd_p c.sretPtr _ (BitVec.ofNat 64 uc.auth.rootKey.length)
              (BitVec.ofNat 64 up.capMk) c.hsret (bfi_zero_trunc8 (c.allocaBase 0 + 864#64)))
            ipm frame!))
        ipm frame!))
  v5_auto_ops
  v5_opt_dealloc m, up.bufMk, up.capMk, pa, sa, hmkD, hheap, up.mk63, up.mk_ne => (
    v5_auto_ops
    v5_opt_dealloc m, up.bufHdr, up.capHdr, pa, sa, hhdrD, hheap, up.hdr63, up.hdr_ne => (
      ipm goal apply by (bupd_elim_326 c _)
      v5_reclaim [hg0 h1304 hg1312 h1320 h1328 hg1336] => hg0_1344
      ipm goal apply by (AtomSep.bupd_intro _)
      ipm goal apply by h326; ipm frame!))

private theorem arm7_err_461 (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc) (pa1 sa : Nat)
    (hok : c.errOk .stateDecode pa1 sa) :
    (c.base pa1 sa ∗
      (if up.capHdr = 0 then emp else ptsToUninit up.bufHdr up.capHdr ∗ m.Block up.bufHdr up.capHdr) ∗
      (if up.capEs = 0 then emp else ptsToUninit up.bufEs up.capEs ∗ m.Block up.bufEs up.capEs) ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗
      ptsToUninit c.a0 1320 ∗
      W0 c.a0 1320 (BitVec.ofNat 64 up.capHdr) ∗ W0 c.a0 1328 up.bufHdr ∗ U0 c.a0 1336 8 ∗
      W0 c.a0 1344 (BitVec.ofNat 64 up.capEs) ∗ W0 c.a0 1352 up.bufEs ∗ U0 c.a0 1360 8 ∗
      W0 c.a0 1368 (BitVec.ofNat 64 up.capCt1) ∗ W0 c.a0 1376 up.bufCt1 ∗
      U0 c.a0 1384 928 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 461 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 864#64),
        .int .w64 (BitVec.ofNat 64 up.capMk), .int .w64 (BitVec.ofNat 64 uc.auth.rootKey.length)] := by
  dsimp only [StatesV5Ctx.base, W0, U0]
  ipm enter as [[pers hctx, [h8, [hsret, [hpb, hheap]]]],
    [hhdrD, [hesD, [hctD, [hg0, [h1320, [h1328, [hg1336, [h1344, [h1352, [hg1360, [h1368, [h1376, [hg1384, ha1]]]]]]]]]]]]]]
  v5_auto_ops
  v5_opt_dealloc m, up.bufHdr, up.capHdr, pa1, sa, hhdrD, hheap, up.hdr63, up.hdr_ne => (
    v5_auto_ops
    v5_opt_dealloc m, up.bufEs, up.capEs, pa1, sa, hesD, hheap, up.es63, up.es_ne => (
      v5_auto_ops
      v5_opt_dealloc m, up.bufCt1, up.capCt1, pa1, sa, hctD, hheap, up.ct63, up.ct_ne => (
        v5_step_jmp
        ipm goal apply by (bupd_elim_339 c _)
        v5_reclaim [hg0 h1320 h1328 hg1336 h1344 h1352 hg1360 h1368 h1376 hg1384] => ha0
        ipm goal apply by (AtomSep.bupd_intro _)
        ipm goal apply by (arm7_err_339 c 0#64 (c.allocaBase 0 + 864#64)
          (BitVec.ofNat 64 uc.auth.rootKey.length) (BitVec.ofNat 64 up.capMk)
          .stateDecode emp pa1 sa hok
          (by
            ipm enter as [_, [a, [b, d]]]
            ipm goal apply by (pack_err_3u64_sd_p c.sretPtr _ (BitVec.ofNat 64 uc.auth.rootKey.length)
              (BitVec.ofNat 64 up.capMk) c.hsret (bfi_zero_trunc8 (c.allocaBase 0 + 864#64)))
            ipm frame!))
        dsimp only [StatesV5Ctx.base]; ipm frame!)))

private theorem v5_mat_sep {Q : SepProp} (hE : AtomSep.IPM.ElimUninit Q) (addr : BitVec 64) (len : Nat) :
    (ptsToUninit addr len ∗ (∀ₛ bs : List (BitVec 8), ⌜bs.length = len⌝ -∗ ptsTo addr .full bs -∗ Q)) ⊢ Q :=
  hE.elim_uninit addr len _ fun bs hbs =>
    (sepConj_mono_right _ (AtomSep.sepForall_elim _ bs)).trans
      ((Entails.of_eq (AtomSep.sepConj_comm _ _)).trans (AtomSep.sepImp_pure_mp hbs))

private theorem v5_mat_p2l {ext cfg ab onExit p1 a1 p2 a2 w av rest env k} (addr : BitVec 64) (len : Nat) :
    (ptsToUninit addr len ∗ (∀ₛ bs : List (BitVec 8), ⌜bs.length = len⌝ -∗ ptsTo addr .full bs -∗
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased ext cfg ab onExit
        (.pure p1 a1 :: .pure p2 a2 :: .load w av :: rest) env k)) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased ext cfg ab onExit
        (.pure p1 a1 :: .pure p2 a2 :: .load w av :: rest) env k :=
  v5_mat_sep (ProofLib.Arm64.V5.instElimUninitArm64WpOpsPure _ _ _ _ _ _ _ _ _
    (hRest := ProofLib.Arm64.V5.instElimUninitArm64WpOpsPure _ _ _ _ _ _ _ _ _
      (hRest := ProofLib.Arm64.V5.instElimUninitArm64WpOpsLoad _ _ _ _ _ _ _ _ _))) addr len

private theorem bupd_elim_347 (args : List Val) : (|==> SWP c 347 args) ⊢ SWP c 347 args := by
  dsimp only [SWP]
  refine Entails.trans (AtomSep.bupd_mono (ProofLib.V4.wpBlockTerm_elim ProofLib.Arm64.V4.arm64V4Arch .erased _ _ _ _ _ _ _ _ _)) ?_
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold ProofLib.Arm64.V4.arm64V4Arch .erased _ _ _ _ _ _ _ _ _)
  dsimp only [ProofLib.V4.wpBlockStep]
  rw [spqr_blk_eq% 347,
    ProofLib.Arm64.V4.arm64V4Arch.emitLeak_erased]
  change (|==> (emp ∗ _)) ⊢ (emp ∗ _); rw [AtomSep.emp_sepConj]
  exact (ProofLib.Arm64.V5.instElimBupdArm64BaseWpOpsPure _ _ _ _ _ _ _ _ _
    (hRest := ProofLib.Arm64.V5.instElimBupdArm64WpOpsLoad _ _ _ _ _ _ _ _ _)).elim_bupd

set_option maxHeartbeats 800000 in
private theorem arm7_ok_346 (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc)
    (cap0 : Nat) (enc : PolyEncoder) (dec : PolyDecoder)
    (core388 pad4 mid376 enc392 dec400 : List (BitVec 8)) (wDone : BitVec 64) (pa sa : Nat)
    (hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
      .ok (.ct1Sampled { uc := uc, sending_ct1 := enc, receiving_ek := dec }))
    (hcore : core388.length = 388) (hpad4 : pad4.length = 4) (hmid : mid376.length = 376)
    (hwDone : wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8)
    (henc392_def : core388 ++ pad4 = enc392)
    (hdec400_def : leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone = dec400)
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (c.base pa sa ∗ PolyEncCoreHeap m.Block enc core388 ∗ up.liveHeaps ∗ PolyDecCoreHeap m.Block dec cap0 mid376 ∗
      ptsToUninit c.a0 32 ∗ W0 c.a0 32 (BitVec.ofNat 64 up.capRk) ∗ U0 c.a0 40 152 ∗ W0 c.a0 192 up.bufRk ∗
      U0 c.a0 200 1104 ∗ W0 c.a0 1304 up.bufMk ∗ W0 c.a0 1312 (BitVec.ofNat 64 uc.auth.macKey.length) ∗
      W0 c.a0 1320 (BitVec.ofNat 64 up.capHdr) ∗ W0 c.a0 1328 up.bufHdr ∗ W0 c.a0 1336 (BitVec.ofNat 64 uc.hdr.length) ∗
      W0 c.a0 1344 (BitVec.ofNat 64 up.capEs) ∗ W0 c.a0 1352 up.bufEs ∗ W0 c.a0 1360 (BitVec.ofNat 64 uc.es.length) ∗
      W0 c.a0 1368 (BitVec.ofNat 64 up.capCt1) ∗ W0 c.a0 1376 up.bufCt1 ∗
      P0 c.a0 1384 (leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch) ∗ U0 c.a0 1400 8 ∗
      P0 c.a0 1408 enc392 ∗ U0 c.a0 1800 96 ∗ P0 c.a0 1896 dec400 ∗ U0 c.a0 2296 16 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 346 [.int .w64 (BitVec.ofNat 64 cap0), .int .w64 c.sretPtr,
        .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 (c.allocaBase 0 + 1408#64),
        .int .w64 (c.allocaBase 0 + 1904#64), .int .w64 (polyEncTag64 enc),
        .int .w64 (BitVec.ofNat 64 up.capMk), .int .w64 (BitVec.ofNat 64 uc.auth.rootKey.length)] := by
  have hab0 := c.hab
  dsimp only [StatesV5Ctx.base, sretInitOwn, W0, U0, P0]; rw [hres]
  ipm enter as [[pers hctx, [h8, [hsretU, [hpb, hheap]]]],
    [hcoreE, [hlive, [hcoreD, [hg0, [h32, [hg40, [h192, [hg200,
    [h1304, [h1312, [h1320, [h1328, [h1336, [h1344, [h1352, [h1360, [h1368, [h1376,
    [h1384, [hg1400, [henc392, [hg1800, [hdec400, [hg2296, ha1]]]]]]]]]]]]]]]]]]]]]]]]]
  v5_split_u hg0, c.a0, [8, 16, 8] => [h0u, [h8u, hg24]]
  v5_split_uo hg40, c.a0, 40, [16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 4, 4, 8, 8, 8, 8, 4, 4, 8] =>
    [h40u, [hg56, [h64u, [h72u, [h80u, [h88u, [h96u, [h104u, [h112u, [h120u, [h128u, [hg136,
    [h140u, [h144u, [h152u, [h160u, [h168u, [hg176a, [h180u, h184u]]]]]]]]]]]]]]]]]]]
  v5_split_uo hg200, c.a0, 200,
    [8, 8, 8, 8, 8, 8, 328, 8, 24, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8, 8, 24, 8, 16, 368, 32] =>
    [h200u, [h208u, [h216u, [h224u, [h232u, [h240u, [hs100u, [hg576, [h584u, [h608u, [h616u, [h632u, [h648u, [h664u,
      [h680u, [h696u, [h712u, [h728u, [h744u, [h760u, [h776u, [h792u, [h808u, [h824u, [h840u, [hg848,
      [h856u, [h880u, [h888u, [h904u, hg1272a]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]
  have henc392_len : enc392.length = 392 := by rw [← henc392_def]; simp [hcore, hpad4]
  have hdec400_len : dec400.length = 400 := by rw [← hdec400_def]; simp [hmid]
  set dec32_0 := dec400.take 32
  have hdec32_len : dec32_0.length = 32 := by simp [dec32_0, hdec400_len]
  have hdec_sp := v2_split_dec400_32_368 (c.a0 + 1896#64) dec400 hdec400_len
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hdec_sp
  rw [show dec400.take 32 = dec32_0 from rfl] at hdec_sp
  ipm have [hdec32, hdec368] consuming [hdec400] by (Entails.of_eq hdec_sp)
  have h1384_q : leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch =
      leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch) 0) :=
    (leBytes128_word128_exact _ (by simp)).symm
  rw [h1384_q]
  v5_enter; v5_step_one; v5_step_one
  ipm goal apply by (v5_mat_p2l (c.a0 + 584#64) 24); ipm goal split left [h584u]; · ipm goal exact h584u
  ipm intro pure u250lo, pure hu250lo, h584
  ipm goal apply by (v5_mat_p2l (c.a0 + 608#64) 8); ipm goal split left [h608u]; · ipm goal exact h608u
  ipm intro pure u250m, pure hu250m, h608
  ipm goal apply by (v5_mat_p2l (c.a0 + 856#64) 24); ipm goal split left [h856u]; · ipm goal exact h856u
  ipm intro pure u360lo, pure hu360lo, h856
  ipm goal apply by (v5_mat_p2l (c.a0 + 880#64) 8); ipm goal split left [h880u]; · ipm goal exact h880u
  ipm intro pure u360m, pure hu360m, h880
  ipm goal apply by (v5_mat_p2l (c.a0 + 888#64) 16); ipm goal split left [h888u]; · ipm goal exact h888u
  ipm intro pure u360hi, pure hu360hi, h888
  v5_auto_steps
  have h912_eq : c.a0 + 904#64 = c.allocaBase 0 + 912#64 := by
    dsimp only [StatesV5Ctx.a0]; rw [BitVec.add_assoc]; rfl
  have h1936_eq : c.a0 + 1928#64 = c.allocaBase 0 + 1936#64 := by
    dsimp only [StatesV5Ctx.a0]; rw [BitVec.add_assoc]; rfl
  rw [h912_eq, h1936_eq]
  v5_call_memcpy (readSlice dec400 32 368), h904u, hdec368,
    (by simp [readSlice_length (by omega : 32 + 368 ≤ dec400.length)]),
    (h912_eq ▸ add_ofNat_bound hab0 (by decide) (by decide)),
    (h1936_eq ▸ add_ofNat_bound hab0 (by decide) (by decide))
  rw [← h912_eq, ← h1936_eq]
  v5_auto_steps; v5_jump_fast
  have hdec32_sl (o n : Nat) (ho : o + n ≤ 32) : readSlice dec32_0 o n = readSlice dec400 o n := by
    dsimp only [dec32_0]; unfold readSlice; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hrm (o n : Nat) (ho : o + n ≤ 376) : readSlice dec400 (8 + o) n = readSlice mid376 o n := by
    rw [← hdec400_def]; exact v2_dec400_readSlice_mid cap0 dec.ptsNeeded mid376 wDone hmid o n ho
  set s770 := readSlice mid376 352 24 ++ (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone)
  have hs770_len : s770.length = 40 := by simp [s770, readSlice_length (by omega : 352 + 24 ≤ mid376.length)]
  have hdec368_eq : readSlice dec400 32 368 = readSlice mid376 24 328 ++ s770 := by
    rw [← hdec400_def, List.append_assoc, List.append_assoc,
      readSlice_append_right (by rw [leBytes64_length]; omega), leBytes64_length, show 32 - 8 = 24 from rfl]
    dsimp only [s770, readSlice]
    rw [List.drop_append_of_le_length (by omega), List.take_of_length_le (by simp [hmid]),
      show (mid376.drop 352).take 24 = mid376.drop 352 from List.take_of_length_le (by simp [hmid]),
      show mid376.drop 352 = (mid376.drop 24).drop 328 by rw [List.drop_drop]]
    simp only [← List.append_assoc, List.take_append_drop]
  have hspDec368 : ptsTo (c.a0 + 904#64) .full (readSlice dec400 32 368) =
      (ptsTo (c.a0 + 904#64) .full (readSlice mid376 24 328) ∗ ptsTo (c.a0 + 1232#64) .full s770) := by
    rw [hdec368_eq, ptsTo_append (by simp [readSlice_length (by omega : 24 + 328 ≤ mid376.length), hs770_len]),
      readSlice_length (by omega : 24 + 328 ≤ mid376.length)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  ipm have [hd328, hs770_src] consuming [h904u] by (Entails.of_eq hspDec368)
  ipm goal apply by (bupd_elim_347 c _)
  v5_reclaim [hg1800 hdec32 hdec368 hg2296] => hg1800_512
  ipm goal apply by (AtomSep.bupd_intro _)
  v5_split_uo hg1800_512, c.a0, 1800, [96, 16, 16, 8, 376] => [hg1800a, [h1896u, [h1912u, [h1928u, hg1936]]]]
  v5_auto_ops
  have h256_eq : c.a0 + 248#64 = c.allocaBase 0 + 256#64 := by
    dsimp only [StatesV5Ctx.a0]; rw [BitVec.add_assoc]; rfl
  rw [h256_eq, h912_eq]
  v5_call_memcpy (readSlice mid376 24 328), hs100u, hd328,
    (by simp [readSlice_length (by omega : 24 + 328 ≤ mid376.length)]),
    (h256_eq ▸ add_ofNat_bound hab0 (by decide) (by decide)),
    (h912_eq ▸ add_ofNat_bound hab0 (by decide) (by decide))
  rw [← h256_eq, ← h912_eq]
  v5_auto_steps; v5_jump_fast
  set b584 := writeSlice (writeSlice u250lo 0 (leBytes128 (word128OfBytesLE (readSlice dec32_0 9 16) 0)))
    15 (leBytes64 (word64OfBytesLE (readSlice dec32_0 24 8) 0))
  set b856 := writeSlice (writeSlice u360lo 0 (leBytes128 (word128OfBytesLE (readSlice enc392 137 16) 0)))
    15 (leBytes64 (word64OfBytesLE (readSlice enc392 152 8) 0))
  set b888 := writeSlice (writeSlice u360hi 0 (leBytes64 (word64OfBytesLE (readSlice enc392 113 8) 0)))
    7 (leBytes64 (word64OfBytesLE (readSlice enc392 120 8) 0))
  have h584p : b584.length = 24 ∧ b584.take 23 = readSlice mid376 1 23 := by
    dsimp only [b584]
    rw [hdec32_sl 9 16 (by decide), hdec32_sl 24 8 (by decide), hrm 1 16 (by decide), hrm 16 8 (by decide)]
    exact v2_copy23_take23 u250lo mid376 1 hu250lo (by omega)
  have h856p : b856.length = 24 ∧ b856.take 23 = readSlice enc392 137 23 :=
    v2_copy23_take23 u360lo enc392 137 hu360lo (by omega)
  have h888p : b888.length = 16 ∧ b888.take 15 = readSlice enc392 113 15 := by
    dsimp only [b888]
    rw [leBytes64_word64_readSlice8 enc392 113 (by omega), leBytes64_word64_readSlice8 enc392 120 (by omega)]
    exact ws_s360_hi_take15 u360hi enc392 113 hu360hi (by omega)
  ipm have hs360P consuming [h856, h880, h888] by (v2_stage_merge_s360 c.a0 b856 u360m b888 h856p.1 hu360m h888p.1)
  have hms250 := v2_merge_s250_24_8_L c.a0 b584 u250m enc392 160 h584p.1 hu250m (by omega)
  simp only [Nat.reduceAdd, sepConj_assoc] at hms250
  ipm have hs250P consuming [h584, h608, h616u, h632u, h648u, h664u, h680u, h696u, h712u, h728u, h744u, h760u, h776u, h792u, h808u, h824u, h840u] by hms250
  have hs770_m : (ptsTo (c.a0 + 1896#64) .full (leBytes128 (word128OfBytesLE (readSlice s770 0 16) 0)) ∗
      ptsTo (c.a0 + 1912#64) .full (leBytes128 (word128OfBytesLE (readSlice s770 16 16) 0)) ∗
      ptsTo (c.a0 + 1928#64) .full (leBytes64 (word64OfBytesLE (readSlice s770 32 8) 0))) ⊢
      ptsTo (c.a0 + 1896#64) .full s770 := by
    have hq := ptsToQChunks_entails (c.a0 + 1896#64) s770 0 2 (by decide) (by omega)
    simp only [ptsToQChunks, BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hq
    ipm enter as [ha, [hb, hc]]; ipm have h32 consuming [ha, hb] by hq
    rw [leBytes64_word64_readSlice8 s770 32 (by omega)]
    have hm := merge_pts_off (base := c.a0) (o1 := 1896) (o2 := 1928) (n1 := 32) (n2 := 8)
      (readSlice s770 0 32) (readSlice s770 32 8) (readSlice_length (by omega)) (readSlice_length (by omega))
    rw [readSlice_adj_append s770 0 32 8 (by omega),
      show readSlice s770 0 40 = s770 by unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hs770_len)]] at hm
    ipm have hall consuming [h32, hc] by (Entails.of_eq hm)
    ipm goal exact hall
  ipm have hs770P consuming [h1896u, h1912u, h1928u] by hs770_m
  v5_reclaim [h0u h8u hg24 h32 h40u hg56 h64u h72u h80u h88u h96u h104u h112u h120u h128u hg136] => hgap0
  v5_reclaim [h144u h152u] => hgap144; v5_reclaim [h168u hg176a] => hgap168
  v5_reclaim [h192 h200u] => hgap192; v5_reclaim [h216u h224u] => hgap216
  v5_reclaim [h240u] => hgap240
  v5_reclaim [hd328 hs770_src hg1272a h1304 h1312 h1320 h1328 h1336 h1344 h1352 h1360 h1368 h1376 h1384 hg1400 henc392 hg1800a] => hgap904
  set s250 := b584 ++ u250m ++ readSlice enc392 160 232
  set s360 := b856 ++ u360m ++ b888
  have hs250_len : s250.length = 0x108 := by simp [s250, h584p.1, hu250m, readSlice_length (by omega : 160 + 232 ≤ enc392.length)]
  have hs360_len : s360.length = 48 := by simp [s360, h856p.1, hu360m, h888p.1]
  set b94 := leBytes32 (BitVec.zeroExtend 32 ((readSlice dec32_0 8 1).headD 0#8))
  rw [show c.allocaBase 0 + 864#64 = c.a0 + 856#64 by dsimp only [StatesV5Ctx.a0]; rw [BitVec.add_assoc]; rfl,
    show c.allocaBase 0 + 592#64 = c.a0 + 584#64 by dsimp only [StatesV5Ctx.a0]; rw [BitVec.add_assoc]; rfl]
  ipm goal apply by (wp_ok_429 c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    b94 (BitVec.ofNat 64 cap0) (leBytes32 (BitVec.zeroExtend 32 ((readSlice enc392 136 1).headD 0#8)))
    (BitVec.ofNat 64 up.capHdr) (BitVec.ofNat 64 up.capCt1) (BitVec.ofNat 64 uc.auth.rootKey.length)
    (readSlice mid376 24 328) s250 s360 s770 up.bufMk
    (PolyEncCoreHeap m.Block enc core388 ∗ up.liveHeaps ∗ PolyDecCoreHeap m.Block dec cap0 mid376)
    pa sa (by simp [b94]) (by simp)
    (readSlice_length (by omega)) hs250_len hs360_len hs770_len hpa hsa ?_)
  · dsimp only [V2OkStageOwn, V2OkStageGaps]; ipm frame!
  · rw [hres, ← sepConj_assoc]
    refine Entails.trans (sepConj_mono_left _
      (v2_sret_pack_enc000 m.Block c.sretPtr _ _ _ _ _ _ _ _ _ _ _ _ enc core388 pad4
        c.hsret hs250_len hs360_len hcore hpad4 rfl ?_)) ?_
    · rw [henc392_def]
      have hs250_d : s250.drop 32 = readSlice enc392 160 232 := by
        dsimp only [s250]; rw [List.drop_append, List.drop_of_length_le (by simp [h584p.1, hu250m]),
          show (b584 ++ u250m).length = 32 by simp [h584p.1, hu250m], Nat.sub_self, List.drop_zero, List.nil_append]
      have hs360_lo : s360.take 23 = readSlice enc392 137 23 := by
        dsimp only [s360]; rw [List.append_assoc, List.take_append_of_le_length (by omega)]; exact h856p.2
      have hs360_hi : (s360.drop 32).take 15 = readSlice enc392 113 15 := by
        dsimp only [s360]; rw [List.drop_append, List.drop_of_length_le (by simp [h856p.1, hu360m]),
          show (b856 ++ u360m).length = 32 by simp [h856p.1, hu360m], Nat.sub_self, List.drop_zero, List.nil_append]
        exact h888p.2
      exact v2_sretBytes008_190_of_enc392 _ enc392 s250 s360 henc392_len hs250_d hs360_lo hs360_hi
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (v2_x28_take7_of_readSlice enc392 88 (by omega)) rfl rfl rfl
    · have hb94_0 : [b94.getD 0 0#8] = readSlice mid376 0 1 := by
        dsimp only [b94]; rw [hdec32_sl 8 1 (by decide), hrm 0 1 (by decide)]
        exact v2_leBytes32_getD0_readSlice1 mid376 0 (by omega)
      have hs250_lo' : s250.take 23 = readSlice mid376 1 23 := by
        dsimp only [s250]; rw [List.append_assoc, List.take_append_of_le_length (by omega), h584p.2]
      have hm200 : ptsTo (c.sretPtr + 0x200#64) .full
          (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch) 0)) =
          (ptsToU64 (c.sretPtr + 0x200#64) .full (BitVec.ofNat 64 uc.ct1.length) ∗
            ptsToU64 (c.sretPtr + 0x208#64) .full uc.epoch) := by
        rw [← h1384_q, ptsTo_leBytes64_pair, BitVec.add_assoc]; rfl
      have hm218 : ptsTo (c.sretPtr + 0x218#64) .full ([b94.getD 0 0#8] ++ s250.take 23) =
          ptsTo (c.sretPtr + 0x218#64) .full (readSlice mid376 0 24) := by
        rw [hb94_0, hs250_lo', readSlice_adj_append mid376 0 1 23 (by omega)]
      have hm378 : ptsTo (c.sretPtr + 0x378#64) .full s770 =
          (ptsTo (c.sretPtr + 0x378#64) .full (readSlice mid376 352 24) ∗
            ptsToU64 (c.sretPtr + 0x390#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
            ptsToU64 (c.sretPtr + 0x398#64) .full wDone) := by
        have hl24 : (readSlice mid376 352 24).length = 24 := readSlice_length (by omega)
        dsimp only [s770]; rw [ptsTo_append (by rw [hl24]; simp), hl24, ptsTo_leBytes64_pair]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      have hm_dec_mid : (ptsTo (c.sretPtr + 0x218#64) .full (readSlice mid376 0 24) ∗
          ptsTo (c.sretPtr + 0x230#64) .full (readSlice mid376 24 328) ∗
          ptsTo (c.sretPtr + 0x378#64) .full (readSlice mid376 352 24)) =
          ptsTo (c.sretPtr + 0x218#64) .full mid376 := by
        rw [merge_pts_off (base := c.sretPtr) (o1 := 0x230) (o2 := 0x378) (n1 := 328) (n2 := 24) _ _
            (readSlice_length (by omega)) (readSlice_length (by omega)),
          readSlice_adj_append mid376 24 328 24 (by omega),
          merge_pts_off (base := c.sretPtr) (o1 := 0x218) (o2 := 0x230) (n1 := 24) (n2 := 352) _ _
            (readSlice_length (by omega)) (readSlice_length (by omega)),
          readSlice_adj_append mid376 0 24 352 (by omega),
          show readSlice mid376 0 376 = mid376 by unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hmid)]]
      have hp_rk := pack_byteVec_hdr m (c.sretPtr + 0x190#64) uc.auth.rootKey up.capRk up.bufRk (add_ofNat_bound c.hsret (by decide)) up.rk_le up.rk63 up.rk_ne up.rk_bnd
      have hp_mk := pack_byteVec_hdr m (c.sretPtr + 0x1a8#64) uc.auth.macKey up.capMk up.bufMk (add_ofNat_bound c.hsret (by decide)) up.mk_le up.mk63 up.mk_ne up.mk_bnd
      have hp_hdr := pack_byteVec_hdr m (c.sretPtr + 0x1c0#64) uc.hdr up.capHdr up.bufHdr (add_ofNat_bound c.hsret (by decide)) up.hdr_le up.hdr63 up.hdr_ne up.hdr_bnd
      have hp_es := pack_byteVec_hdr m (c.sretPtr + 0x1d8#64) uc.es up.capEs up.bufEs (add_ofNat_bound c.hsret (by decide)) up.es_le up.es63 up.es_ne up.es_bnd
      have hp_ct1 := pack_byteVec_hdr m (c.sretPtr + 0x1f0#64) uc.ct1 up.capCt1 up.bufCt1 (add_ofNat_bound c.hsret (by decide)) up.ct_le up.ct63 up.ct_ne up.ct_bnd
      have hp_dec := pack_polyDecoder_u64Done m.Block (c.sretPtr + 0x210#64) dec cap0 mid376 (BitVec.ofNat 64 cap0) (BitVec.ofNat 64 dec.ptsNeeded) wDone (add_ofNat_bound c.hsret (by decide)) hmid rfl rfl hwDone
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hp_rk hp_mk hp_hdr hp_es hp_ct1 hp_dec
      dsimp only [StatesResultOwn, StatesOwn, UnchunkedCt1SentOwn, AuthenticatorOwn,
        Ct1SentUcParts.liveHeaps, spqrAuthApi, mkOk429Regs]
      ipm enter as [[hEncO, [s190, [s198, [s1a0, [s1a8, [s1b0, [s1b8, [s1c0, [s1c8, [s1d0, [s1d8, [s1e0, [s1e8, [s1f0, [s1f8, [s200, [s210, [s218, [s230, s378]]]]]]]]]]]]]]]]]]],
        [[hrkB, [hmkB, [hhdrB, [hesB, hctB]]]], hcoreD]]
      rw [hm200, hm218, hm378]
      ipm have [s200a, s208a] from hyp s200
      ipm have [s378a, [s390a, s398a]] from hyp s378
      ipm have sdecMid consuming [s218, s230, s378a] by (Entails.of_eq hm_dec_mid)
      ipm have hrkOwn consuming [s190, s198, s1a0, hrkB] by hp_rk
      ipm have hmkOwn consuming [s1a8, s1b0, s1b8, hmkB] by hp_mk
      ipm have hhdrOwn consuming [s1c0, s1c8, s1d0, hhdrB] by hp_hdr
      ipm have hesOwn consuming [s1d8, s1e0, s1e8, hesB] by hp_es
      ipm have hctOwn consuming [s1f0, s1f8, s200a, hctB] by hp_ct1
      ipm have hdecOwn consuming [s210, sdecMid, s390a, s398a, hcoreD] by hp_dec
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      ipm goal split left []; · ipm goal pure; exact c.hsret
      ipm goal split left [hEncO]; · ipm goal exact hEncO
      ipm goal split left [hrkOwn, hmkOwn, hhdrOwn, hesOwn, hctOwn, s208a]
      · ipm goal split left []; · ipm goal pure; exact add_ofNat_bound c.hsret (by decide)
        ipm goal split left [hrkOwn, hmkOwn]
        · ipm goal split left []; · ipm goal pure; exact add_ofNat_bound c.hsret (by decide)
          ipm frame!
        · ipm frame!
      · ipm goal exact hdecOwn

private theorem v5_bupd_hyp {P Q : SepProp} : ((|==> P) ∗ (P -∗ |==> Q)) ⊢ |==> Q :=
  ((AtomSep.bupd_frame_r P (P -∗ |==> Q)).trans
    (AtomSep.bupd_mono ((Entails.of_eq (AtomSep.sepConj_comm P _)).trans (AtomSep.sepImp_elim (Entails.refl _))))).trans
    (AtomSep.IPM.instElimBupdBupdAtomSep Q).elim_bupd

private theorem bupd_elim_p1l {ext cfg ab onExit p1 a1 w av rest env k} :
    (|==> ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased ext cfg ab onExit
      (.pure p1 a1 :: .load w av :: rest) env k) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased ext cfg ab onExit
        (.pure p1 a1 :: .load w av :: rest) env k :=
  (ProofLib.Arm64.V5.instElimBupdArm64BaseWpOpsPure _ _ _ _ _ _ _ _ _
    (hRest := ProofLib.Arm64.V5.instElimBupdArm64WpOpsLoad _ _ _ _ _ _ _ _ _)).elim_bupd

private theorem bupd_elim_345 (args : List Val) : (|==> SWP c 345 args) ⊢ SWP c 345 args := by
  dsimp only [SWP]
  refine Entails.trans (AtomSep.bupd_mono (ProofLib.V4.wpBlockTerm_elim ProofLib.Arm64.V4.arm64V4Arch .erased _ _ _ _ _ _ _ _ _)) ?_
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold ProofLib.Arm64.V4.arm64V4Arch .erased _ _ _ _ _ _ _ _ _)
  dsimp only [ProofLib.V4.wpBlockStep]
  rw [spqr_blk_eq% 345,
    ProofLib.Arm64.V4.arm64V4Arch.emitLeak_erased]
  change (|==> (emp ∗ _)) ⊢ (emp ∗ _); rw [AtomSep.emp_sepConj]
  exact (ProofLib.Arm64.V5.instElimBupdArm64BaseWpOpsPure _ _ _ _ _ _ _ _ _
    (hRest := ProofLib.Arm64.V5.instElimBupdArm64BaseWpOpsPure _ _ _ _ _ _ _ _ _
      (hRest := ProofLib.Arm64.V5.instElimBupdArm64WpOpsLoad _ _ _ _ _ _ _ _ _))).elim_bupd

private theorem bupd_elim_346 (args : List Val) : (|==> SWP c 346 args) ⊢ SWP c 346 args := by
  dsimp only [SWP]
  refine Entails.trans (AtomSep.bupd_mono (ProofLib.V4.wpBlockTerm_elim ProofLib.Arm64.V4.arm64V4Arch .erased _ _ _ _ _ _ _ _ _)) ?_
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold ProofLib.Arm64.V4.arm64V4Arch .erased _ _ _ _ _ _ _ _ _)
  dsimp only [ProofLib.V4.wpBlockStep]
  rw [spqr_blk_eq% 346,
    ProofLib.Arm64.V4.arm64V4Arch.emitLeak_erased]
  change (|==> (emp ∗ _)) ⊢ (emp ∗ _); rw [AtomSep.emp_sepConj]
  exact (ProofLib.Arm64.V5.instElimBupdArm64BaseWpOpsPure _ _ _ _ _ _ _ _ _
    (hRest := ProofLib.Arm64.V4.Bridges.instElimBupd_wpOps_store_erased _ _ _ _ _ _ _ _ _ _)).elim_bupd

private theorem bupd_elim_461 (args : List Val) : (|==> SWP c 461 args) ⊢ SWP c 461 args := by
  dsimp only [SWP]
  refine Entails.trans (AtomSep.bupd_mono (ProofLib.V4.wpBlockTerm_elim ProofLib.Arm64.V4.arm64V4Arch .erased _ _ _ _ _ _ _ _ _)) ?_
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold ProofLib.Arm64.V4.arm64V4Arch .erased _ _ _ _ _ _ _ _ _)
  dsimp only [ProofLib.V4.wpBlockStep]
  rw [spqr_blk_eq% 461,
    ProofLib.Arm64.V4.arm64V4Arch.emitLeak_erased]
  change (|==> (emp ∗ _)) ⊢ (emp ∗ _); rw [AtomSep.emp_sepConj]
  exact (ProofLib.Arm64.V5.instElimBupdArm64BaseWpOpsPure _ _ _ _ _ _ _ _ _
    (hRest := ProofLib.Arm64.V5.instElimBupdArm64WpOpsLoad _ _ _ _ _ _ _ _ _)).elim_bupd

set_option maxHeartbeats 800000 in
private theorem arm7_b344_ok (v : V1State.Chunked.Ct1Sampled) (u : V1State.Unchunked.Ct1Sent)
    (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc) (epb : PolynomialEncoder) (enc : PolyEncoder)
    (core388 pad4 enc392 dec32 : List (BitVec 8)) (dCap : BitVec 64) (pa1 sa1 : Nat)
    (hpb : c.pb.innerState = some (.ct1Sampled v))
    (huc : v.uc = some u) (hct1Res : Ct1Sent.from_pb (spqrAuthApi F) u = .ok uc)
    (henc_c : v.sendingCt1 = some epb)
    (hencRes : PolyEncoder.fromPb (pbToProtoPolyEncoder epb) = .ok (.ok enc))
    (hdecOk : match v.receivingEk with | none => True | some d => d.ptsNeeded = 0x240#32)
    (hcoreL : core388.length = 388) (hpadL : pad4.length = 4)
    (henc392_def : core388 ++ pad4 = enc392) (h32 : dec32.length = 32)
    (hpa_ge : optDecPhys c.deps v.receivingEk ≤ pa1) (hsa_ge : optDecSlots c.deps v.receivingEk ≤ sa1)
    (hpa_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa1 - optDecPhys c.deps v.receivingEk)
    (hsa_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa1 - optDecSlots c.deps v.receivingEk) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 0xc0 ∗ ptsTo (c.pbPtr + 0xc0#64) .full dec32 ∗
      m.Heap pa1 sa1 ∗ PolyEncCoreHeap m.Block enc core388 ∗ up.liveHeaps ∗ OptDecHeap m.Block v.receivingEk dCap dec32 ∗
      ptsToUninit c.a0 32 ∗ W0 c.a0 32 (BitVec.ofNat 64 up.capRk) ∗ U0 c.a0 40 1232 ∗ Arm7Uc1272 c.a0 uc up ∗
      U0 c.a0 1400 504 ∗ P0 c.a0 1904 enc392 ∗ U0 c.a0 2296 16 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 344 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (c.allocaBase 0 + 864#64), .int .w64 (c.allocaBase 0 + 1808#64),
        .int .w64 c.pbPtr, .int .w64 (c.allocaBase 0 + 1408#64),
        .int .w64 dCap, .int .w64 (polyEncTag64 enc), .int .w64 (BitVec.ofNat 64 up.capMk),
        .int .w64 up.bufRk, .int .w64 (BitVec.ofNat 64 uc.auth.rootKey.length)] := by
  have hab0 := c.hab
  dsimp only [W0, U0, P0]
  ipm enter as [pers hctx, [h8, [hsretU, [hpbLo, [hd32, [hheap, [hcoreE', [hlive, [hdecH,
    [hg0b, [h32u, [hg40, [huc1272, [hg1400_504, [hencSrc, [hg2296, ha1]]]]]]]]]]]]]]]]
  have henc392_len : enc392.length = 392 := by rw [← henc392_def]; simp [hcoreL, hpadL]
  v5_split_uo hg40, c.a0, 40, [152, 8, 704, 24, 344] => [hg40a, [h192u, [hg200, [h904u, hg928]]]]
  v5_split_uo hg1400_504, c.a0, 1400, [8, 24, 368, 104] => [h1400u, [h1408u, [h1432u, hg1800a]]]
  set enc24_0 := enc392.take 24
  have henc24_len : enc24_0.length = 24 := by simp [enc24_0, henc392_len]
  have hspE := v2_split_enc392_24_368 (c.a0 + 1904#64) enc392 henc392_len
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hspE
  rw [show enc392.take 24 = enc24_0 from rfl] at hspE
  ipm have [henc24, henc368] consuming [hencSrc] by (Entails.of_eq hspE)
  v5_enter
  ipm goal apply by (v5_mat_p2l (c.a0 + 904#64) 24); ipm goal split left [h904u]; · ipm goal exact h904u
  ipm intro pure u24s, pure hu24s, h904
  ipm goal apply by (v5_mat_p2l (c.a0 + 1408#64) 24); ipm goal split left [h1408u]; · ipm goal exact h1408u
  ipm intro pure u24d, pure hu24d, h1408
  have hov := copy23_q16_u8_ov15 u24s enc24_0 hu24s (by omega)
  v5_auto_steps
  have h1440_eq : c.a0 + 1432#64 = c.allocaBase 0 + 1440#64 := by
    dsimp only [StatesV5Ctx.a0]; rw [BitVec.add_assoc]; rfl
  have h1936_eq : c.a0 + 1928#64 = c.allocaBase 0 + 1936#64 := by
    dsimp only [StatesV5Ctx.a0]; rw [BitVec.add_assoc]; rfl
  have h368l : (readSlice enc392 24 368).length = 368 := readSlice_length (by omega)
  rw [h1440_eq, h1936_eq]
  v5_call_memcpy (readSlice enc392 24 368), h1432u, henc368, (by rw [h368l]; rfl),
    (h1440_eq ▸ add_ofNat_bound hab0 (by decide) (by decide)),
    (h1936_eq ▸ add_ofNat_bound hab0 (by decide) (by decide))
  rw [← h1440_eq, ← h1936_eq]
  v5_auto_steps
  rw [hov.2.1, hov.2.2]
  have hm1408 := v2_merge_enc392_b24_368 (c.a0 + 1408#64) u24d enc392 hu24d henc392_len
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm1408
  rw [show enc392.take 24 = enc24_0 from rfl] at hm1408
  ipm have henc1408 consuming [h1408, h1432u] by hm1408
  cases hdec_c : v.receivingEk with
  | none =>
    dsimp only [OptDecHeap]; ipm have pure hdNone from hyp hdecH; rw [hdNone]; v5_br_t
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.from_pb,
        hdec_c, huc, hct1Res, encoderFromPbStateDecode, henc_c, spqrPolyApi, hencRes,
        decoderFromPbStateDecode, StatesResult.ofPanic, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
    simp only [hdec_c, optDecPhys, optDecSlots] at hpa_sub hsa_sub
    rw [← henc392_def]
    have hspE' := v2_polyEnc_merge_392 (c.a0 + 1408#64) core388 pad4 hcoreL hpadL
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hspE'
    ipm have [hcP, hp4] consuming [henc1408] by (Entails.of_eq hspE'.symm)
    ipm have [pure h16, [hpoly, hidx]] consuming [hcP, hcoreE'] by
      (extract_polySlice_from_core388 m.Block (c.a0 + 1408#64) enc core388
        (add_ofNat_bound hab0 (by decide)) hcoreL)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    v5_auto_ops
    have h1416_eq : c.a0 + 1408#64 = c.allocaBase 0 + 1416#64 := by
      dsimp only [StatesV5Ctx.a0]; rw [BitVec.add_assoc]; rfl
    rw [h1416_eq]
    ipm goal apply by (wpOps_call_ipm (sym := 12) (cc := 5)
      (spec := dropGlueV5Spec m (c.allocaBase 0 + 1416#64) 0x180
        (PolySliceOwn m.Block (c.allocaBase 0 + 1416#64) .full (polyEncPolys enc)) pa1 sa1)
      ⟨_, polyEncPolys enc, pa1, sa1, h16, rfl⟩)
    ipm goal split left [hpoly, hheap]
    · dsimp only [dropGlueV5Spec, v5A64, envGetList, envGet, List.map, List.getD,
        List.getElem?_cons_zero, Option.getD_some, ProofLib.V4.Val.as64]
      ipm goal split left []
      · ipm goal pure; exact ⟨rfl, h1416_eq ▸ add_ofNat_bound hab0 (by decide)⟩
      · ipm frame!
    ipm intro pure rets12, hPost12
    dsimp only [dropGlueV5Spec]
    ipm have [pure hrets12, ⟨pure pa2, [pure hpa2, [hpoly, hheap]]⟩] from hyp hPost12
    subst hrets12; dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
    rw [← h1416_eq]
    dsimp only [Arm7Uc1272, W0]
    ipm have [h1272, [h1280, [h1288, [h1296, [h1304, [h1312, [h1320, [h1328, [h1336, [h1344, [h1352, [h1360, [h1368, [h1376, [h1384, h1392]]]]]]]]]]]]]]] from hyp huc1272
    ipm goal apply by bupd_elim_p1l
    ipm have hdropU consuming [hlive] by up.reclaimHeaps
    ipm goal apply by (v5_bupd_hyp (P := up.dropHeaps)); ipm goal split left [hdropU]; · ipm goal exact hdropU
    ipm intro hdrop
    dsimp only [Ct1SentUcParts.dropHeaps]
    ipm have [hrkD, [hmkD, [hhdrD, [hesD, hctD]]]] from hyp hdrop
    v5_reclaim [hpbLo hd32] => hpbAll
    v5_reclaim [hg200 h904 hg928] => hg200_1072
    v5_reclaim [hg1800a henc24 henc368 hg2296] => hg1800_512
    v5_reclaim [h1312] => u1312; v5_reclaim [h1336] => u1336; v5_reclaim [h1360] => u1360
    v5_reclaim [h1384 h1392 h1400u hpoly hidx hp4 hg1800_512] => hg1384_928
    ipm goal apply by (AtomSep.bupd_intro _)
    v5_auto_steps
    have h459 : (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        ptsToUninit c.pbPtr 224 ∗ m.Heap pa2 sa1 ∗
        (if up.capMk = 0 then emp else ptsToUninit up.bufMk up.capMk ∗ m.Block up.bufMk up.capMk) ∗
        (if up.capHdr = 0 then emp else ptsToUninit up.bufHdr up.capHdr ∗ m.Block up.bufHdr up.capHdr) ∗
        (if up.capEs = 0 then emp else ptsToUninit up.bufEs up.capEs ∗ m.Block up.bufEs up.capEs) ∗
        (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗
        ptsToUninit c.a0 32 ∗ ptsTo (c.a0 + 32#64) .full (leBytes64 (BitVec.ofNat 64 up.capRk)) ∗
        ptsToUninit (c.a0 + 40#64) 152 ∗ ptsTo (c.a0 + 192#64) .full (leBytes64 up.bufRk) ∗
        ptsToUninit (c.a0 + 200#64) 1072 ∗
        ptsTo (c.a0 + 1272#64) .full (leBytes64 (BitVec.ofNat 64 up.capRk)) ∗
        ptsTo (c.a0 + 1280#64) .full (leBytes64 up.bufRk) ∗
        ptsTo (c.a0 + 1288#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length)) ∗
        ptsTo (c.a0 + 1296#64) .full (leBytes64 (BitVec.ofNat 64 up.capMk)) ∗
        ptsTo (c.a0 + 1304#64) .full (leBytes64 up.bufMk) ∗ ptsToUninit (c.a0 + 1312#64) 8 ∗
        ptsTo (c.a0 + 1320#64) .full (leBytes64 (BitVec.ofNat 64 up.capHdr)) ∗
        ptsTo (c.a0 + 1328#64) .full (leBytes64 up.bufHdr) ∗ ptsToUninit (c.a0 + 1336#64) 8 ∗
        ptsTo (c.a0 + 1344#64) .full (leBytes64 (BitVec.ofNat 64 up.capEs)) ∗
        ptsTo (c.a0 + 1352#64) .full (leBytes64 up.bufEs) ∗ ptsToUninit (c.a0 + 1360#64) 8 ∗
        ptsTo (c.a0 + 1368#64) .full (leBytes64 (BitVec.ofNat 64 up.capCt1)) ∗
        ptsTo (c.a0 + 1376#64) .full (leBytes64 up.bufCt1) ∗
        ptsToUninit (c.a0 + 1384#64) 928 ∗ ptsToUninit c.a1 8) ⊢
        SWP c 459 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 864#64),
          .int .w64 (BitVec.ofNat 64 up.capMk), .int .w64 (BitVec.ofNat 64 uc.auth.rootKey.length)] := by
      ipm enter as [pers hctx, [h8, [hsretU, [hpbAll, [hheap, [hmkD, [hhdrD, [hesD, [hctD,
        [hg0b, [h32u, [hg40a, [h192u, [hg200_1072, [h1272, [h1280, [h1288, [h1296, [h1304, [u1312,
        [h1320, [h1328, [u1336, [h1344, [h1352, [u1360, [h1368, [h1376, [hg1384_928, ha1]]]]]]]]]]]]]]]]]]]]]]]]]]]]]
      v5_auto_ops
      v5_opt_dealloc m, up.bufMk, up.capMk, pa2, sa1, hmkD, hheap, up.mk63, up.mk_ne => (
        ipm goal apply by (bupd_elim_461 c _)
        v5_reclaim [hg0b h32u hg40a h192u hg200_1072 h1272 h1280 h1288 h1296 h1304 u1312] => hg0_1320
        ipm goal apply by (AtomSep.bupd_intro _)
        ipm goal apply by (arm7_err_461 c uc up pa2 sa1 ⟨herr_pb, by omega, by omega⟩)
        dsimp only [StatesV5Ctx.base, W0, U0]; ipm frame!)
    v5_opt_dealloc m, up.bufRk, up.capRk, pa2, sa1, hrkD, hheap, up.rk63, up.rk_ne => (
      ipm goal apply by h459; ipm frame!)
  | some d =>
    ipm have ⟨pure capD, ⟨pure bufD, [pure hdP, hnest]⟩⟩ consuming [hdecH] by (unpack_optDecHeap_some m d dCap dec32)
    rcases hdP with ⟨hc59, _, _, rfl, _, _, _, ht25⟩
    v5_br_false (ofNat64_add1_eq_false (by omega))
    have hpts240 : d.ptsNeeded = 0x240#32 := by simpa [hdec_c] using hdecOk
    ipm goal apply by (bupd_elim_345 c _)
    v5_reclaim [hg200 h904 hg928] => hg200_1072
    v5_reclaim [hg1800a henc24 henc368 hg2296] => hg1800_512
    ipm goal apply by (AtomSep.bupd_intro _)
    v5_split_uo hg1800_512, c.a0, 1800, [56, 8, 24, 8, 400, 16] => [hg1800b, [h1856u, [h1864u, [h1888u, [h1896u, hg2296b]]]]]
    v5_enter
    ipm goal apply by (v5_mat_p2l (c.a0 + 1864#64) 24); ipm goal split left [h1864u]; · ipm goal exact h1864u
    ipm intro pure u24, pure hu24, h1864
    v5_auto_steps
    have hpkD := v2_pack_protoPolyDec_copy m (c.a0 + 1856#64) d capD bufD u24 dec32
      (add_ofNat_bound hab0 (by decide)) hc59 hu24 h32 ht25
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hpkD
    ipm have hdec1856 consuming [h1856u, h1864, h1888u, hnest] by hpkD
    obtain ⟨decRes, hdecRes⟩ := polyDecoderFromPb_isOk (pbToProtoPolyDecoder d)
    simp only [hdec_c, optDecPhys, optDecSlots] at hpa_ge hsa_ge hpa_sub hsa_sub
    have h1904_eq : c.a0 + 1896#64 = c.allocaBase 0 + 1904#64 := by dsimp only [StatesV5Ctx.a0]; rw [BitVec.add_assoc]; rfl
    have h1864_eq : c.a0 + 1856#64 = c.allocaBase 0 + 1864#64 := by dsimp only [StatesV5Ctx.a0]; rw [BitVec.add_assoc]; rfl
    rw [h1904_eq, h1864_eq]
    ipm goal apply by (wpOps_call_ipm (sym := 10) (cc := 7)
      (spec := polyDecFromPbV5Spec m (c.allocaBase 0 + 1904#64) (c.allocaBase 0 + 1864#64)
        (pbToProtoPolyDecoder d) decRes pa1 sa1 (c.deps.decPhysNeed (pbToProtoPolyDecoder d)) (c.deps.decSlotsNeed (pbToProtoPolyDecoder d)))
      ⟨_, _, pbToProtoPolyDecoder d, decRes, pa1, sa1, rfl⟩)
    ipm goal split left [h1896u, hdec1856, hheap]
    · dsimp only [polyDecFromPbV5Spec, v5A64, envGetList, envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
      ipm goal apply by (AtomSep.bupd_intro _)
      ipm goal split left []
      · ipm goal pure
        exact ⟨rfl, rfl, hdecRes, h1904_eq ▸ add_ofNat_bound hab0 (by decide), h1864_eq ▸ add_ofNat_bound hab0 (by decide), hpa_ge, hsa_ge⟩
      · ipm frame!
    ipm intro pure retsDec, hPostDec
    dsimp only [polyDecFromPbV5Spec]
    ipm have ⟨pure _v0, ⟨pure _v1, ⟨pure _v2, ⟨pure _v3, ⟨pure _v4, [pure hretsDec, ⟨pure pa2, ⟨pure sa2, [pure hpa2, [hdecOut, [h1856_40, hheap]]]⟩⟩]⟩⟩⟩⟩⟩ from hyp hPostDec
    subst hretsDec; dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
    rw [← h1904_eq, ← h1864_eq]
    cases decRes with
    | error errP =>
      dsimp only [PolyDecoderFromPbOutOwn]
      ipm have [pure _hb400, [hneg1, [herrB, herrRest]]] from hyp hdecOut
      dsimp only [ptsToU64, AtomSep.ptsToU8]
      v5_auto_steps; v5_br_t
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.from_pb,
          hdec_c, hpts240, ENCAPSULATION_KEY_SIZE, huc, hct1Res, encoderFromPbStateDecode, henc_c, spqrPolyApi, hencRes,
          decoderFromPbStateDecode, hdecRes, StatesResult.ofPanic, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
      rw [← henc392_def]
      dsimp only [Arm7Uc1272, Ct1SentUcParts.liveHeaps, W0]
      ipm have [h1272, [h1280, [h1288, [h1296, [h1304, [h1312, [h1320, [h1328, [h1336, [h1344, [h1352, [h1360, [h1368, [h1376, [h1384, h1392]]]]]]]]]]]]]]] from hyp huc1272
      ipm have [hrkB, [hmkB, [hhdrB, [hesB, hctB]]]] from hyp hlive
      have hencP := polyEncoderTag64_to_own m (c.a0 + 1400#64) enc core388 pad4 (add_ofNat_bound hab0 (by decide)) hcoreL hpadL
      have hp_rk := pack_byteVec_hdr m (c.a0 + 1272#64) uc.auth.rootKey up.capRk up.bufRk (add_ofNat_bound hab0 (by decide)) up.rk_le up.rk63 up.rk_ne up.rk_bnd
      have hp_mk := pack_byteVec_hdr m (c.a0 + 1296#64) uc.auth.macKey up.capMk up.bufMk (add_ofNat_bound hab0 (by decide)) up.mk_le up.mk63 up.mk_ne up.mk_bnd
      have hp_hdr := pack_byteVec_hdr m (c.a0 + 1320#64) uc.hdr up.capHdr up.bufHdr (add_ofNat_bound hab0 (by decide)) up.hdr_le up.hdr63 up.hdr_ne up.hdr_bnd
      have hp_es := pack_byteVec_hdr m (c.a0 + 1344#64) uc.es up.capEs up.bufEs (add_ofNat_bound hab0 (by decide)) up.es_le up.es63 up.es_ne up.es_bnd
      have hp_ct1 := pack_byteVec_hdr m (c.a0 + 1368#64) uc.ct1 up.capCt1 up.bufCt1 (add_ofNat_bound hab0 (by decide)) up.ct_le up.ct63 up.ct_ne up.ct_bnd
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hencP hp_rk hp_mk hp_hdr hp_es hp_ct1
      ipm have hencOwn consuming [h1400u, henc1408, hcoreE'] by hencP
      ipm have hrkOwn consuming [h1272, h1280, h1288, hrkB] by hp_rk
      ipm have hmkOwn consuming [h1296, h1304, h1312, hmkB] by hp_mk
      ipm have hhdrOwn consuming [h1320, h1328, h1336, hhdrB] by hp_hdr
      ipm have hesOwn consuming [h1344, h1352, h1360, hesB] by hp_es
      ipm have hctOwn consuming [h1368, h1376, h1384, hctB] by hp_ct1
      have hucOwn : (SpqrByteVecOwn m.Block (c.a0 + 1272#64) .full uc.auth.rootKey ∗
          SpqrByteVecOwn m.Block (c.a0 + 1296#64) .full uc.auth.macKey ∗ SpqrByteVecOwn m.Block (c.a0 + 1320#64) .full uc.hdr ∗
          SpqrByteVecOwn m.Block (c.a0 + 1344#64) .full uc.es ∗ SpqrByteVecOwn m.Block (c.a0 + 1368#64) .full uc.ct1 ∗
          ptsTo (c.a0 + 1392#64) .full (leBytes64 uc.epoch)) ⊢ UnchunkedCt1SentOwn m.Block (c.a0 + 1272#64) .full uc := by
        dsimp only [UnchunkedCt1SentOwn, AuthenticatorOwn, ptsToU64]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        ipm enter as [a1, [a2, [a3, [a4, [a5, a6]]]]]
        ipm goal split left []; · ipm goal pure; exact add_ofNat_bound hab0 (by decide)
        ipm goal split left [a1, a2]
        · ipm goal split left []; · ipm goal pure; exact add_ofNat_bound hab0 (by decide)
          ipm frame!
        · ipm frame!
      ipm have hucP consuming [hrkOwn, hmkOwn, hhdrOwn, hesOwn, hctOwn, h1392] by hucOwn
      v5_auto_ops
      have h1408_eq : c.a0 + 1400#64 = c.allocaBase 0 + 1408#64 := by dsimp only [StatesV5Ctx.a0]; rw [BitVec.add_assoc]; rfl
      have h1280_eq : c.a0 + 1272#64 = c.allocaBase 0 + 1280#64 := by dsimp only [StatesV5Ctx.a0]; rw [BitVec.add_assoc]; rfl
      rw [h1408_eq]
      ipm goal apply by (wpOps_call_ipm (sym := 13) (cc := 5)
        (spec := dropGlueV5Spec m (c.allocaBase 0 + 1408#64) 0x190
          (PolyEncoderOwn m.Block (c.allocaBase 0 + 1408#64) .full enc) pa2 sa2)
        ⟨_, enc, pa2, sa2, rfl⟩)
      ipm goal split left [hencOwn, hheap]
      · dsimp only [dropGlueV5Spec, v5A64, envGetList, envGet, List.map, List.getD,
          List.getElem?_cons_zero, Option.getD_some, ProofLib.V4.Val.as64]
        ipm goal split left []
        · ipm goal pure; exact ⟨rfl, h1408_eq ▸ add_ofNat_bound hab0 (by decide)⟩
        · ipm frame!
      ipm intro pure rets13, hPost13
      dsimp only [dropGlueV5Spec]
      ipm have [pure hrets13, ⟨pure pa3, [pure hpa3, [hencOwn, hheap]]⟩] from hyp hPost13
      subst hrets13; dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
      rw [← h1408_eq]
      v5_auto_steps
      rw [h1280_eq]
      ipm goal apply by (wpOps_call_ipm (sym := 14) (cc := 5)
        (spec := dropGlueV5Spec m (c.allocaBase 0 + 1280#64) 0x80
          (UnchunkedCt1SentOwn m.Block (c.allocaBase 0 + 1280#64) .full uc) pa3 sa2)
        ⟨_, uc, pa3, sa2, rfl⟩)
      ipm goal split left [hucP, hheap]
      · dsimp only [dropGlueV5Spec, v5A64, envGetList, envGet, List.map, List.getD,
          List.getElem?_cons_zero, Option.getD_some, ProofLib.V4.Val.as64]
        ipm goal split left []
        · ipm goal pure; exact ⟨rfl, h1280_eq ▸ add_ofNat_bound hab0 (by decide)⟩
        · ipm frame!
      ipm intro pure rets14, hPost14
      dsimp only [dropGlueV5Spec]
      ipm have [pure hrets14, ⟨pure pa4, [pure hpa4, [hucP, hheap]]⟩] from hyp hPost14
      subst hrets14; dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
      rw [← h1280_eq]
      v5_auto_steps; v5_jump_fast
      v5_step_jmp
      ipm goal apply by (bupd_elim_339 c _)
      v5_reclaim [hpbLo hd32] => hpbAll
      v5_reclaim [hg0b h32u hg40a h192u hg200_1072 hucP hencOwn hg1800b h1856_40 hneg1 herrB herrRest hg2296b] => ha0
      ipm goal apply by (AtomSep.bupd_intro _)
      ipm goal apply by (arm7_err_339 c 0#64 (c.allocaBase 0 + 864#64)
        (BitVec.ofNat 64 uc.auth.rootKey.length) (BitVec.ofNat 64 up.capMk) .stateDecode emp pa4 sa2
        ⟨herr_pb, by omega, by omega⟩
        (by
          ipm enter as [_, [a, [b, d]]]
          ipm goal apply by (pack_err_3u64_sd_p c.sretPtr _ (BitVec.ofNat 64 uc.auth.rootKey.length)
            (BitVec.ofNat 64 up.capMk) c.hsret (bfi_zero_trunc8 (c.allocaBase 0 + 864#64)))
          ipm frame!))
      dsimp only [StatesV5Ctx.base]; ipm frame!
    | ok dec =>
      ipm have ⟨pure cap0, ⟨pure mid376, ⟨pure wDone, [pure hdecP, [hcap0P, [hmidP, [hptsP, [hdoneP, hcoreD]]]]]⟩⟩⟩ consuming [hdecOut] by
        (unpack_polyDecFromPb_ok m (c.a0 + 1896#64) dec)
      rcases hdecP with ⟨hcap0_63, hmid_len, hwDone⟩; dsimp only [ptsToU64]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      v5_auto_steps; v5_br_false (ofNat64_add1_eq_false hcap0_63)
      have hdec400_m := v2_polyDec_merge_400 (c.a0 + 1896#64) cap0 mid376 dec.ptsNeeded wDone hmid_len
      dsimp only [ptsToU64] at hdec400_m; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hdec400_m
      ipm have hdec400 consuming [hcap0P, hmidP, hptsP, hdoneP] by hdec400_m
      dsimp only [Arm7Uc1272, W0]
      ipm have [h1272, [h1280, [h1288, [h1296, [h1304, [h1312, [h1320, [h1328, [h1336, [h1344, [h1352, [h1360, [h1368, [h1376, [h1384, h1392]]]]]]]]]]]]]]] from hyp huc1272
      ipm goal apply by (bupd_elim_346 c _)
      v5_reclaim [hpbLo hd32] => hpbAll
      v5_reclaim [hg200_1072 h1272 h1280 h1288 h1296] => hg200_1104
      v5_reclaim [h1400u] => hg1400
      v5_reclaim [hg1800b h1856_40] => hg1800_96
      ipm goal apply by (AtomSep.bupd_intro _)
      have hm1384 : (ptsTo (c.a0 + 1384#64) .full (leBytes64 (BitVec.ofNat 64 uc.ct1.length)) ∗ ptsTo (c.a0 + 1392#64) .full (leBytes64 uc.epoch)) =
          ptsTo (c.a0 + 1384#64) .full (leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch) := by
        rw [ptsTo_append (by simp), leBytes64_length]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      ipm have h1384P consuming [h1384, h1392] by (Entails.of_eq hm1384)
      have hres_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
          .ok (.ct1Sampled { uc := uc, sending_ct1 := enc, receiving_ek := dec }) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.from_pb,
          hdec_c, hpts240, ENCAPSULATION_KEY_SIZE, huc, hct1Res, encoderFromPbStateDecode, henc_c, spqrPolyApi, hencRes,
          decoderFromPbStateDecode, hdecRes, StatesResult.ofPanic, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
      rw [h1904_eq]
      ipm goal apply by (arm7_ok_346 c uc up cap0 enc dec core388 pad4 mid376 enc392 _ wDone pa2 sa2 hres_pb hcoreL hpadL hmid_len hwDone henc392_def rfl (by omega) (by omega))
      rw [← h1904_eq]
      dsimp only [StatesV5Ctx.base, W0, U0, P0]; ipm frame!

private theorem bupd_elim_p2l {ext cfg ab onExit p1 a1 p2 a2 w av rest env k} :
    (|==> ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased ext cfg ab onExit
      (.pure p1 a1 :: .pure p2 a2 :: .load w av :: rest) env k) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased ext cfg ab onExit
        (.pure p1 a1 :: .pure p2 a2 :: .load w av :: rest) env k :=
  (ProofLib.Arm64.V5.instElimBupdArm64BaseWpOpsPure _ _ _ _ _ _ _ _ _
    (hRest := ProofLib.Arm64.V5.instElimBupdArm64BaseWpOpsPure _ _ _ _ _ _ _ _ _
      (hRest := ProofLib.Arm64.V5.instElimBupdArm64WpOpsLoad _ _ _ _ _ _ _ _ _))).elim_bupd

private theorem bupd_elim_123 (args : List Val) : (|==> SWP c 123 args) ⊢ SWP c 123 args := by
  dsimp only [SWP]
  refine Entails.trans (AtomSep.bupd_mono (ProofLib.V4.wpBlockTerm_elim ProofLib.Arm64.V4.arm64V4Arch .erased _ _ _ _ _ _ _ _ _)) ?_
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold ProofLib.Arm64.V4.arm64V4Arch .erased _ _ _ _ _ _ _ _ _)
  dsimp only [ProofLib.V4.wpBlockStep]
  rw [spqr_blk_eq% 123,
    ProofLib.Arm64.V4.arm64V4Arch.emitLeak_erased]
  change (|==> (emp ∗ _)) ⊢ (emp ∗ _); rw [AtomSep.emp_sepConj]
  exact bupd_elim_p2l

private theorem bupd_elim_197 (args : List Val) : (|==> SWP c 197 args) ⊢ SWP c 197 args := by
  dsimp only [SWP]
  refine Entails.trans (AtomSep.bupd_mono (ProofLib.V4.wpBlockTerm_elim ProofLib.Arm64.V4.arm64V4Arch .erased _ _ _ _ _ _ _ _ _)) ?_
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold ProofLib.Arm64.V4.arm64V4Arch .erased _ _ _ _ _ _ _ _ _)
  dsimp only [ProofLib.V4.wpBlockStep]
  rw [spqr_blk_eq% 197,
    ProofLib.Arm64.V4.arm64V4Arch.emitLeak_erased]
  change (|==> (emp ∗ _)) ⊢ (emp ∗ _); rw [AtomSep.emp_sepConj]
  exact (ProofLib.Arm64.V5.instElimBupdArm64WpOpsUndef _ _ _ _ _ _ _ _
    (hRest := fun _ => ProofLib.Arm64.V5.instElimBupdArm64WpOpsUndef _ _ _ _ _ _ _ _
      (hRest := fun _ => ProofLib.Arm64.V5.instElimBupdArm64BaseWpOpsPure _ _ _ _ _ _ _ _ _
        (hRest := ProofLib.Arm64.V5.instElimBupdArm64BaseWpOpsPure _ _ _ _ _ _ _ _ _
          (hRest := ProofLib.Arm64.V5.instElimBupdArm64BaseWpOpsPure _ _ _ _ _ _ _ _ _
            (hRest := ProofLib.Arm64.V5.instElimBupdArm64BaseWpOpsPure _ _ _ _ _ _ _ _ _
              (hRest := ProofLib.Arm64.V5.instElimBupdArm64WpOpsLoad _ _ _ _ _ _ _ _ _))))))).elim_bupd

private theorem bupd_elim_344 (args : List Val) : (|==> SWP c 344 args) ⊢ SWP c 344 args := by
  dsimp only [SWP]
  refine Entails.trans (AtomSep.bupd_mono (ProofLib.V4.wpBlockTerm_elim ProofLib.Arm64.V4.arm64V4Arch .erased _ _ _ _ _ _ _ _ _)) ?_
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold ProofLib.Arm64.V4.arm64V4Arch .erased _ _ _ _ _ _ _ _ _)
  dsimp only [ProofLib.V4.wpBlockStep]
  rw [spqr_blk_eq% 344,
    ProofLib.Arm64.V4.arm64V4Arch.emitLeak_erased]
  change (|==> (emp ∗ _)) ⊢ (emp ∗ _); rw [AtomSep.emp_sepConj]
  exact bupd_elim_p2l

private theorem bupd_elim_323 (args : List Val) : (|==> SWP c 323 args) ⊢ SWP c 323 args := by
  dsimp only [SWP]
  refine Entails.trans (AtomSep.bupd_mono (ProofLib.V4.wpBlockTerm_elim ProofLib.Arm64.V4.arm64V4Arch .erased _ _ _ _ _ _ _ _ _)) ?_
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold ProofLib.Arm64.V4.arm64V4Arch .erased _ _ _ _ _ _ _ _ _)
  dsimp only [ProofLib.V4.wpBlockStep]
  rw [spqr_blk_eq% 323,
    ProofLib.Arm64.V4.arm64V4Arch.emitLeak_erased]
  change (|==> (emp ∗ _)) ⊢ (emp ∗ _); rw [AtomSep.emp_sepConj]
  exact bupd_elim_p1l

private theorem bupd_elim_324 (args : List Val) : (|==> SWP c 324 args) ⊢ SWP c 324 args := by
  dsimp only [SWP]
  refine Entails.trans (AtomSep.bupd_mono (ProofLib.V4.wpBlockTerm_elim ProofLib.Arm64.V4.arm64V4Arch .erased _ _ _ _ _ _ _ _ _)) ?_
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold ProofLib.Arm64.V4.arm64V4Arch .erased _ _ _ _ _ _ _ _ _)
  dsimp only [ProofLib.V4.wpBlockStep]
  rw [spqr_blk_eq% 324,
    ProofLib.Arm64.V4.arm64V4Arch.emitLeak_erased]
  change (|==> (emp ∗ _)) ⊢ (emp ∗ _); rw [AtomSep.emp_sepConj]
  exact bupd_elim_p1l

private theorem bupd_elim_322 (args : List Val) : (|==> SWP c 322 args) ⊢ SWP c 322 args := by
  dsimp only [SWP]
  refine Entails.trans (AtomSep.bupd_mono (ProofLib.V4.wpBlockTerm_elim ProofLib.Arm64.V4.arm64V4Arch .erased _ _ _ _ _ _ _ _ _)) ?_
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold ProofLib.Arm64.V4.arm64V4Arch .erased _ _ _ _ _ _ _ _ _)
  dsimp only [ProofLib.V4.wpBlockStep]
  rw [spqr_blk_eq% 322,
    ProofLib.Arm64.V4.arm64V4Arch.emitLeak_erased]
  change (|==> (emp ∗ _)) ⊢ (emp ∗ _); rw [AtomSep.emp_sepConj]
  refine (ProofLib.Arm64.V5.instElimBupdArm64BaseWpOpsPure _ _ _ _ _ _ _ _ _
    (hRest := ProofLib.Arm64.V5.instElimBupdArm64BaseWpOpsPure _ _ _ _ _ _ _ _ _
      (hRest := ?_))).elim_bupd
  refine ⟨?_⟩
  dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm]
  rw [ProofLib.Arm64.V4.arm64V4Arch.emitLeak_erased]
  change (|==> (emp ∗ _)) ⊢ (emp ∗ _); rw [AtomSep.emp_sepConj]
  split
  · exact bupd_elim_324 c _
  · exact bupd_elim_323 c _

set_option maxHeartbeats 800000 in
private theorem arm7_b123_uc (v : V1State.Chunked.Ct1Sampled) (u : V1State.Unchunked.Ct1Sent)
    (capHdr : Nat) (encCap dCap : BitVec 64) (mid120 enc48 dec32 : List (BitVec 8))
    (hpb : c.pb.innerState = some (.ct1Sampled v))
    (huc : v.uc = some u) (_hc63 : capHdr < 2 ^ 63)
    (hdecOk : match v.receivingEk with | none => True | some d => d.ptsNeeded = 0x240#32)
    (h120 : mid120.length = 120) (h48 : enc48.length = 48) (h32 : dec32.length = 32) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToU64 c.pbPtr .full (BitVec.ofNat 64 capHdr) ∗ ptsTo (c.pbPtr + 8#64) .full mid120 ∗
      ptsTo (c.pbPtr + 0x80#64) .full (leBytes64 encCap) ∗ ptsTo (c.pbPtr + 0x88#64) .full enc48 ∗
      ptsToUninit (c.pbPtr + 0xb8#64) 8 ∗ ptsTo (c.pbPtr + 0xc0#64) .full dec32 ∗
      m.Heap c.physAvail c.slotsAvail ∗ Ct1SentPBHeap m.Block u capHdr mid120 ∗
      OptEncHeap m.Block v.sendingCt1 encCap enc48 ∗ OptDecHeap m.Block v.receivingEk dCap dec32 ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 123 [.int .w64 (BitVec.ofNat 64 capHdr), .int .w64 c.sretPtr,
        .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 (c.allocaBase 0 + 864#64),
        .int .w64 c.pbPtr, .int .w64 (c.allocaBase 0 + 1408#64), .int .w64 dCap] := by
  have hab0 := c.hab
  have hpa_ge := c.hphys
  have hsa_ge := c.hslots
  dsimp only [ptsToU64]
  ipm enter as [pers hctx, [h8, [hsretU, [hpb0, [hmid120P, [heCap, [he48, [hpbB8, [hd32,
    [hheap, [hucPBH, [hencH, [hdecH, [ha0, ha1]]]]]]]]]]]]]]
  have hmax_u : OptAuthMaxOk u.auth ∨ c.physAvail ≤ MAX_MALLOC_REQ :=
    Or.inl (by simpa [V1StateAuthMaxOk, hpb, huc] using c.hmax)
  v5_split_u ha0, c.a0, [248, 8, 24, 16, 16, 16, 16, 16, 16, 1520, 128, 288] =>
    [hg0, [h248u, [h256u, [h280u, [h296u, [h312u, [h328u, [h344u, [h360u, [hg376, [h1896u, hg2024]]]]]]]]]]]
  v5_enter
  ipm goal apply by (v5_mat_p2l (c.a0 + 256#64) 24); ipm goal split left [h256u]; · ipm goal exact h256u
  ipm intro pure d24, pure hd24, h256
  v5_auto_steps
  have h256_eq : writeSlice (writeSlice (writeSlice d24 0 [(readSlice mid120 0 1).headD 0#8]) 1
      (leBytes128 (word128OfBytesLE (readSlice mid120 1 16) 0))) 16
      (leBytes64 (word64OfBytesLE (readSlice mid120 16 8) 0)) = readSlice mid120 0 24 := by
    rw [headD_readSlice1_eq_trunc8 mid120 (by omega), copy24_b1_q16_u8 d24 mid120 hd24 (by omega)]; rfl
  rw [h256_eq]
  have hq6 := ptsToQChunks_entails (c.a0 + 256#64) mid120 24 6 (by decide) (by omega)
  simp only [ptsToQChunks, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hq6
  ipm have h280_96 consuming [h280u, h296u, h312u, h328u, h344u, h360u] by hq6
  have hm256 := merge_pts_off (base := c.a0) (o1 := 256) (o2 := 280) (n1 := 24) (n2 := 96)
    (readSlice mid120 0 24) (readSlice mid120 24 96) (readSlice_length (by omega)) (readSlice_length (by omega))
  rw [readSlice_adj_append mid120 0 24 96 (by omega),
    show readSlice mid120 0 120 = mid120 by unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h120)]] at hm256
  ipm have h256_all consuming [h256, h280_96] by (Entails.of_eq hm256)
  have hrUc := repack_unchunkedCt1SentPB m.Block (c.a0 + 248#64) u capHdr mid120 (add_ofNat_bound hab0 (by decide))
  dsimp only [ptsToU64] at hrUc; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrUc
  ipm have huc248 consuming [h248u, h256_all, hucPBH] by hrUc
  have hpn_eq : statesFromPbPhysNeed c.deps c.pb = ct1SentFromPbPhysNeed c.deps u + optEncPhys c.deps v.sendingCt1 + optDecPhys c.deps v.receivingEk := by
    simp only [statesFromPbPhysNeed, hpb, huc, ct1SentFromPbPhysNeed, optCallAuthPhys]; cases u.auth <;> rfl
  have hsn_eq : statesFromPbSlotsNeed c.deps c.pb = ct1SentFromPbSlotsNeed c.deps u + optEncSlots c.deps v.sendingCt1 + optDecSlots c.deps v.receivingEk := by
    simp only [statesFromPbSlotsNeed, hpb, huc, ct1SentFromPbSlotsNeed, optCallAuthSlots]; cases u.auth <;> rfl
  have h1904_eq : c.a0 + 1896#64 = c.allocaBase 0 + 1904#64 := by dsimp only [StatesV5Ctx.a0]; rw [BitVec.add_assoc]; rfl
  have h256a_eq : c.a0 + 248#64 = c.allocaBase 0 + 256#64 := by dsimp only [StatesV5Ctx.a0]; rw [BitVec.add_assoc]; rfl
  rw [h1904_eq, h256a_eq]
  ipm goal apply by (wpOps_call_ipm (sym := 11) (cc := 6)
    (spec := ct1SentFromPbV5Spec (F := F) m (c.allocaBase 0 + 1904#64) (c.allocaBase 0 + 256#64) u
      c.physAvail c.slotsAvail (ct1SentFromPbPhysNeed c.deps u) (ct1SentFromPbSlotsNeed c.deps u))
    ⟨_, _, u, c.physAvail, c.slotsAvail, hmax_u, rfl⟩)
  ipm goal split left [h1896u, huc248, hheap]
  · dsimp only [ct1SentFromPbV5Spec, v5A64, envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
    ipm goal split left []
    · ipm goal pure
      exact ⟨rfl, rfl, h1904_eq ▸ add_ofNat_bound hab0 (by decide), h256a_eq ▸ add_ofNat_bound hab0 (by decide), by omega, by omega⟩
    · ipm frame!
  ipm intro pure retsCt1, hPostCt1
  dsimp only [ct1SentFromPbV5Spec]
  ipm have [pure hretsCt1, ⟨pure pa1, ⟨pure sa1, [pure hbud1, [hct1Out, [h248_128, hheap]]]⟩⟩] from hyp hPostCt1
  subst hretsCt1; dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
  rw [← h1904_eq, ← h256a_eq]
  v5_reclaim [hg0 h248_128 hg376] => hg0_1896
  cases hct1_res : Ct1Sent.from_pb (spqrAuthApi F) u with
  | error e =>
    cases e with
    | panic msg => dsimp only [Ct1SentResultOwn]; ipm have pure hfalse from hyp hct1Out; exact False.elim hfalse
    | err err =>
      dsimp only [Ct1SentResultOwn]
      ipm have ⟨pure tail96, [pure _hb128, [hneg1, [herrOwn, hrest96]]]⟩ from hyp hct1Out
      ipm have ⟨pure w0, ⟨pure w1, ⟨pure w2, [hw0, [hw1, [hw2, hwit]]]⟩⟩⟩ consuming [herrOwn] by
        (unpack_spqrErr_3u64 ((c.a0 + 1896#64) + 8#64) err)
      dsimp only [ptsToU64]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      v5_auto_steps; v5_br_t
      have ht96 : tail96.length = 96 := _hb128.2
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err err) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.from_pb,
          huc, hct1_res, Bind.bind, Except.bind, Functor.map, Except.map]
        cases hdc : v.receivingEk with
        | none => rfl
        | some d => simp [hdc] at hdecOk; simp [hdecOk, ENCAPSULATION_KEY_SIZE]
      have hpackE : (SpqrErrWitness w0 w1 w2 err ∗
          ptsTo (c.sretPtr + 8#64) .full (leBytes64 (bfi8_56 (BitVec.zeroExtend 64 (w0.truncate 32)) (w0 >>> (BitVec.ofFin ⟨8, by decide⟩ : BitVec 64)))) ∗
          ptsTo (c.sretPtr + 16#64) .full (leBytes64 w1) ∗ ptsTo (c.sretPtr + 24#64) .full (leBytes64 w2)) ⊢
          SpqrErrorOwn (c.sretPtr + 8#64) .full err := by
        have hp := pack_spqrErr_3u64 (c.sretPtr + 8#64) w0 w1 w2 err (add_ofNat_bound c.hsret (by decide))
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hp
        dsimp only [bfi8_56]
        rw [show (w0 >>> (BitVec.ofFin ⟨8, by decide⟩ : BitVec 64)) = w0 >>> 8 from rfl, bfi_lsr8_reassemble w0]
        ipm enter as [hw, [a, [b, d]]]; ipm goal apply by hp; ipm frame!
      v5_enter; v5_step_one; v5_step_one; v5_step_one; v5_step_one; v5_step_one; v5_step_one; v5_step_one
      ipm goal apply by bupd_elim_p1l
      v5_reclaim [hpb0 hmid120P] => hpb0_80
      v5_reclaim [hg0_1896 hneg1 hw0 hw1 hw2 hrest96 hg2024] => ha0_all
      ipm goal apply by (AtomSep.bupd_intro _)
      v5_auto_steps
      cases henc_c : v.sendingCt1 with
      | none =>
        dsimp only [OptEncHeap]; ipm have pure heNone from hyp hencH; rw [heNone]; v5_br_f
        v5_step_jmp
        ipm goal apply by (bupd_elim_331 c _)
        v5_reclaim [hpb0_80 heCap he48 hpbB8] => hpbLo
        ipm goal apply by (AtomSep.bupd_intro _)
        ipm goal apply by (arm7_drop_dec_331 c v dCap _ _ w1 w2 dec32 err (SpqrErrWitness w0 w1 w2 err)
          pa1 sa1 ⟨herr_pb, by omega, by omega⟩ h32 hpackE)
        ipm frame!
      | some epb =>
        dsimp only [OptEncHeap]
        ipm have ⟨pure capE, [pure hcapE, hcoreE]⟩ from hyp hencH
        rcases hcapE with ⟨hc63E, rfl⟩
        v5_br_true (ofNat64_add1_ne_true hc63E)
        have hre := v2_repack_optPolyEnc_some m (c.pbPtr + 0x80#64) epb capE enc48 (add_ofNat_bound c.hpbBnd (by decide)) hc63E h48
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hre
        ipm have heOwn consuming [heCap, he48, hcoreE] by hre
        ipm goal apply by (arm7_err_198 c v epb dCap _ _ w1 w2 dec32 err (SpqrErrWitness w0 w1 w2 err)
          pa1 sa1 ⟨herr_pb, by omega, by omega⟩ h32 hpackE)
        ipm frame!
  | ok uc =>
    dsimp only [Ct1SentResultOwn]
    ipm have ⟨pure up, [h0, [h8r, [h16, [h24, [h1928, [h1936, [h1944, [h1952, [h1960, [h1968, [h1976, [h1984, [h1992, [h2000, [h2008, [h2016, hlive]]]]]]]]]]]]]]]]⟩ consuming [hct1Out] by
      (unpack_ct1SentUcOwn_v2 m (c.a0 + 1896#64) uc)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    v5_auto_steps; v5_br_false (ofNat64_add1_eq_false up.rk63)
    have pair16 (o : Nat) (a b : BitVec 64) :
        (ptsTo (c.a0 + BitVec.ofNat 64 o) .full (leBytes64 a) ∗ ptsTo (c.a0 + BitVec.ofNat 64 (o + 8)) .full (leBytes64 b)) =
        ptsTo (c.a0 + BitVec.ofNat 64 o) .full (leBytes128 (word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0)) := by
      rw [leBytes128_word128_exact _ (by simp), ptsTo_append (by simp), leBytes64_length]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
    ipm have hp0 consuming [h1928, h1936] by (Entails.of_eq (pair16 1928 _ _))
    ipm have hp1 consuming [h1944, h1952] by (Entails.of_eq (pair16 1944 _ _))
    ipm have hp2 consuming [h1960, h1968] by (Entails.of_eq (pair16 1960 _ _))
    ipm have hp3 consuming [h1976, h1984] by (Entails.of_eq (pair16 1976 _ _))
    ipm have hp4 consuming [h1992, h2000] by (Entails.of_eq (pair16 1992 _ _))
    ipm have hp5 consuming [h2008, h2016] by (Entails.of_eq (pair16 2008 _ _))
    v5_enter
    ipm goal apply by bupd_elim_p1l
    v5_reclaim [hpb0 hmid120P] => hpb0_80
    v5_reclaim [hg0_1896 h0 h8r h16 h24] => hg0_1928
    cases henc_c : v.sendingCt1 with
    | none =>
      dsimp only [OptEncHeap]; ipm have pure heNone from hyp hencH
      ipm have hdropU consuming [hlive] by up.reclaimHeaps
      ipm goal apply by (v5_bupd_hyp (P := up.dropHeaps)); ipm goal split left [hdropU]; · ipm goal exact hdropU
      ipm intro hdrop
      dsimp only [Ct1SentUcParts.dropHeaps]
      ipm have [hrkD, [hmkD, [hhdrD, [hesD, hctD]]]] from hyp hdrop
      ipm goal apply by (AtomSep.bupd_intro _)
      v5_split_u hg0_1928, c.a0, [1272, 8, 8, 8, 8, 16, 16, 16, 16, 16, 16, 528] =>
        [hg0a, [h1272u, [h1280u, [h1288u, [h1296u, [h1304u, [h1320u, [h1336u, [h1352u, [h1368u, [h1384u, hg1400]]]]]]]]]]]
      v5_auto_steps; rw [heNone]; v5_br_t
      ipm have [h1304, h1312] consuming [h1304u] by (Entails.of_eq (pair16 1304 _ _).symm)
      ipm have [h1320, h1328] consuming [h1320u] by (Entails.of_eq (pair16 1320 _ _).symm)
      ipm have [h1336, h1344] consuming [h1336u] by (Entails.of_eq (pair16 1336 _ _).symm)
      ipm have [h1352, h1360] consuming [h1352u] by (Entails.of_eq (pair16 1352 _ _).symm)
      ipm have [h1368, h1376] consuming [h1368u] by (Entails.of_eq (pair16 1368 _ _).symm)
      ipm have [h1384, h1392] consuming [h1384u] by (Entails.of_eq (pair16 1384 _ _).symm)
      simp only [Nat.reduceAdd]
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.from_pb,
          henc_c, huc, hct1_res, encoderFromPbStateDecode, Bind.bind, Except.bind, Functor.map, Except.map]
        cases hdc : v.receivingEk with
        | none => rfl
        | some d => simp [hdc] at hdecOk; simp [hdecOk, ENCAPSULATION_KEY_SIZE]
      v5_auto_ops
      v5_opt_dealloc m, up.bufRk, up.capRk, pa1, sa1, hrkD, hheap, up.rk63, up.rk_ne => (
        ipm goal apply by (bupd_elim_322 c _)
        v5_reclaim [hpb0_80 heCap he48 hpbB8] => hpbLo
        v5_reclaim [hg0a h1272u h1280u h1288u h1296u] => hg0_1304
        v5_reclaim [h1312] => u1312; v5_reclaim [h1336] => u1336; v5_reclaim [h1360] => u1360
        v5_reclaim [h1384 h1392 hg1400 hp0 hp1 hp2 hp3 hp4 hp5 hg2024] => hg1384_928
        ipm goal apply by (AtomSep.bupd_intro _)
        ipm goal apply by (arm7_err_322 c v uc up dCap dec32 pa1 sa1 ⟨herr_pb, by omega, by omega⟩ h32)
        dsimp only [Arm7DropStack, W0, U0]; ipm frame!)
    | some epb =>
      ipm goal apply by (AtomSep.bupd_intro _)
      dsimp only [OptEncHeap]
      ipm have ⟨pure capE, [pure hcapE, hcoreE]⟩ from hyp hencH
      rcases hcapE with ⟨hc63, rfl⟩
      v5_split_u hg0_1928, c.a0, [1272, 8, 8, 8, 8, 16, 16, 16, 16, 16, 16, 528] =>
        [hg0a, [h1272u, [h1280u, [h1288u, [h1296u, [h1304u, [h1320u, [h1336u, [h1352u, [h1368u, [h1384u, hg1400]]]]]]]]]]]
      v5_auto_steps; v5_br_false (ofNat64_add1_eq_false hc63)
      ipm have [h1304, h1312] consuming [h1304u] by (Entails.of_eq (pair16 1304 _ _).symm)
      ipm have [h1320, h1328] consuming [h1320u] by (Entails.of_eq (pair16 1320 _ _).symm)
      ipm have [h1336, h1344] consuming [h1336u] by (Entails.of_eq (pair16 1336 _ _).symm)
      ipm have [h1352, h1360] consuming [h1352u] by (Entails.of_eq (pair16 1352 _ _).symm)
      ipm have [h1368, h1376] consuming [h1368u] by (Entails.of_eq (pair16 1368 _ _).symm)
      ipm have [h1384, h1392] consuming [h1384u] by (Entails.of_eq (pair16 1384 _ _).symm)
      simp only [Nat.reduceAdd]
      v5_split_u hg0a, c.a0, [32, 8, 1232] => [hg0b, [h32u, hg40]]
      v5_enter
      ipm goal apply by bupd_elim_p2l
      v5_reclaim [hg1400 hp0 hp1 hp2 hp3 hp4 hp5 hg2024] => hg1400_912
      ipm goal apply by (AtomSep.bupd_intro _)
      v5_split_uo hg1400_912, c.a0, 1400, [400, 8, 24, 16, 8, 40, 400, 16] =>
        [hg1400a, [h1800u, [h1808u, [h1832u, [h1848u, [hg1856, [h1896u, hg2296]]]]]]]
      ipm goal apply by (v5_mat_p2l (c.a0 + 1808#64) 24); ipm goal split left [h1808u]; · ipm goal exact h1808u
      ipm intro pure u24e, pure hu24e, h1808
      v5_auto_steps
      have hpkE := v2_pack_protoPolyEnc_copy m (c.a0 + 1800#64) epb capE u24e enc48
        (add_ofNat_bound hab0 (by decide)) hc63 hu24e h48
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hpkE
      ipm have henc1800 consuming [h1800u, h1808, h1832u, h1848u, hcoreE] by hpkE
      obtain ⟨encRes, hencRes⟩ := polyEncoderFromPb_isOk (pbToProtoPolyEncoder epb)
      simp only [henc_c, optEncPhys, optEncSlots] at hpn_eq hsn_eq
      have h1808_eq : c.a0 + 1800#64 = c.allocaBase 0 + 1808#64 := by dsimp only [StatesV5Ctx.a0]; rw [BitVec.add_assoc]; rfl
      rw [h1904_eq, h1808_eq]
      ipm goal apply by (wpOps_call_ipm (sym := 8) (cc := 6)
        (spec := polyEncFromPbV5Spec m (c.allocaBase 0 + 1904#64) (c.allocaBase 0 + 1808#64)
          (pbToProtoPolyEncoder epb) encRes pa1 sa1 (c.deps.encPhysNeed (pbToProtoPolyEncoder epb)) (c.deps.encSlotsNeed (pbToProtoPolyEncoder epb)))
        ⟨_, _, pbToProtoPolyEncoder epb, encRes, pa1, sa1, rfl⟩)
      ipm goal split left [h1896u, henc1800, hheap]
      · dsimp only [polyEncFromPbV5Spec, v5A64, envGetList, envGet, List.map, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
        ipm goal apply by (AtomSep.bupd_intro _)
        ipm goal split left []
        · ipm goal pure
          exact ⟨rfl, rfl, hencRes, h1904_eq ▸ add_ofNat_bound hab0 (by decide), h1808_eq ▸ add_ofNat_bound hab0 (by decide), by omega, by omega⟩
        · ipm frame!
      ipm intro pure retsEnc, hPostEnc
      dsimp only [polyEncFromPbV5Spec]
      ipm have [pure hretsEnc, ⟨pure pa2, ⟨pure sa2, [pure hpa2, [hencOut, [h1800_56, hheap]]]⟩⟩] from hyp hPostEnc
      subst hretsEnc; dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
      rw [← h1904_eq, ← h1808_eq]
      cases encRes with
      | error errP =>
        dsimp only [PolyEncoderFromPbOutOwn]
        ipm have [pure _hb400, [htag2, [herrB, herrRest]]] from hyp hencOut
        dsimp only [ptsToU64, AtomSep.ptsToU8]
        v5_auto_steps; v5_br_f
        have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.from_pb,
            henc_c, huc, hct1_res, encoderFromPbStateDecode, spqrPolyApi, hencRes,
            StatesResult.ofPanic, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
          cases hdc : v.receivingEk with
          | none => rfl
          | some d => simp [hdc] at hdecOk; simp [hdecOk, ENCAPSULATION_KEY_SIZE]
        v5_enter
        ipm goal apply by bupd_elim_p1l
        ipm have hdropU consuming [hlive] by up.reclaimHeaps
        ipm goal apply by (v5_bupd_hyp (P := up.dropHeaps)); ipm goal split left [hdropU]; · ipm goal exact hdropU
        ipm intro hdrop
        dsimp only [Ct1SentUcParts.dropHeaps]
        ipm have [hrkD, [hmkD, [hhdrD, [hesD, hctD]]]] from hyp hdrop
        v5_reclaim [hpb0_80 heCap he48 hpbB8] => hpbLo
        v5_reclaim [h1312] => u1312; v5_reclaim [h1336] => u1336; v5_reclaim [h1360] => u1360
        v5_reclaim [h1384 h1392 hg1400a h1800_56 hg1856 htag2 herrB herrRest hg2296] => hg1384_928
        ipm goal apply by (AtomSep.bupd_intro _)
        v5_auto_steps
        by_cases hc : up.capRk = 0
        · simp only [hc, ↓reduceIte]; ipm have _ from hyp hrkD; v5_br_f
          v5_step_jmp
          ipm goal apply by (bupd_elim_322 c _)
          v5_reclaim [hg0b h32u hg40 h1272u h1280u h1288u h1296u] => hg0_1304
          ipm goal apply by (AtomSep.bupd_intro _)
          ipm goal apply by (arm7_err_322 c v uc up dCap dec32 pa2 sa2 ⟨herr_pb, by omega, by omega⟩ h32)
          dsimp only [Arm7DropStack, W0, U0]; ipm frame!
        · simp only [hc, ↓reduceIte]; ipm have [hu, hblk] from hyp hrkD
          have hne0 : (BitVec.ofNat 64 up.capRk != 0#64) = true := by
            simp only [bne_iff_ne, ne_eq]
            intro h; have := congrArg BitVec.toNat h
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := up.rk63; omega : up.capRk < 2 ^ 64)] at this
            exact hc this
          v5_br_true hne0
          v5_auto_ops
          v5_call_dealloc m, up.bufRk, up.capRk, pa2, sa2, hu, hblk, hheap, up.rk_ne
          v5_auto_steps; v5_jump_fast
          ipm goal apply by (bupd_elim_322 c _)
          v5_reclaim [hg0b h32u hg40 h1272u h1280u h1288u h1296u] => hg0_1304
          ipm goal apply by (AtomSep.bupd_intro _)
          ipm goal apply by (arm7_err_322 c v uc up dCap dec32 pa2 sa2 ⟨herr_pb, by omega, by omega⟩ h32)
          dsimp only [Arm7DropStack, W0, U0]; ipm frame!
      | ok enc =>
        dsimp only [PolyEncoderFromPbOutOwn]
        ipm have ⟨pure core388, ⟨pure pad4, [pure heP, [htagP, [hcoreP, [hpadP, hcoreE']]]]⟩⟩ consuming [hencOut] by
          (unpack_polyEncoderTag64 m.Block (c.a0 + 1896#64) enc)
        rcases heP with ⟨_, hcoreL, hpadL⟩; dsimp only [ptsToU64]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        v5_auto_steps
        v5_br_true (polyEncTag64_ne_two enc)
        ipm goal apply by (bupd_elim_344 c _)
        v5_reclaim [hpb0_80 heCap he48 hpbB8] => hpbLo
        v5_reclaim [hg1400a h1800_56 hg1856 htagP] => hg1400_504
        ipm goal apply by (AtomSep.bupd_intro _)
        have hmE := v2_polyEnc_merge_392 (c.a0 + 1904#64) core388 pad4 hcoreL hpadL
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hmE
        ipm have hencSrc consuming [hcoreP, hpadP] by (Entails.of_eq hmE)
        rw [h1808_eq]
        ipm goal apply by (arm7_b344_ok c v u uc up epb enc core388 pad4 (core388 ++ pad4) dec32 dCap pa2 sa2
          hpb huc hct1_res henc_c hencRes hdecOk hcoreL hpadL rfl h32
          (by omega) (by omega) (by omega) (by omega))
        dsimp only [Arm7Uc1272, W0, U0, P0]; ipm frame!

private abbrev Arm7UcPBHeap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (opt : Option V1State.Unchunked.Ct1Sent)
    (w0 : BitVec 64) (mid120 : List (BitVec 8)) : SepProp :=
  match opt with
  | none => ⌜w0 = vecNoneNicheWord⌝
  | some u => ∃ₛ capHdr : Nat, ⌜w0 = BitVec.ofNat 64 capHdr ∧ capHdr < 2 ^ 63⌝ ∗ Ct1SentPBHeap m.Block u capHdr mid120

private theorem unpack_arm7_uc_pb {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pbPtr : BitVec 64) (opt : Option V1State.Unchunked.Ct1Sent) :
    OptUnchunkedCt1SentPBOwn m.Block pbPtr .full opt ⊢
      ∃ₛ w0 : BitVec 64, ∃ₛ mid120 : List (BitVec 8),
        ⌜w0 ≠ nicheMinus2Word ∧ 11 ≤ (w0 ^^^ 0x8000000000000000#64).toNat ∧ mid120.length = 120⌝ ∗
        ptsToU64 pbPtr .full w0 ∗ ptsTo (pbPtr + 8#64) .full mid120 ∗ Arm7UcPBHeap m opt w0 mid120 := by
  cases opt with
  | none =>
    dsimp only [OptUnchunkedCt1SentPBOwn, Arm7UcPBHeap]
    ipm enter as ⟨pure tail, [pure hp, [hnic, htlP]]⟩; rcases hp with ⟨_hb, htl⟩
    ipm goal exists vecNoneNicheWord; ipm goal exists tail
    ipm goal split left []; · ipm goal pure; exact ⟨by decide, by decide, htl⟩
    · ipm goal split left [hnic]; · ipm goal exact hnic
      ipm goal split left [htlP]; · ipm goal exact htlP
      ipm goal pure; rfl
  | some u =>
    dsimp only [OptUnchunkedCt1SentPBOwn, Arm7UcPBHeap]
    ipm enter as huc
    ipm have ⟨pure capHdr, ⟨pure mid120, [pure hp, [h0, [hmid, hH]]]⟩⟩ consuming [huc] by
      (unpack_unchunkedCt1SentPB m.Block pbPtr u)
    rcases hp with ⟨_, hc63, h120⟩
    ipm goal exists (BitVec.ofNat 64 capHdr); ipm goal exists mid120
    have hne2 : BitVec.ofNat 64 capHdr ≠ nicheMinus2Word := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat, nicheMinus2Word] at this; omega
    have hge11 : 11 ≤ (BitVec.ofNat 64 capHdr ^^^ 0x8000000000000000#64).toNat := by
      have hbit : (BitVec.ofNat 64 capHdr ^^^ 0x8000000000000000#64).getLsbD 63 = true := by
        rw [BitVec.getLsbD_xor, show (BitVec.ofNat 64 capHdr).getLsbD 63 = false by
          simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : capHdr < 2 ^ 64)]
          exact Nat.testBit_lt_two_pow hc63]; rfl
      by_contra hlt
      have hbf := Nat.testBit_lt_two_pow (show (BitVec.ofNat 64 capHdr ^^^ 0x8000000000000000#64).toNat < 2 ^ 63 by omega)
      have hgt : (BitVec.ofNat 64 capHdr ^^^ 0x8000000000000000#64).toNat.testBit 63 = true := by simpa [BitVec.getLsbD] using hbit
      rw [hbf] at hgt; exact Bool.false_ne_true hgt
    ipm goal split left []; · ipm goal pure; exact ⟨hne2, hge11, h120⟩
    · ipm goal split left [h0]; · ipm goal exact h0
      ipm goal split left [hmid]; · ipm goal exact hmid
      ipm goal exists capHdr; ipm goal split left []; · ipm goal pure; exact ⟨rfl, hc63⟩
      ipm goal exact hH

private theorem wp_arm7_ct1Sampled (v : V1State.Chunked.Ct1Sampled) (w0 : BitVec 64)
    (mid120 : List (BitVec 8))
    (hpb : c.pb.innerState = some (.ct1Sampled v))
    (h120 : mid120.length = 120) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToU64 c.pbPtr .full w0 ∗ ptsTo (c.pbPtr + 8#64) .full mid120 ∗ Arm7UcPBHeap m v.uc w0 mid120 ∗
      OptPolyEncoderPBOwn m.Block (c.pbPtr + 0x80#64) .full v.sendingCt1 ∗
      OptPolyDecoderPBOwn m.Block (c.pbPtr + 0xb8#64) .full v.receivingEk ∗
      m.Heap c.physAvail c.slotsAvail ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 44 [.int .w64 w0, .int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (c.allocaBase 0 + 864#64), .int .w64 c.pbPtr, .int .w64 (c.allocaBase 0 + 1408#64)] := by
  ipm enter as [pers hctx, [h8, [hsretU, [hpb0, [hmid120P, [hucH, [hencPB, [hdecPB, [hheap, [ha0, ha1]]]]]]]]]]
  ipm have ⟨pure encCap, ⟨pure enc48, [pure h48, [heCap, [he48, hencH]]]⟩⟩ consuming [hencPB] by
    (unpack_optPolyEncPB m.Block (c.pbPtr + 0x80#64) v.sendingCt1)
  ipm have ⟨pure dCap, ⟨pure dec32, [pure h32, [hdCap, [hd32, hdecH]]]⟩⟩ consuming [hdecPB] by
    (unpack_optPolyDecPB m.Block (c.pbPtr + 0xb8#64) v.receivingEk)
  dsimp only [ptsToU64]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have h122 : (hdecOk : match v.receivingEk with | none => True | some d => d.ptsNeeded = 0x240#32) →
      (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        ptsTo c.pbPtr .full (leBytes64 w0) ∗ ptsTo (c.pbPtr + 8#64) .full mid120 ∗ Arm7UcPBHeap m v.uc w0 mid120 ∗
        ptsTo (c.pbPtr + 0x80#64) .full (leBytes64 encCap) ∗ ptsTo (c.pbPtr + 0x88#64) .full enc48 ∗
        ptsTo (c.pbPtr + 0xb8#64) .full (leBytes64 dCap) ∗ ptsTo (c.pbPtr + 0xc0#64) .full dec32 ∗
        OptEncHeap m.Block v.sendingCt1 encCap enc48 ∗ OptDecHeap m.Block v.receivingEk dCap dec32 ∗
        m.Heap c.physAvail c.slotsAvail ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
        SWP c 122 [.int .w64 w0, .int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
          .int .w64 (c.allocaBase 0 + 864#64), .int .w64 c.pbPtr, .int .w64 (c.allocaBase 0 + 1408#64), .int .w64 dCap] := by
    intro hdecOk
    ipm enter as [pers hctx, [h8, [hsretU, [hpb0, [hmid120P, [hucH, [heCap, [he48, [hdCap, [hd32,
      [hencH, [hdecH, [hheap, [ha0, ha1]]]]]]]]]]]]]]
    v5_auto_ops
    cases huc : v.uc with
    | none =>
      dsimp only [Arm7UcPBHeap]; ipm have pure hw0 from hyp hucH; subst hw0; v5_br_t
      v5_step_jmp
      ipm goal apply by (bupd_elim_197 c _)
      v5_reclaim [hpb0 hmid120P] => hpb0_80
      v5_reclaim [hdCap] => hpbB8
      ipm goal apply by (AtomSep.bupd_intro _)
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.from_pb,
          huc, Bind.bind, Except.bind, Functor.map, Except.map]
        cases hdc : v.receivingEk with
        | none => rfl
        | some d => simp [hdc] at hdecOk; simp [hdecOk, ENCAPSULATION_KEY_SIZE]
      ipm goal apply by (arm7_err_197 c v encCap dCap 0#64 enc48 dec32 .stateDecode c.physAvail c.slotsAvail
        ⟨herr_pb, Nat.sub_le _ _, Nat.sub_le _ _⟩ h48.2 h32.2
        (fun x26 x24 => pack_err_3u64_sd_p c.sretPtr _ x26 x24 c.hsret (bfi_zero_trunc8 (c.allocaBase 0 + 864#64))))
      ipm frame!
    | some u =>
      dsimp only [Arm7UcPBHeap]
      ipm have ⟨pure capHdr, [pure hp, hucPBH]⟩ from hyp hucH
      rcases hp with ⟨hw0, hc63⟩; subst hw0
      v5_br_false (ofNat64_add1_eq_false hc63)
      ipm goal apply by (bupd_elim_123 c _)
      v5_reclaim [hdCap] => hpbB8
      ipm goal apply by (AtomSep.bupd_intro _)
      ipm goal apply by (arm7_b123_uc c v u capHdr encCap dCap mid120 enc48 dec32 hpb huc hc63 hdecOk h120 h48.2 h32.2)
      dsimp only [ptsToU64]; ipm frame!
  v5_auto_ops
  cases hdec_c : v.receivingEk with
  | none =>
    dsimp only [OptDecHeap]; ipm have pure hdNone from hyp hdecH; rw [hdNone]; v5_br_t
    rw [hdNone] at h122
    ipm goal apply by (h122 (by simp [hdec_c]))
    rw [hdec_c]; dsimp only [OptDecHeap]
    ipm frame!
  | some d =>
    ipm have ⟨pure capD, ⟨pure bufD, [pure hdP, hnest]⟩⟩ consuming [hdecH] by (unpack_optDecHeap_some m d dCap dec32)
    rcases hdP with ⟨hc59, hleD, hneD, rfl, _, _, hpts_sl, ht25⟩
    v5_br_false (ofNat64_add1_eq_false (by omega))
    have h32_len : dec32.length = 32 := h32.2
    v5_auto_ops
    have hpts_eq : word32OfBytesLE (readSlice dec32 16 4) 0 = d.ptsNeeded := by
      rw [hpts_sl]; exact AtomSep.Pure.word32OfBytesLE_leBytes32 _
    rw [hpts_eq]
    by_cases hpts240 : d.ptsNeeded = 0x240#32
    · rw [hpts240]; v5_br_t
      ipm have hdecH consuming [hnest] by (v2_pack_optDecHeap_some m d capD bufD dec32 hc59 ht25)
      ipm goal apply by (h122 (by simp [hdec_c, hpts240]))
      rw [hdec_c]; ipm frame!
    · have hpts_eq_f : (d.ptsNeeded == BitVec.ofFin ⟨0x240, by decide⟩) = false := by
        simp only [beq_eq_false_iff_ne]; exact hpts240
      v5_br_false hpts_eq_f
      have hptsNe : d.ptsNeeded.toNat ≠ 576 := fun h => hpts240 (BitVec.eq_of_toNat_eq (by simpa using h))
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .msgDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.from_pb,
          hdec_c, ENCAPSULATION_KEY_SIZE, hptsNe, Bind.bind, Except.bind, Functor.map, Except.map]
      v5_auto_ops
      cases huc : v.uc with
      | none =>
        dsimp only [Arm7UcPBHeap]; ipm have pure hw0 from hyp hucH; subst hw0; v5_br_t
        v5_step_jmp
        ipm goal apply by (bupd_elim_197 c _)
        v5_reclaim [hpb0 hmid120P] => hpb0_80
        v5_reclaim [hdCap] => hpbB8
        ipm goal apply by (AtomSep.bupd_intro _)
        ipm have hdecH consuming [hnest] by (v2_pack_optDecHeap_some m d capD bufD dec32 hc59 ht25)
        ipm goal apply by (arm7_err_197 c v encCap (BitVec.ofNat 64 capD) 2#64 enc48 dec32 .msgDecode
          c.physAvail c.slotsAvail ⟨herr_pb, Nat.sub_le _ _, Nat.sub_le _ _⟩ h48.2 h32.2
          (fun x26 x24 => pack_err_3u64_md_p c.sretPtr _ x26 x24 c.hsret (bfi_two_trunc8 (c.allocaBase 0 + 864#64))))
        rw [hdec_c]; ipm frame!
      | some u =>
        dsimp only [Arm7UcPBHeap]
        ipm have ⟨pure capHdr, [pure hp, hucPBH]⟩ from hyp hucH
        rcases hp with ⟨hw0, hc63⟩; subst hw0
        v5_br_false (ofNat64_add1_eq_false hc63)
        have hreUc := repack_unchunkedCt1SentPB m.Block c.pbPtr u capHdr mid120 (by have := c.hpbBnd; omega)
        dsimp only [ptsToU64] at hreUc
        rw [unchunkedCt1SentPB_eq_ct1SentEkRecvPB] at hreUc
        ipm have hucDrop consuming [hpb0, hmid120P, hucPBH] by hreUc
        v5_auto_ops
        ipm goal apply by (wpOps_call_ipm (sym := 6) (cc := 5)
          (spec := dropGlueV5Spec m c.pbPtr 0x80
            (UnchunkedCt1SentEkReceivedPBOwn m.Block c.pbPtr .full
              { epoch := u.epoch, auth := u.auth, es := u.hdr, ek := u.es, ct1 := u.ct1 })
            c.physAvail c.slotsAvail)
          ⟨c.pbPtr, { epoch := u.epoch, auth := u.auth, es := u.hdr, ek := u.es, ct1 := u.ct1 }, c.physAvail, c.slotsAvail, rfl⟩)
        ipm goal split left [hucDrop, hheap]
        · dsimp only [dropGlueV5Spec, v5A64, envGetList, envGet, List.map, List.getD,
            List.getElem?_cons_zero, Option.getD_some, ProofLib.V4.Val.as64]
          ipm goal split left []
          · ipm goal pure; exact ⟨rfl, by have := c.hpbBnd; omega⟩
          · ipm frame!
        ipm intro pure rets6, hPost6
        dsimp only [dropGlueV5Spec]
        ipm have [pure hrets6, ⟨pure pa1, [pure hpa1, [hucDrop, hheap]]⟩] from hyp hPost6
        subst hrets6; dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
        v5_auto_steps; v5_jump_fast
        v5_step_jmp
        ipm goal apply by (bupd_elim_197 c _)
        v5_reclaim [hdCap] => hpbB8
        ipm goal apply by (AtomSep.bupd_intro _)
        ipm have hdecH consuming [hnest] by (v2_pack_optDecHeap_some m d capD bufD dec32 hc59 ht25)
        ipm goal apply by (arm7_err_197 c v encCap (BitVec.ofNat 64 capD) 2#64 enc48 dec32 .msgDecode
          pa1 c.slotsAvail ⟨herr_pb, by omega, Nat.sub_le _ _⟩ h48.2 h32.2
          (fun x26 x24 => pack_err_3u64_md_p c.sretPtr _ x26 x24 c.hsret (bfi_two_trunc8 (c.allocaBase 0 + 864#64))))
        rw [hdec_c]; ipm frame!

end Arm7

/-- Top-level ProofLib V5 theorem for Arm 7 (`Ct1Sampled`, entry block `B44`, untagged). -/
public theorem states_from_pb_arm7_ok
    {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (hpl : SpqrStatesFromPbPlacement pl)
    (pbPtr sretPtr : BitVec 64) (pb : V1State) (v : V1State.Chunked.Ct1Sampled)
    (physAvail slotsAvail : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl)
    (hpb : pb.innerState = some (.ct1Sampled v)) :
    AbiCallOk onExit (pl.atomAddr statesFromPbAtom.id) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
        (statesFromPbStackNeed deps)) := by
  have hro : ctx ⊢ RODataAtomLoaded statesFromPbJtAtom pl :=
    hctx.trans ((sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans (sepConj_elim_right _ _)))
  refine spqr_v5_run m deps hpl pbPtr sretPtr pb physAvail slotsAvail hmax_or hctx ?_
  intro c x1 x2 x3 x4 x5 x6 v0 v1 v2 v3 v4 hpb_eq
  have hpb_c : c.pb.innerState = some (.ct1Sampled v) := hpb_eq ▸ hpb
  dsimp only [V1StatePBOwn]; rw [hpb_c]; dsimp only [ChunkedCt1SampledPBOwn]
  ipm enter as [pers hctxP, [h8, [ha0, [ha1, [hsret, [[pure _hpbB, [hucPB, [hencPB, hdecPB]]], hheap]]]]]]
  ipm have ⟨pure w0, ⟨pure mid120, [pure hw0P, [hpb0, [hmid120, hucH]]]⟩⟩ consuming [hucPB] by
    (unpack_arm7_uc_pb m c.pbPtr v.uc)
  rcases hw0P with ⟨hw0_ne, hw0_ge11, h120⟩
  have hne_add2 : w0 + 2#64 ≠ 0#64 := by
    intro h; apply hw0_ne; dsimp only [nicheMinus2Word]; bv_omega
  ipm goal apply by (wp_entry_b0_to_b2 c x1 x2 x3 x4 x5 x6 v0 v1 v2 v3 v4 w0
    (ctx ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsTo (c.pbPtr + 8#64) .full mid120 ∗ Arm7UcPBHeap m v.uc w0 mid120 ∗
      OptPolyEncoderPBOwn m.Block (c.pbPtr + 0x80#64) .full v.sendingCt1 ∗
      OptPolyDecoderPBOwn m.Block (c.pbPtr + 0xb8#64) .full v.receivingEk ∗
      m.Heap c.physAvail c.slotsAvail) hne_add2 ?_)
  · ipm frame!
  · ipm enter as [h8, [hpb0, [pers hctxP, [ha0, [ha1, [hsret, [hmid120, [hucH, [hencPB, [hdecPB, hheap]]]]]]]]]]
    ipm goal apply by (wp_entry_b2_arm7 c hro x1 x2 x3 x4 x5 x6 v3 v4 w0
      (ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        ptsToU64 c.pbPtr .full w0 ∗ ptsTo (c.pbPtr + 8#64) .full mid120 ∗ Arm7UcPBHeap m v.uc w0 mid120 ∗
        OptPolyEncoderPBOwn m.Block (c.pbPtr + 0x80#64) .full v.sendingCt1 ∗
        OptPolyDecoderPBOwn m.Block (c.pbPtr + 0xb8#64) .full v.receivingEk ∗
        m.Heap c.physAvail c.slotsAvail ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) hw0_ge11 ?_)
    · ipm frame!
    · exact wp_arm7_ct1Sampled c v w0 mid120 hpb_c h120

end LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group6
