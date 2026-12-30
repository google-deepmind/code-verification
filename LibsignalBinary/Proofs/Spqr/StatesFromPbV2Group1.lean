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

/-!
# SPQR v1.6.0 `States::from_pb` V5 Group 1 (`none`, Arm 0 `KeysUnsampled`, Arm 3 `Ct1Received`, Arm 10 `Ct2Sampled`)

Proves `AbiCallOk` contracts on `spqrStatesFromPb_l1` / `spqrStatesFromPb_l2` for the `none` branch,
Arm 0 (`KeysUnsampled`, `B3`), Arm 3 (`Ct1Received`, `B36`), and Arm 10 (`Ct2Sampled`, `B73`).
-/

set_option autoImplicit false
set_option maxRecDepth 4000

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group1
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiCallOk
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepConj_elim_left sepConj_elim_right
  sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_append ptsTo_uninit_of_full
)
open AtomSep.Pure (readSlice readSlice_length writeSlice)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open ProofLib.V4 (V4Fn Val)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error PolyEncoder PolynomialEncoder ProtoAuthenticator Authenticator
  V1State States spqrPolyApi spqrAuthApi encoderFromPbStateDecode pbToProtoPolyEncoder
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk (EkSentCt1Received)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn PolyEncoderOwn ProtoAuthenticatorOwn AuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  V1StatePBOwn OptProtoAuthenticatorOwn
  ChunkedKeysUnsampledPBOwn UnchunkedKeysUnsampledPBOwn OptUnchunkedKeysUnsampledPBOwn
  ChunkedCt1ReceivedPBOwn OptUnchunkedEkSentCt1ReceivedPBOwn UnchunkedEkSentCt1ReceivedPBOwn
  ChunkedCt2SampledPBOwn OptUnchunkedCt2SentPBOwn UnchunkedCt2SentPBOwn
  polyEncoderFromPb_isOk
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  ChunkedCt1ReceivedOwn ChunkedCt2SampledOwn EkSentCt1ReceivedResultOwn PolyEncoderFromPbOutOwn
  StatesOwn StatesResultOwn UnchunkedCt2SentOwn UnchunkedEkSentCt1ReceivedOwn
  UnchunkedKeysUnsampledOwn statesFromPbSpec
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (
  PolyEncCoreHeap ProtoPolyEncHeap polyEncTag64 unpack_polyEncoderTag64
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  ct1SentFromPbAtom ekSentCt1RecvFromPbAtom statesFromPbAtom statesFromPbJtAtom
  SpqrStatesFromPbPlacement SpqrStatesFromPbCodeCtx SpqrStatesFromPbDeps
  V1StateAuthMaxOk OptAuthMaxOk
  optAllocPhysCost optAllocSlotsCost inlineAuthPhysCost inlineAuthSlotsCost
  add_ofNat_bound leBytes64_length pack_byteVec_hdr
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  SpqrErrWitness optCallAuthPhys optCallAuthSlots optEncPhys optEncSlots
  pack_spqrErr_3u64 spqrErrWitness_stateDecode
  statesFromPbPhysNeed statesFromPbSlotsNeed statesFromPbStackNeed
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (
  leBytes128_word128_readSlice16 leBytes64_word64_readSlice8 readSlice_adj_append
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbPack (
  pack_tail_040 pack_tail_1d0 pack_tail_200
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (
  ClonedVecBuf clonedVecBuf_empty clonedVecBuf_nonempty pack_cloned_byteVec reclaim_clonedVecBuf
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunked (
  ekSentCt1RecvFromPbPhysNeed ekSentCt1RecvFromPbSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs (
  spqrStatesFromPbDeadIds markDeadFn markDeadHints raiseFn_markDead_getElem?
  StatesV5EpBlocks StatesV5Ctx SWP sretInitOwn
  spqrStatesFromPb_v5_ctx_sound wp_entry_none wp_entry_b0_to_b2 wp_entry_b2_arm
  wp_err_441 wp_ok_429 wpOps_call_ipm v5A64
  deallocV5Spec dropGlueV5Spec ekSentCt1RecvFromPbV5Spec polyEncFromPbV5Spec
  EkSentUcParts V2OkStageGaps V2OkStageOwn V2SretWritten mkOk429Regs
  VecProps IteBuf OptEncHeap ByteVecHeap OptProtoAuthHeap
  merge_pts_off polyEncTag64_ne_two polyEncTag64_trunc32 ofNat64_ne_nicheMinus2
  enc392_sretBytes_eq leBytes32_zext8_slice1 u64_reassemble_0680
  unpack_optPolyEncPB unpack_byteVecOwn unpack_byteVecOwn24 repack_byteVecOwn
  unpack_optProtoAuth repack_optProtoAuth
  iteBuf_close_ne iteBuf_open_ne iteBuf_to_uninit
  ite_emp_eq_zero ite_emp_ne_zero leBytes64_word64_exact
  list_headD_eq_getD0 ofNat64_beq_zero_false ofNat64_beq_zero_true ofNat64_bne_zero_true
  pack_stateDecode_3u64 ptsTo_bytes8_eq_u64 split_1400_copy_v2 split_a0_240_stage
  split_alloca0_okStage unpack_ekSentUcOwn_v2 unpack_spqrErr_3u64_v2
  v2_enc392_stage_finish_L v2_pack_protoPolyEnc_copy v2_repack_optPolyEnc_some
  v2_sret_pack_enc008 v2_unpack_byteVec v2_x28_eq_v1_x28 ws_copy24_overlap zext64_zext32_8
  v5_zeroFin_or
)
open GeneratedLean.VDec.SpqrV5StatesFromPbDecomp (
  spqrStatesFromPb_ccTable spqrStatesFromPb_hints spqrStatesFromPb_l1
  spqrStatesFromPb_atom_ok
)

private abbrev P0 (base : BitVec 64) (off : Nat) (bs : List (BitVec 8)) : SepProp :=
  ptsTo (base + BitVec.ofNat 64 off) .full bs

private abbrev U0 (base : BitVec 64) (off n : Nat) : SepProp :=
  ptsToUninit (base + BitVec.ofNat 64 off) n

private abbrev W0 (base : BitVec 64) (off : Nat) (w : BitVec 64) : SepProp :=
  ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 w)

/-! ## 1. Shared V5 Function Instance & `none` Branch -/

private abbrev spqrFn2Live : V4Fn :=
  ProofLib.V4.L2.raiseFn .erased (markDeadFn spqrStatesFromPb_l1 spqrStatesFromPbDeadIds) {}

private theorem spqrEpBlocks : StatesV5EpBlocks spqrFn2Live where
  h0 := raiseFn_markDead_getElem? spqrStatesFromPb_l1 spqrStatesFromPbDeadIds 0 rfl rfl rfl
  h1 := raiseFn_markDead_getElem? spqrStatesFromPb_l1 spqrStatesFromPbDeadIds 1 rfl rfl rfl
  h2 := raiseFn_markDead_getElem? spqrStatesFromPb_l1 spqrStatesFromPbDeadIds 2 rfl rfl rfl
  h301 := raiseFn_markDead_getElem? spqrStatesFromPb_l1 spqrStatesFromPbDeadIds 301 rfl rfl rfl
  h429 := raiseFn_markDead_getElem? spqrStatesFromPb_l1 spqrStatesFromPbDeadIds 429 rfl rfl rfl
  h430 := raiseFn_markDead_getElem? spqrStatesFromPb_l1 spqrStatesFromPbDeadIds 430 rfl rfl rfl
  h441 := raiseFn_markDead_getElem? spqrStatesFromPb_l1 spqrStatesFromPbDeadIds 441 rfl rfl rfl
  h442 := raiseFn_markDead_getElem? spqrStatesFromPb_l1 spqrStatesFromPbDeadIds 442 rfl rfl rfl

section ElimBupdBlocks

private theorem v5_elimUninit_wpBlockTerm_of_blk
    {envCtx : ProofLib.Arm64.V4.Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {fn : V4Fn} {ab : ProofLib.V4.AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect ProofLib.Arm64.V4.arm64V4Arch.DivW) → Prop}
    {bid : ProofLib.V4.BlockId} {args : List Val} {blk : ProofLib.V4.V4Block}
    (hBlk : fn.blocks[bid]? = some blk)
    (hOps : AtomSep.IPM.ElimUninit
      (ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse
        (fun env' => ProofLib.V4.wpTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx bid
          (ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
          post tailPost blk.term env'))) :
    AtomSep.IPM.ElimUninit
      (ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit bid args) := by
  have heq : ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit bid args =
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse
        (fun env' => ProofLib.V4.wpTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx bid
          (ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
          post tailPost blk.term env') := by
    have h1 := ProofLib.V4.wpBlockTerm_unfold ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit bid args
    have h2 := ProofLib.V4.wpBlockTerm_elim ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit bid args
    dsimp only [ProofLib.V4.wpBlockStep] at h1 h2
    rw [hBlk] at h1 h2; dsimp only at h1 h2
    rw [ProofLib.Arm64.V4.arm64V4Arch.emitLeak_erased, AtomSep.IPM.IpmLogic.emp_sepConj] at h1 h2
    exact AtomSep.IPM.IpmLogic.entails_antisymm h2 h1
  rw [heq]; exact hOps

open Lean Meta Elab Tactic in
private meta partial def solveWpOpsElim (fuel : Nat) (g : MVarId) : MetaM Unit := do
  if fuel == 0 then throwError "solve_v5_elim: out of fuel"
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let isUninit := ty.isAppOf ``AtomSep.IPM.ElimUninit
    let P := ty.appArg!
    if P.isAppOfArity ``ProofLib.V4.wpBlockTerm 12 then
      match ← trySynthInstance ty with
      | .some inst => g.assign inst; return
      | _ => pure ()
      let thm := if isUninit then ``v5_elimUninit_wpBlockTerm_of_blk else ``StatesFromPbV2Defs.v5_elimBupd_wpBlockTerm_of_blk
      let gs ← g.apply (mkConst thm) { allowSynthFailures := true }
      let some gBlk ← gs.findM? fun m => do return (← instantiateMVars (← m.getType)).isAppOf ``Eq
        | throwError "solve_v5_elim: no Eq goal in {gs.length}"
      let some gOps ← gs.findM? fun m => do
        let t ← instantiateMVars (← m.getType)
        return t.isAppOf ``AtomSep.IPM.ElimBupd || t.isAppOf ``AtomSep.IPM.ElimUninit
        | throwError "solve_v5_elim: no Elim goal in {gs.length}"
      let gsBlk ← gBlk.apply (mkConst ``raiseFn_markDead_getElem?)
      for m in gsBlk do
        if !(← m.isAssigned) && (← instantiateMVars (← m.getType)).isAppOf ``Eq then
          m.refl
      solveWpOpsElim (fuel - 1) gOps
    else if P.isAppOfArity ``ProofLib.V4.wpOps 10 then
      let args := P.getAppArgs
      let opsWhnf ← whnf args[7]!
      if opsWhnf.isAppOfArity ``List.cons 3 then
        let op ← whnf (opsWhnf.getArg! 1)
        let rest := opsWhnf.getArg! 2
        let ops' := mkApp3 opsWhnf.getAppFn (opsWhnf.getArg! 0) op rest
        let P' := mkAppN P.getAppFn (args.set! 7 ops')
        let g ← g.change (mkApp ty.appFn! P')
        if op.isAppOfArity ``ProofLib.V4.Op.load 2 then
          let inst := if isUninit then ``ProofLib.Arm64.V5.instElimUninitArm64WpOpsLoad else ``ProofLib.Arm64.V5.instElimBupdArm64WpOpsLoad
          let [] ← g.apply (mkConst inst)
            | throwError "solve_v5_elim: load left subgoals"
        else if !isUninit && op.isAppOfArity ``ProofLib.V4.Op.store 3 then
          let [] ← g.apply (mkConst ``StatesFromPbV2Defs.instElimBupdArm64BaseWpOpsStore)
            | throwError "solve_v5_elim: store left subgoals"
        else if !isUninit && op.isAppOfArity ``ProofLib.V4.Op.callInd 3 then
          let [] ← g.apply (mkConst ``ProofLib.Arm64.V5.instElimBupdArm64WpOpsCallInd)
            | throwError "solve_v5_elim: callInd left subgoals"
        else if op.isAppOfArity ``ProofLib.V4.Op.pure 2 then
          let inst := if isUninit then ``ProofLib.Arm64.V5.instElimUninitArm64WpOpsPure else ``ProofLib.Arm64.V5.instElimBupdArm64BaseWpOpsPure
          match ← g.apply (mkConst inst) { allowSynthFailures := true } with
          | [] => pure ()
          | [g'] => solveWpOpsElim (fuel - 1) g'
          | _ => throwError "solve_v5_elim: expected <=1 subgoal for pure"
        else if op.isAppOfArity ``ProofLib.V4.Op.undef 1 then
          let inst := if isUninit then ``ProofLib.Arm64.V5.instElimUninitArm64WpOpsUndef else ``ProofLib.Arm64.V5.instElimBupdArm64WpOpsUndef
          match ← g.apply (mkConst inst) { allowSynthFailures := true } with
          | [] => pure ()
          | [g'] =>
            let (_, g') ← g'.intro1
            solveWpOpsElim (fuel - 1) g'
          | _ => throwError "solve_v5_elim: expected <=1 subgoal for undef"
        else
          match ← trySynthInstance (← g.getType) with
          | .some inst => g.assign inst
          | _ => throwError "solve_v5_elim: unsupported op {op}"
      else if opsWhnf.isAppOfArity ``List.nil 1 then
        let P' := mkAppN P.getAppFn (args.set! 7 opsWhnf)
        let g ← g.change (mkApp ty.appFn! P')
        let inst := if isUninit then ``ProofLib.Core.V5.instElimUninitWpOpsNil else ``ProofLib.Arm64.V4.Bridges.instElimBupd_wpOps_nil
        match ← g.apply (mkConst inst) { allowSynthFailures := true } with
        | [] => pure ()
        | [g'] =>
          let ty' ← instantiateMVars (← g'.getType)
          let kApp := ty'.appArg!.headBeta
          let g' ← g'.change (mkApp ty'.appFn! kApp)
          solveWpOpsElim (fuel - 1) g'
        | _ => throwError "solve_v5_elim: expected <=1 subgoal for nil"
      else
        throwError "solve_v5_elim: unexpected ops {opsWhnf}"
    else if P.isAppOfArity ``ProofLib.V4.wpTerm 10 then
      let args := P.getAppArgs
      let tWhnf ← whnf args[8]!
      let P' := mkAppN P.getAppFn (args.set! 8 tWhnf)
      let g ← g.change (mkApp ty.appFn! P')
      if tWhnf.isAppOfArity ``ProofLib.V4.Term.br 2 then
        let inst := if isUninit then ``ProofLib.Core.V5.instElimUninitWpTermBr else ``ProofLib.Core.V5.instElimBupdWpTermBr
        let gs ← g.apply (mkConst inst) { allowSynthFailures := true }
        for g' in gs do solveWpOpsElim (fuel - 1) g'
      else if tWhnf.isAppOfArity ``ProofLib.V4.Term.condBr 5 then
        let inst := if isUninit then ``ProofLib.Core.V5.instElimUninitWpTermCondBr else ``ProofLib.Core.V5.instElimBupdWpTermCondBr
        let gs ← g.apply (mkConst inst) { allowSynthFailures := true }
        for g' in gs do solveWpOpsElim (fuel - 1) g'
      else
        match ← trySynthInstance (← g.getType) with
        | .some inst => g.assign inst
        | _ => throwError "solve_v5_elim: failed on wpTerm {tWhnf}"
    else
      match ← trySynthInstance ty with
      | .some inst => g.assign inst
      | _ => throwError "solve_v5_elim: unsupported goal {P}"

open Lean Elab Tactic in
local elab "solve_v5_elim" : tactic => do
  solveWpOpsElim 64 (← getMainGoal)

variable (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx) (cfg : ProofLib.Arm64.V4.Arm64CallCfg)
  (ab : ProofLib.V4.AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
  (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect ProofLib.Arm64.V4.arm64V4Arch.DivW) → Prop)
  (args : List Val)

private instance instElimBupdBlk441 : AtomSep.IPM.ElimBupd
    (ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg spqrFn2Live ab
      post tailPost onExit 441 args) := by solve_v5_elim

private instance instElimBupdBlk429 : AtomSep.IPM.ElimBupd
    (ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg spqrFn2Live ab
      post tailPost onExit 429 args) := by solve_v5_elim

private instance instElimUninitBlk429 : AtomSep.IPM.ElimUninit
    (ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg spqrFn2Live ab
      post tailPost onExit 429 args) := by solve_v5_elim

private instance instElimBupdBlk87 : AtomSep.IPM.ElimBupd
    (ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg spqrFn2Live ab
      post tailPost onExit 87 args) := by solve_v5_elim

private instance instElimBupdBlk222 : AtomSep.IPM.ElimBupd
    (ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg spqrFn2Live ab
      post tailPost onExit 222 args) := by solve_v5_elim

private instance instElimBupdBlk38 : AtomSep.IPM.ElimBupd
    (ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg spqrFn2Live ab
      post tailPost onExit 38 args) := by solve_v5_elim

private instance instElimBupdBlk90 : AtomSep.IPM.ElimBupd
    (ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg spqrFn2Live ab
      post tailPost onExit 90 args) := by solve_v5_elim

private instance instElimBupdBlk75 : AtomSep.IPM.ElimBupd
    (ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg spqrFn2Live ab
      post tailPost onExit 75 args) := by solve_v5_elim

end ElimBupdBlocks

private theorem spqrNoTls : ProofLib.Arm64.V4.fnUsesTlsBase spqrStatesFromPb_l1 = false := by
  decide +kernel

private theorem spqrDeadOk :
    (markDeadHints spqrStatesFromPb_hints spqrStatesFromPbDeadIds).blocks.all
      (fun b => b.dead || b.off + b.insnsLen * 4 <= 11480 || 11540 < b.off) = true := by
  decide +kernel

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
      SWP c 0 [.int .w64 c.sretPtr, .int .w64 c.pbPtr,
        .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4, .int .w64 x5, .int .w64 x6,
        .v128 v0, .v128 v1, .v128 v2, .v128 v3, .v128 v4]) :
    AbiCallOk onExit (pl.atomAddr statesFromPbAtom.id) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
        (statesFromPbStackNeed deps)) := by
  have hcode_ct1 : ctx ⊢ CodeAtomLoaded ct1SentFromPbAtom pl :=
    hctx.trans (sepConj_elim_left _ _)
  have hcode_ek : ctx ⊢ CodeAtomLoaded ekSentCt1RecvFromPbAtom pl :=
    hctx.trans ((sepConj_elim_right _ _).trans (sepConj_elim_left _ _))
  have hcode_main : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl :=
    hctx.trans ((sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans (sepConj_elim_left _ _)))
  exact spqrStatesFromPb_v5_ctx_sound deps hpl hcode_main hcode_ct1 hcode_ek
    spqrStatesFromPb_ccTable spqrStatesFromPb_hints spqrStatesFromPb_l1
    spqrStatesFromPb_atom_ok spqrNoTls spqrDeadOk
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl spqrEpBlocks
    pbPtr sretPtr pb physAvail slotsAvail hmax_or hBody

private theorem add_ofNat_bv64_ne_zero {n : Nat} (hn : n < 2 ^ 63) (k : BitVec 64)
    (hk : k = 1#64 ∨ k = 2#64) : ((BitVec.ofNat 64 n + k) == 0#64) = false := by
  rcases hk with rfl | rfl <;> (rw [beq_eq_false_iff_ne]; bv_omega)

/-- V5 `AbiCallOk` contract for `pb.innerState = none`. -/
public theorem states_from_pb_none_ok {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (hpl : SpqrStatesFromPbPlacement pl)
    (pbPtr sretPtr : BitVec 64) (pb : V1State) (physAvail slotsAvail : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl)
    (hnone : pb.innerState = none) :
    AbiCallOk onExit (pl.atomAddr statesFromPbAtom.id) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
        (statesFromPbStackNeed deps)) :=
  spqr_v5_run m deps hpl pbPtr sretPtr pb physAvail slotsAvail hmax_or hctx
    fun c x1 x2 x3 x4 x5 x6 v0 v1 v2 v3 v4 hpbEq => by
      ipm enter as [pers hctx0, hrest]
      ipm goal apply by (wp_entry_none c x1 x2 x3 x4 x5 x6 v0 v1 v2 v3 v4 (hpbEq ▸ hnone))
      ipm goal exact hrest

/-! ## 2. Arm 0: `KeysUnsampled` (`B3`) -/

private theorem val_eq_int64 {v : Val} (h : v.ty = .int .w64) : ∃ x : BitVec 64, v = .int .w64 x := by
  cases v with | int w x => cases h; exact ⟨x, rfl⟩ | _ => cases h

private theorem val_eq_v128 {v : Val} (h : v.ty = .v128) : ∃ x : BitVec 128, v = .v128 x := by
  cases v with | v128 x => exact ⟨x, rfl⟩ | _ => cases h

open Lean Meta Elab Tactic in
local elab "v5_unpack_undefs" : tactic => do
  let mut g ← getMainGoal
  let mut changed := true
  while changed do
    changed := false
    let lctx ← g.withContext getLCtx
    for decl in lctx do
      if decl.isImplementationDetail then continue
      let ty ← g.withContext (instantiateMVars decl.type)
      let some (_, lhs, rhs) := ty.eq? | continue
      if !lhs.isAppOfArity ``ProofLib.V4.Val.ty 1 then continue
      let v := lhs.appArg!
      if !v.isFVar then continue
      let is64 := rhs.isAppOf ``ProofLib.V4.Ty.int
      let is128 := rhs.isConstOf ``ProofLib.V4.Ty.v128
      if !is64 && !is128 then continue
      let thm := if is64 then ``val_eq_int64 else ``val_eq_v128
      let g' ← g.withContext do
        let pf := mkApp2 (mkConst thm) v decl.toExpr
        let (fvarEx, g1) ← g.note `_hEx pf
        let #[sub] ← g1.cases fvarEx | throwError "v5_unpack_undefs: cases failed"
        subst sub.mvarId sub.fields[1]!.fvarId!
      g := g'
      changed := true
      break
  replaceMainGoal [g]

local macro "v5_reclaim_bupd_done" : tactic =>
  `(tactic| (dsimp only [AtomSep.IPM.EnvsEntails, AtomSep.IPM.Env.interp];
             simp only [AtomSep.IPM.IpmLogic.pers_emp, AtomSep.IPM.IpmLogic.emp_sepConj,
               AtomSep.IPM.IpmLogic.sepConj_emp];
             exact AtomSep.bupd_intro _))

section Arm0Helpers

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) spqrFn2Live)

private theorem wp_arm0_err_87 (x28 : BitVec 64) (pa sa : Nat)
    (hok : c.errOk .stateDecode pa sa) :
    (ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 87 [.int .w64 0#64, .int .w64 c.sretPtr, .int .w64 x28] := by
  dsimp only [sretInitOwn]; rw [hok.1]
  ipm enter as [h8, [hs20, ⟨pure tail, pure htail, htailP⟩], hpb, hheap, ha0, ha1]
  v5_split_u hs20, c.sretPtr, [8, 8, 8, 8] => [hs0, [hs8, [hs10, hs18]]]
  v5_step_jmp
  ipm goal apply by (wp_err_441 c .stateDecode tail pa sa hok.1 htail hok.2.1 hok.2.2)
  ipm frame!
  ipm goal apply by (pack_stateDecode_3u64 c.sretPtr vecNoneNicheWord x28 c.hsret)
  ipm frame!

private theorem arm0_b249 (bufMk dstRk dstMk : BitVec 64)
    (v : V1State.Chunked.KeysUnsampled) (u : V1State.Unchunked.KeysUnsampled)
    (a : ProtoAuthenticator) (pa sa : Nat)
    (Ppb : SepProp) (hPpb : Ppb ⊢ |==> ptsToUninit c.pbPtr 0xe0)
    (g0 g1 g2 g3 g4 g5 g6 gv3 gv4 g11 g12 g18 g19 g20 : Val)
    (hg0 : g0.ty = .int .w64) (hg1 : g1.ty = .int .w64) (hg2 : g2.ty = .int .w64)
    (hg3 : g3.ty = .int .w64) (hg4 : g4.ty = .int .w64) (hg5 : g5.ty = .int .w64)
    (hg6 : g6.ty = .int .w64) (hgv3 : gv3.ty = .v128) (hgv4 : gv4.ty = .v128)
    (hg11 : g11.ty = .int .w64) (hg12 : g12.ty = .int .w64)
    (hg18 : g18.ty = .int .w64) (hg19 : g19.ty = .int .w64) (hg20 : g20.ty = .int .w64)
    (hpb : c.pb.innerState = some (.keysUnsampled v))
    (huc : v.uc = some u) (hauth : u.auth = some a)
    (hrk_len63 : a.rootKey.length < 2 ^ 63)
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗ Ppb ∗ m.Heap pa sa ∗
      ptsToUninit c.a0 224 ∗ W0 c.a0 224 dstRk ∗ U0 c.a0 232 2080 ∗
      ptsTo c.a1 .full (leBytes64 bufMk) ∗
      ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey) ⊢
      SWP c 249
        [g0, g1, g2, g3, g4, g5, g6, gv3, gv4, .int .w64 c.sretPtr,
         .int .w64 (c.allocaBase 0 + 2336#64), g11, g12,
         .int .w64 (c.allocaBase 0 + 864#64), .int .w64 (c.allocaBase 0 + 592#64),
         .int .w64 (BitVec.ofNat 64 a.macKey.length), .int .w64 u.epoch,
         .int .w64 u.epoch, g18, g19, g20,
         .int .w64 (BitVec.ofNat 64 a.rootKey.length),
         .int .w64 (BitVec.ofNat 64 a.rootKey.length), .int .w64 dstMk] := by
  obtain ⟨x0, rfl⟩ := val_eq_int64 hg0; obtain ⟨x1, rfl⟩ := val_eq_int64 hg1
  obtain ⟨x2, rfl⟩ := val_eq_int64 hg2; obtain ⟨x3, rfl⟩ := val_eq_int64 hg3
  obtain ⟨x4, rfl⟩ := val_eq_int64 hg4; obtain ⟨x5, rfl⟩ := val_eq_int64 hg5
  obtain ⟨x6, rfl⟩ := val_eq_int64 hg6; obtain ⟨xv3, rfl⟩ := val_eq_v128 hgv3
  obtain ⟨xv4, rfl⟩ := val_eq_v128 hgv4; obtain ⟨x11, rfl⟩ := val_eq_int64 hg11
  obtain ⟨x12, rfl⟩ := val_eq_int64 hg12
  obtain ⟨x18, rfl⟩ := val_eq_int64 hg18; obtain ⟨x19, rfl⟩ := val_eq_int64 hg19
  obtain ⟨x20, rfl⟩ := val_eq_int64 hg20
  have hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
      .ok (.keysUnsampled { uc := { epoch := u.epoch, auth := Authenticator.fromPb a } }) := by
    simp [States.from_pb, hpb,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.from_pb, huc,
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.from_pb, hauth,
      spqrAuthApi, Bind.bind, Except.bind, Functor.map, Except.map]
  dsimp only [sretInitOwn, W0, U0]; rw [hres]
  ipm enter as [pers hctx, h8, hsretU, hPpbH, hheap, ha0a, ha0_224, ha0b, ha1m, hcrk, hcmk]
  v5_auto_ops
  v5_br_false (add_ofNat_bv64_ne_zero hrk_len63 1#64 (Or.inl rfl))
  v5_step_jmp
  simp only [show c.allocaBase 0 + 864#64 = c.a0 + 856#64 by dsimp only [StatesV5Ctx.a0]; bv_omega,
    show c.allocaBase 0 + 592#64 = c.a0 + 584#64 by dsimp only [StatesV5Ctx.a0]; bv_omega]
  -- Extract undef values from B250
  v5_unpack_undefs
  ipm update hpbU consuming [hPpbH] by hPpb
  v5_reclaim [ha0a ha0_224 ha0b] => ha0all
  ipm have [hgaps, [hu94, [hua8, [hubc, [huc0, [hud8, [huf0, [hu100, [hu250, [hu360, hu770]]]]]]]]]]
    consuming [ha0all] by (Entails.of_eq (split_alloca0_okStage c.a0))
  ipm update exists b94, [pure hb94, hb94p] from hyp hu94
  ipm update exists ba8, [pure hba8, hba8p] from hyp hua8
  ipm update exists bbc, [pure hbbc, hbbcp] from hyp hubc
  ipm update exists bc0, [pure hbc0, hbc0p] from hyp huc0
  ipm update exists bd8, [pure hbd8, hbd8p] from hyp hud8
  ipm update exists bf0, [pure hbf0, hbf0p] from hyp huf0
  ipm update exists s100, [pure hs100, hs100p] from hyp hu100
  ipm update exists s250, [pure hs250, hs250p] from hyp hu250
  ipm update exists s360, [pure hs360, hs360p] from hyp hu360
  ipm update exists s770, [pure hs770, hs770p] from hyp hu770
  rw [leBytes64_word64_exact ba8 hba8, leBytes64_word64_exact bc0 hbc0,
    leBytes64_word64_exact bd8 hbd8, leBytes64_word64_exact bf0 hbf0]
  ipm goal apply by (wp_ok_429 c
    dstRk (BitVec.ofNat 64 a.macKey.length) _ _ _ _ 2#64 (BitVec.ofNat 64 a.rootKey.length) _
    (BitVec.ofNat 64 a.rootKey.length) (BitVec.ofNat 64 a.macKey.length) dstMk
    (BitVec.ofNat 64 a.macKey.length) u.epoch _ _ _ _ _ _ _ _ _ _ _ _ _ _
    b94 (word64OfBytesLE ba8 0) bbc (word64OfBytesLE bc0 0)
    (word64OfBytesLE bd8 0) (word64OfBytesLE bf0 0)
    s100 s250 s360 s770 bufMk
    (ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey) pa sa
    hb94 hbbc hs100 hs250 hs360 hs770 hpa hsa ?_)
  · dsimp only [V2OkStageOwn]; ipm frame!
  · rw [hres]
    refine (show ∀ rb : MachineRegs, rb.x20 = 2#64 →
        rb.x18 = BitVec.ofNat 64 a.rootKey.length → rb.x9 = dstRk →
        rb.x12 = BitVec.ofNat 64 a.rootKey.length → rb.x30 = BitVec.ofNat 64 a.macKey.length →
        rb.x16 = dstMk → rb.x7 = BitVec.ofNat 64 a.macKey.length → rb.x13 = u.epoch →
        (V2SretWritten c.sretPtr rb b94 (word64OfBytesLE ba8 0) bbc (word64OfBytesLE bc0 0)
          (word64OfBytesLE bd8 0) (word64OfBytesLE bf0 0) s100 s250 s360 s770 bufMk ∗
          (ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey)) ⊢
          StatesResultOwn (F := F) m.Block c.sretPtr .full
            (.ok (.keysUnsampled { uc := { epoch := u.epoch, auth := Authenticator.fromPb a } }))
        from fun rb hx20 hx18 hx9 hx12 hx30 hx16 hx7 hx13 => ?_)
      _ rfl rfl rfl rfl rfl rfl rfl rfl
    have hs8_48 : (c.sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 := add_ofNat_bound c.hsret (by decide)
    have hrk := pack_cloned_byteVec m (c.sretPtr + 8#64) dstRk a.rootKey (by omega)
    have hmk := pack_cloned_byteVec m (c.sretPtr + 0x20#64) dstMk a.macKey (add_ofNat_bound c.hsret (by decide))
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrk hmk
    have htail := pack_tail_040 c.sretPtr rb b94 (word64OfBytesLE ba8 0) bbc
      (word64OfBytesLE bc0 0) (word64OfBytesLE bd8 0) (word64OfBytesLE bf0 0)
      s100 s250 s360 s770 bufMk hs100 hs250 hs360 hs770
    dsimp only [V2SretWritten, StatesResultOwn, StatesOwn,
      UnchunkedKeysUnsampledOwn, AuthenticatorOwn, Authenticator.fromPb]
    simp only [hx20, hx18, hx9, hx12, hx30, hx16, hx7, hx13,
      BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sep_rw [htail]; sep_rw [hrk]; sep_rw [hmk]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply sepExists_mono; intro tail
    refine Entails.trans
      (show _ ⊢ ⌜tail.length = 864⌝ ∗
        (ptsToU64 c.sretPtr .full 2#64 ∗
          ((SpqrByteVecOwn m.Block (c.sretPtr + 8#64) .full a.rootKey ∗
            SpqrByteVecOwn m.Block (c.sretPtr + 0x20#64) .full a.macKey) ∗
            ptsToU64 (c.sretPtr + 0x38#64) .full u.epoch) ∗
          ptsTo (c.sretPtr + 0x40#64) .full tail) by sep_perm) ?_
    apply pure_sepConj_elim_left; intro htl
    refine pure_sepConj_intro_left ⟨c.hsret, htl⟩ (sepConj_mono_right _ (sepConj_mono_left _ ?_))
    exact pure_sepConj_intro_left (add_ofNat_bound c.hsret (by decide))
      (sepConj_mono_left _ (pure_sepConj_intro_left hs8_48 Entails.rfl))

private theorem arm0_b237 (bufRk bufMk dstRk : BitVec 64) (capRk capMk : Nat)
    (v : V1State.Chunked.KeysUnsampled) (u : V1State.Unchunked.KeysUnsampled)
    (a : ProtoAuthenticator) (pa1 sa1 : Nat)
    (Ppb : SepProp) (hPpb : Ppb ⊢ |==> ptsToUninit c.pbPtr 0xe0)
    (g0 g1 g2 g3 g4 g5 g6 gv3 gv4 g11 g12 g21 : Val)
    (hg0 : g0.ty = .int .w64) (hg1 : g1.ty = .int .w64) (hg2 : g2.ty = .int .w64)
    (hg3 : g3.ty = .int .w64) (hg4 : g4.ty = .int .w64) (hg5 : g5.ty = .int .w64)
    (hg6 : g6.ty = .int .w64) (hgv3 : gv3.ty = .v128) (hgv4 : gv4.ty = .v128)
    (hg11 : g11.ty = .int .w64) (hg12 : g12.ty = .int .w64)
    (hg21 : g21.ty = .int .w64)
    (hpb : c.pb.innerState = some (.keysUnsampled v))
    (huc : v.uc = some u) (hauth : u.auth = some a)
    (hmk_max : a.macKey.length ≤ MAX_MALLOC_REQ)
    (vrk : VecProps bufRk a.rootKey capRk) (vmk : VecProps bufMk a.macKey capMk)
    (hpa1 : optAllocPhysCost a.macKey.length ≤ pa1)
    (hsa1 : optAllocSlotsCost a.macKey.length ≤ sa1)
    (hpaF : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa1 - optAllocPhysCost a.macKey.length)
    (hsaF : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa1 - optAllocSlotsCost a.macKey.length) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗ Ppb ∗ m.Heap pa1 sa1 ∗
      ptsToUninit c.a0 224 ∗ W0 c.a0 224 dstRk ∗ U0 c.a0 232 2080 ∗
      ptsTo c.a1 .full (leBytes64 bufMk) ∗
      ClonedVecBuf m dstRk a.rootKey ∗
      IteBuf m bufRk a.rootKey capRk ∗ IteBuf m bufMk a.macKey capMk) ⊢
      SWP c 237
        [g0, g1, g2, g3, g4, g5, g6, gv3, gv4, .int .w64 c.sretPtr,
         .int .w64 (c.allocaBase 0 + 2336#64), g11, g12,
         .int .w64 (c.allocaBase 0 + 864#64), .int .w64 (c.allocaBase 0 + 592#64),
         .int .w64 (BitVec.ofNat 64 a.macKey.length), .int .w64 u.epoch, .int .w64 u.epoch,
         .int .w64 (BitVec.ofNat 64 capRk), .int .w64 (BitVec.ofNat 64 capMk),
         .int .w64 bufRk, g21, .int .w64 (BitVec.ofNat 64 a.rootKey.length)] := by
  have hrk_len63 : a.rootKey.length < 2 ^ 63 := lt_of_le_of_lt vrk.hle vrk.hc63
  set pa2 := pa1 - optAllocPhysCost a.macKey.length
  set sa2 := sa1 - optAllocSlotsCost a.macKey.length
  have h245 : ∀ (dstMk : BitVec 64) (f0 f1 f2 f3 f4 f5 f6 fv3 fv4 f11 f12 f21 : Val),
      f0.ty = .int .w64 → f1.ty = .int .w64 → f2.ty = .int .w64 → f3.ty = .int .w64 →
      f4.ty = .int .w64 → f5.ty = .int .w64 → f6.ty = .int .w64 → fv3.ty = .v128 →
      fv4.ty = .v128 → f11.ty = .int .w64 → f12.ty = .int .w64 →
      f21.ty = .int .w64 →
      (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗ Ppb ∗ m.Heap pa2 sa2 ∗
        ptsToUninit c.a0 224 ∗ W0 c.a0 224 dstRk ∗ U0 c.a0 232 2080 ∗
        ptsTo c.a1 .full (leBytes64 bufMk) ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        IteBuf m bufRk a.rootKey capRk ∗ IteBuf m bufMk a.macKey capMk) ⊢
      SWP c 245
        [f0, f1, f2, f3, f4, f5, f6, fv3, fv4, .int .w64 c.sretPtr,
         .int .w64 (c.allocaBase 0 + 2336#64), f11, f12,
         .int .w64 (c.allocaBase 0 + 864#64), .int .w64 (c.allocaBase 0 + 592#64),
         .int .w64 (BitVec.ofNat 64 a.macKey.length), .int .w64 u.epoch, .int .w64 u.epoch,
         .int .w64 (BitVec.ofNat 64 capRk), .int .w64 (BitVec.ofNat 64 capMk),
         .int .w64 bufRk, f21, .int .w64 (BitVec.ofNat 64 a.rootKey.length),
         .int .w64 (BitVec.ofNat 64 a.rootKey.length), .int .w64 dstMk] := by
    intro dstMk f0 f1 f2 f3 f4 f5 f6 fv3 fv4 f11 f12 f21
      hf0 hf1 hf2 hf3 hf4 hf5 hf6 hfv3 hfv4 hf11 hf12 hf21
    have h247 : ∀ (q0 q1 q2 q3 q4 q5 q6 qv3 qv4 q11 q12 q18 q20 q21 : Val),
        q0.ty = .int .w64 → q1.ty = .int .w64 → q2.ty = .int .w64 → q3.ty = .int .w64 →
        q4.ty = .int .w64 → q5.ty = .int .w64 → q6.ty = .int .w64 → qv3.ty = .v128 →
        qv4.ty = .v128 → q11.ty = .int .w64 → q12.ty = .int .w64 →
        q18.ty = .int .w64 → q20.ty = .int .w64 → q21.ty = .int .w64 →
        (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗ Ppb ∗ m.Heap pa2 sa2 ∗
          ptsToUninit c.a0 224 ∗ W0 c.a0 224 dstRk ∗ U0 c.a0 232 2080 ∗
          ptsTo c.a1 .full (leBytes64 bufMk) ∗
          ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
          IteBuf m bufMk a.macKey capMk) ⊢
        SWP c 247
          [q0, q1, q2, q3, q4, q5, q6, qv3, qv4, .int .w64 c.sretPtr,
           .int .w64 (c.allocaBase 0 + 2336#64), q11, q12,
           .int .w64 (c.allocaBase 0 + 864#64), .int .w64 (c.allocaBase 0 + 592#64),
           .int .w64 (BitVec.ofNat 64 a.macKey.length), .int .w64 u.epoch, .int .w64 u.epoch,
           q18, .int .w64 (BitVec.ofNat 64 capMk), q20, q21,
           .int .w64 (BitVec.ofNat 64 a.rootKey.length),
           .int .w64 (BitVec.ofNat 64 a.rootKey.length), .int .w64 dstMk] := by
      intro q0 q1 q2 q3 q4 q5 q6 qv3 qv4 q11 q12 q18 q20 q21
        hq0 hq1 hq2 hq3 hq4 hq5 hq6 hqv3 hqv4 hq11 hq12 hq18 hq20 hq21
      dsimp only [W0, U0]
      ipm enter as [pers hctx, h8, hsretU, hPpbH, hheap, ha0a, ha0_224, ha0b, ha1m, hcrk, hcmk, hmkB]
      v5_auto_ops
      v5_opt_dealloc_ite m, bufMk, a.macKey, capMk, vmk, pa2, sa2, hmkB, hheap => (
        (try v5_step_jmp)
        ipm goal apply by (arm0_b249 c bufMk dstRk dstMk v u a pa2 sa2 Ppb hPpb
          _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *])
          (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *])
          (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *])
          (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *])
          (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *])
          (by simp only [ProofLib.V4.Val.ty, *]) hpb huc hauth hrk_len63 hpaF hsaF)
        dsimp only [W0, U0]; ipm frame!)
    dsimp only [W0, U0]
    ipm enter as [pers hctx, h8, hsretU, hPpbH, hheap, ha0a, ha0_224, ha0b, ha1m, hcrk, hcmk, hrkB, hmkB]
    v5_auto_ops
    v5_opt_dealloc_ite m, bufRk, a.rootKey, capRk, vrk, pa2, sa2, hrkB, hheap => (
      (try v5_step_jmp)
      ipm goal apply by (h247 _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *])
        (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *])
        (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *])
        (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *])
        (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *]))
      dsimp only [W0, U0]; ipm frame!)
  dsimp only [W0, U0]
  ipm enter as [pers hctx, h8, hsretU, hPpbH, hheap, ha0a, ha0_224, ha0b, ha1m, hcrk, hrkB, hmkB]
  v5_auto_ops
  v5_clone_vec_fast m, bufMk, a.macKey, capMk, vmk, pa1, sa1, hheap, hmkB,
    hmk_max, hpa1, hsa1, dstMk, hcmk => (
      (try v5_step_jmp)
      ipm goal apply by (h245 dstMk _ _ _ _ _ _ _ _ _ _ _ _
        (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *])
        (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *])
        (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *])
        (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *]))
      dsimp only [W0, U0]; ipm frame!)

end Arm0Helpers

/-- V5 `AbiCallOk` contract for Arm 0 (`KeysUnsampled`, `B3`). -/
public theorem states_from_pb_arm0_ok {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (hpl : SpqrStatesFromPbPlacement pl)
    (pbPtr sretPtr : BitVec 64) (pb : V1State) (v : V1State.Chunked.KeysUnsampled)
    (physAvail slotsAvail : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl)
    (hpb : pb.innerState = some (.keysUnsampled v)) :
    AbiCallOk onExit (pl.atomAddr statesFromPbAtom.id) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
        (statesFromPbStackNeed deps)) := by
  have hro : ctx ⊢ RODataAtomLoaded statesFromPbJtAtom pl :=
    hctx.trans ((sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans (sepConj_elim_right _ _)))
  refine spqr_v5_run m deps hpl pbPtr sretPtr pb physAvail slotsAvail hmax_or hctx
    fun c x1 x2 x3 x4 x5 x6 v0 v1 v2 v3 v4 hpbEq => ?_
  have hpb' : c.pb.innerState = some (.keysUnsampled v) := hpbEq ▸ hpb
  dsimp only [V1StatePBOwn]; rw [hpb']
  ipm enter as [pers hc, h8, ha0, ha1, hsret, ⟨pure tail160, pure htp, htag, hchunk, htail⟩, hheap]
  have htl160 : tail160.length = 160 := htp.2
  ipm goal apply by (wp_entry_b0_to_b2 c x1 x2 x3 x4 x5 x6 v0 v1 v2 v3 v4 0x8000000000000000#64
    (ctx ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ChunkedKeysUnsampledPBOwn m.Block (c.pbPtr + 8#64) .full v ∗
      ptsTo (c.pbPtr + 0x40#64) .full tail160 ∗ m.Heap c.physAvail c.slotsAvail)
    (by decide) ?_)
  · ipm goal split left [h8]; · ipm goal exact h8
    ipm goal split left [htag]; · ipm goal exact htag
    ipm goal split left []; · ipm goal exact hc
    ipm frame!
  · ipm enter as [h8, htag, [pers hc2, [ha0, [ha1, [hsret, [hchunk, [htail, hheap]]]]]]]
    ipm goal apply by (wp_entry_b2_arm c hro x1 x2 x3 x4 x5 x6 v3 v4 0 (by decide) 3 _
      (ptsToUninit (c.allocaBase 0) 8 ∗ ptsToU64 c.pbPtr .full 0x8000000000000000#64 ∗
        ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        ChunkedKeysUnsampledPBOwn m.Block (c.pbPtr + 8#64) .full v ∗
        ptsTo (c.pbPtr + 0x40#64) .full tail160 ∗ m.Heap c.physAvail c.slotsAvail)
      ⟨rfl, rfl⟩ ?_)
    · ipm goal split left []; · ipm goal exact hc2
      ipm frame!
    · dsimp only [ChunkedKeysUnsampledPBOwn, OptUnchunkedKeysUnsampledPBOwn, ptsToU64]
      ipm enter as [pers hc3, [h8, [hpb0, [ha0, [ha1, [hsret, [hchunk, [htail, hheap]]]]]]]]
      rcases huc : v.uc with _ | u
      · dsimp only
        ipm have ⟨pure ucTail, pure hucP, huc0, huc8⟩ from hyp hchunk
        have hucTl : ucTail.length = 48 := hucP.2
        v5_auto_ops; v5_br_t
        v5_step_jmp
        v5_reclaim [hpb0 huc0 huc8 htail] => hpbU
        have herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
          simp [States.from_pb, hpb',
            CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.from_pb, huc]
        ipm goal apply by (wp_arm0_err_87 c c.pbPtr c.physAvail c.slotsAvail
          ⟨herr, by omega, by omega⟩)
        ipm frame!
      · dsimp only [UnchunkedKeysUnsampledPBOwn, OptProtoAuthenticatorOwn]
        ipm have [pure hucBnd, [hauthOwn, hepoch]] from hyp hchunk
        rcases hauth : u.auth with _ | a
        · dsimp only
          ipm have ⟨pure aTail, pure haP, ha0w, ha8w⟩ from hyp hauthOwn
          have haTl : aTail.length = 40 := haP.2
          dsimp only [ptsToU64]
          v5_auto_ops; v5_br_f
          v5_auto_ops; v5_br_t
          v5_step_jmp
          v5_reclaim [hpb0 ha0w ha8w hepoch htail] => hpbU
          have herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
            simp [States.from_pb, hpb',
              CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.from_pb, huc,
              CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.from_pb, hauth,
              Bind.bind, Except.bind, Functor.map, Except.map]
          ipm goal apply by (wp_arm0_err_87 c c.pbPtr c.physAvail c.slotsAvail
            ⟨herr, by omega, by omega⟩)
          ipm frame!
        · dsimp only [ProtoAuthenticatorOwn]
          ipm have [pure haBnd, [hrkOwn, hmkOwn]] from hyp hauthOwn
          ipm have ⟨pure capRk, pure bufRk, pure vrk, [hcapRk, [hbufRk, [hlenRk, hrkBuf]]]⟩
            consuming [hrkOwn] by (v2_unpack_byteVec m (c.pbPtr + 8#64) a.rootKey)
          ipm have ⟨pure capMk, pure bufMk, pure vmk, [hcapMk, [hbufMk, [hlenMk, hmkBuf]]]⟩
            consuming [hmkOwn] by (v2_unpack_byteVec m ((c.pbPtr + 8#64) + 0x18#64) a.macKey)
          have ⟨hrk_max, hmk_max⟩ : a.rootKey.length ≤ MAX_MALLOC_REQ ∧ a.macKey.length ≤ MAX_MALLOC_REQ := by
            have := c.hmax; simpa [V1StateAuthMaxOk, OptAuthMaxOk, hpb', huc, hauth] using this
          have hneedP : statesFromPbPhysNeed c.deps c.pb =
              optAllocPhysCost a.rootKey.length + optAllocPhysCost a.macKey.length := by
            simp [statesFromPbPhysNeed, hpb', huc, hauth,
              StatesFromPbCommon.optInlineAuthPhys, inlineAuthPhysCost]
          have hneedS : statesFromPbSlotsNeed c.deps c.pb =
              optAllocSlotsCost a.rootKey.length + optAllocSlotsCost a.macKey.length := by
            simp [statesFromPbSlotsNeed, hpb', huc, hauth,
              StatesFromPbCommon.optInlineAuthSlots, inlineAuthSlotsCost]
          dsimp only [ptsToU64]
          v5_auto_ops
          v5_br_false (add_ofNat_bv64_ne_zero vrk.hc63 2#64 (Or.inr rfl))
          v5_auto_ops
          v5_br_false (add_ofNat_bv64_ne_zero vrk.hc63 1#64 (Or.inl rfl))
          v5_auto_ops
          v5_split_u ha0, c.a0, [224, 8, 2080] => [ha0a, [ha0_224, ha0b]]
          have hpa_rk : optAllocPhysCost a.rootKey.length ≤ c.physAvail := by
            have := c.hphys; omega
          have hsa_rk : optAllocSlotsCost a.rootKey.length ≤ c.slotsAvail := by
            have := c.hslots; omega
          v5_clone_vec_fast m, bufRk, a.rootKey, capRk, vrk, c.physAvail, c.slotsAvail,
            hheap, hrkBuf, hrk_max, hpa_rk, hsa_rk, dstRk, hcrk => (
              (try v5_step_jmp)
              ipm have hpbRaw := combine [hpb0, hcapRk, hbufRk, hlenRk, hcapMk, hbufMk, hlenMk, hepoch, htail]
              have hPpb : (ptsTo c.pbPtr .full (leBytes64 0x8000000000000000#64) ∗
                  ptsTo (c.pbPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 capRk)) ∗
                  ptsTo (c.pbPtr + 8#64 + 8#64) .full (leBytes64 bufRk) ∗
                  ptsTo (c.pbPtr + 8#64 + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 a.rootKey.length)) ∗
                  ptsTo (c.pbPtr + 8#64 + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 capMk)) ∗
                  ptsTo (c.pbPtr + 8#64 + 0x18#64 + 8#64) .full (leBytes64 bufMk) ∗
                  ptsTo (c.pbPtr + 8#64 + 0x18#64 + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
                  ptsTo (c.pbPtr + 8#64 + 0x30#64) .full (leBytes64 u.epoch) ∗
                  ptsTo (c.pbPtr + 0x40#64) .full tail160) ⊢ |==> ptsToUninit c.pbPtr 0xe0 := by
                ipm enter as [p0, p1, p2, p3, p4, p5, p6, p7, p8]
                v5_reclaim [p0 p1 p2 p3 p4 p5 p6 p7 p8] => pall
                v5_reclaim_bupd_done
              ipm goal apply by (arm0_b237 c bufRk bufMk dstRk capRk capMk v u a
                (c.physAvail - optAllocPhysCost a.rootKey.length)
                (c.slotsAvail - optAllocSlotsCost a.rootKey.length) _ hPpb
                _ _ _ _ _ _ _ _ _ _ _ _
                (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *])
                (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *])
                (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *])
                (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *]) (by simp only [ProofLib.V4.Val.ty, *])
                hpb' huc hauth hmk_max vrk vmk
                (by have := c.hphys; omega) (by have := c.hslots; omega)
                (by omega) (by omega))
              dsimp only [W0, U0]; ipm frame!)

/-! ## 3. Arm 3: `Ct1Received` (`B36`) -/

section Arm3Helpers

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) spqrFn2Live)

private theorem arm3_b222 (w0 w1 w2 : BitVec 64) (err : Error) (pa sa : Nat)
    (hok : c.errOk err pa sa) :
    (ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      SpqrErrWitness w0 w1 w2 err ∗ ptsToUninit c.pbPtr 0xe0 ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ m.Heap pa sa) ⊢
      SWP c 222 [.int .w64 c.sretPtr, .int .w64 w2, .int .w64 w1, .int .w64 w0] := by
  dsimp only [sretInitOwn]; rw [hok.1]
  ipm enter as [h8, [hs20, ⟨pure tail, pure htail, htailP⟩], hwit, hpbU, ha0, ha1, hheap]
  v5_split_u hs20, c.sretPtr, [8, 8, 8, 8] => [hs0, [hs8, [hs10, hs18]]]
  v5_step_jmp
  ipm goal apply by (wp_err_441 c err tail pa sa hok.1 htail hok.2.1 hok.2.2)
  ipm frame!
  have hpk := pack_spqrErr_3u64 (c.sretPtr + 8#64) w0 w1 w2 err
    (add_ofNat_bound c.hsret (by decide))
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hpk
  ipm goal apply by hpk; dsimp only [ptsToU64]; ipm frame!

private theorem arm3_b156 (v : V1State.Chunked.Ct1Received) (ekW0 w0 w1 w2 : BitVec 64)
    (ekTail48 : List (BitVec 8)) (err : Error) (pa sa : Nat)
    (hek48 : ekTail48.length = 48) (hok : c.errOk err pa sa) :
    (c.base pa sa ∗ SpqrErrWitness w0 w1 w2 err ∗
      ptsToUninit c.a0 1504 ∗ W0 c.a0 1504 ekW0 ∗ P0 c.a0 1512 ekTail48 ∗
      OptEncHeap m.Block v.sendingEk ekW0 ekTail48 ∗
      U0 c.a0 1560 752 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 156 [.int .w64 c.sretPtr, .int .w64 w2, .int .w64 w1, .int .w64 w0] := by
  dsimp only [StatesV5Ctx.base, W0, P0, U0]
  ipm enter as [[pers hctx, [h8, [hsret, [hpbU, hheap]]]], hwit, ha0a, h1504, h1512, hekH, ha0b, ha1]
  v5_auto_ops
  rcases hsek : v.sendingEk with _ | epb
  · dsimp only [OptEncHeap]; ipm have pure hw0 from hyp hekH; subst hw0; v5_br_t
    v5_reclaim [ha0a h1504 h1512 ha0b] => ha0
    ipm goal apply by (arm3_b222 c w0 w1 w2 err pa sa hok); ipm frame!
  · dsimp only [OptEncHeap]
    ipm have ⟨pure cap0, pure hcapP, hcore⟩ from hyp hekH; rcases hcapP with ⟨hc0, rfl⟩
    v5_br_false (add_ofNat_bv64_ne_zero hc0 1#64 (Or.inl rfl))
    have hre := v2_repack_optPolyEnc_some m (c.a0 + 1504#64) epb cap0 ekTail48
      (add_ofNat_bound c.hab (by decide)) hc0 hek48
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hre
    ipm have hproto consuming [h1504, h1512, hcore] by hre
    v5_auto_ops
    ipm goal apply by (wpOps_call_ipm (sym := 9) (cc := 5)
      (spec := dropGlueV5Spec m (c.a0 + 1504#64) 0x38
        (LibsignalBinary.Proofs.Spqr.Defs.ProtoPolyEncoderOwn m.Block (c.a0 + 1504#64) .full (pbToProtoPolyEncoder epb))
        pa sa)
      ⟨c.a0 + 1504#64, pbToProtoPolyEncoder epb, pa, sa, rfl⟩)
    ipm goal split left [hproto, hheap]
    · dsimp only [dropGlueV5Spec, v5A64, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
      ipm goal split left []
      · ipm goal pure; exact ⟨by dsimp only [StatesV5Ctx.a0]; bv_omega, add_ofNat_bound c.hab (by decide)⟩
      · ipm frame!
    ipm intro pure _rets, _hPost
    dsimp only [dropGlueV5Spec]
    ipm have [pure _hrets, ⟨pure pa', pure hpa', [h1504u, hheap]⟩] from hyp _hPost; subst _hrets
    dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
    v5_auto_steps; v5_jump_fast
    v5_reclaim [ha0a h1504u ha0b] => ha0
    ipm goal apply by (arm3_b222 c w0 w1 w2 err pa' sa ⟨hok.1, by have := hok.2.1; omega, hok.2.2⟩); ipm frame!

private theorem arm3_b218 (uc : EkSentCt1Received (spqrAuthApi F)) (up : EkSentUcParts m uc)
    (w1 w2 : BitVec 64) (pa sa : Nat) (P200 P240 : SepProp)
    (hP200 : P200 ⊢ |==> ptsToUninit (c.a0 + 200#64) 24)
    (hP240 : P240 ⊢ |==> ptsToUninit (c.a0 + 240#64) 2072)
    (hok : c.errOk .stateDecode pa sa) :
    (c.base pa sa ∗ ptsToUninit c.a0 200 ∗ P200 ∗ W0 c.a0 224 up.bufCt1 ∗
      W0 c.a0 232 up.bufRk ∗ P240 ∗ ptsToUninit c.a1 8 ∗
      (if up.capDk = 0 then emp else ptsToUninit up.bufDk up.capDk ∗ m.Block up.bufDk up.capDk) ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1)) ⊢
      SWP c 218 [.int .w64 c.sretPtr, .int .w64 up.bufDk, .int .w64 w2, .int .w64 w1,
        .int .w64 (BitVec.ofNat 64 up.capCt1), .int .w64 (BitVec.ofNat 64 up.capDk)] := by
  have h220 : (c.base pa sa ∗ ptsToUninit c.a0 200 ∗ P200 ∗ W0 c.a0 224 up.bufCt1 ∗
      W0 c.a0 232 up.bufRk ∗ P240 ∗ ptsToUninit c.a1 8 ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1)) ⊢
      SWP c 220 [.int .w64 c.sretPtr, .int .w64 w2, .int .w64 w1,
        .int .w64 (BitVec.ofNat 64 up.capCt1)] := by
    dsimp only [StatesV5Ctx.base, W0]
    ipm enter as [[pers hctx, [h8, [hsret, [hpbU, hheap]]]], ha0a, hP2, h224, h232, hP24, ha1, hctH]
    v5_auto_ops
    v5_opt_dealloc m, up.bufCt1, up.capCt1, pa, sa, hctH, hheap, up.ct63, up.ct_ne => (
      v5_bupd_with (ipm update ha0m consuming [hP2] by hP200)
      v5_bupd_with (ipm update ha0b consuming [hP24] by hP240)
      v5_reclaim [ha0a ha0m h224 h232 ha0b] => ha0
      ipm goal apply by (arm3_b222 c _ w1 w2 .stateDecode pa sa hok)
      ipm frame!
      try rw [show BitVec.ofNat 64 up.capCt1 = 0#64 by simp [*]]
      ipm goal apply by (spqrErrWitness_stateDecode w1 w2); ipm frame!)
  dsimp only [StatesV5Ctx.base, W0]
  ipm enter as [[pers hctx, [h8, [hsret, [hpbU, hheap]]]], ha0a, hP2, h224, h232, hP24, ha1, hdkH, hctH]
  v5_auto_ops
  v5_opt_dealloc m, up.bufDk, up.capDk, pa, sa, hdkH, hheap, up.dk63, up.dk_ne => (
    ipm goal apply by h220; dsimp only [StatesV5Ctx.base, W0]; ipm frame!)

private theorem arm3_b217 (uc : EkSentCt1Received (spqrAuthApi F)) (up : EkSentUcParts m uc)
    (w1 : BitVec 64) (pa sa : Nat) (P200 P240 : SepProp)
    (hP200 : P200 ⊢ |==> ptsToUninit (c.a0 + 200#64) 24)
    (hP240 : P240 ⊢ |==> ptsToUninit (c.a0 + 240#64) 2072)
    (hok : c.errOk .stateDecode pa sa) :
    (c.base pa sa ∗ ptsToUninit c.a0 200 ∗ P200 ∗ W0 c.a0 224 up.bufCt1 ∗
      W0 c.a0 232 up.bufRk ∗ P240 ∗ ptsToUninit c.a1 8 ∗
      ptsToUninit up.bufMk up.capMk ∗ m.Block up.bufMk up.capMk ∗
      (if up.capDk = 0 then emp else ptsToUninit up.bufDk up.capDk ∗ m.Block up.bufDk up.capDk) ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1)) ⊢
      SWP c 217 [.int .w64 up.bufMk, .int .w64 c.sretPtr, .int .w64 up.bufDk,
        .int .w64 (BitVec.ofNat 64 up.capMk), .int .w64 w1,
        .int .w64 (BitVec.ofNat 64 up.capCt1), .int .w64 (BitVec.ofNat 64 up.capDk)] := by
  dsimp only [StatesV5Ctx.base, W0]
  ipm enter as [[pers hctx, [h8, [hsret, [hpbU, hheap]]]], ha0a, hP2, h224, h232, hP24, ha1, hmkU, hmkB, hdkH, hctH]
  v5_auto_ops
  v5_call_dealloc m, up.bufMk, up.capMk, pa, sa, hmkU, hmkB, hheap, up.mk_ne
  v5_auto_steps; v5_jump_fast
  ipm goal apply by (arm3_b218 c uc up w1 (BitVec.ofNat 64 up.capMk) pa sa P200 P240 hP200 hP240 hok)
  dsimp only [StatesV5Ctx.base, W0]; ipm frame!

private theorem arm3_b214 (uc : EkSentCt1Received (spqrAuthApi F)) (up : EkSentUcParts m uc)
    (w1 : BitVec 64) (pa sa : Nat) (P240 : SepProp) (hP240 : P240 ⊢ |==> ptsToUninit (c.a0 + 240#64) 2072)
    (hok : c.errOk .stateDecode pa sa) :
    (c.base pa sa ∗ ptsToUninit c.a0 224 ∗ W0 c.a0 224 up.bufCt1 ∗ W0 c.a0 232 up.bufRk ∗
      P240 ∗ ptsToUninit c.a1 8 ∗ up.dropHeaps) ⊢
      SWP c 214 [.int .w64 up.bufMk, .int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 up.capRk),
        .int .w64 up.bufDk, .int .w64 (BitVec.ofNat 64 up.capMk), .int .w64 w1,
        .int .w64 (BitVec.ofNat 64 up.capCt1), .int .w64 (BitVec.ofNat 64 up.capDk)] := by
  have h216 : (c.base pa sa ∗ ptsToUninit c.a0 224 ∗ W0 c.a0 224 up.bufCt1 ∗ W0 c.a0 232 up.bufRk ∗
      P240 ∗ ptsToUninit c.a1 8 ∗
      (if up.capMk = 0 then emp else ptsToUninit up.bufMk up.capMk ∗ m.Block up.bufMk up.capMk) ∗
      (if up.capDk = 0 then emp else ptsToUninit up.bufDk up.capDk ∗ m.Block up.bufDk up.capDk) ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1)) ⊢
      SWP c 216 [.int .w64 up.bufMk, .int .w64 c.sretPtr, .int .w64 up.bufDk,
        .int .w64 (BitVec.ofNat 64 up.capMk), .int .w64 w1,
        .int .w64 (BitVec.ofNat 64 up.capCt1), .int .w64 (BitVec.ofNat 64 up.capDk)] := by
    dsimp only [StatesV5Ctx.base, W0]
    ipm enter as [[pers hctx, [h8, [hsret, [hpbU, hheap]]]], ha0a, h224, h232, hP24, ha1, hmkH, hdkH, hctH]
    v5_split_u ha0a, c.a0, [200, 24] => [ha0_0, ha0m]
    v5_auto_ops
    by_cases h0 : up.capMk = 0
    · ipm have pure _hTriv consuming [hmkH] by
        ((ite_emp_eq_zero h0).trans (Entails.of_eq (AtomSep.pure_true).symm))
      v5_br_true (ofNat64_beq_zero_true h0)
      ipm goal apply by (arm3_b218 c uc up w1 (BitVec.ofNat 64 up.capMk) pa sa _ P240 (AtomSep.bupd_intro _) hP240 hok)
      dsimp only [StatesV5Ctx.base, W0]; ipm frame!
    · ipm have [h1, h2] consuming [hmkH] by (ite_emp_ne_zero h0)
      v5_br_false (ofNat64_beq_zero_false up.mk63 h0)
      ipm goal apply by (arm3_b217 c uc up w1 pa sa _ P240 (AtomSep.bupd_intro _) hP240 hok)
      dsimp only [StatesV5Ctx.base, W0]; ipm frame!
  dsimp only [EkSentUcParts.dropHeaps, StatesV5Ctx.base, W0]
  ipm enter as [[pers hctx, [h8, [hsret, [hpbU, hheap]]]], ha0a, h224, h232, hP24, ha1, [hrkH, [hmkH, [hdkH, hctH]]]]
  v5_auto_ops
  v5_opt_dealloc m, up.bufRk, up.capRk, pa, sa, hrkH, hheap, up.rk63, up.rk_ne => (
    ipm goal apply by h216; dsimp only [StatesV5Ctx.base, W0]; ipm frame!)

private theorem arm3_b40 (uc : EkSentCt1Received (spqrAuthApi F)) (up : EkSentUcParts m uc)
    (w1 : BitVec 64) (pa sa : Nat) (P240 : SepProp) (hP240 : P240 ⊢ |==> ptsToUninit (c.a0 + 240#64) 2072)
    (hok : c.errOk .stateDecode pa sa) :
    (c.base pa sa ∗ ptsToUninit c.a0 200 ∗ W0 c.a0 200 up.bufMk ∗ U0 c.a0 208 16 ∗
      W0 c.a0 224 up.bufCt1 ∗ W0 c.a0 232 up.bufRk ∗ P240 ∗
      ptsToUninit c.a1 8 ∗ up.dropHeaps) ⊢
      SWP c 40 [.int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 up.capRk), .int .w64 up.bufDk,
        .int .w64 (BitVec.ofNat 64 up.capMk), .int .w64 w1,
        .int .w64 (BitVec.ofNat 64 up.capCt1), .int .w64 (BitVec.ofNat 64 up.capDk)] := by
  have hP200 : (W0 c.a0 200 up.bufMk ∗ U0 c.a0 208 16) ⊢ |==> ptsToUninit (c.a0 + 200#64) 24 := by
    dsimp only [W0, U0]
    ipm enter as [h200, h208]
    ipm update h200u consuming [h200] by (ptsTo_uninit_of_full (c.a0 + 200#64) (leBytes64 up.bufMk))
    rw [leBytes64_length]
    have hm : (ptsToUninit (c.a0 + 200#64) 8 ∗ ptsToUninit (c.a0 + 208#64) 16) ⊢ ptsToUninit (c.a0 + 200#64) 24 := by
      have h1 := (AtomSep.ptsToUninit_add (addr := c.a0 + 200#64) (m := 8) (n := 16) (by decide)).symm
      rw [show (c.a0 + 200#64) + 8#64 = c.a0 + 208#64 by bv_omega] at h1
      exact Entails.of_eq h1
    ipm have hall consuming [h200u, h208] by hm
    ipm goal apply by (AtomSep.bupd_intro _); ipm goal exact hall
  have h42 : (c.base pa sa ∗ ptsToUninit c.a0 200 ∗ W0 c.a0 200 up.bufMk ∗ U0 c.a0 208 16 ∗
      W0 c.a0 224 up.bufCt1 ∗ W0 c.a0 232 up.bufRk ∗ P240 ∗ ptsToUninit c.a1 8 ∗
      (if up.capMk = 0 then emp else ptsToUninit up.bufMk up.capMk ∗ m.Block up.bufMk up.capMk) ∗
      (if up.capDk = 0 then emp else ptsToUninit up.bufDk up.capDk ∗ m.Block up.bufDk up.capDk) ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1)) ⊢
      SWP c 42 [.int .w64 c.sretPtr, .int .w64 up.bufDk,
        .int .w64 (BitVec.ofNat 64 up.capMk), .int .w64 w1,
        .int .w64 (BitVec.ofNat 64 up.capCt1), .int .w64 (BitVec.ofNat 64 up.capDk)] := by
    dsimp only [StatesV5Ctx.base, W0, U0]
    ipm enter as [[pers hctx, [h8, [hsret, [hpbU, hheap]]]], ha0a, h200, ha0m, h224, h232, hP24, ha1, hmkH, hdkH, hctH]
    v5_auto_ops
    by_cases h0 : up.capMk = 0
    · ipm have pure _hTriv consuming [hmkH] by
        ((ite_emp_eq_zero h0).trans (Entails.of_eq (AtomSep.pure_true).symm))
      v5_br_true (ofNat64_beq_zero_true h0)
      ipm goal apply by (arm3_b218 c uc up w1 (BitVec.ofNat 64 up.capMk) pa sa
        (W0 c.a0 200 up.bufMk ∗ U0 c.a0 208 16) P240 hP200 hP240 hok)
      dsimp only [StatesV5Ctx.base, W0, U0]; ipm frame!
    · ipm have [h1, h2] consuming [hmkH] by (ite_emp_ne_zero h0)
      v5_br_false (ofNat64_beq_zero_false up.mk63 h0)
      v5_step_jmp
      ipm goal apply by (arm3_b217 c uc up w1 pa sa
        (W0 c.a0 200 up.bufMk ∗ U0 c.a0 208 16) P240 hP200 hP240 hok)
      dsimp only [StatesV5Ctx.base, W0, U0]; ipm frame!
  dsimp only [EkSentUcParts.dropHeaps, StatesV5Ctx.base, W0, U0]
  ipm enter as [[pers hctx, [h8, [hsret, [hpbU, hheap]]]], ha0a, h200, ha0m, h224, h232, hP24, ha1, [hrkH, [hmkH, [hdkH, hctH]]]]
  v5_auto_ops
  v5_opt_dealloc m, up.bufRk, up.capRk, pa, sa, hrkH, hheap, up.rk63, up.rk_ne => (
    ipm goal apply by h42; dsimp only [StatesV5Ctx.base, W0, U0]; ipm frame!)

private theorem arm3_b39 (v : V1State.Chunked.Ct1Received)
    (u : V1State.Unchunked.EkSentCt1Received)
    (uc : EkSentCt1Received (spqrAuthApi F)) (up : EkSentUcParts m uc)
    (epb : PolynomialEncoder) (cap0 pa1 sa1 : Nat) (pbBs ekTail48 : List (BitVec 8))
    (hpbBs : pbBs.length = 160) (hek48 : ekTail48.length = 48) (hc0 : cap0 < 2 ^ 63)
    (hpb : c.pb.innerState = some (.ct1Received v)) (huc_eq : v.uc = some u)
    (hucRes : EkSentCt1Received.from_pb (spqrAuthApi F) u = .ok uc)
    (hsek : v.sendingEk = some epb)
    (hrsEk : ∀ o n, o + n ≤ 48 → readSlice pbBs (0x70 + o) n = readSlice ekTail48 o n)
    (hpa1_enc : c.deps.encPhysNeed (pbToProtoPolyEncoder epb) ≤ pa1)
    (hsa1_enc : c.deps.encSlotsNeed (pbToProtoPolyEncoder epb) ≤ sa1)
    (hpa1_fin : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤
      pa1 - c.deps.encPhysNeed (pbToProtoPolyEncoder epb))
    (hsa1_fin : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤
      sa1 - c.deps.encSlotsNeed (pbToProtoPolyEncoder epb)) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 8 ∗ P0 c.pbPtr 8 pbBs ∗ U0 c.pbPtr 0xa8 56 ∗
      ptsToUninit c.a0 224 ∗ W0 c.a0 224 up.bufCt1 ∗ W0 c.a0 232 up.bufRk ∗
      U0 c.a0 240 1264 ∗ W0 c.a0 1504 (BitVec.ofNat 64 cap0) ∗ P0 c.a0 1512 ekTail48 ∗
      U0 c.a0 1560 376 ∗ W0 c.a0 1936 (BitVec.ofNat 64 uc.auth.macKey.length) ∗
      U0 c.a0 1944 16 ∗ W0 c.a0 1960 (BitVec.ofNat 64 uc.dk.length) ∗
      U0 c.a0 1968 16 ∗ W0 c.a0 1984 (BitVec.ofNat 64 uc.ct1.length) ∗
      W0 c.a0 1992 uc.epoch ∗ U0 c.a0 2000 312 ∗ ptsToUninit c.a1 8 ∗
      up.liveHeaps ∗ ProtoPolyEncHeap m.Block (pbToProtoPolyEncoder epb) cap0 (ekTail48.take 44) ∗
      m.Heap pa1 sa1) ⊢
      SWP c 39 [.int .w64 (BitVec.ofNat 64 cap0), .int .w64 up.bufMk, .int .w64 c.sretPtr,
        .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 (c.allocaBase 0 + 864#64),
        .int .w64 (c.allocaBase 0 + 592#64), .int .w64 c.pbPtr,
        .int .w64 (BitVec.ofNat 64 up.capRk), .int .w64 up.bufDk,
        .int .w64 (BitVec.ofNat 64 up.capMk), .int .w64 (BitVec.ofNat 64 uc.auth.rootKey.length),
        .int .w64 (BitVec.ofNat 64 up.capCt1), .int .w64 (BitVec.ofNat 64 up.capDk)] := by
  dsimp only [W0, P0, U0]
  ipm enter as [pers hctx, h8, hsret, hpb0, hpbBsP, hpbTail, ha0_224, hu224, hu232, ha0_240, h1504, h1512,
    ha0_1560, hlM, hu1944, hlD, hu1968, hlC, hep, ha0_2000, ha1, hucH, hcoreH, hheap]
  v5_split_u ha0_224, c.a0, [112, 8, 32, 8, 24, 8, 8, 8, 16] =>
    [ha0_0, [hu112, [ha0_120, [hu152, [ha0_160, [hu184, [ha0_192, [hu200, ha0_208]]]]]]]]
  v5_split_uo ha0_240, c.a0, 240, [8, 8, 24, 16, 8, 1200] =>
    [hg240, [hu248, [hu256, [hu280, [hu296, ha0_304]]]]]
  v5_enter
  ipm update exists u24e, [pure hu24e, h256] from hyp hu256
  v5_auto_steps
  rw [hrsEk 1 16 (by decide), hrsEk 16 8 (by decide),
    hrsEk 24 16 (by decide), hrsEk 40 8 (by decide)]
  have hpk := v2_pack_protoPolyEnc_copy m (c.a0 + 248#64) epb cap0 u24e ekTail48
    (add_ofNat_bound c.hab (by decide)) hc0 hu24e hek48
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hpk
  ipm have hproto248 consuming [hu248, h256, hu280, hu296, hcoreH] by hpk
  v5_split_uo ha0_1560, c.a0, 1560, [336, 40] => [ha0_1560, hu1896_40]
  v5_split_uo ha0_2000, c.a0, 2000, [296, 16] => [hu2000_296, hg2296]
  obtain ⟨encRes, hencPb⟩ := polyEncoderFromPb_isOk (pbToProtoPolyEncoder epb)
  ipm goal apply by (wpOps_call_ipm (sym := 8) (cc := 6)
    (spec := polyEncFromPbV5Spec m (c.a0 + 1896#64) (c.a0 + 248#64) (pbToProtoPolyEncoder epb)
      encRes pa1 sa1 (c.deps.encPhysNeed (pbToProtoPolyEncoder epb)) (c.deps.encSlotsNeed (pbToProtoPolyEncoder epb)))
    ⟨c.a0 + 1896#64, c.a0 + 248#64, pbToProtoPolyEncoder epb, encRes, pa1, sa1, rfl⟩)
  ipm goal split left [hu1896_40, hlM, hu1944, hlD, hu1968, hlC, hep, hu2000_296, hproto248, hheap]
  · dsimp only [polyEncFromPbV5Spec, v5A64, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
    v5_reclaim [hu1896_40 hlM hu1944 hlD hu1968 hlC hep hu2000_296] => hu1896_400
    ipm goal apply by (AtomSep.bupd_intro _)
    ipm goal split left []
    · ipm goal pure
      exact ⟨by dsimp only [StatesV5Ctx.a0]; bv_omega, by dsimp only [StatesV5Ctx.a0]; bv_omega,
        hencPb, add_ofNat_bound c.hab (by decide), add_ofNat_bound c.hab (by decide), hpa1_enc, hsa1_enc⟩
    · ipm frame!
  ipm intro pure _rets, _hPost
  dsimp only [polyEncFromPbV5Spec]
  ipm have [pure _hrets, ⟨pure pa2, pure sa2, pure hpa2P, [hencOut, [hu248u, hheap]]⟩] from hyp _hPost
  subst _hrets; rcases hpa2P with ⟨hpa2, hsa2⟩
  dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
  v5_reclaim [hpb0 hpbBsP hpbTail] => hpbU
  v5_reclaim [hg240 hu248u ha0_304 h1504 h1512 ha0_1560] => ha0_240'
  rcases encRes with polyErr | enc
  · dsimp only [PolyEncoderFromPbOutOwn, ptsToU64, ptsToU8]
    ipm have [pure _he1, [htag2, [hpe, hrest]]] from hyp hencOut
    v5_reclaim [ha0_0 hu112 ha0_120 hu152 ha0_160 hu184 ha0_192] => ha0_200
    ipm update hdropH consuming [hucH] by up.reclaimHeaps
    v5_auto_steps
    v5_br_f
    ipm have h240Raw := combine [ha0_240', htag2, hpe, hrest, hg2296]
    have hP240 : (ptsToUninit (c.a0 + 240#64) 1656 ∗
        ptsTo (c.a0 + 1896#64) .full (leBytes64 2#64) ∗
        ptsTo (c.a0 + 1896#64 + 8#64) .full [StatesDefs.polyErrTagByte polyErr] ∗
        ptsToUninit (c.a0 + 1896#64 + 9#64) (400 - 9) ∗
        ptsToUninit (c.a0 + 2296#64) 16) ⊢ |==> ptsToUninit (c.a0 + 240#64) 2072 := by
      ipm enter as [p0, p1, p2, p3, p4]
      v5_reclaim [p0 p1 p2 p3 p4] => pall
      v5_reclaim_bupd_done
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.from_pb,
        huc_eq, hucRes, encoderFromPbStateDecode, hsek, spqrPolyApi, hencPb,
        CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic, Except.mapError,
        Bind.bind, Except.bind, Functor.map, Except.map]
    ipm goal apply by (arm3_b40 c uc up (BitVec.ofNat 64 uc.auth.rootKey.length) pa2 sa2 _ hP240 ⟨herr, by omega, by omega⟩)
    dsimp only [StatesV5Ctx.base, W0, U0]; ipm frame!
  · dsimp only [PolyEncoderFromPbOutOwn]
    ipm have ⟨pure core388, pure pad4, pure hcpP, [htagP, [hcoreP, [hpad4p, hencH]]]⟩
      consuming [hencOut] by (unpack_polyEncoderTag64 m.Block (c.a0 + 1896#64) enc)
    rcases hcpP with ⟨_, hcore, hpad4⟩
    have hm392 : (ptsTo (c.a0 + 1896#64 + 8#64) .full core388 ∗
        ptsTo (c.a0 + 1896#64 + 0x18c#64) .full pad4) ⊢
        ptsTo (c.a0 + 1904#64) .full (core388 ++ pad4) := by
      rw [ptsTo_append (by simp [hcore, hpad4]), hcore]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; exact Entails.rfl
    ipm have hsrc392 consuming [hcoreP, hpad4p] by hm392
    dsimp only [ptsToU64]
    v5_auto_steps
    have hne2 : (polyEncTag64 enc != 2#64) = true := by
      rw [bne_iff_ne]; intro h; have := polyEncTag64_ne_two enc; simp [h] at this
    v5_br_true hne2
    have hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
        .ok (.ct1Received { uc := uc, sending_ek := enc }) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.from_pb,
        huc_eq, hucRes, encoderFromPbStateDecode, hsek, spqrPolyApi, hencPb, Except.mapError,
        CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic, Bind.bind, Except.bind,
        Functor.map, Except.map]
    dsimp only [sretInitOwn]; rw [hres]
    generalize hsrc_def : (core388 ++ pad4) = src392
    have h392 : src392.length = 392 := by rw [← hsrc_def]; simp [hcore, hpad4]
    v5_split_uo ha0_160, c.a0, 160, [8, 12, 4] => [hu160, [hg168, hu180]]
    v5_split_uo ha0_208, c.a0, 208, [8, 8] => [hu208, hg216]
    ipm have [hg240, [hu248, [hg576, [hu584, [hu616, [hu632, [hu648, [hu664, [hu680, [hu696,
      [hu712, [hu728, [hu744, [hu760, [hu776, [hu792, [hu808, [hu824, [hu840, [hg848, [hu856, [hu880,
      [hu888, hg904]]]]]]]]]]]]]]]]]]]]]]] consuming [ha0_240'] by (Entails.of_eq (split_a0_240_stage c.a0))
    v5_enter
    ipm update exists u360lo, [pure hlo, h856] from hyp hu856
    ipm update exists u360hi, [pure hhi, h888] from hyp hu888
    v5_auto_steps; v5_jump_fast
    v5_step_jmp
    simp only [show c.allocaBase 0 + 864#64 = c.a0 + 856#64 by dsimp only [StatesV5Ctx.a0]; bv_omega,
      show c.allocaBase 0 + 592#64 = c.a0 + 584#64 by dsimp only [StatesV5Ctx.a0]; bv_omega]
    ipm update exists u250, [pure hu250, h584] from hyp hu584
    ipm update exists u360m, [pure hu360m, h880] from hyp hu880
    simp only [list_headD_eq_getD0]
    ipm have hStg := combine [hu664, hu680, hu744, hu760, hu776, hu792, hu808, hu824, h856,
      h584, hu616, hu632, hu648, hu696, hu712, hu728, hu840, h880, h888, htagP, hsrc392, hg2296]
    ipm update ⟨pure s250, pure s360, pure s770, [pure hsP, [hs250p, [hs360p, [hs770p, hg1936]]]]⟩
      consuming [hStg] by
        (Entails.trans (by simp only [sepConj_assoc]; exact Entails.rfl)
          (v2_enc392_stage_finish_L c.a0 (polyEncTag64 enc) u250 u360lo u360m u360hi src392
            hu250 hlo hu360m hhi h392))
    rcases hsP with ⟨hs250l, hs250d, hs360l, hs360t, hs360r, hs770l⟩
    v5_reclaim [ha0_0 hu112 ha0_120 hu152] => ha0_160m
    v5_split_u ha0_160m, c.a0, [140, 4, 16] => [hg0p, [hu140, hg144]]
    v5_reclaim [ha0_192 hu200] => hg192
    v5_reclaim [hg216 hu224] => hg216'
    ipm update exists b94, [pure hb94, hb94p] from hyp hu140
    ipm update exists ba8, [pure hba8, hba8p] from hyp hu160
    ipm have hwa8p consuming [hba8p] by (ptsTo_bytes8_eq_u64 (c.a0 + 160#64) ba8 hba8)
    ipm update exists s100, [pure hs100, hs100p] from hyp hu248
    ipm goal apply by (wp_ok_429 c
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      b94 (word64OfBytesLE ba8 0)
      (leBytes32 (BitVec.zeroExtend 32 ((readSlice src392 0x80 1).getD 0 0#8)))
      (BitVec.ofNat 64 uc.auth.macKey.length) (BitVec.ofNat 64 uc.ct1.length) up.bufRk
      s100 s250 s360 s770 (BitVec.ofNat 64 up.capMk)
      (PolyEncCoreHeap m.Block enc core388 ∗ up.liveHeaps) pa2 sa2
      hb94 (by simp [leBytes32]) hs100 hs250l hs360l hs770l (by omega) (by omega) ?_)
    · dsimp only [V2OkStageOwn, V2OkStageGaps]; ipm frame!
    · rw [hres, ← sepConj_assoc]
      refine Entails.trans (AtomSep.sepConj_mono_left _
        (v2_sret_pack_enc008 m.Block c.sretPtr _ _ _ _ _ _ _ _ _ _ _ _ enc core388 pad4
          c.hsret hs250l hs360l hcore hpad4 (polyEncTag64_trunc32 enc) ?_)) ?_
      · rw [hsrc_def]
        refine enc392_sretBytes_eq _ _ s250 s360 src392 h392 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          rfl
          (by dsimp only [mkOk429Regs]; exact v2_x28_eq_v1_x28 _ _ _)
          rfl rfl hs360r rfl
          (leBytes32_zext8_slice1 src392 0x80 (by omega)) hs360t hs250d rfl
      · have hrk := pack_byteVec_hdr m (c.sretPtr + 0x198#64) uc.auth.rootKey up.capRk up.bufRk
          (add_ofNat_bound c.hsret (by decide)) up.rk_le up.rk63 up.rk_ne up.rk_bnd
        have hmk := pack_byteVec_hdr m (c.sretPtr + 0x1b0#64) uc.auth.macKey up.capMk up.bufMk
          (add_ofNat_bound c.hsret (by decide)) up.mk_le up.mk63 up.mk_ne up.mk_bnd
        have hdk := pack_byteVec_hdr m (c.sretPtr + 0x1c8#64) uc.dk up.capDk up.bufDk
          (add_ofNat_bound c.hsret (by decide)) up.dk_le up.dk63 up.dk_ne up.dk_bnd
        have hct1 := pack_byteVec_hdr m (c.sretPtr + 0x1e0#64) uc.ct1 up.capCt1 up.bufCt1
          (add_ofNat_bound c.hsret (by decide)) up.ct_le up.ct63 up.ct_ne up.ct_bnd
        let htail {v4} := pack_tail_200 c.sretPtr v4 (word64OfBytesLE ba8 0) b94 s100 s250 s770 hs100 (by omega) hs770l
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrk hmk hdk hct1
        dsimp only [EkSentUcParts.liveHeaps, StatesResultOwn, StatesOwn,
          ChunkedCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn, AuthenticatorOwn, mkOk429Regs]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        ipm enter as [[hw0, [hEncO, [hw198, [hw1a0, [hw1a8, [hw1b0, [hw1b8, [hw1c0, [hw1c8, [hw1d0, [hw1d8, [hw1e0, [hw1e8,
          [hw1f0, [hw1f8, [hw200, [hw210, [hw218, [hw230, hw378]]]]]]]]]]]]]]]]]]], [hrkB, [hmkB, [hdkB, hctB]]]]
        ipm have ⟨pure tail, pure htl, htlP⟩ consuming [hw200, hw210, hw218, hw230, hw378] by htail
        ipm have hrkO consuming [hw198, hw1a0, hw1a8, hrkB] by hrk
        ipm have hmkO consuming [hw1b0, hw1b8, hw1c0, hmkB] by hmk
        ipm have hdkO consuming [hw1c8, hw1d0, hw1d8, hdkB] by hdk
        ipm have hctO consuming [hw1e0, hw1e8, hw1f0, hctB] by hct1
        ipm goal exists tail; ipm goal split left []; · ipm goal pure; exact ⟨c.hsret, htl⟩
        ipm goal split left [hw0]; · ipm goal exact hw0
        ipm goal split right [htlP]; swap; · ipm goal exact htlP
        ipm goal split left []; · ipm goal pure; exact add_ofNat_bound c.hsret (by decide)
        ipm goal split left [hEncO]; · ipm goal exact hEncO
        ipm goal split left []; · ipm goal pure; exact add_ofNat_bound c.hsret (by decide)
        ipm goal split left [hrkO, hmkO]
        · ipm goal split left []; · ipm goal pure; exact add_ofNat_bound c.hsret (by decide)
          ipm frame!
        ipm frame!

private theorem pack_u104_copy_v2 (a0 : BitVec 64) (uW0 : BitVec 64)
    (u24 uTail96 pbTail : List (BitVec 8))
    (hu24 : u24.length = 24) (hu96 : uTail96.length = 96) (hpbT : pbTail.length = 56) :
    let pbBs := (leBytes64 uW0 ++ uTail96) ++ pbTail
    (ptsTo (a0 + 904#64) .full (leBytes64 uW0) ∗
      ptsTo (a0 + 912#64) .full (writeSlice (writeSlice (writeSlice u24 0
          [(readSlice (readSlice pbBs 0 16) 8 1).headD 0#8])
        1 (leBytes128 (word128OfBytesLE (readSlice pbBs 9 16) 0)))
        16 (leBytes64 (word64OfBytesLE (readSlice pbBs 24 8) 0))) ∗
      ptsTo (a0 + 936#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x20 16) 0)) ∗
      ptsTo (a0 + 952#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x30 16) 0)) ∗
      ptsTo (a0 + 968#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x40 16) 0)) ∗
      ptsTo (a0 + 984#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x50 16) 0)) ∗
      ptsTo (a0 + 1000#64) .full (leBytes64 (word64OfBytesLE (readSlice pbBs 0x60 8) 0))) ⊢
      ptsTo (a0 + 904#64) .full (leBytes64 uW0 ++ uTail96) := by
  intro pbBs
  have hpbBs : pbBs.length = 160 := by simp [pbBs, hu96, hpbT]
  have hb8 : (readSlice (readSlice pbBs 0 16) 8 1).headD 0#8 = uTail96.getD 0 0#8 := by
    rw [list_headD_eq_getD0]
    have h1 : readSlice (readSlice pbBs 0 16) 8 1 = readSlice uTail96 0 1 := by
      unfold readSlice; dsimp only [pbBs]
      rw [List.drop_zero, List.drop_take, List.take_take, Nat.min_eq_left (by decide),
        List.append_assoc, List.drop_append, leBytes64_length,
        List.drop_eq_nil_of_le (by rw [leBytes64_length]), List.nil_append,
        Nat.sub_self, List.drop_zero, List.take_append_of_le_length (by omega), List.drop_zero]
    rw [h1]; rcases uTail96 with _ | ⟨x, xs⟩ <;> simp [readSlice] at hu96 ⊢
  have hrs (o n : Nat) (ho : 8 + o + n ≤ 104) : readSlice pbBs (8 + o) n = readSlice uTail96 o n := by
    unfold readSlice; dsimp only [pbBs]
    rw [List.append_assoc, List.drop_append, leBytes64_length,
      List.drop_eq_nil_of_le (by rw [leBytes64_length]; omega), List.nil_append,
      show 8 + o - 8 = o by omega, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp; omega)]
  rw [hb8, leBytes128_word128_readSlice16 pbBs 9 (by omega), leBytes64_word64_readSlice8 pbBs 24 (by omega),
    leBytes128_word128_readSlice16 pbBs 0x20 (by omega), leBytes128_word128_readSlice16 pbBs 0x30 (by omega),
    leBytes128_word128_readSlice16 pbBs 0x40 (by omega), leBytes128_word128_readSlice16 pbBs 0x50 (by omega),
    leBytes64_word64_readSlice8 pbBs 0x60 (by omega), hrs 1 16 (by decide), hrs 16 8 (by decide),
    hrs 24 16 (by decide), hrs 40 16 (by decide), hrs 56 16 (by decide), hrs 72 16 (by decide),
    hrs 88 8 (by decide), ws_copy24_overlap u24 uTail96 hu24 (by omega)]
  have mstep (o1 o2 a1 n1 n2 : Nat) (ho : o1 + n1 = o2 := by decide) (hb : a1 + n1 + n2 ≤ 96 := by decide) :
      (ptsTo (a0 + BitVec.ofNat 64 o1) .full (readSlice uTail96 a1 n1) ∗
        ptsTo (a0 + BitVec.ofNat 64 o2) .full (readSlice uTail96 (a1 + n1) n2)) =
        ptsTo (a0 + BitVec.ofNat 64 o1) .full (readSlice uTail96 a1 (n1 + n2)) := by
    rw [merge_pts_off _ _ (readSlice_length (by omega)) (readSlice_length (by omega)) ho (by omega),
      readSlice_adj_append uTail96 a1 n1 n2 (by omega)]
  rw [mstep 984 1000 72 16 8, mstep 968 984 56 16 24, mstep 952 968 40 16 40,
    mstep 936 952 24 16 56, mstep 912 936 0 24 72,
    show readSlice uTail96 0 96 = uTail96 by unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hu96)],
    merge_pts_off (base := a0) (o1 := 904) (o2 := 912) (n1 := 8) (n2 := 96) _ _ (leBytes64_length _) hu96]
  exact Entails.rfl

private theorem arm3_b37 (v : V1State.Chunked.Ct1Received)
    (u : V1State.Unchunked.EkSentCt1Received) (capDk : Nat)
    (uTail96 ekTail48 : List (BitVec 8)) (ekW0 : BitVec 64) (Huc : SepProp)
    (hu96 : uTail96.length = 96) (hek48 : ekTail48.length = 48)
    (hpb : c.pb.innerState = some (.ct1Received v)) (huc_eq : v.uc = some u)
    (hrepack : ∀ dst : BitVec 64, dst.toNat + 0x68 ≤ 2 ^ 64 →
      (ptsTo dst .full (leBytes64 (BitVec.ofNat 64 capDk) ++ uTail96) ∗ Huc) ⊢
        UnchunkedEkSentCt1ReceivedPBOwn m.Block dst .full u) :
    let uBs := leBytes64 (BitVec.ofNat 64 capDk) ++ uTail96
    let pbBs := uBs ++ (leBytes64 ekW0 ++ ekTail48)
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 8 ∗ P0 c.pbPtr 8 pbBs ∗ U0 c.pbPtr 0xa8 56 ∗
      ptsToUninit c.a0 1400 ∗ P0 c.a0 1400 (readSlice pbBs 0 16) ∗
      P0 c.a0 1416 (leBytes128 (word128OfBytesLE (readSlice pbBs 0x10 16) 0)) ∗
      P0 c.a0 1432 (leBytes128 (word128OfBytesLE (readSlice pbBs 0x20 16) 0)) ∗
      P0 c.a0 1448 (leBytes128 (word128OfBytesLE (readSlice pbBs 0x30 16) 0)) ∗
      P0 c.a0 1464 (leBytes128 (word128OfBytesLE (readSlice pbBs 0x40 16) 0)) ∗
      P0 c.a0 1480 (leBytes128 (word128OfBytesLE (readSlice pbBs 0x50 16) 0)) ∗
      P0 c.a0 1496 (leBytes128 (word128OfBytesLE (readSlice pbBs 0x60 16) 0)) ∗
      P0 c.a0 1512 (leBytes128 (word128OfBytesLE (readSlice pbBs 0x70 16) 0)) ∗
      P0 c.a0 1528 (leBytes128 (word128OfBytesLE (readSlice pbBs 0x80 16) 0)) ∗
      P0 c.a0 1544 (leBytes128 (word128OfBytesLE (readSlice pbBs 0x90 16) 0)) ∗
      U0 c.a0 1560 752 ∗ ptsToUninit c.a1 8 ∗
      Huc ∗ OptEncHeap m.Block v.sendingEk ekW0 ekTail48 ∗ m.Heap c.physAvail c.slotsAvail) ⊢
      SWP c 37 [.int .w64 (BitVec.ofNat 64 capDk), .int .w64 c.sretPtr,
        .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 (c.allocaBase 0 + 864#64),
        .int .w64 (c.allocaBase 0 + 592#64), .int .w64 c.pbPtr] := by
  intro uBs pbBs
  have huBs : uBs.length = 104 := by simp [uBs, hu96]
  have hpbBs : pbBs.length = 160 := by simp [pbBs, huBs, hek48]
  dsimp only [W0, P0, U0]
  ipm enter as [pers hctx, h8, hsret, hpb0, hpbBsP, hpbTail, ha0_0, hu1400, hu1416, hu1432, hu1448, hu1464, hu1480,
    hu1496, hu1512, hu1528, hu1544, ha0_1560, ha1, hHuc, hekH, hheap]
  v5_split_u ha0_0, c.a0, [904, 8, 24, 16, 16, 16, 16, 8, 392] =>
    [ha0_904, [hu904, [hu912, [hu936, [hu952, [hu968, [hu984, [hu1000, ha0_1008]]]]]]]]
  v5_split_uo ha0_1560, c.a0, 1560, [336, 104, 312] => [ha0_1560, [hu1896, ha0_2000]]
  v5_enter
  ipm update exists u24, [pure hu24, h912] from hyp hu912
  v5_auto_steps
  ipm have hu904All consuming [hu904, h912, hu936, hu952, hu968, hu984, hu1000] by
    (pack_u104_copy_v2 c.a0 (BitVec.ofNat 64 capDk) u24 uTail96
      (leBytes64 ekW0 ++ ekTail48) hu24 hu96 (by simp [hek48]))
  ipm have huc904 consuming [hu904All, hHuc] by
    (hrepack (c.a0 + 904#64) (add_ofNat_bound c.hab (by decide)))
  have heqP : ekSentCt1RecvFromPbPhysNeed c.deps u = optCallAuthPhys c.deps u.auth := by
    unfold ekSentCt1RecvFromPbPhysNeed optCallAuthPhys; cases u.auth <;> rfl
  have heqS : ekSentCt1RecvFromPbSlotsNeed c.deps u = optCallAuthSlots c.deps u.auth := by
    unfold ekSentCt1RecvFromPbSlotsNeed optCallAuthSlots; cases u.auth <;> rfl
  have hneedP : ekSentCt1RecvFromPbPhysNeed c.deps u + optEncPhys c.deps v.sendingEk ≤ c.physAvail := by
    rw [heqP]; have := c.hphys; simpa [statesFromPbPhysNeed, hpb, huc_eq] using this
  have hneedS : ekSentCt1RecvFromPbSlotsNeed c.deps u + optEncSlots c.deps v.sendingEk ≤ c.slotsAvail := by
    rw [heqS]; have := c.hslots; simpa [statesFromPbSlotsNeed, hpb, huc_eq] using this
  have hmaxU : OptAuthMaxOk u.auth := by
    have := c.hmax; simpa [V1StateAuthMaxOk, hpb, huc_eq] using this
  ipm goal apply by (wpOps_call_ipm (sym := 7) (cc := 6)
    (spec := ekSentCt1RecvFromPbV5Spec (F := F) m (c.a0 + 1896#64) (c.a0 + 904#64) u
      c.physAvail c.slotsAvail (ekSentCt1RecvFromPbPhysNeed c.deps u) (ekSentCt1RecvFromPbSlotsNeed c.deps u))
    ⟨c.a0 + 1896#64, c.a0 + 904#64, u, c.physAvail, c.slotsAvail, Or.inl hmaxU, rfl⟩)
  ipm goal split left [hu1896, huc904, hheap]
  · dsimp only [ekSentCt1RecvFromPbV5Spec, v5A64, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
    ipm goal split left []
    · ipm goal pure
      exact ⟨by dsimp only [StatesV5Ctx.a0]; bv_omega, by dsimp only [StatesV5Ctx.a0]; bv_omega,
        add_ofNat_bound c.hab (by decide), add_ofNat_bound c.hab (by decide), by omega, by omega⟩
    · ipm frame!
  ipm intro pure _rets, _hPost
  dsimp only [ekSentCt1RecvFromPbV5Spec]
  ipm have [pure _hrets, ⟨pure pa1, pure sa1, pure hpa1P, [hucOut, [hu904u, hheap]]⟩] from hyp _hPost
  subst _hrets; rcases hpa1P with ⟨hpa1, hsa1⟩
  dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
  ipm update [hu1400u, [h1504, h1512]]
    consuming [hu1400, hu1416, hu1432, hu1448, hu1464, hu1480, hu1496, hu1512, hu1528, hu1544] by
    (split_1400_copy_v2 c.a0 uBs ekW0 ekTail48 huBs hek48)
  v5_reclaim [ha0_904 hu904u ha0_1008 hu1400u] => ha0_1504
  rcases hucRes : EkSentCt1Received.from_pb (spqrAuthApi F) u with (err | p) | uc
  · dsimp only [EkSentCt1ReceivedResultOwn]
    ipm have ⟨pure t72, pure ht72P, [htagErr, [herrOwn, ht72p]]⟩ from hyp hucOut
    have ht72 : t72.length = 72 := ht72P.2
    ipm have ⟨pure w0, pure w1, pure w2, [hw0p, [hw1p, [hw2p, hwit]]]⟩
      consuming [herrOwn] by (unpack_spqrErr_3u64_v2 ((c.a0 + 1896#64) + 8#64) err)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; dsimp only [ptsToU64]
    v5_auto_steps; v5_br_t
    v5_reclaim [ha0_1560 htagErr hw0p hw1p hw2p ht72p ha0_2000] => ha0_1560'
    v5_reclaim [hpb0 hpbBsP hpbTail] => hpbU
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err err) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.from_pb,
        huc_eq, hucRes, Bind.bind, Except.bind, Functor.map, Except.map]
    have hpa_fin : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa1 := by
      rw [heqP] at hpa1; simp only [statesFromPbPhysNeed, hpb, huc_eq]; omega
    have hsa_fin : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa1 := by
      rw [heqS] at hsa1; simp only [statesFromPbSlotsNeed, hpb, huc_eq]; omega
    ipm goal apply by (arm3_b156 c v ekW0 w0 w1 w2 ekTail48 err pa1 sa1 hek48 ⟨herr, hpa_fin, hsa_fin⟩)
    dsimp only [StatesV5Ctx.base, W0, P0, U0]; ipm frame!
  · dsimp only [EkSentCt1ReceivedResultOwn]; ipm have pure hF from hyp hucOut; exact hF.elim
  · dsimp only [EkSentCt1ReceivedResultOwn]
    ipm have ⟨pure up, [hcR, [hbR, [hlR, [hcM, [hbM, [hlM, [hcD, [hbD, [hlD, [hcC, [hbC, [hlC, [hep, hucH]]]]]]]]]]]]]⟩
      consuming [hucOut] by (unpack_ekSentUcOwn_v2 m (c.a0 + 1896#64) uc)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    v5_auto_steps
    v5_br_false (add_ofNat_bv64_ne_zero up.rk63 1#64 (Or.inl rfl))
    have hrsEk (o n : Nat) (ho : o + n ≤ 48) : readSlice pbBs (0x70 + o) n = readSlice ekTail48 o n := by
      unfold readSlice; dsimp only [pbBs]
      rw [List.drop_append, huBs, List.drop_eq_nil_of_le (by omega), List.nil_append,
        show 0x70 + o - 104 = 8 + o by omega, List.drop_append, List.drop_eq_nil_of_le (by simp),
        List.nil_append, leBytes64_length, show 8 + o - 8 = o by omega]
    v5_split_u ha0_1504, c.a0, [224, 8, 8, 1264] => [ha0_224, [hu224, [hu232, ha0_240]]]
    rcases hsek : v.sendingEk with _ | epb
    · dsimp only [OptEncHeap]; ipm have pure hw0 from hyp hekH; subst hw0
      v5_reclaim [hpb0 hpbBsP hpbTail] => hpbU
      ipm update hdropH consuming [hucH] by up.reclaimHeaps
      v5_auto_ops
      v5_br_t
      ipm have h240Raw := combine [ha0_240, h1504, h1512, ha0_1560, hcR, hbR, hlR, hcM, hbM, hlM,
        hcD, hbD, hlD, hcC, hbC, hlC, hep, ha0_2000]
      have hP240 : (ptsToUninit (c.a0 + 240#64) 1264 ∗
          ptsTo (c.a0 + 1504#64) .full (leBytes64 vecNoneNicheWord) ∗
          ptsTo (c.a0 + 1512#64) .full ekTail48 ∗
          ptsToUninit (c.a0 + 1560#64) 336 ∗
          ptsTo (c.a0 + 1896#64) .full (leBytes64 (BitVec.ofNat 64 up.capRk)) ∗
          ptsTo (c.a0 + 1904#64) .full (leBytes64 up.bufRk) ∗
          ptsTo (c.a0 + 1912#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length)) ∗
          ptsTo (c.a0 + 1920#64) .full (leBytes64 (BitVec.ofNat 64 up.capMk)) ∗
          ptsTo (c.a0 + 1928#64) .full (leBytes64 up.bufMk) ∗
          ptsTo (c.a0 + 1936#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.macKey.length)) ∗
          ptsTo (c.a0 + 1944#64) .full (leBytes64 (BitVec.ofNat 64 up.capDk)) ∗
          ptsTo (c.a0 + 1952#64) .full (leBytes64 up.bufDk) ∗
          ptsTo (c.a0 + 1960#64) .full (leBytes64 (BitVec.ofNat 64 uc.dk.length)) ∗
          ptsTo (c.a0 + 1968#64) .full (leBytes64 (BitVec.ofNat 64 up.capCt1)) ∗
          ptsTo (c.a0 + 1976#64) .full (leBytes64 up.bufCt1) ∗
          ptsTo (c.a0 + 1984#64) .full (leBytes64 (BitVec.ofNat 64 uc.ct1.length)) ∗
          ptsTo (c.a0 + 1992#64) .full (leBytes64 uc.epoch) ∗
          ptsToUninit (c.a0 + 2000#64) 312) ⊢ |==> ptsToUninit (c.a0 + 240#64) 2072 := by
        ipm enter as [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17]
        v5_reclaim [p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17] => pall
        v5_reclaim_bupd_done
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.from_pb,
          huc_eq, hucRes, encoderFromPbStateDecode, hsek, spqrPolyApi,
          Bind.bind, Except.bind, Functor.map, Except.map]
      have hpa_fin : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa1 := by
        rw [heqP] at hpa1; simp only [statesFromPbPhysNeed, hpb, huc_eq]; omega
      have hsa_fin : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa1 := by
        rw [heqS] at hsa1; simp only [statesFromPbSlotsNeed, hpb, huc_eq]; omega
      ipm goal apply by (arm3_b214 c uc up (BitVec.ofNat 64 uc.auth.rootKey.length) pa1 sa1 _ hP240 ⟨herr, hpa_fin, hsa_fin⟩)
      dsimp only [StatesV5Ctx.base, W0, U0]; ipm frame!
    · dsimp only [OptEncHeap]
      ipm have ⟨pure cap0, pure hcap0P, hcoreH⟩ from hyp hekH; rcases hcap0P with ⟨hc0, rfl⟩
      v5_auto_ops
      v5_br_false (add_ofNat_bv64_ne_zero hc0 1#64 (Or.inl rfl))
      v5_reclaim [ha0_1560 hcR hbR hlR hcM hbM] => ha0_1560'
      v5_reclaim [hcD hbD] => hu1944
      v5_reclaim [hcC hbC] => hu1968
      have hpa1_enc : c.deps.encPhysNeed (pbToProtoPolyEncoder epb) ≤ pa1 := by
        simp only [optEncPhys, hsek] at hneedP; omega
      have hsa1_enc : c.deps.encSlotsNeed (pbToProtoPolyEncoder epb) ≤ sa1 := by
        simp only [optEncSlots, hsek] at hneedS; omega
      have hpa1_fin : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤
          pa1 - c.deps.encPhysNeed (pbToProtoPolyEncoder epb) := by
        rw [heqP] at hpa1; simp only [statesFromPbPhysNeed, hpb, huc_eq, optEncPhys, hsek]; omega
      have hsa1_fin : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤
          sa1 - c.deps.encSlotsNeed (pbToProtoPolyEncoder epb) := by
        rw [heqS] at hsa1; simp only [statesFromPbSlotsNeed, hpb, huc_eq, optEncSlots, hsek]; omega
      ipm goal apply by (arm3_b39 c v u uc up epb cap0 pa1 sa1 pbBs ekTail48 hpbBs hek48 hc0
        hpb huc_eq hucRes hsek hrsEk hpa1_enc hsa1_enc hpa1_fin hsa1_fin)
      dsimp only [W0, P0, U0]; ipm frame!

end Arm3Helpers

/-- V5 `AbiCallOk` contract for Arm 3 (`Ct1Received`, `B36`). -/
public theorem states_from_pb_arm3_ok {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (hpl : SpqrStatesFromPbPlacement pl)
    (pbPtr sretPtr : BitVec 64) (pb : V1State) (v : V1State.Chunked.Ct1Received)
    (physAvail slotsAvail : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl)
    (hpb : pb.innerState = some (.ct1Received v)) :
    AbiCallOk onExit (pl.atomAddr statesFromPbAtom.id) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
        (statesFromPbStackNeed deps)) := by
  have hro : ctx ⊢ RODataAtomLoaded statesFromPbJtAtom pl :=
    hctx.trans ((sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans (sepConj_elim_right _ _)))
  refine spqr_v5_run m deps hpl pbPtr sretPtr pb physAvail slotsAvail hmax_or hctx
    fun c x1 x2 x3 x4 x5 x6 v0 v1 v2 v3 v4 hpbEq => ?_
  have hpb' : c.pb.innerState = some (.ct1Received v) := hpbEq ▸ hpb
  dsimp only [V1StatePBOwn]; rw [hpb']
  ipm enter as [pers hc, h8, ha0, ha1, hsret, ⟨pure tail56, pure htp, htag, hchunk, htail⟩, hheap]
  have htl56 : tail56.length = 56 := htp.2
  ipm goal apply by (wp_entry_b0_to_b2 c x1 x2 x3 x4 x5 x6 v0 v1 v2 v3 v4 (BitVec.ofNat 64 (0x8000000000000000 + 3))
    (ctx ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ChunkedCt1ReceivedPBOwn m.Block (c.pbPtr + 8#64) .full v ∗
      ptsTo (c.pbPtr + 0xa8#64) .full tail56 ∗ m.Heap c.physAvail c.slotsAvail)
    (by decide) ?_)
  · ipm goal split left [h8]; · ipm goal exact h8
    ipm goal split left [htag]; · ipm goal exact htag
    ipm goal split left []; · ipm goal exact hc
    ipm frame!
  · ipm enter as [h8, htag, [pers hc2, [ha0, [ha1, [hsret, [hchunk, [htail, hheap]]]]]]]
    ipm goal apply by (wp_entry_b2_arm c hro x1 x2 x3 x4 x5 x6 v3 v4 3 (by decide) 36 _
      (ptsToUninit (c.allocaBase 0) 8 ∗ ptsToU64 c.pbPtr .full (BitVec.ofNat 64 (0x8000000000000000 + 3)) ∗
        ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        ChunkedCt1ReceivedPBOwn m.Block (c.pbPtr + 8#64) .full v ∗
        ptsTo (c.pbPtr + 0xa8#64) .full tail56 ∗ m.Heap c.physAvail c.slotsAvail)
      ⟨rfl, rfl⟩ ?_)
    · ipm goal split left []; · ipm goal exact hc2
      ipm frame!
    · dsimp only [ChunkedCt1ReceivedPBOwn, ptsToU64]
      ipm enter as [pers hc3, [h8, [hpb0, [ha0, [ha1, [hsret, [[pure _h1, [hucPB, hekPB]], [hpbTail, hheap]]]]]]]]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
      ipm have ⟨pure ekW0, pure ekTail48, pure hekP, [hek0, [hek48p, hekH]]⟩
        consuming [hekPB] by (unpack_optPolyEncPB m.Block (c.pbPtr + 0x70#64) v.sendingEk)
      have hek48 : ekTail48.length = 48 := hekP.2
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
      have hucUnpack : OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (c.pbPtr + 8#64) .full v.uc ⊢
          ∃ₛ (uW0 : BitVec 64) (uTail96 : List (BitVec 8)) (H : SepProp),
            ⌜uTail96.length = 96 ∧
              (v.uc = none → uW0 = vecNoneNicheWord) ∧
              (∀ u, v.uc = some u → (∃ capDk < 2 ^ 63, uW0 = BitVec.ofNat 64 capDk) ∧
                ∀ dst : BitVec 64, dst.toNat + 0x68 ≤ 2 ^ 64 →
                  (ptsTo dst .full (leBytes64 uW0 ++ uTail96) ∗ H) ⊢
                    UnchunkedEkSentCt1ReceivedPBOwn m.Block dst .full u)⌝ ∗
            ptsTo (c.pbPtr + 8#64) .full (leBytes64 uW0 ++ uTail96) ∗ H := by
        dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn]
        rcases hv : v.uc with _ | u
        · dsimp only
          ipm enter as ⟨pure t96, pure htP, hw0, ht96⟩
          have ht96l : t96.length = 96 := htP.2
          ipm goal exists vecNoneNicheWord; ipm goal exists t96; ipm goal exists emp
          ipm goal split left []; · ipm goal pure; exact ⟨ht96l, fun _ => rfl, fun _ h => by cases h⟩
          dsimp only [ptsToU64]
          rw [ptsTo_append (by simp [ht96l]), leBytes64_length,
            show (c.pbPtr + 8#64) + 8#64 = c.pbPtr + 16#64 by bv_omega]
          ipm frame!
        · dsimp only [UnchunkedEkSentCt1ReceivedPBOwn]
          ipm enter as [pure _h0, [hdk, [hct, [hauth, hep]]]]
          ipm have ⟨pure capDk, pure dk16, pure hdkP, [hcDk, [hdk16p, hdkH]]⟩
            consuming [hdk] by (unpack_byteVecOwn m.Block (c.pbPtr + 8#64) u.dk)
          ipm have ⟨pure ct24, pure hct24, [hct24p, hctH]⟩
            consuming [hct] by (unpack_byteVecOwn24 m.Block ((c.pbPtr + 8#64) + 0x18#64) u.ct1)
          ipm have ⟨pure au48, pure hau48, [hau48p, hauH]⟩
            consuming [hauth] by (unpack_optProtoAuth m.Block ((c.pbPtr + 8#64) + 0x30#64) u.auth)
          rcases hdkP with ⟨hdk63, hdk16⟩
          set uTail96 := dk16 ++ ct24 ++ au48 ++ leBytes64 u.epoch
          have hu96 : uTail96.length = 96 := by simp [uTail96, hdk16, hct24, hau48]
          have hm : ∀ p : BitVec 64, ptsTo p .full (leBytes64 (BitVec.ofNat 64 capDk) ++ uTail96) =
              (ptsToU64 p .full (BitVec.ofNat 64 capDk) ∗ ptsTo (p + 8#64) .full dk16 ∗
                ptsTo (p + 0x18#64) .full ct24 ∗ ptsTo (p + 0x30#64) .full au48 ∗
                ptsToU64 (p + 0x60#64) .full u.epoch) := fun p => by
            dsimp only [uTail96]; simp only [List.append_assoc]
            rw [ptsTo_append (by simp [hdk16, hct24, hau48]), leBytes64_length,
              ptsTo_append (by simp [hdk16, hct24, hau48]), hdk16,
              ptsTo_append (by simp [hct24, hau48]), hct24,
              ptsTo_append (by simp [hau48]), hau48]
            simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
          ipm goal exists (BitVec.ofNat 64 capDk); ipm goal exists uTail96
          ipm goal exists (ByteVecHeap m.Block u.dk (leBytes64 (BitVec.ofNat 64 capDk) ++ dk16) ∗
            ByteVecHeap m.Block u.ct1 ct24 ∗ OptProtoAuthHeap m.Block u.auth au48)
          ipm goal split left []
          · ipm goal pure
            refine ⟨hu96, (fun h => by cases h), fun u' hu' => ?_⟩
            cases hu'
            refine ⟨⟨capDk, hdk63, rfl⟩, fun dst hdst => ?_⟩
            rw [hm dst]
            have hdk24 : (ptsToU64 dst .full (BitVec.ofNat 64 capDk) ∗ ptsTo (dst + 8#64) .full dk16) =
                ptsTo dst .full (leBytes64 (BitVec.ofNat 64 capDk) ++ dk16) := by
              rw [ptsTo_append (by simp [hdk16]), leBytes64_length]; rfl
            ipm enter as [[hc, [hd, [hct, [hau, he]]]], [hdkH, [hctH, hauH]]]
            ipm goal split left []; · ipm goal pure; exact hdst
            ipm goal split left [hc, hd, hdkH]
            · ipm goal apply by (repack_byteVecOwn m.Block dst u.dk _ (by omega)); rw [← hdk24]; ipm frame!
            ipm goal split left [hct, hctH]
            · ipm goal apply by (repack_byteVecOwn m.Block (dst + 0x18#64) u.ct1 ct24
                (add_ofNat_bound hdst (by decide))); ipm frame!
            ipm goal split left [hau, hauH]
            · ipm goal apply by (repack_optProtoAuth m.Block (dst + 0x30#64) u.auth au48
                (add_ofNat_bound hdst (by decide))); ipm frame!
            ipm goal exact he
          · rw [hm (c.pbPtr + 8#64)]
            simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *; ipm frame!
      ipm have ⟨pure uW0, pure uTail96, pure Huc, pure hucP, [huBsP, hHuc]⟩ consuming [hucPB] by hucUnpack
      rcases hucP with ⟨hu96, hucNone, hucSome⟩
      set uBs := leBytes64 uW0 ++ uTail96
      have huBs : uBs.length = 104 := by simp [uBs, hu96]
      set pbBs := uBs ++ (leBytes64 ekW0 ++ ekTail48)
      have hpbBs : pbBs.length = 160 := by simp [pbBs, huBs, hek48]
      have hmergePb : (ptsTo (c.pbPtr + 8#64) .full uBs ∗ ptsTo (c.pbPtr + 0x70#64) .full (leBytes64 ekW0) ∗
          ptsTo (c.pbPtr + 0x78#64) .full ekTail48) ⊢ ptsTo (c.pbPtr + 8#64) .full pbBs := by
        conv_rhs =>
          dsimp only [pbBs]
          rw [ptsTo_append (by simp [huBs, hek48]), huBs,
            show (c.pbPtr + 8#64) + 104#64 = c.pbPtr + 0x70#64 by bv_omega]
          arg 2
          rw [ptsTo_append (by simp [hek48]), leBytes64_length,
            show (c.pbPtr + 0x70#64) + 8#64 = c.pbPtr + 0x78#64 by bv_omega]
        exact Entails.rfl
      ipm have hpbBsP consuming [huBsP, hek0, hek48p] by hmergePb
      v5_split_u ha0, c.a0, [1400, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 752] =>
        [ha0_0, [hu1400, [hu1416, [hu1432, [hu1448, [hu1464, [hu1480, [hu1496, [hu1512, [hu1528,
          [hu1544, ha0_1560]]]]]]]]]]]
      v5_auto_ops
      rw [leBytes128_word128_readSlice16 pbBs 0 (by omega)]
      have huW0_eq : word64OfBytesLE (readSlice (readSlice pbBs 0 16) 0 8) 0 = uW0 := by
        have hr8 : readSlice (readSlice pbBs 0 16) 0 8 = leBytes64 uW0 := by
          unfold readSlice; dsimp only [pbBs, uBs]
          rw [List.drop_zero, List.drop_zero, List.take_take, Nat.min_eq_left (by decide),
            List.append_assoc, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
        rw [hr8, AtomSep.Pure.word64OfBytesLE_leBytes64]
      rw [huW0_eq]
      rcases huc_eq : v.uc with _ | u
      · have huW0_val : uW0 = vecNoneNicheWord := hucNone huc_eq; subst huW0_val
        v5_br_t
        v5_step_jmp
        v5_unpack_undefs
        v5_bupd_with (ipm update [hu1400u, [h1504, h1512]]
          consuming [hu1400, hu1416, hu1432, hu1448, hu1464, hu1480, hu1496, hu1512, hu1528, hu1544] by
          (split_1400_copy_v2 c.a0 uBs ekW0 ekTail48 huBs hek48))
        v5_reclaim [ha0_0 hu1400u] => ha0_1504
        v5_reclaim [hpb0 hpbBsP hpbTail] => hpbU
        have herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
          simp [States.from_pb, hpb', CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.from_pb,
            huc_eq, Bind.bind, Except.bind, Functor.map, Except.map]
        ipm goal apply by (arm3_b156 c v ekW0 0#64 _ _ ekTail48 .stateDecode c.physAvail c.slotsAvail hek48
          ⟨herr, by omega, by omega⟩)
        dsimp only [StatesV5Ctx.base, W0, P0, U0]; ipm frame!
        ipm goal apply by (spqrErrWitness_stateDecode _ _); ipm frame!
      · obtain ⟨⟨capDk, hdk63, huW0_val⟩, hrepack⟩ := hucSome u huc_eq; subst huW0_val
        v5_br_false (add_ofNat_bv64_ne_zero hdk63 1#64 (Or.inl rfl))
        v5_reclaim [hpb0] => hpb0u
        v5_reclaim [hpbTail] => hpbTailU
        ipm goal apply by (arm3_b37 c v u capDk uTail96 ekTail48 ekW0 Huc hu96 hek48 hpb' huc_eq hrepack)
        dsimp only [W0, P0, U0]; ipm frame!

/-! ## 4. Arm 10: `Ct2Sampled` (`B73`) -/

section Arm10Helpers

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (c : StatesV5Ctx (F := F) (ctx := ctx) (m := m) spqrFn2Live)

private theorem arm10_b90 (w20 : BitVec 64) (pa sa : Nat)
    (hok : c.errOk .stateDecode pa sa) :
    (ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 0xe0 ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ m.Heap pa sa) ⊢
      SWP c 90 [.int .w64 c.sretPtr, .int .w64 0#64, .int .w64 w20] := by
  dsimp only [sretInitOwn]; rw [hok.1]
  ipm enter as [h8, [hs20, ⟨pure tail, pure htail, htailP⟩], hpbU, ha0, ha1, hheap]
  v5_split_u hs20, c.sretPtr, [8, 8, 8, 8] => [hs0, [hs8, [hs10, hs18]]]
  v5_step_jmp
  ipm goal apply by (wp_err_441 c .stateDecode tail pa sa hok.1 htail hok.2.1 hok.2.2)
  ipm frame!
  ipm goal apply by (pack_stateDecode_3u64 c.sretPtr vecNoneNicheWord w20 c.hsret); ipm frame!

private theorem arm10_b88 (v : V1State.Chunked.Ct2Sampled) (w22 u0 : BitVec 64)
    (src48 : List (BitVec 8)) (h48 : src48.length = 48)
    (Ppb0 PpbTail : SepProp)
    (hPpb0 : Ppb0 ⊢ |==> ptsToUninit c.pbPtr 8)
    (hPpbTail : PpbTail ⊢ |==> ptsToUninit (c.pbPtr + 0x40#64) 0xa0)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode)) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      Ppb0 ∗ W0 c.pbPtr 8 w22 ∗ P0 c.pbPtr 0x10 src48 ∗
      OptEncHeap m.Block v.sendingCt2 w22 src48 ∗ PpbTail ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ m.Heap c.physAvail c.slotsAvail) ⊢
      SWP c 88 [.int .w64 c.sretPtr, .int .w64 (c.pbPtr + 8#64), .int .w64 w22, .int .w64 u0] := by
  dsimp only [W0, P0]
  ipm enter as [pers hctx, h8, hsret, hP0, hw22, h48p, hekH, hPT, ha0, ha1, hheap]
  have hp8_bnd : (c.pbPtr + 8#64).toNat + 0x38 ≤ 2 ^ 64 := add_ofNat_bound c.hpbBnd (by decide)
  v5_auto_ops
  rcases hsnd : v.sendingCt2 with _ | epb
  · dsimp only [OptEncHeap]; ipm have pure hw from hyp hekH; subst hw; v5_br_t
    ipm update hpb0 consuming [hP0] by hPpb0
    ipm update hpbTail consuming [hPT] by hPpbTail
    v5_reclaim [hpb0 hw22 h48p hpbTail] => hpbU
    ipm goal apply by (arm10_b90 c _ c.physAvail c.slotsAvail ⟨herr, by omega, by omega⟩); ipm frame!
  · dsimp only [OptEncHeap]
    ipm have ⟨pure cap0, pure hcP, hcore⟩ from hyp hekH; rcases hcP with ⟨hc0, rfl⟩
    v5_br_false (add_ofNat_bv64_ne_zero hc0 1#64 (Or.inl rfl))
    have hre := v2_repack_optPolyEnc_some m (c.pbPtr + 8#64) epb cap0 src48 hp8_bnd hc0 h48
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hre
    ipm have hproto consuming [hw22, h48p, hcore] by hre
    v5_auto_ops
    ipm goal apply by (wpOps_call_ipm (sym := 9) (cc := 5)
      (spec := dropGlueV5Spec m (c.pbPtr + 8#64) 0x38
        (LibsignalBinary.Proofs.Spqr.Defs.ProtoPolyEncoderOwn m.Block (c.pbPtr + 8#64) .full (pbToProtoPolyEncoder epb))
        c.physAvail c.slotsAvail)
      ⟨c.pbPtr + 8#64, pbToProtoPolyEncoder epb, c.physAvail, c.slotsAvail, rfl⟩)
    ipm goal split left [hproto, hheap]
    · dsimp only [dropGlueV5Spec, v5A64, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
      ipm goal split left []
      · ipm goal pure; exact ⟨by bv_omega, hp8_bnd⟩
      · ipm frame!
    ipm intro pure _rets, _hPost
    dsimp only [dropGlueV5Spec]
    ipm have [pure _hrets, ⟨pure pa', pure hpa', [hp8u, hheap]⟩] from hyp _hPost; subst _hrets
    dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
    v5_auto_steps; v5_jump_fast
    ipm update hpb0 consuming [hP0] by hPpb0
    ipm update hpbTail consuming [hPT] by hPpbTail
    v5_reclaim [hpb0 hp8u hpbTail] => hpbU
    ipm goal apply by (arm10_b90 c _ pa' c.slotsAvail ⟨herr, by omega, by omega⟩); ipm frame!

private theorem arm10_err_b340 (dstRk dstMk : BitVec 64) (a : ProtoAuthenticator) (pa sa : Nat)
    (hok : c.errOk .stateDecode pa sa) :
    (c.base pa sa ∗ ptsToUninit c.a0 200 ∗ W0 c.a0 200 dstMk ∗ U0 c.a0 208 24 ∗
      W0 c.a0 232 dstRk ∗ U0 c.a0 240 2072 ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
      ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey) ⊢
      SWP c 340 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (BitVec.ofNat 64 a.rootKey.length)] := by
  have h342 : (c.base pa sa ∗ ptsToUninit c.a0 200 ∗ W0 c.a0 200 dstMk ∗ U0 c.a0 208 24 ∗
      W0 c.a0 232 dstRk ∗ U0 c.a0 240 2072 ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
      ClonedVecBuf m dstMk a.macKey) ⊢
      SWP c 342 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64)] := by
    dsimp only [StatesV5Ctx.base, W0, U0]
    ipm enter as [[pers hctx, [h8, [hsret, [hpbU, hheap]]]], ha0a, h200, ha0m, h232, ha0b, ha1, hcmk]
    v5_auto_ops
    by_cases h0 : a.macKey.length = 0
    · ipm have pure _hTriv consuming [hcmk] by
        ((show ClonedVecBuf m dstMk a.macKey ⊢ emp by
            dsimp only [ClonedVecBuf]; simp only [h0, ↓reduceIte]; exact pure_sepConj_elim_left fun _ => Entails.rfl).trans
          (Entails.of_eq (AtomSep.pure_true).symm))
      v5_br_true (ofNat64_beq_zero_true h0)
      v5_step_jmp
      v5_reclaim [ha0a h200 ha0m h232 ha0b] => ha0; v5_reclaim [ha1] => ha1u
      ipm goal apply by (arm10_b90 c _ pa sa hok); ipm frame!
    · ipm have [pure hmkP, [hBs, hBlk]] consuming [hcmk] by
        (show ClonedVecBuf m dstMk a.macKey ⊢
            ⌜dstMk ≠ 0#64 ∧ dstMk.toNat + a.macKey.length ≤ 2 ^ 64 ∧ a.macKey.length < 2 ^ 63⌝ ∗
              ptsTo dstMk .full a.macKey ∗ m.Block dstMk a.macKey.length by
          dsimp only [ClonedVecBuf]; simp only [h0, ↓reduceIte]; exact Entails.rfl)
      v5_br_false (ofNat64_beq_zero_false hmkP.2.2 h0)
      v5_auto_ops
      ipm goal apply by (wpOps_call_ipm (sym := 5) (cc := 4)
        (spec := deallocV5Spec m dstMk a.macKey.length pa sa) ⟨dstMk, a.macKey.length, pa, sa, rfl⟩)
      ipm goal split left [hBs, hBlk, hheap]
      · dsimp only [deallocV5Spec, v5A64, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
        ipm update hu consuming [hBs] by (ptsTo_uninit_of_full dstMk a.macKey)
        ipm goal apply by (AtomSep.bupd_intro _)
        ipm goal split left []
        · ipm goal pure; exact ⟨by bv_omega, hmkP.1⟩
        · ipm frame!
      ipm intro pure _rets, _hPost
      dsimp only [deallocV5Spec]
      ipm have [pure _hrets, hheap] from hyp _hPost; subst _hrets
      dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
      v5_auto_steps; v5_jump_fast
      v5_reclaim [ha0a h200 ha0m h232 ha0b] => ha0; v5_reclaim [ha1] => ha1u
      ipm goal apply by (arm10_b90 c _ pa sa hok); ipm frame!
  dsimp only [StatesV5Ctx.base, W0, U0]
  ipm enter as [[pers hctx, [h8, [hsret, [hpbU, hheap]]]], ha0a, h200, ha0m, h232, ha0b, ha1, hcrk, hcmk]
  v5_auto_ops
  v5_opt_dealloc_cloned m, dstRk, a.rootKey, pa, sa, hcrk, hheap => (
    ipm goal apply by h342; dsimp only [StatesV5Ctx.base, W0, U0]; ipm frame!)

private theorem arm10_err_b259 (dstRk dstMk : BitVec 64) (a : ProtoAuthenticator) (pa sa : Nat)
    (hok : c.errOk .stateDecode pa sa) :
    (c.base pa sa ∗ ptsToUninit c.a0 200 ∗ W0 c.a0 200 dstMk ∗ U0 c.a0 208 24 ∗
      W0 c.a0 232 dstRk ∗ U0 c.a0 240 2072 ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
      ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey) ⊢
      SWP c 259 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (BitVec.ofNat 64 a.rootKey.length)] := by
  have h261 : (c.base pa sa ∗ ptsToUninit c.a0 200 ∗ W0 c.a0 200 dstMk ∗ U0 c.a0 208 24 ∗
      W0 c.a0 232 dstRk ∗ U0 c.a0 240 2072 ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
      ClonedVecBuf m dstMk a.macKey) ⊢
      SWP c 261 [.int .w64 c.sretPtr, .int .w64 (BitVec.ofNat 64 a.macKey.length)] := by
    dsimp only [StatesV5Ctx.base, W0, U0]
    ipm enter as [[pers hctx, [h8, [hsret, [hpbU, hheap]]]], ha0a, h200, ha0m, h232, ha0b, ha1, hcmk]
    v5_auto_ops
    by_cases h0 : a.macKey.length = 0
    · ipm have pure _hTriv consuming [hcmk] by
        ((show ClonedVecBuf m dstMk a.macKey ⊢ emp by
            dsimp only [ClonedVecBuf]; simp only [h0, ↓reduceIte]; exact pure_sepConj_elim_left fun _ => Entails.rfl).trans
          (Entails.of_eq (AtomSep.pure_true).symm))
      have hbr : (BitVec.ofNat 64 a.macKey.length != 0#64) = false := by simp [h0]
      v5_br_false hbr
      v5_step_jmp
      v5_reclaim [ha0a h200 ha0m h232 ha0b] => ha0; v5_reclaim [ha1] => ha1u
      ipm goal apply by (arm10_b90 c _ pa sa hok); ipm frame!
    · ipm have [pure hmkP, [hBs, hBlk]] consuming [hcmk] by
        (show ClonedVecBuf m dstMk a.macKey ⊢
            ⌜dstMk ≠ 0#64 ∧ dstMk.toNat + a.macKey.length ≤ 2 ^ 64 ∧ a.macKey.length < 2 ^ 63⌝ ∗
              ptsTo dstMk .full a.macKey ∗ m.Block dstMk a.macKey.length by
          dsimp only [ClonedVecBuf]; simp only [h0, ↓reduceIte]; exact Entails.rfl)
      v5_br_true (ofNat64_bne_zero_true hmkP.2.2 h0)
      v5_auto_ops
      ipm goal apply by (wpOps_call_ipm (sym := 5) (cc := 4)
        (spec := deallocV5Spec m dstMk a.macKey.length pa sa) ⟨dstMk, a.macKey.length, pa, sa, rfl⟩)
      ipm goal split left [hBs, hBlk, hheap]
      · dsimp only [deallocV5Spec, v5A64, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
        ipm update hu consuming [hBs] by (ptsTo_uninit_of_full dstMk a.macKey)
        ipm goal apply by (AtomSep.bupd_intro _)
        ipm goal split left []
        · ipm goal pure; exact ⟨by bv_omega, hmkP.1⟩
        · ipm frame!
      ipm intro pure _rets, _hPost
      dsimp only [deallocV5Spec]
      ipm have [pure _hrets, hheap] from hyp _hPost; subst _hrets
      dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
      v5_auto_steps; v5_jump_fast
      v5_reclaim [ha0a h200 ha0m h232 ha0b] => ha0; v5_reclaim [ha1] => ha1u
      ipm goal apply by (arm10_b90 c _ pa sa hok); ipm frame!
  dsimp only [StatesV5Ctx.base, W0, U0]
  ipm enter as [[pers hctx, [h8, [hsret, [hpbU, hheap]]]], ha0a, h200, ha0m, h232, ha0b, ha1, hcrk, hcmk]
  v5_auto_ops
  v5_opt_dealloc_cloned m, dstRk, a.rootKey, pa, sa, hcrk, hheap => (
    ipm goal apply by h261; dsimp only [StatesV5Ctx.base, W0, U0]; ipm frame!)

private theorem arm10_b258 (v : V1State.Chunked.Ct2Sampled) (u : V1State.Unchunked.Ct2Sent)
    (a : ProtoAuthenticator) (epb : PolynomialEncoder) (dstRk dstMk : BitVec 64)
    (src48 : List (BitVec 8)) (cap0 pa2 sa2 : Nat)
    (h48 : src48.length = 48) (hc0 : cap0 < 2 ^ 63)
    (hpb : c.pb.innerState = some (.ct2Sampled v)) (huc : v.uc = some u) (hauth : u.auth = some a)
    (hsnd : v.sendingCt2 = some epb)
    (hpa2 : c.deps.encPhysNeed (pbToProtoPolyEncoder epb) ≤ pa2)
    (hsa2 : c.deps.encSlotsNeed (pbToProtoPolyEncoder epb) ≤ sa2)
    (hpa_fin : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤
      pa2 - c.deps.encPhysNeed (pbToProtoPolyEncoder epb))
    (hsa_fin : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤
      sa2 - c.deps.encSlotsNeed (pbToProtoPolyEncoder epb)) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 0x10 ∗ P0 c.pbPtr 0x10 src48 ∗
      ProtoPolyEncHeap m.Block (pbToProtoPolyEncoder epb) cap0 (src48.take 44) ∗
      U0 c.pbPtr 0x40 0xa0 ∗
      ptsToUninit c.a0 200 ∗ W0 c.a0 200 dstMk ∗ U0 c.a0 208 16 ∗
      P0 c.a0 224 (leBytes32 (BitVec.zeroExtend 32 ((readSlice src48 0 1).headD 0#8))) ∗
      U0 c.a0 228 4 ∗ W0 c.a0 232 dstRk ∗ U0 c.a0 240 2072 ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
      ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ m.Heap pa2 sa2) ⊢
      SWP c 258 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64), .int .w64 c.pbPtr,
        .int .w64 (BitVec.ofNat 64 cap0), .int .w64 (BitVec.ofNat 64 a.rootKey.length),
        .int .w64 u.epoch] := by
  dsimp only [W0, P0, U0]
  ipm enter as [pers hctx, h8, hsret, hpb0, h48p, hcoreH, hpbTail, ha0_0, h200, ha0_208, h224, ha0_228, h232,
    ha0_240, ha1, hcrk, hcmk, hheap]
  v5_split_uo ha0_240, c.a0, 240, [1160, 8, 24, 16, 8, 440, 400, 16] =>
    [ha0_240, [hu1400, [hu1408, [hu1432, [hu1448, [ha0_1456, [hu1896, hg2296]]]]]]]
  v5_enter
  ipm update exists u24e, [pure hu24e, h1408] from hyp hu1408
  v5_auto_steps
  have hpk := v2_pack_protoPolyEnc_copy m (c.a0 + 1400#64) epb cap0 u24e src48
    (add_ofNat_bound c.hab (by decide)) hc0 hu24e h48
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hpk
  ipm have hproto1400 consuming [hu1400, h1408, hu1432, hu1448, hcoreH] by hpk
  obtain ⟨encRes, hencPb⟩ := polyEncoderFromPb_isOk (pbToProtoPolyEncoder epb)
  ipm goal apply by (wpOps_call_ipm (sym := 8) (cc := 6)
    (spec := polyEncFromPbV5Spec m (c.a0 + 1896#64) (c.a0 + 1400#64) (pbToProtoPolyEncoder epb)
      encRes pa2 sa2 (c.deps.encPhysNeed (pbToProtoPolyEncoder epb)) (c.deps.encSlotsNeed (pbToProtoPolyEncoder epb)))
    ⟨c.a0 + 1896#64, c.a0 + 1400#64, pbToProtoPolyEncoder epb, encRes, pa2, sa2, rfl⟩)
  ipm goal split left [hu1896, hproto1400, hheap]
  · dsimp only [polyEncFromPbV5Spec, v5A64, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ProofLib.V4.Val.as64]
    ipm goal apply by (AtomSep.bupd_intro _)
    ipm goal split left []
    · ipm goal pure
      exact ⟨by dsimp only [StatesV5Ctx.a0]; bv_omega, by dsimp only [StatesV5Ctx.a0]; bv_omega,
        hencPb, add_ofNat_bound c.hab (by decide), add_ofNat_bound c.hab (by decide), hpa2, hsa2⟩
    · ipm frame!
  ipm intro pure _rets, _hPost
  dsimp only [polyEncFromPbV5Spec]
  ipm have [pure _hrets, ⟨pure pa3, pure sa3, pure hpa3P, [hencOut, [hu1400u, hheap]]⟩] from hyp _hPost
  subst _hrets; rcases hpa3P with ⟨hpa3, hsa3⟩
  dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
  v5_reclaim [hpb0 h48p hpbTail] => hpbU
  v5_reclaim [ha0_208 h224 ha0_228] => ha0_208'
  v5_reclaim [ha0_240 hu1400u ha0_1456] => ha0_240'
  rcases encRes with polyErr | enc
  · dsimp only [PolyEncoderFromPbOutOwn, ptsToU64, ptsToU8]
    ipm have [pure _he1, [htag2, [hpe, hrest]]] from hyp hencOut
    v5_auto_steps; v5_br_f
    v5_reclaim [ha0_240' htag2 hpe hrest hg2296] => ha0_240all
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.from_pb,
        huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent.from_pb, hauth,
        encoderFromPbStateDecode, hsnd, spqrPolyApi, hencPb, Except.mapError,
        CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic, Bind.bind, Except.bind,
        Functor.map, Except.map]
    ipm goal apply by (arm10_err_b259 c dstRk dstMk a pa3 sa3 ⟨herr, by omega, by omega⟩)
    dsimp only [StatesV5Ctx.base, W0, U0]; ipm frame!
  · dsimp only [PolyEncoderFromPbOutOwn]
    ipm have ⟨pure core388, pure pad4, pure hcpP, [htagP, [hcoreP, [hpad4p, hencH]]]⟩
      consuming [hencOut] by (unpack_polyEncoderTag64 m.Block (c.a0 + 1896#64) enc)
    rcases hcpP with ⟨_, hcore, hpad4⟩
    have hm392 : (ptsTo (c.a0 + 1896#64 + 8#64) .full core388 ∗
        ptsTo (c.a0 + 1896#64 + 0x18c#64) .full pad4) ⊢
        ptsTo (c.a0 + 1904#64) .full (core388 ++ pad4) := by
      rw [ptsTo_append (by simp [hcore, hpad4]), hcore]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; exact Entails.rfl
    ipm have hsrc392 consuming [hcoreP, hpad4p] by hm392
    dsimp only [ptsToU64]
    v5_auto_steps
    have hne2 : (polyEncTag64 enc != 2#64) = true := by
      rw [bne_iff_ne]; intro h; have := polyEncTag64_ne_two enc; simp [h] at this
    v5_br_true hne2
    have hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
        .ok (.ct2Sampled { uc := { epoch := u.epoch, auth := Authenticator.fromPb a },
                           sending_ct2 := enc }) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.from_pb,
        huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent.from_pb, hauth,
        encoderFromPbStateDecode, hsnd, spqrPolyApi, spqrAuthApi, hencPb, Except.mapError,
        CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic, Bind.bind, Except.bind,
        Functor.map, Except.map]
    dsimp only [sretInitOwn]; rw [hres]
    generalize hsrc_def : (core388 ++ pad4) = src392
    have h392 : src392.length = 392 := by rw [← hsrc_def]; simp [hcore, hpad4]
    v5_split_u ha0_0, c.a0, [140, 4, 16, 8, 12, 4, 8, 8] =>
      [hg0, [hu140, [hg144, [hu160, [hg168, [hu180, [hu184, hg192]]]]]]]
    v5_split_uo ha0_208', c.a0, 208, [8, 16] => [hu208, hg216]
    ipm have [hg240, [hu248, [hg576, [hu584, [hu616, [hu632, [hu648, [hu664, [hu680, [hu696,
      [hu712, [hu728, [hu744, [hu760, [hu776, [hu792, [hu808, [hu824, [hu840, [hg848, [hu856, [hu880,
      [hu888, hg904]]]]]]]]]]]]]]]]]]]]]]] consuming [ha0_240'] by (Entails.of_eq (split_a0_240_stage c.a0))
    v5_enter
    ipm update exists u360lo, [pure hlo, h856] from hyp hu856
    ipm update exists u360hi, [pure hhi, h888] from hyp hu888
    v5_auto_steps; v5_jump_fast
    v5_step_jmp
    simp only [show c.allocaBase 0 + 864#64 = c.a0 + 856#64 by dsimp only [StatesV5Ctx.a0]; bv_omega,
      show c.allocaBase 0 + 592#64 = c.a0 + 584#64 by dsimp only [StatesV5Ctx.a0]; bv_omega]
    ipm update exists u250, [pure hu250, h584] from hyp hu584
    ipm update exists u360m, [pure hu360m, h880] from hyp hu880
    simp only [list_headD_eq_getD0]
    ipm have hStg := combine [hu664, hu680, hu744, hu760, hu776, hu792, hu808, hu824, h856,
      h584, hu616, hu632, hu648, hu696, hu712, hu728, hu840, h880, h888, htagP, hsrc392, hg2296]
    ipm update ⟨pure s250, pure s360, pure s770, [pure hsP, [hs250p, [hs360p, [hs770p, hg1936]]]]⟩
      consuming [hStg] by
        (Entails.trans (by simp only [sepConj_assoc]; exact Entails.rfl)
          (v2_enc392_stage_finish_L c.a0 (polyEncTag64 enc) u250 u360lo u360m u360hi src392
            hu250 hlo hu360m hhi h392))
    rcases hsP with ⟨hs250l, hs250d, hs360l, hs360t, hs360r, hs770l⟩
    v5_reclaim [hg192 h200] => hg192'
    ipm update exists ba8, [pure hba8, hba8p] from hyp hu160
    ipm update exists bd8, [pure hbd8, hbd8p] from hyp hu208
    ipm have hwa8p consuming [hba8p] by (ptsTo_bytes8_eq_u64 (c.a0 + 160#64) ba8 hba8)
    ipm have hwd8p consuming [hbd8p] by (ptsTo_bytes8_eq_u64 (c.a0 + 208#64) bd8 hbd8)
    ipm update exists b94, [pure hb94, hb94p] from hyp hu140
    ipm update exists s100, [pure hs100, hs100p] from hyp hu248
    v5_unpack_undefs
    ipm goal apply by (wp_ok_429 c
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      b94 (word64OfBytesLE ba8 0)
      (leBytes32 (BitVec.zeroExtend 32 ((readSlice src392 0x80 1).getD 0 0#8)))
      (BitVec.ofNat 64 a.macKey.length) (word64OfBytesLE bd8 0) dstRk
      s100 s250 s360 s770 (BitVec.ofNat 64 a.macKey.length)
      (PolyEncCoreHeap m.Block enc core388 ∗ ClonedVecBuf m dstRk a.rootKey ∗
        ClonedVecBuf m dstMk a.macKey) pa3 sa3
      hb94 (by simp [leBytes32]) hs100 hs250l hs360l hs770l (by omega) (by omega) ?_)
    · dsimp only [V2OkStageOwn, V2OkStageGaps]; ipm frame!
    · rw [hres, ← sepConj_assoc]
      refine Entails.trans (AtomSep.sepConj_mono_left _
        (v2_sret_pack_enc008 m.Block c.sretPtr _ _ _ _ _ _ _ _ _ _ _ _ enc core388 pad4
          c.hsret hs250l hs360l hcore hpad4 (polyEncTag64_trunc32 enc) ?_)) ?_
      · rw [hsrc_def]
        refine enc392_sretBytes_eq _ _ s250 s360 src392 h392 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          rfl
          (by dsimp only [mkOk429Regs]; exact v2_x28_eq_v1_x28 _ _ _)
          rfl rfl hs360r rfl
          (leBytes32_zext8_slice1 src392 0x80 (by omega)) hs360t hs250d rfl
      · have hrk := pack_cloned_byteVec m (c.sretPtr + 0x198#64) dstRk a.rootKey
          (add_ofNat_bound c.hsret (by decide))
        have hmk := pack_cloned_byteVec m (c.sretPtr + 0x1b0#64) dstMk a.macKey
          (add_ofNat_bound c.hsret (by decide))
        let htail {x22 x2 x27 x14 x17 v4} := pack_tail_1d0 c.sretPtr x22 x2 x27 x14 (word64OfBytesLE bd8 0) x17 v4
          (word64OfBytesLE ba8 0) b94 s100 s250 s770 hs100 (by omega) hs770l
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrk hmk
        dsimp only [StatesResultOwn, StatesOwn, ChunkedCt2SampledOwn,
          UnchunkedCt2SentOwn, AuthenticatorOwn, Authenticator.fromPb, mkOk429Regs]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        ipm enter as [[hw0, [hEncO, [hw198, [hw1a0, [hw1a8, [hw1b0, [hw1b8, [hw1c0, [hw1c8, [hw1d0, [hw1d8, [hw1e0, [hw1e8,
          [hw1f0, [hw1f8, [hw200, [hw210, [hw218, [hw230, hw378]]]]]]]]]]]]]]]]]]], [hcrk, hcmk]]
        ipm have ⟨pure tail, pure htl, htlP⟩ consuming [hw1d0, hw1d8, hw1e0, hw1e8, hw1f0, hw1f8, hw200, hw210, hw218, hw230, hw378] by htail
        ipm have hrkO consuming [hw198, hw1a0, hw1a8, hcrk] by hrk
        ipm have hmkO consuming [hw1b0, hw1b8, hw1c0, hcmk] by hmk
        ipm goal exists tail; ipm goal split left []; · ipm goal pure; exact ⟨c.hsret, htl⟩
        ipm goal split left [hw0]; · ipm goal exact hw0
        ipm goal split right [htlP]; swap; · ipm goal exact htlP
        ipm goal split left []; · ipm goal pure; exact add_ofNat_bound c.hsret (by decide)
        ipm goal split left [hEncO]; · ipm goal exact hEncO
        ipm goal split left []; · ipm goal pure; exact add_ofNat_bound c.hsret (by decide)
        ipm goal split left [hrkO, hmkO]
        · ipm goal split left []; · ipm goal pure; exact add_ofNat_bound c.hsret (by decide)
          ipm frame!
        ipm frame!

private theorem arm10_b75 (v : V1State.Chunked.Ct2Sampled) (u : V1State.Unchunked.Ct2Sent)
    (a : ProtoAuthenticator) (ptrRk ptrMk w22 : BitVec 64)
    (src48 : List (BitVec 8)) (capRk capMk : Nat)
    (h48 : src48.length = 48)
    (hpb : c.pb.innerState = some (.ct2Sampled v)) (huc : v.uc = some u) (hauth : u.auth = some a)
    (hrk_max : a.rootKey.length ≤ MAX_MALLOC_REQ) (hmk_max : a.macKey.length ≤ MAX_MALLOC_REQ)
    (vrk : VecProps ptrRk a.rootKey capRk) (vmk : VecProps ptrMk a.macKey capMk)
    (hneedP : optAllocPhysCost a.rootKey.length + optAllocPhysCost a.macKey.length +
      optEncPhys c.deps v.sendingCt2 ≤ c.physAvail)
    (hneedS : optAllocSlotsCost a.rootKey.length + optAllocSlotsCost a.macKey.length +
      optEncSlots c.deps v.sendingCt2 ≤ c.slotsAvail) :
    (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ptsToUninit c.pbPtr 8 ∗ W0 c.pbPtr 8 w22 ∗ P0 c.pbPtr 0x10 src48 ∗
      OptEncHeap m.Block v.sendingCt2 w22 src48 ∗
      W0 c.pbPtr 0x40 (BitVec.ofNat 64 capRk) ∗ W0 c.pbPtr 0x48 ptrRk ∗
      W0 c.pbPtr 0x50 (BitVec.ofNat 64 a.rootKey.length) ∗ IteBuf m ptrRk a.rootKey capRk ∗
      W0 c.pbPtr 0x58 (BitVec.ofNat 64 capMk) ∗ W0 c.pbPtr 0x60 ptrMk ∗
      W0 c.pbPtr 0x68 (BitVec.ofNat 64 a.macKey.length) ∗ IteBuf m ptrMk a.macKey capMk ∗
      W0 c.pbPtr 0x70 u.epoch ∗ U0 c.pbPtr 0x78 104 ∗
      m.Heap c.physAvail c.slotsAvail ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      SWP c 75 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (c.pbPtr + 8#64), .int .w64 c.pbPtr, .int .w64 w22,
        .int .w64 (BitVec.ofNat 64 capRk)] := by
  have hrk63 : a.rootKey.length < 2 ^ 63 := lt_of_le_of_lt vrk.hle vrk.hc63
  have hcostP : statesFromPbPhysNeed c.deps c.pb =
      optAllocPhysCost a.rootKey.length + optAllocPhysCost a.macKey.length +
      optEncPhys c.deps v.sendingCt2 := by
    simp [statesFromPbPhysNeed, hpb, StatesFromPbCommon.optInlineAuthPhys, huc, hauth,
      inlineAuthPhysCost, Nat.add_assoc]
  have hcostS : statesFromPbSlotsNeed c.deps c.pb =
      optAllocSlotsCost a.rootKey.length + optAllocSlotsCost a.macKey.length +
      optEncSlots c.deps v.sendingCt2 := by
    simp [statesFromPbSlotsNeed, hpb, StatesFromPbCommon.optInlineAuthSlots, huc, hauth,
      inlineAuthSlotsCost, Nat.add_assoc]
  set pa1 := c.physAvail - optAllocPhysCost a.rootKey.length
  set sa1 := c.slotsAvail - optAllocSlotsCost a.rootKey.length
  set pa2 := pa1 - optAllocPhysCost a.macKey.length
  set sa2 := sa1 - optAllocSlotsCost a.macKey.length
  have h256 : ∀ dstRk dstMk : BitVec 64,
      (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        ptsToUninit c.pbPtr 0x10 ∗ P0 c.pbPtr 0x10 src48 ∗
        OptEncHeap m.Block v.sendingCt2 w22 src48 ∗ U0 c.pbPtr 0x40 0xa0 ∗
        ptsToUninit c.a0 200 ∗ W0 c.a0 200 dstMk ∗ U0 c.a0 208 16 ∗
        P0 c.a0 224 (leBytes32 (BitVec.zeroExtend 32 ((readSlice src48 0 1).headD 0#8))) ∗
        U0 c.a0 228 4 ∗ W0 c.a0 232 dstRk ∗ U0 c.a0 240 2072 ∗
        ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ m.Heap pa2 sa2) ⊢
      SWP c 256 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (c.pbPtr + 8#64), .int .w64 c.pbPtr, .int .w64 w22,
        .int .w64 (BitVec.ofNat 64 a.rootKey.length), .int .w64 u.epoch] := by
    intro dstRk dstMk
    dsimp only [W0, P0, U0]
    ipm enter as [pers hctx, h8, hsret, hpb0, h48p, hekH, hpbTail, ha0_0, h200, ha0_208, h224, ha0_228, h232,
      ha0_240, ha1, hcrk, hcmk, hheap]
    v5_auto_ops
    v5_br_false (add_ofNat_bv64_ne_zero hrk63 1#64 (Or.inl rfl))
    v5_auto_ops
    rcases hsnd : v.sendingCt2 with _ | epb
    · dsimp only [OptEncHeap]; ipm have pure hw from hyp hekH; subst hw; v5_br_t
      v5_reclaim [hpb0 h48p hpbTail] => hpbU
      v5_reclaim [ha0_208 h224 ha0_228] => ha0_208'
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.from_pb,
          huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent.from_pb, hauth,
          encoderFromPbStateDecode, hsnd, spqrPolyApi, Bind.bind, Except.bind, Functor.map, Except.map]
      simp only [optEncPhys, optEncSlots, hsnd] at hcostP hcostS
      ipm goal apply by (arm10_err_b340 c dstRk dstMk a pa2 sa2 ⟨herr, by omega, by omega⟩)
      dsimp only [StatesV5Ctx.base, W0, U0]; ipm frame!
    · dsimp only [OptEncHeap]
      ipm have ⟨pure cap0, pure hcP, hcoreH⟩ from hyp hekH; rcases hcP with ⟨hc0, rfl⟩
      v5_br_false (add_ofNat_bv64_ne_zero hc0 1#64 (Or.inl rfl))
      simp only [optEncPhys, optEncSlots, hsnd] at hneedP hneedS hcostP hcostS
      ipm goal apply by (arm10_b258 c v u a epb dstRk dstMk src48 cap0 pa2 sa2 h48 hc0
        hpb huc hauth hsnd (by omega) (by omega) (by omega) (by omega))
      dsimp only [W0, P0, U0]; ipm frame!
  have h252 : ∀ dstRk dstMk : BitVec 64,
      (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        ptsToUninit c.pbPtr 0x10 ∗ P0 c.pbPtr 0x10 src48 ∗
        OptEncHeap m.Block v.sendingCt2 w22 src48 ∗ U0 c.pbPtr 0x40 0xa0 ∗
        ptsToUninit c.a0 200 ∗ W0 c.a0 200 dstMk ∗ U0 c.a0 208 16 ∗
        P0 c.a0 224 (leBytes32 (BitVec.zeroExtend 32 ((readSlice src48 0 1).headD 0#8))) ∗
        U0 c.a0 228 4 ∗ W0 c.a0 232 dstRk ∗ W0 c.a0 240 ptrMk ∗ U0 c.a0 248 2064 ∗
        ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
        IteBuf m ptrRk a.rootKey capRk ∗ IteBuf m ptrMk a.macKey capMk ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ m.Heap pa2 sa2) ⊢
      SWP c 252 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (c.pbPtr + 8#64), .int .w64 (BitVec.ofNat 64 capMk), .int .w64 c.pbPtr,
        .int .w64 u.epoch, .int .w64 w22, .int .w64 ptrRk,
        .int .w64 (BitVec.ofNat 64 capRk), .int .w64 (BitVec.ofNat 64 a.rootKey.length)] := by
    intro dstRk dstMk
    have h254 : (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        ptsToUninit c.pbPtr 0x10 ∗ P0 c.pbPtr 0x10 src48 ∗
        OptEncHeap m.Block v.sendingCt2 w22 src48 ∗ U0 c.pbPtr 0x40 0xa0 ∗
        ptsToUninit c.a0 200 ∗ W0 c.a0 200 dstMk ∗ U0 c.a0 208 16 ∗
        P0 c.a0 224 (leBytes32 (BitVec.zeroExtend 32 ((readSlice src48 0 1).headD 0#8))) ∗
        U0 c.a0 228 4 ∗ W0 c.a0 232 dstRk ∗ W0 c.a0 240 ptrMk ∗ U0 c.a0 248 2064 ∗
        ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
        IteBuf m ptrMk a.macKey capMk ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ m.Heap pa2 sa2) ⊢
        SWP c 254 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
          .int .w64 (c.pbPtr + 8#64), .int .w64 (BitVec.ofNat 64 capMk), .int .w64 c.pbPtr,
          .int .w64 u.epoch, .int .w64 w22, .int .w64 (BitVec.ofNat 64 a.rootKey.length)] := by
      dsimp only [W0, P0, U0]
      ipm enter as [pers hctx, h8, hsret, hpb0, h48p, hekH, hpbTail, ha0_0, h200, ha0_208, h224, ha0_228, h232,
        h240, ha0_248, ha1, hmkB, hcrk, hcmk, hheap]
      v5_auto_ops
      v5_opt_dealloc_ite m, ptrMk, a.macKey, capMk, vmk, pa2, sa2, hmkB, hheap => (
        v5_reclaim [h240 ha0_248] => ha0_240
        ipm goal apply by (h256 dstRk dstMk); dsimp only [W0, P0, U0]; ipm frame!)
    dsimp only [W0, P0, U0]
    ipm enter as [pers hctx, h8, hsret, hpb0, h48p, hekH, hpbTail, ha0_0, h200, ha0_208, h224, ha0_228, h232,
      h240, ha0_248, ha1, hrkB, hmkB, hcrk, hcmk, hheap]
    v5_auto_ops
    v5_opt_dealloc_ite m, ptrRk, a.rootKey, capRk, vrk, pa2, sa2, hrkB, hheap => (
      ipm goal apply by h254; dsimp only [W0, P0, U0]; ipm frame!)
  have h241 : ∀ dstRk : BitVec 64,
      (ctx ∗ ptsToUninit (c.allocaBase 0) 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        ptsToUninit c.pbPtr 0x10 ∗ P0 c.pbPtr 0x10 src48 ∗
        OptEncHeap m.Block v.sendingCt2 w22 src48 ∗ U0 c.pbPtr 0x40 0xa0 ∗
        ptsToUninit c.a0 200 ∗ U0 c.a0 200 8 ∗ U0 c.a0 208 16 ∗
        P0 c.a0 224 (leBytes32 (BitVec.zeroExtend 32 ((readSlice src48 0 1).headD 0#8))) ∗
        U0 c.a0 228 4 ∗ W0 c.a0 232 dstRk ∗ W0 c.a0 240 ptrMk ∗ U0 c.a0 248 2064 ∗
        ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
        IteBuf m ptrRk a.rootKey capRk ∗ IteBuf m ptrMk a.macKey capMk ∗
        ClonedVecBuf m dstRk a.rootKey ∗ m.Heap pa1 sa1) ⊢
      SWP c 241 [.int .w64 c.sretPtr, .int .w64 (c.allocaBase 0 + 2336#64),
        .int .w64 (c.pbPtr + 8#64), .int .w64 (BitVec.ofNat 64 capMk), .int .w64 c.pbPtr,
        .int .w64 u.epoch, .int .w64 w22, .int .w64 ptrRk,
        .int .w64 (BitVec.ofNat 64 capRk), .int .w64 (BitVec.ofNat 64 a.rootKey.length)] := by
    intro dstRk
    dsimp only [W0, P0, U0]
    ipm enter as [pers hctx, h8, hsret, hpb0, h48p, hekH, hpbTail, ha0_0, hu200, ha0_208, h224, ha0_228, h232,
      h240, ha0_248, ha1, hrkB, hmkB, hcrk, hheap]
    v5_auto_ops
    v5_clone_vec_fast m, ptrMk, a.macKey, capMk, vmk, pa1, sa1, hheap, hmkB,
      hmk_max, (by omega), (by omega), dstMk, hcmk => (
        ipm goal apply by (h252 dstRk dstMk); dsimp only [W0, P0, U0]; ipm frame!)
  dsimp only [W0, P0, U0]
  ipm enter as [pers hctx, h8, hsret, hpb0, hw22, h48p, hekH, hcapRk, hptrRk, hlenRk, hrkB,
    hcapMk, hptrMk, hlenMk, hmkB, hepPB, hpbTail, hheap, ha0, ha1]
  v5_split_u ha0, c.a0, [200, 8, 16, 4, 4, 8, 8, 2064] =>
    [ha0_0, [hu200, [ha0_208, [hu224, [ha0_228, [hu232, [hu240, ha0_248]]]]]]]
  v5_auto_ops
  have hptr_eq : BitVec.zeroExtend 64 ((readSlice (leBytes64 ptrRk) 0 1).headD 0#8) |||
      ((BitVec.zeroExtend 64 (word32OfBytesLE (readSlice (leBytes64 ptrRk) 1 4) 0) |||
        (BitVec.zeroExtend 64 ((word16OfBytesLE (readSlice (leBytes64 ptrRk) 5 2) 0).zeroExtend 32 |||
          (((readSlice (leBytes64 ptrRk) 7 1).headD 0#8).zeroExtend 32 <<< 16)) <<< 32)) <<< 8) =
      ptrRk := by
    simp only [list_headD_eq_getD0]; exact u64_reassemble_0680 ptrRk
  have hsh16 : ({ toFin := ⟨16, by decide⟩ } : BitVec 32).toNat % 32 = 16 := rfl
  have hsh32 : ({ toFin := ⟨32, by decide⟩ } : BitVec 64).toNat % 64 = 32 := rfl
  have hsh8  : ({ toFin := ⟨8, by decide⟩ } : BitVec 64).toNat % 64 = 8 := rfl
  simp only [hsh16, hsh32, hsh8]
  rw [hptr_eq]
  v5_clone_vec_fast m, ptrRk, a.rootKey, capRk, vrk, c.physAvail, c.slotsAvail,
    hheap, hrkB, hrk_max, (by omega), (by omega), dstRk, hcrk => (
      v5_reclaim [hpb0 hw22] => hpb0_16
      v5_reclaim [hcapRk hptrRk hlenRk hcapMk hptrMk hlenMk hepPB hpbTail] => hpbTail'
      ipm goal apply by (h241 dstRk); dsimp only [W0, P0, U0]; ipm frame!)

end Arm10Helpers

/-- V5 `AbiCallOk` contract for Arm 10 (`Ct2Sampled`, `B73`). -/
public theorem states_from_pb_arm10_ok {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (hpl : SpqrStatesFromPbPlacement pl)
    (pbPtr sretPtr : BitVec 64) (pb : V1State) (v : V1State.Chunked.Ct2Sampled)
    (physAvail slotsAvail : Nat)
    (hmax_or : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hctx : ctx ⊢ SpqrStatesFromPbCodeCtx pl)
    (hpb : pb.innerState = some (.ct2Sampled v)) :
    AbiCallOk onExit (pl.atomAddr statesFromPbAtom.id) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
        (statesFromPbStackNeed deps)) := by
  have hro : ctx ⊢ RODataAtomLoaded statesFromPbJtAtom pl :=
    hctx.trans ((sepConj_elim_right _ _).trans ((sepConj_elim_right _ _).trans (sepConj_elim_right _ _)))
  refine spqr_v5_run m deps hpl pbPtr sretPtr pb physAvail slotsAvail hmax_or hctx
    fun c x1 x2 x3 x4 x5 x6 v0 v1 v2 v3 v4 hpbEq => ?_
  have hpb' : c.pb.innerState = some (.ct2Sampled v) := hpbEq ▸ hpb
  dsimp only [V1StatePBOwn]; rw [hpb']
  ipm enter as [pers hc, h8, ha0, ha1, hsret, ⟨pure tail104, pure htp, htag, hchunk, htail⟩, hheap]
  have htl104 : tail104.length = 104 := htp.2
  ipm goal apply by (wp_entry_b0_to_b2 c x1 x2 x3 x4 x5 x6 v0 v1 v2 v3 v4 (BitVec.ofNat 64 (0x8000000000000000 + 10))
    (ctx ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
      ChunkedCt2SampledPBOwn m.Block (c.pbPtr + 8#64) .full v ∗
      ptsTo (c.pbPtr + 0x78#64) .full tail104 ∗ m.Heap c.physAvail c.slotsAvail)
    (by decide) ?_)
  · ipm goal split left [h8]; · ipm goal exact h8
    ipm goal split left [htag]; · ipm goal exact htag
    ipm goal split left []; · ipm goal exact hc
    ipm frame!
  · ipm enter as [h8, htag, [pers hc2, [ha0, [ha1, [hsret, [hchunk, [htail, hheap]]]]]]]
    ipm goal apply by (wp_entry_b2_arm c hro x1 x2 x3 x4 x5 x6 v3 v4 10 (by decide) 73 _
      (ptsToUninit (c.allocaBase 0) 8 ∗ ptsToU64 c.pbPtr .full (BitVec.ofNat 64 (0x8000000000000000 + 10)) ∗
        ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ sretInitOwn (F := F) c.sretPtr c.pb ∗
        ChunkedCt2SampledPBOwn m.Block (c.pbPtr + 8#64) .full v ∗
        ptsTo (c.pbPtr + 0x78#64) .full tail104 ∗ m.Heap c.physAvail c.slotsAvail)
      ⟨rfl, rfl⟩ ?_)
    · ipm goal split left []; · ipm goal exact hc2
      ipm frame!
    · dsimp only [ChunkedCt2SampledPBOwn, ptsToU64]
      ipm enter as [pers hc3, [h8, [hpb0, [ha0, [ha1, [hsret, [[pure _h1, [hsndPB, hucPB]], [hpbTail, hheap]]]]]]]]
      ipm have ⟨pure w22, pure src48, pure h48P, [hw22, [h48p, hekH]]⟩
        consuming [hsndPB] by (unpack_optPolyEncPB m.Block (c.pbPtr + 8#64) v.sendingCt2)
      have h48 : src48.length = 48 := h48P.2
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
      dsimp only [OptUnchunkedCt2SentPBOwn]
      rcases huc : v.uc with _ | u
      · dsimp only
        ipm have ⟨pure t48, pure htP, hw40, ht48p⟩ from hyp hucPB
        have ht48 : t48.length = 48 := htP.2; dsimp only [ptsToU64]
        v5_auto_ops
        v5_br_t
        v5_unpack_undefs
        ipm have hpbTailRaw := combine [hw40, ht48p, hpbTail]
        have hPpb0 : ptsTo c.pbPtr .full (leBytes64 (BitVec.ofNat 64 (0x8000000000000000 + 10))) ⊢
            |==> ptsToUninit c.pbPtr 8 := by
          ipm enter as [p0]; v5_reclaim [p0] => p0u
          v5_reclaim_bupd_done
        have hPpbTail : (ptsTo (c.pbPtr + 0x40#64) .full (leBytes64 ProtoPBDefs.nicheMinus2Word) ∗
            ptsTo (c.pbPtr + 0x48#64) .full t48 ∗
            ptsTo (c.pbPtr + 0x78#64) .full tail104) ⊢ |==> ptsToUninit (c.pbPtr + 0x40#64) 0xa0 := by
          ipm enter as [p0, p1, p2]; v5_reclaim [p0 p1 p2] => pall
          v5_reclaim_bupd_done
        have herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
          simp [States.from_pb, hpb', CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.from_pb,
            huc, Bind.bind, Except.bind, Functor.map, Except.map]
        ipm goal apply by (arm10_b88 c v w22 _ src48 h48 _ _ hPpb0 hPpbTail herr)
        dsimp only [W0, P0]; ipm frame!
      · dsimp only [UnchunkedCt2SentPBOwn, OptProtoAuthenticatorOwn]
        ipm have [pure _h2, [hauthPB, hepPB]] from hyp hucPB
        rcases hauth : u.auth with _ | a
        · dsimp only
          ipm have ⟨pure t40, pure htP, hw40, ht40p⟩ from hyp hauthPB
          have ht40 : t40.length = 40 := htP.2; dsimp only [ptsToU64]
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
          v5_auto_ops
          v5_br_f
          v5_auto_ops
          v5_br_t
          v5_unpack_undefs
          ipm have hpbTailRaw := combine [hw40, ht40p, hepPB, hpbTail]
          have hPpb0 : ptsTo c.pbPtr .full (leBytes64 (BitVec.ofNat 64 (0x8000000000000000 + 10))) ⊢
              |==> ptsToUninit c.pbPtr 8 := by
            ipm enter as [p0]; v5_reclaim [p0] => p0u
            v5_reclaim_bupd_done
          have hPpbTail : (ptsTo (c.pbPtr + 0x40#64) .full (leBytes64 vecNoneNicheWord) ∗
              ptsTo (c.pbPtr + 0x48#64) .full t40 ∗
              ptsTo (c.pbPtr + 0x70#64) .full (leBytes64 u.epoch) ∗
              ptsTo (c.pbPtr + 0x78#64) .full tail104) ⊢ |==> ptsToUninit (c.pbPtr + 0x40#64) 0xa0 := by
            ipm enter as [p0, p1, p2, p3]; v5_reclaim [p0 p1 p2 p3] => pall
            v5_reclaim_bupd_done
          have herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
            simp [States.from_pb, hpb', CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.from_pb,
              huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent.from_pb, hauth,
              Bind.bind, Except.bind, Functor.map, Except.map]
          ipm goal apply by (arm10_b88 c v w22 _ src48 h48 _ _ hPpb0 hPpbTail herr)
          dsimp only [W0, P0]; ipm frame!
        · have hmaxA : a.rootKey.length ≤ MAX_MALLOC_REQ ∧ a.macKey.length ≤ MAX_MALLOC_REQ := by
            have := c.hmax; simpa [V1StateAuthMaxOk, hpb', huc, OptAuthMaxOk, hauth] using this
          rcases hmaxA with ⟨hrk_max, hmk_max⟩
          have hneedP : optAllocPhysCost a.rootKey.length + optAllocPhysCost a.macKey.length +
              optEncPhys c.deps v.sendingCt2 ≤ c.physAvail := by
            have := c.hphys
            simpa [statesFromPbPhysNeed, hpb', StatesFromPbCommon.optInlineAuthPhys, huc, hauth,
              inlineAuthPhysCost, Nat.add_assoc] using this
          have hneedS : optAllocSlotsCost a.rootKey.length + optAllocSlotsCost a.macKey.length +
              optEncSlots c.deps v.sendingCt2 ≤ c.slotsAvail := by
            have := c.hslots
            simpa [statesFromPbSlotsNeed, hpb', StatesFromPbCommon.optInlineAuthSlots, huc, hauth,
              inlineAuthSlotsCost, Nat.add_assoc] using this
          dsimp only [ProtoAuthenticatorOwn]
          ipm have [pure _h3, [hrkOwn, hmkOwn]] from hyp hauthPB
          ipm have ⟨pure capRk, pure ptrRk, pure vrk, [hcapRk, [hptrRk, [hlenRk, hrkB]]]⟩
            consuming [hrkOwn] by (v2_unpack_byteVec m (c.pbPtr + 0x40#64) a.rootKey)
          ipm have ⟨pure capMk, pure ptrMk, pure vmk, [hcapMk, [hptrMk, [hlenMk, hmkB]]]⟩
            consuming [hmkOwn] by (v2_unpack_byteVec m (c.pbPtr + 0x40#64 + 0x18#64) a.macKey)
          dsimp only [ptsToU64]
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
          v5_auto_ops
          v5_br_false (add_ofNat_bv64_ne_zero vrk.hc63 2#64 (Or.inr rfl))
          v5_auto_ops
          v5_br_false (add_ofNat_bv64_ne_zero vrk.hc63 1#64 (Or.inl rfl))
          v5_reclaim [hpb0] => hpb0u
          v5_reclaim [hpbTail] => hpbTailU
          ipm goal apply by (arm10_b75 c v u a ptrRk ptrMk w22 src48 capRk capMk h48 hpb' huc hauth
            hrk_max hmk_max vrk vmk hneedP hneedS)
          dsimp only [W0, P0, U0]; ipm frame!

end LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group1
