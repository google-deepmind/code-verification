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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.GF16
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyEval -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyInterpPrep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyInterp -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5PolyDecodedMsgDecomp
import LibsignalBinary.Proofs.Common.V5Kit
import LibsignalBinary.Proofs.Common.FastSep
meta import Lean

/-!
# SPQR v1.6.0 `PolyDecoder::decoded_message` V5 Core Proof (`PolyDecodedMsgVDec`)

Allocator-parametric ProofLib V5 proof (`poly_decoder_decoded_msg_vdec_core`) of
`<PolyDecoder as Decoder>::decoded_message` (`polyDecoderDecodedMsgAtom`),
abstracting over `AllocIface` and CPU-feature invariant `cpuInv`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.PolyDecodedMsgVDec

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit emp
  bupd_intro bupd_mono bupd_sepConj bupd_frame_l bupd_frame_r
  sepConj_emp emp_sepConj sepConj_assoc sepConj_comm sepConj_mono sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left sepExists_intro sepExists_elim
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (FnSpecAt CallSig)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rustAllocSym rustDeallocSym rustNoAllocShimSym)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  AllocIface unifiedRdlAllocSpec unifiedRdlDeallocNoRefundSpec
)
open CryptoVerification.LibsignalSpqrV1 (
  GF16 Pt Poly SortedSetPt PolyDecoder USIZE_MAX u16ToBeBytes
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord PolyOwn PolyDecoderOwn SortedSetSliceOwn
  SpqrOptByteVecOwn SpqrByteVecOwn SpqrFlatVecOwn
  gf16ListLeBytes gf16ListLeBytes_length ptListLeBytes ptListLeBytes_length
)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  polyDecoderDecodedMsgAtom polyLagrangePrepAtom polyLagrangeCompAtom polyComputeAtAtom
  SortedSetPtWf PolyDecoderWf hwBisectLoop hwBinarySearch_eq_spec
  gf16ListLeBytes_cons gf16ListLeBytes_append ptListLeBytes_cons ptListLeBytes_append
)
open LibsignalBinary.Proofs.Spqr.PolyEval (
  polyComputeAtVal polyComputeAt_eq_ok
  polyComputeAtPhysNeedGen polyComputeAtPhysCostGen polyComputeAtSlotsCostGen
)
open LibsignalBinary.Proofs.Spqr.PolyInterpPrep (
  polyLagrangePrepVal polyLagrangePrepVal_length PolyLagrangePrepRawPostGen
)
open LibsignalBinary.Proofs.Spqr.PolyInterp (polyLagrangeCompVal polyLagrangeCompVal_length)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase (
  collectPointsVecsPure collectPointsVecs_eq_ok collectPointsVecsPure_true_fst
  collectPointsVecsPure_false_spec expectedPointsVecs expectedPointsVecs_length
  expectedPointsVecs_getD lagrangeInterpLoopPure polyLagrangeInterpVal
  polyLagrangeInterpVal_length lagrangeInterpolate_eq_ok nec_bounds_of_idx_lt
  decodedMsgCallOffsets SpqrPolyDecodedMsgPlacement SpqrDecodedMsgDeps
  SortedSetPtWithPtr SortedSetSliceWithPtrs sortedSetSliceOwn_to_withPtrs
  sortedSetSliceWithPtrs_to_own sortedSetSliceWithPtrs_focus
  PtRefSliceOwn ptRefSliceOwn_append ptRefSliceOwn_focus
  OptPolyOwn OptPolySliceOwn optPolySliceOwn_focus optPolySliceOwn_unfocus_set
  OptPolySlotReady OptPolySliceReady optPolyOwn_to_ready_gen optPolySliceOwn_to_ready_gen
  countNone_set_some
)
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open GeneratedLean.VDec.SpqrV5PolyDecodedMsgDecomp (
  spqrPolyDecodedMsg_cc spqrPolyDecodedMsg_ccTable spqrPolyDecodedMsg_hints
  spqrPolyDecodedMsg_l1 spqrPolyDecodedMsg_l2 spqrPolyDecodedMsg_atom_ok
)
open LibsignalBinary.Proofs.Common.V5Kit (
  markDeadHints markDeadFn mapIdxFast_getElem? markDeadBlock
  checkArm64Atom_markDead fnUsesTlsBase_markDead
)

/-! ## 1. Public Callee & Core `AbiSpec` Contracts -/

public section

@[expose] def prepRawAbiSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : AllocIface onExit pl ctx)
    (outPtr ptsPtr : BitVec 64) (dq : Dfrac) (pts : List Pt)
    (pa sa prepSN : Nat) (cpuInv : SepProp) : AbiSpec where
  stackNeed := prepSN
  pre := fun rb =>
    let req := 2 * (pts.length + 1)
    ⌜rb.x0 = outPtr ∧ rb.x1 = ptsPtr ∧ rb.x2 = BitVec.ofNat 64 pts.length ∧
      req ≤ A.maxReq ∧ A.allocPhys req ≤ pa ∧ A.allocSlots req ≤ sa⌝ ∗
    ptsToUninit outPtr 24 ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗ A.Heap pa sa ∗ cpuInv
  post := fun _ _ =>
    let req := 2 * (pts.length + 1)
    PolyLagrangePrepRawPostGen A.Block outPtr pts ∗ ptsTo ptsPtr dq (ptListLeBytes pts) ∗
    A.Heap (pa - A.allocPhys req) (sa - A.allocSlots req) ∗ cpuInv

@[expose] def compStepAbiSpec (workPtr ptsPtr : BitVec 64) (dq : Dfrac)
    (pts : List Pt) (k compSN : Nat) (cpuInv : SepProp) : AbiSpec where
  stackNeed := compSN
  pre := fun rb =>
    ⌜rb.x0 = workPtr ∧ rb.x1 = BitVec.ofNat 64 (pts.length + 1) ∧ rb.x2 = ptsPtr ∧
      rb.x3 = BitVec.ofNat 64 pts.length ∧ rb.x4 = BitVec.ofNat 64 k ∧ k < pts.length⌝ ∗
    ptsTo workPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ∗
    ptsTo ptsPtr dq (ptListLeBytes pts) ∗ cpuInv
  post := fun _ _ =>
    ptsTo workPtr .full (gf16ListLeBytes (polyLagrangeCompVal (polyLagrangePrepVal pts) pts k).coefficients) ∗
    ptsTo ptsPtr dq (ptListLeBytes pts) ∗ cpuInv

@[expose] def evalStepAbiSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : AllocIface onExit pl ctx)
    (coeffsPtr : BitVec 64) (p : Poly) (x : GF16)
    (pa sa evalSN : Nat) (cpuInv : SepProp) : AbiSpec where
  stackNeed := evalSN
  pre := fun rb =>
    let len := p.coefficients.length
    ⌜rb.x0 = coeffsPtr ∧ rb.x1 = BitVec.ofNat 64 len ∧ rb.x2.truncate 16 = x.value ∧
      coeffsPtr.toNat + 2 * len ≤ 2 ^ 64 ∧ 8 ≤ A.maxReq ∧ 2 * len ≤ A.maxReq ∧
      polyComputeAtPhysNeedGen A.allocPhys A.reallocPhys len ≤ pa ∧
      polyComputeAtSlotsCostGen A.allocSlots A.reallocSlots len ≤ sa⌝ ∗
    ptsTo coeffsPtr .full (gf16ListLeBytes p.coefficients) ∗ cpuInv ∗ A.Heap pa sa
  post := fun _ rb' =>
    let len := p.coefficients.length
    ⌜rb'.x0.truncate 16 = (polyComputeAtVal p x).value⌝ ∗
    ptsTo coeffsPtr .full (gf16ListLeBytes p.coefficients) ∗ cpuInv ∗
    A.Heap (pa - polyComputeAtPhysCostGen A.allocPhys A.reallocPhys A.freeRefund len)
      (sa - polyComputeAtSlotsCostGen A.allocSlots A.reallocSlots len)

@[expose] def dmCoreSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : AllocIface onExit pl ctx)
    (selfPtr sretPtr : BitVec 64) (dqDec : Dfrac)
    (dec : PolyDecoder) (optMsg : Option (List (BitVec 8)))
    (physAvail slotsAvail totalPhys totalSlots mcs : Nat)
    (cpuInv : SepProp) : AbiSpec where
  stackNeed := 720 + mcs
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x8 = sretPtr ∧
      dec.decodedMessage = .ok optMsg ∧ PolyDecoderWf dec ∧
      2 * dec.ptsNeeded ≤ A.maxReq ∧
      selfPtr.toNat % 8 = 0 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      totalPhys ≤ physAvail ∧ totalSlots ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ PolyDecoderOwn A.Block selfPtr dqDec dec ∗
    A.Heap physAvail slotsAvail ∗ cpuInv
  post := fun _ _ =>
    SpqrOptByteVecOwn A.Block sretPtr .full optMsg ∗
    PolyDecoderOwn A.Block selfPtr dqDec dec ∗
    A.Heap (physAvail - totalPhys) (slotsAvail - totalSlots) ∗ cpuInv

end

/-! ## 2. Private V5 Dead-Block Certs, Callee Environment & Linking -/

private def dmDeadBids : List Nat :=
  [9, 19, 59, 63, 66, 68, 69, 105, 106, 107, 108, 109, 110, 111, 112]

private def dmHintsDead : Arm64AtomHints :=
  markDeadHints spqrPolyDecodedMsg_hints dmDeadBids

private def dmL1Dead : V4Fn :=
  markDeadFn spqrPolyDecodedMsg_l1 dmDeadBids

private def dmL2Dead : V4Fn :=
  ProofLib.V4.L2.raiseFn .erased dmL1Dead ProofLib.V4.L2.L2Hints.default

private theorem dmL2Dead_block (i : Nat) (hnd : dmDeadBids.contains i = false) :
    dmL2Dead.blocks[i]? = spqrPolyDecodedMsg_l2.blocks[i]? := by
  dsimp only [dmL2Dead, spqrPolyDecodedMsg_l2]
  rw [ProofLib.V4.L2.raiseFn_blocks_eq_map .erased dmL1Dead _ (Or.inl rfl),
      ProofLib.V4.L2.raiseFn_blocks_eq_map .erased spqrPolyDecodedMsg_l1 _ (Or.inl rfl)]
  simp only [List.getElem?_map, dmL1Dead, markDeadFn, mapIdxFast_getElem?, Nat.zero_add]
  cases spqrPolyDecodedMsg_l1.blocks[i]? with
  | none => rfl
  | some b => simp only [Option.map_some, markDeadBlock, hnd, Bool.false_eq_true, ↓reduceIte]

private def dmIsDeadFast (i : Nat) : Bool :=
  decide (105 ≤ i && i < 113) || i == 9 || i == 19 || i == 59 || i == 63 || i == 66 || i == 68 || i == 69

private theorem dmIsDeadFast_eq (i : Nat) :
    dmDeadBids.contains i = dmIsDeadFast i := by
  apply Bool.eq_iff_iff.mpr
  simp only [dmDeadBids, dmIsDeadFast, List.contains_eq_mem, List.mem_cons, List.not_mem_nil,
    or_false, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.and_eq_true]
  omega

private theorem dm_raiseFn_markDead_getElem? (bid : BlockId) {b1 b2 : V4Block}
    (hLive : dmIsDeadFast bid = false)
    (h1 : spqrPolyDecodedMsg_l1.blocks[bid]? = some b1)
    (h2 : ProofLib.V4.L2.raiseBlock .erased ProofLib.V4.L2.L2Hints.default b1 = b2) :
    dmL2Dead.blocks[bid]? = some b2 := by
  refine ProofLib.V4.L2.raiseFn_blocks_getElem?_eq_of_raiseBlock .erased dmL1Dead
    ProofLib.V4.L2.L2Hints.default bid (Or.inl rfl) ?_ h2
  change (LibsignalBinary.Proofs.Common.V5Kit.mapIdxFast
    (LibsignalBinary.Proofs.Common.V5Kit.markDeadBlock dmDeadBids) 0
    spqrPolyDecodedMsg_l1.blocks)[bid]? = some b1
  rw [LibsignalBinary.Proofs.Common.V5Kit.mapIdxFast_getElem?, Nat.zero_add, h1]
  simp only [Option.map_some, LibsignalBinary.Proofs.Common.V5Kit.markDeadBlock,
    dmIsDeadFast_eq bid, hLive, Bool.false_eq_true, ↓reduceIte]

private meta def dmNatLit? (e : Lean.Expr) : Option Nat :=
  match e.cleanupAnnotations with
  | .lit (.natVal n) => some n
  | .const ``Nat.zero _ => some 0
  | e' =>
    if e'.isAppOfArity ``OfNat.ofNat 3 then
      match (e'.getArg! 1).cleanupAnnotations with
      | .lit (.natVal n) => some n
      | _ => none
    else none

private meta def dmBlkEqName (ns : Lean.Name) (k : Nat) : Lean.CoreM Lean.Name := do
  return Lean.mkPrivateName (← Lean.getEnv) (ns ++ Lean.Name.mkSimple s!"dmBlkEq_{k}")

private meta def dmComputeBlockEq? (k : Nat) : Lean.MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let fn1 := Lean.mkConst ``GeneratedLean.VDec.SpqrV5PolyDecodedMsgDecomp.spqrPolyDecodedMsg_l1
  let blocks1 := Lean.mkApp (Lean.mkConst ``ProofLib.V4.V4Fn.blocks) fn1
  let blkId := Lean.mkNatLit k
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
  let hBlk := Lean.mkAppN (Lean.mkConst ``dm_raiseFn_markDead_getElem?) #[blkId, b1, b2, hLive, h1, h2]
  return some (b2, hBlk)

local elab "declare_dm_blk_cache_all" : command => do
  let ns ← Lean.getCurrNamespace
  let dead : Array Nat := #[9, 18, 19, 22, 57, 58, 59, 62, 63, 66, 68, 69, 104]
  for k in [:105] do
    if dead.contains k then continue
    let thmName ← Lean.Elab.Command.liftCoreM (dmBlkEqName ns k)
    Lean.Elab.Command.liftTermElabM do
      let some (_, hBlk) ← dmComputeBlockEq? k
        | throwError "declare_dm_blk_cache_all: failed for block {k}"
      let ty ← Lean.Meta.inferType hBlk
      Lean.addDecl (.thmDecl { name := thmName, levelParams := [], type := ty, value := hBlk })

declare_dm_blk_cache_all

private meta partial def dmValListToList : Lean.Expr → Option (List Lean.Expr)
  | e => match e.consumeMData.getAppFnArgs with
    | (``List.nil, _) => some []
    | (``List.cons, #[_, hd, tl]) => (dmValListToList tl).map (hd :: ·)
    | (``List.map, #[_, _, f, l]) => (dmValListToList l).map (·.map (Lean.mkApp f))
    | _ => none

private meta def dmCachedBlockEq? (blkId : Lean.Expr) : Lean.MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let bidW ← Lean.Meta.whnf blkId
  let some k := dmNatLit? bidW | return none
  let thmName ← dmBlkEqName (← Lean.getCurrNamespace) k
  if let some ci := (← Lean.getEnv).find? thmName then
    if ci.type.isAppOfArity ``Eq 3 then
      let rhs := ci.type.getArg! 2
      if rhs.isAppOfArity ``Option.some 2 then
        return some (rhs.appArg!, Lean.mkConst thmName)
  return none

local elab "dm_blk_eq%" bid:num : term => do
  let some (_, hBlk) ← dmCachedBlockEq? (Lean.mkNatLit bid.getNat)
    | throwError "dm_blk_eq%: missing cached block {bid.getNat}"
  return hBlk

local macro "orig_dm_prog_enter" : tactic => `(tactic| prog_enter)

local syntax (priority := high) "prog_enter" : tactic

local elab_rules : tactic
  | `(tactic| prog_enter) => do
    let g ← Lean.Elab.Tactic.getMainGoal
    let handled ← g.withContext do
      let ty ← Lean.instantiateMVars (← g.getType)
      let tyW ← Lean.Meta.whnfR ty
      let some (pre, rhs0) :=
        (match tyW.consumeMData.getAppFnArgs with
        | (``AtomSep.Entails, #[p, q]) => some (p, q)
        | (``AtomSep.IPM.IpmLogic.Entails, #[_, _, p, q]) => some (p, q)
        | _ => none)
        | return false
      let mut rhs ← Lean.Meta.whnfR rhs0
      if rhs.consumeMData.isAppOf ``ProofLib.Core.V5.MidBlockCtx.wpBlk then
        if let some rhs' ← Lean.Meta.unfoldDefinition? rhs then
          rhs ← Lean.Meta.whnfR rhs'
      let (``ProofLib.V4.wpBlockTerm, #[propTy, arch, lm, envCtx, cfg, fnExpr0, ab, post, tailPost, onExit, blkId, blkArgs]) :=
        rhs.consumeMData.getAppFnArgs | return false
      if !lm.consumeMData.isConstOf ``ProofLib.V4.LeakModel.erased then return false
      let fnW ← Lean.Meta.whnfR fnExpr0
      let isDm := fnW.consumeMData.isConstOf ``dmL2Dead ||
        (fnW.consumeMData.constName?.map (·.toString.endsWith ".dmL2Dead")).getD false
      if !isDm then return false
      let fnExpr := fnW.consumeMData
      let some (b2, hBlk) ← dmCachedBlockEq? blkId | throwError "dm_prog_enter: missing cache for {blkId}"
      let some xs := dmValListToList blkArgs | throwError "dm_prog_enter: non-literal args {blkArgs}"
      let valTy := Lean.mkConst ``ProofLib.V4.Val
      let revArgs := xs.reverse.foldr (fun x acc => Lean.mkApp3 (Lean.mkConst ``List.cons [0]) valTy x acc)
        (Lean.mkApp (Lean.mkConst ``List.nil [0]) valTy)
      let b2W ← Lean.Meta.whnfR b2
      let (``ProofLib.V4.V4Block.mk, #[_, ops2, term2]) := b2W.getAppFnArgs
        | throwError "dm_prog_enter: non-ctor block"
      let listValTy := Lean.mkApp (Lean.mkConst ``List [0]) valTy
      let jumpFn := Lean.mkAppN (Lean.mkConst ``ProofLib.V4.wpBlockTerm)
        #[propTy, arch, lm, envCtx, cfg, fnExpr, ab, post, tailPost, onExit]
      let kLam := Lean.Expr.lam `env' listValTy
        (Lean.mkAppN (Lean.mkConst ``ProofLib.V4.wpTerm)
          #[propTy, arch, lm, envCtx, blkId, jumpFn, post, tailPost, term2, Lean.Expr.bvar 0]) .default
      let nextWp := Lean.mkAppN (Lean.mkConst ``ProofLib.V4.wpOps)
        #[propTy, arch, lm, envCtx, cfg, ab, onExit, ops2, revArgs, kLam]
      let mv ← Lean.Meta.mkFreshExprMVar (Lean.mkApp2 (Lean.mkConst ``AtomSep.Entails) pre nextWp)
      let hRev ← Lean.Meta.mkEqRefl revArgs
      let pf := Lean.mkAppN (Lean.mkConst ``ProofLib.Core.V5.wpBlockTerm_enter_erased_eq)
        #[propTy, arch, envCtx, cfg, fnExpr, ab, post, tailPost, onExit, blkId, blkArgs, revArgs, b2, pre, hBlk, hRev, mv]
      if !(← Lean.Meta.isDefEq (← Lean.Meta.inferType pf) ty) then
        throwError "dm_prog_enter: isDefEq failed"
      g.assign pf
      Lean.Elab.Tactic.replaceMainGoal [mv.mvarId!]
      return true
    if !handled then
      Lean.Elab.Tactic.evalTactic (← `(tactic| orig_dm_prog_enter))

private theorem dm_atom_dead_ok :
    checkArm64Atom polyDecoderDecodedMsgAtom spqrPolyDecodedMsg_ccTable dmHintsDead dmL1Dead = true :=
  checkArm64Atom_markDead polyDecoderDecodedMsgAtom spqrPolyDecodedMsg_ccTable
    spqrPolyDecodedMsg_hints spqrPolyDecodedMsg_l1 dmDeadBids (by decide) spqrPolyDecodedMsg_atom_ok

private theorem dm_no_tls : fnUsesTlsBase dmL1Dead = false :=
  fnUsesTlsBase_markDead spqrPolyDecodedMsg_l1 dmDeadBids (by decide +kernel)

private def dmAnyLiveHit (off : Nat) : Nat → List Arm64AtomBlockHint → Bool
  | _, [] => false
  | i, b :: bs =>
    (!(b.dead || dmIsDeadFast i) && decide (b.off ≤ off) && decide (off < b.off + b.insnsLen * 4)) ||
    dmAnyLiveHit off (i + 1) bs

private theorem dmAnyLiveHit_eq (off : Nat) :
    ∀ (i : Nat) (bs : List Arm64AtomBlockHint),
      (LibsignalBinary.Proofs.Common.V5Kit.mapIdxFast
        (LibsignalBinary.Proofs.Common.V5Kit.markDeadBlockHint dmDeadBids) i bs).any
        (fun b => !b.dead && decide (b.off ≤ off) && decide (off < b.off + b.insnsLen * 4)) =
      dmAnyLiveHit off i bs
  | _, [] => rfl
  | i, b :: bs => by
    simp only [LibsignalBinary.Proofs.Common.V5Kit.mapIdxFast, List.any_cons, dmAnyLiveHit]
    have hEq := dmIsDeadFast_eq i
    have hHead : (LibsignalBinary.Proofs.Common.V5Kit.markDeadBlockHint dmDeadBids i b).dead =
        (b.dead || dmIsDeadFast i) ∧
        (LibsignalBinary.Proofs.Common.V5Kit.markDeadBlockHint dmDeadBids i b).off = b.off ∧
        (LibsignalBinary.Proofs.Common.V5Kit.markDeadBlockHint dmDeadBids i b).insnsLen = b.insnsLen := by
      unfold LibsignalBinary.Proofs.Common.V5Kit.markDeadBlockHint
      rw [hEq]
      cases dmIsDeadFast i <;> simp
    rw [hHead.1, hHead.2.1, hHead.2.2, dmAnyLiveHit_eq off (i + 1) bs]

private theorem dm_live_relocs_ok :
    polyDecoderDecodedMsgAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if dmHintsDead.blocks.any (fun b =>
            !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) then
          decodedMsgCallOffsets.contains r.offset
        else true
      else true) = true := by
  have hfast : polyDecoderDecodedMsgAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if decodedMsgCallOffsets.contains r.offset then true
        else !dmAnyLiveHit r.offset 0 spqrPolyDecodedMsg_hints.blocks
      else true) = true := by decide +kernel
  refine List.all_eq_true.mpr fun r hr => ?_
  have hf := List.all_eq_true.mp hfast r hr
  have hany : dmHintsDead.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) =
      dmAnyLiveHit r.offset 0 spqrPolyDecodedMsg_hints.blocks :=
    dmAnyLiveHit_eq r.offset 0 spqrPolyDecodedMsg_hints.blocks
  rw [hany]
  cases hk : (r.kind == .call26 || r.kind == .jump26)
  · rfl
  · simp only [hk, ↓reduceIte] at hf ⊢
    cases hc : decodedMsgCallOffsets.contains r.offset
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hf ⊢
      rw [hf]; rfl
    · cases dmAnyLiveHit r.offset 0 spqrPolyDecodedMsg_hints.blocks <;> simp

private def dmEntrySym : SymId := 100

private def dmSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr rustNoAllocShimSym
  | 1 => pl.symAddr rustAllocSym
  | 3 => pl.symAddr rustDeallocSym
  | 5 => pl.atomAddr polyLagrangePrepAtom.id
  | 6 => pl.symAddr "memcpy"
  | 7 => pl.atomAddr polyLagrangeCompAtom.id
  | 8 => pl.atomAddr polyComputeAtAtom.id
  | 100 => pl.atomAddr polyDecoderDecodedMsgAtom.id
  | sym =>
      match spqrPolyDecodedMsg_hints.callees.find? (·.sym == sym) with
      | some d => pl.resolveTarget d.target d.addend
      | none =>
          match spqrPolyDecodedMsg_hints.syms.find? (·.sym == sym) with
          | some d => pl.resolveTarget d.target d.addend
          | none => 0#64

private def dmStackOf (allocSN freeSN prepSN compSN evalSN mcs : Nat) : SymId → Nat
  | 0 => 0
  | 1 => allocSN
  | 3 => freeSN
  | 5 => prepSN
  | 6 => 0
  | 7 => compSN
  | 8 => evalSN
  | 100 => 720 + mcs
  | _ => 0

private def dmShimSpec : V4CallSpec SepProp :=
  mkV4GprSpec 1 0 0 (fun _ => emp) (fun _ _ => emp)

private def dmAllocSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : AllocIface onExit pl ctx) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 2 2 1
    (fun xs =>
      let req := (xs.getD 0 0#64).toNat
      let align := (xs.getD 1 0#64).toNat
      ⌜1 ≤ req ∧ req ≤ A.maxReq ∧ align ≤ 16 ∧ align ≤ req ∧
        A.allocPhys req ≤ pa ∧ A.allocSlots req ≤ sa⌝ ∗ A.Heap pa sa)
    (fun xs rs =>
      let req := (xs.getD 0 0#64).toNat
      let ptr := rs.getD 0 0#64
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ USER_VA_LIMIT ∧
        ptr.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToUninit ptr req ∗ A.Block ptr req ∗
      A.Heap (pa - A.allocPhys req) (sa - A.allocSlots req))

private def dmDeallocSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : AllocIface onExit pl ctx) (ptr : BitVec 64) (req pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 4 3 0
    (fun xs =>
      ⌜xs.getD 0 0#64 = ptr ∧ ptr ≠ 0#64⌝ ∗
      ptsToUninit ptr req ∗ A.Block ptr req ∗ A.Heap pa sa)
    (fun _ _ => A.Heap pa sa)

private def dmPrepSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : AllocIface onExit pl ctx) (dqDec : Dfrac) (cpuInv : SepProp)
    (outPtr ptsPtr : BitVec 64) (pts : List Pt) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 6 3 1
    (fun xs =>
      let req := 2 * (pts.length + 1)
      ⌜xs.getD 0 0#64 = outPtr ∧ xs.getD 1 0#64 = ptsPtr ∧
        xs.getD 2 0#64 = BitVec.ofNat 64 pts.length ∧
        req ≤ A.maxReq ∧ A.allocPhys req ≤ pa ∧ A.allocSlots req ≤ sa⌝ ∗
      ptsToUninit outPtr 24 ∗ ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗ A.Heap pa sa ∗ cpuInv)
    (fun _ _ =>
      let req := 2 * (pts.length + 1)
      PolyLagrangePrepRawPostGen A.Block outPtr pts ∗ ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗
      A.Heap (pa - A.allocPhys req) (sa - A.allocSlots req) ∗ cpuInv)

private def dmMemcpySpec (dq : Dfrac) (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 6 3 1
    (fun xs =>
      let dst := xs.getD 0 0#64
      let src := xs.getD 1 0#64
      let n := xs.getD 2 0#64
      ⌜bs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst n.toNat ∗ ptsTo src dq bs)
    (fun xs rs =>
      let dst := xs.getD 0 0#64
      let src := xs.getD 1 0#64
      ptsTo dst .full bs ∗ ptsTo src dq bs ∗ ⌜rs.getD 0 0#64 = dst⌝)

private def dmCompSpec (dqDec : Dfrac) (cpuInv : SepProp)
    (workPtr ptsPtr : BitVec 64) (pts : List Pt) (k : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 7 5 0
    (fun xs =>
      ⌜xs.getD 0 0#64 = workPtr ∧ xs.getD 1 0#64 = BitVec.ofNat 64 (pts.length + 1) ∧
        xs.getD 2 0#64 = ptsPtr ∧ xs.getD 3 0#64 = BitVec.ofNat 64 pts.length ∧
        xs.getD 4 0#64 = BitVec.ofNat 64 k ∧ k < pts.length⌝ ∗
      ptsTo workPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ∗
      ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗ cpuInv)
    (fun _ _ =>
      ptsTo workPtr .full (gf16ListLeBytes (polyLagrangeCompVal (polyLagrangePrepVal pts) pts k).coefficients) ∗
      ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗ cpuInv)

private def dmEvalSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : AllocIface onExit pl ctx) (cpuInv : SepProp)
    (coeffsPtr : BitVec 64) (p : Poly) (x : GF16) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 6 3 1
    (fun xs =>
      let len := p.coefficients.length
      ⌜xs.getD 0 0#64 = coeffsPtr ∧ xs.getD 1 0#64 = BitVec.ofNat 64 len ∧
        (xs.getD 2 0#64).truncate 16 = x.value ∧
        coeffsPtr.toNat + 2 * len ≤ 2 ^ 64 ∧ 8 ≤ A.maxReq ∧ 2 * len ≤ A.maxReq ∧
        polyComputeAtPhysNeedGen A.allocPhys A.reallocPhys len ≤ pa ∧
        polyComputeAtSlotsCostGen A.allocSlots A.reallocSlots len ≤ sa⌝ ∗
      ptsTo coeffsPtr .full (gf16ListLeBytes p.coefficients) ∗ cpuInv ∗ A.Heap pa sa)
    (fun _ rs =>
      let len := p.coefficients.length
      ⌜(rs.getD 0 0#64).truncate 16 = (polyComputeAtVal p x).value⌝ ∗
      ptsTo coeffsPtr .full (gf16ListLeBytes p.coefficients) ∗ cpuInv ∗
      A.Heap (pa - polyComputeAtPhysCostGen A.allocPhys A.reallocPhys A.freeRefund len)
        (sa - polyComputeAtSlotsCostGen A.allocSlots A.reallocSlots len))

private def dmExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : AllocIface onExit pl ctx) (dqDec : Dfrac) (cpuInv : SepProp) : Arm64EnvCtx :=
  let e0 := (Arm64EnvCtx.empty (dmSymAddr pl) spqrPolyDecodedMsg_ccTable).withCall 0 1 dmShimSpec
  let e1 := e0.withCallFam 1 2 (fun (p : Nat × Nat) => dmAllocSpec A p.1 p.2)
  let e2 := e1.withCallFam 3 4 (fun (p : BitVec 64 × Nat × Nat × Nat) => dmDeallocSpec A p.1 p.2.1 p.2.2.1 p.2.2.2)
  let e3 := e2.withCallFam 5 6 (fun (p : BitVec 64 × BitVec 64 × List Pt × Nat × Nat) =>
    dmPrepSpec A dqDec cpuInv p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  let e4 := e3.withCallFam 6 6 (fun (p : Dfrac × List (BitVec 8)) => dmMemcpySpec p.1 p.2)
  let e5 := e4.withCallFam 7 7 (fun (p : Sigma fun pts : List Pt => BitVec 64 × BitVec 64 × Fin pts.length) =>
    dmCompSpec dqDec cpuInv p.2.1 p.2.2.1 p.1 p.2.2.2.val)
  e5.withCallFam 8 6 (fun (p : BitVec 64 × Poly × GF16 × Nat × Nat) =>
    dmEvalSpec A cpuInv p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)

private theorem dmExt_calls_shim {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : AllocIface onExit pl ctx) (dqDec : Dfrac) (cpuInv : SepProp) :
    (dmExt A dqDec cpuInv).calls 0 1 dmShimSpec := by
  dsimp only [dmExt, Arm64EnvCtx.withCallFam]
  exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Arm64EnvCtx.withCall_self _ _ _ _

private theorem dmExt_calls_alloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : AllocIface onExit pl ctx) (dqDec : Dfrac) (cpuInv : SepProp) (pa sa : Nat) :
    (dmExt A dqDec cpuInv).calls 1 2 (dmAllocSpec A pa sa) := by
  dsimp only [dmExt, Arm64EnvCtx.withCallFam]
  exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, (pa, sa), rfl⟩

private theorem dmExt_calls_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : AllocIface onExit pl ctx) (dqDec : Dfrac) (cpuInv : SepProp)
    (ptr : BitVec 64) (req pa sa : Nat) :
    (dmExt A dqDec cpuInv).calls 3 4 (dmDeallocSpec A ptr req pa sa) := by
  dsimp only [dmExt, Arm64EnvCtx.withCallFam]
  exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, (ptr, req, pa, sa), rfl⟩

private theorem dmExt_calls_prep {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : AllocIface onExit pl ctx) (dqDec : Dfrac) (cpuInv : SepProp)
    (outPtr ptsPtr : BitVec 64) (pts : List Pt) (pa sa : Nat) :
    (dmExt A dqDec cpuInv).calls 5 6 (dmPrepSpec A dqDec cpuInv outPtr ptsPtr pts pa sa) := by
  dsimp only [dmExt, Arm64EnvCtx.withCallFam]
  exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, (outPtr, ptsPtr, pts, pa, sa), rfl⟩

private theorem dmExt_calls_memcpy {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : AllocIface onExit pl ctx) (dqDec : Dfrac) (cpuInv : SepProp)
    (dq : Dfrac) (bs : List (BitVec 8)) :
    (dmExt A dqDec cpuInv).calls 6 6 (dmMemcpySpec dq bs) := by
  dsimp only [dmExt, Arm64EnvCtx.withCallFam]
  exact Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, (dq, bs), rfl⟩

private theorem dmExt_calls_comp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : AllocIface onExit pl ctx) (dqDec : Dfrac) (cpuInv : SepProp)
    (workPtr ptsPtr : BitVec 64) (pts : List Pt) (k : Nat) (hk : k < pts.length) :
    (dmExt A dqDec cpuInv).calls 7 7 (dmCompSpec dqDec cpuInv workPtr ptsPtr pts k) := by
  dsimp only [dmExt, Arm64EnvCtx.withCallFam]
  exact Or.inr <| Or.inl ⟨rfl, rfl, ⟨pts, workPtr, ptsPtr, ⟨k, hk⟩⟩, rfl⟩

private theorem dmExt_calls_eval {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : AllocIface onExit pl ctx) (dqDec : Dfrac) (cpuInv : SepProp)
    (coeffsPtr : BitVec 64) (p : Poly) (x : GF16) (pa sa : Nat) :
    (dmExt A dqDec cpuInv).calls 8 6 (dmEvalSpec A cpuInv coeffsPtr p x pa sa) := by
  dsimp only [dmExt, Arm64EnvCtx.withCallFam]
  exact Or.inl ⟨rfl, rfl, (coeffsPtr, p, x, pa, sa), rfl⟩

private theorem dmExtSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (D : SpqrDecodedMsgDeps onExit pl ctx) (dqDec : Dfrac)
    (prepSN compSN evalSN mcs : Nat) (cpuInv : SepProp)
    (hprep : ∀ outPtr ptsPtr pts pa sa,
      AbiCallOk onExit (pl.atomAddr polyLagrangePrepAtom.id) ctx
        (prepRawAbiSpec D.A outPtr ptsPtr dqDec pts pa sa prepSN cpuInv))
    (hcomp : ∀ workPtr ptsPtr pts k, k < pts.length →
      AbiCallOk onExit (pl.atomAddr polyLagrangeCompAtom.id) ctx
        (compStepAbiSpec workPtr ptsPtr dqDec pts k compSN cpuInv))
    (heval : ∀ coeffsPtr p x pa sa,
      AbiCallOk onExit (pl.atomAddr polyComputeAtAtom.id) ctx
        (evalStepAbiSpec D.A coeffsPtr p x pa sa evalSN cpuInv)) :
    Arm64ExtSound onExit ctx (dmExt D.A dqDec cpuInv)
      (dmStackOf D.A.allocStackNeed D.A.freeStackNeed prepSN compSN evalSN mcs) .sysv := by
  refine arm64ExtSound_withCallFam ?_ rfl rfl (fun p => ?_)
  · refine arm64ExtSound_withCallFam ?_ rfl rfl (fun p => ?_)
    · refine arm64ExtSound_withCallFam ?_ rfl rfl (fun p => ?_)
      · refine arm64ExtSound_withCallFam ?_ rfl rfl (fun p => ?_)
        · refine arm64ExtSound_withCallFam ?_ rfl rfl (fun p => ?_)
          · refine arm64ExtSound_withCallFam ?_ rfl rfl (fun p => ?_)
            · refine arm64ExtSound_withCall (arm64ExtSound_empty _ _ _) rfl rfl ?_
              exact FnSpecAt.ofAbiCallOk (nArgs := 0) (nRets := 0) (Nat.le_refl _)
                (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) D.shim_ok
            · exact FnSpecAt.ofAbiCallOk (nArgs := 2) (nRets := 1) (Nat.le_refl _)
                (fun rb => by
                  dsimp [aapcs64GprVals, unifiedRdlAllocSpec]
                  exact Entails.rfl)
                (fun rb rb' => by
                  dsimp [aapcs64GprVals, unifiedRdlAllocSpec]
                  exact Entails.rfl)
                (D.A.alloc_ok p.1 p.2)
          · exact FnSpecAt.ofAbiCallOk (nArgs := 3) (nRets := 0) (Nat.le_refl _)
              (fun rb => by
                dsimp [aapcs64GprVals, unifiedRdlDeallocNoRefundSpec]
                exact Entails.rfl)
              (fun _ _ => Entails.rfl)
              (D.A.dealloc_noRefund_ok p.1 p.2.1 p.2.2.1 p.2.2.2)
        · exact FnSpecAt.ofAbiCallOk (nArgs := 3) (nRets := 1) (Nat.le_refl _)
            (fun rb => by
              dsimp [aapcs64GprVals, prepRawAbiSpec]
              exact Entails.rfl)
            (fun _ _ => Entails.rfl)
            (hprep p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      · exact FnSpecAt.ofAbiCallOk (nArgs := 3) (nRets := 1) (Nat.le_refl _)
          (fun rb => by
            dsimp [aapcs64GprVals, memcpyUninitSpec]
            exact Entails.rfl)
          (fun rb rb' => by
            dsimp [aapcs64GprVals, memcpyUninitSpec]
            exact Entails.rfl)
          (D.memcpy_ok p.1 p.2)
    · exact FnSpecAt.ofAbiCallOk (nArgs := 5) (nRets := 0) (Nat.le_refl _)
        (fun rb => by
          dsimp [aapcs64GprVals, compStepAbiSpec]
          exact Entails.rfl)
        (fun _ _ => Entails.rfl)
        (hcomp p.2.1 p.2.2.1 p.1 p.2.2.2.val p.2.2.2.isLt)
  · exact FnSpecAt.ofAbiCallOk (nArgs := 3) (nRets := 1) (Nat.le_refl _)
      (fun rb => by
        dsimp [aapcs64GprVals, evalStepAbiSpec]
        exact Entails.rfl)
      (fun rb rb' => by
        dsimp [aapcs64GprVals, evalStepAbiSpec]
        exact Entails.rfl)
      (heval p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)

private def dmProg : MidProg :=
  MidProg.add MidProg.empty dmEntrySym
    { fn := dmL2Dead, cc := 0, abPred := FrameChunksAbLayout 720 spqrPolyDecodedMsg_hints.chunks }

private theorem dmLiveVeneers {pl : LinkPlacement} (hpl : SpqrPolyDecodedMsgPlacement pl) :
    emp ⊢ AtomLiveVeneersLoaded polyDecoderDecodedMsgAtom dmHintsDead pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_
  have hall := List.all_eq_true.mp dm_live_relocs_ok r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h | h <;> simp [h]
  simp only [hk, ↓reduceIte] at hall
  have hany : dmHintsDead.blocks.any (fun b =>
      !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rcases hlive with ⟨b, hb, hnd, hlo, hhi⟩
    exact List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hlo, hhi]⟩
  simp only [hany, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq] at hall
  exact hpl.ven_decoded_msg r.offset hall

private theorem dmLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (D : SpqrDecodedMsgDeps onExit pl ctx) (dqDec : Dfrac)
    (prepSN compSN evalSN mcs : Nat) (cpuInv : SepProp)
    (hpl : SpqrPolyDecodedMsgPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl)
    (hprep : ∀ outPtr ptsPtr pts pa sa,
      AbiCallOk onExit (pl.atomAddr polyLagrangePrepAtom.id) ctx
        (prepRawAbiSpec D.A outPtr ptsPtr dqDec pts pa sa prepSN cpuInv))
    (hcomp : ∀ workPtr ptsPtr pts k, k < pts.length →
      AbiCallOk onExit (pl.atomAddr polyLagrangeCompAtom.id) ctx
        (compStepAbiSpec workPtr ptsPtr dqDec pts k compSN cpuInv))
    (heval : ∀ coeffsPtr p x pa sa,
      AbiCallOk onExit (pl.atomAddr polyComputeAtAtom.id) ctx
        (evalStepAbiSpec D.A coeffsPtr p x pa sa evalSN cpuInv))
    (hmcs_alloc : D.A.allocStackNeed ≤ mcs) (hmcs_free : D.A.freeStackNeed ≤ mcs)
    (hmcs_prep : prepSN ≤ mcs) (hmcs_comp : compSN ≤ mcs) (hmcs_eval : evalSN ≤ mcs) :
    Arm64ProgLinked onExit ctx dmProg (dmExt D.A dqDec cpuInv)
      (dmStackOf D.A.allocStackNeed D.A.freeStackNeed prepSN compSN evalSN mcs) .sysv := by
  refine (arm64ProgLinked_empty (dmExtSound D dqDec prepSN compSN evalSN mcs cpuInv hprep hcomp heval)).add rfl ?_
  intro envCtx hSym _ hCc hCalls
  have hSym0 : (dmExt D.A dqDec cpuInv).symAddr = dmSymAddr pl := rfl
  rw [hSym0] at hCalls
  have hVen : ctx ⊢ AtomLiveVeneersLoaded polyDecoderDecodedMsgAtom dmHintsDead pl :=
    Entails.trans (Entails.of_eq (sepConj_emp ctx).symm)
      (Entails.trans (sepConj_mono_right _ (dmLiveVeneers hpl)) (AtomSep.sepConj_elim_right _ _))
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ spqrPolyDecodedMsg_cc.preservedLocs := by
    intro l hl
    simp only [Arm64Loc.aapcs64Preserved, spqrPolyDecodedMsg_cc, List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hLowerL1 :
      Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id) ctx envCtx
        spqrPolyDecodedMsg_cc (720 + mcs) .sysv
        (FrameChunksAbLayout 720 spqrPolyDecodedMsg_hints.chunks) dmL1Dead :=
    arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit polyDecoderDecodedMsgAtom pl ctx
      spqrPolyDecodedMsg_ccTable spqrPolyDecodedMsg_cc dmHintsDead dmL1Dead envCtx mcs
      (fun d => dmStackOf D.A.allocStackNeed D.A.freeStackNeed prepSN compSN evalSN mcs d.sym)
      rfl hPres dm_no_tls hcode hVen dm_atom_dead_ok
      (fun d hd => by
        simp only [dmHintsDead, markDeadHints, spqrPolyDecodedMsg_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [dmStackOf]; omega))
      (fun desc calleeCc sig spec hmem hcc_d hsig_d hcall_d => by
        simp only [dmHintsDead, markDeadHints, spqrPolyDecodedMsg_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨rfl, by simpa [dmSymAddr, LinkPlacement.resolveTarget] using hCalls 0 1 calleeCc sig spec hcc_d hsig_d hcall_d⟩
        · exact ⟨rfl, by simpa [dmSymAddr, LinkPlacement.resolveTarget] using hCalls 1 2 calleeCc sig spec hcc_d hsig_d hcall_d⟩
        · exact ⟨rfl, by simpa [dmSymAddr, spqrPolyDecodedMsg_hints] using hCalls 2 3 calleeCc sig spec hcc_d hsig_d hcall_d⟩
        · exact ⟨rfl, by simpa [dmSymAddr, LinkPlacement.resolveTarget] using hCalls 3 4 calleeCc sig spec hcc_d hsig_d hcall_d⟩
        · exact ⟨rfl, by simpa [dmSymAddr, spqrPolyDecodedMsg_hints] using hCalls 4 5 calleeCc sig spec hcc_d hsig_d hcall_d⟩
        · refine ⟨rfl, ?_⟩
          have hc := hCalls 5 6 calleeCc sig spec hcc_d hsig_d hcall_d
          dsimp only [dmSymAddr] at hc
          rw [LinkPlacement.resolveTarget_atom_zero]
          exact hc
        · exact ⟨rfl, by simpa [dmSymAddr, LinkPlacement.resolveTarget] using hCalls 6 6 calleeCc sig spec hcc_d hsig_d hcall_d⟩
        · refine ⟨rfl, ?_⟩
          have hc := hCalls 7 7 calleeCc sig spec hcc_d hsig_d hcall_d
          dsimp only [dmSymAddr] at hc
          rw [LinkPlacement.resolveTarget_atom_zero]
          exact hc
        · refine ⟨rfl, ?_⟩
          have hc := hCalls 8 6 calleeCc sig spec hcc_d hsig_d hcall_d
          dsimp only [dmSymAddr] at hc
          rw [LinkPlacement.resolveTarget_atom_zero]
          exact hc
        · exact ⟨rfl, by simpa [dmSymAddr, spqrPolyDecodedMsg_hints] using hCalls 9 8 calleeCc sig spec hcc_d hsig_d hcall_d⟩
        · exact ⟨rfl, by simpa [dmSymAddr, spqrPolyDecodedMsg_hints] using hCalls 10 7 calleeCc sig spec hcc_d hsig_d hcall_d⟩
        · exact ⟨rfl, by simpa [dmSymAddr, spqrPolyDecodedMsg_hints] using hCalls 13 5 calleeCc sig spec hcc_d hsig_d hcall_d⟩
        · exact ⟨rfl, by simpa [dmSymAddr, spqrPolyDecodedMsg_hints] using hCalls 15 5 calleeCc sig spec hcc_d hsig_d hcall_d⟩
        · exact ⟨rfl, by simpa [dmSymAddr, spqrPolyDecodedMsg_hints] using hCalls 18 5 calleeCc sig spec hcc_d hsig_d hcall_d⟩
        · exact ⟨rfl, by simpa [dmSymAddr, spqrPolyDecodedMsg_hints] using hCalls 20 5 calleeCc sig spec hcc_d hsig_d hcall_d⟩)
      (hDataRefs := fun _ h => nomatch h)
      (hSyms := fun desc hmem => by
        rw [hSym, hSym0]
        simp only [dmHintsDead, markDeadHints, spqrPolyDecodedMsg_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      (hGotRefs := fun _ h => nomatch h)
      (hIndCalls := fun _ _ _ _ h => nomatch h)
      (hTailTop := Or.inr (Or.inl (by decide +kernel)))
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp
      (by exact inferInstance : SepPersistent emp) dmL2Dead dmL1Dead :=
    ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased emp _ dmL1Dead
      ProofLib.V4.L2.L2Hints.default
      (by intro _ _ h; simp [ProofLib.V4.L2.L2Hints.default] at h)
      (by intro _ _ h; simp [ProofLib.V4.L2.rawTableLookup, ProofLib.V4.L2.L2Hints.default] at h)
  have hAllocEq : dmL2Dead.allocas = dmL1Dead.allocas :=
    (ProofLib.V4.L2.raiseFn_meta .erased dmL1Dead ProofLib.V4.L2.L2Hints.default).2.2
  have hLowerL2 :
      Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id) ctx envCtx
        spqrPolyDecodedMsg_cc (720 + mcs) .sysv
        (FrameChunksAbLayout 720 spqrPolyDecodedMsg_hints.chunks) dmL2Dead :=
    Arm64AbiLowerSoundTermNoTpidrWith.of_refines hAllocEq
      (Entails.trans (Entails.of_eq (sepConj_emp ctx).symm) (AtomSep.sepConj_elim_right _ _))
      hRef hLowerL1
  exact hLowerL2

/-! ## 3. `MidBlockCtx` & Pure / Separation-Logic Helpers -/

private abbrev dmCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (A : AllocIface onExit pl ctx) (dqDec : Dfrac) (cpuInv : SepProp)
    (tp : BitVec 64) (ab : AllocaId → BitVec 64) (post : List Val → SepProp) :
    MidBlockCtx arm64V4Arch .erased where
  prog := dmProg
  ext := dmExt A dqDec cpuInv
  cfg := { tlsBase := tp }
  onExit := fun o _ => onExit o
  fn := dmL2Dead
  ab := ab
  post := fun rv => post rv ∗ midAllocaRes arm64V4Arch.logic dmL2Dead.allocas ab
  tailPost := fun _ => ⌜False⌝

private theorem bv_add_ofNat_add (base : BitVec 64) (a b : Nat) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

private theorem ptsTo_pts_split_prefix (base : BitVec 64) (dq : Dfrac) (xs : List Pt) (k : Nat)
    (hk : k ≤ xs.length) (hbnd : 4 * xs.length ≤ 2 ^ 64) :
    ptsTo base dq (ptListLeBytes xs) =
      (ptsTo base dq (ptListLeBytes (xs.take k)) ∗
        ptsTo (base + BitVec.ofNat 64 (4 * k)) dq (ptListLeBytes (xs.drop k))) := by
  have hlen : (ptListLeBytes (xs.take k)).length = 4 * k := by
    rw [ptListLeBytes_length, List.length_take_of_le hk]; omega
  have htot : (ptListLeBytes (xs.take k)).length + (ptListLeBytes (xs.drop k)).length ≤ 2 ^ 64 := by
    rw [ptListLeBytes_length, ptListLeBytes_length, List.length_take_of_le hk, List.length_drop]; omega
  conv => lhs; rw [← List.take_append_drop k xs]
  rw [ptListLeBytes_append, ptsTo_append htot, hlen]

private theorem ptsTo_pt_at (base : BitVec 64) (dq : Dfrac) (xs : List Pt) (idx : Nat)
    (hlt : idx < xs.length) (hbnd : 4 * xs.length ≤ 2 ^ 64) :
    ptsTo base dq (ptListLeBytes xs) =
      (ptsTo base dq (ptListLeBytes (xs.take idx)) ∗
        ptsToU16 (base + BitVec.ofNat 64 (4 * idx)) dq (xs[idx]'hlt).x.value ∗
        ptsToU16 (base + BitVec.ofNat 64 (4 * idx) + 2#64) dq (xs[idx]'hlt).y.value ∗
        ptsTo (base + BitVec.ofNat 64 (4 * (idx + 1))) dq (ptListLeBytes (xs.drop (idx + 1)))) := by
  rw [ptsTo_pts_split_prefix base dq xs idx (by omega) hbnd]
  have hdrop : xs.drop idx = (xs[idx]'hlt) :: xs.drop (idx + 1) := List.drop_eq_getElem_cons hlt
  rw [hdrop, ptListLeBytes_cons]
  have h1 : (leBytes16 (xs[idx]'hlt).x.value ++ leBytes16 (xs[idx]'hlt).y.value).length = 4 := by
    simp [leBytes16]
  have h2 : (ptListLeBytes (xs.drop (idx + 1))).length = 4 * (xs.length - (idx + 1)) := by
    rw [ptListLeBytes_length, List.length_drop]; omega
  rw [ptsTo_append (by rw [h1, h2]; omega), h1, bv_add_ofNat_add,
    show 4 * idx + 4 = 4 * (idx + 1) by omega,
    ptsTo_append (by simp [leBytes16]), show (leBytes16 (xs[idx]'hlt).x.value).length = 2 by simp [leBytes16]]
  unfold ptsToU16; sep_perm

private theorem u16_be_bytes_eq (v : BitVec 16) :
    u16ToBeBytes v =
      [(BitVec.zeroExtend 32 v >>> 8).truncate 8, (BitVec.zeroExtend 32 v).truncate 8] := by
  unfold u16ToBeBytes
  have h1 : BitVec.setWidth 8 (v >>> 8) = (BitVec.zeroExtend 32 v >>> 8).truncate 8 := by bv_omega
  have h2 : BitVec.setWidth 8 v = (BitVec.zeroExtend 32 v).truncate 8 := by bv_omega
  rw [h1, h2]

private theorem lsr4_ofNat64 {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n) >>> 4 = BitVec.ofNat 64 (n / 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow, show 2 ^ 4 = 16 from rfl,
    Nat.mod_eq_of_lt (by omega)]

private theorem and15_ofNat64 {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n) &&& 15#64 = BitVec.ofNat 64 (n % 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (by omega : n % 16 < 2 ^ 64),
    show 15 % 2 ^ 64 = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

private theorem shl1_ofNat64 {n : Nat} (_hn : 2 * n < 2 ^ 64) :
    (BitVec.ofNat 64 n) <<< 1 = BitVec.ofNat 64 (2 * n) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]

private theorem shl2_ofNat64 {n : Nat} (_hn : 4 * n < 2 ^ 64) :
    (BitVec.ofNat 64 n) <<< 2 = BitVec.ofNat 64 (4 * n) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]

private theorem shl4_ofNat64 {n : Nat} (_hn : n * 16 < 2 ^ 64) :
    (BitVec.ofNat 64 n) <<< 4 = BitVec.ofNat 64 (n * 16) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

private theorem lsr1_ofNat64 {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n) >>> 1 = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow, show 2 ^ 1 = 2 from rfl,
    Nat.mod_eq_of_lt (by omega)]

private theorem and_isize_max_ofNat64 {n : Nat} (hn : n < 2 ^ 63) :
    BitVec.ofNat 64 n &&& 0x7fffffffffffffff#64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    show (0x7fffffffffffffff#64 : BitVec 64).toNat = 2 ^ 63 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hn]

private theorem extractLsb'_xor {w : Nat} (off len : Nat) (a b : BitVec w) :
    BitVec.extractLsb' off len (a ^^^ b) =
      BitVec.extractLsb' off len a ^^^ BitVec.extractLsb' off len b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem leBytes16_xor (a b : BitVec 16) :
    leBytes16 (a ^^^ b) = List.zipWith (· ^^^ ·) (leBytes16 a) (leBytes16 b) := by
  unfold Arm64.leBytes16; simp [extractLsb'_xor]

private theorem leBytes32_xor (a b : BitVec 32) :
    leBytes32 (a ^^^ b) = List.zipWith (· ^^^ ·) (leBytes32 a) (leBytes32 b) := by
  unfold Arm64.leBytes32; simp [extractLsb'_xor]

private theorem leBytes64_xor (a b : BitVec 64) :
    leBytes64 (a ^^^ b) = List.zipWith (· ^^^ ·) (leBytes64 a) (leBytes64 b) := by
  unfold Arm64.leBytes64; simp [extractLsb'_xor]

private theorem leBytes128_xor (a b : BitVec 128) :
    leBytes128 (a ^^^ b) = List.zipWith (· ^^^ ·) (leBytes128 a) (leBytes128 b) := by
  unfold Arm64.leBytes128
  rw [extractLsb'_xor, extractLsb'_xor, leBytes64_xor, leBytes64_xor, ← List.zipWith_append (by simp)]

private theorem gf16ListLeBytes_zipWith_add :
    ∀ (xs ys : List GF16), xs.length = ys.length →
      gf16ListLeBytes (List.zipWith GF16.add xs ys) =
        List.zipWith (· ^^^ ·) (gf16ListLeBytes xs) (gf16ListLeBytes ys)
  | [], [], _ => rfl
  | _ :: _, [], h | [], _ :: _, h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.zipWith_cons_cons, gf16ListLeBytes_cons, GF16.add]
    rw [leBytes16_xor, gf16ListLeBytes_zipWith_add xs ys (by simp at h; exact h),
      ← List.zipWith_append (by rfl)]

private theorem simd_xor32_gf16_eq (xs ys : List GF16) (hx16 : xs.length = 16) (hy16 : ys.length = 16) :
    leBytes128 (word128OfBytesLE (gf16ListLeBytes xs) 0 ^^^ word128OfBytesLE (gf16ListLeBytes ys) 0) ++
      leBytes128 (word128OfBytesLE (gf16ListLeBytes xs) 16 ^^^ word128OfBytesLE (gf16ListLeBytes ys) 16) =
      gf16ListLeBytes (List.zipWith GF16.add xs ys) := by
  have hlenX : (gf16ListLeBytes xs).length = 32 := by rw [gf16ListLeBytes_length, hx16]
  have hlenY : (gf16ListLeBytes ys).length = 32 := by rw [gf16ListLeBytes_length, hy16]
  rw [leBytes128_xor, leBytes128_xor,
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
    ← List.zipWith_append (by simp [hlenX, hlenY]),
    List.drop_zero, List.drop_zero, ← List.take_add, ← List.take_add,
    show 16 + 16 = 32 from rfl,
    List.take_of_length_le (by omega : (gf16ListLeBytes xs).length ≤ 32),
    List.take_of_length_le (by omega : (gf16ListLeBytes ys).length ≤ 32)]
  exact (gf16ListLeBytes_zipWith_add xs ys (by omega)).symm

private theorem zipWith_take_step {α β : Type} (f : α → β → α) (xs : List α) (ys : List β) (j s : Nat)
    (hlen : xs.length = ys.length) :
    List.zipWith f (xs.take j) (ys.take j) ++
      List.zipWith f ((xs.drop j).take s) ((ys.drop j).take s) ++ xs.drop (j + s) =
    List.zipWith f (xs.take (j + s)) (ys.take (j + s)) ++ xs.drop (j + s) := by
  rw [← List.zipWith_append (by simp [hlen]), ← List.take_add, ← List.take_add]

private theorem ptsTo_gf16_window (base : BitVec 64) (xs : List GF16) (j s : Nat)
    (hjs : j + s ≤ xs.length) (hbnd : 2 * xs.length ≤ 2 ^ 64) :
    ptsTo base .full (gf16ListLeBytes xs) =
      (ptsTo base .full (gf16ListLeBytes (xs.take j)) ∗
        ptsTo (base + BitVec.ofNat 64 (2 * j)) .full (gf16ListLeBytes ((xs.drop j).take s)) ∗
        ptsTo (base + BitVec.ofNat 64 (2 * (j + s))) .full (gf16ListLeBytes (xs.drop (j + s)))) := by
  have hsplit : xs = xs.take j ++ (((xs.drop j).take s) ++ xs.drop (j + s)) := by
    rw [← List.append_assoc, ← List.take_add, List.take_append_drop]
  have hl1 : (gf16ListLeBytes (xs.take j)).length = 2 * j := by
    rw [gf16ListLeBytes_length, List.length_take_of_le (by omega)]; omega
  have hl2 : (gf16ListLeBytes ((xs.drop j).take s)).length = 2 * s := by
    rw [gf16ListLeBytes_length, List.length_take_of_le (by simp; omega)]; omega
  have hl3 : (gf16ListLeBytes (xs.drop (j + s))).length = 2 * (xs.length - (j + s)) := by
    rw [gf16ListLeBytes_length, List.length_drop]; omega
  conv => lhs; rw [hsplit]
  rw [gf16ListLeBytes_append, gf16ListLeBytes_append,
    ptsTo_append (by rw [hl1, List.length_append, hl2, hl3]; omega), hl1,
    ptsTo_append (by rw [hl2, hl3]; omega), hl2, bv_add_ofNat_add,
    show 2 * j + 2 * s = 2 * (j + s) by omega]

private theorem ptsTo_gf16_at (base : BitVec 64) (xs : List GF16) (j : Nat)
    (hj : j < xs.length) (hbnd : 2 * xs.length ≤ 2 ^ 64) :
    ptsTo base .full (gf16ListLeBytes xs) =
      (ptsTo base .full (gf16ListLeBytes (xs.take j)) ∗
        ptsToU16 (base + BitVec.ofNat 64 (2 * j)) .full (xs[j]'hj).value ∗
        ptsTo (base + BitVec.ofNat 64 (2 * (j + 1))) .full (gf16ListLeBytes (xs.drop (j + 1)))) := by
  rw [ptsTo_gf16_window base xs j 1 (by omega) hbnd]
  have htake1 : (xs.drop j).take 1 = [xs[j]'hj] := by
    rw [List.drop_eq_getElem_cons hj]; rfl
  rw [htake1]; simp only [gf16ListLeBytes]; rfl

private theorem ptsTo_gf16_head_tail (base : BitVec 64) (w0 : GF16) (tail : List GF16)
    (hbnd : 2 * (tail.length + 1) ≤ 2 ^ 64) :
    ptsTo base .full (gf16ListLeBytes (w0 :: tail)) =
      (ptsToU16 base .full w0.value ∗ ptsTo (base + 2#64) .full (gf16ListLeBytes tail)) := by
  rw [gf16ListLeBytes_cons, ptsTo_append (by rw [gf16ListLeBytes_length]; change 2 + _ ≤ _; omega)]; rfl

private theorem ptsToU64_to_uninit (addr v : BitVec 64) :
    ptsToU64 addr .full v ⊢ |==> ptsToUninit addr 8 := by
  unfold ptsToU64
  exact AtomSep.IPM.ptsTo_to_uninit addr (leBytes64 v)

private theorem ptRefSliceOwn_to_uninit (base : BitVec 64) :
    ∀ (xs : List (BitVec 64 × Nat)),
      xs.length * 16 ≤ 2 ^ 64 → PtRefSliceOwn base xs ⊢ |==> ptsToUninit base (xs.length * 16)
  | [], _ => by simp [PtRefSliceOwn, ptsToUninit_zero]; exact bupd_intro _
  | (p, n) :: rest, hbnd => by
    simp only [PtRefSliceOwn, List.length_cons] at hbnd ⊢
    have hu1 := ptsToU64_to_uninit base p
    have hu2 := ptsToU64_to_uninit (base + 8#64) (BitVec.ofNat 64 n)
    have hrec := ptRefSliceOwn_to_uninit (base + 16#64) rest (by omega)
    refine Entails.trans (sepConj_mono hu1 (Entails.trans (sepConj_mono hu2 hrec) (bupd_sepConj _ _)))
      (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
    have ha1 : base + 8#64 = base + BitVec.ofNat 64 8 := rfl
    have ha2 : base + 16#64 = (base + BitVec.ofNat 64 8) + BitVec.ofNat 64 8 := by rw [bv_add_ofNat_add]
    rw [ha2, ← sepConj_assoc, ha1, ← ptsToUninit_add (by omega : 8 + 8 ≤ 2 ^ 64),
      show base + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = base + BitVec.ofNat 64 16 from by rw [bv_add_ofNat_add],
      ← ptsToUninit_add (by omega : 16 + rest.length * 16 ≤ 2 ^ 64),
      show 16 + rest.length * 16 = (rest.length + 1) * 16 by omega]
    exact Entails.rfl

private theorem ptsTo_u64_pair_to_ptsTo16 (p v1 v2 : BitVec 64) :
    (ptsToU64 p .full v1 ∗ ptsToU64 (p + 8#64) .full v2) =
      ptsTo p .full (leBytes64 v1 ++ leBytes64 v2) := by
  unfold ptsToU64
  rw [ptsTo_append (by simp [leBytes64]), show (leBytes64 v1).length = 8 by simp [leBytes64]]

private theorem word128_of_pair64 (v1 v2 : BitVec 64) :
    leBytes128 (word128OfBytesLE (leBytes64 v1 ++ leBytes64 v2) 0) = leBytes64 v1 ++ leBytes64 v2 := by
  have hlen : (leBytes64 v1 ++ leBytes64 v2).length = 16 := by simp [leBytes64]
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

private theorem umaddl_idx24 (idx : Nat) (h : idx < 16) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx)) *
      BitVec.zeroExtend 64 (BitVec.truncate 32 24#64) = BitVec.ofNat 64 (idx * 24) := by
  interval_cases idx <;> decide

private theorem mul24_idx (i : Nat) (h : i < 16) :
    BitVec.ofNat 64 i * 24#64 = BitVec.ofNat 64 (i * 24) := by
  interval_cases i <;> decide

private theorem mul24_add16_idx (i : Nat) (h : i < 16) :
    0x28#64 + BitVec.ofNat 64 i * 24#64 = BitVec.ofNat 64 ((i + 1) * 24 + 16) := by
  interval_cases i <;> decide

private theorem word128_take16 (bs : List (BitVec 8)) :
    word128OfBytesLE (bs.take 16) 0 = word128OfBytesLE bs 0 := by
  unfold word128OfBytesLE word64OfBytesLE word32OfBytesLE
  simp [List.getD_eq_getElem?_getD]

private theorem word128_drop16 (bs : List (BitVec 8)) :
    word128OfBytesLE (bs.drop 16) 0 = word128OfBytesLE bs 16 := by
  unfold word128OfBytesLE word64OfBytesLE word32OfBytesLE
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem init_optPolySlice_none {block : BitVec 64 → Nat → SepProp} (a0 : BitVec 64)
    (ha0_bnd : a0.toNat + 624 ≤ 2 ^ 64) :
    ∀ (k off : Nat), off + (k + 1) * 24 ≤ 624 →
      (ptsToU64 (a0 + BitVec.ofNat 64 off) .full vecNoneNicheWord ∗
        ptsToUninit (a0 + BitVec.ofNat 64 (off + 8)) 16 ∗
        OptPolySliceOwn block (a0 + BitVec.ofNat 64 (off + 24)) (List.replicate k none)) ⊢
      OptPolySliceOwn block (a0 + BitVec.ofNat 64 off) (List.replicate (k + 1) none) := by
  intro k off hoff
  rw [List.replicate_succ]; dsimp only [OptPolySliceOwn, OptPolyOwn]
  have hbnd : (a0 + BitVec.ofNat 64 off).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have ha8 : (a0 + BitVec.ofNat 64 off) + 8#64 = a0 + BitVec.ofNat 64 (off + 8) := by rw [bv_add_ofNat_add]
  have ha24 : (a0 + BitVec.ofNat 64 off) + 24#64 = a0 + BitVec.ofNat 64 (off + 24) := by rw [bv_add_ofNat_add]
  rw [ha8, ha24]
  exact Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left hbnd Entails.rfl)) (by sep_perm)

/-! ## 4. Exit, Drop, & Binary Search V5 Lemmas -/

private def v4BlockStartsWithAllocaLoad (blk : V4Block) : Bool :=
  match blk.ops with
  | .pure (.allocaAddr _ _) [] :: .load _ _ :: _ => true
  | _ => false

private theorem dmL2Dead_allocas : dmL2Dead.allocas = [{ size := 624, align := 16 }] :=
  (ProofLib.V4.L2.raiseFn_meta .erased dmL1Dead ProofLib.V4.L2.L2Hints.default).2.2

private theorem dmWpBlk_bupd_of_alloca_load {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {A : AllocIface onExit pl ctx} {dqDec : Dfrac} {cpuInv : SepProp}
    {tp : BitVec 64} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {bid : BlockId} {args : List Val} {P : SepProp} {blk : V4Block}
    (hBlk : dmL2Dead.blocks[bid]? = some blk)
    (hOk : v4BlockStartsWithAllocaLoad blk = true)
    (h : P ⊢ (dmCtx A dqDec cpuInv tp ab post).wpBlk bid args) :
    (|==> P) ⊢ (dmCtx A dqDec cpuInv tp ab post).wpBlk bid args := by
  refine Entails.trans (bupd_mono h) ?_
  dsimp only [MidBlockCtx.wpBlk]
  refine Entails.trans
    (bupd_mono (ProofLib.V4.wpBlockTerm_elim
      (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dmProg (dmExt A dqDec cpuInv) { tlsBase := tp } (fun o _ => onExit o)) ..))
    (Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold
      (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dmProg (dmExt A dqDec cpuInv) { tlsBase := tp } (fun o _ => onExit o)) ..))
  unfold v4BlockStartsWithAllocaLoad at hOk
  split at hOk
  · rename_i aid off w v rest hO
    dsimp only [ProofLib.V4.wpBlockStep]
    rw [hBlk]; dsimp only; rw [hO]
    dsimp only [ProofLib.Core.V5.progArch, ProofLib.Core.V5.midArch, ProofLib.Arm64.V4.arm64V4Arch,
      ProofLib.Arm64.V4.arm64EmitLeak,
      ProofLib.V4.wpOps, ProofLib.V4.wpOp, ProofLib.V4.evalCorePureOp, ProofLib.V4.envGetList]
    change (|==> (emp ∗ (emp ∗ ProofLib.V4.uninitBupd arm64V4Arch.logic _))) ⊢
      (emp ∗ (emp ∗ ProofLib.V4.uninitBupd arm64V4Arch.logic _))
    simp only [emp_sepConj]
    exact ProofLib.V4.uninitBupd_bupd arm64V4Arch.logic _
  · simp at hOk

private theorem dmWpBlk_materialize_of_alloca_load {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {A : AllocIface onExit pl ctx} {dqDec : Dfrac} {cpuInv : SepProp}
    {tp : BitVec 64} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {bid : BlockId} {args : List Val} {addr : BitVec 64} {len : Nat} {R : SepProp} {blk : V4Block}
    (hBlk : dmL2Dead.blocks[bid]? = some blk)
    (hOk : v4BlockStartsWithAllocaLoad blk = true)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ R) ⊢ (dmCtx A dqDec cpuInv tp ab post).wpBlk bid args) :
    (ptsToUninit addr len ∗ R) ⊢ (dmCtx A dqDec cpuInv tp ab post).wpBlk bid args := by
  dsimp only [MidBlockCtx.wpBlk] at h ⊢
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold
    (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dmProg (dmExt A dqDec cpuInv) { tlsBase := tp } (fun o _ => onExit o)) ..)
  unfold v4BlockStartsWithAllocaLoad at hOk
  split at hOk
  · rename_i aid off w v rest hO
    dsimp only [ProofLib.V4.wpBlockStep]
    rw [hBlk]; dsimp only; rw [hO]
    dsimp only [ProofLib.Core.V5.progArch, ProofLib.Core.V5.midArch, ProofLib.Arm64.V4.arm64V4Arch,
      ProofLib.Arm64.V4.arm64EmitLeak,
      ProofLib.V4.wpOps, ProofLib.V4.wpOp, ProofLib.V4.evalCorePureOp, ProofLib.V4.envGetList]
    change (ptsToUninit addr len ∗ R) ⊢ (emp ∗ (emp ∗ ProofLib.V4.uninitBupd arm64V4Arch.logic _))
    simp only [emp_sepConj]
    refine ProofLib.V4.uninitBupd_materialize arm64V4Arch.logic addr len R _ fun bs hbs => ?_
    have h' := Entails.trans (h bs hbs) (ProofLib.V4.wpBlockTerm_elim
      (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dmProg (dmExt A dqDec cpuInv) { tlsBase := tp } (fun o _ => onExit o)) ..)
    dsimp only [ProofLib.V4.wpBlockStep] at h'
    rw [hBlk] at h'; dsimp only at h'; rw [hO] at h'
    dsimp only [ProofLib.Core.V5.progArch, ProofLib.Core.V5.midArch, ProofLib.Arm64.V4.arm64V4Arch,
      ProofLib.Arm64.V4.arm64EmitLeak,
      ProofLib.V4.wpOps, ProofLib.V4.wpOp, ProofLib.V4.evalCorePureOp, ProofLib.V4.envGetList] at h'
    change (ptsTo addr .full bs ∗ R) ⊢ (emp ∗ (emp ∗ ProofLib.V4.uninitBupd arm64V4Arch.logic _)) at h'
    simp only [emp_sepConj] at h'
    exact h'
  · simp at hOk

private theorem v5_exit_from_14 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : AllocIface onExit pl ctx) (dqDec : Dfrac) (cpuInv : SepProp)
    (tp : BitVec 64) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (pvPtr : BitVec 64) (pa sa : Nat) (R : SepProp)
    (ha0_bnd : (ab 0).toNat + 624 ≤ 2 ^ 64) (hpv_ne : pvPtr ≠ 0#64)
    (hret : (A.Heap pa sa ∗ R) ⊢ post []) :
    (ptsToUninit (ab 0) 96 ∗
      ptsToU64 (ab 0 + 96#64) .full 16#64 ∗
      ptsToU64 (ab 0 + 104#64) .full pvPtr ∗
      ptsToUninit (ab 0 + 112#64) 512 ∗
      ptsToUninit pvPtr 256 ∗ A.Block pvPtr 256 ∗ A.Heap pa sa ∗ R) ⊢
    (dmCtx A dqDec cpuInv tp ab post).wpBlk 14 [.int .w64 16#64] := by
  prog_enter
  prog_steps_block
  have ha0_624 : (ptsToUninit (ab 0) 96 ∗
      ptsToU64 (ab 0 + 96#64) .full 16#64 ∗
      ptsToU64 (ab 0 + 104#64) .full pvPtr ∗
      ptsToUninit (ab 0 + 112#64) 512) ⊢ |==> ptsToUninit (ab 0) 624 := by
    refine Entails.trans (sepConj_mono_right _
      (Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _)
        (Entails.trans (sepConj_mono_left _ (ptsToU64_to_uninit _ _)) (bupd_frame_r _ _)))
        (bupd_sepConj _ _)))
      (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
    rw [← sepConj_assoc, ← sepConj_assoc,
      show ab 0 + 96#64 = ab 0 + BitVec.ofNat 64 96 from rfl, ← ptsToUninit_add (by decide : 96 + 8 ≤ 2 ^ 64),
      show ab 0 + 104#64 = ab 0 + BitVec.ofNat 64 104 from rfl, ← ptsToUninit_add (by decide : 104 + 8 ≤ 2 ^ 64),
      show ab 0 + 112#64 = ab 0 + BitVec.ofNat 64 112 from rfl, ← ptsToUninit_add (by decide : 112 + 512 ≤ 2 ^ 64)]
    exact Entails.rfl
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd
    (P := dmProg) (ext := dmExt A dqDec cpuInv) (cfg := { tlsBase := tp }) (onExit := onExit)
    (xs := [pvPtr, 16#64 <<< 4, BitVec.zeroExtend 64 8#32])
    (F := ptsToUninit (ab 0) 624 ∗ R) rfl
    (dmExt_calls_dealloc A dqDec cpuInv pvPtr 256 pa sa) rfl rfl ?_ ?_
  · refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ ha0_624) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
    dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
    refine Entails.trans (pure_sepConj_intro_left (show pvPtr = pvPtr ∧ pvPtr ≠ 0#64 from ⟨rfl, hpv_ne⟩) Entails.rfl) ?_
    sep_perm
  · prog_steps_block
    dsimp only [ProofLib.Core.V5.midAllocaRes, ProofLib.Core.V5.midAllocaResAux]
    refine Entails.trans (by sep_perm) (sepConj_mono hret ?_)
    change ptsToUninit (ab 0) 624 ⊢ (⌜(ab 0).toNat + 624 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 624 ∗ emp)
    rw [sepConj_emp]
    exact pure_sepConj_intro_left ha0_bnd Entails.rfl

private theorem v5_drop_poly_slot {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : AllocIface onExit pl ctx) (dqDec : Dfrac) (cpuInv : SepProp)
    (tp : BitVec 64) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (bidChk bidFree bidNext off pa sa : Nat) (R : SepProp) {blkNext : V4Block}
    (hchk : dmL2Dead.blocks[bidChk]? = some {
      params := [],
      ops := [
        .pure (.allocaAddr 0 off) [],
        .load .w64 0,
        .pure (.const .w64 1#64) [],
        .pure (.cmp .slt .w64) [1, 0]
      ],
      term := .condBr 0 bidNext [] bidFree [2] })
    (hfree : dmL2Dead.blocks[bidFree]? = some {
      params := [.int .w64],
      ops := [
        .pure (.allocaAddr 0 (off + 8)) [],
        .load .w64 0,
        .pure (.const .w64 1#64) [],
        .pure (.bin .shl .w64) [3, 0],
        .pure (.const .w32 2#32) [],
        .pure (.const .w64 2#64) [],
        .call 3 4 [4, 2, 0]
      ],
      term := .br bidNext [] })
    (hnextBlk : dmL2Dead.blocks[bidNext]? = some blkNext)
    (hnext : v4BlockStartsWithAllocaLoad blkNext = true)
    (hcont : (ptsToUninit (ab 0 + BitVec.ofNat 64 off) 24 ∗ A.Heap pa sa ∗ R) ⊢
      (dmCtx A dqDec cpuInv tp ab post).wpBlk bidNext []) :
    (OptPolySlotReady A.Block (ab 0 + BitVec.ofNat 64 off) ∗ A.Heap pa sa ∗ R) ⊢
    (dmCtx A dqDec cpuInv tp ab post).wpBlk bidChk [] := by
  let a0 := ab 0
  unfold OptPolySlotReady
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro capW
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro ⟨_, hcase⟩
  dsimp only [MidBlockCtx.wpBlk]
  rcases hcase with ⟨hcap0, hslt_t⟩ | ⟨hcap_pos, h2cap, hcapW, hslt_f, hbuf_ne⟩
  · subst hcap0; simp only [↓reduceIte]
    refine ProofLib.V4.Tactics.wpBlockTerm_enter_erased
      (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dmProg (dmExt A dqDec cpuInv) { tlsBase := tp } (fun o _ => onExit o))
      hchk ?_
    prog_steps_block
    rw [hslt_t]; simp only [↓reduceIte]
    have hjoin : (ptsToU64 (a0 + BitVec.ofNat 64 off) .full capW ∗
        ptsToUninit (a0 + BitVec.ofNat 64 off + 8#64) 16) ⊢
        |==> ptsToUninit (a0 + BitVec.ofNat 64 off) 24 := by
      refine Entails.trans (sepConj_mono_left _ (ptsToU64_to_uninit _ _))
        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
      rw [show a0 + BitVec.ofNat 64 off + 8#64 = (a0 + BitVec.ofNat 64 off) + BitVec.ofNat 64 8 from rfl,
        ← ptsToUninit_add (by decide : 8 + 16 ≤ 2 ^ 64)]
      exact Entails.rfl
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ hjoin) (Entails.trans (bupd_frame_r _ _)
        (dmWpBlk_bupd_of_alloca_load hnextBlk hnext hcont)))
  · have hcap_ne : cap ≠ 0 := by omega
    simp only [hcap_ne, ↓reduceIte]
    refine ProofLib.V4.Tactics.wpBlockTerm_enter_erased
      (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dmProg (dmExt A dqDec cpuInv) { tlsBase := tp } (fun o _ => onExit o))
      hchk ?_
    prog_steps_block
    rw [hslt_f]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine ProofLib.V4.Tactics.wpBlockTerm_enter_erased
      (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dmProg (dmExt A dqDec cpuInv) { tlsBase := tp } (fun o _ => onExit o))
      hfree ?_
    have haddr8 : a0 + BitVec.ofNat 64 (off + 8) = (a0 + BitVec.ofNat 64 off) + 8#64 := by
      rw [bv_add_ofNat_add]
    rw [← haddr8]
    prog_steps_block
    rw [show BitVec.ofInt 64 ((off : Int) + 8) = BitVec.ofNat 64 (off + 8) by
      change BitVec.ofInt 64 ((off + 8 : Nat) : Int) = _; exact BitVec.ofInt_natCast 64 _]
    prog_steps_block
    have hshl : capW <<< 1 = BitVec.ofNat 64 (cap * 2) := by
      rw [hcapW, shl1_ofNat64 (by omega), Nat.mul_comm]
    rw [hshl]
    prog_ext_call! (dmExt_calls_dealloc A dqDec cpuInv bufPtr (cap * 2) pa sa) => _
    prog_steps_block
    have hjoin : (ptsToU64 (a0 + BitVec.ofNat 64 off) .full capW ∗
        ptsToU64 (a0 + BitVec.ofNat 64 (off + 8)) .full bufPtr ∗
        ptsToUninit (a0 + BitVec.ofNat 64 off + 16#64) 8) ⊢
        |==> ptsToUninit (a0 + BitVec.ofNat 64 off) 24 := by
      refine Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _)
        (Entails.trans (sepConj_mono_left _ (ptsToU64_to_uninit _ _)) (bupd_frame_r _ _)))
        (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
      rw [haddr8, ← sepConj_assoc,
        show a0 + BitVec.ofNat 64 off + 8#64 = (a0 + BitVec.ofNat 64 off) + BitVec.ofNat 64 8 from rfl,
        ← ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64),
        show a0 + BitVec.ofNat 64 off + 16#64 = (a0 + BitVec.ofNat 64 off) + BitVec.ofNat 64 16 from rfl,
        ← ptsToUninit_add (by decide : 16 + 8 ≤ 2 ^ 64)]
      exact Entails.rfl
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ hjoin) (Entails.trans (bupd_frame_r _ _)
        (dmWpBlk_bupd_of_alloca_load hnextBlk hnext hcont)))

private theorem v5_exit_from_73 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : AllocIface onExit pl ctx) (dqDec : Dfrac) (cpuInv : SepProp)
    (tp : BitVec 64) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (pvPtr : BitVec 64) (pa sa : Nat) (R : SepProp)
    (ha0_bnd : (ab 0).toNat + 624 ≤ 2 ^ 64) (hpv_ne : pvPtr ≠ 0#64)
    (hret : (A.Heap pa sa ∗ R) ⊢ post []) :
    (ptsToUninit (ab 0) 96 ∗
      ptsToU64 (ab 0 + 96#64) .full 16#64 ∗
      ptsToU64 (ab 0 + 104#64) .full pvPtr ∗
      ptsToUninit (ab 0 + 112#64) 32 ∗
      OptPolySlotReady A.Block (ab 0 + 144#64) ∗
      OptPolySlotReady A.Block (ab 0 + 168#64) ∗
      OptPolySlotReady A.Block (ab 0 + 192#64) ∗
      OptPolySlotReady A.Block (ab 0 + 216#64) ∗
      OptPolySlotReady A.Block (ab 0 + 240#64) ∗
      OptPolySlotReady A.Block (ab 0 + 264#64) ∗
      OptPolySlotReady A.Block (ab 0 + 288#64) ∗
      OptPolySlotReady A.Block (ab 0 + 312#64) ∗
      OptPolySlotReady A.Block (ab 0 + 336#64) ∗
      OptPolySlotReady A.Block (ab 0 + 360#64) ∗
      OptPolySlotReady A.Block (ab 0 + 384#64) ∗
      OptPolySlotReady A.Block (ab 0 + 408#64) ∗
      OptPolySlotReady A.Block (ab 0 + 432#64) ∗
      OptPolySlotReady A.Block (ab 0 + 456#64) ∗
      OptPolySlotReady A.Block (ab 0 + 480#64) ∗
      ptsToUninit (ab 0 + 504#64) 120 ∗
      ptsToUninit pvPtr 256 ∗ A.Block pvPtr 256 ∗ A.Heap pa sa ∗ R) ⊢
    (dmCtx A dqDec cpuInv tp ab post).wpBlk 73 [] := by
  refine Entails.trans (by sep_perm) (v5_drop_poly_slot A dqDec cpuInv tp ab post 73 74 75 144 pa sa _ (dm_blk_eq% 73) (dm_blk_eq% 74) (dm_blk_eq% 75) rfl ?_)
  refine Entails.trans (by sep_perm) (v5_drop_poly_slot A dqDec cpuInv tp ab post 75 76 77 168 pa sa _ (dm_blk_eq% 75) (dm_blk_eq% 76) (dm_blk_eq% 77) rfl ?_)
  refine Entails.trans (by sep_perm) (v5_drop_poly_slot A dqDec cpuInv tp ab post 77 78 79 192 pa sa _ (dm_blk_eq% 77) (dm_blk_eq% 78) (dm_blk_eq% 79) rfl ?_)
  refine Entails.trans (by sep_perm) (v5_drop_poly_slot A dqDec cpuInv tp ab post 79 80 81 216 pa sa _ (dm_blk_eq% 79) (dm_blk_eq% 80) (dm_blk_eq% 81) rfl ?_)
  refine Entails.trans (by sep_perm) (v5_drop_poly_slot A dqDec cpuInv tp ab post 81 82 83 240 pa sa _ (dm_blk_eq% 81) (dm_blk_eq% 82) (dm_blk_eq% 83) rfl ?_)
  refine Entails.trans (by sep_perm) (v5_drop_poly_slot A dqDec cpuInv tp ab post 83 84 85 264 pa sa _ (dm_blk_eq% 83) (dm_blk_eq% 84) (dm_blk_eq% 85) rfl ?_)
  refine Entails.trans (by sep_perm) (v5_drop_poly_slot A dqDec cpuInv tp ab post 85 86 87 288 pa sa _ (dm_blk_eq% 85) (dm_blk_eq% 86) (dm_blk_eq% 87) rfl ?_)
  refine Entails.trans (by sep_perm) (v5_drop_poly_slot A dqDec cpuInv tp ab post 87 88 89 312 pa sa _ (dm_blk_eq% 87) (dm_blk_eq% 88) (dm_blk_eq% 89) rfl ?_)
  refine Entails.trans (by sep_perm) (v5_drop_poly_slot A dqDec cpuInv tp ab post 89 90 91 336 pa sa _ (dm_blk_eq% 89) (dm_blk_eq% 90) (dm_blk_eq% 91) rfl ?_)
  refine Entails.trans (by sep_perm) (v5_drop_poly_slot A dqDec cpuInv tp ab post 91 92 93 360 pa sa _ (dm_blk_eq% 91) (dm_blk_eq% 92) (dm_blk_eq% 93) rfl ?_)
  refine Entails.trans (by sep_perm) (v5_drop_poly_slot A dqDec cpuInv tp ab post 93 94 95 384 pa sa _ (dm_blk_eq% 93) (dm_blk_eq% 94) (dm_blk_eq% 95) rfl ?_)
  refine Entails.trans (by sep_perm) (v5_drop_poly_slot A dqDec cpuInv tp ab post 95 96 97 408 pa sa _ (dm_blk_eq% 95) (dm_blk_eq% 96) (dm_blk_eq% 97) rfl ?_)
  refine Entails.trans (by sep_perm) (v5_drop_poly_slot A dqDec cpuInv tp ab post 97 98 99 432 pa sa _ (dm_blk_eq% 97) (dm_blk_eq% 98) (dm_blk_eq% 99) rfl ?_)
  refine Entails.trans (by sep_perm) (v5_drop_poly_slot A dqDec cpuInv tp ab post 99 100 101 456 pa sa _ (dm_blk_eq% 99) (dm_blk_eq% 100) (dm_blk_eq% 101) rfl ?_)
  refine Entails.trans (by sep_perm) (v5_drop_poly_slot A dqDec cpuInv tp ab post 101 102 103 480 pa sa _ (dm_blk_eq% 101) (dm_blk_eq% 102) (dm_blk_eq% 103) rfl ?_)
  prog_enter
  prog_steps_block
  have h512 :
      (ptsToUninit (ab 0 + 112#64) 32 ∗
       ptsToUninit (ab 0 + 144#64) 24 ∗ ptsToUninit (ab 0 + 168#64) 24 ∗
       ptsToUninit (ab 0 + 192#64) 24 ∗ ptsToUninit (ab 0 + 216#64) 24 ∗
       ptsToUninit (ab 0 + 240#64) 24 ∗ ptsToUninit (ab 0 + 264#64) 24 ∗
       ptsToUninit (ab 0 + 288#64) 24 ∗ ptsToUninit (ab 0 + 312#64) 24 ∗
       ptsToUninit (ab 0 + 336#64) 24 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
       ptsToUninit (ab 0 + 384#64) 24 ∗ ptsToUninit (ab 0 + 408#64) 24 ∗
       ptsToUninit (ab 0 + 432#64) 24 ∗ ptsToUninit (ab 0 + 456#64) 24 ∗
       ptsToUninit (ab 0 + 480#64) 24 ∗ ptsToUninit (ab 0 + 504#64) 120) =
      ptsToUninit (ab 0 + 112#64) 512 := by
    have hm : ∀ (n m : Nat), n + m ≤ 2 ^ 64 →
        (ptsToUninit (ab 0 + 112#64) n ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 (112 + n)) m) =
        ptsToUninit (ab 0 + 112#64) (n + m) := by
      intro n m hnm
      rw [show ab 0 + BitVec.ofNat 64 (112 + n) = (ab 0 + 112#64) + BitVec.ofNat 64 n from by rw [bv_add_ofNat_add],
        ptsToUninit_add hnm]
    repeat (rw [← sepConj_assoc])
    rw [hm 32 24 (by decide), hm 56 24 (by decide), hm 80 24 (by decide), hm 104 24 (by decide),
      hm 128 24 (by decide), hm 152 24 (by decide), hm 176 24 (by decide), hm 200 24 (by decide),
      hm 224 24 (by decide), hm 248 24 (by decide), hm 272 24 (by decide), hm 296 24 (by decide),
      hm 320 24 (by decide), hm 344 24 (by decide), hm 368 24 (by decide), hm 392 120 (by decide)]
  refine Entails.trans ?_ (v5_exit_from_14 A dqDec cpuInv tp ab post pvPtr pa sa R ha0_bnd hpv_ne hret)
  rw [← h512]; sep_perm

private theorem v5_exit_none_from_13 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : AllocIface onExit pl ctx) (dqDec : Dfrac) (cpuInv : SepProp)
    (tp : BitVec 64) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (sretPtr pvPtr : BitVec 64) (ptsNeeded : Nat) (refs : List (BitVec 64 × Nat))
    (pa sa : Nat) (R : SepProp)
    (ha0_bnd : (ab 0).toNat + 624 ≤ 2 ^ 64)
    (hsret_bnd : sretPtr.toNat + 24 ≤ 2 ^ 64) (hpv_ne : pvPtr ≠ 0#64) (hrefs : refs.length ≤ 16)
    (hret : (SpqrOptByteVecOwn A.Block sretPtr .full none ∗ A.Heap pa sa ∗ R) ⊢ post []) :
    (ptsToUninit (ab 0) 64 ∗
      ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 ptsNeeded) ∗
      ptsToUninit (ab 0 + 72#64) 16 ∗
      ptsToU64 (ab 0 + 88#64) .full sretPtr ∗
      ptsToU64 (ab 0 + 96#64) .full 16#64 ∗
      ptsToU64 (ab 0 + 104#64) .full pvPtr ∗
      ptsToU64 (ab 0 + 112#64) .full (BitVec.ofNat 64 refs.length) ∗
      ptsToUninit (ab 0 + 120#64) 504 ∗
      ptsToUninit sretPtr 24 ∗
      PtRefSliceOwn pvPtr refs ∗
      ptsToUninit (pvPtr + BitVec.ofNat 64 (refs.length * 16)) ((16 - refs.length) * 16) ∗
      A.Block pvPtr 256 ∗ A.Heap pa sa ∗ R) ⊢
    (dmCtx A dqDec cpuInv tp ab post).wpBlk 13 [] := by
  let a0 := ab 0
  have hsret24 : ptsToUninit sretPtr 24 = (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 16) := by
    rw [show sretPtr + 8#64 = sretPtr + BitVec.ofNat 64 8 from rfl, ← ptsToUninit_add (by decide : 8 + 16 ≤ 2 ^ 64)]
  rw [hsret24]
  refine Entails.trans (by sep_perm)
    (dmWpBlk_materialize_of_alloca_load (bid := 13) (addr := sretPtr + 8#64) (len := 16) (dm_blk_eq% 13) rfl ?_)
  intro tail htail
  prog_enter
  prog_steps_block
  have hnone : (ptsToU64 sretPtr .full 0xffffffffffffffff#64 ∗ ptsTo (sretPtr + 8#64) .full tail) ⊢
      SpqrOptByteVecOwn A.Block sretPtr .full none := by
    unfold SpqrOptByteVecOwn
    refine Entails.trans ?_ (sepExists_intro _ tail)
    refine pure_sepConj_intro_left ⟨hsret_bnd, htail⟩ ?_
    rw [show (0xffffffffffffffff#64 : BitVec 64) = vecNoneNicheWord by decide]; exact Entails.rfl
  have hpv_u : (PtRefSliceOwn pvPtr refs ∗
      ptsToUninit (pvPtr + BitVec.ofNat 64 (refs.length * 16)) ((16 - refs.length) * 16)) ⊢
      |==> ptsToUninit pvPtr 256 := by
    refine Entails.trans (sepConj_mono_left _ (ptRefSliceOwn_to_uninit pvPtr refs (by omega)))
      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    rw [← ptsToUninit_add (by omega : refs.length * 16 + (16 - refs.length) * 16 ≤ 2 ^ 64),
      show refs.length * 16 + (16 - refs.length) * 16 = 256 by omega]; exact Entails.rfl
  have ha0_lo : (ptsToUninit a0 64 ∗ ptsToU64 (a0 + 64#64) .full (BitVec.ofNat 64 ptsNeeded) ∗
      ptsToUninit (a0 + 72#64) 16 ∗ ptsToU64 (a0 + 88#64) .full sretPtr) ⊢
      |==> ptsToUninit a0 96 := by
    refine Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _)
      (Entails.trans (sepConj_mono_right _ (ptsToU64_to_uninit _ _)) (bupd_frame_l _ _))) (bupd_sepConj _ _)))
      (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
    rw [← sepConj_assoc, ← sepConj_assoc,
      show a0 + 64#64 = a0 + BitVec.ofNat 64 64 from rfl, ← ptsToUninit_add (by decide : 64 + 8 ≤ 2 ^ 64),
      show a0 + 72#64 = a0 + BitVec.ofNat 64 72 from rfl, ← ptsToUninit_add (by decide : 72 + 16 ≤ 2 ^ 64),
      show a0 + 88#64 = a0 + BitVec.ofNat 64 88 from rfl, ← ptsToUninit_add (by decide : 88 + 8 ≤ 2 ^ 64)]
    exact Entails.rfl
  have ha0_hi : (ptsToU64 (a0 + 112#64) .full (BitVec.ofNat 64 refs.length) ∗ ptsToUninit (a0 + 120#64) 504) ⊢
      |==> ptsToUninit (a0 + 112#64) 512 := by
    refine Entails.trans (sepConj_mono_left _ (ptsToU64_to_uninit _ _))
      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    rw [show a0 + 120#64 = (a0 + 112#64) + BitVec.ofNat 64 8 from by rw [BitVec.add_assoc]; rfl,
      ← ptsToUninit_add (by decide : 8 + 504 ≤ 2 ^ 64)]; exact Entails.rfl
  have hmerge :
      ((ptsToUninit a0 64 ∗ ptsToU64 (a0 + 64#64) .full (BitVec.ofNat 64 ptsNeeded) ∗
          ptsToUninit (a0 + 72#64) 16 ∗ ptsToU64 (a0 + 88#64) .full sretPtr) ∗
       (ptsToU64 (a0 + 112#64) .full (BitVec.ofNat 64 refs.length) ∗ ptsToUninit (a0 + 120#64) 504) ∗
       (PtRefSliceOwn pvPtr refs ∗
          ptsToUninit (pvPtr + BitVec.ofNat 64 (refs.length * 16)) ((16 - refs.length) * 16)) ∗
       (ptsToU64 sretPtr .full 0xffffffffffffffff#64 ∗ ptsTo (sretPtr + 8#64) .full tail)) ⊢
      |==> (ptsToUninit a0 96 ∗ ptsToUninit (a0 + 112#64) 512 ∗ ptsToUninit pvPtr 256 ∗
            SpqrOptByteVecOwn A.Block sretPtr .full none) := by
    refine Entails.trans (sepConj_mono ha0_lo
      (Entails.trans (sepConj_mono ha0_hi
        (Entails.trans (sepConj_mono hpv_u hnone) (bupd_frame_r _ _))) (bupd_sepConj _ _)))
      (bupd_sepConj _ _)
  refine Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono_left _ hmerge) (Entails.trans (bupd_frame_r _ _)
      (dmWpBlk_bupd_of_alloca_load (bid := 14) (dm_blk_eq% 14) rfl ?_)))
  exact Entails.trans (by sep_perm)
    (v5_exit_from_14 A dqDec cpuInv tp ab post pvPtr pa sa
      (SpqrOptByteVecOwn A.Block sretPtr .full none ∗ R) ha0_bnd hpv_ne
      (Entails.trans (by sep_perm) hret))

private theorem v5_bsearch_from_29 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : AllocIface onExit pl ctx) (dqDec : Dfrac) (cpuInv : SepProp)
    (tp : BitVec 64) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (vecPtr : BitVec 64) (vec : List Pt) (targetW : BitVec 64) (targetX : BitVec 16)
    (p1 p2 p3 p4 p5 p6 p7 p8 p9 : BitVec 64) (R : SepProp)
    (htrunc16 : targetW.truncate 16 = targetX)
    (hne : 2 ≤ vec.length) (h4len : 4 * vec.length < 2 ^ 64)
    (hcont :
      let bIdx := hwBisectLoop vec targetX 0 vec.length
      (ptsTo vecPtr dqDec (ptListLeBytes vec) ∗ R) ⊢
        (dmCtx A dqDec cpuInv tp ab post).wpBlk 32
          [.int .w64 (vecPtr + BitVec.ofNat 64 (4 * bIdx)),
           .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4, .int .w64 p5,
           .int .w64 p6, .int .w64 p7, .int .w64 p8, .int .w64 p9,
           .int .w64 targetW]) :
    (ptsTo vecPtr dqDec (ptListLeBytes vec) ∗ R) ⊢
    (dmCtx A dqDec cpuInv tp ab post).wpBlk 29
      [.int .w64 vecPtr,
       .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4, .int .w64 p5,
       .int .w64 p6, .int .w64 p7, .int .w64 p8, .int .w64 p9,
       .int .w64 targetW,
       .int .w64 (BitVec.ofNat 64 vec.length)] := by
  suffices hloop : ∀ (sz base : Nat),
      2 ≤ sz → base + sz ≤ vec.length →
      (let bIdx := hwBisectLoop vec targetX base sz
       (ptsTo vecPtr dqDec (ptListLeBytes vec) ∗ R) ⊢
         (dmCtx A dqDec cpuInv tp ab post).wpBlk 32
           [.int .w64 (vecPtr + BitVec.ofNat 64 (4 * bIdx)),
            .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4, .int .w64 p5,
            .int .w64 p6, .int .w64 p7, .int .w64 p8, .int .w64 p9,
            .int .w64 targetW]) →
      (ptsTo vecPtr dqDec (ptListLeBytes vec) ∗ R) ⊢
        (dmCtx A dqDec cpuInv tp ab post).wpBlk 30
          [.int .w64 vecPtr,
           .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4, .int .w64 p5,
           .int .w64 p6, .int .w64 p7, .int .w64 p8, .int .w64 p9,
           .int .w64 targetW,
           .int .w64 (BitVec.ofNat 64 sz),
           .int .w64 (BitVec.ofNat 64 base)] by
    prog_enter
    prog_steps_block
    exact hloop vec.length 0 hne (by omega) hcont
  intro sz
  induction sz using Nat.strongRecOn with
  | ind sz ih =>
    intro base hsz2 hle hfin
    set half := sz / 2
    set mid := base + half
    set rest := sz - half
    have hmid_lt : mid < vec.length := by omega
    have hlsr : (BitVec.ofNat 64 sz) >>> 1 = BitVec.ofNat 64 half := lsr1_ofNat64 (by omega)
    have hmid_bv : BitVec.ofNat 64 half + BitVec.ofNat 64 base = BitVec.ofNat 64 mid := by
      rw [← BitVec.ofNat_add, Nat.add_comm]
    have hrest_bv : BitVec.ofNat 64 sz - BitVec.ofNat 64 half = BitVec.ofNat 64 rest := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : sz < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : half < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : rest < 2 ^ 64)]
      omega
    have hsplit := ptsTo_pt_at vecPtr dqDec vec mid hmid_lt (by omega)
    prog_enter
    rw [hsplit]
    prog_steps_block
    simp only [hlsr, hmid_bv, hrest_bv, htrunc16]
    set ptX := (vec[mid]'hmid_lt).x.value
    have hcmp_eq :
        BitVec.ult (BitVec.zeroExtend 32 targetX) (BitVec.zeroExtend 32 ptX) =
        decide (targetX.toNat < ptX.toNat) := by
      simp only [BitVec.ult, BitVec.zeroExtend, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by have := targetX.isLt; omega : targetX.toNat < 2 ^ 32),
        Nat.mod_eq_of_lt (by have := ptX.isLt; omega : ptX.toNat < 2 ^ 32)]
    let newBase := if targetX.toNat < ptX.toNat then base else mid
    have hnewBase_eq :
        (if BitVec.ult (BitVec.zeroExtend 32 targetX) (BitVec.zeroExtend 32 ptX) = true
         then BitVec.ofNat 64 base else BitVec.ofNat 64 mid) = BitVec.ofNat 64 newBase := by
      rw [hcmp_eq]; dsimp only [newBase]
      by_cases h : targetX.toNat < ptX.toNat <;> simp [h]
    have hbisect_step : hwBisectLoop vec targetX base sz =
        hwBisectLoop vec targetX newBase rest := by
      conv => lhs; unfold hwBisectLoop
      simp only [show 1 < sz by omega, ↓reduceDIte]
      have hget : (vec.getD (base + sz / 2) default).x.value = ptX := by
        simp [ptX, mid, half, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmid_lt]
      rw [hget]
    have hrest_gt1 : BitVec.ult 1#64 (BitVec.ofNat 64 rest) = decide (1 < rest) := by
      simp only [BitVec.ult, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : rest < 2 ^ 64)]
    rw [← hsplit, hnewBase_eq]
    prog_branch
    · rename_i hgt1
      have hrest_ge2 : 2 ≤ rest := by
        rw [hrest_gt1] at hgt1; exact of_decide_eq_true hgt1
      rw [hbisect_step] at hfin
      exact ih rest (by omega) newBase hrest_ge2 (by dsimp only [newBase]; split <;> omega) hfin
    · rename_i hgt1
      have hrest1 : rest = 1 := by
        rw [hrest_gt1] at hgt1
        have hnot : ¬ (1 < rest) := by intro h; exact hgt1 (decide_eq_true h)
        omega
      have hbisect_fin : hwBisectLoop vec targetX base sz = newBase := by
        rw [hbisect_step, hrest1]; unfold hwBisectLoop; simp
      rw [hbisect_fin] at hfin
      prog_enter
      prog_steps_block
      have hshl_fin : (BitVec.ofNat 64 newBase) <<< 2 = BitVec.ofNat 64 (4 * newBase) :=
        shl2_ofNat64 (by dsimp only [newBase]; split <;> omega)
      simpa only [hshl_fin] using hfin

/-! ## 5. Point-Collection Scan Loop (`blk 4 .. 12`) -/

private theorem ptsTo_encodeLE_w64 (a v : BitVec 64) :
    ptsTo a .full (ProofLib.V4.Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 a .full v := rfl

private theorem ptsTo_encodeLE_w32 (a : BitVec 64) (v : BitVec 32) :
    ptsTo a .full (ProofLib.V4.Val.encodeLE .w32 (.int .w32 v)) = ptsToU32 a .full v := rfl

private theorem ptsTo_encodeLE_w16 (a : BitVec 64) (v : BitVec 16) :
    ptsTo a .full (ProofLib.V4.Val.encodeLE .w16 (.int .w16 v)) = ptsToU16 a .full v := rfl

private theorem entails_ite_true {P Q1 Q2 : SepProp} {c : Bool} (hc : c = true) (h : P ⊢ Q1) :
    P ⊢ (if c = true then Q1 else Q2) := by
  rw [hc]; exact h

private theorem entails_ite_false {P Q1 Q2 : SepProp} {c : Bool} (hc : c = false) (h : P ⊢ Q2) :
    P ⊢ (if c = true then Q1 else Q2) := by
  rw [hc]; exact h

private theorem wpBlk_args_eq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {A : AllocIface onExit pl ctx} {dqDec : Dfrac} {cpuInv : SepProp}
    {tp : BitVec 64} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {bid : BlockId} {args1 args2 : List Val} {P : SepProp}
    (heq : args1 = args2)
    (h : P ⊢ (dmCtx A dqDec cpuInv tp ab post).wpBlk bid args2) :
    P ⊢ (dmCtx A dqDec cpuInv tp ab post).wpBlk bid args1 :=
  heq ▸ h

private theorem nec_select_eq (ptsNeeded i : Nat) (hi : i < 16) :
    (if (BitVec.ofNat 64 (ptsNeeded % 16)).ule (BitVec.ofNat 64 i) = true
     then BitVec.ofNat 64 (ptsNeeded / 16) else BitVec.ofNat 64 (ptsNeeded / 16) + 1#64) =
    BitVec.ofNat 64 (if i < ptsNeeded % 16 then ptsNeeded / 16 + 1 else ptsNeeded / 16) := by
  have hule : (BitVec.ofNat 64 (ptsNeeded % 16)).ule (BitVec.ofNat 64 i) =
      decide (ptsNeeded % 16 ≤ i) := by
    simp only [BitVec.ule, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : ptsNeeded % 16 < 2 ^ 64)]
  rw [hule]
  by_cases h : i < ptsNeeded % 16
  · have hnot : ¬ (ptsNeeded % 16 ≤ i) := by omega
    simp [h, hnot, BitVec.ofNat_add]
  · have hle : ptsNeeded % 16 ≤ i := by omega
    simp [h, hle]

set_option maxHeartbeats 600000 in
private theorem v5_scan_from_4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : AllocIface onExit pl ctx) (dqDec : Dfrac) (cpuInv : SepProp)
    (tp : BitVec 64) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (selfPtr sretPtr pvPtr : BitVec 64) (dec : PolyDecoder) (bps : List (BitVec 64))
    (pa sa : Nat) (R : SepProp)
    (ha0_bnd : (ab 0).toNat + 624 ≤ 2 ^ 64)
    (h16 : dec.pts.length = 16) (hbps16 : bps.length = 16)
    (hself_bnd : selfPtr.toNat + 0x190 ≤ 2 ^ 64) (hsret_bnd : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hpv_ne : pvPtr ≠ 0#64) (hpv_bnd : pvPtr.toNat + 256 ≤ 2 ^ 64)
    (hpn_bnd : dec.ptsNeeded < 2 ^ 63)
    (hnone_ret : (collectPointsVecsPure dec 0 16 false []).1 = true →
      (SpqrOptByteVecOwn A.Block sretPtr .full none ∗
        SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗ A.Heap pa sa ∗ R) ⊢ post [])
    (hsome_cont : (collectPointsVecsPure dec 0 16 false []).1 = false →
      let refs16 : List (BitVec 64 × Nat) := (List.range 16).map fun k => (bps.getD k 0#64, dec.necessaryPoints k)
      (ptsToUninit (ab 0) 64 ∗
        ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
        ptsToUninit (ab 0 + 72#64) 16 ∗
        ptsToU64 (ab 0 + 88#64) .full sretPtr ∗
        ptsToU64 (ab 0 + 96#64) .full 16#64 ∗
        ptsToU64 (ab 0 + 104#64) .full pvPtr ∗
        ptsToU64 (ab 0 + 112#64) .full 16#64 ∗
        ptsToUninit (ab 0 + 120#64) 504 ∗
        ptsToUninit sretPtr 24 ∗
        PtRefSliceOwn pvPtr refs16 ∗ A.Block pvPtr 256 ∗
        SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗ A.Heap pa sa ∗ R) ⊢
      (dmCtx A dqDec cpuInv tp ab post).wpBlk 16 [.int .w64 (ab 0 + 624#64), .int .w64 selfPtr]) :
    (ptsToUninit (ab 0) 64 ∗
      ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
      ptsToUninit (ab 0 + 72#64) 16 ∗
      ptsToU64 (ab 0 + 88#64) .full sretPtr ∗
      ptsToU64 (ab 0 + 96#64) .full 16#64 ∗
      ptsToU64 (ab 0 + 104#64) .full pvPtr ∗
      ptsToU64 (ab 0 + 112#64) .full 0#64 ∗
      ptsToUninit (ab 0 + 120#64) 504 ∗
      ptsToUninit sretPtr 24 ∗
      ptsToUninit pvPtr 256 ∗ A.Block pvPtr 256 ∗
      SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗ A.Heap pa sa ∗ R) ⊢
    (dmCtx A dqDec cpuInv tp ab post).wpBlk 4
      [.int .w64 pvPtr, .int .w64 (ab 0 + 624#64), .int .w64 0#64,
       .int .w64 (selfPtr + 0x28#64), .int .w64 24#64, .int .w64 0#64,
       .int .w64 selfPtr,
       .int .w64 (BitVec.ofNat 64 (dec.ptsNeeded / 16)),
       .int .w64 (BitVec.ofNat 64 (dec.ptsNeeded % 16)),
       .int .w64 0#64] := by
  have hgen : ∀ (a b i : Nat) (rn : Bool) (acc : List (List Pt)),
      collectPointsVecsPure dec i (a + b) rn acc =
        let p := collectPointsVecsPure dec i a rn acc
        collectPointsVecsPure dec (i + a) b p.1 p.2 := by
    intro a; induction a with
    | zero => intro b i rn acc; simp [collectPointsVecsPure]
    | succ a ih =>
      intro b i rn acc
      rw [show a + 1 + b = (a + b) + 1 by omega]
      simp only [collectPointsVecsPure]
      split <;> (rw [ih b (i + 1)]; simp only [Nat.add_assoc, Nat.add_comm 1])
  have hcol_split : ∀ (k : Nat), k ≤ 16 →
      (collectPointsVecsPure dec 0 16 false []).1 =
        (collectPointsVecsPure dec k (16 - k) (collectPointsVecsPure dec 0 k false []).1
          (collectPointsVecsPure dec 0 k false []).2).1 := by
    intro k hk
    have h := congrArg Prod.fst (hgen k (16 - k) 0 false [])
    rw [show k + (16 - k) = 16 by omega, Nat.zero_add] at h; exact h
  have hpush_none : ∀ (k : Nat), k < 16 →
      (dec.pts.getD k SortedSetPt.new).vec.length < dec.necessaryPoints k →
      (collectPointsVecsPure dec 0 16 false []).1 = true := by
    intro k hk hlt
    rw [hcol_split k (by omega), show 16 - k = (15 - k) + 1 by omega]
    simp only [collectPointsVecsPure, SortedSetPt.len, hlt, ↓reduceIte]
    exact collectPointsVecsPure_true_fst dec (15 - k) (k + 1) _
  suffices hmain : ∀ (rem i : Nat) (retNone : Bool) (refs : List (BitVec 64 × Nat)),
      i + rem = 16 → 1 ≤ rem → refs.length ≤ i →
      (retNone = true → (collectPointsVecsPure dec 0 16 false []).1 = true) →
      (retNone = false → (collectPointsVecsPure dec 0 i false []).1 = false ∧
        refs = (List.range i).map fun k => (bps.getD k 0#64, dec.necessaryPoints k)) →
      (ptsToUninit (ab 0) 64 ∗
        ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
        ptsToUninit (ab 0 + 72#64) 16 ∗
        ptsToU64 (ab 0 + 88#64) .full sretPtr ∗
        ptsToU64 (ab 0 + 96#64) .full 16#64 ∗
        ptsToU64 (ab 0 + 104#64) .full pvPtr ∗
        ptsToU64 (ab 0 + 112#64) .full (BitVec.ofNat 64 refs.length) ∗
        ptsToUninit (ab 0 + 120#64) 504 ∗
        ptsToUninit sretPtr 24 ∗
        PtRefSliceOwn pvPtr refs ∗
        ptsToUninit (pvPtr + BitVec.ofNat 64 (refs.length * 16)) ((16 - refs.length) * 16) ∗
        A.Block pvPtr 256 ∗
        SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗ A.Heap pa sa ∗ R) ⊢
      (dmCtx A dqDec cpuInv tp ab post).wpBlk 4
        [.int .w64 pvPtr, .int .w64 (ab 0 + 624#64), .int .w64 (BitVec.ofNat 64 refs.length),
         .int .w64 (selfPtr + 0x28#64), .int .w64 24#64,
         .int .w64 (if retNone then 1#64 else 0#64),
         .int .w64 selfPtr,
         .int .w64 (BitVec.ofNat 64 (dec.ptsNeeded / 16)),
         .int .w64 (BitVec.ofNat 64 (dec.ptsNeeded % 16)),
         .int .w64 (BitVec.ofNat 64 i)] by
    have h0 := hmain 16 0 false [] rfl (by omega) (by simp) (by simp) (by simp [collectPointsVecsPure])
    simpa only [PtRefSliceOwn, List.length_nil, Nat.zero_mul,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      Nat.sub_zero, Bool.false_eq_true, ↓reduceIte, emp_sepConj] using h0
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro i retNone refs hirem hrem1 hlen_le hrn_true hrn_false
    have hblk11 : ∀ (j : Nat) (rn : Bool) (refs' : List (BitVec 64 × Nat)),
        i ≤ j → j < 16 → refs'.length ≤ j →
        (rn = true → (collectPointsVecsPure dec 0 16 false []).1 = true) →
        (rn = false → (collectPointsVecsPure dec 0 (j + 1) false []).1 = false ∧
          refs' ++ [(bps.getD j 0#64, dec.necessaryPoints j)] =
            (List.range (j + 1)).map fun k => (bps.getD k 0#64, dec.necessaryPoints k)) →
        (ptsToUninit (ab 0) 64 ∗
          ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
          ptsToUninit (ab 0 + 72#64) 16 ∗
          ptsToU64 (ab 0 + 88#64) .full sretPtr ∗
          ptsToU64 (ab 0 + 96#64) .full 16#64 ∗
          ptsToU64 (ab 0 + 104#64) .full pvPtr ∗
          ptsToU64 (ab 0 + 112#64) .full (BitVec.ofNat 64 refs'.length) ∗
          ptsToUninit (ab 0 + 120#64) 504 ∗
          ptsToUninit sretPtr 24 ∗
          PtRefSliceOwn pvPtr refs' ∗
          ptsToUninit (pvPtr + BitVec.ofNat 64 (refs'.length * 16)) ((16 - refs'.length) * 16) ∗
          A.Block pvPtr 256 ∗
          SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗ A.Heap pa sa ∗ R) ⊢
        (dmCtx A dqDec cpuInv tp ab post).wpBlk 11
          [.int .w64 pvPtr, .int .w64 (ab 0 + 624#64), .int .w64 (BitVec.ofNat 64 refs'.length),
           .int .w64 (selfPtr + 0x28#64), .int .w64 24#64,
           .int .w64 (if rn then 1#64 else 0#64),
           .int .w64 selfPtr,
           .int .w64 (BitVec.ofNat 64 (dec.ptsNeeded / 16)),
           .int .w64 (BitVec.ofNat 64 (dec.ptsNeeded % 16)),
           .int .w64 (BitVec.ofNat 64 (j + 1)),
           .int .w64 (BitVec.ofNat 64 (dec.necessaryPoints j)),
           .int .w64 (bps.getD j 0#64)] := by
      intro j rn refs' hij hj16 hrl hrnt hrnf
      have hshl4 : (BitVec.ofNat 64 refs'.length) <<< 4 = BitVec.ofNat 64 (refs'.length * 16) :=
        shl4_ofNat64 (by omega)
      have hsplit : ptsToUninit (pvPtr + BitVec.ofNat 64 (refs'.length * 16)) ((16 - refs'.length) * 16) =
          (ptsToUninit (pvPtr + BitVec.ofNat 64 (refs'.length * 16)) 8 ∗
            ptsToUninit (pvPtr + BitVec.ofNat 64 (refs'.length * 16) + 8#64) 8 ∗
            ptsToUninit (pvPtr + BitVec.ofNat 64 ((refs'.length + 1) * 16)) ((16 - (refs'.length + 1)) * 16)) := by
        rw [show (16 - refs'.length) * 16 = 16 + (16 - (refs'.length + 1)) * 16 by omega,
          ptsToUninit_add (by omega), bv_add_ofNat_add,
          show refs'.length * 16 + 16 = (refs'.length + 1) * 16 by omega,
          show (16 : Nat) = 8 + 8 by rfl, ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64),
          sepConj_assoc]
      have hrl1 : BitVec.ofNat 64 refs'.length + 1#64 = BitVec.ofNat 64 (refs'.length + 1) := by
        rw [BitVec.ofNat_add]
      set refs1 := refs' ++ [(bps.getD j 0#64, dec.necessaryPoints j)]
      have hpt_append :
          (PtRefSliceOwn pvPtr refs' ∗
            ptsToU64 (pvPtr + BitVec.ofNat 64 (refs'.length * 16)) .full (bps.getD j 0#64) ∗
            ptsToU64 (pvPtr + BitVec.ofNat 64 (refs'.length * 16) + 8#64) .full (BitVec.ofNat 64 (dec.necessaryPoints j))) =
          PtRefSliceOwn pvPtr refs1 := by
        dsimp only [refs1]; rw [ptRefSliceOwn_append refs' _ pvPtr (by simp; omega)]
        simp [PtRefSliceOwn, sepConj_emp]
      rw [hsplit]
      prog_enter
      rw [show ptsToUninit (pvPtr + BitVec.ofNat 64 (refs'.length * 16)) 8 =
          ptsToUninit (pvPtr + (BitVec.ofNat 64 refs'.length <<< 4)) 8 by rw [hshl4],
        show ptsToUninit (pvPtr + BitVec.ofNat 64 (refs'.length * 16) + 8#64) 8 =
          ptsToUninit (pvPtr + (BitVec.ofNat 64 refs'.length <<< 4) + 8#64) 8 by rw [hshl4]]
      prog_steps_block
      simp only [hshl4, hrl1, ptsTo_encodeLE_w64]
      have hne16 : (BitVec.ofNat 64 (j + 1) != 16#64) = decide (j + 1 ≠ 16) := by
        by_cases h : j + 1 = 16
        · simp [h]
        · have hne : BitVec.ofNat 64 (j + 1) ≠ 16#64 := by
            intro heq
            have := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 64)] at this
            omega
          simp [h, hne]
      by_cases hj16' : j + 1 ≠ 16
      · refine entails_ite_true (by rw [hne16]; simp [hj16']) ?_
        have hj_lt15 : j + 1 < 16 := by omega
        have hrec := ih (16 - (j + 1)) (by omega) (j + 1) rn refs1 (by omega) (by omega)
          (by simp [refs1]; omega) hrnt hrnf
        have hlen1 : refs1.length = refs'.length + 1 := by simp [refs1]
        refine wpBlk_args_eq (by rw [hlen1]) (Entails.trans ?_ hrec)
        rw [hlen1, ← hpt_append]; sep_perm
      · refine entails_ite_false (by rw [hne16]; simp [hj16']) ?_
        have hj15 : j = 15 := by omega
        prog_enter
        cases rn with
        | true =>
          simp only [↓reduceIte]
          prog_steps_block
          refine Entails.trans ?_
            (v5_exit_none_from_13 A dqDec cpuInv tp ab post sretPtr pvPtr dec.ptsNeeded refs1 pa sa
              (SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗ R)
              ha0_bnd hsret_bnd hpv_ne (by simp [refs1]; omega)
              (Entails.trans (by sep_perm) (hnone_ret (hrnt rfl))))
          have hlen1 : refs1.length = refs'.length + 1 := by simp [refs1]
          rw [hlen1, ← hpt_append]; sep_perm
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          obtain ⟨hf16, hrefs16⟩ := hrnf rfl
          rw [show j + 1 = 16 by omega] at hf16 hrefs16
          have hlen16 : refs1.length = 16 := by rw [hrefs16]; simp
          have hrl15 : refs'.length + 1 = 16 := by simp [refs1] at hlen16; omega
          refine Entails.trans ?_ (hsome_cont hf16)
          rw [← hrefs16, ← hpt_append, hrl15, show 16 - 16 = 0 by rfl, Nat.zero_mul, ptsToUninit_zero]
          sep_perm
    have hi16 : i < 16 := by omega
    rw [sortedSetSliceWithPtrs_focus A.Block dqDec dec.pts bps selfPtr i (by omega) (by omega) (by omega)]
    refine Entails.trans (by sep_perm :
      _ ⊢ (SortedSetPtWithPtr A.Block (selfPtr + BitVec.ofNat 64 (i * 24)) dqDec
            (dec.pts.getD i SortedSetPt.new) (bps.getD i 0#64) ∗
          (ptsToUninit (ab 0) 64 ∗
            ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
            ptsToUninit (ab 0 + 72#64) 16 ∗
            ptsToU64 (ab 0 + 88#64) .full sretPtr ∗
            ptsToU64 (ab 0 + 96#64) .full 16#64 ∗
            ptsToU64 (ab 0 + 104#64) .full pvPtr ∗
            ptsToU64 (ab 0 + 112#64) .full (BitVec.ofNat 64 refs.length) ∗
            ptsToUninit (ab 0 + 120#64) 504 ∗
            ptsToUninit sretPtr 24 ∗
            PtRefSliceOwn pvPtr refs ∗
            ptsToUninit (pvPtr + BitVec.ofNat 64 (refs.length * 16)) ((16 - refs.length) * 16) ∗
            A.Block pvPtr 256 ∗
            SortedSetSliceWithPtrs A.Block selfPtr dqDec (dec.pts.take i) (bps.take i) ∗
            SortedSetSliceWithPtrs A.Block (selfPtr + BitVec.ofNat 64 ((i + 1) * 24)) dqDec
              (dec.pts.drop (i + 1)) (bps.drop (i + 1)) ∗ A.Heap pa sa ∗ R))) ?_
    unfold SortedSetPtWithPtr
    rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro cap_i
    rw [sepConj_assoc]; apply pure_sepConj_elim_left
    intro ⟨h24_i, hle_i, hcap63_i, h4cap_i, hne_i, hal_i, hbnd_i⟩
    have hmul24 : selfPtr + (BitVec.ofNat 64 i) * 24#64 = selfPtr + BitVec.ofNat 64 (i * 24) := by
      rw [mul24_idx i hi16]
    set len_i := (dec.pts.getD i SortedSetPt.new).vec.length
    set nec_i := dec.necessaryPoints i
    have hnec_eq :
        (if (BitVec.ofNat 64 (dec.ptsNeeded % 16)).ule (BitVec.ofNat 64 i) = true
         then BitVec.ofNat 64 (dec.ptsNeeded / 16) else BitVec.ofNat 64 (dec.ptsNeeded / 16) + 1#64) =
        BitVec.ofNat 64 nec_i := nec_select_eq dec.ptsNeeded i hi16
    have hnec_lt : nec_i < 2 ^ 64 := by dsimp only [nec_i, PolyDecoder.necessaryPoints]; split <;> omega
    have hclose_i :
        (ptsToU64 (selfPtr + BitVec.ofNat 64 (i * 24)) dqDec (BitVec.ofNat 64 cap_i) ∗
          ptsToU64 (selfPtr + BitVec.ofNat 64 (i * 24) + 8#64) dqDec (bps.getD i 0#64) ∗
          ptsToU64 (selfPtr + BitVec.ofNat 64 (i * 24) + 16#64) dqDec (BitVec.ofNat 64 len_i) ∗
          (if cap_i = 0 then emp else ptsTo (bps.getD i 0#64) dqDec (ptListLeBytes (dec.pts.getD i SortedSetPt.new).vec) ∗
            (if dqDec = .full then ptsToUninit (bps.getD i 0#64 + BitVec.ofNat 64 (len_i * 4)) ((cap_i - len_i) * 4) ∗
              A.Block (bps.getD i 0#64) (cap_i * 4) else emp))) ⊢
        SortedSetPtWithPtr A.Block (selfPtr + BitVec.ofNat 64 (i * 24)) dqDec (dec.pts.getD i SortedSetPt.new) (bps.getD i 0#64) := by
      unfold SortedSetPtWithPtr
      refine Entails.trans ?_ (sepExists_intro _ cap_i)
      exact pure_sepConj_intro_left ⟨h24_i, hle_i, hcap63_i, h4cap_i, hne_i, hal_i, hbnd_i⟩ Entails.rfl
    prog_enter
    rw [show ptsToU64 ((selfPtr + BitVec.ofNat 64 (i * 24)) + 16#64) dqDec (BitVec.ofNat 64 len_i) =
        ptsToU64 ((selfPtr + BitVec.ofNat 64 i * 24#64) + 16#64) dqDec (BitVec.ofNat 64 len_i) by rw [hmul24]]
    prog_steps_block
    have hge_eq : (BitVec.ofNat 64 nec_i).ule (BitVec.ofNat 64 len_i) = decide (nec_i ≤ len_i) := by
      simp only [BitVec.ule, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : len_i < 2 ^ 64),
        Nat.mod_eq_of_lt hnec_lt]
    by_cases hge : nec_i ≤ len_i
    · -- `len_i ≥ nec_i`: `blk 10 -> blk 11`
      refine entails_ite_true (by rw [hnec_eq, hge_eq]; simp [hge]) ?_
      refine wpBlk_args_eq (by rw [hnec_eq]) ?_
      prog_enter
      rw [show ptsToU64 ((selfPtr + BitVec.ofNat 64 (i * 24)) + 8#64) dqDec (bps.getD i 0#64) =
          ptsToU64 ((selfPtr + BitVec.ofNat 64 i * 24#64) + 8#64) dqDec (bps.getD i 0#64) by rw [hmul24]]
      prog_steps_block
      have hne16_rl : (BitVec.ofNat 64 refs.length == 16#64) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : refs.length < 2 ^ 64)] at this
        omega
      refine entails_ite_false hne16_rl ?_
      have hi1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]
      refine wpBlk_args_eq (by rw [hi1]) ?_
      have hstep_f : retNone = false → (collectPointsVecsPure dec 0 (i + 1) false []).1 = false ∧
          refs ++ [(bps.getD i 0#64, nec_i)] =
            (List.range (i + 1)).map fun k => (bps.getD k 0#64, dec.necessaryPoints k) := by
        intro hrf
        obtain ⟨hfi, hrefsi⟩ := hrn_false hrf
        constructor
        · have hsp : collectPointsVecsPure dec 0 (i + 1) false [] =
              let p := collectPointsVecsPure dec 0 i false []
              collectPointsVecsPure dec i 1 p.1 p.2 := by
            simpa using hgen i 1 0 false []
          rw [hsp]; dsimp only; rw [hfi]
          have hnotlt : ¬ (dec.pts.getD i SortedSetPt.new).vec.length < dec.necessaryPoints i := by omega
          simp only [collectPointsVecsPure, SortedSetPt.len, hnotlt, ↓reduceIte]
        · rw [hrefsi, List.range_succ, List.map_append]; rfl
      rw [hmul24]
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono_left _ hclose_i) ?_)
      refine Entails.trans ?_
        (hblk11 i retNone refs (Nat.le_refl _) hi16 hlen_le hrn_true hstep_f)
      rw [sortedSetSliceWithPtrs_focus A.Block dqDec dec.pts bps selfPtr i (by omega) (by omega) (by omega)]
      sep_perm
    · -- `len_i < nec_i`: `blk 5 -> blk 6`
      refine entails_ite_false (by rw [hnec_eq, hge_eq]; simp [hge]) ?_
      have hlt : len_i < nec_i := by omega
      have hglob_none : (collectPointsVecsPure dec 0 16 false []).1 = true := hpush_none i hi16 hlt
      rw [hmul24]
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono_left _ hclose_i) ?_)
      refine Entails.trans (by
        rw [sortedSetSliceWithPtrs_focus A.Block dqDec dec.pts bps selfPtr i (by omega) (by omega) (by omega)]
        sep_perm :
        _ ⊢ (ptsToUninit (ab 0) 64 ∗
          ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
          ptsToUninit (ab 0 + 72#64) 16 ∗
          ptsToU64 (ab 0 + 88#64) .full sretPtr ∗
          ptsToU64 (ab 0 + 96#64) .full 16#64 ∗
          ptsToU64 (ab 0 + 104#64) .full pvPtr ∗
          ptsToU64 (ab 0 + 112#64) .full (BitVec.ofNat 64 refs.length) ∗
          ptsToUninit (ab 0 + 120#64) 504 ∗
          ptsToUninit sretPtr 24 ∗
          PtRefSliceOwn pvPtr refs ∗
          ptsToUninit (pvPtr + BitVec.ofNat 64 (refs.length * 16)) ((16 - refs.length) * 16) ∗
          A.Block pvPtr 256 ∗
          SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗ A.Heap pa sa ∗ R)) ?_
      have hblk6 : ∀ (rem6 j : Nat), i ≤ j → j + rem6 = 15 →
          (ptsToUninit (ab 0) 64 ∗
            ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
            ptsToUninit (ab 0 + 72#64) 16 ∗
            ptsToU64 (ab 0 + 88#64) .full sretPtr ∗
            ptsToU64 (ab 0 + 96#64) .full 16#64 ∗
            ptsToU64 (ab 0 + 104#64) .full pvPtr ∗
            ptsToU64 (ab 0 + 112#64) .full (BitVec.ofNat 64 refs.length) ∗
            ptsToUninit (ab 0 + 120#64) 504 ∗
            ptsToUninit sretPtr 24 ∗
            PtRefSliceOwn pvPtr refs ∗
            ptsToUninit (pvPtr + BitVec.ofNat 64 (refs.length * 16)) ((16 - refs.length) * 16) ∗
            A.Block pvPtr 256 ∗
            SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗ A.Heap pa sa ∗ R) ⊢
          (dmCtx A dqDec cpuInv tp ab post).wpBlk 6
            [.int .w64 (BitVec.ofNat 64 j), .int .w64 pvPtr, .int .w64 (ab 0 + 624#64),
             .int .w64 (BitVec.ofNat 64 refs.length), .int .w64 (selfPtr + 0x28#64), .int .w64 24#64,
             .int .w64 selfPtr,
             .int .w64 (BitVec.ofNat 64 (dec.ptsNeeded / 16)),
             .int .w64 (BitVec.ofNat 64 (dec.ptsNeeded % 16)),
             .int .w64 (selfPtr + BitVec.ofNat 64 ((j + 1) * 24 + 16))] := by
        intro rem6
        induction rem6 with
        | zero =>
          intro j _ hj15
          have hj : j = 15 := by omega
          subst hj
          prog_enter
          prog_steps_block
          exact Entails.trans (by sep_perm)
            (v5_exit_none_from_13 A dqDec cpuInv tp ab post sretPtr pvPtr dec.ptsNeeded refs pa sa
              (SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗ R)
              ha0_bnd hsret_bnd hpv_ne (by omega)
              (Entails.trans (by sep_perm) (hnone_ret hglob_none)))
        | succ rem6 ih6 =>
          intro j hij hj15
          have hj_lt15 : j < 15 := by omega
          have hne15 : (BitVec.ofNat 64 j == 0xf#64) = false := by
            rw [beq_eq_false_iff_ne]
            intro heq
            have := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at this
            omega
          prog_enter
          prog_steps_block
          refine entails_ite_false hne15 ?_
          rw [sortedSetSliceWithPtrs_focus A.Block dqDec dec.pts bps selfPtr (j + 1) (by omega) (by omega) (by omega)]
          refine Entails.trans (by sep_perm :
            _ ⊢ (SortedSetPtWithPtr A.Block (selfPtr + BitVec.ofNat 64 ((j + 1) * 24)) dqDec
                  (dec.pts.getD (j + 1) SortedSetPt.new) (bps.getD (j + 1) 0#64) ∗
                (ptsToUninit (ab 0) 64 ∗
                  ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
                  ptsToUninit (ab 0 + 72#64) 16 ∗
                  ptsToU64 (ab 0 + 88#64) .full sretPtr ∗
                  ptsToU64 (ab 0 + 96#64) .full 16#64 ∗
                  ptsToU64 (ab 0 + 104#64) .full pvPtr ∗
                  ptsToU64 (ab 0 + 112#64) .full (BitVec.ofNat 64 refs.length) ∗
                  ptsToUninit (ab 0 + 120#64) 504 ∗
                  ptsToUninit sretPtr 24 ∗
                  PtRefSliceOwn pvPtr refs ∗
                  ptsToUninit (pvPtr + BitVec.ofNat 64 (refs.length * 16)) ((16 - refs.length) * 16) ∗
                  A.Block pvPtr 256 ∗
                  SortedSetSliceWithPtrs A.Block selfPtr dqDec (dec.pts.take (j + 1)) (bps.take (j + 1)) ∗
                  SortedSetSliceWithPtrs A.Block (selfPtr + BitVec.ofNat 64 ((j + 1 + 1) * 24)) dqDec
                    (dec.pts.drop (j + 1 + 1)) (bps.drop (j + 1 + 1)) ∗ A.Heap pa sa ∗ R))) ?_
          unfold SortedSetPtWithPtr
          rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro cap_j
          rw [sepConj_assoc]; apply pure_sepConj_elim_left
          intro ⟨h24_j, hle_j, hcap63_j, h4cap_j, hne_j, hal_j, hbnd_j⟩
          have haddr_j : (selfPtr + BitVec.ofNat 64 ((j + 1) * 24)) + 16#64 =
              selfPtr + BitVec.ofNat 64 ((j + 1) * 24 + 16) := by rw [bv_add_ofNat_add]
          set len_j := (dec.pts.getD (j + 1) SortedSetPt.new).vec.length
          set nec_j := dec.necessaryPoints (j + 1)
          have hj1 : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by rw [BitVec.ofNat_add]
          have hnec_j :
              (if (BitVec.ofNat 64 (dec.ptsNeeded % 16)).ule (BitVec.ofNat 64 (j + 1)) = true
               then BitVec.ofNat 64 (dec.ptsNeeded / 16) else BitVec.ofNat 64 (dec.ptsNeeded / 16) + 1#64) =
              BitVec.ofNat 64 nec_j := nec_select_eq dec.ptsNeeded (j + 1) (by omega)
          have hclose_j :
              (ptsToU64 (selfPtr + BitVec.ofNat 64 ((j + 1) * 24)) dqDec (BitVec.ofNat 64 cap_j) ∗
                ptsToU64 (selfPtr + BitVec.ofNat 64 ((j + 1) * 24) + 8#64) dqDec (bps.getD (j + 1) 0#64) ∗
                ptsToU64 (selfPtr + BitVec.ofNat 64 ((j + 1) * 24 + 16)) dqDec (BitVec.ofNat 64 len_j) ∗
                (if cap_j = 0 then emp else ptsTo (bps.getD (j + 1) 0#64) dqDec (ptListLeBytes (dec.pts.getD (j + 1) SortedSetPt.new).vec) ∗
                  (if dqDec = .full then ptsToUninit (bps.getD (j + 1) 0#64 + BitVec.ofNat 64 (len_j * 4)) ((cap_j - len_j) * 4) ∗
                    A.Block (bps.getD (j + 1) 0#64) (cap_j * 4) else emp))) ⊢
              SortedSetPtWithPtr A.Block (selfPtr + BitVec.ofNat 64 ((j + 1) * 24)) dqDec
                (dec.pts.getD (j + 1) SortedSetPt.new) (bps.getD (j + 1) 0#64) := by
            unfold SortedSetPtWithPtr
            refine Entails.trans ?_ (sepExists_intro _ cap_j)
            rw [haddr_j]
            exact pure_sepConj_intro_left ⟨h24_j, hle_j, hcap63_j, h4cap_j, hne_j, hal_j, hbnd_j⟩ Entails.rfl
          prog_enter
          rw [haddr_j]
          prog_steps_block
          by_cases hlt_j : BitVec.ult (BitVec.ofNat 64 len_j) (BitVec.ofNat 64 nec_j) = true
          · refine entails_ite_true (by rw [hj1, hnec_j]; exact hlt_j) ?_
            have hptr_next : (selfPtr + BitVec.ofNat 64 ((j + 1) * 24 + 16)) + 24#64 =
                selfPtr + BitVec.ofNat 64 ((j + 1 + 1) * 24 + 16) := by
              rw [bv_add_ofNat_add]
              exact congrArg (selfPtr + ·) (congrArg (BitVec.ofNat 64) (by omega))
            refine wpBlk_args_eq (by rw [hj1, hptr_next]) ?_
            refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hclose_j) ?_)
            refine Entails.trans ?_ (ih6 (j + 1) (by omega) (by omega))
            rw [sortedSetSliceWithPtrs_focus A.Block dqDec dec.pts bps selfPtr (j + 1) (by omega) (by omega) (by omega)]
            sep_perm
          · refine entails_ite_false (by rw [hj1, hnec_j]; exact Bool.eq_false_iff.mpr hlt_j) ?_
            refine wpBlk_args_eq (by rw [hj1, hnec_j]) ?_
            have hm8 : selfPtr + BitVec.ofNat 64 (j + 1) * 24#64 + 8#64 =
                (selfPtr + BitVec.ofNat 64 ((j + 1) * 24)) + 8#64 := by
              rw [mul24_idx (j + 1) (by omega)]
            prog_enter
            rw [show ptsToU64 ((selfPtr + BitVec.ofNat 64 ((j + 1) * 24)) + 8#64) dqDec (bps.getD (j + 1) 0#64) =
                ptsToU64 (selfPtr + BitVec.ofNat 64 (j + 1) * 24#64 + 8#64) dqDec (bps.getD (j + 1) 0#64) by rw [hm8]]
            prog_steps_block
            have hne16_pv : (BitVec.ofNat 64 refs.length != 16#64) = true := by
              rw [bne_iff_ne]
              intro heq
              have := congrArg BitVec.toNat heq
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : refs.length < 2 ^ 64)] at this
              omega
            dsimp only [ProofLib.V4.evalCmpPred, ProofLib.V4.L2.cmpPredInvert]
            refine entails_ite_true hne16_pv ?_
            rw [hm8]
            refine wpBlk_args_eq ?_
              (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hclose_j)
                (Entails.trans (by
                  rw [sortedSetSliceWithPtrs_focus A.Block dqDec dec.pts bps selfPtr (j + 1) (by omega) (by omega) (by omega)]
                  sep_perm)
                  (hblk11 (j + 1) true refs (by omega) (by omega) (by omega) (fun _ => hglob_none) (by simp)))))
            simp only [↓reduceIte]
            rw [show BitVec.ofNat 64 (j + 1) + 1#64 = BitVec.ofNat 64 (j + 1 + 1) by
              rw [← BitVec.ofNat_add]]
      prog_enter
      prog_steps_block
      have hptr_eq : (selfPtr + 0x28#64) + BitVec.ofNat 64 i * 24#64 =
          selfPtr + BitVec.ofNat 64 ((i + 1) * 24 + 16) := by
        rw [BitVec.add_assoc, mul24_add16_idx i hi16]
      refine wpBlk_args_eq ?_ (hblk6 (15 - i) i (Nat.le_refl _) (by omega))
      rw [hptr_eq]

/-! ## 6. SIMD/Scalar XOR & Lagrange Interpolation (`blk 36 .. 64`) -/

private theorem trunc16_xor_zext32 (a b : BitVec 16) :
    BitVec.truncate 16 (BitVec.zeroExtend 32 a ^^^ BitVec.zeroExtend 32 b) = a ^^^ b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem ptsTo_encodeLE_w8 (a : BitVec 64) (v : BitVec 8) :
    ptsTo a .full (ProofLib.V4.Val.encodeLE .w8 (.int .w8 v)) = ptsTo a .full [v] := rfl

private theorem ptsTo_encodeLE_w128 (a : BitVec 64) (v : BitVec 128) :
    ptsTo a .full (ProofLib.V4.Val.encodeLE .w128 (.v128 v)) = ptsTo a .full (leBytes128 v) := rfl

private theorem dm_blk50 : dmL2Dead.blocks[50]? = some {
    params := List.replicate 14 (.int .w64),
    ops := [
      .pure (.const .w64 0xfffffffffffffff0#64) [],
      .pure (.bin .add .w64) [14, 0],
      .load .w128 0,
      .pure (.const .w64 16#64) [],
      .pure (.bin .add .w64) [2, 0],
      .load .w128 0,
      .pure (.const .w64 16#64) [],
      .pure (.bin .add .w64) [8, 0],
      .pure (.const .w64 0#64) [],
      .pure (.cmp .slt .w64) [1, 0],
      .pure (.cmp .eq .w64) [2, 1],
      .pure (.ovf .addU .w64) [12, 4],
      .pure (.ovf .addS .w64) [13, 5],
      .pure (.const .w64 0xfffffffffffffff0#64) [],
      .pure (.bin .add .w64) [14, 0],
      .load .w128 0,
      .pure (.const .w64 16#64) [],
      .pure (.bin .add .w64) [2, 0],
      .load .w128 0,
      .pure (.const .w64 32#64) [],
      .pure (.bin .add .w64) [20, 0],
      .isaRaw 899 [18, 5],
      .isaRaw 899 [16, 3],
      .pure (.const .w64 0xfffffffffffffff0#64) [],
      .pure (.bin .add .w64) [37, 0],
      .store .w128 0 3,
      .pure (.const .w64 16#64) [],
      .pure (.bin .add .w64) [1, 0],
      .store .w128 0 4,
      .pure (.const .w64 32#64) [],
      .pure (.bin .add .w64) [41, 0]
    ],
    term := .condBr 18 51 [41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31]
      50 [0, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 21, 8] } :=
  dm_blk_eq% 50

private theorem dm_cnt_step (k : Nat) :
    (0#64 - BitVec.ofNat 64 ((k + 1) * 16)) + 16#64 = 0#64 - BitVec.ofNat 64 (k * 16) := by
  rw [Nat.succ_mul, BitVec.ofNat_add]; bv_omega

private theorem dm_neg_eq_zero {x : BitVec 64} (h : 0#64 - x = 0#64) : x = 0#64 := by
  bv_omega

set_option maxHeartbeats 800000 in
/-- SIMD 16-element (32-byte) XOR loop (`blk 49 -> blk 50 -> blk 51 -> blk 52`). -/
private theorem v5_simd_xor_from_49 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : AllocIface onExit pl ctx) (dqDec : Dfrac) (cpuInv : SepProp)
    (tp : BitVec 64) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (polyPtr workPtr : BitVec 64) (acc workRest : List GF16) (nVec : Nat)
    (p0 p1 p2 p3 p4 p5 _p6 p7 p10 : BitVec 64) (R : SepProp)
    (hlen : acc.length = workRest.length) (hnVec_pos : 16 ≤ nVec) (hnVec_le : nVec ≤ acc.length)
    (hdiv16 : nVec % 16 = 0) (h2len : 2 * acc.length < 2 ^ 64)
    (hcont :
      let acc' := List.zipWith GF16.add (acc.take nVec) (workRest.take nVec) ++ acc.drop nVec
      (ptsToU64 (ab 0 + 16#64) .full (0#64 - BitVec.ofNat 64 nVec) ∗
        ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 nVec) ∗
        ptsTo polyPtr .full (gf16ListLeBytes acc') ∗
        ptsTo (workPtr + 2#64) .full (gf16ListLeBytes workRest) ∗ R) ⊢
      (dmCtx A dqDec cpuInv tp ab post).wpBlk 52
        [.int .w64 (BitVec.ofNat 64 nVec), .int .w64 p0, .int .w64 p1, .int .w64 p2,
         .int .w64 p3, .int .w64 p4, .int .w64 p5, .int .w64 (workPtr + 2#64),
         .int .w64 p7, .int .w64 workPtr, .int .w64 polyPtr, .int .w64 p10]) :
    (ptsToU64 (ab 0 + 16#64) .full (0#64 - BitVec.ofNat 64 nVec) ∗
      ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 nVec) ∗
      ptsTo polyPtr .full (gf16ListLeBytes acc) ∗
      ptsTo (workPtr + 2#64) .full (gf16ListLeBytes workRest) ∗ R) ⊢
    (dmCtx A dqDec cpuInv tp ab post).wpBlk 49
      [.int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
       .int .w64 p5, .int .w64 (workPtr + 2#64), .int .w64 p7, .int .w64 workPtr,
       .int .w64 polyPtr, .int .w64 p10] := by
  suffices hloop : ∀ (k j : Nat), k * 16 + j = nVec → 1 ≤ k →
      (ptsToU64 (ab 0 + 16#64) .full (0#64 - BitVec.ofNat 64 nVec) ∗
        ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 nVec) ∗
        ptsTo polyPtr .full (gf16ListLeBytes (List.zipWith GF16.add (acc.take j) (workRest.take j) ++ acc.drop j)) ∗
        ptsTo (workPtr + 2#64) .full (gf16ListLeBytes workRest) ∗ R) ⊢
      (dmCtx A dqDec cpuInv tp ab post).wpBlk 50
        [.int .w64 (polyPtr + BitVec.ofNat 64 (2 * j + 16)),
         .int .w64 p0, .int .w64 p1, .int .w64 p2, .int .w64 p3, .int .w64 p4,
         .int .w64 p5, .int .w64 (workPtr + 2#64), .int .w64 p7, .int .w64 workPtr,
         .int .w64 polyPtr, .int .w64 p10,
         .int .w64 (0#64 - BitVec.ofNat 64 (k * 16)),
         .int .w64 (workPtr + BitVec.ofNat 64 (2 * j + 18))] by
    prog_enter
    prog_steps_block
    have h0 := hloop (nVec / 16) 0 (by omega) (by omega)
    rw [show nVec / 16 * 16 = nVec by omega] at h0
    simpa only [List.take_zero, List.drop_zero, List.zipWith_nil_left, List.nil_append] using h0
  intro k
  induction k with
  | zero => intro _ _ hk1; omega
  | succ k ih =>
    intro j hsum _
    set curAcc := List.zipWith GF16.add (acc.take j) (workRest.take j) ++ acc.drop j
    have hcur_len : curAcc.length = acc.length := by simp [curAcc, hlen]; omega
    have hcur_take : curAcc.take j = List.zipWith GF16.add (acc.take j) (workRest.take j) := by
      dsimp only [curAcc]
      have hlen_z : (List.zipWith GF16.add (acc.take j) (workRest.take j)).length = j := by simp [hlen]; omega
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hcur_drop : curAcc.drop j = acc.drop j := by
      dsimp only [curAcc]; rw [List.drop_append_of_le_length (by simp [hlen]; omega)]
      simp [hlen]
    have hp_addr : (polyPtr + BitVec.ofNat 64 (2 * j + 16)) + 0xfffffffffffffff0#64 =
        polyPtr + BitVec.ofNat 64 (2 * j) := by
      rw [BitVec.add_assoc]
      exact congrArg (polyPtr + ·) (by
        rw [BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 16 + 0xfffffffffffffff0#64 = 0#64 by decide, BitVec.add_zero])
    have hw_addr : (workPtr + BitVec.ofNat 64 (2 * j + 18)) + 0xfffffffffffffff0#64 =
        (workPtr + 2#64) + BitVec.ofNat 64 (2 * j) := by
      rw [BitVec.add_assoc, BitVec.add_assoc]
      exact congrArg (workPtr + ·) (by
        rw [BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 18 + 0xfffffffffffffff0#64 = 2#64 by decide, BitVec.add_comm])
    have hx_len : (gf16ListLeBytes ((curAcc.drop j).take 16)).length = 32 := by
      rw [gf16ListLeBytes_length, hcur_drop, List.length_take_of_le (by simp; omega)]
    have hy_len : (gf16ListLeBytes ((workRest.drop j).take 16)).length = 32 := by
      rw [gf16ListLeBytes_length, List.length_take_of_le (by simp; omega)]
    have hp_split32 : ptsTo (polyPtr + BitVec.ofNat 64 (2 * j)) .full (gf16ListLeBytes ((curAcc.drop j).take 16)) =
        (ptsTo (polyPtr + BitVec.ofNat 64 (2 * j)) .full
            (leBytes128 (word128OfBytesLE (gf16ListLeBytes ((curAcc.drop j).take 16)) 0)) ∗
          ptsTo (polyPtr + BitVec.ofNat 64 (2 * j) + 16#64) .full
            (leBytes128 (word128OfBytesLE (gf16ListLeBytes ((curAcc.drop j).take 16)) 16))) := by
      have ht0 : leBytes128 (word128OfBytesLE (gf16ListLeBytes ((curAcc.drop j).take 16)) 0) =
          (gf16ListLeBytes ((curAcc.drop j).take 16)).take 16 := by
        rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero]
      have ht1 : leBytes128 (word128OfBytesLE (gf16ListLeBytes ((curAcc.drop j).take 16)) 16) =
          (gf16ListLeBytes ((curAcc.drop j).take 16)).drop 16 := by
        rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
          List.take_of_length_le (by simp; omega)]
      rw [ht0, ht1]
      conv => lhs; rw [← List.take_append_drop 16 (gf16ListLeBytes ((curAcc.drop j).take 16))]
      rw [ptsTo_append (by simp; omega), List.length_take_of_le (by omega)]
    have hw_split32 : ptsTo ((workPtr + 2#64) + BitVec.ofNat 64 (2 * j)) .full (gf16ListLeBytes ((workRest.drop j).take 16)) =
        (ptsTo ((workPtr + 2#64) + BitVec.ofNat 64 (2 * j)) .full
            (leBytes128 (word128OfBytesLE (gf16ListLeBytes ((workRest.drop j).take 16)) 0)) ∗
          ptsTo ((workPtr + 2#64) + BitVec.ofNat 64 (2 * j) + 16#64) .full
            (leBytes128 (word128OfBytesLE (gf16ListLeBytes ((workRest.drop j).take 16)) 16))) := by
      have ht0 : leBytes128 (word128OfBytesLE (gf16ListLeBytes ((workRest.drop j).take 16)) 0) =
          (gf16ListLeBytes ((workRest.drop j).take 16)).take 16 := by
        rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero]
      have ht1 : leBytes128 (word128OfBytesLE (gf16ListLeBytes ((workRest.drop j).take 16)) 16) =
          (gf16ListLeBytes ((workRest.drop j).take 16)).drop 16 := by
        rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
          List.take_of_length_le (by simp; omega)]
      rw [ht0, ht1]
      conv => lhs; rw [← List.take_append_drop 16 (gf16ListLeBytes ((workRest.drop j).take 16))]
      rw [ptsTo_append (by simp; omega), List.length_take_of_le (by omega)]
    rw [ptsTo_gf16_window polyPtr curAcc j 16 (by omega) (by omega),
      ptsTo_gf16_window (workPtr + 2#64) workRest j 16 (by omega) (by omega),
      hp_split32, hw_split32, ← hp_addr, ← hw_addr]
    dsimp only [MidBlockCtx.wpBlk]
    refine ProofLib.V4.Tactics.wpBlockTerm_enter_erased
      (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dmProg (dmExt A dqDec cpuInv) { tlsBase := tp } (fun o _ => onExit o))
      dm_blk50 ?_
    prog_steps_block
    simp only [hp_addr, hw_addr, ptsTo_encodeLE_w128]
    have hxor_eq :
        (leBytes128 (word128OfBytesLE (gf16ListLeBytes ((curAcc.drop j).take 16)) 0 ^^^
            word128OfBytesLE (gf16ListLeBytes ((workRest.drop j).take 16)) 0) ++
          leBytes128 (word128OfBytesLE (gf16ListLeBytes ((curAcc.drop j).take 16)) 16 ^^^
            word128OfBytesLE (gf16ListLeBytes ((workRest.drop j).take 16)) 16)) =
        gf16ListLeBytes (List.zipWith GF16.add ((acc.drop j).take 16) ((workRest.drop j).take 16)) := by
      rw [hcur_drop]
      exact simd_xor32_gf16_eq _ _ (by simp; omega) (by simp; omega)
    set nextAcc := List.zipWith GF16.add (acc.take (j + 16)) (workRest.take (j + 16)) ++ acc.drop (j + 16)
    have hnxt_len : nextAcc.length = acc.length := by simp [nextAcc, hlen]; omega
    have hnxt_take : nextAcc.take j = curAcc.take j := by
      dsimp only [nextAcc]; rw [hcur_take]
      have hl : (List.zipWith GF16.add (acc.take (j + 16)) (workRest.take (j + 16))).length = j + 16 := by simp [hlen]; omega
      rw [List.take_append_of_le_length (by omega), List.take_zipWith, List.take_take, List.take_take,
        Nat.min_eq_left (by omega)]
    have hnxt_mid : (nextAcc.drop j).take 16 =
        List.zipWith GF16.add ((acc.drop j).take 16) ((workRest.drop j).take 16) := by
      dsimp only [nextAcc]
      have hl : (List.zipWith GF16.add (acc.take (j + 16)) (workRest.take (j + 16))).length = j + 16 := by simp [hlen]; omega
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega),
        List.drop_zipWith, List.take_zipWith,
        show (acc.take (j + 16)).drop j = (acc.drop j).take 16 by rw [List.drop_take]; simp,
        show (workRest.take (j + 16)).drop j = (workRest.drop j).take 16 by rw [List.drop_take]; simp,
        List.take_take, List.take_take, Nat.min_self]
    have hnxt_drop : nextAcc.drop (j + 16) = acc.drop (j + 16) := by
      dsimp only [nextAcc]
      rw [List.drop_append_of_le_length (by simp [hlen]; omega)]; simp [hlen]
    have hrejoin_poly :
        (ptsTo polyPtr .full (gf16ListLeBytes (curAcc.take j)) ∗
          ptsTo (polyPtr + BitVec.ofNat 64 (2 * j)) .full
            (leBytes128 (word128OfBytesLE (gf16ListLeBytes ((curAcc.drop j).take 16)) 0 ^^^
              word128OfBytesLE (gf16ListLeBytes ((workRest.drop j).take 16)) 0)) ∗
          ptsTo (polyPtr + BitVec.ofNat 64 (2 * j) + 16#64) .full
            (leBytes128 (word128OfBytesLE (gf16ListLeBytes ((curAcc.drop j).take 16)) 16 ^^^
              word128OfBytesLE (gf16ListLeBytes ((workRest.drop j).take 16)) 16)) ∗
          ptsTo (polyPtr + BitVec.ofNat 64 (2 * (j + 16))) .full (gf16ListLeBytes (curAcc.drop (j + 16)))) =
        ptsTo polyPtr .full (gf16ListLeBytes nextAcc) := by
      rw [ptsTo_gf16_window polyPtr nextAcc j 16 (by omega) (by omega), hnxt_take, hnxt_mid, hnxt_drop,
        show curAcc.drop (j + 16) = acc.drop (j + 16) by
          rw [← List.drop_drop, hcur_drop, List.drop_drop],
        ← hxor_eq, ptsTo_append (by simp [leBytes128]),
        show (leBytes128 _).length = 16 by simp [leBytes128]]
      sep_perm
    have hrejoin_work :
        (ptsTo (workPtr + 2#64) .full (gf16ListLeBytes (workRest.take j)) ∗
          ptsTo ((workPtr + 2#64) + BitVec.ofNat 64 (2 * j)) .full
            (leBytes128 (word128OfBytesLE (gf16ListLeBytes ((workRest.drop j).take 16)) 0)) ∗
          ptsTo ((workPtr + 2#64) + BitVec.ofNat 64 (2 * j) + 16#64) .full
            (leBytes128 (word128OfBytesLE (gf16ListLeBytes ((workRest.drop j).take 16)) 16)) ∗
          ptsTo ((workPtr + 2#64) + BitVec.ofNat 64 (2 * (j + 16))) .full (gf16ListLeBytes (workRest.drop (j + 16)))) =
        ptsTo (workPtr + 2#64) .full (gf16ListLeBytes workRest) := by
      rw [ptsTo_gf16_window (workPtr + 2#64) workRest j 16 (by omega) (by omega), hw_split32]
      sep_perm
    have hcnt_step : (0#64 - BitVec.ofNat 64 ((k + 1) * 16)) + 16#64 = 0#64 - BitVec.ofNat 64 (k * 16) :=
      dm_cnt_step k
    cases k with
    | zero =>
      have hj_end : j + 16 = nVec := by omega
      have hcnt0 : ((0#64 - BitVec.ofNat 64 ((0 + 1) * 16)) + 16#64 == 0#64) = true := by decide
      refine entails_ite_true hcnt0 ?_
      prog_enter
      prog_steps_block
      refine Entails.trans ?_ hcont
      rw [← hj_end, ← hrejoin_poly, ← hrejoin_work]; sep_perm
    | succ k' =>
      have hcnt_ne : ((0#64 - BitVec.ofNat 64 ((k' + 1 + 1) * 16)) + 16#64 == 0#64) = false := by
        rw [hcnt_step, beq_eq_false_iff_ne]
        intro heq
        have hmul : BitVec.ofNat 64 ((k' + 1) * 16) = 0#64 := dm_neg_eq_zero heq
        have := congrArg BitVec.toNat hmul
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (k' + 1) * 16 < 2 ^ 64)] at this
        omega
      refine entails_ite_false hcnt_ne ?_
      have hp_next : (polyPtr + BitVec.ofNat 64 (2 * j + 16)) + 32#64 =
          polyPtr + BitVec.ofNat 64 (2 * (j + 16) + 16) := by
        rw [bv_add_ofNat_add]; exact congrArg (polyPtr + ·) (congrArg (BitVec.ofNat 64) (by omega))
      have hw_next : (workPtr + BitVec.ofNat 64 (2 * j + 18)) + 32#64 =
          workPtr + BitVec.ofNat 64 (2 * (j + 16) + 18) := by
        rw [bv_add_ofNat_add]; exact congrArg (workPtr + ·) (congrArg (BitVec.ofNat 64) (by omega))
      refine wpBlk_args_eq (by rw [hp_next, hw_next, hcnt_step]) ?_
      refine Entails.trans ?_ (ih (j + 16) (by omega) (by omega))
      rw [← hrejoin_poly, ← hrejoin_work]; sep_perm

/-- Scalar tail XOR loop (`blk 52 -> blk 53 -> blk 54 -> blk 55`). -/
private theorem v5_scalar_xor_from_52 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : AllocIface onExit pl ctx) (dqDec : Dfrac) (cpuInv : SepProp)
    (tp : BitVec 64) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (polyPtr workPtr : BitVec 64) (acc workRest : List GF16) (j0 k : Nat)
    (p0 p1 p4 p5 p7 : BitVec 64) (R : SepProp)
    (hlen : acc.length = workRest.length) (hj0 : j0 < acc.length)
    (h2len : 2 * acc.length < 2 ^ 64) (_hk : k + 1 < 2 ^ 64)
    (hcont :
      (ptsTo polyPtr .full (gf16ListLeBytes (List.zipWith GF16.add acc workRest)) ∗
        ptsTo (workPtr + 2#64) .full (gf16ListLeBytes workRest) ∗ R) ⊢
      (dmCtx A dqDec cpuInv tp ab post).wpBlk 55
        [.int .w64 p0, .int .w64 p1, .int .w64 (BitVec.ofNat 64 acc.length),
         .int .w64 (BitVec.ofNat 64 acc.length), .int .w64 p5,
         .int .w64 (workPtr + 2#64), .int .w64 p7, .int .w64 workPtr,
         .int .w64 polyPtr, .int .w64 (BitVec.ofNat 64 (k + 1))]) :
    (ptsTo polyPtr .full (gf16ListLeBytes (List.zipWith GF16.add (acc.take j0) (workRest.take j0) ++ acc.drop j0)) ∗
      ptsTo (workPtr + 2#64) .full (gf16ListLeBytes workRest) ∗ R) ⊢
    (dmCtx A dqDec cpuInv tp ab post).wpBlk 52
      [.int .w64 (BitVec.ofNat 64 j0), .int .w64 p0, .int .w64 p1,
       .int .w64 (BitVec.ofNat 64 acc.length), .int .w64 (BitVec.ofNat 64 acc.length),
       .int .w64 p4, .int .w64 p5, .int .w64 (workPtr + 2#64),
       .int .w64 p7, .int .w64 workPtr, .int .w64 polyPtr,
       .int .w64 (BitVec.ofNat 64 k)] := by
  suffices hloop : ∀ (rem j : Nat), j + rem = acc.length → 1 ≤ rem →
      (ptsTo polyPtr .full (gf16ListLeBytes (List.zipWith GF16.add (acc.take j) (workRest.take j) ++ acc.drop j)) ∗
        ptsTo (workPtr + 2#64) .full (gf16ListLeBytes workRest) ∗ R) ⊢
      (dmCtx A dqDec cpuInv tp ab post).wpBlk 53
        [.int .w64 (BitVec.ofNat 64 j), .int .w64 p0, .int .w64 p1,
         .int .w64 (BitVec.ofNat 64 acc.length), .int .w64 (BitVec.ofNat 64 acc.length),
         .int .w64 p4, .int .w64 p5, .int .w64 (workPtr + 2#64),
         .int .w64 p7, .int .w64 workPtr, .int .w64 polyPtr,
         .int .w64 (BitVec.ofNat 64 (k + 1))] by
    prog_enter
    prog_steps_block
    exact wpBlk_args_eq (by rw [show BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) by rw [BitVec.ofNat_add]])
      (hloop (acc.length - j0) j0 (by omega) (by omega))
  intro rem
  induction rem with
  | zero => intro _ _ h1; omega
  | succ rem ih =>
    intro j hsum _
    have hj_lt : j < acc.length := by omega
    have hneq_j : (BitVec.ofNat 64 acc.length == BitVec.ofNat 64 j) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : acc.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at this
      omega
    have hj1 : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by rw [BitVec.ofNat_add]
    prog_enter
    prog_steps_block
    refine entails_ite_false hneq_j ?_
    refine wpBlk_args_eq (by rw [hj1]) ?_
    set curAcc := List.zipWith GF16.add (acc.take j) (workRest.take j) ++ acc.drop j
    have hcur_len : curAcc.length = acc.length := by simp [curAcc, hlen]; omega
    have hcur_take : curAcc.take j = List.zipWith GF16.add (acc.take j) (workRest.take j) := by
      dsimp only [curAcc]
      have hl : (List.zipWith GF16.add (acc.take j) (workRest.take j)).length = j := by simp [hlen]; omega
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hcur_get : curAcc[j]'(by omega) = acc[j]'hj_lt := by
      dsimp only [curAcc]
      have hl : (List.zipWith GF16.add (acc.take j) (workRest.take j)).length = j := by simp [hlen]; omega
      rw [List.getElem_append_right (by omega)]; simp [hl]
    have hcur_drop : curAcc.drop (j + 1) = acc.drop (j + 1) := by
      dsimp only [curAcc]
      have hl : (List.zipWith GF16.add (acc.take j) (workRest.take j)).length = j := by simp [hlen]; omega
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hl, List.drop_drop,
        show j + (j + 1 - j) = j + 1 by omega]
    have hshl1 : (BitVec.ofNat 64 j) <<< 1 = BitVec.ofNat 64 (2 * j) := shl1_ofNat64 (by omega)
    rw [ptsTo_gf16_at polyPtr curAcc j (by omega) (by omega),
      ptsTo_gf16_at (workPtr + 2#64) workRest j (by omega) (by omega),
      show ptsToU16 (polyPtr + BitVec.ofNat 64 (2 * j)) .full (curAcc[j]'(by omega)).value =
        ptsToU16 (polyPtr + (BitVec.ofNat 64 j <<< 1)) .full (acc[j]'hj_lt).value by rw [hshl1, hcur_get],
      show ptsToU16 ((workPtr + 2#64) + BitVec.ofNat 64 (2 * j)) .full (workRest[j]'(by omega)).value =
        ptsToU16 ((workPtr + 2#64) + (BitVec.ofNat 64 j <<< 1)) .full (workRest[j]'(by omega)).value by rw [hshl1]]
    prog_enter
    prog_steps_block
    simp only [hshl1, ptsTo_encodeLE_w16]
    have hxor16 :
        BitVec.truncate 16 (BitVec.zeroExtend 32 (acc[j]'hj_lt).value ^^^
          BitVec.zeroExtend 32 (workRest[j]'(by omega)).value) =
        (GF16.add (acc[j]'hj_lt) (workRest[j]'(by omega))).value :=
      trunc16_xor_zext32 _ _
    set nextAcc := List.zipWith GF16.add (acc.take (j + 1)) (workRest.take (j + 1)) ++ acc.drop (j + 1)
    have hrejoin_poly :
        (ptsTo polyPtr .full (gf16ListLeBytes (curAcc.take j)) ∗
          ptsToU16 (polyPtr + BitVec.ofNat 64 (2 * j)) .full
            (GF16.add (acc[j]'hj_lt) (workRest[j]'(by omega))).value ∗
          ptsTo (polyPtr + BitVec.ofNat 64 (2 * (j + 1))) .full (gf16ListLeBytes (curAcc.drop (j + 1)))) =
        ptsTo polyPtr .full (gf16ListLeBytes nextAcc) := by
      have hnxt_eq : nextAcc = curAcc.take j ++ [GF16.add (acc[j]'hj_lt) (workRest[j]'(by omega))] ++ curAcc.drop (j + 1) := by
        dsimp only [nextAcc]; rw [hcur_take, hcur_drop, List.take_succ_eq_append_getElem hj_lt,
          List.take_succ_eq_append_getElem (by omega : j < workRest.length),
          List.zipWith_append (by simp [hlen])]
        rfl
      have hl1 : (gf16ListLeBytes (curAcc.take j)).length = 2 * j := by
        rw [gf16ListLeBytes_length, List.length_take_of_le (by omega)]; omega
      have hl2 : (gf16ListLeBytes [GF16.add (acc[j]'hj_lt) (workRest[j]'(by omega))]).length = 2 := by
        simp [gf16ListLeBytes, leBytes16]
      have hl3 : (gf16ListLeBytes (curAcc.drop (j + 1))).length = 2 * (acc.length - (j + 1)) := by
        rw [gf16ListLeBytes_length, List.length_drop, hcur_len]; omega
      rw [hnxt_eq, List.append_assoc, gf16ListLeBytes_append, gf16ListLeBytes_append,
        ptsTo_append (by rw [hl1, List.length_append, hl2, hl3]; omega), hl1,
        ptsTo_append (by rw [hl2, hl3]; omega), hl2, bv_add_ofNat_add,
        show 2 * j + 2 = 2 * (j + 1) by omega]; rfl
    have hrejoin_work :
        (ptsTo (workPtr + 2#64) .full (gf16ListLeBytes (workRest.take j)) ∗
          ptsToU16 ((workPtr + 2#64) + BitVec.ofNat 64 (2 * j)) .full (workRest[j]'(by omega)).value ∗
          ptsTo ((workPtr + 2#64) + BitVec.ofNat 64 (2 * (j + 1))) .full (gf16ListLeBytes (workRest.drop (j + 1)))) =
        ptsTo (workPtr + 2#64) .full (gf16ListLeBytes workRest) :=
      (ptsTo_gf16_at (workPtr + 2#64) workRest j (by omega) (by omega)).symm
    cases rem with
    | zero =>
      have hj_end : j + 1 = acc.length := by omega
      have hne_f : (BitVec.ofNat 64 acc.length != BitVec.ofNat 64 (j + 1)) = false := by
        rw [hj_end]; simp
      refine entails_ite_false hne_f ?_
      have hnxt_full : nextAcc = List.zipWith GF16.add acc workRest := by
        dsimp only [nextAcc]; rw [hj_end, List.take_length, List.take_of_length_le (by omega),
          List.drop_length, List.append_nil]
      rw [hxor16]
      refine Entails.trans ?_ hcont
      rw [← hnxt_full, ← hrejoin_poly, ← hrejoin_work]; sep_perm
    | succ rem' =>
      have hne_t : (BitVec.ofNat 64 acc.length != BitVec.ofNat 64 (j + 1)) = true := by
        rw [bne_iff_ne]
        intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : acc.length < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 64)] at this
        omega
      refine entails_ite_true hne_t ?_
      rw [hxor16]
      refine Entails.trans ?_ (ih (j + 1) (by omega) (by omega))
      rw [← hrejoin_poly, ← hrejoin_work]; sep_perm

private theorem ptsToU32_to_uninit (addr : BitVec 64) (v : BitVec 32) :
    ptsToU32 addr .full v ⊢ |==> ptsToUninit addr 4 := by
  unfold ptsToU32
  exact AtomSep.IPM.ptsTo_to_uninit addr (leBytes32 v)

private theorem ptsTo_uninit_of_full (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .full bs ⊢ |==> ptsToUninit addr bs.length :=
  AtomSep.IPM.ptsTo_to_uninit addr bs

private theorem not_sub1_add_eq_neg_sub (n r : Nat) (hn1 : 1 ≤ n) (hr : r ≤ n) (hn64 : n < 2 ^ 64) :
    (~~~(BitVec.ofNat 64 n - 1#64)) + BitVec.ofNat 64 r = 0#64 - BitVec.ofNat 64 (n - r) := by
  have h1 : BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64,
      Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 64)]
    omega
  rw [h1]
  have h2 : ~~~(BitVec.ofNat 64 (n - 1)) = 0#64 - BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 64), Nat.mod_eq_of_lt hn64]
    omega
  rw [h2]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn64, Nat.mod_eq_of_lt (by omega : r < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n - r < 2 ^ 64)]
  omega

private def v4BlockStartsWithConstAddLoad (blk : V4Block) (maxIdx : Nat) : Bool :=
  match blk.ops with
  | .pure (.const .w64 _) [] :: .pure (.bin .add .w64) [idx, 0] :: .load _ 0 :: _ =>
    decide (1 ≤ idx ∧ idx ≤ maxIdx)
  | _ => false

private theorem dmWpBlk_bupd_of_const_add_load {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {A : AllocIface onExit pl ctx} {dqDec : Dfrac} {cpuInv : SepProp}
    {tp : BitVec 64} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    {bid : BlockId} {ws : List (BitVec 64)} {P : SepProp} {blk : V4Block}
    (hBlk : dmL2Dead.blocks[bid]? = some blk)
    (hOk : v4BlockStartsWithConstAddLoad blk ws.length = true)
    (h : P ⊢ (dmCtx A dqDec cpuInv tp ab post).wpBlk bid (ws.map (Val.int .w64))) :
    (|==> P) ⊢ (dmCtx A dqDec cpuInv tp ab post).wpBlk bid (ws.map (Val.int .w64)) := by
  refine Entails.trans (bupd_mono h) ?_
  dsimp only [MidBlockCtx.wpBlk]
  refine Entails.trans
    (bupd_mono (ProofLib.V4.wpBlockTerm_elim
      (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dmProg (dmExt A dqDec cpuInv) { tlsBase := tp } (fun o _ => onExit o)) ..))
    (Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold
      (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dmProg (dmExt A dqDec cpuInv) { tlsBase := tp } (fun o _ => onExit o)) ..))
  unfold v4BlockStartsWithConstAddLoad at hOk
  split at hOk
  · rename_i c idx w rest hO
    simp only [decide_eq_true_eq] at hOk
    rcases hOk with ⟨hidx1, hidx_le⟩
    dsimp only [ProofLib.V4.wpBlockStep]
    rw [hBlk]; dsimp only; rw [hO]
    have hidx_lt : idx - 1 < ws.reverse.length := by
      rw [List.length_reverse]
      exact Nat.sub_lt_left_of_lt_add hidx1 (by rw [Nat.add_comm]; exact Nat.lt_succ_of_le hidx_le)
    have hget : ProofLib.V4.envGet (Val.int W.w64 c :: (ws.map (Val.int .w64)).reverse) idx =
        Val.int W.w64 (ws.reverse[idx - 1]'hidx_lt) := by
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hidx1) with ⟨k, hk⟩
      subst hk
      dsimp only [ProofLib.V4.envGet]
      rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, ← List.map_reverse,
        List.getElem?_eq_getElem (by rw [List.length_map]; exact hidx_lt)]
      simp
    have hstep : ∀ (A' : ProofLib.V4.V4Arch SepProp) (envCtx' : A'.EnvCtx) (cfg' : A'.CallCfg)
        (onExit' : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A'.DivW) → Prop)
        (k' : List Val → SepProp),
        A'.logic.Entails
          (A'.logic.bupd (A'.logic.sepConj (A'.emitLeak .erased (.blockEntry bid))
            (ProofLib.V4.wpOps A' .erased envCtx' cfg' ab onExit'
              (.pure (.const .w64 c) [] :: .pure (.bin .add .w64) [idx, 0] :: .load w 0 :: rest)
              (ws.map (Val.int .w64)).reverse k')))
          (A'.logic.sepConj (A'.emitLeak .erased (.blockEntry bid))
            (ProofLib.V4.wpOps A' .erased envCtx' cfg' ab onExit'
              (.pure (.const .w64 c) [] :: .pure (.bin .add .w64) [idx, 0] :: .load w 0 :: rest)
              (ws.map (Val.int .w64)).reverse k')) := by
      intro A' envCtx' cfg' onExit' k'
      dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpOp, ProofLib.V4.evalCorePureOp,
        ProofLib.V4.envGetList, List.map, ProofLib.V4.BinOp.isDiv, Bool.false_eq_true, ↓reduceIte]
      rw [hget]
      dsimp only [ProofLib.V4.envGet, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp,
        ProofLib.V4.wpOps, ProofLib.V4.wpOp]
      simp only [A'.emitLeak_erased, A'.logic.emp_sepConj]
      exact ProofLib.V4.uninitBupd_bupd A'.logic _
    exact hstep (ProofLib.Core.V5.progArch arm64V4Arch .erased dmProg (dmExt A dqDec cpuInv)
      { tlsBase := tp } (fun o _ => onExit o)) _ _ _ _
  · simp at hOk

private theorem entails_lhs_eq {P1 P2 Q : SepProp} (heq : P1 = P2) (h : P2 ⊢ Q) : P1 ⊢ Q :=
  heq ▸ h

private theorem entails_exists_nested {α : Type _} {P : α → SepProp} {Q1 Q2 R : SepProp}
    (h : ∀ x, (P x ∗ Q1 ∗ Q2) ⊢ R) : (((∃ₛ x, P x) ∗ Q1) ∗ Q2) ⊢ R := by
  rw [sepConj_assoc, AtomSep.sepExists_sepConj_left]
  exact sepExists_elim h

private theorem entails_pure_nested {φ : Prop} {P Q R : SepProp}
    (h : φ → (P ∗ Q) ⊢ R) : ((⌜φ⌝ ∗ P) ∗ Q) ⊢ R := by
  rw [sepConj_assoc]; exact pure_sepConj_elim_left h

private theorem entails_drop_mc_post {dst src : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {r0 : BitVec 64} {F Q : SepProp}
    (h : (ptsTo dst .full bs ∗ ptsTo src dq bs ∗ F) ⊢ Q) :
    ((ptsTo dst .full bs ∗ ptsTo src dq bs ∗ ⌜r0 = dst⌝) ∗ F) ⊢ Q :=
  Entails.trans (by sep_perm) (Entails.trans (AtomSep.sepConj_elim_right ⌜r0 = dst⌝ _) h)

private theorem dm_blk44 : dmL2Dead.blocks[44]? = some {
    params := List.replicate 9 (.int .w64),
    ops := [
      .pure (.bin .add .w64) [8, 3],
      .pure (.const .w64 1#64) [],
      .pure (.cmp .eq .w64) [8, 0],
      .pure (.const .w64 0xffffffffffffffc8#64) [],
      .pure (.bin .add .w64) [11, 0],
      .store .w64 0 4
    ],
    term := .condBr 2 60 [12, 11, 10, 9, 7, 6] 45 [13, 12, 11, 10, 4, 9, 8, 7, 6, 5] } :=
  dm_blk_eq% 44

private theorem dm_blk46 : dmL2Dead.blocks[46]? = some {
    params := List.replicate 10 (.int .w64),
    ops := [
      .pure (.bin .add .w64) [9, 3],
      .pure (.const .w64 2#64) [],
      .pure (.bin .add .w64) [3, 0],
      .pure (.const .w64 1#64) [],
      .pure (.const .w64 1#64) [],
      .pure (.bin .sub .w64) [4, 0],
      .pure (.cmp .ult .w64) [0, 12],
      .pure (.select (.int .w64)) [0, 1, 13],
      .pure (.const .w64 1#64) [],
      .pure (.bin .shl .w64) [1, 0],
      .pure (.const .w64 1#64) [],
      .pure (.bin .add .w64) [3, 0],
      .pure (.un .not .w64) [4],
      .pure (.allocaAddr 0 40) [],
      .store .w64 0 2,
      .pure (.bin .add .w64) [15, 4],
      .pure (.bin .add .w64) [15, 5],
      .pure (.const .w64 4#64) [],
      .pure (.bin .add .w64) [2, 0],
      .pure (.const .w64 2#64) [],
      .pure (.bin .add .w64) [3, 0],
      .pure (.const .w64 16#64) [],
      .pure (.cmp .ult .w64) [21, 3],
      .pure (.cmp .uge .w64) [19, 2],
      .pure (.constBool true) [],
      .pure (.select .bool) [2, 1, 0],
      .pure (.const .w32 0#32) [],
      .pure (.const .w32 1#32) [],
      .pure (.select (.int .w32)) [2, 1, 0],
      .pure (.allocaAddr 0 36) [],
      .store .w32 0 1,
      .pure (.const .w64 15#64) [],
      .pure (.bin .and .w64) [18, 0],
      .pure (.const .w64 0#64) [],
      .pure (.cmp .eq .w64) [1, 0],
      .pure (.select (.int .w64)) [0, 12, 2],
      .pure (.bin .sub .w64) [22, 0],
      .pure (.bin .add .w64) [22, 1],
      .pure (.allocaAddr 0 16) [],
      .store .w64 0 1,
      .pure (.const .w64 8#64) [],
      .pure (.bin .add .w64) [1, 0],
      .store .w64 0 4
    ],
    term := .br 47 [47, 46, 45, 44, 43, 36, 41, 40, 39, 35] } :=
  dm_blk_eq% 46

set_option maxHeartbeats 1200000 in
/-- Interpolation path (`blk 36 .. blk 64 -> blk 65`): interpolates `pts = pointsVecs[idx]`
    and stores `some (polyLagrangeInterpVal pts)` into `polys[idx]`. -/
private theorem dm_sub1_ult {n : Nat} (h2 : 2 ≤ n) (hlt : n < 2 ^ 63) :
    (BitVec.ofNat 64 n - 1#64).ult (BitVec.ofNat 64 n) = true := by
  have hs : BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 64)]
    omega
  rw [hs]; simp only [BitVec.ult, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  simp; omega

private theorem dm_rem16_bv {n : Nat} (hlt : n < 2 ^ 63) :
    (if ((BitVec.ofNat 64 n) &&& 15#64 == 0#64) = true then 16#64 else (BitVec.ofNat 64 n) &&& 15#64) =
      BitVec.ofNat 64 (if n % 16 = 0 then 16 else n % 16) := by
  rw [and15_ofNat64 (by omega)]
  by_cases h0 : n % 16 = 0
  · simp [h0]
  · have hne0 : (BitVec.ofNat 64 (n % 16) == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n % 16 < 2 ^ 64)] at this; omega
    simp [h0, hne0]

private theorem dm_nVec_bv {n : Nat} (h2 : 2 ≤ n) (hlt : n < 2 ^ 63) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 (if n % 16 = 0 then 16 else n % 16) =
      BitVec.ofNat 64 (n - (if n % 16 = 0 then 16 else n % 16)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by split <;> omega : (if n % 16 = 0 then 16 else n % 16) < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n - (if n % 16 = 0 then 16 else n % 16) < 2 ^ 64)]
  split <;> omega

private theorem dm_nVec_ge16 {n : Nat} (h17 : 17 ≤ n) :
    16 ≤ n - (if n % 16 = 0 then 16 else n % 16) := by split <;> omega

private theorem dm_nVec_lt {n : Nat} (h17 : 17 ≤ n) :
    n - (if n % 16 = 0 then 16 else n % 16) < n := by split <;> omega

private theorem dm_nVec_div {n : Nat} (h17 : 17 ≤ n) :
    (n - (if n % 16 = 0 then 16 else n % 16)) % 16 = 0 := by split <;> omega

private theorem v5_interp_from_36 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : AllocIface onExit pl ctx) (dqDec : Dfrac) (cpuInv : SepProp)
    (tp : BitVec 64) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (selfPtr pvPtr ptsPtr : BitVec 64) (pts : List Pt)
    (idx x outCap outLen ptsNeeded pa sa : Nat) (R : SepProp)
    (hidx16 : idx < 16) (hpts_pos : 1 ≤ pts.length)
    (hreq_ok : 2 * (pts.length + 1) ≤ A.maxReq)
    (hpa_ok : A.allocPhys (2 * pts.length) + A.allocPhys (2 * (pts.length + 1)) +
      A.allocPhys (2 * (pts.length + 1)) ≤ pa)
    (hsa_ok : A.allocSlots (2 * pts.length) + A.allocSlots (2 * (pts.length + 1)) +
      A.allocSlots (2 * (pts.length + 1)) ≤ sa)
    (hcont :
      let pa' := pa - A.allocPhys (2 * pts.length) - A.allocPhys (2 * (pts.length + 1)) - A.allocPhys (2 * (pts.length + 1))
      let sa' := sa - A.allocSlots (2 * pts.length) - A.allocSlots (2 * (pts.length + 1)) - A.allocSlots (2 * (pts.length + 1))
      (ptsToUninit (ab 0) 64 ∗
        ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 ptsNeeded) ∗
        ptsToUninit (ab 0 + 72#64) 16 ∗
        ptsToU64 (ab 0 + 104#64) .full pvPtr ∗
        ptsToU64 (ab 0 + 112#64) .full 16#64 ∗
        ptsToU64 (pvPtr + BitVec.ofNat 64 (idx * 16)) .full ptsPtr ∗
        ptsToU64 (pvPtr + BitVec.ofNat 64 (idx * 16) + 8#64) .full (BitVec.ofNat 64 pts.length) ∗
        PolyOwn A.Block (ab 0 + BitVec.ofNat 64 (120 + idx * 24)) .full (polyLagrangeInterpVal pts) ∗
        ptsToUninit (ab 0 + 528#64) 72 ∗
        ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗
        A.Heap pa' sa' ∗ cpuInv ∗ R) ⊢
      (dmCtx A dqDec cpuInv tp ab post).wpBlk 65
        [.int .w64 (ab 0 + 624#64), .int .w64 (BitVec.ofNat 64 ptsNeeded), .int .w64 24#64,
         .int .w64 selfPtr, .int .w64 (ab 0 + BitVec.ofNat 64 (120 + idx * 24)),
         .int .w64 (BitVec.ofNat 64 x), .int .w64 (ab 0 + 120#64)]) :
    (ptsToUninit (ab 0) 64 ∗
      ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 ptsNeeded) ∗
      ptsToUninit (ab 0 + 72#64) 16 ∗
      ptsToU64 (ab 0 + 104#64) .full pvPtr ∗
      ptsToU64 (ab 0 + 112#64) .full 16#64 ∗
      ptsToU64 (pvPtr + BitVec.ofNat 64 (idx * 16)) .full ptsPtr ∗
      ptsToU64 (pvPtr + BitVec.ofNat 64 (idx * 16) + 8#64) .full (BitVec.ofNat 64 pts.length) ∗
      OptPolyOwn A.Block (ab 0 + BitVec.ofNat 64 (120 + idx * 24)) none ∗
      ptsToUninit (ab 0 + 528#64) 72 ∗
      ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗
      A.Heap pa sa ∗ cpuInv ∗ R) ⊢
    (dmCtx A dqDec cpuInv tp ab post).wpBlk 36
      [.int .w64 (BitVec.ofNat 64 idx), .int .w64 (ab 0 + 624#64),
       .int .w64 (BitVec.ofNat 64 outCap), .int .w64 (BitVec.ofNat 64 outLen),
       .int .w64 (BitVec.ofNat 64 ptsNeeded), .int .w64 24#64,
       .int .w64 selfPtr, .int .w64 (ab 0 + BitVec.ofNat 64 (120 + idx * 24)),
       .int .w64 (BitVec.ofNat 64 x), .int .w64 (ab 0 + 120#64)] := by
  let a0 := ab 0
  have hmax := A.maxReq_le
  have hpts_lt63 : 2 * (pts.length + 1) < 2 ^ 63 := by dsimp [MAX_MALLOC_REQ] at hmax; omega
  have hn_lt63 : pts.length < 2 ^ 63 := by omega
  have hshl4 : (BitVec.ofNat 64 idx) <<< 4 = BitVec.ofNat 64 (idx * 16) := shl4_ofNat64 (by omega)
  have hshl1_n : (BitVec.ofNat 64 pts.length) <<< 1 = BitVec.ofNat 64 (2 * pts.length) := shl1_ofNat64 (by omega)
  have hshl1_n1 : (BitVec.ofNat 64 (pts.length + 1)) <<< 1 = BitVec.ofNat 64 (2 * (pts.length + 1)) := shl1_ofNat64 (by omega)
  -- `blk 36`: bounds check `idx < 16`
  prog_enter
  prog_steps_block
  have hidx_uge_f : (16#64 : BitVec 64).ule (BitVec.ofNat 64 idx) = false := by
    simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
    simp [show ¬ (16 ≤ idx) by omega]
  refine entails_ite_false hidx_uge_f ?_
  -- `blk 37`: load `pts.length` from `pvPtr + idx * 16 + 8`
  prog_enter
  rw [show ptsToU64 (pvPtr + BitVec.ofNat 64 (idx * 16) + 8#64) .full (BitVec.ofNat 64 pts.length) =
      ptsToU64 (pvPtr + (BitVec.ofNat 64 idx <<< 4) + 8#64) .full (BitVec.ofNat 64 pts.length) by rw [hshl4]]
  prog_steps_block
  have hn_eq0_f : (BitVec.ofNat 64 pts.length == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    have := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pts.length < 2 ^ 64)] at this
    omega
  refine entails_ite_false hn_eq0_f ?_
  -- `blk 38`: load `ptsPtr`, call shim + `__rust_alloc(2 * n, 2)` -> `polyPtr`
  prog_enter
  rw [show ptsToU64 (pvPtr + BitVec.ofNat 64 (idx * 16)) .full ptsPtr =
      ptsToU64 (pvPtr + (BitVec.ofNat 64 idx <<< 4)) .full ptsPtr by rw [hshl4]]
  prog_steps_block
  prog_ext_call! (dmExt_calls_shim A dqDec cpuInv) => _
  prog_steps_block
  rw [hshl1_n]
  have hreq1_eq : ([BitVec.ofNat 64 (2 * pts.length), 2#64].getD 0 0#64).toNat =
      2 * pts.length := by
    simp [BitVec.toNat_ofNat]; omega
  have halign2_eq : ([BitVec.ofNat 64 (2 * pts.length), 2#64].getD 1 0#64).toNat = 2 := by
    simp
  prog_ext_call! (dmExt_calls_alloc A dqDec cpuInv pa sa) => polyPtr
  · rw [hreq1_eq, halign2_eq]
    exact ⟨by omega, by omega, by decide, by omega, by omega, by omega⟩
  refine entails_lhs_eq (by rw [hreq1_eq]) ?_
  rw [sepConj_assoc]; apply pure_sepConj_elim_left
  intro ⟨hpoly_ne, hpoly_al, _hpoly_va, hpoly_bnd⟩
  prog_steps_block
  have hpoly_eq0_f : (polyPtr == 0#64) = false := by rw [beq_eq_false_iff_ne]; exact hpoly_ne
  refine entails_ite_false hpoly_eq0_f ?_
  -- `blk 39`: store `poly` header at `a0 + 552..576`, call `lagrange_interpolate_prepare(a0 + 576, ptsPtr, n)`
  have ha528_split : ptsToUninit (a0 + 528#64) 72 =
      (ptsToUninit (a0 + 528#64) 24 ∗ ptsToUninit (a0 + 552#64) 8 ∗
        ptsToUninit (a0 + 560#64) 8 ∗ ptsToUninit (a0 + 568#64) 8 ∗
        ptsToUninit (a0 + 576#64) 24) := by
    rw [show (72 : Nat) = 24 + (8 + (8 + (8 + 24))) from rfl,
      ptsToUninit_add (by decide), ptsToUninit_add (by decide),
      ptsToUninit_add (by decide), ptsToUninit_add (by decide),
      show a0 + 528#64 + BitVec.ofNat 64 24 = a0 + 552#64 by rw [BitVec.add_assoc]; rfl,
      show a0 + 552#64 + BitVec.ofNat 64 8 = a0 + 560#64 by rw [BitVec.add_assoc]; rfl,
      show a0 + 560#64 + BitVec.ofNat 64 8 = a0 + 568#64 by rw [BitVec.add_assoc]; rfl,
      show a0 + 568#64 + BitVec.ofNat 64 8 = a0 + 576#64 by rw [BitVec.add_assoc]; rfl]
  have ha552_eq : a0 + 624#64 + 0xffffffffffffffb8#64 = a0 + 552#64 := by rw [BitVec.add_assoc]; rfl
  have ha560_eq : a0 + 624#64 + 0xffffffffffffffb8#64 + 8#64 = a0 + 560#64 := by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have ha568_eq : a0 + 624#64 + 0xffffffffffffffc8#64 = a0 + 568#64 := by rw [BitVec.add_assoc]; rfl
  have ha576_eq : a0 + 624#64 + 0xffffffffffffffd0#64 = a0 + 576#64 := by rw [BitVec.add_assoc]; rfl
  have ha584_eq : a0 + 624#64 + 0xffffffffffffffd8#64 = a0 + 584#64 := by rw [BitVec.add_assoc]; rfl
  have ha592_eq : a0 + 624#64 + 0xffffffffffffffe0#64 = a0 + 592#64 := by rw [BitVec.add_assoc]; rfl
  have ha528_eq : a0 + 624#64 + 0xffffffffffffffa0#64 = a0 + 528#64 := by rw [BitVec.add_assoc]; rfl
  have ha544_eq : a0 + 624#64 + 0xffffffffffffffb0#64 = a0 + 544#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha528_split, ← ha552_eq, ← ha560_eq, ← ha568_eq]
  prog_enter
  prog_steps_block
  set pa1 := pa - A.allocPhys (2 * pts.length)
  set sa1 := sa - A.allocSlots (2 * pts.length)
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1
    (P := dmProg) (ext := dmExt A dqDec cpuInv) (cfg := { tlsBase := tp }) (onExit := onExit)
    (xs := [a0 + 576#64, ptsPtr, BitVec.ofNat 64 pts.length])
    (F := ptsToU64 (a0 + 624#64 + 0xffffffffffffffc8#64) .full 0#64 ∗
      ptsToU64 (a0 + 624#64 + 0xffffffffffffffb8#64 + 8#64) .full polyPtr ∗
      ptsToU64 (a0 + 624#64 + 0xffffffffffffffb8#64) .full (BitVec.ofNat 64 pts.length) ∗
      ptsToUninit polyPtr (2 * pts.length) ∗ A.Block polyPtr (2 * pts.length) ∗
      ptsToUninit a0 64 ∗ ptsToU64 (a0 + 64#64) .full (BitVec.ofNat 64 ptsNeeded) ∗
      ptsToUninit (a0 + 72#64) 16 ∗ ptsToU64 (a0 + 104#64) .full pvPtr ∗
      ptsToU64 (a0 + 112#64) .full 16#64 ∗
      ptsToU64 (pvPtr + (BitVec.ofNat 64 idx <<< 4)) .full ptsPtr ∗
      ptsToU64 (pvPtr + (BitVec.ofNat 64 idx <<< 4) + 8#64) .full (BitVec.ofNat 64 pts.length) ∗
      OptPolyOwn A.Block (a0 + BitVec.ofNat 64 (120 + idx * 24)) none ∗
      ptsToUninit (a0 + 528#64) 24 ∗ R) rfl
    (dmExt_calls_prep A dqDec cpuInv (a0 + 576#64) ptsPtr pts pa1 sa1)
    rfl rfl ?_ ?_
  · dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    refine Entails.trans ?_ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hreq_ok, by omega, by omega⟩ Entails.rfl))
    sep_perm
  intro _prepRet
  dsimp only [PolyLagrangePrepRawPostGen]
  refine entails_exists_nested fun prepPtr =>
    entails_pure_nested fun ⟨_hprep24, hprep_ne, _hprep_al, hprep_bnd⟩ => ?_
  refine entails_lhs_eq (by
    rw [show ptsToU64 (a0 + 576#64 + 16#64) .full (BitVec.ofNat 64 (pts.length + 1)) =
        ptsToU64 (a0 + 624#64 + 0xffffffffffffffe0#64) .full (BitVec.ofNat 64 (pts.length + 1)) by
      rw [ha592_eq, BitVec.add_assoc]; rfl]) ?_
  prog_steps_block
  have hn1_eq0_f : (BitVec.ofNat 64 (pts.length + 1) == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    have := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pts.length + 1 < 2 ^ 64)] at this
    omega
  refine entails_ite_false hn1_eq0_f ?_
  -- `blk 40`: load `prepPtr`, alloc `workPtr` (`2 * (n + 1)` bytes, align 2)
  rw [show ptsToU64 (a0 + 576#64 + 8#64) .full prepPtr =
      ptsToU64 (a0 + 624#64 + 0xffffffffffffffd8#64) .full prepPtr by
    rw [ha584_eq, BitVec.add_assoc]; rfl]
  prog_enter
  prog_steps_block
  prog_ext_call! (dmExt_calls_shim A dqDec cpuInv) => _
  prog_steps_block
  rw [hshl1_n1]
  set pa2 := pa1 - A.allocPhys (2 * (pts.length + 1))
  set sa2 := sa1 - A.allocSlots (2 * (pts.length + 1))
  have hreq2_eq : ([BitVec.ofNat 64 (2 * (pts.length + 1)), BitVec.zeroExtend W.w64.bits 2#32].getD 0 0#64).toNat =
      2 * (pts.length + 1) := by
    simp [BitVec.toNat_ofNat]; omega
  have halign2_eq2 : ([BitVec.ofNat 64 (2 * (pts.length + 1)), BitVec.zeroExtend W.w64.bits 2#32].getD 1 0#64).toNat = 2 := by
    simp
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1
    (P := dmProg) (ext := dmExt A dqDec cpuInv) (cfg := { tlsBase := tp }) (onExit := onExit)
    (xs := [BitVec.ofNat 64 (2 * (pts.length + 1)), BitVec.zeroExtend W.w64.bits 2#32])
    (F := ptsToU64 (a0 + 576#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
      ptsToU64 (a0 + 624#64 + 0xffffffffffffffd8#64) .full prepPtr ∗
      ptsToU64 (a0 + 624#64 + 0xffffffffffffffe0#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
      ptsTo prepPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ∗
      A.Block prepPtr (2 * (pts.length + 1)) ∗
      ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗ cpuInv ∗
      ptsToU64 (a0 + 624#64 + 0xffffffffffffffc8#64) .full 0#64 ∗
      ptsToU64 (a0 + 624#64 + 0xffffffffffffffb8#64 + 8#64) .full polyPtr ∗
      ptsToU64 (a0 + 624#64 + 0xffffffffffffffb8#64) .full (BitVec.ofNat 64 pts.length) ∗
      ptsToUninit polyPtr (2 * pts.length) ∗ A.Block polyPtr (2 * pts.length) ∗
      ptsToUninit a0 64 ∗ ptsToU64 (a0 + 64#64) .full (BitVec.ofNat 64 ptsNeeded) ∗
      ptsToUninit (a0 + 72#64) 16 ∗ ptsToU64 (a0 + 104#64) .full pvPtr ∗
      ptsToU64 (a0 + 112#64) .full 16#64 ∗
      ptsToU64 (pvPtr + (BitVec.ofNat 64 idx <<< 4)) .full ptsPtr ∗
      ptsToU64 (pvPtr + (BitVec.ofNat 64 idx <<< 4) + 8#64) .full (BitVec.ofNat 64 pts.length) ∗
      OptPolyOwn A.Block (a0 + BitVec.ofNat 64 (120 + idx * 24)) none ∗
      ptsToUninit (a0 + 528#64) 24 ∗ R) rfl
    (dmExt_calls_alloc A dqDec cpuInv pa2 sa2) rfl rfl ?_ ?_
  · dsimp only
    rw [hreq2_eq, halign2_eq2]
    refine Entails.trans ?_ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨by omega, by omega, by decide, by omega, by omega, by omega⟩ Entails.rfl))
    sep_perm
  intro workPtr
  dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
  refine entails_lhs_eq (by rw [show (BitVec.ofNat 64 (2 * (pts.length + 1))).toNat = 2 * (pts.length + 1) by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]]) ?_
  refine entails_pure_nested fun ⟨hwork_ne, _hwork_al, _hwork_va, hwork_bnd⟩ => ?_
  prog_steps_block
  have hwork_eq0_f : (workPtr == 0#64) = false := by rw [beq_eq_false_iff_ne]; exact hwork_ne
  refine entails_ite_false hwork_eq0_f ?_
  -- `blk 41`: split `a0` scratch (`0..64` and `72..88`), `memcpy(workPtr, prepPtr, 2*(n+1))`, `comp(workPtr, n+1, ptsPtr, n, 0)`
  have ha0_64_sp : ptsToUninit a0 64 =
      (ptsToUninit a0 8 ∗ ptsToUninit (a0 + 8#64) 8 ∗ ptsToUninit (a0 + 16#64) 32 ∗
        ptsToUninit (a0 + 48#64) 8 ∗ ptsToUninit (a0 + 56#64) 8) := by
    rw [show ptsToUninit a0 64 = ptsToUninit a0 (8 + (8 + (32 + (8 + 8)))) from rfl,
      ptsToUninit_add (by decide), ptsToUninit_add (by decide),
      ptsToUninit_add (by decide), ptsToUninit_add (by decide),
      show a0 + BitVec.ofNat 64 8 = a0 + 8#64 from rfl,
      show a0 + 8#64 + BitVec.ofNat 64 8 = a0 + 16#64 by rw [BitVec.add_assoc]; rfl,
      show a0 + 16#64 + BitVec.ofNat 64 32 = a0 + 48#64 by rw [BitVec.add_assoc]; rfl,
      show a0 + 48#64 + BitVec.ofNat 64 8 = a0 + 56#64 by rw [BitVec.add_assoc]; rfl]
  have ha72_sp : ptsToUninit (a0 + 72#64) 16 =
      (ptsToUninit (a0 + 72#64) 8 ∗ ptsToUninit (a0 + 80#64) 8) := by
    rw [show ptsToUninit (a0 + 72#64) 16 = ptsToUninit (a0 + 72#64) (8 + 8) from rfl,
      ptsToUninit_add (by decide),
      show a0 + 72#64 + BitVec.ofNat 64 8 = a0 + 80#64 by rw [BitVec.add_assoc]; rfl]
  rw [ha0_64_sp, ha72_sp]
  have hprep_bytes_len : (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients).length = 2 * (pts.length + 1) := by
    rw [gf16ListLeBytes_length, polyLagrangePrepVal_length]; omega
  let F_base : SepProp :=
    ptsToUninit a0 8 ∗ ptsToU64 (a0 + 64#64) .full (BitVec.ofNat 64 ptsNeeded) ∗
    ptsToU64 (a0 + 104#64) .full pvPtr ∗ ptsToU64 (a0 + 112#64) .full 16#64 ∗
    ptsToU64 (pvPtr + (BitVec.ofNat 64 idx <<< 4)) .full ptsPtr ∗
    ptsToU64 (pvPtr + (BitVec.ofNat 64 idx <<< 4) + 8#64) .full (BitVec.ofNat 64 pts.length) ∗
    OptPolyOwn A.Block (a0 + BitVec.ofNat 64 (120 + idx * 24)) none ∗
    ptsToUninit (a0 + 528#64) 24 ∗
    ptsToU64 (a0 + 624#64 + 0xffffffffffffffb8#64) .full (BitVec.ofNat 64 pts.length) ∗
    ptsToU64 (a0 + 624#64 + 0xffffffffffffffb8#64 + 8#64) .full polyPtr ∗
    ptsToU64 (a0 + 576#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
    ptsToU64 (a0 + 624#64 + 0xffffffffffffffd8#64) .full prepPtr ∗
    ptsToU64 (a0 + 624#64 + 0xffffffffffffffe0#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
    A.Block polyPtr (2 * pts.length) ∗ A.Block prepPtr (2 * (pts.length + 1)) ∗
    A.Block workPtr (2 * (pts.length + 1)) ∗
    A.Heap (pa2 - A.allocPhys (2 * (pts.length + 1))) (sa2 - A.allocSlots (2 * (pts.length + 1))) ∗ R
  prog_enter
  prog_steps_block
  have h2n1_toNat : (BitVec.ofNat 64 (2 * (pts.length + 1))).toNat = 2 * (pts.length + 1) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1
    (P := dmProg) (ext := dmExt A dqDec cpuInv) (cfg := { tlsBase := tp }) (onExit := onExit)
    (xs := [workPtr, prepPtr, BitVec.ofNat 64 (2 * (pts.length + 1))])
    (F := ptsToU64 (a0 + 8#64) .full (a0 + BitVec.ofNat 64 (120 + idx * 24)) ∗
      ptsToUninit (a0 + 16#64) 32 ∗ ptsToUninit (a0 + 48#64) 8 ∗ ptsToUninit (a0 + 56#64) 8 ∗
      ptsToU64 (a0 + 72#64) .full prepPtr ∗ ptsToUninit (a0 + 80#64) 8 ∗
      ptsToU64 (a0 + 624#64 + 0xffffffffffffffc8#64) .full 0#64 ∗
      ptsToUninit polyPtr (2 * pts.length) ∗ ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗ cpuInv ∗ F_base) rfl
    (dmExt_calls_memcpy A dqDec cpuInv .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients)) rfl rfl ?_ ?_
  · dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [h2n1_toNat]
    refine Entails.trans ?_ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨hprep_bytes_len, by omega, by omega⟩ Entails.rfl))
    dsimp only [F_base]; sep_perm
  intro _mc1
  dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  prog_steps_block
  have hprep_len : (polyLagrangePrepVal pts).coefficients.length = pts.length + 1 := polyLagrangePrepVal_length pts
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0
    (P := dmProg) (ext := dmExt A dqDec cpuInv) (cfg := { tlsBase := tp }) (onExit := onExit)
    (xs := [workPtr, BitVec.ofNat 64 (pts.length + 1), ptsPtr, BitVec.ofNat 64 pts.length, 0#64])
    (F := ptsToU64 (a0 + 8#64) .full (a0 + BitVec.ofNat 64 (120 + idx * 24)) ∗
      ptsToUninit (a0 + 16#64) 32 ∗ ptsToU64 (a0 + 48#64) .full ptsPtr ∗ ptsToUninit (a0 + 56#64) 8 ∗
      ptsToU64 (a0 + 72#64) .full prepPtr ∗ ptsToUninit (a0 + 80#64) 8 ∗
      ptsToU64 (a0 + 624#64 + 0xffffffffffffffc8#64) .full 0#64 ∗
      ptsToUninit polyPtr (2 * pts.length) ∗
      ptsTo prepPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ∗ F_base) rfl
    (dmExt_calls_comp A dqDec cpuInv workPtr ptsPtr pts 0 (by omega)) rfl rfl ?_ ?_
  · dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    refine Entails.trans ?_ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, by omega⟩ Entails.rfl))
    refine Entails.trans (by sep_perm) (AtomSep.sepConj_elim_right ⌜_mc1 = workPtr⌝ _)
  prog_steps_block
  have hn1_sub1 : BitVec.ofNat 64 (pts.length + 1) - 1#64 = BitVec.ofNat 64 pts.length := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : pts.length + 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : pts.length < 2 ^ 64)]
    omega
  have hand_n : BitVec.ofNat 64 pts.length &&& 0x7fffffffffffffff#64 = BitVec.ofNat 64 pts.length :=
    and_isize_max_ofNat64 hn_lt63
  have hnot_ugt : (BitVec.ofNat 64 pts.length).ult (BitVec.ofNat 64 pts.length) = false := by
    simp [BitVec.ult]
  refine entails_ite_false (by rw [hn1_sub1, hand_n]; exact hnot_ugt) ?_
  refine wpBlk_args_eq (by rw [hn1_sub1, hand_n]) ?_
  -- `blk 42`: check `((n + 1) &&& 0x7fff...) == 1` (false since `n ≥ 1`) -> `blk 43`
  prog_enter
  prog_steps_block
  have hand_n1 : BitVec.ofNat 64 (pts.length + 1) &&& 0x7fffffffffffffff#64 =
      BitVec.ofNat 64 (pts.length + 1) := and_isize_max_ofNat64 (by omega)
  have hn1_ne1 : (BitVec.ofNat 64 (pts.length + 1) == 1#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    have := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pts.length + 1 < 2 ^ 64)] at this
    omega
  refine entails_ite_false (by rw [hand_n1]; exact hn1_ne1) ?_
  -- `blk 43`: `memcpy(polyPtr, workPtr + 2, 2 * n)` from `comp0 = w0 :: rest0`
  set comp0 := (polyLagrangeCompVal (polyLagrangePrepVal pts) pts 0).coefficients
  have hcomp0_len : comp0.length = pts.length + 1 := by
    dsimp [comp0]; rw [polyLagrangeCompVal_length, hprep_len]
  rcases hcomp0_eq : comp0 with _ | ⟨w0, rest0⟩
  · simp [hcomp0_eq] at hcomp0_len
  have hrest0_len : rest0.length = pts.length := by simp [hcomp0_eq] at hcomp0_len; omega
  have hrest0_bytes_len : (gf16ListLeBytes rest0).length = 2 * pts.length := by
    rw [gf16ListLeBytes_length, hrest0_len]; omega
  rw [ptsTo_gf16_head_tail workPtr w0 rest0 (by omega)]
  prog_enter
  prog_steps_block
  have h2n_toNat : (BitVec.ofNat 64 (2 * pts.length)).toNat = 2 * pts.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1
    (P := dmProg) (ext := dmExt A dqDec cpuInv) (cfg := { tlsBase := tp }) (onExit := onExit)
    (xs := [polyPtr, workPtr + 2#64, BitVec.ofNat 64 (2 * pts.length)])
    (F := ptsToU64 (a0 + 8#64) .full (a0 + BitVec.ofNat 64 (120 + idx * 24)) ∗
      ptsToUninit (a0 + 16#64) 32 ∗ ptsToU64 (a0 + 48#64) .full ptsPtr ∗
      ptsToU64 (a0 + 56#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
      ptsToU64 (a0 + 72#64) .full prepPtr ∗
      ptsToU64 (a0 + 80#64) .full (BitVec.ofNat 64 (2 * (pts.length + 1))) ∗
      ptsToU64 (a0 + 624#64 + 0xffffffffffffffc8#64) .full 0#64 ∗
      ptsToU16 workPtr .full w0.value ∗
      ptsTo prepPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ∗
      ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗ cpuInv ∗ F_base) rfl
    (dmExt_calls_memcpy A dqDec cpuInv .full (gf16ListLeBytes rest0))
    (by
      dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]
      simp [hshl1_n]) rfl ?_ ?_
  · dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [h2n_toNat]
    have hwork2_bnd : (workPtr + 2#64).toNat + 2 * pts.length ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine Entails.trans ?_ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨hrest0_bytes_len, by simpa using hpoly_bnd, hwork2_bnd⟩ Entails.rfl))
    sep_perm
  intro _mc2
  dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  refine entails_drop_mc_post ?_
  prog_steps_block
  -- `blk 44`: store `0 + n` at `a0 + 568`, check `n == 1` -> `blk 60` or `blk 45`
  refine ProofLib.V4.Tactics.wpBlockTerm_enter_erased
    (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dmProg (dmExt A dqDec cpuInv) { tlsBase := tp } (fun o _ => onExit o))
    dm_blk44 ?_
  prog_steps_block
  dsimp only [F_base]
  -- Shared epilogue `hblk60`: given any `finCoeffs` and `R_extra` reclaiming to `a0+16..48` & `workPtr`, finishes `blk 60..64 -> blk 65`!
  have hblk60 : ∀ (finCoeffs : List GF16) (R_extra : SepProp),
      finCoeffs.length = pts.length →
      finCoeffs = (polyLagrangeInterpVal pts).coefficients →
      (R_extra ⊢ |==> (ptsToUninit (a0 + 16#64) 32 ∗ ptsToUninit workPtr (2 * (pts.length + 1)))) →
      (ptsToUninit a0 8 ∗ ptsToU64 (a0 + 8#64) .full (a0 + BitVec.ofNat 64 (120 + idx * 24)) ∗
        ptsToU64 (a0 + 48#64) .full ptsPtr ∗ ptsToU64 (a0 + 56#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
        ptsToU64 (a0 + 64#64) .full (BitVec.ofNat 64 ptsNeeded) ∗
        ptsToU64 (a0 + 72#64) .full prepPtr ∗ ptsToU64 (a0 + 80#64) .full (BitVec.ofNat 64 (2 * (pts.length + 1))) ∗
        ptsToU64 (a0 + 104#64) .full pvPtr ∗ ptsToU64 (a0 + 112#64) .full 16#64 ∗
        ptsToU64 (pvPtr + (BitVec.ofNat 64 idx <<< 4)) .full ptsPtr ∗
        ptsToU64 (pvPtr + (BitVec.ofNat 64 idx <<< 4) + 8#64) .full (BitVec.ofNat 64 pts.length) ∗
        OptPolyOwn A.Block (a0 + BitVec.ofNat 64 (120 + idx * 24)) none ∗
        ptsToUninit (a0 + 528#64) 24 ∗
        ptsToU64 (a0 + 552#64) .full (BitVec.ofNat 64 pts.length) ∗
        ptsToU64 (a0 + 560#64) .full polyPtr ∗
        ptsToU64 (a0 + 568#64) .full (BitVec.ofNat 64 pts.length) ∗
        ptsToU64 (a0 + 576#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
        ptsToU64 (a0 + 584#64) .full prepPtr ∗
        ptsToU64 (a0 + 592#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
        ptsTo polyPtr .full (gf16ListLeBytes finCoeffs) ∗ A.Block polyPtr (2 * pts.length) ∗
        ptsTo prepPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ∗
        A.Block prepPtr (2 * (pts.length + 1)) ∗
        A.Block workPtr (2 * (pts.length + 1)) ∗
        ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗
        A.Heap (pa2 - A.allocPhys (2 * (pts.length + 1))) (sa2 - A.allocSlots (2 * (pts.length + 1))) ∗
        cpuInv ∗ R_extra ∗ R) ⊢
      (dmCtx A dqDec cpuInv tp ab post).wpBlk 60
        [.int .w64 (a0 + 624#64), .int .w64 (BitVec.ofNat 64 pts.length),
         .int .w64 (BitVec.ofNat 64 pts.length), .int .w64 selfPtr,
         .int .w64 (BitVec.ofNat 64 x), .int .w64 workPtr] := by
    intro finCoeffs R_extra hfin_len hfin_eq hExtra
    have hpoly_hdr :
        (ptsToU64 (a0 + 552#64) .full (BitVec.ofNat 64 pts.length) ∗
          ptsToU64 (a0 + 560#64) .full polyPtr) =
        ptsTo (a0 + 552#64) .full
          (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 pts.length) ++ leBytes64 polyPtr) 0)) := by
      rw [word128_of_pair64, ← ptsTo_u64_pair_to_ptsTo16,
        show a0 + 552#64 + 8#64 = a0 + 560#64 by rw [BitVec.add_assoc]; rfl]
    have ha528_sp24 : ptsToUninit (a0 + 528#64) 24 =
        (ptsToUninit (a0 + 528#64) 16 ∗ ptsToUninit (a0 + 544#64) 8) := by
      rw [show ptsToUninit (a0 + 528#64) 24 = ptsToUninit (a0 + 528#64) (16 + 8) from rfl,
        ptsToUninit_add (by decide),
        show a0 + 528#64 + BitVec.ofNat 64 16 = a0 + 544#64 by rw [BitVec.add_assoc]; rfl]
    refine Entails.trans (by rw [ha528_sp24]; sep_perm)
      (Entails.trans (sepConj_mono_left _ (Entails.of_eq hpoly_hdr)) ?_)
    prog_enter
    prog_steps_block
    -- Dealloc `workPtr`, reclaiming `R_extra` via `wpProgOps_call_ext_gpr0_bupd`!
    let F_d1 : SepProp :=
      ptsToUninit a0 8 ∗ ptsToU64 (a0 + 8#64) .full (a0 + BitVec.ofNat 64 (120 + idx * 24)) ∗
      ptsToUninit (a0 + 16#64) 32 ∗
      ptsToU64 (a0 + 48#64) .full ptsPtr ∗ ptsToU64 (a0 + 56#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
      ptsToU64 (a0 + 64#64) .full (BitVec.ofNat 64 ptsNeeded) ∗
      ptsToU64 (a0 + 72#64) .full prepPtr ∗ ptsToU64 (a0 + 80#64) .full (BitVec.ofNat 64 (2 * (pts.length + 1))) ∗
      ptsToU64 (a0 + 104#64) .full pvPtr ∗ ptsToU64 (a0 + 112#64) .full 16#64 ∗
      ptsToU64 (pvPtr + (BitVec.ofNat 64 idx <<< 4)) .full ptsPtr ∗
      ptsToU64 (pvPtr + (BitVec.ofNat 64 idx <<< 4) + 8#64) .full (BitVec.ofNat 64 pts.length) ∗
      OptPolyOwn A.Block (a0 + BitVec.ofNat 64 (120 + idx * 24)) none ∗
      ptsTo (a0 + 528#64) .full
        (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 pts.length) ++ leBytes64 polyPtr) 0)) ∗
      ptsToU64 (a0 + 544#64) .full (BitVec.ofNat 64 pts.length) ∗
      ptsTo (a0 + 552#64) .full
        (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 pts.length) ++ leBytes64 polyPtr) 0)) ∗
      ptsToU64 (a0 + 568#64) .full (BitVec.ofNat 64 pts.length) ∗
      ptsToU64 (a0 + 576#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
      ptsToU64 (a0 + 584#64) .full prepPtr ∗
      ptsToU64 (a0 + 592#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
      ptsTo polyPtr .full (gf16ListLeBytes finCoeffs) ∗ A.Block polyPtr (2 * pts.length) ∗
      ptsTo prepPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ∗
      A.Block prepPtr (2 * (pts.length + 1)) ∗
      ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗ cpuInv ∗ R
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd
      (P := dmProg) (ext := dmExt A dqDec cpuInv) (cfg := { tlsBase := tp }) (onExit := onExit)
      (xs := [workPtr, BitVec.ofNat 64 (2 * (pts.length + 1)), 2#64])
      (F := F_d1) rfl
      (dmExt_calls_dealloc A dqDec cpuInv workPtr (2 * (pts.length + 1))
        (pa2 - A.allocPhys (2 * (pts.length + 1))) (sa2 - A.allocSlots (2 * (pts.length + 1))))
      rfl rfl ?_ ?_
    · simp only [ptsTo_encodeLE_w128, ptsTo_encodeLE_w64]
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono_left _ hExtra) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
      dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some, F_d1]
      refine Entails.trans ?_ (sepConj_mono_left _
        (pure_sepConj_intro_left (show workPtr = workPtr ∧ workPtr ≠ 0#64 from ⟨rfl, hwork_ne⟩) Entails.rfl))
      sep_perm
    · dsimp only [F_d1]
      prog_steps_block
      refine entails_ite_false hn1_eq0_f ?_
      -- `blk 61`: free `prepPtr` (reclaiming `ptsTo prepPtr` to `ptsToUninit` via `wpProgOps_call_ext_gpr0_bupd`!)
      prog_enter
      prog_steps_block
      have hprep_u : ptsTo prepPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ⊢
          |==> ptsToUninit prepPtr (2 * (pts.length + 1)) := by
        rw [← hprep_bytes_len]; exact ptsTo_uninit_of_full prepPtr _
      let F_d2 : SepProp :=
        ptsToUninit a0 8 ∗ ptsToU64 (a0 + 8#64) .full (a0 + BitVec.ofNat 64 (120 + idx * 24)) ∗
        ptsToUninit (a0 + 16#64) 32 ∗
        ptsToU64 (a0 + 48#64) .full ptsPtr ∗ ptsToU64 (a0 + 56#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
        ptsToU64 (a0 + 64#64) .full (BitVec.ofNat 64 ptsNeeded) ∗
        ptsToU64 (a0 + 72#64) .full prepPtr ∗ ptsToU64 (a0 + 80#64) .full (BitVec.ofNat 64 (2 * (pts.length + 1))) ∗
        ptsToU64 (a0 + 104#64) .full pvPtr ∗ ptsToU64 (a0 + 112#64) .full 16#64 ∗
        ptsToU64 (pvPtr + (BitVec.ofNat 64 idx <<< 4)) .full ptsPtr ∗
        ptsToU64 (pvPtr + (BitVec.ofNat 64 idx <<< 4) + 8#64) .full (BitVec.ofNat 64 pts.length) ∗
        ptsTo (a0 + 528#64) .full
          (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 pts.length) ++ leBytes64 polyPtr) 0)) ∗
        ptsToU64 (a0 + 544#64) .full (BitVec.ofNat 64 pts.length) ∗
        ptsTo (a0 + 552#64) .full
          (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 pts.length) ++ leBytes64 polyPtr) 0)) ∗
        ptsToU64 (a0 + 568#64) .full (BitVec.ofNat 64 pts.length) ∗
        ptsToU64 (a0 + 576#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
        ptsToU64 (a0 + 584#64) .full prepPtr ∗
        ptsToU64 (a0 + 592#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
        ptsTo polyPtr .full (gf16ListLeBytes finCoeffs) ∗ A.Block polyPtr (2 * pts.length) ∗
        ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗ cpuInv ∗ R
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd
        (P := dmProg) (ext := dmExt A dqDec cpuInv) (cfg := { tlsBase := tp }) (onExit := onExit)
        (xs := [prepPtr, BitVec.ofNat 64 (2 * (pts.length + 1)), 2#64])
        (F := OptPolyOwn A.Block (a0 + BitVec.ofNat 64 (120 + idx * 24)) none ∗ F_d2) rfl
        (dmExt_calls_dealloc A dqDec cpuInv prepPtr (2 * (pts.length + 1))
          (pa2 - A.allocPhys (2 * (pts.length + 1))) (sa2 - A.allocSlots (2 * (pts.length + 1))))
        (by
          dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]
          simp [hshl1_n1]) rfl ?_ ?_
      · dsimp only [F_d2]
        refine Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono_left _ hprep_u) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
        dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
        refine Entails.trans ?_ (sepConj_mono_left _
          (pure_sepConj_intro_left (show prepPtr = prepPtr ∧ prepPtr ≠ 0#64 from ⟨rfl, hprep_ne⟩) Entails.rfl))
        sep_perm
      · prog_steps_block
        -- `blk 62`: copy `a0+528..552` into `a0+576..600`, load `slotPtr` & `oldCap = -1`
        dsimp only [OptPolyOwn]
        refine Entails.trans (by sep_perm : _ ⊢
          (⌜(a0 + BitVec.ofNat 64 (120 + idx * 24)).toNat + 24 ≤ 2 ^ 64⌝ ∗
            ptsToU64 (a0 + BitVec.ofNat 64 (120 + idx * 24)) .full vecNoneNicheWord ∗
            ptsToUninit (a0 + BitVec.ofNat 64 (120 + idx * 24) + 8#64) 16) ∗
          (A.Heap (pa2 - A.allocPhys (2 * (pts.length + 1))) (sa2 - A.allocSlots (2 * (pts.length + 1))) ∗ F_d2))
          (entails_pure_nested fun hslot_bnd => ?_)
        dsimp only [F_d2]
        have ha576_16 :
            (ptsToU64 (a0 + 576#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
              ptsToU64 (a0 + 584#64) .full prepPtr) =
            ptsTo (a0 + 576#64) .full
              (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 (pts.length + 1)) ++ leBytes64 prepPtr) 0)) := by
          rw [word128_of_pair64, ← ptsTo_u64_pair_to_ptsTo16,
            show a0 + 576#64 + 8#64 = a0 + 584#64 by rw [BitVec.add_assoc]; rfl]
        refine Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono_left _ (Entails.of_eq ha576_16)) ?_)
        prog_steps_block
        have hslt_niche : vecNoneNicheWord.slt 1#64 = true := by decide
        refine entails_ite_true hslt_niche ?_
        -- `blk 64`: reclaim `slotPtr` niche to `ptsToUninit 16 ∗ ptsToUninit 8`, store `poly` header, jump `blk 65`!
        have hslot_u : (ptsToU64 (a0 + BitVec.ofNat 64 (120 + idx * 24)) .full vecNoneNicheWord ∗
            ptsToUninit (a0 + BitVec.ofNat 64 (120 + idx * 24) + 8#64) 16) ⊢
            |==> (ptsToUninit (a0 + BitVec.ofNat 64 (120 + idx * 24)) 16 ∗
              ptsToUninit (a0 + BitVec.ofNat 64 (120 + idx * 24) + 16#64) 8) := by
          refine Entails.trans (sepConj_mono_left _ (ptsToU64_to_uninit _ _))
            (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
          rw [show ptsToUninit (a0 + BitVec.ofNat 64 (120 + idx * 24) + 8#64) 16 =
              ptsToUninit (a0 + BitVec.ofNat 64 (120 + idx * 24) + 8#64) (8 + 8) from rfl,
            ptsToUninit_add (by decide), ← sepConj_assoc,
            show a0 + BitVec.ofNat 64 (120 + idx * 24) + 8#64 =
              (a0 + BitVec.ofNat 64 (120 + idx * 24)) + BitVec.ofNat 64 8 from rfl,
            ← ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64),
            show a0 + BitVec.ofNat 64 (120 + idx * 24) + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 =
              a0 + BitVec.ofNat 64 (120 + idx * 24) + 16#64 by rw [BitVec.add_assoc]; rfl]
          exact Entails.rfl
        refine entails_lhs_eq (by conv => lhs; simp only [ptsTo_encodeLE_w128, ptsTo_encodeLE_w64]; rfl) ?_
        refine Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono_left _ hslot_u) (Entails.trans (bupd_frame_r _ _)
            (dmWpBlk_bupd_of_const_add_load (bid := 64)
              (ws := [a0 + 624#64, BitVec.ofNat 64 pts.length, BitVec.ofNat 64 pts.length,
                      BitVec.ofNat 64 ptsNeeded, 24#64, selfPtr,
                      a0 + BitVec.ofNat 64 (120 + idx * 24), BitVec.ofNat 64 x, a0 + 120#64])
              (dm_blk_eq% 64) rfl ?_)))
        prog_enter
        prog_steps_block
        have hw128_eq :
            leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 pts.length) ++ leBytes64 polyPtr) 0) =
            leBytes64 (BitVec.ofNat 64 pts.length) ++ leBytes64 polyPtr :=
          word128_of_pair64 (BitVec.ofNat 64 pts.length) polyPtr
        have hslot_pair :
            ptsTo (a0 + BitVec.ofNat 64 (120 + idx * 24)) .full
              (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 pts.length) ++ leBytes64 polyPtr) 0)) =
            (ptsToU64 (a0 + BitVec.ofNat 64 (120 + idx * 24)) .full (BitVec.ofNat 64 pts.length) ∗
              ptsToU64 (a0 + BitVec.ofNat 64 (120 + idx * 24) + 8#64) .full polyPtr) := by
          rw [hw128_eq, ptsTo_u64_pair_to_ptsTo16]
        refine entails_lhs_eq (by conv => lhs; simp only [ptsTo_encodeLE_w128]; rw [hslot_pair]) ?_
        prog_steps_block
        have hne_neg1 : (BitVec.ofNat 64 pts.length + 1#64 == 0#64) = false := by
          rw [beq_eq_false_iff_ne]
          intro heq
          have := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : pts.length < 2 ^ 64)] at this
          omega
        refine entails_ite_false hne_neg1 ?_
        -- Fold `PolyOwn` at `slotPtr` and reclaim `a0` scratch (`0..64`, `72..88`, `528..600`) before entering `blk 65`!
        have hfold_poly :
            (ptsToU64 (a0 + BitVec.ofNat 64 (120 + idx * 24)) .full (BitVec.ofNat 64 pts.length) ∗
              ptsToU64 (a0 + BitVec.ofNat 64 (120 + idx * 24) + 8#64) .full polyPtr ∗
              ptsToU64 (a0 + BitVec.ofNat 64 (120 + idx * 24) + 16#64) .full (BitVec.ofNat 64 pts.length) ∗
              ptsTo polyPtr .full (gf16ListLeBytes finCoeffs) ∗ A.Block polyPtr (2 * pts.length)) ⊢
            PolyOwn A.Block (a0 + BitVec.ofNat 64 (120 + idx * 24)) .full (polyLagrangeInterpVal pts) := by
          unfold PolyOwn SpqrFlatVecOwn
          rw [← hfin_eq]
          have hlen_bs : (gf16ListLeBytes finCoeffs).length = pts.length * 2 := by
            rw [gf16ListLeBytes_length, hfin_len]
          refine Entails.trans ?_ (sepExists_intro _ pts.length)
          refine Entails.trans ?_ (sepExists_intro _ polyPtr)
          refine pure_sepConj_intro_left ⟨hslot_bnd, by omega, by omega, by omega, by omega,
            hpoly_ne,
            by dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hpoly_al; omega,
            by dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hpoly_bnd; omega⟩ ?_
          have hne0 : pts.length ≠ 0 := by omega
          simp only [hne0, ↓reduceIte, Nat.sub_self, Nat.zero_mul, ptsToUninit_zero,
            show (gf16ListLeBytes finCoeffs).length / 2 = pts.length by rw [hlen_bs]; omega,
            show pts.length * 2 = 2 * pts.length by omega]
          sep_perm
        have hrecl_0_64 :
            (ptsToUninit a0 8 ∗ ptsToU64 (a0 + 8#64) .full (a0 + BitVec.ofNat 64 (120 + idx * 24)) ∗
              ptsToUninit (a0 + 16#64) 32 ∗ ptsToU64 (a0 + 48#64) .full ptsPtr ∗
              ptsToU64 (a0 + 56#64) .full (BitVec.ofNat 64 (pts.length + 1))) ⊢ |==> ptsToUninit a0 64 := by
          refine Entails.trans (sepConj_mono_right _
            (Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _)
              (Entails.trans (sepConj_mono_right _
                (Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _) (ptsToU64_to_uninit _ _))
                  (bupd_sepConj _ _))) (bupd_frame_l _ _))) (bupd_sepConj _ _)))
            (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
          rw [ha0_64_sp]; exact Entails.rfl
        have hrecl_72_16 :
            (ptsToU64 (a0 + 72#64) .full prepPtr ∗
              ptsToU64 (a0 + 80#64) .full (BitVec.ofNat 64 (2 * (pts.length + 1)))) ⊢
            |==> ptsToUninit (a0 + 72#64) 16 := by
          refine Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _) (ptsToU64_to_uninit _ _))
            (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
          rw [ha72_sp]; exact Entails.rfl
        set bs16 : List (BitVec 8) :=
          leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 pts.length) ++ leBytes64 polyPtr) 0)
        have hbs16_len : bs16.length = 16 := by dsimp [bs16, leBytes128]; rfl
        have hrecl_528_72 :
            (ptsTo (a0 + 528#64) .full bs16 ∗
              ptsToU64 (a0 + 544#64) .full (BitVec.ofNat 64 pts.length) ∗
              ptsTo (a0 + 552#64) .full bs16 ∗
              ptsToU64 (a0 + 568#64) .full (BitVec.ofNat 64 pts.length) ∗
              ptsTo (a0 + 576#64) .full bs16 ∗
              ptsToU64 (a0 + 592#64) .full (BitVec.ofNat 64 pts.length)) ⊢
            |==> ptsToUninit (a0 + 528#64) 72 := by
          have h1 : ptsTo (a0 + 528#64) .full bs16 ⊢ |==> ptsToUninit (a0 + 528#64) 16 := by
            rw [← hbs16_len]; exact ptsTo_uninit_of_full (a0 + 528#64) bs16
          have h2 : ptsToU64 (a0 + 544#64) .full (BitVec.ofNat 64 pts.length) ⊢ |==> ptsToUninit (a0 + 544#64) 8 :=
            ptsToU64_to_uninit _ _
          have h3 : ptsTo (a0 + 552#64) .full bs16 ⊢ |==> ptsToUninit (a0 + 552#64) 16 := by
            rw [← hbs16_len]; exact ptsTo_uninit_of_full (a0 + 552#64) bs16
          have h4 : ptsToU64 (a0 + 568#64) .full (BitVec.ofNat 64 pts.length) ⊢ |==> ptsToUninit (a0 + 568#64) 8 :=
            ptsToU64_to_uninit _ _
          have h5 : ptsTo (a0 + 576#64) .full bs16 ⊢ |==> ptsToUninit (a0 + 576#64) 16 := by
            rw [← hbs16_len]; exact ptsTo_uninit_of_full (a0 + 576#64) bs16
          have h6 : ptsToU64 (a0 + 592#64) .full (BitVec.ofNat 64 pts.length) ⊢ |==> ptsToUninit (a0 + 592#64) 8 :=
            ptsToU64_to_uninit _ _
          refine Entails.trans (sepConj_mono h1 (Entails.trans (sepConj_mono h2 (Entails.trans (sepConj_mono h3
            (Entails.trans (sepConj_mono h4 (Entails.trans (sepConj_mono h5 h6) (bupd_sepConj _ _))) (bupd_sepConj _ _)))
            (bupd_sepConj _ _))) (bupd_sepConj _ _))) (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
          repeat (rw [← sepConj_assoc])
          rw [show a0 + 544#64 = (a0 + 528#64) + BitVec.ofNat 64 16 by rw [BitVec.add_assoc]; rfl,
            ← ptsToUninit_add (by decide : 16 + 8 ≤ 2 ^ 64),
            show a0 + 552#64 = (a0 + 528#64) + BitVec.ofNat 64 24 by rw [BitVec.add_assoc]; rfl,
            ← ptsToUninit_add (by decide : 24 + 16 ≤ 2 ^ 64),
            show a0 + 568#64 = (a0 + 528#64) + BitVec.ofNat 64 40 by rw [BitVec.add_assoc]; rfl,
            ← ptsToUninit_add (by decide : 40 + 8 ≤ 2 ^ 64),
            show a0 + 576#64 = (a0 + 528#64) + BitVec.ofNat 64 48 by rw [BitVec.add_assoc]; rfl,
            ← ptsToUninit_add (by decide : 48 + 16 ≤ 2 ^ 64),
            show a0 + 592#64 = (a0 + 528#64) + BitVec.ofNat 64 64 by rw [BitVec.add_assoc]; rfl,
            ← ptsToUninit_add (by decide : 64 + 8 ≤ 2 ^ 64)]
          exact Entails.rfl
        have hall_recl :
            ((ptsToUninit a0 8 ∗ ptsToU64 (a0 + 8#64) .full (a0 + BitVec.ofNat 64 (120 + idx * 24)) ∗
                ptsToUninit (a0 + 16#64) 32 ∗ ptsToU64 (a0 + 48#64) .full ptsPtr ∗
                ptsToU64 (a0 + 56#64) .full (BitVec.ofNat 64 (pts.length + 1))) ∗
              (ptsToU64 (a0 + 72#64) .full prepPtr ∗
                ptsToU64 (a0 + 80#64) .full (BitVec.ofNat 64 (2 * (pts.length + 1)))) ∗
              (ptsTo (a0 + 528#64) .full bs16 ∗
                ptsToU64 (a0 + 544#64) .full (BitVec.ofNat 64 pts.length) ∗
                ptsTo (a0 + 552#64) .full bs16 ∗
                ptsToU64 (a0 + 568#64) .full (BitVec.ofNat 64 pts.length) ∗
                ptsTo (a0 + 576#64) .full bs16 ∗
                ptsToU64 (a0 + 592#64) .full (BitVec.ofNat 64 pts.length)) ∗
              (ptsToU64 (a0 + BitVec.ofNat 64 (120 + idx * 24)) .full (BitVec.ofNat 64 pts.length) ∗
                ptsToU64 (a0 + BitVec.ofNat 64 (120 + idx * 24) + 8#64) .full polyPtr ∗
                ptsToU64 (a0 + BitVec.ofNat 64 (120 + idx * 24) + 16#64) .full (BitVec.ofNat 64 pts.length) ∗
                ptsTo polyPtr .full (gf16ListLeBytes finCoeffs) ∗ A.Block polyPtr (2 * pts.length))) ⊢
            |==> (ptsToUninit a0 64 ∗ ptsToUninit (a0 + 72#64) 16 ∗ ptsToUninit (a0 + 528#64) 72 ∗
              PolyOwn A.Block (a0 + BitVec.ofNat 64 (120 + idx * 24)) .full (polyLagrangeInterpVal pts)) :=
          Entails.trans (sepConj_mono hrecl_0_64
            (Entails.trans (sepConj_mono hrecl_72_16
              (Entails.trans (sepConj_mono hrecl_528_72 hfold_poly) (bupd_frame_r _ _)))
              (bupd_sepConj _ _)))
            (bupd_sepConj _ _)
        refine entails_lhs_eq (by
          conv => lhs; simp only [ptsTo_encodeLE_w64, hshl4]; rfl) ?_
        refine Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono_left _ hall_recl) (Entails.trans (bupd_frame_r _ _)
            (dmWpBlk_bupd_of_const_add_load (bid := 65)
              (ws := [a0 + 624#64, BitVec.ofNat 64 ptsNeeded, 24#64, selfPtr,
                      a0 + BitVec.ofNat 64 (120 + idx * 24), BitVec.ofNat 64 x, a0 + 120#64])
              (dm_blk_eq% 65) rfl ?_)))
        exact Entails.trans (by sep_perm) hcont
  -- Branch in `blk 44`: `n == 1` vs `n ≥ 2`
  have hne_b : pts.isEmpty = false := by cases pts with | nil => simp at hpts_pos | cons _ _ => rfl
  by_cases hn1 : pts.length = 1
  · have heq1 : (BitVec.ofNat 64 pts.length == 1#64) = true := by rw [hn1]; rfl
    refine entails_ite_true heq1 ?_
    have hfin1 : rest0 = (polyLagrangeInterpVal pts).coefficients := by
      simp only [polyLagrangeInterpVal, hne_b, Bool.false_eq_true, ↓reduceIte, hn1, Nat.sub_self,
        lagrangeInterpLoopPure]
      change rest0 = comp0.drop 1; rw [hcomp0_eq]; rfl
    have hw_recl : (ptsToUninit (a0 + 16#64) 32 ∗ ptsToU16 workPtr .full w0.value ∗
        ptsTo (workPtr + 2#64) .full (gf16ListLeBytes rest0)) ⊢
        |==> (ptsToUninit (a0 + 16#64) 32 ∗ ptsToUninit workPtr (2 * (pts.length + 1))) := by
      refine Entails.trans (sepConj_mono_right _ ?_) (bupd_frame_l _ _)
      rw [← ptsTo_gf16_head_tail workPtr w0 rest0 (by omega)]
      have hl : (gf16ListLeBytes (w0 :: rest0)).length = 2 * (pts.length + 1) := by
        rw [gf16ListLeBytes_length, List.length_cons, hrest0_len]; omega
      rw [← hl]; exact ptsTo_uninit_of_full workPtr _
    exact Entails.trans (by
      rw [ha560_eq, ha552_eq, ha568_eq, ha584_eq, ha592_eq]; sep_perm)
      (hblk60 rest0 _ hrest0_len hfin1 hw_recl)
  · have hne1 : (BitVec.ofNat 64 pts.length == 1#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pts.length < 2 ^ 64)] at this
      omega
    refine entails_ite_false hne1 ?_
    have hn_ge2 : 2 ≤ pts.length := by omega
    -- `blk 45`: check `n == 0` (false) -> `blk 46`
    prog_enter
    prog_steps_block
    refine entails_ite_false hn_eq0_f ?_
    -- `blk 46`: split `a0 + 16..48`, compute `n`, `ovFlag`, `-nVec`, `nVec`, jump `blk 47`!
    have ha16_sp : ptsToUninit (a0 + 16#64) 32 =
        (ptsToUninit (a0 + 16#64) 8 ∗ ptsToUninit (a0 + 24#64) 8 ∗
          ptsToUninit (a0 + 32#64) 4 ∗ ptsToUninit (a0 + 36#64) 4 ∗ ptsToUninit (a0 + 40#64) 8) := by
      rw [show ptsToUninit (a0 + 16#64) 32 = ptsToUninit (a0 + 16#64) (8 + (8 + (4 + (4 + 8)))) from rfl,
        ptsToUninit_add (by decide), ptsToUninit_add (by decide),
        ptsToUninit_add (by decide), ptsToUninit_add (by decide),
        show a0 + 16#64 + BitVec.ofNat 64 8 = a0 + 24#64 by rw [BitVec.add_assoc]; rfl,
        show a0 + 24#64 + BitVec.ofNat 64 8 = a0 + 32#64 by rw [BitVec.add_assoc]; rfl,
        show a0 + 32#64 + BitVec.ofNat 64 4 = a0 + 36#64 by rw [BitVec.add_assoc]; rfl,
        show a0 + 36#64 + BitVec.ofNat 64 4 = a0 + 40#64 by rw [BitVec.add_assoc]; rfl]
    refine entails_lhs_eq (by rw [ha16_sp]) ?_
    refine ProofLib.V4.Tactics.wpBlockTerm_enter_erased
      (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dmProg (dmExt A dqDec cpuInv) { tlsBase := tp } (fun o _ => onExit o))
      dm_blk46 ?_
    prog_steps_block
    have hsub1_ult : (BitVec.ofNat 64 pts.length - 1#64).ult (BitVec.ofNat 64 pts.length) = true :=
      dm_sub1_ult hn_ge2 hn_lt63
    have hsub1_add1 : (BitVec.ofNat 64 pts.length - 1#64) + 1#64 = BitVec.ofNat 64 pts.length := by bv_omega
    set rem16 : Nat := if pts.length % 16 = 0 then 16 else pts.length % 16
    set nVec : Nat := pts.length - rem16
    have hrem16_bv :
        (if ((BitVec.ofNat 64 pts.length) &&& 15#64 == 0#64) = true then 16#64 else (BitVec.ofNat 64 pts.length) &&& 15#64) =
        BitVec.ofNat 64 rem16 := dm_rem16_bv hn_lt63
    have hneg_nVec : (~~~(BitVec.ofNat 64 pts.length - 1#64)) + BitVec.ofNat 64 rem16 =
        0#64 - BitVec.ofNat 64 nVec :=
      not_sub1_add_eq_neg_sub pts.length rem16 (by omega) (by dsimp [rem16]; split <;> omega) (by omega)
    have hnVec_bv : BitVec.ofNat 64 pts.length - BitVec.ofNat 64 rem16 = BitVec.ofNat 64 nVec :=
      dm_nVec_bv hn_ge2 hn_lt63
    refine entails_lhs_eq (by
      conv => lhs; simp only [ptsTo_encodeLE_w64, ptsTo_encodeLE_w32,
        hsub1_ult, ↓reduceIte, hsub1_add1, hrem16_bv, hneg_nVec, hnVec_bv, ha568_eq]) ?_
    -- Reclaim `workPtr` from iter 0 (`w0 :: rest0`) before entering `blk 47`!
    have hw0_u : (ptsToU16 workPtr .full w0.value ∗ ptsTo (workPtr + 2#64) .full (gf16ListLeBytes rest0)) ⊢
        |==> ptsToUninit workPtr (2 * (pts.length + 1)) := by
      rw [← ptsTo_gf16_head_tail workPtr w0 rest0 (by omega)]
      have hl : (gf16ListLeBytes (w0 :: rest0)).length = 2 * (pts.length + 1) := by
        rw [gf16ListLeBytes_length, List.length_cons, hrest0_len]; omega
      rw [← hl]; exact ptsTo_uninit_of_full workPtr _
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ hw0_u) (Entails.trans (bupd_frame_r _ _)
        (dmWpBlk_bupd_of_alloca_load (bid := 47) (dm_blk_eq% 47) rfl ?_)))
    -- Induction on remaining iterations `remK = pts.length - k` (`blk 47 .. blk 55 -> blk 56 -> blk 60`)!
    suffices hloopK : ∀ (ovFlag : BitVec 32) (remK k : Nat) (acc : List GF16),
        k + remK = pts.length → 1 ≤ remK → 1 ≤ k → acc.length = pts.length →
        lagrangeInterpLoopPure (polyLagrangePrepVal pts) pts k remK acc =
          (polyLagrangeInterpVal pts).coefficients →
        (ptsToUninit a0 8 ∗ ptsToU64 (a0 + 8#64) .full (a0 + BitVec.ofNat 64 (120 + idx * 24)) ∗
          ptsToU64 (a0 + 16#64) .full (0#64 - BitVec.ofNat 64 nVec) ∗
          ptsToU64 (a0 + 24#64) .full (BitVec.ofNat 64 nVec) ∗
          ptsToUninit (a0 + 32#64) 4 ∗ ptsToU32 (a0 + 36#64) .full ovFlag ∗
          ptsToU64 (a0 + 40#64) .full (BitVec.ofNat 64 pts.length) ∗
          ptsToU64 (a0 + 48#64) .full ptsPtr ∗ ptsToU64 (a0 + 56#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
          ptsToU64 (a0 + 64#64) .full (BitVec.ofNat 64 ptsNeeded) ∗
          ptsToU64 (a0 + 72#64) .full prepPtr ∗ ptsToU64 (a0 + 80#64) .full (BitVec.ofNat 64 (2 * (pts.length + 1))) ∗
          ptsToU64 (a0 + 104#64) .full pvPtr ∗ ptsToU64 (a0 + 112#64) .full 16#64 ∗
          ptsToU64 (pvPtr + (BitVec.ofNat 64 idx <<< 4)) .full ptsPtr ∗
          ptsToU64 (pvPtr + (BitVec.ofNat 64 idx <<< 4) + 8#64) .full (BitVec.ofNat 64 pts.length) ∗
          OptPolyOwn A.Block (a0 + BitVec.ofNat 64 (120 + idx * 24)) none ∗
          ptsToUninit (a0 + 528#64) 24 ∗
          ptsToU64 (a0 + 624#64 + 0xffffffffffffffb8#64) .full (BitVec.ofNat 64 pts.length) ∗
          ptsToU64 (a0 + 624#64 + 0xffffffffffffffb8#64 + 8#64) .full polyPtr ∗
          ptsToU64 (a0 + 568#64) .full (BitVec.ofNat 64 pts.length) ∗
          ptsToU64 (a0 + 576#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
          ptsToU64 (a0 + 624#64 + 0xffffffffffffffd8#64) .full prepPtr ∗
          ptsToU64 (a0 + 624#64 + 0xffffffffffffffe0#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
          ptsTo polyPtr .full (gf16ListLeBytes acc) ∗ A.Block polyPtr (2 * pts.length) ∗
          ptsTo prepPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ∗
          A.Block prepPtr (2 * (pts.length + 1)) ∗
          ptsToUninit workPtr (2 * (pts.length + 1)) ∗ A.Block workPtr (2 * (pts.length + 1)) ∗
          ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗
          A.Heap (pa2 - A.allocPhys (2 * (pts.length + 1))) (sa2 - A.allocSlots (2 * (pts.length + 1))) ∗
          cpuInv ∗ R) ⊢
        (dmCtx A dqDec cpuInv tp ab post).wpBlk 47
          [.int .w64 (a0 + 624#64), .int .w64 (BitVec.ofNat 64 pts.length),
           .int .w64 (BitVec.ofNat 64 pts.length), .int .w64 (BitVec.ofNat 64 pts.length),
           .int .w64 selfPtr, .int .w64 (workPtr + 2#64), .int .w64 (BitVec.ofNat 64 x),
           .int .w64 workPtr, .int .w64 polyPtr, .int .w64 (BitVec.ofNat 64 k)] by
      have hinit_loop : lagrangeInterpLoopPure (polyLagrangePrepVal pts) pts 1 (pts.length - 1) rest0 =
          (polyLagrangeInterpVal pts).coefficients := by
        simp only [polyLagrangeInterpVal, hne_b, Bool.false_eq_true, ↓reduceIte]
        congr 1; change rest0 = comp0.drop 1; rw [hcomp0_eq]; rfl
      have hcall : ∀ (ov : BitVec 32),
          (ptsToUninit workPtr (2 * (pts.length + 1)) ∗
            ptsToU64 (a0 + 24#64) .full (BitVec.ofNat 64 nVec) ∗
            ptsToU64 (a0 + 16#64) .full (0#64 - BitVec.ofNat 64 nVec) ∗
            ptsToU32 (a0 + 36#64) .full ov ∗
            ptsToU64 (a0 + 40#64) .full (BitVec.ofNat 64 pts.length) ∗
            ptsTo (a0 + 568#64) .full (leBytes64 (BitVec.ofNat 64 pts.length)) ∗
            ptsTo polyPtr .full (gf16ListLeBytes rest0) ∗
            ptsToU64 (a0 + 8#64) .full (a0 + BitVec.ofNat 64 (120 + idx * 24)) ∗
            ptsToUninit (a0 + 32#64) 4 ∗
            ptsToU64 (a0 + 48#64) .full ptsPtr ∗
            ptsToU64 (a0 + 56#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
            ptsToU64 (a0 + 72#64) .full prepPtr ∗
            ptsToU64 (a0 + 80#64) .full (BitVec.ofNat 64 (2 * (pts.length + 1))) ∗
            ptsTo prepPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ∗
            ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗ cpuInv ∗ F_base) ⊢
          (dmCtx A dqDec cpuInv tp ab post).wpBlk 47
            [.int .w64 (a0 + 624#64), .int .w64 (BitVec.ofNat 64 pts.length),
             .int .w64 (BitVec.ofNat 64 pts.length), .int .w64 (BitVec.ofNat 64 pts.length),
             .int .w64 selfPtr, .int .w64 (workPtr + 2#64), .int .w64 (BitVec.ofNat 64 x),
             .int .w64 workPtr, .int .w64 polyPtr, .int .w64 1#64] := fun ov =>
        Entails.trans (by dsimp only [F_base]; sep_perm)
          (hloopK ov (pts.length - 1) 1 rest0 (by omega) (by omega) (by omega) hrest0_len hinit_loop)
      dsimp only [F_base] at hcall
      simp only [sepConj_assoc]
      exact hcall _
    intro ovFlag remK
    induction remK with
    | zero => intro _ _ _ h1; omega
    | succ remK ihK =>
      intro k acc hk_sum _ hk1 hacc_len hloop_eq
      prog_enter
      prog_steps_block
      let F_loopBase : SepProp :=
        ptsToU64 (a0 + 8#64) .full (a0 + BitVec.ofNat 64 (120 + idx * 24)) ∗
        ptsToU64 (a0 + 16#64) .full (0#64 - BitVec.ofNat 64 nVec) ∗
        ptsToU64 (a0 + 24#64) .full (BitVec.ofNat 64 nVec) ∗
        ptsToUninit (a0 + 32#64) 4 ∗ ptsToU32 (a0 + 36#64) .full ovFlag ∗
        ptsToU64 (a0 + 40#64) .full (BitVec.ofNat 64 pts.length) ∗
        ptsToU64 (a0 + 48#64) .full ptsPtr ∗
        ptsToU64 (a0 + 56#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
        ptsToU64 (a0 + 72#64) .full prepPtr ∗
        ptsToU64 (a0 + 80#64) .full (BitVec.ofNat 64 (2 * (pts.length + 1))) ∗
        ptsToU64 (a0 + 568#64) .full (BitVec.ofNat 64 pts.length) ∗
        ptsTo polyPtr .full (gf16ListLeBytes acc) ∗ F_base
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1
        (P := dmProg) (ext := dmExt A dqDec cpuInv) (cfg := { tlsBase := tp }) (onExit := onExit)
        (xs := [workPtr, prepPtr, BitVec.ofNat 64 (2 * (pts.length + 1))])
        (F := ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗ cpuInv ∗ F_loopBase) rfl
        (dmExt_calls_memcpy A dqDec cpuInv .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients)) rfl rfl ?_ ?_
      · dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        rw [h2n1_toNat]
        refine Entails.trans ?_ (sepConj_mono_left _
          (pure_sepConj_intro_left ⟨hprep_bytes_len, by omega, by omega⟩ Entails.rfl))
        dsimp only [F_loopBase, F_base]; sep_perm
      intro _mcK
      dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, F_loopBase]
      prog_steps_block
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0
        (P := dmProg) (ext := dmExt A dqDec cpuInv) (cfg := { tlsBase := tp }) (onExit := onExit)
        (xs := [workPtr, BitVec.ofNat 64 (pts.length + 1), ptsPtr, BitVec.ofNat 64 pts.length, BitVec.ofNat 64 k])
        (F := ptsTo prepPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ∗ F_loopBase) rfl
        (dmExt_calls_comp A dqDec cpuInv workPtr ptsPtr pts k (by omega)) rfl rfl ?_ ?_
      · dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, F_loopBase]
        refine Entails.trans ?_ (sepConj_mono_left _
          (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, by omega⟩ Entails.rfl))
        refine Entails.trans (by sep_perm) (AtomSep.sepConj_elim_right ⌜_mcK = workPtr⌝ _)
      dsimp only [F_loopBase, F_base]
      prog_steps_block
      set compK := (polyLagrangeCompVal (polyLagrangePrepVal pts) pts k).coefficients
      have hcompK_len : compK.length = pts.length + 1 := by
        dsimp [compK]; rw [polyLagrangeCompVal_length, hprep_len]
      rcases hcompK_eq : compK with _ | ⟨wk0, workRest⟩
      · simp [hcompK_eq] at hcompK_len
      have hwr_len : workRest.length = pts.length := by simp [hcompK_eq] at hcompK_len; omega
      rw [ptsTo_gf16_head_tail workPtr wk0 workRest (by omega)]
      -- Shared `blk 55` continuation after XOR completes (`acc := acc ^^^ workRest`)
      have hblk55 :
          (ptsToUninit a0 8 ∗ ptsToU64 (a0 + 8#64) .full (a0 + BitVec.ofNat 64 (120 + idx * 24)) ∗
            ptsToU64 (a0 + 16#64) .full (0#64 - BitVec.ofNat 64 nVec) ∗
            ptsToU64 (a0 + 24#64) .full (BitVec.ofNat 64 nVec) ∗
            ptsToUninit (a0 + 32#64) 4 ∗ ptsToU32 (a0 + 36#64) .full ovFlag ∗
            ptsToU64 (a0 + 40#64) .full (BitVec.ofNat 64 pts.length) ∗
            ptsToU64 (a0 + 48#64) .full ptsPtr ∗ ptsToU64 (a0 + 56#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
            ptsToU64 (a0 + 64#64) .full (BitVec.ofNat 64 ptsNeeded) ∗
            ptsToU64 (a0 + 72#64) .full prepPtr ∗ ptsToU64 (a0 + 80#64) .full (BitVec.ofNat 64 (2 * (pts.length + 1))) ∗
            ptsToU64 (a0 + 104#64) .full pvPtr ∗ ptsToU64 (a0 + 112#64) .full 16#64 ∗
            ptsToU64 (pvPtr + (BitVec.ofNat 64 idx <<< 4)) .full ptsPtr ∗
            ptsToU64 (pvPtr + (BitVec.ofNat 64 idx <<< 4) + 8#64) .full (BitVec.ofNat 64 pts.length) ∗
            OptPolyOwn A.Block (a0 + BitVec.ofNat 64 (120 + idx * 24)) none ∗
            ptsToUninit (a0 + 528#64) 24 ∗
            ptsToU64 (a0 + 624#64 + 0xffffffffffffffb8#64) .full (BitVec.ofNat 64 pts.length) ∗
            ptsToU64 (a0 + 624#64 + 0xffffffffffffffb8#64 + 8#64) .full polyPtr ∗
            ptsToU64 (a0 + 568#64) .full (BitVec.ofNat 64 pts.length) ∗
            ptsToU64 (a0 + 576#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
            ptsToU64 (a0 + 624#64 + 0xffffffffffffffd8#64) .full prepPtr ∗
            ptsToU64 (a0 + 624#64 + 0xffffffffffffffe0#64) .full (BitVec.ofNat 64 (pts.length + 1)) ∗
            ptsTo polyPtr .full (gf16ListLeBytes (List.zipWith GF16.add acc workRest)) ∗
            A.Block polyPtr (2 * pts.length) ∗
            ptsTo prepPtr .full (gf16ListLeBytes (polyLagrangePrepVal pts).coefficients) ∗
            A.Block prepPtr (2 * (pts.length + 1)) ∗
            ptsToU16 workPtr .full wk0.value ∗ ptsTo (workPtr + 2#64) .full (gf16ListLeBytes workRest) ∗
            A.Block workPtr (2 * (pts.length + 1)) ∗
            ptsTo ptsPtr dqDec (ptListLeBytes pts) ∗
            A.Heap (pa2 - A.allocPhys (2 * (pts.length + 1))) (sa2 - A.allocSlots (2 * (pts.length + 1))) ∗
            cpuInv ∗ R) ⊢
          (dmCtx A dqDec cpuInv tp ab post).wpBlk 55
            [.int .w64 (a0 + 624#64), .int .w64 (BitVec.ofNat 64 pts.length),
             .int .w64 (BitVec.ofNat 64 pts.length), .int .w64 (BitVec.ofNat 64 pts.length),
             .int .w64 selfPtr, .int .w64 (workPtr + 2#64), .int .w64 (BitVec.ofNat 64 x),
             .int .w64 workPtr, .int .w64 polyPtr, .int .w64 (BitVec.ofNat 64 (k + 1))] := by
        have hw_rej : (ptsToU16 workPtr .full wk0.value ∗ ptsTo (workPtr + 2#64) .full (gf16ListLeBytes workRest)) ⊢
            |==> ptsToUninit workPtr (2 * (pts.length + 1)) := by
          rw [← ptsTo_gf16_head_tail workPtr wk0 workRest (by omega)]
          have hl : (gf16ListLeBytes (wk0 :: workRest)).length = 2 * (pts.length + 1) := by
            rw [gf16ListLeBytes_length, List.length_cons, hwr_len]; omega
          rw [← hl]; exact ptsTo_uninit_of_full workPtr _
        have hstep_eq : lagrangeInterpLoopPure (polyLagrangePrepVal pts) pts (k + 1) remK
            (List.zipWith GF16.add acc workRest) = (polyLagrangeInterpVal pts).coefficients := by
          rw [← hloop_eq]; simp only [lagrangeInterpLoopPure]
          change _ = lagrangeInterpLoopPure _ _ _ _ (List.zipWith GF16.add acc (compK.drop 1))
          rw [hcompK_eq]; rfl
        prog_enter
        prog_steps_block
        dsimp only [ProofLib.V4.evalCmpPred, ProofLib.V4.L2.cmpPredInvert]
        cases remK with
        | zero =>
          have hk_end : k + 1 = pts.length := by omega
          have hne_f : (BitVec.ofNat 64 (k + 1) != BitVec.ofNat 64 pts.length) = false := by
            rw [hk_end]; simp
          refine entails_ite_false hne_f ?_
          prog_enter
          simp only [lagrangeInterpLoopPure] at hstep_eq
          have hrecl_all :
              ((ptsToU64 (a0 + 16#64) .full (0#64 - BitVec.ofNat 64 nVec) ∗
                  ptsToU64 (a0 + 24#64) .full (BitVec.ofNat 64 nVec) ∗
                  ptsToUninit (a0 + 32#64) 4 ∗ ptsToU32 (a0 + 36#64) .full ovFlag ∗
                  ptsToU64 (a0 + 40#64) .full (BitVec.ofNat 64 pts.length)) ∗
                (ptsToU16 workPtr .full wk0.value ∗ ptsTo (workPtr + 2#64) .full (gf16ListLeBytes workRest))) ⊢
              |==> (ptsToUninit (a0 + 16#64) 32 ∗ ptsToUninit workPtr (2 * (pts.length + 1))) := by
            have ha16_r :
                (ptsToU64 (a0 + 16#64) .full (0#64 - BitVec.ofNat 64 nVec) ∗
                  ptsToU64 (a0 + 24#64) .full (BitVec.ofNat 64 nVec) ∗
                  ptsToUninit (a0 + 32#64) 4 ∗ ptsToU32 (a0 + 36#64) .full ovFlag ∗
                  ptsToU64 (a0 + 40#64) .full (BitVec.ofNat 64 pts.length)) ⊢
                |==> ptsToUninit (a0 + 16#64) 32 := by
              refine Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _)
                (Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _)
                  (Entails.trans (sepConj_mono_right _
                    (Entails.trans (sepConj_mono (ptsToU32_to_uninit _ _) (ptsToU64_to_uninit _ _))
                      (bupd_sepConj _ _))) (bupd_frame_l _ _))) (bupd_sepConj _ _)))
                (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
              rw [ha16_sp]
              exact Entails.rfl
            exact Entails.trans (sepConj_mono ha16_r hw_rej) (bupd_sepConj _ _)
          exact Entails.trans (by
            rw [ha560_eq, ha552_eq, ha584_eq, ha592_eq]; sep_perm)
            (hblk60 (List.zipWith GF16.add acc workRest) _ (by simp [hacc_len, hwr_len]) hstep_eq hrecl_all)
        | succ remK' =>
          have hne_t : (BitVec.ofNat 64 (k + 1) != BitVec.ofNat 64 pts.length) = true := by
            rw [bne_iff_ne]
            intro heq
            have := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : pts.length < 2 ^ 64)] at this
            omega
          refine entails_ite_true hne_t ?_
          refine Entails.trans (by sep_perm)
            (Entails.trans (sepConj_mono_left _ hw_rej) (Entails.trans (bupd_frame_r _ _)
              (dmWpBlk_bupd_of_alloca_load (bid := 47) (dm_blk_eq% 47) rfl ?_)))
          exact Entails.trans (by sep_perm)
            (ihK (k + 1) (List.zipWith GF16.add acc workRest) (by omega) (by omega) (by omega)
              (by simp [hacc_len, hwr_len]) hstep_eq)
      -- Branch in `blk 47`: SIMD (`blk 49 -> 50 -> 51 -> 52`) vs Scalar (`blk 48 -> 52`)
      set ge17_32 : BitVec 32 := if (17#64 : BitVec 64).ule (BitVec.ofNat 64 pts.length) = true then 0#32 else 1#32
      have hsimd_cond : ∀ (c : BitVec 64),
          c = (BitVec.zeroExtend 64 (ge17_32 ||| ovFlag) &&& 1#64) →
          (c == 0#64) = true → 17 ≤ pts.length := by
        intro c hc h0
        subst hc
        by_contra hlt17
        have hule_f : (17#64 : BitVec 64).ule (BitVec.ofNat 64 pts.length) = false := by
          simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pts.length < 2 ^ 64)]
          simp [hlt17]
        have hge1 : ge17_32 = 1#32 := by dsimp [ge17_32]; rw [hule_f]; rfl
        rw [hge1] at h0
        have hbit : (BitVec.zeroExtend 64 (1#32 ||| ovFlag) &&& 1#64) = 1#64 := by
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          cases i with
          | zero => simp
          | succ j => simp
        rw [hbit] at h0; exact absurd h0 (by decide)
      by_cases hsimd :
          ((BitVec.zeroExtend 64 (ge17_32 ||| ovFlag) &&& 1#64) == 0#64) = true
      · refine entails_ite_true hsimd ?_
        have hge17 : 17 ≤ pts.length := hsimd_cond _ rfl hsimd
        have hnVec_ge16 : 16 ≤ nVec := dm_nVec_ge16 hge17
        have hnVec_lt : nVec < pts.length := dm_nVec_lt hge17
        have hnVec_div : nVec % 16 = 0 := dm_nVec_div hge17
        refine Entails.trans (by sep_perm)
          (v5_simd_xor_from_49 A dqDec cpuInv tp ab post polyPtr workPtr acc workRest nVec
            (a0 + 624#64) (BitVec.ofNat 64 pts.length) (BitVec.ofNat 64 pts.length) (BitVec.ofNat 64 pts.length)
            (BitVec.zeroExtend 64 ge17_32) selfPtr (workPtr + 2#64) (BitVec.ofNat 64 x) (BitVec.ofNat 64 k) _
            (by omega) hnVec_ge16 (by omega) hnVec_div (by omega) ?_)
        refine wpBlk_args_eq ?_
          (Entails.trans (by sep_perm)
            (v5_scalar_xor_from_52 A dqDec cpuInv tp ab post polyPtr workPtr acc workRest nVec k
              (a0 + 624#64) (BitVec.ofNat 64 pts.length) (BitVec.zeroExtend 64 ge17_32) selfPtr (BitVec.ofNat 64 x) _
              (by omega) (by omega) (by omega) (by omega) ?_))
        · rw [hacc_len]
        · exact wpBlk_args_eq (by rw [hacc_len]) (Entails.trans (by sep_perm) hblk55)
      · refine entails_ite_false (Bool.eq_false_iff.mpr hsimd) ?_
        prog_enter
        prog_steps_block
        have h0_acc : List.zipWith GF16.add (acc.take 0) (workRest.take 0) ++ acc.drop 0 = acc := by simp
        refine wpBlk_args_eq ?_
          (Entails.trans (by rw [h0_acc]; sep_perm)
            (v5_scalar_xor_from_52 A dqDec cpuInv tp ab post polyPtr workPtr acc workRest 0 k
              (a0 + 624#64) (BitVec.ofNat 64 pts.length) (BitVec.zeroExtend 64 ge17_32) selfPtr (BitVec.ofNat 64 x) _
              (by omega) (by omega) (by omega) (by omega) ?_))
        · rw [hacc_len]
        · exact wpBlk_args_eq (by rw [hacc_len]) (Entails.trans (by sep_perm) hblk55)

/-! ## 7. Main Loop (`blk 27 .. 26`) & Top-Level V5 Core Theorem -/

private theorem dm_blk27 : dmL2Dead.blocks[27]? = some {
    params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64],
    ops := [
      .pure (.const .w64 0x000000000000000f#64) [],
      .pure (.bin .and .w64) [2, 0],
      .pure (.trunc .w64 .w32) [0],
      .pure (.trunc .w64 .w32) [6],
      .pure (.zext .w32 .w64) [1],
      .pure (.zext .w32 .w64) [1],
      .pure (.bin .mul .w64) [1, 0],
      .pure (.bin .add .w64) [9, 0],
      .pure (.const .w64 0x0000000000000010#64) [],
      .pure (.bin .add .w64) [1, 0],
      .load .w64 0,
      .pure (.const .w64 0x0000000000000000#64) [],
      .pure (.cmp .eq .w64) [1, 0]
    ],
    term := .condBr 0 35 [11, 20, 19, 18, 17, 16, 15, 14, 13] 28 [5, 11, 20, 19, 18, 17, 16, 15, 14, 13, 2] } :=
  dm_blk_eq% 27

private theorem dm_blk35 : dmL2Dead.blocks[35]? = some {
    params := [.int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64, .int .w64],
    ops := [
      .pure (.trunc .w64 .w32) [8],
      .pure (.trunc .w64 .w32) [4],
      .pure (.zext .w32 .w64) [1],
      .pure (.zext .w32 .w64) [1],
      .pure (.bin .mul .w64) [1, 0],
      .pure (.bin .add .w64) [5, 0],
      .load .w64 0,
      .pure (.const .w64 0x0000000000000001#64) [],
      .pure (.bin .add .w64) [1, 0],
      .pure (.const .w64 0x0000000000000000#64) [],
      .pure (.cmp .ne .w64) [1, 0]
    ],
    term := .condBr 0 65 [18, 15, 14, 13, 5, 12, 11] 36 [19, 18, 17, 16, 15, 14, 13, 5, 12, 11] } :=
  dm_blk_eq% 35

private theorem dm_blk70 : dmL2Dead.blocks[70]? = some {
    params := [.int .w64],
    ops := [
      .pure (.allocaAddr 0 120) [],
      .load .w64 0,
      .pure (.const .w64 0x0000000000000078#64) [],
      .pure (.bin .sub .w64) [3, 0],
      .pure (.allocaAddr 0 88) [],
      .load .w64 0,
      .load .w128 2,
      .pure (.const .w64 0xffffffffffffff98#64) [],
      .pure (.bin .add .w64) [8, 0],
      .load .w64 0,
      .pure (.const .w64 0x0000000000000001#64) [],
      .store .w128 5 4,
      .pure (.const .w64 0x0000000000000010#64) [],
      .pure (.bin .add .w64) [6, 0],
      .store .w64 0 3,
      .pure (.cmp .slt .w64) [11, 2]
    ],
    term := .condBr 0 73 [] 71 [12] } :=
  dm_blk_eq% 70

private theorem dm_blk71 : dmL2Dead.blocks[71]? = some {
    params := [.int .w64],
    ops := [
      .pure (.allocaAddr 0 128) [],
      .load .w64 0,
      .pure (.const .w64 0x0000000000000001#64) [],
      .pure (.bin .shl .w64) [3, 0],
      .pure (.const .w32 0x00000002#32) [],
      .pure (.const .w64 0x0000000000000002#64) [],
      .call 3 4 [4, 2, 0]
    ],
    term := .br 73 [] } :=
  dm_blk_eq% 71

private theorem trunc8_zext64_zext32_shr8 (v : BitVec 16) :
    (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 v >>> 8)).truncate 8 =
      (BitVec.zeroExtend 32 v >>> 8).truncate 8 := by
  bv_omega

private theorem trunc8_zext64_u16 (v : BitVec 16) :
    (BitVec.zeroExtend 64 v).truncate 8 = (BitVec.zeroExtend 32 v).truncate 8 := by
  bv_omega

private theorem optPolySliceReady15_unfold (block : BitVec 64 → Nat → SepProp) (a0 : BitVec 64) :
    OptPolySliceReady block (a0 + 144#64) 15 =
    (OptPolySlotReady block (a0 + 144#64) ∗
      OptPolySlotReady block (a0 + 168#64) ∗
      OptPolySlotReady block (a0 + 192#64) ∗
      OptPolySlotReady block (a0 + 216#64) ∗
      OptPolySlotReady block (a0 + 240#64) ∗
      OptPolySlotReady block (a0 + 264#64) ∗
      OptPolySlotReady block (a0 + 288#64) ∗
      OptPolySlotReady block (a0 + 312#64) ∗
      OptPolySlotReady block (a0 + 336#64) ∗
      OptPolySlotReady block (a0 + 360#64) ∗
      OptPolySlotReady block (a0 + 384#64) ∗
      OptPolySlotReady block (a0 + 408#64) ∗
      OptPolySlotReady block (a0 + 432#64) ∗
      OptPolySlotReady block (a0 + 456#64) ∗
      OptPolySlotReady block (a0 + 480#64) ∗ emp) := by
  simp only [OptPolySliceReady,
    show a0 + 144#64 + 24#64 = a0 + 168#64 by rw [BitVec.add_assoc]; rfl,
    show a0 + 168#64 + 24#64 = a0 + 192#64 by rw [BitVec.add_assoc]; rfl,
    show a0 + 192#64 + 24#64 = a0 + 216#64 by rw [BitVec.add_assoc]; rfl,
    show a0 + 216#64 + 24#64 = a0 + 240#64 by rw [BitVec.add_assoc]; rfl,
    show a0 + 240#64 + 24#64 = a0 + 264#64 by rw [BitVec.add_assoc]; rfl,
    show a0 + 264#64 + 24#64 = a0 + 288#64 by rw [BitVec.add_assoc]; rfl,
    show a0 + 288#64 + 24#64 = a0 + 312#64 by rw [BitVec.add_assoc]; rfl,
    show a0 + 312#64 + 24#64 = a0 + 336#64 by rw [BitVec.add_assoc]; rfl,
    show a0 + 336#64 + 24#64 = a0 + 360#64 by rw [BitVec.add_assoc]; rfl,
    show a0 + 360#64 + 24#64 = a0 + 384#64 by rw [BitVec.add_assoc]; rfl,
    show a0 + 384#64 + 24#64 = a0 + 408#64 by rw [BitVec.add_assoc]; rfl,
    show a0 + 408#64 + 24#64 = a0 + 432#64 by rw [BitVec.add_assoc]; rfl,
    show a0 + 432#64 + 24#64 = a0 + 456#64 by rw [BitVec.add_assoc]; rfl,
    show a0 + 456#64 + 24#64 = a0 + 480#64 by rw [BitVec.add_assoc]; rfl]

private theorem dm_nat_eval_need_le {need peak step m rem paE : Nat}
    (hneed : need ≤ peak + step) (hpaE : m + peak + step * (rem + 1) ≤ paE) : need ≤ paE := by
  rw [Nat.mul_succ, ← Nat.add_assoc] at hpaE
  have h1 : peak + step ≤ m + peak + step * rem + step :=
    Nat.add_le_add_right (Nat.le_trans (Nat.le_add_left peak m) (Nat.le_add_right _ _)) step
  exact Nat.le_trans hneed (Nat.le_trans h1 hpaE)

private theorem dm_nat_eval_s_le {cost step m rem saE : Nat}
    (hcost : cost ≤ step) (hsaE : m + step * (rem + 1) ≤ saE) : cost ≤ saE := by
  rw [Nat.mul_succ, ← Nat.add_assoc] at hsaE
  exact Nat.le_trans hcost (Nat.le_trans (Nat.le_add_left step _) hsaE)

private theorem dm_nat_eval_p_step {m peak step rem paE cost : Nat}
    (hpaE : m + peak + step * (rem + 1) ≤ paE) (heval : cost ≤ step) :
    m + peak + step * rem ≤ paE - cost := by
  rw [Nat.mul_succ, ← Nat.add_assoc] at hpaE
  exact Nat.add_sub_cancel (m + peak + step * rem) cost ▸
    Nat.sub_le_sub_right (Nat.le_trans (Nat.add_le_add_left heval _) hpaE) cost

private theorem dm_nat_eval_s_step {m step rem saE cost : Nat}
    (hsaE : m + step * (rem + 1) ≤ saE) (heval : cost ≤ step) :
    m + step * rem ≤ saE - cost := by
  rw [Nat.mul_succ, ← Nat.add_assoc] at hsaE
  exact Nat.add_sub_cancel (m + step * rem) cost ▸
    Nat.sub_le_sub_right (Nat.le_trans (Nat.add_le_add_left heval _) hsaE) cost

private theorem dm_nat_eval_p_lb {lb m peak step rem paE cost : Nat}
    (hlb : lb ≤ paE - (m + peak + step * (rem + 1))) (heval : cost ≤ step) :
    lb ≤ (paE - cost) - (m + peak + step * rem) := by
  rw [Nat.mul_succ, ← Nat.add_assoc] at hlb
  rw [← Nat.sub_add_eq, Nat.add_comm cost _]
  exact Nat.le_trans hlb (Nat.sub_le_sub_left (Nat.add_le_add_left heval _) paE)

private theorem dm_nat_eval_s_lb {lb m step rem saE cost : Nat}
    (hlb : lb ≤ saE - (m + step * (rem + 1))) (heval : cost ≤ step) :
    lb ≤ (saE - cost) - (m + step * rem) := by
  rw [Nat.mul_succ, ← Nat.add_assoc] at hlb
  rw [← Nat.sub_add_eq, Nat.add_comm cost _]
  exact Nat.le_trans hlb (Nat.sub_le_sub_left (Nat.add_le_add_left heval _) saE)

private theorem dm_nat_interp_p_step {m0 m1 step peak tail paC c1 c2 c3 : Nat}
    (hm : m0 = m1 + step) (hpa : m0 + peak + tail ≤ paC) (hc : c1 + c2 + c3 ≤ step) :
    m1 + peak + tail ≤ paC - c1 - c2 - c3 := by
  rw [hm] at hpa
  have h1 : (m1 + peak + tail) + (c1 + c2 + c3) ≤ paC := by
    have hcomm : (m1 + peak + tail) + step = (m1 + step) + peak + tail := by
      rw [Nat.add_assoc m1 peak tail, Nat.add_assoc m1 (peak + tail) step,
        Nat.add_comm (peak + tail) step, ← Nat.add_assoc m1 step (peak + tail), ← Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left hc _) (hcomm.symm ▸ hpa)
  rw [← Nat.sub_add_eq, ← Nat.sub_add_eq, ← Nat.add_assoc]
  exact Nat.add_sub_cancel (m1 + peak + tail) (c1 + c2 + c3) ▸ Nat.sub_le_sub_right h1 (c1 + c2 + c3)

private theorem dm_nat_interp_s_step {m0 m1 step tail saC s1 s2 s3 : Nat}
    (hm : m0 = m1 + step) (hsa : m0 + tail ≤ saC) (hs : s1 + s2 + s3 ≤ step) :
    m1 + tail ≤ saC - s1 - s2 - s3 := by
  rw [hm] at hsa
  have h1 : (m1 + tail) + (s1 + s2 + s3) ≤ saC := by
    have hcomm : (m1 + tail) + step = (m1 + step) + tail := by
      rw [Nat.add_assoc m1 tail step, Nat.add_comm tail step, ← Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left hs _) (hcomm.symm ▸ hsa)
  rw [← Nat.sub_add_eq, ← Nat.sub_add_eq, ← Nat.add_assoc]
  exact Nat.add_sub_cancel (m1 + tail) (s1 + s2 + s3) ▸ Nat.sub_le_sub_right h1 (s1 + s2 + s3)

private theorem dm_nat_interp_p_lb {lb m0 m1 step peak tail paC c1 c2 c3 : Nat}
    (hm : m0 = m1 + step) (hlb : lb ≤ paC - (m0 + peak + tail)) (hc : c1 + c2 + c3 ≤ step) :
    lb ≤ (paC - c1 - c2 - c3) - (m1 + peak + tail) := by
  rw [hm] at hlb
  have hcomm : (c1 + c2 + c3) + (m1 + peak + tail) ≤ (m1 + step) + peak + tail := by
    rw [Nat.add_comm (c1 + c2 + c3) _, Nat.add_assoc m1 peak tail, Nat.add_assoc m1 (peak + tail) _,
      Nat.add_comm (peak + tail) _, ← Nat.add_assoc m1 _ (peak + tail), ← Nat.add_assoc]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hc m1) peak) tail
  rw [← Nat.sub_add_eq, ← Nat.sub_add_eq, ← Nat.sub_add_eq, ← Nat.add_assoc, ← Nat.add_assoc]
  exact Nat.le_trans hlb (Nat.sub_le_sub_left hcomm paC)

private theorem dm_nat_interp_s_lb {lb m0 m1 step tail saC s1 s2 s3 : Nat}
    (hm : m0 = m1 + step) (hlb : lb ≤ saC - (m0 + tail)) (hs : s1 + s2 + s3 ≤ step) :
    lb ≤ (saC - s1 - s2 - s3) - (m1 + tail) := by
  rw [hm] at hlb
  have hcomm : (s1 + s2 + s3) + (m1 + tail) ≤ (m1 + step) + tail := by
    rw [Nat.add_comm (s1 + s2 + s3) _, Nat.add_assoc m1 tail _, Nat.add_comm tail _, ← Nat.add_assoc]
    exact Nat.add_le_add_right (Nat.add_le_add_left hs m1) tail
  rw [← Nat.sub_add_eq, ← Nat.sub_add_eq, ← Nat.sub_add_eq, ← Nat.add_assoc, ← Nat.add_assoc]
  exact Nat.le_trans hlb (Nat.sub_le_sub_left hcomm saC)

private theorem dm_nat_core_p_in {a b c d e tot avail : Nat}
    (h1 : a + b + c + d + e ≤ tot) (h2 : tot ≤ avail) : c + d + e ≤ avail - a - b := by
  have hle : a + b + (c + d + e) ≤ avail := by
    rw [Nat.add_assoc (a + b) c d, Nat.add_assoc (a + b) (c + d) e] at h1
    exact Nat.le_trans h1 h2
  rw [← Nat.sub_add_eq]
  exact Nat.add_sub_cancel_left (a + b) (c + d + e) ▸ Nat.sub_le_sub_right hle (a + b)

private theorem dm_nat_core_s_in {a b c d tot avail : Nat}
    (h1 : a + b + c + d ≤ tot) (h2 : tot ≤ avail) : c + d ≤ avail - a - b := by
  have hle : a + b + (c + d) ≤ avail := by
    rw [Nat.add_assoc (a + b) c d] at h1
    exact Nat.le_trans h1 h2
  rw [← Nat.sub_add_eq]
  exact Nat.add_sub_cancel_left (a + b) (c + d) ▸ Nat.sub_le_sub_right hle (a + b)

private theorem dm_nat_core_p_fin {a b c d e tot avail fin : Nat}
    (h1 : a + b + c + d + e ≤ tot) (hfin : (avail - a - b) - (c + d + e) ≤ fin) :
    avail - tot ≤ fin := by
  rw [← Nat.sub_add_eq, ← Nat.sub_add_eq, ← Nat.add_assoc] at hfin
  rw [Nat.add_assoc (a + b) c d, Nat.add_assoc (a + b) (c + d) e] at h1
  exact Nat.le_trans (Nat.sub_le_sub_left h1 avail) hfin

private theorem dm_nat_core_s_fin {a b c d tot avail fin : Nat}
    (h1 : a + b + c + d ≤ tot) (hfin : (avail - a - b) - (c + d) ≤ fin) :
    avail - tot ≤ fin := by
  rw [← Nat.sub_add_eq, ← Nat.sub_add_eq, ← Nat.add_assoc] at hfin
  rw [Nat.add_assoc (a + b) c d] at h1
  exact Nat.le_trans (Nat.sub_le_sub_left h1 avail) hfin

set_option maxHeartbeats 1600000 in
/-- Main decoding loop (`blk 27 .. 26 -> blk 70 -> blk 73 .. 103 -> blk 14 -> 15`). -/
private theorem v5_main_loop_from_27 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : AllocIface onExit pl ctx) (dqDec : Dfrac) (cpuInv : SepProp)
    (tp : BitVec 64) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (selfPtr sretPtr pvPtr outPtr : BitVec 64) (dec : PolyDecoder) (bps : List (BitVec 64))
    (pointsVecs : List (List Pt)) (outFin : List (BitVec 8))
    (interpPhysStep interpSlotsStep evalPhysPeak evalPhysStep evalSlotsStep : Nat)
    (pa sa : Nat) (R : SepProp)
    (h16 : dec.pts.length = 16) (hbps16 : bps.length = 16) (hwf : PolyDecoderWf dec)
    (hreq : 2 * dec.ptsNeeded ≤ A.maxReq)
    (hself_bnd : selfPtr.toNat + 0x190 ≤ 2 ^ 64) (hsret_bnd : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (ha0_bnd : (ab 0).toNat + 624 ≤ 2 ^ 64)
    (hpv_ne : pvPtr ≠ 0#64) (hpv_bnd : pvPtr.toNat + 256 ≤ 2 ^ 64)
    (hout_ne : outPtr ≠ 0#64) (hout_bnd : outPtr.toNat + 2 * dec.ptsNeeded ≤ 2 ^ 64)
    (hpv_eq : pointsVecs = expectedPointsVecs dec 0 16)
    (hge_all : ∀ k < 16, dec.necessaryPoints k ≤ (dec.pts.getD k SortedSetPt.new).vec.length)
    (hmax_nec : ∀ k < 16, 2 * (dec.necessaryPoints k + 1) ≤ A.maxReq)
    (hinterp_p : ∀ k < 16, 1 ≤ dec.necessaryPoints k →
      A.allocPhys (2 * dec.necessaryPoints k) + A.allocPhys (2 * (dec.necessaryPoints k + 1)) +
        A.allocPhys (2 * (dec.necessaryPoints k + 1)) ≤ interpPhysStep)
    (hinterp_s : ∀ k < 16, 1 ≤ dec.necessaryPoints k →
      A.allocSlots (2 * dec.necessaryPoints k) + A.allocSlots (2 * (dec.necessaryPoints k + 1)) +
        A.allocSlots (2 * (dec.necessaryPoints k + 1)) ≤ interpSlotsStep)
    (heval_need_p : ∀ k < 16,
      polyComputeAtPhysNeedGen A.allocPhys A.reallocPhys (dec.necessaryPoints k) ≤ evalPhysPeak + evalPhysStep)
    (heval_cost_p : ∀ k < 16,
      polyComputeAtPhysCostGen A.allocPhys A.reallocPhys A.freeRefund (dec.necessaryPoints k) ≤ evalPhysStep)
    (heval_cost_s : ∀ k < 16,
      polyComputeAtSlotsCostGen A.allocSlots A.reallocSlots (dec.necessaryPoints k) ≤ evalSlotsStep)
    (hpn1 : 1 ≤ dec.ptsNeeded) (hmax8 : 8 ≤ A.maxReq)
    (hpa_init : 16 * interpPhysStep + evalPhysPeak + evalPhysStep * dec.ptsNeeded ≤ pa)
    (hsa_init : interpSlotsStep * 16 + evalSlotsStep * dec.ptsNeeded ≤ sa)
    (hloop_ok : ∃ pFin, dec.decodedMessageLoop pointsVecs 0 dec.ptsNeeded (List.replicate 16 none) [] = .ok (pFin, outFin))
    (hret : ∀ paFin saFin,
      pa - (16 * interpPhysStep + evalPhysPeak + evalPhysStep * dec.ptsNeeded) ≤ paFin →
      sa - (interpSlotsStep * 16 + evalSlotsStep * dec.ptsNeeded) ≤ saFin →
      (SpqrOptByteVecOwn A.Block sretPtr .full (some outFin) ∗
        SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗
        A.Heap paFin saFin ∗ cpuInv ∗ R) ⊢ post []) :
    let refs16 : List (BitVec 64 × Nat) := (List.range 16).map fun k => (bps.getD k 0#64, dec.necessaryPoints k)
    (ptsToUninit (ab 0) 64 ∗
      ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
      ptsToUninit (ab 0 + 72#64) 16 ∗
      ptsToU64 (ab 0 + 88#64) .full sretPtr ∗
      ptsToU64 (ab 0 + 96#64) .full 16#64 ∗
      ptsToU64 (ab 0 + 104#64) .full pvPtr ∗
      ptsToU64 (ab 0 + 112#64) .full 16#64 ∗
      OptPolySliceOwn A.Block (ab 0 + 120#64) (List.replicate 16 none) ∗
      ptsToU64 (ab 0 + 504#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗
      ptsToU64 (ab 0 + 512#64) .full outPtr ∗
      ptsToU64 (ab 0 + 520#64) .full 0#64 ∗
      ptsToUninit (ab 0 + 528#64) 96 ∗
      ptsToUninit sretPtr 24 ∗
      PtRefSliceOwn pvPtr refs16 ∗ A.Block pvPtr 256 ∗
      ptsToUninit outPtr (2 * dec.ptsNeeded) ∗ A.Block outPtr (2 * dec.ptsNeeded) ∗
      SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗
      A.Heap pa sa ∗ cpuInv ∗ R) ⊢
    (dmCtx A dqDec cpuInv tp ab post).wpBlk 27
      [.int .w64 (ab 0 + 624#64), .int .w64 (BitVec.ofNat 64 (2 * dec.ptsNeeded)),
       .int .w64 0#64, .int .w64 (BitVec.ofNat 64 dec.ptsNeeded), .int .w64 24#64,
       .int .w64 selfPtr, .int .w64 0#64, .int .w64 (ab 0 + 120#64)] := by
  let a0 := ab 0
  let refs16 : List (BitVec 64 × Nat) := (List.range 16).map fun k => (bps.getD k 0#64, dec.necessaryPoints k)
  have hmax := A.maxReq_le
  have hpn_lt63 : 2 * dec.ptsNeeded < 2 ^ 63 := by dsimp [MAX_MALLOC_REQ] at hmax; omega
  suffices hloop : ∀ (rem x : Nat) (deadP1 : BitVec 64) (polys : List (Option Poly))
      (out : List (BitVec 8)) (paC saC : Nat),
      x + rem = dec.ptsNeeded → 1 ≤ rem →
      polys.length = 16 → out.length = 2 * x →
      (∀ k < 16, ∀ p : Poly, polys.getD k none = some p → p.coefficients.length = dec.necessaryPoints k) →
      (polys.filter Option.isNone).length * interpPhysStep + evalPhysPeak + evalPhysStep * rem ≤ paC →
      (polys.filter Option.isNone).length * interpSlotsStep + evalSlotsStep * rem ≤ saC →
      pa - (16 * interpPhysStep + evalPhysPeak + evalPhysStep * dec.ptsNeeded) ≤
        paC - ((polys.filter Option.isNone).length * interpPhysStep + evalPhysPeak + evalPhysStep * rem) →
      sa - (interpSlotsStep * 16 + evalSlotsStep * dec.ptsNeeded) ≤
        saC - ((polys.filter Option.isNone).length * interpSlotsStep + evalSlotsStep * rem) →
      (∃ pFin, dec.decodedMessageLoop pointsVecs x rem polys out = .ok (pFin, outFin)) →
      (ptsToUninit a0 64 ∗
        ptsToU64 (a0 + 64#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
        ptsToUninit (a0 + 72#64) 16 ∗
        ptsToU64 (a0 + 88#64) .full sretPtr ∗
        ptsToU64 (a0 + 96#64) .full 16#64 ∗
        ptsToU64 (a0 + 104#64) .full pvPtr ∗
        ptsToU64 (a0 + 112#64) .full 16#64 ∗
        OptPolySliceOwn A.Block (a0 + 120#64) polys ∗
        ptsToU64 (a0 + 504#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗
        ptsToU64 (a0 + 512#64) .full outPtr ∗
        ptsToU64 (a0 + 520#64) .full (BitVec.ofNat 64 (2 * x)) ∗
        ptsToUninit (a0 + 528#64) 96 ∗
        ptsToUninit sretPtr 24 ∗
        PtRefSliceOwn pvPtr refs16 ∗ A.Block pvPtr 256 ∗
        ptsTo outPtr .full out ∗
        ptsToUninit (outPtr + BitVec.ofNat 64 (2 * x)) (2 * dec.ptsNeeded - 2 * x) ∗
        A.Block outPtr (2 * dec.ptsNeeded) ∗
        SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗
        A.Heap paC saC ∗ cpuInv ∗ R) ⊢
      (dmCtx A dqDec cpuInv tp ab post).wpBlk 27
        [.int .w64 (a0 + 624#64), .int .w64 deadP1,
         .int .w64 (BitVec.ofNat 64 (2 * x)), .int .w64 (BitVec.ofNat 64 dec.ptsNeeded),
         .int .w64 24#64, .int .w64 selfPtr, .int .w64 (BitVec.ofNat 64 x),
         .int .w64 (a0 + 120#64)] by
    have h0 := hloop dec.ptsNeeded 0 (BitVec.ofNat 64 (2 * dec.ptsNeeded)) (List.replicate 16 none) [] pa sa
      (by omega) hpn1 (by simp) rfl
      (fun k _ p hp => by rw [List.getD_eq_getElem?_getD, List.getElem?_replicate] at hp; split at hp <;> simp at hp)
      (by simpa using hpa_init) (by simpa [Nat.mul_comm] using hsa_init)
      (by simp) (by simp [Nat.mul_comm]) hloop_ok
    refine Entails.trans ?_ h0
    simp only [a0, refs16, ptsTo_nil, emp_sepConj, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
    exact Entails.rfl
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ _ h1; omega
  | succ rem ih =>
    intro x deadP1 polys out paC saC hsum _ hpl16 hout_len hpl_inv hpaC hsaC hpa_lb hsa_lb hok
    set idx := x % 16
    have hidx16 : idx < 16 := Nat.mod_lt x (by decide)
    have hnec_b := nec_bounds_of_idx_lt (dec := dec) (idx := x) (by omega) (by dsimp [MAX_MALLOC_REQ] at hmax ⊢; omega)
    have hnec1 : 1 ≤ dec.necessaryPoints idx := hnec_b.1
    -- Shared continuation from `blk 67`: push `(hiByte, loByte)` of `val16` into `out` and continue/exit
    have hblk67 : ∀ (polys' : List (Option Poly)) (val16 : BitVec 16) (hiW loW : BitVec 64) (pa1 sa1 : Nat),
        hiW.truncate 8 = (BitVec.zeroExtend 32 val16 >>> 8).truncate 8 →
        loW.truncate 8 = (BitVec.zeroExtend 32 val16).truncate 8 →
        polys'.length = 16 →
        (∀ k < 16, ∀ p : Poly, polys'.getD k none = some p → p.coefficients.length = dec.necessaryPoints k) →
        (polys'.filter Option.isNone).length * interpPhysStep + evalPhysPeak + evalPhysStep * rem ≤ pa1 →
        (polys'.filter Option.isNone).length * interpSlotsStep + evalSlotsStep * rem ≤ sa1 →
        pa - (16 * interpPhysStep + evalPhysPeak + evalPhysStep * dec.ptsNeeded) ≤
          pa1 - ((polys'.filter Option.isNone).length * interpPhysStep + evalPhysPeak + evalPhysStep * rem) →
        sa - (interpSlotsStep * 16 + evalSlotsStep * dec.ptsNeeded) ≤
          sa1 - ((polys'.filter Option.isNone).length * interpSlotsStep + evalSlotsStep * rem) →
        (∃ pFin, dec.decodedMessageLoop pointsVecs (x + 1) rem polys' (out ++ u16ToBeBytes val16) = .ok (pFin, outFin)) →
        (ptsToUninit a0 64 ∗
          ptsToU64 (a0 + 64#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
          ptsToUninit (a0 + 72#64) 16 ∗
          ptsToU64 (a0 + 88#64) .full sretPtr ∗
          ptsToU64 (a0 + 96#64) .full 16#64 ∗
          ptsToU64 (a0 + 104#64) .full pvPtr ∗
          ptsToU64 (a0 + 112#64) .full 16#64 ∗
          OptPolySliceOwn A.Block (a0 + 120#64) polys' ∗
          ptsToU64 (a0 + 504#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗
          ptsToU64 (a0 + 512#64) .full outPtr ∗
          ptsToU64 (a0 + 520#64) .full (BitVec.ofNat 64 (2 * x)) ∗
          ptsToUninit (a0 + 528#64) 96 ∗
          ptsToUninit sretPtr 24 ∗
          PtRefSliceOwn pvPtr refs16 ∗ A.Block pvPtr 256 ∗
          ptsTo outPtr .full out ∗
          ptsToUninit (outPtr + BitVec.ofNat 64 (2 * x)) (2 * dec.ptsNeeded - 2 * x) ∗
          A.Block outPtr (2 * dec.ptsNeeded) ∗
          SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗
          A.Heap pa1 sa1 ∗ cpuInv ∗ R) ⊢
        (dmCtx A dqDec cpuInv tp ab post).wpBlk 67
          [.int .w64 (a0 + 624#64), .int .w64 loW, .int .w64 (BitVec.ofNat 64 (2 * x)),
           .int .w64 (BitVec.ofNat 64 dec.ptsNeeded), .int .w64 24#64, .int .w64 selfPtr,
           .int .w64 hiW, .int .w64 (BitVec.ofNat 64 x), .int .w64 (a0 + 120#64)] := by
      intro polys' val16 hiW loW pa1 sa1 hhi_b hlo_b hpl16' hpl_inv' hpa1 hsa1 hpa_lb1 hsa_lb1 hok'
      have hout_sp : ptsToUninit (outPtr + BitVec.ofNat 64 (2 * x)) (2 * dec.ptsNeeded - 2 * x) =
          (ptsToUninit (outPtr + BitVec.ofNat 64 (2 * x)) 1 ∗
            ptsToUninit (outPtr + BitVec.ofNat 64 (2 * x + 1)) 1 ∗
            ptsToUninit (outPtr + BitVec.ofNat 64 (2 * (x + 1))) (2 * dec.ptsNeeded - 2 * (x + 1))) := by
        rw [show 2 * dec.ptsNeeded - 2 * x = 1 + (1 + (2 * dec.ptsNeeded - 2 * (x + 1))) by omega,
          ptsToUninit_add (by omega), ptsToUninit_add (by omega),
          bv_add_ofNat_add, bv_add_ofNat_add, show 2 * x + 1 + 1 = 2 * (x + 1) by omega]
      refine entails_lhs_eq (by conv => lhs; rw [hout_sp]) ?_
      prog_enter
      prog_steps_block
      have h2x1 : BitVec.ofNat 64 (2 * x) + 1#64 = BitVec.ofNat 64 (2 * x + 1) := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      have hne_out1 : (BitVec.ofNat 64 (2 * x) + 1#64 != BitVec.ofNat 64 (2 * dec.ptsNeeded)) = true := by
        rw [h2x1, bne_iff_ne]
        intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 2 * x + 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 2 * dec.ptsNeeded < 2 ^ 64)] at this
        omega
      refine entails_ite_true hne_out1 ?_
      -- `blk 26`: store `loByte`, increment `out.len` to `2 * (x + 1)`, check `x + 1 == ptsNeeded`
      refine wpBlk_args_eq (by rw [h2x1]) ?_
      refine entails_lhs_eq (by conv => lhs; simp only [ptsTo_encodeLE_w8, ptsTo_encodeLE_w64]; rw [h2x1]) ?_
      prog_enter
      prog_steps_block
      have hout_app :
          (ptsTo outPtr .full out ∗
            ptsToU8 (outPtr + BitVec.ofNat 64 (2 * x)) .full ((BitVec.zeroExtend 32 val16 >>> 8).truncate 8) ∗
            ptsToU8 (outPtr + BitVec.ofNat 64 (2 * x + 1)) .full ((BitVec.zeroExtend 32 val16).truncate 8)) =
          ptsTo outPtr .full (out ++ u16ToBeBytes val16) := by
        rw [u16_be_bytes_eq val16, ptsTo_append (by simp [hout_len]; omega), hout_len]
        have h2 : ptsTo (outPtr + BitVec.ofNat 64 (2 * x)) .full
            [(BitVec.zeroExtend 32 val16 >>> 8).truncate 8, (BitVec.zeroExtend 32 val16).truncate 8] =
            (ptsToU8 (outPtr + BitVec.ofNat 64 (2 * x)) .full ((BitVec.zeroExtend 32 val16 >>> 8).truncate 8) ∗
              ptsToU8 (outPtr + BitVec.ofNat 64 (2 * x + 1)) .full ((BitVec.zeroExtend 32 val16).truncate 8)) := by
          change ptsTo (outPtr + BitVec.ofNat 64 (2 * x)) .full
            ([(BitVec.zeroExtend 32 val16 >>> 8).truncate 8] ++ [(BitVec.zeroExtend 32 val16).truncate 8]) = _
          rw [ptsTo_append (by simp), show ([(BitVec.zeroExtend 32 val16 >>> 8).truncate 8]).length = 1 from rfl,
            bv_add_ofNat_add]; rfl
        rw [h2]
      have h2x2 : BitVec.ofNat 64 (2 * x) + 2#64 = BitVec.ofNat 64 (2 * (x + 1)) := by
        rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hx1 : BitVec.ofNat 64 x + 1#64 = BitVec.ofNat 64 (x + 1) := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      refine entails_lhs_eq (by
        conv => lhs; simp only [ptsTo_encodeLE_w8, ptsTo_encodeLE_w64]; rw [h2x2, hhi_b, hlo_b]) ?_
      cases rem with
      | zero =>
        have hdone_t : (BitVec.ofNat 64 x + 1#64 == BitVec.ofNat 64 dec.ptsNeeded) = true := by
          rw [hx1, show x + 1 = dec.ptsNeeded by omega]; simp
        refine entails_ite_true hdone_t ?_
        obtain ⟨pFin, hok_fin⟩ := hok'
        simp only [PolyDecoder.decodedMessageLoop, Except.ok.injEq, Prod.mk.injEq] at hok_fin
        rcases hok_fin with ⟨_, hout_fin_eq⟩
        -- Convert `OptPolySliceOwn polys'` to `OptPolySlotReady` (`polys'[0]`) + `OptPolySliceReady 15`
        have hpolys_ready : OptPolySliceOwn A.Block (a0 + 120#64) polys' ⊢
            |==> (OptPolySlotReady A.Block (a0 + 120#64) ∗ OptPolySliceReady A.Block (a0 + 144#64) 15) := by
          have h := optPolySliceOwn_to_ready_gen A.Block polys' (a0 + 120#64)
          rw [hpl16'] at h
          simpa [OptPolySliceReady, show a0 + 120#64 + 24#64 = a0 + 144#64 by rw [BitVec.add_assoc]; rfl] using h
        refine Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono_left _ hpolys_ready) (Entails.trans (bupd_frame_r _ _)
            (dmWpBlk_bupd_of_alloca_load (bid := 70) (dm_blk_eq% 70) rfl ?_)))
        have hout_pair : (ptsToU64 (a0 + 504#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗
            ptsToU64 (a0 + 512#64) .full outPtr) =
            ptsTo (a0 + 504#64) .full
              (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ++ leBytes64 outPtr) 0)) := by
          rw [word128_of_pair64, ← ptsTo_u64_pair_to_ptsTo16,
            show a0 + 504#64 + 8#64 = a0 + 512#64 by rw [BitVec.add_assoc]; rfl]
        have hsret_sp : ptsToUninit sretPtr 24 = (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8) := by
          rw [show ptsToUninit sretPtr 24 = ptsToUninit sretPtr (16 + 8) from rfl,
            ptsToUninit_add (by decide), show sretPtr + BitVec.ofNat 64 16 = sretPtr + 16#64 from rfl]
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (Entails.of_eq hout_pair)) ?_)
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (Entails.of_eq hout_app)) ?_)
        refine Entails.trans (by rw [hsret_sp]; sep_perm : _ ⊢ OptPolySlotReady A.Block (a0 + 120#64) ∗ _) ?_
        unfold OptPolySlotReady
        rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro cap0W
        rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro cap0
        rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro buf0Ptr
        rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro ⟨_, hcase0⟩
        -- Enter `blk 70` via `dm_blk70`
        dsimp only [MidBlockCtx.wpBlk]
        refine ProofLib.V4.Tactics.wpBlockTerm_enter_erased
          (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dmProg (dmExt A dqDec cpuInv) { tlsBase := tp } (fun o _ => onExit o))
          dm_blk70 ?_
        prog_steps_block
        have hsret_w128 : ptsTo sretPtr .full
            (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ++ leBytes64 outPtr) 0)) =
            (ptsToU64 sretPtr .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗ ptsToU64 (sretPtr + 8#64) .full outPtr) := by
          rw [word128_of_pair64, ptsTo_u64_pair_to_ptsTo16]
        have hout_len_fin : outFin.length = 2 * dec.ptsNeeded := by
          rw [← hout_fin_eq]; simp [hout_len, u16ToBeBytes]; omega
        have hfold_out :
            (ptsToU64 sretPtr .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗
              ptsToU64 (sretPtr + 8#64) .full outPtr ∗
              ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (2 * (x + 1))) ∗
              ptsTo outPtr .full (out ++ u16ToBeBytes val16) ∗
              ptsToUninit (outPtr + BitVec.ofNat 64 (2 * (x + 1))) (2 * dec.ptsNeeded - 2 * (x + 1)) ∗
              A.Block outPtr (2 * dec.ptsNeeded)) ⊢
            SpqrOptByteVecOwn A.Block sretPtr .full (some outFin) := by
          unfold SpqrOptByteVecOwn SpqrByteVecOwn
          rw [hout_fin_eq, show 2 * (x + 1) = 2 * dec.ptsNeeded by omega, Nat.sub_self, ptsToUninit_zero]
          refine Entails.trans ?_ (sepExists_intro _ (2 * dec.ptsNeeded))
          refine Entails.trans ?_ (sepExists_intro _ outPtr)
          refine pure_sepConj_intro_left ⟨hsret_bnd, by omega, by omega, hout_ne, hout_bnd⟩ ?_
          have hne0 : 2 * dec.ptsNeeded ≠ 0 := by omega
          simp only [hne0, ↓reduceIte, hout_len_fin, Nat.sub_self, ptsToUninit_zero]
          sep_perm
        have ha0_96 : (ptsToUninit a0 64 ∗ ptsToU64 (a0 + 64#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
            ptsToUninit (a0 + 72#64) 16 ∗ ptsToU64 (a0 + 88#64) .full sretPtr) ⊢ |==> ptsToUninit a0 96 := by
          refine Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _)
            (Entails.trans (sepConj_mono_right _ (ptsToU64_to_uninit _ _)) (bupd_frame_l _ _))) (bupd_sepConj _ _)))
            (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
          rw [← sepConj_assoc, ← sepConj_assoc,
            show a0 + 64#64 = a0 + BitVec.ofNat 64 64 from rfl, ← ptsToUninit_add (by decide : 64 + 8 ≤ 2 ^ 64),
            show a0 + 72#64 = a0 + BitVec.ofNat 64 72 from rfl, ← ptsToUninit_add (by decide : 72 + 16 ≤ 2 ^ 64),
            show a0 + 88#64 = a0 + BitVec.ofNat 64 88 from rfl, ← ptsToUninit_add (by decide : 88 + 8 ≤ 2 ^ 64)]
          exact Entails.rfl
        have ha504_120 :
            (ptsTo (a0 + 504#64) .full
                (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ++ leBytes64 outPtr) 0)) ∗
              ptsToU64 (a0 + 520#64) .full (BitVec.ofNat 64 (2 * (x + 1))) ∗
              ptsToUninit (a0 + 528#64) 96) ⊢ |==> ptsToUninit (a0 + 504#64) 120 := by
          have h1 : ptsTo (a0 + 504#64) .full
              (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ++ leBytes64 outPtr) 0)) ⊢
              |==> ptsToUninit (a0 + 504#64) 16 := by
            rw [word128_of_pair64]
            simpa [leBytes64] using ptsTo_uninit_of_full (a0 + 504#64)
              (leBytes64 (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ++ leBytes64 outPtr)
          refine Entails.trans (sepConj_mono h1
            (Entails.trans (sepConj_mono_left _ (ptsToU64_to_uninit _ _)) (bupd_frame_r _ _)))
            (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
          rw [← sepConj_assoc,
            show a0 + 520#64 = (a0 + 504#64) + BitVec.ofNat 64 16 by rw [BitVec.add_assoc]; rfl,
            ← ptsToUninit_add (by decide : 16 + 8 ≤ 2 ^ 64),
            show a0 + 528#64 = (a0 + 504#64) + BitVec.ofNat 64 24 by rw [BitVec.add_assoc]; rfl,
            ← ptsToUninit_add (by decide : 24 + 96 ≤ 2 ^ 64)]
          exact Entails.rfl
        have hpv_u : PtRefSliceOwn pvPtr refs16 ⊢ |==> ptsToUninit pvPtr 256 := by
          simpa [refs16] using ptRefSliceOwn_to_uninit pvPtr refs16 (by simp [refs16])
        have hfin73 :
            (ptsToUninit a0 96 ∗ ptsToU64 (a0 + 96#64) .full 16#64 ∗ ptsToU64 (a0 + 104#64) .full pvPtr ∗
              ptsToUninit (a0 + 112#64) 32 ∗ OptPolySliceReady A.Block (a0 + 144#64) 15 ∗
              ptsToUninit (a0 + 504#64) 120 ∗ ptsToUninit pvPtr 256 ∗ A.Block pvPtr 256 ∗ A.Heap pa1 sa1 ∗
              (SpqrOptByteVecOwn A.Block sretPtr .full (some outFin) ∗
                SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗ cpuInv ∗ R)) ⊢
            (dmCtx A dqDec cpuInv tp ab post).wpBlk 73 [] := by
          rw [optPolySliceReady15_unfold]
          exact Entails.trans (by sep_perm)
            (v5_exit_from_73 A dqDec cpuInv tp ab post pvPtr pa1 sa1 _ ha0_bnd hpv_ne
              (Entails.trans (by sep_perm) (hret pa1 sa1 (by omega) (by omega))))
        refine entails_lhs_eq (by
          conv => lhs; simp only [ptsTo_encodeLE_w128, ptsTo_encodeLE_w64]; rw [hsret_w128]) ?_
        rcases hcase0 with ⟨hc0, hslt_t0⟩ | ⟨hc0_pos, h2c0, hcapW0, hslt_f0, hbuf0_ne⟩
        · subst hc0
          refine entails_ite_true hslt_t0 ?_
          have h32 : (ptsToU64 (a0 + 112#64) .full 16#64 ∗ ptsToU64 (a0 + 120#64) .full cap0W ∗
              ptsToUninit (a0 + 120#64 + 8#64) 16) ⊢ |==> ptsToUninit (a0 + 112#64) 32 := by
            refine Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _)
              (Entails.trans (sepConj_mono_left _ (ptsToU64_to_uninit _ _)) (bupd_frame_r _ _)))
              (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
            rw [← sepConj_assoc,
              show a0 + 120#64 = (a0 + 112#64) + BitVec.ofNat 64 8 by rw [BitVec.add_assoc]; rfl,
              ← ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64),
              show a0 + 112#64 + BitVec.ofNat 64 8 + 8#64 = (a0 + 112#64) + BitVec.ofNat 64 16 by rw [BitVec.add_assoc]; rfl,
              ← ptsToUninit_add (by decide : 16 + 16 ≤ 2 ^ 64)]
            exact Entails.rfl
          have hall :
              ((ptsToUninit a0 64 ∗ ptsToU64 (a0 + 64#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
                  ptsToUninit (a0 + 72#64) 16 ∗ ptsToU64 (a0 + 88#64) .full sretPtr) ∗
               (ptsTo (a0 + 504#64) .full
                    (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ++ leBytes64 outPtr) 0)) ∗
                  ptsToU64 (a0 + 520#64) .full (BitVec.ofNat 64 (2 * (x + 1))) ∗
                  ptsToUninit (a0 + 528#64) 96) ∗
               (ptsToU64 (a0 + 112#64) .full 16#64 ∗ ptsToU64 (a0 + 120#64) .full cap0W ∗
                  ptsToUninit (a0 + 120#64 + 8#64) 16) ∗
               PtRefSliceOwn pvPtr refs16 ∗
               (ptsToU64 sretPtr .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗
                  ptsToU64 (sretPtr + 8#64) .full outPtr ∗
                  ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (2 * (x + 1))) ∗
                  ptsTo outPtr .full (out ++ u16ToBeBytes val16) ∗
                  ptsToUninit (outPtr + BitVec.ofNat 64 (2 * (x + 1))) (2 * dec.ptsNeeded - 2 * (x + 1)) ∗
                  A.Block outPtr (2 * dec.ptsNeeded))) ⊢
              |==> (ptsToUninit a0 96 ∗ ptsToUninit (a0 + 504#64) 120 ∗ ptsToUninit (a0 + 112#64) 32 ∗
                    ptsToUninit pvPtr 256 ∗ SpqrOptByteVecOwn A.Block sretPtr .full (some outFin)) := by
            refine Entails.trans (sepConj_mono ha0_96
              (Entails.trans (sepConj_mono ha504_120
                (Entails.trans (sepConj_mono h32
                  (Entails.trans (sepConj_mono hpv_u hfold_out) (bupd_frame_r _ _)))
                  (bupd_sepConj _ _))) (bupd_sepConj _ _))) (bupd_sepConj _ _)
          refine entails_lhs_eq (by conv => lhs; simp only [↓reduceIte]) ?_
          refine Entails.trans (by sep_perm)
            (Entails.trans (sepConj_mono_left _ hall) (Entails.trans (bupd_frame_r _ _)
              (dmWpBlk_bupd_of_alloca_load (bid := 73) (dm_blk_eq% 73) rfl ?_)))
          exact Entails.trans (by sep_perm) hfin73
        · have hc0_ne : cap0 ≠ 0 := by omega
          refine entails_ite_false hslt_f0 ?_
          refine entails_lhs_eq (by
            conv => lhs; simp only [hc0_ne, ↓reduceIte]; rw [show a0 + 120#64 + 8#64 = a0 + 128#64 by rw [BitVec.add_assoc]; rfl]) ?_
          refine ProofLib.V4.Tactics.wpBlockTerm_enter_erased
            (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dmProg (dmExt A dqDec cpuInv) { tlsBase := tp } (fun o _ => onExit o))
            dm_blk71 ?_
          prog_steps_block
          have hshl0 : cap0W <<< 1 = BitVec.ofNat 64 (cap0 * 2) := by
            rw [hcapW0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
          have h32 : (ptsToU64 (a0 + 112#64) .full 16#64 ∗ ptsToU64 (a0 + 120#64) .full cap0W ∗
              ptsToU64 (a0 + 128#64) .full buf0Ptr ∗ ptsToUninit (a0 + 120#64 + 16#64) 8) ⊢
              |==> ptsToUninit (a0 + 112#64) 32 := by
            refine Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _)
              (Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _)
                (Entails.trans (sepConj_mono_left _ (ptsToU64_to_uninit _ _)) (bupd_frame_r _ _))) (bupd_sepConj _ _)))
              (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
            rw [← sepConj_assoc, ← sepConj_assoc,
              show a0 + 120#64 = (a0 + 112#64) + BitVec.ofNat 64 8 by rw [BitVec.add_assoc]; rfl,
              ← ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64),
              show a0 + 128#64 = (a0 + 112#64) + BitVec.ofNat 64 16 by rw [BitVec.add_assoc]; rfl,
              ← ptsToUninit_add (by decide : 16 + 8 ≤ 2 ^ 64),
              show a0 + 112#64 + BitVec.ofNat 64 8 + 16#64 = (a0 + 112#64) + BitVec.ofNat 64 24 by rw [BitVec.add_assoc]; rfl,
              ← ptsToUninit_add (by decide : 24 + 8 ≤ 2 ^ 64)]
            exact Entails.rfl
          have hall :
              ((ptsToUninit a0 64 ∗ ptsToU64 (a0 + 64#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
                  ptsToUninit (a0 + 72#64) 16 ∗ ptsToU64 (a0 + 88#64) .full sretPtr) ∗
               (ptsTo (a0 + 504#64) .full
                    (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ++ leBytes64 outPtr) 0)) ∗
                  ptsToU64 (a0 + 520#64) .full (BitVec.ofNat 64 (2 * (x + 1))) ∗
                  ptsToUninit (a0 + 528#64) 96) ∗
               (ptsToU64 (a0 + 112#64) .full 16#64 ∗ ptsToU64 (a0 + 120#64) .full cap0W ∗
                  ptsToU64 (a0 + 128#64) .full buf0Ptr ∗ ptsToUninit (a0 + 120#64 + 16#64) 8) ∗
               PtRefSliceOwn pvPtr refs16 ∗
               (ptsToU64 sretPtr .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗
                  ptsToU64 (sretPtr + 8#64) .full outPtr ∗
                  ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (2 * (x + 1))) ∗
                  ptsTo outPtr .full (out ++ u16ToBeBytes val16) ∗
                  ptsToUninit (outPtr + BitVec.ofNat 64 (2 * (x + 1))) (2 * dec.ptsNeeded - 2 * (x + 1)) ∗
                  A.Block outPtr (2 * dec.ptsNeeded))) ⊢
              |==> (ptsToUninit a0 96 ∗ ptsToUninit (a0 + 504#64) 120 ∗ ptsToUninit (a0 + 112#64) 32 ∗
                    ptsToUninit pvPtr 256 ∗ SpqrOptByteVecOwn A.Block sretPtr .full (some outFin)) := by
            refine Entails.trans (sepConj_mono ha0_96
              (Entails.trans (sepConj_mono ha504_120
                (Entails.trans (sepConj_mono h32
                  (Entails.trans (sepConj_mono hpv_u hfold_out) (bupd_frame_r _ _)))
                  (bupd_sepConj _ _))) (bupd_sepConj _ _))) (bupd_sepConj _ _)
          let F_71 : SepProp :=
            ptsToUninit a0 96 ∗ ptsToU64 (a0 + 96#64) .full 16#64 ∗ ptsToU64 (a0 + 104#64) .full pvPtr ∗
            ptsToUninit (a0 + 112#64) 32 ∗ OptPolySliceReady A.Block (a0 + 144#64) 15 ∗
            ptsToUninit (a0 + 504#64) 120 ∗ ptsToUninit pvPtr 256 ∗ A.Block pvPtr 256 ∗
            SpqrOptByteVecOwn A.Block sretPtr .full (some outFin) ∗
            SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗ cpuInv ∗ R
          refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd
            (P := dmProg) (ext := dmExt A dqDec cpuInv) (cfg := { tlsBase := tp }) (onExit := onExit)
            (xs := [buf0Ptr, cap0W <<< 1, 2#64])
            (F := F_71) rfl
            (dmExt_calls_dealloc A dqDec cpuInv buf0Ptr (cap0 * 2) pa1 sa1) rfl rfl ?_ ?_
          · refine Entails.trans (by sep_perm)
              (Entails.trans (sepConj_mono_left _ hall) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
            dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, F_71]
            refine Entails.trans ?_ (sepConj_mono_left _
              (pure_sepConj_intro_left (show buf0Ptr = buf0Ptr ∧ buf0Ptr ≠ 0#64 from ⟨rfl, hbuf0_ne⟩) Entails.rfl))
            sep_perm
          · dsimp only [F_71, ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList]
            exact Entails.trans (by sep_perm) hfin73
      | succ rem' =>
        have hdone_f : (BitVec.ofNat 64 x + 1#64 == BitVec.ofNat 64 dec.ptsNeeded) = false := by
          rw [hx1, beq_eq_false_iff_ne]
          intro heq
          have := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : x + 1 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : dec.ptsNeeded < 2 ^ 64)] at this
          omega
        refine entails_ite_false hdone_f ?_
        refine wpBlk_args_eq (by rw [hx1, h2x2]) ?_
        have hrec := ih (x + 1) loW polys' (out ++ u16ToBeBytes val16) pa1 sa1 (by omega) (by omega)
          hpl16' (by simp [hout_len, u16ToBeBytes]; omega) hpl_inv' hpa1 hsa1 hpa_lb1 hsa_lb1 hok'
        exact Entails.trans (by rw [← hout_app]; sep_perm) hrec
    -- Now step `blk 27`: look up `self.pts[idx]` and unfold `decodedMessageLoop`
    set target : Pt := { x := GF16.new (BitVec.ofNat 16 (x / 16)), y := GF16.ZERO }
    have hidx_pts : idx < dec.pts.length := by omega
    have hpts_get : dec.pts[idx]? = some (dec.pts[idx]'hidx_pts) := List.getElem?_eq_getElem hidx_pts
    have hpts_getD : dec.pts.getD idx SortedSetPt.new = dec.pts[idx]'hidx_pts := by
      rw [List.getD_eq_getElem?_getD, hpts_get]; rfl
    have hwf_idx : SortedSetPtWf (dec.pts[idx]'hidx_pts) := hwf _ (List.getElem_mem hidx_pts)
    have hge_idx : dec.necessaryPoints idx ≤ (dec.pts[idx]'hidx_pts).vec.length := by
      rw [← hpts_getD]; exact hge_all idx hidx16
    have hvec_pos : 1 ≤ (dec.pts[idx]'hidx_pts).vec.length := Nat.le_trans hnec1 hge_idx
    obtain ⟨hb_lt, hbs_eq⟩ := hwBinarySearch_eq_spec hwf_idx hvec_pos target
    set vec := (dec.pts[idx]'hidx_pts).vec
    set bIdx := hwBisectLoop vec target.x.value 0 vec.length
    set ptB : Pt := vec[bIdx]'hb_lt
    -- Shared miss continuation at `blk 35`: inspect `polys[idx]`, interpolate if `none`, evaluate `Poly::compute_at`
    have hblk35 : ptB.x.value ≠ target.x.value →
        (ptsToUninit a0 64 ∗
          ptsToU64 (a0 + 64#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
          ptsToUninit (a0 + 72#64) 16 ∗
          ptsToU64 (a0 + 88#64) .full sretPtr ∗
          ptsToU64 (a0 + 96#64) .full 16#64 ∗
          ptsToU64 (a0 + 104#64) .full pvPtr ∗
          ptsToU64 (a0 + 112#64) .full 16#64 ∗
          OptPolySliceOwn A.Block (a0 + 120#64) polys ∗
          ptsToU64 (a0 + 504#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗
          ptsToU64 (a0 + 512#64) .full outPtr ∗
          ptsToU64 (a0 + 520#64) .full (BitVec.ofNat 64 (2 * x)) ∗
          ptsToUninit (a0 + 528#64) 96 ∗
          ptsToUninit sretPtr 24 ∗
          PtRefSliceOwn pvPtr refs16 ∗ A.Block pvPtr 256 ∗
          ptsTo outPtr .full out ∗
          ptsToUninit (outPtr + BitVec.ofNat 64 (2 * x)) (2 * dec.ptsNeeded - 2 * x) ∗
          A.Block outPtr (2 * dec.ptsNeeded) ∗
          SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗
          A.Heap paC saC ∗ cpuInv ∗ R) ⊢
        (dmCtx A dqDec cpuInv tp ab post).wpBlk 35
          [.int .w64 (BitVec.ofNat 64 idx), .int .w64 (a0 + 624#64), .int .w64 deadP1,
           .int .w64 (BitVec.ofNat 64 (2 * x)), .int .w64 (BitVec.ofNat 64 dec.ptsNeeded),
           .int .w64 24#64, .int .w64 selfPtr, .int .w64 (BitVec.ofNat 64 x),
           .int .w64 (a0 + 120#64)] := by
      intro hmiss
      simp only [hmiss, ↓reduceIte] at hbs_eq
      obtain ⟨e, he⟩ : ∃ e, (dec.pts[idx]'hidx_pts).binarySearch target = .error e := by
        rw [hbs_eq]; split <;> exact ⟨_, rfl⟩
      have hidx_pl : idx < polys.length := by omega
      have hpl_opt : polys[idx]? = some (polys[idx]'hidx_pl) := List.getElem?_eq_getElem hidx_pl
      have hpl_getD : polys.getD idx none = polys[idx]'hidx_pl := by
        rw [List.getD_eq_getElem?_getD, hpl_opt]; rfl
      -- Helper for `blk 65` given `PolyOwn` at `a0 + 120 + idx * 24`
      have hblk65 : ∀ (polys' : List (Option Poly)) (p : Poly) (paE saE : Nat),
          polys'.length = 16 → polys'.getD idx none = some p →
          p.coefficients.length = dec.necessaryPoints idx →
          (∀ k < 16, ∀ q : Poly, polys'.getD k none = some q → q.coefficients.length = dec.necessaryPoints k) →
          (polys'.filter Option.isNone).length * interpPhysStep + evalPhysPeak + evalPhysStep * (rem + 1) ≤ paE →
          (polys'.filter Option.isNone).length * interpSlotsStep + evalSlotsStep * (rem + 1) ≤ saE →
          pa - (16 * interpPhysStep + evalPhysPeak + evalPhysStep * dec.ptsNeeded) ≤
            paE - ((polys'.filter Option.isNone).length * interpPhysStep + evalPhysPeak + evalPhysStep * (rem + 1)) →
          sa - (interpSlotsStep * 16 + evalSlotsStep * dec.ptsNeeded) ≤
            saE - ((polys'.filter Option.isNone).length * interpSlotsStep + evalSlotsStep * (rem + 1)) →
          (∃ pFin, dec.decodedMessageLoop pointsVecs (x + 1) rem polys'
            (out ++ u16ToBeBytes (polyComputeAtVal p target.x).value) = .ok (pFin, outFin)) →
          (ptsToUninit a0 64 ∗
            ptsToU64 (a0 + 64#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
            ptsToUninit (a0 + 72#64) 16 ∗
            ptsToU64 (a0 + 88#64) .full sretPtr ∗
            ptsToU64 (a0 + 96#64) .full 16#64 ∗
            ptsToU64 (a0 + 104#64) .full pvPtr ∗
            ptsToU64 (a0 + 112#64) .full 16#64 ∗
            OptPolySliceOwn A.Block (a0 + 120#64) (polys'.take idx) ∗
            PolyOwn A.Block (a0 + BitVec.ofNat 64 (120 + idx * 24)) .full p ∗
            OptPolySliceOwn A.Block (a0 + 120#64 + BitVec.ofNat 64 ((idx + 1) * 24)) (polys'.drop (idx + 1)) ∗
            ptsToU64 (a0 + 504#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗
            ptsToU64 (a0 + 512#64) .full outPtr ∗
            ptsToU64 (a0 + 520#64) .full (BitVec.ofNat 64 (2 * x)) ∗
            ptsToUninit (a0 + 528#64) 96 ∗
            ptsToUninit sretPtr 24 ∗
            PtRefSliceOwn pvPtr refs16 ∗ A.Block pvPtr 256 ∗
            ptsTo outPtr .full out ∗
            ptsToUninit (outPtr + BitVec.ofNat 64 (2 * x)) (2 * dec.ptsNeeded - 2 * x) ∗
            A.Block outPtr (2 * dec.ptsNeeded) ∗
            SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗
            A.Heap paE saE ∗ cpuInv ∗ R) ⊢
          (dmCtx A dqDec cpuInv tp ab post).wpBlk 65
            [.int .w64 (a0 + 624#64), .int .w64 (BitVec.ofNat 64 dec.ptsNeeded), .int .w64 24#64,
             .int .w64 selfPtr, .int .w64 (a0 + BitVec.ofNat 64 (120 + idx * 24)),
             .int .w64 (BitVec.ofNat 64 x), .int .w64 (a0 + 120#64)] := by
        intro polys' p paE saE hpl16' hget_p hp_len hpl_inv' hpaE hsaE hpa_lbE hsa_lbE hokE
        refine Entails.trans (by sep_perm : _ ⊢
          PolyOwn A.Block (a0 + BitVec.ofNat 64 (120 + idx * 24)) .full p ∗ _) ?_
        unfold PolyOwn SpqrFlatVecOwn
        rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro pCap
        rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro pBuf
        dsimp only
        rw [sepConj_assoc]; apply pure_sepConj_elim_left
        intro ⟨h24p, hbsp, hlep, hcap63p, h2capp, hnep, halp, hbndp⟩
        have hlen_p : (gf16ListLeBytes p.coefficients).length / 2 = p.coefficients.length := by
          rw [gf16ListLeBytes_length]; omega
        have hcap_ne0 : pCap ≠ 0 := by rw [hlen_p, hp_len] at hlep; omega
        refine entails_lhs_eq (by
          conv => lhs; simp only [hcap_ne0, ↓reduceIte, hlen_p]; rw [show a0 + BitVec.ofNat 64 (120 + idx * 24) + 16#64 =
              a0 + BitVec.ofNat 64 (120 + idx * 24) + 8#64 + 8#64 by rw [BitVec.add_assoc (a0 + BitVec.ofNat 64 (120 + idx * 24))]; rfl]) ?_
        prog_enter
        prog_steps_block
        have hlsr4 := lsr4_ofNat64 (n := x) (by omega)
        have hx16 : ((BitVec.ofNat 64 x) >>> 4).truncate 16 = target.x.value := by
          rw [hlsr4]; apply BitVec.eq_of_toNat_eq; simp [target, GF16.new]
        have heval_need := heval_need_p idx hidx16
        have heval_costp := heval_cost_p idx hidx16
        have heval_costs := heval_cost_s idx hidx16
        rw [← hp_len] at heval_need heval_costp heval_costs
        have hmul_p : evalPhysStep * (rem + 1) = evalPhysStep * rem + evalPhysStep := Nat.mul_succ _ _
        have hmul_s : evalSlotsStep * (rem + 1) = evalSlotsStep * rem + evalSlotsStep := Nat.mul_succ _ _
        have hmax_p : 2 * p.coefficients.length ≤ A.maxReq := by
          have := hmax_nec idx hidx16; omega
        let F_eval : SepProp :=
          ptsToU64 (a0 + BitVec.ofNat 64 (120 + idx * 24)) .full (BitVec.ofNat 64 pCap) ∗
          ptsToU64 (a0 + BitVec.ofNat 64 (120 + idx * 24) + 8#64) .full pBuf ∗
          ptsToU64 (a0 + BitVec.ofNat 64 (120 + idx * 24) + 8#64 + 8#64) .full (BitVec.ofNat 64 p.coefficients.length) ∗
          ptsToUninit (pBuf + BitVec.ofNat 64 (p.coefficients.length * 2)) ((pCap - p.coefficients.length) * 2) ∗
          A.Block pBuf (pCap * 2) ∗
          ptsToUninit a0 64 ∗
          ptsToU64 (a0 + 64#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
          ptsToUninit (a0 + 72#64) 16 ∗
          ptsToU64 (a0 + 88#64) .full sretPtr ∗
          ptsToU64 (a0 + 96#64) .full 16#64 ∗
          ptsToU64 (a0 + 104#64) .full pvPtr ∗
          ptsToU64 (a0 + 112#64) .full 16#64 ∗
          OptPolySliceOwn A.Block (a0 + 120#64) (polys'.take idx) ∗
          OptPolySliceOwn A.Block (a0 + 120#64 + BitVec.ofNat 64 ((idx + 1) * 24)) (polys'.drop (idx + 1)) ∗
          ptsToU64 (a0 + 504#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗
          ptsToU64 (a0 + 512#64) .full outPtr ∗
          ptsToU64 (a0 + 520#64) .full (BitVec.ofNat 64 (2 * x)) ∗
          ptsToUninit (a0 + 528#64) 96 ∗
          ptsToUninit sretPtr 24 ∗
          PtRefSliceOwn pvPtr refs16 ∗ A.Block pvPtr 256 ∗
          ptsTo outPtr .full out ∗
          ptsToUninit (outPtr + BitVec.ofNat 64 (2 * x)) (2 * dec.ptsNeeded - 2 * x) ∗
          A.Block outPtr (2 * dec.ptsNeeded) ∗
          SortedSetSliceWithPtrs A.Block selfPtr dqDec dec.pts bps ∗ R
        refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1
          (P := dmProg) (ext := dmExt A dqDec cpuInv) (cfg := { tlsBase := tp }) (onExit := onExit)
          (xs := [pBuf, BitVec.ofNat 64 p.coefficients.length, BitVec.ofNat 64 x >>> 4])
          (F := F_eval) rfl
          (dmExt_calls_eval A dqDec cpuInv pBuf p target.x paE saE) rfl rfl ?_ ?_
        · dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, F_eval]
          refine Entails.trans ?_ (sepConj_mono_left _
            (pure_sepConj_intro_left ⟨rfl, rfl, hx16, by omega, hmax8, hmax_p,
              dm_nat_eval_need_le heval_need hpaE, dm_nat_eval_s_le heval_costs hsaE⟩ Entails.rfl))
          sep_perm
        intro evalRet
        dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, F_eval]
        rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro heval_ret
        prog_steps_block
        have hne_out0 : (BitVec.ofNat 64 (2 * x) != BitVec.ofNat 64 (2 * dec.ptsNeeded)) = true := by
          rw [bne_iff_ne]
          intro heq
          have := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 2 * x < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 2 * dec.ptsNeeded < 2 ^ 64)] at this
          omega
        refine entails_ite_true hne_out0 ?_
        set val16 := (polyComputeAtVal p target.x).value
        have hhi_e : (BitVec.zeroExtend 64 ((BitVec.truncate 32 evalRet >>> 8) &&& 0xff#32)).truncate 8 =
            (BitVec.zeroExtend 32 val16 >>> 8).truncate 8 := by
          rw [← heval_ret]; unfold BitVec.truncate BitVec.zeroExtend
          apply BitVec.eq_of_getLsbD_eq; intro k hk
          simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and,
            hk, decide_true, Bool.true_and]
          interval_cases k <;> simp
        have hlo_e : (BitVec.zeroExtend 64 (BitVec.truncate 32 evalRet)).truncate 8 =
            (BitVec.zeroExtend 32 val16).truncate 8 := by
          rw [← heval_ret]; unfold BitVec.truncate BitVec.zeroExtend
          apply BitVec.eq_of_getLsbD_eq; intro k hk
          simp [hk]
        have hslot_addr : (a0 + 120#64) + BitVec.ofNat 64 (idx * 24) = a0 + BitVec.ofNat 64 (120 + idx * 24) := by
          rw [bv_add_ofNat_add]
        have ha0_b : a0.toNat + 624 ≤ 2 ^ 64 := ha0_bnd
        have ha120_bnd : (a0 + 120#64).toNat + polys'.length * 24 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 120 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega), hpl16']; omega
        have hfold_p :
            (ptsToU64 (a0 + BitVec.ofNat 64 (120 + idx * 24)) .full (BitVec.ofNat 64 pCap) ∗
              ptsToU64 (a0 + BitVec.ofNat 64 (120 + idx * 24) + 8#64) .full pBuf ∗
              ptsToU64 (a0 + BitVec.ofNat 64 (120 + idx * 24) + 8#64 + 8#64) .full (BitVec.ofNat 64 p.coefficients.length) ∗
              ptsTo pBuf .full (gf16ListLeBytes p.coefficients) ∗
              ptsToUninit (pBuf + BitVec.ofNat 64 (p.coefficients.length * 2)) ((pCap - p.coefficients.length) * 2) ∗
              A.Block pBuf (pCap * 2)) ⊢
            OptPolyOwn A.Block ((a0 + 120#64) + BitVec.ofNat 64 (idx * 24)) (polys'.getD idx none) := by
          rw [hget_p, hslot_addr]; unfold OptPolyOwn PolyOwn SpqrFlatVecOwn
          refine Entails.trans ?_ (sepExists_intro _ pCap)
          refine Entails.trans ?_ (sepExists_intro _ pBuf)
          refine pure_sepConj_intro_left ⟨h24p, hbsp, hlep, hcap63p, h2capp, hnep, halp, hbndp⟩ ?_
          simp only [hcap_ne0, ↓reduceIte, hlen_p,
            show a0 + BitVec.ofNat 64 (120 + idx * 24) + 8#64 + 8#64 =
              a0 + BitVec.ofNat 64 (120 + idx * 24) + 16#64 by rw [BitVec.add_assoc]; rfl]
          sep_perm
        have hpa_e' : (polys'.filter Option.isNone).length * interpPhysStep + evalPhysPeak + evalPhysStep * rem ≤
            paE - polyComputeAtPhysCostGen A.allocPhys A.reallocPhys A.freeRefund p.coefficients.length :=
          dm_nat_eval_p_step hpaE heval_costp
        have hsa_e' : (polys'.filter Option.isNone).length * interpSlotsStep + evalSlotsStep * rem ≤
            saE - polyComputeAtSlotsCostGen A.allocSlots A.reallocSlots p.coefficients.length :=
          dm_nat_eval_s_step hsaE heval_costs
        have hpa_lbe' : pa - (16 * interpPhysStep + evalPhysPeak + evalPhysStep * dec.ptsNeeded) ≤
            (paE - polyComputeAtPhysCostGen A.allocPhys A.reallocPhys A.freeRefund p.coefficients.length) -
              ((polys'.filter Option.isNone).length * interpPhysStep + evalPhysPeak + evalPhysStep * rem) :=
          dm_nat_eval_p_lb hpa_lbE heval_costp
        have hsa_lbe' : sa - (interpSlotsStep * 16 + evalSlotsStep * dec.ptsNeeded) ≤
            (saE - polyComputeAtSlotsCostGen A.allocSlots A.reallocSlots p.coefficients.length) -
              ((polys'.filter Option.isNone).length * interpSlotsStep + evalSlotsStep * rem) :=
          dm_nat_eval_s_lb hsa_lbE heval_costs
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hfold_p) ?_)
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _
          (Entails.of_eq (optPolySliceOwn_focus A.Block polys' (a0 + 120#64) idx (by omega) ha120_bnd).symm)) ?_)
        exact Entails.trans (by sep_perm)
          (hblk67 polys' val16 _ _ _ _ hhi_e hlo_e hpl16' hpl_inv' hpa_e' hsa_e' hpa_lbe' hsa_lbe' hokE)
      -- Step `blk 35`: check `polys[idx]`
      have ha0_b : a0.toNat + 624 ≤ 2 ^ 64 := ha0_bnd
      have ha120_bnd : (a0 + 120#64).toNat + polys.length * 24 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 120 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega), hpl16]; omega
      have hslot_addr : (a0 + 120#64) + BitVec.ofNat 64 (idx * 24) = a0 + BitVec.ofNat 64 (120 + idx * 24) := by
        rw [bv_add_ofNat_add]
      have humaddl : (a0 + 120#64) + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx)) * 24#64 =
          a0 + BitVec.ofNat 64 (120 + idx * 24) := by
        have h := umaddl_idx24 idx hidx16
        rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 (24#64 : BitVec 64)) = 24#64 by decide] at h
        rw [h]; exact hslot_addr
      refine entails_lhs_eq (by
        conv => lhs; rw [optPolySliceOwn_focus A.Block polys (a0 + 120#64) idx (by omega) ha120_bnd, hpl_getD]) ?_
      rcases hp_case : polys[idx]'hidx_pl with _ | pCached
      · -- `polys[idx] = none`: `blk 35 -> blk 36` (`v5_interp_from_36`) -> `blk 65`!
        refine Entails.trans (by sep_perm : _ ⊢
          OptPolyOwn A.Block ((a0 + 120#64) + BitVec.ofNat 64 (idx * 24)) none ∗ _) ?_
        dsimp only [OptPolyOwn]
        rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hslot_bnd
        refine entails_lhs_eq (by
          conv => lhs; rw [show ptsToU64 ((a0 + 120#64) + BitVec.ofNat 64 (idx * 24)) .full vecNoneNicheWord =
              ptsToU64 ((a0 + 120#64) + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx)) * 24#64) .full vecNoneNicheWord by
            rw [hslot_addr, humaddl]]) ?_
        dsimp only [MidBlockCtx.wpBlk]
        refine ProofLib.V4.Tactics.wpBlockTerm_enter_erased
          (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dmProg (dmExt A dqDec cpuInv) { tlsBase := tp } (fun o _ => onExit o))
          dm_blk35 ?_
        prog_steps_block
        have hne_f : (vecNoneNicheWord + 1#64 != 0#64) = false := by decide
        refine entails_ite_false hne_f ?_
        refine wpBlk_args_eq (by rw [humaddl]) ?_
        -- Focus `refs16[idx]` and `self.pts[idx]` slice for `v5_interp_from_36`
        have hrefs_len : refs16.length = 16 := by simp [refs16]
        have hrefs_get : refs16.getD idx (0#64, 0) = (bps.getD idx 0#64, dec.necessaryPoints idx) := by
          simp [refs16, List.getD_eq_getElem?_getD, hidx16]
        refine entails_lhs_eq (by
          conv => lhs; rw [show ptsToU64 ((a0 + 120#64) + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx)) * 24#64) .full vecNoneNicheWord =
              ptsToU64 (a0 + BitVec.ofNat 64 (120 + idx * 24)) .full vecNoneNicheWord by rw [humaddl],
            ptRefSliceOwn_focus refs16 pvPtr idx (by omega) (by omega),
            hrefs_get,
            sortedSetSliceWithPtrs_focus A.Block dqDec dec.pts bps selfPtr idx (by omega) (by omega) (by omega)]) ?_
        refine Entails.trans (by sep_perm : _ ⊢
          SortedSetPtWithPtr A.Block (selfPtr + BitVec.ofNat 64 (idx * 24)) dqDec (dec.pts.getD idx SortedSetPt.new) (bps.getD idx 0#64) ∗ _) ?_
        unfold SortedSetPtWithPtr
        rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro cap_s
        dsimp only
        rw [sepConj_assoc]; apply pure_sepConj_elim_left
        intro ⟨h24_s, hle_s, hcap63_s, h4cap_s, hne_s, hal_s, hbnd_s⟩
        have hcap_s_ne0 : cap_s ≠ 0 := by rw [hpts_getD] at hle_s; omega
        set nec := dec.necessaryPoints idx
        set ptsSlice := vec.take nec
        have hpts_len : ptsSlice.length = nec := List.length_take_of_le hge_idx
        have hnone_cnt := countNone_set_some polys idx (polyLagrangeInterpVal ptsSlice) hidx_pl hp_case
        have hip : A.allocPhys (2 * nec) + A.allocPhys (2 * (nec + 1)) + A.allocPhys (2 * (nec + 1)) ≤ interpPhysStep :=
          hinterp_p idx hidx16 hnec1
        have his : A.allocSlots (2 * nec) + A.allocSlots (2 * (nec + 1)) + A.allocSlots (2 * (nec + 1)) ≤ interpSlotsStep :=
          hinterp_s idx hidx16 hnec1
        have hrefold_none :
            (ptsToU64 (a0 + BitVec.ofNat 64 (120 + idx * 24)) .full vecNoneNicheWord ∗
              ptsToUninit ((a0 + 120#64) + BitVec.ofNat 64 (idx * 24) + 8#64) 16) ⊢
            OptPolyOwn A.Block (a0 + BitVec.ofNat 64 (120 + idx * 24)) none := by
          unfold OptPolyOwn; rw [← hslot_addr]
          exact pure_sepConj_intro_left hslot_bnd Entails.rfl
        have ha528_sp : ptsToUninit (a0 + 528#64) 96 = (ptsToUninit (a0 + 528#64) 72 ∗ ptsToUninit (a0 + 600#64) 24) := by
          rw [show ptsToUninit (a0 + 528#64) 96 = ptsToUninit (a0 + 528#64) (72 + 24) from rfl,
            ptsToUninit_add (by decide),
            show a0 + 528#64 + BitVec.ofNat 64 72 = a0 + 600#64 by rw [BitVec.add_assoc]; rfl]
        have hvec_le_cap : vec.length ≤ cap_s := by rw [hpts_getD] at hle_s; exact hle_s
        set pNew := polyLagrangeInterpVal ptsSlice
        set polys1 := polys.set idx (some pNew)
        have hsub1_none : (polys.filter Option.isNone).length = ((polys.filter Option.isNone).length - 1) + 1 := by
          have := hnone_cnt.1; omega
        have hmul_p_c : (polys.filter Option.isNone).length * interpPhysStep =
            (polys1.filter Option.isNone).length * interpPhysStep + interpPhysStep := by
          dsimp only [polys1, pNew]; rw [hnone_cnt.2]; conv_lhs => rw [hsub1_none]; rw [Nat.add_mul, Nat.one_mul]
        have hmul_s_c : (polys.filter Option.isNone).length * interpSlotsStep =
            (polys1.filter Option.isNone).length * interpSlotsStep + interpSlotsStep := by
          dsimp only [polys1, pNew]; rw [hnone_cnt.2]; conv_lhs => rw [hsub1_none]; rw [Nat.add_mul, Nat.one_mul]
        refine entails_lhs_eq (by
          conv => lhs; simp only [hcap_s_ne0, ↓reduceIte, hpts_getD]; rw [ha528_sp, ptsTo_pts_split_prefix (bps.getD idx 0#64) dqDec vec nec hge_idx (by omega)]) ?_
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hrefold_none) ?_)
        refine wpBlk_args_eq ?_
          (Entails.trans (by rw [hpts_len]; sep_perm)
            (v5_interp_from_36 A dqDec cpuInv tp ab post selfPtr pvPtr (bps.getD idx 0#64) ptsSlice
              idx x deadP1.toNat (2 * x) dec.ptsNeeded paC saC _ hidx16 (by omega)
              (by rw [hpts_len]; exact hmax_nec idx hidx16)
              (by rw [hpts_len]; omega) (by rw [hpts_len]; omega) ?_))
        · simp [a0, BitVec.ofNat_toNat]
        -- Recombine `self.pts[idx]`, `refs16[idx]`, `a0 + 528..624`, and invoke `hblk65`!
        have hclose_s :
            (ptsToU64 (selfPtr + BitVec.ofNat 64 (idx * 24)) dqDec (BitVec.ofNat 64 cap_s) ∗
              ptsToU64 (selfPtr + BitVec.ofNat 64 (idx * 24) + 8#64) dqDec (bps.getD idx 0#64) ∗
              ptsToU64 (selfPtr + BitVec.ofNat 64 (idx * 24) + 16#64) dqDec (BitVec.ofNat 64 vec.length) ∗
              ptsTo (bps.getD idx 0#64) dqDec (ptListLeBytes vec) ∗
              (if dqDec = .full then
                ptsToUninit (bps.getD idx 0#64 + BitVec.ofNat 64 (vec.length * 4)) ((cap_s - vec.length) * 4) ∗
                A.Block (bps.getD idx 0#64) (cap_s * 4) else emp)) ⊢
            SortedSetPtWithPtr A.Block (selfPtr + BitVec.ofNat 64 (idx * 24)) dqDec (dec.pts.getD idx SortedSetPt.new) (bps.getD idx 0#64) := by
          unfold SortedSetPtWithPtr
          refine Entails.trans ?_ (sepExists_intro _ cap_s)
          simp only [hpts_getD]
          refine pure_sepConj_intro_left ⟨h24_s, by rw [← hpts_getD]; exact hle_s, hcap63_s, h4cap_s, hne_s, hal_s, hbnd_s⟩ ?_
          simp only [hcap_s_ne0, ↓reduceIte]; sep_perm
        have hrefs_rejoin :
            (PtRefSliceOwn pvPtr (refs16.take idx) ∗
              ptsToU64 (pvPtr + BitVec.ofNat 64 (idx * 16)) .full (bps.getD idx 0#64) ∗
              ptsToU64 (pvPtr + BitVec.ofNat 64 (idx * 16) + 8#64) .full (BitVec.ofNat 64 ptsSlice.length) ∗
              PtRefSliceOwn (pvPtr + BitVec.ofNat 64 ((idx + 1) * 16)) (refs16.drop (idx + 1))) =
            PtRefSliceOwn pvPtr refs16 := by
          rw [hpts_len, ptRefSliceOwn_focus refs16 pvPtr idx (by omega) (by omega), hrefs_get]
        have hpl1_len : polys1.length = 16 := by simp [polys1, hpl16]
        have hpl1_get : polys1.getD idx none = some pNew := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hidx_pl]; rfl
        have hpNew_len : pNew.coefficients.length = nec := by
          rw [polyLagrangeInterpVal_length (by omega), hpts_len]
        have hpl1_inv : ∀ k < 16, ∀ q : Poly, polys1.getD k none = some q → q.coefficients.length = dec.necessaryPoints k := by
          intro k hk q hq
          by_cases hke : k = idx
          · subst hke; rw [hpl1_get] at hq; cases hq; exact hpNew_len
          · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega)] at hq
            exact hpl_inv k hk q (by rw [List.getD_eq_getElem?_getD]; exact hq)
        have hpv_get : pointsVecs[idx]? = some ptsSlice := by
          rw [hpv_eq]
          have hlen_epv : (expectedPointsVecs dec 0 16).length = 16 := expectedPointsVecs_length dec 16 0
          have hlt_epv : idx < (expectedPointsVecs dec 0 16).length := by omega
          rw [List.getElem?_eq_getElem hlt_epv]
          have hgd := expectedPointsVecs_getD dec 16 0 idx hidx16
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_epv] at hgd
          simp only [Option.getD_some, Nat.zero_add, hpts_getD] at hgd
          exact congrArg some hgd
        have hok1 : ∃ pFin, dec.decodedMessageLoop pointsVecs (x + 1) rem polys1
            (out ++ u16ToBeBytes (polyComputeAtVal pNew target.x).value) = .ok (pFin, outFin) := by
          obtain ⟨pFin, hok0⟩ := hok
          have hinterp_ok := lagrangeInterpolate_eq_ok (pts := ptsSlice) (by omega)
            (by rw [hpts_len]; have := hmax_nec idx hidx16; dsimp [MAX_MALLOC_REQ] at hmax ⊢; omega)
          rw [PolyDecoder.decodedMessageLoop] at hok0
          dsimp only at hok0
          have hpts_x : dec.pts[x % 16]? = some (dec.pts[idx]'hidx_pts) := hpts_get
          have hpl_x : polys[x % 16]? = some (polys[idx]'hidx_pl) := hpl_opt
          have hpv_x : pointsVecs[x % 16]? = some ptsSlice := hpv_get
          have ht_eq : ({ x := GF16.new (BitVec.ofNat 16 (x / 16)), y := GF16.ZERO } : Pt) = target := rfl
          have htx : GF16.new (BitVec.ofNat 16 (x / 16)) = target.x := rfl
          have hset_x : (polys.set (x % 16) (some (polyLagrangeInterpVal ptsSlice)))[x % 16]? =
              some (some (polyLagrangeInterpVal ptsSlice)) := List.getElem?_set_self hidx_pl
          simp only [hpts_x, ht_eq, he, hpl_x, hp_case, hpv_x, hinterp_ok, hset_x,
            Pure.pure, Except.pure, Bind.bind, Except.bind] at hok0
          rw [htx, polyComputeAt_eq_ok pNew target.x] at hok0
          exact ⟨pFin, hok0⟩
        have htake_eq : polys1.take idx = polys.take idx := List.take_set_of_le (Nat.le_refl _)
        have hdrop_eq : polys1.drop (idx + 1) = polys.drop (idx + 1) := List.drop_set_of_lt (by omega)
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _
          (Entails.of_eq (ptsTo_pts_split_prefix (bps.getD idx 0#64) dqDec vec nec hge_idx (by omega)).symm)) ?_)
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hclose_s) ?_)
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _
          (Entails.of_eq (sortedSetSliceWithPtrs_focus A.Block dqDec dec.pts bps selfPtr idx (by omega) (by omega) (by omega)).symm)) ?_)
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (Entails.of_eq hrefs_rejoin)) ?_)
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (Entails.of_eq ha528_sp.symm)) ?_)
        refine Entails.trans (by
          dsimp only [a0]
          rw [hpts_len, htake_eq, hdrop_eq]
          sep_perm)
          (hblk65 polys1 pNew
            (paC - A.allocPhys (2 * nec) - A.allocPhys (2 * (nec + 1)) - A.allocPhys (2 * (nec + 1)))
            (saC - A.allocSlots (2 * nec) - A.allocSlots (2 * (nec + 1)) - A.allocSlots (2 * (nec + 1)))
            hpl1_len hpl1_get hpNew_len hpl1_inv
            (dm_nat_interp_p_step hmul_p_c hpaC hip) (dm_nat_interp_s_step hmul_s_c hsaC his)
            (dm_nat_interp_p_lb hmul_p_c hpa_lb hip) (dm_nat_interp_s_lb hmul_s_c hsa_lb his) hok1)
      · -- `polys[idx] = some pCached`: `blk 35 -> blk 65`!
        refine Entails.trans (by sep_perm : _ ⊢
          OptPolyOwn A.Block ((a0 + 120#64) + BitVec.ofNat 64 (idx * 24)) (some pCached) ∗ _) ?_
        dsimp only [OptPolyOwn]
        unfold PolyOwn SpqrFlatVecOwn
        rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro pCap
        rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro pBuf
        dsimp only
        rw [sepConj_assoc]; apply pure_sepConj_elim_left
        intro ⟨h24p, hbsp, hlep, hcap63p, h2capp, hnep, halp, hbndp⟩
        refine entails_lhs_eq (by
          conv => lhs; rw [show ptsToU64 ((a0 + 120#64) + BitVec.ofNat 64 (idx * 24)) .full (BitVec.ofNat 64 pCap) =
              ptsToU64 ((a0 + 120#64) + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx)) * 24#64) .full (BitVec.ofNat 64 pCap) by
            rw [hslot_addr, humaddl]]) ?_
        dsimp only [MidBlockCtx.wpBlk]
        refine ProofLib.V4.Tactics.wpBlockTerm_enter_erased
          (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dmProg (dmExt A dqDec cpuInv) { tlsBase := tp } (fun o _ => onExit o))
          dm_blk35 ?_
        prog_steps_block
        have hne_neg1 : (BitVec.ofNat 64 pCap + 1#64 != 0#64) = true := by
          rw [bne_iff_ne]
          intro he
          have := congrArg BitVec.toNat he
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : pCap < 2 ^ 64)] at this
          omega
        refine entails_ite_true hne_neg1 ?_
        refine wpBlk_args_eq (by rw [humaddl]) ?_
        have hcached_len : pCached.coefficients.length = dec.necessaryPoints idx :=
          hpl_inv idx hidx16 pCached (by rw [hpl_getD, hp_case])
        have hok_c : ∃ pFin, dec.decodedMessageLoop pointsVecs (x + 1) rem polys
            (out ++ u16ToBeBytes (polyComputeAtVal pCached target.x).value) = .ok (pFin, outFin) := by
          obtain ⟨pFin, hok1⟩ := hok
          rw [PolyDecoder.decodedMessageLoop] at hok1
          dsimp only at hok1
          have hpts_x : dec.pts[x % 16]? = some (dec.pts[idx]'hidx_pts) := hpts_get
          have hpl_x : polys[x % 16]? = some (polys[idx]'hidx_pl) := hpl_opt
          have ht_eq : ({ x := GF16.new (BitVec.ofNat 16 (x / 16)), y := GF16.ZERO } : Pt) = target := rfl
          have htx : GF16.new (BitVec.ofNat 16 (x / 16)) = target.x := rfl
          simp only [hpts_x, ht_eq, he, hpl_x, hp_case,
            Pure.pure, Except.pure, Bind.bind, Except.bind] at hok1
          rw [htx, polyComputeAt_eq_ok pCached target.x] at hok1
          exact ⟨pFin, hok1⟩
        have hfold_c :
            (ptsToU64 ((a0 + 120#64) + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx)) * 24#64) .full (BitVec.ofNat 64 pCap) ∗
              ptsToU64 ((a0 + 120#64) + BitVec.ofNat 64 (idx * 24) + 8#64) .full pBuf ∗
              ptsToU64 ((a0 + 120#64) + BitVec.ofNat 64 (idx * 24) + 16#64) .full (BitVec.ofNat 64 ((gf16ListLeBytes pCached.coefficients).length / 2)) ∗
              (if pCap = 0 then emp else ptsTo pBuf .full (gf16ListLeBytes pCached.coefficients) ∗
                (ptsToUninit (pBuf + BitVec.ofNat 64 ((gf16ListLeBytes pCached.coefficients).length / 2 * 2))
                  ((pCap - (gf16ListLeBytes pCached.coefficients).length / 2) * 2) ∗ A.Block pBuf (pCap * 2)))) ⊢
            PolyOwn A.Block (a0 + BitVec.ofNat 64 (120 + idx * 24)) .full pCached := by
          rw [humaddl]; unfold PolyOwn SpqrFlatVecOwn
          refine Entails.trans ?_ (sepExists_intro _ pCap)
          refine Entails.trans ?_ (sepExists_intro _ pBuf)
          rw [← hslot_addr]
          exact pure_sepConj_intro_left ⟨h24p, hbsp, hlep, hcap63p, h2capp, hnep, halp, hbndp⟩ (by simp; sep_perm)
        refine entails_lhs_eq (by conv => lhs; simp only [↓reduceIte]) ?_
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hfold_c) ?_)
        exact Entails.trans (by sep_perm)
          (hblk65 polys pCached paC saC hpl16 (by rw [hpl_getD, hp_case]) hcached_len hpl_inv
            hpaC hsaC hpa_lb hsa_lb hok_c)
    -- Step `blk 27 -> blk 28 -> blk 29..32 -> blk 33/35`
    refine entails_lhs_eq (by
      conv => lhs; rw [sortedSetSliceWithPtrs_focus A.Block dqDec dec.pts bps selfPtr idx (by omega) (by omega) (by omega)]) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      SortedSetPtWithPtr A.Block (selfPtr + BitVec.ofNat 64 (idx * 24)) dqDec (dec.pts.getD idx SortedSetPt.new) (bps.getD idx 0#64) ∗ _) ?_
    unfold SortedSetPtWithPtr
    rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro cap_s
    dsimp only
    rw [sepConj_assoc]; apply pure_sepConj_elim_left
    intro ⟨h24_s, hle_s, hcap63_s, h4cap_s, hne_s, hal_s, hbnd_s⟩
    have hvec_le_cap : vec.length ≤ cap_s := by rw [hpts_getD] at hle_s; exact hle_s
    have hcap_s_ne0 : cap_s ≠ 0 := by omega
    have hand15_x : (BitVec.ofNat 64 x) &&& 15#64 = BitVec.ofNat 64 idx := and15_ofNat64 (by omega)
    have humaddl_self : selfPtr + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx)) * 24#64 =
        selfPtr + BitVec.ofNat 64 (idx * 24) := by
      have h := umaddl_idx24 idx hidx16
      rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 (24#64 : BitVec 64)) = 24#64 by decide] at h
      rw [h]
    have haddr_len : selfPtr + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 x &&& 0xf#64)) * 24#64 + 0x10#64 =
        selfPtr + BitVec.ofNat 64 (idx * 24) + 16#64 := by rw [hand15_x, humaddl_self]
    refine entails_lhs_eq (by
      conv => lhs; simp only [hcap_s_ne0, ↓reduceIte, hpts_getD]; rw [show ptsToU64 (selfPtr + BitVec.ofNat 64 (idx * 24) + 16#64) dqDec (BitVec.ofNat 64 vec.length) =
          ptsToU64 (selfPtr + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 x &&& 0xf#64)) * 24#64 + 0x10#64) dqDec (BitVec.ofNat 64 vec.length) by
        rw [haddr_len]]) ?_
    dsimp only [MidBlockCtx.wpBlk]
    refine ProofLib.V4.Tactics.wpBlockTerm_enter_erased
      (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dmProg (dmExt A dqDec cpuInv) { tlsBase := tp } (fun o _ => onExit o))
      dm_blk27 ?_
    prog_steps_block
    have hclose_s :
        (ptsToU64 (selfPtr + BitVec.ofNat 64 (idx * 24)) dqDec (BitVec.ofNat 64 cap_s) ∗
          ptsToU64 (selfPtr + BitVec.ofNat 64 (idx * 24) + 8#64) dqDec (bps.getD idx 0#64) ∗
          ptsToU64 (selfPtr + BitVec.ofNat 64 (idx * 24) + 16#64) dqDec (BitVec.ofNat 64 vec.length) ∗
          ptsTo (bps.getD idx 0#64) dqDec (ptListLeBytes vec) ∗
          (if dqDec = .full then
            ptsToUninit (bps.getD idx 0#64 + BitVec.ofNat 64 (vec.length * 4)) ((cap_s - vec.length) * 4) ∗
            A.Block (bps.getD idx 0#64) (cap_s * 4) else emp)) ⊢
        SortedSetPtWithPtr A.Block (selfPtr + BitVec.ofNat 64 (idx * 24)) dqDec (dec.pts.getD idx SortedSetPt.new) (bps.getD idx 0#64) := by
      unfold SortedSetPtWithPtr
      refine Entails.trans ?_ (sepExists_intro _ cap_s)
      simp only [hpts_getD]
      refine pure_sepConj_intro_left ⟨h24_s, by rw [← hpts_getD]; exact hle_s, hcap63_s, h4cap_s, hne_s, hal_s, hbnd_s⟩ ?_
      simp only [hcap_s_ne0, ↓reduceIte]; sep_perm
    have hvec_ne0 : (BitVec.ofNat 64 vec.length == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro h0
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : vec.length < 2 ^ 64)] at this
      omega
    refine entails_ite_false hvec_ne0 ?_
    refine wpBlk_args_eq (by rw [hand15_x, humaddl_self]) ?_
    refine entails_lhs_eq (by
      conv => lhs; rw [show ptsToU64 (selfPtr + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 x &&& 0xf#64)) * 24#64 + 0x10#64) dqDec (BitVec.ofNat 64 vec.length) =
          ptsToU64 (selfPtr + BitVec.ofNat 64 (idx * 24) + 16#64) dqDec (BitVec.ofNat 64 vec.length) by
        rw [haddr_len]]) ?_
    -- `blk 28`: load `bufPtr`, check `vec.length == 1` -> `blk 32` or `blk 29`
    prog_enter
    prog_steps_block
    set targetW : BitVec 64 := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 x) >>> 4)
    have htargetW_trunc : targetW.truncate 16 = target.x.value := by
      dsimp [targetW, target, GF16.new]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
      simp only [hk, decide_true, Bool.true_and, show k < 64 by omega,
        show 4 + k < 32 by omega, show 4 + k < 64 by omega]
      rw [show (16 : Nat) = 2 ^ 4 by rfl, Nat.testBit_div_two_pow, Nat.add_comm]
    set bufPtr := bps.getD idx 0#64
    -- Shared `blk 32` handler after binary search lands at `bIdx`
    have hblk32 :
        (ptsTo bufPtr dqDec (ptListLeBytes vec) ∗
          ptsToU64 (selfPtr + BitVec.ofNat 64 (idx * 24)) dqDec (BitVec.ofNat 64 cap_s) ∗
          ptsToU64 (selfPtr + BitVec.ofNat 64 (idx * 24) + 8#64) dqDec bufPtr ∗
          ptsToU64 (selfPtr + BitVec.ofNat 64 (idx * 24) + 16#64) dqDec (BitVec.ofNat 64 vec.length) ∗
          (if dqDec = .full then
            ptsToUninit (bufPtr + BitVec.ofNat 64 (vec.length * 4)) ((cap_s - vec.length) * 4) ∗
            A.Block bufPtr (cap_s * 4) else emp) ∗
          SortedSetSliceWithPtrs A.Block selfPtr dqDec (dec.pts.take idx) (bps.take idx) ∗
          SortedSetSliceWithPtrs A.Block (selfPtr + BitVec.ofNat 64 ((idx + 1) * 24)) dqDec (dec.pts.drop (idx + 1)) (bps.drop (idx + 1)) ∗
          ptsToUninit a0 64 ∗ ptsToU64 (a0 + 64#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
          ptsToUninit (a0 + 72#64) 16 ∗ ptsToU64 (a0 + 88#64) .full sretPtr ∗
          ptsToU64 (a0 + 96#64) .full 16#64 ∗ ptsToU64 (a0 + 104#64) .full pvPtr ∗
          ptsToU64 (a0 + 112#64) .full 16#64 ∗ OptPolySliceOwn A.Block (a0 + 120#64) polys ∗
          ptsToU64 (a0 + 504#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗
          ptsToU64 (a0 + 512#64) .full outPtr ∗ ptsToU64 (a0 + 520#64) .full (BitVec.ofNat 64 (2 * x)) ∗
          ptsToUninit (a0 + 528#64) 96 ∗ ptsToUninit sretPtr 24 ∗
          PtRefSliceOwn pvPtr refs16 ∗ A.Block pvPtr 256 ∗
          ptsTo outPtr .full out ∗
          ptsToUninit (outPtr + BitVec.ofNat 64 (2 * x)) (2 * dec.ptsNeeded - 2 * x) ∗
          A.Block outPtr (2 * dec.ptsNeeded) ∗ A.Heap paC saC ∗ cpuInv ∗ R) ⊢
        (dmCtx A dqDec cpuInv tp ab post).wpBlk 32
          [.int .w64 (bufPtr + BitVec.ofNat 64 (4 * bIdx)),
           .int .w64 (BitVec.ofNat 64 idx), .int .w64 (a0 + 624#64), .int .w64 deadP1,
           .int .w64 (BitVec.ofNat 64 (2 * x)), .int .w64 (BitVec.ofNat 64 dec.ptsNeeded),
           .int .w64 24#64, .int .w64 selfPtr, .int .w64 (BitVec.ofNat 64 x),
           .int .w64 (a0 + 120#64), .int .w64 targetW] := by
      refine entails_lhs_eq (by
        conv => lhs; rw [ptsTo_pt_at bufPtr dqDec vec bIdx hb_lt (by omega)]) ?_
      prog_enter
      prog_steps_block
      by_cases hmiss : ptB.x.value ≠ target.x.value
      · have hne_t : (BitVec.zeroExtend 32 ptB.x.value != BitVec.zeroExtend 32 (BitVec.truncate 16 targetW)) = true := by
          rw [htargetW_trunc, bne_iff_ne]
          intro he
          exact hmiss (by have := congrArg (BitVec.truncate 16) he; simpa using this)
        refine entails_ite_true hne_t ?_
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _
          (Entails.of_eq (ptsTo_pt_at bufPtr dqDec vec bIdx hb_lt (by omega)).symm)) ?_)
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hclose_s) ?_)
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _
          (Entails.of_eq (sortedSetSliceWithPtrs_focus A.Block dqDec dec.pts bps selfPtr idx (by omega) (by omega) (by omega)).symm)) ?_)
        exact Entails.trans (by sep_perm) (hblk35 hmiss)
      · have hhit : ptB.x.value = target.x.value := Classical.not_not.mp hmiss
        have hne_f : (BitVec.zeroExtend 32 ptB.x.value != BitVec.zeroExtend 32 (BitVec.truncate 16 targetW)) = false := by
          rw [htargetW_trunc, hhit]; simp
        refine entails_ite_false hne_f ?_
        -- Hit: `blk 33 -> blk 34 -> blk 67`
        prog_enter
        prog_steps_block
        have heq_f : (BitVec.ofNat 64 (2 * x) == BitVec.ofNat 64 (2 * dec.ptsNeeded)) = false := by
          rw [beq_eq_false_iff_ne]
          intro heq
          have := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 2 * x < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 2 * dec.ptsNeeded < 2 ^ 64)] at this
          omega
        refine entails_ite_false heq_f ?_
        prog_enter
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _
          (Entails.of_eq (ptsTo_pt_at bufPtr dqDec vec bIdx hb_lt (by omega)).symm)) ?_)
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hclose_s) ?_)
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _
          (Entails.of_eq (sortedSetSliceWithPtrs_focus A.Block dqDec dec.pts bps selfPtr idx (by omega) (by omega) (by omega)).symm)) ?_)
        have hok_hit : ∃ pFin, dec.decodedMessageLoop pointsVecs (x + 1) rem polys
            (out ++ u16ToBeBytes ptB.y.value) = .ok (pFin, outFin) := by
          obtain ⟨pFin, hok1⟩ := hok
          have hbs_ok : (dec.pts[idx]'hidx_pts).binarySearch target = .ok bIdx := by
            rw [hbs_eq, ite_eq_left hhit]
          have hvec_b : (dec.pts[idx]'hidx_pts).vec[bIdx]? = some ptB := List.getElem?_eq_getElem hb_lt
          rw [PolyDecoder.decodedMessageLoop] at hok1
          dsimp only at hok1
          have hpts_x : dec.pts[x % 16]? = some (dec.pts[idx]'hidx_pts) := hpts_get
          have ht_eq : ({ x := GF16.new (BitVec.ofNat 16 (x / 16)), y := GF16.ZERO } : Pt) = target := rfl
          simp only [hpts_x, ht_eq, hbs_ok, hvec_b] at hok1
          exact ⟨pFin, hok1⟩
        have hhi_h := trunc8_zext64_zext32_shr8 ptB.y.value
        have hlo_h := trunc8_zext64_u16 ptB.y.value
        have hmul_p : evalPhysStep * (rem + 1) = evalPhysStep * rem + evalPhysStep := Nat.mul_succ _ _
        have hmul_s : evalSlotsStep * (rem + 1) = evalSlotsStep * rem + evalSlotsStep := Nat.mul_succ _ _
        exact Entails.trans (by sep_perm)
          (hblk67 polys ptB.y.value _ _ paC saC hhi_h hlo_h hpl16 hpl_inv
            (by omega) (by omega) (by omega) (by omega) hok_hit)
    by_cases hlen1 : vec.length = 1
    · have heq1_t : (BitVec.ofNat 64 vec.length == 1#64) = true := by rw [hlen1]; simp
      refine entails_ite_true heq1_t ?_
      have hb0 : bIdx = 0 := by dsimp [bIdx]; rw [hlen1]; unfold hwBisectLoop; simp
      rw [hb0, Nat.mul_zero, BitVec.add_zero] at hblk32
      exact Entails.trans (by sep_perm) hblk32
    · have hlen2 : 2 ≤ vec.length := by omega
      have heq1_f : (BitVec.ofNat 64 vec.length == 1#64) = false := by
        rw [beq_eq_false_iff_ne]
        intro h1
        have := congrArg BitVec.toNat h1
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : vec.length < 2 ^ 64)] at this
        omega
      refine entails_ite_false heq1_f ?_
      exact Entails.trans (by sep_perm)
        (v5_bsearch_from_29 A dqDec cpuInv tp ab post bufPtr vec targetW target.x.value
          (BitVec.ofNat 64 idx) (a0 + 624#64) deadP1 (BitVec.ofNat 64 (2 * x))
          (BitVec.ofNat 64 dec.ptsNeeded) 24#64 selfPtr (BitVec.ofNat 64 x) (a0 + 120#64) _
          htargetW_trunc hlen2 (by omega) (Entails.trans (by sep_perm) hblk32))

private theorem dm_blk16 : dmL2Dead.blocks[16]? = some {
    params := [.int .w64, .int .w64],
    ops := [
      .undef (.int .w64),
      .pure (.allocaAddr 0 64) [],
      .load .w64 0,
      .pure (.const .w64 0xffffffffffffffff#64) [],
      .pure (.allocaAddr 0 120) [],
      .store .w64 0 1,
      .pure (.allocaAddr 0 144) [],
      .store .w64 0 2,
      .pure (.allocaAddr 0 168) [],
      .store .w64 0 3,
      .pure (.allocaAddr 0 192) [],
      .store .w64 0 4,
      .pure (.allocaAddr 0 216) [],
      .store .w64 0 5,
      .pure (.allocaAddr 0 240) [],
      .store .w64 0 6,
      .pure (.allocaAddr 0 264) [],
      .store .w64 0 7,
      .pure (.allocaAddr 0 288) [],
      .store .w64 0 8,
      .pure (.allocaAddr 0 312) [],
      .store .w64 0 9,
      .pure (.allocaAddr 0 336) [],
      .store .w64 0 10,
      .pure (.allocaAddr 0 360) [],
      .store .w64 0 11,
      .pure (.allocaAddr 0 384) [],
      .store .w64 0 12,
      .pure (.allocaAddr 0 408) [],
      .store .w64 0 13,
      .pure (.allocaAddr 0 432) [],
      .store .w64 0 14,
      .pure (.allocaAddr 0 456) [],
      .store .w64 0 15,
      .pure (.allocaAddr 0 480) [],
      .store .w64 0 16,
      .pure (.const .w64 0x8000000000000000#64) [],
      .pure (.bin .and .w64) [18, 0],
      .pure (.const .w64 0x0000000000000000#64) [],
      .pure (.cmp .ne .w64) [1, 0]
    ],
    term := .condBr 0 112 [23] 17 [25, 21, 24] } :=
  dm_blk_eq% 16

private theorem bv_and_signbit_eq_zero (n : Nat) (hlt : n < 2 ^ 63) :
    (BitVec.ofNat 64 n &&& 0x8000000000000000#64) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat]
  by_cases h63 : i = 63
  · subst h63
    have htb : n.testBit 63 = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]; rfl
    simp [htb]
  · have hmask : (9223372036854775808 : Nat).testBit i = false := by
      rw [show (9223372036854775808 : Nat) = 2 ^ 63 by decide, Nat.testBit_two_pow]
      simp [Ne.symm h63]
    simp [hmask]

private theorem entails_exists_sep {α : Type _} {P : α → SepProp} {F R : SepProp}
    (h : ∀ x, (P x ∗ F) ⊢ R) : ((∃ₛ x, P x) ∗ F) ⊢ R := by
  rw [AtomSep.sepExists_sepConj_left]; exact sepExists_elim h

private theorem midAllocaRes_dm_eq (ab : AllocaId → BitVec 64) :
    ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic dmL2Dead.allocas ab =
      (⌜(ab 0).toNat + 624 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 624 ∗ emp) := by
  rw [dmL2Dead_allocas]; rfl

private def v4Block0StartsWithLoad (blk : V4Block) : Bool :=
  match blk.ops with
  | .pure (.allocaAddr 0 624) [] :: .pure (.const .w64 0x188#64) [] ::
    .pure (.bin .add .w64) [2, 0] :: .load .w8 0 :: _ => true
  | _ => false

private theorem dmWpBlk0_materialize_of_blk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : AllocIface onExit pl ctx) (dqDec : Dfrac) (cpuInv : SepProp)
    (tp : BitVec 64) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (sretPtr selfPtr addr : BitVec 64) (len : Nat) (R : SepProp) {blk : V4Block}
    (hB : dmL2Dead.blocks[0]? = some blk)
    (hOk : v4Block0StartsWithLoad blk = true)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ R) ⊢ (dmCtx A dqDec cpuInv tp ab post).wpBlk 0 [.int .w64 sretPtr, .int .w64 selfPtr]) :
    (ptsToUninit addr len ∗ R) ⊢ (dmCtx A dqDec cpuInv tp ab post).wpBlk 0 [.int .w64 sretPtr, .int .w64 selfPtr] := by
  unfold v4Block0StartsWithLoad at hOk
  split at hOk
  · rename_i rest hO
    dsimp only [MidBlockCtx.wpBlk] at h ⊢
    refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold
      (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dmProg (dmExt A dqDec cpuInv) { tlsBase := tp } (fun o _ => onExit o)) ..)
    have hstep : ∀ (A' : ProofLib.V4.V4Arch SepProp) (envCtx' : A'.EnvCtx) (cfg' : A'.CallCfg)
        (onExit' : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A'.DivW) → Prop)
        (k' : List Val → SepProp),
        (∀ bs : List (BitVec 8), bs.length = len →
          A'.logic.Entails (A'.logic.sepConj (A'.logic.ptsTo addr .full bs) R)
            (A'.logic.sepConj (A'.emitLeak .erased (.blockEntry 0))
              (ProofLib.V4.wpOps A' .erased envCtx' cfg' ab onExit'
                (.pure (.allocaAddr 0 624) [] :: .pure (.const .w64 0x188#64) [] ::
                  .pure (.bin .add .w64) [2, 0] :: .load .w8 0 :: rest)
                ([.int .w64 sretPtr, .int .w64 selfPtr] : List Val).reverse k'))) →
        A'.logic.Entails (A'.logic.sepConj (A'.logic.ptsToUninit addr len) R)
          (A'.logic.sepConj (A'.emitLeak .erased (.blockEntry 0))
            (ProofLib.V4.wpOps A' .erased envCtx' cfg' ab onExit'
              (.pure (.allocaAddr 0 624) [] :: .pure (.const .w64 0x188#64) [] ::
                .pure (.bin .add .w64) [2, 0] :: .load .w8 0 :: rest)
              ([.int .w64 sretPtr, .int .w64 selfPtr] : List Val).reverse k')) := by
      intro A' envCtx' cfg' onExit' k' hbody
      dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpOp, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp,
        ProofLib.V4.envGetList, ProofLib.V4.envGet, ProofLib.V4.argAt, ProofLib.V4.Val.asInt,
        ProofLib.V4.BinOp.isDiv,
        List.reverse, List.reverseAux, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Bool.false_eq_true, ↓reduceIte] at hbody ⊢
      simp only [A'.emitLeak_erased, A'.logic.emp_sepConj] at hbody ⊢
      exact ProofLib.V4.uninitBupd_materialize A'.logic addr len R _ hbody
    dsimp only [ProofLib.V4.wpBlockStep]
    rw [hB]; dsimp only; rw [hO]
    refine hstep (ProofLib.Core.V5.progArch arm64V4Arch .erased dmProg (dmExt A dqDec cpuInv)
      { tlsBase := tp } (fun o _ => onExit o)) _ _ _ _ fun bs hbs => ?_
    have h' := Entails.trans (h bs hbs) (ProofLib.V4.wpBlockTerm_elim
      (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dmProg (dmExt A dqDec cpuInv) { tlsBase := tp } (fun o _ => onExit o)) ..)
    dsimp only [ProofLib.V4.wpBlockStep] at h'
    rw [hB] at h'; dsimp only at h'; rw [hO] at h'
    exact h'
  · simp at hOk

private theorem dmWpBlk0_materialize {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : AllocIface onExit pl ctx) (dqDec : Dfrac) (cpuInv : SepProp)
    (tp : BitVec 64) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (sretPtr selfPtr addr : BitVec 64) (len : Nat) (R : SepProp)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ R) ⊢ (dmCtx A dqDec cpuInv tp ab post).wpBlk 0 [.int .w64 sretPtr, .int .w64 selfPtr]) :
    (ptsToUninit addr len ∗ R) ⊢ (dmCtx A dqDec cpuInv tp ab post).wpBlk 0 [.int .w64 sretPtr, .int .w64 selfPtr] :=
  dmWpBlk0_materialize_of_blk A dqDec cpuInv tp ab post sretPtr selfPtr addr len R (dm_blk_eq% 0) rfl h

set_option maxHeartbeats 1200000 in
/-- Top-level VDec core theorem for `<PolyDecoder as Decoder>::decoded_message`. -/
public theorem poly_decoder_decoded_msg_vdec_core {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (D : SpqrDecodedMsgDeps onExit pl ctx) (selfPtr sretPtr : BitVec 64) (dqDec : Dfrac)
    (dec : PolyDecoder) (optMsg : Option (List (BitVec 8)))
    (physAvail slotsAvail totalPhys totalSlots
      interpPhysStep interpSlotsStep evalPhysPeak evalPhysStep evalSlotsStep
      mcs prepSN compSN evalSN : Nat)
    (cpuInv : SepProp)
    (hpl : SpqrPolyDecodedMsgPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyDecoderDecodedMsgAtom pl)
    (hprep : ∀ outPtr ptsPtr pts pa sa,
      AbiCallOk onExit (pl.atomAddr polyLagrangePrepAtom.id) ctx
        (prepRawAbiSpec D.A outPtr ptsPtr dqDec pts pa sa prepSN cpuInv))
    (hcomp : ∀ workPtr ptsPtr pts k, k < pts.length →
      AbiCallOk onExit (pl.atomAddr polyLagrangeCompAtom.id) ctx
        (compStepAbiSpec workPtr ptsPtr dqDec pts k compSN cpuInv))
    (heval : ∀ coeffsPtr p x pa sa,
      AbiCallOk onExit (pl.atomAddr polyComputeAtAtom.id) ctx
        (evalStepAbiSpec D.A coeffsPtr p x pa sa evalSN cpuInv))
    (hmcs_alloc : D.A.allocStackNeed ≤ mcs) (hmcs_free : D.A.freeStackNeed ≤ mcs)
    (hmcs_prep : prepSN ≤ mcs) (hmcs_comp : compSN ≤ mcs) (hmcs_eval : evalSN ≤ mcs)
    (hmax256 : 256 ≤ D.A.maxReq)
    (hmax_nec : ∀ k < 16, 2 * (dec.necessaryPoints k + 1) ≤ D.A.maxReq)
    (hinterp_p : ∀ k < 16, 1 ≤ dec.necessaryPoints k →
      D.A.allocPhys (2 * dec.necessaryPoints k) + D.A.allocPhys (2 * (dec.necessaryPoints k + 1)) +
        D.A.allocPhys (2 * (dec.necessaryPoints k + 1)) ≤ interpPhysStep)
    (hinterp_s : ∀ k < 16, 1 ≤ dec.necessaryPoints k →
      D.A.allocSlots (2 * dec.necessaryPoints k) + D.A.allocSlots (2 * (dec.necessaryPoints k + 1)) +
        D.A.allocSlots (2 * (dec.necessaryPoints k + 1)) ≤ interpSlotsStep)
    (heval_need_p : ∀ k < 16,
      polyComputeAtPhysNeedGen D.A.allocPhys D.A.reallocPhys (dec.necessaryPoints k) ≤ evalPhysPeak + evalPhysStep)
    (heval_cost_p : ∀ k < 16,
      polyComputeAtPhysCostGen D.A.allocPhys D.A.reallocPhys D.A.freeRefund (dec.necessaryPoints k) ≤ evalPhysStep)
    (heval_cost_s : ∀ k < 16,
      polyComputeAtSlotsCostGen D.A.allocSlots D.A.reallocSlots (dec.necessaryPoints k) ≤ evalSlotsStep)
    (hphys_pv : D.A.allocPhys 256 ≤ totalPhys) (hslots_pv : D.A.allocSlots 256 ≤ totalSlots)
    (hphys_out : D.A.allocPhys 256 + D.A.allocPhys (2 * dec.ptsNeeded) ≤ totalPhys)
    (hslots_out : D.A.allocSlots 256 + D.A.allocSlots (2 * dec.ptsNeeded) ≤ totalSlots)
    (hphys_full : 1 ≤ dec.ptsNeeded →
      D.A.allocPhys 256 + D.A.allocPhys (2 * dec.ptsNeeded) +
        16 * interpPhysStep + evalPhysPeak + evalPhysStep * dec.ptsNeeded ≤ totalPhys)
    (hslots_full : 1 ≤ dec.ptsNeeded →
      D.A.allocSlots 256 + D.A.allocSlots (2 * dec.ptsNeeded) +
        interpSlotsStep * 16 + evalSlotsStep * dec.ptsNeeded ≤ totalSlots) :
    AbiCallOk onExit (pl.atomAddr polyDecoderDecodedMsgAtom.id) ctx
      (dmCoreSpec D.A selfPtr sretPtr dqDec dec optMsg physAvail slotsAvail totalPhys totalSlots mcs cpuInv) := by
  have hLinked := dmLinked D dqDec prepSN compSN evalSN mcs cpuInv hpl hcode hprep hcomp heval
    hmcs_alloc hmcs_free hmcs_prep hmcs_comp hmcs_eval
  let preFn : BitVec 64 → List (BitVec 64) → SepProp := fun sretW xs =>
    ⌜xs.getD 0 0#64 = selfPtr ∧ sretW = sretPtr ∧
      dec.decodedMessage = .ok optMsg ∧ PolyDecoderWf dec ∧
      2 * dec.ptsNeeded ≤ D.A.maxReq ∧
      selfPtr.toNat % 8 = 0 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      totalPhys ≤ physAvail ∧ totalSlots ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ PolyDecoderOwn D.A.Block selfPtr dqDec dec ∗
    D.A.Heap physAvail slotsAvail ∗ cpuInv
  let postFn : BitVec 64 → List (BitVec 64) → SepProp := fun _ _ =>
    SpqrOptByteVecOwn D.A.Block sretPtr .full optMsg ∗
    PolyDecoderOwn D.A.Block selfPtr dqDec dec ∗
    D.A.Heap (physAvail - totalPhys) (slotsAvail - totalSlots) ∗ cpuInv
  have hCore := ProofLib.Arm64.V5.abiCallOk_of_wpProgCall_sret_first
    (P := dmProg) (ext := dmExt D.A dqDec cpuInv) (tp := 0#64)
    (sym := dmEntrySym) (ccId := 0) (cc := spqrPolyDecodedMsg_cc) (nArgs := 1)
    (abiSpec := dmCoreSpec D.A selfPtr sretPtr dqDec dec optMsg physAvail slotsAvail totalPhys totalSlots mcs cpuInv)
    hLinked rfl (Nat.le_refl _) preFn postFn
    (fun rb => by dsimp only [dmCoreSpec, preFn, aapcs64GprVals, List.getD, List.getElem?_cons_zero, Option.getD_some]; exact Entails.rfl)
    (fun _ _ => by dsimp only [dmCoreSpec, postFn]; exact Entails.rfl)
    (fun sretW xs hxs => by
      cases xs with
      | nil => simp at hxs
      | cons selfW rest =>
        cases rest with
        | cons _ _ => simp at hxs
        | nil =>
          refine Entails.trans (AtomSep.sepConj_elim_right ctx _) ?_
          dsimp only [preFn, List.getD, List.getElem?_cons_zero, Option.getD_some]
          apply pure_sepConj_elim_left
          intro ⟨hself_eq, hsret_eq, hmsg, hwf, hreq, hself_al, hsret_al, hsret_bnd, hphys, hslots⟩
          subst selfW sretW
          refine ProofLib.Core.V5.wpProgCall_enter
            (A := arm64V4Arch) (P := dmProg)
            (mf := { fn := dmL2Dead, cc := 0, abPred := FrameChunksAbLayout 720 spqrPolyDecodedMsg_hints.chunks })
            (show dmProg.fns dmEntrySym = some _ from ProofLib.Core.V5.MidProg.lookup_add_eq MidProg.empty dmEntrySym _)
            rfl fun ab _ => ?_
          refine entails_lhs_eq (by
            change _ ∗ ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic dmL2Dead.allocas ab = _
            rw [midAllocaRes_dm_eq]) ?_
          refine Entails.trans (by sep_perm : _ ⊢
            (⌜(ab 0).toNat + 624 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 624) ∗
            (ptsToUninit sretPtr 24 ∗ PolyDecoderOwn D.A.Block selfPtr dqDec dec ∗
              D.A.Heap physAvail slotsAvail ∗ cpuInv))
            (entails_pure_nested fun ha0_bnd => ?_)
          let a0 := ab 0
          -- Unpack `PolyDecoderOwn`
          refine Entails.trans (by sep_perm : _ ⊢
            PolyDecoderOwn D.A.Block selfPtr dqDec dec ∗
            (ptsToUninit (ab 0) 624 ∗ ptsToUninit sretPtr 24 ∗ D.A.Heap physAvail slotsAvail ∗ cpuInv)) ?_
          dsimp only [PolyDecoderOwn]
          refine entails_exists_sep fun pad => entails_pure_nested fun ⟨hself_bnd, h16, hpts64, hpad7⟩ => ?_
          have hrepack_dec :
              (SortedSetSliceOwn D.A.Block selfPtr dqDec dec.pts ∗
                ptsToU64 (selfPtr + 0x180#64) dqDec (BitVec.ofNat 64 dec.ptsNeeded) ∗
                ptsToU8 (selfPtr + 0x188#64) dqDec (if dec.isComplete then 1#8 else 0#8) ∗
                ptsTo (selfPtr + 0x189#64) dqDec pad) ⊢ PolyDecoderOwn D.A.Block selfPtr dqDec dec := by
            unfold PolyDecoderOwn
            refine Entails.trans ?_ (sepExists_intro _ pad)
            exact pure_sepConj_intro_left ⟨hself_bnd, h16, hpts64, hpad7⟩ Entails.rfl
          -- Lift from `dmCtx` into `wpProgCall_enter`'s `|==> (midAllocaRes ∗ post)` at `blk 0` via `wpBlockTerm_mono`
          dsimp only [ProofLib.V4.wpFnTerm]
          let post0 : List Val → SepProp := fun rv =>
            ProofLib.Arm64.V5.matchGprList 0 rv fun _ => postFn sretPtr [selfPtr]
          refine Entails.trans ?_
            (ProofLib.V4.wpBlockTerm_mono
              (ProofLib.Core.V5.progArch arm64V4Arch .erased dmProg (dmExt D.A dqDec cpuInv) { tlsBase := 0#64 } (fun o _ => onExit o))
              .erased (dmExt D.A dqDec cpuInv) { tlsBase := 0#64 } dmL2Dead ab
              (post1 := fun rv => post0 rv ∗ ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic dmL2Dead.allocas ab)
              (tailPost1 := fun _ => ⌜False⌝)
              (fun rv => by
                change (post0 rv ∗ ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic dmL2Dead.allocas ab) ⊢
                  |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic dmL2Dead.allocas ab ∗ post0 rv)
                rw [sepConj_comm]
                exact bupd_intro _)
              (fun _ => by
                change ⌜False⌝ ⊢ _
                rw [← sepConj_emp ⌜False⌝]
                exact pure_sepConj_elim_left False.elim)
              (fun _ _ h => h) dmL2Dead.entry [.int .w64 sretPtr, .int .w64 selfPtr])
          change _ ⊢ (dmCtx D.A dqDec cpuInv 0#64 ab post0).wpBlk 0 [.int .w64 sretPtr, .int .w64 selfPtr]
          cases hcomp_b : dec.isComplete
          · -- `dec.isComplete = false` -> `blk 2`
            simp only [hcomp_b, Bool.false_eq_true, ↓reduceIte] at hrepack_dec ⊢
            prog_enter
            prog_steps_block
            -- `blk 2`: store `sretPtr` at `a0 + 88`, shim + alloc 256B `pvPtr`
            have ha0_sp1 : ptsToUninit a0 624 =
                (ptsToUninit a0 64 ∗ ptsToUninit (a0 + 64#64) 8 ∗ ptsToUninit (a0 + 72#64) 16 ∗
                  ptsToUninit (a0 + 88#64) 8 ∗ ptsToUninit (a0 + 96#64) 8 ∗ ptsToUninit (a0 + 104#64) 8 ∗
                  ptsToUninit (a0 + 112#64) 8 ∗ ptsToUninit (a0 + 120#64) 504) := by
              rw [show ptsToUninit a0 624 = ptsToUninit a0 (64 + (8 + (16 + (8 + (8 + (8 + (8 + 504))))))) from rfl,
                ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
                ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
                ptsToUninit_add (by decide),
                show a0 + BitVec.ofNat 64 64 = a0 + 64#64 from rfl,
                show a0 + 64#64 + BitVec.ofNat 64 8 = a0 + 72#64 by rw [BitVec.add_assoc]; rfl,
                show a0 + 72#64 + BitVec.ofNat 64 16 = a0 + 88#64 by rw [BitVec.add_assoc]; rfl,
                show a0 + 88#64 + BitVec.ofNat 64 8 = a0 + 96#64 by rw [BitVec.add_assoc]; rfl,
                show a0 + 96#64 + BitVec.ofNat 64 8 = a0 + 104#64 by rw [BitVec.add_assoc]; rfl,
                show a0 + 104#64 + BitVec.ofNat 64 8 = a0 + 112#64 by rw [BitVec.add_assoc]; rfl,
                show a0 + 112#64 + BitVec.ofNat 64 8 = a0 + 120#64 by rw [BitVec.add_assoc]; rfl]
            refine entails_lhs_eq (by conv => lhs; rw [show ptsToUninit (ab 0) 624 = ptsToUninit a0 624 from rfl, ha0_sp1]) ?_
            prog_enter
            prog_steps_block
            let F_b2 : SepProp :=
              ptsToUninit a0 64 ∗ ptsToUninit (a0 + 64#64) 8 ∗ ptsToUninit (a0 + 72#64) 16 ∗
              ptsToU64 (a0 + 88#64) .full sretPtr ∗ ptsToUninit (a0 + 96#64) 8 ∗
              ptsToUninit (a0 + 104#64) 8 ∗ ptsToUninit (a0 + 112#64) 8 ∗
              ptsToUninit (a0 + 120#64) 504 ∗ ptsToUninit sretPtr 24 ∗
              SortedSetSliceOwn D.A.Block selfPtr dqDec dec.pts ∗
              ptsToU64 (selfPtr + 0x180#64) dqDec (BitVec.ofNat 64 dec.ptsNeeded) ∗
              ptsToU8 (selfPtr + 0x188#64) dqDec 0#8 ∗
              ptsTo (selfPtr + 0x189#64) dqDec pad ∗ cpuInv
            refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0
              (P := dmProg) (ext := dmExt D.A dqDec cpuInv) (cfg := { tlsBase := 0#64 }) (onExit := onExit)
              (xs := []) (F := D.A.Heap physAvail slotsAvail ∗ F_b2) rfl
              (dmExt_calls_shim D.A dqDec cpuInv) rfl rfl ?_ ?_
            · dsimp only [F_b2]; simp only [ptsTo_encodeLE_w64]; sep_perm
            prog_steps_block
            refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1
              (P := dmProg) (ext := dmExt D.A dqDec cpuInv) (cfg := { tlsBase := 0#64 }) (onExit := onExit)
              (xs := [0x100#64, 8#64]) (F := F_b2) rfl
              (dmExt_calls_alloc D.A dqDec cpuInv physAvail slotsAvail) rfl rfl ?_ ?_
            · dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
              refine Entails.trans ?_ (sepConj_mono_left _
                (pure_sepConj_intro_left ⟨by decide, by simpa using hmax256, by decide, by decide,
                  by simpa using Nat.le_trans hphys_pv hphys, by simpa using Nat.le_trans hslots_pv hslots⟩ Entails.rfl))
              sep_perm
            intro pvPtr
            dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, F_b2]
            refine Entails.trans (by sep_perm : _ ⊢
              (⌜pvPtr ≠ 0#64 ∧ pvPtr.toNat % 16 = 0 ∧
                  pvPtr.toNat + (0x100#64 : BitVec 64).toNat ≤ USER_VA_LIMIT ∧
                  pvPtr.toNat + (0x100#64 : BitVec 64).toNat ≤ 2 ^ 64⌝ ∗
                ptsToUninit pvPtr (0x100#64 : BitVec 64).toNat) ∗ _)
              (entails_pure_nested fun ⟨hpv_ne, hpv_al, hpv_va, hpv_bnd⟩ => ?_)
            have hpv_bnd256 : pvPtr.toNat + 256 ≤ 2 ^ 64 := by simpa using hpv_bnd
            prog_steps_block
            have hpv_ne_f : (pvPtr == 0#64) = false := beq_eq_false_iff_ne.mpr hpv_ne
            refine entails_ite_false hpv_ne_f ?_
            -- `blk 3`: load `ptsNeeded`, init `a0 + 96..120` and `a0 + 64`, jump to `blk 4`
            refine entails_lhs_eq (by
              conv => lhs; rw [show a0 + 104#64 = a0 + 96#64 + 8#64 by rw [BitVec.add_assoc]; rfl]) ?_
            prog_enter
            prog_steps_block
            have hmax := D.A.maxReq_le
            have hpn_lt63 : dec.ptsNeeded < 2 ^ 63 := by dsimp [MAX_MALLOC_REQ] at hmax; omega
            -- Convert `SortedSetSliceOwn` to `SortedSetSliceWithPtrs`
            refine entails_lhs_eq (by
              conv => lhs; simp only [ptsTo_encodeLE_w64]; rw [
                show a0 + 96#64 + 8#64 = a0 + 104#64 by rw [BitVec.add_assoc]; rfl,
                show (0x100#64 : BitVec 64).toNat = 256 by decide]) ?_
            refine Entails.trans (by sep_perm)
              (Entails.trans (sepConj_mono_left _ (sortedSetSliceOwn_to_withPtrs D.A.Block dqDec dec.pts selfPtr))
                (entails_exists_sep fun bps => entails_pure_nested fun hbps_len => ?_))
            have hbps16 : bps.length = 16 := hbps_len.trans h16
            have hcol := collectPointsVecs_eq_ok dec 16 0 false [] (by omega)
            set pa1 := physAvail - D.A.allocPhys 256
            set sa1 := slotsAvail - D.A.allocSlots 256
            refine wpBlk_args_eq ?_
              (Entails.trans (by sep_perm)
                (v5_scan_from_4 D.A dqDec cpuInv 0#64 ab post0 selfPtr sretPtr pvPtr dec bps pa1 sa1 _
                  ha0_bnd h16 hbps16 hself_bnd hsret_bnd hpv_ne hpv_bnd256 hpn_lt63 ?_ ?_))
            · rw [lsr4_ofNat64 hpts64, and15_ofNat64 hpts64]
            · -- `retNone = true`: `optMsg = none`
              intro hfst_t
              have hopt_none : optMsg = none := by
                unfold PolyDecoder.decodedMessage at hmsg; rw [h16] at hmsg
                simp only [hcomp_b, Bool.false_eq_true, ↓reduceIte] at hmsg
                rw [hcol] at hmsg; dsimp only [Bind.bind, Except.bind] at hmsg
                rcases hp : collectPointsVecsPure dec 0 16 false [] with ⟨rn, pvs⟩
                rw [hp] at hfst_t hmsg; dsimp only at hfst_t hmsg
                subst hfst_t; simp only [↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hmsg
                exact hmsg.symm
              subst hopt_none
              have hhm := D.A.Heap_mono (pa := pa1) (pa' := physAvail - totalPhys) (sa := sa1) (sa' := slotsAvail - totalSlots)
                (by dsimp [pa1]; omega) (by dsimp [sa1]; omega)
              dsimp only [post0, postFn, ProofLib.Arm64.V5.matchGprList]
              refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _
                (sortedSetSliceWithPtrs_to_own D.A.Block dqDec dec.pts bps selfPtr hbps_len)) ?_)
              refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hrepack_dec) ?_)
              refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hhm) ?_)
              sep_perm
            · -- `retNone = false`: `blk 16` init 16 `OptPolyOwn none` slots -> `blk 17..24` -> `blk 72` or `blk 25`!
              intro hfst_f
              obtain ⟨hge_all, hpv_list⟩ := collectPointsVecsPure_false_spec h16 16 0 [] rfl hfst_f
              -- Split `ptsToUninit (a0 + 120#64) 504` into 16 slots of 8+16 + `ptsToUninit (a0 + 504#64) 120`
              have ha120_sp : ptsToUninit (a0 + 120#64) 504 =
                  ((ptsToUninit (a0 + 120#64) 8 ∗ ptsToUninit (a0 + 128#64) 16) ∗
                    (ptsToUninit (a0 + 144#64) 8 ∗ ptsToUninit (a0 + 152#64) 16) ∗
                    (ptsToUninit (a0 + 168#64) 8 ∗ ptsToUninit (a0 + 176#64) 16) ∗
                    (ptsToUninit (a0 + 192#64) 8 ∗ ptsToUninit (a0 + 200#64) 16) ∗
                    (ptsToUninit (a0 + 216#64) 8 ∗ ptsToUninit (a0 + 224#64) 16) ∗
                    (ptsToUninit (a0 + 240#64) 8 ∗ ptsToUninit (a0 + 248#64) 16) ∗
                    (ptsToUninit (a0 + 264#64) 8 ∗ ptsToUninit (a0 + 272#64) 16) ∗
                    (ptsToUninit (a0 + 288#64) 8 ∗ ptsToUninit (a0 + 296#64) 16) ∗
                    (ptsToUninit (a0 + 312#64) 8 ∗ ptsToUninit (a0 + 320#64) 16) ∗
                    (ptsToUninit (a0 + 336#64) 8 ∗ ptsToUninit (a0 + 344#64) 16) ∗
                    (ptsToUninit (a0 + 360#64) 8 ∗ ptsToUninit (a0 + 368#64) 16) ∗
                    (ptsToUninit (a0 + 384#64) 8 ∗ ptsToUninit (a0 + 392#64) 16) ∗
                    (ptsToUninit (a0 + 408#64) 8 ∗ ptsToUninit (a0 + 416#64) 16) ∗
                    (ptsToUninit (a0 + 432#64) 8 ∗ ptsToUninit (a0 + 440#64) 16) ∗
                    (ptsToUninit (a0 + 456#64) 8 ∗ ptsToUninit (a0 + 464#64) 16) ∗
                    (ptsToUninit (a0 + 480#64) 8 ∗ ptsToUninit (a0 + 488#64) 16) ∗
                    ptsToUninit (a0 + 504#64) 120) := by
                have hstep (off rest : Nat) (h : 24 + rest ≤ 2 ^ 64) :
                    ptsToUninit (a0 + BitVec.ofNat 64 off) (24 + rest) =
                    ((ptsToUninit (a0 + BitVec.ofNat 64 off) 8 ∗ ptsToUninit (a0 + BitVec.ofNat 64 (off + 8)) 16) ∗
                      ptsToUninit (a0 + BitVec.ofNat 64 (off + 24)) rest) := by
                  rw [ptsToUninit_add h, show ptsToUninit (a0 + BitVec.ofNat 64 off) 24 =
                      ptsToUninit (a0 + BitVec.ofNat 64 off) (8 + 16) from rfl,
                    ptsToUninit_add (by decide), bv_add_ofNat_add, bv_add_ofNat_add]
                rw [show ptsToUninit (a0 + 120#64) 504 = ptsToUninit (a0 + BitVec.ofNat 64 120) (24 + 480) from rfl,
                  hstep 120 480 (by decide),
                  show ptsToUninit (a0 + BitVec.ofNat 64 (120 + 24)) 480 = ptsToUninit (a0 + BitVec.ofNat 64 144) (24 + 456) from rfl,
                  hstep 144 456 (by decide),
                  show ptsToUninit (a0 + BitVec.ofNat 64 (144 + 24)) 456 = ptsToUninit (a0 + BitVec.ofNat 64 168) (24 + 432) from rfl,
                  hstep 168 432 (by decide),
                  show ptsToUninit (a0 + BitVec.ofNat 64 (168 + 24)) 432 = ptsToUninit (a0 + BitVec.ofNat 64 192) (24 + 408) from rfl,
                  hstep 192 408 (by decide),
                  show ptsToUninit (a0 + BitVec.ofNat 64 (192 + 24)) 408 = ptsToUninit (a0 + BitVec.ofNat 64 216) (24 + 384) from rfl,
                  hstep 216 384 (by decide),
                  show ptsToUninit (a0 + BitVec.ofNat 64 (216 + 24)) 384 = ptsToUninit (a0 + BitVec.ofNat 64 240) (24 + 360) from rfl,
                  hstep 240 360 (by decide),
                  show ptsToUninit (a0 + BitVec.ofNat 64 (240 + 24)) 360 = ptsToUninit (a0 + BitVec.ofNat 64 264) (24 + 336) from rfl,
                  hstep 264 336 (by decide),
                  show ptsToUninit (a0 + BitVec.ofNat 64 (264 + 24)) 336 = ptsToUninit (a0 + BitVec.ofNat 64 288) (24 + 312) from rfl,
                  hstep 288 312 (by decide),
                  show ptsToUninit (a0 + BitVec.ofNat 64 (288 + 24)) 312 = ptsToUninit (a0 + BitVec.ofNat 64 312) (24 + 288) from rfl,
                  hstep 312 288 (by decide),
                  show ptsToUninit (a0 + BitVec.ofNat 64 (312 + 24)) 288 = ptsToUninit (a0 + BitVec.ofNat 64 336) (24 + 264) from rfl,
                  hstep 336 264 (by decide),
                  show ptsToUninit (a0 + BitVec.ofNat 64 (336 + 24)) 264 = ptsToUninit (a0 + BitVec.ofNat 64 360) (24 + 240) from rfl,
                  hstep 360 240 (by decide),
                  show ptsToUninit (a0 + BitVec.ofNat 64 (360 + 24)) 240 = ptsToUninit (a0 + BitVec.ofNat 64 384) (24 + 216) from rfl,
                  hstep 384 216 (by decide),
                  show ptsToUninit (a0 + BitVec.ofNat 64 (384 + 24)) 216 = ptsToUninit (a0 + BitVec.ofNat 64 408) (24 + 192) from rfl,
                  hstep 408 192 (by decide),
                  show ptsToUninit (a0 + BitVec.ofNat 64 (408 + 24)) 192 = ptsToUninit (a0 + BitVec.ofNat 64 432) (24 + 168) from rfl,
                  hstep 432 168 (by decide),
                  show ptsToUninit (a0 + BitVec.ofNat 64 (432 + 24)) 168 = ptsToUninit (a0 + BitVec.ofNat 64 456) (24 + 144) from rfl,
                  hstep 456 144 (by decide),
                  show ptsToUninit (a0 + BitVec.ofNat 64 (456 + 24)) 144 = ptsToUninit (a0 + BitVec.ofNat 64 480) (24 + 120) from rfl,
                  hstep 480 120 (by decide)]
              refine entails_lhs_eq (by
                conv => lhs; rw [show ptsToUninit (ab 0 + 120#64) 504 = ptsToUninit (a0 + 120#64) 504 from rfl, ha120_sp]) ?_
              dsimp only [MidBlockCtx.wpBlk]
              refine ProofLib.V4.Tactics.wpBlockTerm_enter_erased
                (A := ProofLib.Core.V5.progArch arm64V4Arch .erased dmProg (dmExt D.A dqDec cpuInv) { tlsBase := 0#64 } (fun o _ => onExit o))
                dm_blk16 ?_
              prog_steps_block
              have hfold16 :
                  ((ptsToU64 (a0 + 120#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 128#64) 16) ∗
                    (ptsToU64 (a0 + 144#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 152#64) 16) ∗
                    (ptsToU64 (a0 + 168#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 176#64) 16) ∗
                    (ptsToU64 (a0 + 192#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 200#64) 16) ∗
                    (ptsToU64 (a0 + 216#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 224#64) 16) ∗
                    (ptsToU64 (a0 + 240#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 248#64) 16) ∗
                    (ptsToU64 (a0 + 264#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 272#64) 16) ∗
                    (ptsToU64 (a0 + 288#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 296#64) 16) ∗
                    (ptsToU64 (a0 + 312#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 320#64) 16) ∗
                    (ptsToU64 (a0 + 336#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 344#64) 16) ∗
                    (ptsToU64 (a0 + 360#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 368#64) 16) ∗
                    (ptsToU64 (a0 + 384#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 392#64) 16) ∗
                    (ptsToU64 (a0 + 408#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 416#64) 16) ∗
                    (ptsToU64 (a0 + 432#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 440#64) 16) ∗
                    (ptsToU64 (a0 + 456#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 464#64) 16) ∗
                    (ptsToU64 (a0 + 480#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 488#64) 16)) ⊢
                  OptPolySliceOwn D.A.Block (a0 + 120#64) (List.replicate 16 none) := by
                have hstep (k off : Nat) (h : off + (k + 1) * 24 ≤ 624) :
                    ((ptsToU64 (a0 + BitVec.ofNat 64 off) .full 0xffffffffffffffff#64 ∗
                      ptsToUninit (a0 + BitVec.ofNat 64 (off + 8)) 16) ∗
                      OptPolySliceOwn D.A.Block (a0 + BitVec.ofNat 64 (off + 24)) (List.replicate k none)) ⊢
                    OptPolySliceOwn D.A.Block (a0 + BitVec.ofNat 64 off) (List.replicate (k + 1) none) := by
                  refine Entails.trans (by rw [show (0xffffffffffffffff#64 : BitVec 64) = vecNoneNicheWord by decide]; sep_perm)
                    (init_optPolySlice_none a0 ha0_bnd k off h)
                have h0 : (ptsToU64 (a0 + 480#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (a0 + 488#64) 16) ⊢
                    OptPolySliceOwn D.A.Block (a0 + 480#64) (List.replicate 1 none) :=
                  Entails.trans (Entails.of_eq (sepConj_emp _).symm) (hstep 0 480 (by decide))
                have h1 := Entails.trans (sepConj_mono_right _ h0) (hstep 1 456 (by decide))
                have h2 := Entails.trans (sepConj_mono_right _ h1) (hstep 2 432 (by decide))
                have h3 := Entails.trans (sepConj_mono_right _ h2) (hstep 3 408 (by decide))
                have h4 := Entails.trans (sepConj_mono_right _ h3) (hstep 4 384 (by decide))
                have h5 := Entails.trans (sepConj_mono_right _ h4) (hstep 5 360 (by decide))
                have h6 := Entails.trans (sepConj_mono_right _ h5) (hstep 6 336 (by decide))
                have h7 := Entails.trans (sepConj_mono_right _ h6) (hstep 7 312 (by decide))
                have h8 := Entails.trans (sepConj_mono_right _ h7) (hstep 8 288 (by decide))
                have h9 := Entails.trans (sepConj_mono_right _ h8) (hstep 9 264 (by decide))
                have h10 := Entails.trans (sepConj_mono_right _ h9) (hstep 10 240 (by decide))
                have h11 := Entails.trans (sepConj_mono_right _ h10) (hstep 11 216 (by decide))
                have h12 := Entails.trans (sepConj_mono_right _ h11) (hstep 12 192 (by decide))
                have h13 := Entails.trans (sepConj_mono_right _ h12) (hstep 13 168 (by decide))
                have h14 := Entails.trans (sepConj_mono_right _ h13) (hstep 14 144 (by decide))
                exact Entails.trans (sepConj_mono_right _ h14) (hstep 15 120 (by decide))
              have hsign_pn_f : ((BitVec.ofNat 64 dec.ptsNeeded &&& 0x8000000000000000#64) != 0#64) = false := by
                rw [bv_and_signbit_eq_zero dec.ptsNeeded hpn_lt63]; rfl
              refine entails_ite_false hsign_pn_f ?_
              refine entails_lhs_eq (by conv => lhs; simp only [ptsTo_encodeLE_w64]) ?_
              refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hfold16) ?_)
              -- `blk 17`: `2 * ptsNeeded < 2^63`
              prog_enter
              prog_steps_block
              have hshl1_pn : (BitVec.ofNat 64 dec.ptsNeeded) <<< 1 = BitVec.ofNat 64 (2 * dec.ptsNeeded) :=
                shl1_ofNat64 (by dsimp [MAX_MALLOC_REQ] at hmax; omega)
              have h2pn_lt63 : 2 * dec.ptsNeeded < 2 ^ 63 := by dsimp [MAX_MALLOC_REQ] at hmax; omega
              have hsign_2pn_t : (((BitVec.ofNat 64 dec.ptsNeeded <<< 1) &&& 0x8000000000000000#64) == 0#64) = true := by
                rw [hshl1_pn, bv_and_signbit_eq_zero (2 * dec.ptsNeeded) h2pn_lt63]; rfl
              refine entails_ite_true hsign_2pn_t ?_
              refine wpBlk_args_eq (by rw [hshl1_pn]) ?_
              -- `blk 20`: branch on `2 * ptsNeeded == 0`
              prog_enter
              prog_steps_block
              have ha504_sp : ptsToUninit (a0 + 504#64) 120 =
                  (ptsToUninit (a0 + 504#64) 8 ∗ ptsToUninit (a0 + 512#64) 8 ∗
                    ptsToUninit (a0 + 520#64) 8 ∗ ptsToUninit (a0 + 528#64) 96) := by
                rw [show ptsToUninit (a0 + 504#64) 120 = ptsToUninit (a0 + 504#64) (8 + (8 + (8 + 96))) from rfl,
                  ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
                  show a0 + 504#64 + BitVec.ofNat 64 8 = a0 + 512#64 by rw [BitVec.add_assoc]; rfl,
                  show a0 + 512#64 + BitVec.ofNat 64 8 = a0 + 520#64 by rw [BitVec.add_assoc]; rfl,
                  show a0 + 520#64 + BitVec.ofNat 64 8 = a0 + 528#64 by rw [BitVec.add_assoc]; rfl]
              by_cases hpn0 : dec.ptsNeeded = 0
              · -- `dec.ptsNeeded = 0`: `blk 20 -> blk 23 -> blk 24 -> blk 72 -> v5_exit_from_73`!
                have h2pn0_t : (BitVec.ofNat 64 (2 * dec.ptsNeeded) == 0#64) = true := by
                  rw [hpn0]; decide
                refine entails_ite_true h2pn0_t ?_
                prog_enter
                prog_steps_block
                refine entails_lhs_eq (by
                  conv => lhs; rw [ha504_sp,
                    show a0 + 512#64 = a0 + 504#64 + 8#64 by rw [BitVec.add_assoc]; rfl]) ?_
                prog_enter
                prog_steps_block
                have hpn0_t : (BitVec.ofNat 64 dec.ptsNeeded == 0#64) = true := by rw [hpn0]; decide
                refine entails_ite_true hpn0_t ?_
                -- `blk 72`: copy `(0, 1#64, 0)` from `a0 + 504..528` to `sretPtr`, jump to `blk 73`!
                have hout0_pair :
                    (ptsToU64 (a0 + 504#64) .full (BitVec.ofNat 64 (2 * dec.ptsNeeded)) ∗
                      ptsToU64 (a0 + 504#64 + 8#64) .full 1#64) =
                    ptsTo (a0 + 504#64) .full
                      (leBytes128 (word128OfBytesLE (leBytes64 0#64 ++ leBytes64 1#64) 0)) := by
                  rw [hpn0, word128_of_pair64, ← ptsTo_u64_pair_to_ptsTo16]
                have hsret_sp : ptsToUninit sretPtr 24 = (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8) := by
                  rw [show ptsToUninit sretPtr 24 = ptsToUninit sretPtr (16 + 8) from rfl,
                    ptsToUninit_add (by decide), show sretPtr + BitVec.ofNat 64 16 = sretPtr + 16#64 from rfl]
                refine entails_lhs_eq (by conv => lhs; simp only [ptsTo_encodeLE_w64]; rw [hsret_sp]) ?_
                refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (Entails.of_eq hout0_pair)) ?_)
                prog_enter
                prog_steps_block
                have hsret_w128 : ptsTo sretPtr .full
                    (leBytes128 (word128OfBytesLE (leBytes64 0#64 ++ leBytes64 1#64) 0)) =
                    (ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full 1#64) := by
                  rw [word128_of_pair64, ptsTo_u64_pair_to_ptsTo16]
                have hopt_empty : optMsg = some [] := by
                  unfold PolyDecoder.decodedMessage at hmsg; rw [h16] at hmsg
                  simp only [hcomp_b, Bool.false_eq_true, ↓reduceIte] at hmsg
                  rw [hcol] at hmsg; dsimp only [Bind.bind, Except.bind] at hmsg
                  rcases hp : collectPointsVecsPure dec 0 16 false [] with ⟨rn, pvs⟩
                  rw [hp] at hfst_f hmsg; dsimp only at hfst_f hmsg
                  subst hfst_f; simp only [Bool.false_eq_true, ↓reduceIte, hpn0, PolyDecoder.decodedMessageLoop,
                    show ¬ (0 * 2 > USIZE_MAX) by decide, Pure.pure, Except.pure, Except.ok.injEq] at hmsg
                  exact hmsg.symm
                subst hopt_empty
                have hfold_empty :
                    (ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full 1#64 ∗ ptsToU64 (sretPtr + 16#64) .full 0#64) ⊢
                    SpqrOptByteVecOwn D.A.Block sretPtr .full (some []) := by
                  unfold SpqrOptByteVecOwn SpqrByteVecOwn
                  refine Entails.trans ?_ (sepExists_intro _ 0)
                  refine Entails.trans ?_ (sepExists_intro _ 1#64)
                  refine pure_sepConj_intro_left ⟨hsret_bnd, by decide, by decide, by decide, by decide⟩ ?_
                  simp; sep_perm
                have ha0_96 : (ptsToUninit a0 64 ∗ ptsToU64 (a0 + 64#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
                    ptsToUninit (a0 + 72#64) 16 ∗ ptsToU64 (a0 + 88#64) .full sretPtr) ⊢ |==> ptsToUninit a0 96 := by
                  refine Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _)
                    (Entails.trans (sepConj_mono_right _ (ptsToU64_to_uninit _ _)) (bupd_frame_l _ _))) (bupd_sepConj _ _)))
                    (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
                  rw [← sepConj_assoc, ← sepConj_assoc,
                    show a0 + 64#64 = a0 + BitVec.ofNat 64 64 from rfl, ← ptsToUninit_add (by decide : 64 + 8 ≤ 2 ^ 64),
                    show a0 + 72#64 = a0 + BitVec.ofNat 64 72 from rfl, ← ptsToUninit_add (by decide : 72 + 16 ≤ 2 ^ 64),
                    show a0 + 88#64 = a0 + BitVec.ofNat 64 88 from rfl, ← ptsToUninit_add (by decide : 88 + 8 ≤ 2 ^ 64)]
                  exact Entails.rfl
                have ha504_120 : (ptsTo (a0 + 504#64) .full
                      (leBytes128 (word128OfBytesLE (leBytes64 0#64 ++ leBytes64 1#64) 0)) ∗
                    ptsToU64 (a0 + 520#64) .full 0#64 ∗ ptsToUninit (a0 + 528#64) 96) ⊢
                    |==> ptsToUninit (a0 + 504#64) 120 := by
                  have h1 : ptsTo (a0 + 504#64) .full
                      (leBytes128 (word128OfBytesLE (leBytes64 0#64 ++ leBytes64 1#64) 0)) ⊢
                      |==> ptsToUninit (a0 + 504#64) 16 := by
                    rw [word128_of_pair64]
                    simpa [leBytes64] using ptsTo_uninit_of_full (a0 + 504#64) (leBytes64 0#64 ++ leBytes64 1#64)
                  refine Entails.trans (sepConj_mono h1
                    (Entails.trans (sepConj_mono_left _ (ptsToU64_to_uninit _ _)) (bupd_frame_r _ _)))
                    (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
                  rw [← sepConj_assoc,
                    show a0 + 520#64 = (a0 + 504#64) + BitVec.ofNat 64 16 by rw [BitVec.add_assoc]; rfl,
                    ← ptsToUninit_add (by decide : 16 + 8 ≤ 2 ^ 64),
                    show a0 + 528#64 = (a0 + 504#64) + BitVec.ofNat 64 24 by rw [BitVec.add_assoc]; rfl,
                    ← ptsToUninit_add (by decide : 24 + 96 ≤ 2 ^ 64)]
                  exact Entails.rfl
                have hslot0_u : (ptsToU64 (a0 + 112#64) .full 16#64 ∗ OptPolyOwn D.A.Block (a0 + 120#64) none) ⊢
                    |==> ptsToUninit (a0 + 112#64) 32 := by
                  unfold OptPolyOwn
                  refine Entails.trans (sepConj_mono_right _ (AtomSep.sepConj_elim_right _ _)) ?_
                  refine Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _)
                    (Entails.trans (sepConj_mono_left _ (ptsToU64_to_uninit _ _)) (bupd_frame_r _ _)))
                    (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
                  rw [← sepConj_assoc,
                    show a0 + 120#64 = (a0 + 112#64) + BitVec.ofNat 64 8 by rw [BitVec.add_assoc]; rfl,
                    ← ptsToUninit_add (by decide : 8 + 8 ≤ 2 ^ 64),
                    show a0 + 112#64 + BitVec.ofNat 64 8 + 8#64 = (a0 + 112#64) + BitVec.ofNat 64 16 by rw [BitVec.add_assoc]; rfl,
                    ← ptsToUninit_add (by decide : 16 + 16 ≤ 2 ^ 64)]
                  exact Entails.rfl
                have hpolys15_ready : OptPolySliceOwn D.A.Block (a0 + 120#64 + 24#64) (List.replicate 15 none) ⊢
                    |==> OptPolySliceReady D.A.Block (a0 + 144#64) 15 := by
                  simpa [show a0 + 120#64 + 24#64 = a0 + 144#64 by rw [BitVec.add_assoc]; rfl] using
                    optPolySliceOwn_to_ready_gen D.A.Block (List.replicate 15 none) (a0 + 120#64 + 24#64)
                have hpv_u : PtRefSliceOwn pvPtr ((List.range 16).map fun k => (bps.getD k 0#64, dec.necessaryPoints k)) ⊢
                    |==> ptsToUninit pvPtr 256 := by
                  have h := ptRefSliceOwn_to_uninit pvPtr ((List.range 16).map fun k => (bps.getD k 0#64, dec.necessaryPoints k))
                    (by rw [List.length_map, List.length_range]; decide)
                  rw [List.length_map, List.length_range] at h
                  exact h
                have hrep16 : OptPolySliceOwn D.A.Block (a0 + 120#64) (List.replicate 16 none) =
                    (OptPolyOwn D.A.Block (a0 + 120#64) none ∗
                      OptPolySliceOwn D.A.Block (a0 + 120#64 + 24#64) (List.replicate 15 none)) := by
                  rw [show List.replicate 16 (none : Option Poly) = none :: List.replicate 15 none from rfl]; rfl
                have hall0 :
                    ((ptsToUninit a0 64 ∗ ptsToU64 (a0 + 64#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
                        ptsToUninit (a0 + 72#64) 16 ∗ ptsToU64 (a0 + 88#64) .full sretPtr) ∗
                     (ptsTo (a0 + 504#64) .full (leBytes128 (word128OfBytesLE (leBytes64 0#64 ++ leBytes64 1#64) 0)) ∗
                        ptsToU64 (a0 + 520#64) .full 0#64 ∗ ptsToUninit (a0 + 528#64) 96) ∗
                     (ptsToU64 (a0 + 112#64) .full 16#64 ∗ OptPolyOwn D.A.Block (a0 + 120#64) none) ∗
                     OptPolySliceOwn D.A.Block (a0 + 120#64 + 24#64) (List.replicate 15 none) ∗
                     PtRefSliceOwn pvPtr ((List.range 16).map fun k => (bps.getD k 0#64, dec.necessaryPoints k)) ∗
                     (ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full 1#64 ∗ ptsToU64 (sretPtr + 16#64) .full 0#64)) ⊢
                    |==> (ptsToUninit a0 96 ∗ ptsToUninit (a0 + 504#64) 120 ∗ ptsToUninit (a0 + 112#64) 32 ∗
                          OptPolySliceReady D.A.Block (a0 + 144#64) 15 ∗ ptsToUninit pvPtr 256 ∗
                          SpqrOptByteVecOwn D.A.Block sretPtr .full (some [])) := by
                  refine Entails.trans (sepConj_mono ha0_96
                    (Entails.trans (sepConj_mono ha504_120
                      (Entails.trans (sepConj_mono hslot0_u
                        (Entails.trans (sepConj_mono hpolys15_ready
                          (Entails.trans (sepConj_mono hpv_u hfold_empty) (bupd_frame_r _ _)))
                          (bupd_sepConj _ _))) (bupd_sepConj _ _))) (bupd_sepConj _ _))) (bupd_sepConj _ _)
                have h128_const :
                    ProofLib.V4.Val.encodeLE ProofLib.V4.MemW.w128
                      (ProofLib.V4.Val.decodeLE ProofLib.V4.MemW.w128
                        (List.take ProofLib.V4.MemW.w128.bytes
                          (List.drop 0 (leBytes128 (word128OfBytesLE (leBytes64 0#64 ++ leBytes64 1#64) 0))))) =
                    leBytes128 (word128OfBytesLE (leBytes64 0#64 ++ leBytes64 1#64) 0) := by decide
                refine entails_lhs_eq (by
                  conv => lhs; simp only [ptsTo_encodeLE_w128, ptsTo_encodeLE_w64]; rw [h128_const, hsret_w128, hrep16]) ?_
                refine Entails.trans (by sep_perm)
                  (Entails.trans (sepConj_mono_left _ hall0) (Entails.trans (bupd_frame_r _ _)
                    (dmWpBlk_bupd_of_alloca_load (bid := 73) (dm_blk_eq% 73) rfl ?_)))
                have hhm := D.A.Heap_mono (pa := pa1) (pa' := physAvail - totalPhys) (sa := sa1) (sa' := slotsAvail - totalSlots)
                  (by dsimp [pa1]; omega) (by dsimp [sa1]; omega)
                refine entails_lhs_eq (by conv => lhs; rw [optPolySliceReady15_unfold]) ?_
                exact Entails.trans (by sep_perm)
                  (v5_exit_from_73 D.A dqDec cpuInv 0#64 ab post0 pvPtr pa1 sa1 _ ha0_bnd hpv_ne (by
                    dsimp only [post0, postFn, ProofLib.Arm64.V5.matchGprList]
                    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _
                      (sortedSetSliceWithPtrs_to_own D.A.Block dqDec dec.pts bps selfPtr hbps_len)) ?_)
                    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hrepack_dec) ?_)
                    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hhm) ?_)
                    sep_perm))
              · -- `1 ≤ dec.ptsNeeded`: `blk 20 -> blk 21` (alloc `out`) -> `blk 24 -> blk 25 -> v5_main_loop_from_27`!
                have hpn1 : 1 ≤ dec.ptsNeeded := by omega
                have h2pn0_f : (BitVec.ofNat 64 (2 * dec.ptsNeeded) == 0#64) = false := by
                  rw [beq_eq_false_iff_ne]
                  intro h0
                  have := congrArg BitVec.toNat h0
                  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * dec.ptsNeeded < 2 ^ 64)] at this
                  omega
                refine entails_ite_false h2pn0_f ?_
                -- `blk 21`: shim + alloc `2 * dec.ptsNeeded` bytes -> `outPtr`
                prog_enter
                let F_b21 : SepProp :=
                  OptPolySliceOwn D.A.Block (a0 + 120#64) (List.replicate 16 none) ∗
                  ptsToUninit a0 64 ∗ ptsToU64 (a0 + 64#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
                  ptsToUninit (a0 + 72#64) 16 ∗ ptsToU64 (a0 + 88#64) .full sretPtr ∗
                  ptsToU64 (a0 + 96#64) .full 16#64 ∗ ptsToU64 (a0 + 104#64) .full pvPtr ∗
                  ptsToU64 (a0 + 112#64) .full 16#64 ∗ ptsToUninit (a0 + 504#64) 120 ∗
                  ptsToUninit sretPtr 24 ∗
                  PtRefSliceOwn pvPtr ((List.range 16).map fun k => (bps.getD k 0#64, dec.necessaryPoints k)) ∗
                  D.A.Block pvPtr 256 ∗
                  SortedSetSliceWithPtrs D.A.Block selfPtr dqDec dec.pts bps ∗
                  ptsToU64 (selfPtr + 0x180#64) dqDec (BitVec.ofNat 64 dec.ptsNeeded) ∗
                  ptsToU8 (selfPtr + 0x188#64) dqDec 0#8 ∗
                  ptsTo (selfPtr + 0x189#64) dqDec pad ∗ cpuInv
                refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0
                  (P := dmProg) (ext := dmExt D.A dqDec cpuInv) (cfg := { tlsBase := 0#64 }) (onExit := onExit)
                  (xs := []) (F := D.A.Heap pa1 sa1 ∗ F_b21) rfl
                  (dmExt_calls_shim D.A dqDec cpuInv) rfl rfl ?_ ?_
                · dsimp only [F_b21]; sep_perm
                prog_steps_block
                refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1
                  (P := dmProg) (ext := dmExt D.A dqDec cpuInv) (cfg := { tlsBase := 0#64 }) (onExit := onExit)
                  (xs := [BitVec.ofNat 64 (2 * dec.ptsNeeded), 1#64]) (F := F_b21) rfl
                  (dmExt_calls_alloc D.A dqDec cpuInv pa1 sa1) rfl rfl ?_ ?_
                · dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * dec.ptsNeeded < 2 ^ 64)]
                  refine Entails.trans ?_ (sepConj_mono_left _
                    (pure_sepConj_intro_left ⟨by omega, by omega, by decide, by change 1 ≤ 2 * dec.ptsNeeded; omega,
                      by dsimp [pa1]; omega, by dsimp [sa1]; omega⟩ Entails.rfl))
                  sep_perm
                intro outPtr
                dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, F_b21]
                refine entails_lhs_eq (by
                  conv => lhs; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * dec.ptsNeeded < 2 ^ 64)]) ?_
                refine Entails.trans (by sep_perm : _ ⊢
                  (⌜outPtr ≠ 0#64 ∧ outPtr.toNat % 16 = 0 ∧
                      outPtr.toNat + 2 * dec.ptsNeeded ≤ USER_VA_LIMIT ∧
                      outPtr.toNat + 2 * dec.ptsNeeded ≤ 2 ^ 64⌝ ∗
                    ptsToUninit outPtr (2 * dec.ptsNeeded)) ∗ _)
                  (entails_pure_nested fun ⟨hout_ne, hout_al, hout_va, hout_bnd⟩ => ?_)
                prog_steps_block
                have hout_ne_t : (outPtr != 0#64) = true := bne_iff_ne.mpr hout_ne
                refine entails_ite_true hout_ne_t ?_
                -- `blk 24`: store `out` header at `a0 + 504..528`, check `ptsNeeded == 0` (false!) -> `blk 25`
                refine entails_lhs_eq (by
                  conv => lhs; rw [ha504_sp,
                    show a0 + 512#64 = a0 + 504#64 + 8#64 by rw [BitVec.add_assoc]; rfl]) ?_
                prog_enter
                prog_steps_block
                have hpn0_f : (BitVec.ofNat 64 dec.ptsNeeded == 0#64) = false := by
                  rw [beq_eq_false_iff_ne]
                  intro h0
                  have := congrArg BitVec.toNat h0
                  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dec.ptsNeeded < 2 ^ 64)] at this
                  omega
                refine entails_ite_false hpn0_f ?_
                -- `blk 25 -> blk 27`: enter `v5_main_loop_from_27`!
                prog_enter
                prog_steps_block
                obtain ⟨outFin, hopt_some, hloop_ok⟩ : ∃ outFin, optMsg = some outFin ∧
                    ∃ pFin, dec.decodedMessageLoop (expectedPointsVecs dec 0 16) 0 dec.ptsNeeded (List.replicate 16 none) [] = .ok (pFin, outFin) := by
                  unfold PolyDecoder.decodedMessage at hmsg; rw [h16] at hmsg
                  simp only [hcomp_b, Bool.false_eq_true, ↓reduceIte] at hmsg
                  rw [hcol] at hmsg; dsimp only [Bind.bind, Except.bind] at hmsg
                  rcases hp : collectPointsVecsPure dec 0 16 false [] with ⟨rn, pvs⟩
                  rw [hp] at hfst_f hpv_list hmsg; dsimp only at hfst_f hpv_list hmsg
                  subst hfst_f; rw [hpv_list] at hmsg
                  have hno_ov : ¬ (dec.ptsNeeded * 2 > USIZE_MAX) := by
                    dsimp [USIZE_MAX, MAX_MALLOC_REQ] at hmax ⊢; omega
                  simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, hno_ov] at hmsg
                  cases hml : dec.decodedMessageLoop (expectedPointsVecs dec 0 16) 0 dec.ptsNeeded (List.replicate 16 none) [] with
                  | error e => rw [hml] at hmsg; simp at hmsg
                  | ok res =>
                    rw [hml] at hmsg; simp only [Pure.pure, Except.pure, Except.ok.injEq] at hmsg
                    exact ⟨res.2, hmsg.symm, res.1, rfl⟩
                subst hopt_some
                have hmax8 : 8 ≤ D.A.maxReq := by omega
                have hpa_f := hphys_full hpn1
                have hsa_f := hslots_full hpn1
                refine entails_lhs_eq (by
                  conv => lhs; rw [
                    show a0 + 504#64 + 8#64 = a0 + 512#64 by rw [BitVec.add_assoc]; rfl]) ?_
                exact Entails.trans (by sep_perm)
                  (v5_main_loop_from_27 D.A dqDec cpuInv 0#64 ab post0 selfPtr sretPtr pvPtr outPtr
                    dec bps (expectedPointsVecs dec 0 16) outFin
                    interpPhysStep interpSlotsStep evalPhysPeak evalPhysStep evalSlotsStep
                    (pa1 - D.A.allocPhys (2 * dec.ptsNeeded)) (sa1 - D.A.allocSlots (2 * dec.ptsNeeded)) _
                    h16 hbps16 hwf hreq hself_bnd hsret_bnd ha0_bnd hpv_ne hpv_bnd256 hout_ne hout_bnd rfl
                    (fun k hk => hge_all k (Nat.zero_le k) hk)
                    hmax_nec hinterp_p hinterp_s heval_need_p heval_cost_p heval_cost_s hpn1 hmax8
                    (dm_nat_core_p_in hpa_f hphys) (dm_nat_core_s_in hsa_f hslots) hloop_ok
                    (fun paFin saFin hpaFin hsaFin => by
                      have hhm := D.A.Heap_mono (pa := paFin) (pa' := physAvail - totalPhys)
                        (sa := saFin) (sa' := slotsAvail - totalSlots)
                        (dm_nat_core_p_fin hpa_f hpaFin) (dm_nat_core_s_fin hsa_f hsaFin)
                      dsimp only [post0, postFn, ProofLib.Arm64.V5.matchGprList]
                      refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _
                        (sortedSetSliceWithPtrs_to_own D.A.Block dqDec dec.pts bps selfPtr hbps_len)) ?_)
                      refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hrepack_dec) ?_)
                      refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hhm) ?_)
                      sep_perm))
          · -- `dec.isComplete = true`: immediate `None` return (`blk 0 -> blk 1 -> blk 15`)
            simp only [hcomp_b, ↓reduceIte] at hrepack_dec ⊢
            have hopt_none : optMsg = none := by
              unfold PolyDecoder.decodedMessage at hmsg
              simp only [hcomp_b, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hmsg
              exact hmsg.symm
            subst hopt_none
            have hsret_sp : ptsToUninit sretPtr 24 = (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 16) := by
              rw [show ptsToUninit sretPtr 24 = ptsToUninit sretPtr (8 + 16) from rfl,
                ptsToUninit_add (by decide), show sretPtr + BitVec.ofNat 64 8 = sretPtr + 8#64 from rfl]
            refine entails_lhs_eq (by conv => lhs; rw [hsret_sp]) ?_
            refine Entails.trans (by sep_perm)
              (dmWpBlk0_materialize D.A dqDec cpuInv 0#64 ab post0
                sretPtr selfPtr (sretPtr + 8#64) 16 _ fun tail htail => ?_)
            prog_enter
            prog_steps_block
            prog_enter
            prog_steps_block
            -- Now at `blk 15` (`Term.ret []`): target is `post0 [] ∗ midAllocaRes ...`
            prog_enter
            dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList,
              List.reverse, List.reverseAux, List.map, post0, ProofLib.Arm64.V5.matchGprList, postFn]
            rw [midAllocaRes_dm_eq]
            have hhm := D.A.Heap_mono (pa := physAvail) (pa' := physAvail - totalPhys)
              (sa := slotsAvail) (sa' := slotsAvail - totalSlots) (Nat.sub_le _ _) (Nat.sub_le _ _)
            have hnone : (ptsToU64 sretPtr .full 0xffffffffffffffff#64 ∗ ptsTo (sretPtr + 8#64) .full tail) ⊢
                SpqrOptByteVecOwn D.A.Block sretPtr .full none := by
              unfold SpqrOptByteVecOwn
              refine Entails.trans ?_ (sepExists_intro _ tail)
              refine pure_sepConj_intro_left ⟨hsret_bnd, htail⟩ ?_
              rw [show (0xffffffffffffffff#64 : BitVec 64) = vecNoneNicheWord by decide]; exact Entails.rfl
            have ha0_res : ptsToUninit (ab 0) 624 ⊢ (⌜(ab 0).toNat + 624 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 624 ∗ emp) := by
              rw [sepConj_emp]; exact pure_sepConj_intro_left ha0_bnd Entails.rfl
            refine entails_lhs_eq (by conv => lhs; simp only [ptsTo_encodeLE_w64]) ?_
            refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hnone) ?_)
            refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hrepack_dec) ?_)
            refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hhm) ?_)
            refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ ha0_res) ?_)
            sep_perm)
  exact hCore

end LibsignalBinary.Proofs.Spqr.PolyDecodedMsgVDec
