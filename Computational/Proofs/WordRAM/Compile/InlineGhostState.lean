/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineConvOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineDeconvOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBytesOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineWordOps2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.DslBitCodecProofs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec  -- proof-setup: allow-public-import
public meta import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble  -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.AutoCodec.Tactic
import Computational.Proofs.WordRAM.Compile.AutoCodec.Tactic
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline
meta import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble
meta import Lean

/-!
# Inline `GhostState` join entry (`ghostStateJoin`, lane L1e)

Untrusted. Macro-free inline compilation of `.ghostStateJoin` (`ghostPartsT → GhostStT`,
`cost = 16`, `64 ≤ w`), encoding the 12 decomposed fields of `ghostPartsT` directly into a flat
`BitCodec.encode (ghostJoinEval p)` bit-stream blob on the bump heap.
Verified in one `RamSymExec.DetBT4` pass (`ghostStateJoinFin_detBT4`), simultaneously yielding
`ghostStateJoinFin_det`, `ghostStateJoinFin_exitsTouched`, zero wide bits (`SmallP`), and
`atomicGhostStateTbl_OKT`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineGhostState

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
      if !(← Lean.Meta.isProp ty) then continue
      if !isArithProp ty then continue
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
      let mut t1a : Array Lean.Expr := #[negExpr]
      let mut t1b : Array Lean.Expr := #[negExpr]
      let mut fvs1 := seed0
      for (e, fvs, nonAnd, nonRam) in cands do
        if (nonRam || goalRam) && fvarsOverlap fvs seed0 then
          t1b := t1b.push e
          if nonAnd then t1a := t1a.push e
          fvs1 := fvs.foldl (init := fvs1) fun acc fv => acc.insert fv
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

private meta def pmCsymFitsCore : Lean.Elab.Tactic.TacticM Unit := Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← Lean.instantiateMVars (← g.getType)
  if ty.isConstOf ``True then
    g.assign (Lean.mkConst ``True.intro); return
  if (← Lean.Elab.Tactic.tryTactic (Lean.Elab.Tactic.evalTactic (← `(tactic| with_reducible assumption)))) then return
  if (← Lean.Elab.Tactic.tryTactic (Lean.Elab.Tactic.evalTactic (← `(tactic| with_reducible rfl)))) then return
  if ty.isAppOfArity ``_root_.MainSecurity.Fits 2 then
    let wExpr := ty.appFn!.appArg!
    let target := ty.appArg!
    let lctx ← Lean.getLCtx
    for ld in lctx do
      if ld.isImplementationDetail then continue
      let lty ← if ld.type.hasExprMVar then Lean.instantiateMVars ld.type else pure ld.type
      if lty.isAppOf ``LE.le then
        if (← Lean.Elab.Tactic.tryTactic do
          let gs ← g.apply (← Lean.Meta.mkAppOptM ``Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble.fits_64 #[some wExpr, some target, some ld.toExpr])
          Lean.Elab.Tactic.setGoals gs
          Lean.Elab.Tactic.evalTactic (← `(tactic| decide))
          if !(← Lean.Elab.Tactic.getGoals).isEmpty then throwError "unsolved") then return
    for ld in lctx do
      if ld.isImplementationDetail then continue
      let lty ← if ld.type.hasExprMVar then Lean.instantiateMVars ld.type else pure ld.type
      if lty.isAppOfArity ``_root_.MainSecurity.Fits 2 then
        if (← Lean.Elab.Tactic.tryTactic do
          let gs ← g.apply (← Lean.Meta.mkAppOptM ``Computational.Proofs.WordRAM.Compile.MacroWord.Nav.fits_mono #[some wExpr, some target, some lty.appArg!, some ld.toExpr])
          Lean.Elab.Tactic.setGoals gs
          Lean.Elab.Tactic.evalTactic (← `(tactic| pm_omega))
          if !(← Lean.Elab.Tactic.getGoals).isEmpty then throwError "unsolved") then return
    for ld in lctx do
      if ld.isImplementationDetail then continue
      let lty ← if ld.type.hasExprMVar then Lean.instantiateMVars ld.type else pure ld.type
      if lty.isAppOf ``LE.le then
        if (← Lean.Elab.Tactic.tryTactic do
          let gs ← g.apply (← Lean.Meta.mkAppOptM ``Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble.fits_64 #[some wExpr, some target, some ld.toExpr])
          Lean.Elab.Tactic.setGoals gs
          Lean.Elab.Tactic.evalTactic (← `(tactic| pm_omega))
          if !(← Lean.Elab.Tactic.getGoals).isEmpty then throwError "unsolved") then return
  Lean.Elab.Tactic.evalTactic (← `(tactic| pm_omega))

local syntax (name := pmCsymFitsTac) "pm_csym_fits" : tactic

@[local tactic pmCsymFitsTac]
private meta def elabPmCsymFits : Lean.Elab.Tactic.Tactic
  | `(tactic| pm_csym_fits) => pmCsymFitsCore
  | _ => Lean.Elab.throwUnsupportedSyntax

local macro "pm_csym_safe" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    csym_eval [$ls,*]
    try (repeat' with_reducible refine And.intro ?_ ?_)
    all_goals try pm_csym_fits))

local macro "pm_csym_touch" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    csym_eval [$ls,*]
    try (repeat' with_reducible refine And.intro ?_ ?_)
    all_goals try (first | exact True.intro | with_reducible rfl | with_reducible assumption | pm_omega)))

local macro "pm_upd_fast" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| (
    try simp (discharger := csym_dec) only [Function.update_self,
      Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble.upd_add_ne,
      Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble.upd_add_ne0] $(loc)?
    try simp (discharger := pm_omega) only [Function.update_self, Function.update_of_ne] $(loc)?))


open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond
  Fits wordsFor unpackWords natToBits instBitCodecList)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp AtomicSort atomicSig atomicPureOps bits
  drSenderChainT drRecvChainT ghostPartsT GhostStT boolToParty partyToBool ghostJoinEval
  ghostSplitEval ghostStIo)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.LibsignalSession (PublicKey IdentityKey PrivateKey KeyPair ChainKey
  MessageKeyGenerator SenderChain ReceiverChain SessionState GhostState)
open _root_.CryptoGames.HMAC (keyToBytes32)
open _root_.CryptoGames.Ratchet (keyToBytesVec32)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt cellPtr)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append
  wideSum_of_smallP FinW GenW genW_un)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB QFree loopG)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT loopT_succ)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (shift_mask_full shift_mask_full_lt
  shift_one_lt and_two_pow_sub_one)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb rdVal rdVal_lt rdVal_sb
  unpackWords_eq_iff_sb memW memW_other sb_memW_lt sb_memW_field memW_inv)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3
  u4 u5 rdCode wrCode rd_det wr_det Keep copyLoop CopyInv bodyCode bodyG body_det stepCode
  fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.ConvLoop (fixCode frameV frameV_lt
  frameV_testBit_zero frameV_testBit_succ fix_det)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length wordsFor_le_self
  div_lt_wordsFor)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl fl_cons fl_append fl_length
  encode_eq_fl enc8_length wordsFor_eq)
open Computational.Proofs.WordRAM.Compile.InlineDeconvOps (flatMap_encode_deframe)
open Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop (deframe deframe_length dB)
open Computational.Proofs.WordRAM.DslBitCodecProofs (natToBits_length_le encode_nat_length_le)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow InstrTouchedBelow
  InstrsTouchedBelow instrsTouchedBelow_append execs_touchedBelow BlockExitsTouched
  InlineOp.OKT InlineTbl.OKT genTouched_un)
open Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4 (DetBT4 DetBT4Ex iteBlk whileBlk
  forBlk blockAt_iteBlk_parts blockAt_whileBlk_parts blockAt_forBlk_parts
  detBT4_of_detB_touched detBT4_seq detBT4Ex_seq detBT4_ite_true detBT4_ite_false
  detBT4_for detBT4_forK detBT4_for_ex detBT4_param detBT4Ex_vac smallP_whileBlk qfree_whileBlk
  smallP_iteBlk qfree_iteBlk)
open Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec (NoStore AvoidRegs execs_noStore
  execs_avoidRegs SymState SymRegs SymMem SymExpr SafeAllObls TouchAllObls)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (DetTB DetTAt detTAt_intro
  detTB_toDetB detTB_toBlockExitsTouched detTAt_reidx detTAt_straight detTAt_straight_end
  detTAt_const detTAt_ite_true_seq detTAt_ite_false_seq detTAt_rawIte_true
  detTAt_rawIte_false detTAt_step_detTB detTAt_step_detTB_end detTAt_step_detBT4
  detTAt_step_detBT4_end detT_loopInd symExecC csym_reg_keep detTAt_csym detTAt_csym_end
  detTAt_csym_ns detTAt_csym_ns_end upd_add_ne upd_add_ne0)

local notation "RIs" => List (RAMInstr numRegs)
local syntax "clen " term:max " [" term,* "]" : tactic
local macro_rules
  | `(tactic| clen $d [$ls,*]) => do
    let all ← RamSymExec.SymExec.mkSimpArgs (#[d] ++ ls.getElems) #[
      ``List.length_append, ``List.length_cons, ``List.length_nil]
    `(tactic| simp only [$all,*])

theorem gs_loopT_const (C : Nat) : ∀ K, loopT (fun _ => C) K = K * (C + 2) + 1
  | 0 => by simp [loopT]
  | k + 1 => by rw [loopT_succ, gs_loopT_const C k, Nat.succ_mul]; pm_omega

abbrev keepRegs : List (Fin numRegs) := [regFp, regHp, xW, xMask, xD, xP, xA, xS, xE, xB, xF]
private theorem mem_keepRegs {i : Fin numRegs} (hi : i.val < 11) : i ∈ keepRegs := by revert i; decide

theorem csym_reg_of_all {regs : SymRegs numRegs} {rs : List (Fin numRegs)} {c c' : RAMCfg numRegs}
    (hr : c'.data.regs = SymRegs.eval regs c.data)
    (h : rs.all (fun r => !SymRegs.hasReg regs r) = true) {i : Fin numRegs} (hi : i ∈ rs) :
    c'.data.regs i = c.data.regs i := by
  have hnot : SymRegs.hasReg regs i = false := by have := List.all_eq_true.mp h i hi; simpa using this
  rw [hr, SymRegs.eval_of_not_hasReg _ _ _ hnot]

theorem csym_keep {regs : SymRegs numRegs} {c c' : RAMCfg numRegs}
    (hr : c'.data.regs = SymRegs.eval regs c.data)
    (h : keepRegs.all (fun r => !SymRegs.hasReg regs r) = true := by rfl) : Keep c c' :=
  fun _ hi => csym_reg_of_all hr h (mem_keepRegs hi)

theorem csym_keep_ne {regs : SymRegs numRegs} {c c' : RAMCfg numRegs} {r1 : Fin numRegs}
    (hr : c'.data.regs = SymRegs.eval regs c.data) (i : Fin numRegs) (hi : i.val < 11) (hne : i ≠ r1)
    (h : keepRegs.all (fun r => (r == r1) || !SymRegs.hasReg regs r) = true := by rfl) :
    c'.data.regs i = c.data.regs i := by
  have hnot : SymRegs.hasReg regs i = false := by
    have := List.all_eq_true.mp h i (mem_keepRegs hi); simp [hne] at this; exact this
  rw [hr, SymRegs.eval_of_not_hasReg _ _ _ hnot]

theorem csym_keep_ne2 {regs : SymRegs numRegs} {c c' : RAMCfg numRegs} {r1 r2 : Fin numRegs}
    (hr : c'.data.regs = SymRegs.eval regs c.data) (i : Fin numRegs) (hi : i.val < 11) (h1 : i ≠ r1) (h2 : i ≠ r2)
    (h : keepRegs.all (fun r => (r == r1) || (r == r2) || !SymRegs.hasReg regs r) = true := by rfl) :
    c'.data.regs i = c.data.regs i := by
  have hnot : SymRegs.hasReg regs i = false := by
    have := List.all_eq_true.mp h i (mem_keepRegs hi); simp [h1, h2] at this; exact this
  rw [hr, SymRegs.eval_of_not_hasReg _ _ _ hnot]

private meta def mkTbTac (lem : Lean.Ident) (d pre : Lean.Term) (c : Lean.Ident)
    (pat : Lean.TSyntax `rcasesPat) : Lean.MacroM (Lean.TSyntax `tactic) :=
  match pat with
  | `(rcasesPat| $h:ident) =>
    `(tactic| (
      refine $lem $d $pre le_rfl (fun $c $h => ?dCont) ?dO ?dL ?dT
      case' dO => try (first | with_reducible rfl | omega | rfl)
      case' dL => try (first | with_reducible rfl | omega | rfl | decide)
      case' dT => try (first | with_reducible rfl | omega)
      case' dCont => skip))
  | _ =>
    `(tactic| (
      refine $lem $d $pre le_rfl (fun $c _hTB => ?dCont) ?dO ?dL ?dT
      case' dO => try (first | with_reducible rfl | omega | rfl)
      case' dL => try (first | with_reducible rfl | omega | rfl | decide)
      case' dT => try (first | with_reducible rfl | omega)
      case' dCont => rcases _hTB with $pat:rcasesPat))

syntax "tb_step " term:max term:max " => " ident rcasesPat : tactic
syntax "tb_step " term:max term:max " => " "_" rcasesPat : tactic
syntax "tb_end " term:max term:max " => " ident rcasesPat : tactic
syntax "tb_end " term:max term:max " => " "_" rcasesPat : tactic
macro_rules
  | `(tactic| tb_step $d $pre => $c:ident $pat:rcasesPat) => mkTbTac (Lean.mkIdent ``detTAt_step_detTB) d pre c pat
  | `(tactic| tb_step $d $pre => _ $pat:rcasesPat) => mkTbTac (Lean.mkIdent ``detTAt_step_detTB) d pre (Lean.mkIdent `_cTB) pat
  | `(tactic| tb_end $d $pre => $c:ident $pat:rcasesPat) => mkTbTac (Lean.mkIdent ``detTAt_step_detTB_end) d pre c pat
  | `(tactic| tb_end $d $pre => _ $pat:rcasesPat) => mkTbTac (Lean.mkIdent ``detTAt_step_detTB_end) d pre (Lean.mkIdent `_cTB) pat

local macro "gs_safe" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (pm_csym_safe [$ls,*]; all_goals try first
    | exact fits_two_pow_le (by assumption) (by decide)
    | exact fits_two_pow_le (by assumption) (by pm_omega)))
local macro "gs_step" la:term:max hb:term:max "[" ds:Lean.Parser.Tactic.simpLemma,* "]" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" " => " s:ident hq:ident hr:ident hm:ident : tactic =>
  `(tactic| refine detTAt_csym $la $hb (by (try dsimp only [$ds,*]); csym_run) (by gs_safe [$ls,*]) (by pm_csym_touch [$ls,*]) (fun $s $hq $hr $hm => ?_))
local macro "gs_step_ns" la:term:max hb:term:max "[" ds:Lean.Parser.Tactic.simpLemma,* "]" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" " => " s:ident hq:ident hr:ident hm:ident : tactic =>
  `(tactic| refine detTAt_csym_ns $la $hb (by (try dsimp only [$ds,*]); csym_run) (by gs_safe [$ls,*]) (by pm_csym_touch [$ls,*]) (fun $s $hq $hr $hm => ?_))
local macro "gs_end" hb:term:max "[" ds:Lean.Parser.Tactic.simpLemma,* "]" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" " => " s:ident hq:ident hr:ident hm:ident : tactic =>
  `(tactic| refine detTAt_csym_end $hb (by (try dsimp only [$ds,*]); csym_run) (by gs_safe [$ls,*]) (by pm_csym_touch [$ls,*]) (fun $s $hq $hr $hm => ?_)
      (hL := by first | rfl | pm_omega | (simp only [show rdCode.length = 19 from rfl]; pm_omega)))
local macro "gs_end_ns" hb:term:max "[" ds:Lean.Parser.Tactic.simpLemma,* "]" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" " => " s:ident hq:ident hr:ident hm:ident : tactic =>
  `(tactic| refine detTAt_csym_ns_end $hb (by (try dsimp only [$ds,*]); csym_run) (by gs_safe [$ls,*]) (by pm_csym_touch [$ls,*]) (fun $s $hq $hr $hm => ?_)
      (hL := by first | rfl | pm_omega | (simp only [show rdCode.length = 19 from rfl]; pm_omega)))


/-! ## 1. Pure `BitCodec` identities & `Nat` nibble spreading -/

theorem encode_boolToParty (b : Bool) : BitCodec.encode (boolToParty b) = [b] := by
  cases b <;> rfl

theorem encode_privateKey_keyToBytesVec32 (priv : BitVec 256) :
    BitCodec.encode (⟨keyToBytesVec32 priv⟩ : PrivateKey) = BitCodec.encode priv := by
  change (keyToBytes32 priv).flatMap BitCodec.encode = BitCodec.encode priv
  have hlen : (keyToBytes32 priv).length = 32 := by unfold keyToBytes32; rw [List.length_ofFn]
  rw [flatMap_encode_deframe, hlen]
  refine List.ext_getElem (by rw [deframe_length, encode_bv_length]) fun i h1 h2 => ?_
  have hi : i < 256 := by rw [deframe_length] at h1; exact h1
  simp only [deframe, dB, List.getElem_ofFn]
  change _ = (List.ofFn fun j : Fin 256 => priv.getLsbD j.val)[i]'h2
  rw [List.getElem_ofFn]
  have hget : (keyToBytes32 priv).getD (i / 8) 0#8 = priv.extractLsb' (8 * (i / 8)) 8 := by
    simp only [keyToBytes32, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      show i / 8 < 32 by pm_omega, ↓reduceDIte, Option.getD_some]
  rw [hget, BitVec.getLsbD_extractLsb']
  simp [Nat.mod_lt i (by pm_omega : 0 < 8), show 8 * (i / 8) + i % 8 = i by pm_omega]

theorem encodeList_eq_flatMap {α : Type} [BitCodec α] (xs : List α) :
    BitCodec.encode xs = (xs.flatMap fun x => true :: BitCodec.encode x) ++ [false] := by
  change instBitCodecList.encodeList xs = _
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [instBitCodecList.encodeList, List.flatMap_cons, List.cons_append,
      List.append_assoc, ih]

/-- Bit-spread 4 bits `x < 16` into 8 framed bits `[true, b0, true, b1, true, b2, true, b3]`. -/
@[expose] def spread4 (x : Nat) : Nat :=
  let y := (x ||| (x <<< 2)) &&& 51
  let z := (y ||| (y <<< 1)) &&& 85
  (z <<< 1) ||| 85

private theorem spread4_fin_lt (x : Fin 16) : spread4 x.val < 2 ^ 8 := by revert x; decide
theorem spread4_lt {x : Nat} (hx : x < 16) : spread4 x < 2 ^ 8 := spread4_fin_lt ⟨x, hx⟩

private theorem spread4_list_fin (x : Fin 16) :
    List.ofFn (fun t : Fin 8 => (spread4 x.val).testBit t.val) =
      [true, x.val.testBit 0, true, x.val.testBit 1,
       true, x.val.testBit 2, true, x.val.testBit 3] := by revert x; decide

theorem spread4_list {x : Nat} (hx : x < 16) :
    List.ofFn (fun t : Fin 8 => (spread4 x).testBit t.val) =
      [true, x.testBit 0, true, x.testBit 1, true, x.testBit 2, true, x.testBit 3] :=
  spread4_list_fin ⟨x, hx⟩

/-- Framed `[true, b]` bit pairs of `natToBits n` (without `[false, false]` terminator). -/
@[expose] def natBody (n : Nat) : List Bool := (natToBits n).flatMap fun b => [true, b]

theorem encode_nat_eq_natBody (n : Nat) : BitCodec.encode (α := Nat) n = natBody n ++ [false, false] := rfl
theorem natBody_zero : natBody 0 = [] := by simp [natBody, natToBits]

theorem natToBits_pos {n : Nat} (hn : 1 ≤ n) : natToBits n = n.testBit 0 :: natToBits (n / 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by pm_omega : n ≠ 0)
  rw [natToBits]; congr 1; rw [Nat.testBit_zero]

theorem natBody_step1 {n : Nat} (hn : 1 ≤ n) : natBody n = [true, n.testBit 0] ++ natBody (n / 2) := by
  unfold natBody; rw [natToBits_pos hn, List.flatMap_cons]

theorem natBody_step4_ge8 {n : Nat} (hn : 8 ≤ n) :
    natBody n = List.ofFn (fun t : Fin 8 => (spread4 (n % 16)).testBit t.val) ++ natBody (n / 16) := by
  have hbit (k : Nat) (hk : k < 4) : (n / 2 ^ k).testBit 0 = (n % 16).testBit k := by
    rw [show n / 2 ^ k = n >>> k by simp [Nat.shiftRight_eq_div_pow], Nat.testBit_shiftRight,
      show (16 : Nat) = 2 ^ 4 by norm_num, Nat.testBit_mod_two_pow]; simp [hk]
  rw [natBody_step1 (by pm_omega), natBody_step1 (by pm_omega), show n / 2 / 2 = n / 4 by pm_omega,
    natBody_step1 (by pm_omega), show n / 4 / 2 = n / 8 by pm_omega,
    natBody_step1 (by pm_omega), show n / 8 / 2 = n / 16 by pm_omega]
  have b0 := hbit 0 (by pm_omega); have b1 := hbit 1 (by pm_omega)
  have b2 := hbit 2 (by pm_omega); have b3 := hbit 3 (by pm_omega)
  simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one, show (2 : Nat) ^ 2 = 4 from rfl,
    show (2 : Nat) ^ 3 = 8 from rfl] at b0 b1 b2 b3
  rw [b0, b1, b2, b3, spread4_list (Nat.mod_lt n (by pm_omega))]; rfl

/-- Exact 4-bit iteration count of `while ¬ (n < 16): n := n / 16`. -/
@[expose] def k4 (n : Nat) : Nat := ((natToBits n).length - 1) / 4

theorem natToBits_length_pos {n : Nat} (hn : 1 ≤ n) : 1 ≤ (natToBits n).length := by
  rw [natToBits_pos hn, List.length_cons]; pm_omega

private theorem natToBits_length_lt16 {n : Nat} (hn : n < 16) : (natToBits n).length ≤ 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp [natToBits]
  · have h1 := natToBits_length_le n; unfold bits at h1
    have := Nat.log_lt_of_lt_pow (by pm_omega) (show n < 2 ^ 4 by pm_omega); pm_omega

private theorem k4_lt16 {n : Nat} (hn : n < 16) : k4 n = 0 := by
  unfold k4; have := natToBits_length_lt16 hn; pm_omega

private theorem k4_ge16 {n : Nat} (hn : 16 ≤ n) : k4 n = k4 (n / 16) + 1 := by
  have hl : (natToBits n).length = 4 + (natToBits (n / 16)).length := by
    rw [natToBits_pos (by pm_omega), List.length_cons, natToBits_pos (by pm_omega), List.length_cons,
      show n / 2 / 2 = n / 4 by pm_omega, natToBits_pos (by pm_omega), List.length_cons,
      show n / 4 / 2 = n / 8 by pm_omega, natToBits_pos (by pm_omega), List.length_cons,
      show n / 8 / 2 = n / 16 by pm_omega]; pm_omega
  have hp := natToBits_length_pos (n := n / 16) (by pm_omega)
  unfold k4
  rw [hl, show 4 + (natToBits (n / 16)).length - 1 = ((natToBits (n / 16)).length - 1) + 4 by pm_omega,
    Nat.add_div_right _ (by pm_omega)]

private theorem div_pow16_ge16 : ∀ (j n : Nat), j < k4 n → 16 ≤ n / 16 ^ j
  | 0, n, hj => by simp only [Nat.pow_zero, Nat.div_one]; by_contra hlt; have := k4_lt16 (by pm_omega : n < 16); pm_omega
  | j + 1, n, hj => by
    have hn16 : 16 ≤ n := by by_contra hlt; have := k4_lt16 (by pm_omega : n < 16); pm_omega
    rw [k4_ge16 hn16] at hj; rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]; exact div_pow16_ge16 j (n / 16) (by pm_omega)

private theorem div_pow16_lt16 (n : Nat) : n / 16 ^ (k4 n) < 16 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.lt_or_ge n 16 with hlt | hge
    · rwa [k4_lt16 hlt, Nat.pow_zero, Nat.div_one]
    · rw [k4_ge16 hge, Nat.pow_succ', ← Nat.div_div_eq_div_mul]; exact ih (n / 16) (by pm_omega)

theorem div_pow2_pos : ∀ (j m : Nat), j < (natToBits m).length → 1 ≤ m / 2 ^ j
  | 0, 0, hj => by simp [natToBits] at hj
  | 0, m + 1, _ => by simp
  | j + 1, 0, hj => by simp [natToBits] at hj
  | j + 1, m + 1, hj => by
    rw [natToBits_pos (by pm_omega), List.length_cons] at hj; rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
    exact div_pow2_pos j ((m + 1) / 2) (by pm_omega)

theorem div_pow2_zero (m : Nat) : m / 2 ^ (natToBits m).length = 0 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp [natToBits]
    · rw [natToBits_pos hpos, List.length_cons, Nat.pow_succ', ← Nat.div_div_eq_div_mul]; exact ih (m / 2) (by pm_omega)

/-! ## 2. Shared `DetBT4` combinators & bit-primitive lifts -/

section SharedDetBT4

theorem take_succ_flatMap_g {α β : Type} (f : α → List β) :
    ∀ (l : List α) (j : Nat) (hj : j < l.length),
      (l.take (j + 1)).flatMap f = (l.take j).flatMap f ++ f (l[j]'hj)
  | [], _, hj => absurd hj (Nat.not_lt_zero _)
  | _ :: _, 0, _ => by simp
  | _ :: xs, j + 1, hj => by
    simp only [List.take_succ_cons, List.flatMap_cons, List.getElem_cons_succ, List.append_assoc]
    rw [take_succ_flatMap_g f xs j (by simpa using hj)]

theorem take_flatMap_length_le_g {α β : Type} (f : α → List β) (l : List α) (k : Nat) :
    ((l.take k).flatMap f).length ≤ (l.flatMap f).length := by
  conv_rhs => rw [← List.take_append_drop k l, List.flatMap_append, List.length_append]
  pm_omega

theorem loopT_list_g {α : Type} (l : List α) (f g : α → Nat) (hfg : ∀ x, f x + 2 ≤ g x) :
    ∀ K (_hK : K ≤ l.length),
      loopT (fun k => if h : k + 1 ≤ l.length then f (l[l.length - (k + 1)]'(by pm_omega)) else 0) K ≤
        1 + ((l.drop (l.length - K)).map g).sum
  | 0, _ => by simp [loopT]
  | k + 1, hk => by
    have hj : l.length - (k + 1) < l.length := by pm_omega
    have hdrop : l.drop (l.length - (k + 1)) = l[l.length - (k + 1)]'hj :: l.drop (l.length - k) := by
      rw [show l.length - k = (l.length - (k + 1)) + 1 by pm_omega]; exact List.drop_eq_getElem_cons hj
    have ih := loopT_list_g l f g hfg k (by pm_omega)
    have hstep := hfg (l[l.length - (k + 1)]'hj)
    rw [loopT_succ, hdrop, List.map_cons, List.sum_cons]; simp only [hk, ↓reduceDIte]; pm_omega

theorem cellPtr_succ_right (mem : Nat → Nat) :
    ∀ (k p : Nat), cellPtr mem p (k + 1) = mem (cellPtr mem p k + 1)
  | 0, _ => rfl
  | k + 1, p => cellPtr_succ_right mem k (mem (p + 1))

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

/-- `DetBT4` lift of `BitCopy.rd_det` (`19` instrs, touches only `a + S / w` and `a + S / w + 1`). -/
theorem rd_detBT4 {o N B0 : Nat} (hb : BlockAt p o rdCode) (a S : Nat)
    (hw : 16 ≤ w) (hfa : Fits w (a + S / w + 1)) (hfS : Fits w S)
    (hN : 15 ≤ N) (hB : a + S / w + 1 < B0) :
    DetBT4 (spec := spec) w M p o rdCode N
      (fun c => c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧
        c.data.regs xA = a ∧ c.data.regs xS = S ∧ c.data.regs xB = 511)
      (execs rdCode)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧
        c'.data.regs u3 = rdVal w (c.data.mem (a + S / w)) (c.data.mem (a + S / w + 1)) (S % w) 9)
      19 (fun _ => B0) :=
  Templates.SpqrAssemble.rdCode_detBT4 hb a S B0 hw hfa hfS hB (by pm_omega)

/-- `DetBT4` lift of `BitCopy.wr_det` (`14` instrs, touches only `d + P / w` and `d + P / w + 1`). -/
theorem wr_detBT4 {o N B0 : Nat} (hb : BlockAt p o wrCode) (d P g : Nat)
    (hw : 16 ≤ w) (hg : g < 2 ^ 9) (hfd : Fits w (d + P / w + 1)) (hfP : Fits w P)
    (hN : 15 ≤ N) (hB : d + P / w + 1 < B0) :
    DetBT4 (spec := spec) w M p o wrCode N
      (fun c => c.data.regs xW = w ∧ c.data.regs xD = d ∧ c.data.regs xP = P ∧
        c.data.regs u3 = g ∧ c.data.mem (d + P / w) < 2 ^ (P % w))
      (execs wrCode)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = memW w c.data.mem d P g ∧ Keep c c')
      14 (fun _ => B0) :=
  detBT4_of_detB_touched hb (wr_det o hb d P g hw hg hfd hfP)
    (fun _ _ ⟨hW, hD, hP, _, _⟩ => execs_touchedBelow (by
      simp +decide only [wrCode, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
        set_regs, set_mem, Function.update_apply, ite_true, ite_false, true_and, and_true,
        hW, hD, hP]
      exact ⟨by pm_omega, by pm_omega, by pm_omega⟩))
    (by ram_smallp [wrCode]) (by ram_qfree [wrCode])

/-- `DetBT4` lift of `ConvLoop.fix_det` (`5` pure ALU instrs, touches no memory). -/
theorem fix_detBT4 {o N B0 : Nat} (hb : BlockAt p o fixCode) (g : Nat) (hw : 16 ≤ w)
    (hN : 15 ≤ N) :
    DetBT4 (spec := spec) w M p o fixCode N
      (fun c => c.data.regs xB = 511 ∧ c.data.regs u3 = g) (execs fixCode)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧
        c'.data.regs u3 = frameV g) 5 (fun _ => B0) :=
  detBT4_of_detB_touched hb (fix_det o hb g hw)
    (fun _ _ _ => execs_touchedBelow (by
      simp [fixCode, InstrsTouchedBelow, InstrTouchedBelow]))
    (by ram_smallp [fixCode]) (by ram_qfree [fixCode])

/-- `DetBT4` lift of `BitCopy.copyLoop` (`38` instrs, `38 * K + 1` steps). -/
theorem copyLoop_detBT4 {oL N_sm B0 : Nat} (hb : BlockAt p oL (copyLoop oL))
    (a d S0 P0 K : Nat) (m0 : Nat → Nat) (rs : Fin numRegs → Nat) (q0 : Nat)
    (hw : 16 ≤ w) (hfS0 : Fits w (S0 + 9 * K)) (hfa : Fits w (a + (S0 + 9 * K) / w + 1))
    (hfP0 : Fits w (P0 + 9 * K)) (hfd : Fits w (d + (P0 + 9 * K) / w + 1))
    (hsrc : ∀ i, i < S0 + 9 * K → a + i / w < d)
    (hN : 15 ≤ N_sm) (hoN : oL + 38 ≤ N_sm)
    (hBa : a + (S0 + 9 * K) / w + 1 < B0) (hBd : d + (P0 + 9 * K) / w + 1 < B0) :
    DetBT4 (spec := spec) w M p oL (copyLoop oL) N_sm
      (CopyInv w a d S0 P0 K m0 rs q0 K) (loopG oL (oL + bodyCode.length + 2) bodyG K)
      (fun _ c' => CopyInv w a d S0 P0 K m0 rs q0 0 c') (K * 38 + 1) (fun _ => B0) := by
  have hfor : copyLoop oL = forBlk (.eq xS xE) bodyCode oL := rfl
  have hb' : BlockAt p oL (forBlk (.eq xS xE) bodyCode oL) := hb
  obtain ⟨-, hbBody, -⟩ := blockAt_forBlk_parts hb'
  have hBody : ∀ k, DetBT4 (spec := spec) w M p (oL + 1) bodyCode N_sm
      (CopyInv w a d S0 P0 K m0 rs q0 (k + 1)) bodyG
      (fun _ c' => CopyInv w a d S0 P0 K m0 rs q0 k c') 36 (fun _ => B0) := fun k => by
    refine detBT4_of_detB_touched hbBody
      (body_det (oL + 1) hbBody a d S0 P0 K m0 rs q0 k hw hfS0 hfa hfP0 hfd hsrc)
      (fun c _ hc => ?_)
      (by ram_smallp [bodyCode, rdCode, wrCode, stepCode])
      (by ram_qfree [bodyCode, rdCode, wrCode, stepCode])
    obtain ⟨hk, _, hW, _, hA, hD, _, _, hS, hP, _⟩ := hc
    have hdivS : (S0 + 9 * (K - (k + 1))) / w ≤ (S0 + 9 * K) / w :=
      Nat.div_le_div_right (by pm_omega)
    have hdivP : (P0 + 9 * (K - (k + 1))) / w ≤ (P0 + 9 * K) / w :=
      Nat.div_le_div_right (by pm_omega)
    have htbR : InstrsTouchedBelow B0 rdCode c := by
      simp +decide only [rdCode, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
        set_regs, Function.update_apply, ite_true, ite_false, true_and, and_true, hW, hA, hS]; exact ⟨by pm_omega, by pm_omega⟩
    have hRregs := execs_avoidRegs [xW, xD, xP] rdCode c (by decide)
    have htbW : InstrsTouchedBelow B0 wrCode (execs rdCode c) := by
      simp +decide only [wrCode, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
        set_regs, set_mem, Function.update_apply, ite_true, ite_false, true_and, and_true,
        hRregs xW (by decide), hRregs xD (by decide), hRregs xP (by decide), hW, hD, hP]; exact ⟨by pm_omega, by pm_omega, by pm_omega⟩
    have htb : InstrsTouchedBelow B0 bodyCode c := by
      rw [bodyCode, instrsTouchedBelow_append, instrsTouchedBelow_append]
      exact ⟨⟨htbR, htbW⟩, by simp [stepCode, InstrsTouchedBelow, InstrTouchedBelow]⟩
    rw [show bodyG c = execs bodyCode c by simp only [bodyG, bodyCode, Prims.execs_append]]
    exact execs_touchedBelow htb
  exact (detBT4_for (.eq xS xE) (CopyInv w a d S0 P0 K m0 rs q0) (fun _ => B0) hb'
    (by ram_smallp [bodyCode, rdCode, wrCode, stepCode])
    (by ram_qfree [bodyCode, rdCode, wrCode, stepCode]) hoN
    (fun _ _ _ h => h) (fun _ _ => rfl)
    (fun _ _ h => by simp [condHolds, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1])
    (fun _ _ _ h => by have hk := h.1; simp [condHolds, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1]; pm_omega)
    hBody (fun _ _ _ => le_rfl) K).eq_blk hfor.symm

end SharedDetBT4

/-! ## 3. Incremental bit-stream writer (`AppendSt`) & core emitters -/

/-- Incremental state of a packed bit stream being written at `hp + 5` (leaving `hp .. hp + 3` for
loop scratch and `hp + 4` for the final blob header). -/
@[expose] def AppendSt (w fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List Bool)
    (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
  c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xB = 511 ∧
  c.data.regs xD = hp + 5 ∧ c.data.regs xP = bs.length ∧
  (∀ x, x < hp → c.data.mem x = m0 x) ∧
  (∀ i (hi : i < bs.length), sb w c.data.mem (hp + 5) i = bs[i]) ∧
  c.data.mem (hp + 5 + bs.length / w) < 2 ^ (bs.length % w)

theorem appendSt_goto {w fp hp : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs : List Bool}
    {c : RAMCfg numRegs} (pc' : Nat) (h : AppendSt w fp hp m0 q0 bs c) :
    AppendSt w fp hp m0 q0 bs (goto c pc') := h

private theorem AppendSt.fp {w fp hp : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs : List Bool}
    {c : RAMCfg numRegs} (h : AppendSt w fp hp m0 q0 bs c) : c.data.regs regFp = fp := h.2.1
private theorem AppendSt.hp {w fp hp : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs : List Bool}
    {c : RAMCfg numRegs} (h : AppendSt w fp hp m0 q0 bs c) : c.data.regs regHp = hp := h.2.2.1
private theorem AppendSt.low {w fp hp : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs : List Bool}
    {c : RAMCfg numRegs} (h : AppendSt w fp hp m0 q0 bs c) : ∀ x, x < hp → c.data.mem x = m0 x :=
  h.2.2.2.2.2.2.2.2.1

private abbrev appRegs : List (Fin numRegs) := [regFp, regHp, xW, xMask, xB, xD, xP]

private theorem appendSt_frame {w fp hp : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs : List Bool}
    {c c' : RAMCfg numRegs} (h : AppendSt w fp hp m0 q0 bs c)
    (hq : c'.queries = c.queries)
    (hF : c'.data.regs regFp = c.data.regs regFp) (hH : c'.data.regs regHp = c.data.regs regHp)
    (hW : c'.data.regs xW = c.data.regs xW) (hM : c'.data.regs xMask = c.data.regs xMask)
    (hB : c'.data.regs xB = c.data.regs xB) (hD : c'.data.regs xD = c.data.regs xD)
    (hP : c'.data.regs xP = c.data.regs xP)
    (hm : ∀ a, a < hp ∨ hp + 5 ≤ a → c'.data.mem a = c.data.mem a) :
    AppendSt w fp hp m0 q0 bs c' := by
  obtain ⟨hq0, hF0, hH0, hW0, hM0, hB0, hD0, hP0, hlow, hbits, hinv⟩ := h
  refine ⟨hq.trans hq0, hF.trans hF0, hH.trans hH0, hW.trans hW0, hM.trans hM0, hB.trans hB0,
    hD.trans hD0, hP.trans hP0, fun x hx => (hm x (Or.inl hx)).trans (hlow x hx),
    fun i hi => by unfold sb; rw [hm _ (Or.inr (Nat.le_add_right _ _))]; exact hbits i hi,
    by rw [hm _ (Or.inr (Nat.le_add_right _ _))]; exact hinv⟩

private theorem appendSt_sym {w fp hp : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs : List Bool}
    {regs : SymRegs numRegs} {c c' : RAMCfg numRegs} (h : AppendSt w fp hp m0 q0 bs c)
    (hq : c'.queries = c.queries) (hr : c'.data.regs = SymRegs.eval regs c.data)
    (hm : ∀ a, a < hp ∨ hp + 5 ≤ a → c'.data.mem a = c.data.mem a)
    (hk : appRegs.all (fun r => !SymRegs.hasReg regs r) = true := by rfl) :
    AppendSt w fp hp m0 q0 bs c' :=
  appendSt_frame h hq (csym_reg_of_all hr hk (by decide)) (csym_reg_of_all hr hk (by decide))
    (csym_reg_of_all hr hk (by decide)) (csym_reg_of_all hr hk (by decide))
    (csym_reg_of_all hr hk (by decide)) (csym_reg_of_all hr hk (by decide))
    (csym_reg_of_all hr hk (by decide)) hm

private theorem appendSt_sym_ns {w fp hp : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs : List Bool}
    {regs : SymRegs numRegs} {c c' : RAMCfg numRegs} (h : AppendSt w fp hp m0 q0 bs c)
    (hq : c'.queries = c.queries) (hr : c'.data.regs = SymRegs.eval regs c.data)
    (hm : c'.data.mem = c.data.mem)
    (hk : appRegs.all (fun r => !SymRegs.hasReg regs r) = true := by rfl) :
    AppendSt w fp hp m0 q0 bs c' :=
  appendSt_sym h hq hr (fun _ _ => congrFun hm _) hk

private theorem appendSt_of_keep {w fp hp : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs : List Bool}
    {c c' : RAMCfg numRegs} {rExcl : Fin numRegs}
    (h : AppendSt w fp hp m0 q0 bs c) (hq : c'.queries = c.queries)
    (hm : c'.data.mem = c.data.mem) (hex : rExcl ∉ appRegs)
    (hk : ∀ i : Fin numRegs, i.val < 11 → i ≠ rExcl → c'.data.regs i = c.data.regs i) :
    AppendSt w fp hp m0 q0 bs c' := by
  have hr : ∀ r ∈ appRegs, c'.data.regs r = c.data.regs r := fun r hr =>
    hk r (by simp only [appRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (fun e => hex (e ▸ hr))
  exact appendSt_frame h hq (hr regFp (by decide)) (hr regHp (by decide)) (hr xW (by decide))
    (hr xMask (by decide)) (hr xB (by decide)) (hr xD (by decide)) (hr xP (by decide))
    (fun _ _ => congrFun hm _)

private def StreamFits (w hp L : Nat) : Prop := Fits w L ∧ Fits w (hp + 6 + L)

private structure JoinCtx (w : Nat) where
  fp : Nat
  hp : Nat
  hb_base : Nat
  L : Nat
  B0 : Nat
  m0 : Nat → Nat
  q0 : Nat
  hw : 16 ≤ w
  hSF : StreamFits w hp L
  hB : hp + 6 + L < B0

private abbrev JoinCtx.app {w : Nat} (J : JoinCtx w) (bs : List Bool) : RAMCfg numRegs → Prop :=
  AppendSt w J.fp J.hp J.m0 J.q0 bs
private theorem JoinCtx.hLen {w a : Nat} (J : JoinCtx w) (h : a ≤ J.L) : Fits w a :=
  fits_mono J.hSF.1 h
private theorem JoinCtx.hAddr {w a : Nat} (J : JoinCtx w) (h : a ≤ J.L) : Fits w (J.hp + 5 + a / w + 1) :=
  fits_mono J.hSF.2 (by have := Nat.div_le_self a w; pm_omega)
private theorem JoinCtx.hB0 {w a : Nat} (J : JoinCtx w) (h : a ≤ J.L) : J.hp + 5 + a / w + 1 < J.B0 := by
  have := Nat.div_le_self a w; have := J.hB; pm_omega
private theorem JoinCtx.hfh {w a : Nat} (J : JoinCtx w) (h : a ≤ J.hp + 6 + J.L) : Fits w a :=
  fits_mono J.hSF.2 h

private abbrev JDet {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} (J : JoinCtx w) (o L : Nat)
    (Pre : RAMCfg numRegs → Prop) (Post : RAMCfg numRegs → RAMCfg numRegs → Prop) (t : Nat) : Prop :=
  DetTB (spec := spec) w M p o L Pre Post t (fun _ => J.B0)

section Emitters

/-- Stream setup (13 instructions, 0 wide bits). -/
@[expose] def appendSetupCode (w : Nat) : List (RAMInstr numRegs) :=
  [.const u1 5, .bin .add xD regHp u1, .const xP 0, .store xD xP, .const u1 1, .const xW w,
   .bin .sub xMask xW u1, .bin .shiftLeft u2 u1 xMask, .bin .sub xMask u2 u1,
   .bin .add xMask u2 xMask, .const xB 9, .bin .shiftLeft xB u1 xB, .bin .sub xB xB u1]

/-- Stream finisher (12 instructions, 0 wide bits). -/
@[expose] def appendFinCode (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u1 4, .bin .add u2 regHp u1, .store u2 xP, .const u1 1, .bin .sub u3 xP u1,
   .bin .div u3 u3 xW, .const u4 dst, .bin .add u4 regFp u4, .store u4 u2,
   .const u1 6, .bin .add regHp regHp u1, .bin .add regHp regHp u3]

/-- Append `k`-bit field in `u3` (`1 ≤ k ≤ 9`) and step `xP += k` (16 instructions). -/
@[expose] def emitFieldCode (k : Nat) : List (RAMInstr numRegs) :=
  wrCode ++ ([.const u5 k, .bin .add xP xP u5] : RIs)

@[expose] def emitFalseCode : List (RAMInstr numRegs) := .const u3 0 :: emitFieldCode 1
@[expose] def emitTrueCode  : List (RAMInstr numRegs) := .const u3 1 :: emitFieldCode 1
@[expose] def emitZero2Code : List (RAMInstr numRegs) := .const u3 0 :: emitFieldCode 2

@[simp] theorem appendSetupCode_length (w : Nat) : (appendSetupCode w).length = 13 := rfl
@[simp] theorem appendFinCode_length (dst : Nat) : (appendFinCode dst).length = 12 := rfl
@[simp] theorem emitFieldCode_length (k : Nat) : (emitFieldCode k).length = 16 := rfl
@[simp] theorem emitFalseCode_length : emitFalseCode.length = 17 := rfl
@[simp] theorem emitTrueCode_length  : emitTrueCode.length = 17 := rfl
@[simp] theorem emitZero2Code_length : emitZero2Code.length = 17 := rfl

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private theorem appendSetup_detTB {o : Nat} (J : JoinCtx w) (hb : BlockAt p o (appendSetupCode w)) :
    JDet (spec := spec) (M := M) (p := p) J o 13
      (fun c => c.queries = J.q0 ∧ c.data.regs regFp = J.fp ∧ c.data.regs regHp = J.hp ∧ c.data.mem = J.m0)
      (fun _ c' => J.app [] c') 13 := by
  have hw := J.hw; have hB := J.hB; have ⟨_, hFH⟩ := J.hSF; have hw1 : 1 ≤ w := by pm_omega
  have hsh : Fits w (1 <<< (w - 1)) := shift_one_lt (w := w) (r := w - 1) (by pm_omega)
  have hsh1 : Fits w (1 <<< (w - 1) - 1) := fits_mono hsh (Nat.sub_le _ 1)
  have hmf : Fits w (1 <<< (w - 1) + (1 <<< (w - 1) - 1)) := shift_mask_full_lt hw1
  have hfw : Fits w w := Nat.lt_two_pow_self
  refine detTAt_intro fun c ⟨hq0, hfp0, hhp0, hm0⟩ => ?_
  gs_end hb [appendSetupCode] [hhp0] => c' hq hr hm
  csym_eval [hhp0, hm0] at hm
  refine ⟨hq.trans hq0, (csym_reg_keep hr regFp).trans hfp0, (csym_reg_keep hr regHp).trans hhp0,
    by csym_reg hr [], by csym_reg hr []; exact shift_mask_full hw1, by csym_reg hr []; decide,
    by csym_reg hr [hhp0], by csym_reg hr []; rfl,
    fun x hx => by rw [hm, Function.update_of_ne (by pm_omega)], fun _ hi => by simp at hi, by rw [hm]; simp⟩

private theorem appendFin_detTB {o dst : Nat} (J : JoinCtx w) (hb : BlockAt p o (appendFinCode dst))
    (bs : List Bool) (hL : 1 ≤ bs.length) (hLle : bs.length ≤ J.L)
    (hbh : J.hb_base ≤ J.hp) (hfp_lt : J.fp + dst < J.hp) :
    JDet (spec := spec) (M := M) (p := p) J o 12 (J.app bs)
      (fun _ c' => c'.queries = J.q0 ∧ c'.data.regs regFp = J.fp ∧
        c'.data.regs regHp = J.hp + 5 + wordsFor w bs.length ∧
        (∀ a, a < J.hp → a ≠ J.fp + dst → c'.data.mem a = J.m0 a) ∧
        0 < J.hp + 4 ∧ Fits w bs.length ∧
        BlobAt w c'.data.mem J.hb_base (c'.data.regs regHp) (J.hp + 4) bs ∧
        c'.data.mem (J.fp + dst) = J.hp + 4) 12 := by
  have hw := J.hw; have hB := J.hB; have ⟨hFL, hFH⟩ := J.hSF; have hw0 : 0 < w := by pm_omega
  have hdiv : (bs.length - 1) / w ≤ bs.length - 1 := Nat.div_le_self _ _
  refine detTAt_intro fun c hApp => ?_
  have hfp := hApp.fp; have hhp := hApp.hp; have hW := hApp.2.2.2.1; have hP := hApp.2.2.2.2.2.2.2.1
  gs_end hb [appendFinCode] [hfp, hhp, hW, hP] => c' hq hr hm
  csym_eval [hfp, hhp, hP] at hm
  have hHp' : c'.data.regs regHp = J.hp + 5 + wordsFor w bs.length := by
    have h1 : c'.data.regs regHp = J.hp + 6 + (bs.length - 1) / w := by csym_reg hr [hhp, hW, hP]
    rw [h1, wordsFor_eq hw0 hL]; generalize (bs.length - 1) / w = q; pm_omega
  refine ⟨hq.trans hApp.1, (csym_reg_keep hr regFp).trans hfp, hHp', fun a ha hne => by
      rw [hm, Function.update_of_ne hne, Function.update_of_ne (by pm_omega)]; exact hApp.low a ha,
    by pm_omega, J.hLen hLle, ⟨by rw [hm, Function.update_of_ne (by pm_omega), Function.update_self],
      by pm_omega, by rw [hHp'], ?_⟩, by rw [hm, Function.update_self]⟩
  rw [unpackWords_eq_iff_sb hw0]; intro i hi; unfold sb
  rw [hm, Function.update_of_ne (by generalize i / w = q; pm_omega),
    Function.update_of_ne (by generalize i / w = q; pm_omega)]
  exact hApp.2.2.2.2.2.2.2.2.2.1 i hi

private theorem emitField_detTB {o k : Nat} (J : JoinCtx w) (hb : BlockAt p o (emitFieldCode k))
    (g : Nat) (bs chunk : List Bool) (hk1 : 1 ≤ k) (hk9 : k ≤ 9) (hg : g < 2 ^ k)
    (hchunk_len : chunk.length = k)
    (hchunk_bits : ∀ t (ht : t < k), g.testBit t = chunk[t]'(by pm_omega))
    (hL : bs.length + k ≤ J.L) :
    JDet (spec := spec) (M := M) (p := p) J o 16
      (fun c => J.app bs c ∧ c.data.regs u3 = g)
      (fun c c' => J.app (bs ++ chunk) c' ∧
        (∀ x, x < J.hp + 5 → c'.data.mem x = c.data.mem x) ∧
        (∀ i : Fin numRegs, i.val < 11 → i ≠ xP → c'.data.regs i = c.data.regs i)) 16 := by
  have hw := J.hw; have ⟨hFL, _⟩ := J.hSF; have hw0 : 0 < w := by pm_omega
  have hg9 : g < 2 ^ 9 := lt_of_lt_of_le hg (Nat.pow_le_pow_right (by norm_num) hk9)
  have hbS : BlockAt p (o + 14) [.const u5 k, .bin .add xP xP u5] := by simpa [emitFieldCode] using hb.right
  refine detTAt_intro fun c ⟨hApp, hu3⟩ => ?_
  obtain ⟨hq0, hF, hH, hW', hM', hB', hD', hP', hlow, hbits, hinv⟩ := hApp
  refine detTAt_step_detBT4 (wr_detBT4 (spec := spec) (M := M) (N := 15) (B0 := J.B0) hb.left (J.hp + 5)
      bs.length g hw hg9 (J.hAddr (by pm_omega)) (J.hLen (by pm_omega)) le_rfl (J.hB0 (by pm_omega)))
    ⟨hW', hD', hP', hu3, hinv⟩ le_rfl (fun c1 ⟨hq1, hm1, hk1'⟩ => ?_) rfl (by decide) (by decide)
  have hP1 : c1.data.regs xP = bs.length := (hk1' xP (by decide)).trans hP'
  have _ : wrCode.length = 14 := rfl
  gs_end_ns hbS [] [hP1] => c2 hq2 hr2 hm2
  have hregs : ∀ i : Fin numRegs, i.val < 11 → i ≠ xP → c2.data.regs i = c.data.regs i :=
    fun i hi hne => (csym_keep_ne hr2 i hi hne).trans (hk1' i hi)
  have hmem : c2.data.mem = memW w c.data.mem (J.hp + 5) bs.length g := hm2.trans hm1
  have hlt5 : ∀ x, x < J.hp + 5 → memW w c.data.mem (J.hp + 5) bs.length g x = c.data.mem x :=
    fun x hx => memW_other _ _ _ _ _ (by generalize bs.length / w = q; pm_omega) (by generalize bs.length / w = q; pm_omega)
  have hr (r : Fin numRegs) (h1 : r.val < 11 := by decide) (h2 : r ≠ xP := by decide) := hregs r h1 h2
  refine ⟨⟨by rw [hq2, hq1, hq0], (hr regFp).trans hF, (hr regHp).trans hH, (hr xW).trans hW',
    (hr xMask).trans hM', (hr xB).trans hB', (hr xD).trans hD',
    by csym_reg hr2 [hP1]; rw [List.length_append, hchunk_len],
    fun x hx => by rw [hmem, hlt5 x (by pm_omega)]; exact hlow x hx, fun i hi => ?_,
    by rw [hmem, List.length_append, hchunk_len]; exact memW_inv hw0 c.data.mem (J.hp + 5) bs.length g k (by pm_omega) hg hinv⟩,
    fun x hx => by rw [hmem, hlt5 x hx], hregs⟩
  rw [hmem]
  by_cases hlt : i < bs.length
  · rw [sb_memW_lt hw0 _ _ _ _ _ hlt, hbits i hlt, List.getElem_append_left hlt]
  · obtain ⟨t, rfl⟩ : ∃ t, i = bs.length + t := ⟨i - bs.length, by pm_omega⟩
    have ht : t < k := by rw [List.length_append, hchunk_len] at hi; pm_omega
    rw [sb_memW_field hw0 _ _ _ _ _ (by pm_omega) hinv, hchunk_bits t ht, List.getElem_append_right (by pm_omega)]; simp

private abbrev EmitPost (J : JoinCtx w) (bs chunk : List Bool) (c c' : RAMCfg numRegs) : Prop :=
  J.app (bs ++ chunk) c' ∧ (∀ x, x < J.hp + 5 → c'.data.mem x = c.data.mem x) ∧
    ∀ i : Fin numRegs, i.val < 11 → i ≠ xP → c'.data.regs i = c.data.regs i

private theorem emitConstField_detTB {o g k : Nat} (J : JoinCtx w)
    (hb : BlockAt p o (.const u3 g :: emitFieldCode k)) (bs chunk : List Bool)
    (hk1 : 1 ≤ k) (hk9 : k ≤ 9) (hg : g < 2 ^ k) (hchunk_len : chunk.length = k)
    (hchunk_bits : ∀ t (ht : t < k), g.testBit t = chunk[t]'(by pm_omega)) (hL : bs.length + k ≤ J.L) :
    JDet (spec := spec) (M := M) (p := p) J o 17 (J.app bs) (EmitPost J bs chunk) 17 := by
  have hb' : BlockAt p o (([.const u3 g] : RIs) ++ emitFieldCode k) := hb
  have hfg : Fits w g := fits_two_pow_le J.hw (lt_of_lt_of_le hg (Nat.pow_le_pow_right (by decide) (by pm_omega)))
  refine detTAt_intro fun c hApp => ?_
  gs_step_ns 1 hb'.left [] [] => c1 hq1 hr1 hm1
  have hk1' : Keep c c1 := csym_keep hr1
  tb_end (emitField_detTB (spec := spec) (M := M) J hb'.right g bs chunk hk1 hk9 hg hchunk_len hchunk_bits hL)
    ⟨appendSt_sym_ns hApp hq1 hr1 hm1, by csym_reg hr1 []⟩ => c2 ⟨hA2, hm2, hk2⟩
  exact ⟨hA2, fun x hx => (hm2 x hx).trans (congrFun hm1 x), fun i hi hne => (hk2 i hi hne).trans (hk1' i hi)⟩

private theorem JoinCtx.emitFalse {o : Nat} (J : JoinCtx w) (hb : BlockAt p o emitFalseCode)
    (bs : List Bool) (hL : bs.length + 1 ≤ J.L) : JDet (spec := spec) (M := M) (p := p) J o 17 (J.app bs) (EmitPost J bs [false]) 17 :=
  emitConstField_detTB J hb bs [false] le_rfl (by pm_omega) (by norm_num) rfl (fun t ht => by obtain rfl : t = 0 := (by pm_omega); rfl) hL

private theorem JoinCtx.emitTrue {o : Nat} (J : JoinCtx w) (hb : BlockAt p o emitTrueCode)
    (bs : List Bool) (hL : bs.length + 1 ≤ J.L) : JDet (spec := spec) (M := M) (p := p) J o 17 (J.app bs) (EmitPost J bs [true]) 17 :=
  emitConstField_detTB J hb bs [true] le_rfl (by pm_omega) (by norm_num) rfl (fun t ht => by obtain rfl : t = 0 := (by pm_omega); rfl) hL

private theorem JoinCtx.emitZero2 {o : Nat} (J : JoinCtx w) (hb : BlockAt p o emitZero2Code)
    (bs : List Bool) (hL : bs.length + 2 ≤ J.L) : JDet (spec := spec) (M := M) (p := p) J o 17 (J.app bs) (EmitPost J bs [false, false]) 17 :=
  emitConstField_detTB J hb bs [false, false] (by pm_omega) (by pm_omega) (by norm_num) rfl
    (fun t ht => by rcases (show t = 0 ∨ t = 1 by pm_omega) with rfl | rfl <;> rfl) hL

/-! ## 4. Loop emitters (`rawSegLoop`, `convSegLoop`, `emitBytesCode`, `emitNatCode`) -/

@[expose] def mask8Code : List (RAMInstr numRegs) :=
  [.const u4 1, .bin .shiftRight u5 xB u4, .bin .and u3 u3 u5]
@[expose] def stepS8Code : List (RAMInstr numRegs) := [.const u5 8, .bin .add xS xS u5]
@[expose] def rawBodyCode : List (RAMInstr numRegs) :=
  rdCode ++ mask8Code ++ emitFieldCode 8 ++ stepS8Code
@[expose] def rawSegLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xS xE) (oL + 42) :: rawBodyCode ++ ([.jump oL] : RIs)

@[expose] def emitRawBlobCode (shift o : Nat) : List (RAMInstr numRegs) :=
  ([.const u4 1, .bin .add xA u1 u4, .const xS 0, .const u5 shift, .bin .shiftLeft xE u4 u5] : RIs) ++
    rawSegLoop (o + 5)

@[expose] def convBodyCode : List (RAMInstr numRegs) :=
  rdCode ++ fixCode ++ emitFieldCode 9 ++ stepS8Code
@[expose] def convSegLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xS xE) (oL + 44) :: convBodyCode ++ ([.jump oL] : RIs)

@[expose] def emitFramedBv256Code (o : Nat) : List (RAMInstr numRegs) :=
  ([.const u4 1, .bin .add xA u1 u4, .const xS 0, .const u5 8, .bin .shiftLeft xE u4 u5] : RIs) ++
    convSegLoop (o + 5) ++ emitFalseCode

@[expose] def emitBytesCode (o : Nat) : List (RAMInstr numRegs) :=
  ([.load u2 u1, .const u4 1, .bin .sub xE u2 u4, .bin .add xA u1 u4, .const xS 0] : RIs) ++
    copyLoop (o + 5) ++ emitFalseCode

@[expose] def natSetupCode : List (RAMInstr numRegs) :=
  [.const xA 3, .const u4 4, .bin .shiftLeft u5 xA u4, .bin .or xA u5 xA,
   .const xS 5, .bin .shiftLeft u5 xS u4, .bin .or xS u5 xS,
   .const u5 1, .bin .shiftLeft xE u5 u4]

@[expose] def nat4StepCode : List (RAMInstr numRegs) :=
  [.const u4 15, .bin .and u3 xF u4,
   .const u4 2, .bin .shiftLeft u5 u3 u4, .bin .or u3 u3 u5, .bin .and u3 u3 xA,
   .const u4 1, .bin .shiftLeft u5 u3 u4, .bin .or u3 u3 u5, .bin .and u3 u3 xS,
   .bin .shiftLeft u3 u3 u4, .bin .or u3 u3 xS, .const u4 4, .bin .shiftRight xF xF u4]

@[expose] def nat4BodyCode : List (RAMInstr numRegs) := nat4StepCode ++ emitFieldCode 8
@[expose] def nat4Loop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.lt xF xE) (oL + 32) :: nat4BodyCode ++ ([.jump oL] : RIs)

@[expose] def nat1StepCode : List (RAMInstr numRegs) :=
  [.const u4 1, .bin .and u3 xF u4, .bin .shiftLeft u3 u3 u4, .bin .or u3 u3 u4,
   .bin .shiftRight xF xF u4]

@[expose] def nat1BodyCode : List (RAMInstr numRegs) := nat1StepCode ++ emitFieldCode 2
@[expose] def nat1Loop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xF xE) (oL + 23) :: nat1BodyCode ++ ([.jump oL] : RIs)

@[expose] def emitNatCode (o : Nat) : List (RAMInstr numRegs) :=
  natSetupCode ++ nat4Loop (o + 9) ++ ([.const xE 0] : RIs) ++ nat1Loop (o + 42) ++ emitZero2Code

@[simp] theorem mask8Code_length : mask8Code.length = 3 := rfl
@[simp] theorem stepS8Code_length : stepS8Code.length = 2 := rfl
@[simp] theorem rawBodyCode_length : rawBodyCode.length = 40 := rfl
@[simp] theorem rawSegLoop_length (oL : Nat) : (rawSegLoop oL).length = 42 := rfl
theorem emitRawBlobCode_length (shift o : Nat) : (emitRawBlobCode shift o).length = 47 := rfl
theorem convBodyCode_length : convBodyCode.length = 42 := rfl
theorem convSegLoop_length (oL : Nat) : (convSegLoop oL).length = 44 := rfl
theorem emitFramedBv256Code_length (o : Nat) : (emitFramedBv256Code o).length = 66 := rfl
theorem emitBytesCode_length (o : Nat) : (emitBytesCode o).length = 60 := rfl
@[simp] theorem natSetupCode_length : natSetupCode.length = 9 := rfl
@[simp] theorem nat4StepCode_length : nat4StepCode.length = 14 := rfl
@[simp] theorem nat4BodyCode_length : nat4BodyCode.length = 30 := rfl
@[simp] theorem nat4Loop_length (oL : Nat) : (nat4Loop oL).length = 32 := rfl
@[simp] theorem nat1StepCode_length : nat1StepCode.length = 5 := rfl
@[simp] theorem nat1BodyCode_length : nat1BodyCode.length = 21 := rfl
@[simp] theorem nat1Loop_length (oL : Nat) : (nat1Loop oL).length = 23 := rfl
@[simp] theorem emitNatCode_length (o : Nat) : (emitNatCode o).length = 82 := rfl

private theorem segLoop_detTB {oL kF K a : Nat} {m_init : Nat → Nat}
    {bs0 : List Bool} {cT : List (RAMInstr numRegs)} {seg : Nat → List Bool} {valF : Nat → Nat}
    (J : JoinCtx w)
    (hb : BlockAt p oL (forBlk (.eq xS xE) (rdCode ++ cT ++ emitFieldCode kF ++ stepS8Code) oL))
    (hk1 : 1 ≤ kF) (hk9 : kF ≤ 9) (hsrc_hp : a + wordsFor w (8 * K) ≤ J.hp)
    (hfS0 : Fits w (8 * K)) (hL : bs0.length + kF * K ≤ J.L)
    (hseg_len : ∀ j ≤ K, (seg j).length = kF * j)
    (hT : ∀ (m : Nat → Nat) (j : Nat), j < K → (∀ x, x < J.hp → m x = J.m0 x) →
      let g := rdVal w (m (a + (8 * j) / w)) (m (a + (8 * j) / w + 1)) ((8 * j) % w) 9
      JDet (spec := spec) (M := M) (p := p) J (oL + 1 + 19) cT.length
        (fun c => c.data.regs xB = 511 ∧ c.data.regs u3 = g)
        (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧
          c'.data.regs u3 = valF g) cT.length ∧
      valF g < 2 ^ kF ∧
      ∃ chunk : List Bool, ∃ hcl : chunk.length = kF, seg (j + 1) = seg j ++ chunk ∧
        ∀ t (ht : t < kF), (valF g).testBit t = chunk[t]'(hcl ▸ ht)) :
    let Inv (k : Nat) (c : RAMCfg numRegs) : Prop :=
      k ≤ K ∧ J.app (bs0 ++ seg (K - k)) c ∧
      c.data.regs xA = a ∧ c.data.regs xS = 8 * (K - k) ∧ c.data.regs xE = 8 * K ∧
      (∀ x, x < J.hp + 5 → c.data.mem x = m_init x)
    JDet (spec := spec) (M := M) (p := p) J oL (19 + cT.length + 16 + 2 + 2)
      (Inv K) (fun _ c' => Inv 0 c') (K * (19 + cT.length + 16 + 2 + 2) + 1) := by
  intro Inv; have hw := J.hw; have hB := J.hB; have hw0 : 0 < w := by pm_omega
  obtain ⟨hbr, hbody, hjmp⟩ := blockAt_forBlk_parts hb
  have hbl : (rdCode ++ cT ++ emitFieldCode kF ++ stepS8Code).length = 19 + cT.length + 16 + 2 := by simp [List.length_append]; pm_omega
  rw [hbl] at hbr hjmp
  have hStep : ∀ k, JDet (spec := spec) (M := M) (p := p) J (oL + 1) (19 + cT.length + 16 + 2)
      (Inv (k + 1)) (fun _ c' => Inv k c') (19 + cT.length + 16 + 2) := fun k => by
    refine detTAt_intro fun c ⟨hk, hA, hAr, hSr, hEr, hminit⟩ => ?_
    let j := K - (k + 1); let S := 8 * j; let bs_cur := bs0 ++ seg j
    have hdiv_lt : S / w < wordsFor w (8 * K) := div_lt_wordsFor hw0 (by pm_omega)
    have hbs_len : bs_cur.length = bs0.length + kF * j := by simp [bs_cur, hseg_len j (by pm_omega)]
    have ⟨hTd, hvlt, chunk, hclen, hsegS, hcbits⟩ := hT c.data.mem j (by pm_omega) hA.low
    have hkj : kF * j + kF ≤ kF * K := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left kF (by pm_omega)
    have _ : rdCode.length = 19 := rfl
    refine detTAt_step_detBT4 (rd_detBT4 (spec := spec) (M := M) (N := 15) (B0 := J.B0)
        hbody.left.left.left a S hw (J.hfh (by pm_omega)) (fits_mono hfS0 (by pm_omega)) le_rfl (by pm_omega))
      ⟨hA.2.2.2.1, hA.2.2.2.2.1, hAr, hSr, hA.2.2.2.2.2.1⟩ le_rfl
      (fun c1 ⟨hq1, hm1, hk1', hu3⟩ => ?_) rfl (by pm_omega) (by pm_omega)
    tb_step hTd ⟨(hk1' xB (by decide)).trans hA.2.2.2.2.2.1, hu3⟩ => c2 ⟨hq2, hm2, hk2', hu3'⟩
    have hk12 : Keep c c2 := fun i hi => (hk2' i hi).trans (hk1' i hi)
    have hA2 : J.app bs_cur c2 := appendSt_of_keep hA (hq2.trans hq1) (hm2.trans hm1) (rExcl := xF) (by decide) (fun i hi _ => hk12 i hi)
    have hbE : BlockAt p (oL + 1 + 19 + cT.length) (emitFieldCode kF) := by
      simpa [List.length_append, Nat.add_assoc, show 1 + (19 + cT.length) = 20 + cT.length by pm_omega] using hbody.left.right
    tb_step (emitField_detTB (spec := spec) (M := M) J hbE _ bs_cur chunk hk1 hk9 hvlt hclen hcbits (by pm_omega))
      ⟨hA2, hu3'⟩ => c3 ⟨hA3, hm3, hk3'⟩
    have hS3 : c3.data.regs xS = S := (hk3' xS (by decide) (by decide)).trans ((hk12 xS (by decide)).trans hSr)
    have hbS8 : BlockAt p (oL + 1 + 19 + cT.length + 16) stepS8Code := by
      simpa [List.length_append, Nat.add_assoc, show 1 + (19 + (cT.length + 16)) = 36 + cT.length by pm_omega,
        show 20 + cT.length + 16 = 36 + cT.length by pm_omega] using hbody.right
    gs_end_ns hbS8 [stepS8Code] [hS3] => c4 hq4 hr4 hm4
    have hkAll (r : Fin numRegs) (h1 : r.val < 11 := by decide) (h2 : r ≠ xS := by decide) (h3 : r ≠ xP := by decide) :
        c4.data.regs r = c.data.regs r := (csym_keep_ne hr4 r h1 h2).trans ((hk3' r h1 h3).trans (hk12 r h1))
    refine ⟨by pm_omega, ?_, (hkAll xA).trans hAr, by csym_reg hr4 [hS3]; pm_omega, (hkAll xE).trans hEr,
      fun x hx => by rw [hm4, hm3 x hx, hm2, hm1]; exact hminit x hx⟩
    rw [show K - k = j + 1 by pm_omega, hsegS, ← List.append_assoc]
    exact appendSt_sym_ns hA3 hq4 hr4 hm4
  have hLoop := detT_loopInd (fun _ => 19 + cT.length + 16 + 2) (.eq xS xE) Inv hbr hjmp
    (fun _ _ _ hI => ⟨hI.1, appendSt_goto _ hI.2.1, hI.2.2⟩)
    (fun _ _ ⟨_, _, _, hS, hE, _⟩ => by simp [condHolds, hS, hE])
    (fun _ _ _ ⟨hk, _, _, hS, hE, _⟩ => by simp [condHolds, hS, hE]; pm_omega) hStep K
  rwa [gs_loopT_const] at hLoop

private theorem JoinCtx.emitRaw {shift o : Nat} (J : JoinCtx w) (hb : BlockAt p o (emitRawBlobCode shift o))
    (ptr K : Nat) (bs0 blob_bs : List Bool) (hshift : shift ≤ 8) (h8K : 1 <<< shift = 8 * K)
    (hblob_len : blob_bs.length = 8 * K) (hblob : BlobAt w J.m0 J.hb_base J.hp ptr blob_bs)
    (hL : bs0.length + 8 * K ≤ J.L) :
    JDet (spec := spec) (M := M) (p := p) J o 47 (fun c => J.app bs0 c ∧ c.data.regs u1 = ptr)
      (fun c c' => J.app (bs0 ++ blob_bs) c' ∧ (∀ x, x < J.hp + 5 → c'.data.mem x = c.data.mem x)) (K * 42 + 6) := by
  have hw := J.hw; have ⟨hFL, hFH⟩ := J.hSF; have hw0 : 0 < w := by pm_omega
  det_split hb [emitRawBlobCode] => [hbPre, hbL]
  have hbM : BlockAt p (o + 5 + 1 + 19) mask8Code := by
    have hbL' : BlockAt p (o + 5) (forBlk (.eq xS xE) rawBodyCode (o + 5)) := hbL
    simpa [rawBodyCode] using (blockAt_forBlk_parts hbL').2.1.left.left.right
  have hsb_blob : ∀ i (hi : i < 8 * K), sb w J.m0 (ptr + 1) i = blob_bs[i]'(by pm_omega) := fun i hi =>
    (unpackWords_eq_iff_sb hw0 J.m0 (ptr + 1) blob_bs).mp (hblob_len ▸ hblob.2.2.2) i (by pm_omega)
  have hptr_hp := hblob_len ▸ hblob.2.2.1
  have hfsh : Fits w shift := fits_two_pow_le hw (by pm_omega)
  refine detTAt_intro fun c ⟨hApp, hu1⟩ => ?_
  gs_step_ns 5 hbPre [] [hu1, h8K] => c1 hq1 hr1 hm1
  have hL' := segLoop_detTB (spec := spec) (M := M) (oL := o + 5) (kF := 8) (K := K) (a := ptr + 1)
    (m_init := c.data.mem) (bs0 := bs0) (cT := mask8Code) (seg := fun j => blob_bs.take (8 * j))
    (valF := fun g => g &&& 255) J (by simpa [rawSegLoop, rawBodyCode, forBlk, whileBlk] using hbL)
    (by pm_omega) (by pm_omega) hptr_hp (J.hLen (by pm_omega)) hL
    (fun j hj => by simp [List.length_take, hblob_len]; pm_omega)
    (fun m j hj hlow => by
      have hg8 : rdVal w (m (ptr + 1 + 8 * j / w)) (m (ptr + 1 + 8 * j / w + 1)) (8 * j % w) 9 &&& 255 < 2 ^ 8 := by
        rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, and_two_pow_sub_one]; exact Nat.mod_lt _ (by norm_num)
      refine ⟨detTAt_intro fun s ⟨hB', hu3'⟩ => by
          have hf255 : Fits w (rdVal w (m (ptr + 1 + 8 * j / w)) (m (ptr + 1 + 8 * j / w + 1)) (8 * j % w) 9 &&& 255) :=
            fits_two_pow_le hw (lt_trans hg8 (by decide))
          gs_end_ns hbM [mask8Code] [hB', hu3', show (511 : Nat) >>> 1 = 255 from rfl] => s' hq hr hm
          exact ⟨hq, hm, csym_keep hr, by csym_reg hr [hB', hu3', show (511 : Nat) >>> 1 = 255 from rfl]⟩,
        hg8, (blob_bs.drop (8 * j)).take 8, by simp [List.length_take, List.length_drop, hblob_len]; pm_omega,
        by rw [show 8 * (j + 1) = 8 * j + 8 by pm_omega, List.take_add], fun t ht => by
          rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
          simp only [ht, decide_true, Bool.and_true]
          rw [rdVal_sb hw0 m (ptr + 1) (8 * j) 9 t (by pm_omega) (by pm_omega)]
          have hdiv2 := div_lt_wordsFor hw0 (show 8 * j + t < 8 * K by pm_omega)
          unfold sb; rw [hlow _ (by pm_omega), ← sb, hsb_blob (8 * j + t) (by pm_omega)]
          simp [List.getElem_take, List.getElem_drop]⟩)
  simp only [mask8Code_length] at hL'
  tb_end hL' ⟨le_rfl, by simpa using appendSt_sym_ns hApp hq1 hr1 hm1, by csym_reg hr1 [hu1],
      by csym_reg hr1 []; pm_omega, by csym_reg hr1 [h8K], fun _ _ => by rw [hm1]⟩ => c2 ⟨_, hA2, _, _, _, hminit⟩
  rw [Nat.sub_zero, ← hblob_len, List.take_length] at hA2; exact ⟨hA2, hminit⟩

private theorem JoinCtx.emitFramed {o : Nat} (J : JoinCtx w) (hb : BlockAt p o (emitFramedBv256Code o))
    (ptr : Nat) (bs0 : List Bool) (sd : BitVec 256)
    (hblob : BlobAt w J.m0 J.hb_base J.hp ptr (BitCodec.encode sd)) (hL : bs0.length + 289 ≤ J.L) :
    JDet (spec := spec) (M := M) (p := p) J o 66 (fun c => J.app bs0 c ∧ c.data.regs u1 = ptr)
      (fun c c' => J.app (bs0 ++ BitCodec.encode (keyToBytes32 sd)) c' ∧
        (∀ x, x < J.hp + 5 → c'.data.mem x = c.data.mem x)) 1431 := by
  have hw := J.hw; have ⟨_, hFH⟩ := J.hSF; have hw0 : 0 < w := by pm_omega
  det_split hb [emitFramedBv256Code] => [hbPre, hbL, hbF]
  have hbFix : BlockAt p (o + 5 + 1 + 19) fixCode := by
    have hbL' : BlockAt p (o + 5) (forBlk (.eq xS xE) convBodyCode (o + 5)) := hbL
    simpa [convBodyCode] using (blockAt_forBlk_parts hbL').2.1.left.left.right
  have hsd_len : (BitCodec.encode sd).length = 256 := encode_bv_length sd
  have hkb_len : (keyToBytes32 sd).length = 32 := by unfold keyToBytes32; rw [List.length_ofFn]
  have hsb_sd : ∀ i (hi : i < 256), sb w J.m0 (ptr + 1) i = sd.getLsbD i := fun i hi => by
    rw [(unpackWords_eq_iff_sb hw0 J.m0 (ptr + 1) (BitCodec.encode sd)).mp hblob.2.2.2 i (by pm_omega)]
    change (List.ofFn fun j : Fin 256 => sd.getLsbD j.val)[i]'(by rw [List.length_ofFn]; pm_omega) = _; rw [List.getElem_ofFn]
  have hptr_hp := hsd_len ▸ hblob.2.2.1
  refine detTAt_intro fun c ⟨hApp, hu1⟩ => ?_
  gs_step_ns 5 hbPre [] [hu1] => c1 hq1 hr1 hm1
  have hL' := segLoop_detTB (spec := spec) (M := M) (oL := o + 5) (kF := 9) (K := 32) (a := ptr + 1)
    (m_init := c.data.mem) (bs0 := bs0) (cT := fixCode) (seg := fun j => fl ((keyToBytes32 sd).take j))
    (valF := frameV) J (by simpa [convSegLoop, convBodyCode, forBlk, whileBlk] using hbL)
    (by pm_omega) (by pm_omega) hptr_hp (fits_two_pow_le hw (by decide)) (by pm_omega)
    (fun j hj => by simp [fl_length, List.length_take, hkb_len]; pm_omega)
    (fun m j hj hlow => by
      let bj := (keyToBytes32 sd)[j]'(by pm_omega)
      refine ⟨detTAt_intro fun s hs => detTAt_step_detBT4_end
          (fix_detBT4 (spec := spec) (M := M) (N := 15) (B0 := J.B0) hbFix _ hw le_rfl) hs le_rfl
          (fun _ h => h) rfl rfl (by simp [fixCode]),
        frameV_lt _, true :: BitCodec.encode bj, by simp,
        by rw [List.take_add_one, List.getElem?_eq_getElem (by rw [hkb_len]; pm_omega), Option.toList_some, fl_append]; simp [fl, bj],
        fun t ht => by
          rcases Nat.eq_zero_or_pos t with rfl | hpos
          · simpa using frameV_testBit_zero _
          · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by pm_omega⟩
            rw [frameV_testBit_succ _ t' (by pm_omega), rdVal_sb hw0 m (ptr + 1) (8 * j) 9 t' (by pm_omega) (by pm_omega)]
            have hdiv2 := div_lt_wordsFor hw0 (show 8 * j + t' < 256 by pm_omega)
            unfold sb; rw [hlow _ (by pm_omega), ← sb, hsb_sd (8 * j + t') (by pm_omega)]
            simp only [List.getElem_cons_succ, bj, keyToBytes32, List.getElem_ofFn]
            change _ = (List.ofFn fun u : Fin 8 => (sd.extractLsb' (8 * j) 8).getLsbD u.val)[t']'(by rw [List.length_ofFn]; pm_omega)
            rw [List.getElem_ofFn, BitVec.getLsbD_extractLsb']; simp [show t' < 8 by pm_omega]⟩)
  simp only [fixCode, List.length_cons, List.length_nil] at hL'
  tb_step hL' ⟨le_rfl, by simpa [fl] using appendSt_sym_ns hApp hq1 hr1 hm1, by csym_reg hr1 [hu1],
      by csym_reg hr1 [], by csym_reg hr1 []; decide, fun _ _ => by rw [hm1]⟩ => c2 ⟨_, hA2, _, _, _, hminit⟩
  rw [Nat.sub_zero, ← hkb_len, List.take_length] at hA2
  have hfl_len : (bs0 ++ fl (keyToBytes32 sd)).length = bs0.length + 288 := by rw [List.length_append, fl_length, hkb_len]
  tb_end (J.emitFalse (by simpa only [convSegLoop_length] using hbF) (bs0 ++ fl (keyToBytes32 sd)) (by pm_omega)) hA2 => c3 ⟨hA3, hm3, _⟩
  rw [List.append_assoc, ← encode_eq_fl] at hA3; exact ⟨hA3, fun x hx => (hm3 x hx).trans (hminit x hx)⟩

private theorem JoinCtx.emitBytes {o : Nat} (J : JoinCtx w) (hb : BlockAt p o (emitBytesCode o))
    (ptr : Nat) (bs0 : List Bool) (xs : List (BitVec 8))
    (hblob : BlobAt w J.m0 J.hb_base J.hp ptr (BitCodec.encode xs)) (hL : bs0.length + (9 * xs.length + 1) ≤ J.L) :
    JDet (spec := spec) (M := M) (p := p) J o 60 (fun c => J.app bs0 c ∧ c.data.regs u1 = ptr)
      (fun c c' => J.app (bs0 ++ BitCodec.encode xs) c' ∧ (∀ x, x < J.hp + 5 → c'.data.mem x = c.data.mem x))
      (xs.length * 38 + 23) := by
  have hw := J.hw; have hB := J.hB; have ⟨hFL, hFH⟩ := J.hSF; have hw0 : 0 < w := by pm_omega
  det_split hb [emitBytesCode] => [hbPre, hbL, hbF]
  have hxs_enc : BitCodec.encode xs = fl xs ++ [false] := encode_eq_fl xs
  have hxs_len : (BitCodec.encode xs).length = 9 * xs.length + 1 := by rw [hxs_enc, List.length_append, fl_length]; rfl
  have hsb_xs : ∀ t (ht : t < 9 * xs.length), sb w J.m0 (ptr + 1) t = (fl xs)[t]'(by rw [fl_length]; exact ht) := fun t ht => by
    rw [(unpackWords_eq_iff_sb hw0 J.m0 (ptr + 1) (BitCodec.encode xs)).mp hblob.2.2.2 t (by rw [hxs_len]; pm_omega)]
    simp only [hxs_enc]; rw [List.getElem_append_left (by rw [fl_length]; exact ht)]
  have hptr_hp : ptr + 1 + wordsFor w (9 * xs.length + 1) ≤ J.hp := hxs_len ▸ hblob.2.2.1
  have hdiv_a : (9 * xs.length) / w < wordsFor w (9 * xs.length + 1) := div_lt_wordsFor hw0 (by pm_omega)
  refine detTAt_intro fun c ⟨hApp, hu1⟩ => ?_
  have hm_ptr : c.data.mem ptr = 9 * xs.length + 1 := by rw [hApp.low ptr (by pm_omega), hblob.1, hxs_len]
  gs_step_ns 5 hbPre [] [hu1, hm_ptr] => c1 hq1 hr1 hm1
  have hr1_app : ∀ r ∈ appRegs, c1.data.regs r = c.data.regs r := fun r hr => csym_reg_of_all hr1 (by rfl) hr
  have hC0 : CopyInv w (ptr + 1) (J.hp + 5) 0 bs0.length xs.length c.data.mem c1.data.regs J.q0 xs.length c1 := by
    obtain ⟨hq0', _, _, hW', hM', hB', hD', hP', _, _, hinv⟩ := hApp
    exact ⟨le_rfl, hq1.trans hq0', (hr1_app xW (by decide)).trans hW', (hr1_app xMask (by decide)).trans hM',
      by csym_reg hr1 [hu1], (hr1_app xD (by decide)).trans hD', by csym_reg hr1 [hu1, hm_ptr]; pm_omega,
      (hr1_app xB (by decide)).trans hB', by csym_reg hr1 []; pm_omega,
      by simpa using (hr1_app xP (by decide)).trans hP', fun _ _ _ _ => rfl,
      fun _ _ => by rw [hm1], fun _ _ => by unfold sb; rw [hm1], fun _ ht => by simp at ht, by simpa [hm1] using hinv⟩
  have _ : (copyLoop (o + 5)).length = 38 := rfl
  refine detTAt_step_detBT4 (copyLoop_detBT4 (spec := spec) (M := M) (N_sm := max 15 (o + 60))
      (B0 := J.B0) hbL (ptr + 1) (J.hp + 5) 0 bs0.length xs.length c.data.mem c1.data.regs J.q0 hw
      (by simpa using J.hLen (by pm_omega)) (by simp only [Nat.zero_add]; exact J.hfh (by pm_omega))
      (J.hLen (by pm_omega)) (J.hAddr (by pm_omega))
      (fun i hi => by have := div_lt_wordsFor hw0 (show i < 9 * xs.length + 1 by pm_omega); pm_omega)
      (by pm_omega) (by pm_omega) (by simp only [Nat.zero_add]; pm_omega) (J.hB0 (by pm_omega)))
    hC0 le_rfl (fun c2 hC2 => ?_) (by pm_omega) (by pm_omega) (by pm_omega)
  have hfl_len : (bs0 ++ fl xs).length = bs0.length + 9 * xs.length := by rw [List.length_append, fl_length]
  obtain ⟨_, hq0', hW', hM', _, hD', _, hB', _, hP', hrs, hlowC, hpreC, hcopyC, hinvC⟩ := hC2
  have hA2 : J.app (bs0 ++ fl xs) c2 := by
    refine ⟨hq0', by rw [hrs regFp (by decide) (by decide) (by decide), hr1_app regFp (by decide), hApp.fp],
      by rw [hrs regHp (by decide) (by decide) (by decide), hr1_app regHp (by decide), hApp.hp],
      hW', hM', hB', hD', by rw [hfl_len]; simpa using hP',
      fun x hx => by rw [hlowC x (by pm_omega), hApp.low x hx], fun i hi => ?_, by rw [hfl_len]; simpa using hinvC⟩
    by_cases hlt : i < bs0.length
    · rw [hpreC i hlt, hApp.2.2.2.2.2.2.2.2.2.1 i hlt, List.getElem_append_left hlt]
    · obtain ⟨t, rfl⟩ : ∃ t, i = bs0.length + t := ⟨i - bs0.length, by pm_omega⟩
      have hdiv := div_lt_wordsFor hw0 (show t < 9 * xs.length + 1 by pm_omega)
      rw [hcopyC t (by pm_omega)]; dsimp only; rw [Nat.zero_add]; unfold sb
      rw [hApp.low _ (by pm_omega), ← sb, hsb_xs t (by pm_omega), List.getElem_append_right (by pm_omega)]; simp
  tb_end (J.emitFalse hbF (bs0 ++ fl xs) (by pm_omega)) hA2 => c3 ⟨hA3, hm3, _⟩
  rw [List.append_assoc, ← hxs_enc] at hA3; exact ⟨hA3, fun x hx => (hm3 x hx).trans (hlowC x hx)⟩

@[expose] def Nat4Inv (w fp hp n0 : Nat) (m0 m_init : Nat → Nat) (q0 : Nat)
    (bs0 : List Bool) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  k ≤ k4 n0 ∧
  let n_cur := n0 / 16 ^ (k4 n0 - k)
  (∃ bs_cur, AppendSt w fp hp m0 q0 bs_cur c ∧ bs_cur ++ natBody n_cur = bs0 ++ natBody n0) ∧
  c.data.regs xA = 51 ∧ c.data.regs xS = 85 ∧ c.data.regs xE = 16 ∧ c.data.regs xF = n_cur ∧
  (∀ x, x < hp + 5 → c.data.mem x = m_init x)

@[expose] def Nat1Inv (w fp hp m_nat : Nat) (m0 m_init : Nat → Nat) (q0 : Nat)
    (target : List Bool) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  k ≤ (natToBits m_nat).length ∧
  let n_cur := m_nat / 2 ^ ((natToBits m_nat).length - k)
  (∃ bs_cur, AppendSt w fp hp m0 q0 bs_cur c ∧ bs_cur ++ natBody n_cur = target) ∧
  c.data.regs xE = 0 ∧ c.data.regs xF = n_cur ∧
  (∀ x, x < hp + 5 → c.data.mem x = m_init x)

private theorem nat4Step_detTB {o B0 : Nat} (hb : BlockAt p o nat4StepCode)
    (n_cur : Nat) (hw : 16 ≤ w) (hfn : Fits w n_cur) :
    DetTB (spec := spec) w M p o 14
      (fun c => c.data.regs xA = 51 ∧ c.data.regs xS = 85 ∧ c.data.regs xF = n_cur)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs u3 = spread4 (n_cur % 16) ∧ c'.data.regs xF = n_cur / 16 ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xF → c'.data.regs i = c.data.regs i) 14 (fun _ => B0) := by
  have hx16 : n_cur &&& 15 = n_cur % 16 := by rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, and_two_pow_sub_one]; rfl
  have hfn' : Fits w (n_cur >>> 4) := fits_mono hfn (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _)
  have hfin : ∀ a : Fin 16,
      let y := (a.val ||| (a.val <<< 2)) &&& 51; let z := (y ||| (y <<< 1)) &&& 85
      Fits w a.val ∧ Fits w (a.val <<< 2) ∧ Fits w (a.val ||| (a.val <<< 2)) ∧ Fits w y ∧
      Fits w (y <<< 1) ∧ Fits w (y ||| (y <<< 1)) ∧ Fits w z ∧ Fits w (z <<< 1) ∧ Fits w ((z <<< 1) ||| 85) := fun a =>
    ⟨fits_two_pow_le hw (by revert a; decide), fits_two_pow_le hw (by revert a; decide),
     fits_two_pow_le hw (by revert a; decide), fits_two_pow_le hw (by revert a; decide),
     fits_two_pow_le hw (by revert a; decide), fits_two_pow_le hw (by revert a; decide),
     fits_two_pow_le hw (by revert a; decide), fits_two_pow_le hw (by revert a; decide),
     fits_two_pow_le hw (by revert a; decide)⟩
  obtain ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9⟩ := hfin ⟨n_cur % 16, Nat.mod_lt _ (by pm_omega)⟩
  refine detTAt_intro fun s ⟨hAr, hSr, hFr⟩ => ?_
  gs_end_ns hb [nat4StepCode] [hAr, hSr, hFr, hx16] => s1 hq1 hr1 hm1
  exact ⟨hq1, hm1, by csym_reg hr1 [hAr, hSr, hFr, hx16]; rfl,
    by csym_reg hr1 [hFr]; exact Nat.shiftRight_eq_div_pow n_cur 4, csym_keep_ne hr1⟩

private theorem nat1Step_detTB {o B0 : Nat} (hb : BlockAt p o nat1StepCode)
    (n_cur : Nat) (hw : 16 ≤ w) (hfn : Fits w n_cur) :
    DetTB (spec := spec) w M p o 5 (fun c => c.data.regs xF = n_cur)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs u3 = ((n_cur &&& 1) <<< 1) ||| 1 ∧ c'.data.regs xF = n_cur / 2 ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xF → c'.data.regs i = c.data.regs i) 5 (fun _ => B0) := by
  have hb1 : n_cur &&& 1 ≤ 1 := Nat.and_le_right
  have hsh1 : (n_cur &&& 1) <<< 1 < 4 := by rw [Nat.shiftLeft_eq]; pm_omega
  have hor1 : ((n_cur &&& 1) <<< 1) ||| 1 < 4 := Nat.or_lt_two_pow (n := 2) hsh1 (by norm_num)
  have hf1 : Fits w (n_cur &&& 1) := fits_two_pow_le hw (by pm_omega)
  have hf2 : Fits w ((n_cur &&& 1) <<< 1) := fits_two_pow_le hw (by pm_omega)
  have hf3 : Fits w (((n_cur &&& 1) <<< 1) ||| 1) := fits_two_pow_le hw (by pm_omega)
  have hf4 : Fits w (n_cur >>> 1) := fits_mono hfn (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _)
  refine detTAt_intro fun s hFr => ?_
  gs_end_ns hb [nat1StepCode] [hFr] => s1 hq1 hr1 hm1
  exact ⟨hq1, hm1, by csym_reg hr1 [hFr],
    by csym_reg hr1 [hFr]; exact Nat.shiftRight_eq_div_pow n_cur 1, csym_keep_ne hr1⟩

private theorem nat_div_step {n b tot k : Nat} (hk : k + 1 ≤ tot) :
    n / b ^ (tot - k) = (n / b ^ (tot - (k + 1))) / b := by
  rw [show tot - k = (tot - (k + 1)) + 1 by pm_omega, Nat.pow_succ, ← Nat.div_div_eq_div_mul]

private theorem nat_hbs_bound {n_cur L n : Nat} {bs_cur chunk target : List Bool}
    (heq : bs_cur ++ natBody n_cur = target) (hstep : natBody n_cur = chunk ++ natBody (n_cur / L))
    (ht : target.length ≤ n) : bs_cur.length + chunk.length ≤ n := by
  have h1 := congrArg List.length heq; rw [hstep, List.length_append, List.length_append] at h1; pm_omega

private theorem JoinCtx.emitNat {o : Nat} (J : JoinCtx w) (hb : BlockAt p o (emitNatCode o))
    (n0 : Nat) (bs0 : List Bool) (hfn0 : Fits w n0) (hL : bs0.length + (BitCodec.encode n0).length ≤ J.L) :
    JDet (spec := spec) (M := M) (p := p) J o 82 (fun c => J.app bs0 c ∧ c.data.regs xF = n0)
      (fun c c' => J.app (bs0 ++ BitCodec.encode n0) c' ∧ (∀ x, x < J.hp + 5 → c'.data.mem x = c.data.mem x))
      (8 * bits n0 + 125) := by
  have hw := J.hw
  det_split hb [emitNatCode] => [hbS, hbL4', hbE0, hbL1', hbZ2]
  have hbL4 : BlockAt p (o + 9) (forBlk (.lt xF xE) nat4BodyCode (o + 9)) := by
    simpa only [nat4Loop, forBlk, whileBlk, nat4BodyCode_length, List.cons_append, Nat.add_assoc, Nat.reduceAdd] using hbL4'
  have hbL1 : BlockAt p (o + 42) (forBlk (.eq xF xE) nat1BodyCode (o + 42)) := by
    simpa only [nat1Loop, forBlk, whileBlk, nat1BodyCode_length, List.cons_append, Nat.add_assoc, Nat.reduceAdd] using hbL1'
  obtain ⟨hbr4, hbB4, hj4⟩ := blockAt_forBlk_parts hbL4; obtain ⟨hbr1, hbB1, hj1⟩ := blockAt_forBlk_parts hbL1
  let m_nat := n0 / 16 ^ (k4 n0); let target := bs0 ++ natBody n0
  have hm_lt16 : m_nat < 16 := div_pow16_lt16 n0
  have hk4_le : 4 * k4 n0 ≤ bits n0 := le_trans (by unfold k4; pm_omega) (natToBits_length_le n0)
  have hm_le := natToBits_length_lt16 hm_lt16
  have htarget_len : target.length + 2 = bs0.length + (BitCodec.encode n0).length := by
    simp only [target, List.length_append, encode_nat_eq_natBody, List.length_cons, List.length_nil]; pm_omega
  refine detTAt_intro fun c ⟨hApp0, hxF0⟩ => ?_
  gs_step_ns 9 hbS [natSetupCode] [] => c1 hq1 hr1 hm1
  have hN4_0 : Nat4Inv w J.fp J.hp n0 J.m0 c.data.mem J.q0 bs0 (k4 n0) c1 :=
    ⟨le_rfl, ⟨bs0, appendSt_sym_ns hApp0 hq1 hr1 hm1, by simp⟩, by csym_reg hr1 []; decide, by csym_reg hr1 []; decide, by csym_reg hr1 []; decide,
      by simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one]; exact (csym_reg_keep hr1 xF).trans hxF0, fun _ _ => by rw [hm1]⟩
  have hL4 := detT_loopInd (spec := spec) (M := M) (lb := 30) (B := J.B0) (fun _ => 30) (.lt xF xE)
    (Nat4Inv w J.fp J.hp n0 J.m0 c.data.mem J.q0 bs0)
    (by simpa only [nat4BodyCode_length] using hbr4) (by simpa only [nat4BodyCode_length] using hj4)
    (fun _ _ _ ⟨hk, ⟨b, hA, heq⟩, rest⟩ => ⟨hk, ⟨b, appendSt_goto _ hA, heq⟩, rest⟩)
    (fun _ _ ⟨_, _, _, _, hE, hF, _⟩ => by simp [condHolds, hE, hF, div_pow16_lt16 n0])
    (fun k _ _ ⟨hk, _, _, _, hE, hF, _⟩ => by
      simp only [condHolds, hE, hF, decide_eq_false_iff_not, not_lt]; exact div_pow16_ge16 (k4 n0 - (k + 1)) n0 (by pm_omega))
    (fun k => detTAt_intro fun s ⟨hk, ⟨bs_cur, hA, hbs_eq⟩, hAr, hSr, hEr, hFr, hminit⟩ => by
      let n_cur := n0 / 16 ^ (k4 n0 - (k + 1))
      let chunk := List.ofFn (fun t : Fin 8 => (spread4 (n_cur % 16)).testBit t.val)
      have hstep4 : natBody n_cur = chunk ++ natBody (n_cur / 16) :=
        natBody_step4_ge8 (by have := div_pow16_ge16 (k4 n0 - (k + 1)) n0 (by pm_omega); pm_omega)
      have hbd := nat_hbs_bound hbs_eq hstep4 (show target.length ≤ J.L by pm_omega); rw [List.length_ofFn] at hbd
      tb_step (nat4Step_detTB (spec := spec) (M := M) (B0 := J.B0) hbB4.left n_cur hw (fits_mono hfn0 (Nat.div_le_self _ _)))
        ⟨hAr, hSr, hFr⟩ => s1 ⟨hq1', hms1, hu3_eq, hF1, hk1'⟩
      tb_end (emitField_detTB (spec := spec) (M := M) (k := 8) J (by simpa only [nat4StepCode_length] using hbB4.right)
          (spread4 (n_cur % 16)) bs_cur chunk (by pm_omega) (by pm_omega) (spread4_lt (Nat.mod_lt _ (by pm_omega)))
          (by simp [chunk]) (fun t ht => by simp only [chunk, List.getElem_ofFn]) hbd)
        ⟨appendSt_of_keep hA hq1' hms1 (rExcl := xF) (by decide) hk1', hu3_eq⟩ => s2 ⟨hA2, hm2', hk2'⟩
      have hdn : n0 / 16 ^ (k4 n0 - k) = n_cur / 16 := nat_div_step hk
      have hk12 (r : Fin numRegs) (h1 : r.val < 11 := by decide) (h2 : r ≠ xP := by decide) (h3 : r ≠ xF := by decide) :=
        (hk2' r h1 h2).trans (hk1' r h1 h3)
      exact ⟨by pm_omega, ⟨bs_cur ++ chunk, hA2, by rw [hdn, List.append_assoc, ← hstep4, hbs_eq]⟩,
        (hk12 xA).trans hAr, (hk12 xS).trans hSr, (hk12 xE).trans hEr,
        (hk2' xF (by decide) (by decide)).trans (hF1.trans hdn.symm), fun x hx => by rw [hm2' x hx, hms1]; exact hminit x hx⟩) (k4 n0)
  rw [gs_loopT_const] at hL4
  tb_step hL4 hN4_0 => c2 ⟨_, ⟨bs2, hA2, heq2⟩, _, _, _, hF2, hminit2⟩
  simp only [Nat.sub_zero] at heq2 hF2
  gs_step_ns 1 hbE0 [] [] => c3 hq3 hr3 hm3
  have hN1_0 : Nat1Inv w J.fp J.hp m_nat J.m0 c.data.mem J.q0 target (natToBits m_nat).length c3 :=
    ⟨le_rfl, ⟨bs2, appendSt_sym_ns hA2 hq3 hr3 hm3, by simpa [m_nat] using heq2⟩,
      by csym_reg hr3 [], (csym_reg_keep hr3 xF).trans (by simpa [m_nat] using hF2), fun x hx => by rw [hm3]; exact hminit2 x hx⟩
  have hL1 := detT_loopInd (spec := spec) (M := M) (lb := 21) (B := J.B0) (fun _ => 21) (.eq xF xE)
    (Nat1Inv w J.fp J.hp m_nat J.m0 c.data.mem J.q0 target)
    (by simpa only [nat1BodyCode_length] using hbr1) (by simpa only [nat1BodyCode_length] using hj1)
    (fun _ _ _ ⟨hk, ⟨b, hA, heq⟩, rest⟩ => ⟨hk, ⟨b, appendSt_goto _ hA, heq⟩, rest⟩)
    (fun _ _ ⟨_, _, hE, hF, _⟩ => by simp [condHolds, hE, hF, div_pow2_zero m_nat])
    (fun k _ _ ⟨hk, _, hE, hF, _⟩ => by
      simp only [condHolds, hE, hF, decide_eq_false_iff_not]; have := div_pow2_pos ((natToBits m_nat).length - (k + 1)) m_nat (by pm_omega); pm_omega)
    (fun k => detTAt_intro fun s ⟨hk, ⟨bs_cur, hA, hbs_eq⟩, hEr, hFr, hminit⟩ => by
      let n_cur := m_nat / 2 ^ ((natToBits m_nat).length - (k + 1)); let chunk : List Bool := [true, n_cur.testBit 0]
      have hstep1 : natBody n_cur = chunk ++ natBody (n_cur / 2) := natBody_step1 (div_pow2_pos _ m_nat (by pm_omega))
      have hbd := nat_hbs_bound hbs_eq hstep1 (show target.length ≤ J.L by pm_omega)
      have hor1 : ((n_cur &&& 1) <<< 1) ||| 1 < 4 :=
        Nat.or_lt_two_pow (n := 2) (by have : n_cur &&& 1 ≤ 1 := Nat.and_le_right; rw [Nat.shiftLeft_eq]; pm_omega) (by norm_num)
      tb_step (nat1Step_detTB (spec := spec) (M := M) (B0 := J.B0) hbB1.left n_cur hw
          (fits_two_pow_le hw (by have := Nat.div_le_self m_nat (2 ^ ((natToBits m_nat).length - (k + 1))); pm_omega))) hFr => s1 ⟨hq1', hms1, hu3_eq, hF1, hk1'⟩
      tb_end (emitField_detTB (spec := spec) (M := M) (k := 2) J (by simpa only [nat1StepCode_length] using hbB1.right)
          (((n_cur &&& 1) <<< 1) ||| 1) bs_cur chunk (by pm_omega) (by pm_omega) hor1 rfl (fun t ht => by
            rcases (show t = 0 ∨ t = 1 by pm_omega) with rfl | rfl
            · simp [chunk]
            · rw [Nat.testBit_or, Nat.testBit_shiftLeft, show (1 : Nat).testBit 1 = false by decide, Bool.or_false,
                show 1 - 1 = 0 from rfl, Nat.testBit_and, show (1 : Nat).testBit 0 = true by decide, Bool.and_true]; simp [chunk]) hbd)
        ⟨appendSt_of_keep hA hq1' hms1 (rExcl := xF) (by decide) hk1', hu3_eq⟩ => s2 ⟨hA2, hm2', hk2'⟩
      have hdn : m_nat / 2 ^ ((natToBits m_nat).length - k) = n_cur / 2 := nat_div_step hk
      exact ⟨by pm_omega, ⟨bs_cur ++ chunk, hA2, by rw [hdn, List.append_assoc, ← hstep1, hbs_eq]⟩,
        (hk2' xE (by decide) (by decide)).trans ((hk1' xE (by decide) (by decide)).trans hEr),
        (hk2' xF (by decide) (by decide)).trans (hF1.trans hdn.symm), fun x hx => by rw [hm2' x hx, hms1]; exact hminit x hx⟩) (natToBits m_nat).length
  rw [gs_loopT_const] at hL1
  tb_step hL1 hN1_0 => c4 ⟨_, ⟨bs4, hA4, heq4⟩, _, _, hminit4⟩
  simp only [Nat.sub_zero, div_pow2_zero, natBody_zero, List.append_nil] at heq4
  tb_end (J.emitZero2 hbZ2 target (by pm_omega)) (heq4 ▸ hA4) => c5 ⟨hA5, hm5, _⟩
  rw [show target ++ [false, false] = bs0 ++ BitCodec.encode n0 by simp [target, encode_nat_eq_natBody]] at hA5
  exact ⟨hA5, fun x hx => (hm5 x hx).trans (hminit4 x hx)⟩

end Emitters

/-! ## 5. Pure `ghostJoinEval` encoding & budget bounds -/

section JoinPure

theorem encode_publicKey_len (pk : PublicKey) : (BitCodec.encode pk).length = 256 := by
  obtain ⟨⟨l, hl⟩⟩ := pk; change (List.flatMap BitCodec.encode l).length = 256
  rw [List.length_flatMap]
  have hb : ∀ b : BitVec 8, (BitCodec.encode b).length = 8 := encode_bv_length
  simp only [hb, List.map_const', List.sum_replicate, hl, smul_eq_mul]

theorem encode_identityKey_len (ik : IdentityKey) : (BitCodec.encode ik).length = 256 :=
  encode_publicKey_len ik.publicKey

private def encSenderChainVal {ℓ : Nat} {Pt : Type} (sc : (drSenderChainT (ℓ := ℓ) (Pt := Pt)).denote) : List Bool :=
  (BitCodec.encode sc.1.1 ++ BitCodec.encode sc.1.2) ++ (BitCodec.encode sc.2.1 ++ BitCodec.encode sc.2.2)

private def encOptSenderChain {ℓ : Nat} {Pt : Type} (sc? : Option (drSenderChainT (ℓ := ℓ) (Pt := Pt)).denote) : List Bool :=
  match sc? with | none => [false] | some sc => true :: encSenderChainVal sc

private def encOptChainKey (ck? : Option (BitVec 256 × BitVec 32)) : List Bool :=
  match ck? with | none => [false] | some (ck, idx) => true :: (BitCodec.encode ck ++ BitCodec.encode idx)

private def encMkPair (mk : BitVec 256 × BitVec 32) : List Bool :=
  BitCodec.encode (keyToBytes32 mk.1) ++ BitCodec.encode mk.2

private def encRecvChainVal {ℓ : Nat} {Pt : Type} (rc : (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote) : List Bool :=
  BitCodec.encode rc.1 ++ (encOptChainKey rc.2.1 ++ ((rc.2.2.flatMap fun mk => true :: encMkPair mk) ++ [false]))

private theorem encode_ghostJoinEval {ℓ : Nat} {Pt : Type} (parts : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote) :
    let (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt))))))))))) := parts
    BitCodec.encode (ghostJoinEval parts) =
      [isB] ++ BitCodec.encode ver ++ BitCodec.encode locId ++ BitCodec.encode remId? ++
      BitCodec.encode rk ++ BitCodec.encode prevCtr ++ encOptSenderChain sc? ++
      (((rcs.take 5).flatMap fun rc => true :: encRecvChainVal rc) ++ [false]) ++
      [pend] ++ BitCodec.encode pqSt ++ BitCodec.encode ep ++
      ((cEps.flatMap fun e => true :: BitCodec.encode e) ++ [false]) := by
  rcases parts with ⟨isB, ver, locId, remId?, rk, prevCtr, pend, ep, cEps, sc?, rcs, pqSt⟩
  have hsc : BitCodec.encode (sc?.map fun ((pub, priv), (ck, idx)) =>
      ({ ratchetKey := { publicKey := pub, privateKey := ⟨keyToBytesVec32 priv⟩ },
         chainKey := { key := ck, index := idx } } : SenderChain)) = encOptSenderChain sc? := by
    cases sc? with
    | none => rfl
    | some sc =>
      rcases sc with ⟨⟨pub, priv⟩, ⟨ck, idx⟩⟩
      change true :: ((BitCodec.encode pub ++ BitCodec.encode (⟨keyToBytesVec32 priv⟩ : PrivateKey)) ++
        (BitCodec.encode ck ++ BitCodec.encode idx)) = _
      rw [encode_privateKey_keyToBytesVec32]; rfl
  have hrcs : BitCodec.encode ((rcs.take 5).map fun (srk, (ck?, mks)) =>
      ({ senderRatchetKey := srk,
         chainKey := ck?.map fun (ck, idx) => ({ key := ck, index := idx } : ChainKey),
         messageKeys := mks.map fun (sd, ctr) => ({ seed := keyToBytes32 sd, counter := ctr } : MessageKeyGenerator) } : ReceiverChain)) =
      (((rcs.take 5).flatMap fun rc => true :: encRecvChainVal rc) ++ [false]) := by
    rw [encodeList_eq_flatMap, List.flatMap_map]; congr 1
    refine List.flatMap_congr fun ⟨srk, ck?, mks⟩ _ => ?_
    have hck : BitCodec.encode (ck?.map fun (ck, idx) => ({ key := ck, index := idx } : ChainKey)) = encOptChainKey ck? := by
      cases ck? with | none => rfl | some p => rcases p with ⟨_, _⟩; rfl
    have hmks : BitCodec.encode (mks.map fun (sd, ctr) => ({ seed := keyToBytes32 sd, counter := ctr } : MessageKeyGenerator)) =
        (mks.flatMap fun mk => true :: encMkPair mk) ++ [false] := by rw [encodeList_eq_flatMap, List.flatMap_map]; rfl
    change true :: (BitCodec.encode srk ++ (BitCodec.encode _ ++ BitCodec.encode _)) = _
    rw [hck, hmks]; rfl
  change BitCodec.encode (boolToParty isB) ++ ((BitCodec.encode ver ++ (BitCodec.encode locId ++
    (BitCodec.encode remId? ++ (BitCodec.encode rk ++ (BitCodec.encode prevCtr ++
      (BitCodec.encode (sc?.map _) ++ (BitCodec.encode ((rcs.take 5).map _) ++ ([pend] ++ BitCodec.encode pqSt)))))))) ++
    (BitCodec.encode ep ++ BitCodec.encode cEps)) = _
  rw [encode_boolToParty, hsc, hrcs, encodeList_eq_flatMap cEps]; simp only [List.append_assoc]

/-- Extra time bound of `ghostStateJoinFin`. -/
@[expose] def ghostJoinExtra {ℓ : Nat} {Pt : Type}
    (parts : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote) : Nat :=
  let (_, (_, (_, (_, (_, (_, (_, (ep, (cEps, (_, (rcs, pqSt))))))))))) := parts
  12000 + ((rcs.take 5).map fun x => 3200 + 1700 * x.2.2.length).sum +
    38 * pqSt.length + 8 * bits ep + (cEps.map fun e => 8 * bits e + 170).sum

private theorem encMkPair_length (mk : BitVec 256 × BitVec 32) : (encMkPair mk).length = 321 := by
  unfold encMkPair; rw [List.length_append, encode_eq_fl, List.length_append, fl_length, encode_bv_length,
    show (keyToBytes32 mk.1).length = 32 by unfold keyToBytes32; rw [List.length_ofFn]]; rfl

theorem ghostJoin_len_pos {ℓ : Nat} {Pt : Type} (parts : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote) :
    1 ≤ (BitCodec.encode (ghostJoinEval parts)).length := by
  have h := encode_ghostJoinEval parts
  rcases parts with ⟨isB, ver, locId, remId?, rk, prevCtr, pend, ep, cEps, sc?, rcs, pqSt⟩
  simp only at h; rw [h]; simp only [List.length_append, List.length_cons]; pm_omega

private theorem list_sum_map_le_priv {α : Type} (f g : α → Nat) (h : ∀ x, f x ≤ g x) :
    ∀ l : List α, (l.map f).sum ≤ (l.map g).sum
  | [] => Nat.le_refl 0
  | x :: l => by simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (h x) (list_sum_map_le_priv f g h l)

private theorem flatMap_len_le {α β : Type} (f : α → List β) (g : α → Nat) (h : ∀ x, (f x).length ≤ g x)
    (l : List α) : (l.flatMap f).length ≤ (l.map g).sum := by
  rw [List.length_flatMap]; exact list_sum_map_le_priv (fun x => (f x).length) g h l

theorem ghostJoin_len_le_extra {ℓ : Nat} {Pt : Type} (parts : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote) :
    6 + (BitCodec.encode (ghostJoinEval parts)).length < ghostJoinExtra parts := by
  have h := encode_ghostJoinEval parts
  rcases parts with ⟨isB, ver, locId, remId?, rk, prevCtr, pend, ep, cEps, sc?, rcs, pqSt⟩
  simp only at h; rw [h]; unfold ghostJoinExtra
  have hrem : (BitCodec.encode remId?).length ≤ 257 := by
    cases remId? with
    | none => change ([false] : List Bool).length ≤ 257; decide
    | some ik => change (true :: BitCodec.encode ik).length ≤ 257; rw [List.length_cons, encode_identityKey_len]
  have hsc : (encOptSenderChain sc?).length ≤ 801 := by
    cases sc? with
    | none => simp [encOptSenderChain]
    | some sc =>
      rcases sc with ⟨⟨pub, priv⟩, ⟨ck, idx⟩⟩
      have hp1 := encode_publicKey_len pub; have hp2 := encode_bv_length priv
      have hp3 := encode_bv_length ck; have hp4 := encode_bv_length idx
      simp only [encOptSenderChain, encSenderChainVal, List.length_cons, List.length_append, hp1, hp2, hp3, hp4]; pm_omega
  have hrc := flatMap_len_le (fun rc : (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote => true :: encRecvChainVal rc)
    (fun x => 3200 + 1700 * x.2.2.length) (fun rc => by
      have hpk := encode_publicKey_len rc.1
      have hck : (encOptChainKey rc.2.1).length ≤ 289 := by
        cases rc.2.1 with
        | none => simp [encOptChainKey]
        | some p => simp only [encOptChainKey, List.length_cons, List.length_append, encode_bv_length]; pm_omega
      have hmks : (rc.2.2.flatMap fun mk => true :: encMkPair mk).length = 322 * rc.2.2.length := by
        rw [List.length_flatMap]
        have hf : (fun mk => (true :: encMkPair mk).length) = fun _ => 322 :=
          funext fun mk => by rw [List.length_cons, encMkPair_length]
        rw [hf, List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]
      simp only [encRecvChainVal, List.length_cons, List.length_append, List.length_nil, hpk, hmks]; pm_omega) (rcs.take 5)
  have hce := flatMap_len_le (fun e : Nat => true :: BitCodec.encode e) (fun e => 8 * bits e + 170)
    (fun e => by rw [List.length_cons]; have := encode_nat_length_le e; pm_omega) cEps
  have hpq : (BitCodec.encode pqSt).length = 9 * pqSt.length + 1 := by rw [encode_eq_fl, List.length_append, fl_length]; rfl
  have hep := encode_nat_length_le ep
  dsimp only [drRecvChainT, ReductionDsl.PK, ReductionDsl.BV256, ReductionDsl.U32, Ty.denote, AtomicSort.den] at hrc hce ⊢
  simp only [List.length_append, List.length_cons, List.length_nil, encode_bv_length, encode_identityKey_len, hpq]; pm_omega

theorem ghostJoinExtra_le_budget {ℓ : Nat} {Pt : Type} (parts : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote) :
    ghostJoinExtra parts ≤
      1377 * (atomicPureOps ℓ Pt).cost .ghostStateJoin +
        1377 * (atomicPureOps ℓ Pt).ioW .ghostStateJoin parts := by
  rcases parts with ⟨isB, ver, locId, remId?, rk, prevCtr, pend, ep, cEps, sc?, rcs, pqSt⟩
  have hioW : (pqSt.length + 31) / 32 + 1 + (bits ep / 256 + 1) + ((cEps : List Nat).map fun e => bits e / 256 + 1).sum +
      ghostStIo (ghostJoinEval (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt)))))))))))) ≤
      (atomicPureOps ℓ Pt).ioW .ghostStateJoin
        (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt))))))))))) := by
    change _ ≤ (ghostPartsT (ℓ := ℓ) (Pt := Pt)).io _ + ghostStIo (ghostJoinEval _)
    simp only [Ty.io, AtomicSort.io]; dsimp only [Ty.denote]; pm_omega
  have hrc_io : ((rcs.take 5).map fun x => 3200 + 1700 * x.2.2.length).sum ≤
      1377 * (((rcs.take 5).map fun x =>
        ({ senderRatchetKey := x.1,
           chainKey := (x.2.1.map fun x => ({ key := x.1, index := x.2 } : ChainKey)),
           messageKeys := (x.2.2.map fun x => ({ seed := keyToBytes32 x.1, counter := x.2 } : MessageKeyGenerator)) } : ReceiverChain)).map
        fun rc => 8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum := by
    rw [List.map_map, ← List.sum_map_mul_left]
    refine list_sum_map_le_priv _ _ (fun rc => ?_) (rcs.take 5)
    dsimp only [Function.comp_def]; rw [List.map_map]
    have hf : ((fun mk : MessageKeyGenerator => (mk.seed.length + 31) / 32 + 2) ∘
        fun x : BitVec 256 × BitVec 32 => ({ seed := keyToBytes32 x.1, counter := x.2 } : MessageKeyGenerator)) = fun _ => 3 :=
      funext fun y => by simp [keyToBytes32]
    rw [hf, List.map_const', List.sum_replicate, smul_eq_mul]; pm_omega
  have hce_io : (cEps.map fun e => 8 * bits e + 170).sum ≤ 2754 * (cEps.map fun e => bits e / 256 + 1).sum := by
    rw [← List.sum_map_mul_left]; exact list_sum_map_le_priv _ _ (fun e => by pm_omega) cEps
  have hgio : 16 * 1377 + 1377 * ((pqSt.length + 31) / 32 + 1) +
      ((rcs.take 5).map fun x => 3200 + 1700 * x.2.2.length).sum +
      1377 * ((cEps : List Nat).map fun e => bits e / 256 + 1).sum +
      1377 * (bits ep / 256 + 1) ≤
      1377 * ghostStIo (ghostJoinEval (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt)))))))))))) := by
    unfold ghostStIo ghostJoinEval; dsimp only []; simp only [Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl le_rfl) hrc_io) le_rfl) le_rfl
  simp only [ghostJoinExtra]; change _ ≤ 1377 * 16 + _; pm_omega

end JoinPure

/-! ## 6. Spine navigation & `.ghostStateJoin` stages 1–7 -/

section JoinStages1to7

@[expose] def spinePtr (m0 : Nat → Nat) (p0 : Nat) : Nat → Nat
  | 0 => p0
  | k + 1 => m0 (spinePtr m0 p0 k + 1)

@[expose] def navHops : Nat → List (RAMInstr numRegs)
  | 0 => []
  | k + 1 => navHops k ++ ([.bin .add u1 u1 u4, .load u1 u1] : RIs)

@[expose] def navSpineCode (dst k : Nat) : List (RAMInstr numRegs) :=
  ([.const u4 1, .const u1 (dst + 1), .bin .add u1 regFp u1, .load u1 u1] : RIs) ++ navHops k

@[simp] theorem navHops_length : ∀ k, (navHops k).length = 2 * k
  | 0 => rfl
  | k + 1 => by simp [navHops, navHops_length k]; pm_omega

@[simp] theorem navSpineCode_length (dst k : Nat) : (navSpineCode dst k).length = 4 + 2 * k := by
  simp [navSpineCode]; pm_omega

private theorem sp_navHops {N : Nat} (hN : 15 ≤ N) : ∀ k, SmallP N (navHops k)
  | 0 => trivial
  | k + 1 => smallP_append.mpr ⟨sp_navHops hN k, by ram_smallp⟩

private theorem sp_navSpine {N dst : Nat} (hN : 15 ≤ N) (hd : dst + 1 ≤ N) (k : Nat) :
    SmallP N (navSpineCode dst k) := smallP_append.mpr ⟨by ram_smallp, sp_navHops hN k⟩

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private theorem navEmitRaw_detTB {o ln shift : Nat} {nav : List (RAMInstr numRegs)}
    {regs : SymRegs numRegs} {sObl tObl : List (SymExpr numRegs)} {steps : Nat}
    (J : JoinCtx w) (hb : BlockAt p o (nav ++ emitRawBlobCode shift (o + ln))) (hln : nav.length = ln)
    (hrun : symExecC nav (SymState.init numRegs) = some ⟨regs, .init, sObl, tObl, steps⟩)
    (P : RAMCfg numRegs → Prop) (ptr K : Nat) (bs blob_bs : List Bool)
    (hshift : shift ≤ 8) (h8K : 1 <<< shift = 8 * K) (hlen : blob_bs.length = 8 * K)
    (hblob : BlobAt w J.m0 J.hb_base J.hp ptr blob_bs) (hL : bs.length + 8 * K ≤ J.L)
    (hObl : ∀ c, J.app bs c → P c →
      SafeAllObls w c.data sObl ∧ TouchAllObls J.B0 c.data tObl ∧ SymRegs.eval regs c.data u1 = ptr)
    (hsteps : steps = ln := by rfl)
    (hApp : appRegs.all (fun r => !SymRegs.hasReg regs r) = true := by rfl) :
    JDet (spec := spec) (M := M) (p := p) J o (ln + 47) (fun c => J.app bs c ∧ P c)
      (fun c c' => J.app (bs ++ blob_bs) c' ∧ (∀ x, x < J.hp + 5 → c'.data.mem x = c.data.mem x))
      (ln + (K * 42 + 6)) := by
  refine detTAt_intro fun c ⟨hA, hP⟩ => ?_
  obtain ⟨hS, hT, hU1⟩ := hObl c hA hP
  refine detTAt_csym_ns ln hb.left hrun hS hT (fun c1 hq1 hr1 hm1 => ?_) hsteps rfl (by pm_omega) (by pm_omega)
  tb_end (J.emitRaw (hln ▸ hb.right) ptr K bs blob_bs hshift h8K hlen hblob hL)
    ⟨appendSt_sym_ns hA hq1 hr1 hm1 hApp, by rw [hr1]; exact hU1⟩ => c2 ⟨hA2, hm2⟩
  exact ⟨hA2, fun x hx => (hm2 x hx).trans (congrFun hm1 x)⟩

private theorem emitListLoop_detTB {α : Type} {oL lB tLoop : Nat} {body : List (RAMInstr numRegs)}
    (J : JoinCtx w) (hbL : BlockAt p oL (forBlk (.eq u2 u4) body oL))
    (hbF : BlockAt p (oL + (lB + 2)) emitFalseCode) (hlB : body.length = lB)
    (xs : List α) (encE : α → List Bool) (bs0 : List Bool)
    (Scr : Nat → (Nat → Nat) → Prop) (fB : Nat → Nat)
    (hScrF : ∀ m m', (∀ x < J.hp + 5, m' x = m x) → Scr 0 m → Scr 0 m')
    (hlen : bs0.length + ((xs.flatMap fun x => true :: encE x).length + 1) ≤ J.L)
    (hStep : ∀ (k : Nat) (hk : k + 1 ≤ xs.length),
      let j := xs.length - (k + 1)
      have hj : j < xs.length := by pm_omega
      let bs_cur := bs0 ++ (xs.take j).flatMap fun x => true :: encE x
      bs_cur.length + (1 + (encE (xs[j]'hj)).length) ≤ J.L → BlockAt p (oL + 1) body →
      JDet (spec := spec) (M := M) (p := p) J (oL + 1) lB
        (fun s => J.app bs_cur s ∧ Scr (k + 1) s.data.mem ∧ s.data.regs u2 = k + 1 ∧ s.data.regs u4 = 0)
        (fun _ s' => J.app (bs_cur ++ (true :: encE (xs[j]'hj))) s' ∧
          Scr k s'.data.mem ∧ s'.data.regs u2 = k ∧ s'.data.regs u4 = 0) (fB k))
    (ht : loopT fB xs.length + 17 ≤ tLoop) :
    JDet (spec := spec) (M := M) (p := p) J oL (lB + 2 + 17)
      (fun c => J.app bs0 c ∧ Scr xs.length c.data.mem ∧ c.data.regs u2 = xs.length ∧ c.data.regs u4 = 0)
      (fun _ c' => J.app (bs0 ++ ((xs.flatMap fun x => true :: encE x) ++ [false])) c' ∧ Scr 0 c'.data.mem)
      tLoop := by
  obtain ⟨hbr, hbody, hjmp⟩ := blockAt_forBlk_parts hbL
  let Inv (rem : Nat) (c : RAMCfg numRegs) : Prop :=
    rem ≤ xs.length ∧ J.app (bs0 ++ (xs.take (xs.length - rem)).flatMap fun x => true :: encE x) c ∧
    Scr rem c.data.mem ∧ c.data.regs u2 = rem ∧ c.data.regs u4 = 0
  have hLoop := detT_loopInd (spec := spec) (M := M) (lb := lB) (B := J.B0) fB (.eq u2 u4) Inv
    (hlB ▸ hbr) (hlB ▸ hjmp) (fun _ _ _ hI => ⟨hI.1, appendSt_goto _ hI.2.1, hI.2.2⟩)
    (fun _ _ ⟨_, _, _, hu2, hu4⟩ => by simp only [condHolds, hu2, hu4, decide_true])
    (fun _ _ _ ⟨_, _, _, hu2, hu4⟩ => by simp only [condHolds, hu2, hu4, decide_eq_false_iff_not]; pm_omega)
    (fun k => detTAt_intro fun s ⟨hk, hAs, hSc, hu2, hu4⟩ => by
      let j := xs.length - (k + 1); have hj : j < xs.length := by pm_omega
      have hlen_j : (bs0 ++ (xs.take j).flatMap fun x => true :: encE x).length + (1 + (encE (xs[j]'hj)).length) ≤ J.L := by
        have hsub := take_flatMap_length_le_g (fun x => true :: encE x) xs (j + 1)
        rw [take_succ_flatMap_g _ xs j hj, List.length_append, List.length_cons] at hsub
        simp only [List.length_append] at hsub ⊢; pm_omega
      tb_end (hStep k hk hlen_j hbody) ⟨hAs, hSc, hu2, hu4⟩ => s' ⟨hA', hS', hu2', hu4'⟩
      have hidx : xs.length - k = j + 1 := by pm_omega
      have hbs : bs0 ++ (xs.take j).flatMap (fun x => true :: encE x) ++ (true :: encE (xs[j]'hj)) =
          bs0 ++ (xs.take (xs.length - k)).flatMap fun x => true :: encE x := by
        rw [hidx, take_succ_flatMap_g _ xs j hj, List.append_assoc]
      exact ⟨by pm_omega, hbs ▸ hA', hS', hu2', hu4'⟩) xs.length
  refine detTAt_intro fun c ⟨hA, hScr, hu2, hu4⟩ => ?_
  tb_step hLoop ⟨le_rfl, by simpa only [Nat.sub_self, List.take_zero, List.flatMap_nil, List.append_nil] using hA,
    hScr, hu2, hu4⟩ => c2 hEnd
  tb_end (J.emitFalse hbF (bs0 ++ xs.flatMap fun x => true :: encE x) (by simp only [List.length_append]; pm_omega))
    (by simpa only [Nat.sub_zero, List.take_length] using hEnd.2.1) => cF ⟨hAF, hmF, _⟩
  exact ⟨by simpa only [List.append_assoc] using hAF, hScrF _ _ hmF hEnd.2.2.1⟩

private theorem navSpine_detTB {o dst : Nat} (J : JoinCtx w) :
    ∀ (k : Nat) (_hb : BlockAt p o (navSpineCode dst k)) (bs : List Bool)
      (_hslot : J.fp + (dst + 1) < J.hp)
      (_hsp_lt : ∀ j < k, spinePtr J.m0 (J.m0 (J.fp + (dst + 1))) j + 1 < J.hp),
      DetTB (spec := spec) w M p o (4 + 2 * k) (J.app bs)
        (fun _ c' => J.app bs c' ∧
          c'.data.regs u1 = spinePtr J.m0 (J.m0 (J.fp + (dst + 1))) k ∧ c'.data.regs u4 = 1)
        (4 + 2 * k) (fun _ => J.B0)
  | 0, hb, bs, hslot, _ => by
    have hw := J.hw; have hB := J.hB
    have hb0 : BlockAt p o [.const u4 1, .const u1 (dst + 1), .bin .add u1 regFp u1, .load u1 u1] := by
      simpa only [navSpineCode, navHops, List.append_nil] using hb
    have hfd1 : Fits w (dst + 1) := J.hfh (by pm_omega)
    have hfs1 : Fits w (J.fp + (dst + 1)) := J.hfh (by pm_omega)
    refine detTAt_intro fun c hA => ?_
    have hfp := hA.fp; have hms := hA.low _ hslot
    gs_end_ns hb0 [] [hfp, hms] => c' hq hr hm
    exact ⟨appendSt_sym_ns hA hq hr hm, by csym_reg hr [hfp, hms]; rfl, by csym_reg hr []⟩
  | k + 1, hb, bs, hslot, hsp_lt => by
    have hw := J.hw; have hB := J.hB
    have hb' : BlockAt p o (navSpineCode dst k ++ ([.bin .add u1 u1 u4, .load u1 u1] : RIs)) := by
      simpa only [navSpineCode, navHops, List.append_assoc] using hb
    let pk := spinePtr J.m0 (J.m0 (J.fp + (dst + 1))) k
    have hpk_lt : pk + 1 < J.hp := hsp_lt k (by pm_omega)
    have hfpk : Fits w (pk + 1) := J.hfh (by pm_omega)
    have hbS : BlockAt p (o + (4 + 2 * k)) [.bin .add u1 u1 u4, .load u1 u1] := by
      simpa only [navSpineCode_length] using hb'.right
    refine detTAt_intro fun c hA => ?_
    tb_step (navSpine_detTB J k hb'.left bs hslot (fun j hj => hsp_lt j (by pm_omega))) hA => c1 ⟨hA1, hu1, hu4⟩
    have hm1 : c1.data.mem (pk + 1) = J.m0 (pk + 1) := hA1.low _ hpk_lt
    change c1.data.regs u1 = pk at hu1
    gs_end_ns hbS [] [hu1, hu4, hm1] => c2 hq2 hr2 hm2
    exact ⟨appendSt_sym_ns hA1 hq2 hr2 hm2, by csym_reg hr2 [hu1, hu4, hm1]; rfl, (csym_reg_keep hr2 u4).trans hu4⟩

@[expose] def emitSpineBoolCode (dst k : Nat) : List (RAMInstr numRegs) :=
  navSpineCode dst k ++ ([.load u3 u1] : RIs) ++ emitFieldCode 1
@[simp] theorem emitSpineBoolCode_length (dst k : Nat) : (emitSpineBoolCode dst k).length = 21 + 2 * k := by
  simp [emitSpineBoolCode]; pm_omega

private theorem emitSpineBool_detTB {o dst k : Nat} (J : JoinCtx w)
    (hb : BlockAt p o (emitSpineBoolCode dst k)) (bs0 : List Bool) (b : Bool)
    (hslot : J.fp + (dst + 1) < J.hp)
    (hsp_lt : ∀ j ≤ k, spinePtr J.m0 (J.m0 (J.fp + (dst + 1))) j + 1 < J.hp)
    (hval : J.m0 (spinePtr J.m0 (J.m0 (J.fp + (dst + 1))) k) = if b then 1 else 0)
    (hlen : bs0.length + 1 ≤ J.L) :
    DetTB (spec := spec) w M p o (21 + 2 * k) (J.app bs0) (fun _ c' => J.app (bs0 ++ [b]) c')
      (21 + 2 * k) (fun _ => J.B0) := by
  have hw := J.hw; have hB := J.hB; let pk := spinePtr J.m0 (J.m0 (J.fp + (dst + 1))) k
  have hpk_lt : pk < J.hp := by have := hsp_lt k le_rfl; pm_omega
  det_split hb [emitSpineBoolCode] => [hbN, hbL, hbE]
  refine detTAt_intro fun c hA => ?_
  tb_step (navSpine_detTB J k hbN bs0 hslot (fun j hj => hsp_lt j (by pm_omega))) hA => c1 ⟨hA1, hu1, _⟩
  have hmpk : c1.data.mem pk = if b then 1 else 0 := (hA1.low pk hpk_lt).trans hval
  change c1.data.regs u1 = pk at hu1
  gs_step_ns 1 hbL [] [hu1, hmpk] => c2 hq2 hr2 hm2
  tb_end (emitField_detTB (spec := spec) (M := M) J hbE (if b then 1 else 0) bs0 [b] le_rfl (by pm_omega)
      (by cases b <;> norm_num) rfl (fun t ht => by obtain rfl : t = 0 := (by pm_omega); cases b <;> rfl) hlen)
    ⟨appendSt_sym_ns hA1 hq2 hr2 hm2, by csym_reg hr2 [hu1, hmpk]⟩ => c3 h
  exact h.1

@[expose] def emitSpineBlobCode (dst k shift o : Nat) : List (RAMInstr numRegs) :=
  navSpineCode dst k ++ ([.load u1 u1] : RIs) ++ emitRawBlobCode shift (o + (5 + 2 * k))
@[simp] theorem emitSpineBlobCode_length (dst k shift o : Nat) :
    (emitSpineBlobCode dst k shift o).length = 52 + 2 * k := by
  simp [emitSpineBlobCode, emitRawBlobCode_length]; pm_omega

private theorem emitSpineBlob_detTB {o dst k shift : Nat} (J : JoinCtx w)
    (hb : BlockAt p o (emitSpineBlobCode dst k shift o)) (K ptr : Nat) (bs0 blob_bs : List Bool)
    (hslot : J.fp + (dst + 1) < J.hp)
    (hsp_lt : ∀ j ≤ k, spinePtr J.m0 (J.m0 (J.fp + (dst + 1))) j + 1 < J.hp)
    (hval : J.m0 (spinePtr J.m0 (J.m0 (J.fp + (dst + 1))) k) = ptr)
    (hshift : shift ≤ 8) (h8K : 1 <<< shift = 8 * K) (hblob_len : blob_bs.length = 8 * K)
    (hblob : BlobAt w J.m0 J.hb_base J.hp ptr blob_bs) (hlen : bs0.length + 8 * K ≤ J.L) :
    DetTB (spec := spec) w M p o (52 + 2 * k) (J.app bs0) (fun _ c' => J.app (bs0 ++ blob_bs) c')
      (K * 42 + 11 + 2 * k) (fun _ => J.B0) := by
  have hw := J.hw; have hB := J.hB; let pk := spinePtr J.m0 (J.m0 (J.fp + (dst + 1))) k
  have hpk_lt : pk < J.hp := by have := hsp_lt k le_rfl; pm_omega
  det_split hb [emitSpineBlobCode] => [hbN, hbL, hbE0]
  have hbE : BlockAt p (o + (5 + 2 * k)) (emitRawBlobCode shift (o + (5 + 2 * k))) := by
    simpa only [show o + (4 + 2 * k) + 1 = o + (5 + 2 * k) by pm_omega] using hbE0
  refine detTAt_intro fun c hA => ?_
  tb_step (navSpine_detTB J k hbN bs0 hslot (fun j hj => hsp_lt j (by pm_omega))) hA => c1 ⟨hA1, hu1, _⟩
  have hmpk : c1.data.mem pk = ptr := (hA1.low pk hpk_lt).trans hval
  change c1.data.regs u1 = pk at hu1
  gs_step_ns 1 hbL [] [hu1, hmpk] => c2 hq2 hr2 hm2
  tb_end (J.emitRaw hbE ptr K bs0 blob_bs hshift h8K hblob_len hblob hlen)
    ⟨appendSt_sym_ns hA1 hq2 hr2 hm2, by csym_reg hr2 [hu1, hmpk]⟩ => c3 h
  exact h.1

private theorem emitSpineOpt_detTB {α : Type} {o dst k lSome tSome tTot : Nat} (J : JoinCtx w)
    {bs0 : List Bool} {opt : Option α} {encO : Option α → List Bool} {someCode : List (RAMInstr numRegs)}
    (hb : BlockAt p o (navSpineCode dst k ++ ([.load u2 u1, .const u4 0] : RIs) ++
      iteBlk (.eq u2 u4) someCode emitFalseCode (o + (6 + 2 * k))))
    (hlSome : someCode.length = lSome) (hslot : J.fp + (dst + 1) < J.hp)
    (hsp_lt : ∀ j ≤ k, spinePtr J.m0 (J.m0 (J.fp + (dst + 1))) j + 1 < J.hp)
    (hlen : bs0.length + (encO opt).length ≤ J.L)
    (hNone : opt = none → J.m0 (spinePtr J.m0 (J.m0 (J.fp + (dst + 1))) k) = 0 ∧ encO none = [false])
    (hSome : ∀ a, opt = some a →
      0 < J.m0 (spinePtr J.m0 (J.m0 (J.fp + (dst + 1))) k) ∧
      (BlockAt p (o + (6 + 2 * k) + 1) someCode →
        DetTB (spec := spec) w M p (o + (6 + 2 * k) + 1) lSome
          (fun c => J.app bs0 c ∧ c.data.regs u2 = J.m0 (spinePtr J.m0 (J.m0 (J.fp + (dst + 1))) k))
          (fun _ c' => J.app (bs0 ++ encO (some a)) c') tSome (fun _ => J.B0)))
    (ht : (6 + 2 * k) + max 19 (tSome + 2) ≤ tTot) :
    DetTB (spec := spec) w M p o (6 + 2 * k + (lSome + 2 + 17)) (J.app bs0)
      (fun _ c' => J.app (bs0 ++ encO opt) c') tTot (fun _ => J.B0) := by
  have hw := J.hw; have hB := J.hB; let pk := spinePtr J.m0 (J.m0 (J.fp + (dst + 1))) k
  have hpk_lt : pk < J.hp := by have := hsp_lt k le_rfl; pm_omega
  det_split hb => [hbN, hbL, hbIte0]
  have hbIte : BlockAt p (o + (6 + 2 * k)) (iteBlk (.eq u2 u4) someCode emitFalseCode (o + (6 + 2 * k))) := by
    simpa only [show o + (4 + 2 * k) + 2 = o + (6 + 2 * k) by pm_omega] using hbIte0
  obtain ⟨hbr, hbSome, hj, hbNone⟩ := blockAt_iteBlk_parts hbIte
  refine detTAt_intro fun c hA => ?_
  tb_step (navSpine_detTB J k hbN bs0 hslot (fun j hj' => hsp_lt j (by pm_omega))) hA => c1 ⟨hA1, hu1, _⟩
  have hmpk : c1.data.mem pk = J.m0 pk := hA1.low pk hpk_lt
  change c1.data.regs u1 = pk at hu1
  gs_step_ns 2 hbL [] [hu1, hmpk] => c2 hq2 hr2 hm2
  have hA2 : J.app bs0 c2 := appendSt_sym_ns hA1 hq2 hr2 hm2
  have hu2 : c2.data.regs u2 = J.m0 pk := by csym_reg hr2 [hu1, hmpk]
  have hu4 : c2.data.regs u4 = 0 := by csym_reg hr2 []
  refine detTAt_reidx (o' := o + (6 + 2 * k)) (L' := someCode.length + 2 + 17) ?_ (by pm_omega) (by pm_omega) le_rfl
  cases opt with
  | none =>
    obtain ⟨hm0, henc⟩ := hNone rfl; rw [henc] at hlen ⊢
    refine detTAt_rawIte_true hbr hj (by simp [condHolds, hu2, hu4, pk, hm0]) ?_ (by simp) (by pm_omega)
    tb_end (J.emitFalse hbNone bs0 hlen) (appendSt_goto _ hA2) => c3 h
    exact h.1
  | some a =>
    obtain ⟨hpos, hS⟩ := hSome a rfl
    refine detTAt_rawIte_false hbr hj (by simp [condHolds, hu2, hu4, pk]; pm_omega) ?_ (by simp) (by pm_omega)
    tb_end (hS hbSome) ⟨appendSt_goto _ hA2, hu2⟩ => c3 h
    exact appendSt_goto _ h

@[expose] def remIdSomeCode (o : Nat) : List (RAMInstr numRegs) :=
  ([.load xF u2] : RIs) ++ emitTrueCode ++ ([.copy u1 xF] : RIs) ++ emitRawBlobCode 8 (o + 19)
@[expose] def emitRemIdCode (dst o : Nat) : List (RAMInstr numRegs) :=
  navSpineCode dst 3 ++ ([.load u2 u1, .const u4 0] : RIs) ++
    (.branch (.eq u2 u4) (o + 80) :: remIdSomeCode (o + 13) ++ .jump (o + 97) :: emitFalseCode)
@[simp] theorem remIdSomeCode_length (o : Nat) : (remIdSomeCode o).length = 66 := rfl
@[simp] theorem emitRemIdCode_length (dst o : Nat) : (emitRemIdCode dst o).length = 97 := by
  clen emitRemIdCode [navSpineCode_length, remIdSomeCode_length, emitFalseCode_length]

private theorem emitRemId_detTB {o dst : Nat} (J : JoinCtx w) (hb : BlockAt p o (emitRemIdCode dst o))
    (bs0 : List Bool) (remId? : Option IdentityKey) (hslot : J.fp + (dst + 1) < J.hp)
    (hsp_lt : ∀ j ≤ 3, spinePtr J.m0 (J.m0 (J.fp + (dst + 1))) j + 1 < J.hp)
    (hRepr : Repr w (@sEnc (atomicSig 0 Empty) _) J.hb_base J.hp J.m0 (.opt (.base .idKey)) remId?
      (J.m0 (spinePtr J.m0 (J.m0 (J.fp + (dst + 1))) 3)))
    (hlen : bs0.length + (BitCodec.encode remId?).length ≤ J.L) :
    DetTB (spec := spec) w M p o 97 (J.app bs0)
      (fun _ c' => J.app (bs0 ++ BitCodec.encode remId?) c') 1385 (fun _ => J.B0) := by
  have hw := J.hw; have hB := J.hB
  have hb' : BlockAt p o (navSpineCode dst 3 ++ ([.load u2 u1, .const u4 0] : RIs) ++
      iteBlk (.eq u2 u4) (remIdSomeCode (o + 13)) emitFalseCode (o + 12)) := by
    simpa only [emitRemIdCode, iteBlk, remIdSomeCode_length, emitFalseCode_length,
      List.cons_append, Nat.add_assoc, Nat.reduceAdd] using hb
  refine (emitSpineOpt_detTB (o := o) (dst := dst) (k := 3) (lSome := 66) (tSome := 1369) (tTot := 1385) J
    (encO := BitCodec.encode) (someCode := remIdSomeCode (o + 13)) hb' (remIdSomeCode_length _) hslot hsp_lt hlen
    (fun h => by subst h; exact ⟨hRepr, rfl⟩) (fun ik h => ?_) (by pm_omega))
  subst h; set box := J.m0 (spinePtr J.m0 (J.m0 (J.fp + (dst + 1))) 3)
  obtain ⟨hbox_pos, _, hbox_hp, _, _, hblob_ik⟩ := hRepr
  refine ⟨hbox_pos, fun hbSome => detTAt_intro fun c ⟨hA, hu2⟩ => ?_⟩
  set ik_ptr := J.m0 box; have hlen_ik := encode_identityKey_len ik
  have hlen_some : bs0.length + 257 ≤ J.L := by
    change bs0.length + (true :: BitCodec.encode ik).length ≤ J.L at hlen
    rw [List.length_cons, hlen_ik] at hlen; exact hlen
  have hmbox : c.data.mem box = ik_ptr := hA.low box (by pm_omega)
  det_split hbSome [remIdSomeCode] => [hbLd, hbT, hbCp, hbRaw]
  gs_step_ns 1 hbLd [] [hu2, hmbox] => c1 hq1 hr1 hm1
  have hxF1 : c1.data.regs xF = ik_ptr := by csym_reg hr1 [hu2, hmbox]
  tb_step (J.emitTrue hbT bs0 (by pm_omega)) (appendSt_sym_ns hA hq1 hr1 hm1) => c2 ⟨hA2, _, hk2⟩
  have hxF2 : c2.data.regs xF = ik_ptr := (hk2 xF (by decide) (by decide)).trans hxF1
  gs_step_ns 1 hbCp [] [hxF2] => c3 hq3 hr3 hm3
  tb_end (J.emitRaw hbRaw ik_ptr 32 (bs0 ++ [true]) (BitCodec.encode ik) le_rfl (by decide) hlen_ik hblob_ik (by simp; pm_omega))
    ⟨appendSt_sym_ns hA2 hq3 hr3 hm3, by csym_reg hr3 [hxF2]⟩ => c4 ⟨hA4, _⟩
  change J.app (bs0 ++ (true :: BitCodec.encode ik)) _; simpa [List.append_assoc] using hA4

@[expose] def scPubNav  : List (RAMInstr numRegs) := [.load u1 regHp, .load u1 u1, .load u1 u1]
@[expose] def scPrivNav : List (RAMInstr numRegs) := [.load u1 regHp, .load u1 u1, .const u4 1, .bin .add u1 u1 u4, .load u1 u1]
@[expose] def scCkNav   : List (RAMInstr numRegs) := [.load u1 regHp, .const u4 1, .bin .add u1 u1 u4, .load u1 u1, .load u1 u1]
@[expose] def scIdxNav  : List (RAMInstr numRegs) := [.load u1 regHp, .const u4 1, .bin .add u1 u1 u4, .load u1 u1, .bin .add u1 u1 u4, .load u1 u1]

@[expose] def scSomeCode (o : Nat) : List (RAMInstr numRegs) :=
  ([.load u1 u2, .store regHp u1] : RIs) ++ emitTrueCode ++
    (scPubNav ++ emitRawBlobCode 8 (o + 22)) ++ (scPrivNav ++ emitRawBlobCode 8 (o + 74)) ++
    (scCkNav ++ emitRawBlobCode 8 (o + 126)) ++ (scIdxNav ++ emitRawBlobCode 5 (o + 179))

@[expose] def emitScCode (dst o : Nat) : List (RAMInstr numRegs) :=
  navSpineCode dst 9 ++ ([.load u2 u1, .const u4 0] : RIs) ++
    (.branch (.eq u2 u4) (o + 252) :: scSomeCode (o + 25) ++ .jump (o + 269) :: emitFalseCode)

@[simp] theorem scPubNav_length : scPubNav.length = 3 := rfl
@[simp] theorem scPrivNav_length : scPrivNav.length = 5 := rfl
@[simp] theorem scCkNav_length : scCkNav.length = 5 := rfl
@[simp] theorem scIdxNav_length : scIdxNav.length = 6 := rfl
@[simp] theorem scSomeCode_length (o : Nat) : (scSomeCode o).length = 226 := by
  clen scSomeCode [emitTrueCode_length, scPubNav_length, scPrivNav_length, scCkNav_length, scIdxNav_length, emitRawBlobCode_length]
@[simp] theorem emitScCode_length (dst o : Nat) : (emitScCode dst o).length = 269 := by
  clen emitScCode [navSpineCode_length, scSomeCode_length, emitFalseCode_length]

private theorem emitSc_detTB {ℓ : Nat} {Pt : Type} [BitCodec Pt] {o dst : Nat} (J : JoinCtx w)
    (hb : BlockAt p o (emitScCode dst o)) (bs0 : List Bool)
    (sc? : Option (drSenderChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (hslot : J.fp + (dst + 1) < J.hp)
    (hsp_lt : ∀ j ≤ 9, spinePtr J.m0 (J.m0 (J.fp + (dst + 1))) j + 1 < J.hp)
    (hRepr : Repr w (@sEnc (atomicSig ℓ Pt) _) J.hb_base J.hp J.m0
      (.opt (drSenderChainT (ℓ := ℓ) (Pt := Pt))) sc? (J.m0 (spinePtr J.m0 (J.m0 (J.fp + (dst + 1))) 9)))
    (hlen : bs0.length + (encOptSenderChain sc?).length ≤ J.L) :
    DetTB (spec := spec) w M p o 269 (J.app bs0) (fun _ c' => J.app (bs0 ++ encOptSenderChain sc?) c')
      4300 (fun _ => J.B0) := by
  have hw := J.hw; have hB := J.hB; have ⟨_, hFH⟩ := J.hSF
  have hb' : BlockAt p o (navSpineCode dst 9 ++ ([.load u2 u1, .const u4 0] : RIs) ++
      iteBlk (.eq u2 u4) (scSomeCode (o + 25)) emitFalseCode (o + 24)) := by
    simpa only [emitScCode, iteBlk, scSomeCode_length, emitFalseCode_length, List.cons_append, Nat.add_assoc, Nat.reduceAdd] using hb
  refine emitSpineOpt_detTB (o := o) (dst := dst) (k := 9) (lSome := 226) (tSome := 4273) (tTot := 4300) J
    (encO := encOptSenderChain) (someCode := scSomeCode (o + 25)) hb' (scSomeCode_length _) hslot hsp_lt hlen
    (fun h => by subst h; exact ⟨hRepr, rfl⟩) (fun sc h => ?_) (by pm_omega)
  subst h; rcases sc with ⟨⟨pub, priv⟩, ⟨ck, idx⟩⟩
  set box := J.m0 (spinePtr J.m0 (J.m0 (J.fp + (dst + 1))) 9)
  obtain ⟨hbox_pos, _, hbox_hp, _, _, hsc_hp, ⟨_, _, hp1_hp, ⟨_, _, hbPub⟩, ⟨_, _, hbPriv⟩⟩,
    ⟨_, _, hp2_hp, ⟨_, _, hbCk⟩, ⟨_, _, hbIdx⟩⟩⟩ := hRepr
  refine ⟨hbox_pos, fun hbSome => detTAt_intro fun c ⟨hA, hu2⟩ => ?_⟩
  set sc_ptr := J.m0 box; set p1 := J.m0 sc_ptr; set p2 := J.m0 (sc_ptr + 1)
  have hl1 := encode_publicKey_len pub; have hl2 := encode_bv_length priv
  have hl3 := encode_bv_length ck; have hl4 := encode_bv_length idx
  have hlen_sc : bs0.length + 801 ≤ J.L := by
    simp only [encOptSenderChain, encSenderChainVal, List.length_cons, List.length_append, hl1, hl2, hl3, hl4] at hlen; pm_omega
  have hhp := hA.hp; have hmbox : c.data.mem box = sc_ptr := hA.low box (by pm_omega)
  have hbS : BlockAt p (o + 25) (([.load u1 u2, .store regHp u1] : RIs) ++ (emitTrueCode ++
      ((scPubNav ++ emitRawBlobCode 8 (o + 25 + 22)) ++ ((scPrivNav ++ emitRawBlobCode 8 (o + 25 + 74)) ++
        ((scCkNav ++ emitRawBlobCode 8 (o + 25 + 126)) ++ (scIdxNav ++ emitRawBlobCode 5 (o + 25 + 179))))))) := by
    unfold scSomeCode at hbSome; simpa only [List.append_assoc] using hbSome
  det_split! hbS => [hbPre, hbT, hbPubB0, hbPrivB0, hbCkB0, hbIdxB0]
  gs_step 2 hbPre [] [hhp, hu2, hmbox] => c1 hq1 hr1 hm1
  csym_eval [hhp, hu2, hmbox] at hm1
  tb_step (J.emitTrue hbT bs0 (by pm_omega)) (appendSt_sym hA hq1 hr1 (fun _ ha => by rw [hm1]; pm_upd_fast)) => c2 ⟨hA2, hm2, _⟩
  have hs2 : c2.data.mem J.hp = sc_ptr := (hm2 J.hp (by pm_omega)).trans (by rw [hm1, Function.update_self])
  let bs1 := bs0 ++ [true]; let bs2 := bs1 ++ BitCodec.encode pub
  let bs3 := bs2 ++ BitCodec.encode priv; let bs4 := bs3 ++ BitCodec.encode ck
  have stepSc : ∀ {o1 o2 ln shift a1 a2 : Nat} {nav : RIs} {regs : SymRegs numRegs} {sObl tObl : List (SymExpr numRegs)}
      {steps : Nat} {bs blob : List Bool} (K : Nat),
      BlockAt p o1 (nav ++ emitRawBlobCode shift o2) → o2 = o1 + ln → nav.length = ln → steps = ln →
      symExecC nav (SymState.init numRegs) = some ⟨regs, .init, sObl, tObl, steps⟩ →
      shift ≤ 8 → 1 <<< shift = 8 * K → blob.length = 8 * K → BlobAt w J.m0 J.hb_base J.hp (J.m0 a2) blob →
      bs.length + 8 * K ≤ J.L → a1 < J.hp → a2 < J.hp →
      (∀ s : RAMCfg numRegs, s.data.regs regHp = J.hp → s.data.mem J.hp = sc_ptr → s.data.mem a1 = J.m0 a1 → s.data.mem a2 = J.m0 a2 →
        SafeAllObls w s.data sObl ∧ TouchAllObls J.B0 s.data tObl ∧ SymRegs.eval regs s.data u1 = J.m0 a2) →
      (appRegs.all (fun r => !SymRegs.hasReg regs r) = true) →
      JDet (spec := spec) (M := M) (p := p) J o1 (ln + 47) (fun s => J.app bs s ∧ s.data.mem J.hp = sc_ptr)
        (fun _ s' => J.app (bs ++ blob) s' ∧ s'.data.mem J.hp = sc_ptr) (ln + (K * 42 + 6)) :=
    fun K hbX ho2 hln hst hrun hsh h8K hbl hblob hle ha1 ha2 hOb hAp =>
      detTAt_intro fun s ⟨hAs, hs⟩ => by
        tb_end (navEmitRaw_detTB (spec := spec) (M := M) J (ho2 ▸ hbX) hln hrun (fun s => s.data.mem J.hp = sc_ptr)
            (J.m0 _) K _ _ hsh h8K hbl hblob hle
            (fun s hAs hs => hOb s hAs.hp hs (hAs.low _ ha1) (hAs.low _ ha2)) hst hAp) ⟨hAs, hs⟩ => s' ⟨hA', hm'⟩
        exact ⟨hA', (hm' J.hp (by pm_omega)).trans hs⟩
  tb_step (stepSc (a1 := sc_ptr) (a2 := p1) (bs := bs1) 32 hbPubB0 (by pm_omega) scPubNav_length rfl (by csym_run_d scPubNav) le_rfl (by decide) hl1 hbPub
      (by simp only [bs1, List.length_append, List.length_singleton]; pm_omega) (by pm_omega) (by pm_omega)
      (fun s h1 hs h2 h3 => ⟨by gs_safe [h1, h2, h3, hs], by pm_csym_touch [h1, h2, h3, hs], by simp +decide only [SymRegs.eval, SymRegs.get, ite_true]; dsimp only [SymExpr.eval, SymMem.eval]; rw [h1, hs, h2, h3]⟩) rfl)
    ⟨hA2, hs2⟩ => c4 ⟨hA4, hs4⟩
  tb_step (stepSc (a1 := sc_ptr) (a2 := p1 + 1) (bs := bs2) 32 hbPrivB0 (by pm_omega) scPrivNav_length rfl (by csym_run_d scPrivNav) le_rfl (by decide) hl2 hbPriv
      (by simp only [bs2, bs1, List.length_append, List.length_singleton, hl1]; pm_omega) (by pm_omega) (by pm_omega)
      (fun s h1 hs h2 h3 => ⟨by gs_safe [h1, h2, h3, hs], by pm_csym_touch [h1, h2, h3, hs], by simp +decide only [SymRegs.eval, SymRegs.get, ite_true, ite_false]; dsimp only [SymExpr.eval, SymMem.eval, RAMBinOp.eval]; rw [h1, hs, h2, h3]⟩) rfl)
    ⟨hA4, hs4⟩ => c6 ⟨hA6, hs6⟩
  tb_step (stepSc (a1 := sc_ptr + 1) (a2 := p2) (bs := bs3) 32 hbCkB0 (by pm_omega) scCkNav_length rfl (by csym_run_d scCkNav) le_rfl (by decide) hl3 hbCk
      (by simp only [bs3, bs2, bs1, List.length_append, List.length_singleton, hl1, hl2]; pm_omega) (by pm_omega) (by pm_omega)
      (fun s h1 hs h2 h3 => ⟨by gs_safe [h1, h2, h3, hs], by pm_csym_touch [h1, h2, h3, hs], by simp +decide only [SymRegs.eval, SymRegs.get, ite_true, ite_false]; dsimp only [SymExpr.eval, SymMem.eval, RAMBinOp.eval]; rw [h1, hs, h2, h3]⟩) rfl)
    ⟨hA6, hs6⟩ => c8 ⟨hA8, hs8⟩
  tb_end (stepSc (a1 := sc_ptr + 1) (a2 := p2 + 1) (bs := bs4) 4 hbIdxB0 (by pm_omega) scIdxNav_length rfl (by csym_run_d scIdxNav) (by pm_omega) (by decide) hl4 hbIdx
      (by simp only [bs4, bs3, bs2, bs1, List.length_append, List.length_singleton, hl1, hl2, hl3]; pm_omega) (by pm_omega) (by pm_omega)
      (fun s h1 hs h2 h3 => ⟨by gs_safe [h1, h2, h3, hs], by pm_csym_touch [h1, h2, h3, hs], by simp +decide only [SymRegs.eval, SymRegs.get, ite_true, ite_false]; dsimp only [SymExpr.eval, SymMem.eval, RAMBinOp.eval]; rw [h1, hs, h2, h3]⟩) rfl)
    ⟨hA8, hs8⟩ => c10 ⟨hA10, _⟩
  exact (show bs4 ++ BitCodec.encode idx = bs0 ++ encOptSenderChain (some ((pub, priv), (ck, idx))) by
    simp [bs4, bs3, bs2, bs1, encOptSenderChain, encSenderChainVal, List.append_assoc]) ▸ hA10

end JoinStages1to7

/-! ## 7. `.ghostStateJoin` stages 8–12 (`rcs.take 5`, `pend`, `pqSt`, `ep`, `cEps`) -/

section JoinStages8to12

@[expose] def emitPqStCode (dst o : Nat) : List (RAMInstr numRegs) := navSpineCode dst 11 ++ emitBytesCode (o + 26)
@[simp] theorem emitPqStCode_length (dst o : Nat) : (emitPqStCode dst o).length = 86 := by
  clen emitPqStCode [navSpineCode_length, emitBytesCode_length]

@[expose] def emitEpCode (dst o : Nat) : List (RAMInstr numRegs) := navSpineCode dst 7 ++ ([.load xF u1] : RIs) ++ emitNatCode (o + 19)
@[simp] theorem emitEpCode_length (dst o : Nat) : (emitEpCode dst o).length = 101 := by
  clen emitEpCode [navSpineCode_length, emitNatCode_length]

@[expose] def cEpsInitCode : List (RAMInstr numRegs) :=
  [.load u1 u1, .load u2 u1, .store regHp u2,
   .bin .add u1 u1 u4, .load u5 u1, .bin .add u3 regHp u4, .store u3 u5, .const u4 0]
@[expose] def cEpsSetup (dst : Nat) : List (RAMInstr numRegs) := navSpineCode dst 8 ++ cEpsInitCode
@[expose] def cEpsLoadCell : List (RAMInstr numRegs) :=
  [.const u4 1, .bin .add u3 regHp u4, .load u1 u3, .load xF u1, .bin .add u1 u1 u4, .load u5 u1, .store u3 u5]
@[expose] def cEpsDec : List (RAMInstr numRegs) :=
  [.const u4 1, .load u2 regHp, .bin .sub u2 u2 u4, .store regHp u2, .const u4 0]
@[expose] def cEpsBody (oB : Nat) : List (RAMInstr numRegs) :=
  emitTrueCode ++ cEpsLoadCell ++ emitNatCode (oB + 24) ++ cEpsDec
@[expose] def cEpsLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u2 u4) (oL + 113) :: cEpsBody (oL + 1) ++ ([.jump oL] : RIs)
@[expose] def emitCEpsCode (dst o : Nat) : List (RAMInstr numRegs) :=
  cEpsSetup dst ++ cEpsLoop (o + 28) ++ emitFalseCode

@[simp] private theorem cEpsInitCode_length : cEpsInitCode.length = 8 := rfl
@[simp] private theorem cEpsLoadCell_length : cEpsLoadCell.length = 7 := rfl
@[simp] private theorem cEpsDec_length : cEpsDec.length = 5 := rfl
@[simp] theorem cEpsSetup_length (dst : Nat) : (cEpsSetup dst).length = 28 := by clen cEpsSetup [navSpineCode_length, cEpsInitCode_length]
@[simp] theorem cEpsBody_length (oB : Nat) : (cEpsBody oB).length = 111 := by clen cEpsBody [emitTrueCode_length, cEpsLoadCell_length, emitNatCode_length, cEpsDec_length]
@[simp] theorem cEpsLoop_length (oL : Nat) : (cEpsLoop oL).length = 113 := by clen cEpsLoop [cEpsBody_length]
@[simp] theorem emitCEpsCode_length (dst o : Nat) : (emitCEpsCode dst o).length = 158 := by clen emitCEpsCode [cEpsSetup_length, cEpsLoop_length, emitFalseCode_length]

@[expose] def ckSavePair : List (RAMInstr numRegs) := [.load u5 u2, .const u4 3, .bin .add u3 regHp u4, .store u3 u5]
@[expose] def ckKeyNav : List (RAMInstr numRegs) := [.const u4 3, .bin .add u3 regHp u4, .load u5 u3, .load u1 u5]
@[expose] def ckIdxNav : List (RAMInstr numRegs) := [.const u4 3, .bin .add u3 regHp u4, .load u5 u3, .const u4 1, .bin .add u5 u5 u4, .load u1 u5]
@[expose] def ckSomeCode (oCK : Nat) : List (RAMInstr numRegs) :=
  ckSavePair ++ emitTrueCode ++ (ckKeyNav ++ emitRawBlobCode 8 (oCK + 25)) ++ (ckIdxNav ++ emitRawBlobCode 5 (oCK + 78))
@[expose] def ckIteCode (oCKI : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u2 u4) (oCKI + 127) :: ckSomeCode (oCKI + 1) ++ .jump (oCKI + 144) :: emitFalseCode

@[expose] def mkSetup : List (RAMInstr numRegs) :=
  [.const u4 2, .bin .add u3 regHp u4, .load u1 u3, .const u4 1, .bin .add u1 u1 u4,
   .load u1 u1, .load u2 u1, .store u3 u2, .bin .add u1 u1 u4, .load u5 u1,
   .bin .add u3 u3 u4, .store u3 u5, .const u4 0]
@[expose] def mkSeedNav : List (RAMInstr numRegs) :=
  [.const u4 3, .bin .add u3 regHp u4, .load u5 u3, .load u5 u5, .load u1 u5]
@[expose] def mkCtrNav : List (RAMInstr numRegs) :=
  [.const u4 3, .bin .add u3 regHp u4, .load u2 u3, .load u5 u2, .const u4 1,
   .bin .add u2 u2 u4, .load u2 u2, .store u3 u2, .bin .add u5 u5 u4, .load u1 u5]
@[expose] def mkDec : List (RAMInstr numRegs) :=
  [.const u4 2, .bin .add u3 regHp u4, .load u2 u3, .const u4 1, .bin .sub u2 u2 u4, .store u3 u2, .const u4 0]
@[expose] def mkBody (oMB : Nat) : List (RAMInstr numRegs) :=
  emitTrueCode ++ mkSeedNav ++ emitFramedBv256Code (oMB + 22) ++ mkCtrNav ++ emitRawBlobCode 5 (oMB + 98) ++ mkDec
@[expose] def mkLoop (oML : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u2 u4) (oML + 154) :: mkBody (oML + 1) ++ ([.jump oML] : RIs)
@[expose] def mkSectionCode (oMS : Nat) : List (RAMInstr numRegs) :=
  mkSetup ++ mkLoop (oMS + 13) ++ emitFalseCode

@[expose] def rcInitCode : List (RAMInstr numRegs) :=
  [.load u1 u1, .load u2 u1, .const u5 5, .bin .sub u5 u2 u5, .bin .sub u2 u2 u5,
   .store regHp u2, .bin .add u1 u1 u4, .load u5 u1, .bin .add u3 regHp u4, .store u3 u5, .const u4 0]
@[expose] def rcSetup (dst : Nat) : List (RAMInstr numRegs) := navSpineCode dst 10 ++ rcInitCode
@[expose] def rcHeadNav : List (RAMInstr numRegs) :=
  [.const u4 1, .bin .add u3 regHp u4, .load u2 u3, .load u5 u2,
   .bin .add u2 u2 u4, .load u2 u2, .store u3 u2, .load u1 u5,
   .bin .add u5 u5 u4, .load u5 u5, .bin .add u3 u3 u4, .store u3 u5]
@[expose] def ckLoadCode : List (RAMInstr numRegs) :=
  [.const u4 2, .bin .add u3 regHp u4, .load u1 u3, .load u2 u1, .const u4 0]
@[expose] def rcBody (oRB : Nat) : List (RAMInstr numRegs) :=
  emitTrueCode ++ rcHeadNav ++ emitRawBlobCode 8 (oRB + 29) ++
    ckLoadCode ++ ckIteCode (oRB + 81) ++ mkSectionCode (oRB + 225) ++ cEpsDec
@[expose] def rcLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq u2 u4) (oL + 416) :: rcBody (oL + 1) ++ ([.jump oL] : RIs)
@[expose] def emitRecvChainsCode (dst o : Nat) : List (RAMInstr numRegs) :=
  rcSetup dst ++ rcLoop (o + 35) ++ emitFalseCode

@[simp] private theorem ckSavePair_length : ckSavePair.length = 4 := rfl
@[simp] private theorem ckKeyNav_length : ckKeyNav.length = 4 := rfl
@[simp] private theorem ckIdxNav_length : ckIdxNav.length = 6 := rfl
@[simp] private theorem mkSetup_length : mkSetup.length = 13 := rfl
@[simp] private theorem mkSeedNav_length : mkSeedNav.length = 5 := rfl
@[simp] private theorem mkCtrNav_length : mkCtrNav.length = 10 := rfl
@[simp] private theorem mkDec_length : mkDec.length = 7 := rfl
@[simp] private theorem rcInitCode_length : rcInitCode.length = 11 := rfl
@[simp] private theorem rcHeadNav_length : rcHeadNav.length = 12 := rfl
@[simp] private theorem ckLoadCode_length : ckLoadCode.length = 5 := rfl
@[simp] theorem ckSomeCode_length (oCK : Nat) : (ckSomeCode oCK).length = 125 := by
  clen ckSomeCode [ckSavePair_length, emitTrueCode_length, ckKeyNav_length, ckIdxNav_length, emitRawBlobCode_length]
@[simp] theorem ckIteCode_length (oCKI : Nat) : (ckIteCode oCKI).length = 144 := by clen ckIteCode [ckSomeCode_length, emitFalseCode_length]
@[simp] theorem mkBody_length (oMB : Nat) : (mkBody oMB).length = 152 := by
  clen mkBody [emitTrueCode_length, mkSeedNav_length, emitFramedBv256Code_length, mkCtrNav_length, emitRawBlobCode_length, mkDec_length]
@[simp] theorem mkLoop_length (oML : Nat) : (mkLoop oML).length = 154 := by clen mkLoop [mkBody_length]
@[simp] theorem mkSectionCode_length (oMS : Nat) : (mkSectionCode oMS).length = 184 := by clen mkSectionCode [mkSetup_length, mkLoop_length, emitFalseCode_length]
@[simp] theorem rcSetup_length (dst : Nat) : (rcSetup dst).length = 35 := by clen rcSetup [navSpineCode_length, rcInitCode_length]
@[simp] theorem rcBody_length (oRB : Nat) : (rcBody oRB).length = 414 := by
  clen rcBody [emitTrueCode_length, rcHeadNav_length, emitRawBlobCode_length, ckLoadCode_length, ckIteCode_length, mkSectionCode_length, cEpsDec_length]
@[simp] theorem rcLoop_length (oL : Nat) : (rcLoop oL).length = 416 := by clen rcLoop [rcBody_length]
@[simp] theorem emitRecvChainsCode_length (dst o : Nat) : (emitRecvChainsCode dst o).length = 468 := by
  clen emitRecvChainsCode [rcSetup_length, rcLoop_length, emitFalseCode_length]

private abbrev Scr2 (hp s0 s1 : Nat) (m : Nat → Nat) : Prop := m hp = s0 ∧ m (hp + 1) = s1
private abbrev Scr3 (hp s0 s1 s2 : Nat) (m : Nat → Nat) : Prop :=
  m hp = s0 ∧ m (hp + 1) = s1 ∧ m (hp + 2) = s2
private abbrev Scr4 (hp s0 s1 s2 s3 : Nat) (m : Nat → Nat) : Prop :=
  m hp = s0 ∧ m (hp + 1) = s1 ∧ m (hp + 2) = s2 ∧ m (hp + 3) = s3

private theorem scr2_frame {hp s0 s1 : Nat} (m m' : Nat → Nat) (hm : ∀ x, x < hp + 5 → m' x = m x)
    (h : Scr2 hp s0 s1 m) : Scr2 hp s0 s1 m' := ⟨(hm _ (by pm_omega)).trans h.1, (hm _ (by pm_omega)).trans h.2⟩
private theorem scr3_frame {hp s0 s1 s2 : Nat} (m m' : Nat → Nat) (hm : ∀ x, x < hp + 5 → m' x = m x)
    (h : Scr3 hp s0 s1 s2 m) : Scr3 hp s0 s1 s2 m' :=
  ⟨(hm _ (by pm_omega)).trans h.1, (hm _ (by pm_omega)).trans h.2.1, (hm _ (by pm_omega)).trans h.2.2⟩
private theorem scr4_frame {hp s0 s1 s2 s3 : Nat} (m m' : Nat → Nat) (hm : ∀ x, x < hp + 5 → m' x = m x)
    (h : Scr4 hp s0 s1 s2 s3 m) : Scr4 hp s0 s1 s2 s3 m' :=
  ⟨(hm _ (by pm_omega)).trans h.1, (hm _ (by pm_omega)).trans h.2.1,
    (hm _ (by pm_omega)).trans h.2.2.1, (hm _ (by pm_omega)).trans h.2.2.2⟩

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private theorem cEpsDec_detTB {o k s1 : Nat} (J : JoinCtx w) (hb : BlockAt p o cEpsDec)
    (bs : List Bool) (hfk : Fits w k) :
    DetTB (spec := spec) w M p o 5
      (fun c => J.app bs c ∧ Scr2 J.hp (k + 1) s1 c.data.mem)
      (fun _ c' => J.app bs c' ∧ Scr2 J.hp k s1 c'.data.mem ∧ c'.data.regs u2 = k ∧ c'.data.regs u4 = 0)
      5 (fun _ => J.B0) := by
  have hw := J.hw; have hB := J.hB
  refine detTAt_intro fun c ⟨hA, hs0, hs1⟩ => ?_
  have hhp := hA.hp
  gs_end hb [cEpsDec] [hhp, hs0] => c' hq hr hm
  csym_eval [hhp, hs0, Nat.add_sub_cancel] at hm
  exact ⟨appendSt_sym hA hq hr (fun _ ha => by rw [hm]; pm_upd_fast),
    ⟨by rw [hm]; pm_upd_fast, by rw [hm]; pm_upd_fast; exact hs1⟩,
    by csym_reg hr [hhp, hs0, Nat.add_sub_cancel], by csym_reg hr []⟩

private theorem emitPqSt_detTB {o dst : Nat} (J : JoinCtx w) (hb : BlockAt p o (emitPqStCode dst o))
    (bs0 : List Bool) (pqSt : List (BitVec 8)) (hslot : J.fp + (dst + 1) < J.hp)
    (hsp_lt : ∀ j ≤ 10, spinePtr J.m0 (J.m0 (J.fp + (dst + 1))) j + 1 < J.hp)
    (hblob : BlobAt w J.m0 J.hb_base J.hp (spinePtr J.m0 (J.m0 (J.fp + (dst + 1))) 11) (BitCodec.encode pqSt))
    (hlen : bs0.length + (BitCodec.encode pqSt).length ≤ J.L) :
    DetTB (spec := spec) w M p o 86 (J.app bs0) (fun _ c' => J.app (bs0 ++ BitCodec.encode pqSt) c')
      (38 * pqSt.length + 49) (fun _ => J.B0) := by
  have hpq_len : (BitCodec.encode pqSt).length = 9 * pqSt.length + 1 := by rw [encode_eq_fl, List.length_append, fl_length]; rfl
  det_split hb [emitPqStCode] => [hbN, hbB]
  refine detTAt_intro fun c hA => ?_
  tb_step (navSpine_detTB J 11 hbN bs0 hslot (fun j hj => hsp_lt j (by pm_omega))) hA => c1 ⟨hA1, hu1, _⟩
  tb_end (J.emitBytes hbB (spinePtr J.m0 (J.m0 (J.fp + (dst + 1))) 11) bs0 pqSt hblob (by pm_omega)) ⟨hA1, hu1⟩ => c2 h
  exact h.1

private theorem emitEp_detTB {o dst : Nat} (J : JoinCtx w) (hb : BlockAt p o (emitEpCode dst o))
    (ep : Nat) (bs0 : List Bool) (hslot : J.fp + (dst + 1) < J.hp)
    (hsp_lt : ∀ j ≤ 7, spinePtr J.m0 (J.m0 (J.fp + (dst + 1))) j + 1 < J.hp)
    (hval : J.m0 (spinePtr J.m0 (J.m0 (J.fp + (dst + 1))) 7) = ep) (hfep : Fits w ep)
    (hlen : bs0.length + (BitCodec.encode ep).length ≤ J.L) :
    DetTB (spec := spec) w M p o 101 (J.app bs0) (fun _ c' => J.app (bs0 ++ BitCodec.encode ep) c')
      (8 * bits ep + 144) (fun _ => J.B0) := by
  have hw := J.hw; have hB := J.hB; set p7 := spinePtr J.m0 (J.m0 (J.fp + (dst + 1))) 7
  have hp7_lt : p7 < J.hp := by have := hsp_lt 7 le_rfl; pm_omega
  det_split hb [emitEpCode] => [hbN, hbL, hbE]
  refine detTAt_intro fun c hA => ?_
  tb_step (navSpine_detTB J 7 hbN bs0 hslot (fun j hj => hsp_lt j (by pm_omega))) hA => c1 ⟨hA1, hu1, _⟩
  have hmp7 : c1.data.mem p7 = ep := (hA1.low p7 hp7_lt).trans hval; change c1.data.regs u1 = p7 at hu1
  gs_step_ns 1 hbL [] [hu1, hmp7] => c2 hq2 hr2 hm2
  tb_end (J.emitNat hbE ep bs0 hfep hlen) ⟨appendSt_sym_ns hA1 hq2 hr2 hm2, by csym_reg hr2 [hu1, hmp7]⟩ => c3 h
  exact h.1

private theorem emitCEps_detTB {o dst : Nat} (J : JoinCtx w) (hb : BlockAt p o (emitCEpsCode dst o))
    (bs0 : List Bool) (cEps : List Nat) (hslot : J.fp + (dst + 1) < J.hp)
    (hsp_lt : ∀ j ≤ 8, spinePtr J.m0 (J.m0 (J.fp + (dst + 1))) j + 1 < J.hp)
    (hRepr : Repr w (@sEnc (atomicSig 0 Empty) _) J.hb_base J.hp J.m0 (.list .nat) cEps
      (J.m0 (spinePtr J.m0 (J.m0 (J.fp + (dst + 1))) 8)))
    (hlen : bs0.length + ((cEps.flatMap fun e => true :: BitCodec.encode e).length + 1) ≤ J.L) :
    DetTB (spec := spec) w M p o 158 (J.app bs0)
      (fun _ c' => J.app (bs0 ++ ((cEps.flatMap fun e => true :: BitCodec.encode e) ++ [false])) c')
      (50 + (cEps.map fun e => 8 * bits e + 170).sum) (fun _ => J.B0) := by
  have hw := J.hw; have hB := J.hB; have ⟨_, hFH⟩ := J.hSF
  set p8 := spinePtr J.m0 (J.m0 (J.fp + (dst + 1))) 8; set lp := J.m0 p8
  obtain ⟨_, _, hlp_hp, hm_lp, hfcEps_len, hcells⟩ := hRepr
  have hp8_lt : p8 < J.hp := by have := hsp_lt 8 le_rfl; pm_omega
  let oL := o + 28
  det_split hb [emitCEpsCode] => [hbSet, hbL0, hbF]; det_split hbSet [cEpsSetup] => [hbN, hbInit]
  have hbL : BlockAt p oL (forBlk (.eq u2 u4) (cEpsBody (oL + 1)) oL) := by
    simpa only [oL, cEpsLoop, forBlk, whileBlk, cEpsBody_length, List.cons_append, Nat.add_assoc, Nat.reduceAdd] using hbL0
  let fCost : Nat → Nat := fun e => 8 * bits e + 154
  let tB : Nat → Nat := fun k => if h : k + 1 ≤ cEps.length then fCost (cEps[cEps.length - (k + 1)]'(by pm_omega)) else 0
  have hltv := loopT_list_g cEps fCost (fun e => 8 * bits e + 170) (fun e => by simp only [fCost]; pm_omega) cEps.length le_rfl
  simp only [Nat.sub_self, List.drop_zero] at hltv
  refine detTAt_intro fun c hA => ?_
  tb_step (navSpine_detTB J 8 hbN bs0 hslot (fun j hj => hsp_lt j (by pm_omega))) hA => c1 ⟨hA1, hu1, hu4⟩
  have hhp1 := hA1.hp; have hmp8 : c1.data.mem p8 = lp := hA1.low p8 hp8_lt; change c1.data.regs u1 = p8 at hu1
  have hmlp : c1.data.mem lp = cEps.length := (hA1.low lp (by pm_omega)).trans hm_lp
  have hmlp1 := hA1.low (lp + 1) (by pm_omega)
  gs_step 8 hbInit [cEpsInitCode] [hhp1, hu1, hu4, hmp8, hmlp, hmlp1, show lp + 1 ≠ J.hp by pm_omega, Function.update_of_ne] => c2 hq2 hr2 hm2
  csym_eval [hhp1, hu1, hu4, hmp8, hmlp, hmlp1, show lp + 1 ≠ J.hp by pm_omega, Function.update_of_ne] at hm2
  have hLoop := emitListLoop_detTB (spec := spec) (M := M) (oL := oL) (lB := 111) (tLoop := 22 + (cEps.map fun e => 8 * bits e + 170).sum) J hbL
    hbF (cEpsBody_length _) cEps BitCodec.encode bs0
    (fun rem m => Scr2 J.hp rem (cellPtr J.m0 (J.m0 (lp + 1)) (cEps.length - rem)) m) tB
    (fun _ _ hm hS => scr2_frame _ _ hm hS) hlen (fun k hk hbs_len hbody => detTAt_intro fun s ⟨hAs, hscr, _, _⟩ => by
      let j := cEps.length - (k + 1); have hj_lt : j < cEps.length := by pm_omega
      set e_j := cEps[j]'hj_lt; set cell_j := cellPtr J.m0 (J.m0 (lp + 1)) j
      set next_j := cellPtr J.m0 (J.m0 (lp + 1)) (j + 1)
      have hnext_eq : next_j = J.m0 (cell_j + 1) := cellPtr_succ_right J.m0 j (J.m0 (lp + 1))
      obtain ⟨_, hcell_hp, hm_ej, hfej⟩ := hcells j hj_lt
      let bs_cur := bs0 ++ (cEps.take j).flatMap fun e => true :: BitCodec.encode e
      have hbs_len' : bs_cur.length + (1 + (BitCodec.encode e_j).length) ≤ J.L := hbs_len
      have htB_eq : tB k = 8 * bits e_j + 154 := by simp only [tB, hk, ↓reduceDIte, fCost, e_j, j]
      det_split hbody [cEpsBody] => [hbT, hbLd, hbNat, hbDec]
      tb_step (J.emitTrue hbT bs_cur (by pm_omega)) hAs => s1 ⟨hA1', hm1', _⟩
      have hscr1 := scr2_frame _ _ hm1' hscr; have hhp1' := hA1'.hp; have hs1_1 := hscr1.2
      have hmcj : s1.data.mem cell_j = e_j := (hA1'.low cell_j (by pm_omega)).trans hm_ej
      have hmcj1 : s1.data.mem (cell_j + 1) = next_j := (hA1'.low (cell_j + 1) (by pm_omega)).trans hnext_eq.symm
      gs_step 7 hbLd [cEpsLoadCell] [hhp1', hs1_1, hmcj, hmcj1] => s2 hq2' hr2' hm2'
      csym_eval [hhp1', hs1_1, hmcj1] at hm2'
      tb_step (J.emitNat (by simpa only [cEpsLoadCell_length, Nat.add_assoc, Nat.reduceAdd] using hbNat) e_j (bs_cur ++ [true]) hfej
          (by simp only [List.length_append, List.length_cons, List.length_nil]; pm_omega))
        ⟨appendSt_sym hA1' hq2' hr2' (fun _ ha => by rw [hm2']; pm_upd_fast), by csym_reg hr2' [hhp1', hs1_1, hmcj]⟩ => s3 ⟨hA3', hm3'⟩
      tb_end (cEpsDec_detTB (k := k) (s1 := next_j) J hbDec ((bs_cur ++ [true]) ++ BitCodec.encode e_j)
          (fits_mono hfcEps_len (by pm_omega)))
        ⟨hA3', scr2_frame _ _ hm3' ⟨by rw [hm2']; pm_upd_fast; exact hscr1.1, by rw [hm2']; pm_upd_fast⟩⟩ => s4 ⟨hA4', hscr4, hu2', hu4'⟩
      exact ⟨by simpa only [bs_cur, e_j, List.append_assoc, List.singleton_append] using hA4',
        (show cEps.length - k = j + 1 by pm_omega).symm ▸ hscr4, hu2', hu4'⟩) (by dsimp only [tB]; pm_omega)
  tb_end hLoop ⟨appendSt_sym hA1 hq2 hr2 (fun _ ha => by rw [hm2]; pm_upd_fast),
      by rw [Nat.sub_self]; exact ⟨by rw [hm2]; pm_upd_fast, by rw [hm2]; pm_upd_fast; exact hmlp1⟩,
      by csym_reg hr2 [hu1, hmp8, hmlp], by csym_reg hr2 []⟩ => c3 h
  exact h.1

private theorem ckIte_detTB {ℓ : Nat} {Pt : Type} [BitCodec Pt] {oCKI : Nat} (J : JoinCtx w)
    (hb : BlockAt p oCKI (ckIteCode oCKI)) (rc_rem next_rc_cell r1 : Nat) (bs0 : List Bool)
    (ck? : Option (BitVec 256 × BitVec 32))
    (hRepr : Repr w (@sEnc (atomicSig ℓ Pt) _) J.hb_base J.hp J.m0 (.opt (.prod (.base .bv256) (.base .u32))) ck? (J.m0 r1))
    (hlen : bs0.length + (encOptChainKey ck?).length ≤ J.L) :
    DetTB (spec := spec) w M p oCKI 144
      (fun c => J.app bs0 c ∧ c.data.regs u2 = J.m0 r1 ∧ c.data.regs u4 = 0 ∧ Scr3 J.hp rc_rem next_rc_cell r1 c.data.mem)
      (fun _ c' => J.app (bs0 ++ encOptChainKey ck?) c' ∧ Scr3 J.hp rc_rem next_rc_cell r1 c'.data.mem)
      1557 (fun _ => J.B0) := by
  have hw := J.hw; have hB := J.hB; have ⟨_, hFH⟩ := J.hSF
  have hbIte : BlockAt p oCKI (iteBlk (.eq u2 u4) (ckSomeCode (oCKI + 1)) emitFalseCode oCKI) := by
    simpa only [ckIteCode, iteBlk, ckSomeCode_length, emitFalseCode_length, List.cons_append, Nat.add_assoc, Nat.reduceAdd] using hb
  obtain ⟨hbr, hbSome, hj, hbNone⟩ := blockAt_iteBlk_parts hbIte
  refine detTAt_intro fun c ⟨hA, hu2, hu4, hscr⟩ => ?_
  cases ck? with
  | none =>
    have hm0 : J.m0 r1 = 0 := hRepr
    refine detTAt_rawIte_true hbr hj (by simp [condHolds, hu2, hu4, hm0]) ?_ (by simp) (by pm_omega)
    exact detTAt_step_detTB_end (J.emitFalse hbNone bs0 hlen) (appendSt_goto _ hA) le_rfl
      (fun _ ⟨hAF, hmF, _⟩ => ⟨hAF, scr3_frame _ _ hmF hscr⟩) rfl (by simp) (by pm_omega)
  | some ckp =>
    rcases ckp with ⟨ck, idx⟩; set box := J.m0 r1
    obtain ⟨hbox_pos, _, hbox_hp, _, _, hpair_hp, ⟨_, _, hblob_ck⟩, ⟨_, _, hblob_idx⟩⟩ := hRepr
    set pair := J.m0 box; let oCK := oCKI + 1
    have hl_ck := encode_bv_length ck; have hl_idx := encode_bv_length idx
    have hlen_some : bs0.length + 289 ≤ J.L := by simp only [encOptChainKey, List.length_cons, List.length_append, hl_ck, hl_idx] at hlen; pm_omega
    let bs1 := bs0 ++ [true]; let bs2 := bs1 ++ BitCodec.encode ck
    refine detTAt_rawIte_false hbr hj (by simp [condHolds, hu2, hu4]; pm_omega) ?_ (by simp) (by pm_omega)
    rw [ckSomeCode_length]
    have hhp0 : c.data.regs regHp = J.hp := hA.hp; have hu2' : c.data.regs u2 = box := hu2
    have hmbox : c.data.mem box = pair := hA.low box (by pm_omega)
    have hbS : BlockAt p oCK (ckSavePair ++ (emitTrueCode ++
        ((ckKeyNav ++ emitRawBlobCode 8 (oCK + 25)) ++ (ckIdxNav ++ emitRawBlobCode 5 (oCK + 78))))) := by
      unfold ckSomeCode at hbSome; simpa only [oCK, List.append_assoc] using hbSome
    det_split! hbS => [hbSav, hbT, hbS30, hbS40]
    gs_step 4 hbSav [ckSavePair] [hhp0, hu2', hmbox] => c1 hq1 hr1 hm1
    csym_eval [hhp0, hu2', hmbox] at hm1
    have hscr1 : Scr4 J.hp rc_rem next_rc_cell r1 pair c1.data.mem :=
      ⟨by rw [hm1]; pm_upd_fast; exact hscr.1, by rw [hm1]; pm_upd_fast; exact hscr.2.1,
       by rw [hm1]; pm_upd_fast; exact hscr.2.2, by rw [hm1]; pm_upd_fast⟩
    tb_step (J.emitTrue hbT bs0 (by pm_omega)) (appendSt_sym (appendSt_goto (oCKI + 1) hA) hq1 hr1 (fun _ ha => by rw [hm1]; pm_upd_fast; rfl)) => c2 ⟨hA2, hm2, _⟩
    have hscr2 := scr4_frame _ _ hm2 hscr1
    tb_step (navEmitRaw_detTB (spec := spec) (M := M) (ln := 4) J hbS30 rfl (by csym_run_d ckKeyNav)
        (fun s => Scr4 J.hp rc_rem next_rc_cell r1 pair s.data.mem) (J.m0 pair) 32 bs1 (BitCodec.encode ck) le_rfl (by decide) hl_ck hblob_ck (by simp [bs1]; pm_omega)
        (fun s hAs hs => by have h1 := hAs.hp; have h2 := hs.2.2.2; have h3 := hAs.low pair (by pm_omega); exact ⟨by gs_safe [h1, h2, h3], by pm_csym_touch [h1, h2, h3], by simp +decide only [SymRegs.eval, SymRegs.get, ite_true, ite_false]; dsimp only [SymExpr.eval, SymMem.eval, RAMBinOp.eval]; rw [h1, h2, h3]⟩))
      ⟨hA2, hscr2⟩ => c4 ⟨hA4, hm4⟩
    have hscr4 := scr4_frame _ _ hm4 hscr2
    tb_end (navEmitRaw_detTB (spec := spec) (M := M) (ln := 6) J hbS40 rfl (by csym_run_d ckIdxNav)
        (fun s => Scr4 J.hp rc_rem next_rc_cell r1 pair s.data.mem) (J.m0 (pair + 1)) 4 bs2 (BitCodec.encode idx) (by pm_omega) (by decide) hl_idx hblob_idx (by simp [bs2, bs1, hl_ck]; pm_omega)
        (fun s hAs hs => by have h1 := hAs.hp; have h2 := hs.2.2.2; have h3 := hAs.low (pair + 1) (by pm_omega); exact ⟨by gs_safe [h1, h2, h3], by pm_csym_touch [h1, h2, h3], by simp +decide only [SymRegs.eval, SymRegs.get, ite_true, ite_false]; dsimp only [SymExpr.eval, SymMem.eval, RAMBinOp.eval]; rw [h1, h2, h3]⟩))
      ⟨hA4, hscr4⟩ => c6 ⟨hA6, hm6⟩
    exact ⟨by simpa [bs2, bs1, encOptChainKey, List.append_assoc] using appendSt_goto _ hA6,
      scr3_frame _ _ hm6 ⟨hscr4.1, hscr4.2.1, hscr4.2.2.1⟩⟩

private theorem mkSection_detTB {ℓ : Nat} {Pt : Type} [BitCodec Pt] {oMS : Nat} (J : JoinCtx w)
    (hb : BlockAt p oMS (mkSectionCode oMS)) (rc_rem next_rc_cell r1 : Nat) (bs0 : List Bool)
    (mks : List (BitVec 256 × BitVec 32)) (hr1_hp : r1 + 2 ≤ J.hp)
    (hRepr : Repr w (@sEnc (atomicSig ℓ Pt) _) J.hb_base J.hp J.m0 (.list (.prod (.base .bv256) (.base .u32))) mks (J.m0 (r1 + 1)))
    (hlen : bs0.length + ((mks.flatMap fun mk => true :: encMkPair mk).length + 1) ≤ J.L) :
    DetTB (spec := spec) w M p oMS 184
      (fun c => J.app bs0 c ∧ Scr3 J.hp rc_rem next_rc_cell r1 c.data.mem)
      (fun _ c' => J.app (bs0 ++ ((mks.flatMap fun mk => true :: encMkPair mk) ++ [false])) c' ∧
        Scr2 J.hp rc_rem next_rc_cell c'.data.mem) (31 + 1700 * mks.length) (fun _ => J.B0) := by
  have hw := J.hw; have hB := J.hB; have ⟨_, hFH⟩ := J.hSF
  set mks_lp := J.m0 (r1 + 1); obtain ⟨_, _, hmks_hp, hm_mklen, hfmks_len, hcells⟩ := hRepr
  let oML := oMS + 13; let oMB := oML + 1
  det_split hb [mkSectionCode] => [hbSet, hbL0, hbF]
  have hbL : BlockAt p oML (forBlk (.eq u2 u4) (mkBody oMB) oML) := by
    dsimp only [oML, oMB]; simpa only [mkSetup_length, mkLoop, forBlk, whileBlk, mkBody_length, List.cons_append, Nat.add_assoc, Nat.reduceAdd] using hbL0
  refine detTAt_intro fun c ⟨hA, hscr⟩ => ?_
  have hhp := hA.hp; have hs2 := hscr.2.2; have hmr11 : c.data.mem (r1 + 1) = mks_lp := hA.low (r1 + 1) (by pm_omega)
  have hmlp : c.data.mem mks_lp = mks.length := (hA.low mks_lp (by pm_omega)).trans hm_mklen
  have hmlp1 := hA.low (mks_lp + 1) (by pm_omega)
  gs_step 13 hbSet [mkSetup] [hhp, hs2, hmr11, hmlp, hmlp1, show mks_lp + 1 ≠ J.hp + 2 by pm_omega, Function.update_of_ne] => c1 hq1 hr1 hm1
  csym_eval [hhp, hs2, hmr11, hmlp, hmlp1, show mks_lp + 1 ≠ J.hp + 2 by pm_omega, Function.update_of_ne, Nat.add_assoc, Nat.reduceAdd] at hm1
  have hLoop := emitListLoop_detTB (spec := spec) (M := M) (oL := oML) (lB := 152) (tLoop := 18 + 1700 * mks.length) J hbL
    hbF (mkBody_length _) mks encMkPair bs0
    (fun rem m => Scr4 J.hp rc_rem next_rc_cell rem (cellPtr J.m0 (J.m0 (mks_lp + 1)) (mks.length - rem)) m) (fun _ => 1644)
    (fun _ _ hm hS => scr4_frame _ _ hm hS) hlen (fun k hk hbs_len hbody => detTAt_intro fun s ⟨hAs, hscrs, _, _⟩ => by
      let j := mks.length - (k + 1); have hj_lt : j < mks.length := by pm_omega
      set mk_j := mks[j]'hj_lt; set sd_j := mk_j.1; set ctr_j := mk_j.2
      set cell_j := cellPtr J.m0 (J.m0 (mks_lp + 1)) j; set next_j := cellPtr J.m0 (J.m0 (mks_lp + 1)) (j + 1)
      have hnext_eq : next_j = J.m0 (cell_j + 1) := cellPtr_succ_right J.m0 j (J.m0 (mks_lp + 1))
      obtain ⟨_, hcell_hp, _, _, hpair_hp, ⟨_, _, hblob_sd⟩, ⟨_, _, hblob_ctr⟩⟩ := hcells j hj_lt
      set pair_j := J.m0 cell_j; have hl_ctr := encode_bv_length ctr_j
      let bs_cur := bs0 ++ (mks.take j).flatMap fun mk => true :: encMkPair mk
      have hbs_mk_len : bs_cur.length + 322 ≤ J.L := by rw [encMkPair_length] at hbs_len; pm_omega
      let bs1 := bs_cur ++ [true]; let bs2 := bs1 ++ BitCodec.encode (keyToBytes32 sd_j)
      have hbs2_len : bs2.length = bs_cur.length + 290 := by
        have hk32 : (keyToBytes32 sd_j).length = 32 := by unfold keyToBytes32; rw [List.length_ofFn]
        simp only [bs2, bs1, List.length_append, List.length_cons, List.length_nil, encode_eq_fl, fl_length, hk32]
      det_split hbody [mkBody] => [hbT, hbSdNav, hbFr, hbCtrNav, hbRaw, hbDec]
      tb_step (J.emitTrue hbT bs_cur (by pm_omega)) hAs => s1 ⟨hA1', hm1', _⟩
      have hscr1 := scr4_frame _ _ hm1' hscrs; have hhp1' := hA1'.hp; have hs1_3 := hscr1.2.2.2
      have hmcj1 : s1.data.mem cell_j = pair_j := hA1'.low cell_j (by pm_omega)
      have hmpj1 := hA1'.low pair_j (by pm_omega)
      gs_step_ns 5 hbSdNav [mkSeedNav] [hhp1', hs1_3, hmcj1, hmpj1] => s2 hq2' hr2' hm2'
      tb_step (J.emitFramed hbFr (J.m0 pair_j) bs1 sd_j hblob_sd (by simp [bs1]; pm_omega))
        ⟨appendSt_sym_ns hA1' hq2' hr2' hm2', by csym_reg hr2' [hhp1', hs1_3, hmcj1, hmpj1]⟩ => s3 ⟨hA3', hm3'⟩
      have hscr3 := scr4_frame _ _ hm3' (hm2'.symm ▸ hscr1)
      have hhp3' := hA3'.hp; have hs3_3 := hscr3.2.2.2
      have hmcj3 : s3.data.mem cell_j = pair_j := hA3'.low cell_j (by pm_omega)
      have hmcj31 : s3.data.mem (cell_j + 1) = next_j := (hA3'.low (cell_j + 1) (by pm_omega)).trans hnext_eq.symm
      have hmpj31 := hA3'.low (pair_j + 1) (by pm_omega)
      gs_step 10 hbCtrNav [mkCtrNav] [hhp3', hs3_3, hmcj3, hmcj31, hmpj31, show pair_j + 1 ≠ J.hp + 3 by pm_omega, Function.update_of_ne] => s4 hq4' hr4' hm4'
      csym_eval [hhp3', hs3_3, hmcj31] at hm4'
      tb_step (J.emitRaw hbRaw (J.m0 (pair_j + 1)) 4 bs2 (BitCodec.encode ctr_j) (by pm_omega) (by decide) hl_ctr hblob_ctr (by rw [hbs2_len]; pm_omega))
        ⟨appendSt_sym hA3' hq4' hr4' (fun _ ha => by rw [hm4']; pm_upd_fast),
         by csym_reg hr4' [hhp3', hs3_3, hmcj3]; pm_upd_fast; exact hmpj31⟩ => s5 ⟨hA5', hm5'⟩
      have hscr5 : Scr4 J.hp rc_rem next_rc_cell (k + 1) next_j s5.data.mem :=
        scr4_frame _ _ hm5' ⟨by rw [hm4']; pm_upd_fast; exact hscr3.1, by rw [hm4']; pm_upd_fast; exact hscr3.2.1,
          by rw [hm4']; pm_upd_fast; exact hscr3.2.2.1, by rw [hm4']; pm_upd_fast⟩
      have hhp5' := hA5'.hp; have hs5_2 := hscr5.2.2.1; have hfk : Fits w k := fits_mono hfmks_len (by pm_omega)
      gs_end hbDec [mkDec] [hhp5', hs5_2] => s6 hq6' hr6' hm6'
      csym_eval [hhp5', hs5_2, Nat.add_sub_cancel] at hm6'
      exact ⟨by simpa only [bs2, bs1, bs_cur, encMkPair, sd_j, ctr_j, mk_j, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
          appendSt_sym hA5' hq6' hr6' (fun _ ha => by rw [hm6']; pm_upd_fast),
        (show mks.length - k = j + 1 by pm_omega).symm ▸ ⟨by rw [hm6']; pm_upd_fast; exact hscr5.1, by rw [hm6']; pm_upd_fast; exact hscr5.2.1,
          by rw [hm6']; pm_upd_fast, by rw [hm6']; pm_upd_fast; exact hscr5.2.2.2⟩,
        by csym_reg hr6' [hhp5', hs5_2, Nat.add_sub_cancel], by csym_reg hr6' []⟩) (by rw [gs_loopT_const]; pm_omega)
  tb_end hLoop ⟨appendSt_sym hA hq1 hr1 (fun _ ha => by rw [hm1]; pm_upd_fast),
      by rw [Nat.sub_self]; exact ⟨by rw [hm1]; pm_upd_fast; exact hscr.1, by rw [hm1]; pm_upd_fast; exact hscr.2.1,
        by rw [hm1]; pm_upd_fast, by rw [hm1]; pm_upd_fast; exact hmlp1⟩,
      by csym_reg hr1 [hhp, hs2, hmr11, hmlp], by csym_reg hr1 []⟩ => c2 ⟨hAF, hS⟩
  exact ⟨hAF, hS.1, hS.2.1⟩

private theorem rcBodyStep_detTB {ℓ : Nat} {Pt : Type} [BitCodec Pt] {oRB : Nat} (J : JoinCtx w)
    (hb : BlockAt p oRB (rcBody oRB)) (k cell_j next_j : Nat) (bs_cur : List Bool)
    (rc_j : (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (hnext_eq : next_j = J.m0 (cell_j + 1)) (hcell_hp : cell_j + 2 ≤ J.hp) (hrc_hp : J.m0 cell_j + 2 ≤ J.hp)
    (hblob_srk : BlobAt w J.m0 J.hb_base J.hp (J.m0 (J.m0 cell_j)) (BitCodec.encode rc_j.1))
    (hr1_hp : J.m0 (J.m0 cell_j + 1) + 2 ≤ J.hp)
    (hRepr_ck : Repr w (@sEnc (atomicSig ℓ Pt) _) J.hb_base J.hp J.m0 (.opt (.prod (.base .bv256) (.base .u32))) rc_j.2.1 (J.m0 (J.m0 (J.m0 cell_j + 1))))
    (hRepr_mks : Repr w (@sEnc (atomicSig ℓ Pt) _) J.hb_base J.hp J.m0 (.list (.prod (.base .bv256) (.base .u32))) rc_j.2.2 (J.m0 (J.m0 (J.m0 cell_j + 1) + 1)))
    (hbs_rc_len : bs_cur.length + (1 + (encRecvChainVal rc_j).length) ≤ J.L) (hfk : Fits w k) :
    DetTB (spec := spec) w M p oRB 414
      (fun s => J.app bs_cur s ∧ Scr2 J.hp (k + 1) cell_j s.data.mem)
      (fun _ s' => J.app (bs_cur ++ (true :: encRecvChainVal rc_j)) s' ∧
        Scr2 J.hp k next_j s'.data.mem ∧ s'.data.regs u2 = k ∧ s'.data.regs u4 = 0)
      (2977 + 1700 * rc_j.2.2.length) (fun _ => J.B0) := by
  have hw := J.hw; have hB := J.hB; have ⟨_, hFH⟩ := J.hSF
  set srk_j := rc_j.1; set ck_j := rc_j.2.1; set mks_j := rc_j.2.2
  set rc_ptr := J.m0 cell_j; set r1 := J.m0 (rc_ptr + 1); have hl_srk := encode_publicKey_len srk_j
  have henc_rc_len : (encRecvChainVal rc_j).length =
      256 + (encOptChainKey ck_j).length + ((mks_j.flatMap fun mk => true :: encMkPair mk).length + 1) := by
    simp only [encRecvChainVal, List.length_append, List.length_cons, List.length_nil]
    change (BitCodec.encode srk_j).length + ((encOptChainKey ck_j).length + ((mks_j.flatMap fun mk => true :: encMkPair mk).length + 1)) = _
    rw [hl_srk]; pm_omega
  let bs1 := bs_cur ++ [true]; let bs2 := bs1 ++ BitCodec.encode srk_j; let bs3 := bs2 ++ encOptChainKey ck_j
  let bs4 := bs3 ++ ((mks_j.flatMap fun mk => true :: encMkPair mk) ++ [false])
  det_split hb [rcBody] => [hbT, hbHead, hbRaw, hbCkLd, hbCkI, hbMk, hbDec]
  refine detTAt_intro fun s ⟨hAs, hscrs⟩ => ?_
  tb_step (J.emitTrue hbT bs_cur (by pm_omega)) hAs => s1 ⟨hA1', hm1', _⟩
  have hscr1 := scr2_frame _ _ hm1' hscrs; have hhp1' := hA1'.hp; have hs1_1 := hscr1.2
  have hmcj1 : s1.data.mem cell_j = rc_ptr := hA1'.low cell_j (by pm_omega)
  have hmcj11 : s1.data.mem (cell_j + 1) = next_j := (hA1'.low (cell_j + 1) (by pm_omega)).trans hnext_eq.symm
  have hmrc1 := hA1'.low rc_ptr (by pm_omega); have hmrc11 : s1.data.mem (rc_ptr + 1) = r1 := hA1'.low (rc_ptr + 1) (by pm_omega)
  gs_step 12 hbHead [rcHeadNav] [hhp1', hs1_1, hmcj1, hmcj11, hmrc1, hmrc11, show rc_ptr ≠ J.hp + 1 by pm_omega, show rc_ptr + 1 ≠ J.hp + 1 by pm_omega, Function.update_of_ne] => s2 hq2' hr2' hm2'
  csym_eval [hhp1', hs1_1, hmcj1, hmcj11, hmrc11, show rc_ptr + 1 ≠ J.hp + 1 by pm_omega, Function.update_of_ne, Nat.add_assoc, Nat.reduceAdd] at hm2'
  tb_step (J.emitRaw hbRaw (J.m0 rc_ptr) 32 bs1 (BitCodec.encode srk_j) le_rfl (by decide) hl_srk hblob_srk (by simp [bs1]; pm_omega))
    ⟨appendSt_sym hA1' hq2' hr2' (fun _ ha => by rw [hm2']; pm_upd_fast),
     by csym_reg hr2' [hhp1', hs1_1, hmcj1]; pm_upd_fast; exact hmrc1⟩ => s3 ⟨hA3', hm3'⟩
  have hscr3 : Scr3 J.hp (k + 1) next_j r1 s3.data.mem :=
    scr3_frame _ _ hm3' ⟨by rw [hm2']; pm_upd_fast; exact hscr1.1, by rw [hm2']; pm_upd_fast, by rw [hm2']; pm_upd_fast; exact hmrc11⟩
  have hhp3' := hA3'.hp; have hs3_2 := hscr3.2.2; have hmr13 := hA3'.low r1 (by pm_omega)
  gs_step_ns 5 hbCkLd [ckLoadCode] [hhp3', hs3_2, hmr13] => s4 hq4' hr4' hm4'
  tb_step (ckIte_detTB (ℓ := ℓ) (Pt := Pt) J hbCkI (k + 1) next_j r1 bs2 ck_j hRepr_ck
      (by simp only [bs2, bs1, List.length_append, List.length_cons, List.length_nil, hl_srk]; pm_omega))
    ⟨appendSt_sym_ns hA3' hq4' hr4' hm4', by csym_reg hr4' [hhp3', hs3_2, hmr13], by csym_reg hr4' [], hm4'.symm ▸ hscr3⟩ => s5 ⟨hA5', hscr5⟩
  tb_step (mkSection_detTB (ℓ := ℓ) (Pt := Pt) J hbMk (k + 1) next_j r1 bs3 mks_j hr1_hp hRepr_mks
      (by simp only [bs3, bs2, bs1, List.length_append, List.length_cons, List.length_nil, hl_srk]; pm_omega))
    ⟨hA5', hscr5⟩ => s6 ⟨hA6', hscr6⟩
  tb_end (cEpsDec_detTB (k := k) (s1 := next_j) J hbDec bs4 hfk) ⟨hA6', hscr6⟩ => s7 ⟨hA7', hscr7, hu2', hu4'⟩
  exact ⟨(show bs4 = bs_cur ++ (true :: encRecvChainVal rc_j) by
      simp [bs4, bs3, bs2, bs1, encRecvChainVal, srk_j, ck_j, mks_j, List.append_assoc]) ▸ hA7', hscr7, hu2', hu4'⟩

private theorem emitRecvChains_detTB {ℓ : Nat} {Pt : Type} [BitCodec Pt] {o dst : Nat} (J : JoinCtx w)
    (hb : BlockAt p o (emitRecvChainsCode dst o)) (bs0 : List Bool)
    (rcs : List (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote) (hslot : J.fp + (dst + 1) < J.hp)
    (hsp_lt : ∀ j ≤ 10, spinePtr J.m0 (J.m0 (J.fp + (dst + 1))) j + 1 < J.hp)
    (hRepr : Repr w (@sEnc (atomicSig ℓ Pt) _) J.hb_base J.hp J.m0 (.list (drRecvChainT (ℓ := ℓ) (Pt := Pt))) rcs
      (J.m0 (spinePtr J.m0 (J.m0 (J.fp + (dst + 1))) 10)))
    (hlen : bs0.length + (((rcs.take 5).flatMap fun rc => true :: encRecvChainVal rc).length + 1) ≤ J.L) :
    DetTB (spec := spec) w M p o 468 (J.app bs0)
      (fun _ c' => J.app (bs0 ++ (((rcs.take 5).flatMap fun rc => true :: encRecvChainVal rc) ++ [false])) c')
      (60 + ((rcs.take 5).map fun x => 3200 + 1700 * x.2.2.length).sum) (fun _ => J.B0) := by
  have hw := J.hw; have hB := J.hB; have ⟨_, hFH⟩ := J.hSF
  set p10 := spinePtr J.m0 (J.m0 (J.fp + (dst + 1))) 10; set lp := J.m0 p10
  obtain ⟨_, _, hlp_hp, hm_lp, hfrcs_len, hcells⟩ := hRepr
  have hp10_lt : p10 < J.hp := by have := hsp_lt 10 le_rfl; pm_omega
  let rcs5 := rcs.take 5
  have hrcs5_len : rcs5.length = rcs.length - (rcs.length - 5) := by simp only [rcs5, List.length_take]; pm_omega
  let oL := o + 35; let oRB := oL + 1
  det_split hb [emitRecvChainsCode] => [hbSet, hbL0, hbF]; det_split hbSet [rcSetup] => [hbN, hbInit]
  have hbL : BlockAt p oL (forBlk (.eq u2 u4) (rcBody oRB) oL) := by
    simpa only [oL, oRB, rcLoop, forBlk, whileBlk, rcBody_length, List.cons_append, Nat.add_assoc, Nat.reduceAdd] using hbL0
  let fRC : (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote → Nat := fun x => 2977 + 1700 * x.2.2.length
  let tB : Nat → Nat := fun k => if h : k + 1 ≤ rcs5.length then fRC (rcs5[rcs5.length - (k + 1)]'(by pm_omega)) else 0
  have hltv := loopT_list_g rcs5 fRC (fun x => 3200 + 1700 * x.2.2.length) (fun x => by simp only [fRC]; pm_omega) rcs5.length le_rfl
  simp only [Nat.sub_self, List.drop_zero] at hltv
  refine detTAt_intro fun c hA => ?_
  tb_step (navSpine_detTB J 10 hbN bs0 hslot (fun j hj => hsp_lt j (by pm_omega))) hA => c1 ⟨hA1, hu1, hu4⟩
  have hhp1 := hA1.hp; have hmp10 : c1.data.mem p10 = lp := hA1.low p10 hp10_lt; change c1.data.regs u1 = p10 at hu1
  have hmlp : c1.data.mem lp = rcs.length := (hA1.low lp (by pm_omega)).trans hm_lp; have hmlp1 := hA1.low (lp + 1) (by pm_omega)
  gs_step 11 hbInit [rcInitCode] [hhp1, hu1, hu4, hmp10, hmlp, hmlp1, show lp + 1 ≠ J.hp by pm_omega, Function.update_of_ne] => c2 hq2 hr2 hm2
  csym_eval [hhp1, hu1, hu4, hmp10, hmlp, hmlp1, hrcs5_len, show lp + 1 ≠ J.hp by pm_omega, Function.update_of_ne] at hm2
  have hLoop := emitListLoop_detTB (spec := spec) (M := M) (oL := oL) (lB := 414) (tLoop := 25 + (rcs5.map fun x => 3200 + 1700 * x.2.2.length).sum) J hbL
    hbF (rcBody_length _) rcs5 encRecvChainVal bs0
    (fun rem m => Scr2 J.hp rem (cellPtr J.m0 (J.m0 (lp + 1)) (rcs5.length - rem)) m) tB
    (fun _ _ hm hS => scr2_frame _ _ hm hS) hlen (fun k hk hbs_len hbody => detTAt_intro fun s ⟨hAs, hscrs, _, _⟩ => by
      let j := rcs5.length - (k + 1); have hj5 : j < rcs5.length := by pm_omega
      have hj_rcs : j < rcs.length := by pm_omega
      have helem : rcs5[j]'hj5 = rcs[j]'hj_rcs := List.getElem_take; set rc_j := rcs[j]'hj_rcs
      set cell_j := cellPtr J.m0 (J.m0 (lp + 1)) j; set next_j := cellPtr J.m0 (J.m0 (lp + 1)) (j + 1)
      have hnext_eq : next_j = J.m0 (cell_j + 1) := cellPtr_succ_right J.m0 j (J.m0 (lp + 1))
      obtain ⟨_, hcell_hp, _, _, hrc_hp, ⟨_, _, hblob_srk⟩, _, _, hr1_hp, hRepr_ck, hRepr_mks⟩ := hcells j hj_rcs
      let bs_cur := bs0 ++ (rcs5.take j).flatMap fun rc => true :: encRecvChainVal rc
      have htB_eq : tB k = 2977 + 1700 * rc_j.2.2.length := by
        have helem' : rcs5[rcs5.length - (k + 1)]'(by pm_omega) = rc_j := helem; simp only [tB, hk, ↓reduceDIte, helem', fRC]
      tb_end (rcBodyStep_detTB J hbody k cell_j next_j bs_cur rc_j hnext_eq hcell_hp hrc_hp hblob_srk hr1_hp hRepr_ck hRepr_mks
          (by simpa only [bs_cur, rc_j, ← helem] using hbs_len) (fits_two_pow_le hw (by pm_omega))) ⟨hAs, hscrs⟩ => s7 ⟨hA7', hscr7, hu2', hu4'⟩
      exact ⟨by simpa only [bs_cur, rc_j, ← helem] using hA7', (show rcs5.length - k = j + 1 by pm_omega).symm ▸ hscr7, hu2', hu4'⟩) (by dsimp only [tB, rcs5] at hltv ⊢; pm_omega)
  tb_end hLoop ⟨appendSt_sym hA1 hq2 hr2 (fun _ ha => by rw [hm2]; pm_upd_fast),
      by rw [Nat.sub_self]; exact ⟨by rw [hm2]; pm_upd_fast; exact hrcs5_len.symm, by rw [hm2]; pm_upd_fast; exact hmlp1⟩,
      by csym_reg hr2 [hu1, hmp10, hmlp, hrcs5_len], by csym_reg hr2 []⟩ => c3 h
  · exact h.1
  · dsimp only [rcs5]; pm_omega

end JoinStages8to12

/-! ## 8. Full `ghostStateJoinFin` assembly (`DetBT4`, `DetB`, `OKT`, zero wide bits) -/

section JoinFin

@[expose] def ghostStateJoinFin (w dst oF : Nat) : List (RAMInstr numRegs) :=
  appendSetupCode w ++ emitSpineBoolCode dst 0 ++ emitSpineBlobCode dst 1 5 (oF + 34) ++
  emitSpineBlobCode dst 2 8 (oF + 88) ++ emitRemIdCode dst (oF + 144) ++
  emitSpineBlobCode dst 4 8 (oF + 241) ++ emitSpineBlobCode dst 5 5 (oF + 301) ++
  emitScCode dst (oF + 363) ++ emitRecvChainsCode dst (oF + 632) ++ emitSpineBoolCode dst 6 ++
  emitPqStCode dst (oF + 1133) ++ emitEpCode dst (oF + 1219) ++ emitCEpsCode dst (oF + 1320) ++
  appendFinCode dst

@[simp] theorem ghostStateJoinFin_length (w dst oF : Nat) : (ghostStateJoinFin w dst oF).length = 1490 := by
  simp only [ghostStateJoinFin, List.length_append, appendSetupCode_length, emitSpineBoolCode_length,
    emitSpineBlobCode_length, emitRemIdCode_length, emitScCode_length, emitRecvChainsCode_length,
    emitPqStCode_length, emitEpCode_length, emitCEpsCode_length, appendFinCode_length]

private theorem sp_ghostStateJoinFin {N w dst oF : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (hd : dst + 2 ≤ N) (ho : oF + 1490 ≤ N) : SmallP N (ghostStateJoinFin w dst oF) := by
  smallp_auto [sp_navSpine]

private theorem ghostStateJoinFin_detTB {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {p : RAMProgram numRegs} (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (parts : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote)
    (hb_base dst room oF : Nat) (hroom : 2 ≤ room) (hw : 16 ≤ w)
    (hb : BlockAt p oF (ghostStateJoinFin w dst oF)) :
    DetTB (spec := spec) w M p oF 1490
      (fun c =>
        (0 < hb_base ∧ c.data.regs regFp + dst + room ≤ hb_base ∧
          hb_base ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + ghostJoinExtra parts)) ∧
        Repr w (@sEnc (atomicSig ℓ Pt) _) hb_base (c.data.regs regHp) c.data.mem
          (ghostPartsT (ℓ := ℓ) (Pt := Pt)) parts (c.data.mem (c.data.regs regFp + (dst + 1))))
      (fun c c' => c'.queries = c.queries ∧
        FinPost w (@sEnc (atomicSig ℓ Pt) _) (GhostStT (ℓ := ℓ) (Pt := Pt)) hb_base dst
          (ghostJoinExtra parts) ((atomicPureOps ℓ Pt).eval .ghostStateJoin parts) c c')
      (ghostJoinExtra parts)
      (fun c => c.data.regs regHp + ghostJoinExtra parts) := by
  det_split hb [ghostStateJoinFin] => [hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14]
  refine detTAt_intro fun c ⟨⟨_, hwin, hbh, hfit⟩, hRepr⟩ => ?_
  set q0 := c.queries; set fp := c.data.regs regFp; set hp := c.data.regs regHp; set m0 := c.data.mem
  have henc_parts := encode_ghostJoinEval parts; have hL_pos := ghostJoin_len_pos parts
  have hL_le := ghostJoin_len_le_extra parts
  rcases parts with ⟨isB, ver, locId, remId?, rk, prevCtr, pend, ep, cEps, sc?, rcs, pqSt⟩
  simp only at henc_parts
  set bs_target := BitCodec.encode (ghostJoinEval (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt))))))))))))
  set L := bs_target.length
  let B0 := hp + ghostJoinExtra (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt)))))))))))
  have hB0 : hp + 6 + L < B0 := by pm_omega
  have hSF : StreamFits w hp L := ⟨fits_mono hfit (by pm_omega), fits_mono hfit (by pm_omega)⟩
  let J : JoinCtx w := ⟨fp, hp, hb_base, L, B0, m0, q0, hw, hSF, hB0⟩
  have hslot : fp + (dst + 1) < hp := by pm_omega
  obtain ⟨_, _, hp0, hR_isB, _, _, hp1, ⟨_, _, hblob_ver⟩, _, _, hp2, ⟨_, _, hblob_loc⟩, _, _, hp3, hR_rem,
    _, _, hp4, ⟨_, _, hblob_rk⟩, _, _, hp5, ⟨_, _, hblob_prev⟩, _, _, hp6, hR_pend, _, _, hp7, ⟨hm_ep, hf_ep⟩,
    _, _, hp8, hR_cEps, _, _, hp9, hR_sc, _, _, hp10, hR_rcs, ⟨_, _, hblob_pq⟩⟩ := hRepr
  have hsp_all : ∀ j ≤ 10, spinePtr m0 (m0 (fp + (dst + 1))) j + 1 < hp := fun j hj => by
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> (dsimp [spinePtr]; pm_omega)
  have hR_rem0 : Repr w (@sEnc (atomicSig 0 Empty) _) hb_base hp m0 (.opt (.base .idKey)) remId?
      (m0 (spinePtr m0 (m0 (fp + (dst + 1))) 3)) := by cases remId? <;> exact hR_rem
  let p1 : List Bool := [isB]; let p2 := p1 ++ BitCodec.encode ver; let p3 := p2 ++ BitCodec.encode locId
  let p4 := p3 ++ BitCodec.encode remId?; let p5 := p4 ++ BitCodec.encode rk; let p6 := p5 ++ BitCodec.encode prevCtr
  let p7 := p6 ++ encOptSenderChain sc?; let p8 := p7 ++ (((rcs.take 5).flatMap fun rc => true :: encRecvChainVal rc) ++ [false])
  let p9 := p8 ++ [pend]; let p10 := p9 ++ BitCodec.encode pqSt; let p11 := p10 ++ BitCodec.encode ep
  let p12 := p11 ++ ((cEps.flatMap fun e => true :: BitCodec.encode e) ++ [false])
  have hp12_eq : p12 = bs_target := by
    simp only [p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, bs_target, henc_parts, List.append_assoc]
  have hp12_len : p12.length = L := by rw [hp12_eq]
  have hlen_le : ∀ {a b : List Bool}, (a ++ b).length ≤ L → a.length ≤ L := fun h => by rw [List.length_append] at h; pm_omega
  have hl11 : p11.length ≤ L := hlen_le hp12_len.le; have hl10 : p10.length ≤ L := hlen_le hl11
  have hl9 : p9.length ≤ L := hlen_le hl10; have hl8 : p8.length ≤ L := hlen_le hl9
  have hl7 : p7.length ≤ L := hlen_le hl8; have hl6 : p6.length ≤ L := hlen_le hl7
  have hl5 : p5.length ≤ L := hlen_le hl6; have hl4 : p4.length ≤ L := hlen_le hl5
  have hl3 : p3.length ≤ L := hlen_le hl4; have hl2 : p2.length ≤ L := hlen_le hl3; have hl1 : p1.length ≤ L := hlen_le hl2
  have hver := encode_bv_length ver; have hloc := encode_identityKey_len locId
  have hrk := encode_bv_length rk; have hprev := encode_bv_length prevCtr
  have hT_tot : ghostJoinExtra (isB, (ver, (locId, (remId?, (rk, (prevCtr, (pend, (ep, (cEps, (sc?, (rcs, pqSt))))))))))) =
      12000 + ((rcs.take 5).map fun x => 3200 + 1700 * x.2.2.length).sum +
        38 * pqSt.length + 8 * bits ep + (cEps.map fun e => 8 * bits e + 170).sum := by
    unfold ghostJoinExtra; dsimp only [drRecvChainT, ReductionDsl.PK, ReductionDsl.BV256,
      ReductionDsl.U32, Ty.denote, AtomicSort.den]
  tb_step (appendSetup_detTB (spec := spec) (M := M) J hb1) ⟨rfl, rfl, rfl, rfl⟩ => c0 hA0
  tb_step (emitSpineBool_detTB J hb2 [] isB hslot (fun j hj => hsp_all j (by pm_omega)) hR_isB (by simpa [p1] using hl1)) hA0 => c1 hA1
  tb_step (emitSpineBlob_detTB J hb3 4 _ p1 (BitCodec.encode ver) hslot (fun j hj => hsp_all j (by pm_omega)) rfl
      (by pm_omega) (by decide) hver hblob_ver (by simp only [p2, List.length_append, hver] at hl2; pm_omega)) (by simpa [p1] using hA1) => c2 hA2
  tb_step (emitSpineBlob_detTB J hb4 32 _ p2 (BitCodec.encode locId) hslot (fun j hj => hsp_all j (by pm_omega)) rfl
      le_rfl (by decide) hloc hblob_loc (by simp only [p3, List.length_append, hloc] at hl3; pm_omega)) hA2 => c3 hA3
  tb_step (emitRemId_detTB J hb5 p3 remId? hslot (fun j hj => hsp_all j (by pm_omega)) hR_rem0 (by simpa [p4] using hl4)) hA3 => c4 hA4
  tb_step (emitSpineBlob_detTB J hb6 32 _ p4 (BitCodec.encode rk) hslot (fun j hj => hsp_all j (by pm_omega)) rfl
      le_rfl (by decide) hrk hblob_rk (by simp only [p5, List.length_append, hrk] at hl5; pm_omega)) hA4 => c5 hA5
  tb_step (emitSpineBlob_detTB J hb7 4 _ p5 (BitCodec.encode prevCtr) hslot (fun j hj => hsp_all j (by pm_omega)) rfl
      (by pm_omega) (by decide) hprev hblob_prev (by simp only [p6, List.length_append, hprev] at hl6; pm_omega)) hA5 => c6 hA6
  tb_step (emitSc_detTB J hb8 p6 sc? hslot (fun j hj => hsp_all j (by pm_omega)) hR_sc (by simpa [p7] using hl7)) hA6 => c7 hA7
  tb_step (emitRecvChains_detTB J hb9 p7 rcs hslot hsp_all hR_rcs (by simpa [p8, List.length_append] using hl8)) hA7 => c8 hA8
  tb_step (emitSpineBool_detTB J hb10 p8 pend hslot (fun j hj => hsp_all j (by pm_omega)) hR_pend (by simpa [p9, List.length_append] using hl9)) hA8 => c9 hA9
  tb_step (emitPqSt_detTB J hb11 p9 pqSt hslot hsp_all hblob_pq (by simpa [p10] using hl10)) hA9 => c10 hA10
  tb_step (emitEp_detTB J hb12 ep p10 hslot (fun j hj => hsp_all j (by pm_omega)) hm_ep hf_ep (by simpa [p11] using hl11)) hA10 => c11 hA11
  tb_step (emitCEps_detTB J hb13 p11 cEps hslot (fun j hj => hsp_all j (by pm_omega)) hR_cEps (by simpa [p12, List.length_append] using hp12_len.le)) hA11 => c12 hA12
  tb_end (appendFin_detTB (spec := spec) (M := M) J hb14 bs_target hL_pos le_rfl hbh (by dsimp only [J]; pm_omega))
    (hp12_eq ▸ hA12) => c' ⟨hqF, hFpF, hHpF, hmemF, hpos4, hfLF, hblobF, hdstF⟩
  dsimp only [J] at hFpF hHpF hmemF hpos4 hblobF hdstF
  have hwf_le : wordsFor w bs_target.length ≤ L := wordsFor_le_self (w := w) (L := L) (by pm_omega)
  refine ⟨hqF, hFpF, by rw [hHpF]; pm_omega, by rw [hHpF]; pm_omega, hmemF, ?_⟩
  rw [hdstF]
  change 0 < hp + 4 ∧ Fits w bs_target.length ∧ BlobAt w c'.data.mem hb_base (c'.data.regs regHp) (hp + 4) bs_target
  exact ⟨hpos4, hfLF, hblobF⟩

private theorem finW_ghostStateJoin {N w : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    FinW N (fun _ dst oF => ghostStateJoinFin w dst oF) 1490 2 0 := fun _ dst oF hd ho =>
  ⟨ghostStateJoinFin_length w dst oF, (wideSum_of_smallP hN (sp_ghostStateJoinFin hN hwN hd ho)).le⟩

end JoinFin

section Table

variable (ℓ : Nat) (Pt : Type)

@[expose] def codeGhostStateJoin (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => ghostStateJoinFin w dst oF)

theorem genW_ghostStateJoin {N w : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeGhostStateJoin w ga la) (la + 1490) (opReq ra) (La + 0) :=
  genW_un hA (finW_ghostStateJoin hN hwN) le_rfl

theorem gen_ghostStateJoin [BitCodec Pt] {w B : Nat} {M : RAMMacros}
    {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.ghostStateJoin))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOK w M (@sEnc (atomicSig ℓ Pt) _) B (codeGhostStateJoin w ga la) (la + 1490) (opReq ra)
      (fun ρ => Xa ρ + ghostJoinExtra (a.eval ρ))
      (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.ghostStateJoin a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp only [codeGhostStateJoin, codeUn, List.length_append, hlA, ghostStateJoinFin_length],
    fun ρ => tA ρ + ghostJoinExtra (a.eval ρ), fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; pm_omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom; simp only [codeGhostStateJoin, codeUn] at hblk
  have hblkF : BlockAt p (oP + la) (ghostStateJoinFin w dst (oP + la)) :=
    @Eq.subst Nat (fun k => BlockAt p (oP + k) (ghostStateJoinFin w dst (oP + la))) _ _ (hlA offs (dst + 1) oP) hblk.right
  refine ExprOK.unaryDet (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.ghostStateJoin a) a
    offs dst room oP la 1490 tA (fun ρ => ghostJoinExtra (a.eval ρ))
    (by pm_omega) (okA p offs (dst + 1) (room - 1) oP (by pm_omega) hblk.left) (fun _ h => h.1)
    fun ρ hb_base {ι} {spec} _ _ => ?_
  obtain ⟨g, hg⟩ := detTB_toDetB (ghostStateJoinFin_detTB (spec := spec) (w := w) (M := M) (p := p)
    ℓ Pt (a.eval ρ) hb_base dst room (oP + la) (by pm_omega) (by pm_omega) hblkF)
  exact ⟨g, hg.mono' (fun _ ⟨⟨_, _, hb0, hw', hbh, hfit, _⟩, _, hR⟩ => ⟨⟨hb0, hw', hbh, hfit⟩, hR⟩)
    (fun _ _ _ h => h) le_rfl⟩

@[expose] def ghostStateJoinOp (w : Nat) : InlineOp (atomicPureOps ℓ Pt) .ghostStateJoin where
  code := codeGhostStateJoin w; len := fun la => la + 1490; req := opReq; x := ghostJoinExtra

@[expose] def atomicGhostStateTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .ghostStateJoin => some (ghostStateJoinOp ℓ Pt w)
  | _ => none

theorem ghostStateJoinOp_OKT [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (ghostStateJoinOp ℓ Pt w) :=
  InlineOp.OKT.of_OK (fun _ _ a ga la ra Xa hA => gen_ghostStateJoin ℓ Pt hw a ga la ra Xa hA)
    fun M _ a ga la ra Xa hA =>
      genTouched_un _ a (fun _ dst oF => ghostStateJoinFin w dst oF) 1490
        (fun ρ => ghostJoinExtra (a.eval ρ)) hA le_rfl
        (fun _ => by simp only [Expr.cost, ghostStateJoinOp, Nat.mul_add]; pm_omega) (fun _ h => h.1)
        fun p offs dst room oP hroom hblk ρ hb ι spec _ _ =>
          (detTB_toBlockExitsTouched (ghostStateJoinFin_detTB (spec := spec) (w := w) (M := M) (p := p)
            ℓ Pt (a.eval ρ) hb dst room (oP + la) hroom (by pm_omega) hblk)).mono
            (fun _ _ ⟨hP, _, hr⟩ => ⟨⟨hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1⟩, hr⟩)
            (fun _ _ _ => le_rfl)

end Table

end Computational.Proofs.WordRAM.Compile.InlineGhostState
