/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineGhostState  -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec
meta import Computational.Proofs.WordRAM.Compile.AutoCodec.Tactic
meta import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble
meta import Lean
import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec
import Computational.Proofs.WordRAM.Compile.AutoCodec.Tactic

/-!
# Inline `GhostState` split entry (`ghostStateSplit`, lane L1e)

Untrusted. Macro-free inline compilation of `.ghostStateSplit` (`GhostStT → ghostPartsT`,
`cost = 16`, `64 ≤ w`), parsing a flat `BitCodec.encode g` bit-stream blob directly into the
12-component `ghostPartsT` heap representation.
Verified in one `DetTB` + `RamSymExec.SymExec` pass (`ghostStateSplitFin_detTB`), yielding
`ghostStateSplitFin_det`, `ghostStateSplitFin_exitsTouched`, zero wide bits (`SmallP`), and
`atomicGhostStateSplitTbl_OKT` / `atomicGhostStateFullTbl_OKT`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit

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
  Fits wordsFor unpackWords natToBits bitsToNat instBitCodecList)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp AtomicSort atomicSig atomicPureOps bits
  PK IdKey BV256 U32 B drSenderChainT drRecvChainT ghostPartsT GhostStT partyToBool
  ghostSplitEval ghostStIo)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.HKDF (bytesToKey32)
open _root_.CryptoGames.LibsignalSession (PublicKey IdentityKey PrivateKey KeyPair ChainKey
  MessageKeyGenerator SenderChain ReceiverChain SessionState GhostState)
open Computational.Proofs.WordRAM.RamLib.Run (InR)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt cellPtr
  ValFitsW triePathBelow)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries AgreeOn Repr_mono Repr_stable Repr_transfer unpackWords_congr)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append
  wideSum_of_smallP FinW GenW genW_un)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB QFree)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT loopT_succ)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one
  and_two_pow_sub_one_lt shift_one_lt shift_mask_full shift_mask_full_lt)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb rdVal rdVal_lt rdVal_sb
  unpackWords_eq_iff_sb memW memW_other sb_memW_lt sb_memW_field memW_inv)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3
  u4 u5 rdCode wrCode Keep copyLoop CopyInv bodyCode stepCode fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (frameF frameF_length frameF_getElem
  encode_bv_length wordsFor_le_self div_lt_wordsFor div_le_wordsFor)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl fl_cons fl_append fl_length
  encode_eq_fl wordsFor_eq)
open Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop (dB deframe deframe_length
  encode_bytes_dB dfixCode dstepCode dbodyCode deconvLoop and_one_of_testBit)
open Computational.Proofs.WordRAM.Compile.InlineDeconvOps (foldr_pack_getLsbD encode_bv_deframe
  flatMap_encode_deframe)
open Computational.Proofs.WordRAM.DslBitCodecProofs (natToBits_length_le encode_nat_length
  encode_nat_length_le)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow InstrTouchedBelow
  InstrsTouchedBelow BlockExitsTouched InlineOp.OKT InlineTbl.OKT genTouched_un)
open Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4 (iteBlk whileBlk forBlk
  blockAt_iteBlk_parts blockAt_whileBlk_parts blockAt_forBlk_parts
  maxFields maxField maxFields_append maxFields_cons maxFields_nil smallP_of_maxFields_le)
open Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec (SymRegs NoStore AvoidRegs
  execs_noStore execs_avoidRegs)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (DetTB DetTAt detTAt_intro
  detTAt_straight detTAt_straight_end detTAt_reidx detTAt_step_detBT4 detTAt_step_detBT4_end
  detTAt_step_detTB detTAt_step_detTB_end detT_loopInd detTAt_rawIte_true_seq
  detTAt_rawIte_false_seq detTB_toDetB detTB_toBlockExitsTouched symExecC csym_reg_keep
  detTAt_csym detTAt_csym_end detTAt_csym_ns detTAt_csym_ns_end upd_add_ne upd_add_ne0)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encodeList_eq_flatMap spread4
  spread4_lt spread4_list natBody encode_nat_eq_natBody natBody_zero natToBits_pos natBody_step1
  natBody_step4_ge8 encode_publicKey_len encode_identityKey_len take_succ_flatMap_g
  take_flatMap_length_le_g loopT_list_g cellPtr_succ_right rd_detBT4 wr_detBT4 copyLoop_detBT4
  emitFieldCode emitFalseCode mask8Code stepS8Code rawBodyCode gs_loopT_const
  csym_reg_of_all csym_keep csym_keep_ne)

private abbrev loopT_const := gs_loopT_const
local notation "RIs" => List (RAMInstr numRegs)

/-! ## Pure `GhostState` split identities, `unspread4`, budget, and `TailListInv` -/

section SplitPure

open _root_.CryptoGames.HKDF (bytesToKey32)
open Computational.Proofs.WordRAM.Compile.Interface (triePathBelow)
open Computational.Proofs.WordRAM.Compile.Prims (AgreeOn Repr_mono Repr_stable Repr_transfer)
open Computational.Proofs.WordRAM.Compile.InlineDeconvOps (foldr_pack_getLsbD encode_bv_deframe)

theorem getElem_idx_eq {α : Type} (l : List α) {i j : Nat} (heq : i = j)
    (hi : i < l.length) : l[i]'hi = l[j]'(heq ▸ hi) := by cases heq; rfl

/-- Bit-stream slice `bs[S .. S + seg.length) = seg`. -/
structure SegAt (bs : List Bool) (S : Nat) (seg : List Bool) : Prop where
  hle : S + seg.length ≤ bs.length
  get : ∀ t (ht : t < seg.length), bs[S + t]'(by pm_omega) = seg[t]'ht

theorem SegAt.self (bs : List Bool) : SegAt bs 0 bs := ⟨by pm_omega, fun t _ => by simp⟩
theorem SegAt.of_eq {bs seg seg' : List Bool} {S : Nat} (h : SegAt bs S seg) (heq : seg = seg') : SegAt bs S seg' := heq ▸ h
theorem SegAt.of_pos {bs seg : List Bool} {S S' : Nat} (h : SegAt bs S seg) (hS : S = S') : SegAt bs S' seg := hS ▸ h

theorem SegAt.left {bs a b : List Bool} {S : Nat} (h : SegAt bs S (a ++ b)) : SegAt bs S a :=
  ⟨by have := h.hle; rw [List.length_append] at this; pm_omega,
   fun t ht => (h.get t (by rw [List.length_append]; pm_omega)).trans (List.getElem_append_left ht)⟩

theorem SegAt.right {bs a b : List Bool} {S : Nat} (h : SegAt bs S (a ++ b)) : SegAt bs (S + a.length) b :=
  ⟨by have := h.hle; rw [List.length_append] at this; pm_omega, fun t ht => by
    have h1 := h.get (a.length + t) (by rw [List.length_append]; pm_omega)
    simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h1
    exact (getElem_idx_eq bs (by pm_omega) _).trans h1⟩

theorem SegAt.head {bs xs : List Bool} {S : Nat} {x : Bool} (h : SegAt bs S (x :: xs)) :
    ∃ hlt : S < bs.length, bs[S]'hlt = x :=
  ⟨by have := h.hle; rw [List.length_cons] at this; pm_omega, (getElem_idx_eq bs (by pm_omega) _).trans (h.get 0 (by simp))⟩

theorem SegAt.tail {bs xs : List Bool} {S : Nat} {x : Bool} (h : SegAt bs S (x :: xs)) : SegAt bs (S + 1) xs := by
  simpa only [List.length_singleton] using (h.of_eq (show x :: xs = [x] ++ xs from rfl)).right

theorem SegAt.list_split {α : Type} {f : α → List Bool} {xs : List α} {bs rest : List Bool}
    {S j : Nat} (h : SegAt bs S ((xs.flatMap fun x => true :: f x) ++ rest)) (hj : j < xs.length) :
    SegAt bs (S + ((xs.take j).flatMap fun x => true :: f x).length) (true :: f (xs[j]'hj)) := by
  have hsp : (xs.flatMap fun x => true :: f x) ++ rest = ((xs.take j).flatMap fun x => true :: f x) ++
      ((true :: f (xs[j]'hj)) ++ (((xs.drop (j + 1)).flatMap fun x => true :: f x) ++ rest)) := by
    conv_lhs => rw [← List.take_append_drop (j + 1) xs, List.flatMap_append, take_succ_flatMap_g _ xs j hj]
    simp only [List.append_assoc]
  exact ((h.of_eq hsp).right).left

theorem SegAt.list_tag {α : Type} (f : α → List Bool) {xs : List α} {bs : List Bool} {S : Nat}
    (h : SegAt bs S ((xs.flatMap fun x => true :: f x) ++ [false])) (j : Nat) (hj : j ≤ xs.length) :
    let Pj := ((xs.take j).flatMap fun x => true :: f x).length
    ∃ hlt : S + Pj < bs.length, bs[S + Pj]'hlt = decide (j < xs.length) := by
  rcases Nat.lt_or_eq_of_le hj with hlt | rfl
  · obtain ⟨h1, h2⟩ := (h.list_split hlt).head; exact ⟨h1, h2.trans (by simp [hlt])⟩
  · obtain ⟨h1, h2⟩ := h.right.head; exact ⟨by simpa using h1, by simpa using h2⟩

theorem SegAt.list_elem {α : Type} (f : α → List Bool) {xs : List α} {bs rest : List Bool}
    {S j : Nat} (h : SegAt bs S ((xs.flatMap fun x => true :: f x) ++ rest)) (hj : j < xs.length) :
    SegAt bs (S + ((xs.take j).flatMap fun x => true :: f x).length + 1) (f (xs[j]'hj)) := (h.list_split hj).tail

theorem encode_party_eq (p : Party) : BitCodec.encode p = [partyToBool p] := by cases p <;> rfl

/-- `BitCodec.encode (HKDF.bytesToKey32 bs)` equals `deframe 32 bs` for every `bs`. -/
theorem encode_bytesToKey32_eq_deframe (bs : List (BitVec 8)) :
    BitCodec.encode (bytesToKey32 bs) = deframe 32 bs :=
  encode_bv_deframe 32 rfl (bytesToKey32 bs) bs (foldr_pack_getLsbD 256 bs)

/-- `BitCodec.encode (HKDF.bytesToKey32 priv.bytes.toList)` equals `BitCodec.encode priv`. -/
theorem encode_privateKey_eq_bytesToKey32 (priv : PrivateKey) :
    BitCodec.encode (bytesToKey32 priv.bytes.toList) = BitCodec.encode priv := by
  rw [encode_bytesToKey32_eq_deframe]
  change deframe 32 priv.bytes.toList = priv.bytes.toList.flatMap BitCodec.encode
  rw [flatMap_encode_deframe]; simp

/-- Exact 12-piece sequential decomposition of `BitCodec.encode g`. -/
theorem encode_ghostState_eq (g : GhostState (List (BitVec 8))) :
    let st := g.session
    BitCodec.encode g =
      [partyToBool g.party] ++
      BitCodec.encode st.sessionVersion ++
      BitCodec.encode st.localIdentity ++
      BitCodec.encode st.remoteIdentity ++
      BitCodec.encode st.rootKey ++
      BitCodec.encode st.previousCounter ++
      BitCodec.encode st.senderChain ++
      (((st.receiverChains.take 5).flatMap fun rc => true :: BitCodec.encode rc) ++
        ((st.receiverChains.drop 5).flatMap fun rc => true :: BitCodec.encode rc) ++ [false]) ++
      [st.pendingPreKey] ++
      BitCodec.encode st.pqRatchetState ++
      BitCodec.encode g.epoch ++
      ((g.chainEpochs.flatMap fun e => true :: BitCodec.encode e) ++ [false]) := by
  change BitCodec.encode g.party ++
    ((BitCodec.encode g.session.sessionVersion ++
      (BitCodec.encode g.session.localIdentity ++
        (BitCodec.encode g.session.remoteIdentity ++
          (BitCodec.encode g.session.rootKey ++
            (BitCodec.encode g.session.previousCounter ++
              (BitCodec.encode g.session.senderChain ++
                (BitCodec.encode g.session.receiverChains ++
                  ([g.session.pendingPreKey] ++ BitCodec.encode g.session.pqRatchetState)))))))) ++
     (BitCodec.encode g.epoch ++ BitCodec.encode g.chainEpochs)) = _
  have hrc : BitCodec.encode g.session.receiverChains =
      ((g.session.receiverChains.take 5).flatMap fun rc => true :: BitCodec.encode rc) ++
        ((g.session.receiverChains.drop 5).flatMap fun rc => true :: BitCodec.encode rc) ++
        [false] := by
    rw [encodeList_eq_flatMap g.session.receiverChains]
    conv_lhs => rw [← List.take_append_drop 5 g.session.receiverChains, List.flatMap_append]
  rw [encode_party_eq, hrc, encodeList_eq_flatMap g.chainEpochs]
  simp only [List.append_assoc]

/-- Inverse of `spread4`: extracts bits `1, 3, 5, 7` of `g` into a 4-bit nibble `0 .. 15`. -/
@[expose] def unspread4 (g : Nat) : Nat :=
  let u := (g >>> 1) &&& 85
  let v := (u ||| (u >>> 1)) &&& 51
  (v ||| (v >>> 2)) &&& 15

private theorem spread4_and_85_fin (x : Fin 16) : spread4 x.val &&& 85 = 85 := by revert x; decide
private theorem unspread4_spread4_fin (x : Fin 16) : unspread4 (spread4 x.val) = x.val := by revert x; decide
theorem spread4_and_85 {x : Nat} (hx : x < 16) : spread4 x &&& 85 = 85 := spread4_and_85_fin ⟨x, hx⟩
theorem unspread4_spread4 {x : Nat} (hx : x < 16) : unspread4 (spread4 x) = x := unspread4_spread4_fin ⟨x, hx⟩

private theorem and_85_mod (g s : Nat) (hs : s ≤ 1) : (g >>> s) &&& 85 = ((g % 256) >>> s) &&& 85 := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_shiftRight]
  rcases Nat.lt_or_ge (s + i) 8 with hi | hi
  · rw [show (256 : Nat) = 2 ^ 8 by norm_num, Nat.testBit_mod_two_pow]; simp [hi]
  · have h85 : (85 : Nat).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by pm_omega : 7 ≤ i)))
    simp [h85]

theorem unspread4_mod256 (g : Nat) : unspread4 g = unspread4 (g % 256) := by
  unfold unspread4; rw [and_85_mod g 1 le_rfl]

theorem and_85_mod256 (g : Nat) : g &&& 85 = (g % 256) &&& 85 := by
  simpa using and_85_mod g 0 (Nat.zero_le 1)

theorem mod256_eq_of_testBit {g y : Nat} (hy : y < 256)
    (h : ∀ t, t < 8 → g.testBit t = y.testBit t) : g % 256 = y := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [show (256 : Nat) = 2 ^ 8 by norm_num, Nat.testBit_mod_two_pow]
  by_cases hi : i < 8
  · simp [hi, h i hi]
  · have hy' : y.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (show y < 2 ^ 8 by pm_omega) (Nat.pow_le_pow_right (by norm_num) (by pm_omega)))
    simp [hi, hy']

theorem ge8_of_natToBits_len_ge4 {n : Nat} (h : 4 ≤ (natToBits n).length) : 8 ≤ n := by
  by_contra hlt
  have : (natToBits n).length ≤ 3 := by
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 by pm_omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [natToBits]
  pm_omega

theorem natToBits_length_div_pow2 :
    ∀ (j n : Nat), (natToBits (n / 2 ^ j)).length = (natToBits n).length - j
  | 0, n => by simp
  | j + 1, n => by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [natToBits]
    · rw [natToBits_pos hpos, List.length_cons, Nat.pow_succ', ← Nat.div_div_eq_div_mul,
        natToBits_length_div_pow2 j (n / 2)]; pm_omega

theorem natBody_drop :
    ∀ (j n : Nat), (natBody n).drop (2 * j) = natBody (n / 2 ^ j)
  | 0, n => by simp
  | j + 1, n => by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [natBody_zero]
    · rw [natBody_step1 hpos, show 2 * (j + 1) = 2 + 2 * j by pm_omega, ← List.drop_drop]
      simp only [List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]; exact natBody_drop j (n / 2)

theorem natToBits_lt_pow (n : Nat) : n < 2 ^ (natToBits n).length :=
  Nat.div_eq_zero_iff.mp (InlineGhostState.div_pow2_zero n) |>.resolve_left (by positivity)

theorem natToBits_len_le_of_fits {w n : Nat} (hf : Fits w n) : (natToBits n).length ≤ w := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp [natToBits]
  · have h1 := natToBits_length_le n; unfold bits at h1
    have := Nat.log_lt_of_lt_pow (by pm_omega) hf; pm_omega

/-- Extra time bound of `ghostStateSplitFin`. -/
@[expose] def ghostSplitExtra (g : GhostState (List (BitVec 8))) : Nat :=
  let st := g.session
  12000 +
    ((st.receiverChains.take 5).map fun rc =>
      3600 + (rc.messageKeys.map fun mk => 1800 + 26 * mk.seed.length).sum).sum +
    ((st.receiverChains.drop 5).map fun rc =>
      200 + (rc.messageKeys.map fun mk => 100 + 26 * mk.seed.length).sum).sum +
    70 * st.pqRatchetState.length +
    10 * bits g.epoch +
    (g.chainEpochs.map fun e => 39 * (bits e / 4) + 210).sum

theorem list_sum_map_le {α : Type} (l : List α) (f g : α → Nat) (c : Nat)
    (h : ∀ x, f x ≤ c * g x) : (l.map f).sum ≤ c * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add]; exact Nat.add_le_add (h x) ih

theorem ghostSplitExtra_le_budget {ℓ : Nat} {Pt : Type} (g : GhostState (List (BitVec 8))) :
    ghostSplitExtra g ≤
      1377 * (atomicPureOps ℓ Pt).cost .ghostStateSplit +
        1377 * (atomicPureOps ℓ Pt).ioW .ghostStateSplit g := by
  have hioW :
      ghostStIo g + ((g.session.pqRatchetState.length + 31) / 32 + 1) +
        (bits g.epoch / 256 + 1) + (g.chainEpochs.map fun e => bits e / 256 + 1).sum ≤
      (atomicPureOps ℓ Pt).ioW .ghostStateSplit g := by
    change _ ≤ ghostStIo g + (ghostPartsT (ℓ := ℓ) (Pt := Pt)).io (ghostSplitEval g)
    unfold ghostSplitEval; simp only [Ty.io, AtomicSort.io]; dsimp only [Ty.denote]; pm_omega
  have hrc_b (c1 c2 : Nat) (hc1 : c1 ≤ 1377 * 8) (hc2 : c2 ≤ 1377 * 2) (l : List ReceiverChain) :
      (l.map fun rc => c1 + (rc.messageKeys.map fun mk => c2 + 26 * mk.seed.length).sum).sum ≤
        1377 * (l.map fun rc => 8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum :=
    list_sum_map_le l _ _ 1377 fun rc => by
      have := list_sum_map_le rc.messageKeys (fun mk => c2 + 26 * mk.seed.length)
        (fun mk => (mk.seed.length + 31) / 32 + 2) 1377 (fun _ => by pm_omega); pm_omega
  have hrc1 := hrc_b 3600 1800 (by pm_omega) (by pm_omega) (g.session.receiverChains.take 5)
  have hrc2 := hrc_b 200 100 (by pm_omega) (by pm_omega) (g.session.receiverChains.drop 5)
  have hsplit : (g.session.receiverChains.map fun rc =>
        8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum =
      ((g.session.receiverChains.take 5).map fun rc =>
        8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum +
      ((g.session.receiverChains.drop 5).map fun rc =>
        8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum := by
    conv_lhs => rw [← List.take_append_drop 5 g.session.receiverChains, List.map_append, List.sum_append]
  have hce := list_sum_map_le g.chainEpochs (fun e => 39 * (bits e / 4) + 210)
    (fun e => bits e / 256 + 1) 2754 (fun _ => by pm_omega)
  unfold ghostStIo at hioW; unfold ghostSplitExtra; dsimp only; change _ ≤ 1377 * 16 + _; pm_omega

end SplitPure

section TailList

open Computational.Proofs.WordRAM.Compile.Interface (triePathBelow)
open Computational.Proofs.WordRAM.Compile.Prims (AgreeOn Repr_mono Repr_stable Repr_transfer)

private theorem triePathBelow_mono_hb (mem : Nat → Nat) {hb hb' hp : Nat} (h : hb ≤ hb') :
    ∀ d p i, triePathBelow mem hb' hp d p i → triePathBelow mem hb hp d p i
  | 0, _, _, hbp => fun hp0 => by have := hbp hp0; pm_omega
  | d + 1, _, i, hbp => fun hp0 => by
    obtain ⟨h0, h1, h2⟩ := hbp hp0; exact ⟨by pm_omega, h1, triePathBelow_mono_hb mem h d _ i h2⟩

/-- Widening the ghost heap lower bound `hb ≤ hb'` preserves `Repr`. -/
theorem Repr_mono_hb {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hb' hp : Nat} {mem : Nat → Nat} (h : hb ≤ hb') :
    ∀ (t : Ty S) (v : t.denote) (x : Nat),
      Repr w enc hb' hp mem t v x → Repr w enc hb hp mem t v x
  | .base _, _, _, ⟨h0, h1, hm1, hm2, hm3, hm4⟩ => ⟨h0, h1, hm1, by pm_omega, hm3, hm4⟩
  | .unit, _, _, hr | .bool, _, _, hr | .nat, _, _, hr | .opt _, none, _, hr => hr
  | .opt t, some a, _, ⟨h0, h1, h2, h3⟩ => ⟨h0, by pm_omega, h2, Repr_mono_hb h t a _ h3⟩
  | .prod t u, v, _, ⟨h0, h1, h2, h3, h4⟩ =>
      ⟨h0, by pm_omega, h2, Repr_mono_hb h t v.1 _ h3, Repr_mono_hb h u v.2 _ h4⟩
  | .sum t _, .inl a, _, ⟨h0, h1, h2, h3, h4⟩ => ⟨h0, by pm_omega, h2, h3, Repr_mono_hb h t a _ h4⟩
  | .sum _ u, .inr b, _, ⟨h0, h1, h2, h3, h4⟩ => ⟨h0, by pm_omega, h2, h3, Repr_mono_hb h u b _ h4⟩
  | .list t, _, _, ⟨h0, h1, h2, h3, h4, h5⟩ =>
      ⟨h0, by pm_omega, h2, h3, h4, fun k hk =>
        let ⟨h6, h7, h8⟩ := h5 k hk; ⟨by pm_omega, h7, Repr_mono_hb h t _ _ h8⟩⟩
  | .tbl t, _, _, ⟨h0, h1, h2, h3⟩ =>
      ⟨h0, by pm_omega, h2, fun i hi =>
        let ⟨h4, h5⟩ := h3 i hi; ⟨triePathBelow_mono_hb mem h w _ i h4, Repr_mono_hb h t _ _ h5⟩⟩

/-- Forward tail-linked list construction invariant at header `hdr` (`[hdr, hdr + 2)`). -/
structure TailListInv {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (t : Ty S) (hb_list hdr : Nat) (l_done : List t.denote) (e_los cells : List Nat)
    (tail_slot hp_cur : Nat) (mem : Nat → Nat) : Prop where
  hlen_c : cells.length = l_done.length
  hlen_e : e_los.length = l_done.length
  hhdr0 : 0 < hdr
  hhb : hb_list ≤ hdr
  hhdr : hdr + 2 ≤ hp_cur
  htail : tail_slot = (match cells.getLast? with | none => hdr + 1 | some c => c + 1)
  hord0 : ∀ h0 : 0 < l_done.length, hdr + 2 ≤ e_los[0]'(by pm_omega)
  hord : ∀ i (hi : i < l_done.length),
    e_los[i]'(by pm_omega) ≤ cells[i]'(by pm_omega) ∧
    cells[i]'(by pm_omega) + 2 ≤ hp_cur ∧
    (∀ hnext : i + 1 < l_done.length, cells[i]'(by pm_omega) + 2 ≤ e_los[i + 1]'(by pm_omega))
  hl0 : ∀ h0 : 0 < l_done.length, mem (hdr + 1) = cells[0]'(by pm_omega)
  hlinks : ∀ i (hi : i + 1 < l_done.length),
    mem ((cells[i]'(by pm_omega)) + 1) = cells[i + 1]'(by pm_omega)
  helem : ∀ i (hi : i < l_done.length),
    Repr w enc (e_los[i]'(by pm_omega)) (cells[i]'(by pm_omega)) mem t l_done[i]
      (mem (cells[i]'(by pm_omega)))

private theorem TailListInv.mono_elo {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} {hb_list hdr : Nat} {l_done : List t.denote} {e_los cells : List Nat}
    {tail_slot hp_cur : Nat} {mem : Nat → Nat}
    (h : TailListInv w enc t hb_list hdr l_done e_los cells tail_slot hp_cur mem) :
    ∀ i (hi : i < l_done.length), hdr + 2 ≤ e_los[i]'(by rw [h.hlen_e]; exact hi) := by
  intro i hi; induction i with
  | zero => exact h.hord0 hi
  | succ i ih =>
    have := ih (by pm_omega); have := (h.hord i (by pm_omega)).1; have := (h.hord i (by pm_omega)).2.2 hi; pm_omega

private theorem TailListInv.tail_cases {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} {hb_list hdr : Nat} {l_done : List t.denote} {e_los cells : List Nat}
    {tail_slot hp_cur : Nat} {mem : Nat → Nat}
    (h : TailListInv w enc t hb_list hdr l_done e_los cells tail_slot hp_cur mem) :
    (l_done.length = 0 ∧ tail_slot = hdr + 1) ∨
      (∃ hpos : 0 < l_done.length, tail_slot = cells[l_done.length - 1]'(by rw [h.hlen_c]; pm_omega) + 1) := by
  obtain ⟨hc, _, _, _, _, htail, _⟩ := h
  rcases Nat.eq_zero_or_pos l_done.length with hz | hpos
  · have hnil : cells = [] := List.eq_nil_of_length_eq_zero (by pm_omega)
    subst hnil; exact Or.inl ⟨hz, htail⟩
  · refine Or.inr ⟨hpos, ?_⟩
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by pm_omega)] at htail
    exact htail.trans (congrArg (· + 1) (getElem_idx_eq cells (by pm_omega) _))

theorem tailListInv_tail_lt {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} {hb_list hdr : Nat} {l_done : List t.denote} {e_los cells : List Nat}
    {tail_slot hp_cur : Nat} {mem : Nat → Nat}
    (h : TailListInv w enc t hb_list hdr l_done e_los cells tail_slot hp_cur mem) :
    hdr + 1 ≤ tail_slot ∧ tail_slot < hp_cur := by
  rcases h.tail_cases with ⟨_, hts⟩ | ⟨hpos, hts⟩
  · have := h.hhdr; pm_omega
  · have := h.mono_elo (l_done.length - 1) (by pm_omega)
    have := h.hord (l_done.length - 1) (by pm_omega); pm_omega

theorem tailListInv_init {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (t : Ty S) {hb_list hdr : Nat} (mem : Nat → Nat) (hhdr0 : 0 < hdr) (hhb : hb_list ≤ hdr) :
    TailListInv w enc t hb_list hdr [] [] [] (hdr + 1) (hdr + 2) mem :=
  ⟨rfl, rfl, hhdr0, hhb, le_rfl, rfl,
   fun h => by simp at h, fun _ h => by simp at h,
   fun h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩

/-- Monotonicity of `TailListInv` under memory changes above `hp_cur` (during element allocation). -/
theorem tailListInv_transfer {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} {hb_list hdr : Nat} {l_done : List t.denote} {e_los cells : List Nat}
    {tail_slot hp_cur hp1 : Nat} {m0 m1 : Nat → Nat}
    (h : TailListInv w enc t hb_list hdr l_done e_los cells tail_slot hp_cur m0)
    (hm : AgreeOn hb_list hp_cur m0 m1) (hhp : hp_cur ≤ hp1) :
    TailListInv w enc t hb_list hdr l_done e_los cells tail_slot hp1 m1 := by
  have hmono := h.mono_elo
  obtain ⟨hc, he, h0, hhb, hhdr, htail, hord0, hord, hl0, hlinks, helem⟩ := h
  refine ⟨hc, he, h0, hhb, by pm_omega, htail, hord0,
    fun i hi => ⟨(hord i hi).1, by have := (hord i hi).2.1; pm_omega, (hord i hi).2.2⟩,
    fun hp => by rw [hm (hdr + 1) (by pm_omega) (by pm_omega)]; exact hl0 hp,
    fun i hi => by
      have := hmono i (by pm_omega); have := hord i (by pm_omega)
      rw [hm (cells[i]'(by pm_omega) + 1) (by pm_omega) (by pm_omega)]; exact hlinks i hi,
    fun i hi => by
      have := hmono i hi; have := hord i hi
      rw [hm (cells[i]'(by pm_omega)) (by pm_omega) (by pm_omega)]
      exact Repr_stable w enc (hm.mono (by pm_omega) (by pm_omega)) t l_done[i] _ (helem i hi)⟩

/-- Appending one constructed element `v` (in `[hp_cur, hp1)`) and cons cell at `hp1`. -/
theorem tailListInv_snoc {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} {hb_list hdr : Nat} {l_done : List t.denote} {e_los cells : List Nat}
    {tail_slot hp_cur hp1 elem_w : Nat} {v : t.denote} {m1 m2 : Nat → Nat}
    (h : TailListInv w enc t hb_list hdr l_done e_los cells tail_slot hp_cur m1)
    (hhp : hp_cur ≤ hp1) (hv : Repr w enc hp_cur hp1 m1 t v elem_w)
    (hm2_cell0 : m2 hp1 = elem_w) (hm2_tail : m2 tail_slot = hp1)
    (hm2_other : ∀ x, hb_list ≤ x → x < hp1 → x ≠ tail_slot → m2 x = m1 x) :
    TailListInv w enc t hb_list hdr (l_done ++ [v]) (e_los ++ [hp_cur]) (cells ++ [hp1])
      (hp1 + 1) (hp1 + 2) m2 := by
  have htl := tailListInv_tail_lt h; have hmono := h.mono_elo; have htail_val := h.tail_cases
  obtain ⟨hc, he, h0, hhb, hhdr, _, hord0, hord, hl0, hlinks, helem⟩ := h
  have hcell_mono : ∀ i j (hj : j < l_done.length) (hij : i ≤ j), cells[i]'(by pm_omega) ≤ cells[j]'(by pm_omega) := by
    intro i j; induction j with
    | zero => intro _ hij; obtain rfl : i = 0 := (by pm_omega); exact le_rfl
    | succ j ih =>
      intro hj hij; rcases Nat.eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have := ih (by pm_omega) (by pm_omega); have := (hord j (by pm_omega)).2.2 hj
        have := (hord (j + 1) hj).1; pm_omega
  have htail_gt_cell : ∀ i (hi : i < l_done.length), cells[i]'(by pm_omega) < tail_slot := fun i hi => by
    rcases htail_val with ⟨hz, _⟩ | ⟨_, hts⟩
    · pm_omega
    · have := hcell_mono i (l_done.length - 1) (by pm_omega) (by pm_omega); pm_omega
  refine ⟨by simp [hc], by simp [he], h0, hhb, by pm_omega, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; rcases Nat.eq_zero_or_pos l_done.length with hz | hpos
    · simp [he, hz]; pm_omega
    · rw [List.getElem_append_left (by pm_omega)]; exact hord0 hpos
  · intro i hi; rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · simp only [List.getElem_append_left (by pm_omega : i < e_los.length),
        List.getElem_append_left (by pm_omega : i < cells.length)]
      refine ⟨(hord i hlt).1, by have := (hord i hlt).2.1; pm_omega, fun hnext => ?_⟩
      rw [List.length_append, List.length_singleton] at hnext
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hnext) with hlt2 | heq2
      · rw [List.getElem_append_left (by pm_omega)]; exact (hord i hlt).2.2 hlt2
      · simp only [List.getElem_append_right (by pm_omega : e_los.length ≤ i + 1),
          show i + 1 - e_los.length = 0 by pm_omega, List.getElem_singleton]; exact (hord i hlt).2.1
    · simp [he, hc]; exact hhp
  · intro _; rcases htail_val with ⟨hz, hts⟩ | ⟨hpos, _⟩
    · simp [hc, hz, ← hts, hm2_tail]
    · rw [List.getElem_append_left (by pm_omega)]
      have := hmono 0 hpos; have := (hord 0 hpos).1; have := htail_gt_cell 0 hpos
      rw [hm2_other (hdr + 1) (by pm_omega) (by pm_omega) (by pm_omega)]; exact hl0 hpos
  · intro i hi; rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt2 | heq2
    · rw [List.getElem_append_left (by pm_omega), List.getElem_append_left (by pm_omega)]
      have := hmono i (by pm_omega); have hoi := hord i (by pm_omega); have := hoi.1; have := hoi.2.1; have := hoi.2.2 hlt2
      have := (hord (i + 1) hlt2).1; have := htail_gt_cell (i + 1) hlt2
      rw [hm2_other (cells[i]'(by pm_omega) + 1) (by pm_omega) (by pm_omega) (by pm_omega)]; exact hlinks i hlt2
    · rw [List.getElem_append_left (by pm_omega)]
      simp only [heq2, hc, le_rfl, List.getElem_append_right, Nat.sub_self, List.getElem_singleton]
      rcases htail_val with ⟨hz, _⟩ | ⟨_, hts⟩
      · pm_omega
      · obtain rfl : i = l_done.length - 1 := (by pm_omega); rw [← hts, hm2_tail]
  · intro i hi; rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · rw [List.getElem_append_left (by pm_omega), List.getElem_append_left (by pm_omega), List.getElem_append_left hlt]
      have := hmono i hlt; have hoi := hord i hlt; have := hoi.1; have := hoi.2.1; have := htail_gt_cell i hlt
      rw [hm2_other (cells[i]'(by pm_omega)) (by pm_omega) (by pm_omega) (by pm_omega)]
      exact Repr_stable w enc (fun x _ _ => hm2_other x (by pm_omega) (by pm_omega) (by pm_omega)) t l_done[i] _ (helem i hlt)
    · simp only [he, hc, le_rfl, List.getElem_append_right, Nat.sub_self, List.getElem_singleton, hm2_cell0]
      exact Repr_stable w enc (fun x _ hx2 => hm2_other x (by pm_omega) hx2 (by pm_omega)) t v elem_w hv

theorem tailListInv_snoc_mem {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} {hb_list hdr : Nat} {l_done : List t.denote} {e_los cells : List Nat}
    {tail_slot hp_cur hp1 elem_w : Nat} {v : t.denote} {m0 m2 : Nat → Nat}
    (h : TailListInv w enc t hb_list hdr l_done e_los cells tail_slot hp_cur m0) (hhp : hp_cur ≤ hp1)
    (hag : ∀ x, hb_list ≤ x → x < hp_cur → x ≠ tail_slot → m2 x = m0 x)
    (hv : Repr w enc hp_cur hp1 m2 t v elem_w) (hm2_cell0 : m2 hp1 = elem_w) (hm2_tail : m2 tail_slot = hp1) :
    TailListInv w enc t hb_list hdr (l_done ++ [v]) (e_los ++ [hp_cur]) (cells ++ [hp1])
      (hp1 + 1) (hp1 + 2) m2 := by
  let m1 : Nat → Nat := fun x => if x < hp_cur then m0 x else m2 x
  exact tailListInv_snoc
    (tailListInv_transfer h (m1 := m1) (fun x _ hx => by simp [m1, hx]) le_rfl) hhp
    (Repr_stable w enc (fun x hx _ => by dsimp only [m1]; exact ite_eq_right (fun hlt => by pm_omega)) t v elem_w hv)
    hm2_cell0 hm2_tail fun x hx1 _ hne => by dsimp only [m1]; split_ifs with hlt <;> [exact hag x hx1 hlt hne; rfl]

/-- Writing `mem[hdr] := l.length` turns `TailListInv` into `Repr (.list t) l hdr`. -/
theorem tailListInv_finish {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} {hb_list hdr : Nat} {l : List t.denote} {e_los cells : List Nat}
    {tail_slot hp_cur : Nat} {m0 m1 : Nat → Nat}
    (h : TailListInv w enc t hb_list hdr l e_los cells tail_slot hp_cur m0)
    (hfit : Fits w l.length) (hm1_hdr : m1 hdr = l.length) (hm1_other : ∀ x, x ≠ hdr → m1 x = m0 x) :
    Repr w enc hb_list hp_cur m1 (.list t) l hdr := by
  have hmono := h.mono_elo
  obtain ⟨hc, he, h0, hhb, hhdr, _, _, hord, hl0, hlinks, helem⟩ := h
  have hcp : ∀ k (hk : k < l.length), cellPtr m1 (m1 (hdr + 1)) k = cells[k]'(by pm_omega) := by
    intro k hk; induction k with
    | zero => simp only [cellPtr]; rw [hm1_other (hdr + 1) (by pm_omega)]; exact hl0 (by pm_omega)
    | succ k ih =>
      rw [cellPtr_succ_right, ih (by pm_omega)]
      have := hmono k (by pm_omega); have := (hord k (by pm_omega)).1
      rw [hm1_other (cells[k]'(by pm_omega) + 1) (by pm_omega)]; exact hlinks k hk
  refine ⟨h0, hhb, hhdr, hm1_hdr, hfit, fun k hk => ?_⟩
  rw [hcp k hk]
  have := hmono k hk; have := hord k hk
  refine ⟨by pm_omega, this.2.1, ?_⟩
  rw [hm1_other (cells[k]'(by pm_omega)) (by pm_omega)]
  exact Repr_mono w enc m1 (by pm_omega : cells[k]'(by pm_omega) ≤ hp_cur) t (l.get ⟨k, hk⟩) _
    (Repr_mono_hb (by pm_omega : hb_list ≤ e_los[k]'(by pm_omega)) t l[k] _
      (Repr_stable w enc (fun x _ _ => hm1_other x (by pm_omega)) t l[k] _ (helem k hk)))

abbrev RRepr {ℓ : Nat} {Pt : Type} [BitCodec Pt] (w hb hp : Nat) (m : Nat → Nat)
    (t : Ty (atomicSig ℓ Pt)) (v : t.denote) (x : Nat) : Prop :=
  Repr w (@sEnc (atomicSig ℓ Pt) _) hb hp m t v x

abbrev rLift {ℓ : Nat} {Pt : Type} [BitCodec Pt] {w hb hb' hp hp' : Nat} {m m' : Nat → Nat}
    {t : Ty (atomicSig ℓ Pt)} {v : t.denote} {x : Nat}
    (h : RRepr w hb hp m t v x) (hhb : hb' ≤ hb) (hhp : hp ≤ hp') (hag : AgreeOn hb hp m m') :
    RRepr w hb' hp' m' t v x :=
  Repr_mono_hb hhb t v x (Repr_transfer w (@sEnc (atomicSig ℓ Pt) _) hag hhp t v x h)

abbrev rLift_lt {ℓ : Nat} {Pt : Type} [BitCodec Pt] {w hb hp hp' : Nat} {m m' : Nat → Nat}
    {t : Ty (atomicSig ℓ Pt)} {v : t.denote} {x : Nat}
    (h : RRepr w hb hp m t v x) (hhp : hp ≤ hp') (hm : ∀ z < hp, m' z = m z) :
    RRepr w hb hp' m' t v x :=
  rLift h le_rfl hhp fun z _ hz => hm z hz

theorem rBlob {ℓ : Nat} {Pt : Type} [BitCodec Pt] {w hb hb0 hp hp' ptr : Nat} {m : Nat → Nat}
    {b : AtomicSort} {v : (atomicSig ℓ Pt).den b} {bs : List Bool}
    (hbl : BlobAt w m hb0 hp ptr bs) (henc : @sEnc (atomicSig ℓ Pt) _ b v = bs)
    (hptr : 0 < ptr) (hf : Fits w bs.length) (hhb : hb ≤ ptr) (hhp : hp ≤ hp') :
    RRepr w hb hp' m (.base b) v ptr := by
  rcases hbl with ⟨h1, _, h3, h4⟩; rw [← henc] at h1 h3 h4 hf
  exact ⟨hptr, hf, h1, hhb, le_trans h3 hhp, h4⟩

end TailList

section SplitReadBase

open Computational.Proofs.WordRAM.Compile.Interface (triePathBelow)
open Computational.Proofs.WordRAM.Compile.Prims (AgreeOn Repr_mono Repr_stable Repr_transfer)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (frameF frameF_length frameF_getElem div_le_wordsFor)
open Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop (encode_bytes_dB dfixCode dstepCode dbodyCode deconvLoop and_one_of_testBit)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (detT_loopInd)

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

/-! ## 3. Stream reader state (`ReadSt`), `DetTB` primitives, `readBit`, and `readRawBlob` -/

/-- Stream-reader cursor state on input `bs_all` packed at `a = g_ptr + 1`, with spine + scratch
at `[hp0, hp0 + 30)` and dynamic allocations in `[hp0 + 30, regHp)`. -/
@[expose] def ReadSt (w dst fp hp0 a : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs_all : List Bool)
    (S : Nat) (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ hp0 + 30 ≤ c.data.regs regHp ∧
  c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xB = 511 ∧
  c.data.regs xA = a ∧ c.data.regs xS = S ∧
  c.data.mem (fp + dst) = hp0 ∧
  (∀ x, x < hp0 → x ≠ fp + dst → c.data.mem x = m0 x) ∧
  (∀ t (ht : t < bs_all.length), sb w m0 a t = bs_all[t]) ∧
  a + wordsFor w bs_all.length ≤ hp0 ∧
  fp + dst + 2 ≤ a

abbrev ReadSt.fp {w dst fp hp0 a q0 S : Nat} {m0 : Nat → Nat} {bs : List Bool} {c : RAMCfg numRegs}
    (h : ReadSt w dst fp hp0 a m0 q0 bs S c) : c.data.regs regFp = fp := h.2.1
abbrev ReadSt.hp {w dst fp hp0 a q0 S : Nat} {m0 : Nat → Nat} {bs : List Bool} {c : RAMCfg numRegs}
    (h : ReadSt w dst fp hp0 a m0 q0 bs S c) : hp0 + 30 ≤ c.data.regs regHp := h.2.2.1
abbrev ReadSt.xw {w dst fp hp0 a q0 S : Nat} {m0 : Nat → Nat} {bs : List Bool} {c : RAMCfg numRegs}
    (h : ReadSt w dst fp hp0 a m0 q0 bs S c) : c.data.regs xW = w := h.2.2.2.1
abbrev ReadSt.s {w dst fp hp0 a q0 S : Nat} {m0 : Nat → Nat} {bs : List Bool} {c : RAMCfg numRegs}
    (h : ReadSt w dst fp hp0 a m0 q0 bs S c) : c.data.regs xS = S := h.2.2.2.2.2.2.2.1
abbrev ReadSt.dst {w dst fp hp0 a q0 S : Nat} {m0 : Nat → Nat} {bs : List Bool} {c : RAMCfg numRegs}
    (h : ReadSt w dst fp hp0 a m0 q0 bs S c) : c.data.mem (fp + dst) = hp0 := h.2.2.2.2.2.2.2.2.1
abbrev ReadSt.ahp {w dst fp hp0 a q0 S : Nat} {m0 : Nat → Nat} {bs : List Bool} {c : RAMCfg numRegs}
    (h : ReadSt w dst fp hp0 a m0 q0 bs S c) : a + wordsFor w bs.length ≤ hp0 := h.2.2.2.2.2.2.2.2.2.2.2.1
abbrev ReadSt.fpa {w dst fp hp0 a q0 S : Nat} {m0 : Nat → Nat} {bs : List Bool} {c : RAMCfg numRegs}
    (h : ReadSt w dst fp hp0 a m0 q0 bs S c) : fp + dst + 2 ≤ a := h.2.2.2.2.2.2.2.2.2.2.2.2

theorem readSt_goto {w dst fp hp0 a : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs_all : List Bool}
    {S : Nat} {c : RAMCfg numRegs} (pc' : Nat) (h : ReadSt w dst fp hp0 a m0 q0 bs_all S c) :
    ReadSt w dst fp hp0 a m0 q0 bs_all S (goto c pc') := h

theorem readSt_sb {w dst fp hp0 a : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs_all : List Bool}
    {S : Nat} {c : RAMCfg numRegs} (hw : 0 < w) (h : ReadSt w dst fp hp0 a m0 q0 bs_all S c)
    {t : Nat} (ht : t < bs_all.length) : sb w c.data.mem a t = bs_all[t] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hlow, hsb0, ha_hp0, hfp_a⟩ := h
  have hdiv : t / w < wordsFor w bs_all.length := div_lt_wordsFor hw ht
  unfold sb
  rw [hlow (a + t / w) (by generalize t / w = q at hdiv ⊢; pm_omega)
    (by generalize t / w = q at hdiv ⊢; pm_omega)]
  exact hsb0 t ht

theorem readSt_frame {w dst fp hp0 a : Nat} {m0 : Nat → Nat} {q0 : Nat}
    {bs_all : List Bool} {S S' : Nat} {c c' : RAMCfg numRegs}
    (h : ReadSt w dst fp hp0 a m0 q0 bs_all S c)
    (hq : c'.queries = c.queries) (hFp : c'.data.regs regFp = c.data.regs regFp)
    (hHp : c.data.regs regHp ≤ c'.data.regs regHp) (hW : c'.data.regs xW = c.data.regs xW)
    (hM : c'.data.regs xMask = c.data.regs xMask) (hB : c'.data.regs xB = c.data.regs xB)
    (hA : c'.data.regs xA = c.data.regs xA) (hS : c'.data.regs xS = S')
    (hm : ∀ x, x < hp0 → c'.data.mem x = c.data.mem x) :
    ReadSt w dst fp hp0 a m0 q0 bs_all S' c' := by
  obtain ⟨hq0, hFp0, hHp0, hW0, hM0, hB0, hA0, _, hdst0, hlow0, hsb0, ha0, hfp0⟩ := h
  exact ⟨hq.trans hq0, hFp.trans hFp0, le_trans hHp0 hHp, hW.trans hW0, hM.trans hM0,
    hB.trans hB0, hA.trans hA0, hS, (hm _ (by pm_omega)).trans hdst0,
    fun x hx hne => (hm x hx).trans (hlow0 x hx hne), hsb0, ha0, hfp0⟩

theorem readSt_of_keep {w dst fp hp0 a q0 S S' : Nat} {m0 : Nat → Nat} {bs_all : List Bool}
    {c c' : RAMCfg numRegs} (h : ReadSt w dst fp hp0 a m0 q0 bs_all S c)
    (hq : c'.queries = c.queries)
    (hk : ∀ i : Fin numRegs, i.val < 11 → i ≠ xP → i ≠ xS → c'.data.regs i = c.data.regs i)
    (hS : c'.data.regs xS = S') (hm : ∀ x, x < hp0 → c'.data.mem x = c.data.mem x) :
    ReadSt w dst fp hp0 a m0 q0 bs_all S' c' :=
  readSt_frame h hq (hk regFp (by decide) (by decide) (by decide))
    (le_of_eq (hk regHp (by decide) (by decide) (by decide)).symm)
    (hk xW (by decide) (by decide) (by decide)) (hk xMask (by decide) (by decide) (by decide))
    (hk xB (by decide) (by decide) (by decide)) (hk xA (by decide) (by decide) (by decide)) hS hm

abbrev readRegs : List (Fin numRegs) := [regFp, xW, xMask, xB, xA]

theorem readSt_sym {w dst fp hp0 a : Nat} {m0 : Nat → Nat} {q0 : Nat}
    {bs_all : List Bool} {S S' : Nat} {c c' : RAMCfg numRegs} {regs : SymRegs numRegs}
    (h : ReadSt w dst fp hp0 a m0 q0 bs_all S c) (hq : c'.queries = c.queries)
    (hr : c'.data.regs = SymRegs.eval regs c.data)
    (hHp : c.data.regs regHp ≤ c'.data.regs regHp) (hS : c'.data.regs xS = S')
    (hm : ∀ x, x < hp0 → c'.data.mem x = c.data.mem x)
    (hk : readRegs.all (fun r => !SymRegs.hasReg regs r) = true := by rfl) :
    ReadSt w dst fp hp0 a m0 q0 bs_all S' c' :=
  readSt_frame h hq (csym_reg_of_all hr hk (by decide)) hHp
    (csym_reg_of_all hr hk (by decide)) (csym_reg_of_all hr hk (by decide))
    (csym_reg_of_all hr hk (by decide)) (csym_reg_of_all hr hk (by decide)) hS hm

theorem readSt_sym_ns {w dst fp hp0 a : Nat} {m0 : Nat → Nat} {q0 : Nat}
    {bs_all : List Bool} {S : Nat} {c c' : RAMCfg numRegs} {regs : SymRegs numRegs}
    (h : ReadSt w dst fp hp0 a m0 q0 bs_all S c) (hq : c'.queries = c.queries)
    (hr : c'.data.regs = SymRegs.eval regs c.data) (hm : c'.data.mem = c.data.mem)
    (hHp : SymRegs.hasReg regs regHp = false := by rfl) (hS : SymRegs.hasReg regs xS = false := by rfl)
    (hk : readRegs.all (fun r => !SymRegs.hasReg regs r) = true := by rfl) :
    ReadSt w dst fp hp0 a m0 q0 bs_all S c' :=
  readSt_sym h hq hr (le_of_eq (by rw [hr, SymRegs.eval_of_not_hasReg _ _ _ hHp]))
    ((show c'.data.regs xS = c.data.regs xS by rw [hr, SymRegs.eval_of_not_hasReg _ _ _ hS]).trans h.s) (fun x _ => congrFun hm x) hk

theorem readSt_sym_nsS {w dst fp hp0 a : Nat} {m0 : Nat → Nat} {q0 : Nat}
    {bs_all : List Bool} {S S' : Nat} {c c' : RAMCfg numRegs} {regs : SymRegs numRegs}
    (h : ReadSt w dst fp hp0 a m0 q0 bs_all S c) (hq : c'.queries = c.queries)
    (hr : c'.data.regs = SymRegs.eval regs c.data) (hS : c'.data.regs xS = S')
    (hm : c'.data.mem = c.data.mem) (hHp : SymRegs.hasReg regs regHp = false := by rfl)
    (hk : readRegs.all (fun r => !SymRegs.hasReg regs r) = true := by rfl) :
    ReadSt w dst fp hp0 a m0 q0 bs_all S' c' :=
  readSt_sym h hq hr (le_of_eq (by rw [hr, SymRegs.eval_of_not_hasReg _ _ _ hHp]))
    hS (fun x _ => congrFun hm x) hk

/-- Shared ambient parameters for all stream-reader `DetTB` lemmas. -/
structure ReadCtx (w : Nat) where
  dst : Nat
  fp : Nat
  hp0 : Nat
  a : Nat
  B0 : Nat
  m0 : Nat → Nat
  q0 : Nat
  bs_all : List Bool
  hw : 16 ≤ w
  hfL : Fits w bs_all.length
  hd_fp : Fits w (fp + dst)
  hfh0 : Fits w (hp0 + 30)
  hB0 : hp0 + 30 < B0

abbrev ReadCtx.st {w : Nat} (R : ReadCtx w) (S : Nat) (c : RAMCfg numRegs) : Prop :=
  ReadSt w R.dst R.fp R.hp0 R.a R.m0 R.q0 R.bs_all S c

theorem ReadCtx.fh {w : Nat} (R : ReadCtx w) {n : Nat} (h : n ≤ R.hp0 + 30) : Fits w n :=
  fits_mono R.hfh0 h

theorem ReadCtx.fL {w : Nat} (R : ReadCtx w) {n : Nat} (h : n ≤ R.bs_all.length) : Fits w n :=
  fits_mono R.hfL h

section ReadAll

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

local macro "RDet " R:term:max o:term:max L:term:max Pre:term:max Post:term:max T:term:max : term =>
  `(DetTB (spec := spec) w M p $o $L $Pre $Post $T (fun _ => ($R).B0))

local macro "det_intro " c:ident " => " pat:rcasesPat : tactic =>
  `(tactic| (refine detTAt_intro fun $c _hPre => ?_; rcases _hPre with $pat:rcasesPat))

abbrev tb_apply {o L T B : Nat} {Pre : RAMCfg numRegs → Prop}
    {Post : RAMCfg numRegs → RAMCfg numRegs → Prop} {c : RAMCfg numRegs}
    (h : DetTB (spec := spec) w M p o L Pre Post T (fun _ => B)) (hc : Pre c) :
    DetTAt (spec := spec) w M p o L c (Post c) T B :=
  detTAt_step_detTB_end h hc le_rfl (fun _ h => h) rfl rfl le_rfl

theorem detT_forConst {o lB : Nat} (R : ReadCtx w) (cnd : RAMCond numRegs)
    (body : RIs) (hlen : body.length = lB) (tB : Nat)
    (Inv : Nat → RAMCfg numRegs → Prop) (hb : BlockAt p o (forBlk cnd body o))
    (hgoto : ∀ k c pc, Inv k c → Inv k (goto c pc))
    (hexit : ∀ c, Inv 0 c → condHolds c cnd = true)
    (hcont : ∀ k c, Inv (k + 1) c → condHolds c cnd = false)
    (hstep : ∀ k, BlockAt p (o + 1) body → ∀ s, Inv (k + 1) s →
      DetTAt (spec := spec) w M p (o + 1) lB s (Inv k) tB R.B0) (K : Nat) :
    RDet R o (lB + 2) (Inv K) (fun _ => Inv 0) (K * (tB + 2) + 1) := by
  obtain ⟨hbr, hbB, hj⟩ := blockAt_forBlk_parts hb
  have hL := detT_loopInd (spec := spec) (M := M) (lb := lB) (B := R.B0) (fun _ => tB) cnd Inv
    (hlen ▸ hbr) (hlen ▸ hj) hgoto (fun c _ h => hexit c h) (fun k c _ h => hcont k c h)
    (fun k => detTAt_intro fun s hs => hstep k hbB s hs) K
  rwa [loopT_const] at hL

theorem detT_whileList {α : Type} {o lB : Nat} (R : ReadCtx w) (cnd : RAMCond numRegs)
    (body : RIs) (hlen : body.length = lB) (xs : List α)
    (fStep fBound : α → Nat) (hfSB : ∀ x, fStep x + 2 ≤ fBound x)
    (Inv : Nat → RAMCfg numRegs → Prop) (hb : BlockAt p o (whileBlk cnd body o))
    (hgoto : ∀ k c pc, Inv k c → Inv k (goto c pc))
    (hexit : ∀ c, Inv 0 c → condHolds c cnd = true)
    (hcont : ∀ k c, Inv (k + 1) c → condHolds c cnd = false)
    (hstep : ∀ k (hk : k + 1 ≤ xs.length), BlockAt p (o + 1) body → ∀ s, Inv (k + 1) s →
      DetTAt (spec := spec) w M p (o + 1) lB s (Inv k) (fStep (xs[xs.length - (k + 1)]'(by pm_omega))) R.B0)
    (hinv_le : ∀ k s, Inv (k + 1) s → k + 1 ≤ xs.length) :
    RDet R o (lB + 2) (Inv xs.length) (fun _ => Inv 0) (1 + (xs.map fBound).sum) := by
  obtain ⟨hbr, hbB, hj⟩ := blockAt_whileBlk_parts hb
  let tB : Nat → Nat := fun k => if h : k + 1 ≤ xs.length then fStep (xs[xs.length - (k + 1)]'(by pm_omega)) else 0
  have hltv : loopT tB xs.length ≤ 1 + (xs.map fBound).sum := by
    simpa only [Nat.sub_self, List.drop_zero] using loopT_list_g xs fStep fBound hfSB xs.length le_rfl
  have hL := detT_loopInd (spec := spec) (M := M) (lb := lB) (B := R.B0) tB cnd Inv
    (hlen ▸ hbr) (hlen ▸ hj) hgoto (fun c _ h => hexit c h) (fun k c _ h => hcont k c h)
    (fun k => detTAt_intro fun s hs => by
      have hk := hinv_le k s hs; simp only [tB, hk, ↓reduceDIte]; exact hstep k hk hbB s hs) xs.length
  exact detTAt_intro fun c hc => detTAt_step_detTB_end hL hc le_rfl (fun _ h => h) rfl rfl hltv

theorem memW_lt {w : Nat} (m : Nat → Nat) {d P v x : Nat} (hx : x < d) :
    memW w m d P v x = m x :=
  memW_other m d P v x (by generalize P / w = q; pm_omega) (by generalize P / w = q; pm_omega)

/-- Fixed-length 4-instruction offset add `r := r + off` for `off ≤ 30` (`0` wide bits!). -/
@[expose] def addOff30Code (r tmp : Fin numRegs) (off : Nat) : RIs :=
  [.const tmp (min off 15), .bin .add r r tmp, .const tmp (off - 15), .bin .add r r tmp]

/-- Load `d := mem[hp0 + off]` (`8` instructions, `d ≠ u4`). -/
@[expose] def loadHp0OffCode (dst : Nat) (d : Fin numRegs) (off : Nat) : RIs :=
  ([.const d dst, .bin .add d regFp d, .load d d] : RIs) ++ addOff30Code d u4 off ++ ([.load d d] : RIs)

/-- Store `mem[hp0 + off] := s` (`8` instructions, `s ≠ u1`, `s ≠ u4`). -/
@[expose] def storeHp0OffCode (dst : Nat) (s : Fin numRegs) (off : Nat) : RIs :=
  ([.const u1 dst, .bin .add u1 regFp u1, .load u1 u1] : RIs) ++ addOff30Code u1 u4 off ++ ([.store u1 s] : RIs)

/-- Setup for `ghostStateSplitFin` (`20` instructions, `0` wide bits). -/
@[expose] def splitSetupCode (w dst : Nat) : RIs :=
  ([.const u4 1,
    .const u1 dst,
    .bin .add u1 regFp u1,
    .store u1 regHp,
    .bin .add u2 u1 u4,
    .load xA u2,
    .bin .add xA xA u4,
    .const xS 0,
    .const xW w,
    .bin .sub xMask xW u4,
    .bin .shiftLeft u2 u4 xMask,
    .bin .sub xMask u2 u4,
    .bin .add xMask u2 xMask,
    .const xB 9,
    .bin .shiftLeft xB u4 xB,
    .bin .sub xB xB u4] : RIs) ++
  addOff30Code regHp u2 30

/-- Read 1 bit at `xS` into `u3` (`0` or `1`) and step `xS += 1` (`22` instructions). -/
@[expose] def readBitCode : RIs :=
  rdCode ++ ([.const u4 1, .bin .and u3 u3 u4, .bin .add xS xS u4] : RIs)

/-- Read 1 bit at `xS` and store `0/1` into spine slot `hp0 + slot` (`30` instructions). -/
@[expose] def readBitToSpineCode (dst slot : Nat) : RIs :=
  readBitCode ++ storeHp0OffCode dst u3 slot

@[expose] def readRawSegLoop (oL : Nat) : RIs :=
  .branch (.eq xP xE) (oL + 42) :: rawBodyCode ++ ([.jump oL] : RIs)

@[expose] def readRawBlobCode (shift o : Nat) : RIs :=
  ([.const u4 1, .const u5 shift, .bin .shiftLeft xE u4 u5, .store regHp xE,
    .bin .add xD regHp u4, .const xP 0, .store xD xP] : RIs) ++
  readRawSegLoop (o + 7) ++
  ([.copy xF regHp, .const u4 1, .bin .sub u3 xE u4, .bin .div u3 u3 xW,
    .const u4 2, .bin .add regHp regHp u4, .bin .add regHp regHp u3] : RIs)

/-- Shared invariant for fixed-length byte-writing loops (`readRawSegLoop` and `deconvLoop`). -/
@[expose] def ByteBlobInv (R : ReadCtx w) (h N : Nat) (m_pre : Nat → Nat)
    (Sfn : Nat → Nat) (target : Nat → Bool) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  k ≤ N ∧ R.st (Sfn (N - k)) c ∧
  c.data.regs regHp = h ∧ c.data.regs xD = h + 1 ∧
  c.data.regs xP = 8 * (N - k) ∧ c.data.regs xE = 8 * N ∧ c.data.mem h = 8 * N ∧
  (∀ x, x < h → c.data.mem x = m_pre x) ∧
  (∀ t, t < 8 * (N - k) → sb w c.data.mem (h + 1) t = target t) ∧
  c.data.mem (h + 1 + 8 * (N - k) / w) < 2 ^ (8 * (N - k) % w)

/-- Read a raw `2^shift`-bit blob and store its pointer in spine slot `hp0 + slot` (`64` instrs). -/
@[expose] def readRawToSpineCode (shift dst slot o : Nat) : RIs :=
  readRawBlobCode shift o ++ storeHp0OffCode dst xF slot

@[simp] theorem addOff30Code_length (r tmp : Fin numRegs) (off : Nat) : (addOff30Code r tmp off).length = 4 := rfl
@[simp] theorem loadHp0OffCode_length (dst : Nat) (d : Fin numRegs) (off : Nat) : (loadHp0OffCode dst d off).length = 8 := rfl
@[simp] theorem storeHp0OffCode_length (dst : Nat) (s : Fin numRegs) (off : Nat) : (storeHp0OffCode dst s off).length = 8 := rfl
@[simp] theorem splitSetupCode_length (w dst : Nat) : (splitSetupCode w dst).length = 20 := rfl
@[simp] theorem readBitCode_length : readBitCode.length = 22 := rfl
@[simp] theorem readBitToSpineCode_length (dst slot : Nat) : (readBitToSpineCode dst slot).length = 30 := rfl
@[simp] theorem readRawSegLoop_length (oL : Nat) : (readRawSegLoop oL).length = 42 := rfl
@[simp] theorem readRawBlobCode_length (shift o : Nat) : (readRawBlobCode shift o).length = 56 := rfl
@[simp] theorem readRawToSpineCode_length (shift dst slot o : Nat) : (readRawToSpineCode shift dst slot o).length = 64 := rfl

theorem stepS1_detTB {o : Nat} (R : ReadCtx w)
    (hb : BlockAt p o [.const u5 1, .bin .add xS xS u5]) (S : Nat) (hS : S + 1 ≤ R.bs_all.length) :
    RDet R o 2 (R.st S)
      (fun c c' => R.st (S + 1) c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs regHp = c.data.regs regHp) 2 := by
  have hw := R.hw; have hfS1 : Fits w (S + 1) := R.fL hS
  refine detTAt_intro fun c hR => ?_
  have hSs := hR.s
  gs_end_ns hb [] [hSs] => c' hq hr hm
  exact ⟨readSt_sym_nsS hR hq hr (by csym_reg hr [hSs]) hm, hm, csym_reg_keep hr regHp⟩

theorem rd_readSt_detTB {o : Nat} (R : ReadCtx w) (hb : BlockAt p o rdCode) (S : Nat)
    (hS_lt : S < R.bs_all.length) :
    RDet R o 19 (R.st S)
      (fun c c' => R.st S c' ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧
        c'.data.regs u3 = rdVal w (c.data.mem (R.a + S / w)) (c.data.mem (R.a + S / w + 1)) (S % w) 9) 19 := by
  have hw := R.hw; have hB0 := R.hB0
  refine detTAt_intro fun c hR => ?_
  have ha_ok := hR.ahp; have hdiv := div_lt_wordsFor (by pm_omega : 0 < w) hS_lt
  have h1 : rdCode.length = 19 := rfl
  refine detTAt_step_detBT4_end (rd_detBT4 (spec := spec) (M := M) (N := 15) (B0 := R.B0) hb R.a S hw
      (R.fh (by pm_omega)) (R.fL (by pm_omega)) le_rfl (by pm_omega))
    ⟨hR.xw, hR.2.2.2.2.1, hR.2.2.2.2.2.2.1, hR.s, hR.2.2.2.2.2.1⟩ le_rfl
    (fun c' h => by rcases h with ⟨hq, hm', hk, hu3⟩; exact ⟨readSt_of_keep hR hq (fun i hi _ _ => hk i hi) ((hk xS (by decide)).trans hR.s) (fun x _ => congrFun hm' x), hm', hk, hu3⟩) rfl (by pm_omega) le_rfl

theorem wr_detTB {o B0 : Nat} (hb : BlockAt p o wrCode) (d P g : Nat)
    (hw : 16 ≤ w) (hg : g < 2 ^ 9) (hfd : Fits w (d + P / w + 1)) (hfP : Fits w P)
    (hB : d + P / w + 1 < B0) :
    DetTB (spec := spec) w M p o 14
      (fun c => c.data.regs xW = w ∧ c.data.regs xD = d ∧ c.data.regs xP = P ∧
        c.data.regs u3 = g ∧ c.data.mem (d + P / w) < 2 ^ (P % w))
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = memW w c.data.mem d P g ∧ Keep c c')
      14 (fun _ => B0) := by
  have h1 : wrCode.length = 14 := rfl
  exact detTAt_intro fun c hc => detTAt_step_detBT4_end
    (wr_detBT4 (spec := spec) (M := M) (N := 15) (B0 := B0) hb d P g hw hg hfd hfP le_rfl hB)
    hc le_rfl (fun _ h => h) rfl (by pm_omega) le_rfl

abbrev Hp0Reg (d : Fin numRegs) : Prop :=
  d ≠ regFp ∧ d ≠ regHp ∧ d ≠ xW ∧ d ≠ xMask ∧ d ≠ xB ∧ d ≠ xA ∧ d ≠ xS ∧ d ≠ u4

private theorem readSt_of_ne2 {w dst fp hp0 a q0 S : Nat} {m0 : Nat → Nat} {bs_all : List Bool}
    {c c' : RAMCfg numRegs} {d : Fin numRegs} (h : ReadSt w dst fp hp0 a m0 q0 bs_all S c)
    (hq : c'.queries = c.queries) (hm : c'.data.mem = c.data.mem) (hd : Hp0Reg d)
    (hregs : ∀ i : Fin numRegs, i ≠ d → i ≠ u4 → c'.data.regs i = c.data.regs i) :
    ReadSt w dst fp hp0 a m0 q0 bs_all S c' :=
  readSt_frame h hq (hregs regFp hd.1.symm (by decide))
    (le_of_eq (hregs regHp hd.2.1.symm (by decide)).symm)
    (hregs xW hd.2.2.1.symm (by decide)) (hregs xMask hd.2.2.2.1.symm (by decide))
    (hregs xB hd.2.2.2.2.1.symm (by decide)) (hregs xA hd.2.2.2.2.2.1.symm (by decide))
    ((hregs xS hd.2.2.2.2.2.2.1.symm (by decide)).trans h.s) (fun x _ => congrFun hm x)

theorem rdVal_bit0 {w dst fp hp0 a q0 S : Nat} {m0 : Nat → Nat} {bs_all : List Bool}
    {c : RAMCfg numRegs} (hw : 16 ≤ w) (hR : ReadSt w dst fp hp0 a m0 q0 bs_all S c)
    (hS_lt : S < bs_all.length) :
    rdVal w (c.data.mem (a + S / w)) (c.data.mem (a + S / w + 1)) (S % w) 9 &&& 1 =
      (if bs_all[S]'hS_lt then 1 else 0) := by
  rw [and_one_of_testBit, rdVal_sb (by pm_omega) c.data.mem a S 9 0 (by pm_omega) (by pm_omega),
    Nat.add_zero, readSt_sb (by pm_omega) hR hS_lt]

theorem memW_byte_ok {w h P g : Nat} {m : Nat → Nat} {f : Nat → Bool}
    (hw8 : 8 ≤ w) (hg : g < 2 ^ 8) (hinv : m (h + 1 + P / w) < 2 ^ (P % w))
    (hprev : ∀ t < P, sb w m (h + 1) t = f t) (hnew : ∀ r < 8, g.testBit r = f (P + r)) :
    (∀ t < P + 8, sb w (memW w m (h + 1) P g) (h + 1) t = f t) ∧
    memW w m (h + 1) P g (h + 1 + (P + 8) / w) < 2 ^ ((P + 8) % w) :=
  ⟨fun t ht => by
     by_cases htt : t < P
     · rw [sb_memW_lt (by pm_omega) m (h + 1) P _ t htt]; exact hprev t htt
     · obtain ⟨r, rfl⟩ : ∃ r, t = P + r := ⟨t - P, by pm_omega⟩
       rw [sb_memW_field (by pm_omega) m (h + 1) P _ r (by pm_omega) hinv]; exact hnew r (by pm_omega),
   memW_inv (by pm_omega) m (h + 1) P g 8 hw8 hg hinv⟩

private theorem addrHp0Off_detTB {o off : Nat} (R : ReadCtx w) (d : Fin numRegs)
    (hb : BlockAt p o (([.const d R.dst, .bin .add d regFp d, .load d d] : RIs) ++ addOff30Code d u4 off))
    (S : Nat) (hoff : off ≤ 30) (hd_ne : Hp0Reg d := by decide) :
    RDet R o 7 (R.st S)
      (fun c c' => R.st S c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.regs d = R.hp0 + off ∧
        ∀ i : Fin numRegs, i ≠ d → i ≠ u4 → c'.data.regs i = c.data.regs i) 7 := by
  have ⟨h1, h2, _, _, _, _, _, h8⟩ := hd_ne
  have hw := R.hw; have hB0 := R.hB0; have heq_off : min off 15 + (off - 15) = off := by pm_omega
  have hf_dst : Fits w R.dst := fits_mono R.hd_fp (by pm_omega)
  have hf_m1 : Fits w (min off 15) := fits_two_pow_le hw (by pm_omega)
  have hf_m2 : Fits w (off - 15) := fits_two_pow_le hw (by pm_omega)
  refine detTAt_intro fun c hR => ?_
  have hfp := hR.fp; have hdst := hR.dst; have hfpa := hR.fpa; have hahp := hR.ahp
  refine detTAt_straight_end hb ?_ ?_ ?_ (by simp) rfl le_rfl
  · simp only [addOff30Code, List.cons_append, List.nil_append, SafeAll, Prims.Safe,
      exec, RAMBinOp.eval, set_regs, set_mem, Function.update_self, Function.update_of_ne h1.symm,
      Function.update_of_ne h8, hfp, hdst, true_and, and_true]
    exact ⟨hf_dst, R.hd_fp, hf_m1, R.fh (by pm_omega), hf_m2, R.fh (by pm_omega)⟩
  · simp only [addOff30Code, List.cons_append, List.nil_append,
      InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, Function.update_self,
      Function.update_of_ne h1.symm, hfp, true_and, and_true]; pm_omega
  · have hm' : (execs (([.const d R.dst, .bin .add d regFp d, .load d d] : RIs) ++ addOff30Code d u4 off) c).data.mem = c.data.mem := by
      simp only [addOff30Code, List.cons_append, List.nil_append, execs_cons, execs_nil, exec, set_mem]
    have hregs : ∀ i : Fin numRegs, i ≠ d → i ≠ u4 →
        (execs (([.const d R.dst, .bin .add d regFp d, .load d d] : RIs) ++ addOff30Code d u4 off) c).data.regs i = c.data.regs i := fun i hid hiu => by
      simp only [addOff30Code, List.cons_append, List.nil_append, execs_cons,
        execs_nil, exec, set_regs, Function.update_of_ne hid, Function.update_of_ne hiu]
    refine ⟨readSt_of_ne2 hR (execs_queries _ _) hm' hd_ne hregs, hm', hregs regHp h2.symm (by decide), ?_, hregs⟩
    simp only [addOff30Code, List.cons_append, List.nil_append, execs_cons, execs_nil, exec,
      RAMBinOp.eval, set_regs, set_mem, Function.update_self, Function.update_of_ne h1.symm,
      Function.update_of_ne h8, hfp, hdst, Nat.add_assoc, heq_off]

theorem loadHp0Off_detTB {o off : Nat} (R : ReadCtx w) (d : Fin numRegs)
    (hb : BlockAt p o (loadHp0OffCode R.dst d off)) (S : Nat) (hoff : off ≤ 30 := by decide)
    (hd_ne : Hp0Reg d := by decide) :
    RDet R o 8 (R.st S)
      (fun c c' => R.st S c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.regs d = c.data.mem (R.hp0 + off) ∧
        ∀ i : Fin numRegs, i ≠ d → i ≠ u4 → c'.data.regs i = c.data.regs i) 8 := by
  have hB0 := R.hB0; refine detTAt_intro fun c hR => ?_
  tb_step (addrHp0Off_detTB R d hb.left S hoff hd_ne) hR => c1 ⟨hR1, hm1, _, hd1, hk1⟩
  refine detTAt_straight_end (by simpa only [List.length_append, List.length_cons, List.length_nil, addOff30Code_length, Nat.reduceAdd] using hb.right)
    (by simp [SafeAll, Prims.Safe]) (by simp [InstrsTouchedBelow, InstrTouchedBelow, hd1]; pm_omega) ?_ rfl rfl le_rfl
  have hregs : ∀ i : Fin numRegs, i ≠ d → i ≠ u4 → (execs [.load d d] c1).data.regs i = c.data.regs i := fun i hid hiu => by
    simp only [execs_cons, execs_nil, exec, set_regs, Function.update_of_ne hid]; exact hk1 i hid hiu
  exact ⟨readSt_of_ne2 hR (execs_queries _ _ |>.trans hR1.1 |>.trans hR.1.symm) hm1 hd_ne hregs,
    hm1, hregs regHp hd_ne.2.1.symm (by decide), by simp [execs_cons, execs_nil, exec, set_regs, hd1, hm1], hregs⟩

theorem storeHp0Off_detTB {o off : Nat} (R : ReadCtx w) (s : Fin numRegs)
    (hb : BlockAt p o (storeHp0OffCode R.dst s off)) (S : Nat) (hoff : off < 30 := by decide)
    (hs_ne : s ≠ u1 ∧ s ≠ u4 := by decide) :
    RDet R o 8 (R.st S)
      (fun c c' => R.st S c' ∧ c'.data.mem = Function.update c.data.mem (R.hp0 + off) (c.data.regs s) ∧
        c'.data.regs regHp = c.data.regs regHp ∧
        ∀ i : Fin numRegs, i ≠ u1 → i ≠ u4 → c'.data.regs i = c.data.regs i) 8 := by
  have hB0 := R.hB0; refine detTAt_intro fun c hR => ?_
  tb_step (addrHp0Off_detTB R u1 hb.left S (by pm_omega)) hR => c1 ⟨hR1, hm1, hh1, hu1, hk1⟩
  refine detTAt_straight_end (by simpa only [List.length_append, List.length_cons, List.length_nil, addOff30Code_length, Nat.reduceAdd] using hb.right)
    (by simp [SafeAll, Prims.Safe]) (by simp [InstrsTouchedBelow, InstrTouchedBelow, hu1]; pm_omega) ?_ rfl rfl le_rfl
  have hm2 : (execs [.store u1 s] c1).data.mem = Function.update c.data.mem (R.hp0 + off) (c.data.regs s) := by
    simp [execs_cons, execs_nil, exec, hu1, hm1, hk1 s hs_ne.1 hs_ne.2]
  exact ⟨readSt_frame hR1 (execs_queries _ _) rfl le_rfl rfl rfl rfl rfl hR1.s
      (fun x hx => by rw [hm2, Function.update_of_ne (by pm_omega), hm1]), hm2, hh1, hk1⟩

theorem load2Hp0_detTB {o off1 off2 : Nat} (R : ReadCtx w) (d1 d2 : Fin numRegs)
    (hb : BlockAt p o (loadHp0OffCode R.dst d1 off1 ++ loadHp0OffCode R.dst d2 off2)) (S : Nat)
    (ho1 : off1 ≤ 30 := by decide) (ho2 : off2 ≤ 30 := by decide) (hd12 : d1 ≠ d2 := by decide)
    (hd1 : Hp0Reg d1 := by decide) (hd2 : Hp0Reg d2 := by decide) :
    RDet R o 16 (R.st S)
      (fun c c' => R.st S c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.regs d1 = c.data.mem (R.hp0 + off1) ∧ c'.data.regs d2 = c.data.mem (R.hp0 + off2) ∧
        ∀ i : Fin numRegs, i ≠ d1 → i ≠ d2 → i ≠ u4 → c'.data.regs i = c.data.regs i) 16 := by
  refine detTAt_intro fun c hR => ?_
  tb_step (loadHp0Off_detTB R d1 hb.left S ho1 hd1) hR => c1 ⟨hR1, hm1, hh1, hD1, hk1⟩
  tb_end (loadHp0Off_detTB R d2 (by simpa only [loadHp0OffCode_length] using hb.right) S ho2 hd2) hR1 => c2 ⟨hR2, hm2, hh2, hD2, hk2⟩
  exact ⟨hR2, hm2.trans hm1, hh2.trans hh1, by rw [hk2 d1 hd12 hd1.2.2.2.2.2.2.2, hD1],
    by rw [hD2, hm1], fun i hi1 hi2 hi4 => by rw [hk2 i hi2 hi4, hk1 i hi1 hi4]⟩

theorem load3Hp0_detTB {o off1 off2 off3 : Nat} (R : ReadCtx w) (d1 d2 d3 : Fin numRegs)
    (hb : BlockAt p o (loadHp0OffCode R.dst d1 off1 ++ loadHp0OffCode R.dst d2 off2 ++ loadHp0OffCode R.dst d3 off3))
    (S : Nat) (ho1 : off1 ≤ 30 := by decide) (ho2 : off2 ≤ 30 := by decide) (ho3 : off3 ≤ 30 := by decide)
    (hd12 : d1 ≠ d2 := by decide) (hd13 : d1 ≠ d3 := by decide) (hd23 : d2 ≠ d3 := by decide)
    (hd1 : Hp0Reg d1 := by decide) (hd2 : Hp0Reg d2 := by decide) (hd3 : Hp0Reg d3 := by decide) :
    RDet R o 24 (R.st S)
      (fun c c' => R.st S c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.regs d1 = c.data.mem (R.hp0 + off1) ∧ c'.data.regs d2 = c.data.mem (R.hp0 + off2) ∧
        c'.data.regs d3 = c.data.mem (R.hp0 + off3) ∧
        ∀ i : Fin numRegs, i ≠ d1 → i ≠ d2 → i ≠ d3 → i ≠ u4 → c'.data.regs i = c.data.regs i) 24 := by
  refine detTAt_intro fun c hR => ?_
  tb_step (load2Hp0_detTB R d1 d2 hb.left S ho1 ho2 hd12 hd1 hd2) hR => c1 ⟨hR1, hm1, hh1, hD1, hD2, hk1⟩
  tb_end (loadHp0Off_detTB R d3 (by simpa only [List.length_append, loadHp0OffCode_length] using hb.right) S ho3 hd3) hR1 =>
    c2 ⟨hR2, hm2, hh2, hD3, hk2⟩
  exact ⟨hR2, hm2.trans hm1, hh2.trans hh1, by rw [hk2 d1 hd13 hd1.2.2.2.2.2.2.2, hD1],
    by rw [hk2 d2 hd23 hd2.2.2.2.2.2.2.2, hD2], by rw [hD3, hm1],
    fun i hi1 hi2 hi3 hi4 => by rw [hk2 i hi3 hi4, hk1 i hi1 hi2 hi4]⟩

theorem store2Hp0_detTB {o off1 off2 : Nat} (R : ReadCtx w) (s1 s2 : Fin numRegs)
    (hb : BlockAt p o (storeHp0OffCode R.dst s1 off1 ++ storeHp0OffCode R.dst s2 off2)) (S : Nat)
    (ho1 : off1 < 30 := by decide) (ho2 : off2 < 30 := by decide)
    (hs1 : s1 ≠ u1 ∧ s1 ≠ u4 := by decide) (hs2 : s2 ≠ u1 ∧ s2 ≠ u4 := by decide) :
    RDet R o 16 (R.st S)
      (fun c c' => R.st S c' ∧
        c'.data.mem = Function.update (Function.update c.data.mem (R.hp0 + off1) (c.data.regs s1))
          (R.hp0 + off2) (c.data.regs s2) ∧
        c'.data.regs regHp = c.data.regs regHp ∧
        ∀ i : Fin numRegs, i ≠ u1 → i ≠ u4 → c'.data.regs i = c.data.regs i) 16 := by
  refine detTAt_intro fun c hR => ?_
  tb_step (storeHp0Off_detTB R s1 hb.left S ho1 hs1) hR => c1 ⟨hR1, hm1, hh1, hk1⟩
  tb_end (storeHp0Off_detTB R s2 (by simpa only [storeHp0OffCode_length] using hb.right) S ho2 hs2) hR1 => c2 ⟨hR2, hm2, hh2, hk2⟩
  exact ⟨hR2, by rw [hm2, hm1, hk1 s2 hs2.1 hs2.2], hh2.trans hh1, fun i hi1 hi4 => (hk2 i hi1 hi4).trans (hk1 i hi1 hi4)⟩

theorem splitSetup_detTB {o w_arg : Nat} (R : ReadCtx w) (hb : BlockAt p o (splitSetupCode w_arg R.dst))
    (hb_base g_ptr : Nat) (hw_eq : w_arg = w) (ha_eq : R.a = g_ptr + 1)
    (hfp_hb : R.fp + R.dst + 2 ≤ hb_base) (hblob : BlobAt w R.m0 hb_base R.hp0 g_ptr R.bs_all)
    (hslot1 : R.m0 (R.fp + (R.dst + 1)) = g_ptr) :
    RDet R o 20
      (fun c => c.queries = R.q0 ∧ c.data.regs regFp = R.fp ∧ c.data.regs regHp = R.hp0 ∧ c.data.mem = R.m0)
      (fun _ c' => R.st 0 c' ∧ c'.data.regs regHp = R.hp0 + 30 ∧ ∀ x, x ≠ R.fp + R.dst → c'.data.mem x = R.m0 x) 20 := by
  subst w_arg; obtain ⟨_, hgp_hb, hgp_hp0, hunp⟩ := hblob
  have hw := R.hw; have hB0 := R.hB0; have hw1 : 1 ≤ w := by pm_omega
  have hsh : Fits w (1 <<< (w - 1)) := shift_one_lt (w := w) (r := w - 1) (by pm_omega)
  have hsh1 : Fits w (1 <<< (w - 1) - 1) := fits_mono hsh (Nat.sub_le _ 1)
  have hmf : Fits w (1 <<< (w - 1) + (1 <<< (w - 1) - 1)) := shift_mask_full_lt hw1
  have hfw : Fits w w := Nat.lt_two_pow_self; have hfh30 := R.hfh0; have hffd := R.hd_fp
  have hslot1' : R.m0 (R.fp + R.dst + 1) = g_ptr := by rw [Nat.add_assoc]; exact hslot1
  have hbL' : BlockAt p o (([.const u4 1, .const u1 R.dst, .bin .add u1 regFp u1, .store u1 regHp] : RIs) ++
      ([.bin .add u2 u1 u4, .load xA u2, .bin .add xA xA u4, .const xS 0, .const xW w,
        .bin .sub xMask xW u4, .bin .shiftLeft u2 u4 xMask, .bin .sub xMask u2 u4,
        .bin .add xMask u2 xMask, .const xB 9, .bin .shiftLeft xB u4 xB, .bin .sub xB xB u4] : RIs)) := hb.left
  det_intro c => ⟨hq0, hfp0, hhp0, hm0⟩
  gs_step 4 hbL'.left [] [hfp0, hhp0, hm0] => c0 hq0' hr0' hm0'
  csym_eval [hfp0, hhp0, hm0] at hm0'
  have hu10 : c0.data.regs u1 = R.fp + R.dst := by csym_reg hr0' [hfp0]
  have hu40 : c0.data.regs u4 = 1 := by csym_reg hr0' []
  have hgp0 : c0.data.mem (R.fp + R.dst + 1) = g_ptr := by rw [hm0']; pm_upd_fast; exact hslot1'
  gs_step_ns 12 (by simpa only [List.length_cons, List.length_nil, Nat.reduceAdd] using hbL'.right) [] [hu10, hu40, hgp0] => c1 hq1 hr1 hm1
  have hH1 : c1.data.regs regHp = R.hp0 := (csym_reg_keep hr1 regHp).trans ((csym_reg_keep hr0' regHp).trans hhp0)
  gs_end_ns (by simpa only [List.length_cons, List.length_nil, Nat.reduceAdd] using hb.right) [addOff30Code]
    [hH1, show min 30 15 = 15 from rfl, show 15 + (30 - 15) = 30 from rfl] => c' hq2 hr2 hm2
  have hm' : c'.data.mem = Function.update R.m0 (R.fp + R.dst) R.hp0 := hm2.trans (hm1.trans hm0')
  have hH' : c'.data.regs regHp = R.hp0 + 30 := by csym_reg hr2 [hH1]
  refine ⟨⟨hq2.trans (hq1.trans (hq0'.trans hq0)),
      (csym_reg_keep hr2 regFp).trans ((csym_reg_keep hr1 regFp).trans ((csym_reg_keep hr0' regFp).trans hfp0)), by pm_omega,
      (csym_reg_keep hr2 xW).trans (by csym_reg hr1 []),
      (csym_reg_keep hr2 xMask).trans (by csym_reg hr1 [hu40]; exact shift_mask_full hw1),
      (csym_reg_keep hr2 xB).trans (by csym_reg hr1 [hu40]; decide),
      (csym_reg_keep hr2 xA).trans (by rw [ha_eq]; csym_reg hr1 [hu10, hu40, hgp0]),
      (csym_reg_keep hr2 xS).trans (by csym_reg hr1 []),
      by rw [hm', Function.update_self], fun x _ hne => by rw [hm', Function.update_of_ne hne],
      ha_eq ▸ (unpackWords_eq_iff_sb (by pm_omega) R.m0 (g_ptr + 1) R.bs_all).mp hunp,
      ha_eq ▸ hgp_hp0, by pm_omega⟩,
    hH', fun x hne => by rw [hm', Function.update_of_ne hne]⟩

theorem readBit_detTB {o : Nat} (R : ReadCtx w) (hb : BlockAt p o readBitCode) (S : Nat)
    (hS_lt : S < R.bs_all.length) :
    RDet R o 22 (R.st S)
      (fun c c' => R.st (S + 1) c' ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs u3 = (if R.bs_all[S]'hS_lt then 1 else 0) ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xS → c'.data.regs i = c.data.regs i) 22 := by
  have hw := R.hw; have hfL := R.hfL
  refine detTAt_intro fun c hR => ?_
  tb_step (rd_readSt_detTB R hb.left S hS_lt) hR => c1 ⟨hR1, hm1, hk1, hu3⟩
  have hS1 := hR1.s; have hf_and : Fits w (c1.data.regs u3 &&& 1) :=
    lt_of_le_of_lt Nat.and_le_right (fits_two_pow_le hw (by norm_num))
  gs_end_ns (by simpa only [show rdCode.length = 19 from rfl] using hb.right) [] [hS1] => c2 hq2 hr2 hm2
  have hbit : c1.data.regs u3 &&& 1 = (if R.bs_all[S]'hS_lt then 1 else 0) := hu3 ▸ rdVal_bit0 hw hR hS_lt
  exact ⟨readSt_sym_nsS hR1 hq2 hr2 (by csym_reg hr2 [hS1]) hm2, hm2.trans hm1,
    by csym_reg hr2 [hbit], fun i hi hns => (csym_keep_ne hr2 i hi hns).trans (hk1 i hi)⟩

theorem readBitToSpine_detTB {o slot : Nat} (R : ReadCtx w) (hb : BlockAt p o (readBitToSpineCode R.dst slot))
    (S : Nat) (hslot : slot < 30) (hS_lt : S < R.bs_all.length) :
    RDet R o 30 (R.st S)
      (fun c c' => R.st (S + 1) c' ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.mem (R.hp0 + slot) = (if R.bs_all[S]'hS_lt then 1 else 0) ∧
        ∀ x, x ≠ R.hp0 + slot → c'.data.mem x = c.data.mem x) 30 := by
  refine detTAt_intro fun c hR => ?_
  tb_step (readBit_detTB R hb.left S hS_lt) hR => c1 ⟨hR1, hm1, hu3, hk1⟩
  tb_end (storeHp0Off_detTB R u3 (by simpa only [readBitCode_length] using hb.right) (S + 1) hslot) hR1 => c2 ⟨hR2, hm2, hH2, _⟩
  exact ⟨hR2, hH2.trans (hk1 regHp (by decide) (by decide)),
    by rw [hm2, Function.update_self, hu3], fun x hne => by rw [hm2, Function.update_of_ne hne, hm1]⟩

private theorem readRawBody_detTB {oB : Nat} (R : ReadCtx w) (hb : BlockAt p oB rawBodyCode)
    (h S0 N k : Nat) (m_pre : Nat → Nat) (blob_bs : List Bool)
    (hk : k + 1 ≤ N) (hblob_len : blob_bs.length = 8 * N) (hseg : SegAt R.bs_all S0 blob_bs)
    (hf8N : Fits w (8 * N)) (hfh : Fits w (h + 1 + (8 * N) / w + 1)) (hB : h + 1 + (8 * N) / w + 1 < R.B0) :
    RDet R oB 40
      (ByteBlobInv R h N m_pre (fun j => S0 + 8 * j) (fun t => blob_bs.getD t false) (k + 1))
      (fun _ c' => ByteBlobInv R h N m_pre (fun j => S0 + 8 * j) (fun t => blob_bs.getD t false) k c') 40 := by
  have hw := R.hw; have hw0 : 0 < w := (by pm_omega); have hfL := R.hfL
  have hS_end : S0 + 8 * N ≤ R.bs_all.length := hblob_len ▸ hseg.hle
  set j := N - (k + 1); set S := S0 + 8 * j; set P := 8 * j
  have hle_div := Nat.div_le_div_right (c := w) (show P ≤ 8 * N by pm_omega)
  det_split hb [rawBodyCode, emitFieldCode] => [hbRd, hbM8, hbWr, hbStep, hbS8]
  det_intro c => ⟨_, hR0, hH0, hD0, hP0, hE0, hm_hdr, hpre0, hbits0, hinv0⟩
  have hhp_le := hH0 ▸ hR0.hp
  tb_step (rd_readSt_detTB R hbRd S (by pm_omega)) hR0 => c1 ⟨hR1, hm1, hk1, hu3_1⟩
  have hB1 : c1.data.regs xB = 511 := hR1.2.2.2.2.2.1
  have hg8 : c1.data.regs u3 &&& 255 < 2 ^ 8 := lt_of_le_of_lt Nat.and_le_right (by norm_num)
  have hf_m8 : Fits w (c1.data.regs u3 &&& (511 >>> 1)) := fits_two_pow_le hw (by change _ &&& 255 < _; pm_omega)
  gs_step_ns 3 hbM8 [mask8Code] [hB1] => c2 hq2 hr2 hm2
  have hm2' := hm2.trans hm1
  have hk2 : Keep c c2 := fun i hi => ((csym_keep hr2) i hi).trans (hk1 i hi)
  have hu3_2 : c2.data.regs u3 = c1.data.regs u3 &&& 255 := by csym_reg hr2 [hB1]; rfl
  tb_step (wr_detTB hbWr (h + 1) P (c1.data.regs u3 &&& 255) hw (lt_trans hg8 (by norm_num))
      (fits_mono hfh (by generalize (8 * N) / w = q2 at hfh hle_div; generalize P / w = q1 at hle_div ⊢; pm_omega))
      (fits_mono hf8N (by pm_omega))
      (by generalize (8 * N) / w = q2 at hB hle_div; generalize P / w = q1 at hle_div ⊢; pm_omega))
    ⟨(hk2 xW (by decide)).trans hR0.xw, (hk2 xD (by decide)).trans hD0,
     (hk2 xP (by decide)).trans hP0, hu3_2, hm2'.symm ▸ hinv0⟩ => c3 ⟨hq3, hm3, hk3⟩
  have hP3 : c3.data.regs xP = P := (hk3 xP (by decide)).trans ((hk2 xP (by decide)).trans hP0)
  have hS3 : c3.data.regs xS = S := (hk3 xS (by decide)).trans ((hk2 xS (by decide)).trans hR0.s)
  gs_step_ns 2 hbStep [stepCode] [hP3] => c4 hq4 hr4 hm4
  have hS4 : c4.data.regs xS = S := (csym_reg_keep hr4 xS).trans hS3
  gs_end_ns hbS8 [stepS8Code] [hS4] => c5 hq5 hr5 hm5
  have hmem_eq : c5.data.mem = memW w c.data.mem (h + 1) P (c1.data.regs u3 &&& 255) := by rw [hm5, hm4, hm3, hm2']
  have hk45 : ∀ i : Fin numRegs, i.val < 11 → i ≠ xP → i ≠ xS → c5.data.regs i = c.data.regs i := fun i hi hnp hns =>
    (csym_keep_ne hr5 i hi hns).trans ((csym_keep_ne hr4 i hi hnp).trans ((hk3 i hi).trans (hk2 i hi)))
  have hbw := memW_byte_ok (by pm_omega) hg8 hinv0 hbits0 fun r hr => by
    rw [show (255 : Nat) = 2 ^ 8 - 1 by norm_num, and_two_pow_sub_one, Nat.testBit_mod_two_pow]
    simp only [hr, decide_true, Bool.true_and]
    rw [hu3_1, rdVal_sb hw0 c.data.mem R.a S 9 r (by pm_omega) (by pm_omega), readSt_sb hw0 hR0 (by pm_omega),
      getElem_idx_eq R.bs_all (by pm_omega : S + r = S0 + (P + r)), hseg.get (P + r) (by pm_omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by pm_omega), Option.getD_some]
  have hP8 : 8 * (N - k) = P + 8 := by pm_omega
  exact ⟨by pm_omega,
    readSt_of_keep hR0 (by rw [hq5, hq4, hq3, hq2, hR1.1, hR0.1]) hk45
      (by csym_reg hr5 [hS4]; pm_omega) (fun x hx => by rw [hmem_eq, memW_lt c.data.mem (by pm_omega)]),
    (hk45 regHp (by decide) (by decide) (by decide)).trans hH0,
    (hk45 xD (by decide) (by decide) (by decide)).trans hD0,
    by rw [csym_reg_keep hr5 xP]; csym_reg hr4 [hP3]; pm_omega,
    (hk45 xE (by decide) (by decide) (by decide)).trans hE0,
    by rw [hmem_eq, memW_lt c.data.mem (by pm_omega)]; exact hm_hdr,
    fun x hx => by rw [hmem_eq, memW_lt c.data.mem (by pm_omega)]; exact hpre0 x hx,
    by rw [hmem_eq, hP8]; exact hbw.1, by rw [hmem_eq, hP8]; exact hbw.2⟩

theorem byteBlobRun_detTB {shift o lB tB : Nat} (R : ReadCtx w) (body : RIs) (hlen : body.length = lB)
    (hbPre : BlockAt p o ([.const u4 1, .const u5 shift, .bin .shiftLeft xE u4 u5, .store regHp xE,
      .bin .add xD regHp u4, .const xP 0, .store xD xP] : RIs))
    (hbL : BlockAt p (o + 7) (forBlk (.eq xP xE) body (o + 7)))
    (h S0 N : Nat) (Sfn : Nat → Nat) (target : Nat → Bool) (hS0 : Sfn 0 = S0)
    (hshift : shift ≤ 8) (h8N : 1 <<< shift = 8 * N) (hfh1 : Fits w (h + 1)) (hB1 : h + 1 < R.B0)
    (hBody : ∀ m_pre k, k + 1 ≤ N → BlockAt p (o + 8) body →
      RDet R (o + 8) lB (ByteBlobInv R h N m_pre Sfn target (k + 1))
        (fun _ => ByteBlobInv R h N m_pre Sfn target k) tB) :
    RDet R o (7 + (lB + 2)) (fun c => R.st S0 c ∧ c.data.regs regHp = h)
      (fun c c' => ByteBlobInv R h N c.data.mem Sfn target 0 c') (7 + (N * (tB + 2) + 1)) := by
  have hw := R.hw; have hfsh : Fits w shift := fits_two_pow_le hw (by pm_omega)
  have hf8N : Fits w (8 * N) := by rw [← h8N, Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by norm_num) (by pm_omega)
  det_intro c => ⟨hR0, hH0⟩
  have hhp_le := hH0 ▸ hR0.hp
  gs_step 7 hbPre [] [hH0, h8N] => c1 hq1 hr1 hm1
  csym_eval [hH0, h8N] at hm1
  have hInvN : ByteBlobInv R h N c.data.mem Sfn target N c1 :=
    ⟨le_rfl, by simpa only [Nat.sub_self, hS0] using (readSt_sym hR0 hq1 hr1
        (le_of_eq (csym_reg_keep hr1 regHp).symm) ((csym_reg_keep hr1 xS).trans hR0.s)
        (fun x hx => by rw [hm1]; pm_upd_fast)),
     (csym_reg_keep hr1 regHp).trans hH0, by csym_reg hr1 [hH0], by csym_reg hr1 [Nat.sub_self], by csym_reg hr1 [h8N],
     by rw [hm1]; pm_upd_fast, fun x hx => by rw [hm1]; pm_upd_fast, fun _ ht => by simp at ht,
     by simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_div, Nat.zero_mod, Nat.add_zero, Nat.pow_zero]; rw [hm1, Function.update_self]; decide⟩
  tb_end (detT_forConst (lB := lB) R (.eq xP xE) body hlen tB
      (ByteBlobInv R h N c.data.mem Sfn target) hbL
      (fun _ _ _ hI => ⟨hI.1, readSt_goto _ hI.2.1, hI.2.2⟩)
      (fun _ h => by simp [condHolds, h.2.2.2.2.1, h.2.2.2.2.2.1])
      (fun _ _ h => by have hk := h.1; simp [condHolds, h.2.2.2.2.1, h.2.2.2.2.2.1]; pm_omega)
      (fun k hbB s hs => tb_apply (hBody c.data.mem k hs.1 hbB) hs) N) hInvN => _ hI
  exact hI

theorem readRawBlob_detTB {shift o : Nat} (R : ReadCtx w) (hb : BlockAt p o (readRawBlobCode shift o))
    (h S0 N : Nat) (blob_bs : List Bool) (hshift : shift ≤ 8) (h8N : 1 <<< shift = 8 * N)
    (hN_pos : 0 < N) (hblob_len : blob_bs.length = 8 * N) (hseg : SegAt R.bs_all S0 blob_bs)
    (hfh : Fits w (h + 1 + wordsFor w (8 * N) + 1)) (hB : h + 1 + wordsFor w (8 * N) + 1 < R.B0) :
    RDet R o 56 (fun c => R.st S0 c ∧ c.data.regs regHp = h)
      (fun c c' => R.st (S0 + 8 * N) c' ∧ c'.data.regs regHp = h + 1 + wordsFor w (8 * N) ∧
        c'.data.regs xF = h ∧ BlobAt w c'.data.mem (R.hp0 + 30) (c'.data.regs regHp) h blob_bs ∧
        AgreeOn 0 h c.data.mem c'.data.mem) (N * 42 + 15) := by
  have hw := R.hw; have hw0 : 0 < w := by pm_omega
  have hf8N : Fits w (8 * N) := by rw [← h8N, Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by norm_num) (by pm_omega)
  have hdiv_le : (8 * N) / w ≤ wordsFor w (8 * N) := div_le_wordsFor hw0
  det_split hb [readRawBlobCode] => [hbPre, hbL0, hbPost]
  have hbL : BlockAt p (o + 7) (forBlk (.eq xP xE) rawBodyCode (o + 7)) := by
    simpa only [readRawSegLoop, forBlk, whileBlk, show rawBodyCode.length = 40 from rfl, List.cons_append, Nat.add_assoc, Nat.reduceAdd] using hbL0
  det_intro c => ⟨hR0, hH0⟩
  have hhp_le := hH0 ▸ hR0.hp
  tb_step (byteBlobRun_detTB (lB := 40) R rawBodyCode rfl hbPre hbL h S0 N (fun j => S0 + 8 * j)
      (fun t => blob_bs.getD t false) (Nat.add_zero _) hshift h8N (fits_mono hfh (by pm_omega)) (by pm_omega)
      fun m_pre k hk hbB => readRawBody_detTB R hbB h S0 N k m_pre blob_bs hk hblob_len hseg hf8N
        (fits_mono hfh (by generalize (8 * N) / w = q at hdiv_le ⊢; pm_omega))
        (by generalize (8 * N) / w = q at hdiv_le hB ⊢; pm_omega))
    ⟨hR0, hH0⟩ => c2 ⟨_, hR2, hH2, _, _, hE2, hm_hdr, hpre2, hbits2, _⟩
  have hR2' : R.st (S0 + 8 * N) c2 := by simpa only [Nat.sub_zero] using hR2
  have hW2 := hR2'.xw; have hwf : 2 + (8 * N - 1) / w = 1 + wordsFor w (8 * N) := by rw [wordsFor_eq hw0 (by pm_omega)]; pm_omega
  have hdiv_le8 : (8 * N - 1) / w ≤ 8 * N - 1 := Nat.div_le_self _ _
  gs_end_ns hbPost [] [hH2, hE2, hW2] => c3 hq3 hr3 hm3
  have hH3 : c3.data.regs regHp = h + 1 + wordsFor w (8 * N) := by
    have h1 : c3.data.regs regHp = h + 2 + (8 * N - 1) / w := by csym_reg hr3 [hH2, hE2, hW2]
    generalize (8 * N - 1) / w = q at hwf h1; pm_omega
  have hunp : unpackWords w c2.data.mem (h + 1) blob_bs.length = blob_bs :=
    (unpackWords_eq_iff_sb hw0 c2.data.mem (h + 1) blob_bs).mpr fun t ht => by
      rw [hbits2 t (by simpa only [Nat.sub_zero, hblob_len] using ht)]
      dsimp only; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
  exact ⟨readSt_sym hR2' hq3 hr3 (by rw [hH3, hH2]; pm_omega) ((csym_reg_keep hr3 xS).trans hR2'.s) (fun x _ => congrFun hm3 x),
    hH3, by csym_reg hr3 [hH2],
    by rw [hH3, hm3]; exact ⟨by rw [hm_hdr, hblob_len], hhp_le, by rw [hblob_len], hunp⟩,
    fun x _ hx => hm3 ▸ hpre2 x hx⟩


/-! ## 4. `skipBytesTailCode`, `readSeedKeyCode`, and `readBytesBlobCode` -/

@[expose] def skipTagCheckCode : RIs :=
  rdCode ++ ([.const u4 1, .bin .and u3 u3 u4, .const u4 0] : RIs)

@[expose] def skipBytesBodyCode : RIs :=
  ([.const u5 9, .bin .add xS xS u5] : RIs) ++ skipTagCheckCode

@[expose] def skipBytesScanLoop (oL : Nat) : RIs :=
  .branch (.eq u3 u4) (oL + 26) :: skipBytesBodyCode ++ ([.jump oL] : RIs)

/-- Scan `m` `true`-framed 9-bit byte cells starting at `S0`, stopping AT the terminating `false`
bit (`S0 + 9 * m`) without consuming it (`48` instructions). -/
@[expose] def scanBytesCode (o : Nat) : RIs :=
  skipTagCheckCode ++ skipBytesScanLoop (o + 22)

/-- Scan `m` `true`-framed 9-bit byte cells AND consume the terminating `false` bit (`50` instrs). -/
@[expose] def skipBytesTailCode (o : Nat) : RIs :=
  scanBytesCode o ++ ([.const u5 1, .bin .add xS xS u5] : RIs)

private def ScanBytesInv (R : ReadCtx w) (S0 m : Nat) (m_init : Nat → Nat)
    (rs : Fin numRegs → Nat) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  k ≤ m ∧ R.st (S0 + 9 * (m - k)) c ∧
  c.data.mem = m_init ∧ c.data.regs u3 = (if k = 0 then 0 else 1) ∧ c.data.regs u4 = 0 ∧
  ∀ i : Fin numRegs, i.val < 11 → i ≠ xS → c.data.regs i = rs i

@[expose] def readSeedKeyCode (o : Nat) : RIs :=
  ([.const u4 1, .const u5 8, .bin .shiftLeft xE u4 u5, .store regHp xE,
    .bin .add xD regHp u4, .const xP 0, .store xD xP] : RIs) ++
  deconvLoop (o + 7) ++ skipBytesTailCode (o + 51) ++
  ([.copy xF regHp, .const u4 1, .const u5 8, .bin .shiftLeft u3 u4 u5,
    .bin .sub u3 u3 u4, .bin .div u3 u3 xW, .const u4 2,
    .bin .add regHp regHp u4, .bin .add regHp regHp u3] : RIs)

@[expose] def readBytesPrepCode : RIs :=
  [.copy xE xS, .copy xS xF, .bin .sub u3 xE xS, .const u4 1, .bin .add u3 u3 u4,
   .store regHp u3, .bin .add xD regHp u4, .const xP 0, .store xD xP]

@[expose] def readBytesPostCode : RIs :=
  [.copy xF regHp, .const u4 1, .bin .add xS xS u4, .bin .sub u3 xP u4,
   .bin .div u3 u3 xW, .const u4 2, .bin .add regHp regHp u4, .bin .add regHp regHp u3]

@[expose] def readBytesBlobCode (o : Nat) : RIs :=
  ([.copy xF xS] : RIs) ++ scanBytesCode (o + 1) ++ readBytesPrepCode ++
  copyLoop (o + 58) ++ emitFalseCode ++ readBytesPostCode

@[simp] theorem skipTagCheckCode_length : skipTagCheckCode.length = 22 := rfl
@[simp] theorem skipBytesBodyCode_length : skipBytesBodyCode.length = 24 := rfl
@[simp] theorem skipBytesScanLoop_length (oL : Nat) : (skipBytesScanLoop oL).length = 26 := rfl
@[simp] theorem scanBytesCode_length (o : Nat) : (scanBytesCode o).length = 48 := rfl
@[simp] theorem skipBytesTailCode_length (o : Nat) : (skipBytesTailCode o).length = 50 := rfl
@[simp] theorem readSeedKeyCode_length (o : Nat) : (readSeedKeyCode o).length = 110 := rfl
@[simp] theorem readBytesPrepCode_length : readBytesPrepCode.length = 9 := rfl
@[simp] theorem readBytesPostCode_length : readBytesPostCode.length = 8 := rfl
@[simp] theorem readBytesBlobCode_length (o : Nat) : (readBytesBlobCode o).length = 121 := rfl

theorem encode_bytes_len (bs : List (BitVec 8)) :
    (BitCodec.encode bs).length = 9 * bs.length + 1 := by
  rw [encode_bytes_dB, frameF_length]

theorem encode_bytes_tag (bs : List (BitVec 8)) (j : Nat) (hj : j < bs.length) :
    (BitCodec.encode bs)[9 * j]'(by rw [encode_bytes_len]; pm_omega) = true := by
  have heq : (BitCodec.encode bs)[9 * j]'(by rw [encode_bytes_len]; pm_omega) =
      (frameF bs.length (dB bs))[9 * j]'(by rw [frameF_length]; pm_omega) := by
    simp only [encode_bytes_dB]
  rw [heq, frameF_getElem]; simp [show 9 * j ≠ 9 * bs.length by pm_omega]

theorem encode_bytes_term (bs : List (BitVec 8)) :
    (BitCodec.encode bs)[9 * bs.length]'(by rw [encode_bytes_len]; pm_omega) = false := by
  have heq : (BitCodec.encode bs)[9 * bs.length]'(by rw [encode_bytes_len]; pm_omega) =
      (frameF bs.length (dB bs))[9 * bs.length]'(by rw [frameF_length]; pm_omega) := by
    simp only [encode_bytes_dB]
  rw [heq, frameF_getElem]; simp

private theorem encode_bytes_bit (bs : List (BitVec 8)) (j r : Nat) (hj : j < bs.length)
    (hr : r < 8) :
    (BitCodec.encode bs)[9 * j + 1 + r]'(by rw [encode_bytes_len]; pm_omega) = dB bs (8 * j + r) := by
  have heq : (BitCodec.encode bs)[9 * j + 1 + r]'(by rw [encode_bytes_len]; pm_omega) =
      (frameF bs.length (dB bs))[9 * j + 1 + r]'(by rw [frameF_length]; pm_omega) := by
    simp only [encode_bytes_dB]
  rw [heq, frameF_getElem]
  simp only [show 9 * j + 1 + r ≠ 9 * bs.length by pm_omega, ite_false,
    show (9 * j + 1 + r) % 9 = r + 1 by pm_omega, show (9 * j + 1 + r) / 9 = j by pm_omega,
    show r + 1 ≠ 0 by pm_omega]; congr 1

theorem skipTagCheck_detTB {o : Nat} (R : ReadCtx w) (hb : BlockAt p o skipTagCheckCode)
    (S : Nat) (hS_lt : S < R.bs_all.length) :
    RDet R o 22 (R.st S)
      (fun c c' => R.st S c' ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs u3 = (if R.bs_all[S]'hS_lt then 1 else 0) ∧ c'.data.regs u4 = 0 ∧ Keep c c') 22 := by
  have hw := R.hw
  refine detTAt_intro fun c hR => ?_
  tb_step (rd_readSt_detTB R hb.left S hS_lt) hR => c1 ⟨hR1, hm1, hk1, hu3⟩
  have hf_and : Fits w (c1.data.regs u3 &&& 1) :=
    lt_of_le_of_lt Nat.and_le_right (fits_two_pow_le hw (by norm_num))
  gs_end_ns (by simpa only [rdCode, List.length_cons, List.length_nil, Nat.reduceAdd] using hb.right) [] [] => c2 hq2 hr2 hm2
  have hbit : c1.data.regs u3 &&& 1 = (if R.bs_all[S]'hS_lt then 1 else 0) := hu3 ▸ rdVal_bit0 hw hR hS_lt
  exact ⟨readSt_sym_ns hR1 hq2 hr2 hm2, hm2.trans hm1, by csym_reg hr2 [hbit], by csym_reg hr2 [],
    fun i hi => ((csym_keep hr2) i hi).trans (hk1 i hi)⟩

theorem scanBytes_detTB {o : Nat} (R : ReadCtx w) (hb : BlockAt p o (scanBytesCode o))
    (S0 m : Nat) (hS_end : S0 + 9 * m + 1 ≤ R.bs_all.length)
    (htags : ∀ j (hj : j < m), R.bs_all[S0 + 9 * j]'(by pm_omega) = true)
    (hterm : R.bs_all[S0 + 9 * m]'(by pm_omega) = false) :
    RDet R o 48 (R.st S0)
      (fun c c' => R.st (S0 + 9 * m) c' ∧ c'.data.mem = c.data.mem ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xS → c'.data.regs i = c.data.regs i) (26 * m + 23) := by
  have hw := R.hw
  have hbL : BlockAt p (o + 22) (forBlk (.eq u3 u4) skipBytesBodyCode (o + 22)) := by
    simpa only [skipTagCheckCode_length, skipBytesScanLoop, forBlk, whileBlk, skipBytesBodyCode_length,
      List.cons_append, Nat.add_assoc, Nat.reduceAdd] using hb.right
  refine detTAt_intro fun c hR0 => ?_
  tb_step (skipTagCheck_detTB R hb.left S0 (by pm_omega)) hR0 => c1 ⟨hR1, hm1, hu3, hu4, hk1⟩
  have hInvM : ScanBytesInv R S0 m c.data.mem c.data.regs m c1 :=
    ⟨le_rfl, by simpa only [Nat.sub_self, Nat.mul_zero, Nat.add_zero] using hR1, hm1, by
      rcases Nat.eq_zero_or_pos m with rfl | hp
      · simp only [ite_true]; rw [hu3]; simpa using hterm
      · simp only [show m ≠ 0 by pm_omega, ite_false]; rw [hu3]; simpa using htags 0 hp,
     hu4, fun i hi _ => hk1 i hi⟩
  tb_end (detT_forConst R (.eq u3 u4) skipBytesBodyCode skipBytesBodyCode_length 24
      (ScanBytesInv R S0 m c.data.mem c.data.regs) hbL
      (fun _ _ _ hI => ⟨hI.1, readSt_goto _ hI.2.1, hI.2.2⟩)
      (fun _ h => by simp [condHolds, h.2.2.2.1, h.2.2.2.2.1])
      (fun _ _ h => by simp [condHolds, h.2.2.2.1, h.2.2.2.2.1])
      (fun k hbBody s h => by
        rcases h with ⟨hk, hRs, hms, _, _, hrs⟩
        set j := m - (k + 1); set S := S0 + 9 * j
        have hSs := hRs.s; have hfS9 : Fits w (S + 9) := R.fL (by pm_omega)
        gs_step_ns 2 hbBody.left [] [hSs] => s1 hq1 hr1 hm1'
        have hRs1 : R.st (S + 9) s1 := readSt_sym_nsS hRs hq1 hr1 (by csym_reg hr1 [hSs]) hm1'
        tb_end (skipTagCheck_detTB R (by simpa only [List.length_cons, List.length_nil, Nat.reduceAdd] using hbBody.right) (S + 9) (by pm_omega))
          hRs1 => s2 ⟨hR2, hm2, hu3_2, hu4_2, hk2⟩
        exact ⟨by pm_omega, by rwa [show S + 9 = S0 + 9 * (m - k) by pm_omega] at hR2,
          hm2.trans (hm1'.trans hms), by
            rcases Nat.eq_zero_or_pos k with rfl | hp
            · simp only [ite_true]; rw [hu3_2]; simp [show S + 9 = S0 + 9 * m by pm_omega, hterm]
            · simp only [show k ≠ 0 by pm_omega, ite_false]; rw [hu3_2]
              simp [show S + 9 = S0 + 9 * (j + 1) by pm_omega, htags (j + 1) (by pm_omega)],
          hu4_2, fun i hi hns =>
            (hk2 i hi).trans ((csym_keep_ne hr1 i hi hns).trans (hrs i hi hns))⟩) m)
    hInvM => c2 ⟨_, hR2, hm2, _, _, hrs2⟩
  exact ⟨by simpa only [Nat.sub_zero] using hR2, hm2, hrs2⟩

theorem skipBytesTail_detTB {o : Nat} (R : ReadCtx w) (hb : BlockAt p o (skipBytesTailCode o))
    (S0 m : Nat) (hS_end : S0 + 9 * m + 1 ≤ R.bs_all.length)
    (htags : ∀ j (hj : j < m), R.bs_all[S0 + 9 * j]'(by pm_omega) = true)
    (hterm : R.bs_all[S0 + 9 * m]'(by pm_omega) = false) :
    RDet R o 50 (R.st S0)
      (fun c c' => R.st (S0 + 9 * m + 1) c' ∧ c'.data.mem = c.data.mem ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xS → c'.data.regs i = c.data.regs i) (26 * m + 25) := by
  have hw := R.hw; have hfS1 : Fits w (S0 + 9 * m + 1) := R.fL (by pm_omega)
  refine detTAt_intro fun c hR0 => ?_
  tb_step (scanBytes_detTB R hb.left S0 m hS_end htags hterm) hR0 => c1 ⟨hR1, hm1, hk1⟩
  have hS1 := hR1.s
  gs_end_ns (by simpa only [scanBytesCode_length] using hb.right) [] [hS1] => c2 hq2 hr2 hm2
  exact ⟨readSt_sym_nsS hR1 hq2 hr2 (by csym_reg hr2 [hS1]) hm2, hm2.trans hm1,
    fun i hi hns => (csym_keep_ne hr2 i hi hns).trans (hk1 i hi hns)⟩

private theorem seedDeconvBody_detTB {oB : Nat} (R : ReadCtx w) (hb : BlockAt p oB dbodyCode)
    (h S0 k : Nat) (seed : List (BitVec 8)) (m_pre : Nat → Nat)
    (hk : k + 1 ≤ 32) (hseg : SegAt R.bs_all S0 (BitCodec.encode seed))
    (hS_end : S0 + 9 * seed.length + 10 ≤ R.bs_all.length)
    (hfh : Fits w (h + 1 + 256 / w + 1)) (hB : h + 1 + 256 / w + 1 < R.B0) :
    RDet R oB 42
      (ByteBlobInv R h 32 m_pre (fun j => S0 + 9 * min j seed.length) (dB seed) (k + 1))
      (fun _ c' => ByteBlobInv R h 32 m_pre (fun j => S0 + 9 * min j seed.length) (dB seed) k c') 42 := by
  have hw := R.hw; have hw0 : 0 < w := (by pm_omega); have hlen_sd := encode_bytes_len seed
  set K := seed.length; set j := 32 - (k + 1); set S := S0 + 9 * min j K; set P := 8 * j
  have hf256 : Fits w 256 := fits_two_pow_le hw (by norm_num)
  have hle_div := Nat.div_le_div_right (c := w) (show P ≤ 256 by pm_omega)
  det_split hb [dbodyCode] => [hbRd, hbFix, hbWr, hbStep]
  det_intro c => ⟨_, hR0, hH0, hD0, hP0, hE0, hm_hdr, hpre0, hbits0, hinv0⟩
  have hhp_le := hH0 ▸ hR0.hp
  tb_step (rd_readSt_detTB R hbRd S (by pm_omega)) hR0 => c1 ⟨hR1, hm1, hk1, hu3_1⟩
  set gv := rdVal w (c.data.mem (R.a + S / w)) (c.data.mem (R.a + S / w + 1)) (S % w) 9
  set gv' := (gv >>> 1) * (gv &&& 1)
  have hgv1 : gv &&& 1 ≤ 1 := Nat.and_le_right
  have hg_sh : gv >>> 1 < 2 ^ 8 := by
    rw [Nat.shiftRight_eq_div_pow]; have := rdVal_lt (w := w) (c.data.mem (R.a + S / w))
      (c.data.mem (R.a + S / w + 1)) (S % w) 9 (by pm_omega); pm_omega
  have hg'8 : gv' < 2 ^ 8 := lt_of_le_of_lt (le_trans (Nat.mul_le_mul_left _ hgv1) (Nat.mul_one _).le) hg_sh
  have hf_f1 : Fits w (gv &&& 1) := fits_two_pow_le hw (by pm_omega)
  have hf_sh : Fits w (gv >>> 1) := fits_two_pow_le hw (by pm_omega)
  have hf_g' : Fits w gv' := fits_two_pow_le hw (by pm_omega)
  have hf_m9 : Fits w ((gv &&& 1) * 9) := fits_two_pow_le hw (by pm_omega)
  have hf_S9 : Fits w (S + (gv &&& 1) * 9) := R.fL (by pm_omega)
  have hS1 := hR1.s
  gs_step_ns 7 hbFix [dfixCode] [hu3_1, hS1] => c2 hq2 hr2 hm2
  have hm2' := hm2.trans hm1
  have hu3_2 : c2.data.regs u3 = gv' := by csym_reg hr2 [hu3_1]; rfl
  have hS2 : c2.data.regs xS = S + (gv &&& 1) * 9 := by csym_reg hr2 [hu3_1, hS1]
  have hk2 : ∀ i : Fin numRegs, i.val < 11 → i ≠ xS → c2.data.regs i = c.data.regs i := fun i hi hns =>
    (csym_keep_ne hr2 i hi hns).trans (hk1 i hi)
  clear hbRd hbFix hr2 hm2 hm1 hk1 hu3_1 hS1
  tb_step (wr_detTB hbWr (h + 1) P gv' hw (lt_of_lt_of_le hg'8 (by norm_num))
      (fits_mono hfh (by generalize 256 / w = q2 at hfh hle_div; generalize P / w = q1 at hle_div ⊢; pm_omega))
      (fits_mono hf256 (by pm_omega))
      (by generalize 256 / w = q2 at hB hle_div; generalize P / w = q1 at hle_div ⊢; pm_omega))
    ⟨(hk2 xW (by decide) (by decide)).trans hR0.xw, (hk2 xD (by decide) (by decide)).trans hD0,
     (hk2 xP (by decide) (by decide)).trans hP0, hu3_2, hm2'.symm ▸ hinv0⟩ => c3 ⟨hq3, hm3, hk3⟩
  have hP3 : c3.data.regs xP = P := (hk3 xP (by decide)).trans ((hk2 xP (by decide) (by decide)).trans hP0)
  clear hbWr hu3_2
  gs_end_ns hbStep [dstepCode] [hP3] => c4 hq4 hr4 hm4
  have hmem_eq : c4.data.mem = memW w c.data.mem (h + 1) P gv' := by rw [hm4, hm3, hm2']
  have hregs : ∀ i : Fin numRegs, i.val < 11 → i ≠ xP → i ≠ xS → c4.data.regs i = c.data.regs i := fun i hi hnp hns =>
    (csym_keep_ne hr4 i hi hnp).trans ((hk3 i hi).trans (hk2 i hi hns))
  have hstep : S + (gv &&& 1) * 9 = S0 + 9 * min (32 - k) K ∧ ∀ r < 8, gv'.testBit r = dB seed (P + r) := by
    have htb0 : gv.testBit 0 = sb w c.data.mem R.a S := rdVal_sb hw0 c.data.mem R.a S 9 0 (by pm_omega) (by pm_omega)
    rcases Nat.lt_or_ge j K with hjK | hjK
    · have hmj : min j K = j := Nat.min_eq_left (le_of_lt hjK)
      have htag : sb w c.data.mem R.a S = true := by
        rw [readSt_sb hw0 hR0 (by pm_omega), getElem_idx_eq R.bs_all (show S = S0 + 9 * j by simp [S, hmj]),
          hseg.get (9 * j) (by pm_omega)]; exact encode_bytes_tag seed j (by pm_omega)
      have hf1 : gv &&& 1 = 1 := by rw [and_one_of_testBit, htb0, htag]; rfl
      refine ⟨by rw [hf1, show min (32 - k) K = j + 1 by pm_omega]; simp [S, hmj]; pm_omega, fun r hr => ?_⟩
      rw [show gv' = gv >>> 1 by simp [gv', hf1], Nat.testBit_shiftRight,
        rdVal_sb hw0 c.data.mem R.a S 9 (1 + r) (by pm_omega) (by pm_omega), readSt_sb hw0 hR0 (by pm_omega),
        getElem_idx_eq R.bs_all (show S + (1 + r) = S0 + (9 * j + 1 + r) by simp [S, hmj]; pm_omega),
        hseg.get (9 * j + 1 + r) (by pm_omega)]; exact encode_bytes_bit seed j r (by pm_omega) hr
    · have hmj : min j K = K := Nat.min_eq_right hjK
      have htag : sb w c.data.mem R.a S = false := by
        rw [readSt_sb hw0 hR0 (by pm_omega), getElem_idx_eq R.bs_all (show S = S0 + 9 * K by simp [S, hmj]),
          hseg.get (9 * K) (by pm_omega)]; exact encode_bytes_term seed
      have hf0 : gv &&& 1 = 0 := by rw [and_one_of_testBit, htb0, htag]; rfl
      refine ⟨by rw [hf0, show min (32 - k) K = K by pm_omega]; simp [S, hmj], fun r hr => ?_⟩
      rw [show gv' = 0 by simp [gv', hf0], Nat.zero_testBit, Templates.DeconvLoop.dB_of_ge seed (P + r) (by pm_omega)]
  have hbw := memW_byte_ok (by pm_omega) hg'8 hinv0 hbits0 hstep.2
  have hP8 : 8 * (32 - k) = P + 8 := by pm_omega
  exact ⟨by pm_omega,
    readSt_of_keep hR0 (by rw [hq4, hq3, hq2, hR1.1, hR0.1]) hregs
      ((csym_reg_keep hr4 xS).trans ((hk3 xS (by decide)).trans (hS2.trans hstep.1)))
      (fun x hx => by rw [hmem_eq, memW_lt c.data.mem (by pm_omega)]),
    (hregs regHp (by decide) (by decide) (by decide)).trans hH0,
    (hregs xD (by decide) (by decide) (by decide)).trans hD0,
    by csym_reg hr4 [hP3]; pm_omega,
    (hregs xE (by decide) (by decide) (by decide)).trans hE0,
    by rw [hmem_eq, memW_lt c.data.mem (by pm_omega)]; exact hm_hdr,
    fun x hx => by rw [hmem_eq, memW_lt c.data.mem (by pm_omega)]; exact hpre0 x hx,
    by rw [hmem_eq, hP8]; exact hbw.1, by rw [hmem_eq, hP8]; exact hbw.2⟩

theorem readSeedKey_detTB {o : Nat} (R : ReadCtx w) (hb : BlockAt p o (readSeedKeyCode o))
    (h S0 : Nat) (seed : List (BitVec 8)) (hseg : SegAt R.bs_all S0 (BitCodec.encode seed))
    (hS_end : S0 + 9 * seed.length + 10 ≤ R.bs_all.length)
    (hfh : Fits w (h + 1 + wordsFor w 256 + 1)) (hB : h + 1 + wordsFor w 256 + 1 < R.B0) :
    RDet R o 110 (fun c => R.st S0 c ∧ c.data.regs regHp = h)
      (fun c c' => R.st (S0 + 9 * seed.length + 1) c' ∧ c'.data.regs regHp = h + 1 + wordsFor w 256 ∧
        c'.data.regs xF = h ∧ BlobAt w c'.data.mem (R.hp0 + 30) (c'.data.regs regHp) h (BitCodec.encode (bytesToKey32 seed)) ∧
        AgreeOn 0 h c.data.mem c'.data.mem) (1450 + 26 * seed.length) := by
  have hw := R.hw; have hw0 : 0 < w := (by pm_omega); have hlen_sd := encode_bytes_len seed; set K := seed.length
  have hdiv_le : 256 / w ≤ wordsFor w 256 := div_le_wordsFor hw0
  det_split hb [readSeedKeyCode] => [hbPre, hbL0, hbSkip, hbPost]
  have hbL : BlockAt p (o + 7) (forBlk (.eq xP xE) dbodyCode (o + 7)) := by
    simpa only [deconvLoop, forBlk, whileBlk, show dbodyCode.length = 42 from rfl, List.cons_append, Nat.add_assoc, Nat.reduceAdd] using hbL0
  det_intro c => ⟨hR0, hH0⟩
  have hhp_le := hH0 ▸ hR0.hp
  tb_step (byteBlobRun_detTB (lB := 42) R dbodyCode rfl hbPre hbL h S0 32 (fun j => S0 + 9 * min j K) (dB seed)
      (by simp) le_rfl (by decide) (fits_mono hfh (by pm_omega)) (by pm_omega)
      fun m_pre k hk hbB => seedDeconvBody_detTB R hbB h S0 k seed m_pre hk hseg hS_end
        (fits_mono hfh (by generalize 256 / w = q at hdiv_le ⊢; pm_omega))
        (by generalize 256 / w = q at hdiv_le hB ⊢; pm_omega))
    ⟨hR0, hH0⟩ => c2 ⟨_, hR2, hH2, _, _, _, hm_hdr, hpre2, hbits2, _⟩
  set S_mid := S0 + 9 * min 32 K; set m_rem := K - min 32 K
  have hS_rem_eq : S_mid + 9 * m_rem = S0 + 9 * K := by pm_omega
  tb_step (skipBytesTail_detTB R hbSkip S_mid m_rem (by pm_omega)
      (fun j hj => by
        rw [getElem_idx_eq R.bs_all (by pm_omega : S_mid + 9 * j = S0 + 9 * (min 32 K + j)),
          hseg.get (9 * (min 32 K + j)) (by pm_omega)]
        exact encode_bytes_tag seed (min 32 K + j) (by pm_omega))
      (by rw [getElem_idx_eq R.bs_all hS_rem_eq, hseg.get (9 * K) (by pm_omega)]; exact encode_bytes_term seed))
    (by simpa only [Nat.sub_zero] using hR2) => c3 ⟨hR3, hm3, hk3⟩
  have hH3 : c3.data.regs regHp = h := (hk3 regHp (by decide) (by decide)).trans hH2
  have hW3 := hR3.xw; have hwf : wordsFor w 256 = 255 / w + 1 := wordsFor_eq hw0 (by norm_num)
  have hf_div : Fits w ((256 - 1) / w) := fits_two_pow_le hw (by have := Nat.div_le_self (256 - 1) w; pm_omega)
  have hsh255 : 1 <<< 8 - 1 = 255 := rfl
  have hfh' : Fits w (h + 2 + 255 / w) := fits_mono hfh (by rw [hwf]; generalize 255 / w = q; pm_omega)
  gs_end_ns hbPost [] [hH3, hW3, hsh255] => c4 hq4 hr4 hm4
  have hm4' := hm4.trans hm3
  have hH4 : c4.data.regs regHp = h + 1 + wordsFor w 256 := by
    have h1 : c4.data.regs regHp = h + 2 + 255 / w := by csym_reg hr4 [hH3, hW3, hsh255]
    generalize 255 / w = q at hwf h1; pm_omega
  have hunp : unpackWords w c2.data.mem (h + 1) (BitCodec.encode (bytesToKey32 seed)).length =
      BitCodec.encode (bytesToKey32 seed) := by
    rw [encode_bytesToKey32_eq_deframe, unpackWords_eq_iff_sb hw0 c2.data.mem (h + 1) (deframe 32 seed)]
    intro t ht; rw [deframe_length] at ht; simp only [deframe, List.getElem_ofFn]; exact hbits2 t (by simpa using ht)
  exact ⟨hS_rem_eq ▸ readSt_sym hR3 hq4 hr4 (by rw [hH4, hH3]; pm_omega) ((csym_reg_keep hr4 xS).trans hR3.s)
      (fun x _ => congrFun hm4 x), hH4, by csym_reg hr4 [hH3],
    by rw [hH4, hm4']; exact ⟨by rw [hm_hdr, encode_bv_length], hhp_le, by rw [encode_bv_length], hunp⟩,
    fun x _ hx => hm4' ▸ hpre2 x hx⟩

theorem readBytesBlob_detTB {o : Nat} (R : ReadCtx w) (hb : BlockAt p o (readBytesBlobCode o))
    (h S0 : Nat) (bs : List (BitVec 8)) (hseg : SegAt R.bs_all S0 (BitCodec.encode bs))
    (hf_enc : Fits w (BitCodec.encode bs).length)
    (hfh : Fits w (h + 1 + wordsFor w (BitCodec.encode bs).length + 1))
    (hB : h + 1 + wordsFor w (BitCodec.encode bs).length + 1 < R.B0) :
    RDet R o 121 (fun c => R.st S0 c ∧ c.data.regs regHp = h)
      (fun c c' => R.st (S0 + (BitCodec.encode bs).length) c' ∧
        c'.data.regs regHp = h + 1 + wordsFor w (BitCodec.encode bs).length ∧ c'.data.regs xF = h ∧
        BlobAt w c'.data.mem (R.hp0 + 30) (c'.data.regs regHp) h (BitCodec.encode bs) ∧
        AgreeOn 0 h c.data.mem c'.data.mem) (64 * bs.length + 65) := by
  have hw := R.hw; have hw0 : 0 < w := (by pm_omega); have hS_end := hseg.hle; have hfL := R.hfL
  set K := bs.length; have henc_len : (BitCodec.encode bs).length = 9 * K + 1 := encode_bytes_len bs
  have hf9K1 : Fits w (9 * K + 1) := henc_len ▸ hf_enc
  have hdiv_9K : (9 * K) / w < wordsFor w (BitCodec.encode bs).length := div_lt_wordsFor hw0 (by pm_omega)
  have hcpLen : (copyLoop (o + 58)).length = 38 := rfl
  det_split hb [readBytesBlobCode] => [hbCp, hbScan, hbPrep, hbLoop, hbEF, hbPost0]
  have hbEF' : BlockAt p (o + 96) (([.const u3 0] : RIs) ++ (wrCode ++ ([.const u5 1, .bin .add xP xP u5] : RIs))) := by
    simpa only [emitFalseCode, emitFieldCode, hcpLen, List.cons_append, List.nil_append, List.append_assoc,
      Nat.add_assoc, Nat.reduceAdd] using hbEF
  det_split hbEF' => [hbU3, hbWr, hbStepP]
  have hbPost : BlockAt p (o + 113) readBytesPostCode := by simpa only [hcpLen, Nat.add_assoc, Nat.reduceAdd] using hbPost0
  det_intro c => ⟨hR0, hH0⟩
  have hhp_le := hH0 ▸ hR0.hp; have ha_ok := hR0.ahp
  gs_step_ns 1 hbCp [] [] => c1 hq1 hr1 hm1
  have hR1 : R.st S0 c1 := readSt_sym_ns hR0 hq1 hr1 hm1
  have hF1 : c1.data.regs xF = S0 := by csym_reg hr1 [hR0.s]
  have hH1 : c1.data.regs regHp = h := (csym_reg_keep hr1 regHp).trans hH0
  tb_step (scanBytes_detTB R hbScan S0 K (by pm_omega)
      (fun j hj => (hseg.get (9 * j) (by pm_omega)).trans (encode_bytes_tag bs j hj))
      ((hseg.get (9 * K) (by pm_omega)).trans (encode_bytes_term bs))) hR1 => c2 ⟨hR2, hm2, hk2⟩
  have hS2 := hR2.s; have hF2 : c2.data.regs xF = S0 := (hk2 xF (by decide) (by decide)).trans hF1
  have hH2 : c2.data.regs regHp = h := (hk2 regHp (by decide) (by decide)).trans hH1
  gs_step 9 hbPrep [readBytesPrepCode] [hS2, hF2, hH2, Nat.add_sub_cancel_left] => c3 hq3 hr3 hm3
  set m_prep := Function.update (Function.update c.data.mem h (9 * K + 1)) (h + 1) 0
  have hm3' : c3.data.mem = m_prep := by csym_eval [hS2, hF2, hH2, hm2, hm1, Nat.add_sub_cancel_left] at hm3; exact hm3
  have hC0 : CopyInv w R.a (h + 1) S0 0 K m_prep c3.data.regs R.q0 K c3 :=
    ⟨le_rfl, hq3.trans hR2.1, (csym_reg_keep hr3 xW).trans hR2.xw, (csym_reg_keep hr3 xMask).trans hR2.2.2.2.2.1,
     (csym_reg_keep hr3 xA).trans hR2.2.2.2.2.2.2.1, by csym_reg hr3 [hH2],
     by csym_reg hr3 [hS2], (csym_reg_keep hr3 xB).trans hR2.2.2.2.2.2.1,
     by csym_reg hr3 [hF2]; pm_omega, by csym_reg hr3 []; pm_omega,
     fun _ _ _ _ => rfl, fun _ _ => congrFun hm3' _, fun _ hi => by simp at hi,
     fun _ ht => by simp at ht, by simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero, Nat.zero_div,
       Nat.zero_mod, Nat.pow_zero]; rw [hm3']; dsimp only [m_prep]; rw [Function.update_self]; decide⟩
  have hd_end := div_lt_wordsFor hw0 (show S0 + 9 * K < R.bs_all.length by pm_omega)
  refine detTAt_step_detBT4 (copyLoop_detBT4 (spec := spec) (M := M) (N_sm := max 15 (o + 121))
      (B0 := R.B0) hbLoop R.a (h + 1) S0 0 K m_prep c3.data.regs R.q0 hw (R.fL (by pm_omega))
      (fits_mono hfh (by generalize (S0 + 9 * K) / w = q at hd_end ⊢; pm_omega)) (fits_mono hf_enc (by pm_omega))
      (fits_mono hfh (by simp only [Nat.zero_add]; generalize (9 * K) / w = q at hdiv_9K ⊢; pm_omega))
      (fun i hi => by have hd := div_lt_wordsFor hw0 (show i < R.bs_all.length by pm_omega); generalize i / w = qi at hd ⊢; pm_omega)
      (by pm_omega) (by pm_omega)
      (by generalize (S0 + 9 * K) / w = q at hd_end hB ⊢; pm_omega)
      (by simp only [Nat.zero_add]; generalize (9 * K) / w = q at hdiv_9K hB ⊢; pm_omega))
    hC0 le_rfl (fun c4 hC4 => ?_) (by pm_omega) (by pm_omega) (by pm_omega)
  obtain ⟨_, hq4, hW4, hM4, hA4, hD4, _, hB4, hS4, hP4, hrs4, hlow4, _, hbits4, hinv4⟩ := hC4
  simp only [Nat.sub_zero, Nat.zero_add] at hS4 hP4 hbits4 hinv4
  gs_step_ns 1 hbU3 [] [] => c5 hq5 hr5 hm5
  tb_step (wr_detTB hbWr (h + 1) (9 * K) 0 hw (by norm_num)
      (fits_mono hfh (by generalize (9 * K) / w = q at hdiv_9K ⊢; pm_omega)) (fits_mono hf9K1 (by pm_omega))
      (by generalize (9 * K) / w = q at hdiv_9K hB ⊢; pm_omega))
    ⟨(csym_reg_keep hr5 xW).trans hW4, (csym_reg_keep hr5 xD).trans hD4, (csym_reg_keep hr5 xP).trans hP4,
     by csym_reg hr5 [], hm5.symm ▸ hinv4⟩ => c6 ⟨hq6, hm6, hk6⟩
  have hP6 : c6.data.regs xP = 9 * K := (hk6 xP (by decide)).trans ((csym_reg_keep hr5 xP).trans hP4)
  gs_step_ns 2 hbStepP [] [hP6] => c7 hq7 hr7 hm7
  have hmem7 : c7.data.mem = memW w c4.data.mem (h + 1) (9 * K) 0 := by rw [hm7, hm6, hm5]
  have hk47 : ∀ i : Fin numRegs, i.val < 11 → i ≠ xP → c7.data.regs i = c4.data.regs i := fun i hi hnp =>
    (csym_keep_ne hr7 i hi hnp).trans ((hk6 i hi).trans ((csym_keep hr5) i hi))
  have hH7 : c7.data.regs regHp = h :=
    (hk47 regHp (by decide) (by decide)).trans ((hrs4 regHp (by decide) (by decide) (by decide)).trans ((csym_reg_keep hr3 regHp).trans hH2))
  have hS7 : c7.data.regs xS = S0 + 9 * K := (hk47 xS (by decide) (by decide)).trans hS4
  have hP7 : c7.data.regs xP = 9 * K + 1 := by csym_reg hr7 [hP6]
  have hW7 : c7.data.regs xW = w := (hk47 xW (by decide) (by decide)).trans hW4
  have hwf : wordsFor w (9 * K + 1) = (9 * K) / w + 1 := by rw [wordsFor_eq hw0 (by pm_omega)]; rfl
  have hdiv_le9 : (9 * K) / w ≤ 9 * K := Nat.div_le_self _ _
  have hfh' : Fits w (h + 2 + (9 * K) / w) := fits_mono hfh (by rw [henc_len, hwf]; generalize (9 * K) / w = q; pm_omega)
  have hfS1 : Fits w (S0 + 9 * K + 1) := R.fL (by pm_omega)
  gs_end_ns hbPost [readBytesPostCode] [hH7, hS7, hP7, hW7, Nat.add_sub_cancel] => c8 hq8 hr8 hm8
  have hH8 : c8.data.regs regHp = h + 1 + wordsFor w (BitCodec.encode bs).length := by
    have h1 : c8.data.regs regHp = h + 2 + (9 * K) / w := by csym_reg hr8 [hH7, hP7, hW7, Nat.add_sub_cancel]
    rw [henc_len, hwf]; generalize (9 * K) / w = q at h1 ⊢; pm_omega
  have hlow8 : ∀ x < h + 1, c8.data.mem x = m_prep x := fun x hx => by rw [hm8, hmem7, memW_lt c4.data.mem hx, hlow4 x hx]
  have hm_lt_h : ∀ x < h, c8.data.mem x = c.data.mem x := fun x hx => by
    rw [hlow8 x (by pm_omega)]; dsimp only [m_prep]; pm_upd_fast
  have hunp : unpackWords w c8.data.mem (h + 1) (BitCodec.encode bs).length = BitCodec.encode bs :=
    (unpackWords_eq_iff_sb hw0 c8.data.mem (h + 1) (BitCodec.encode bs)).mpr fun t ht => by
      rw [hm8, hmem7]; by_cases htt : t < 9 * K
      · rw [sb_memW_lt hw0 c4.data.mem (h + 1) (9 * K) 0 t htt, hbits4 t htt]
        have hd := div_lt_wordsFor hw0 (show S0 + t < R.bs_all.length by pm_omega)
        have hmp : m_prep (R.a + (S0 + t) / w) = c.data.mem (R.a + (S0 + t) / w) := by dsimp only [m_prep]; pm_upd_fast
        unfold sb; rw [hmp, ← sb, readSt_sb hw0 hR0 (by pm_omega)]; exact hseg.get t ht
      · obtain rfl : t = 9 * K := by pm_omega
        simpa using (sb_memW_field hw0 c4.data.mem (h + 1) (9 * K) 0 0 (by pm_omega) hinv4).trans (encode_bytes_term bs).symm
  exact ⟨readSt_frame hR0 (by rw [hq8, hq7, hq6, hq5, hq4, hR0.1])
      ((csym_reg_keep hr8 regFp).trans ((hk47 regFp (by decide) (by decide)).trans
        ((hrs4 regFp (by decide) (by decide) (by decide)).trans ((csym_reg_keep hr3 regFp).trans (hR2.fp.trans hR0.fp.symm)))))
      (by rw [hH8, hH0]; pm_omega) ((csym_reg_keep hr8 xW).trans (hW7.trans hR0.xw.symm))
      ((csym_reg_keep hr8 xMask).trans ((hk47 xMask (by decide) (by decide)).trans (hM4.trans hR0.2.2.2.2.1.symm)))
      ((csym_reg_keep hr8 xB).trans ((hk47 xB (by decide) (by decide)).trans (hB4.trans hR0.2.2.2.2.2.1.symm)))
      ((csym_reg_keep hr8 xA).trans ((hk47 xA (by decide) (by decide)).trans (hA4.trans hR0.2.2.2.2.2.2.1.symm)))
      (by csym_reg hr8 [hS7]; pm_omega) (fun x hx => hm_lt_h x (by pm_omega)),
    hH8, by csym_reg hr8 [hH7],
    ⟨by rw [hlow8 h (by pm_omega), henc_len]; dsimp only [m_prep]; pm_upd_fast, hhp_le, by rw [hH8], hunp⟩,
    fun x _ hx => hm_lt_h x hx⟩

end ReadAll

end SplitReadBase


local macro "sp_safe" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (pm_csym_safe [$ls,*]; all_goals try first
    | assumption
    | exact fits_two_pow_le (by assumption) (by decide)
    | exact fits_two_pow_le (by assumption) (by pm_omega)))
local macro "sp_step" la:term:max hb:term:max "[" ds:Lean.Parser.Tactic.simpLemma,* "]" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" " => " s:ident hq:ident hr:ident hm:ident : tactic =>
  `(tactic| refine detTAt_csym $la $hb (by (try dsimp only [$ds,*]); csym_run) (by sp_safe [$ls,*]) (by pm_csym_touch [$ls,*]) (fun $s $hq $hr $hm => ?_))
local macro "sp_step_ns" la:term:max hb:term:max "[" ds:Lean.Parser.Tactic.simpLemma,* "]" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" " => " s:ident hq:ident hr:ident hm:ident : tactic =>
  `(tactic| refine detTAt_csym_ns $la $hb (by (try dsimp only [$ds,*]); csym_run) (by sp_safe [$ls,*]) (by pm_csym_touch [$ls,*]) (fun $s $hq $hr $hm => ?_))
local macro "sp_end" hb:term:max "[" ds:Lean.Parser.Tactic.simpLemma,* "]" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" " => " s:ident hq:ident hr:ident hm:ident : tactic =>
  `(tactic| refine detTAt_csym_end $hb (by (try dsimp only [$ds,*]); csym_run) (by sp_safe [$ls,*]) (by pm_csym_touch [$ls,*]) (fun $s $hq $hr $hm => ?_))
local macro "sp_end_ns" hb:term:max "[" ds:Lean.Parser.Tactic.simpLemma,* "]" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" " => " s:ident hq:ident hr:ident hm:ident : tactic =>
  `(tactic| refine detTAt_csym_ns_end $hb (by (try dsimp only [$ds,*]); csym_run) (by sp_safe [$ls,*]) (by pm_csym_touch [$ls,*]) (fun $s $hq $hr $hm => ?_))

section ReadAll

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

local macro "RDet " R:term:max o:term:max L:term:max Pre:term:max Post:term:max T:term:max : term =>
  `(DetTB (spec := spec) w M p $o $L $Pre $Post $T (fun _ => ($R).B0))

local macro "det_intro " c:ident " => " pat:rcasesPat : tactic =>
  `(tactic| (refine detTAt_intro fun $c _hPre => ?_; rcases _hPre with $pat:rcasesPat))

/-! ## 5. `readNatCode`: 4-bit unspread reader (`39` steps / 4 bits) + 1-bit tail reader -/

@[expose] def natInitPreCode : RIs :=
  [.const xD 0, .const xP 0, .const u4 4, .const xE 5, .bin .shiftLeft xE xE u4,
   .const u5 5, .bin .add xE xE u5, .const xF 3, .bin .shiftLeft xF xF u4,
   .const u5 3, .bin .add xF xF u5]

@[expose] def natInitCode : RIs :=
  natInitPreCode ++ rdCode ++ ([.bin .and u5 u3 xE] : RIs)

@[expose] def nat4StepPreCode : RIs :=
  [.const u4 1, .bin .shiftRight u2 u3 u4, .bin .and u2 u2 xE, .bin .shiftRight u1 u2 u4,
   .bin .or u2 u2 u1, .bin .and u2 u2 xF, .const u4 2, .bin .shiftRight u1 u2 u4,
   .bin .or u2 u2 u1, .const u4 15, .bin .and u2 u2 u4, .bin .shiftLeft u2 u2 xP,
   .bin .add xD xD u2, .const u4 4, .bin .add xP xP u4, .const u4 8, .bin .add xS xS u4]

@[expose] def nat4BodyCode : RIs :=
  nat4StepPreCode ++ rdCode ++ ([.bin .and u5 u3 xE] : RIs)
@[expose] def nat4Loop (oL : Nat) : RIs :=
  .branch (.lt u5 xE) (oL + 39) :: nat4BodyCode ++ ([.jump oL] : RIs)
@[expose] def nat1PrepCode : RIs :=
  [.const u4 1, .bin .and u5 u3 u4, .const u4 0]

@[expose] def nat1StepPreCode : RIs :=
  [.const u4 1, .bin .shiftRight u2 u3 u4, .bin .and u2 u2 u4, .bin .shiftLeft u2 u2 xP,
   .bin .add xD xD u2, .bin .add xP xP u4, .const u4 2, .bin .add xS xS u4]

@[expose] def nat1BodyCode : RIs :=
  nat1StepPreCode ++ rdCode ++ nat1PrepCode
@[expose] def nat1Loop (oL : Nat) : RIs :=
  .branch (.eq u5 u4) (oL + 32) :: nat1BodyCode ++ ([.jump oL] : RIs)

/-- Read `BitCodec.encode (n : Nat)` at `(a, S0)` into `xD = n` (`107` instrs, `0` wide bits). -/
@[expose] def readNatCode (o : Nat) : RIs :=
  natInitCode ++ nat4Loop (o + 31) ++ nat1PrepCode ++ nat1Loop (o + 73) ++
  ([.const u4 2, .bin .add xS xS u4] : RIs)

@[simp] theorem natInitPreCode_length : natInitPreCode.length = 11 := rfl
@[simp] theorem natInitCode_length : natInitCode.length = 31 := rfl
@[simp] theorem nat4StepPreCode_length : nat4StepPreCode.length = 17 := rfl
@[simp] theorem nat4BodyCode_length : nat4BodyCode.length = 37 := rfl
@[simp] theorem nat4Loop_length (oL : Nat) : (nat4Loop oL).length = 39 := rfl
@[simp] theorem nat1PrepCode_length : nat1PrepCode.length = 3 := rfl
@[simp] theorem nat1StepPreCode_length : nat1StepPreCode.length = 8 := rfl
@[simp] theorem nat1BodyCode_length : nat1BodyCode.length = 30 := rfl
@[simp] theorem nat1Loop_length (oL : Nat) : (nat1Loop oL).length = 32 := rfl
@[simp] theorem readNatCode_length (o : Nat) : (readNatCode o).length = 107 := rfl

private theorem mod_pow_step (n j k : Nat) :
    n % 2 ^ j + ((n / 2 ^ j) % 2 ^ k) * 2 ^ j = n % 2 ^ (j + k) := by
  rw [Nat.pow_add]
  have hdiv := Nat.div_add_mod (n % (2 ^ j * 2 ^ k)) (2 ^ j)
  rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod] at hdiv; linarith

private theorem and_85_lt_of_rem_lt4 {gv rem : Nat} (hrem : rem < 4)
    (htb : gv.testBit (2 * rem) = false) : gv &&& 85 < 85 := by
  have hle : gv &&& 85 ≤ 85 := Nat.and_le_right
  have hne : gv &&& 85 ≠ 85 := fun heq => by
    have h1 := congrArg (fun x => x.testBit (2 * rem)) heq
    simp only [Nat.testBit_and, htb, Bool.false_and] at h1
    rcases (show rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 by pm_omega) with rfl | rfl | rfl | rfl <;>
      revert h1 <;> decide
  pm_omega

/-- Invariant of `nat4Loop`: `k` of `K4 = (natToBits n).length / 4` 4-bit steps remaining. -/
private def Nat4Inv (R : ReadCtx w) (S0 n : Nat) (m_init : Nat → Nat) (hp_init : Nat)
    (k : Nat) (c : RAMCfg numRegs) : Prop :=
  let K4 := (natToBits n).length / 4; let j := 4 * (K4 - k); let S := S0 + 2 * j
  k ≤ K4 ∧ R.st S c ∧ c.data.mem = m_init ∧
  c.data.regs regHp = hp_init ∧ c.data.regs xD = n % 2 ^ j ∧ c.data.regs xP = j ∧
  c.data.regs xE = 85 ∧ c.data.regs xF = 51 ∧
  c.data.regs u3 = rdVal w (m_init (R.a + S / w)) (m_init (R.a + S / w + 1)) (S % w) 9 ∧
  c.data.regs u5 = (c.data.regs u3 &&& 85)

/-- Invariant of `nat1Loop`: `k` of `K1 = (natToBits n).length % 4` 1-bit steps remaining. -/
private def Nat1Inv (R : ReadCtx w) (S0 n : Nat) (m_init : Nat → Nat) (hp_init : Nat)
    (k : Nat) (c : RAMCfg numRegs) : Prop :=
  let L_b := (natToBits n).length; let j := L_b - k; let S := S0 + 2 * j
  k ≤ L_b % 4 ∧ R.st S c ∧ c.data.mem = m_init ∧
  c.data.regs regHp = hp_init ∧ c.data.regs xD = n % 2 ^ j ∧ c.data.regs xP = j ∧
  c.data.regs u3 = rdVal w (m_init (R.a + S / w)) (m_init (R.a + S / w + 1)) (S % w) 9 ∧
  c.data.regs u5 = (c.data.regs u3 &&& 1) ∧ c.data.regs u4 = 0

private theorem natStream_bit (R : ReadCtx w) {S0 n j t : Nat} {m_init : Nat → Nat} {c : RAMCfg numRegs}
    (hR : R.st (S0 + 2 * j) c) (hm : c.data.mem = m_init) (hseg : SegAt R.bs_all S0 (BitCodec.encode n))
    (ht9 : t < 9) (ht_enc : 2 * j + t < (BitCodec.encode n).length) :
    let S := S0 + 2 * j
    (rdVal w (m_init (R.a + S / w)) (m_init (R.a + S / w + 1)) (S % w) 9).testBit t =
      (natBody n ++ [false, false])[2 * j + t]'(by rwa [← encode_nat_eq_natBody]) := by
  intro S; have hw := R.hw; have hw0 : 0 < w := (by pm_omega); have hS_end := hseg.hle
  rw [rdVal_sb hw0 m_init R.a S 9 t (by pm_omega) ht9, ← hm, readSt_sb hw0 hR (by pm_omega),
    getElem_idx_eq R.bs_all (by pm_omega : S + t = S0 + (2 * j + t)), hseg.get (2 * j + t) ht_enc]; rfl

private theorem natBody_len (n : Nat) : (natBody n).length = 2 * (natToBits n).length := by
  have h := encode_nat_length n; rw [encode_nat_eq_natBody, List.length_append] at h; simpa using h

private theorem natStream_bits_ge4 (R : ReadCtx w) {S0 n j : Nat} {m_init : Nat → Nat} {c : RAMCfg numRegs}
    (hR : R.st (S0 + 2 * j) c) (hm : c.data.mem = m_init) (hseg : SegAt R.bs_all S0 (BitCodec.encode n))
    (hj4 : j + 4 ≤ (natToBits n).length) :
    let S := S0 + 2 * j; let gv := rdVal w (m_init (R.a + S / w)) (m_init (R.a + S / w + 1)) (S % w) 9
    gv &&& 85 = 85 ∧ unspread4 gv = (n / 2 ^ j) % 16 := by
  intro S gv; have henc := encode_nat_length n; have hnb := natBody_len n
  have hstep4 := natBody_step4_ge8 (ge8_of_natToBits_len_ge4 (n := n / 2 ^ j) (by rw [natToBits_length_div_pow2]; pm_omega))
  set chunk := (n / 2 ^ j) % 16; have hclt : chunk < 16 := Nat.mod_lt _ (by norm_num)
  have hmod : gv % 256 = spread4 chunk := mod256_eq_of_testBit (spread4_lt hclt) fun t ht => by
    rw [natStream_bit R hR hm hseg (by pm_omega) (by pm_omega), List.getElem_append_left (by pm_omega)]
    have hget : (natBody n)[2 * j + t]'(by pm_omega) = ((natBody n).drop (2 * j))[t]'(by rw [List.length_drop]; pm_omega) := by simp [List.getElem_drop]
    have hget2 : ((natBody n).drop (2 * j))[t]'(by rw [List.length_drop]; pm_omega) =
        (List.ofFn (fun u : Fin 8 => (spread4 chunk).testBit u.val) ++ natBody (n / 2 ^ j / 16))[t]'(by rw [List.length_append, List.length_ofFn]; pm_omega) := by
      congr 1; exact (natBody_drop j n).trans hstep4
    rw [hget, hget2, List.getElem_append_left (by rw [List.length_ofFn]; exact ht), List.getElem_ofFn]
  exact ⟨by rw [and_85_mod256, hmod, spread4_and_85 hclt], by rw [unspread4_mod256, hmod, unspread4_spread4 hclt]⟩

private theorem natStream_exit4 (R : ReadCtx w) {S0 n : Nat} {m_init : Nat → Nat} {c : RAMCfg numRegs}
    (hR : R.st (S0 + 2 * (4 * ((natToBits n).length / 4))) c) (hm : c.data.mem = m_init) (hseg : SegAt R.bs_all S0 (BitCodec.encode n)) :
    let S := S0 + 2 * (4 * ((natToBits n).length / 4))
    (rdVal w (m_init (R.a + S / w)) (m_init (R.a + S / w + 1)) (S % w) 9) &&& 85 < 85 := by
  intro S; have henc := encode_nat_length n; have hnb := natBody_len n
  set rem := (natToBits n).length % 4; refine and_85_lt_of_rem_lt4 (rem := rem) (Nat.mod_lt _ (by norm_num)) ?_
  rw [natStream_bit R hR hm hseg (by pm_omega) (by pm_omega), List.getElem_append_right (by pm_omega)]
  simp [show 2 * (4 * ((natToBits n).length / 4)) + 2 * rem - (natBody n).length = 0 by pm_omega]

private theorem natStream_bits_ge1 (R : ReadCtx w) {S0 n j : Nat} {m_init : Nat → Nat} {c : RAMCfg numRegs}
    (hR : R.st (S0 + 2 * j) c) (hm : c.data.mem = m_init) (hseg : SegAt R.bs_all S0 (BitCodec.encode n))
    (hj1 : j < (natToBits n).length) :
    let S := S0 + 2 * j; let gv := rdVal w (m_init (R.a + S / w)) (m_init (R.a + S / w + 1)) (S % w) 9
    gv &&& 1 = 1 ∧ ((gv >>> 1) &&& 1) = (n / 2 ^ j) % 2 := by
  intro S gv; have henc := encode_nat_length n; have hnb := natBody_len n
  have hstep1 := natBody_step1 (InlineGhostState.div_pow2_pos j n hj1)
  have hbit (r : Nat) (hr : r < 2) :
      gv.testBit r = ([true, (n / 2 ^ j).testBit 0] ++ natBody (n / 2 ^ j / 2))[r]'(by simp; pm_omega) := by
    rw [natStream_bit R hR hm hseg (by pm_omega) (by pm_omega), List.getElem_append_left (by pm_omega)]
    rw [show (natBody n)[2 * j + r]'(by pm_omega) = ((natBody n).drop (2 * j))[r]'(by rw [List.length_drop]; pm_omega) by simp [List.getElem_drop]]
    simp only [natBody_drop, hstep1]
  refine ⟨by rw [and_one_of_testBit, hbit 0 (by pm_omega)]; rfl, ?_⟩
  rw [and_one_of_testBit, Nat.testBit_shiftRight, show 1 + 0 = 1 from rfl, hbit 1 (by pm_omega)]
  simp only [List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ j) with hm2 | hm2 <;> simp [hm2]

private theorem natStream_exit1 (R : ReadCtx w) {S0 n : Nat} {m_init : Nat → Nat} {c : RAMCfg numRegs}
    (hR : R.st (S0 + 2 * (natToBits n).length) c) (hm : c.data.mem = m_init) (hseg : SegAt R.bs_all S0 (BitCodec.encode n)) :
    let S := S0 + 2 * (natToBits n).length
    (rdVal w (m_init (R.a + S / w)) (m_init (R.a + S / w + 1)) (S % w) 9) &&& 1 = 0 := by
  intro S; have henc := encode_nat_length n; have hnb := natBody_len n
  rw [and_one_of_testBit, natStream_bit R hR hm hseg (by pm_omega) (by pm_omega), List.getElem_append_right (by pm_omega)]; simp [hnb]

private theorem nat4Body_detTB {oB : Nat} (R : ReadCtx w) (hb : BlockAt p oB nat4BodyCode)
    (S0 n k : Nat) (m_init : Nat → Nat) (hp_init : Nat)
    (hk : k + 1 ≤ (natToBits n).length / 4) (hfn : Fits w n) (hseg : SegAt R.bs_all S0 (BitCodec.encode n)) :
    RDet R oB 37
      (Nat4Inv R S0 n m_init hp_init (k + 1))
      (fun _ c' => Nat4Inv R S0 n m_init hp_init k c') 37 := by
  have hw := R.hw; have henc_len := encode_nat_length n; have hnb_le_w := natToBits_len_le_of_fits hfn
  have hS_end := hseg.hle; have hwfit : Fits w w := Nat.lt_two_pow_self; have hfL := R.hfL
  set K4 := (natToBits n).length / 4; set j := 4 * (K4 - (k + 1)); set S := S0 + 2 * j
  set gv := rdVal w (m_init (R.a + S / w)) (m_init (R.a + S / w + 1)) (S % w) 9
  have hadd_mod : n % 2 ^ j + ((n / 2 ^ j) % 16) * 2 ^ j = n % 2 ^ (j + 4) := mod_pow_step n j 4
  have hle_n : n % 2 ^ j + ((n / 2 ^ j) % 16) * 2 ^ j ≤ n := hadd_mod ▸ Nat.mod_le _ _
  have hshl_eq : unspread4 gv <<< j = unspread4 gv * 2 ^ j := Nat.shiftLeft_eq _ _
  have hgv : gv < 2 ^ 9 := rdVal_lt _ _ _ 9 (by pm_omega)
  have hfAnd : ∀ (x m : Nat), m < 2 ^ 16 → Fits w (x &&& m) := fun _ _ hm => lt_of_le_of_lt Nat.and_le_right (fits_two_pow_le hw hm)
  have hfShr : ∀ {x s : Nat}, Fits w x → Fits w (x >>> s) := fun hx => lt_of_le_of_lt (Nat.shiftRight_le _ _) hx
  have h1 : Fits w (gv >>> 1) := hfShr (fits_two_pow_le hw (lt_trans hgv (by norm_num)))
  have h2 := hfAnd (gv >>> 1) 85 (by norm_num); have h3 := hfShr (s := 1) h2
  have h4 := Nat.or_lt_two_pow h2 h3; have h5 := hfAnd ((gv >>> 1 &&& 85) ||| (gv >>> 1 &&& 85) >>> 1) 51 (by norm_num)
  have h6 := hfShr (s := 2) h5; have h7 := Nat.or_lt_two_pow h5 h6
  have h8 := hfAnd (((((gv >>> 1 &&& 85) ||| (gv >>> 1 &&& 85) >>> 1) &&& 51) |||
    ((((gv >>> 1 &&& 85) ||| (gv >>> 1 &&& 85) >>> 1) &&& 51) >>> 2))) 15 (by norm_num)
  det_split hb [nat4BodyCode] => [hbPre, hbRd, hbAnd]
  det_intro c => ⟨_, hR0, hm0, hH0, hD0, hP0, hE0, hF0, hu3_0, _⟩
  have hck : unspread4 gv = (n / 2 ^ j) % 16 := (natStream_bits_ge4 R hR0 hm0 hseg (by pm_omega)).2
  have h9 : Fits w (unspread4 gv <<< j) := by rw [hshl_eq, hck]; exact fits_mono hfn (by pm_omega)
  have h10 : Fits w (n % 2 ^ j + (unspread4 gv <<< j)) := by rw [hshl_eq, hck]; exact fits_mono hfn hle_n
  dsimp only [unspread4] at h9 h10; have hS0 := hR0.s
  sp_step_ns 17 hbPre [nat4StepPreCode] [hD0, hP0, hE0, hF0, hu3_0, hS0] => c1 hq1 hr1 hm1
  have hm1' := hm1.trans hm0
  have hR1 : R.st (S + 8) c1 := readSt_sym_nsS hR0 hq1 hr1 (by csym_reg hr1 [hS0]; rfl) hm1
  have hD1 : c1.data.regs xD = n % 2 ^ (j + 4) := by
    csym_reg hr1 [hD0, hP0, hE0, hF0, hu3_0]; change n % 2 ^ j + (unspread4 gv <<< j) = _; rw [hshl_eq, hck, hadd_mod]
  have hP1 : c1.data.regs xP = j + 4 := by csym_reg hr1 [hP0]; rfl
  have hE1 : c1.data.regs xE = 85 := (csym_reg_keep hr1 xE).trans hE0
  tb_step (rd_readSt_detTB R hbRd (S + 8) (by pm_omega)) hR1 => c2 ⟨hR2, hm2, hk2, hu3_2⟩
  have hE2 : c2.data.regs xE = 85 := (hk2 xE (by decide)).trans hE1
  have hf_a85 : Fits w (c2.data.regs u3 &&& 85) := hfAnd _ 85 (by norm_num)
  sp_end_ns hbAnd [] [hE2] => c3 hq3 hr3 hm3
  have hm3' := hm3.trans (hm2.trans hm1')
  have hj_n : 4 * (K4 - k) = j + 4 := (by pm_omega); have hS_n : S0 + 2 * (4 * (K4 - k)) = S + 8 := by pm_omega
  exact ⟨by pm_omega, hS_n ▸ readSt_sym_ns hR2 hq3 hr3 hm3,
    hm3', (csym_reg_keep hr3 regHp).trans ((hk2 regHp (by decide)).trans ((csym_reg_keep hr1 regHp).trans hH0)),
    hj_n ▸ (csym_reg_keep hr3 xD).trans ((hk2 xD (by decide)).trans hD1),
    hj_n ▸ (csym_reg_keep hr3 xP).trans ((hk2 xP (by decide)).trans hP1),
    (csym_reg_keep hr3 xE).trans hE2,
    (csym_reg_keep hr3 xF).trans ((hk2 xF (by decide)).trans ((csym_reg_keep hr1 xF).trans hF0)),
    hS_n ▸ hm1' ▸ (csym_reg_keep hr3 u3).trans hu3_2, by rw [csym_reg_keep hr3 u3]; csym_reg hr3 [hE2]⟩

private theorem nat1Body_detTB {oB : Nat} (R : ReadCtx w) (hb : BlockAt p oB nat1BodyCode)
    (S0 n k : Nat) (m_init : Nat → Nat) (hp_init : Nat)
    (hk : k + 1 ≤ (natToBits n).length % 4) (hfn : Fits w n) (hseg : SegAt R.bs_all S0 (BitCodec.encode n)) :
    RDet R oB 30
      (Nat1Inv R S0 n m_init hp_init (k + 1))
      (fun _ c' => Nat1Inv R S0 n m_init hp_init k c') 30 := by
  have hw := R.hw; have henc_len := encode_nat_length n; have hnb_le_w := natToBits_len_le_of_fits hfn
  have hS_end := hseg.hle; have hwfit : Fits w w := Nat.lt_two_pow_self; have hfL := R.hfL
  set j := (natToBits n).length - (k + 1); set S := S0 + 2 * j
  set gv := rdVal w (m_init (R.a + S / w)) (m_init (R.a + S / w + 1)) (S % w) 9
  have hadd_mod1 : n % 2 ^ j + ((n / 2 ^ j) % 2) * 2 ^ j = n % 2 ^ (j + 1) := by simpa only [pow_one] using mod_pow_step n j 1
  have hle_n : n % 2 ^ j + ((n / 2 ^ j) % 2) * 2 ^ j ≤ n := hadd_mod1 ▸ Nat.mod_le _ _
  have h1 : Fits w (gv >>> 1) := lt_of_le_of_lt (Nat.shiftRight_le _ _) (fits_two_pow_le hw (lt_trans (rdVal_lt _ _ _ 9 (by pm_omega)) (by norm_num)))
  have h2 : Fits w ((gv >>> 1) &&& 1) := lt_of_le_of_lt Nat.and_le_right (fits_two_pow_le hw (by norm_num))
  det_split hb [nat1BodyCode] => [hbPre, hbRd, hbPrep]
  det_intro c => ⟨_, hR0, hm0, hH0, hD0, hP0, hu3_0, _, _⟩
  have hb1 : (gv >>> 1) &&& 1 = (n / 2 ^ j) % 2 := (natStream_bits_ge1 R hR0 hm0 hseg (by pm_omega)).2
  have h3 : Fits w (((gv >>> 1) &&& 1) <<< j) := by rw [Nat.shiftLeft_eq, hb1]; exact fits_mono hfn (by pm_omega)
  have h4 : Fits w (n % 2 ^ j + (((gv >>> 1) &&& 1) <<< j)) := by rw [Nat.shiftLeft_eq, hb1]; exact fits_mono hfn hle_n
  have hS0 := hR0.s
  sp_step_ns 8 hbPre [nat1StepPreCode] [hD0, hP0, hu3_0, hS0] => c1 hq1 hr1 hm1
  have hm1' := hm1.trans hm0
  have hR1 : R.st (S + 2) c1 := readSt_sym_nsS hR0 hq1 hr1 (by csym_reg hr1 [hS0]; rfl) hm1
  have hD1 : c1.data.regs xD = n % 2 ^ (j + 1) := by csym_reg hr1 [hD0, hP0, hu3_0]; rw [Nat.shiftLeft_eq, hb1, hadd_mod1]
  have hP1 : c1.data.regs xP = j + 1 := by csym_reg hr1 [hP0]; rfl
  tb_step (rd_readSt_detTB R hbRd (S + 2) (by pm_omega)) hR1 => c2 ⟨hR2, hm2, hk2, hu3_2⟩
  have hf_a1 : Fits w (c2.data.regs u3 &&& 1) := lt_of_le_of_lt Nat.and_le_right (fits_two_pow_le hw (by norm_num))
  sp_end_ns hbPrep [nat1PrepCode] [] => c3 hq3 hr3 hm3
  have hm3' := hm3.trans (hm2.trans hm1')
  have hj_n : (natToBits n).length - k = j + 1 := (by pm_omega); have hS_n : S0 + 2 * ((natToBits n).length - k) = S + 2 := by pm_omega
  exact ⟨by pm_omega, hS_n ▸ readSt_sym_ns hR2 hq3 hr3 hm3,
    hm3', (csym_reg_keep hr3 regHp).trans ((hk2 regHp (by decide)).trans ((csym_reg_keep hr1 regHp).trans hH0)),
    hj_n ▸ (csym_reg_keep hr3 xD).trans ((hk2 xD (by decide)).trans hD1),
    hj_n ▸ (csym_reg_keep hr3 xP).trans ((hk2 xP (by decide)).trans hP1),
    hS_n ▸ hm1' ▸ (csym_reg_keep hr3 u3).trans hu3_2, by rw [csym_reg_keep hr3 u3]; csym_reg hr3 [], by csym_reg hr3 []⟩

private theorem readNat_detTB {o : Nat} (R : ReadCtx w) (hb : BlockAt p o (readNatCode o))
    (S0 n : Nat) (hfn : Fits w n) (hseg : SegAt R.bs_all S0 (BitCodec.encode n)) :
    RDet R o 107 (R.st S0)
      (fun c c' => R.st (S0 + (BitCodec.encode n).length) c' ∧
        c'.data.mem = c.data.mem ∧ c'.data.regs regHp = c.data.regs regHp ∧ c'.data.regs xD = n)
      (39 * (bits n / 4) + 135) := by
  have hw := R.hw; have henc_len := encode_nat_length n; have hnb_le_bits := natToBits_length_le n; have hS_end := hseg.hle
  set K4 := (natToBits n).length / 4; set K1 := (natToBits n).length % 4
  have hK1 : K1 < 4 := Nat.mod_lt _ (by norm_num); have hK4 : K4 ≤ bits n / 4 := by pm_omega
  det_split hb [readNatCode, natInitCode] => [hbPre, hbRd, hbAnd, hbL40, hbPrep1, hbL10, hbTail]
  have hbL4 : BlockAt p (o + 31) (forBlk (.lt u5 xE) nat4BodyCode (o + 31)) := by
    simpa only [nat4Loop, forBlk, whileBlk, nat4BodyCode_length, List.cons_append, Nat.add_assoc, Nat.reduceAdd] using hbL40
  have hbL1 : BlockAt p (o + 73) (forBlk (.eq u5 u4) nat1BodyCode (o + 73)) := by
    simpa only [nat1Loop, forBlk, whileBlk, nat1BodyCode_length, List.cons_append, Nat.add_assoc, Nat.reduceAdd] using hbL10
  refine detTAt_intro fun c hR0 => ?_
  sp_step_ns 11 hbPre [natInitPreCode] [] => c1 hq1 hr1 hm1
  have hR1 : R.st S0 c1 := readSt_sym_ns hR0 hq1 hr1 hm1
  tb_step (rd_readSt_detTB R hbRd S0 (by pm_omega)) hR1 => c2 ⟨hR2, hm2, hk2, hu3_2⟩
  have hE2 : c2.data.regs xE = 85 := (hk2 xE (by decide)).trans (by csym_reg hr1 []; decide)
  have hf_a85 : Fits w (c2.data.regs u3 &&& 85) := lt_of_le_of_lt Nat.and_le_right (fits_two_pow_le hw (by norm_num : 85 < 2 ^ 16))
  sp_step_ns 1 hbAnd [] [hE2] => c3 hq3 hr3 hm3
  have hm3' := hm3.trans (hm2.trans hm1)
  have hInv4 : Nat4Inv R S0 n c.data.mem (c.data.regs regHp) K4 c3 := by
    dsimp only [Nat4Inv, K4]; simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.mod_one]
    exact ⟨le_rfl, readSt_sym_ns hR2 hq3 hr3 hm3,
      hm3', (csym_reg_keep hr3 regHp).trans ((hk2 regHp (by decide)).trans (csym_reg_keep hr1 regHp)),
      (csym_reg_keep hr3 xD).trans ((hk2 xD (by decide)).trans (by csym_reg hr1 [])),
      (csym_reg_keep hr3 xP).trans ((hk2 xP (by decide)).trans (by csym_reg hr1 [])),
      (csym_reg_keep hr3 xE).trans hE2,
      (csym_reg_keep hr3 xF).trans ((hk2 xF (by decide)).trans (by csym_reg hr1 []; decide)),
      hm1 ▸ (csym_reg_keep hr3 u3).trans hu3_2, by rw [csym_reg_keep hr3 u3]; csym_reg hr3 [hE2]⟩
  tb_step (detT_forConst R (.lt u5 xE) nat4BodyCode nat4BodyCode_length 37
      (Nat4Inv R S0 n c.data.mem (c.data.regs regHp)) hbL4
      (fun _ _ _ hI => ⟨hI.1, readSt_goto _ hI.2.1, hI.2.2⟩)
      (fun _ h => by
        rcases h with ⟨_, hR, hm, _, _, _, hE, _, hu3, hu5⟩
        simp only [Nat.sub_zero] at hR hu3; simp [condHolds, hu5, hu3, hE, natStream_exit4 R hR hm hseg])
      (fun _ _ h => by
        rcases h with ⟨hk, hR, hm, _, _, _, hE, _, hu3, hu5⟩
        simp [condHolds, hu5, hu3, hE, (natStream_bits_ge4 R hR hm hseg (by pm_omega)).1])
      (fun k hbB4 s hs => tb_apply (nat4Body_detTB R hbB4 S0 n k c.data.mem (c.data.regs regHp) hs.1 hfn hseg) hs) K4)
    hInv4 => c4 ⟨_, hR4, hm4, hH4, hD4, hP4, _, _, hu3_4, _⟩
  have hf_a1 : Fits w (c4.data.regs u3 &&& 1) := lt_of_le_of_lt Nat.and_le_right (fits_two_pow_le hw (by norm_num))
  sp_step_ns 3 hbPrep1 [nat1PrepCode] [] => c5 hq5 hr5 hm5
  have hm5' := hm5.trans hm4
  have hj_eq : 4 * (K4 - 0) = (natToBits n).length - K1 := by pm_omega
  have hInv1 : Nat1Inv R S0 n c.data.mem (c.data.regs regHp) K1 c5 :=
    ⟨le_rfl, hj_eq ▸ readSt_sym_ns hR4 hq5 hr5 hm5,
     hm5', (csym_reg_keep hr5 regHp).trans hH4, hj_eq ▸ (csym_reg_keep hr5 xD).trans hD4,
     hj_eq ▸ (csym_reg_keep hr5 xP).trans hP4, hj_eq ▸ (csym_reg_keep hr5 u3).trans hu3_4,
     by rw [csym_reg_keep hr5 u3]; csym_reg hr5 [], by csym_reg hr5 []⟩
  tb_step (detT_forConst R (.eq u5 u4) nat1BodyCode nat1BodyCode_length 30
      (Nat1Inv R S0 n c.data.mem (c.data.regs regHp)) hbL1
      (fun _ _ _ hI => ⟨hI.1, readSt_goto _ hI.2.1, hI.2.2⟩)
      (fun _ h => by
        rcases h with ⟨_, hR, hm, _, _, _, hu3, hu5, hu4⟩
        simp only [Nat.sub_zero] at hR hu3; simp [condHolds, hu5, hu3, hu4, natStream_exit1 R hR hm hseg])
      (fun _ _ h => by
        rcases h with ⟨hk, hR, hm, _, _, _, hu3, hu5, hu4⟩
        simp [condHolds, hu5, hu3, hu4, (natStream_bits_ge1 R hR hm hseg (by pm_omega)).1])
      (fun k hbB1 s hs => tb_apply (nat1Body_detTB R hbB1 S0 n k c.data.mem (c.data.regs regHp) hs.1 hfn hseg) hs) K1)
    hInv1 => c6 ⟨_, hR6, hm6, hH6, hD6, _⟩
  simp only [Nat.sub_zero] at hR6 hD6
  have hS6 := hR6.s; have hfS2 : Fits w (S0 + 2 * (natToBits n).length + 2) := R.fL (by pm_omega)
  sp_end_ns hbTail [] [hS6] => c7 hq7 hr7 hm7
  have hm7' := hm7.trans hm6
  exact ⟨readSt_sym_nsS hR6 hq7 hr7 (by csym_reg hr7 [hS6]; pm_omega) hm7,
    hm7', (csym_reg_keep hr7 regHp).trans hH6, (csym_reg_keep hr7 xD).trans (hD6.trans (Nat.mod_eq_of_lt (natToBits_lt_pow n)))⟩

/-! ## 6. Fixed-size stages (`isB`, `ver`, `locId`, `remId?`, `rk`, `prevCtr`, `sc?`, `pend`, `pqSt`, `ep`) -/

theorem wordsFor_32_le {w : Nat} (hw : 16 ≤ w) : wordsFor w 32 ≤ 2 := by
  rw [wordsFor_eq (by pm_omega) (by norm_num)]; norm_num
  have : 31 / w < 2 := Nat.div_lt_of_lt_mul (by pm_omega); pm_omega

theorem wordsFor_256_le {w : Nat} (hw : 16 ≤ w) : wordsFor w 256 ≤ 16 := by
  rw [wordsFor_eq (by pm_omega) (by norm_num)]; norm_num
  have : 255 / w < 16 := Nat.div_lt_of_lt_mul (by pm_omega); pm_omega

/-- Memory frame preservation of a stage writing spine slot `hp0 + slot`, scratch `hp0 + 22 .. 29`,
and dynamic heap `[h_in, ∞)`. -/
@[expose] def StageMod (hp0 slot h_in : Nat) (m m' : Nat → Nat) : Prop :=
  ∀ x, x < h_in → x ≠ hp0 + slot → (x < hp0 + 22 ∨ hp0 + 30 ≤ x) → m' x = m x

local syntax "clen " term:max " [" term,* "]" : tactic
local macro_rules
  | `(tactic| clen $d [$ls,*]) => do
    let all ← RamSymExec.SymExec.mkSimpArgs (#[d] ++ ls.getElems) #[
      ``List.length_append, ``List.length_cons, ``List.length_nil]
    `(tactic| simp only [$all,*])

@[expose] def remIdBoxCode : RIs :=
  [.store regHp xF, .copy u3 regHp, .const u4 1, .bin .add regHp regHp u4]

@[expose] def remIdSomeBuildCode (oS : Nat) : RIs :=
  readRawBlobCode 8 oS ++ remIdBoxCode

@[expose] def readRemIdStageCode (dst o : Nat) : RIs :=
  readBitCode ++ ([.const u4 0] : RIs) ++
    (.branch (.eq u3 u4) (o + 85) :: remIdSomeBuildCode (o + 24) ++ .jump (o + 86) :: ([.const u3 0] : RIs)) ++
    storeHp0OffCode dst u3 6

@[expose] def scAllocCode : RIs :=
  [.const u4 1, .copy u1 regHp, .store u1 xD, .bin .add u2 u1 u4, .store u2 xE,
   .bin .add u2 u2 u4, .store u2 xP, .bin .add u5 u2 u4, .store u5 xF,
   .bin .add u5 u5 u4, .store u5 u1, .bin .add u3 u5 u4, .store u3 u2,
   .bin .add u3 u3 u4, .store u3 u5, .bin .add regHp u3 u4]

@[expose] def scLoadScratchCode (dst : Nat) : RIs :=
  loadHp0OffCode dst xD 24 ++ loadHp0OffCode dst xE 25 ++ loadHp0OffCode dst xP 26

@[expose] def scSomeBuildCode (dst oS : Nat) : RIs :=
  readRawToSpineCode 8 dst 24 oS ++ readRawToSpineCode 8 dst 25 (oS + 64) ++
  readRawToSpineCode 8 dst 26 (oS + 128) ++ readRawBlobCode 5 (oS + 192) ++
  scLoadScratchCode dst ++ scAllocCode

@[expose] def readScStageCode (dst o : Nat) : RIs :=
  readBitCode ++ ([.const u4 0] : RIs) ++
    (.branch (.eq u3 u4) (o + 313) :: scSomeBuildCode dst (o + 24) ++ .jump (o + 314) :: ([.const u3 0] : RIs)) ++
    storeHp0OffCode dst u3 18

@[expose] def evalSenderChain {ℓ : Nat} {Pt : Type} (sc : SenderChain) :
    (drSenderChainT (ℓ := ℓ) (Pt := Pt)).denote :=
  ((sc.ratchetKey.publicKey, bytesToKey32 sc.ratchetKey.privateKey.bytes.toList),
   (sc.chainKey.key, sc.chainKey.index))

@[expose] def readPqStStageCode (dst o : Nat) : RIs := readBytesBlobCode o ++ storeHp0OffCode dst xF 21
@[expose] def readEpStageCode (dst o : Nat) : RIs := readNatCode o ++ storeHp0OffCode dst xD 14

@[simp] theorem remIdBoxCode_length : remIdBoxCode.length = 4 := rfl
@[simp] theorem remIdSomeBuildCode_length (oS : Nat) : (remIdSomeBuildCode oS).length = 60 := rfl
@[simp] theorem readRemIdStageCode_length (dst o : Nat) : (readRemIdStageCode dst o).length = 94 := rfl
@[simp] theorem scAllocCode_length : scAllocCode.length = 16 := rfl
@[simp] theorem scLoadScratchCode_length (dst : Nat) : (scLoadScratchCode dst).length = 24 := by clen scLoadScratchCode [loadHp0OffCode_length]
@[simp] theorem scSomeBuildCode_length (dst oS : Nat) : (scSomeBuildCode dst oS).length = 288 := by
  clen scSomeBuildCode [readRawToSpineCode_length, readRawBlobCode_length, scLoadScratchCode_length, scAllocCode_length]
@[simp] theorem readScStageCode_length (dst o : Nat) : (readScStageCode dst o).length = 322 := by
  clen readScStageCode [readBitCode_length, scSomeBuildCode_length, storeHp0OffCode_length]
@[simp] theorem readPqStStageCode_length (dst o : Nat) : (readPqStStageCode dst o).length = 129 := by
  clen readPqStStageCode [readBytesBlobCode_length, storeHp0OffCode_length]
@[simp] theorem readEpStageCode_length (dst o : Nat) : (readEpStageCode dst o).length = 115 := by
  clen readEpStageCode [readNatCode_length, storeHp0OffCode_length]

private theorem readBoolStage_detTB {ℓ : Nat} {Pt : Type} [BitCodec Pt] {o slot : Nat} (R : ReadCtx w)
    (hb : BlockAt p o (readBitToSpineCode R.dst slot)) (S0 : Nat) (b : Bool)
    (hseg : SegAt R.bs_all S0 [b]) (hslot : slot < 22 := by decide) :
    RDet R o 30 (R.st S0)
      (fun c c' => R.st (S0 + 1) c' ∧ c'.data.regs regHp = c.data.regs regHp ∧
        RRepr (ℓ := ℓ) (Pt := Pt) w (R.hp0 + 30) (c'.data.regs regHp) c'.data.mem .bool b (c'.data.mem (R.hp0 + slot)) ∧
        StageMod R.hp0 slot (c.data.regs regHp) c.data.mem c'.data.mem) 30 := by
  obtain ⟨hS_lt, hb_eq⟩ := hseg.head
  refine detTAt_intro fun c hc => ?_
  tb_end (readBitToSpine_detTB R hb S0 (by pm_omega) hS_lt) hc => _ ⟨hR', hH', hm_slot, hm_other⟩
  exact ⟨hR', hH', by change _ = if b then 1 else 0; rw [hm_slot, hb_eq], fun x _ hne _ => hm_other x hne⟩

private theorem readRawToSlot_detTB {ℓ : Nat} {Pt : Type} [BitCodec Pt] {o shift slot : Nat} (R : ReadCtx w)
    (N hp_lim : Nat) (b : AtomicSort) (val : (atomicSig ℓ Pt).den b)
    (hb : BlockAt p o (readRawToSpineCode shift R.dst slot o)) (S0 : Nat) (blob_bs : List Bool)
    (hslot : slot < 30) (hshift : shift ≤ 8) (h8N : 1 <<< shift = 8 * N) (hN_pos : 0 < N)
    (hval_enc : @sEnc (atomicSig ℓ Pt) _ b val = blob_bs) (hblob_len : blob_bs.length = 8 * N)
    (hseg : SegAt R.bs_all S0 blob_bs)
    (hfh : Fits w (hp_lim + 1 + wordsFor w (8 * N) + 1)) (hB : hp_lim + 1 + wordsFor w (8 * N) + 1 < R.B0) :
    RDet R o 64 (fun c => R.st S0 c ∧ c.data.regs regHp ≤ hp_lim)
      (fun c c' => R.st (S0 + 8 * N) c' ∧ c'.data.regs regHp = c.data.regs regHp + 1 + wordsFor w (8 * N) ∧
        c'.data.mem (R.hp0 + slot) = c.data.regs regHp ∧
        RRepr w (c.data.regs regHp) (c'.data.regs regHp) c'.data.mem (.base b) val (c.data.regs regHp) ∧
        ∀ x, x < c.data.regs regHp → x ≠ R.hp0 + slot → c'.data.mem x = c.data.mem x) (N * 42 + 23) := by
  have hw := R.hw
  have hf8N : Fits w (8 * N) := by rw [← h8N, Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by norm_num) (by pm_omega)
  det_split hb [readRawToSpineCode] => [hbBlob, hbSt]
  det_intro c => ⟨hR0, hh_lim⟩
  set h_in := c.data.regs regHp; have hhp_le := hR0.hp
  tb_step (readRawBlob_detTB R hbBlob h_in S0 N blob_bs hshift h8N hN_pos hblob_len hseg
      (fits_mono hfh (by pm_omega)) (by pm_omega)) ⟨hR0, rfl⟩ => c1 ⟨hR1, hH1, hxF1, hbl1, hag1⟩
  tb_end (storeHp0Off_detTB R xF hbSt (S0 + 8 * N) hslot) hR1 => c2 ⟨hR2, hm2, hH2, _⟩
  exact ⟨hR2, hH2.trans hH1, by rw [hm2, Function.update_self, hxF1],
    rLift (rBlob hbl1 hval_enc (by pm_omega) (hblob_len ▸ hf8N) le_rfl le_rfl) le_rfl (by pm_omega)
      (fun x hx _ => by rw [hm2, Function.update_of_ne (by pm_omega)]),
    fun x hx hne => by rw [hm2, Function.update_of_ne hne, hag1 x (Nat.zero_le _) hx]⟩

private theorem readRaw256ToSlot {ℓ : Nat} {Pt : Type} [BitCodec Pt] {o slot : Nat} (R : ReadCtx w)
    (h : Nat) (b : AtomicSort) (val : (atomicSig ℓ Pt).den b)
    (hb : BlockAt p o (readRawToSpineCode 8 R.dst slot o)) (S0 : Nat)
    (hlen : (@sEnc (atomicSig ℓ Pt) _ b val).length = 256)
    (hseg : SegAt R.bs_all S0 (@sEnc (atomicSig ℓ Pt) _ b val))
    (hfh : Fits w (h + 1 + wordsFor w 256 + 1)) (hB : h + 1 + wordsFor w 256 + 1 < R.B0)
    (hslot : slot < 30 := by decide) :
    RDet R o 64 (fun c => R.st S0 c ∧ c.data.regs regHp = h)
      (fun c c' => R.st (S0 + 256) c' ∧ c'.data.regs regHp = h + (1 + wordsFor w 256) ∧
        c'.data.mem (R.hp0 + slot) = h ∧
        RRepr w h (h + (1 + wordsFor w 256)) c'.data.mem (.base b) val h ∧
        ∀ x < h, x ≠ R.hp0 + slot → c'.data.mem x = c.data.mem x) 1367 := by
  det_intro c => ⟨hR0, hH0⟩
  tb_end (readRawToSlot_detTB R 32 h b val hb S0 _ hslot le_rfl (by decide) (by pm_omega) rfl hlen hseg hfh hB)
    ⟨hR0, le_of_eq hH0⟩ => c' ⟨hR', hH', hm, hRp, hk⟩
  rw [hH0] at hH' hm hRp hk
  have hH'' : c'.data.regs regHp = h + (1 + wordsFor w 256) := by simpa only [Nat.reduceMul, Nat.add_assoc] using hH'
  exact ⟨hR', hH'', hm, hH'' ▸ hRp, hk⟩

private theorem readRawStageW {ℓ : Nat} {Pt : Type} [BitCodec Pt] {o shift slot : Nat} (R : ReadCtx w)
    (N hp_lim : Nat) (b : AtomicSort) (val : (atomicSig ℓ Pt).den b)
    (hb : BlockAt p o (readRawToSpineCode shift R.dst slot o)) (S0 : Nat)
    (hlen : (@sEnc (atomicSig ℓ Pt) _ b val).length = 8 * N) (hseg : SegAt R.bs_all S0 (@sEnc (atomicSig ℓ Pt) _ b val))
    (hfit_B : ∀ x ≤ R.B0, Fits w x) (hB : hp_lim + 1 + wordsFor w (8 * N) + 1 < R.B0)
    (hslot : slot < 22 := by decide) (hshift : shift ≤ 8 := by decide)
    (h8N : 1 <<< shift = 8 * N := by decide) (hN : 0 < N := by decide) :
    RDet R o 64 (fun c => R.st S0 c ∧ c.data.regs regHp ≤ hp_lim)
      (fun c c' => R.st (S0 + 8 * N) c' ∧ c.data.regs regHp ≤ c'.data.regs regHp ∧
        c'.data.regs regHp ≤ c.data.regs regHp + (1 + wordsFor w (8 * N)) ∧
        RRepr w (R.hp0 + 30) (c'.data.regs regHp) c'.data.mem (.base b) val (c'.data.mem (R.hp0 + slot)) ∧
        StageMod R.hp0 slot (c.data.regs regHp) c.data.mem c'.data.mem) (N * 42 + 23) := by
  det_intro c => ⟨hR0, hle⟩
  tb_end (readRawToSlot_detTB R N hp_lim b val hb S0 _ (by pm_omega) hshift h8N hN rfl hlen hseg (hfit_B _ (by pm_omega)) hB)
    ⟨hR0, hle⟩ => _ ⟨hR', hH', hm_slot, hRepr_h, hkeep⟩
  exact ⟨hR', by pm_omega, by pm_omega, hm_slot ▸ Repr_mono_hb (S := atomicSig ℓ Pt) hR0.hp (.base b) val _ hRepr_h,
    fun x hx hne _ => hkeep x hx hne⟩

private theorem readOptStage_detTB {ℓ : Nat} {Pt : Type} [BitCodec Pt] {α : Type} [BitCodec α]
    {o : Nat} (R : ReadCtx w) (hp_lim le slot d_hp tSome tTot : Nat) (someCode : RIs)
    (hlen_some : someCode.length = le)
    (hb : BlockAt p o (readBitCode ++ ([.const u4 0] : RIs) ++
      (.branch (.eq u3 u4) (o + (le + 25)) :: someCode ++ .jump (o + (le + 26)) :: ([.const u3 0] : RIs)) ++
      storeHp0OffCode R.dst u3 slot))
    (S0 : Nat) (opt : Option α) (hslot : slot < 30) (ht : 34 + tSome ≤ tTot)
    (hseg : SegAt R.bs_all S0 (BitCodec.encode opt))
    (ty : Ty (atomicSig ℓ Pt)) (fval : α → ty.denote)
    (hb_fn : Nat → Nat) (hhb_ge : ∀ h_in, R.hp0 + 30 ≤ h_in → R.hp0 + slot < hb_fn h_in)
    (Frame : Nat → (Nat → Nat) → (Nat → Nat) → Prop)
    (hFrame_upd : ∀ h_in m_in m v, R.hp0 + 30 ≤ h_in → Frame h_in m_in m → Frame h_in m_in (Function.update m (R.hp0 + slot) v))
    (hFrame_refl : ∀ h_in m_in, Frame h_in m_in m_in)
    (hSome : ∀ (x : α) (h_in : Nat), h_in ≤ hp_lim → opt = some x → BlockAt p (o + 24) someCode →
      SegAt R.bs_all (S0 + 1) (BitCodec.encode x) →
      RDet R (o + 24) le (fun c => R.st (S0 + 1) c ∧ c.data.regs regHp = h_in)
        (fun c c' => R.st (S0 + 1 + (BitCodec.encode x).length) c' ∧ h_in ≤ c'.data.regs regHp ∧
          c'.data.regs regHp ≤ h_in + d_hp ∧
          RRepr w (hb_fn h_in) (c'.data.regs regHp) c'.data.mem (.opt ty) (some (fval x)) (c'.data.regs u3) ∧
          Frame h_in c.data.mem c'.data.mem) tSome) :
    RDet R o (le + 34) (fun c => R.st S0 c ∧ c.data.regs regHp ≤ hp_lim)
      (fun c c' => R.st (S0 + (BitCodec.encode opt).length) c' ∧ c.data.regs regHp ≤ c'.data.regs regHp ∧
        c'.data.regs regHp ≤ c.data.regs regHp + d_hp ∧
        RRepr w (hb_fn (c.data.regs regHp)) (c'.data.regs regHp) c'.data.mem
          (.opt ty) (opt.map fval) (c'.data.mem (R.hp0 + slot)) ∧
        Frame (c.data.regs regHp) c.data.mem c'.data.mem) tTot := by
  have hw := R.hw
  have hite_eq : iteBlk (.eq u3 u4) someCode [.const u3 0] (o + 23) =
      (.branch (.eq u3 u4) (o + (le + 25)) :: someCode ++ .jump (o + (le + 26)) :: [.const u3 0]) := by
    simp only [iteBlk, hlen_some, List.length_singleton, List.cons_append,
      show o + 23 + le + 2 = o + (le + 25) by pm_omega, show o + 23 + (le + 2 + 1) = o + (le + 26) by pm_omega]
  have hbIte : BlockAt p (o + 23) (iteBlk (.eq u3 u4) someCode [.const u3 0] (o + 23)) := by
    rw [hite_eq]; simpa only [List.length_append, List.length_cons, List.length_nil, readBitCode_length, Nat.add_assoc, Nat.reduceAdd] using hb.left.right
  obtain ⟨hbr, hbSome, hj, hbNone⟩ := blockAt_iteBlk_parts hbIte
  have hbSt : BlockAt p (o + (le + 26)) (storeHp0OffCode R.dst u3 slot) := by
    simpa only [List.length_append, List.length_cons, List.length_nil, readBitCode_length, hlen_some,
      show o + (22 + 1 + (le + 1 + 2)) = o + (le + 26) by pm_omega] using hb.right
  det_intro c => ⟨hR0, hh_lim⟩
  set h_in := c.data.regs regHp; have hhp_le := hR0.hp
  have hS0_lt : S0 < R.bs_all.length := by
    have hle := hseg.hle; cases opt with
    | none => change S0 + 1 ≤ R.bs_all.length at hle; pm_omega
    | some x => change S0 + (true :: BitCodec.encode x).length ≤ R.bs_all.length at hle; rw [List.length_cons] at hle; pm_omega
  tb_step (readBit_detTB R hb.left.left.left S0 hS0_lt) hR0 => c1 ⟨hR1, hm1, hu3_1, hk1⟩
  sp_step_ns 1 (by simpa only [readBitCode_length] using hb.left.left.right) [] [] => c2 hq2 hr2 hm2
  have hm2' := hm2.trans hm1
  have hH2 : c2.data.regs regHp = h_in := (csym_reg_keep hr2 regHp).trans (hk1 regHp (by decide) (by decide))
  have hR2 : R.st (S0 + 1) c2 := readSt_sym_ns hR1 hq2 hr2 hm2
  have hu3_2 : c2.data.regs u3 = (if R.bs_all[S0]'hS0_lt then 1 else 0) := (csym_reg_keep hr2 u3).trans hu3_1
  have hu4_2 : c2.data.regs u4 = 0 := by csym_reg hr2 []
  have hFinish : ∀ (c3 : RAMCfg numRegs) (tRem : Nat), 8 ≤ tRem →
      R.st (S0 + (BitCodec.encode opt).length) c3 → h_in ≤ c3.data.regs regHp → c3.data.regs regHp ≤ h_in + d_hp →
      RRepr w (hb_fn h_in) (c3.data.regs regHp) c3.data.mem (.opt ty) (opt.map fval) (c3.data.regs u3) →
      Frame h_in c.data.mem c3.data.mem →
      DetTAt (spec := spec) w M p (o + 23 + (le + 3)) (le + 11 - (le + 3)) c3
        (fun c4 => R.st (S0 + (BitCodec.encode opt).length) c4 ∧ h_in ≤ c4.data.regs regHp ∧
          c4.data.regs regHp ≤ h_in + d_hp ∧
          RRepr w (hb_fn h_in) (c4.data.regs regHp) c4.data.mem (.opt ty) (opt.map fval) (c4.data.mem (R.hp0 + slot)) ∧
          Frame h_in c.data.mem c4.data.mem) tRem R.B0 := fun c3 tRem htR hR3 hge3 hle3 hRp3 hFr3 => by
    tb_end (storeHp0Off_detTB R u3 hbSt (S0 + (BitCodec.encode opt).length) hslot) hR3 => c4 ⟨hR4, hm4, hH4, _⟩
    exact ⟨hR4, hH4.symm ▸ hge3, hH4.symm ▸ hle3, by
      rw [hH4, hm4, Function.update_self, ← hm4]
      exact Repr_stable w (@sEnc (atomicSig ℓ Pt) _)
        (fun z hz _ => by have := hhb_ge h_in hhp_le; rw [hm4, Function.update_of_ne (by pm_omega)])
        (.opt ty) (opt.map fval) _ hRp3,
      hm4.symm ▸ hFrame_upd h_in c.data.mem c3.data.mem _ hhp_le hFr3⟩
  cases hopt : opt with
  | none =>
    have hlen_none : (BitCodec.encode opt).length = 1 := by rw [hopt]; rfl
    have hb0 : R.bs_all[S0]'hS0_lt = false := (hseg.of_eq (by rw [hopt]; rfl)).head.2
    refine detTAt_reidx (o' := o + 23) (L' := le + 11) (T' := tTot - 23)
      (detTAt_rawIte_true_seq (o := o + 23) (le := le) (lt := 1) (lIte := le + 3) (L := le + 11) (tT := 1) (T := tTot - 23)
        (by simpa only [hlen_some, List.length_singleton] using hbr) (by simpa only [hlen_some, List.length_singleton] using hj)
        (by simp [condHolds, hu3_2, hu4_2, hb0]) ?_ (by pm_omega) (by pm_omega) (by pm_omega)) (by pm_omega) (by pm_omega) (by pm_omega)
    sp_end_ns (by simpa only [hlen_some] using hbNone) [] [] => c3 hq3 hr3 hm3
    have hm3' := hm3.trans hm2'; have hH3 := (csym_reg_keep hr3 regHp).trans hH2
    simpa only [hopt] using hFinish c3 (tTot - 23 - (1 + 2)) (by pm_omega)
      (hlen_none ▸ readSt_sym_ns hR2 hq3 hr3 hm3)
      (by pm_omega) (by pm_omega) (by simp only [hopt, Option.map_none, Interface.Repr]; csym_reg hr3 [])
      (hm3'.symm ▸ hFrame_refl _ _)
  | some x =>
    have hsegx : SegAt R.bs_all S0 (true :: BitCodec.encode x) := hseg.of_eq (by rw [hopt]; rfl)
    have hlen_opt : (BitCodec.encode opt).length = (BitCodec.encode x).length + 1 := by rw [hopt]; change (true :: BitCodec.encode x).length = _; simp
    have hb0 : R.bs_all[S0]'hS0_lt = true := hsegx.head.2
    have hS := hSome x h_in hh_lim hopt (by simpa only [Nat.add_assoc, Nat.reduceAdd] using hbSome) hsegx.tail
    refine detTAt_reidx (o' := o + 23) (L' := le + 11) (T' := tTot - 23)
      (detTAt_rawIte_false_seq (o := o + 23) (le := le) (lt := 1) (lIte := le + 3) (L := le + 11) (tE := tSome) (T := tTot - 23)
        (by simpa only [hlen_some, List.length_singleton] using hbr) (by simpa only [hlen_some, List.length_singleton] using hj)
        (by simp [condHolds, hu3_2, hu4_2, hb0]) ?_ (by pm_omega) (by pm_omega) (by pm_omega)) (by pm_omega) (by pm_omega) (by pm_omega)
    tb_end hS ⟨readSt_goto _ hR2, hH2⟩ => c3 ⟨hR3, hge3, hle3, hRp3, hFr3⟩
    simpa only [hopt] using hFinish (goto c3 (o + 23 + (le + 2 + 1))) (tTot - 23 - (tSome + 2)) (by pm_omega)
      (by simpa only [hlen_opt, Nat.add_assoc, Nat.add_comm 1] using readSt_goto (o + 23 + (le + 2 + 1)) hR3)
      hge3 hle3 (by rw [hopt]; exact hRp3) (hm2' ▸ hFr3)

private theorem readRemIdStage_detTB {ℓ : Nat} {Pt : Type} [BitCodec Pt] {o : Nat} (R : ReadCtx w)
    (hp_lim : Nat) (hb : BlockAt p o (readRemIdStageCode R.dst o)) (S0 : Nat) (remId? : Option IdentityKey)
    (hseg : SegAt R.bs_all S0 (BitCodec.encode remId?))
    (hfh : Fits w (hp_lim + 19)) (hB : hp_lim + 19 < R.B0) :
    RDet R o 94 (fun c => R.st S0 c ∧ c.data.regs regHp ≤ hp_lim)
      (fun c c' => R.st (S0 + (BitCodec.encode remId?).length) c' ∧ c.data.regs regHp ≤ c'.data.regs regHp ∧
        c'.data.regs regHp ≤ c.data.regs regHp + 18 ∧
        RRepr (ℓ := ℓ) (Pt := Pt) w (R.hp0 + 30) (c'.data.regs regHp) c'.data.mem (.opt (.base .idKey)) remId? (c'.data.mem (R.hp0 + 6)) ∧
        StageMod R.hp0 6 (c.data.regs regHp) c.data.mem c'.data.mem) 1400 := by
  have hw := R.hw; have hwf256 := wordsFor_256_le hw; unfold readRemIdStageCode at hb
  simpa only [Option.map_id, id_eq] using readOptStage_detTB (ℓ := ℓ) (Pt := Pt) R
    hp_lim 60 6 18 1363 1400 (remIdSomeBuildCode (o + 24)) rfl hb S0 remId? (by pm_omega) (by pm_omega) hseg
    (.base .idKey) id (fun _ => R.hp0 + 30) (fun _ _ => by pm_omega) (StageMod R.hp0 6)
    (fun _ _ _ _ _ hF x hx hne hsp => by rw [Function.update_of_ne hne]; exact hF x hx hne hsp)
    (fun _ _ _ _ _ _ => rfl) fun ik h_in hh_lim _ hbSome hseg_ik => by
      have hlen_ik := encode_identityKey_len ik; let h1 := h_in + 1 + wordsFor w 256
      det_split hbSome [remIdSomeBuildCode] => [hbBlob, hbBox]
      det_intro s => ⟨hRs, hHs⟩
      have hhp_s := hHs ▸ hRs.hp
      tb_step (readRawBlob_detTB R hbBlob h_in (S0 + 1) 32 (BitCodec.encode ik) le_rfl (by decide)
          (by pm_omega) hlen_ik hseg_ik (fits_mono hfh (by simp only [Nat.reduceMul]; pm_omega)) (by simp only [Nat.reduceMul]; pm_omega))
        ⟨hRs, hHs⟩ => s1 ⟨hR1, hH1, hxF1, hbl1, hag1⟩
      have hf1 : Fits w (h1 + 1) := fits_mono hfh (by dsimp only [h1]; pm_omega)
      have hB1 : h1 < R.B0 := by dsimp only [h1]; pm_omega
      have hH1' : s1.data.regs regHp = h1 := hH1
      sp_end hbBox [remIdBoxCode] [hH1', hxF1] => s2 hq2 hr2 hm2
      csym_eval [hH1', hxF1] at hm2
      have hH2 : s2.data.regs regHp = h1 + 1 := by csym_reg hr2 [hH1']
      have hf256 : Fits w (BitCodec.encode ik).length := by rw [hlen_ik]; exact fits_two_pow_le hw (by decide)
      have hR_ik : RRepr (ℓ := ℓ) (Pt := Pt) w (R.hp0 + 30) (h1 + 1) s2.data.mem (.base .idKey) ik h_in :=
        rLift (rBlob (b := .idKey) (hH1' ▸ hbl1) rfl (by pm_omega) hf256 hhp_s le_rfl) le_rfl (by pm_omega)
          (fun x _ hx2 => by rw [hm2, Function.update_of_ne (by clear * - hx2; pm_omega)])
      exact ⟨by simpa only [hlen_ik, Nat.add_assoc, Nat.reduceAdd] using
          (readSt_sym hR1 hq2 hr2 (by rw [hH2, hH1']; pm_omega) ((csym_reg_keep hr2 xS).trans hR1.s)
            (fun x hx => by rw [hm2, Function.update_of_ne (by clear * - hx hhp_s; dsimp only [h1]; pm_omega)])),
        by pm_omega, by dsimp only [h1] at hH2; pm_omega,
        by rw [hH2, show s2.data.regs u3 = h1 by csym_reg hr2 [hH1']]
           exact ⟨by pm_omega, by dsimp only [h1]; pm_omega, by pm_omega, by rw [hm2, Function.update_self, ← hm2]; exact hR_ik⟩,
        fun x hx _ _ => by rw [hm2, Function.update_of_ne (by clear * - hx; dsimp only [h1]; pm_omega)]; exact hag1 x (Nat.zero_le _) hx⟩

private theorem scAlloc_detTB {o : Nat} (R : ReadCtx w) (hb : BlockAt p o scAllocCode)
    (S h4 h_in h1 h2 h3 : Nat) (hfh : Fits w (h4 + 7)) (hB4 : h4 + 6 < R.B0) :
    RDet R o 16
      (fun c => R.st S c ∧ c.data.regs regHp = h4 ∧ c.data.regs xD = h_in ∧ c.data.regs xE = h1 ∧ c.data.regs xP = h2 ∧ c.data.regs xF = h3)
      (fun c c' => R.st S c' ∧ c'.data.regs regHp = h4 + 7 ∧ c'.data.regs u3 = h4 + 6 ∧
        c'.data.mem h4 = h_in ∧ c'.data.mem (h4 + 1) = h1 ∧ c'.data.mem (h4 + 2) = h2 ∧ c'.data.mem (h4 + 3) = h3 ∧
        c'.data.mem (h4 + 4) = h4 ∧ c'.data.mem (h4 + 5) = h4 + 2 ∧ c'.data.mem (h4 + 6) = h4 + 4 ∧
        ∀ x < h4, c'.data.mem x = c.data.mem x) 16 := by
  have hw := R.hw
  det_intro c => ⟨hR, hH, hD, hE, hP, hF⟩
  have hhp_le := hH ▸ hR.hp
  sp_end hb [scAllocCode] [hH, hD, hE, hP, hF] => c' hq hr hm
  csym_eval [hH, hD, hE, hP, hF] at hm
  have hH' : c'.data.regs regHp = h4 + 7 := by csym_reg hr [hH]
  have hu3' : c'.data.regs u3 = h4 + 6 := by csym_reg hr [hH]
  have m_lt : ∀ x < h4, c'.data.mem x = c.data.mem x := by
    clear * - hm; intro x hx; rw [hm]; pm_upd_fast
  refine ⟨readSt_sym hR hq hr (by rw [hH', hH]; pm_omega) ((csym_reg_keep hr xS).trans hR.s) (fun x hx => m_lt x (by pm_omega)),
    hH', hu3', ?_, ?_, ?_, ?_, ?_, ?_, ?_, m_lt⟩ <;> (clear * - hm; rw [hm]; pm_upd_fast)

private theorem scRead4_detTB {ℓ : Nat} {Pt : Type} [BitCodec Pt] {oS : Nat} (R : ReadCtx w) (hp_lim : Nat)
    (hb : BlockAt p oS (readRawToSpineCode 8 R.dst 24 oS ++ readRawToSpineCode 8 R.dst 25 (oS + 64) ++
        readRawToSpineCode 8 R.dst 26 (oS + 128) ++ readRawBlobCode 5 (oS + 192)))
    (S0 h_in : Nat) (sc : SenderChain) (hh_lim : h_in ≤ hp_lim)
    (hseg : SegAt R.bs_all (S0 + 1) (BitCodec.encode sc.ratchetKey.publicKey ++
      (BitCodec.encode (bytesToKey32 sc.ratchetKey.privateKey.bytes.toList) ++
        (BitCodec.encode sc.chainKey.key ++ BitCodec.encode sc.chainKey.index))))
    (hfh : Fits w (hp_lim + 62)) (hB : hp_lim + 62 < R.B0) :
    let w256 := 1 + wordsFor w 256; let w32 := 1 + wordsFor w 32
    let h1 := h_in + w256; let h2 := h1 + w256; let h3 := h2 + w256; let h4 := h3 + w32
    RDet R oS 248 (fun c => R.st (S0 + 1) c ∧ c.data.regs regHp = h_in)
      (fun c c' => R.st (S0 + 801) c' ∧ c'.data.regs regHp = h4 ∧ c'.data.regs xF = h3 ∧
        c'.data.mem (R.hp0 + 24) = h_in ∧ c'.data.mem (R.hp0 + 25) = h1 ∧ c'.data.mem (R.hp0 + 26) = h2 ∧
        RRepr (ℓ := ℓ) (Pt := Pt) w h_in h4 c'.data.mem (.base .pk) sc.ratchetKey.publicKey h_in ∧
        RRepr (ℓ := ℓ) (Pt := Pt) w h1 h4 c'.data.mem (.base .bv256) (bytesToKey32 sc.ratchetKey.privateKey.bytes.toList) h1 ∧
        RRepr (ℓ := ℓ) (Pt := Pt) w h2 h4 c'.data.mem (.base .bv256) sc.chainKey.key h2 ∧
        RRepr (ℓ := ℓ) (Pt := Pt) w (R.hp0 + 30) h4 c'.data.mem (.base .u32) sc.chainKey.index h3 ∧
        ∀ x < h_in, x ≠ R.hp0 + 24 → x ≠ R.hp0 + 25 → x ≠ R.hp0 + 26 → c'.data.mem x = c.data.mem x) 4284 := by
  have hw := R.hw; have hwf32 := wordsFor_32_le hw; have hwf256 := wordsFor_256_le hw
  set pub := sc.ratchetKey.publicKey; set priv_bv := bytesToKey32 sc.ratchetKey.privateKey.bytes.toList
  set ck := sc.chainKey.key; set idx := sc.chainKey.index
  have hl1 := encode_publicKey_len pub; have hl2 := encode_bv_length priv_bv
  have hl3 := encode_bv_length ck; have hl4 := encode_bv_length idx
  have hs2 := hseg.right.of_pos (by rw [hl1] : S0 + 1 + (BitCodec.encode pub).length = S0 + 257)
  have hs3 := hs2.right.of_pos (by rw [hl2] : S0 + 257 + (BitCodec.encode priv_bv).length = S0 + 513)
  have hs4 := hs3.right.of_pos (by rw [hl3] : S0 + 513 + (BitCodec.encode ck).length = S0 + 769)
  det_split hb => [hb1, hb2, hb3, hb4]; intro w256 w32 h1 h2 h3 h4
  have h1_lt : h_in < h1 := by dsimp only [h1, w256]; pm_omega
  have h2_lt : h1 < h2 := by dsimp only [h2, w256]; pm_omega
  have h3_lt : h2 < h3 := by dsimp only [h3, w256]; pm_omega
  have h4_lt : h3 < h4 := by dsimp only [h4, w32]; pm_omega
  have h4_le : h4 + 7 ≤ h_in + 62 := by dsimp only [h4, h3, h2, h1, w256, w32]; pm_omega
  det_intro c => ⟨hR0, hH0⟩
  have hhp_le := hH0 ▸ hR0.hp
  tb_step (readRaw256ToSlot (ℓ := ℓ) (Pt := Pt) R h_in .pk pub hb1 (S0 + 1) hl1 hseg.left
      (fits_mono hfh (by pm_omega)) (by pm_omega)) ⟨hR0, hH0⟩ => c1 ⟨hR1, hH1, hm24_1, hRepr1, hk1⟩
  tb_step (readRaw256ToSlot (ℓ := ℓ) (Pt := Pt) R h1 .bv256 priv_bv hb2 (S0 + 257) hl2 hs2.left
      (fits_mono hfh (by dsimp only [h1, w256]; pm_omega)) (by dsimp only [h1, w256]; pm_omega))
    ⟨by simpa only [Nat.add_assoc] using hR1, hH1⟩ => c2 ⟨hR2, hH2, hm25_2, hRepr2, hk2⟩
  tb_step (readRaw256ToSlot (ℓ := ℓ) (Pt := Pt) R h2 .bv256 ck hb3 (S0 + 513) hl3 hs3.left
      (fits_mono hfh (by dsimp only [h2, h1, w256]; pm_omega)) (by dsimp only [h2, h1, w256]; pm_omega))
    ⟨by simpa only [Nat.add_assoc] using hR2, hH2⟩ => c3 ⟨hR3, hH3, hm26_3, hRepr3, hk3⟩
  tb_end (readRawBlob_detTB R hb4 h3 (S0 + 769) 4 (BitCodec.encode idx) (by pm_omega) (by decide) (by pm_omega) hl4 hs4
      (fits_mono hfh (by simp only [h3, h2, h1, w256, Nat.reduceMul]; pm_omega)) (by simp only [h3, h2, h1, w256, Nat.reduceMul]; pm_omega))
    ⟨by simpa only [Nat.add_assoc] using hR3, hH3⟩ => c4 ⟨hR4, hH4, hxF4, hbl4, hag4⟩
  have hH4' : c4.data.regs regHp = h4 := by dsimp only [h4, w32]; simp only [Nat.reduceMul] at hH4; pm_omega
  clear hb hb1 hb2 hb3 hb4 hR0 hR1 hR2 hR3 hH0 hH1 hH2 hH3 hH4
  refine ⟨by simpa only [show S0 + 769 + 8 * 4 = S0 + 801 by pm_omega] using hR4, hH4', hxF4,
    by rw [hag4 (R.hp0 + 24) (Nat.zero_le _) (by pm_omega), hk3 (R.hp0 + 24) (by pm_omega) (by pm_omega), hk2 (R.hp0 + 24) (by pm_omega) (by pm_omega), hm24_1],
    by rw [hag4 (R.hp0 + 25) (Nat.zero_le _) (by pm_omega), hk3 (R.hp0 + 25) (by pm_omega) (by pm_omega), hm25_2],
    by rw [hag4 (R.hp0 + 26) (Nat.zero_le _) (by pm_omega), hm26_3],
    rLift hRepr1 le_rfl (by pm_omega) (fun x _ hx2 => by rw [hag4 x (Nat.zero_le _) (by pm_omega), hk3 x (by pm_omega) (by pm_omega), hk2 x hx2 (by pm_omega)]),
    rLift hRepr2 le_rfl (by pm_omega) (fun x _ hx2 => by rw [hag4 x (Nat.zero_le _) (by pm_omega), hk3 x hx2 (by pm_omega)]),
    rLift hRepr3 le_rfl (by pm_omega) (fun x _ hx2 => hag4 x (Nat.zero_le _) hx2),
    rBlob (hH4' ▸ hbl4) rfl (by pm_omega) (hl4 ▸ fits_two_pow_le hw (by decide)) (by pm_omega) le_rfl,
    fun x hx h24 h25 h26 => by rw [hag4 x (Nat.zero_le _) (by pm_omega), hk3 x (by pm_omega) h26, hk2 x (by pm_omega) h25, hk1 x hx h24]⟩

private theorem scSomeBuild_detTB {ℓ : Nat} {Pt : Type} [BitCodec Pt] {o : Nat} (R : ReadCtx w)
    (hp_lim : Nat) (hbSome : BlockAt p (o + 24) (scSomeBuildCode R.dst (o + 24)))
    (S0 h_in : Nat) (sc : SenderChain) (hh_lim : h_in ≤ hp_lim)
    (hseg : SegAt R.bs_all (S0 + 1) (BitCodec.encode sc))
    (hfh : Fits w (hp_lim + 62)) (hB : hp_lim + 62 < R.B0) :
    RDet R (o + 24) 288 (fun c => R.st (S0 + 1) c ∧ c.data.regs regHp = h_in)
      (fun c c' => R.st (S0 + 1 + (BitCodec.encode sc).length) c' ∧ h_in ≤ c'.data.regs regHp ∧
        c'.data.regs regHp ≤ h_in + 61 ∧
        RRepr w (R.hp0 + 30) (c'.data.regs regHp) c'.data.mem
          (.opt (drSenderChainT (ℓ := ℓ) (Pt := Pt))) (some (evalSenderChain sc)) (c'.data.regs u3) ∧
        StageMod R.hp0 18 h_in c.data.mem c'.data.mem) 4324 := by
  unfold scSomeBuildCode at hbSome
  have hw := R.hw; have hwf32 := wordsFor_32_le hw; have hwf256 := wordsFor_256_le hw
  set pub := sc.ratchetKey.publicKey; set priv_bv := bytesToKey32 sc.ratchetKey.privateKey.bytes.toList
  set ck := sc.chainKey.key; set idx := sc.chainKey.index
  have henc_sc : BitCodec.encode sc = BitCodec.encode pub ++ (BitCodec.encode priv_bv ++ (BitCodec.encode ck ++ BitCodec.encode idx)) := by
    rw [encode_privateKey_eq_bytesToKey32 sc.ratchetKey.privateKey]
    change (BitCodec.encode pub ++ BitCodec.encode sc.ratchetKey.privateKey) ++ (BitCodec.encode ck ++ BitCodec.encode idx) = _
    simp only [List.append_assoc]
  have hlen_sc : (BitCodec.encode sc).length = 800 := by rw [henc_sc]; simp [encode_publicKey_len]
  let w256 := 1 + wordsFor w 256; let w32 := 1 + wordsFor w 32
  let h1 := h_in + w256; let h2 := h1 + w256; let h3 := h2 + w256; let h4 := h3 + w32
  have h1_lt : h_in < h1 := by dsimp only [h1, w256]; pm_omega
  have h2_lt : h1 < h2 := by dsimp only [h2, w256]; pm_omega
  have h3_lt : h2 < h3 := by dsimp only [h3, w256]; pm_omega
  have h4_lt : h3 < h4 := by dsimp only [h4, w32]; pm_omega
  have h4_le : h4 + 7 ≤ h_in + 62 := by dsimp only [h4, h3, h2, h1, w256, w32]; pm_omega
  have hbLd : BlockAt p (o + 24 + 248) (loadHp0OffCode R.dst xD 24 ++ loadHp0OffCode R.dst xE 25 ++ loadHp0OffCode R.dst xP 26) := by
    simpa only [scLoadScratchCode, List.length_append, readRawToSpineCode_length, readRawBlobCode_length, Nat.add_assoc] using hbSome.left.right
  det_intro c => ⟨hR0, hH0⟩
  have hhp_le := hH0 ▸ hR0.hp
  tb_step (scRead4_detTB (ℓ := ℓ) (Pt := Pt) R hp_lim (by simpa only [Nat.add_assoc] using hbSome.left.left)
      S0 h_in sc hh_lim (hseg.of_eq henc_sc) hfh hB) ⟨hR0, hH0⟩ => c4 ⟨hR4, hH4', hxF4, hm24, hm25, hm26, hRepr1, hRepr2, hRepr3, hRepr4, hm_pre4⟩
  tb_step (load3Hp0_detTB (off1 := 24) (off2 := 25) (off3 := 26) R xD xE xP hbLd (S0 + 801))
    hR4 => c6 ⟨hR6, hm6, hH6, hD6, hE6, hP6, hk6⟩
  tb_end (scAlloc_detTB R
      (by simpa only [List.length_append, readRawToSpineCode_length, readRawBlobCode_length, scLoadScratchCode_length, Nat.add_assoc] using hbSome.right)
      (S0 + 801) h4 h_in h1 h2 h3 (fits_mono hfh (by pm_omega)) (by pm_omega))
    ⟨hR6, hH6.trans hH4', hD6.trans hm24, hE6.trans hm25, hP6.trans hm26,
     (hk6 xF (by decide) (by decide) (by decide) (by decide)).trans hxF4⟩ => c7 ⟨hR7, hH7, hu3_7, m0', m1', m2', m3', m4', m5', m6', m_lt⟩
  have hm74 : ∀ x < h4, c7.data.mem x = c4.data.mem x := fun x hx => by rw [m_lt x hx, hm6]
  clear hbSome hbLd hR0 hR4 hR6 hH0 hH4' hH6 hD6 hE6 hP6 hk6 hm6 hm24 hm25 hm26 hxF4
  refine ⟨by simpa only [hlen_sc, Nat.add_assoc] using hR7, by pm_omega, by pm_omega, ?_,
    fun x hx _ hsp => by rw [hm74 x (by pm_omega)]; rcases hsp with hlt22 | hge30 <;> exact hm_pre4 x hx (by pm_omega) (by pm_omega) (by pm_omega)⟩
  rw [hH7, hu3_7]
  exact ⟨by pm_omega, by pm_omega, by pm_omega,
    by rw [m6']; exact ⟨by pm_omega, by pm_omega, by pm_omega,
      by rw [m4']; exact ⟨by pm_omega, by pm_omega, by pm_omega,
        by rw [m0']; exact rLift hRepr1 hhp_le (by pm_omega) fun x _ hx2 => hm74 x hx2,
        by rw [m1']; exact rLift hRepr2 (by pm_omega) (by pm_omega) fun x _ hx2 => hm74 x hx2⟩,
      by rw [show h4 + 4 + 1 = h4 + 5 by pm_omega, m5']
         exact ⟨by pm_omega, by pm_omega, by pm_omega,
           by rw [m2']; exact rLift hRepr3 (by pm_omega) (by pm_omega) fun x _ hx2 => hm74 x hx2,
           by rw [show h4 + 2 + 1 = h4 + 3 by pm_omega, m3']; exact rLift_lt hRepr4 (by pm_omega) hm74⟩⟩⟩

private theorem readScStage_detTB {ℓ : Nat} {Pt : Type} [BitCodec Pt] {o : Nat} (R : ReadCtx w)
    (hp_lim : Nat) (hb : BlockAt p o (readScStageCode R.dst o)) (S0 : Nat) (sc? : Option SenderChain)
    (hseg : SegAt R.bs_all S0 (BitCodec.encode sc?)) (hfh : Fits w (hp_lim + 62)) (hB : hp_lim + 62 < R.B0) :
    RDet R o 322 (fun c => R.st S0 c ∧ c.data.regs regHp ≤ hp_lim)
      (fun c c' => R.st (S0 + (BitCodec.encode sc?).length) c' ∧ c.data.regs regHp ≤ c'.data.regs regHp ∧
        c'.data.regs regHp ≤ c.data.regs regHp + 61 ∧
        RRepr w (R.hp0 + 30) (c'.data.regs regHp) c'.data.mem
          (.opt (drSenderChainT (ℓ := ℓ) (Pt := Pt))) (sc?.map evalSenderChain) (c'.data.mem (R.hp0 + 18)) ∧
        StageMod R.hp0 18 (c.data.regs regHp) c.data.mem c'.data.mem) 4358 := by
  unfold readScStageCode at hb
  exact readOptStage_detTB (ℓ := ℓ) (Pt := Pt) R hp_lim 288 18 61 4324 4358
    (scSomeBuildCode R.dst (o + 24)) (scSomeBuildCode_length _ _) hb S0 sc? (by pm_omega) (by pm_omega) hseg
    (drSenderChainT (ℓ := ℓ) (Pt := Pt)) evalSenderChain (fun _ => R.hp0 + 30) (fun _ _ => by pm_omega) (StageMod R.hp0 18)
    (fun _ _ _ _ _ hF x hx hne hsp => by rw [Function.update_of_ne hne]; exact hF x hx hne hsp)
    (fun _ _ _ _ _ _ => rfl) fun sc h_in hh_lim _ hbSome hseg_sc => scSomeBuild_detTB R hp_lim hbSome S0 h_in sc hh_lim hseg_sc hfh hB

private theorem readPqStStage_detTB {ℓ : Nat} {Pt : Type} [BitCodec Pt] {o : Nat} (R : ReadCtx w)
    (hp_lim : Nat) (hb : BlockAt p o (readPqStStageCode R.dst o)) (S0 : Nat) (pqSt : List (BitVec 8))
    (hseg : SegAt R.bs_all S0 (BitCodec.encode pqSt)) (hf_enc : Fits w (BitCodec.encode pqSt).length)
    (hfh : Fits w (hp_lim + 1 + wordsFor w (BitCodec.encode pqSt).length + 1))
    (hB : hp_lim + 1 + wordsFor w (BitCodec.encode pqSt).length + 1 < R.B0) :
    RDet R o 129 (fun c => R.st S0 c ∧ c.data.regs regHp ≤ hp_lim)
      (fun c c' => R.st (S0 + (BitCodec.encode pqSt).length) c' ∧ c.data.regs regHp ≤ c'.data.regs regHp ∧
        c'.data.regs regHp ≤ c.data.regs regHp + (1 + wordsFor w (BitCodec.encode pqSt).length) ∧
        RRepr (ℓ := ℓ) (Pt := Pt) w (R.hp0 + 30) (c'.data.regs regHp) c'.data.mem (.base (.bytes 32)) pqSt (c'.data.mem (R.hp0 + 21)) ∧
        StageMod R.hp0 21 (c.data.regs regHp) c.data.mem c'.data.mem) (64 * pqSt.length + 73) := by
  det_split hb [readPqStStageCode] => [hbBytes, hbSt]
  det_intro c => ⟨hR0, hh_lim⟩
  set h_in := c.data.regs regHp; have hhp_le := hR0.hp
  tb_step (readBytesBlob_detTB R hbBytes h_in S0 pqSt hseg hf_enc (fits_mono hfh (by pm_omega)) (by pm_omega))
    ⟨hR0, rfl⟩ => c1 ⟨hR1, hH1, hxF1, hbl1, hag1⟩
  tb_end (storeHp0Off_detTB (off := 21) R xF hbSt (S0 + (BitCodec.encode pqSt).length)) hR1 => c2 ⟨hR2, hm2, hH2, _⟩
  have hH_f := hH2.trans hH1
  exact ⟨hR2, by pm_omega, by pm_omega,
    by rw [hm2, Function.update_self, hxF1]
       exact rLift (rBlob hbl1 rfl (by pm_omega) hf_enc hhp_le le_rfl) le_rfl (by pm_omega)
         (fun x hx _ => Function.update_of_ne (by pm_omega) _ _),
    fun x hx hne _ => by rw [hm2, Function.update_of_ne hne, hag1 x (Nat.zero_le _) hx]⟩

private theorem readEpStage_detTB {ℓ : Nat} {Pt : Type} [BitCodec Pt] {o : Nat} (R : ReadCtx w)
    (hb : BlockAt p o (readEpStageCode R.dst o)) (S0 ep : Nat) (hfep : Fits w ep)
    (hseg : SegAt R.bs_all S0 (BitCodec.encode ep)) :
    RDet R o 115 (R.st S0)
      (fun c c' => R.st (S0 + (BitCodec.encode ep).length) c' ∧ c'.data.regs regHp = c.data.regs regHp ∧
        RRepr (ℓ := ℓ) (Pt := Pt) w (R.hp0 + 30) (c'.data.regs regHp) c'.data.mem .nat ep (c'.data.mem (R.hp0 + 14)) ∧
        StageMod R.hp0 14 (c.data.regs regHp) c.data.mem c'.data.mem) (39 * (bits ep / 4) + 143) := by
  det_split hb [readEpStageCode] => [hbNat, hbSt]
  refine detTAt_intro fun c hR0 => ?_
  tb_step (readNat_detTB R hbNat S0 ep hfep hseg) hR0 => c1 ⟨hR1, hm1, hH1, hxD1⟩
  tb_end (storeHp0Off_detTB (off := 14) R xD hbSt (S0 + (BitCodec.encode ep).length)) hR1 => c2 ⟨hR2, hm2, hH2, _⟩
  exact ⟨hR2, hH2.trans hH1, by rw [hm2, Function.update_self, hxD1]; exact ⟨rfl, hfep⟩,
    fun x _ hne _ => by rw [hm2, Function.update_of_ne hne, hm1]⟩

/-! ## 7. Stage 12: `readCEpsStageCode` (`cEps : List Nat` → `hp0 + 16`, `247` instrs) -/

@[expose] def cEpsAllocHdrCode : RIs :=
  [.const xE 0, .const u4 1, .copy u3 regHp, .store u3 xE, .bin .add xD u3 u4, .store xD xE, .bin .add regHp xD u4]

@[expose] def cEpsInitCode (dst : Nat) : RIs :=
  cEpsAllocHdrCode ++ storeHp0OffCode dst u3 16 ++ storeHp0OffCode dst xE 27 ++
  storeHp0OffCode dst xD 28 ++ skipTagCheckCode

@[expose] def cEpsSnocCoreCode : RIs :=
  [.const u4 1, .const u5 0, .copy u3 regHp, .store u3 xD, .bin .add u2 u3 u4, .store u2 u5,
   .store xE u3, .copy xE u2, .bin .add xF xF u4, .bin .add regHp u2 u4]

@[expose] def cEpsSnocCode (dst : Nat) : RIs :=
  loadHp0OffCode dst xE 28 ++ loadHp0OffCode dst xF 27 ++ cEpsSnocCoreCode ++
  storeHp0OffCode dst xE 28 ++ storeHp0OffCode dst xF 27

@[expose] def cEpsBodyCode (dst oB : Nat) : RIs :=
  ([.const u5 1, .bin .add xS xS u5] : RIs) ++ readNatCode (oB + 2) ++ cEpsSnocCode dst ++ skipTagCheckCode

@[expose] def cEpsLoop (dst oL : Nat) : RIs :=
  .branch (.eq u3 u4) (oL + 175) :: cEpsBodyCode dst (oL + 1) ++ ([.jump oL] : RIs)

@[expose] def cEpsFinishCode (dst : Nat) : RIs :=
  ([.const u5 1, .bin .add xS xS u5] : RIs) ++ loadHp0OffCode dst xD 16 ++ loadHp0OffCode dst xE 27 ++ ([.store xD xE] : RIs)

@[expose] def readCEpsStageCode (dst o : Nat) : RIs :=
  cEpsInitCode dst ++ cEpsLoop dst (o + 53) ++ cEpsFinishCode dst

@[simp] theorem cEpsAllocHdrCode_length : cEpsAllocHdrCode.length = 7 := rfl
@[simp] theorem cEpsInitCode_length (dst : Nat) : (cEpsInitCode dst).length = 53 := by
  clen cEpsInitCode [cEpsAllocHdrCode_length, storeHp0OffCode_length, skipTagCheckCode_length]
@[simp] theorem cEpsSnocCoreCode_length : cEpsSnocCoreCode.length = 10 := rfl
@[simp] theorem cEpsSnocCode_length (dst : Nat) : (cEpsSnocCode dst).length = 42 := by
  clen cEpsSnocCode [loadHp0OffCode_length, cEpsSnocCoreCode_length, storeHp0OffCode_length]
@[simp] theorem cEpsBodyCode_length (dst oB : Nat) : (cEpsBodyCode dst oB).length = 173 := by
  clen cEpsBodyCode [readNatCode_length, cEpsSnocCode_length, skipTagCheckCode_length]
@[simp] theorem cEpsLoop_length (dst oL : Nat) : (cEpsLoop dst oL).length = 175 := by clen cEpsLoop [cEpsBodyCode_length]
@[simp] theorem cEpsFinishCode_length (dst : Nat) : (cEpsFinishCode dst).length = 19 := by clen cEpsFinishCode [loadHp0OffCode_length]
@[simp] theorem readCEpsStageCode_length (dst o : Nat) : (readCEpsStageCode dst o).length = 247 := by
  clen readCEpsStageCode [cEpsInitCode_length, cEpsLoop_length, cEpsFinishCode_length]

private theorem tag_decide_eq {k j n : Nat} (h : j + k = n) :
    (if decide (j < n) then (1 : Nat) else 0) = (if k = 0 then 0 else 1) := by
  by_cases hk : k = 0 <;> simp [hk, show j < n ↔ k ≠ 0 by pm_omega]

private theorem flatMap_take_succ {α : Type} (f : α → List Bool) (xs : List α) {j : Nat} (hj : j < xs.length) :
    ((xs.take (j + 1)).flatMap fun x => true :: f x).length =
      ((xs.take j).flatMap fun x => true :: f x).length + 1 + (f (xs[j]'hj)).length := by
  rw [take_succ_flatMap_g _ xs j hj, List.length_append, List.length_cons]; pm_omega

private theorem take_succ_eq {α : Type} (xs : List α) {j : Nat} (hj : j < xs.length) :
    xs.take (j + 1) = xs.take j ++ [xs[j]'hj] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]

private theorem tailListInitBase_detTB {o sH sC sT : Nat} (R : ReadCtx w)
    (hb : BlockAt p o (cEpsAllocHdrCode ++ storeHp0OffCode R.dst u3 sH ++ storeHp0OffCode R.dst xE sC ++ storeHp0OffCode R.dst xD sT))
    (S0 h_in : Nat) (hsH : sH < 30) (hsC : sC < 30) (hsT : sT < 30) (hfh : Fits w (h_in + 2)) (hB2 : h_in + 1 < R.B0)
    (hsH_ne : sH ≠ sC ∧ sH ≠ sT ∧ sC ≠ sT := by decide) :
    RDet R o 31 (fun c => R.st S0 c ∧ c.data.regs regHp = h_in)
      (fun c c' => R.st S0 c' ∧ c'.data.regs regHp = h_in + 2 ∧
        c'.data.mem (R.hp0 + sH) = h_in ∧ c'.data.mem (R.hp0 + sC) = 0 ∧ c'.data.mem (R.hp0 + sT) = h_in + 1 ∧
        ∀ x, x < h_in → x ≠ R.hp0 + sH → x ≠ R.hp0 + sC → x ≠ R.hp0 + sT → c'.data.mem x = c.data.mem x) 31 := by
  have hw := R.hw; det_split hb => [hbAl, hbH, hbC, hbT]
  det_intro c => ⟨hR0, hH0⟩
  have hhp_le := hH0 ▸ hR0.hp
  sp_step 7 hbAl [cEpsAllocHdrCode] [hH0] => c1 hq1 hr1 hm1
  csym_eval [hH0] at hm1
  have hH1 : c1.data.regs regHp = h_in + 2 := by csym_reg hr1 [hH0]
  have hu3_1 : c1.data.regs u3 = h_in := by csym_reg hr1 [hH0]
  have hxE_1 : c1.data.regs xE = 0 := by csym_reg hr1 []
  have hxD_1 : c1.data.regs xD = h_in + 1 := by csym_reg hr1 [hH0]
  have hR1 : R.st S0 c1 :=
    readSt_sym hR0 hq1 hr1 (by rw [hH1, hH0]; pm_omega) ((csym_reg_keep hr1 xS).trans hR0.s)
      (fun x hx => by rw [hm1]; pm_upd_fast)
  tb_step (storeHp0Off_detTB R u3 hbH S0 hsH) hR1 => c2 ⟨hR2, hm2, hH2, hk2⟩
  tb_step (storeHp0Off_detTB R xE hbC S0 hsC) hR2 => c3 ⟨hR3, hm3, hH3, hk3⟩
  tb_end (storeHp0Off_detTB R xD hbT S0 hsT) hR3 => c4 ⟨hR4, hm4, hH4, _⟩
  have hm_all : c4.data.mem = Function.update (Function.update (Function.update (Function.update
      (Function.update c.data.mem h_in 0) (h_in + 1) 0) (R.hp0 + sH) h_in) (R.hp0 + sC) 0) (R.hp0 + sT) (h_in + 1) := by
    rw [hm4, hm3, hm2, hm1, hu3_1, hk2 xE (by decide) (by decide), hxE_1,
      hk3 xD (by decide) (by decide), hk2 xD (by decide) (by decide), hxD_1]
  have hH_all := hH4.trans (hH3.trans (hH2.trans hH1))
  clear * - hR4 hH_all hm_all hsH_ne hsH hsC hsT hhp_le
  refine ⟨hR4, hH_all, ?_, ?_, ?_, fun x hx h1 h2 h3 => ?_⟩ <;> (rw [hm_all]; pm_upd_fast)

private theorem tailListFinishCore_detTB {o sH sC : Nat} (R : ReadCtx w)
    (hb : BlockAt p o (loadHp0OffCode R.dst xD sH ++ loadHp0OffCode R.dst xE sC ++ ([.store xD xE] : RIs)))
    (S0 h_in len : Nat) (hsH : sH < 30) (hsC : sC < 30) (hh : R.hp0 + 30 ≤ h_in) (hB2 : h_in < R.B0) :
    RDet R o 17
      (fun c => R.st S0 c ∧ c.data.mem (R.hp0 + sH) = h_in ∧ c.data.mem (R.hp0 + sC) = len)
      (fun c c' => R.st S0 c' ∧ c'.data.regs regHp = c.data.regs regHp ∧ c'.data.mem = Function.update c.data.mem h_in len) 17 := by
  have hw := R.hw
  det_intro c => ⟨hR0, hmH, hmC⟩
  tb_step (load2Hp0_detTB R xD xE hb.left S0 (by pm_omega) (by pm_omega)) hR0 => c1 ⟨hR1, hm1, hH1, hD1, hE1, _⟩
  have hD1' : c1.data.regs xD = h_in := hD1.trans hmH; have hE1' : c1.data.regs xE = len := hE1.trans hmC
  sp_end (by simpa only [List.length_append, loadHp0OffCode_length, Nat.add_assoc, Nat.reduceAdd] using hb.right) [] [hD1', hE1'] => c2 hq2 hr2 hm2
  csym_eval [hD1', hE1', hm1] at hm2
  exact ⟨readSt_sym hR1 hq2 hr2 (le_of_eq (csym_reg_keep hr2 regHp).symm) ((csym_reg_keep hr2 xS).trans hR1.s)
      (fun x hx => by rw [hm2, Function.update_of_ne (by pm_omega), hm1]),
    (csym_reg_keep hr2 regHp).trans hH1, hm2⟩

private theorem tailListReadTag_detTB {ℓ : Nat} {Pt : Type} [BitCodec Pt] {α : Type} [BitCodec α]
    {o sH sC sT lB : Nat} (R : ReadCtx w) (body : RIs) (hlen_body : body.length = lB)
    (hbInit : BlockAt p o (cEpsAllocHdrCode ++ storeHp0OffCode R.dst u3 sH ++ storeHp0OffCode R.dst xE sC ++
      storeHp0OffCode R.dst xD sT ++ skipTagCheckCode))
    (hbL : BlockAt p (o + 53) (whileBlk (.eq u3 u4) body (o + 53)))
    (hbFin : BlockAt p (o + (53 + (lB + 2))) (([.const u5 1, .bin .add xS xS u5] : RIs) ++ loadHp0OffCode R.dst xD sH ++
      loadHp0OffCode R.dst xE sC ++ ([.store xD xE] : RIs)))
    (S0 stride : Nat) (xs : List α) (ty : Ty (atomicSig ℓ Pt)) (fval : α → ty.denote)
    (hb_fn : Nat → Nat) (Frame : Nat → (Nat → Nat) → (Nat → Nat) → Prop)
    (hsH : sH < 30) (hsC : sC < 30) (hsT : sT < 30) (hf_len : Fits w xs.length)
    (hseg : SegAt R.bs_all S0 (BitCodec.encode xs)) (fStep fBound : α → Nat) (hfSB : ∀ x, fStep x + 2 ≤ fBound x)
    (Pre : RAMCfg numRegs → Prop)
    (hPre_ok : ∀ c, Pre c → R.st S0 c ∧ Fits w (c.data.regs regHp + 2) ∧ c.data.regs regHp + 1 < R.B0 ∧
      hb_fn (c.data.regs regHp) ≤ c.data.regs regHp)
    (hFrame_init : ∀ (c c2 : RAMCfg numRegs), Pre c →
      (∀ x, x < c.data.regs regHp → x ≠ R.hp0 + sH → x ≠ R.hp0 + sC → x ≠ R.hp0 + sT → c2.data.mem x = c.data.mem x) →
      Frame (c.data.regs regHp) c.data.mem c2.data.mem)
    (hFrame_fin : ∀ h_in m0 m3, Frame h_in m0 m3 → Frame h_in m0 (Function.update m3 h_in xs.length))
    (hBody : ∀ c, Pre c →
      let h_in := c.data.regs regHp
      let Inv (k : Nat) (s : RAMCfg numRegs) : Prop :=
        let j := xs.length - k
        k ≤ xs.length ∧ R.st (S0 + ((xs.take j).flatMap fun x => true :: BitCodec.encode x).length) s ∧
        s.data.regs regHp = h_in + 2 + j * stride ∧ s.data.mem (R.hp0 + sH) = h_in ∧ s.data.mem (R.hp0 + sC) = j ∧
        s.data.regs u3 = (if k = 0 then 0 else 1) ∧ s.data.regs u4 = 0 ∧
        (∃ e_los cells ts, s.data.mem (R.hp0 + sT) = ts ∧
          TailListInv w (@sEnc (atomicSig ℓ Pt) _) ty (hb_fn h_in) h_in ((xs.take j).map fval) e_los cells ts (h_in + 2 + j * stride) s.data.mem) ∧
        Frame h_in c.data.mem s.data.mem
      ∀ k (hk : k + 1 ≤ xs.length), BlockAt p (o + 54) body → ∀ s, Inv (k + 1) s →
        DetTAt (spec := spec) w M p (o + 54) lB s (Inv k) (fStep (xs[xs.length - (k + 1)]'(by pm_omega))) R.B0)
    (hsH_ne : sH ≠ sC ∧ sH ≠ sT ∧ sC ≠ sT := by decide) :
    RDet R o (lB + 74) Pre
      (fun c c' => R.st (S0 + (BitCodec.encode xs).length) c' ∧
        c'.data.regs regHp = c.data.regs regHp + 2 + xs.length * stride ∧
        RRepr w (hb_fn (c.data.regs regHp)) (c'.data.regs regHp) c'.data.mem (.list ty) (xs.map fval) (c'.data.mem (R.hp0 + sH)) ∧
        Frame (c.data.regs regHp) c.data.mem c'.data.mem)
      (75 + (xs.map fBound).sum) := by
  have henc := encodeList_eq_flatMap xs; have hseg' := hseg.of_eq henc; have hS_end' := hseg'.hle
  have hbFin' : BlockAt p (o + (53 + (lB + 2))) (([.const u5 1, .bin .add xS xS u5] : RIs) ++
      ((loadHp0OffCode R.dst xD sH ++ loadHp0OffCode R.dst xE sC) ++ ([.store xD xE] : RIs))) := by
    simpa only [List.append_assoc] using hbFin
  refine detTAt_intro fun c hc => ?_
  obtain ⟨hR0, hfh2, hB2, hhb_le⟩ := hPre_ok c hc
  set h_in := c.data.regs regHp; have hhp_le := hR0.hp
  obtain ⟨hS0_lt, hS0_bit⟩ := hseg'.list_tag BitCodec.encode 0 (Nat.zero_le _)
  simp only [List.take_zero, List.flatMap_nil, List.length_nil, Nat.add_zero] at hS0_lt hS0_bit
  tb_step (tailListInitBase_detTB R hbInit.left S0 h_in hsH hsC hsT hfh2 hB2 hsH_ne) ⟨hR0, rfl⟩ => c1 ⟨hR1, hH1, hm1H, hm1C, hm1T, hm1O⟩
  tb_step (skipTagCheck_detTB R (by simpa only [List.length_append, cEpsAllocHdrCode_length, storeHp0OffCode_length, Nat.add_assoc, Nat.reduceAdd] using hbInit.right) S0 hS0_lt)
    hR1 => c2 ⟨hR2, hm2, hu3_2, hu4_2, hk2⟩
  have hH2 := (hk2 regHp (by decide)).trans hH1
  let Inv (k : Nat) (s : RAMCfg numRegs) : Prop :=
    let j := xs.length - k
    k ≤ xs.length ∧ R.st (S0 + ((xs.take j).flatMap fun x => true :: BitCodec.encode x).length) s ∧
    s.data.regs regHp = h_in + 2 + j * stride ∧ s.data.mem (R.hp0 + sH) = h_in ∧ s.data.mem (R.hp0 + sC) = j ∧
    s.data.regs u3 = (if k = 0 then 0 else 1) ∧ s.data.regs u4 = 0 ∧
    (∃ e_los cells ts, s.data.mem (R.hp0 + sT) = ts ∧
      TailListInv w (@sEnc (atomicSig ℓ Pt) _) ty (hb_fn h_in) h_in ((xs.take j).map fval) e_los cells ts (h_in + 2 + j * stride) s.data.mem) ∧
    Frame h_in c.data.mem s.data.mem
  have hInv0 : Inv xs.length c2 :=
    ⟨le_rfl, by simpa only [Nat.sub_self, List.take_zero, List.flatMap_nil, List.length_nil, Nat.add_zero] using hR2,
     by simpa only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] using hH2,
     hm2 ▸ hm1H, by rw [Nat.sub_self, hm2]; exact hm1C,
     by rw [hu3_2, hS0_bit]; exact tag_decide_eq (Nat.zero_add _), hu4_2,
     ⟨[], [], h_in + 1, hm2 ▸ hm1T, by
        simpa only [Nat.sub_self, List.take_zero, List.map_nil, Nat.zero_mul, Nat.add_zero] using
          tailListInv_init w (@sEnc (atomicSig ℓ Pt) _) ty c2.data.mem (by pm_omega) hhb_le⟩,
     hFrame_init c c2 hc (fun x hx h1 h2 h3 => (congrFun hm2 x).trans (hm1O x hx h1 h2 h3))⟩
  tb_step (detT_whileList R (.eq u3 u4) body hlen_body xs fStep fBound hfSB Inv hbL
      (fun _ _ _ hI => ⟨hI.1, readSt_goto _ hI.2.1, hI.2.2⟩)
      (fun _ h => by simp [condHolds, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1])
      (fun _ _ h => by simp [condHolds, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1])
      (fun k hk hbBody s hs => hBody c hc k hk hbBody s hs) (fun _ _ h => h.1))
    hInv0 => c3 ⟨_, hR3, hH3, hmH_3, hmC_3, _, _, ⟨_, _, _, _, hInv3⟩, hmod3⟩
  simp only [Nat.sub_zero, List.take_length] at hR3 hH3 hmC_3 hInv3
  tb_step (stepS1_detTB R hbFin'.left (S0 + (xs.flatMap fun x => true :: BitCodec.encode x).length)
      (by simp only [List.length_append, List.length_singleton] at hS_end'; pm_omega)) hR3 => c4 ⟨hR4, hm4, hH4⟩
  tb_end (tailListFinishCore_detTB R (by simpa only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd] using hbFin'.right)
      (S0 + (xs.flatMap fun x => true :: BitCodec.encode x).length + 1) h_in xs.length hsH hsC hhp_le (by pm_omega))
    ⟨hR4, hm4 ▸ hmH_3, hm4 ▸ hmC_3⟩ => c5 ⟨hR5, hH5, hm5⟩
  have hm5' : c5.data.mem = Function.update c3.data.mem h_in xs.length := hm4 ▸ hm5
  have hH5' : c5.data.regs regHp = h_in + 2 + xs.length * stride := hH5.trans (hH4.trans hH3)
  exact ⟨by rwa [show S0 + (xs.flatMap fun x => true :: BitCodec.encode x).length + 1 = S0 + (BitCodec.encode xs).length by
        rw [henc, List.length_append, List.length_singleton]; pm_omega] at hR5,
    hH5', by
      rw [hm5', Function.update_of_ne (by pm_omega), hmH_3, hH5', ← hm5']
      exact tailListInv_finish hInv3 (by simpa using hf_len) (by rw [hm5', Function.update_self]; simp)
        (fun x hne => by rw [hm5', Function.update_of_ne hne]),
    hm5'.symm ▸ hFrame_fin h_in c.data.mem c3.data.mem hmod3⟩

private theorem cEpsSnoc_detTB {o : Nat} (R : ReadCtx w) (hb : BlockAt p o (cEpsSnocCode R.dst))
    (S h_cur val ts j : Nat) (hfh : Fits w (h_cur + 2)) (hfj : Fits w (j + 1))
    (hB2 : h_cur + 1 < R.B0) (hB3 : ts < R.B0) (hts_ge : R.hp0 + 30 ≤ ts) (hts_lt : ts < h_cur) :
    RDet R o 42
      (fun c => R.st S c ∧ c.data.regs regHp = h_cur ∧ c.data.regs xD = val ∧ c.data.mem (R.hp0 + 28) = ts ∧ c.data.mem (R.hp0 + 27) = j)
      (fun c c' => R.st S c' ∧ c'.data.regs regHp = h_cur + 2 ∧
        c'.data.mem h_cur = val ∧ c'.data.mem ts = h_cur ∧ c'.data.mem (R.hp0 + 28) = h_cur + 1 ∧
        c'.data.mem (R.hp0 + 27) = j + 1 ∧
        ∀ x < h_cur, x ≠ ts → x ≠ R.hp0 + 28 → x ≠ R.hp0 + 27 → c'.data.mem x = c.data.mem x) 42 := by
  have hw := R.hw
  have hb' : BlockAt p o ((loadHp0OffCode R.dst xE 28 ++ loadHp0OffCode R.dst xF 27) ++ cEpsSnocCoreCode ++
      (storeHp0OffCode R.dst xE 28 ++ storeHp0OffCode R.dst xF 27)) := by
    unfold cEpsSnocCode at hb; simpa only [List.append_assoc] using hb
  have hbLd := hb'.left.left
  have hbCore : BlockAt p (o + 16) cEpsSnocCoreCode := by
    simpa only [List.length_append, loadHp0OffCode_length] using hb'.left.right
  have hbSt : BlockAt p (o + 26) (storeHp0OffCode R.dst xE 28 ++ storeHp0OffCode R.dst xF 27) := by
    simpa only [List.length_append, loadHp0OffCode_length, cEpsSnocCoreCode_length] using hb'.right
  det_intro c => ⟨hR0, hH0, hD0, hm28, hm27⟩
  have hhp_le := hH0 ▸ hR0.hp
  tb_step (load2Hp0_detTB R xE xF hbLd S) hR0 => c1 ⟨hR1, hm1, hH1, hE1, hF1, hk1⟩
  have hH1' := hH1.trans hH0; have hD1 := (hk1 xD (by decide) (by decide) (by decide)).trans hD0
  have hE1' := hE1.trans hm28; have hF1' := hF1.trans hm27
  sp_step 10 hbCore [cEpsSnocCoreCode] [hH1', hD1, hE1', hF1'] => c2 hq2 hr2 hm2
  csym_eval [hH1', hD1, hE1', hm1] at hm2
  have hH2 : c2.data.regs regHp = h_cur + 2 := by csym_reg hr2 [hH1']
  have hE2 : c2.data.regs xE = h_cur + 1 := by csym_reg hr2 [hH1']
  have hF2 : c2.data.regs xF = j + 1 := by csym_reg hr2 [hF1']
  tb_end (store2Hp0_detTB (off1 := 28) (off2 := 27) R xE xF hbSt S)
    (readSt_sym hR1 hq2 hr2 (by rw [hH2, hH1']; pm_omega) ((csym_reg_keep hr2 xS).trans hR1.s)
      (fun x hx => by clear * - hx hhp_le hts_ge hm2 hm1; rw [hm2]; pm_upd_fast; exact (congrFun hm1 x).symm)) => c3 ⟨hR3, hm3, hH3, _⟩
  have hm_all := hm3.trans (by rw [hm2, hE2, hF2])
  clear * - hR3 hH3 hH2 hm_all hhp_le hts_ge hts_lt
  refine ⟨hR3, hH3.trans hH2, ?_, ?_, ?_, ?_, fun x hx h1 h2 h3 => ?_⟩ <;> (rw [hm_all]; pm_upd_fast)

private theorem readCEpsStage_detTB {ℓ : Nat} {Pt : Type} [BitCodec Pt] {o : Nat} (R : ReadCtx w)
    (hp_lim : Nat) (hb : BlockAt p o (readCEpsStageCode R.dst o)) (S0 : Nat) (cEps : List Nat)
    (hf_len : Fits w cEps.length) (hf_elems : ∀ e ∈ cEps, Fits w e)
    (hseg : SegAt R.bs_all S0 (BitCodec.encode cEps))
    (hfh : Fits w (hp_lim + 2 + 2 * cEps.length + 1)) (hB : hp_lim + 2 + 2 * cEps.length + 1 < R.B0) :
    RDet R o 247 (fun c => R.st S0 c ∧ c.data.regs regHp ≤ hp_lim)
      (fun c c' => R.st (S0 + (BitCodec.encode cEps).length) c' ∧ c.data.regs regHp ≤ c'.data.regs regHp ∧
        c'.data.regs regHp ≤ c.data.regs regHp + (2 + 2 * cEps.length) ∧
        RRepr (ℓ := ℓ) (Pt := Pt) w (R.hp0 + 30) (c'.data.regs regHp) c'.data.mem (.list .nat) cEps (c'.data.mem (R.hp0 + 16)) ∧
        StageMod R.hp0 16 (c.data.regs regHp) c.data.mem c'.data.mem)
      (75 + (cEps.map fun e => 39 * (bits e / 4) + 210).sum) := by
  have hseg' := hseg.of_eq (encodeList_eq_flatMap cEps)
  det_split hb [readCEpsStageCode] => [hbInit, hbL0, hbFin]
  have hbL : BlockAt p (o + 53) (whileBlk (.eq u3 u4) (cEpsBodyCode R.dst (o + 54)) (o + 53)) := by
    simpa only [cEpsLoop, whileBlk, cEpsBodyCode_length, List.cons_append, Nat.add_assoc, Nat.reduceAdd] using hbL0
  have hCore := tailListReadTag_detTB (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt) (sH := 16) (sC := 27) (sT := 28) (lB := 173) R
    (cEpsBodyCode R.dst (o + 54)) (cEpsBodyCode_length _ _) hbInit hbL hbFin S0 2 cEps .nat id
    (fun _ => R.hp0 + 30) (StageMod R.hp0 16) (by pm_omega) (by pm_omega) (by pm_omega) hf_len hseg
    (fun e => 39 * (bits e / 4) + 201) (fun e => 39 * (bits e / 4) + 210) (fun _ => by pm_omega)
    (fun c => R.st S0 c ∧ c.data.regs regHp ≤ hp_lim)
    (fun c h => ⟨h.1, fits_mono hfh (by have := h.2; pm_omega), by have := h.2; pm_omega, h.1.hp⟩)
    (fun c c2 _ hm2 x hx h16 hsp => hm2 x hx h16 (by rcases hsp with h | h <;> pm_omega) (by rcases hsp with h | h <;> pm_omega))
    (fun h_in m0 m3 hmod x hx h16 hsp => by rw [Function.update_of_ne (by pm_omega)]; exact hmod x hx h16 hsp)
    fun c hc k hk hbBody s hs => by
      rcases hc with ⟨hR0, hh_lim⟩; rcases hs with ⟨_, hRs, hHs, hm16, hm27, _, _, ⟨e_los, cells, ts, hm28, hInv⟩, hmod⟩
      set h_in := c.data.regs regHp; set j := cEps.length - (k + 1); have hj_lt : j < cEps.length := by pm_omega
      set ej := cEps[j]'hj_lt; have hfej : Fits w ej := hf_elems ej (List.getElem_mem hj_lt)
      let Pj := ((cEps.take j).flatMap fun e => true :: BitCodec.encode e).length
      let Pj1 := ((cEps.take (j + 1)).flatMap fun e => true :: BitCodec.encode e).length
      have hPj1_eq : Pj1 = Pj + 1 + (BitCodec.encode ej).length := flatMap_take_succ BitCodec.encode cEps hj_lt
      obtain ⟨hSPj1_lt, hSPj1_bit⟩ := hseg'.list_tag BitCodec.encode (j + 1) (by pm_omega)
      det_split hbBody [cEpsBodyCode] => [hbS1, hbNat, hbSnoc, hbTag]
      tb_step (stepS1_detTB R hbS1 (S0 + Pj) (by pm_omega)) hRs => s1 ⟨hRs1, hms1, hH1s⟩
      tb_step (readNat_detTB R hbNat (S0 + Pj + 1) ej hfej (hseg'.list_elem BitCodec.encode hj_lt)) hRs1 => s2 ⟨hR2', hm2s, hH2', hD2'⟩
      have hts_lt := tailListInv_tail_lt hInv; have hts_ge : R.hp0 + 30 ≤ ts := by have := hInv.hhb; pm_omega
      have hm2s' := hm2s.trans hms1
      tb_step (cEpsSnoc_detTB R hbSnoc (S0 + Pj1) (h_in + 2 + j * 2) ej ts j
          (fits_mono hfh (by pm_omega)) (fits_mono hf_len (by pm_omega)) (by pm_omega) (by pm_omega) hts_ge (by pm_omega))
        ⟨by rw [show S0 + Pj + 1 + (BitCodec.encode ej).length = S0 + Pj1 by pm_omega] at hR2'; exact hR2',
         hH2'.trans (hH1s.trans hHs), hD2', hm2s' ▸ hm28, hm2s' ▸ hm27⟩ => s3 ⟨hR3', hH3', hm3_v, hm3_ts, hm3_28, hm3_27, hm3_ot⟩
      tb_end (skipTagCheck_detTB R hbTag (S0 + Pj1) hSPj1_lt) hR3' => s4 ⟨hR4', hm4', hu3_4, hu4_4, hk4⟩
      have hH4' := (hk4 regHp (by decide)).trans hH3'
      have hmem4 : ∀ x < h_in + 2 + j * 2, x ≠ ts → x ≠ R.hp0 + 28 → x ≠ R.hp0 + 27 → s4.data.mem x = s.data.mem x :=
        fun x hx h1 h2 h3 => by rw [hm4', hm3_ot x hx h1 h2 h3, hm2s']
      clear hb hbInit hbL0 hbL hbFin hbBody hbS1 hbNat hbSnoc hbTag hRs hRs1 hR2' hR3' hH1s hH2' hH3' hD2' hms1 hm2s hm2s' hm3_ot hk4
      have hInv_snoc := tailListInv_snoc_mem (m2 := s4.data.mem) hInv le_rfl
        (fun x hx1 hx2 hne => hmem4 x (by pm_omega) hne (by pm_omega) (by pm_omega)) ⟨rfl, hfej⟩ (hm4' ▸ hm3_v) (hm4' ▸ hm3_ts)
      rw [show [ej] = List.map id [ej] from rfl, ← List.map_append, ← take_succ_eq cEps hj_lt] at hInv_snoc
      have hj1 : cEps.length - k = j + 1 := by pm_omega
      exact ⟨by pm_omega, by simpa only [hj1] using hR4', by rw [hH4']; pm_omega,
        (hmem4 (R.hp0 + 16) (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)).trans hm16,
        by rw [hm4', hm3_27]; pm_omega, by rw [hu3_4, hSPj1_bit]; exact tag_decide_eq (by pm_omega), hu4_4,
        ⟨e_los ++ [h_in + 2 + j * 2], cells ++ [h_in + 2 + j * 2], h_in + 2 + j * 2 + 1, hm4' ▸ hm3_28,
         by simpa only [hj1, show h_in + 2 + (j + 1) * 2 = h_in + 2 + j * 2 + 2 by pm_omega] using hInv_snoc⟩,
        fun x hx h16 hsp => by
          rcases hsp with hlt22 | hge30
          · exact (hmem4 x (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)).trans (hmod x hx h16 (Or.inl hlt22))
          · exact (hmem4 x (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)).trans (hmod x hx h16 (Or.inr hge30))⟩
  refine detTAt_intro fun c hc => ?_
  tb_end hCore hc => _ ⟨hR, hH, hRp, hM⟩
  exact ⟨hR, by pm_omega, by pm_omega, by simpa only [List.map_id] using hRp, hM⟩

/-! ## 8. Stage 8: `readRcsStageCode` (`rcs.take 5` → `hp0 + 20` + `skipRcTailCode`, `936` instrs) -/

@[expose] def evalChainKey (ck : ChainKey) : BitVec 256 × BitVec 32 := (ck.key, ck.index)
@[expose] def evalMk (mk : MessageKeyGenerator) : BitVec 256 × BitVec 32 := (bytesToKey32 mk.seed, mk.counter)

@[expose] def evalRecvChain {ℓ : Nat} {Pt : Type} (rc : ReceiverChain) :
    (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote :=
  (rc.senderRatchetKey, (rc.chainKey.map evalChainKey, rc.messageKeys.map evalMk))

@[expose] def ckAllocCode : RIs :=
  [.const u4 1, .copy u1 regHp, .store u1 xD, .bin .add u2 u1 u4, .store u2 xF,
   .bin .add u3 u2 u4, .store u3 u1, .bin .add regHp u3 u4]

@[expose] def ckSomeBuildCode (dst oS : Nat) : RIs :=
  readRawToSpineCode 8 dst 29 oS ++ readRawBlobCode 5 (oS + 64) ++ loadHp0OffCode dst xD 29 ++ ckAllocCode

@[expose] def readCkOptCode (dst o : Nat) : RIs :=
  readBitCode ++ ([.const u4 0] : RIs) ++
    (.branch (.eq u3 u4) (o + 161) :: ckSomeBuildCode dst (o + 24) ++ .jump (o + 162) :: ([.const u3 0] : RIs)) ++
    storeHp0OffCode dst u3 25

@[expose] def mksStride (w : Nat) : Nat := (1 + wordsFor w 256) + (1 + wordsFor w 32) + 4

private theorem mksStride_le {w : Nat} (hw : 16 ≤ w) : mksStride w ≤ 24 := by
  have := wordsFor_256_le hw; have := wordsFor_32_le hw; unfold mksStride; pm_omega

@[expose] def mksSnocCoreCode : RIs :=
  [.const u4 1, .const u3 0, .copy u1 regHp, .store u1 xD, .bin .add u2 u1 u4, .store u2 xF,
   .bin .add u2 u2 u4, .store u2 u1, .store xE u2, .bin .add xE u2 u4, .store xE u3,
   .bin .add regHp xE u4, .bin .add xP xP u4]

@[expose] def mksSnocCode (dst : Nat) : RIs :=
  loadHp0OffCode dst xD 29 ++ loadHp0OffCode dst xE 28 ++ loadHp0OffCode dst xP 27 ++
  mksSnocCoreCode ++ storeHp0OffCode dst xE 28 ++ storeHp0OffCode dst xP 27

@[expose] def mksInitCode (dst : Nat) : RIs :=
  cEpsAllocHdrCode ++ storeHp0OffCode dst u3 26 ++ storeHp0OffCode dst xE 27 ++
  storeHp0OffCode dst xD 28 ++ skipTagCheckCode

@[expose] def mksBodyCode (dst oB : Nat) : RIs :=
  ([.const u5 1, .bin .add xS xS u5] : RIs) ++ readSeedKeyCode (oB + 2) ++ storeHp0OffCode dst xF 29 ++
  readRawBlobCode 5 (oB + 120) ++ mksSnocCode dst ++ skipTagCheckCode

@[expose] def mksLoop (dst oL : Nat) : RIs :=
  .branch (.eq u3 u4) (oL + 253) :: mksBodyCode dst (oL + 1) ++ ([.jump oL] : RIs)

@[expose] def mksFinishCode (dst : Nat) : RIs :=
  ([.const u5 1, .bin .add xS xS u5] : RIs) ++ loadHp0OffCode dst xD 26 ++ loadHp0OffCode dst xE 27 ++ ([.store xD xE] : RIs)

@[expose] def readMksCode (dst o : Nat) : RIs :=
  mksInitCode dst ++ mksLoop dst (o + 53) ++ mksFinishCode dst

private def MksReadInv {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    (R : ReadCtx w) (h_in S0 : Nat) (mks : List MessageKeyGenerator) (m_in : Nat → Nat)
    (k : Nat) (c : RAMCfg numRegs) : Prop :=
  let j := mks.length - k
  k ≤ mks.length ∧ R.st (S0 + ((mks.take j).flatMap fun mk => true :: BitCodec.encode mk).length) c ∧
  c.data.regs regHp = h_in + 2 + j * mksStride w ∧ c.data.mem (R.hp0 + 26) = h_in ∧ c.data.mem (R.hp0 + 27) = j ∧
  c.data.regs u3 = (if k = 0 then 0 else 1) ∧ c.data.regs u4 = 0 ∧
  (∃ e_los cells tail_slot, c.data.mem (R.hp0 + 28) = tail_slot ∧
    TailListInv w (@sEnc (atomicSig ℓ Pt) _) (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (U32 (ℓ := ℓ) (Pt := Pt)))
      h_in h_in ((mks.take j).map evalMk) e_los cells tail_slot (h_in + 2 + j * mksStride w) c.data.mem) ∧
  (∀ x, x < h_in → x ≠ R.hp0 + 26 → x ≠ R.hp0 + 27 → x ≠ R.hp0 + 28 → x ≠ R.hp0 + 29 → c.data.mem x = m_in x)

@[expose] def rcWords (w : Nat) (rc : ReceiverChain) : Nat :=
  (1 + wordsFor w 256) + 23 + (2 + rc.messageKeys.length * mksStride w) + 6

private theorem rcWords_le {w : Nat} (hw : 16 ≤ w) (rc : ReceiverChain) :
    rcWords w rc ≤ 48 + 24 * rc.messageKeys.length := by
  have := wordsFor_256_le hw; have := Nat.mul_le_mul_left rc.messageKeys.length (mksStride_le hw)
  unfold rcWords; pm_omega

@[expose] def rcCheckTailCode : RIs := [.const u5 5, .bin .sub u5 u5 xD, .bin .mul u3 u3 u5, .const u4 0]
@[expose] def rcCheckCode (dst : Nat) : RIs := skipTagCheckCode ++ loadHp0OffCode dst xD 22 ++ rcCheckTailCode
@[expose] def rcInitCode (dst : Nat) : RIs :=
  cEpsAllocHdrCode ++ storeHp0OffCode dst u3 20 ++ storeHp0OffCode dst xE 22 ++
  storeHp0OffCode dst xD 23 ++ rcCheckCode dst

@[expose] def rcSnocCoreCode : RIs :=
  [.const u4 1, .copy u1 regHp, .store u1 xE, .bin .add u2 u1 u4, .store u2 xP,
   .bin .add u2 u2 u4, .store u2 xD, .bin .add u3 u2 u4, .store u3 u1, .bin .add u1 u3 u4, .store u1 u2,
   .store xF u1, .bin .add xF u1 u4, .const u3 0, .store xF u3, .bin .add regHp xF u4, .bin .add u5 u5 u4]

@[expose] def rcSnocCode (dst : Nat) : RIs :=
  loadHp0OffCode dst xD 24 ++ loadHp0OffCode dst xE 25 ++ loadHp0OffCode dst xP 26 ++
  loadHp0OffCode dst xF 23 ++ loadHp0OffCode dst u5 22 ++ rcSnocCoreCode ++
  storeHp0OffCode dst xF 23 ++ storeHp0OffCode dst u5 22

@[expose] def rcBodyCode (dst oB : Nat) : RIs :=
  ([.const u5 1, .bin .add xS xS u5] : RIs) ++ readRawToSpineCode 8 dst 24 (oB + 2) ++
  readCkOptCode dst (oB + 66) ++ readMksCode dst (oB + 236) ++ rcSnocCode dst ++ rcCheckCode dst

@[expose] def rcLoop (dst oL : Nat) : RIs :=
  .branch (.eq u3 u4) (oL + 670) :: rcBodyCode dst (oL + 1) ++ ([.jump oL] : RIs)

@[expose] def rcFinishCode (dst : Nat) : RIs :=
  loadHp0OffCode dst xD 20 ++ loadHp0OffCode dst xE 22 ++ ([.store xD xE] : RIs)

@[expose] def readRcsTake5Code (dst o : Nat) : RIs :=
  rcInitCode dst ++ rcLoop dst (o + 65) ++ rcFinishCode dst

private def RcReadInv {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    (R : ReadCtx w) (h_in S0 : Nat) (rcs5 : List ReceiverChain) (m_in : Nat → Nat)
    (k : Nat) (c : RAMCfg numRegs) : Prop :=
  let j := rcs5.length - k
  k ≤ rcs5.length ∧ R.st (S0 + ((rcs5.take j).flatMap fun rc => true :: BitCodec.encode rc).length) c ∧
  c.data.mem (R.hp0 + 20) = h_in ∧ c.data.mem (R.hp0 + 22) = j ∧
  (k = 0 → c.data.regs u3 = 0) ∧ (0 < k → 0 < c.data.regs u3) ∧ c.data.regs u4 = 0 ∧
  (∃ hp_cur e_los cells tail_slot, c.data.regs regHp = hp_cur ∧ hp_cur ≤ h_in + 2 + ((rcs5.take j).map (rcWords w)).sum ∧
    c.data.mem (R.hp0 + 23) = tail_slot ∧
    TailListInv w (@sEnc (atomicSig ℓ Pt) _) (drRecvChainT (ℓ := ℓ) (Pt := Pt)) (R.hp0 + 30) h_in
      ((rcs5.take j).map evalRecvChain) e_los cells tail_slot hp_cur c.data.mem) ∧
  StageMod R.hp0 20 h_in m_in c.data.mem

@[expose] def skipMkCtrCode : RIs := [.const u4 1, .const u5 5, .bin .shiftLeft u4 u4 u5, .bin .add xS xS u4]
@[expose] def skipMkBodyCode (oMB : Nat) : RIs :=
  ([.const u5 1, .bin .add xS xS u5] : RIs) ++ skipBytesTailCode (oMB + 2) ++ skipMkCtrCode ++ skipTagCheckCode
@[expose] def skipMkLoop (oML : Nat) : RIs := .branch (.eq u3 u4) (oML + 80) :: skipMkBodyCode (oML + 1) ++ ([.jump oML] : RIs)
@[expose] def skipMksCode (oM : Nat) : RIs := skipTagCheckCode ++ skipMkLoop (oM + 22) ++ ([.const u5 1, .bin .add xS xS u5] : RIs)
@[expose] def skipRcSrkCode : RIs := [.const u4 1, .const u5 8, .bin .shiftLeft u5 u4 u5, .bin .add u5 u5 u4, .bin .add xS xS u5]
@[expose] def skipRcCkRestCode : RIs := [.const u4 9, .const u5 5, .bin .shiftLeft u4 u4 u5, .bin .mul u4 u4 u3, .bin .add xS xS u4]
@[expose] def skipRcBodyCode (oRB : Nat) : RIs :=
  skipRcSrkCode ++ readBitCode ++ skipRcCkRestCode ++ skipMksCode (oRB + 32) ++ skipTagCheckCode
@[expose] def skipRcLoop (oRL : Nat) : RIs := .branch (.eq u3 u4) (oRL + 160) :: skipRcBodyCode (oRL + 1) ++ ([.jump oRL] : RIs)
@[expose] def skipRcTailCode (o : Nat) : RIs := skipTagCheckCode ++ skipRcLoop (o + 22) ++ ([.const u5 1, .bin .add xS xS u5] : RIs)
@[expose] def readRcsStageCode (dst o : Nat) : RIs := readRcsTake5Code dst o ++ skipRcTailCode (o + 752)

@[simp] theorem ckAllocCode_length : ckAllocCode.length = 8 := rfl
@[simp] theorem ckSomeBuildCode_length (dst oS : Nat) : (ckSomeBuildCode dst oS).length = 136 := by
  clen ckSomeBuildCode [readRawToSpineCode_length, readRawBlobCode_length, loadHp0OffCode_length, ckAllocCode_length]
@[simp] theorem readCkOptCode_length (dst o : Nat) : (readCkOptCode dst o).length = 170 := by
  clen readCkOptCode [readBitCode_length, ckSomeBuildCode_length, storeHp0OffCode_length]
@[simp] theorem mksSnocCoreCode_length : mksSnocCoreCode.length = 13 := rfl
@[simp] theorem mksSnocCode_length (dst : Nat) : (mksSnocCode dst).length = 53 := by
  clen mksSnocCode [loadHp0OffCode_length, mksSnocCoreCode_length, storeHp0OffCode_length]
@[simp] theorem mksInitCode_length (dst : Nat) : (mksInitCode dst).length = 53 := by
  clen mksInitCode [cEpsAllocHdrCode_length, storeHp0OffCode_length, skipTagCheckCode_length]
@[simp] theorem mksBodyCode_length (dst oB : Nat) : (mksBodyCode dst oB).length = 251 := by
  clen mksBodyCode [readSeedKeyCode_length, storeHp0OffCode_length, readRawBlobCode_length, mksSnocCode_length, skipTagCheckCode_length]
@[simp] theorem mksLoop_length (dst oL : Nat) : (mksLoop dst oL).length = 253 := by clen mksLoop [mksBodyCode_length]
@[simp] theorem mksFinishCode_length (dst : Nat) : (mksFinishCode dst).length = 19 := by clen mksFinishCode [loadHp0OffCode_length]
@[simp] theorem readMksCode_length (dst o : Nat) : (readMksCode dst o).length = 325 := by
  clen readMksCode [mksInitCode_length, mksLoop_length, mksFinishCode_length]
@[simp] theorem rcCheckTailCode_length : rcCheckTailCode.length = 4 := rfl
@[simp] theorem rcCheckCode_length (dst : Nat) : (rcCheckCode dst).length = 34 := by
  clen rcCheckCode [skipTagCheckCode_length, loadHp0OffCode_length, rcCheckTailCode_length]
@[simp] theorem rcInitCode_length (dst : Nat) : (rcInitCode dst).length = 65 := by
  clen rcInitCode [cEpsAllocHdrCode_length, storeHp0OffCode_length, rcCheckCode_length]
@[simp] theorem rcSnocCoreCode_length : rcSnocCoreCode.length = 17 := rfl
@[simp] theorem rcSnocCode_length (dst : Nat) : (rcSnocCode dst).length = 73 := by
  clen rcSnocCode [loadHp0OffCode_length, rcSnocCoreCode_length, storeHp0OffCode_length]
@[simp] theorem rcBodyCode_length (dst oB : Nat) : (rcBodyCode dst oB).length = 668 := by
  clen rcBodyCode [readRawToSpineCode_length, readCkOptCode_length, readMksCode_length, rcSnocCode_length, rcCheckCode_length]
@[simp] theorem rcLoop_length (dst oL : Nat) : (rcLoop dst oL).length = 670 := by clen rcLoop [rcBodyCode_length]
@[simp] theorem rcFinishCode_length (dst : Nat) : (rcFinishCode dst).length = 17 := by clen rcFinishCode [loadHp0OffCode_length]
@[simp] theorem readRcsTake5Code_length (dst o : Nat) : (readRcsTake5Code dst o).length = 752 := by
  clen readRcsTake5Code [rcInitCode_length, rcLoop_length, rcFinishCode_length]
@[simp] theorem skipMkCtrCode_length : skipMkCtrCode.length = 4 := rfl
@[simp] theorem skipMkBodyCode_length (oMB : Nat) : (skipMkBodyCode oMB).length = 78 := by
  clen skipMkBodyCode [skipBytesTailCode_length, skipMkCtrCode_length, skipTagCheckCode_length]
@[simp] theorem skipMkLoop_length (oML : Nat) : (skipMkLoop oML).length = 80 := by clen skipMkLoop [skipMkBodyCode_length]
@[simp] theorem skipMksCode_length (oM : Nat) : (skipMksCode oM).length = 104 := by
  clen skipMksCode [skipTagCheckCode_length, skipMkLoop_length]
@[simp] theorem skipRcSrkCode_length : skipRcSrkCode.length = 5 := rfl
@[simp] theorem skipRcCkRestCode_length : skipRcCkRestCode.length = 5 := rfl
@[simp] theorem skipRcBodyCode_length (oRB : Nat) : (skipRcBodyCode oRB).length = 158 := by
  clen skipRcBodyCode [skipRcSrkCode_length, readBitCode_length, skipRcCkRestCode_length, skipMksCode_length, skipTagCheckCode_length]
@[simp] theorem skipRcLoop_length (oRL : Nat) : (skipRcLoop oRL).length = 160 := by clen skipRcLoop [skipRcBodyCode_length]
@[simp] theorem skipRcTailCode_length (o : Nat) : (skipRcTailCode o).length = 184 := by
  clen skipRcTailCode [skipTagCheckCode_length, skipRcLoop_length]
@[simp] theorem readRcsStageCode_length (dst o : Nat) : (readRcsStageCode dst o).length = 936 := by
  clen readRcsStageCode [readRcsTake5Code_length, skipRcTailCode_length]

private theorem ckAlloc_detTB {o : Nat} (R : ReadCtx w) (hb : BlockAt p o ckAllocCode)
    (S h2 h_in h1 : Nat) (hfh : Fits w (h2 + 3)) (hB2 : h2 + 2 < R.B0) :
    RDet R o 8
      (fun c => R.st S c ∧ c.data.regs regHp = h2 ∧ c.data.regs xD = h_in ∧ c.data.regs xF = h1)
      (fun c c' => R.st S c' ∧ c'.data.regs regHp = h2 + 3 ∧ c'.data.regs u3 = h2 + 2 ∧
        c'.data.mem h2 = h_in ∧ c'.data.mem (h2 + 1) = h1 ∧ c'.data.mem (h2 + 2) = h2 ∧
        ∀ x < h2, c'.data.mem x = c.data.mem x) 8 := by
  have hw := R.hw
  det_intro c => ⟨hR, hH, hD, hF⟩
  have hhp_le := hH ▸ hR.hp
  sp_end hb [ckAllocCode] [hH, hD, hF] => c' hq hr hm
  csym_eval [hH, hD, hF] at hm
  have hH' : c'.data.regs regHp = h2 + 3 := by csym_reg hr [hH]
  have m_lt : ∀ x < h2, c'.data.mem x = c.data.mem x := fun x hx => by rw [hm]; pm_upd_fast
  exact ⟨readSt_sym hR hq hr (by rw [hH', hH]; pm_omega) ((csym_reg_keep hr xS).trans hR.s) (fun x hx => m_lt x (by pm_omega)),
    hH', by csym_reg hr [hH], by clear * - hm; rw [hm]; pm_upd_fast, by clear * - hm; rw [hm]; pm_upd_fast,
    by rw [hm, Function.update_self], m_lt⟩

private theorem ckSomeBuild_detTB {ℓ : Nat} {Pt : Type} [BitCodec Pt] {o : Nat} (R : ReadCtx w)
    (hp_lim : Nat) (hbSome : BlockAt p (o + 24) (ckSomeBuildCode R.dst (o + 24))) (S0 h_in : Nat) (ck : ChainKey)
    (hh_lim : h_in ≤ hp_lim) (hseg : SegAt R.bs_all (S0 + 1) (BitCodec.encode ck))
    (hfh : Fits w (hp_lim + 24)) (hB : hp_lim + 24 < R.B0) :
    RDet R (o + 24) 136 (fun c => R.st (S0 + 1) c ∧ c.data.regs regHp = h_in)
      (fun c c' => R.st (S0 + 1 + (BitCodec.encode ck).length) c' ∧ h_in ≤ c'.data.regs regHp ∧
        c'.data.regs regHp ≤ h_in + 23 ∧
        RRepr w h_in (c'.data.regs regHp) c'.data.mem
          (.opt (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (U32 (ℓ := ℓ) (Pt := Pt)))) (some (evalChainKey ck)) (c'.data.regs u3) ∧
        ∀ x < h_in, x ≠ R.hp0 + 25 → x ≠ R.hp0 + 29 → c'.data.mem x = c.data.mem x) 1576 := by
  have hw := R.hw; have hwf32 := wordsFor_32_le hw; have hwf256 := wordsFor_256_le hw
  have hl1 := encode_bv_length ck.key; have hl2 := encode_bv_length ck.index
  have hseg2 : SegAt R.bs_all (S0 + 1) (BitCodec.encode ck.key ++ BitCodec.encode ck.index) := hseg
  have hlen_ck : (BitCodec.encode ck).length = 288 := by
    change (BitCodec.encode ck.key ++ BitCodec.encode ck.index).length = 288; rw [List.length_append, hl1, hl2]
  let h1 := h_in + (1 + wordsFor w 256); let h2 := h1 + (1 + wordsFor w 32)
  have h1_lt : h_in < h1 := by dsimp only [h1]; pm_omega
  have h2_lt : h1 < h2 := by dsimp only [h2]; pm_omega
  have h2_le : h2 + 3 ≤ h_in + 23 := by dsimp only [h2, h1]; pm_omega
  det_split hbSome [ckSomeBuildCode] => [hbK, hbIdx, hbLd, hbAl]
  det_intro s => ⟨hRs, hHs⟩
  have hhp_s := hHs ▸ hRs.hp
  tb_step (readRaw256ToSlot (ℓ := ℓ) (Pt := Pt) R h_in .bv256 ck.key hbK (S0 + 1) hl1 hseg2.left
      (fits_mono hfh (by pm_omega)) (by pm_omega)) ⟨hRs, hHs⟩ => s1 ⟨hR1, hH1, hm29_1, hRepr1, hk1⟩
  tb_step (readRawBlob_detTB R hbIdx h1 (S0 + 257) 4 (BitCodec.encode ck.index) (by pm_omega) (by decide)
      (by pm_omega) hl2 (hseg2.right.of_pos (by rw [hl1] : S0 + 1 + (BitCodec.encode ck.key).length = S0 + 257))
      (fits_mono hfh (by simp only [h1, Nat.reduceMul]; pm_omega)) (by simp only [h1, Nat.reduceMul]; pm_omega))
    ⟨by simpa only [Nat.add_assoc] using hR1, hH1⟩ => s2 ⟨hR2, hH2, hxF2, hbl2, hag2⟩
  have hH2' : s2.data.regs regHp = h2 := by dsimp only [h2]; simp only [Nat.reduceMul] at hH2; pm_omega
  tb_step (loadHp0Off_detTB (off := 29) R xD hbLd (S0 + 289))
    (by simpa only [show S0 + 257 + 8 * 4 = S0 + 289 by pm_omega] using hR2) => s3 ⟨hR3, hm3, hH3, hD3, hk3⟩
  have hH3' : s3.data.regs regHp = h2 := hH3.trans hH2'
  have hD3' : s3.data.regs xD = h_in := by rw [hD3, hag2 (R.hp0 + 29) (Nat.zero_le _) (by pm_omega), hm29_1]
  have hF3 : s3.data.regs xF = h1 := (hk3 xF (by decide) (by decide)).trans hxF2
  tb_end (ckAlloc_detTB R hbAl (S0 + 289) h2 h_in h1 (fits_mono hfh (by pm_omega)) (by pm_omega))
    ⟨hR3, hH3', hD3', hF3⟩ => s4 ⟨hR4, hH4, hu3_4, m0', m1', m2', m_lt⟩
  have hR2 : RRepr (ℓ := ℓ) (Pt := Pt) w h_in h2 s2.data.mem (.base .u32) ck.index h1 :=
    rBlob (hH2' ▸ hbl2) rfl (by pm_omega) (hl2 ▸ fits_two_pow_le hw (by decide)) (by pm_omega) le_rfl
  refine ⟨by simpa only [hlen_ck, Nat.add_assoc] using hR4, by pm_omega, by pm_omega, ?_,
    fun x hx _ h29 => by rw [m_lt x (by pm_omega), hm3, hag2 x (Nat.zero_le _) (by pm_omega), hk1 x hx h29]⟩
  rw [hH4, hu3_4]
  exact ⟨by pm_omega, by pm_omega, by pm_omega, by
    rw [m2']
    exact ⟨by pm_omega, by pm_omega, by pm_omega,
      by rw [m0']; exact rLift hRepr1 le_rfl (by pm_omega) (fun x _ hx2 => by rw [m_lt x (by pm_omega), hm3, hag2 x (Nat.zero_le _) hx2]),
      by rw [m1']; exact rLift hR2 le_rfl (by pm_omega) (fun x _ hx2 => (m_lt x hx2).trans (congrFun hm3 x))⟩⟩

private theorem readCkOpt_detTB {ℓ : Nat} {Pt : Type} [BitCodec Pt] {o : Nat} (R : ReadCtx w)
    (hp_lim : Nat) (hb : BlockAt p o (readCkOptCode R.dst o)) (S0 : Nat) (ck? : Option ChainKey)
    (hseg : SegAt R.bs_all S0 (BitCodec.encode ck?)) (hfh : Fits w (hp_lim + 24)) (hB : hp_lim + 24 < R.B0) :
    RDet R o 170 (fun c => R.st S0 c ∧ c.data.regs regHp ≤ hp_lim)
      (fun c c' => R.st (S0 + (BitCodec.encode ck?).length) c' ∧ c.data.regs regHp ≤ c'.data.regs regHp ∧
        c'.data.regs regHp ≤ c.data.regs regHp + 23 ∧
        RRepr w (c.data.regs regHp) (c'.data.regs regHp) c'.data.mem
          (.opt (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (U32 (ℓ := ℓ) (Pt := Pt)))) (ck?.map evalChainKey) (c'.data.mem (R.hp0 + 25)) ∧
        ∀ x, x < c.data.regs regHp → x ≠ R.hp0 + 25 → x ≠ R.hp0 + 29 → c'.data.mem x = c.data.mem x) 1610 := by
  unfold readCkOptCode at hb
  exact readOptStage_detTB (ℓ := ℓ) (Pt := Pt) R hp_lim 136 25 23 1576 1610
    (ckSomeBuildCode R.dst (o + 24)) (ckSomeBuildCode_length _ _) hb S0 ck? (by pm_omega) (by pm_omega) hseg
    (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (U32 (ℓ := ℓ) (Pt := Pt))) evalChainKey
    id (fun _ hh => by dsimp only [id]; pm_omega) (fun h_in m_in m => ∀ x < h_in, x ≠ R.hp0 + 25 → x ≠ R.hp0 + 29 → m x = m_in x)
    (fun _ _ _ _ _ hF x hx h25 h29 => by rw [Function.update_of_ne h25]; exact hF x hx h25 h29)
    (fun _ _ _ _ _ _ => rfl) fun ck h_in hh_lim _ hbSome hseg_ck =>
      ckSomeBuild_detTB R hp_lim hbSome S0 h_in ck hh_lim hseg_ck hfh hB

private theorem mksSnoc_detTB {o : Nat} (R : ReadCtx w) (hb : BlockAt p o (mksSnocCode R.dst))
    (S h2 h0 h1 ts j : Nat) (hfh : Fits w (h2 + 4)) (hfj : Fits w (j + 1))
    (hB2 : h2 + 3 < R.B0) (hB3 : ts < R.B0) (hts : R.hp0 + 30 ≤ ts) (hts_lt : ts < h2) :
    RDet R o 53
      (fun c => R.st S c ∧ c.data.regs regHp = h2 ∧ c.data.regs xF = h1 ∧
        c.data.mem (R.hp0 + 29) = h0 ∧ c.data.mem (R.hp0 + 28) = ts ∧ c.data.mem (R.hp0 + 27) = j)
      (fun c c' => R.st S c' ∧ c'.data.regs regHp = h2 + 4 ∧
        c'.data.mem h2 = h0 ∧ c'.data.mem (h2 + 1) = h1 ∧ c'.data.mem (h2 + 2) = h2 ∧
        c'.data.mem ts = h2 + 2 ∧ c'.data.mem (R.hp0 + 28) = h2 + 3 ∧ c'.data.mem (R.hp0 + 27) = j + 1 ∧
        ∀ x < h2, x ≠ ts → x ≠ R.hp0 + 28 → x ≠ R.hp0 + 27 → c'.data.mem x = c.data.mem x) 53 := by
  have hw := R.hw
  have hb' : BlockAt p o ((loadHp0OffCode R.dst xD 29 ++ loadHp0OffCode R.dst xE 28 ++ loadHp0OffCode R.dst xP 27) ++
      mksSnocCoreCode ++ (storeHp0OffCode R.dst xE 28 ++ storeHp0OffCode R.dst xP 27)) := by
    unfold mksSnocCode at hb; simpa only [List.append_assoc] using hb
  have hbLd := hb'.left.left
  have hbCore : BlockAt p (o + 24) mksSnocCoreCode := by
    simpa only [List.length_append, loadHp0OffCode_length] using hb'.left.right
  have hbSt : BlockAt p (o + 37) (storeHp0OffCode R.dst xE 28 ++ storeHp0OffCode R.dst xP 27) := by
    simpa only [List.length_append, loadHp0OffCode_length, mksSnocCoreCode_length] using hb'.right
  det_intro c => ⟨hR0, hH0, hF0, hm29, hm28, hm27⟩
  have hhp_le := hH0 ▸ hR0.hp
  tb_step (load3Hp0_detTB R xD xE xP hbLd S) hR0 => c2 ⟨hR2, hm2, hH2, hD2, hE2, hP2, hk2⟩
  have hH2' := hH2.trans hH0; have hD2' := hD2.trans hm29; have hE2' := hE2.trans hm28; have hP2' := hP2.trans hm27
  have hF2 := (hk2 xF (by decide) (by decide) (by decide) (by decide)).trans hF0
  sp_step 13 hbCore [mksSnocCoreCode] [hH2', hD2', hF2, hE2', hP2'] => c3 hq3 hr3 hm3
  csym_eval [hH2', hD2', hF2, hE2', hm2] at hm3
  have hH3 : c3.data.regs regHp = h2 + 4 := by csym_reg hr3 [hH2']
  have hE3 : c3.data.regs xE = h2 + 3 := by csym_reg hr3 [hH2']
  have hP3 : c3.data.regs xP = j + 1 := by csym_reg hr3 [hP2']
  tb_end (store2Hp0_detTB (off1 := 28) (off2 := 27) R xE xP hbSt S)
    (readSt_sym hR2 hq3 hr3 (by rw [hH3, hH2']; pm_omega) ((csym_reg_keep hr3 xS).trans hR2.s)
      (fun x hx => by clear * - hx hhp_le hts hm3 hm2; rw [hm3]; pm_upd_fast; exact (congrFun hm2 x).symm)) => c4 ⟨hR4, hm4, hH4, _⟩
  have hm_all := hm4.trans (by rw [hm3, hE3, hP3])
  clear * - hR4 hH4 hH3 hm_all hhp_le hts hts_lt
  refine ⟨hR4, hH4.trans hH3, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx h1' h2' h3' => ?_⟩ <;> (rw [hm_all]; pm_upd_fast)

private theorem mksRead2_detTB {ℓ : Nat} {Pt : Type} [BitCodec Pt] {oB : Nat} (R : ReadCtx w)
    (hb : BlockAt p oB (((([.const u5 1, .bin .add xS xS u5] : RIs) ++ readSeedKeyCode (oB + 2)) ++
        storeHp0OffCode R.dst xF 29) ++ readRawBlobCode 5 (oB + 120)))
    (h_in S0 Pj h0 : Nat) (mkj : MessageKeyGenerator) (hh_in : R.hp0 + 30 ≤ h_in) (hh0_ge : h_in + 2 ≤ h0)
    (hseg : SegAt R.bs_all (S0 + Pj + 1) (BitCodec.encode mkj))
    (hfh : Fits w (h0 + mksStride w + 2)) (hB : h0 + mksStride w + 2 < R.B0) :
    let h1 := h0 + (1 + wordsFor w 256); let h2 := h1 + (1 + wordsFor w 32)
    RDet R oB 176 (fun s => R.st (S0 + Pj) s ∧ s.data.regs regHp = h0)
      (fun s s4 => R.st (S0 + Pj + 1 + (BitCodec.encode mkj).length) s4 ∧
        s4.data.regs regHp = h2 ∧ s4.data.regs xF = h1 ∧ s4.data.mem (R.hp0 + 29) = h0 ∧
        RRepr (ℓ := ℓ) (Pt := Pt) w h0 h2 s4.data.mem (.base .bv256) (bytesToKey32 mkj.seed) h0 ∧
        RRepr (ℓ := ℓ) (Pt := Pt) w h0 h2 s4.data.mem (.base .u32) mkj.counter h1 ∧
        ∀ x < h0, x ≠ R.hp0 + 29 → s4.data.mem x = s.data.mem x) (1675 + 26 * mkj.seed.length) := by
  have hw := R.hw; have hlen_seed := encode_bytes_len mkj.seed; have hlen_ctr := encode_bv_length mkj.counter
  have hseg2 : SegAt R.bs_all (S0 + Pj + 1) (BitCodec.encode mkj.seed ++ BitCodec.encode mkj.counter) := hseg
  have hlen_mkj : (BitCodec.encode mkj).length = 9 * mkj.seed.length + 33 := by
    change (BitCodec.encode mkj.seed ++ BitCodec.encode mkj.counter).length = _; rw [List.length_append, hlen_seed, hlen_ctr]
  have hS_mk := hseg.hle; det_split hb => [hbS1, hbSeed, hbSt, hbCtr]; intro h1 h2
  have hstride : h2 + 4 = h0 + mksStride w := by dsimp only [h2, h1, mksStride]; pm_omega
  have h0_lt_h1 : h0 < h1 := by dsimp only [h1]; pm_omega
  have h1_lt_h2 : h1 < h2 := by dsimp only [h2]; pm_omega
  det_intro s => ⟨hRs, hHs⟩
  tb_step (stepS1_detTB R hbS1 (S0 + Pj) (by pm_omega)) hRs => s1 ⟨hRs1, hms1, hH1s⟩
  have hH1 : s1.data.regs regHp = h0 := hH1s.trans hHs
  tb_step (readSeedKey_detTB R hbSeed h0 (S0 + Pj + 1) mkj.seed hseg2.left (by pm_omega)
      (fits_mono hfh (by pm_omega)) (by pm_omega)) ⟨hRs1, hH1⟩ => s2 ⟨hR2, hH2, hxF2, hbl2, hag2⟩
  have hH2' : s2.data.regs regHp = h1 := by dsimp only [h1]; pm_omega
  tb_step (storeHp0Off_detTB (off := 29) R xF hbSt (S0 + Pj + 1 + 9 * mkj.seed.length + 1)) hR2 => s3 ⟨hR3, hm3, hH3, _⟩
  tb_end (readRawBlob_detTB R hbCtr h1 (S0 + Pj + 1 + 9 * mkj.seed.length + 1) 4 (BitCodec.encode mkj.counter)
      (by pm_omega) (by decide) (by pm_omega) hlen_ctr (hseg2.right.of_pos (by rw [hlen_seed]; pm_omega))
      (fits_mono hfh (by simp only [Nat.reduceMul]; pm_omega)) (by simp only [Nat.reduceMul]; pm_omega))
    ⟨hR3, hH3.trans hH2'⟩ => s4 ⟨hR4, hH4, hxF4, hbl4, hag4⟩
  have hH4' : s4.data.regs regHp = h2 := by dsimp only [h2]; simp only [Nat.reduceMul] at hH4; pm_omega
  clear hb hbS1 hbSeed hbSt hbCtr hRs hRs1 hR2 hR3 hH1 hH2 hH3 hH4
  refine ⟨by simpa only [show S0 + Pj + 1 + 9 * mkj.seed.length + 1 + 8 * 4 = S0 + Pj + 1 + (BitCodec.encode mkj).length by pm_omega] using hR4,
    hH4', hxF4, by rw [hag4 (R.hp0 + 29) (Nat.zero_le _) (by pm_omega), hm3, Function.update_self, hxF2],
    rLift (rBlob (hH2' ▸ hbl2) rfl (by pm_omega) (encode_bv_length _ ▸ fits_two_pow_le hw (by decide)) le_rfl le_rfl)
      le_rfl (by pm_omega) (fun x _ hx2 => by rw [hag4 x (Nat.zero_le _) hx2, hm3, Function.update_of_ne (by pm_omega)]),
    rBlob (hH4' ▸ hbl4) rfl (by pm_omega) (hlen_ctr ▸ fits_two_pow_le hw (by decide)) (by pm_omega) le_rfl,
    fun x hx h29 => by rw [hag4 x (Nat.zero_le _) (by pm_omega), hm3, Function.update_of_ne h29, hag2 x (Nat.zero_le _) hx, hms1]⟩

private theorem mksBody_detTB {ℓ : Nat} {Pt : Type} [BitCodec Pt] {oB : Nat} (R : ReadCtx w)
    (hbBody : BlockAt p oB (mksBodyCode R.dst oB)) (h_in S0 k : Nat) (mks : List MessageKeyGenerator)
    (m_in : Nat → Nat) (hh_in : R.hp0 + 30 ≤ h_in) (hk : k + 1 ≤ mks.length) (hf_len : Fits w mks.length)
    (hseg' : SegAt R.bs_all S0 ((mks.flatMap fun mk => true :: BitCodec.encode mk) ++ [false]))
    (hfh : Fits w (h_in + 2 + mks.length * mksStride w + 2)) (hB : h_in + 2 + mks.length * mksStride w + 2 < R.B0) :
    RDet R oB 251
      (MksReadInv (ℓ := ℓ) (Pt := Pt) R h_in S0 mks m_in (k + 1))
      (fun _ c' => MksReadInv (ℓ := ℓ) (Pt := Pt) R h_in S0 mks m_in k c')
      (1750 + 26 * (mks[mks.length - (k + 1)]'(by pm_omega)).seed.length) := by
  unfold mksBodyCode at hbBody
  set j := mks.length - (k + 1)
  have hj_lt : j < mks.length := by pm_omega
  set mkj := mks[j]'hj_lt
  let Pj := ((mks.take j).flatMap fun mk => true :: BitCodec.encode mk).length
  let Pj1 := ((mks.take (j + 1)).flatMap fun mk => true :: BitCodec.encode mk).length
  have hPj1_eq : Pj1 = Pj + 1 + (BitCodec.encode mkj).length := flatMap_take_succ BitCodec.encode mks hj_lt
  obtain ⟨hSPj1_lt, hSPj1_bit⟩ := hseg'.list_tag BitCodec.encode (j + 1) (by pm_omega)
  have hstride_le : (j + 1) * mksStride w ≤ mks.length * mksStride w := Nat.mul_le_mul_right _ (by pm_omega)
  let h0 := h_in + 2 + j * mksStride w; let h1 := h0 + (1 + wordsFor w 256); let h2 := h1 + (1 + wordsFor w 32)
  have hh2_eq : h2 + 4 = h_in + 2 + (j + 1) * mksStride w := by dsimp only [h2, h1, h0, mksStride]; rw [Nat.add_mul, Nat.one_mul]; pm_omega
  have h0_ge : h_in + 2 ≤ h0 := by dsimp only [h0]; pm_omega
  have h0_lt_h1 : h0 < h1 := by dsimp only [h1]; pm_omega
  have h1_lt_h2 : h1 < h2 := by dsimp only [h2]; pm_omega
  have hh0_stride : h0 + mksStride w = h_in + 2 + (j + 1) * mksStride w := by dsimp only [h0]; rw [Nat.add_mul, Nat.one_mul]; pm_omega
  det_intro s => ⟨_, hRs, hHs, hm26, hm27, _, _, ⟨e_los, cells, ts, hm28, hInv⟩, hmod⟩
  have hts_lt := tailListInv_tail_lt hInv; have hts_ge : R.hp0 + 30 ≤ ts := by have := hInv.hhb; pm_omega
  have hts_lt_h0 : ts < h0 := by dsimp only [h0, j]; pm_omega
  tb_step (mksRead2_detTB (ℓ := ℓ) (Pt := Pt) R hbBody.left.left h_in S0 Pj h0 mkj hh_in h0_ge
      (hseg'.list_elem BitCodec.encode hj_lt) (fits_mono hfh (by pm_omega)) (by pm_omega))
    ⟨hRs, hHs⟩ => s4 ⟨hR4, hH4', hxF4, hm29_4, hR_sd4, hR_ct4, hk4⟩
  tb_step (mksSnoc_detTB R
      (by simpa only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, readSeedKeyCode_length, storeHp0OffCode_length, readRawBlobCode_length, Nat.add_assoc] using hbBody.left.right)
      (S0 + Pj1) h2 h0 h1 ts j (fits_mono hfh (by pm_omega)) (fits_mono hf_len (by pm_omega)) (by pm_omega) (by pm_omega) hts_ge (by pm_omega))
    ⟨by simpa only [hPj1_eq, Nat.add_assoc] using hR4, hH4', hxF4, hm29_4,
     (hk4 (R.hp0 + 28) (by pm_omega) (by pm_omega)).trans hm28, (hk4 (R.hp0 + 27) (by pm_omega) (by pm_omega)).trans hm27⟩
    => s5 ⟨hR5, hH5, hm5_h2, hm5_h2_1, hm5_h2_2, hm5_ts, hm5_28, hm5_27, hmem5⟩
  tb_end (skipTagCheck_detTB R
      (by simpa only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, readSeedKeyCode_length, storeHp0OffCode_length, readRawBlobCode_length, mksSnocCode_length, Nat.add_assoc] using hbBody.right)
      (S0 + Pj1) hSPj1_lt) hR5 => s6 ⟨hR6, hm6, hu3_6, hu4_6, hk6⟩
  have hH6 := (hk6 regHp (by decide)).trans hH5
  have hm_lt : ∀ x < h2, x ≠ ts → x ≠ R.hp0 + 28 → x ≠ R.hp0 + 27 → s6.data.mem x = s4.data.mem x :=
    fun x hx h1' h2' h3' => (congrFun hm6 x).trans (hmem5 x hx h1' h2' h3')
  clear hbBody hRs hR4 hR5 hHs hH4' hH5 hxF4 hm29_4 hm27 hm28 hmem5 hk6 hfh hB hf_len hseg' hstride_le hh0_stride hPj1_eq
  have hag_s0 : ∀ x, h_in ≤ x → x < h0 → x ≠ ts → s6.data.mem x = s.data.mem x := fun x hx1 hx2 hne => by
    rw [hm_lt x (by pm_omega) hne (by pm_omega) (by pm_omega), hk4 x hx2 (by pm_omega)]
  have hR_mk : RRepr (ℓ := ℓ) (Pt := Pt) w h0 (h2 + 2) s6.data.mem (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (U32 (ℓ := ℓ) (Pt := Pt))) (evalMk mkj) h2 :=
    ⟨by pm_omega, by pm_omega, by pm_omega,
     by rw [(congrFun hm6 h2).trans hm5_h2]; exact rLift hR_sd4 le_rfl (by pm_omega) (fun x _ hx2 => hm_lt x hx2 (by pm_omega) (by pm_omega) (by pm_omega)),
     by rw [(congrFun hm6 (h2 + 1)).trans hm5_h2_1]; exact rLift hR_ct4 le_rfl (by pm_omega) (fun x _ hx2 => hm_lt x hx2 (by pm_omega) (by pm_omega) (by pm_omega))⟩
  have hInv_snoc := tailListInv_snoc_mem hInv (hp1 := h2 + 2)
    (show h_in + 2 + (mks.length - (k + 1)) * mksStride w ≤ h2 + 2 by change h0 ≤ h2 + 2; pm_omega) hag_s0 hR_mk (hm6 ▸ hm5_h2_2) (hm6 ▸ hm5_ts)
  rw [show [evalMk mkj] = List.map evalMk [mkj] from rfl, ← List.map_append, ← take_succ_eq mks hj_lt] at hInv_snoc
  have hj1 : mks.length - k = j + 1 := by pm_omega
  exact ⟨by pm_omega, by simpa only [hj1] using hR6, by rw [hH6, hh2_eq, hj1],
    by rw [hm_lt (R.hp0 + 26) (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega), hk4 (R.hp0 + 26) (by pm_omega) (by pm_omega), hm26],
    by rw [hm6, hm5_27]; pm_omega, by rw [hu3_6, hSPj1_bit]; exact tag_decide_eq (by pm_omega), hu4_6,
    ⟨e_los ++ [h0], cells ++ [h2 + 2], h2 + 3, hm6 ▸ hm5_28, by simpa only [hj1, ← hh2_eq] using hInv_snoc⟩,
    fun x hx h26 h27 h28 h29 => by rw [hm_lt x (by pm_omega) (by pm_omega) h28 h27, hk4 x (by pm_omega) h29]; exact hmod x hx h26 h27 h28 h29⟩

private theorem readMks_detTB {ℓ : Nat} {Pt : Type} [BitCodec Pt] {o : Nat} (R : ReadCtx w)
    (hb : BlockAt p o (readMksCode R.dst o)) (h_in S0 : Nat) (mks : List MessageKeyGenerator) (hf_len : Fits w mks.length)
    (hseg : SegAt R.bs_all S0 (BitCodec.encode mks))
    (hfh : Fits w (h_in + 2 + mks.length * mksStride w + 2)) (hB : h_in + 2 + mks.length * mksStride w + 2 < R.B0) :
    RDet R o 325 (fun c => R.st S0 c ∧ c.data.regs regHp = h_in)
      (fun c c' => R.st (S0 + (BitCodec.encode mks).length) c' ∧ c'.data.regs regHp = h_in + 2 + mks.length * mksStride w ∧
        RRepr w h_in (c'.data.regs regHp) c'.data.mem
          (.list (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (U32 (ℓ := ℓ) (Pt := Pt)))) (mks.map evalMk) (c'.data.mem (R.hp0 + 26)) ∧
        ∀ x < h_in, (x < R.hp0 + 26 ∨ R.hp0 + 30 ≤ x) → c'.data.mem x = c.data.mem x)
      (75 + (mks.map fun mk => 1800 + 26 * mk.seed.length).sum) := by
  have hseg' := hseg.of_eq (encodeList_eq_flatMap mks)
  det_split hb [readMksCode] => [hbInit, hbL0, hbFin]
  have hbL : BlockAt p (o + 53) (whileBlk (.eq u3 u4) (mksBodyCode R.dst (o + 54)) (o + 53)) := by
    simpa only [mksLoop, whileBlk, mksBodyCode_length, List.cons_append, Nat.add_assoc, Nat.reduceAdd] using hbL0
  have hCore := tailListReadTag_detTB (spec := spec) (M := M) (ℓ := ℓ) (Pt := Pt) (sH := 26) (sC := 27) (sT := 28) (lB := 251) R
    (mksBodyCode R.dst (o + 54)) (mksBodyCode_length _ _) hbInit hbL hbFin S0 (mksStride w) mks
    (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (U32 (ℓ := ℓ) (Pt := Pt))) evalMk id
    (fun h m0 m => ∀ x < h, x ≠ R.hp0 + 26 → x ≠ R.hp0 + 27 → x ≠ R.hp0 + 28 → x ≠ R.hp0 + 29 → m x = m0 x)
    (by pm_omega) (by pm_omega) (by pm_omega) hf_len hseg
    (fun mk => 1750 + 26 * mk.seed.length) (fun mk => 1800 + 26 * mk.seed.length) (fun _ => by pm_omega)
    (fun c => R.st S0 c ∧ c.data.regs regHp = h_in)
    (fun c h => ⟨h.1, h.2.symm ▸ fits_mono hfh (by pm_omega), by have := h.2; pm_omega, le_rfl⟩)
    (fun c c2 _ hm2 x hx h26 h27 h28 _ => hm2 x hx h26 h27 h28)
    (fun h m0 m3 hmod x hx h26 h27 h28 h29 => by rw [Function.update_of_ne (by pm_omega)]; exact hmod x hx h26 h27 h28 h29)
    fun c hc k hk hbBody s hs => by
      rcases hc with ⟨hR0, hH0⟩
      cases hH0
      exact tb_apply (mksBody_detTB (spec := spec) (M := M) R hbBody (c.data.regs regHp) S0 k mks c.data.mem hR0.hp hk hf_len hseg' hfh hB) hs
  det_intro c => ⟨hR0, hH0⟩
  tb_end hCore ⟨hR0, hH0⟩ => _ ⟨hR, hH, hRp, hM⟩
  exact ⟨hR, hH0 ▸ hH, hH0 ▸ hRp, fun x hx hsp => by
    rcases hsp with h | h <;> exact hM x (hH0 ▸ hx) (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)⟩

private theorem rcCheck_detTB {o : Nat} (R : ReadCtx w) (hb : BlockAt p o (rcCheckCode R.dst))
    (S j : Nat) (hS_lt : S < R.bs_all.length) (_hj5 : j ≤ 5) :
    RDet R o 34 (fun c => R.st S c ∧ c.data.mem (R.hp0 + 22) = j)
      (fun c c' => R.st S c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.regs u3 = (if R.bs_all[S]'hS_lt then 1 else 0) * (5 - j) ∧ c'.data.regs u4 = 0) 34 := by
  have hw := R.hw; det_split hb [rcCheckCode] => [hbTag, hbLd, hbTail]
  det_intro c => ⟨hR0, hm22⟩
  tb_step (skipTagCheck_detTB R hbTag S hS_lt) hR0 => c1 ⟨hR1, hm1, hu3_1, _, hk1⟩
  tb_step (loadHp0Off_detTB (off := 22) R xD hbLd S) hR1 => c2 ⟨hR2, hm2, hH2, hD2, hk2⟩
  have hu3_2 : c2.data.regs u3 = (if R.bs_all[S]'hS_lt then 1 else 0) := (hk2 u3 (by decide) (by decide)).trans hu3_1
  have hD2' : c2.data.regs xD = j := hD2.trans (hm1 ▸ hm22)
  have hf_sub : Fits w (5 - j) := fits_two_pow_le hw (by pm_omega)
  have hf_mul : Fits w ((if R.bs_all[S]'hS_lt then 1 else 0) * (5 - j)) := fits_two_pow_le hw (by split <;> pm_omega)
  sp_end_ns hbTail [rcCheckTailCode] [hu3_2, hD2'] => c3 hq3 hr3 hm3
  have hm3' : c3.data.mem = c.data.mem := hm3.trans (hm2.trans hm1)
  exact ⟨readSt_sym_ns hR2 hq3 hr3 hm3, hm3', (csym_reg_keep hr3 regHp).trans (hH2.trans (hk1 regHp (by decide))),
    by csym_reg hr3 [hu3_2, hD2'], by csym_reg hr3 []⟩

private theorem rcSnoc_detTB {o : Nat} (R : ReadCtx w) (hb : BlockAt p o (rcSnocCode R.dst))
    (S h3 pSrk pCk pMks ts j : Nat) (hfh : Fits w (h3 + 6)) (hfj : Fits w (j + 1))
    (hB2 : h3 + 5 < R.B0) (hB3 : ts < R.B0) (hts : R.hp0 + 30 ≤ ts) (hts_lt : ts < h3) :
    RDet R o 73
      (fun c => R.st S c ∧ c.data.regs regHp = h3 ∧ c.data.mem (R.hp0 + 24) = pSrk ∧ c.data.mem (R.hp0 + 25) = pCk ∧
        c.data.mem (R.hp0 + 26) = pMks ∧ c.data.mem (R.hp0 + 23) = ts ∧ c.data.mem (R.hp0 + 22) = j)
      (fun c c' => R.st S c' ∧ c'.data.regs regHp = h3 + 6 ∧
        c'.data.mem h3 = pCk ∧ c'.data.mem (h3 + 1) = pMks ∧ c'.data.mem (h3 + 2) = pSrk ∧
        c'.data.mem (h3 + 3) = h3 ∧ c'.data.mem (h3 + 4) = h3 + 2 ∧ c'.data.mem ts = h3 + 4 ∧
        c'.data.mem (R.hp0 + 23) = h3 + 5 ∧ c'.data.mem (R.hp0 + 22) = j + 1 ∧
        ∀ x < h3, x ≠ ts → x ≠ R.hp0 + 23 → x ≠ R.hp0 + 22 → c'.data.mem x = c.data.mem x) 73 := by
  have hw := R.hw
  have hb' : BlockAt p o ((loadHp0OffCode R.dst xD 24 ++ loadHp0OffCode R.dst xE 25 ++ loadHp0OffCode R.dst xP 26) ++
      (loadHp0OffCode R.dst xF 23 ++ loadHp0OffCode R.dst u5 22) ++ rcSnocCoreCode ++
      (storeHp0OffCode R.dst xF 23 ++ storeHp0OffCode R.dst u5 22)) := by
    unfold rcSnocCode at hb; simpa only [List.append_assoc] using hb
  have hbLd3 := hb'.left.left.left
  have hbLd2 : BlockAt p (o + 24) (loadHp0OffCode R.dst xF 23 ++ loadHp0OffCode R.dst u5 22) := by
    simpa only [List.length_append, loadHp0OffCode_length] using hb'.left.left.right
  have hbCore : BlockAt p (o + 40) rcSnocCoreCode := by
    simpa only [List.length_append, loadHp0OffCode_length] using hb'.left.right
  have hbSt : BlockAt p (o + 57) (storeHp0OffCode R.dst xF 23 ++ storeHp0OffCode R.dst u5 22) := by
    simpa only [List.length_append, loadHp0OffCode_length, rcSnocCoreCode_length] using hb'.right
  det_intro c => ⟨hR0, hH0, hm24, hm25, hm26, hm23, hm22⟩
  have hhp_le := hH0 ▸ hR0.hp
  tb_step (load3Hp0_detTB R xD xE xP hbLd3 S) hR0 => c1 ⟨hR1, hm1, hH1, hD1, hE1, hP1, _⟩
  tb_step (load2Hp0_detTB (off1 := 23) (off2 := 22) R xF u5 hbLd2 S) hR1 => c3 ⟨hR3, hm3, hH3, hF3, hu5_3, hk3⟩
  have hm3_0 := hm3.trans hm1; have hH3' := hH3.trans (hH1.trans hH0)
  have hD3 := (hk3 xD (by decide) (by decide) (by decide)).trans (hD1.trans hm24)
  have hE3 := (hk3 xE (by decide) (by decide) (by decide)).trans (hE1.trans hm25)
  have hP3 := (hk3 xP (by decide) (by decide) (by decide)).trans (hP1.trans hm26)
  have hF3' := hF3.trans (hm1 ▸ hm23); have hu5_3' := hu5_3.trans (hm1 ▸ hm22)
  sp_step 17 hbCore [rcSnocCoreCode] [hH3', hD3, hE3, hP3, hF3', hu5_3'] => c4 hq4 hr4 hm4
  csym_eval [hH3', hD3, hE3, hP3, hF3', hm3_0] at hm4
  have hH4 : c4.data.regs regHp = h3 + 6 := by csym_reg hr4 [hH3']
  have hF4 : c4.data.regs xF = h3 + 5 := by csym_reg hr4 [hH3']
  have hu5_4 : c4.data.regs u5 = j + 1 := by csym_reg hr4 [hu5_3']
  tb_end (store2Hp0_detTB (off1 := 23) (off2 := 22) R xF u5 hbSt S)
    (readSt_sym hR3 hq4 hr4 (by rw [hH4, hH3']; pm_omega) ((csym_reg_keep hr4 xS).trans hR3.s)
      (fun x hx => by clear * - hx hhp_le hts hm4 hm3_0; rw [hm4]; pm_upd_fast; exact (congrFun hm3_0 x).symm)) => c5 ⟨hR5, hm5, hH5, _⟩
  have hm_all := hm5.trans (by rw [hm4, hF4, hu5_4])
  clear * - hR5 hH5 hH4 hm_all hhp_le hts hts_lt
  refine ⟨hR5, hH5.trans hH4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx h1' h2' h3' => ?_⟩ <;> (rw [hm_all]; pm_upd_fast)

private theorem rcRead3_detTB {ℓ : Nat} {Pt : Type} [BitCodec Pt] {oB : Nat} (R : ReadCtx w)
    (hb : BlockAt p oB (((([.const u5 1, .bin .add xS xS u5] : RIs) ++ readRawToSpineCode 8 R.dst 24 (oB + 2)) ++
        readCkOptCode R.dst (oB + 66)) ++ readMksCode R.dst (oB + 236)))
    (S0 Pj h_cur : Nat) (rcj : ReceiverChain) (hfmks_j : Fits w rcj.messageKeys.length)
    (hseg : SegAt R.bs_all (S0 + Pj + 1) (BitCodec.encode rcj))
    (hfh : Fits w (h_cur + rcWords w rcj + 30)) (hB : h_cur + rcWords w rcj + 30 < R.B0) :
    RDet R oB 561 (fun s => R.st (S0 + Pj) s ∧ s.data.regs regHp = h_cur)
      (fun s s4 => R.st (S0 + Pj + 1 + (BitCodec.encode rcj).length) s4 ∧
        h_cur < s4.data.regs regHp ∧ s4.data.regs regHp + 6 ≤ h_cur + rcWords w rcj ∧
        s4.data.mem (R.hp0 + 24) = h_cur ∧
        RRepr (ℓ := ℓ) (Pt := Pt) w h_cur (s4.data.regs regHp) s4.data.mem (.base .pk) rcj.senderRatchetKey h_cur ∧
        RRepr (ℓ := ℓ) (Pt := Pt) w h_cur (s4.data.regs regHp) s4.data.mem
          (.opt (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (U32 (ℓ := ℓ) (Pt := Pt)))) (rcj.chainKey.map evalChainKey) (s4.data.mem (R.hp0 + 25)) ∧
        RRepr (ℓ := ℓ) (Pt := Pt) w h_cur (s4.data.regs regHp) s4.data.mem
          (.list (.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (U32 (ℓ := ℓ) (Pt := Pt)))) (rcj.messageKeys.map evalMk) (s4.data.mem (R.hp0 + 26)) ∧
        ∀ x < h_cur, (x < R.hp0 + 24 ∨ R.hp0 + 30 ≤ x) → s4.data.mem x = s.data.mem x)
      (3064 + (rcj.messageKeys.map fun mk => 1800 + 26 * mk.seed.length).sum) := by
  have hw := R.hw; have hwf256 := wordsFor_256_le hw; have hlen_srk := encode_publicKey_len rcj.senderRatchetKey
  have hseg3 : SegAt R.bs_all (S0 + Pj + 1) (BitCodec.encode rcj.senderRatchetKey ++
      (BitCodec.encode rcj.chainKey ++ BitCodec.encode rcj.messageKeys)) := hseg
  let lCk := (BitCodec.encode rcj.chainKey).length; let lMks := (BitCodec.encode rcj.messageKeys).length
  have hlen_rcj : (BitCodec.encode rcj).length = 256 + lCk + lMks := by
    change (BitCodec.encode rcj.senderRatchetKey ++ (BitCodec.encode rcj.chainKey ++ BitCodec.encode rcj.messageKeys)).length = _
    rw [List.length_append, List.length_append, hlen_srk]; pm_omega
  have hS_rc := hseg.hle; have hrcW : rcWords w rcj = 1 + wordsFor w 256 + 23 + (2 + rcj.messageKeys.length * mksStride w) + 6 := rfl
  rw [hrcW] at hfh hB; have hsegCk := hseg3.right.of_pos (by rw [hlen_srk])
  det_split hb => [hbS1, hbSrk, hbCk, hbMks]
  det_intro s => ⟨hRs, hHs⟩
  have hhp_cur := hHs ▸ hRs.hp
  tb_step (stepS1_detTB R hbS1 (S0 + Pj) (by pm_omega)) hRs => s1 ⟨hRs1, hms1, hH1s⟩
  have hH1 : s1.data.regs regHp = h_cur := hH1s.trans hHs
  let h1 := h_cur + (1 + wordsFor w 256); have hcur_lt_h1 : h_cur < h1 := by dsimp only [h1]; pm_omega
  tb_step (readRaw256ToSlot (ℓ := ℓ) (Pt := Pt) R h_cur .pk rcj.senderRatchetKey hbSrk (S0 + Pj + 1)
      hlen_srk hseg3.left (fits_mono hfh (by pm_omega)) (by pm_omega)) ⟨hRs1, hH1⟩ => s2 ⟨hR2, hH2', hm24_2, hReprSrk, hk2⟩
  tb_step (readCkOpt_detTB (ℓ := ℓ) (Pt := Pt) R h1 hbCk (S0 + Pj + 1 + 256) rcj.chainKey hsegCk.left
      (fits_mono hfh (by dsimp only [h1]; pm_omega)) (by dsimp only [h1]; pm_omega))
    ⟨hR2, le_of_eq hH2'⟩ => s3 ⟨hR3, hge3, hle3, hReprCk, hk3⟩
  rw [hH2'] at hge3 hle3 hReprCk hk3
  set h2 := s3.data.regs regHp; let h3 := h2 + 2 + rcj.messageKeys.length * mksStride w
  have h2_lt_h3 : h2 < h3 := by dsimp only [h3]; pm_omega
  tb_end (readMks_detTB (ℓ := ℓ) (Pt := Pt) R hbMks h2 (S0 + Pj + 1 + 256 + lCk) rcj.messageKeys
      hfmks_j hsegCk.right (fits_mono hfh (by dsimp only [h3, h1] at *; pm_omega)) (by dsimp only [h3, h1] at *; pm_omega))
    ⟨hR3, rfl⟩ => s4 ⟨hR4, hH4, hReprMks, hk4⟩
  have hH4' : s4.data.regs regHp = h3 := hH4
  clear hb hbS1 hbSrk hbCk hbMks hRs hRs1 hR2 hR3 hH1 hH2'
  have hm25_4 : s4.data.mem (R.hp0 + 25) = s3.data.mem (R.hp0 + 25) := hk4 (R.hp0 + 25) (by pm_omega) (Or.inl (by pm_omega))
  refine ⟨by simpa only [show S0 + Pj + 1 + 256 + lCk + (BitCodec.encode rcj.messageKeys).length = S0 + Pj + 1 + (BitCodec.encode rcj).length by dsimp only [lCk, lMks] at hlen_rcj ⊢; pm_omega] using hR4,
    by rw [hH4']; pm_omega, by rw [hH4', hrcW]; dsimp only [h3, h1] at hle3 ⊢; pm_omega,
    by rw [hk4 (R.hp0 + 24) (by pm_omega) (Or.inl (by pm_omega)), hk3 (R.hp0 + 24) (by pm_omega) (by pm_omega) (by pm_omega), hm24_2],
    hH4' ▸ rLift hReprSrk le_rfl (by pm_omega) (fun x hx1 hx2 => by rw [hk4 x (by pm_omega) (Or.inr (by pm_omega)), hk3 x hx2 (by pm_omega) (by pm_omega)]),
    by rw [hH4', hm25_4]; exact rLift hReprCk (by pm_omega) (by pm_omega) (fun x hx1 hx2 => hk4 x hx2 (Or.inr (by pm_omega))),
    Repr_mono_hb (S := atomicSig ℓ Pt) (by pm_omega) _ _ _ hReprMks,
    fun x hx hsp => by
      rcases hsp with hlt | hge
      · rw [hk4 x (by pm_omega) (Or.inl (by pm_omega)), hk3 x (by pm_omega) (by pm_omega) (by pm_omega), hk2 x hx (by pm_omega), hms1]
      · rw [hk4 x (by pm_omega) (Or.inr hge), hk3 x (by pm_omega) (by pm_omega) (by pm_omega), hk2 x hx (by pm_omega), hms1]⟩

private theorem rcBody_detTB {ℓ : Nat} {Pt : Type} [BitCodec Pt] {oB : Nat} (R : ReadCtx w) (hp_lim : Nat)
    (hbBody : BlockAt p oB (rcBodyCode R.dst oB)) (h_in S0 k : Nat) (rcs : List ReceiverChain) (m_in : Nat → Nat)
    (hh_lim : h_in ≤ hp_lim) (hfmks : ∀ rc ∈ rcs.take 5, Fits w rc.messageKeys.length)
    (hseg' : SegAt R.bs_all S0 ((rcs.flatMap fun rc => true :: BitCodec.encode rc) ++ [false]))
    (hfh : Fits w (hp_lim + 2 + ((rcs.take 5).map (rcWords w)).sum + 30))
    (hB : hp_lim + 2 + ((rcs.take 5).map (rcWords w)).sum + 30 < R.B0)
    (hrc_chk : ∀ j (hj : j ≤ (rcs.take 5).length),
      let Pj := (((rcs.take 5).take j).flatMap fun rc => true :: BitCodec.encode rc).length
      ∃ hlt : S0 + Pj < R.bs_all.length,
        (j = (rcs.take 5).length → (if R.bs_all[S0 + Pj]'hlt then 1 else 0) * (5 - j) = 0) ∧
        (j < (rcs.take 5).length → 0 < (if R.bs_all[S0 + Pj]'hlt then 1 else 0) * (5 - j)))
    (hk : k + 1 ≤ (rcs.take 5).length) :
    let rcs5 := rcs.take 5; let rcj := rcs5[rcs5.length - (k + 1)]'(by dsimp only [rcs5]; pm_omega)
    RDet R oB 668
      (RcReadInv (ℓ := ℓ) (Pt := Pt) R h_in S0 rcs5 m_in (k + 1))
      (fun _ c' => RcReadInv (ℓ := ℓ) (Pt := Pt) R h_in S0 rcs5 m_in k c')
      (3171 + (rcj.messageKeys.map fun mk => 1800 + 26 * mk.seed.length).sum) := by
  unfold rcBodyCode at hbBody; intro rcs5 rcj
  have hw := R.hw; have hrcs5_le : rcs5.length ≤ 5 := List.length_take_le 5 rcs; have hk' : k + 1 ≤ rcs5.length := hk
  set j := rcs5.length - (k + 1); have hj5 : j < rcs5.length := by pm_omega
  have hj_rcs : j < rcs.length := by have := List.length_take (i := 5) (l := rcs); dsimp only [rcs5] at hj5; pm_omega
  have hrcj_eq : rcj = rcs[j]'hj_rcs := by dsimp only [rcj, rcs5]; exact List.getElem_take
  have htake_eq : rcs5.take j = rcs.take j := by simp [rcs5, List.take_take, show min j 5 = j by pm_omega]
  have hfmks_j : Fits w rcj.messageKeys.length := hfmks rcj (List.getElem_mem hj5)
  let Pj := ((rcs5.take j).flatMap fun rc => true :: BitCodec.encode rc).length
  let Pj1 := ((rcs5.take (j + 1)).flatMap fun rc => true :: BitCodec.encode rc).length
  have hPj1_eq : Pj1 = Pj + 1 + (BitCodec.encode rcj).length := flatMap_take_succ BitCodec.encode rcs5 hj5
  have hsum_step : ((rcs5.take (j + 1)).map (rcWords w)).sum = ((rcs5.take j).map (rcWords w)).sum + rcWords w rcj := by
    rw [take_succ_eq rcs5 hj5, List.map_append, List.sum_append]; simp [rcj]; rfl
  have hsum_le : ((rcs5.take (j + 1)).map (rcWords w)).sum ≤ (rcs5.map (rcWords w)).sum := by
    have h1 := congrArg (fun l => (l.map (rcWords w)).sum) (List.take_append_drop (j + 1) rcs5)
    rw [List.map_append, List.sum_append] at h1; pm_omega
  have hseg_rcj : SegAt R.bs_all (S0 + Pj + 1) (BitCodec.encode rcj) :=
    ((hseg'.list_elem BitCodec.encode hj_rcs).of_pos (by simp [Pj, htake_eq])).of_eq (by rw [hrcj_eq])
  obtain ⟨hSPj1_lt, hchk_j1⟩ := hrc_chk (j + 1) (by exact hj5)
  det_intro s => ⟨_, hRs, hm20, hm22, _, _, _, ⟨h_cur, e_los, cells, ts, hHs, hcur_le, hm23, hInv⟩, hmod⟩
  have hhp_s := hInv.hhb; have hhp_cur := hHs ▸ hRs.hp
  have hcur_rc : h_cur + rcWords w rcj ≤ hp_lim + 2 + ((rcs.take 5).map (rcWords w)).sum := by dsimp only [rcs5, j] at hsum_step hsum_le hcur_le ⊢; pm_omega
  have hts_lt := tailListInv_tail_lt hInv; have hts_ge : R.hp0 + 30 ≤ ts := by have := hInv.hhb; pm_omega
  tb_step (rcRead3_detTB (ℓ := ℓ) (Pt := Pt) R hbBody.left.left S0 Pj h_cur rcj hfmks_j hseg_rcj
      (fits_mono hfh (by pm_omega)) (by pm_omega)) ⟨hRs, hHs⟩ => s4 ⟨hR4, hcur_lt_h3, hh3_le, hm24_4, hR_srk4, hR_ck4, hR_mks4, hk4⟩
  set h3 := s4.data.regs regHp
  tb_step (rcSnoc_detTB R
      (by simpa only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, readRawToSpineCode_length, readCkOptCode_length, readMksCode_length, Nat.add_assoc] using hbBody.left.right)
      (S0 + Pj1) h3 h_cur (s4.data.mem (R.hp0 + 25)) (s4.data.mem (R.hp0 + 26)) ts j
      (fits_mono hfh (by pm_omega)) (fits_two_pow_le hw (by pm_omega)) (by pm_omega) (by pm_omega) hts_ge (by pm_omega))
    ⟨by simpa only [hPj1_eq, Nat.add_assoc] using hR4, rfl, hm24_4, rfl, rfl,
     (hk4 (R.hp0 + 23) (by pm_omega) (Or.inl (by pm_omega))).trans hm23,
     (hk4 (R.hp0 + 22) (by pm_omega) (Or.inl (by pm_omega))).trans hm22⟩
    => s5 ⟨hR5, hH5, hm5_h3, hm5_h3_1, hm5_h3_2, hm5_h3_3, hm5_h3_4, hm5_ts, hm5_23, hm5_22, hmem5⟩
  tb_end (rcCheck_detTB R
      (by simpa only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, readRawToSpineCode_length, readCkOptCode_length, readMksCode_length, rcSnocCode_length, Nat.add_assoc] using hbBody.right)
      (S0 + Pj1) (j + 1) hSPj1_lt (by pm_omega)) ⟨hR5, hm5_22⟩ => s6 ⟨hR6, hm6, hH6, hu3_6, hu4_6⟩
  have hmem6 : ∀ x < h3, x ≠ ts → x ≠ R.hp0 + 23 → x ≠ R.hp0 + 22 → s6.data.mem x = s4.data.mem x :=
    fun x hx h1' h2' h3' => (congrFun hm6 x).trans (hmem5 x hx h1' h2' h3')
  have hH6' := hH6.trans hH5
  clear hbBody hRs hR4 hR5 hHs hH5 hH6 hmem5 hm22 hm23 hm24_4 hfh hB hfmks hfmks_j hseg' hseg_rcj hrc_chk hPj1_eq hcur_rc hsum_le htake_eq hrcj_eq hj_rcs hrcs5_le
  have hag_s0 : ∀ x, R.hp0 + 30 ≤ x → x < h_cur → x ≠ ts → s6.data.mem x = s.data.mem x := fun x hx1 hx2 hne => by
    rw [hmem6 x (by pm_omega) hne (by pm_omega) (by pm_omega), hk4 x hx2 (Or.inr hx1)]
  have hR_rc : RRepr (ℓ := ℓ) (Pt := Pt) w h_cur (h3 + 4) s6.data.mem (drRecvChainT (ℓ := ℓ) (Pt := Pt)) (evalRecvChain rcj) (h3 + 2) :=
    ⟨by pm_omega, by pm_omega, by pm_omega,
     by rw [(congrFun hm6 (h3 + 2)).trans hm5_h3_2]; exact rLift hR_srk4 le_rfl (by pm_omega) (fun x _ hx2 => hmem6 x hx2 (by pm_omega) (by pm_omega) (by pm_omega)),
     by rw [show h3 + 2 + 1 = h3 + 3 by pm_omega, (congrFun hm6 (h3 + 3)).trans hm5_h3_3]
        exact ⟨by pm_omega, by pm_omega, by pm_omega,
          by rw [(congrFun hm6 h3).trans hm5_h3]; exact rLift hR_ck4 le_rfl (by pm_omega) (fun x _ hx2 => hmem6 x hx2 (by pm_omega) (by pm_omega) (by pm_omega)),
          by rw [(congrFun hm6 (h3 + 1)).trans hm5_h3_1]; exact rLift hR_mks4 le_rfl (by pm_omega) (fun x _ hx2 => hmem6 x hx2 (by pm_omega) (by pm_omega) (by pm_omega))⟩⟩
  have hInv_snoc := tailListInv_snoc_mem hInv (hp1 := h3 + 4) (by pm_omega) hag_s0 hR_rc (hm6 ▸ hm5_h3_4) (hm6 ▸ hm5_ts)
  rw [show [evalRecvChain rcj] = List.map evalRecvChain [rcj] from rfl, ← List.map_append, ← take_succ_eq rcs5 hj5] at hInv_snoc
  have hj1 : rcs5.length - k = j + 1 := by pm_omega
  exact ⟨by pm_omega, by simpa only [hj1] using hR6,
    by rw [hmem6 (R.hp0 + 20) (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega), hk4 (R.hp0 + 20) (by pm_omega) (Or.inl (by pm_omega)), hm20],
    by rw [hm6, hm5_22, hj1],
    fun hz => by rw [hu3_6]; exact hchk_j1.1 (by dsimp only [rcs5, j] at *; pm_omega),
    fun hkp => by rw [hu3_6]; exact hchk_j1.2 (by dsimp only [rcs5, j] at *; pm_omega), hu4_6,
    ⟨h3 + 6, e_los ++ [h_cur], cells ++ [h3 + 4], h3 + 5, hH6',
     by rw [hj1, hsum_step]; dsimp only [j] at hcur_le ⊢; pm_omega, hm6 ▸ hm5_23, by simpa only [hj1] using hInv_snoc⟩,
    fun x hx h20 hsp => by
      rcases hsp with hlt22 | hge30
      · rw [hmem6 x (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega), hk4 x (by pm_omega) (Or.inl (by pm_omega))]; exact hmod x hx h20 (Or.inl hlt22)
      · rw [hmem6 x (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega), hk4 x (by pm_omega) (Or.inr hge30)]; exact hmod x hx h20 (Or.inr hge30)⟩

private theorem readRcsTake5_detTB {ℓ : Nat} {Pt : Type} [BitCodec Pt] {o : Nat} (R : ReadCtx w)
    (hp_lim : Nat) (hb : BlockAt p o (readRcsTake5Code R.dst o)) (S0 : Nat) (rcs : List ReceiverChain)
    (hfmks : ∀ rc ∈ rcs.take 5, Fits w rc.messageKeys.length)
    (hseg : SegAt R.bs_all S0 (BitCodec.encode rcs))
    (hfh : Fits w (hp_lim + 2 + ((rcs.take 5).map (rcWords w)).sum + 30))
    (hB : hp_lim + 2 + ((rcs.take 5).map (rcWords w)).sum + 30 < R.B0) :
    let rcs5 := rcs.take 5; let P_take5 := (rcs5.flatMap fun rc => true :: BitCodec.encode rc).length
    RDet R o 752 (fun c => R.st S0 c ∧ c.data.regs regHp ≤ hp_lim)
      (fun c c' => R.st (S0 + P_take5) c' ∧ c.data.regs regHp ≤ c'.data.regs regHp ∧
        c'.data.regs regHp ≤ c.data.regs regHp + (2 + (rcs5.map (rcWords w)).sum) ∧
        RRepr w (R.hp0 + 30) (c'.data.regs regHp) c'.data.mem
          (.list (drRecvChainT (ℓ := ℓ) (Pt := Pt))) (rcs5.map evalRecvChain) (c'.data.mem (R.hp0 + 20)) ∧
        StageMod R.hp0 20 (c.data.regs regHp) c.data.mem c'.data.mem)
      (100 + (rcs5.map fun rc => 3600 + (rc.messageKeys.map fun mk => 1800 + 26 * mk.seed.length).sum).sum) := by
  intro rcs5 P_take5; have hw := R.hw; have hrcs5_le : rcs5.length ≤ 5 := List.length_take_le 5 rcs
  have hseg' := hseg.of_eq (encodeList_eq_flatMap rcs)
  have hrc_chk : ∀ j (hj : j ≤ rcs5.length),
      let Pj := ((rcs5.take j).flatMap fun rc => true :: BitCodec.encode rc).length
      ∃ hlt : S0 + Pj < R.bs_all.length,
        (j = rcs5.length → (if R.bs_all[S0 + Pj]'hlt then 1 else 0) * (5 - j) = 0) ∧
        (j < rcs5.length → 0 < (if R.bs_all[S0 + Pj]'hlt then 1 else 0) * (5 - j)) := by
    intro j hj
    have hrcs5_len : rcs5.length = min 5 rcs.length := List.length_take (i := 5) (l := rcs)
    have hte : rcs5.take j = rcs.take j := by simp [rcs5, List.take_take, show min j 5 = j by pm_omega]
    obtain ⟨hlt, hbit⟩ := hseg'.list_tag BitCodec.encode j (by pm_omega)
    have hlt' : S0 + ((rcs5.take j).flatMap fun rc => true :: BitCodec.encode rc).length < R.bs_all.length := by rwa [hte]
    have hbit' : R.bs_all[S0 + ((rcs5.take j).flatMap fun rc => true :: BitCodec.encode rc).length]'hlt' = decide (j < rcs.length) :=
      (getElem_idx_eq R.bs_all (by rw [hte]) hlt').trans hbit
    refine ⟨hlt', fun heq => ?_, fun hltj => ?_⟩
    · by_cases hle5 : rcs.length ≤ 5
      · rw [hbit']; simp [show j = rcs.length by pm_omega]
      · simp [show 5 - j = 0 by pm_omega]
    · rw [hbit']; simp only [show j < rcs.length by pm_omega, decide_true, ite_true]; pm_omega
  det_split hb [readRcsTake5Code] => [hbInit, hbL0, hbFin]
  have hbL : BlockAt p (o + 65) (whileBlk (.eq u3 u4) (rcBodyCode R.dst (o + 66)) (o + 65)) := by
    simpa only [rcLoop, whileBlk, rcBodyCode_length, List.cons_append, Nat.add_assoc, Nat.reduceAdd] using hbL0
  det_intro c => ⟨hR0, hh_lim⟩
  set h_in := c.data.regs regHp; have hhp_le := hR0.hp
  tb_step (tailListInitBase_detTB R hbInit.left S0 h_in (by pm_omega) (by pm_omega) (by pm_omega) (fits_mono hfh (by pm_omega)) (by pm_omega))
    ⟨hR0, rfl⟩ => c1 ⟨hR1, hH1, hm1H, hm1C, hm1T, hm1O⟩
  obtain ⟨hS0_lt', hchk0⟩ := hrc_chk 0 (Nat.zero_le _); have hS0_lt : S0 < R.bs_all.length := by simpa using hS0_lt'
  tb_step (rcCheck_detTB R (by simpa only [List.length_append, cEpsAllocHdrCode_length, storeHp0OffCode_length, Nat.add_assoc, Nat.reduceAdd] using hbInit.right) S0 0 hS0_lt (by pm_omega))
    ⟨hR1, hm1C⟩ => c2 ⟨hR2, hm2, hH2, hu3_2, hu4_2⟩
  have hbit_eq := getElem_idx_eq R.bs_all (show S0 = S0 + 0 by simp) hS0_lt
  have hInv0 : RcReadInv (ℓ := ℓ) (Pt := Pt) R h_in S0 rcs5 c.data.mem rcs5.length c2 :=
    ⟨le_rfl, by simpa only [Nat.sub_self, List.take_zero, List.flatMap_nil, List.length_nil, Nat.add_zero] using hR2,
     hm2 ▸ hm1H, by rw [Nat.sub_self, hm2]; exact hm1C,
     fun hz => by rw [hu3_2, hbit_eq]; exact hchk0.1 hz.symm, fun hp => by rw [hu3_2, hbit_eq]; exact hchk0.2 hp, hu4_2,
     ⟨h_in + 2, [], [], h_in + 1, hH2.trans hH1, by simp, hm2 ▸ hm1T,
      by simpa only [Nat.sub_self, List.take_zero, List.map_nil] using tailListInv_init w (@sEnc (atomicSig ℓ Pt) _) _ c2.data.mem (by pm_omega) hhp_le⟩,
     fun x hx h20 hsp => (congrFun hm2 x).trans (hm1O x hx h20 (by rcases hsp with h | h <;> pm_omega) (by rcases hsp with h | h <;> pm_omega))⟩
  tb_step (detT_whileList R (.eq u3 u4) (rcBodyCode R.dst (o + 66)) (rcBodyCode_length _ _) rcs5
      (fun rc => 3171 + (rc.messageKeys.map fun mk => 1800 + 26 * mk.seed.length).sum)
      (fun rc => 3600 + (rc.messageKeys.map fun mk => 1800 + 26 * mk.seed.length).sum) (fun _ => by pm_omega)
      (RcReadInv (ℓ := ℓ) (Pt := Pt) R h_in S0 rcs5 c.data.mem) hbL
      (fun _ _ _ hI => ⟨hI.1, readSt_goto _ hI.2.1, hI.2.2⟩)
      (fun _ h => by simp only [condHolds, h.2.2.2.2.1 rfl, h.2.2.2.2.2.2.1, decide_true])
      (fun k _ h => by
        simp only [condHolds, h.2.2.2.2.2.2.1, decide_eq_false_iff_not]; exact Nat.ne_of_gt (h.2.2.2.2.2.1 (Nat.succ_pos k)))
      (fun k hk hbBody s hs => tb_apply (rcBody_detTB R hp_lim hbBody h_in S0 k rcs c.data.mem hh_lim hfmks hseg' hfh hB hrc_chk hk) hs)
      (fun _ _ h => h.1))
    hInv0 => c3 ⟨_, hR3, hm20_3, hm22_3, _, _, _, ⟨hp_cur, _, _, _, hH3, hle3, _, hInv3⟩, hmod3⟩
  simp only [Nat.sub_zero, List.take_length] at hR3 hm22_3 hle3 hInv3
  tb_end (tailListFinishCore_detTB R hbFin (S0 + P_take5) h_in rcs5.length (by pm_omega) (by pm_omega) hhp_le (by pm_omega))
    ⟨hR3, hm20_3, hm22_3⟩ => c4 ⟨hR4, hH4, hm4⟩
  have hH_tot := hH4.trans hH3
  have hf_len5 : Fits w (rcs5.map (evalRecvChain (ℓ := ℓ) (Pt := Pt))).length := by
    rw [List.length_map]; exact fits_mono (fits_two_pow_le hw (by norm_num : 5 < 2 ^ 16)) hrcs5_le
  exact ⟨hR4, by rw [hH_tot]; have := hInv3.hhdr; pm_omega, by rw [hH_tot]; pm_omega, by
    rw [hm4, Function.update_of_ne (by pm_omega), hm20_3, hH_tot, ← hm4]
    exact tailListInv_finish hInv3 hf_len5 (by rw [hm4, Function.update_self]; simp) (fun x hne => by rw [hm4, Function.update_of_ne hne]),
   fun x hx h20 hsp => by rw [hm4, Function.update_of_ne (by pm_omega)]; exact hmod3 x hx h20 hsp⟩

private theorem skipList_detTB {α : Type} [BitCodec α] {o : Nat} (R : ReadCtx w) (lB : Nat)
    (bodyCode : RIs) (hlen_body : bodyCode.length = lB)
    (hb : BlockAt p o (skipTagCheckCode ++ (.branch (.eq u3 u4) (o + (lB + 24)) :: bodyCode ++ ([.jump (o + 22)] : RIs)) ++
      ([.const u5 1, .bin .add xS xS u5] : RIs)))
    (S0 : Nat) (xs : List α)
    (hseg : SegAt R.bs_all S0 ((xs.flatMap fun x => true :: BitCodec.encode x) ++ [false]))
    (fStep fBound : α → Nat) (hfSB : ∀ x, fStep x + 2 ≤ fBound x)
    (hBodyStep : ∀ (j : Nat) (hj : j < xs.length),
      let Pj := ((xs.take j).flatMap fun x => true :: BitCodec.encode x).length
      let Pj1 := ((xs.take (j + 1)).flatMap fun x => true :: BitCodec.encode x).length
      BlockAt p (o + 23) bodyCode → SegAt R.bs_all (S0 + Pj + 1) (BitCodec.encode (xs[j]'hj)) →
      (hSPj1_lt : S0 + Pj1 < R.bs_all.length) →
      RDet R (o + 23) lB (R.st (S0 + Pj))
        (fun c c' => R.st (S0 + Pj1) c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs regHp = c.data.regs regHp ∧
          c'.data.regs u3 = (if R.bs_all[S0 + Pj1]'hSPj1_lt then 1 else 0) ∧ c'.data.regs u4 = 0)
        (fStep (xs[j]'hj))) :
    RDet R o (lB + 26) (R.st S0)
      (fun c c' => R.st (S0 + ((xs.flatMap fun x => true :: BitCodec.encode x) ++ [false]).length) c' ∧
        c'.data.mem = c.data.mem ∧ c'.data.regs regHp = c.data.regs regHp) (25 + (xs.map fBound).sum) := by
  have hS_end := hseg.hle
  have hbL : BlockAt p (o + 22) (whileBlk (.eq u3 u4) bodyCode (o + 22)) := by
    have h1 : whileBlk (.eq u3 u4) bodyCode (o + 22) =
        .branch (.eq u3 u4) (o + (lB + 24)) :: bodyCode ++ ([.jump (o + 22)] : RIs) := by
      simp [whileBlk, hlen_body, show o + 22 + lB + 2 = o + (lB + 24) by pm_omega]
    rw [h1]; simpa only [skipTagCheckCode_length] using hb.left.right
  refine detTAt_intro fun c hR0 => ?_
  obtain ⟨hS0_lt, hS0_bit⟩ := hseg.list_tag BitCodec.encode 0 (Nat.zero_le _)
  simp only [List.take_zero, List.flatMap_nil, List.length_nil, Nat.add_zero] at hS0_lt hS0_bit
  tb_step (skipTagCheck_detTB R hb.left.left S0 hS0_lt) hR0 => c1 ⟨hR1, hm1, hu3_1, hu4_1, hk1⟩
  let Inv (k : Nat) (s : RAMCfg numRegs) : Prop :=
    let j := xs.length - k
    k ≤ xs.length ∧ R.st (S0 + ((xs.take j).flatMap fun x => true :: BitCodec.encode x).length) s ∧
    s.data.mem = c.data.mem ∧ s.data.regs regHp = c.data.regs regHp ∧
    s.data.regs u3 = (if k = 0 then 0 else 1) ∧ s.data.regs u4 = 0
  have hInv0 : Inv xs.length c1 := ⟨le_rfl, by simpa only [Nat.sub_self, List.take_zero, List.flatMap_nil, List.length_nil, Nat.add_zero] using hR1,
    hm1, hk1 regHp (by decide), by rw [hu3_1, hS0_bit]; exact tag_decide_eq (Nat.zero_add _), hu4_1⟩
  tb_step (detT_whileList R (.eq u3 u4) bodyCode hlen_body xs fStep fBound hfSB Inv hbL
      (fun _ _ _ hI => ⟨hI.1, readSt_goto _ hI.2.1, hI.2.2⟩)
      (fun _ h => by simp [condHolds, h.2.2.2.2.1, h.2.2.2.2.2])
      (fun _ _ h => by simp [condHolds, h.2.2.2.2.1, h.2.2.2.2.2])
      (fun k hk hbBody s h => by
        rcases h with ⟨_, hRs, hms, hHs, _, _⟩
        set j := xs.length - (k + 1); have hj_lt : j < xs.length := by pm_omega
        obtain ⟨hSPj1_lt, hSPj1_bit⟩ := hseg.list_tag BitCodec.encode (j + 1) (by pm_omega)
        tb_end (hBodyStep j hj_lt hbBody (hseg.list_elem BitCodec.encode hj_lt) hSPj1_lt) hRs => _ ⟨hR1', hm1', hH1', hu3', hu4'⟩
        have hj1 : xs.length - k = j + 1 := by pm_omega
        exact ⟨by pm_omega, by simpa only [hj1] using hR1', hm1'.trans hms, hH1'.trans hHs,
          by rw [hu3', hSPj1_bit]; exact tag_decide_eq (by pm_omega), hu4'⟩)
      (fun _ _ h => h.1))
    hInv0 => c2 ⟨_, hR2, hm2, hH2, _, _⟩
  simp only [Nat.sub_zero, List.take_length] at hR2
  tb_end (stepS1_detTB R
      (by simpa only [List.length_append, List.length_cons, List.length_nil, skipTagCheckCode_length, hlen_body,
        show o + (22 + (lB + 1 + 1)) = o + (lB + 24) by pm_omega] using hb.right)
      (S0 + (xs.flatMap fun x => true :: BitCodec.encode x).length)
      (by simp only [List.length_append, List.length_singleton] at hS_end; pm_omega)) hR2 => c3 ⟨hR3, hm3, hH3⟩
  exact ⟨by simpa only [List.length_append, List.length_singleton, Nat.add_assoc] using hR3, hm3.trans hm2, hH3.trans hH2⟩

private theorem skipMks_detTB {oM : Nat} (R : ReadCtx w) (hb : BlockAt p oM (skipMksCode oM))
    (S0 : Nat) (mks : List MessageKeyGenerator) (hseg : SegAt R.bs_all S0 (BitCodec.encode mks)) :
    RDet R oM 104 (R.st S0)
      (fun c c' => R.st (S0 + (BitCodec.encode mks).length) c' ∧ c'.data.mem = c.data.mem ∧ c'.data.regs regHp = c.data.regs regHp)
      (25 + (mks.map fun mk => 100 + 26 * mk.seed.length).sum) := by
  have hw := R.hw; have henc := encodeList_eq_flatMap mks
  have hcode : skipMksCode oM = skipTagCheckCode ++ (.branch (.eq u3 u4) (oM + (78 + 24)) :: skipMkBodyCode (oM + 23) ++ ([.jump (oM + 22)] : RIs)) ++
      ([.const u5 1, .bin .add xS xS u5] : RIs) := by simp [skipMksCode, skipMkLoop, Nat.add_assoc]
  refine detTAt_intro fun c hR0 => ?_
  tb_end (skipList_detTB R 78 (skipMkBodyCode (oM + 23)) (skipMkBodyCode_length _) (hcode ▸ hb) S0 mks (hseg.of_eq henc)
      (fun mk => 53 + 26 * mk.seed.length) (fun mk => 100 + 26 * mk.seed.length) (fun _ => by pm_omega)
      fun j hj_lt hbody hseg_mk hSPj1_lt => by
        set mk_j := mks[j]'hj_lt; have hlen_seed := encode_bytes_len mk_j.seed; have hlen_ctr := encode_bv_length mk_j.counter
        have hseg2 : SegAt R.bs_all _ (BitCodec.encode mk_j.seed ++ BitCodec.encode mk_j.counter) := hseg_mk
        have hsegSd := hseg2.left
        have hlen_mkj : (BitCodec.encode mk_j).length = 9 * mk_j.seed.length + 33 := by
          change (BitCodec.encode mk_j.seed ++ BitCodec.encode mk_j.counter).length = _; rw [List.length_append, hlen_seed, hlen_ctr]
        let Pj := ((mks.take j).flatMap fun mk => true :: BitCodec.encode mk).length
        let Pj1 := ((mks.take (j + 1)).flatMap fun mk => true :: BitCodec.encode mk).length
        have hPj1_eq : Pj1 = Pj + 1 + (BitCodec.encode mk_j).length := flatMap_take_succ BitCodec.encode mks hj_lt
        det_split hbody [skipMkBodyCode] => [hbS1, hbSkipB, hbCtr, hbTag]
        refine detTAt_intro fun s hRs => ?_
        tb_step (stepS1_detTB R hbS1 (S0 + Pj) (by pm_omega)) hRs => s1 ⟨hRs1, hms1, hH1s⟩
        tb_step (skipBytesTail_detTB R hbSkipB (S0 + Pj + 1) mk_j.seed.length (by have := hsegSd.hle; pm_omega)
            (fun r hr => (hsegSd.get (9 * r) (by pm_omega)).trans (encode_bytes_tag mk_j.seed r hr))
            ((hsegSd.get (9 * mk_j.seed.length) (by pm_omega)).trans (encode_bytes_term mk_j.seed)))
          hRs1 => s2 ⟨hR2, hm2, hk2⟩
        have hS2 := hR2.s; have hfS32 : Fits w (S0 + Pj + 1 + 9 * mk_j.seed.length + 1 + 32) := R.fL (by pm_omega)
        sp_step_ns 4 hbCtr [skipMkCtrCode] [hS2, show (1 : Nat) <<< 5 = 32 from rfl] => s3 hq3 hr3 hm3
        have hms3 : s3.data.mem = s.data.mem := hm3.trans (hm2.trans hms1)
        have hRs3 : R.st (S0 + Pj1) s3 :=
          readSt_sym_nsS hR2 hq3 hr3 (by csym_reg hr3 [hS2, show (1 : Nat) <<< 5 = 32 from rfl]; pm_omega) hm3
        tb_end (skipTagCheck_detTB R hbTag (S0 + Pj1) hSPj1_lt) hRs3 => s4 ⟨hR4, hm4, hu3, hu4, hk4⟩
        exact ⟨hR4, hm4.trans hms3, (hk4 regHp (by decide)).trans ((csym_reg_keep hr3 regHp).trans
          ((hk2 regHp (by decide) (by decide)).trans hH1s)), hu3, hu4⟩) hR0 => _ ⟨hR, hm, hh⟩
  exact ⟨by simpa [← henc] using hR, hm, hh⟩

private theorem skipRcTail_detTB {o : Nat} (R : ReadCtx w) (hb : BlockAt p o (skipRcTailCode o))
    (S0 : Nat) (rcs_rem : List ReceiverChain)
    (hseg : SegAt R.bs_all S0 ((rcs_rem.flatMap fun rc => true :: BitCodec.encode rc) ++ [false])) :
    RDet R o 184 (R.st S0)
      (fun c c' => R.st (S0 + ((rcs_rem.flatMap fun rc => true :: BitCodec.encode rc) ++ [false]).length) c' ∧
        c'.data.mem = c.data.mem ∧ c'.data.regs regHp = c.data.regs regHp)
      (25 + (rcs_rem.map fun rc => 200 + (rc.messageKeys.map fun mk => 100 + 26 * mk.seed.length).sum).sum) := by
  have hw := R.hw
  have hcode : skipRcTailCode o = skipTagCheckCode ++ (.branch (.eq u3 u4) (o + (158 + 24)) :: skipRcBodyCode (o + 23) ++ ([.jump (o + 22)] : RIs)) ++
      ([.const u5 1, .bin .add xS xS u5] : RIs) := by simp [skipRcTailCode, skipRcLoop, Nat.add_assoc]
  exact skipList_detTB R 158 (skipRcBodyCode (o + 23)) (skipRcBodyCode_length _) (hcode ▸ hb) S0 rcs_rem hseg
      (fun rc => 79 + (rc.messageKeys.map fun mk => 100 + 26 * mk.seed.length).sum)
      (fun rc => 200 + (rc.messageKeys.map fun mk => 100 + 26 * mk.seed.length).sum) (fun _ => by pm_omega)
      fun j hj_lt hbody hseg_rc hSPj1_lt => by
        set rc_j := rcs_rem[j]'hj_lt; have hlen_srk := encode_publicKey_len rc_j.senderRatchetKey
        have hseg3 : SegAt R.bs_all _ (BitCodec.encode rc_j.senderRatchetKey ++
            (BitCodec.encode rc_j.chainKey ++ BitCodec.encode rc_j.messageKeys)) := hseg_rc
        let lCk := (BitCodec.encode rc_j.chainKey).length; let lMks := (BitCodec.encode rc_j.messageKeys).length
        let ckTag := rc_j.chainKey.isSome
        have hck_f : lCk = 1 + 288 * (if ckTag then 1 else 0) ∧
            ∃ tl, BitCodec.encode rc_j.chainKey = ckTag :: tl := by
          cases hck : rc_j.chainKey with
          | none => exact ⟨by simp [lCk, ckTag, hck]; rfl, ⟨[], by simp [ckTag, hck]; rfl⟩⟩
          | some ck =>
            have hl : (BitCodec.encode (some ck)).length = 289 := by
              change (true :: (BitCodec.encode ck.key ++ BitCodec.encode ck.index)).length = 289
              rw [List.length_cons, List.length_append, encode_bv_length, encode_bv_length]
            exact ⟨by simp [lCk, ckTag, hck, hl], ⟨BitCodec.encode ck, by simp [ckTag, hck]; rfl⟩⟩
        have hck_eq : lCk = 1 + 288 * (if ckTag then 1 else 0) := hck_f.1
        have hlen_rcj : (BitCodec.encode rc_j).length = 256 + lCk + lMks := by
          change (BitCodec.encode rc_j.senderRatchetKey ++ (BitCodec.encode rc_j.chainKey ++ BitCodec.encode rc_j.messageKeys)).length = _
          rw [List.length_append, List.length_append, hlen_srk]; dsimp only [lCk, lMks]; pm_omega
        let Pj := ((rcs_rem.take j).flatMap fun rc => true :: BitCodec.encode rc).length
        let Pj1 := ((rcs_rem.take (j + 1)).flatMap fun rc => true :: BitCodec.encode rc).length
        have hPj1_eq : Pj1 = Pj + 1 + (BitCodec.encode rc_j).length := flatMap_take_succ BitCodec.encode rcs_rem hj_lt
        have hsegCk := hseg3.right.of_pos (by rw [hlen_srk] : S0 + Pj + 1 + (BitCodec.encode rc_j.senderRatchetKey).length = S0 + Pj + 257)
        obtain ⟨tl, htl⟩ := hck_f.2; obtain ⟨hS257_lt, hck_bit⟩ := (hsegCk.left.of_eq htl).head
        have hS_eq : S0 + Pj + 257 + lCk + lMks = S0 + Pj1 := by rw [hPj1_eq, hlen_rcj]; pm_omega
        det_split hbody [skipRcBodyCode] => [hbSrk, hbBit, hbRest, hbMks, hbTag]
        refine detTAt_intro fun s hRs => ?_
        have hSs : s.data.regs xS = S0 + Pj := hRs.s; have hf257 : Fits w (S0 + Pj + 257) := R.fL (by pm_omega)
        sp_step_ns 5 hbSrk [skipRcSrkCode] [hSs, show (1 : Nat) <<< 8 + 1 = 257 from rfl] => s1 hq1 hr1 hm1
        have hRs1 : R.st (S0 + Pj + 257) s1 :=
          readSt_sym_nsS hRs hq1 hr1 (by csym_reg hr1 [hSs, show (1 : Nat) <<< 8 + 1 = 257 from rfl]) hm1
        tb_step (readBit_detTB R hbBit (S0 + Pj + 257) hS257_lt) hRs1 => s2 ⟨hR2, hm2, hu3_2, hk2⟩
        have hS2 := hR2.s; have hu3_2' : s2.data.regs u3 = (if ckTag then 1 else 0) := hu3_2.trans (by rw [hck_bit])
        have hf_mul : Fits w (288 * (if ckTag then 1 else 0)) := fits_two_pow_le hw (by split <;> pm_omega)
        have hf_ck : Fits w (S0 + Pj + 257 + 1 + 288 * (if ckTag then 1 else 0)) := R.fL (by pm_omega)
        sp_step_ns 5 hbRest [skipRcCkRestCode] [hS2, hu3_2', show (9 : Nat) <<< 5 = 288 from rfl] => s3 hq3 hr3 hm3
        have hms3 : s3.data.mem = s.data.mem := hm3.trans (hm2.trans hm1)
        have hRs3 : R.st (S0 + Pj + 257 + lCk) s3 :=
          readSt_sym_nsS hR2 hq3 hr3 (by csym_reg hr3 [hS2, hu3_2', show (9 : Nat) <<< 5 = 288 from rfl]; pm_omega) hm3
        tb_step (skipMks_detTB R hbMks (S0 + Pj + 257 + lCk) rc_j.messageKeys hsegCk.right) hRs3 => s4 ⟨hR4, hm4, hH4⟩
        tb_end (skipTagCheck_detTB R hbTag (S0 + Pj1) hSPj1_lt) (by dsimp only [lMks] at hS_eq; rwa [← hS_eq]) => s5 ⟨hR5, hm5, hu3, hu4, hk5⟩
        exact ⟨hR5, hm5.trans (hm4.trans hms3), (hk5 regHp (by decide)).trans (hH4.trans
          ((csym_reg_keep hr3 regHp).trans ((hk2 regHp (by decide) (by decide)).trans (csym_reg_keep hr1 regHp)))), hu3, hu4⟩

private theorem readRcsStage_detTB {ℓ : Nat} {Pt : Type} [BitCodec Pt] {o : Nat} (R : ReadCtx w)
    (hp_lim : Nat) (hb : BlockAt p o (readRcsStageCode R.dst o)) (S0 : Nat) (rcs : List ReceiverChain)
    (hfmks : ∀ rc ∈ rcs.take 5, Fits w rc.messageKeys.length)
    (hseg : SegAt R.bs_all S0 (BitCodec.encode rcs))
    (hfh : Fits w (hp_lim + 2 + ((rcs.take 5).map (rcWords w)).sum + 30))
    (hB : hp_lim + 2 + ((rcs.take 5).map (rcWords w)).sum + 30 < R.B0) :
    RDet R o 936 (fun c => R.st S0 c ∧ c.data.regs regHp ≤ hp_lim)
      (fun c c' => R.st (S0 + (BitCodec.encode rcs).length) c' ∧ c.data.regs regHp ≤ c'.data.regs regHp ∧
        c'.data.regs regHp ≤ c.data.regs regHp + (2 + ((rcs.take 5).map (rcWords w)).sum) ∧
        RRepr w (R.hp0 + 30) (c'.data.regs regHp) c'.data.mem
          (.list (drRecvChainT (ℓ := ℓ) (Pt := Pt))) ((rcs.take 5).map evalRecvChain) (c'.data.mem (R.hp0 + 20)) ∧
        StageMod R.hp0 20 (c.data.regs regHp) c.data.mem c'.data.mem)
      (125 + ((rcs.take 5).map fun rc => 3600 + (rc.messageKeys.map fun mk => 1800 + 26 * mk.seed.length).sum).sum +
        ((rcs.drop 5).map fun rc => 200 + (rc.messageKeys.map fun mk => 100 + 26 * mk.seed.length).sum).sum) := by
  have henc : BitCodec.encode rcs = ((rcs.take 5).flatMap fun rc => true :: BitCodec.encode rc) ++
      (((rcs.drop 5).flatMap fun rc => true :: BitCodec.encode rc) ++ [false]) := by
    rw [encodeList_eq_flatMap rcs]; conv_lhs => rw [← List.take_append_drop 5 rcs, List.flatMap_append]; simp only [List.append_assoc]
  let P_take5 := ((rcs.take 5).flatMap fun rc => true :: BitCodec.encode rc).length
  have hlen_rcs : (BitCodec.encode rcs).length = P_take5 + (((rcs.drop 5).flatMap fun rc => true :: BitCodec.encode rc) ++ [false]).length := by
    rw [henc, List.length_append]
  det_split hb [readRcsStageCode] => [hbT5, hbSkip]
  det_intro c => ⟨hR0, hh_lim⟩
  tb_step (readRcsTake5_detTB (ℓ := ℓ) (Pt := Pt) R hp_lim hbT5 S0 rcs hfmks hseg hfh hB)
    ⟨hR0, hh_lim⟩ => c1 ⟨hR1, hge1, hle1, hRepr1, hmod1⟩
  tb_end (skipRcTail_detTB R hbSkip (S0 + P_take5) (rcs.drop 5) (hseg.of_eq henc).right) hR1 => c2 ⟨hR2, hm2, hH2⟩
  exact ⟨by rwa [show S0 + P_take5 + (((rcs.drop 5).flatMap fun rc => true :: BitCodec.encode rc) ++ [false]).length =
        S0 + (BitCodec.encode rcs).length by dsimp only [P_take5] at hlen_rcs ⊢; pm_omega] at hR2,
    hH2.symm ▸ hge1, hH2.symm ▸ hle1, hm2.symm ▸ hH2.symm ▸ hRepr1,
    fun x hx h20 hsp => by rw [hm2]; exact hmod1 x hx h20 hsp⟩

/-! ## 9. Spine wiring (`splitFinCode`), full `ghostStateSplitFin`, `wideSum = 0`, and `InlineTbl` -/

theorem ghostSplitEval_eq {ℓ : Nat} {Pt : Type} (g : GhostState (List (BitVec 8))) :
    let st := g.session
    ghostSplitEval (ℓ := ℓ) (Pt := Pt) g =
      (partyToBool g.party, (st.sessionVersion, (st.localIdentity, (st.remoteIdentity, (st.rootKey,
        (st.previousCounter, (st.pendingPreKey, (g.epoch, (g.chainEpochs,
          (st.senderChain.map evalSenderChain, ((st.receiverChains.take 5).map evalRecvChain, st.pqRatchetState))))))))))) := by
  unfold ghostSplitEval; dsimp only []; congr 1

theorem valFitsW_ghostSplitEval {ℓ : Nat} {Pt : Type} [BitCodec Pt] {w : Nat} {g : GhostState (List (BitVec 8))}
    (hVF : ValFitsW w (@sEnc (atomicSig ℓ Pt) _) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostSplitEval (ℓ := ℓ) (Pt := Pt) g)) :
    Fits w g.epoch ∧ Fits w g.chainEpochs.length ∧ (∀ e ∈ g.chainEpochs, Fits w e) ∧
    (∀ rc ∈ g.session.receiverChains.take 5, Fits w rc.messageKeys.length) ∧ Fits w (BitCodec.encode g.session.pqRatchetState).length := by
  rw [ghostSplitEval_eq] at hVF
  obtain ⟨_, _, _, _, _, _, _, hf_ep, ⟨hf_cel, hf_ce⟩, _, ⟨_, hf_rcs⟩, hf_pq⟩ := hVF
  refine ⟨hf_ep, hf_cel, hf_ce, fun rc hrc => ?_, hf_pq⟩
  simpa only [evalRecvChain, List.length_map] using (hf_rcs _ (List.mem_map_of_mem hrc)).2.2.1

theorem rcWords_sum_le_extra {w : Nat} (hw : 16 ≤ w) (l : List ReceiverChain) :
    (l.map (rcWords w)).sum ≤ (l.map fun rc => 3600 + (rc.messageKeys.map fun mk => 1800 + 26 * mk.seed.length).sum).sum := by
  simpa only [Nat.one_mul] using list_sum_map_le l (rcWords w)
    (fun rc => 3600 + (rc.messageKeys.map fun mk => 1800 + 26 * mk.seed.length).sum) 1 fun rc => by
      have h1 := rcWords_le hw rc
      have h2 := list_sum_map_le rc.messageKeys (fun _ => 24) (fun mk => 1800 + 26 * mk.seed.length) 1 (fun _ => by pm_omega)
      simp only [List.map_const', List.sum_replicate, smul_eq_mul, Nat.one_mul] at h2; pm_omega

theorem cEps_words_le_extra (l : List Nat) : 2 * l.length ≤ (l.map fun e => 39 * (bits e / 4) + 210).sum := by
  have h := list_sum_map_le l (fun _ => 2) (fun e => 39 * (bits e / 4) + 210) 1 (fun _ => by pm_omega)
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, Nat.one_mul] at h; pm_omega

@[expose] def wireLinkStepCode : RIs := [.bin .add u2 u1 u4, .bin .add u1 u1 u5, .store u2 u1]

/-- Wire the 10 spine link cells `mem[hp0 + 2*k + 1] := hp0 + 2*(k + 1)` (`k = 0..9`, `35` instrs). -/
@[expose] def splitFinCode (dst : Nat) : RIs :=
  ([.const u1 dst, .bin .add u1 regFp u1, .load u1 u1, .const u4 1, .const u5 2] : RIs) ++
  wireLinkStepCode ++ wireLinkStepCode ++ wireLinkStepCode ++ wireLinkStepCode ++ wireLinkStepCode ++
  wireLinkStepCode ++ wireLinkStepCode ++ wireLinkStepCode ++ wireLinkStepCode ++ wireLinkStepCode

@[simp] theorem wireLinkStepCode_length : wireLinkStepCode.length = 3 := rfl
@[simp] theorem splitFinCode_length (dst : Nat) : (splitFinCode dst).length = 35 := rfl

/-- All 12 spine payload `Repr`s in `[hp0 + 30, h)` at `m (hp0 + slot)`. -/
@[expose] def AllSpineRepr {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    (w hp0 h : Nat) (m : Nat → Nat) (g : GhostState (List (BitVec 8))) : Prop :=
  let st := g.session; let enc := @sEnc (atomicSig ℓ Pt) _
  Repr w enc (hp0 + 30) h m .bool (partyToBool g.party) (m (hp0 + 0)) ∧
  Repr w enc (hp0 + 30) h m (.base .u32) st.sessionVersion (m (hp0 + 2)) ∧
  Repr w enc (hp0 + 30) h m (.base .idKey) st.localIdentity (m (hp0 + 4)) ∧
  Repr w enc (hp0 + 30) h m (.opt (.base .idKey)) st.remoteIdentity (m (hp0 + 6)) ∧
  Repr w enc (hp0 + 30) h m (.base .bv256) st.rootKey (m (hp0 + 8)) ∧
  Repr w enc (hp0 + 30) h m (.base .u32) st.previousCounter (m (hp0 + 10)) ∧
  Repr w enc (hp0 + 30) h m .bool st.pendingPreKey (m (hp0 + 12)) ∧
  Repr w enc (hp0 + 30) h m .nat g.epoch (m (hp0 + 14)) ∧
  Repr w enc (hp0 + 30) h m (.list .nat) g.chainEpochs (m (hp0 + 16)) ∧
  Repr w enc (hp0 + 30) h m (.opt (drSenderChainT (ℓ := ℓ) (Pt := Pt))) (st.senderChain.map evalSenderChain) (m (hp0 + 18)) ∧
  Repr w enc (hp0 + 30) h m (.list (drRecvChainT (ℓ := ℓ) (Pt := Pt))) ((st.receiverChains.take 5).map evalRecvChain) (m (hp0 + 20)) ∧
  Repr w enc (hp0 + 30) h m (.base (.bytes 32)) st.pqRatchetState (m (hp0 + 21))

private theorem wireStep_detTB {o B0 : Nat} (hb : BlockAt p o wireLinkStepCode) (cur : Nat)
    (hf : Fits w (cur + 2)) (hB : cur + 1 < B0) :
    DetTB (spec := spec) w M p o 3
      (fun c => c.data.regs u1 = cur ∧ c.data.regs u4 = 1 ∧ c.data.regs u5 = 2)
      (fun c c' => c'.queries = c.queries ∧ c'.data.regs regFp = c.data.regs regFp ∧
        c'.data.regs regHp = c.data.regs regHp ∧ c'.data.regs u1 = cur + 2 ∧ c'.data.regs u4 = 1 ∧
        c'.data.regs u5 = 2 ∧ c'.data.mem = Function.update c.data.mem (cur + 1) (cur + 2)) 3 (fun _ => B0) := by
  have hf1 : Fits w (cur + 1) := fits_mono hf (by pm_omega)
  det_intro c => ⟨hu1, hu4, hu5⟩
  sp_end hb [wireLinkStepCode] [hu1, hu4, hu5] => c' hq hr hm
  csym_eval [hu1, hu4, hu5] at hm
  exact ⟨hq, csym_reg_keep hr regFp, csym_reg_keep hr regHp, by csym_reg hr [hu1, hu5],
    (csym_reg_keep hr u4).trans hu4, (csym_reg_keep hr u5).trans hu5, hm⟩

private theorem splitFin_detTB {ℓ : Nat} {Pt : Type} [BitCodec Pt] {o : Nat} (R : ReadCtx w)
    (hb_base : Nat) (hb : BlockAt p o (splitFinCode R.dst)) (S_end : Nat) (g : GhostState (List (BitVec 8)))
    (_hhb0 : 0 < hb_base) (hhb_hp0 : hb_base ≤ R.hp0) :
    RDet R o 35
      (fun c => R.st S_end c ∧ AllSpineRepr (ℓ := ℓ) (Pt := Pt) w R.hp0 (c.data.regs regHp) c.data.mem g)
      (fun c c' => c'.queries = R.q0 ∧ c'.data.regs regFp = R.fp ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.mem (R.fp + R.dst) = R.hp0 ∧ (∀ x, x < R.hp0 → x ≠ R.fp + R.dst → c'.data.mem x = R.m0 x) ∧
        RRepr w hb_base (c'.data.regs regHp) c'.data.mem
          (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostSplitEval (ℓ := ℓ) (Pt := Pt) g) R.hp0) 35 := by
  have hw := R.hw; have hB0 := R.hB0; have hd_fp := R.hd_fp; have hf_dst : Fits w R.dst := fits_mono hd_fp (by pm_omega)
  det_split hb [splitFinCode] => [hbPre, hbw0, hbw1, hbw2, hbw3, hbw4, hbw5, hbw6, hbw7, hbw8, hbw9]
  have hbw : ∀ k < 10, BlockAt p (o + 5 + 3 * k) wireLinkStepCode := fun k hk => by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 by pm_omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  det_intro c => ⟨hR0, hAllR⟩
  have hfp := hR0.fp; have hdst := hR0.dst; have hfpa := hR0.fpa; have hahp := hR0.ahp
  have hdb : R.fp + R.dst < R.B0 := by pm_omega
  sp_step_ns 5 hbPre [] [hfp, hdst] => c0 hq0 hr0 hm0
  let WireInv (k : Nat) (s : RAMCfg numRegs) : Prop :=
    s.queries = R.q0 ∧ s.data.regs regFp = R.fp ∧ s.data.regs regHp = c.data.regs regHp ∧
    s.data.regs u1 = R.hp0 + 2 * k ∧ s.data.regs u4 = 1 ∧ s.data.regs u5 = 2 ∧
    (∀ j < k, s.data.mem (R.hp0 + (2 * j + 1)) = R.hp0 + (2 * j + 2)) ∧
    (∀ x, (∀ j < k, x ≠ R.hp0 + (2 * j + 1)) → s.data.mem x = c.data.mem x)
  have hW0 : WireInv 0 c0 :=
    ⟨hq0.trans hR0.1, (csym_reg_keep hr0 regFp).trans hfp, csym_reg_keep hr0 regHp,
     by csym_reg hr0 [hfp, hdst]; pm_omega, by csym_reg hr0 [], by csym_reg hr0 [],
     fun _ hj => absurd hj (Nat.not_lt_zero _), fun x _ => congrFun hm0 x⟩
  have hRun : ∀ rem, rem ≤ 10 → ∀ s, WireInv (10 - rem) s →
      DetTAt (spec := spec) w M p (o + 5 + 3 * (10 - rem)) (3 * rem) s (WireInv 10) (3 * rem) R.B0 := by
    intro rem; induction rem with
    | zero => intro _ s hs; exact detTAt_reidx (detTAt_straight_end (o1 := o + 35) (code := []) (p := p)
        (fun _ h => absurd h (Nat.not_lt_zero _)) trivial trivial hs rfl rfl le_rfl) (by pm_omega) rfl le_rfl
    | succ r ih =>
      intro hr s hIk; set k := 10 - (r + 1)
      tb_step (wireStep_detTB (hbw k (by pm_omega)) (R.hp0 + 2 * k) (R.fh (by pm_omega)) (by pm_omega))
        ⟨hIk.2.2.2.1, hIk.2.2.2.2.1, hIk.2.2.2.2.2.1⟩ => s' ⟨hq', hFp', hH', hu1', hu4', hu5', hm'⟩
      refine detTAt_reidx (ih (by pm_omega) s' ?_) (by pm_omega) (by pm_omega) (by pm_omega)
      rw [show 10 - r = k + 1 by pm_omega]
      exact ⟨hq'.trans hIk.1, hFp'.trans hIk.2.1, hH'.trans hIk.2.2.1, by pm_omega, hu4', hu5',
        fun j hj => by
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
          · rw [hm', Function.update_of_ne (by pm_omega)]; exact hIk.2.2.2.2.2.2.1 j hlt
          · rw [hm', show R.hp0 + 2 * k + 1 = R.hp0 + (2 * k + 1) by pm_omega, Function.update_self]; pm_omega,
        fun x hx => by
          rw [hm', Function.update_of_ne (by have := hx k (Nat.lt_succ_self k); pm_omega)]
          exact hIk.2.2.2.2.2.2.2 x fun j hj => hx j (Nat.lt_trans hj (Nat.lt_succ_self k))⟩
  tb_end (detTAt_intro fun s hs => hRun 10 le_rfl s hs) hW0 => c' ⟨hq', hFp', hH_eq, _, _, _, hlinks, hother⟩
  clear hW0 hRun hbw hbw0 hbw1 hbw2 hbw3 hbw4 hbw5 hbw6 hbw7 hbw8 hbw9 hr0 hm0 hq0
  have hH_ge := hR0.hp
  have hag30 : AgreeOn (R.hp0 + 30) (c.data.regs regHp) c.data.mem c'.data.mem := fun x hx1 _ => hother x fun j hj => by pm_omega
  have hlift : ∀ (s : Nat) {t : Ty (atomicSig ℓ Pt)} {v : t.denote}, (s % 2 = 0 ∨ s = 21) →
      RRepr w (R.hp0 + 30) (c.data.regs regHp) c.data.mem t v (c.data.mem (R.hp0 + s)) →
      RRepr w hb_base (c'.data.regs regHp) c'.data.mem t v (c'.data.mem (R.hp0 + s)) := fun s {t} {v} hs hR => by
    rw [hH_eq, hother (R.hp0 + s) fun j hj => by pm_omega]
    exact rLift hR (Nat.le_trans hhb_hp0 (Nat.le_add_right R.hp0 30)) le_rfl hag30
  have mkS : ∀ (k : Nat) {t u : Ty (atomicSig ℓ Pt)} {va : t.denote} {vb : u.denote} (hk : k < 10),
      RRepr w (R.hp0 + 30) (c.data.regs regHp) c.data.mem t va (c.data.mem (R.hp0 + 2 * k)) →
      RRepr w hb_base (c'.data.regs regHp) c'.data.mem u vb (R.hp0 + (2 * k + 2)) →
      RRepr w hb_base (c'.data.regs regHp) c'.data.mem (.prod t u) (va, vb) (R.hp0 + 2 * k) :=
    fun k _ _ _ _ hk ha hb' =>
      ⟨by pm_omega, by pm_omega, by rw [hH_eq]; pm_omega, hlift (2 * k) (Or.inl (Nat.mul_mod_right 2 k)) ha,
       by rw [Nat.add_assoc, hlinks k hk]; exact hb'⟩
  obtain ⟨r0, r2, r4, r6, r8, r10, r12, r14, r16, r18, r20, r21⟩ := hAllR
  refine ⟨hq', hFp', hH_eq, (hother (R.fp + R.dst) fun j hj => by pm_omega).trans hdst,
    fun x hx hne => (hother x fun j hj => by pm_omega).trans (hR0.2.2.2.2.2.2.2.2.2.1 x hx hne), ?_⟩
  rw [ghostSplitEval_eq g]
  have p10 : RRepr w hb_base (c'.data.regs regHp) c'.data.mem
      (.prod (.list (drRecvChainT (ℓ := ℓ) (Pt := Pt))) (.base (.bytes 32)))
      ((g.session.receiverChains.take 5).map evalRecvChain, g.session.pqRatchetState) (R.hp0 + 20) :=
    ⟨by pm_omega, by pm_omega, by rw [hH_eq]; pm_omega, hlift 20 (by pm_omega) r20,
     by rw [show (R.hp0 + 20) + 1 = R.hp0 + 21 by pm_omega]; exact hlift 21 (by pm_omega) r21⟩
  simpa only [Nat.mul_zero, Nat.add_zero] using
    mkS 0 (by decide) r0 <| mkS 1 (by decide) r2 <| mkS 2 (by decide) r4 <| mkS 3 (by decide) r6 <|
    mkS 4 (by decide) r8 <| mkS 5 (by decide) r10 <| mkS 6 (by decide) r12 <|
    mkS 7 (by decide) r14 <| mkS 8 (by decide) r16 <| mkS 9 (by decide) r18 p10

/-- Full finisher for `.ghostStateSplit` (`2,214` instructions, `0` wide bits). -/
@[expose] def ghostStateSplitFin (w dst oF : Nat) : RIs :=
  splitSetupCode w dst ++ readBitToSpineCode dst 0 ++ readRawToSpineCode 5 dst 2 (oF + 50) ++
  readRawToSpineCode 8 dst 4 (oF + 114) ++ readRemIdStageCode dst (oF + 178) ++
  readRawToSpineCode 8 dst 8 (oF + 272) ++ readRawToSpineCode 5 dst 10 (oF + 336) ++
  readScStageCode dst (oF + 400) ++ readRcsStageCode dst (oF + 722) ++
  readBitToSpineCode dst 12 ++ readPqStStageCode dst (oF + 1688) ++
  readEpStageCode dst (oF + 1817) ++ readCEpsStageCode dst (oF + 1932) ++ splitFinCode dst

@[simp] theorem ghostStateSplitFin_length (w dst oF : Nat) : (ghostStateSplitFin w dst oF).length = 2214 := by
  clen ghostStateSplitFin [splitSetupCode_length, readBitToSpineCode_length, readRawToSpineCode_length,
    readRemIdStageCode_length, readScStageCode_length, readRcsStageCode_length, readPqStStageCode_length,
    readEpStageCode_length, readCEpsStageCode_length, splitFinCode_length]

/-- Cumulative linear stage-preservation relation (replaces the quadratic `stageMod_repr` triangle). -/
private def StagePres (hp0 : Nat) (excl : List Nat) (h1 h2 : Nat) (m1 m2 : Nat → Nat) : Prop :=
  hp0 + 30 ≤ h1 ∧ h1 ≤ h2 ∧ AgreeOn (hp0 + 30) h1 m1 m2 ∧
  ∀ s < 22, s ∉ excl → m2 (hp0 + s) = m1 (hp0 + s)

private theorem stagePres_refl {hp0 h : Nat} {m : Nat → Nat} (hh : hp0 + 30 ≤ h) :
    StagePres hp0 [] h h m m := ⟨hh, le_rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private theorem stagePres_cons {hp0 slot h1 h2 h3 : Nat} {ws : List Nat} {m1 m2 m3 : Nat → Nat}
    (hmod : StageMod hp0 slot h1 m1 m2) (hh1 : hp0 + 30 ≤ h1) (hge : h1 ≤ h2)
    (hp : StagePres hp0 ws h2 h3 m2 m3) (hslot : slot < 22 := by decide) : StagePres hp0 (slot :: ws) h1 h3 m1 m3 := by
  obtain ⟨_, h23, hag, hsp⟩ := hp
  refine ⟨hh1, le_trans hge h23, fun x hx1 hx2 => (hag x hx1 (lt_of_lt_of_le hx2 hge)).trans
    (hmod x hx2 (by pm_omega) (Or.inr hx1)), fun s hs hns => ?_⟩
  simp only [List.mem_cons, not_or] at hns
  exact (hsp s hs hns.2).trans (hmod (hp0 + s) (by pm_omega) (by pm_omega) (Or.inl (by pm_omega)))

private theorem StagePres.lift {S : Sig} {w hp0 h1 h2 s : Nat} {ws : List Nat}
    {enc : (b : S.Base) → S.den b → List Bool} {m1 m2 : Nat → Nat} {t : Ty S} {v : t.denote}
    (hp : StagePres hp0 ws h1 h2 m1 m2)
    (hR : Repr w enc (hp0 + 30) h1 m1 t v (m1 (hp0 + s)))
    (hs : s < 22 := by decide) (hns : s ∉ ws := by decide) :
    Repr w enc (hp0 + 30) h2 m2 t v (m2 (hp0 + s)) := by
  rw [hp.2.2.2 s hs hns]; exact Repr_transfer w enc hp.2.2.1 hp.2.1 t v _ hR

private def SplitPart1Post {ℓ : Nat} {Pt : Type} [BitCodec Pt] (w hp0 hL7 : Nat)
    (m : Nat → Nat) (h : Nat) (g : GhostState (List (BitVec 8))) : Prop :=
  let st := g.session
  h ≤ hL7 ∧
  RRepr (ℓ := ℓ) (Pt := Pt) w (hp0 + 30) h m .bool (partyToBool g.party) (m (hp0 + 0)) ∧
  RRepr (ℓ := ℓ) (Pt := Pt) w (hp0 + 30) h m (.base .u32) st.sessionVersion (m (hp0 + 2)) ∧
  RRepr (ℓ := ℓ) (Pt := Pt) w (hp0 + 30) h m (.base .idKey) st.localIdentity (m (hp0 + 4)) ∧
  RRepr (ℓ := ℓ) (Pt := Pt) w (hp0 + 30) h m (.opt (.base .idKey)) st.remoteIdentity (m (hp0 + 6)) ∧
  RRepr (ℓ := ℓ) (Pt := Pt) w (hp0 + 30) h m (.base .bv256) st.rootKey (m (hp0 + 8)) ∧
  RRepr (ℓ := ℓ) (Pt := Pt) w (hp0 + 30) h m (.base .u32) st.previousCounter (m (hp0 + 10)) ∧
  RRepr (ℓ := ℓ) (Pt := Pt) w (hp0 + 30) h m (.opt (drSenderChainT (ℓ := ℓ) (Pt := Pt))) (st.senderChain.map evalSenderChain) (m (hp0 + 18))

private def splitSeg7 (g : GhostState (List (BitVec 8))) : List Bool :=
  BitCodec.encode g.session.receiverChains ++
    ([g.session.pendingPreKey] ++ (BitCodec.encode g.session.pqRatchetState ++
      (BitCodec.encode g.epoch ++ BitCodec.encode g.chainEpochs)))

private def splitSeg0 (g : GhostState (List (BitVec 8))) : List Bool :=
  [partyToBool g.party] ++ (BitCodec.encode g.session.sessionVersion ++
    (BitCodec.encode g.session.localIdentity ++ (BitCodec.encode g.session.remoteIdentity ++
      (BitCodec.encode g.session.rootKey ++ (BitCodec.encode g.session.previousCounter ++
        (BitCodec.encode g.session.senderChain ++ splitSeg7 g))))))

private theorem ghostSplitPart1_detTB {ℓ : Nat} {Pt : Type} [BitCodec Pt] {oF : Nat}
    (R : ReadCtx w) (g : GhostState (List (BitVec 8))) (hb_base g_ptr : Nat)
    (hb : BlockAt p oF (splitSetupCode w R.dst ++ readBitToSpineCode R.dst 0 ++
      readRawToSpineCode 5 R.dst 2 (oF + 50) ++ readRawToSpineCode 8 R.dst 4 (oF + 114) ++
      readRemIdStageCode R.dst (oF + 178) ++ readRawToSpineCode 8 R.dst 8 (oF + 272) ++
      readRawToSpineCode 5 R.dst 10 (oF + 336) ++ readScStageCode R.dst (oF + 400)))
    (ha_eq : R.a = g_ptr + 1) (hfp_hb : R.fp + R.dst + 2 ≤ hb_base)
    (hblob : BlobAt w R.m0 hb_base R.hp0 g_ptr R.bs_all) (hslot1 : R.m0 (R.fp + (R.dst + 1)) = g_ptr)
    (hsg0 : SegAt R.bs_all 0 (splitSeg0 g))
    (hfit_B : ∀ x ≤ R.B0, Fits w x)
    (hL7_B0 : R.hp0 + 30 + (1 + wordsFor w 32) + (1 + wordsFor w 256) + 18 + (1 + wordsFor w 256) + (1 + wordsFor w 32) + 61 + 62 ≤ R.B0) :
    let st := g.session
    let S7 := 1 + 32 + 256 + (BitCodec.encode st.remoteIdentity).length + 256 + 32 + (BitCodec.encode st.senderChain).length
    let hL7 := R.hp0 + 30 + (1 + wordsFor w 32) + (1 + wordsFor w 256) + 18 + (1 + wordsFor w 256) + (1 + wordsFor w 32) + 61
    RDet R oF 722
      (fun c => c.queries = R.q0 ∧ c.data.regs regFp = R.fp ∧ c.data.regs regHp = R.hp0 ∧ c.data.mem = R.m0)
      (fun _ c7 => R.st S7 c7 ∧ SplitPart1Post (ℓ := ℓ) (Pt := Pt) w R.hp0 hL7 c7.data.mem (c7.data.regs regHp) g) 8924 := by
  intro st S7 hL7; unfold splitSeg0 at hsg0
  let s4 := BitCodec.encode st.remoteIdentity
  have hsg1 := hsg0.right.of_pos (show 0 + 1 = 1 by rfl)
  have hsg2 := hsg1.right.of_pos (by rw [encode_bv_length])
  have hsg3 := hsg2.right.of_pos (by rw [encode_identityKey_len])
  have hsg4 := hsg3.right
  have hsg5 := hsg4.right.of_pos (by rw [encode_bv_length])
  have hsg6 := hsg5.right.of_pos (by rw [encode_bv_length])
  let hL0 := R.hp0 + 30; let hL2 := hL0 + (1 + wordsFor w 32); let hL3 := hL2 + (1 + wordsFor w 256)
  let hL4 := hL3 + 18; let hL5 := hL4 + (1 + wordsFor w 256); let hL6 := hL5 + (1 + wordsFor w 32)
  det_split hb => [hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8]
  refine detTAt_intro fun c hc => ?_
  tb_step (splitSetup_detTB R hb1 hb_base g_ptr rfl ha_eq hfp_hb hblob hslot1) hc => c0 ⟨hR0, hH0, _⟩
  tb_step (readBoolStage_detTB (ℓ := ℓ) (Pt := Pt) R hb2 0 (partyToBool g.party) hsg0.left) hR0 => c1 ⟨hR1, hH1, r0_1, _⟩
  tb_step (readRawStageW (ℓ := ℓ) (Pt := Pt) R 4 hL0 .u32 st.sessionVersion hb3 1
      (encode_bv_length _) hsg1.left hfit_B (by dsimp only [hL0]; simp only [Nat.reduceMul]; pm_omega)) ⟨hR1, by rw [hH1, hH0]⟩ => c2 ⟨hR2, hge2, hle2, r2_2, hm2⟩
  simp only [Nat.reduceMul] at hle2
  tb_step (readRawStageW (ℓ := ℓ) (Pt := Pt) R 32 hL2 .idKey st.localIdentity hb4 33
      (encode_identityKey_len _) hsg2.left hfit_B (by dsimp only [hL2, hL0]; simp only [Nat.reduceMul]; pm_omega)) ⟨hR2, by dsimp only [hL2]; pm_omega⟩ => c3 ⟨hR3, hge3, hle3, r4_3, hm3⟩
  simp only [Nat.reduceMul] at hle3
  tb_step (readRemIdStage_detTB (ℓ := ℓ) (Pt := Pt) R hL3 hb5 289 st.remoteIdentity hsg3.left
      (hfit_B _ (by dsimp only [hL3, hL2, hL0]; pm_omega)) (by dsimp only [hL3, hL2, hL0]; pm_omega))
    ⟨hR3, by dsimp only [hL3]; pm_omega⟩ => c4 ⟨hR4, hge4, hle4, r6_4, hm4⟩
  tb_step (readRawStageW (ℓ := ℓ) (Pt := Pt) R 32 hL4 .bv256 st.rootKey hb6 (289 + s4.length)
      (encode_bv_length _) hsg4.left hfit_B (by dsimp only [hL4, hL3, hL2, hL0]; simp only [Nat.reduceMul]; pm_omega)) ⟨hR4, by dsimp only [hL4]; pm_omega⟩ => c5 ⟨hR5, hge5, hle5, r8_5, hm5⟩
  simp only [Nat.reduceMul] at hle5
  tb_step (readRawStageW (ℓ := ℓ) (Pt := Pt) R 4 hL5 .u32 st.previousCounter hb7 (289 + s4.length + 256)
      (encode_bv_length _) hsg5.left hfit_B (by dsimp only [hL5, hL4, hL3, hL2, hL0]; simp only [Nat.reduceMul]; pm_omega)) ⟨hR5, by dsimp only [hL5]; pm_omega⟩ => c6 ⟨hR6, hge6, hle6, r10_6, hm6⟩
  simp only [Nat.reduceMul] at hle6
  tb_end (readScStage_detTB (ℓ := ℓ) (Pt := Pt) R hL6 hb8 (289 + s4.length + 256 + 32) st.senderChain hsg6.left
      (hfit_B _ (by dsimp only [hL6, hL5, hL4, hL3, hL2, hL0]; pm_omega)) (by dsimp only [hL6, hL5, hL4, hL3, hL2, hL0]; pm_omega))
    ⟨hR6, by dsimp only [hL6]; pm_omega⟩ => c7 ⟨hR7, hge7, hle7, r18_7, hm7⟩
  have pr6 := stagePres_cons hm7 hR6.hp hge7 (stagePres_refl hR7.hp)
  have pr5 := stagePres_cons hm6 hR5.hp hge6 pr6; have pr4 := stagePres_cons hm5 hR4.hp hge5 pr5
  have pr3 := stagePres_cons hm4 hR3.hp hge4 pr4; have pr2 := stagePres_cons hm3 hR2.hp hge3 pr3
  have pr1 := stagePres_cons hm2 hR1.hp hge2 pr2
  exact ⟨hR7, by dsimp only [hL7, hL6, hL5, hL4, hL3, hL2, hL0] at hle6 hle7 ⊢; pm_omega,
    pr1.lift r0_1, pr2.lift r2_2, pr3.lift r4_3, pr4.lift r6_4, pr5.lift r8_5, pr6.lift r10_6, r18_7⟩

private theorem ghostSplitPart2_detTB {ℓ : Nat} {Pt : Type} [BitCodec Pt] {oF : Nat}
    (R : ReadCtx w) (g : GhostState (List (BitVec 8))) (hb_base S7 hL7 : Nat)
    (hhb0 : 0 < hb_base) (hhb_hp0 : hb_base ≤ R.hp0)
    (hb : BlockAt p (oF + 722) (readRcsStageCode R.dst (oF + 722) ++ readBitToSpineCode R.dst 12 ++
      readPqStStageCode R.dst (oF + 1688) ++ readEpStageCode R.dst (oF + 1817) ++
      readCEpsStageCode R.dst (oF + 1932) ++ splitFinCode R.dst))
    (hsg7 : SegAt R.bs_all S7 (splitSeg7 g))
    (hf_ep : Fits w g.epoch) (hf_cel : Fits w g.chainEpochs.length) (hf_ce : ∀ e ∈ g.chainEpochs, Fits w e)
    (hf_rc_mks : ∀ rc ∈ g.session.receiverChains.take 5, Fits w rc.messageKeys.length)
    (hf_pq_enc : Fits w (BitCodec.encode g.session.pqRatchetState).length)
    (hfit_B : ∀ x ≤ R.B0, Fits w x)
    (hL12_B0 : hL7 + (2 + ((g.session.receiverChains.take 5).map (rcWords w)).sum) +
      (1 + wordsFor w (BitCodec.encode g.session.pqRatchetState).length) + (2 + 2 * g.chainEpochs.length) + 62 ≤ R.B0) :
    let st := g.session
    RDet R (oF + 722) 1492
      (fun c7 => R.st S7 c7 ∧ SplitPart1Post (ℓ := ℓ) (Pt := Pt) w R.hp0 hL7 c7.data.mem (c7.data.regs regHp) g)
      (fun _ c' => c'.queries = R.q0 ∧ c'.data.regs regFp = R.fp ∧ R.hp0 + 30 ≤ c'.data.regs regHp ∧
        c'.data.regs regHp + 62 ≤ R.B0 ∧ c'.data.mem (R.fp + R.dst) = R.hp0 ∧
        (∀ x, x < R.hp0 → x ≠ R.fp + R.dst → c'.data.mem x = R.m0 x) ∧
        RRepr w hb_base (c'.data.regs regHp) c'.data.mem (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostSplitEval (ℓ := ℓ) (Pt := Pt) g) R.hp0)
      (3076 + ((st.receiverChains.take 5).map fun rc => 3600 + (rc.messageKeys.map fun mk => 1800 + 26 * mk.seed.length).sum).sum +
        ((st.receiverChains.drop 5).map fun rc => 200 + (rc.messageKeys.map fun mk => 100 + 26 * mk.seed.length).sum).sum +
        70 * st.pqRatchetState.length + 10 * bits g.epoch + (g.chainEpochs.map fun e => 39 * (bits e / 4) + 210).sum) := by
  intro st; unfold splitSeg7 at hsg7
  let s8 := BitCodec.encode st.receiverChains; let s9 : List Bool := [st.pendingPreKey]
  let s10 := BitCodec.encode st.pqRatchetState; let s11 := BitCodec.encode g.epoch
  have hsg8 := hsg7.right; have hsg9 := hsg8.right.of_pos (show _ + s9.length = _ + 1 by rfl)
  have hsg10 := hsg9.right; have hsg11 := hsg10.right
  let hL8 := hL7 + (2 + ((st.receiverChains.take 5).map (rcWords w)).sum)
  let hL10 := hL8 + (1 + wordsFor w s10.length); let hL12 := hL10 + (2 + 2 * g.chainEpochs.length)
  det_split hb => [hb9, hb10, hb11, hb12, hb13, hb14]
  det_intro c7 => ⟨hR7, hH7_le, r0_7, r2_7, r4_7, r6_7, r8_7, r10_7, r18_7⟩
  tb_step (readRcsStage_detTB (ℓ := ℓ) (Pt := Pt) R hL7 hb9 S7 st.receiverChains hf_rc_mks hsg7.left
      (hfit_B _ (by dsimp only [st] at *; pm_omega)) (by dsimp only [st] at *; pm_omega))
    ⟨hR7, hH7_le⟩ => c8 ⟨hR8, hge8, hle8, r20_8, hm8⟩
  have hH8_le : c8.data.regs regHp ≤ hL8 := by dsimp only [hL8]; pm_omega
  tb_step (readBoolStage_detTB (ℓ := ℓ) (Pt := Pt) R hb10 (S7 + s8.length) st.pendingPreKey hsg8.left)
    hR8 => c9 ⟨hR9, hH9, r12_9, hm9⟩
  have hH9_le : c9.data.regs regHp ≤ hL8 := hH9.symm ▸ hH8_le
  tb_step (readPqStStage_detTB (ℓ := ℓ) (Pt := Pt) R hL8 hb11 (S7 + s8.length + 1) st.pqRatchetState hsg9.left
      hf_pq_enc (hfit_B _ (by dsimp only [hL10, hL8, s10, st] at *; pm_omega)) (by dsimp only [hL10, hL8, s10, st] at *; pm_omega))
    ⟨hR9, hH9_le⟩ => c10 ⟨hR10, hge10, hle10, r21_10, hm10⟩
  have hH10_le : c10.data.regs regHp ≤ hL10 := by dsimp only [hL10, s10]; pm_omega
  tb_step (readEpStage_detTB (ℓ := ℓ) (Pt := Pt) R hb12 (S7 + s8.length + 1 + s10.length) g.epoch hf_ep hsg10.left)
    hR10 => c11 ⟨hR11, hH11, r14_11, hm11⟩
  have hH11_le : c11.data.regs regHp ≤ hL10 := hH11.symm ▸ hH10_le
  tb_step (readCEpsStage_detTB (ℓ := ℓ) (Pt := Pt) R hL10 hb13 (S7 + s8.length + 1 + s10.length + s11.length) g.chainEpochs hf_cel hf_ce hsg11
      (hfit_B _ (by dsimp only [hL12, hL10, hL8, s10, st] at *; pm_omega)) (by dsimp only [hL12, hL10, hL8, s10, st] at *; pm_omega))
    ⟨hR11, hH11_le⟩ => c12 ⟨hR12, hge12, hle12, r16_12, hm12⟩
  have hH12_le : c12.data.regs regHp ≤ hL12 := by dsimp only [hL12]; pm_omega
  have pr11 := stagePres_cons hm12 hR11.hp hge12 (stagePres_refl hR12.hp)
  have pr10 := stagePres_cons hm11 hR10.hp (by pm_omega) pr11; have pr9 := stagePres_cons hm10 hR9.hp hge10 pr10
  have pr8 := stagePres_cons hm9 hR8.hp (by pm_omega) pr9; have pr7 := stagePres_cons hm8 hR7.hp hge8 pr8
  have hAll12 : AllSpineRepr (ℓ := ℓ) (Pt := Pt) w R.hp0 (c12.data.regs regHp) c12.data.mem g :=
    ⟨pr7.lift r0_7, pr7.lift r2_7, pr7.lift r4_7, pr7.lift r6_7, pr7.lift r8_7, pr7.lift r10_7,
     pr9.lift r12_9, pr11.lift r14_11, r16_12, pr7.lift r18_7, pr8.lift r20_8, pr10.lift r21_10⟩
  tb_end (splitFin_detTB (ℓ := ℓ) (Pt := Pt) R hb_base hb14 _ g hhb0 hhb_hp0) ⟨hR12, hAll12⟩ => c' ⟨hqF, hFpF, hHpF, hdstF, hlowF, hReprF⟩
  exact ⟨hqF, hFpF, by rw [hHpF]; exact hR12.hp, by rw [hHpF]; dsimp only [hL12, hL10, hL8, s10, st] at hH12_le hL12_B0 ⊢; pm_omega, hdstF, hlowF, hReprF⟩

private theorem ghostStateSplitFin_detTB (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (g : GhostState (List (BitVec 8))) (hb_base dst room oF : Nat) (hroom : 2 ≤ room) (hw : 16 ≤ w)
    (hb : BlockAt p oF (ghostStateSplitFin w dst oF)) :
    DetTB (spec := spec) w M p oF 2214
      (fun c => (0 < hb_base ∧ c.data.regs regFp + dst + room ≤ hb_base ∧ hb_base ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + ghostSplitExtra g)) ∧
        ValFitsW w (@sEnc (atomicSig ℓ Pt) _) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostSplitEval (ℓ := ℓ) (Pt := Pt) g) ∧
        RRepr w hb_base (c.data.regs regHp) c.data.mem (GhostStT (ℓ := ℓ) (Pt := Pt)) g (c.data.mem (c.data.regs regFp + (dst + 1))))
      (fun c c' => c'.queries = c.queries ∧ FinPost w (@sEnc (atomicSig ℓ Pt) _) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) hb_base dst
        (ghostSplitExtra g) ((atomicPureOps ℓ Pt).eval .ghostStateSplit g) c c')
      (ghostSplitExtra g) (fun c => c.data.regs regHp + ghostSplitExtra g) := by
  have hb' : BlockAt p oF ((splitSetupCode w dst ++ readBitToSpineCode dst 0 ++
      readRawToSpineCode 5 dst 2 (oF + 50) ++ readRawToSpineCode 8 dst 4 (oF + 114) ++
      readRemIdStageCode dst (oF + 178) ++ readRawToSpineCode 8 dst 8 (oF + 272) ++
      readRawToSpineCode 5 dst 10 (oF + 336) ++ readScStageCode dst (oF + 400)) ++
      (readRcsStageCode dst (oF + 722) ++ readBitToSpineCode dst 12 ++
      readPqStStageCode dst (oF + 1688) ++ readEpStageCode dst (oF + 1817) ++
      readCEpsStageCode dst (oF + 1932) ++ splitFinCode dst)) := by
    unfold ghostStateSplitFin at hb; simpa only [List.append_assoc] using hb
  have hbP1 := hb'.left
  have hbP2 := hb'.right
  simp only [List.length_append, splitSetupCode_length, readBitToSpineCode_length,
    readRawToSpineCode_length, readRemIdStageCode_length, readScStageCode_length, Nat.reduceAdd] at hbP2
  det_intro c => ⟨⟨hhb0, hwin, hbh, hfit⟩, hVF, ⟨_, hfL, hblob_g⟩⟩
  obtain ⟨hf_ep, hf_cel, hf_ce, hf_rc_mks, hf_pq_enc⟩ := valFitsW_ghostSplitEval hVF
  set q0 := c.queries; set fp := c.data.regs regFp; set hp0 := c.data.regs regHp; set m0 := c.data.mem
  set st := g.session; set bs_all := BitCodec.encode g; set g_ptr := m0 (fp + (dst + 1)); set a := g_ptr + 1
  change Fits w bs_all.length at hfL; change BlobAt w m0 hb_base hp0 g_ptr bs_all at hblob_g
  let B0 := hp0 + ghostSplitExtra g
  have hsg0 : SegAt bs_all 0 (splitSeg0 g) :=
    (SegAt.self bs_all).of_eq (by
      have hs8 : BitCodec.encode st.receiverChains = ((st.receiverChains.take 5).flatMap fun rc => true :: BitCodec.encode rc) ++
          ((st.receiverChains.drop 5).flatMap fun rc => true :: BitCodec.encode rc) ++ [false] := by
        rw [encodeList_eq_flatMap st.receiverChains]
        conv_lhs => rw [← List.take_append_drop 5 st.receiverChains, List.flatMap_append]
      dsimp only [bs_all, splitSeg0, splitSeg7, st]; rw [encode_ghostState_eq g, ← hs8, ← encodeList_eq_flatMap g.chainEpochs]; simp only [List.append_assoc]; rfl)
  have hsg7 : SegAt bs_all (1 + 32 + 256 + (BitCodec.encode st.remoteIdentity).length + 256 + 32 + (BitCodec.encode st.senderChain).length) (splitSeg7 g) := by
    have h0 : SegAt bs_all 0 ([partyToBool g.party] ++ (BitCodec.encode st.sessionVersion ++ (BitCodec.encode st.localIdentity ++
        (BitCodec.encode st.remoteIdentity ++ (BitCodec.encode st.rootKey ++ (BitCodec.encode st.previousCounter ++
          (BitCodec.encode st.senderChain ++ splitSeg7 g))))))) := hsg0
    exact ((((((h0.right.of_pos (show 0 + 1 = 1 by rfl)).right.of_pos (by rw [encode_bv_length])).right.of_pos
      (by rw [encode_identityKey_len])).right).right.of_pos (by rw [encode_bv_length])).right.of_pos (by rw [encode_bv_length])).right
  have hwf32 := wordsFor_32_le hw; have hwf256 := wordsFor_256_le hw
  have hwf_pq : wordsFor w (BitCodec.encode st.pqRatchetState).length ≤ 9 * st.pqRatchetState.length + 1 := by
    have := encode_bytes_len st.pqRatchetState; have := wordsFor_le_self (w := w) (L := (BitCodec.encode st.pqRatchetState).length) (by pm_omega); pm_omega
  have hrc_sum_le := rcWords_sum_le_extra hw (st.receiverChains.take 5); have hce_words_le := cEps_words_le_extra g.chainEpochs
  have hB0_big : hp0 + 30 + (1 + wordsFor w 32) + (1 + wordsFor w 256) + 18 + (1 + wordsFor w 256) + (1 + wordsFor w 32) + 61 +
      (2 + ((st.receiverChains.take 5).map (rcWords w)).sum) + (1 + wordsFor w (BitCodec.encode st.pqRatchetState).length) +
      (2 + 2 * g.chainEpochs.length) + 62 ≤ B0 := by dsimp only [B0]; unfold ghostSplitExtra; dsimp only [st] at hwf_pq hrc_sum_le ⊢; pm_omega
  let R : ReadCtx w := ⟨dst, fp, hp0, a, B0, m0, q0, bs_all, hw, hfL,
    fits_mono hfit (by unfold ghostSplitExtra; dsimp only; pm_omega),
    fits_mono hfit (by unfold ghostSplitExtra; dsimp only; pm_omega), by pm_omega⟩
  have hfit_B : ∀ x ≤ R.B0, Fits w x := fun x hx => fits_mono hfit (by dsimp only [R, B0] at hx; pm_omega)
  have hT_tot : ghostSplitExtra g = 12000 +
      ((g.session.receiverChains.take 5).map fun rc => 3600 + (rc.messageKeys.map fun mk => 1800 + 26 * mk.seed.length).sum).sum +
      ((g.session.receiverChains.drop 5).map fun rc => 200 + (rc.messageKeys.map fun mk => 100 + 26 * mk.seed.length).sum).sum +
      70 * g.session.pqRatchetState.length + 10 * bits g.epoch +
      (g.chainEpochs.map fun e => 39 * (bits e / 4) + 210).sum := rfl
  tb_step (ghostSplitPart1_detTB (ℓ := ℓ) (Pt := Pt) R g hb_base g_ptr hbP1 rfl (by dsimp only [R]; pm_omega)
      hblob_g rfl hsg0 hfit_B (by dsimp only [R]; pm_omega)) ⟨rfl, rfl, rfl, rfl⟩ => c7 ⟨hR7, hP1⟩
  tb_end (ghostSplitPart2_detTB (ℓ := ℓ) (Pt := Pt) R g hb_base _ _ hhb0 hbh hbP2
      (by simpa only [Nat.add_assoc] using hsg7) hf_ep hf_cel hf_ce hf_rc_mks hf_pq_enc hfit_B
      (by dsimp only [R]; pm_omega)) ⟨hR7, hP1⟩ => c' ⟨hqF, hFpF, hHpLo, hHpHi, hdstF, hlowF, hReprF⟩
  exact ⟨hqF, hFpF, by dsimp only [R, hp0] at hHpLo; pm_omega, by dsimp only [R, B0] at hHpHi; pm_omega, hlowF, by rw [hdstF]; exact hReprF⟩

end ReadAll

/-! ## 10. Modular `SmallP` (`wideSum N = 0`), `GenOK`, `InlineTbl`, and `OKT` -/

section SplitWide

private theorem mf_closed_all :
    maxFields readBitCode ≤ 15 ∧ maxFields skipTagCheckCode ≤ 15 ∧ maxFields rawBodyCode ≤ 15 ∧
    maxFields dbodyCode ≤ 15 ∧ maxFields bodyCode ≤ 15 ∧ maxFields emitFalseCode ≤ 15 ∧
    maxFields rdCode ≤ 15 ∧ maxFields natInitPreCode ≤ 15 ∧ maxFields nat4BodyCode ≤ 15 ∧
    maxFields nat1PrepCode ≤ 15 ∧ maxFields nat1BodyCode ≤ 15 ∧ maxFields cEpsAllocHdrCode ≤ 15 ∧
    maxFields cEpsSnocCoreCode ≤ 15 ∧ maxFields ckAllocCode ≤ 15 ∧ maxFields mksSnocCoreCode ≤ 15 ∧
    maxFields rcCheckTailCode ≤ 15 ∧ maxFields rcSnocCoreCode ≤ 15 ∧ maxFields skipMkCtrCode ≤ 15 ∧
    maxFields skipRcSrkCode ≤ 15 ∧ maxFields skipRcCkRestCode ≤ 15 ∧ maxFields remIdBoxCode ≤ 15 ∧
    maxFields scAllocCode ≤ 15 ∧ maxFields readBytesPrepCode ≤ 15 ∧ maxFields readBytesPostCode ≤ 15 ∧
    maxFields wireLinkStepCode ≤ 15 := by decide

private theorem mf_addOff_eq (r tmp : Fin numRegs) (off : Nat) :
    maxFields (addOff30Code r tmp off) = max (if off ≤ 15 then off else 15) (off - 15) := by
  simp only [addOff30Code, maxFields_cons, maxFields_nil, maxField]; split_ifs <;> pm_omega
private theorem mf_loadHp0_eq (dst : Nat) (d : Fin numRegs) (off : Nat) :
    maxFields (loadHp0OffCode dst d off) = max dst (max (if off ≤ 15 then off else 15) (off - 15)) := by
  simp only [loadHp0OffCode, mf_addOff_eq, maxFields_append, maxFields_cons, maxFields_nil, maxField]; pm_omega
private theorem mf_storeHp0_eq (dst : Nat) (s : Fin numRegs) (off : Nat) :
    maxFields (storeHp0OffCode dst s off) = max dst (max (if off ≤ 15 then off else 15) (off - 15)) := by
  simp only [storeHp0OffCode, mf_addOff_eq, maxFields_append, maxFields_cons, maxFields_nil, maxField]; pm_omega

private theorem mf_le15 {k N : Nat} (hN : 15 ≤ N) (hk : decide (k ≤ 15) = true := by rfl) : k ≤ N :=
  Nat.le_trans (of_decide_eq_true hk) hN
private theorem mf_leAdd {a c M N : Nat} (h : a + M ≤ N) (hc : decide (c ≤ M) = true := by rfl) : a + c ≤ N :=
  Nat.le_trans (Nat.add_le_add_left (of_decide_eq_true hc) a) h

private theorem mf_readRawBlob {N shift o : Nat} (hN : 15 ≤ N) (hs : shift ≤ N) (ho : o + 49 ≤ N) :
    maxFields (readRawBlobCode shift o) ≤ N := by
  have hcl := Nat.le_trans mf_closed_all.2.2.1 hN
  simp only [readRawBlobCode, readRawSegLoop, maxFields_append, maxFields_cons, maxFields_nil,
    maxField, Nat.max_le, Nat.zero_le, hcl, and_true, true_and, Nat.add_assoc, Nat.reduceAdd]
  try and_intros
  all_goals first | exact hN | exact hs | exact mf_le15 hN | exact mf_leAdd ho
private theorem mf_readRawToSpine {N shift dst slot o : Nat} (hN : 15 ≤ N) (hs : shift ≤ N)
    (hd : dst ≤ N) (hsl : slot ≤ 30) (ho : o + 49 ≤ N) :
    maxFields (readRawToSpineCode shift dst slot o) ≤ N := by
  have h1 := mf_readRawBlob hN hs ho
  simp only [readRawToSpineCode, mf_storeHp0_eq, maxFields_append, Nat.max_le, h1, true_and]
  try and_intros
  all_goals (try split_ifs) <;> first | exact hd | pm_omega
private theorem mf_skipBytes {N o : Nat} (hN : 15 ≤ N) (ho : o + 48 ≤ N) :
    maxFields (scanBytesCode o) ≤ N ∧ maxFields (skipBytesTailCode o) ≤ N := by
  have hcl := Nat.le_trans mf_closed_all.2.1 hN
  simp only [skipBytesTailCode, scanBytesCode, skipBytesScanLoop, skipBytesBodyCode,
    maxFields_append, maxFields_cons, maxFields_nil, maxField, Nat.max_le, Nat.zero_le,
    hcl, and_true, true_and, Nat.add_assoc, Nat.reduceAdd]
  try and_intros
  all_goals first | exact hN | exact mf_le15 hN | exact mf_leAdd ho
private theorem mf_readNat {N o : Nat} (hN : 15 ≤ N) (ho : o + 105 ≤ N) :
    maxFields (readNatCode o) ≤ N := by
  have ⟨_, _, _, _, _, _, hRd, hNI, hN4, hN1p, hN1, _⟩ := mf_closed_all
  have hRd := Nat.le_trans hRd hN; have hNI := Nat.le_trans hNI hN; have hN4 := Nat.le_trans hN4 hN
  have hN1p := Nat.le_trans hN1p hN; have hN1 := Nat.le_trans hN1 hN
  simp only [readNatCode, natInitCode, nat4Loop, nat1Loop, maxFields_append, maxFields_cons,
    maxFields_nil, maxField, Nat.max_le, Nat.zero_le, hRd, hNI, hN4, hN1p, hN1, and_true,
    true_and, Nat.add_assoc, Nat.reduceAdd]
  try and_intros
  all_goals first | exact hN | exact mf_le15 hN | exact mf_leAdd ho
private theorem mf_readMks {N dst o : Nat} (hN : 15 ≤ N) (hd : dst ≤ N) (ho : o + 306 ≤ N) :
    maxFields (readMksCode dst o) ≤ N := by
  have ⟨_, hST, _, hDb, _, _, _, _, _, _, _, hCEH, _, _, hMkS, _⟩ := mf_closed_all
  have hST := Nat.le_trans hST hN; have hDb := Nat.le_trans hDb hN
  have hCEH := Nat.le_trans hCEH hN; have hMkS := Nat.le_trans hMkS hN
  have h1 := (mf_skipBytes (N := N) (o := o + 107) hN (by pm_omega)).2
  have h2 := mf_readRawBlob (N := N) (shift := 5) (o := o + 174) hN (by pm_omega) (by pm_omega)
  simp only [readMksCode, mksInitCode, mksLoop, mksBodyCode, mksSnocCode, mksFinishCode,
    readSeedKeyCode, deconvLoop, mf_loadHp0_eq, mf_storeHp0_eq, maxFields_append, maxFields_cons,
    maxFields_nil, maxField, Nat.max_le, Nat.zero_le, Nat.add_assoc, Nat.reduceAdd,
    Nat.reduceLeDiff, reduceIte, Nat.reduceSub, hST, hDb, hCEH, hMkS, h1, h2, and_true, true_and]
  try and_intros
  all_goals first | exact hN | exact hd | exact mf_le15 hN | exact mf_leAdd ho
private theorem mf_readRcsStage {N dst o : Nat} (hN : 15 ≤ N) (hd : dst ≤ N) (ho : o + 936 ≤ N) :
    maxFields (readRcsStageCode dst o) ≤ N := by
  have ⟨hRB, hST, _, _, _, _, _, _, _, _, _, hCEH, _, hCkA, _, hRcT, hRcS, hSkM, hSkS, hSkC, _⟩ := mf_closed_all
  have hRB := Nat.le_trans hRB hN; have hST := Nat.le_trans hST hN; have hCEH := Nat.le_trans hCEH hN
  have hCkA := Nat.le_trans hCkA hN; have hRcT := Nat.le_trans hRcT hN; have hRcS := Nat.le_trans hRcS hN
  have hSkM := Nat.le_trans hSkM hN; have hSkS := Nat.le_trans hSkS hN; have hSkC := Nat.le_trans hSkC hN
  have h1 := mf_readRawToSpine (N := N) (shift := 8) (dst := dst) (slot := 24) (o := o + 68) hN (by pm_omega) hd (by pm_omega) (by pm_omega)
  have h2 := mf_readRawToSpine (N := N) (shift := 8) (dst := dst) (slot := 29) (o := o + 156) hN (by pm_omega) hd (by pm_omega) (by pm_omega)
  have h3 := mf_readRawBlob (N := N) (shift := 5) (o := o + 220) hN (by pm_omega) (by pm_omega)
  have h4 := mf_readMks (N := N) (dst := dst) (o := o + 302) hN hd (by pm_omega)
  have h5 := (mf_skipBytes (N := N) (o := o + 832) hN (by pm_omega)).2
  simp only [readRcsStageCode, readRcsTake5Code, rcInitCode, rcLoop, rcCheckCode, rcBodyCode,
    rcSnocCode, rcFinishCode, readCkOptCode, ckSomeBuildCode, skipRcTailCode, skipRcLoop,
    skipRcBodyCode, skipMksCode, skipMkLoop, skipMkBodyCode, mf_loadHp0_eq, mf_storeHp0_eq,
    maxFields_append, maxFields_cons, maxFields_nil, maxField, Nat.max_le, Nat.zero_le,
    Nat.add_assoc, Nat.reduceAdd, Nat.reduceLeDiff, reduceIte, Nat.reduceSub,
    hRB, hST, hCEH, hCkA, hRcT, hRcS, hSkM, hSkS, hSkC, h1, h2, h3, h4, h5, and_true, true_and]
  try and_intros
  all_goals first | exact hN | exact hd | exact mf_le15 hN | exact mf_leAdd ho

theorem sp_ghostStateSplitFin {N w dst oF : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (hd : dst + 2 ≤ N) (ho : oF + 2214 ≤ N) : SmallP N (ghostStateSplitFin w dst oF) :=
  smallP_of_maxFields_le <| by
    have ⟨hRB, hST, _, _, hBd, hEF, _, _, _, _, _, hCEH, hCES, _, _, _, _, _, _, _, hRemB, hScA, hBP, hBPo, hWL⟩ := mf_closed_all
    have hRB := Nat.le_trans hRB hN; have hST := Nat.le_trans hST hN; have hBd := Nat.le_trans hBd hN
    have hEF := Nat.le_trans hEF hN; have hCEH := Nat.le_trans hCEH hN; have hCES := Nat.le_trans hCES hN
    have hRemB := Nat.le_trans hRemB hN; have hScA := Nat.le_trans hScA hN
    have hBP := Nat.le_trans hBP hN; have hBPo := Nat.le_trans hBPo hN; have hWL := Nat.le_trans hWL hN
    have hd0 : dst ≤ N := Nat.le_trans (Nat.le_add_right dst 2) hd
    have h1 := mf_readRawToSpine (N := N) (shift := 5) (dst := dst) (slot := 2) (o := oF + 50) hN (by pm_omega) hd0 (by pm_omega) (by pm_omega)
    have h2 := mf_readRawToSpine (N := N) (shift := 8) (dst := dst) (slot := 4) (o := oF + 114) hN (by pm_omega) hd0 (by pm_omega) (by pm_omega)
    have h3 := mf_readRawBlob (N := N) (shift := 8) (o := oF + 202) hN (by pm_omega) (by pm_omega)
    have h4 := mf_readRawToSpine (N := N) (shift := 8) (dst := dst) (slot := 8) (o := oF + 272) hN (by pm_omega) hd0 (by pm_omega) (by pm_omega)
    have h5 := mf_readRawToSpine (N := N) (shift := 5) (dst := dst) (slot := 10) (o := oF + 336) hN (by pm_omega) hd0 (by pm_omega) (by pm_omega)
    have h6 := mf_readRawToSpine (N := N) (shift := 8) (dst := dst) (slot := 24) (o := oF + 424) hN (by pm_omega) hd0 (by pm_omega) (by pm_omega)
    have h7 := mf_readRawToSpine (N := N) (shift := 8) (dst := dst) (slot := 25) (o := oF + 488) hN (by pm_omega) hd0 (by pm_omega) (by pm_omega)
    have h8 := mf_readRawToSpine (N := N) (shift := 8) (dst := dst) (slot := 26) (o := oF + 552) hN (by pm_omega) hd0 (by pm_omega) (by pm_omega)
    have h9 := mf_readRawBlob (N := N) (shift := 5) (o := oF + 616) hN (by pm_omega) (by pm_omega)
    have h10 := mf_readRcsStage (N := N) (dst := dst) (o := oF + 722) hN hd0 (by pm_omega)
    have h11 := (mf_skipBytes (N := N) (o := oF + 1689) hN (by pm_omega)).1
    have h12 := mf_readNat (N := N) (o := oF + 1817) hN (by pm_omega)
    have h13 := mf_readNat (N := N) (o := oF + 1988) hN (by pm_omega)
    simp only [ghostStateSplitFin, splitSetupCode, readBitToSpineCode, readRemIdStageCode,
      remIdSomeBuildCode, readScStageCode, scSomeBuildCode, scLoadScratchCode,
      readPqStStageCode, readBytesBlobCode, copyLoop, readEpStageCode, readCEpsStageCode,
      cEpsInitCode, cEpsLoop, cEpsBodyCode, cEpsSnocCode, cEpsFinishCode, splitFinCode,
      mf_addOff_eq, mf_loadHp0_eq, mf_storeHp0_eq, maxFields_append, maxFields_cons,
      maxFields_nil, maxField, Nat.max_le, Nat.zero_le, Nat.add_assoc, Nat.reduceAdd,
      Nat.reduceLeDiff, reduceIte, Nat.reduceSub, hRB, hST, hBd, hEF, hCEH, hCES, hRemB, hScA,
      hBP, hBPo, hWL, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, and_true, true_and]
    try and_intros
    all_goals first | exact hN | exact hwN | exact hd0 | exact mf_le15 hN | exact mf_leAdd ho

/-- `ghostStateSplitFin` has **zero** wide bits (`wideSum N = 0`). -/
theorem wideSum_ghostStateSplitFin {N w dst oF : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hd : dst + 2 ≤ N) (ho : oF + 2214 ≤ N) :
    wideSum N (ghostStateSplitFin w dst oF) = 0 :=
  wideSum_of_smallP (p := ghostStateSplitFin w dst oF) hN
    (sp_ghostStateSplitFin (N := N) (w := w) (dst := dst) (oF := oF) hN hwN hd ho)

theorem finW_ghostStateSplit {N w : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    FinW N (fun _ dst oF => ghostStateSplitFin w dst oF) 2214 2 0 := fun _ dst oF hd ho =>
  ⟨ghostStateSplitFin_length w dst oF, (wideSum_ghostStateSplitFin hN hwN hd ho).le⟩

end SplitWide

section SplitTable

open Computational.Proofs.WordRAM.Compile.InlineGhostState (ghostStateJoinOp ghostStateJoinOp_OKT
  gen_ghostStateJoin genW_ghostStateJoin ghostJoinExtra_le_budget)

variable (ℓ : Nat) (Pt : Type)

@[expose] def codeGhostStateSplit (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => ghostStateSplitFin w dst oF)

theorem genW_ghostStateSplit {N w : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeGhostStateSplit w ga la) (la + 2214) (opReq ra) (La + 0) :=
  genW_un hA (finW_ghostStateSplit hN hwN) le_rfl

theorem gen_ghostStateSplit [BitCodec Pt] {w B : Nat} {M : RAMMacros} {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.ghostStateSplit))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat) (hA : GenOK w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOK w M (@sEnc (atomicSig ℓ Pt) _) B (codeGhostStateSplit w ga la) (la + 2214) (opReq ra)
      (fun ρ => Xa ρ + ghostSplitExtra (a.eval ρ)) (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.ghostStateSplit a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp only [codeGhostStateSplit, codeUn, List.length_append, hlA, ghostStateSplitFin_length],
    fun ρ => tA ρ + ghostSplitExtra (a.eval ρ), fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; pm_omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom; simp only [codeGhostStateSplit, codeUn] at hblk
  have hblkF : BlockAt p (oP + la) (ghostStateSplitFin w dst (oP + la)) :=
    @Eq.subst Nat (fun k => BlockAt p (oP + k) (ghostStateSplitFin w dst (oP + la))) _ _ (hlA offs (dst + 1) oP) hblk.right
  refine ExprOK.unaryDet (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.ghostStateSplit a) a offs dst room oP la 2214 tA
    (fun ρ => ghostSplitExtra (a.eval ρ)) (by pm_omega) (okA p offs (dst + 1) (room - 1) oP (by pm_omega) hblk.left) (fun _ h => h.1)
    (fun ρ hb_base {ι} {spec} _ _ => ?_)
  obtain ⟨g, hg⟩ := detTB_toDetB (ghostStateSplitFin_detTB (spec := spec) (w := w) (M := M) (p := p) ℓ Pt (a.eval ρ) hb_base dst room (oP + la) (by pm_omega) (by pm_omega) hblkF)
  exact ⟨g, hg.mono' (fun _ h => ⟨⟨h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1, h.1.2.2.2.2.2.1⟩, h.2.1.2.1, h.2.2⟩) (fun _ _ _ h => h) le_rfl⟩

/-- Inline entry for `.ghostStateSplit`. -/
@[expose] def ghostStateSplitOp (w : Nat) : InlineOp (atomicPureOps ℓ Pt) .ghostStateSplit where
  code := codeGhostStateSplit w
  len := fun la => la + 2214
  req := opReq
  x := ghostSplitExtra

/-- Standalone inline table for `.ghostStateSplit`. -/
@[expose] def atomicGhostStateSplitTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .ghostStateSplit => some (ghostStateSplitOp ℓ Pt w)
  | _ => none

private theorem ghostStateSplitOp_OKT [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (ghostStateSplitOp ℓ Pt w) :=
  InlineOp.OKT.of_OK (fun _ _ a ga la ra Xa hA => gen_ghostStateSplit ℓ Pt hw a ga la ra Xa hA)
    fun _ _ a ga la ra Xa hA =>
    genTouched_un _ a (fun _ dst oF => ghostStateSplitFin w dst oF) 2214 (fun ρ => ghostSplitExtra (a.eval ρ))
      hA le_rfl (fun _ => by simp only [Expr.cost, ghostStateSplitOp, Nat.mul_add]; pm_omega) (fun _ h => h.1)
      fun p offs dst room oP hroom hblk ρ hb ι spec _ _ =>
        (detTB_toBlockExitsTouched (ghostStateSplitFin_detTB ℓ Pt (a.eval ρ) hb dst room (oP + la) hroom (by pm_omega) hblk)).mono
          (fun _ _ h => ⟨⟨h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1, h.1.2.2.2.2.2.1⟩, h.2.1.2.1, h.2.2⟩)
          (fun _ _ _ => le_rfl)

/-- Combined `GhostState` inline table covering BOTH `.ghostStateJoin` and `.ghostStateSplit`. -/
@[expose] def atomicGhostStateFullTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .ghostStateJoin => some (ghostStateJoinOp ℓ Pt w)
  | .ghostStateSplit => some (ghostStateSplitOp ℓ Pt w)
  | _ => none

private theorem atomicGhostStateFullTbl_supp (w : Nat) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicGhostStateFullTbl ℓ Pt w o = some io) :
    (∃ heq : o = .ghostStateJoin, heq ▸ io = ghostStateJoinOp ℓ Pt w) ∨
    (∃ heq : o = .ghostStateSplit, heq ▸ io = ghostStateSplitOp ℓ Pt w) := by
  cases o with
  | ghostStateJoin => cases h; exact .inl ⟨rfl, rfl⟩
  | ghostStateSplit => cases h; exact .inr ⟨rfl, rfl⟩
  | _ => cases h

theorem atomicGhostStateFullTbl_OK [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    (atomicGhostStateFullTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B := by
  intro o io h; rcases atomicGhostStateFullTbl_supp ℓ Pt w o io h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · intro M Γ a ga la ra Xa hA; exact gen_ghostStateJoin ℓ Pt hw a ga la ra Xa hA
  · intro M Γ a ga la ra Xa hA; exact gen_ghostStateSplit ℓ Pt hw a ga la ra Xa hA

theorem atomicGhostStateFullTbl_OKT [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicGhostStateFullTbl ℓ Pt w) := by
  intro o io h; rcases atomicGhostStateFullTbl_supp ℓ Pt w o io h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ghostStateJoinOp_OKT ℓ Pt w B hw
  · exact ghostStateSplitOp_OKT ℓ Pt w B hw

theorem atomicGhostStateFullTbl_covers_ghostStateJoin (w : Nat) :
    (atomicGhostStateFullTbl ℓ Pt w).Covers AtomicPureOp.ghostStateJoin := Option.some_ne_none _

theorem atomicGhostStateFullTbl_covers_ghostStateSplit (w : Nat) :
    (atomicGhostStateFullTbl ℓ Pt w).Covers AtomicPureOp.ghostStateSplit := Option.some_ne_none _

theorem atomicGhostStateFullTbl_bnd0 (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hsJ : ∀ v, (atomicPureOps ℓ Pt).ioW .ghostStateJoin v ≤ s .ghostStateJoin v)
    (hsS : ∀ v, (atomicPureOps ℓ Pt).ioW .ghostStateSplit v ≤ s .ghostStateSplit v) :
    TblBnd (atomicGhostStateFullTbl ℓ Pt w) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 2214 N (fun _ => 0) where
  x_le o io h v := by
    rcases atomicGhostStateFullTbl_supp ℓ Pt w o io h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := ghostJoinExtra_le_budget v; have := hsJ v; show InlineGhostState.ghostJoinExtra v ≤ _; pm_omega
    · have := ghostSplitExtra_le_budget (ℓ := ℓ) (Pt := Pt) v; have := hsS v; show ghostSplitExtra v ≤ _; pm_omega
  req_le o io h ra := by
    rcases atomicGhostStateFullTbl_supp ℓ Pt w o io h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (show max 2 (ra + 1) ≤ ra + 7; pm_omega)
  len_le o io h la := by
    rcases atomicGhostStateFullTbl_supp ℓ Pt w o io h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · show la + 1490 ≤ la + 2214; pm_omega
    · exact le_rfl
  genW o io h ga la ra La hA := by
    rcases atomicGhostStateFullTbl_supp ℓ Pt w o io h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Nat.add_comm]; exact genW_ghostStateJoin hN hwN ga la ra La hA
    · rw [Nat.add_comm]; exact genW_ghostStateSplit hN hwN ga la ra La hA

end SplitTable

end Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit
