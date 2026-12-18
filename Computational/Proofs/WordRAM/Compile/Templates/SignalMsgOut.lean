/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineKeyDeserOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineWordOps2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.PreKeyParse  -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.AutoCodec.Tactic
meta import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble
import Computational.Proofs.WordRAM.Compile.AutoCodec.Micro
import Computational.Proofs.WordRAM.Compile.AutoCodec.Tactic
import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec
meta import Lean

/-!
# Macro-free `SignalMessage` output materializer (`Templates/SignalMsgOut`, lane L1b)

Untrusted. Standalone relocatable Word-RAM output materializer `smOut w dst oOut` (`379`
instructions, `0` wide bits / `SmallP N` for `15 ≤ N, w ≤ N`) for `AtomicPureOp.signalMsgParse`
(`B 32 → .opt signalParsedT`), at `64 ≤ w`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.SignalMsgOut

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
  if (← Lean.Meta.withConfig (fun c => { c with zetaDelta := false }) <| Lean.Meta.withReducible do
      let saved ← Lean.saveState
      try g.assumption; return true
      catch _ => Lean.restoreState saved; return false) then
    return
  if (← Lean.Meta.withConfig (fun c => { c with zetaDelta := false }) <| Lean.Meta.withReducible do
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
      let ty ← if decl.type.hasExprMVar then Lean.instantiateMVars decl.type else pure decl.type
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
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits wordsFor unpackWords)
open _root_.ReductionDsl (Sig Ty AtomicSort atomicSig B U8 U32 PK signalHdrT signalParsedT)
open _root_.CryptoGames.LibsignalSession (PublicKey)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec Repr_stable)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (fits_of_le64 wordBlob_repr)
open Computational.Proofs.WordRAM.Compile.InlineKeyDeserOps (encode_pk_of_take32)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (shift_mask_full shift_mask_full_lt shift_one_lt)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb unpackWords_eq_iff_sb testBit_false_of_lt_pow
  rdVal rdVal_lt rdVal_sb memW memW_other sb_memW_lt sb_memW_field memW_inv)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3 u4 u5
  copyLoop rdCode wrCode rdCode_length wrCode_length fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (frameF frameF_length frameF_getElem wordsFor_le_self div_lt_wordsFor)
open Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop (dB deframe deframe_length dfixCode dstepCode
  dbodyCode deconvLoop and_one_of_testBit encode_bytes_dB)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl_take fl_drop wordsFor_eq SegSt)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len enc_gD_fl enc_gD_last sb_blob_fl gD_take gD_drop blob_facts)
open Computational.Proofs.WordRAM.Compile.Templates.Varint (wrCode_detBT4)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length
  fits_64 DetTAt DetTB detTAt_intro detTAt_reidx detTAt_const detTAt_step detTAt_step_detBT4
  detTAt_step_detBT4Ex detTAt_ite_true detTAt_ite_false detTAt_loop_done detTAt_loop_step
  rdCode_detBT4 seg_loop_detBT4 csym_reg_keep detTAt_csym detTAt_csym_end detTAt_csym_ns
  detTAt_csym_ns_end)
open Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec (SymRegs)
open Computational.Proofs.WordRAM.Compile.AutoCodec.Micro (loopParts)

/-! ## 1. Pure output value, slot layout, and representation helpers -/

abbrev rAcc : Fin numRegs := ⟨11, by decide⟩

@[expose] def smOutBound (ctLen pqLen addrOk addrLen : Nat) : Nat :=
  38 * (ctLen + pqLen + if addrOk = 1 then addrLen else 0) + 2000

@[expose] def smOutVal (ℓ : Nat) (Pt : Type) (body : List (BitVec 8)) (ver : BitVec 8) (ctr prev : BitVec 32)
    (rkPos : Nat) (hrk : rkPos + 33 ≤ body.length) (ctPos ctLen pqPos pqLen addrOk addrPos addrLen : Nat) :
    (signalParsedT (ℓ := ℓ) (Pt := Pt)).denote :=
  ((ver, (⟨⟨(body.drop (rkPos + 1)).take 32, by rw [List.length_take, List.length_drop]; omega⟩⟩, (ctr, prev))),
   (((body.drop ctPos).take ctLen).take body.length,
    (((body.drop pqPos).take pqLen).take body.length,
      (if addrOk = 1 then some ((body.drop addrPos).take addrLen) else none).map (·.take body.length))))

theorem smOutVal_unclamped (ℓ : Nat) (Pt : Type) (body : List (BitVec 8)) (ver : BitVec 8) (ctr prev : BitVec 32)
    (rkPos : Nat) (hrk : rkPos + 33 ≤ body.length) (ctPos ctLen pqPos pqLen addrOk addrPos addrLen : Nat)
    (hct : ctPos + ctLen ≤ body.length) (hpq : pqPos + pqLen ≤ body.length)
    (haddr : addrOk = 1 → addrPos + addrLen ≤ body.length) :
    smOutVal ℓ Pt body ver ctr prev rkPos hrk ctPos ctLen pqPos pqLen addrOk addrPos addrLen =
      ((ver, (⟨⟨(body.drop (rkPos + 1)).take 32, by rw [List.length_take, List.length_drop]; omega⟩⟩, (ctr, prev))),
       ((body.drop ctPos).take ctLen,
        ((body.drop pqPos).take pqLen, if addrOk = 1 then some ((body.drop addrPos).take addrLen) else none))) := by
  unfold smOutVal
  have _ := hct; have _ := hpq
  have h1 : ((body.drop ctPos).take ctLen).take body.length = (body.drop ctPos).take ctLen :=
    List.take_of_length_le (by rw [List.length_take, List.length_drop]; pm_omega)
  have h2 : ((body.drop pqPos).take pqLen).take body.length = (body.drop pqPos).take pqLen :=
    List.take_of_length_le (by rw [List.length_take, List.length_drop]; pm_omega)
  have h3 : (if addrOk = 1 then some ((body.drop addrPos).take addrLen) else none).map (·.take body.length) =
      if addrOk = 1 then some ((body.drop addrPos).take addrLen) else none := by
    by_cases ha : addrOk = 1
    · have := haddr ha; simp only [ha, ↓reduceIte, Option.map_some, Option.some.injEq]
      exact List.take_of_length_le (by rw [List.length_take, List.length_drop]; pm_omega)
    · simp [ha]
  rw [h1, h2, h3]

@[expose] def SmOutSlots (hp x : Nat) (ver : BitVec 8) (ctr prev : BitVec 32)
    (rkPos ctPos ctLen pqPos pqLen addrOk addrPos addrLen : Nat) (mem : Nat → Nat) : Prop :=
  mem (hp + 101) = ver.toNat ∧ mem (hp + 103) = ctr.toNat ∧ mem (hp + 105) = prev.toNat ∧
  mem (hp + 109) = rkPos ∧ mem (hp + 118) = ctPos ∧ mem (hp + 119) = ctLen ∧
  mem (hp + 121) = pqPos ∧ mem (hp + 122) = pqLen ∧ mem (hp + 123) = addrOk ∧
  mem (hp + 124) = addrPos ∧ mem (hp + 125) = addrLen ∧ mem (hp + 126) = x + 1

private theorem sb_slice_eq {w : Nat} (hw0 : 0 < w) {m0 : Nat → Nat} {hb hp x pos : Nat}
    {bs slice : List (BitVec 8)} (hBlob : BlobAt w m0 hb hp x (BitCodec.encode bs))
    (hle : pos + slice.length ≤ bs.length) (hslice : (bs.drop pos).take slice.length = slice)
    {i : Nat} (hi : i < 9 * slice.length) :
    sb w m0 (x + 1) (9 * pos + i) = (BitCodec.encode slice).getD i false := by
  rw [sb_blob_fl hw0 hBlob (9 * pos + i) (by pm_omega), ← gD_drop, ← fl_drop,
    ← gD_take (n := 9 * slice.length) hi, ← fl_take, hslice, ← enc_gD_fl slice hi]

private theorem blobAt_mono_mem {w hb hp1 hp2 p : Nat} {m1 m2 : Nat → Nat} {bs : List Bool}
    (hw0 : 0 < w) (h : BlobAt w m1 hb hp1 p bs) (hhp : hp1 ≤ hp2)
    (heq : ∀ z, p ≤ z → z < hp1 → m2 z = m1 z) : BlobAt w m2 hb hp2 p bs := by
  obtain ⟨hm, hbp, hpl, hunp⟩ := h
  refine ⟨by rw [heq p le_rfl (by pm_omega), hm], hbp, by pm_omega, ?_⟩
  rw [unpackWords_eq_iff_sb hw0] at hunp ⊢; intro i hi; unfold sb
  have hq := div_lt_wordsFor hw0 hi
  rw [heq (p + 1 + i / w) (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)) (by pm_omega)]; exact hunp i hi

private theorem bytes_repr {ℓ : Nat} {Pt : Type} [BitCodec Pt] {w hbase hp p : Nat} {mem : Nat → Nat}
    (slice : List (BitVec 8)) (hp0 : 0 < p) (hfL : Fits w (9 * slice.length + 1))
    (hBlob : BlobAt w mem hbase hp p (BitCodec.encode slice)) :
    Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase hp mem (B 32) slice p := by
  have henc : @sEnc (atomicSig ℓ Pt) _ (.bytes 32) slice = BitCodec.encode slice := rfl
  simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr, henc, enc_len]; exact ⟨hp0, hfL, hBlob⟩

/-! ## 2. Code blocks & `SmallP` (`0` wide bits) -/

@[expose] def smOutNone (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u4 0, .const u2 dst, .bin .add u2 regFp u2, .store u2 u4]
@[expose] def smInitScalars (w : Nat) : List (RAMInstr numRegs) :=
  [.const u5 1, .const xW w, .bin .sub u2 xW u5, .bin .shiftLeft xMask u5 u2, .bin .sub u3 xMask u5, .bin .add xMask xMask u3,
   .const u2 15, .bin .add u2 u2 u5, .bin .mul xE u2 u2, .bin .add xB xE xE, .bin .sub xB xB u5,
   .const u3 8, .bin .mul u2 u3 u2, .bin .add xF regHp u2,
   .const u1 10, .bin .mul u1 u1 u1, .bin .add u1 regHp u1, .bin .add u1 u1 u5, .load u2 u1,
   .const u4 14, .bin .add u4 xF u4, .store u4 u3, .bin .add u4 u4 u5, .store u4 u2,
   .const u2 4, .bin .mul u3 u3 u2, .const u2 2, .bin .add u1 u1 u2, .load u2 u1,
   .bin .add u4 u4 u5, .store u4 u3, .bin .add u4 u4 u5, .store u4 u2,
   .const u2 2, .bin .add u1 u1 u2, .load u2 u1, .bin .add u4 u4 u5, .store u4 u3, .bin .add u4 u4 u5, .store u4 u2]
@[expose] def smInitPairs : List (RAMInstr numRegs) :=
  [.bin .add u2 xF u5, .store xF u2, .copy u1 u2, .const u2 3, .bin .add u2 xF u2, .store u1 u2,
   .bin .add u1 u1 u5, .const u2 9, .bin .add u2 xF u2, .store u1 u2, .bin .add u1 u1 u5, .const u2 14, .bin .add u2 xF u2, .store u1 u2,
   .bin .add u1 u1 u5, .const u2 5, .bin .add u2 xF u2, .store u1 u2, .bin .add u1 u1 u5, .bin .add u3 u4 u5, .store u1 u3,
   .bin .add u1 u1 u5, .const u2 7, .bin .add u2 xF u2, .store u1 u2, .bin .add u1 u1 u5, .const u2 3, .bin .sub u2 u4 u2, .store u1 u2,
   .bin .add u1 u1 u5, .bin .sub u2 u4 u5, .store u1 u2, .const u2 10, .bin .add u1 xF u2, .bin .add u2 u1 u5, .store u1 u2]
@[expose] def smPkSetup : List (RAMInstr numRegs) :=
  [.store u3 xE, .bin .add xD u3 u5, .const xP 0, .store xD xP,
   .const u1 10, .bin .mul u1 u1 u1, .const u2 9, .bin .add u1 u1 u2, .bin .add u1 regHp u1,
   .load xS u1, .bin .add xS xS u5, .bin .mul xS xS u2,
   .const u2 15, .bin .add u1 u1 u2, .const u2 2, .bin .add u1 u1 u2, .load xA u1,
   .bin .sub u2 xE u5, .bin .div u2 u2 xW, .bin .add u2 u2 u5, .bin .add regHp xD u2]
@[expose] def smSlicePre (offPos offLen ptrOff : Nat) : List (RAMInstr numRegs) :=
  [.const u1 ptrOff, .bin .add u1 xF u1, .store u1 regHp, .const u5 1, .const u2 15, .bin .sub u1 xF u2, .bin .sub u1 u1 u5,
   .const u2 14, .bin .add u2 u1 u2, .load xA u2, .const u2 offPos, .bin .add u2 u1 u2, .load xS u2,
   .const u2 offLen, .bin .add u2 u1 u2, .load u2 u2, .const u4 9, .bin .mul xS xS u4, .bin .mul u2 u2 u4, .bin .add xE xS u2,
   .bin .add u3 u2 u5, .store regHp u3, .bin .add xD regHp u5, .const xP 0, .store xD xP]
@[expose] def smSlicePost : List (RAMInstr numRegs) :=
  [.load u1 regHp, .const u2 1, .bin .sub u1 u1 u2, .bin .div u1 u1 xW, .bin .add regHp regHp u1, .bin .add regHp regHp u2, .bin .add regHp regHp u2]
@[expose] def smAllocSlice (offPos offLen ptrOff oA : Nat) : List (RAMInstr numRegs) :=
  smSlicePre offPos offLen ptrOff ++ (copyLoop (oA + 25) ++ smSlicePost)
@[expose] def smAddrCheck : List (RAMInstr numRegs) :=
  [.const u5 1, .const u2 15, .bin .sub u1 xF u2, .bin .sub u1 u1 u5, .const u2 11, .bin .add u1 u1 u2, .load u3 u1]
@[expose] def smAddrNone : List (RAMInstr numRegs) := [.const u4 0, .const u2 12, .bin .add u2 xF u2, .store u2 u4]
@[expose] def smAddrLink : List (RAMInstr numRegs) := [.const u2 13, .bin .add u3 xF u2, .const u2 12, .bin .add u2 xF u2, .store u2 u3]
@[expose] def smAddrSome (oAS : Nat) : List (RAMInstr numRegs) := smAllocSlice 12 13 13 oAS ++ smAddrLink
@[expose] def smAddrArm (oAddr : Nat) : List (RAMInstr numRegs) :=
  smAddrCheck ++ iteCode (.eq u3 u5) smAddrNone (smAddrSome (oAddr + 13)) (oAddr + 7)
@[expose] def smFinish (dst : Nat) : List (RAMInstr numRegs) := [.const u2 dst, .bin .add u2 regFp u2, .store u2 xF]
@[expose] def smOutSome (w dst oS : Nat) : List (RAMInstr numRegs) :=
  smInitScalars w ++ smInitPairs ++ smPkSetup ++ deconvLoop (oS + 97) ++ smAllocSlice 6 7 9 (oS + 141) ++
    smAllocSlice 9 10 11 (oS + 211) ++ smAddrArm (oS + 281) ++ smFinish dst
@[expose] def smOut (w dst oOut : Nat) : List (RAMInstr numRegs) :=
  [.const u4 1] ++ iteCode (.eq rAcc u4) (smOutNone dst) (smOutSome w dst (oOut + 7)) (oOut + 1)

@[simp] theorem smOutNone_length (dst : Nat) : (smOutNone dst).length = 4 := rfl
@[simp] theorem smInitScalars_length (w : Nat) : (smInitScalars w).length = 40 := rfl
@[simp] theorem smInitPairs_length : smInitPairs.length = 36 := rfl
@[simp] theorem smPkSetup_length : smPkSetup.length = 21 := rfl
@[simp] theorem smSlicePre_length (a b c : Nat) : (smSlicePre a b c).length = 25 := rfl
@[simp] theorem smSlicePost_length : smSlicePost.length = 7 := rfl
@[simp] theorem smAllocSlice_length (a b c oA : Nat) : (smAllocSlice a b c oA).length = 70 := rfl
@[simp] theorem smAddrCheck_length : smAddrCheck.length = 7 := rfl
@[simp] theorem smAddrNone_length : smAddrNone.length = 4 := rfl
@[simp] theorem smAddrLink_length : smAddrLink.length = 5 := rfl
@[simp] theorem smAddrSome_length (oAS : Nat) : (smAddrSome oAS).length = 75 := rfl
@[simp] theorem smAddrArm_length (oAddr : Nat) : (smAddrArm oAddr).length = 88 := by simp [smAddrArm]
@[simp] theorem smFinish_length (dst : Nat) : (smFinish dst).length = 3 := rfl
@[simp] theorem smOutSome_length (w dst oS : Nat) : (smOutSome w dst oS).length = 372 := by
  simp [smOutSome, deconvLoop, dbodyCode, dfixCode, dstepCode]
@[simp] theorem smOut_length (w dst oOut : Nat) : (smOut w dst oOut).length = 379 := by simp [smOut]

theorem sp_smOut {N w dst oOut : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hd : dst ≤ N) (ho : oOut + 379 ≤ N) :
    SmallP N (smOut w dst oOut) := by
  have hL1 : ∀ oL, oL + 38 ≤ N → SmallP N (copyLoop oL) := fun oL hoL => by
    smallP_auto [Computational.Proofs.WordRAM.Compile.Templates.BitCopy.bodyCode,
      Computational.Proofs.WordRAM.Compile.Templates.BitCopy.stepCode]
  have hL2 : ∀ oL, oL + 44 ≤ N → SmallP N (deconvLoop oL) := fun oL hoL => by smallP_auto
  smallP_auto [hL1, hL2]

/-! ## 3. Deterministic execution proofs -/

section Det

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

private structure SmEnv (w : Nat) where
  body : List (BitVec 8)
  ver : BitVec 8
  ctr : BitVec 32
  prev : BitVec 32
  hb0 : Nat
  fp : Nat
  hp : Nat
  x : Nat
  q0 : Nat
  Bnd : Nat
  m0 : Nat → Nat
  m_entry : Nat → Nat
  hw : 64 ≤ w
  hhb : hb0 ≤ hp
  hlow0 : ∀ addr, addr < hp → m_entry addr = m0 addr
  hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode body)
  hfBody : Fits w (9 * body.length + 1)
  h126 : m_entry (hp + 126) = x + 1

private structure FixedCells (base : Nat) (ver : BitVec 8) (ctr prev : BitVec 32) (mem : Nat → Nat) : Prop where
  c0 : mem base = base + 1
  c1 : mem (base + 1) = base + 3
  c2 : mem (base + 2) = base + 9
  c3 : mem (base + 3) = base + 14
  c4 : mem (base + 4) = base + 5
  c5 : mem (base + 5) = base + 20
  c6 : mem (base + 6) = base + 7
  c7 : mem (base + 7) = base + 16
  c8 : mem (base + 8) = base + 18
  c10 : mem (base + 10) = base + 11
  c14 : mem (base + 14) = 8
  c15 : mem (base + 15) = ver.toNat
  c16 : mem (base + 16) = 32
  c17 : mem (base + 17) = ctr.toNat
  c18 : mem (base + 18) = 32
  c19 : mem (base + 19) = prev.toNat

private theorem fixedCells_congr {base : Nat} {ver : BitVec 8} {ctr prev : BitVec 32} {m1 m2 : Nat → Nat}
    (h : FixedCells base ver ctr prev m1)
    (heq : ∀ j, j ≤ 19 → j ≠ 9 → j ≠ 11 → j ≠ 12 → j ≠ 13 → m2 (base + j) = m1 (base + j)) :
    FixedCells base ver ctr prev m2 := by
  have q (j : Nat) (h0 : j ≤ 19 := by decide) (h1 : j ≠ 9 := by decide) (h2 : j ≠ 11 := by decide)
      (h3 : j ≠ 12 := by decide) (h4 : j ≠ 13 := by decide) : m2 (base + j) = m1 (base + j) := heq j h0 h1 h2 h3 h4
  exact ⟨(by simpa using q 0 : m2 base = m1 base).trans h.c0, (q 1).trans h.c1, (q 2).trans h.c2,
    (q 3).trans h.c3, (q 4).trans h.c4, (q 5).trans h.c5, (q 6).trans h.c6, (q 7).trans h.c7,
    (q 8).trans h.c8, (q 10).trans h.c10, (q 14).trans h.c14, (q 15).trans h.c15, (q 16).trans h.c16,
    (q 17).trans h.c17, (q 18).trans h.c18, (q 19).trans h.c19⟩

private structure SmPkInv (w fp hp1 base a s0 : Nat) (rest : List (BitVec 8))
    (m_init : Nat → Nat) (q0 k : Nat) (c : RAMCfg numRegs) : Prop where
  hk : k ≤ 32
  hq : c.queries = q0
  hfp : c.data.regs regFp = fp
  hhp : c.data.regs regHp = hp1
  hW : c.data.regs xW = w
  hM : c.data.regs xMask = 2 ^ w - 1
  hA : c.data.regs xA = a
  hD : c.data.regs xD = base + 21
  hE : c.data.regs xE = 256
  hB : c.data.regs xB = 511
  hF : c.data.regs xF = base
  hS : c.data.regs xS = 9 * s0 + 9 * (32 - k)
  hP : c.data.regs xP = 8 * (32 - k)
  hlow : ∀ y, y < base + 21 → c.data.mem y = m_init y
  hsb : ∀ t, t < 8 * (32 - k) → sb w c.data.mem (base + 21) t = dB rest t
  hinv : c.data.mem (base + 21 + 8 * (32 - k) / w) < 2 ^ (8 * (32 - k) % w)

private structure SmSliceSt (w fp hp hpCur q0 : Nat) (m_entry : Nat → Nat) (c : RAMCfg numRegs) : Prop where
  hq : c.queries = q0
  hfp : c.data.regs regFp = fp
  hhp : c.data.regs regHp = hpCur
  hW : c.data.regs xW = w
  hM : c.data.regs xMask = 2 ^ w - 1
  hB : c.data.regs xB = 511
  hF : c.data.regs xF = hp + 128
  hlow : ∀ addr, addr < hp + 128 → c.data.mem addr = m_entry addr

private theorem SmSliceSt.of_csym {w fp hp hpCur q0 : Nat} {m_entry : Nat → Nat}
    {regs : SymRegs numRegs} {c c1 : RAMCfg numRegs}
    (h : SmSliceSt w fp hp hpCur q0 m_entry c) (hq : c1.queries = c.queries)
    (hr : c1.data.regs = SymRegs.eval regs c.data) (hlow : ∀ z, z < hp + 128 → c1.data.mem z = m_entry z)
    (k0 : SymRegs.hasReg regs regFp = false := by rfl) (k1 : SymRegs.hasReg regs regHp = false := by rfl)
    (k2 : SymRegs.hasReg regs xW = false := by rfl) (k3 : SymRegs.hasReg regs xMask = false := by rfl)
    (k4 : SymRegs.hasReg regs xB = false := by rfl) (k5 : SymRegs.hasReg regs xF = false := by rfl) :
    SmSliceSt w fp hp hpCur q0 m_entry c1 :=
  ⟨hq.trans h.hq, (csym_reg_keep hr regFp k0).trans h.hfp, (csym_reg_keep hr regHp k1).trans h.hhp,
   (csym_reg_keep hr xW k2).trans h.hW, (csym_reg_keep hr xMask k3).trans h.hM,
   (csym_reg_keep hr xB k4).trans h.hB, (csym_reg_keep hr xF k5).trans h.hF, hlow⟩

private structure SmMid (w hb0 hp hpCur : Nat) (ver : BitVec 8) (ctr prev : BitVec 32)
    (pk : PublicKey) (ct pq : List (BitVec 8)) (hp1 hp2 : Nat) (m : Nat → Nat) : Prop where
  hfc : FixedCells (hp + 128) ver ctr prev m
  hm9 : m (hp + 128 + 9) = hp1
  hm11 : m (hp + 128 + 11) = hp2
  hPk : BlobAt w m hb0 hpCur (hp + 128 + 20) (BitCodec.encode pk)
  hCt : BlobAt w m hb0 hpCur hp1 (BitCodec.encode ct)
  hPq : BlobAt w m hb0 hpCur hp2 (BitCodec.encode pq)

private theorem smMid_mono {w hb0 hp hp1 hp2 hpCur hpNext : Nat} {ver : BitVec 8} {ctr prev : BitVec 32}
    {pk : PublicKey} {ct pq : List (BitVec 8)} {m1 m2 : Nat → Nat}
    (hw0 : 0 < w) (hhb : hb0 ≤ hp) (hhp1 : hp + 150 ≤ hp1) (hhp2 : hp1 + 2 ≤ hp2)
    (hhp3 : hp2 + 2 ≤ hpCur) (hge : hpCur ≤ hpNext)
    (h : SmMid w hb0 hp hpCur ver ctr prev pk ct pq hp1 hp2 m1)
    (hkeep : ∀ z, hb0 ≤ z → z < hpCur → z ≠ hp + 128 + 12 → z ≠ hp + 128 + 13 → m2 z = m1 z) :
    SmMid w hb0 hp hpNext ver ctr prev pk ct pq hp1 hp2 m2 :=
  ⟨fixedCells_congr h.hfc (fun j hj _ _ h12 h13 => hkeep _ (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)),
   (hkeep _ (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)).trans h.hm9,
   (hkeep _ (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega)).trans h.hm11,
   blobAt_mono_mem hw0 h.hPk hge (fun z _ hz2 => hkeep z (by pm_omega) hz2 (by pm_omega) (by pm_omega)),
   blobAt_mono_mem hw0 h.hCt hge (fun z _ hz2 => hkeep z (by pm_omega) hz2 (by pm_omega) (by pm_omega)),
   blobAt_mono_mem hw0 h.hPq hge (fun z _ hz2 => hkeep z (by pm_omega) hz2 (by pm_omega) (by pm_omega))⟩

private theorem smPkLoop_da (E : SmEnv w) (rkPos : Nat) (hrk : rkPos + 33 ≤ E.body.length)
    (oL : Nat) (m_pk0 : Nat → Nat) {c3 : RAMCfg numRegs} (hbPkL : BlockAt p oL (deconvLoop oL))
    (hfh : Fits w (E.hp + 500)) (hB : E.hp + 128 + 22 + 255 / w < E.Bnd)
    (hlow_pk0 : ∀ z, z < E.hp + 128 → m_pk0 z = E.m_entry z)
    (hfc_pk0 : FixedCells (E.hp + 128) E.ver E.ctr E.prev m_pk0) (hm20_pk0 : m_pk0 (E.hp + 128 + 20) = 256)
    (hPk0 : SmPkInv w E.fp (E.hp + 128 + 22 + 255 / w) (E.hp + 128) (E.x + 1) (rkPos + 1)
      ((E.body.drop (rkPos + 1)).take 32) m_pk0 E.q0 32 c3) :
    let base := E.hp + 128; let hp1 := base + 22 + 255 / w
    let pk : PublicKey := ⟨⟨(E.body.drop (rkPos + 1)).take 32, by rw [List.length_take, List.length_drop]; pm_omega⟩⟩
    DetTAt (spec := spec) w M p oL 44 c3
      (fun c' => SmSliceSt w E.fp E.hp hp1 E.q0 E.m_entry c' ∧ FixedCells base E.ver E.ctr E.prev c'.data.mem ∧
        BlobAt w c'.data.mem E.hb0 hp1 (base + 20) (BitCodec.encode pk)) (32 * 44 + 1) E.Bnd := by
  intro base hp1 pk
  have hw0 : 0 < w := by have := E.hw; pm_omega
  have hw16 : 16 ≤ w := by have := E.hw; pm_omega
  obtain ⟨_, -, hxh⟩ := blob_facts hw0 E.hBlob
  let rest := (E.body.drop (rkPos + 1)).take 32
  have hrest32 : rest.length = 32 := by dsimp only [rest]; rw [List.length_take, List.length_drop]; pm_omega
  have henc_pk : BitCodec.encode pk = deframe 32 rest := by
    have h1 := encode_pk_of_take32 rest (by rw [hrest32])
    rwa [show (⟨⟨rest.take 32, by simp [List.length_take, hrest32]⟩⟩ : PublicKey) = pk from
      congrArg (fun v => ({ bytes := v } : PublicKey)) (Subtype.ext (List.take_of_length_le (by rw [hrest32])))] at h1
  have hsrc_pk : ∀ t, t < 9 * (rkPos + 1) + 288 → E.x + 1 + t / w < E.hp := fun t ht => by
    have : t / w ≤ 9 * E.body.length / w := Nat.div_le_div_right (by pm_omega); pm_omega
  have hbits_pk : ∀ i (hi : i < 288),
      sb w m_pk0 (E.x + 1) (9 * (rkPos + 1) + i) = (frameF 32 (dB rest))[i]'(by rw [frameF_length]; pm_omega) := fun i hi => by
    have hsb0 : sb w m_pk0 (E.x + 1) (9 * (rkPos + 1) + i) = sb w E.m0 (E.x + 1) (9 * (rkPos + 1) + i) := by
      have hlt := hsrc_pk (9 * (rkPos + 1) + i) (by pm_omega)
      unfold sb; rw [hlow_pk0 _ (by pm_omega), E.hlow0 _ hlt]
    rw [hsb0, sb_slice_eq hw0 E.hBlob (slice := rest) (by rw [hrest32]; pm_omega)
        (by dsimp only [rest]; rw [hrest32]) (by rw [hrest32]; exact hi),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [enc_len, hrest32]; pm_omega), Option.getD_some]
    simp only [show BitCodec.encode rest = frameF 32 (dB rest) by simpa only [hrest32] using encode_bytes_dB rest]
  obtain ⟨hbr, hbBody, hjmp⟩ := loopParts (oL := oL) (lb := 42) hbPkL (by simp [dbodyCode, dfixCode, dstepCode])
  det_split hbBody [dbodyCode] => [hbR, hbF, hbW, hbS]
  have hLoop : ∀ k, k ≤ 32 → ∀ ck, SmPkInv w E.fp hp1 base (E.x + 1) (rkPos + 1) rest m_pk0 E.q0 k ck →
      DetTAt (spec := spec) w M p oL 44 ck
        (fun c' => SmSliceSt w E.fp E.hp hp1 E.q0 E.m_entry c' ∧ FixedCells base E.ver E.ctr E.prev c'.data.mem ∧
          BlobAt w c'.data.mem E.hb0 hp1 (base + 20) (BitCodec.encode pk)) (k * 44 + 1) E.Bnd := by
    intro k; induction k with
    | zero =>
      intro _ ck hk
      refine detTAt_loop_done (lb := 42) (cnd := .eq xP xE) hbr (by simp [condHolds, hk.hE, hk.hP]) ?_ (by pm_omega) (by pm_omega)
      dsimp only [goto]; have hwf256 : wordsFor w 256 = 255 / w + 1 := wordsFor_eq hw0 (by decide)
      refine ⟨⟨hk.hq, hk.hfp, hk.hhp, hk.hW, hk.hM, hk.hB, hk.hF,
        fun z hz => (hk.hlow z (by dsimp only [base] at hz ⊢; pm_omega)).trans (hlow_pk0 z hz)⟩,
        fixedCells_congr hfc_pk0 (fun j hj _ _ _ _ => hk.hlow (base + j) (by pm_omega)), ?_⟩
      rw [henc_pk]
      refine ⟨by rw [hk.hlow (base + 20) (by pm_omega), deframe_length]; exact hm20_pk0,
        by have := E.hhb; dsimp only [base]; pm_omega, by rw [deframe_length, hwf256]; dsimp only [hp1]; pm_omega, ?_⟩
      rw [unpackWords_eq_iff_sb hw0]; intro i hi; rw [deframe_length] at hi
      rw [hk.hsb i (by pm_omega)]; simp only [deframe, List.getElem_ofFn]
    | succ k ih =>
      intro hk ck hI
      let j := 32 - (k + 1); have hj1 : 32 - k = j + 1 := by pm_omega
      let S := 9 * (rkPos + 1) + 9 * j; let P := 8 * j; let m := ck.data.mem
      let g := rdVal w (m (E.x + 1 + S / w)) (m (E.x + 1 + S / w + 1)) (S % w) 9
      have hg9 : g < 2 ^ 9 := rdVal_lt _ _ _ 9 (by pm_omega)
      let g' := (g >>> 1) * (g &&& 1)
      have hg' : g' < 2 ^ 8 := lt_of_le_of_lt (le_trans (Nat.mul_le_mul_left _ Nat.and_le_right) (Nat.mul_one _).le)
        (by rw [Nat.shiftRight_eq_div_pow]; pm_omega)
      have hga : g &&& 1 ≤ 1 := Nat.and_le_right
      have hgs : g >>> 1 < 256 := by rw [Nat.shiftRight_eq_div_pow]; pm_omega
      refine detTAt_loop_step (tB := 42) hbr hjmp (by simp [condHolds, hI.hE, hI.hP]; pm_omega) ?_ (by pm_omega) (by pm_omega)
      have hfS := fits_mono E.hfBody (show S ≤ 9 * E.body.length + 1 by dsimp only [S]; pm_omega)
      have hdivS : S / w ≤ 9 * E.body.length / w := Nat.div_le_div_right (by dsimp only [S]; pm_omega)
      have hdivP : P / w ≤ 255 / w := Nat.div_le_div_right (by dsimp only [P]; pm_omega)
      have hfa : Fits w (E.x + 1 + S / w + 1) := fits_mono hfh (by pm_omega)
      have hfd : Fits w (base + 21 + P / w + 1) := fits_mono hfh (by have := Nat.div_le_self 255 w; dsimp only [base]; pm_omega)
      have hz255 := Nat.zero_le (255 / w)
      refine detTAt_step_detBT4 (rdCode_detBT4 hbR (E.x + 1) S E.Bnd hw16 hfa hfS (by pm_omega) (le_rfl : 9 ≤ 9))
        ⟨hI.hW, hI.hM, hI.hA, hI.hS, hI.hB⟩ le_rfl (fun cR ⟨hqR, hmR, hkR, hu3R⟩ => ?_)
        rfl (by rw [rdCode_length]; pm_omega) (by pm_omega)
      have hSR : cR.data.regs xS = S := (hkR xS (by decide)).trans hI.hS
      dsimp only [goto] at hu3R
      have hu3R' : cR.data.regs u3 = g := hu3R
      have hw := E.hw; have hfBody := E.hfBody
      refine detTAt_csym_ns 7 hbF (by csym_run_d dfixCode)
        (by pm_csym_safe [hu3R', hSR, S]) (by exact True.intro)
        (fun cF hqF hrF hmF => ?_) rfl (by rw [rdCode_length]) (by rw [rdCode_length]; pm_omega) (by pm_omega)
      have hWF : cF.data.regs xW = w := (csym_reg_keep hrF xW).trans ((hkR xW (by decide)).trans hI.hW)
      have hDF : cF.data.regs xD = base + 21 := (csym_reg_keep hrF xD).trans ((hkR xD (by decide)).trans hI.hD)
      have hPF : cF.data.regs xP = P := (csym_reg_keep hrF xP).trans ((hkR xP (by decide)).trans hI.hP)
      have hu3F : cF.data.regs u3 = g' := by csym_reg hrF [hu3R']; rfl
      have hSF : cF.data.regs xS = S + (g &&& 1) * 9 := by csym_reg hrF [hu3R', hSR]
      refine detTAt_step_detBT4 (wrCode_detBT4 hbW (base + 21) P g' E.Bnd hw16 (lt_trans hg' (by norm_num)) hfd
          (fits_64 E.hw (by dsimp only [P]; pm_omega)) (by dsimp only [base] at hB ⊢; pm_omega) (le_rfl : 1 ≤ 1))
        ⟨hWF, hDF, hPF, hu3F, by rw [hmF, hmR]; exact hI.hinv⟩ le_rfl (fun cW ⟨hqW, hmW, hkW⟩ => ?_)
        rfl (by rw [rdCode_length, wrCode_length]; pm_omega) (by pm_omega)
      have hPW : cW.data.regs xP = P := (hkW xP (by decide)).trans hPF
      refine detTAt_csym_ns_end hbS (by csym_run_d dstepCode)
        (by pm_csym_safe [hPW, P]) (by exact True.intro)
        (fun cS hqS hrS hmS => ?_) (by rw [rdCode_length, wrCode_length]) (by rw [wrCode_length]) (by rw [rdCode_length, wrCode_length])
      have keep (r : Fin numRegs) (hr : r.val < 11 := by decide) (hnS : r ≠ xS := by decide)
          (hnP : r ≠ xP := by decide) : cS.data.regs r = ck.data.regs r := by
        have h1 : cS.data.regs r = cW.data.regs r := by
          fin_cases r <;> first | exact absurd rfl hnP | exact csym_reg_keep hrS _ | (simp at hr)
        have h2 : cF.data.regs r = cR.data.regs r := by
          fin_cases r <;> first | exact absurd rfl hnS | exact csym_reg_keep hrF _ | (simp at hr)
        exact h1.trans ((hkW r hr).trans (h2.trans (hkR r hr)))
      have hmemB : cS.data.mem = memW w m (base + 21) P g' := by rw [hmS, hmW, hmF, hmR]; rfl
      have hbit : ∀ t, t < 9 → g.testBit t = sb w m_pk0 (E.x + 1) (S + t) := fun t ht => by
        show (rdVal w (m (E.x + 1 + S / w)) (m (E.x + 1 + S / w + 1)) (S % w) 9).testBit t = _
        rw [rdVal_sb hw0 m (E.x + 1) S 9 t (by pm_omega) ht]; unfold sb; dsimp only [m]
        rw [hI.hlow _ (lt_of_lt_of_le (hsrc_pk (S + t) (by dsimp only [S]; pm_omega)) (by dsimp only [base]; pm_omega))]
      have hfix : g &&& 1 = 1 := by
        rw [and_one_of_testBit]; have h0 := hbit 0 (by pm_omega)
        rw [show S + 0 = 9 * (rkPos + 1) + 9 * j by dsimp only [S]; pm_omega, hbits_pk (9 * j) (by pm_omega), frameF_getElem] at h0
        simp only [show 9 * j ≠ 9 * 32 by pm_omega, show (9 * j) % 9 = 0 by pm_omega, ↓reduceIte] at h0; rw [h0]; rfl
      refine detTAt_reidx (ih (by pm_omega) (goto cS oL) ?_) rfl rfl (by pm_omega)
      dsimp only [goto]
      exact ⟨by pm_omega, hqS.trans (hqW.trans (hqF.trans (hqR.trans hI.hq))),
        (keep regFp).trans hI.hfp, (keep regHp).trans hI.hhp, (keep xW).trans hI.hW, (keep xMask).trans hI.hM,
        (keep xA).trans hI.hA, (keep xD).trans hI.hD, (keep xE).trans hI.hE, (keep xB).trans hI.hB, (keep xF).trans hI.hF,
        by rw [csym_reg_keep hrS xS, hkW xS (by decide), hSF, hfix, hj1]; dsimp only [S]; pm_omega,
        by csym_reg hrS [hPW]; pm_omega,
        fun y hy => by
          rw [hmemB, memW_other (w := w) m (base + 21) P g' y
            (Nat.ne_of_lt (lt_of_lt_of_le hy (Nat.le_add_right _ _)))
            (Nat.ne_of_lt (lt_of_lt_of_le hy (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))))]
          exact hI.hlow y hy,
        fun t ht => by
          rw [hj1] at ht; rw [hmemB]; by_cases htt : t < P
          · rw [sb_memW_lt hw0 _ _ _ _ _ htt]; exact hI.hsb t (by pm_omega)
          · obtain ⟨t', rfl⟩ : ∃ t', t = P + t' := ⟨t - P, by pm_omega⟩
            rw [sb_memW_field hw0 _ _ _ _ _ (by pm_omega) hI.hinv]; show ((g >>> 1) * (g &&& 1)).testBit t' = _
            rw [hfix, Nat.mul_one, Nat.testBit_shiftRight, hbit (1 + t') (by pm_omega),
              show S + (1 + t') = 9 * (rkPos + 1) + (9 * j + 1 + t') by dsimp only [S]; pm_omega,
              hbits_pk (9 * j + 1 + t') (by pm_omega), frameF_getElem]
            simp only [show 9 * j + 1 + t' ≠ 9 * 32 by pm_omega, show (9 * j + 1 + t') % 9 = t' + 1 by pm_omega,
              show (9 * j + 1 + t') / 9 = j by pm_omega, show 8 * j + (t' + 1) - 1 = 8 * j + t' by pm_omega,
              ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]; rfl,
        by rw [hmemB, show 8 * (32 - k) = P + 8 by pm_omega]; exact memW_inv hw0 m (base + 21) P g' 8 (by pm_omega) hg' hI.hinv⟩
  exact hLoop 32 le_rfl c3 hPk0

private theorem smPkBlock_da (E : SmEnv w) (rkPos : Nat) (hrk : rkPos + 33 ≤ E.body.length)
    (oS : Nat) {c : RAMCfg numRegs}
    (hbSc : BlockAt p oS (smInitScalars w)) (hbPr : BlockAt p (oS + 40) smInitPairs)
    (hbPkS : BlockAt p (oS + 76) smPkSetup) (hbPkL : BlockAt p (oS + 97) (deconvLoop (oS + 97)))
    (hfh : Fits w (E.hp + 500)) (hB : E.hp + 128 + 22 + 255 / w < E.Bnd)
    (h101 : E.m_entry (E.hp + 101) = E.ver.toNat) (h103 : E.m_entry (E.hp + 103) = E.ctr.toNat)
    (h105 : E.m_entry (E.hp + 105) = E.prev.toNat) (h109 : E.m_entry (E.hp + 109) = rkPos)
    (hq : c.queries = E.q0) (hfp : c.data.regs regFp = E.fp) (hhp : c.data.regs regHp = E.hp)
    (hm : c.data.mem = E.m_entry) :
    let base := E.hp + 128; let hp1 := base + 22 + 255 / w
    let pk : PublicKey := ⟨⟨(E.body.drop (rkPos + 1)).take 32, by rw [List.length_take, List.length_drop]; pm_omega⟩⟩
    DetTAt (spec := spec) w M p oS 141 c
      (fun c' => SmSliceSt w E.fp E.hp hp1 E.q0 E.m_entry c' ∧ FixedCells base E.ver E.ctr E.prev c'.data.mem ∧
        BlobAt w c'.data.mem E.hb0 hp1 (base + 20) (BitCodec.encode pk)) 1506 E.Bnd := by
  intro base hp1 pk
  have hw := E.hw; have hfBody := E.hfBody
  have hw0 : 0 < w := (by pm_omega); have hw1 : 1 ≤ w := (by pm_omega)
  have hd255 : 255 / w ≤ 255 := Nat.div_le_self _ _
  have hz255 := Nat.zero_le (255 / w)
  have hwfit : Fits w w := Nat.lt_two_pow_self
  have hwsub : Fits w (w - 1) := fits_mono hwfit (Nat.sub_le _ _)
  have hsh1 : Fits w (1 <<< (w - 1)) := shift_one_lt (by pm_omega)
  have hsh1s : Fits w ((1 <<< (w - 1)) - 1) := fits_mono hsh1 (Nat.sub_le _ _)
  have hshf : Fits w ((1 <<< (w - 1)) + ((1 <<< (w - 1)) - 1)) := shift_mask_full_lt hw1
  csym_step 40 hbSc [smInitScalars] [hhp, hm, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] => c1 hq1 hr1 hm1
  csym_eval [hhp, hm, h101, h103, h105, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] at hm1
  have hhp1 : c1.data.regs regHp = E.hp := (csym_reg_keep hr1 regHp).trans hhp
  have hxF1 : c1.data.regs xF = base := by csym_reg hr1 [hhp, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul]; rfl
  have hu5_1 : c1.data.regs u5 = 1 := by csym_reg hr1 []
  have hu4_1 : c1.data.regs u4 = base + 19 := by csym_reg hr1 [hhp, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul]; dsimp only [base]
  have hsub1 : E.hp + 147 - 1 = E.hp + 146 := by pm_omega
  have hsub3 : E.hp + 147 - 3 = E.hp + 144 := by pm_omega
  csym_step 36 hbPr [smInitPairs] [hxF1, hu5_1, hu4_1, base, Nat.add_assoc, Nat.reduceAdd, hsub1, hsub3] => c2 hq2 hr2 hm2
  csym_eval [hxF1, hu5_1, hu4_1, base, Nat.add_assoc, Nat.reduceAdd, hsub1, hsub3] at hm2
  have hlow2 : ∀ z, z < base → c2.data.mem z = E.m_entry z := fun z hz => by
    rw [hm2]; dsimp only [base] at hz ⊢; pm_upd_fast; rw [hm1]; pm_upd_fast
  have hfc2 : FixedCells base E.ver E.ctr E.prev c2.data.mem := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (rw [hm2]; dsimp only [base]; pm_upd_fast; try (rw [hm1]; pm_upd_fast); try pm_omega)
  have hhp2 : c2.data.regs regHp = E.hp := (csym_reg_keep hr2 regHp).trans hhp1
  have hW2 : c2.data.regs xW = w := (csym_reg_keep hr2 xW).trans (by csym_reg hr1 [])
  have hE2 : c2.data.regs xE = 256 := (csym_reg_keep hr2 xE).trans (by csym_reg hr1 [])
  have hu5_2 : c2.data.regs u5 = 1 := (csym_reg_keep hr2 u5).trans hu5_1
  have hu3_2 : c2.data.regs u3 = base + 20 := by csym_reg hr2 [hu5_1, hu4_1, base, Nat.add_assoc, Nat.reduceAdd, hsub1, hsub3]
  have hm109 : Function.update (Function.update c2.data.mem (E.hp + 148) 256) (E.hp + 149) 0 (E.hp + 109) = rkPos := by
    pm_upd_fast; exact (hlow2 _ (by dsimp only [base]; pm_omega)).trans h109
  have hm126 : Function.update (Function.update c2.data.mem (E.hp + 148) 256) (E.hp + 149) 0 (E.hp + 126) = E.x + 1 := by
    pm_upd_fast; exact (hlow2 _ (by dsimp only [base]; pm_omega)).trans E.h126
  csym_step 21 hbPkS [smPkSetup] [hhp2, hW2, hE2, hu5_2, hu3_2, base, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, hm109] => c3 hq3 hr3 hm3
  csym_eval [hhp2, hE2, hu5_2, hu3_2, base, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul] at hm3
  set m_pk0 := Function.update (Function.update c2.data.mem (E.hp + 148) 256) (E.hp + 149) 0
  have hPk0 : SmPkInv w E.fp hp1 base (E.x + 1) (rkPos + 1) ((E.body.drop (rkPos + 1)).take 32) m_pk0 E.q0 32 c3 :=
    ⟨le_rfl, hq3.trans (hq2.trans (hq1.trans hq)),
     (csym_reg_keep hr3 regFp).trans ((csym_reg_keep hr2 regFp).trans ((csym_reg_keep hr1 regFp).trans hfp)),
     by csym_reg hr3 [hW2, hE2, hu5_2, hu3_2, base, Nat.add_assoc, Nat.reduceAdd, Nat.reduceSub]; dsimp only [hp1, base]; pm_omega,
     (csym_reg_keep hr3 xW).trans hW2,
     (csym_reg_keep hr3 xMask).trans ((csym_reg_keep hr2 xMask).trans (by csym_reg hr1 []; exact shift_mask_full hw1)),
     by csym_reg hr3 [hhp2, hE2, hu5_2, hu3_2, base, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul]; exact hm126,
     by csym_reg hr3 [hu5_2, hu3_2, base, Nat.add_assoc, Nat.reduceAdd],
     (csym_reg_keep hr3 xE).trans hE2, (csym_reg_keep hr3 xB).trans ((csym_reg_keep hr2 xB).trans (by csym_reg hr1 [])),
     (csym_reg_keep hr3 xF).trans ((csym_reg_keep hr2 xF).trans hxF1),
     by csym_reg hr3 [hhp2, hE2, hu5_2, hu3_2, base, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul]; dsimp only [m_pk0] at hm109; rw [hm109]; pm_omega,
     by csym_reg hr3 [], fun _ _ => by rw [hm3], fun _ ht => by pm_omega,
     by rw [hm3]; dsimp only [m_pk0, base]; simp⟩
  exact detTAt_reidx (smPkLoop_da E rkPos hrk (oS + 97) m_pk0 hbPkL hfh hB
    (fun z hz => by dsimp only [m_pk0]; pm_upd_fast; exact hlow2 z hz)
    (fixedCells_congr hfc2 fun j hj _ _ _ _ => by dsimp only [m_pk0, base]; pm_upd_fast)
    (by dsimp only [m_pk0, base]; pm_upd_fast) hPk0) (by pm_omega) (by pm_omega) (by pm_omega)

private theorem smAllocSlice_da (E : SmEnv w) (offPos offLen ptrOff oA : Nat)
    (hb : BlockAt p oA (smAllocSlice offPos offLen ptrOff oA)) (hpCur pos len : Nat) {c : RAMCfg numRegs}
    (hhpCur : E.hp + 149 ≤ hpCur) (hoffP : offPos ≤ 13) (hoffL : offLen ≤ 13) (hptr : ptrOff ≤ 13)
    (hPos : E.m_entry (E.hp + 112 + offPos) = pos) (hLen : E.m_entry (E.hp + 112 + offLen) = len)
    (hle : pos + len ≤ E.body.length) (hfh : Fits w (hpCur + (9 * len) / w + 2))
    (hB : hpCur + (9 * len) / w + 2 < E.Bnd) (hSt : SmSliceSt w E.fp E.hp hpCur E.q0 E.m_entry c) :
    let hpNext := hpCur + (9 * len) / w + 2; let slice := (E.body.drop pos).take len
    DetTAt (spec := spec) w M p oA 70 c
      (fun c' => SmSliceSt w E.fp E.hp hpNext E.q0 E.m_entry c' ∧ c'.data.mem ((E.hp + 128) + ptrOff) = hpCur ∧
        (∀ z, z < hpCur → z ≠ (E.hp + 128) + ptrOff → c'.data.mem z = c.data.mem z) ∧
        BlobAt w c'.data.mem E.hb0 hpNext hpCur (BitCodec.encode slice)) (38 * len + 33) E.Bnd := by
  intro hpNext slice
  have hw := E.hw; have hfBody := E.hfBody
  have hw0 : 0 < w := (by pm_omega); have hw16 : 16 ≤ w := (by pm_omega)
  have hsl_len : slice.length = len := by dsimp only [slice]; rw [List.length_take, List.length_drop]; pm_omega
  obtain ⟨-, -, hxh⟩ := blob_facts hw0 E.hBlob; let Lb := 9 * len + 1
  let m_mid := Function.update c.data.mem ((E.hp + 128) + ptrOff) hpCur
  have hsrc0 : ∀ i, i < 9 * pos + 9 * len → E.x + 1 + i / w < E.hp := fun i hi => by
    have : i / w ≤ 9 * E.body.length / w := Nat.div_le_div_right (by pm_omega); pm_omega
  det_split hb [smAllocSlice] => [hbPre, hbLoop, hbPost]
  have h112 : E.hp + 128 - 16 = E.hp + 112 := by pm_omega
  have hB_cur : hpCur + 2 < E.Bnd := by have := Nat.zero_le ((9 * len) / w); pm_omega
  have hm126 : Function.update c.data.mem (E.hp + 128 + ptrOff) hpCur (E.hp + 112 + 14) = E.x + 1 := by
    pm_upd_fast; exact (hSt.hlow _ (by pm_omega)).trans E.h126
  have hmPos : Function.update c.data.mem (E.hp + 128 + ptrOff) hpCur (E.hp + 112 + offPos) = pos := by
    pm_upd_fast; exact (hSt.hlow _ (by pm_omega)).trans hPos
  have hmLen : Function.update c.data.mem (E.hp + 128 + ptrOff) hpCur (E.hp + 112 + offLen) = len := by
    pm_upd_fast; exact (hSt.hlow _ (by pm_omega)).trans hLen
  have hq0 := Nat.zero_le ((9 * len) / w)
  csym_step 25 hbPre [smSlicePre] [hSt.hhp, hSt.hF, h112, hmPos, hmLen] => c1 hq1 hr1 hm1
  csym_eval [hSt.hhp, hSt.hF, h112, hmPos, hmLen] at hm1
  have hSeg0 : SegSt w E.fp hpCur Lb m_mid E.q0 (fun _ => false) 0 c1 :=
    ⟨hq1.trans hSt.hq, (csym_reg_keep hr1 regFp).trans hSt.hfp, (csym_reg_keep hr1 regHp).trans hSt.hhp,
     (csym_reg_keep hr1 xW).trans hSt.hW, (csym_reg_keep hr1 xMask).trans hSt.hM, (csym_reg_keep hr1 xB).trans hSt.hB,
     by csym_reg hr1 [hSt.hhp], by csym_reg hr1 [],
     fun z hz => by rw [hm1]; pm_upd_fast; rfl, by rw [hm1]; pm_upd_fast; dsimp only [Lb]; pm_omega, fun _ hi => by pm_omega,
     by rw [hm1, show hpCur + 1 + 0 / w = hpCur + 1 by simp, Function.update_self]; simp⟩
  have hfh_cur : Fits w hpCur := fits_mono hfh (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hcL : (copyLoop (oA + 25)).length = 38 := by simp [copyLoop]
  refine detTAt_step_detBT4Ex (seg_loop_detBT4 (spec := spec) (M := M) (oL := oA + 25) (Nbound := oA + 63)
      hbLoop E.fp hpCur Lb E.Bnd m_mid E.q0 (fun _ => false) 0 (E.x + 1) (9 * pos) len (E.hp + 128) hw16
      (fits_mono E.hfBody (by pm_omega))
      (fits_mono hfh_cur (by have : (9 * pos + 9 * len) / w ≤ 9 * E.body.length / w := Nat.div_le_div_right (by pm_omega); pm_omega))
      (fits_mono E.hfBody (by pm_omega)) (fits_mono hfh (by rw [Nat.zero_add]; pm_omega))
      (fun i hi => lt_of_lt_of_le (hsrc0 i hi) (by pm_omega)) (by rw [Nat.zero_add]; pm_omega)
      (by have : (9 * pos + 9 * len) / w ≤ 9 * E.body.length / w := Nat.div_le_div_right (by pm_omega); pm_omega))
    ⟨hSeg0, by csym_reg hr1 [hSt.hhp, hSt.hF, h112, hm126], by csym_reg hr1 [hSt.hhp, hSt.hF, h112, hmPos]; pm_omega,
     by csym_reg hr1 [hSt.hhp, hSt.hF, h112, hmPos, hmLen]; pm_omega, (csym_reg_keep hr1 xF).trans hSt.hF⟩
    le_rfl (fun c2 ⟨⟨hq2, hF2, hH2, hW2, hM2, hB2, _, _, hlow2, hhd2, hbits2, hinv2⟩, hxF2⟩ => ?_)
    rfl (by rw [hcL]; pm_omega) (by pm_omega)
  have hd_sub : (Lb - 1) / w ≤ Lb := le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
  refine detTAt_csym_ns_end hbPost (by csym_run_d smSlicePost)
    (by pm_csym_safe [hH2, hW2, hhd2, Lb, Nat.add_sub_cancel])
    (by pm_csym_touch [hH2]) (fun c3 hq3 hr3 hm3 => ?_) (by rw [hcL]) (by rw [hcL]) (by pm_omega)
  have hLb_enc : (BitCodec.encode slice).length = Lb := by rw [enc_len, hsl_len]
  have hwf : wordsFor w (BitCodec.encode slice).length = (9 * len) / w + 1 := by
    rw [hLb_enc, wordsFor_eq hw0 (by dsimp only [Lb]; pm_omega)]; simp only [Lb, Nat.add_sub_cancel]
  refine ⟨⟨hq3.trans hq2, (csym_reg_keep hr3 regFp).trans hF2,
    by csym_reg hr3 [hH2, hW2, hhd2, Lb, Nat.add_sub_cancel, hpNext],
    (csym_reg_keep hr3 xW).trans hW2, (csym_reg_keep hr3 xMask).trans hM2,
    (csym_reg_keep hr3 xB).trans hB2, (csym_reg_keep hr3 xF).trans hxF2,
    fun z hz => by rw [hm3, hlow2 z (by pm_omega)]; dsimp only [m_mid]; pm_upd_fast; exact hSt.hlow z hz⟩,
    by rw [hm3, hlow2 _ (by pm_omega)]; exact Function.update_self ..,
    fun z hz hne => by rw [hm3, hlow2 z hz]; exact Function.update_of_ne hne ..,
    ⟨by rw [hm3, hhd2, hLb_enc], by have := E.hhb; pm_omega, by rw [hwf]; dsimp only [hpNext]; pm_omega, ?_⟩⟩
  rw [unpackWords_eq_iff_sb hw0]; intro i hi; rw [hLb_enc] at hi
  rw [hm3, show (BitCodec.encode slice)[i]'(by rw [hLb_enc]; exact hi) = (BitCodec.encode slice).getD i false by
    simp [List.getD, List.getElem?_eq_getElem (by rw [hLb_enc]; exact hi)]]
  by_cases hi9 : i < 9 * len
  · have hb1 := hbits2 i (by pm_omega); beta_reduce at hb1; rw [hb1, ite_eq_right (Nat.not_lt_zero i), Nat.sub_zero]
    have hsbm : sb w m_mid (E.x + 1) (9 * pos + i) = sb w E.m0 (E.x + 1) (9 * pos + i) := by
      unfold sb; have := hsrc0 (9 * pos + i) (by pm_omega); dsimp only [m_mid]
      rw [Function.update_of_ne (by pm_omega), hSt.hlow _ (by pm_omega), E.hlow0 _ this]
    rw [hsbm, sb_slice_eq hw0 E.hBlob (by rw [hsl_len]; exact hle) (by rw [hsl_len]) (by rw [hsl_len]; exact hi9)]
  · obtain rfl : i = 9 * len := by dsimp only [Lb] at hi; pm_omega
    rw [show 9 * len = 9 * slice.length by rw [hsl_len], enc_gD_last slice]; unfold sb
    rw [Nat.zero_add] at hinv2; rw [hsl_len]; exact testBit_false_of_lt_pow hinv2 le_rfl

private theorem smAddrArm_da (ℓ : Nat) (Pt : Type) [BitCodec Pt] (E : SmEnv w)
    (ct pq : List (BitVec 8)) (pk : PublicKey) (addrOk addrPos addrLen : Nat)
    (haddrOk : addrOk = 0 ∨ addrOk = 1) (haddr : addrOk = 1 → addrPos + addrLen ≤ E.body.length)
    (oAd hp1 hp2 hp3 : Nat) {c : RAMCfg numRegs} (hbAd : BlockAt p oAd (smAddrArm oAd))
    (hhp1 : E.hp + 150 ≤ hp1) (hhp2 : hp1 + 2 ≤ hp2) (hhp3 : hp2 + 2 ≤ hp3)
    (hfh : Fits w (hp3 + if addrOk = 1 then (9 * addrLen) / w + 2 else 0))
    (hB : hp3 + (if addrOk = 1 then (9 * addrLen) / w + 2 else 0) < E.Bnd)
    (h123 : E.m_entry (E.hp + 123) = addrOk) (h124 : E.m_entry (E.hp + 124) = addrPos)
    (h125 : E.m_entry (E.hp + 125) = addrLen) (hSt : SmSliceSt w E.fp E.hp hp3 E.q0 E.m_entry c)
    (hmid : SmMid w E.hb0 E.hp hp3 E.ver E.ctr E.prev pk ct pq hp1 hp2 c.data.mem) :
    let hp4 := hp3 + if addrOk = 1 then (9 * addrLen) / w + 2 else 0
    let addrOpt : Option (List (BitVec 8)) := if addrOk = 1 then some ((E.body.drop addrPos).take addrLen) else none
    DetTAt (spec := spec) w M p oAd 88 c
      (fun c' => SmSliceSt w E.fp E.hp hp4 E.q0 E.m_entry c' ∧
        SmMid w E.hb0 E.hp hp4 E.ver E.ctr E.prev pk ct pq hp1 hp2 c'.data.mem ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) E.hb0 hp4 c'.data.mem (.opt (B 32)) addrOpt
          (c'.data.mem (E.hp + 128 + 12))) (38 * (if addrOk = 1 then addrLen else 0) + 47) E.Bnd := by
  intro hp4 addrOpt; have hw := E.hw; have hw0 : 0 < w := by pm_omega
  det_split hbAd [smAddrArm] => [hbChk, hbIte]
  have hfh0 : Fits w hp3 := fits_mono hfh (Nat.le_add_right _ _)
  have hB3 : hp3 < E.Bnd := lt_of_le_of_lt (Nat.le_add_right _ _) hB
  have h123_eq : E.hp + 128 - 16 + 11 = E.hp + 123 := by pm_omega
  have hm123 : c.data.mem (E.hp + 123) = addrOk := (hSt.hlow _ (by pm_omega)).trans h123
  refine detTAt_csym_ns 7 hbChk (by csym_run_d smAddrCheck) (by pm_csym_safe [hSt.hF, h123_eq])
    (by pm_csym_touch [hSt.hF, h123_eq]) (fun c1 hq1 hr1 hm1 => ?_) rfl rfl (by pm_omega) (by pm_omega)
  have hSt1 := hSt.of_csym hq1 hr1 (fun z hz => hm1.symm ▸ hSt.hlow z hz)
  have hmid1 : SmMid w E.hb0 E.hp hp3 E.ver E.ctr E.prev pk ct pq hp1 hp2 c1.data.mem := hm1.symm ▸ hmid
  have hu3_1 : c1.data.regs u3 = addrOk := by csym_reg hr1 [hSt.hF, h123_eq, hm123]
  have hu5_1 : c1.data.regs u5 = 1 := by csym_reg hr1 []
  rcases haddrOk with ha0 | ha1
  · refine detTAt_ite_false hbIte (by simp [condHolds, hu3_1, hu5_1, ha0]) (fun hbNone => ?_) (by simp) (by simp [ha0])
    simp only [smAddrNone_length] at hbNone ⊢
    refine detTAt_csym_end hbNone (by csym_run_d smAddrNone) (by pm_csym_safe [goto, hSt1.hF])
      (by pm_csym_touch [goto, hSt1.hF]) (fun c2 hq2 hr2 hm2 => ?_) rfl rfl (by simp [ha0])
    csym_eval [goto, hSt1.hF] at hm2
    rw [show hp4 = hp3 by simp [hp4, ha0], show addrOpt = none by simp [addrOpt, ha0]]
    exact ⟨hSt1.of_csym hq2 hr2 (fun z hz => by dsimp only [goto]; rw [hm2]; pm_upd_fast; exact hSt1.hlow z hz),
      smMid_mono hw0 E.hhb hhp1 hhp2 hhp3 le_rfl hmid1 (fun z _ _ h12 _ => by dsimp only [goto]; rw [hm2, Function.update_of_ne h12]),
      by dsimp only [goto]; rw [hm2, Function.update_self]; rfl⟩
  · refine detTAt_ite_true hbIte (by simp [condHolds, hu3_1, hu5_1, ha1]) (fun hbSome => ?_) (by simp) (by simp [ha1])
    simp only [smAddrNone_length, smAddrSome_length] at hbSome ⊢
    let addrSl := (E.body.drop addrPos).take addrLen; have had_le := haddr ha1
    have had_len : addrSl.length = addrLen := by dsimp only [addrSl]; rw [List.length_take, List.length_drop]; pm_omega
    have hfh1 : Fits w (hp3 + (9 * addrLen) / w + 2) := fits_mono hfh (by simp only [ha1, ↓reduceIte]; pm_omega)
    have hB1 : hp3 + (9 * addrLen) / w + 2 < E.Bnd := by simp only [ha1, ↓reduceIte] at hB; pm_omega
    det_split hbSome [smAddrSome] => [hbSl, hbLnk]
    refine detTAt_step (smAllocSlice_da E 12 13 13 _ hbSl hp3 addrPos addrLen (by pm_omega)
        (by decide) (by decide) (by decide) (by simpa [show E.hp + 112 + 12 = E.hp + 124 by pm_omega] using h124)
        (by simpa [show E.hp + 112 + 13 = E.hp + 125 by pm_omega] using h125) had_le hfh1 hB1
        ⟨hSt1.hq, hSt1.hfp, hSt1.hhp, hSt1.hW, hSt1.hM, hSt1.hB, hSt1.hF, hSt1.hlow⟩)
      (by pm_omega) (fun c2 ⟨hSt2, hm13, hkeep2, hAdB⟩ => ?_) (by pm_omega) (by simp [ha1]; try pm_omega)
    have hhp3_le : hp3 ≤ hp3 + (9 * addrLen) / w + 2 := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have hmid2 := smMid_mono hw0 E.hhb hhp1 hhp2 hhp3 hhp3_le hmid1 (fun z _ hz _ h13 => hkeep2 z hz h13)
    refine detTAt_csym_end hbLnk (by csym_run_d smAddrLink) (by pm_csym_safe [hSt2.hF])
      (by pm_csym_touch [hSt2.hF]) (fun c3 hq3 hr3 hm3 => ?_) rfl (by pm_omega) (by simp [ha1]; try pm_omega)
    csym_eval [hSt2.hF] at hm3
    have hkeep3 : ∀ z, z ≠ E.hp + 128 + 12 → c3.data.mem z = c2.data.mem z := fun z hne => by rw [hm3, Function.update_of_ne hne]
    rw [show hp4 = hp3 + (9 * addrLen) / w + 2 by simp [hp4, ha1]; pm_omega,
        show addrOpt = some addrSl by simp [addrOpt, addrSl, ha1]]
    refine ⟨hSt2.of_csym hq3 hr3 (fun z hz => (hkeep3 z (by pm_omega)).trans (hSt2.hlow z hz)),
      smMid_mono hw0 E.hhb hhp1 hhp2 (by pm_omega) le_rfl hmid2 (fun z _ _ h12 _ => hkeep3 z h12), ?_⟩
    rw [show c3.data.mem (E.hp + 128 + 12) = E.hp + 128 + 13 by rw [hm3, Function.update_self]]
    refine ⟨by pm_omega, by have := E.hhb; pm_omega, by pm_omega, ?_⟩
    rw [(hkeep3 (E.hp + 128 + 13) (by pm_omega)).trans hm13]
    exact bytes_repr addrSl (by pm_omega) (fits_mono E.hfBody (by rw [had_len]; pm_omega))
      (blobAt_mono_mem hw0 hAdB le_rfl (fun z hz1 _ => hkeep3 z (by pm_omega)))

private theorem smParsed_repr (ℓ : Nat) (Pt : Type) [BitCodec Pt] (E : SmEnv w)
    (rkPos ctPos ctLen pqPos pqLen addrOk addrPos addrLen : Nat) (hrk : rkPos + 33 ≤ E.body.length)
    (hct : ctPos + ctLen ≤ E.body.length) (hpq : pqPos + pqLen ≤ E.body.length)
    (haddr : addrOk = 1 → addrPos + addrLen ≤ E.body.length) (hp1 hp2 hpEnd : Nat) (mem : Nat → Nat)
    (hhp1 : E.hp + 150 ≤ hp1) (hhp2 : hp1 + 2 ≤ hp2) (hhp4 : hp2 + 2 ≤ hpEnd)
    (hmid : SmMid w E.hb0 E.hp hpEnd E.ver E.ctr E.prev
      ⟨⟨(E.body.drop (rkPos + 1)).take 32, by rw [List.length_take, List.length_drop]; pm_omega⟩⟩
      ((E.body.drop ctPos).take ctLen) ((E.body.drop pqPos).take pqLen) hp1 hp2 mem)
    (hAdR : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) E.hb0 hpEnd mem (.opt (B 32))
      (if addrOk = 1 then some ((E.body.drop addrPos).take addrLen) else none) (mem (E.hp + 128 + 12))) :
    Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) E.hb0 hpEnd mem (.opt signalParsedT)
      (some (smOutVal ℓ Pt E.body E.ver E.ctr E.prev rkPos hrk ctPos ctLen pqPos pqLen addrOk addrPos addrLen))
      (E.hp + 128) := by
  let base := E.hp + 128; let rest := (E.body.drop (rkPos + 1)).take 32
  let pk : PublicKey := ⟨⟨rest, by clear hmid hAdR; dsimp only [rest]; rw [List.length_take, List.length_drop]; pm_omega⟩⟩
  let ct := (E.body.drop ctPos).take ctLen; let pq := (E.body.drop pqPos).take pqLen
  have hhb := E.hhb
  have hrest32 : rest.length = 32 := by dsimp only [rest]; rw [List.length_take, List.length_drop]; pm_omega
  have henc_pk : BitCodec.encode pk = deframe 32 rest := by
    have h1 := encode_pk_of_take32 rest (by rw [hrest32])
    rwa [show (⟨⟨rest.take 32, by simp [List.length_take, hrest32]⟩⟩ : PublicKey) = pk from
      congrArg (fun v => ({ bytes := v } : PublicKey)) (Subtype.ext (List.take_of_length_le (by rw [hrest32])))] at h1
  have mkP {t u : Ty (atomicSig ℓ Pt)} {a : t.denote} {b : u.denote} {j x1 x2 : Nat}
      (h1 : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) E.hb0 hpEnd mem t a x1)
      (h2 : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) E.hb0 hpEnd mem u b x2)
      (hj : j ≤ 18) (hA : mem (base + j) = x1) (hB : mem (base + (j + 1)) = x2) :
      Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) E.hb0 hpEnd mem (.prod t u) (a, b) (base + j) :=
    ⟨by pm_omega, by pm_omega, by pm_omega, by rw [hA]; exact h1, by rw [show base + j + 1 = base + (j + 1) by pm_omega, hB]; exact h2⟩
  have hVer : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) E.hb0 hpEnd mem U8 E.ver (base + 14) :=
    wordBlob_repr (by show BitCodec.encode E.ver = BitCodec.encode (BitVec.ofNat 8 E.ver.toNat); simp)
      (by norm_num) (by have := E.hw; pm_omega) (fits_of_le64 E.hw (by norm_num))
      (by pm_omega) (by pm_omega) (by pm_omega) hmid.hfc.c14 hmid.hfc.c15
  have hCtr : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) E.hb0 hpEnd mem U32 E.ctr (base + 16) :=
    wordBlob_repr (by show BitCodec.encode E.ctr = BitCodec.encode (BitVec.ofNat 32 E.ctr.toNat); simp)
      (by norm_num) (by have := E.hw; pm_omega) (fits_of_le64 E.hw (by norm_num))
      (by pm_omega) (by pm_omega) (by pm_omega) hmid.hfc.c16 hmid.hfc.c17
  have hPrev : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) E.hb0 hpEnd mem U32 E.prev (base + 18) :=
    wordBlob_repr (by show BitCodec.encode E.prev = BitCodec.encode (BitVec.ofNat 32 E.prev.toNat); simp)
      (by norm_num) (by have := E.hw; pm_omega) (fits_of_le64 E.hw (by norm_num))
      (by pm_omega) (by pm_omega) (by pm_omega) hmid.hfc.c18 hmid.hfc.c19
  have hPkR : Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) E.hb0 hpEnd mem PK pk (base + 20) :=
    ⟨by pm_omega, by change Fits w (BitCodec.encode pk).length; rw [henc_pk, deframe_length]; exact fits_64 E.hw (by decide), hmid.hPk⟩
  have hCtR := bytes_repr (ℓ := ℓ) (Pt := Pt) ct (by pm_omega)
    (fits_mono E.hfBody (by dsimp only [ct]; rw [List.length_take, List.length_drop]; pm_omega)) hmid.hCt
  have hPqR := bytes_repr (ℓ := ℓ) (Pt := Pt) pq (by pm_omega)
    (fits_mono E.hfBody (by dsimp only [pq]; rw [List.length_take, List.length_drop]; pm_omega)) hmid.hPq
  rw [smOutVal_unclamped ℓ Pt E.body E.ver E.ctr E.prev rkPos hrk ctPos ctLen pqPos pqLen addrOk addrPos addrLen hct hpq haddr]
  refine ⟨by pm_omega, by pm_omega, by pm_omega, ?_⟩
  rw [hmid.hfc.c0]
  exact mkP
    (mkP hVer (mkP hPkR (mkP hCtr hPrev (by decide) hmid.hfc.c7 hmid.hfc.c8) (by decide) hmid.hfc.c5 hmid.hfc.c6)
      (by decide) hmid.hfc.c3 hmid.hfc.c4)
    (mkP hCtR (mkP hPqR hAdR (by decide) hmid.hm11 rfl) (by decide) hmid.hm9 hmid.hfc.c10)
    (by decide) hmid.hfc.c1 hmid.hfc.c2

/-- **`rAcc = 0` unified `DetTB` spec of `smOut`**: writes `none` in `7` steps, touching `< B`. -/
theorem smOut_none_detTB (ℓ : Nat) (Pt : Type) [BitCodec Pt] (dst oOut hb0 fp hp q0 B : Nat)
    (m0 : Nat → Nat) (hw : 16 ≤ w) (hb : BlockAt p oOut (smOut w dst oOut))
    (hdst : fp + dst < hp) (hfh : Fits w hp) (hB : hp ≤ B) :
    DetTB (spec := spec) w M p oOut 379
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.regs rAcc = 0 ∧ (∀ addr, addr < hp → c.data.mem addr = m0 addr))
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp ∧
        (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb0 (c'.data.regs regHp) c'.data.mem
          (.opt signalParsedT) none (c'.data.mem (fp + dst)))
      7 (fun _ => B) := by
  det_split hb [smOut] => [hbC, hbIte]
  refine detTAt_intro fun c ⟨hq, hfp, hhp, hrA, hlow⟩ => ?_
  refine detTAt_const u4 1 hbC (fits_two_pow_le hw (by norm_num)) ?_ (by pm_omega) (by pm_omega)
  refine detTAt_ite_false hbIte (by simp [condHolds, exec, set_regs, hrA]) (fun hbNone => ?_) (by simp) (by pm_omega)
  simp only [smOutNone_length] at hbNone ⊢
  have hfp' : (exec (.const u4 1) c).data.regs regFp = fp := by
    simp [exec, set_regs, Function.update_of_ne (by decide : regFp ≠ u4), hfp]
  have hhp' : (exec (.const u4 1) c).data.regs regHp = hp := by
    simp [exec, set_regs, Function.update_of_ne (by decide : regHp ≠ u4), hhp]
  have hm' : (exec (.const u4 1) c).data.mem = c.data.mem := by simp [exec, set_mem]
  refine detTAt_csym_end hbNone (by csym_run_d smOutNone)
    (by csym_eval [goto, hfp']; exact ⟨fits_mono hfh (by pm_omega), fits_mono hfh (by pm_omega), fits_mono hfh (by pm_omega)⟩)
    (by csym_eval [goto, hfp']; pm_omega)
    (fun c1 hq1 hr1 hm1 => ?_) rfl rfl (by pm_omega)
  csym_eval [goto, hfp', hm'] at hm1
  exact ⟨hq1.trans hq, (csym_reg_keep hr1 regFp).trans hfp', (csym_reg_keep hr1 regHp).trans hhp',
    fun a ha hne => by dsimp only [goto] at hm1 ⊢; rw [hm1, Function.update_of_ne hne]; exact hlow a ha,
    by dsimp only [goto] at hm1 ⊢; rw [hm1, Function.update_self]; rfl⟩

/-- **`rAcc = 1` unified `DetTB` spec of `smOut`**: materializes `some (smOutVal …)` touching `< B`. -/
theorem smOut_some_detTB (ℓ : Nat) (Pt : Type) [BitCodec Pt] (body : List (BitVec 8))
    (ver : BitVec 8) (ctr prev : BitVec 32)
    (rkPos ctPos ctLen pqPos pqLen addrOk addrPos addrLen : Nat)
    (hrk : rkPos + 33 ≤ body.length) (hct : ctPos + ctLen ≤ body.length)
    (hpq : pqPos + pqLen ≤ body.length) (haddrOk : addrOk = 0 ∨ addrOk = 1)
    (haddr : addrOk = 1 → addrPos + addrLen ≤ body.length)
    (dst oOut hb0 fp hp x q0 Bnd : Nat) (m0 : Nat → Nat) (hw : 64 ≤ w)
    (hb : BlockAt p oOut (smOut w dst oOut))
    (hdst : fp + dst < hb0) (hhb : hb0 ≤ hp) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode body))
    (hfBody : Fits w (9 * body.length + 1)) (hfit : Fits w (hp + smOutBound ctLen pqLen addrOk addrLen))
    (hB : hp + smOutBound ctLen pqLen addrOk addrLen ≤ Bnd) :
    DetTB (spec := spec) w M p oOut 379
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs rAcc = 1 ∧
        (∀ addr, addr < hp → c.data.mem addr = m0 addr) ∧
        SmOutSlots hp x ver ctr prev rkPos ctPos ctLen pqPos pqLen addrOk addrPos addrLen c.data.mem)
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ hp ≤ c'.data.regs regHp ∧
        c'.data.regs regHp ≤ hp + smOutBound ctLen pqLen addrOk addrLen ∧
        (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb0 (c'.data.regs regHp) c'.data.mem
          (.opt signalParsedT)
          (some (smOutVal ℓ Pt body ver ctr prev rkPos hrk ctPos ctLen pqPos pqLen addrOk addrPos addrLen))
          (c'.data.mem (fp + dst)))
      (smOutBound ctLen pqLen addrOk addrLen) (fun _ => Bnd) := by
  have hw0 : 0 < w := by pm_omega
  have hd255 : 255 / w ≤ 255 := Nat.div_le_self _ _
  have hd_ct : (9 * ctLen) / w ≤ 9 * ctLen := Nat.div_le_self _ _
  have hd_pq : (9 * pqLen) / w ≤ 9 * pqLen := Nat.div_le_self _ _
  have hd_ad : (9 * addrLen) / w ≤ 9 * addrLen := Nat.div_le_self _ _
  have hfit' : Fits w (hp + (38 * (ctLen + pqLen + if addrOk = 1 then addrLen else 0) + 2000)) := hfit
  let base := hp + 128; let hp1 := base + 22 + 255 / w; let hp2 := hp1 + (9 * ctLen) / w + 2
  let hp3 := hp2 + (9 * pqLen) / w + 2; let hp4 := hp3 + if addrOk = 1 then (9 * addrLen) / w + 2 else 0
  have hhp1 : hp + 150 ≤ hp1 := Nat.le_add_right _ _
  have hhp2 : hp1 + 2 ≤ hp2 := Nat.add_le_add_right (Nat.le_add_right _ _) 2
  have hhp3 : hp2 + 2 ≤ hp3 := Nat.add_le_add_right (Nat.le_add_right _ _) 2
  have hhp4_ge : hp2 + 2 ≤ hp4 := le_trans hhp3 (Nat.le_add_right _ _)
  have hhp4_lt : hp4 < hp + smOutBound ctLen pqLen addrOk addrLen := by
    dsimp only [hp4, hp3, hp2, hp1, base, smOutBound]
    generalize 255 / w = q0 at hd255 ⊢; generalize (9 * ctLen) / w = q1 at hd_ct ⊢
    generalize (9 * pqLen) / w = q2 at hd_pq ⊢; generalize (9 * addrLen) / w = q3 at hd_ad ⊢
    split_ifs <;> pm_omega
  have hhp4_le : hp4 ≤ hp + smOutBound ctLen pqLen addrOk addrLen := le_of_lt hhp4_lt
  have hB4 : hp4 < Bnd := lt_of_lt_of_le hhp4_lt hB
  have hB3 : hp3 < Bnd := lt_of_le_of_lt (Nat.le_add_right _ _) hB4
  have hB2 : hp2 < Bnd := by dsimp only [hp3] at hB3; pm_omega
  have hB1 : hp1 < Bnd := by dsimp only [hp2] at hB2; pm_omega
  have hfit4 : Fits w hp4 := fits_mono hfit hhp4_le
  have hfit3 : Fits w hp3 := fits_mono hfit4 (Nat.le_add_right _ _)
  have hfit2 : Fits w hp2 := fits_mono hfit3 (by pm_omega)
  det_split hb [smOut] => [hbC, hbIte]
  refine detTAt_intro fun c ⟨hq, hfp, hhp, hrA, hlow0, h101, h103, h105, h109, h118, h119, h121, h122, h123, h124, h125, h126⟩ => ?_
  set m_entry := c.data.mem with hm_entry
  let E : SmEnv w := ⟨body, ver, ctr, prev, hb0, fp, hp, x, q0, Bnd, m0, m_entry, hw, hhb, hlow0, hBlob, hfBody, h126⟩
  refine detTAt_const u4 1 hbC (fits_64 hw (by decide)) ?_ (by pm_omega) (by unfold smOutBound; pm_omega)
  refine detTAt_ite_true hbIte (by simp [condHolds, exec, set_regs, hrA]) (fun hbSome => ?_) (by simp) (by unfold smOutBound; pm_omega)
  simp only [smOutNone_length, smOutSome_length] at hbSome ⊢
  det_split hbSome [smOutSome] => [hbSc, hbPr, hbPkS, hbPkL, hbCt, hbPq, hbAd, hbFn]
  have hdl : (deconvLoop (oOut + 104)).length = 44 := rfl
  refine detTAt_step (smPkBlock_da E rkPos hrk (oOut + 7) hbSc hbPr hbPkS hbPkL
      (fits_mono hfit' (by dsimp only [E]; pm_omega)) hB1 h101 h103 h105 h109
      (by simp [goto, hq]; rfl) (by simp [goto, exec, set_regs, Function.update_of_ne (by decide : regFp ≠ u4), hfp]; rfl)
      (by simp [goto, exec, set_regs, Function.update_of_ne (by decide : regHp ≠ u4), hhp]; rfl)
      (by simp [goto, exec, set_mem]; rfl))
    (by pm_omega) (fun c1 ⟨hSt1, hfc1, hPkB⟩ => ?_) (by pm_omega) (by unfold smOutBound; pm_omega)
  refine detTAt_step (smAllocSlice_da E 6 7 9 _ hbCt hp1 ctPos ctLen (by dsimp only [E]; pm_omega) (by decide) (by decide) (by decide)
      (by simpa [show hp + 112 + 6 = hp + 118 by pm_omega] using h118)
      (by simpa [show hp + 112 + 7 = hp + 119 by pm_omega] using h119) hct hfit2 hB2 hSt1)
    (by pm_omega) (fun c2 ⟨hSt2, hm9, hkeep2, hCtB⟩ => ?_) (by pm_omega) (by unfold smOutBound; pm_omega)
  have hfc2 := fixedCells_congr hfc1 (fun j hj h9 _ _ _ => hkeep2 (base + j) (by dsimp only [base]; pm_omega) (by dsimp only [E, base]; pm_omega))
  have hPkB2 := blobAt_mono_mem (hp2 := hp2) hw0 hPkB (by dsimp only [E, hp2, hp1, base]; pm_omega) (fun z hz1 hz2 => hkeep2 z hz2 (by dsimp only [E, base] at hz1 ⊢; pm_omega))
  refine detTAt_step (smAllocSlice_da E 9 10 11 _ hbPq hp2 pqPos pqLen (by dsimp only [E]; pm_omega) (by decide) (by decide) (by decide)
      (by simpa [show hp + 112 + 9 = hp + 121 by pm_omega] using h121)
      (by simpa [show hp + 112 + 10 = hp + 122 by pm_omega] using h122) hpq hfit3 hB3 hSt2)
    (by pm_omega) (fun c3 ⟨hSt3, hm11, hkeep3, hPqB⟩ => ?_) (by pm_omega) (by unfold smOutBound; pm_omega)
  have hmid3 : SmMid w hb0 hp hp3 ver ctr prev
      ⟨⟨(body.drop (rkPos + 1)).take 32, by rw [List.length_take, List.length_drop]; pm_omega⟩⟩
      ((body.drop ctPos).take ctLen) ((body.drop pqPos).take pqLen) hp1 hp2 c3.data.mem :=
    ⟨fixedCells_congr hfc2 (fun j hj _ h11 _ _ => hkeep3 (base + j) (by dsimp only [base]; pm_omega) (by dsimp only [E, base]; pm_omega)),
     (hkeep3 (base + 9) (by dsimp only [base]; pm_omega) (by dsimp only [E, base]; pm_omega)).trans hm9, hm11,
     blobAt_mono_mem hw0 hPkB2 (by pm_omega) (fun z hz1 hz2 => hkeep3 z hz2 (by dsimp only [E, base] at hz1 ⊢; pm_omega)),
     blobAt_mono_mem hw0 hCtB (by pm_omega) (fun z hz1 hz2 => hkeep3 z hz2 (by dsimp only [E, base] at hz1 ⊢; pm_omega)), hPqB⟩
  refine detTAt_step (smAddrArm_da ℓ Pt E _ _ _ addrOk addrPos addrLen haddrOk haddr _ hp1 hp2 hp3
      hbAd hhp1 hhp2 hhp3 hfit4 hB4 h123 h124 h125 hSt3 hmid3)
    (by pm_omega) (fun c4 ⟨hSt4, hmid4, hAdR⟩ => ?_) (by pm_omega) (by unfold smOutBound; pm_omega)
  refine detTAt_csym_end hbFn (by csym_run_d smFinish)
    (by csym_eval [hSt4.hfp]; dsimp only [E]; exact ⟨fits_mono hfit' (by pm_omega), fits_mono hfit' (by pm_omega)⟩)
    (by csym_eval [hSt4.hfp]; dsimp only [E]; pm_omega) (fun c5 hq5 hr5 hm5 => ?_) rfl (by pm_omega) (by unfold smOutBound; pm_omega)
  csym_eval [hSt4.hfp, hSt4.hF] at hm5
  have hkeep5 : ∀ z, z ≠ fp + dst → c5.data.mem z = c4.data.mem z := fun z hne => by rw [hm5, Function.update_of_ne hne]
  have hhp5 : c5.data.regs regHp = hp4 := (csym_reg_keep hr5 regHp).trans hSt4.hhp
  refine ⟨hq5.trans hSt4.hq, (csym_reg_keep hr5 regFp).trans hSt4.hfp, by rw [hhp5]; pm_omega,
    by rw [hhp5]; exact hhp4_le, fun a ha hne => by rw [hkeep5 a hne, hSt4.hlow a (by dsimp only [E]; pm_omega)]; exact hlow0 a ha, ?_⟩
  rw [hhp5, show c5.data.mem (fp + dst) = hp + 128 by rw [hm5, Function.update_self]]
  exact smParsed_repr ℓ Pt E rkPos ctPos ctLen pqPos pqLen addrOk addrPos addrLen
    hrk hct hpq haddr hp1 hp2 hp4 c5.data.mem (by omega) (by omega) hhp4_ge
    (smMid_mono hw0 hhb (by omega) (by omega) hhp4_ge le_rfl hmid4 (fun z hz1 _ _ _ => hkeep5 z (by clear hmid4 hAdR; dsimp only [E] at hz1 ⊢; pm_omega)))
    (by rw [hkeep5 (base + 12) (by clear hmid4 hAdR; dsimp only [base]; pm_omega)]
        exact Repr_stable w (@sEnc (atomicSig ℓ Pt) _)
          (fun z hz1 _ => hkeep5 z (by clear hmid4 hAdR; dsimp only [E] at hz1 ⊢; pm_omega)) (.opt (B 32)) _ _ hAdR)

end Det

end Computational.Proofs.WordRAM.Compile.Templates.SignalMsgOut
