/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.WrapPreKey -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.ConvFin -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble
import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec
import Computational.Proofs.WordRAM.Compile.AutoCodec.Micro
meta import Lean

/-!
# Macro-free `spqrStateJoin` finisher template (lane L1c)

Untrusted. Relocatable word-RAM finisher `spqrJoinFin w dst o` for `AtomicPureOp.spqrStateJoin`
(`spqrStatePartsT → B 32`, `cost = 11200`) at `64 ≤ w`, zero `.macro` instructions.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.SpqrStateJoin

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
  Fits wordsFor unpackWords)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt cellPtr)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil execs_queries)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (InstrsTouchedBelow InstrTouchedBelow
  execs_touchedBelow)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb rdVal rdVal_sb
  unpackWords_eq_iff_sb)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF
  u1 u2 u3 u4 u5 rdCode wrCode copyLoop Keep rdCode_length wrCode_length copyLoop_length)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl fl_append fl_length fl_take
  SegSt)
open Computational.Proofs.WordRAM.Compile.Templates.BytesFin (ldArg ProPre)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (sb_blob_fl gD_app_l gD_app_r
  gD_take blob_facts)
open Computational.Proofs.WordRAM.Compile.Templates.Varint (vbyte vbyte_succ)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length
  fits_64 shl_32 mul_mask_64 DetTB DetTAt detTAt_intro detTAt_done detTAt_mono detTAt_reidx
  detTAt_seq detTAt_straight detTAt_step_detTB detTAt_step_detTB_end detTAt_step_detBT4
  detTAt_step_detBT4Ex_end detTAt_ite_cases detTAt_while isNoMemAll noMemAll_touchedBelow
  rdCode_detBT4 seg_loop_detBT4 symExecC csym_reg_keep detTAt_csym detTAt_csym_ns
  detTAt_csym_ns_end sTB sTBe)
open Computational.Proofs.WordRAM.Compile.Templates.ConvLoop (fixCode step8Code cbodyCode convLoop
  fixCode_length convLoop_length frameV fix_det)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length encode_bv_getD
  div_lt_wordsFor)
open Computational.Proofs.WordRAM.Compile.Templates.WrapPreKey (OutSt outSt_goto segSt_congr
  openOut step0 step1 maskLoad32 lenBlob emit1 emitVar copyAll prepClamp closeClamp VSpec
  openOut_length step0_length step1_length maskLoad32_length lenBlob_length emit1_length
  emitVar_length copyAll_length prepClamp_length closeClamp_length
  openOut_detTB wrStep9_detTB emit1_detTB emitVar_detTB copyAll_detTB closeClamp_detTB)
open Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec (SymRegs SymExpr SafeAllObls
  TouchAllObls SymState)
open Computational.Proofs.WordRAM.Compile.AutoCodec.Micro (blkSplit loopParts)

public section

/-! ## 1. Pure protobuf wire model & step budget -/
def leb (n : Nat) : List (BitVec 8) :=
  if n < 128 then [BitVec.ofNat 8 n] else BitVec.ofNat 8 (n % 128 + 128) :: leb (n / 128)
termination_by n
decreasing_by omega

theorem leb_facts : ∀ n : Nat, VSpec n (leb n) ∧ (leb n).length ≤ n / 128 + 2 := fun n => by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [leb]; split_ifs with hlt
    · refine ⟨⟨by simp, fun j hj => ?_, by simp [hlt], fun i hi => by simp at hi⟩, by simp⟩
      obtain rfl : j = 0 := by simp at hj; pm_omega
      simp only [List.getElem_cons_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by pm_omega : n < 2 ^ 8),
        vbyte, Nat.pow_zero, Nat.div_one, Nat.zero_add, Nat.pow_one, Nat.div_eq_of_lt hlt]; pm_omega
    · obtain ⟨hv, hlen⟩ := ih (n / 128) (Nat.div_lt_self (by pm_omega) (by decide))
      refine ⟨⟨by simp, fun j hj => ?_, ?_, fun i hi => ?_⟩, by simp only [List.length_cons]; pm_omega⟩
      · rcases j with _ | j
        · simp only [List.getElem_cons_zero, BitVec.toNat_ofNat, vbyte, Nat.pow_zero, Nat.div_one,
            Nat.zero_add, Nat.pow_one]; pm_omega
        · rw [List.getElem_cons_succ, ← vbyte_succ]; exact hv.bytes j (by simp at hj; pm_omega)
      · obtain ⟨m, hm⟩ : ∃ m, (leb (n / 128)).length = m + 1 :=
          ⟨(leb (n / 128)).length - 1, by have := hv.len_pos; pm_omega⟩
        have hlast := hv.last_lt; simp only [List.length_cons, Nat.add_sub_cancel, hm] at hlast ⊢
        rwa [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      · rcases i with _ | i
        · simp only [Nat.pow_zero, Nat.div_one]; pm_omega
        · rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]; exact hv.cont_ge i (by simp at hi; pm_omega)

private theorem leb_len_pow : ∀ (k n : Nat), 1 ≤ k → n < 128 ^ k → (leb n).length ≤ k
  | 0, _, hk, _ => by pm_omega
  | k + 1, n, _, hn => by
    rw [leb]; split_ifs with hlt
    · simp
    · rcases k with _ | k'
      · simp at hn; pm_omega
      · simp only [List.length_cons]
        have := leb_len_pow (k' + 1) (n / 128) (by pm_omega) (by rw [Nat.pow_succ'] at hn; pm_omega); pm_omega

theorem leb_len_u32 {n : Nat} (h : n < 2 ^ 32) : (leb n).length ≤ 5 :=
  leb_len_pow 5 n (by decide) (lt_trans h (by decide))
theorem leb_len_u64 {n : Nat} (h : n < 2 ^ 64) : (leb n).length ≤ 10 :=
  leb_len_pow 10 n (by decide) (lt_trans h (by decide))
theorem leb_len_mod64 (n : Nat) : (leb (n % 2 ^ 64)).length ≤ 10 :=
  leb_len_u64 (Nat.mod_lt _ (by decide))

@[expose] def sext32 (u : Nat) : Nat := if u < 2 ^ 31 then u else u + (2 ^ 64 - 2 ^ 32)

theorem sext32_lt {u : Nat} (hu : u < 2 ^ 32) : sext32 u < 2 ^ 64 := by
  unfold sext32; have hMK : (2 : Nat) ^ 32 < 2 ^ 64 := by norm_num
  generalize (2 : Nat) ^ 64 = K, (2 : Nat) ^ 32 = M at hMK hu ⊢; split_ifs <;> pm_omega
theorem sext32_eq_zero_iff {u : Nat} (_hu : u < 2 ^ 32) : sext32 u = 0 ↔ u = 0 := by
  unfold sext32; have hHM : (0 : Nat) < 2 ^ 31 := by norm_num
  have hMK : (2 : Nat) ^ 32 < 2 ^ 64 := by norm_num
  generalize (2 : Nat) ^ 64 = K, (2 : Nat) ^ 32 = M, (2 : Nat) ^ 31 = H at hHM hMK ⊢; split_ifs <;> pm_omega
theorem sext32_eval {u : Nat} (hu : u < 2 ^ 32) :
    u + ((u >>> 31) * (2 ^ 32 - 1)) <<< 32 = sext32 u := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; unfold sext32; split_ifs with hlt
  · rw [Nat.div_eq_of_lt hlt]; simp
  · have hdiv : u / 2 ^ 31 = 1 := by
      have : (2 : Nat) ^ 32 = 2 * 2 ^ 31 := by norm_num
      pm_omega
    rw [hdiv, Nat.one_mul, show (2 ^ 32 - 1) * 2 ^ 32 = 2 ^ 64 - 2 ^ 32 by decide]

@[expose] def be4 (u : Nat) : List (BitVec 8) :=
  [BitVec.ofNat 8 ((u / 2 ^ 24) % 256), BitVec.ofNat 8 ((u / 2 ^ 16) % 256),
   BitVec.ofNat 8 ((u / 2 ^ 8) % 256), BitVec.ofNat 8 (u % 256)]
/-- 32-byte little-endian encoding of `k : BitVec 256`. -/
@[expose] def le32 (k : BitVec 256) : List (BitVec 8) :=
  List.ofFn fun j : Fin 32 => k.extractLsb' (8 * j.val) 8
@[simp] theorem be4_length (u : Nat) : (be4 u).length = 4 := rfl
@[simp] theorem le32_length (k : BitVec 256) : (le32 k).length = 32 := by simp [le32]
abbrev ParamsData := Nat × Nat
abbrev VnData := List (BitVec 8) × Nat × Nat × Option ParamsData
abbrev PrevEntry := Nat × BitVec 256
abbrev DirData := Nat × List (BitVec 8) × List PrevEntry × List (BitVec 8)
abbrev LinkData := Option DirData × Option DirData
abbrev ChainData := Nat × Nat × List LinkData × List (BitVec 8) × Nat × Option ParamsData
abbrev PartsData := Option (List (BitVec 8)) × Option VnData × Option ChainData
@[expose] def encU32Field (tag : BitVec 8) (u : Nat) : List (BitVec 8) := if u = 0 then [] else tag :: leb u
@[expose] def encI32Field (tag : BitVec 8) (u : Nat) : List (BitVec 8) := if u = 0 then [] else tag :: leb (sext32 u)
@[expose] def encU64Field (tag : BitVec 8) (u : Nat) : List (BitVec 8) := if u = 0 then [] else tag :: leb u
@[expose] def encBytesUncond (tag : BitVec 8) (bs : List (BitVec 8)) : List (BitVec 8) :=
  [tag] ++ leb (bs.length % 2 ^ 64) ++ bs
@[expose] def encBytesField (tag : BitVec 8) (bs : List (BitVec 8)) : List (BitVec 8) :=
  if bs.isEmpty then [] else encBytesUncond tag bs
@[expose] def encSubMsg (tag : BitVec 8) (raw : List (BitVec 8)) : List (BitVec 8) :=
  [tag] ++ leb (raw.length % 2 ^ 64) ++ raw
@[expose] def encParamsRaw (p : ParamsData) : List (BitVec 8) := encU32Field 0x08#8 p.1 ++ encU32Field 0x10#8 p.2
@[expose] def encOptParams (tag : BitVec 8) : Option ParamsData → List (BitVec 8)
  | none => [] | some p => encSubMsg tag (encParamsRaw p)
@[expose] def encVnRaw (vn : VnData) : List (BitVec 8) :=
  encBytesField 0x0a#8 vn.1 ++ encI32Field 0x10#8 vn.2.1 ++ encI32Field 0x18#8 vn.2.2.1 ++ encOptParams 0x22#8 vn.2.2.2
@[expose] def encOptVn : Option VnData → List (BitVec 8)
  | none => [] | some vn => encSubMsg 0x0a#8 (encVnRaw vn)
@[expose] def encPrev (entries : List PrevEntry) (tail : List (BitVec 8)) : List (BitVec 8) :=
  (entries.flatMap fun e => be4 e.1 ++ le32 e.2) ++ tail.take 35
@[expose] def encDirRaw (d : DirData) : List (BitVec 8) :=
  encU32Field 0x08#8 d.1 ++ encBytesField 0x12#8 d.2.1 ++ encBytesField 0x1a#8 (encPrev d.2.2.1 d.2.2.2)
@[expose] def encOptDir (tag : BitVec 8) : Option DirData → List (BitVec 8)
  | none => [] | some d => encSubMsg tag (encDirRaw d)
@[expose] def encLinkRaw (lk : LinkData) : List (BitVec 8) := encOptDir 0x0a#8 lk.1 ++ encOptDir 0x12#8 lk.2
@[expose] def encLinks (lks : List LinkData) : List (BitVec 8) := lks.flatMap fun lk => encSubMsg 0x1a#8 (encLinkRaw lk)
@[expose] def encChainRaw (ch : ChainData) : List (BitVec 8) :=
  encI32Field 0x08#8 ch.1 ++ encU64Field 0x10#8 ch.2.1 ++ encLinks ch.2.2.1 ++
    encBytesField 0x22#8 ch.2.2.2.1 ++ encU64Field 0x28#8 ch.2.2.2.2.1 ++ encOptParams 0x32#8 ch.2.2.2.2.2
@[expose] def encOptChain : Option ChainData → List (BitVec 8)
  | none => [] | some ch => encSubMsg 0x12#8 (encChainRaw ch)
@[expose] def encOptV1 : Option (List (BitVec 8)) → List (BitVec 8)
  | none => [] | some v1 => encBytesUncond 0x1a#8 v1
@[expose] def encJoinRaw (parts : PartsData) : List (BitVec 8) :=
  encOptVn parts.2.1 ++ encOptChain parts.2.2 ++ encOptV1 parts.1
@[expose] def spqrJoinCap : Nat := 32 * 11000
/-- Per-substructure step budget (`≤ 1377 * cost + 1377 * ioW`). -/
@[expose] def dirExtra (d : DirData) : Nat := 40 * d.2.1.length + 2000 * d.2.2.1.length + 4000
@[expose] def optDirExtra : Option DirData → Nat | none => 100 | some d => dirExtra d
@[expose] def linkExtra (lk : LinkData) : Nat := 1800 + optDirExtra lk.1 + optDirExtra lk.2
@[expose] def chExtra : Option ChainData → Nat
  | none => 200 | some ch => 40 * ch.2.2.2.1.length + 1200 * ch.2.2.1.length + (ch.2.2.1.map linkExtra).sum + 5000
@[expose] def vnExtra : Option VnData → Nat | none => 200 | some vn => 40 * vn.1.length + 3000
@[expose] def v1Extra : Option (List (BitVec 8)) → Nat | none => 200 | some v1 => 40 * v1.length + 1000
@[expose] def spqrJoinExtra (parts : PartsData) : Nat :=
  5000 + v1Extra parts.1 + vnExtra parts.2.1 + chExtra parts.2.2

theorem encPrev_length (entries : List PrevEntry) (tail : List (BitVec 8)) :
    (encPrev entries tail).length = 36 * entries.length + min 35 tail.length := by
  unfold encPrev; rw [List.length_append, List.length_flatMap, List.length_take]
  have hmap : entries.map (fun e : PrevEntry => (be4 e.1 ++ le32 e.2).length) =
      List.replicate entries.length 36 := by
    induction entries with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.length_append, be4_length, le32_length, List.length_cons, List.replicate_succ, ← ih]
  rw [hmap, List.sum_replicate, smul_eq_mul]; pm_omega

private theorem encU32Field_len_le (tag : BitVec 8) {u : Nat} (hu : u < 2 ^ 32) :
    (encU32Field tag u).length ≤ 6 := by
  unfold encU32Field; split_ifs; · simp
  have := leb_len_u32 hu; simp only [List.length_cons]; pm_omega
private theorem encI32Field_len_le (tag : BitVec 8) {u : Nat} (hu : u < 2 ^ 32) :
    (encI32Field tag u).length ≤ 11 := by
  unfold encI32Field; split_ifs; · simp
  have := leb_len_u64 (sext32_lt hu); simp only [List.length_cons]; pm_omega
private theorem encU64Field_len_le (tag : BitVec 8) {u : Nat} (hu : u < 2 ^ 64) :
    (encU64Field tag u).length ≤ 11 := by
  unfold encU64Field; split_ifs; · simp
  have := leb_len_u64 hu; simp only [List.length_cons]; pm_omega
private theorem encBytesUncond_len_le (tag : BitVec 8) (bs : List (BitVec 8)) :
    (encBytesUncond tag bs).length ≤ bs.length + 11 := by
  have := leb_len_mod64 bs.length; unfold encBytesUncond; simp only [List.length_append, List.length_singleton]; pm_omega
private theorem encBytesField_len_le (tag : BitVec 8) (bs : List (BitVec 8)) :
    (encBytesField tag bs).length ≤ bs.length + 11 := by
  unfold encBytesField; split_ifs; · simp
  exact encBytesUncond_len_le tag bs
private theorem encSubMsg_len_le (tag : BitVec 8) (raw : List (BitVec 8)) :
    (encSubMsg tag raw).length ≤ raw.length + 11 := by
  have := leb_len_mod64 raw.length; unfold encSubMsg; simp only [List.length_append, List.length_singleton]; pm_omega

theorem encParamsRaw_len_le {p : ParamsData} (h1 : p.1 < 2 ^ 32) (h2 : p.2 < 2 ^ 32) :
    (encParamsRaw p).length ≤ 12 := by
  have := encU32Field_len_le 0x08#8 h1; have := encU32Field_len_le 0x10#8 h2
  simp [encParamsRaw]; pm_omega
theorem encOptParams_len_eq (tag : BitVec 8) {p : ParamsData} (h1 : p.1 < 2 ^ 32) (h2 : p.2 < 2 ^ 32) :
    (encOptParams tag (some p)).length = 2 + (encParamsRaw p).length := by
  have hle := encParamsRaw_len_le h1 h2
  unfold encOptParams encSubMsg
  rw [List.length_append, List.length_append, List.length_singleton,
    Nat.mod_eq_of_lt (lt_of_le_of_lt hle (by decide)), leb]
  simp [show (encParamsRaw p).length < 128 by pm_omega]
private theorem encOptParams_len_le (tag : BitVec 8) :
    ∀ cp? : Option ParamsData, (∀ p, cp? = some p → p.1 < 2 ^ 32 ∧ p.2 < 2 ^ 32) →
      (encOptParams tag cp?).length ≤ 14
  | none, _ => by simp [encOptParams]
  | some p, hp => by
    obtain ⟨h1, h2⟩ := hp p rfl; rw [encOptParams_len_eq tag h1 h2]
    have := encParamsRaw_len_le h1 h2; pm_omega

/-! ## 2. Heap layout predicates -/
@[expose] def U32At (hp : Nat) (m0 : Nat → Nat) (p v : Nat) : Prop :=
  p + 1 < hp ∧ v < 2 ^ 32 ∧ m0 (p + 1) % 2 ^ 32 = v
@[expose] def U64At (hp : Nat) (m0 : Nat → Nat) (p v : Nat) : Prop :=
  p + 1 < hp ∧ v < 2 ^ 64 ∧ m0 (p + 1) % 2 ^ 64 = v
@[expose] def BytesAt (w hb0 hp : Nat) (m0 : Nat → Nat) (p : Nat) (bs : List (BitVec 8)) : Prop :=
  BlobAt w m0 hb0 hp p (BitCodec.encode bs) ∧ Fits w (9 * bs.length + 1)
@[expose] def Key256At (w hb0 hp : Nat) (m0 : Nat → Nat) (p : Nat) (k : BitVec 256) : Prop :=
  BlobAt w m0 hb0 hp p (BitCodec.encode k)
@[expose] def OptAt {α : Type} (P : Nat → α → Prop) (hp : Nat) (m0 : Nat → Nat) (pOpt : Nat) :
    Option α → Prop
  | none => pOpt = 0
  | some x => 0 < pOpt ∧ pOpt < hp ∧ P (m0 pOpt) x
@[expose] def ListAt {α : Type} (P : Nat → α → Prop) (w hp : Nat) (m0 : Nat → Nat)
    (pList : Nat) (xs : List α) : Prop :=
  pList + 1 < hp ∧ m0 pList = xs.length ∧ Fits w xs.length ∧
    ∀ k (hk : k < xs.length),
      cellPtr m0 (m0 (pList + 1)) k + 1 < hp ∧
      P (m0 (cellPtr m0 (m0 (pList + 1)) k)) xs[k]
@[expose] def ParamsAt (hp : Nat) (m0 : Nat → Nat) (p : Nat) (d : ParamsData) : Prop :=
  p + 1 < hp ∧ U32At hp m0 (m0 p) d.1 ∧ U32At hp m0 (m0 (p + 1)) d.2
@[expose] def VnAt (w hb0 hp : Nat) (m0 : Nat → Nat) (p : Nat) (vn : VnData) : Prop :=
  ∃ p1 p2, p + 1 < hp ∧ p1 + 1 < hp ∧ p2 + 1 < hp ∧
    m0 (p + 1) = p1 ∧ m0 (p1 + 1) = p2 ∧
    BytesAt w hb0 hp m0 (m0 p) vn.1 ∧
    U32At hp m0 (m0 p1) vn.2.1 ∧
    U32At hp m0 (m0 p2) vn.2.2.1 ∧
    OptAt (ParamsAt hp m0) hp m0 (m0 (p2 + 1)) vn.2.2.2
@[expose] def PrevEntryAt (w hb0 hp : Nat) (m0 : Nat → Nat) (p : Nat) (e : PrevEntry) : Prop :=
  p + 1 < hp ∧ U32At hp m0 (m0 p) e.1 ∧ Key256At w hb0 hp m0 (m0 (p + 1)) e.2
@[expose] def DirAt (w hb0 hp : Nat) (m0 : Nat → Nat) (p : Nat) (d : DirData) : Prop :=
  ∃ p1 p2, p + 1 < hp ∧ p1 + 1 < hp ∧ p2 + 1 < hp ∧
    m0 (p + 1) = p1 ∧ m0 (p1 + 1) = p2 ∧
    U32At hp m0 (m0 p) d.1 ∧
    BytesAt w hb0 hp m0 (m0 p1) d.2.1 ∧
    ListAt (PrevEntryAt w hb0 hp m0) w hp m0 (m0 p2) d.2.2.1 ∧
    BytesAt w hb0 hp m0 (m0 (p2 + 1)) d.2.2.2
@[expose] def LinkAt (w hb0 hp : Nat) (m0 : Nat → Nat) (p : Nat) (lk : LinkData) : Prop :=
  p + 1 < hp ∧
    OptAt (DirAt w hb0 hp m0) hp m0 (m0 p) lk.1 ∧
    OptAt (DirAt w hb0 hp m0) hp m0 (m0 (p + 1)) lk.2
@[expose] def ChainAt (w hb0 hp : Nat) (m0 : Nat → Nat) (p : Nat) (ch : ChainData) : Prop :=
  ∃ p1 p2 p3 p4,
    p + 1 < hp ∧ p1 + 1 < hp ∧ p2 + 1 < hp ∧ p3 + 1 < hp ∧ p4 + 1 < hp ∧
    m0 (p + 1) = p1 ∧ m0 (p1 + 1) = p2 ∧ m0 (p2 + 1) = p3 ∧ m0 (p3 + 1) = p4 ∧
    U32At hp m0 (m0 p) ch.1 ∧
    U64At hp m0 (m0 p1) ch.2.1 ∧
    ListAt (LinkAt w hb0 hp m0) w hp m0 (m0 p2) ch.2.2.1 ∧
    BytesAt w hb0 hp m0 (m0 p3) ch.2.2.2.1 ∧
    U64At hp m0 (m0 p4) ch.2.2.2.2.1 ∧
    OptAt (ParamsAt hp m0) hp m0 (m0 (p4 + 1)) ch.2.2.2.2.2
@[expose] def PartsAt (w fp hp hb0 dst : Nat) (m0 : Nat → Nat) (parts : PartsData) : Prop :=
  fp + (dst + 1) < hb0 ∧ hb0 ≤ hp ∧
    ∃ p0 p1, p0 + 1 < hp ∧ p1 + 1 < hp ∧
      m0 (fp + (dst + 1)) = p0 ∧ m0 (p0 + 1) = p1 ∧
      OptAt (BytesAt w hb0 hp m0) hp m0 (m0 p0) parts.1 ∧
      OptAt (VnAt w hb0 hp m0) hp m0 (m0 p1) parts.2.1 ∧
      OptAt (ChainAt w hb0 hp m0) hp m0 (m0 (p1 + 1)) parts.2.2

private theorem encDirRaw_len_le {w hb0 hp : Nat} {m0 : Nat → Nat} {pDir : Nat} {d : DirData}
    (hd : DirAt w hb0 hp m0 pDir d) : 9 * (encDirRaw d).length + 200 ≤ dirExtra d := by
  obtain ⟨_, _, _, _, _, _, _, hctr, _⟩ := hd
  have := encU32Field_len_le 0x08#8 hctr.2.1; have := encBytesField_len_le 0x12#8 d.2.1
  have hpv := encBytesField_len_le 0x1a#8 (encPrev d.2.2.1 d.2.2.2)
  rw [encPrev_length] at hpv; simp only [encDirRaw, List.length_append, dirExtra] at *; pm_omega
private theorem encOptDir_len_le {w hb0 hp : Nat} {m0 : Nat → Nat} {pOpt : Nat} {d? : Option DirData}
    (hd : OptAt (DirAt w hb0 hp m0) hp m0 pOpt d?) (tag : BitVec 8) :
    9 * (encOptDir tag d?).length ≤ optDirExtra d? - 90 := by
  cases d? with
  | none => simp [encOptDir, optDirExtra]
  | some d =>
    have := encDirRaw_len_le hd.2.2; have := encSubMsg_len_le tag (encDirRaw d)
    simp only [encOptDir, optDirExtra] at *; pm_omega
private theorem encLinkRaw_len_le {w hb0 hp : Nat} {m0 : Nat → Nat} {pLk : Nat} {lk : LinkData}
    (hlk : LinkAt w hb0 hp m0 pLk lk) :
    9 * (encSubMsg 0x1a#8 (encLinkRaw lk)).length ≤ linkExtra lk ∧
    9 * (encLinkRaw lk).length + 100 ≤ linkExtra lk := by
  have := encOptDir_len_le hlk.2.1 0x0a#8; have := encOptDir_len_le hlk.2.2 0x12#8
  have := encSubMsg_len_le 0x1a#8 (encLinkRaw lk)
  simp only [encLinkRaw, List.length_append, linkExtra] at *; pm_omega
private theorem encLinks_len_le {w hb0 hp : Nat} {m0 : Nat → Nat} {pLks : Nat} {lks : List LinkData}
    (hlks : ListAt (LinkAt w hb0 hp m0) w hp m0 pLks lks) :
    9 * (encLinks lks).length ≤ (lks.map linkExtra).sum := by
  have hall : ∀ k (hk : k < lks.length),
      9 * (encSubMsg 0x1a#8 (encLinkRaw lks[k])).length ≤ linkExtra lks[k] :=
    fun k hk => (encLinkRaw_len_le (hlks.2.2.2 k hk).2).1
  clear hlks; induction lks with
  | nil => simp [encLinks]
  | cons _ _ ih =>
    have h0 := hall 0 (by simp); simp only [List.getElem_cons_zero] at h0
    have := ih fun k hk => hall (k + 1) (by simp; pm_omega)
    simp only [encLinks, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons] at *; pm_omega

theorem encJoinRaw_len_bound {w fp hp hb0 dst : Nat} {m0 : Nat → Nat} {parts : PartsData}
    (L : PartsAt w fp hp hb0 dst m0 parts) :
    9 * (encJoinRaw parts).length + 100 ≤ spqrJoinExtra parts := by
  obtain ⟨_, _, p0, p1, _, _, _, _, hV1, hVn, hCh⟩ := L
  have hv1 : 9 * (encOptV1 parts.1).length ≤ v1Extra parts.1 := by
    cases h : parts.1 with
    | none => simp [encOptV1, v1Extra]
    | some bs => have := encBytesUncond_len_le 0x1a#8 bs; simp only [encOptV1, v1Extra]; pm_omega
  have hvn : 9 * (encOptVn parts.2.1).length ≤ vnExtra parts.2.1 := by
    cases h : parts.2.1 with
    | none => simp [encOptVn, vnExtra]
    | some vn =>
      rw [h] at hVn; obtain ⟨_, _, _, _, _, _, _, _, _, _, hu1, hu2, hcp⟩ := hVn
      have := encSubMsg_len_le 0x0a#8 (encVnRaw vn); have := encBytesField_len_le 0x0a#8 vn.1
      have := encI32Field_len_le 0x10#8 hu1.2.1; have := encI32Field_len_le 0x18#8 hu2.2.1
      have := encOptParams_len_le 0x22#8 vn.2.2.2 fun p hp' => by
        rw [hp'] at hcp; exact ⟨hcp.2.2.2.1.2.1, hcp.2.2.2.2.2.1⟩
      simp only [encOptVn, encVnRaw, List.length_append, vnExtra] at *; pm_omega
  have hch : 9 * (encOptChain parts.2.2).length ≤ chExtra parts.2.2 := by
    cases h : parts.2.2 with
    | none => simp [encOptChain, chExtra]
    | some ch =>
      rw [h] at hCh
      obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, -, huDir, huCe, hLks, -, huSe, hcp⟩ := hCh
      have := encSubMsg_len_le 0x12#8 (encChainRaw ch); have := encI32Field_len_le 0x08#8 huDir.2.1
      have := encU64Field_len_le 0x10#8 huCe.2.1; have := encBytesField_len_le 0x22#8 ch.2.2.2.1
      have := encU64Field_len_le 0x28#8 huSe.2.1; have := encLinks_len_le hLks
      have := encOptParams_len_le 0x32#8 ch.2.2.2.2.2 fun p hp' => by
        rw [hp'] at hcp; exact ⟨hcp.2.2.2.1.2.1, hcp.2.2.2.2.2.1⟩
      simp only [encOptChain, encChainRaw, List.length_append, chExtra] at *; pm_omega
  simp only [encJoinRaw, List.length_append, spqrJoinExtra]; pm_omega

/-! ## 3. Finisher code & `@[simp]` instruction lengths -/
@[expose] def slotV1Opt : Fin 12 := ⟨0, by decide⟩
@[expose] def slotVnOpt : Fin 12 := ⟨1, by decide⟩
@[expose] def slotChOpt : Fin 12 := ⟨2, by decide⟩
@[expose] def slotCur : Fin 12 := ⟨3, by decide⟩
@[expose] def slotChAcc : Fin 12 := ⟨4, by decide⟩
@[expose] def slotLinkCell : Fin 12 := ⟨5, by decide⟩
@[expose] def slotLinkRem : Fin 12 := ⟨6, by decide⟩
@[expose] def slotLinkPtr : Fin 12 := ⟨7, by decide⟩
@[expose] def slotDirPtr : Fin 12 := ⟨8, by decide⟩
@[expose] def slotEntCell : Fin 12 := ⟨9, by decide⟩
@[expose] def slotEntRem : Fin 12 := ⟨10, by decide⟩
@[expose] def slotTmp : Fin 12 := ⟨11, by decide⟩
/-- Read scratch slot `k` (`hp + k`) into `r` (3 instructions). -/
@[expose] def rdScr (k : Fin 12) (r : Fin numRegs) : List (RAMInstr numRegs) :=
  [.const u5 (12 - k.val), .bin .sub u5 regHp u5, .load r u5]
/-- Write register `r` into scratch slot `k` (`hp + k`) (3 instructions). -/
@[expose] def wrScr (k : Fin 12) (r : Fin numRegs) : List (RAMInstr numRegs) :=
  [.const u5 (12 - k.val), .bin .sub u5 regHp u5, .store u5 r]
/-- Unpack `(v1?, (vn?, ch?))` into scratch slots `0..2` and advance `regHp += 12` (18 instrs). -/
@[expose] def initScr (dst : Nat) : List (RAMInstr numRegs) :=
  ldArg dst ++
  [.load u2 u1, .store regHp u2] ++
  step1 ++
  [.load u2 u1, .const u5 1, .bin .add u3 regHp u5, .store u3 u2,
   .bin .add u1 u1 u5, .load u2 u1, .bin .add u3 u3 u5, .store u3 u2,
   .const u5 12, .bin .add regHp regHp u5]
/-- Open `JoinSt` stream at `hp + 12` (32 instructions). -/
@[expose] def openJoin (w dst : Nat) : List (RAMInstr numRegs) :=
  initScr dst ++ openOut w
/-- Run `body` when `regs r ≠ regs z`, skip when equal (`body.length + 2` instructions). -/
@[expose] def whenNeZero (r z : Fin numRegs) (body : List (RAMInstr numRegs)) (o : Nat) :
    List (RAMInstr numRegs) :=
  iteCode (.eq r z) body [] o
/-- Mask `xA := xA % 2 ^ 64` (7 instructions, constants `≤ 32`). -/
@[expose] def m64Code : List (RAMInstr numRegs) :=
  [.const u5 1, .const u3 32, .bin .shiftLeft u3 u5 u3,
   .bin .sub u4 u3 u5, .bin .add u3 u3 u5, .bin .mul u3 u4 u3,
   .bin .and xA xA u3]
/-- Load low 64 bits of scalar blob `u1` into `xA` (10 instructions). -/
@[expose] def loadU64 : List (RAMInstr numRegs) :=
  [.const u5 1, .bin .add u1 u1 u5, .load xA u1] ++ m64Code
/-- Sign-extend `xA < 2 ^ 32` to 64 bits `sext32 xA` (10 instructions). -/
@[expose] def sext32Code : List (RAMInstr numRegs) :=
  [.const u5 31, .bin .shiftRight u4 xA u5,
   .const u5 1, .const u3 32, .bin .shiftLeft u3 u5 u3, .bin .sub u5 u3 u5,
   .bin .mul u4 u4 u5, .const u3 32, .bin .shiftLeft u4 u4 u3, .bin .add xA xA u4]
/-- Loop body adding `(leb xA).length` to `xF` (5 instructions). -/
@[expose] def varLenBody : List (RAMInstr numRegs) :=
  [.const u5 1, .bin .add xF xF u5, .const u5 7, .bin .shiftRight xA xA u5, .copy xS xA]
/-- Loop of `varLenCode` (7 instructions). -/
@[expose] def varLenLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xS xE) (oL + 5 + 2) :: (varLenBody ++ [.jump oL])
/-- Add `(leb xA).length` to `xF` (9 instructions). -/
@[expose] def varLenCode (oV : Nat) : List (RAMInstr numRegs) :=
  [.const xS 1, .const xE 0] ++ varLenLoop (oV + 2)
@[expose] def addU32Len (o : Nat) : List (RAMInstr numRegs) :=
  maskLoad32 ++ [.const xE 0] ++
    whenNeZero xA xE ([.const u5 1, .bin .add xF xF u5] ++ varLenCode (o + 11)) (o + 8)
@[expose] def addI32Len (o : Nat) : List (RAMInstr numRegs) :=
  maskLoad32 ++ [.const xE 0] ++
    whenNeZero xA xE (sext32Code ++ [.const u5 1, .bin .add xF xF u5] ++ varLenCode (o + 21))
      (o + 8)
@[expose] def addU64Len (o : Nat) : List (RAMInstr numRegs) :=
  loadU64 ++ [.const xE 0] ++
    whenNeZero xA xE ([.const u5 1, .bin .add xF xF u5] ++ varLenCode (o + 14)) (o + 11)
@[expose] def addBytesLen (o : Nat) : List (RAMInstr numRegs) :=
  lenBlob ++ [.const xE 0] ++
    whenNeZero xA xE
      ([.const u5 1, .bin .add xF xF u5, .bin .add xF xF xA] ++ m64Code ++ varLenCode (o + 17))
      (o + 6)
/-- Given `u1 = pD2` (`[pEntries, pTail]`), set `xA := 36 * |entries| + min 35 |tail|` (16 instrs). -/
@[expose] def calcPrevLen : List (RAMInstr numRegs) :=
  [.load u2 u1, .load u2 u2, .const u5 36, .bin .mul u3 u2 u5] ++
  step1 ++ lenBlob ++
  [.const u4 35, .bin .sub u5 u4 xA, .bin .sub u4 u4 u5, .bin .add xA u3 u4]
@[expose] def addPrevLen (o : Nat) : List (RAMInstr numRegs) :=
  calcPrevLen ++ [.const xE 0] ++
    whenNeZero xA xE
      ([.const u5 1, .bin .add xF xF u5, .bin .add xF xF xA] ++ m64Code ++ varLenCode (o + 28))
      (o + 17)
@[expose] def paramsRawLen (o : Nat) : List (RAMInstr numRegs) :=
  wrScr slotTmp u1 ++ [.const xF 0] ++ step0 ++ addU32Len (o + 5) ++
    rdScr slotTmp u1 ++ step1 ++ addU32Len (o + 32)
@[expose] def addOptParamsLen (o : Nat) : List (RAMInstr numRegs) :=
  [.const u4 0] ++
    whenNeZero u1 u4
      (wrScr slotDirPtr xF ++ step0 ++ paramsRawLen (o + 6) ++ rdScr slotDirPtr u3 ++
        [.const u5 2, .bin .add xF xF u5, .bin .add xF xF u3])
      (o + 1)
@[expose] def dirRawLen (o : Nat) : List (RAMInstr numRegs) :=
  wrScr slotDirPtr u1 ++ [.const xF 0] ++
    step0 ++ addU32Len (o + 5) ++
    rdScr slotDirPtr u1 ++ step1 ++ step0 ++ addBytesLen (o + 33) ++
    rdScr slotDirPtr u1 ++ step1 ++ step1 ++ addPrevLen (o + 69)
@[expose] def addOptDirLen (o : Nat) : List (RAMInstr numRegs) :=
  [.const u4 0] ++
    whenNeZero u1 u4
      (wrScr slotTmp xF ++ step0 ++ dirRawLen (o + 6) ++ rdScr slotTmp u3 ++
        [.copy xA xF, .const u5 1, .bin .add xF xF u5, .bin .add xF xF u3] ++
        m64Code ++ varLenCode (o + 127))
      (o + 1)
@[expose] def linkRawLen (o : Nat) : List (RAMInstr numRegs) :=
  wrScr slotLinkPtr u1 ++ [.const xF 0] ++
    step0 ++ addOptDirLen (o + 5) ++
    rdScr slotLinkPtr u1 ++ step1 ++ addOptDirLen (o + 148)
@[expose] def linksLenInit : List (RAMInstr numRegs) :=
  wrScr slotChAcc xF ++ [.load xS u1] ++ wrScr slotLinkRem xS ++
    step1 ++ wrScr slotLinkCell u1 ++ [.const xE 0]
@[expose] def linksLenStepPre : List (RAMInstr numRegs) :=
  rdScr slotLinkCell u1 ++ [.load u2 u1] ++ step1 ++ wrScr slotLinkCell u1 ++
    rdScr slotLinkRem u3 ++ [.const u5 1, .bin .sub u3 u3 u5] ++ wrScr slotLinkRem u3 ++
    [.copy u1 u2]
@[expose] def linksLenStepPost (oP : Nat) : List (RAMInstr numRegs) :=
  rdScr slotChAcc u3 ++ [.copy xA xF, .const u5 1, .bin .add xF xF u5, .bin .add xF xF u3] ++
    m64Code ++ varLenCode (oP + 14) ++
    wrScr slotChAcc xF ++ rdScr slotLinkRem xS ++ [.const xE 0]
@[expose] def linksLenBody (oB : Nat) : List (RAMInstr numRegs) :=
  linksLenStepPre ++ linkRawLen (oB + 19) ++ linksLenStepPost (oB + 304)
@[expose] def linksLenWhile (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xS xE) (oL + 334 + 2) :: (linksLenBody (oL + 1) ++ [.jump oL])
@[expose] def linksLenLoop (o : Nat) : List (RAMInstr numRegs) :=
  linksLenInit ++ linksLenWhile (o + 14) ++ rdScr slotChAcc xF
@[expose] def vnRawLen (o : Nat) : List (RAMInstr numRegs) :=
  wrScr slotCur u1 ++ [.const xF 0] ++
    step0 ++ addBytesLen (o + 5) ++
    rdScr slotCur u1 ++ step1 ++ step0 ++ addI32Len (o + 39) ++
    rdScr slotCur u1 ++ step1 ++ step1 ++ step0 ++ addI32Len (o + 80) ++
    rdScr slotCur u1 ++ step1 ++ step1 ++ step1 ++ addOptParamsLen (o + 123)
@[expose] def chRawLen (o : Nat) : List (RAMInstr numRegs) :=
  wrScr slotCur u1 ++ [.const xF 0] ++
    step0 ++ addI32Len (o + 5) ++
    rdScr slotCur u1 ++ step1 ++ step0 ++ addU64Len (o + 43) ++
    rdScr slotCur u1 ++ step1 ++ step1 ++ step0 ++ linksLenLoop (o + 77) ++
    rdScr slotCur u1 ++ step1 ++ step1 ++ step1 ++ step0 ++ addBytesLen (o + 443) ++
    rdScr slotCur u1 ++ step1 ++ step1 ++ step1 ++ step1 ++ step0 ++ addU64Len (o + 486) ++
    rdScr slotCur u1 ++ step1 ++ step1 ++ step1 ++ step1 ++ step1 ++ addOptParamsLen (o + 528)
/-- Emit `[tag] ++ leb (xF % 2 ^ 64)` (64 instructions). -/
@[expose] def emitSubHdr (tag : BitVec 8) (o : Nat) : List (RAMInstr numRegs) :=
  [.copy xA xF] ++ m64Code ++ emit1 tag ++ emitVar (o + 32)
@[expose] def emitU32Field (tag : BitVec 8) (o : Nat) : List (RAMInstr numRegs) :=
  maskLoad32 ++ [.const xE 0] ++
    whenNeZero xA xE (emit1 tag ++ emitVar (o + 33)) (o + 8)
@[expose] def emitI32Field (tag : BitVec 8) (o : Nat) : List (RAMInstr numRegs) :=
  maskLoad32 ++ [.const xE 0] ++
    whenNeZero xA xE (sext32Code ++ emit1 tag ++ emitVar (o + 43)) (o + 8)
@[expose] def emitU64Field (tag : BitVec 8) (o : Nat) : List (RAMInstr numRegs) :=
  loadU64 ++ [.const xE 0] ++
    whenNeZero xA xE (emit1 tag ++ emitVar (o + 36)) (o + 11)
@[expose] def emitBytesUncond (tag : BitVec 8) (o : Nat) : List (RAMInstr numRegs) :=
  wrScr slotTmp u1 ++ lenBlob ++ m64Code ++ emit1 tag ++ emitVar (o + 39) ++
    rdScr slotTmp u1 ++ copyAll (o + 74)
@[expose] def emitBytesField (tag : BitVec 8) (o : Nat) : List (RAMInstr numRegs) :=
  wrScr slotTmp u1 ++ lenBlob ++ [.const xE 0] ++
    whenNeZero xA xE
      (m64Code ++ emit1 tag ++ emitVar (o + 41) ++ rdScr slotTmp u1 ++ copyAll (o + 76))
      (o + 9)
@[expose] def emitOptParams (tag : BitVec 8) (o : Nat) : List (RAMInstr numRegs) :=
  [.const u4 0] ++
    whenNeZero u1 u4
      (step0 ++ wrScr slotDirPtr u1 ++ paramsRawLen (o + 6) ++ emitSubHdr tag (o + 59) ++
        rdScr slotDirPtr u1 ++ step0 ++ emitU32Field 0x08#8 (o + 127) ++
        rdScr slotDirPtr u1 ++ step1 ++ emitU32Field 0x10#8 (o + 199))
      (o + 1)
@[expose] def emitBeByte (sh : Nat) : List (RAMInstr numRegs) :=
  [.const u4 sh, .bin .shiftRight u3 xA u4] ++ fixCode ++
    (wrCode ++ [.const u5 9, .bin .add xP xP u5])
@[expose] def emitBe4 : List (RAMInstr numRegs) :=
  emitBeByte 24 ++ emitBeByte 16 ++ emitBeByte 8 ++ emitBeByte 0
@[expose] def emitKey32Prep : List (RAMInstr numRegs) :=
  [.const u5 1, .bin .add xA u1 u5, .const xS 0, .const u4 64, .const u5 4, .bin .mul xE u4 u5]
@[expose] def emitKey32 (o : Nat) : List (RAMInstr numRegs) :=
  emitKey32Prep ++ convLoop (o + 6)
@[expose] def copyTake35 (o : Nat) : List (RAMInstr numRegs) :=
  prepClamp 35 1 ++ copyLoop (o + 14)
@[expose] def entInit : List (RAMInstr numRegs) :=
  [.load xS u1] ++ wrScr slotEntRem xS ++ step1 ++ wrScr slotEntCell u1 ++ [.const xE 0]
@[expose] def entStepPre : List (RAMInstr numRegs) :=
  rdScr slotEntCell u1 ++ [.load u2 u1] ++ step1 ++ wrScr slotEntCell u1 ++
    rdScr slotEntRem u3 ++ [.const u5 1, .bin .sub u3 u3 u5] ++ wrScr slotEntRem u3 ++
    wrScr slotTmp u2 ++ [.copy u1 u2] ++ step0 ++ maskLoad32
@[expose] def entBody (oB : Nat) : List (RAMInstr numRegs) :=
  entStepPre ++ emitBe4 ++ rdScr slotTmp u1 ++ step1 ++ emitKey32 (oB + 128) ++
    rdScr slotEntRem xS ++ [.const xE 0]
@[expose] def entWhile (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xS xE) (oL + 182 + 2) :: (entBody (oL + 1) ++ [.jump oL])
@[expose] def emitPrevEntries (o : Nat) : List (RAMInstr numRegs) :=
  entInit ++ entWhile (o + 11)
@[expose] def emitPrevBody (o : Nat) : List (RAMInstr numRegs) :=
  [.copy xF xA] ++ emitSubHdr 0x1a#8 (o + 19) ++
    rdScr slotDirPtr u1 ++ step1 ++ step1 ++ step0 ++ emitPrevEntries (o + 93) ++
    rdScr slotDirPtr u1 ++ step1 ++ step1 ++ step1 ++ copyTake35 (o + 300)
@[expose] def emitPrevField (o : Nat) : List (RAMInstr numRegs) :=
  calcPrevLen ++ ([.const xE 0] ++ whenNeZero xA xE (emitPrevBody o) (o + 17))
@[expose] def emitOptDir (tag : BitVec 8) (o : Nat) : List (RAMInstr numRegs) :=
  [.const u4 0] ++
    whenNeZero u1 u4
      (step0 ++ wrScr slotDirPtr u1 ++ dirRawLen (o + 6) ++ emitSubHdr tag (o + 113) ++
        rdScr slotDirPtr u1 ++ step0 ++ emitU32Field 0x08#8 (o + 181) ++
        rdScr slotDirPtr u1 ++ step1 ++ step0 ++ emitBytesField 0x12#8 (o + 254) ++
        rdScr slotDirPtr u1 ++ step1 ++ step1 ++ emitPrevField (o + 384))
      (o + 1)
@[expose] def emitLinksInit : List (RAMInstr numRegs) :=
  [.load xS u1] ++ wrScr slotLinkRem xS ++ step1 ++ wrScr slotLinkCell u1 ++ [.const xE 0]
@[expose] def emitLinksBody (oB : Nat) : List (RAMInstr numRegs) :=
  linksLenStepPre ++ linkRawLen (oB + 19) ++ emitSubHdr 0x1a#8 (oB + 304) ++
    rdScr slotLinkPtr u1 ++ step0 ++ emitOptDir 0x0a#8 (oB + 372) ++
    rdScr slotLinkPtr u1 ++ step1 ++ emitOptDir 0x12#8 (oB + 1116) ++
    rdScr slotLinkRem xS ++ [.const xE 0]
@[expose] def emitLinksWhile (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xS xE) (oL + 1858 + 2) :: (emitLinksBody (oL + 1) ++ [.jump oL])
@[expose] def emitLinksLoop (o : Nat) : List (RAMInstr numRegs) :=
  emitLinksInit ++ emitLinksWhile (o + 11)
@[expose] def segVn (o : Nat) : List (RAMInstr numRegs) :=
  rdScr slotVnOpt u1 ++ [.const u4 0] ++
    whenNeZero u1 u4
      (step0 ++ vnRawLen (o + 6) ++ emitSubHdr 0x0a#8 (o + 195) ++
        rdScr slotCur u1 ++ step0 ++ emitBytesField 0x0a#8 (o + 263) ++
        rdScr slotCur u1 ++ step1 ++ step0 ++ emitI32Field 0x10#8 (o + 391) ++
        rdScr slotCur u1 ++ step1 ++ step1 ++ step0 ++ emitI32Field 0x18#8 (o + 477) ++
        rdScr slotCur u1 ++ step1 ++ step1 ++ step1 ++ emitOptParams 0x22#8 (o + 565))
      (o + 4)
@[expose] def segCh (o : Nat) : List (RAMInstr numRegs) :=
  rdScr slotChOpt u1 ++ [.const u4 0] ++
    whenNeZero u1 u4
      (step0 ++ chRawLen (o + 6) ++ emitSubHdr 0x12#8 (o + 600) ++
        rdScr slotCur u1 ++ step0 ++ emitI32Field 0x08#8 (o + 668) ++
        rdScr slotCur u1 ++ step1 ++ step0 ++ emitU64Field 0x10#8 (o + 751) ++
        rdScr slotCur u1 ++ step1 ++ step1 ++ step0 ++ emitLinksLoop (o + 830) ++
        rdScr slotCur u1 ++ step1 ++ step1 ++ step1 ++ step0 ++ emitBytesField 0x22#8 (o + 2714) ++
        rdScr slotCur u1 ++ step1 ++ step1 ++ step1 ++ step1 ++ step0 ++
          emitU64Field 0x28#8 (o + 2851) ++
        rdScr slotCur u1 ++ step1 ++ step1 ++ step1 ++ step1 ++ step1 ++
          emitOptParams 0x32#8 (o + 2938))
      (o + 4)
@[expose] def segV1 (o : Nat) : List (RAMInstr numRegs) :=
  rdScr slotV1Opt u1 ++ [.const u4 0] ++
    whenNeZero u1 u4 (step0 ++ emitBytesUncond 0x1a#8 (o + 6)) (o + 4)
/-- Complete `spqrStateJoin` finisher (4221 instructions). -/
@[expose] def spqrJoinFin (w dst o : Nat) : List (RAMInstr numRegs) :=
  openJoin w dst ++ segVn (o + 32) ++ segCh (o + 864) ++ segV1 (o + 4069) ++
    closeClamp spqrJoinCap dst

end

local notation "RIs" => List (RAMInstr numRegs)

local macro "lth" n:ident args:bracketedBinder* ":" rhs:term ":=" prf:term : command =>
  `(@[simp] private theorem $n $args* : $rhs := $prf)

lth rdScr_length (k : Fin 12) (r : Fin numRegs) : (rdScr k r).length = 3 := rfl
lth wrScr_length (k : Fin 12) (r : Fin numRegs) : (wrScr k r).length = 3 := rfl
lth initScr_length (dst : Nat) : (initScr dst).length = 18 := rfl
lth openJoin_length (w dst : Nat) : (openJoin w dst).length = 32 := by simp [openJoin]
lth whenNeZero_length (r z : Fin numRegs) (b : RIs) (o : Nat) :
    (whenNeZero r z b o).length = b.length + 2 := by simp [whenNeZero]
lth m64Code_length : m64Code.length = 7 := rfl
lth loadU64_length : loadU64.length = 10 := rfl
lth sext32Code_length : sext32Code.length = 10 := rfl
lth varLenBody_length : varLenBody.length = 5 := rfl
lth varLenLoop_length (oL : Nat) : (varLenLoop oL).length = 7 := rfl
lth varLenCode_length (oV : Nat) : (varLenCode oV).length = 9 := rfl
lth addU32Len_length (o : Nat) : (addU32Len o).length = 21 := by simp [addU32Len]
lth addI32Len_length (o : Nat) : (addI32Len o).length = 31 := by simp [addI32Len]
lth addU64Len_length (o : Nat) : (addU64Len o).length = 24 := by simp [addU64Len]
lth addBytesLen_length (o : Nat) : (addBytesLen o).length = 27 := by simp [addBytesLen]
lth calcPrevLen_length : calcPrevLen.length = 16 := rfl
lth addPrevLen_length (o : Nat) : (addPrevLen o).length = 38 := by simp [addPrevLen]
lth paramsRawLen_length (o : Nat) : (paramsRawLen o).length = 53 := by simp [paramsRawLen]
lth addOptParamsLen_length (o : Nat) : (addOptParamsLen o).length = 66 := by simp [addOptParamsLen]
lth dirRawLen_length (o : Nat) : (dirRawLen o).length = 107 := by simp [dirRawLen]
lth addOptDirLen_length (o : Nat) : (addOptDirLen o).length = 137 := by simp [addOptDirLen]
lth linkRawLen_length (o : Nat) : (linkRawLen o).length = 285 := by simp [linkRawLen]
lth linksLenInit_length : linksLenInit.length = 14 := rfl
lth linksLenStepPre_length : linksLenStepPre.length = 19 := rfl
lth linksLenStepPost_length (oP : Nat) : (linksLenStepPost oP).length = 30 := by simp [linksLenStepPost]
lth linksLenBody_length (oB : Nat) : (linksLenBody oB).length = 334 := by simp [linksLenBody]
lth linksLenWhile_length (oL : Nat) : (linksLenWhile oL).length = 336 := by simp [linksLenWhile]
lth linksLenLoop_length (o : Nat) : (linksLenLoop o).length = 353 := by simp [linksLenLoop]
lth vnRawLen_length (o : Nat) : (vnRawLen o).length = 189 := by
  unfold vnRawLen
  simp only [List.length_append, List.length_cons, List.length_nil, wrScr_length, rdScr_length,
    step0_length, step1_length, addBytesLen_length, addI32Len_length, addOptParamsLen_length]
lth chRawLen_length (o : Nat) : (chRawLen o).length = 594 := by
  unfold chRawLen
  simp only [List.length_append, List.length_cons, List.length_nil, wrScr_length, rdScr_length,
    step0_length, step1_length, addI32Len_length, addU64Len_length, linksLenLoop_length,
    addBytesLen_length, addOptParamsLen_length]
lth emitSubHdr_length (t : BitVec 8) (o : Nat) : (emitSubHdr t o).length = 64 := by simp [emitSubHdr]
lth emitU32Field_length (t : BitVec 8) (o : Nat) : (emitU32Field t o).length = 66 := by simp [emitU32Field]
lth emitI32Field_length (t : BitVec 8) (o : Nat) : (emitI32Field t o).length = 76 := by simp [emitI32Field]
lth emitU64Field_length (t : BitVec 8) (o : Nat) : (emitU64Field t o).length = 69 := by simp [emitU64Field]
lth emitBytesUncond_length (t : BitVec 8) (o : Nat) : (emitBytesUncond t o).length = 118 := by simp [emitBytesUncond]
lth emitBytesField_length (t : BitVec 8) (o : Nat) : (emitBytesField t o).length = 121 := by simp [emitBytesField]
lth emitOptParams_length (t : BitVec 8) (o : Nat) : (emitOptParams t o).length = 266 := by simp [emitOptParams]
lth emitBeByte_length (sh : Nat) : (emitBeByte sh).length = 23 := by simp [emitBeByte]
lth emitBe4_length : emitBe4.length = 92 := by simp [emitBe4]
lth emitKey32Prep_length : emitKey32Prep.length = 6 := rfl
lth emitKey32_length (o : Nat) : (emitKey32 o).length = 50 := by simp [emitKey32, convLoop_length]
lth copyTake35_length (o : Nat) : (copyTake35 o).length = 52 := by simp [copyTake35, copyLoop_length]
lth entInit_length : entInit.length = 11 := rfl
lth entStepPre_length : entStepPre.length = 30 := rfl
lth entBody_length (oB : Nat) : (entBody oB).length = 182 := by simp [entBody]
lth entWhile_length (oL : Nat) : (entWhile oL).length = 184 := by simp [entWhile]
lth emitPrevEntries_length (o : Nat) : (emitPrevEntries o).length = 195 := by simp [emitPrevEntries]
lth emitPrevBody_length (o : Nat) : (emitPrevBody o).length = 334 := by
  unfold emitPrevBody
  simp only [List.length_append, List.length_cons, List.length_nil, emitSubHdr_length, rdScr_length,
    step0_length, step1_length, emitPrevEntries_length, copyTake35_length]
lth emitPrevField_length (o : Nat) : (emitPrevField o).length = 353 := by
  unfold emitPrevField
  simp only [List.length_append, List.length_cons, List.length_nil, calcPrevLen_length,
    whenNeZero_length, emitPrevBody_length]
lth emitOptDir_length (t : BitVec 8) (o : Nat) : (emitOptDir t o).length = 738 := by
  unfold emitOptDir
  simp only [List.length_append, List.length_cons, List.length_nil, whenNeZero_length,
    step0_length, step1_length, wrScr_length, rdScr_length, dirRawLen_length, emitSubHdr_length,
    emitU32Field_length, emitBytesField_length, emitPrevField_length]
lth emitLinksInit_length : emitLinksInit.length = 11 := rfl
lth emitLinksBody_length (oB : Nat) : (emitLinksBody oB).length = 1858 := by
  unfold emitLinksBody
  simp only [List.length_append, List.length_cons, List.length_nil, linksLenStepPre_length,
    linkRawLen_length, emitSubHdr_length, rdScr_length, step0_length, step1_length, emitOptDir_length]
lth emitLinksWhile_length (oL : Nat) : (emitLinksWhile oL).length = 1860 := by simp [emitLinksWhile]
lth emitLinksLoop_length (o : Nat) : (emitLinksLoop o).length = 1871 := by simp [emitLinksLoop]
lth segVn_length (o : Nat) : (segVn o).length = 832 := by
  unfold segVn
  simp only [List.length_append, List.length_cons, List.length_nil, rdScr_length, whenNeZero_length,
    step0_length, step1_length, vnRawLen_length, emitSubHdr_length, emitBytesField_length,
    emitI32Field_length, emitOptParams_length]
lth segCh_length (o : Nat) : (segCh o).length = 3205 := by
  unfold segCh
  simp only [List.length_append, List.length_cons, List.length_nil, rdScr_length, whenNeZero_length,
    step0_length, step1_length, chRawLen_length, emitSubHdr_length, emitI32Field_length,
    emitU64Field_length, emitLinksLoop_length, emitBytesField_length, emitOptParams_length]
lth segV1_length (o : Nat) : (segV1 o).length = 125 := by
  unfold segV1
  simp only [List.length_append, List.length_cons, List.length_nil, rdScr_length, whenNeZero_length,
    step0_length, emitBytesUncond_length]

@[simp] public theorem spqrJoinFin_length (w dst o : Nat) : (spqrJoinFin w dst o).length = 4221 := by
  unfold spqrJoinFin
  simp only [List.length_append, openJoin_length, segVn_length, segCh_length, segV1_length, closeClamp_length]

/-! ## 4. `JC`, `JSt`, scratch-slot operations, and `DetTAt` combinators -/

section JoinState

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private structure JC (w : Nat) where
  fp : Nat
  hp : Nat
  hb0 : Nat
  q0 : Nat
  B : Nat
  m0 : Nat → Nat
  hw : 64 ≤ w
  hfh : Fits w (hp + 12) ∧ hp + 12 ≤ B

private def mscr (m0 : Nat → Nat) (hp : Nat) (s : Fin 12 → Nat) (a : Nat) : Nat :=
  if a < hp then m0 a else if h : a - hp < 12 then s ⟨a - hp, h⟩ else m0 a

private theorem mscr_lt {m0 : Nat → Nat} {hp a : Nat} {s : Fin 12 → Nat} (ha : a < hp) :
    mscr m0 hp s a = m0 a := by simp only [mscr, ha, ↓reduceIte]

private theorem mscr_slot (m0 : Nat → Nat) (hp : Nat) (s : Fin 12 → Nat) (k : Fin 12) :
    mscr m0 hp s (hp + k.val) = s k := by
  have h1 : ¬ hp + k.val < hp := by pm_omega
  have h2 : hp + k.val - hp < 12 := by pm_omega
  simp only [mscr, h1, ↓reduceIte, h2, ↓reduceDIte]; congr 1; ext; dsimp; pm_omega

private theorem blobAt_mscr {hb0 hp p0 : Nat} {m0 : Nat → Nat} {s : Fin 12 → Nat} {bs : List Bool}
    (hw0 : 0 < w) (hb : BlobAt w m0 hb0 hp p0 bs) : BlobAt w (mscr m0 hp s) hb0 (hp + 12) p0 bs := by
  obtain ⟨hm, hlo, hhi, hunp⟩ := hb
  refine ⟨by rw [mscr_lt (by pm_omega), hm], hlo, by pm_omega, ?_⟩
  rw [unpackWords_eq_iff_sb hw0] at hunp ⊢
  intro i hi; rw [← hunp i hi]; unfold sb
  rw [mscr_lt (by have := div_lt_wordsFor hw0 hi; pm_omega)]

private abbrev JSt (E : JC w) (s : Fin 12 → Nat) (bs : List (BitVec 8)) (c : RAMCfg numRegs) : Prop :=
  OutSt w E.fp (E.hp + 12) (mscr E.m0 E.hp s) E.q0 bs c

private abbrev JRoom (E : JC w) (n : Nat) : Prop :=
  Fits w (E.hp + 9 * n + 20) ∧ E.hp + 9 * n + 20 ≤ E.B

local notation "JDT" E:max o:max L:max c:max Post:max T:max =>
  DetTAt (spec := spec) w M p o L c Post T (JC.B E)

private abbrev JKeep (k : Nat) (s s' : Fin 12 → Nat) : Prop :=
  ∀ i : Fin 12, i.val < k → s' i = s i

private abbrev JRF (E : JC w) (s : Fin 12 → Nat) (bs : List (BitVec 8)) (acc : Nat) :
    RAMCfg numRegs → Prop := fun c' => JSt E s bs c' ∧ c'.data.regs xF = acc

private abbrev JRS (E : JC w) (k : Nat) (s : Fin 12 → Nat) (bs : List (BitVec 8)) (acc : Nat) :
    RAMCfg numRegs → Prop := fun c' => ∃ s', JKeep k s s' ∧ JSt E s' bs c' ∧ c'.data.regs xF = acc

private abbrev JSO (E : JC w) (k : Nat) (s : Fin 12 → Nat) (bs out : List (BitVec 8)) :
    RAMCfg numRegs → Prop := fun c' => ∃ s', JKeep k s s' ∧ JSt E s' (bs ++ out) c'

private theorem jk_step {k1 k2 : Nat} {s1 s2 s3 : Fin 12 → Nat}
    (h1 : JKeep k1 s1 s2) (h2 : JKeep k2 s2 s3) (hle : k1 ≤ k2 := by decide) : JKeep k1 s1 s3 :=
  fun i hi => (h2 i (lt_of_lt_of_le hi hle)).trans (h1 i hi)

private theorem jk_upd {k : Nat} {s1 s2 : Fin 12 → Nat} (h1 : JKeep k s1 s2) (j : Fin 12) (v : Nat)
    (hj : k ≤ j.val := by decide) : JKeep k s1 (Function.update s2 j v) :=
  fun i hi => (Function.update_of_ne (fun h => by have := congrArg Fin.val h; pm_omega) _ _).trans (h1 i hi)

private theorem jk_u {k : Nat} (s : Fin 12 → Nat) (j : Fin 12) (v : Nat)
    (hj : k ≤ j.val := by decide) : JKeep k s (Function.update s j v) :=
  jk_upd (fun _ _ => rfl) j v hj

private def joinCoreRegs : List (Fin numRegs) := [regFp, regHp, xW, xMask, xB, xD, xP]

private theorem joinSt_upd {E : JC w} {s s' : Fin 12 → Nat} {bs : List (BitVec 8)}
    {c c' : RAMCfg numRegs} (hJ : JSt E s bs c) (hq : c'.queries = c.queries)
    (hr : ∀ r ∈ joinCoreRegs, c'.data.regs r = c.data.regs r)
    (hlo : ∀ x, x < E.hp + 12 → c'.data.mem x = mscr E.m0 E.hp s' x)
    (hhi : ∀ x, E.hp + 12 ≤ x → c'.data.mem x = c.data.mem x) : JSt E s' bs c' := by
  obtain ⟨h0, hF, hH, hW, hMk, hB, hD, hP, _, hhd, hbits, hinv⟩ := hJ
  refine ⟨hq.trans h0, (hr regFp (by decide)).trans hF, (hr regHp (by decide)).trans hH,
    (hr xW (by decide)).trans hW, (hr xMask (by decide)).trans hMk, (hr xB (by decide)).trans hB,
    (hr xD (by decide)).trans hD, (hr xP (by decide)).trans hP, hlo,
    by rw [hhi _ le_rfl]; exact hhd,
    fun i hi => by rw [← hbits i hi]; unfold sb; rw [hhi _ (by have := Nat.zero_le (i / w); pm_omega)],
    by rw [hhi _ (by have := Nat.zero_le (9 * bs.length / w); pm_omega)]; exact hinv⟩

private theorem joinSt_of_agree {E : JC w} {s : Fin 12 → Nat} {bs : List (BitVec 8)}
    {c c' : RAMCfg numRegs} (hJ : JSt E s bs c) (hq : c'.queries = c.queries)
    (hm : c'.data.mem = c.data.mem) (hr : ∀ r ∈ joinCoreRegs, c'.data.regs r = c.data.regs r) :
    JSt E s bs c' :=
  joinSt_upd hJ hq hr (fun x hx => by rw [hm]; exact hJ.2.2.2.2.2.2.2.2.1 x hx) (fun _ _ => by rw [hm])

private theorem joinSt_of_csym {E : JC w} {regs : SymRegs numRegs} {s : Fin 12 → Nat}
    {bs : List (BitVec 8)} {c c' : RAMCfg numRegs} (hJ : JSt E s bs c)
    (hq : c'.queries = c.queries) (hr : c'.data.regs = SymRegs.eval regs c.data)
    (hm : c'.data.mem = c.data.mem)
    (hk : joinCoreRegs.all (fun r => !SymRegs.hasReg regs r) = true := by rfl) : JSt E s bs c' :=
  joinSt_of_agree hJ hq hm fun r hmem =>
    csym_reg_keep hr r (by simpa using List.all_eq_true.mp hk r hmem)

private theorem joinSt_of_keep {E : JC w} {s : Fin 12 → Nat} {bs : List (BitVec 8)}
    {c c' : RAMCfg numRegs} (hJ : JSt E s bs c) (hq : c'.queries = c.queries)
    (hm : c'.data.mem = c.data.mem) (hkeep : Keep c c') : JSt E s bs c' :=
  joinSt_of_agree hJ hq hm fun r hr => hkeep r (by
    simp only [joinCoreRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

private theorem joinSt_upd_slot {E : JC w} {s : Fin 12 → Nat} {bs : List (BitVec 8)}
    {c c' : RAMCfg numRegs} {k : Fin 12} {v : Nat} (hJ : JSt E s bs c)
    (hq : c'.queries = c.queries) (hr : ∀ r ∈ joinCoreRegs, c'.data.regs r = c.data.regs r)
    (hm : c'.data.mem = Function.update c.data.mem (E.hp + k.val) v) :
    JSt E (Function.update s k v) bs c' :=
  joinSt_upd hJ hq hr (fun x hx => by
    rw [hm]; by_cases hxk : x = E.hp + k.val
    · subst hxk; rw [Function.update_self, mscr_slot, Function.update_self]
    · rw [Function.update_of_ne hxk, hJ.2.2.2.2.2.2.2.2.1 x hx]; unfold mscr
      split_ifs with h1 h2
      · rfl
      · rw [Function.update_of_ne fun he => hxk (by have := congrArg Fin.val he; dsimp at this; pm_omega)]
      · rfl)
    fun x hx => by rw [hm, Function.update_of_ne (by have := k.isLt; pm_omega)]

private theorem joinSt_upd_csym {E : JC w} {regs : SymRegs numRegs} {s : Fin 12 → Nat}
    {bs : List (BitVec 8)} {c c' : RAMCfg numRegs} {k : Fin 12} {v : Nat} (hJ : JSt E s bs c)
    (hq : c'.queries = c.queries) (hr : c'.data.regs = SymRegs.eval regs c.data)
    (hm : c'.data.mem = Function.update c.data.mem (E.hp + k.val) v)
    (hk : joinCoreRegs.all (fun r => !SymRegs.hasReg regs r) = true := by rfl) :
    JSt E (Function.update s k v) bs c' :=
  joinSt_upd_slot hJ hq (fun r hmem => csym_reg_keep hr r (by simpa using List.all_eq_true.mp hk r hmem)) hm

private theorem joinSt_mem_lt {E : JC w} {s : Fin 12 → Nat} {bs : List (BitVec 8)}
    {c : RAMCfg numRegs} {a : Nat} (hJ : JSt E s bs c) (ha : a < E.hp) :
    c.data.mem a = E.m0 a := by rw [hJ.2.2.2.2.2.2.2.2.1 a (by pm_omega), mscr_lt ha]

private theorem joinSt_mem_slot {E : JC w} {s : Fin 12 → Nat} {bs : List (BitVec 8)}
    {c : RAMCfg numRegs} (hJ : JSt E s bs c) (k : Fin 12) :
    c.data.mem (E.hp + k.val) = s k := by rw [hJ.2.2.2.2.2.2.2.2.1 (E.hp + k.val) (by pm_omega), mscr_slot]

private theorem jRoom_mono {E : JC w} {a b : Nat} (h : JRoom E b) (hab : a ≤ b) : JRoom E a :=
  ⟨fits_mono h.1 (by pm_omega), by pm_omega⟩

private theorem jRoom_out {E : JC w} {n : Nat} (h : JRoom E n) :
    Fits w (9 * n) ∧ Fits w ((E.hp + 12) + 1 + 9 * n / w + 1) ∧
      (E.hp + 12) + 1 + 9 * n / w + 1 < E.B :=
  ⟨fits_mono h.1 (by pm_omega),
   fits_mono h.1 (by have := Nat.div_le_self (9 * n) w; pm_omega),
   by have := Nat.div_le_self (9 * n) w; pm_omega⟩

private theorem jRoom_wr {E : JC w} {n : Nat} (h : JRoom E (n + 1)) :
    Fits w (9 * (n + 1)) ∧ Fits w ((E.hp + 12) + 1 + 9 * n / w + 1) ∧
      (E.hp + 12) + 1 + 9 * n / w + 1 < E.B :=
  ⟨fits_mono h.1 (by pm_omega),
   fits_mono h.1 (by have := Nat.div_le_self (9 * n) w; pm_omega),
   by have := Nat.div_le_self (9 * n) w; pm_omega⟩

local macro "jfits" : tactic =>
  `(tactic| (
    have _jhw := (by assumption : JC _).hw
    have _jfh := (by assumption : JC _).hfh.1
    try (repeat' with_reducible refine And.intro ?_ ?_)
    all_goals try pm_csym_fits))

local macro "jtch" : tactic =>
  `(tactic| (
    have _jB := (by assumption : JC _).hfh.2
    try (repeat' with_reducible refine And.intro ?_ ?_)
    all_goals try (first | exact True.intro | assumption | pm_omega)))

local macro "jr" : tactic =>
  `(tactic| (
    apply jRoom_mono (by assumption)
    (try simp only [List.length_append] at *)
    (try simp only [List.length_singleton] at *)
    pm_omega))

private theorem cellPtr_succ_right (mem : Nat → Nat) :
    ∀ (ptr d : Nat), cellPtr mem ptr (d + 1) = mem (cellPtr mem ptr d + 1)
  | _, 0 => rfl
  | ptr, d + 1 => cellPtr_succ_right mem (mem (ptr + 1)) d

private theorem take_succ_flatMap {α β : Type} (f : α → List β) (xs : List α) {d : Nat} (hd : d < xs.length) :
    (xs.take (d + 1)).flatMap f = (xs.take d).flatMap f ++ f xs[d] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hd, Option.toList_some, List.flatMap_append, List.flatMap_singleton]

private theorem take_flatMap_len_le {α β : Type} (f : α → List β) (xs : List α) (n : Nat) :
    ((xs.take n).flatMap f).length ≤ (xs.flatMap f).length := by
  conv_rhs => rw [← List.take_append_drop n xs]
  simp only [List.flatMap_append, List.length_append]; exact Nat.le_add_right _ _

private theorem prevEntries_flat_len (es : List PrevEntry) :
    (es.flatMap fun e => be4 e.1 ++ le32 e.2).length = 36 * es.length := by
  simpa [encPrev] using encPrev_length es []

private theorem frameV_eq (g : Nat) : frameV g = 1 + 2 * (g % 256) := by
  have h0 : ∀ x : Nat, ((x <<< 1) ||| 1) = 1 + 2 * x := fun x => Nat.eq_of_testBit_eq fun i => by
    rcases i with _ | i
    · simp [Nat.testBit, Nat.shiftLeft_eq]
    · rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      simp only [show i + 1 ≥ 1 by pm_omega, decide_true, Bool.true_and, Nat.add_sub_cancel,
        Nat.testBit_lt_two_pow (x := 1) (i := i + 1) (by have := Nat.one_lt_two_pow (n := i + 1) (by pm_omega); pm_omega),
        Bool.or_false, Nat.testBit_succ, show (1 + 2 * x) / 2 = x by pm_omega]
  unfold frameV; rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, and_two_pow_sub_one]; exact h0 (g % 256)

section Primitives

variable {E : JC w} {s : Fin 12 → Nat} {bs : List (BitVec 8)} {c : RAMCfg numRegs}

private theorem jBind {o la L tA T : Nat} {Mid Post : RAMCfg numRegs → Prop}
    (hA : JDT E o la c Mid tA) (hB : ∀ c1, Mid c1 → JDT E (o + la) (L - la) c1 Post (T - tA))
    (hla : la ≤ L := by pm_omega) (htA : tA ≤ T := by pm_omega) : JDT E o L c Post T :=
  detTAt_seq (detTAt_mono hA hB rfl le_rfl le_rfl) hla htA

private theorem jSB {o la L tA T : Nat} {sub rest : RIs} {Mid Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (sub ++ rest)) (hA : BlockAt p o sub → JDT E o la c Mid tA)
    (hB : BlockAt p (o + la) rest → ∀ c1, Mid c1 → JDT E (o + la) (L - la) c1 Post (T - tA))
    (hla : sub.length = la := by simp) (hL : la ≤ L := by pm_omega) (hT : tA ≤ T := by pm_omega) :
    JDT E o L c Post T :=
  let ⟨hb1, hb2⟩ := blkSplit (oB := o + la) hb (by pm_omega)
  jBind (hA hb1) (hB hb2) hL hT

private theorem jMono {o L L' T T' : Nat} {Post Post' : RAMCfg numRegs → Prop}
    (h : JDT E o L c Post T) (hPost : ∀ c', Post c' → Post' c')
    (hL : L = L' := by pm_omega) (hT : T ≤ T' := by pm_omega) : JDT E o L' c Post' T' :=
  detTAt_mono h hPost hL hT le_rfl

private theorem jStepNoMem {o o1 la L tA T : Nat} {code : RIs} {Pre : RAMCfg numRegs → Prop}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {Post : RAMCfg numRegs → Prop}
    (hA : DetB (spec := spec) w M p o1 la Pre (execs code) Q tA) (hc : Pre c)
    (hCont : ∀ c1, Q c c1 → JDT E (o1 + la) (L - la) c1 Post (T - tA))
    (hnm : isNoMemAll code = true := by decide)
    (ho : o1 = o := by pm_omega) (hL : la ≤ L := by pm_omega) (hT : tA ≤ T := by pm_omega) : JDT E o L c Post T := by
  subst ho
  have h1 : JDT E o1 la c (Q c) tA :=
    ⟨execs code, hA.mono' (fun _ hsc => hsc ▸ hc)
      (fun c _ hsc hq => by subst hsc; exact ⟨hq, execs_touchedBelow (noMemAll_touchedBelow E.B hnm c)⟩) le_rfl⟩
  exact detTAt_seq (detTAt_mono h1 hCont rfl le_rfl le_rfl) hL hT

private theorem jAt_sym (la : Nat) {o o1 L T : Nat} {code : RIs} {regs : SymRegs numRegs}
    {sObl tObl : List (SymExpr numRegs)} {steps : Nat} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o1 code) (hJ : JSt E s bs c)
    (hrun : symExecC code (SymState.init numRegs) = some ⟨regs, .init, sObl, tObl, steps⟩)
    (hsafe : SafeAllObls w c.data sObl) (htch : TouchAllObls E.B c.data tObl)
    (hCont : ∀ c1, JSt E s bs c1 → c1.data.regs = SymRegs.eval regs c.data →
      JDT E (o1 + la) (L - la) c1 Post (T - la))
    (hk : joinCoreRegs.all (fun r => !SymRegs.hasReg regs r) = true := by rfl)
    (hla : steps = la := by rfl) (ho : o1 = o := by pm_omega)
    (hL : la ≤ L := by pm_omega) (hT : la ≤ T := by pm_omega) : JDT E o L c Post T :=
  detTAt_csym_ns la hb hrun hsafe htch (fun c1 hq hr hm => hCont c1 (joinSt_of_csym hJ hq hr hm hk) hr)
    hla ho hL hT

private theorem jAt_sym_end {o o1 L T : Nat} {code : RIs} {regs : SymRegs numRegs}
    {sObl tObl : List (SymExpr numRegs)} {steps : Nat} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o1 code) (hJ : JSt E s bs c)
    (hrun : symExecC code (SymState.init numRegs) = some ⟨regs, .init, sObl, tObl, steps⟩)
    (hsafe : SafeAllObls w c.data sObl) (htch : TouchAllObls E.B c.data tObl)
    (hPost : ∀ c1, JSt E s bs c1 → c1.data.regs = SymRegs.eval regs c.data → Post c1)
    (hk : joinCoreRegs.all (fun r => !SymRegs.hasReg regs r) = true := by rfl)
    (hL : steps = L := by rfl) (ho : o1 = o := by pm_omega) (hT : L ≤ T := by pm_omega) : JDT E o L c Post T :=
  detTAt_csym_ns_end hb hrun hsafe htch (fun c1 hq hr hm => hPost c1 (joinSt_of_csym hJ hq hr hm hk) hr)
    hL ho hT

private theorem jAt_rdScr (k : Fin 12) (r : Fin numRegs) {o L T : Nat} {rest : RIs}
    {Post : RAMCfg numRegs → Prop} (hb : BlockAt p o (rdScr k r ++ rest))
    (hr : r ∉ joinCoreRegs ∧ r ≠ u5) (hJ : JSt E s bs c)
    (hCont : BlockAt p (o + 3) rest → ∀ c1, JSt E s bs c1 → c1.data.regs r = s k →
      (∀ q : Fin numRegs, q ≠ r → q ≠ u5 → c1.data.regs q = c.data.regs q) →
      JDT E (o + 3) (L - 3) c1 Post (T - 3))
    (hL : 3 ≤ L := by pm_omega) (hT : 3 ≤ T := by pm_omega) : JDT E o L c Post T := by
  have hsub : E.hp + 12 - (12 - k.val) = E.hp + k.val := by have := k.isLt; pm_omega
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 3) hb (by simp)
  have hregs : ∀ q : Fin numRegs, q ≠ r → q ≠ u5 → (execs (rdScr k r) c).data.regs q = c.data.regs q :=
    fun q hqr hq5 => by simp only [rdScr, execs_cons, execs_nil, exec, set_regs, Function.update_of_ne hqr, Function.update_of_ne hq5]
  have hJ' := joinSt_of_agree hJ (execs_queries _ _) rfl fun q hq =>
    hregs q (fun h => hr.1 (h ▸ hq)) (fun h => by subst h; exact absurd hq (by decide))
  have hrv : (execs (rdScr k r) c).data.regs r = s k := by
    simp only [rdScr, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
      Function.update_self, Function.update_of_ne (by decide : regHp ≠ u5), hJ.2.2.1, hsub, joinSt_mem_slot hJ k]
  exact detTAt_straight hb1
    (by simp only [rdScr, SafeAll, Safe, exec, RAMBinOp.eval, set_regs,
          Function.update_self, Function.update_of_ne (by decide : regHp ≠ u5), hJ.2.2.1]
        exact ⟨fits_64 E.hw (by have := k.isLt; pm_omega), fits_mono E.hfh.1 (by pm_omega), trivial, trivial⟩)
    (by simp only [rdScr, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs,
          Function.update_self, Function.update_of_ne (by decide : regHp ≠ u5), hJ.2.2.1,
          true_and, and_true]; have := k.isLt; have := E.hfh.2; pm_omega)
    (hCont hb2 _ hJ' hrv hregs) (rdScr_length k r) rfl hL hT

private theorem jAt_wrScr (k : Fin 12) (r : Fin numRegs) {o L T : Nat} {rest : RIs}
    {Post : RAMCfg numRegs → Prop} (hb : BlockAt p o (wrScr k r ++ rest)) (hr5 : r ≠ u5) (hJ : JSt E s bs c)
    (hCont : BlockAt p (o + 3) rest → ∀ c1, JSt E (Function.update s k (c.data.regs r)) bs c1 →
      (∀ q : Fin numRegs, q ≠ u5 → c1.data.regs q = c.data.regs q) →
      JDT E (o + 3) (L - 3) c1 Post (T - 3))
    (hL : 3 ≤ L := by pm_omega) (hT : 3 ≤ T := by pm_omega) : JDT E o L c Post T := by
  have hsub : E.hp + 12 - (12 - k.val) = E.hp + k.val := by have := k.isLt; pm_omega
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 3) hb (by simp)
  have hm1 : (execs (wrScr k r) c).data.mem = Function.update c.data.mem (E.hp + k.val) (c.data.regs r) := by
    simp only [wrScr, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
      Function.update_self, Function.update_of_ne hr5, Function.update_of_ne (by decide : regHp ≠ u5), hJ.2.2.1, hsub]
  have hregs : ∀ q : Fin numRegs, q ≠ u5 → (execs (wrScr k r) c).data.regs q = c.data.regs q :=
    fun q hq5 => by simp only [wrScr, execs_cons, execs_nil, exec, set_regs, Function.update_of_ne hq5]
  have hJ' := joinSt_upd_slot hJ (execs_queries _ _)
    (fun q hq => hregs q (fun h => by subst h; exact absurd hq (by decide))) hm1
  exact detTAt_straight hb1
    (by simp only [wrScr, SafeAll, Safe, exec, RAMBinOp.eval, set_regs,
          Function.update_self, Function.update_of_ne (by decide : regHp ≠ u5), hJ.2.2.1]
        exact ⟨fits_64 E.hw (by have := k.isLt; pm_omega), fits_mono E.hfh.1 (by pm_omega), trivial, trivial⟩)
    (by simp only [wrScr, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs,
          Function.update_self, Function.update_of_ne (by decide : regHp ≠ u5), hJ.2.2.1,
          true_and, and_true]; have := k.isLt; have := E.hfh.2; pm_omega)
    (hCont hb2 _ hJ' hregs) (wrScr_length k r) rfl hL hT

private theorem jAt_step0 {o L T ptr : Nat} {rest : RIs} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (step0 ++ rest)) (hptr : ptr < E.hp) (hJ : JSt E s bs c) (hu1 : c.data.regs u1 = ptr)
    (hCont : BlockAt p (o + 1) rest → ∀ c1, JSt E s bs c1 → c1.data.regs u1 = E.m0 ptr →
      c1.data.regs xF = c.data.regs xF → JDT E (o + 1) (L - 1) c1 Post (T - 1))
    (hL : 1 ≤ L := by pm_omega) (hT : 1 ≤ T := by pm_omega) : JDT E o L c Post T := by
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 1) hb (by simp)
  exact jAt_sym 1 hb1 hJ (by csym_run_d step0) (by trivial) (by csym_eval [hu1]; jtch)
    fun c1 hJ1 hr1 => hCont hb2 c1 hJ1 (by csym_reg hr1 [hu1, joinSt_mem_lt hJ hptr]) (csym_reg_keep hr1 xF)

private theorem jAt_step1 {o L T ptr : Nat} {rest : RIs} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (step1 ++ rest)) (hptr : ptr + 1 < E.hp) (hJ : JSt E s bs c) (hu1 : c.data.regs u1 = ptr)
    (hCont : BlockAt p (o + 3) rest → ∀ c1, JSt E s bs c1 → c1.data.regs u1 = E.m0 (ptr + 1) →
      c1.data.regs xF = c.data.regs xF → JDT E (o + 3) (L - 3) c1 Post (T - 3))
    (hL : 3 ≤ L := by pm_omega) (hT : 3 ≤ T := by pm_omega) : JDT E o L c Post T := by
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 3) hb (by simp)
  exact jAt_sym 3 hb1 hJ (by csym_run_d step1) (by csym_eval [hu1]; jfits) (by csym_eval [hu1]; jtch)
    fun c1 hJ1 hr1 => hCont hb2 c1 hJ1 (by csym_reg hr1 [hu1, joinSt_mem_lt hJ hptr]) (csym_reg_keep hr1 xF)

private theorem jAt_wrInit0 (k : Fin 12) {o L T ptr : Nat} {rest : RIs} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (wrScr k u1 ++ ([.const xF 0] ++ (step0 ++ rest))))
    (hptr : ptr < E.hp) (hJ : JSt E s bs c) (hu1 : c.data.regs u1 = ptr)
    (hCont : BlockAt p (o + 5) rest → ∀ c1, JSt E (Function.update s k ptr) bs c1 →
      c1.data.regs u1 = E.m0 ptr → c1.data.regs xF = 0 → JDT E (o + 5) (L - 5) c1 Post (T - 5))
    (hL : 5 ≤ L := by pm_omega) (hT : 5 ≤ T := by pm_omega) : JDT E o L c Post T := by
  have hsub : E.hp + 12 - (12 - k.val) = E.hp + k.val := by have := k.isLt; pm_omega
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 5) (by simpa only [List.append_assoc] using hb :
    BlockAt p o ((wrScr k u1 ++ ([.const xF 0] ++ step0)) ++ rest)) (by simp)
  have hne : ptr ≠ E.hp + k.val := by pm_omega
  refine detTAt_csym 5 hb1 (by dsimp only [wrScr, step0]; csym_run)
    (by csym_eval [hJ.2.2.1, hsub]; have := k.isLt; jfits)
    (by csym_eval [hJ.2.2.1, hsub, hu1]; have := k.isLt; jtch) (fun c1 hq1 hr1 hm1 => ?_) rfl rfl hL hT
  exact hCont hb2 c1 (joinSt_upd_csym hJ hq1 hr1 (by csym_eval [hJ.2.2.1, hsub, hu1] at hm1; exact hm1))
    (by csym_reg hr1 [hJ.2.2.1, hsub, hu1, Function.update_of_ne hne, joinSt_mem_lt hJ hptr]) (by csym_reg hr1 [])

private theorem jAt_whenZero {o L T v : Nat} (r z : Fin numRegs) (body : RIs) {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o ([.const z 0] ++ whenNeZero r z body (o + 1)))
    (hz : z ∉ joinCoreRegs) (hzr : z ≠ r) (hJ : JSt E s bs c) (hrv : c.data.regs r = v)
    (hlb : body.length = L - 3)
    (h0 : v = 0 → ∀ c1, JSt E s bs c1 → (∀ q : Fin numRegs, q ≠ z → c1.data.regs q = c.data.regs q) → Post c1)
    (hne : v ≠ 0 → BlockAt p (o + 2) body → ∀ c1, JSt E s bs c1 → c1.data.regs r = v →
      (∀ q : Fin numRegs, q ≠ z → c1.data.regs q = c.data.regs q) → JDT E (o + 2) (L - 3) c1 Post (T - 3))
    (hPost_goto : ∀ c' pc', Post c' → Post (goto c' pc') := by intro _ _ h; exact h)
    (hL : 3 ≤ L := by pm_omega) (hT : 3 ≤ T := by pm_omega) : JDT E o L c Post T := by
  obtain ⟨hbC, hbW⟩ := blkSplit (oB := o + 1) hb (by simp)
  have hregs : ∀ q : Fin numRegs, q ≠ z → (execs [.const z 0] c).data.regs q = c.data.regs q :=
    fun q hqz => by simp only [execs_cons, execs_nil, exec, set_regs, Function.update_of_ne hqz]
  have hJ1 := joinSt_of_agree hJ (execs_queries _ _) rfl fun q hq => hregs q (fun h => hz (h ▸ hq))
  have hr1 : (execs [.const z 0] c).data.regs r = v := (hregs r hzr.symm).trans hrv
  have hz1 : (execs [.const z 0] c).data.regs z = 0 := by simp [execs_cons, execs_nil, exec, set_regs]
  refine detTAt_straight (la := 1) hbC ⟨fits_64 E.hw (by decide), trivial⟩ ⟨trivial, trivial⟩ ?_ rfl rfl (by pm_omega) (by pm_omega)
  exact detTAt_ite_cases (v = 0) hbW
    (by simp [condHolds, show (exec (.const z 0) c).data.regs r = v from hr1, show (exec (.const z 0) c).data.regs z = 0 from hz1])
    (fun hv0 _ => detTAt_done (hPost_goto _ _ (h0 hv0 _ hJ1 hregs)))
    (fun hvne hbB => jMono (hne hvne (by simpa only [Nat.add_assoc] using hbB) _ (outSt_goto _ _ hJ1) hr1 hregs)
      (fun _ h => hPost_goto _ _ h) hlb.symm (by pm_omega)) rfl (by simp [hlb]; pm_omega) (by pm_omega)

private def navCode : Nat → Nat → RIs → RIs
  | 0, 0, rest => rest | 0, _ + 1, rest => step0 ++ rest | k + 1, f0, rest => step1 ++ navCode k f0 rest
private def navPtr (m0 : Nat → Nat) (ptr : Nat) : Nat → Nat → Nat
  | 0, 0 => ptr | 0, _ + 1 => m0 ptr | k + 1, f0 => navPtr m0 (m0 (ptr + 1)) k f0
private def NavOk (hp : Nat) (m0 : Nat → Nat) (ptr : Nat) : Nat → Nat → Prop
  | 0, 0 => True | 0, _ + 1 => ptr < hp | k + 1, f0 => ptr + 1 < hp ∧ NavOk hp m0 (m0 (ptr + 1)) k f0

local macro "jnav_ok" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [NavOk, $hs,*]; repeat (first | exact trivial | pm_omega | constructor)))
local macro "jnav_ptr" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [navPtr, $hs,*]; try rfl))

private theorem jAt_nav (k f0 : Nat) {o L T ptr : Nat} {rest : RIs} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (navCode k f0 rest)) (hok : NavOk E.hp E.m0 ptr k f0) (hJ : JSt E s bs c)
    (hu1 : c.data.regs u1 = ptr)
    (hCont : BlockAt p (o + (3 * k + f0)) rest → ∀ c1, JSt E s bs c1 →
      c1.data.regs u1 = navPtr E.m0 ptr k f0 → c1.data.regs xF = c.data.regs xF →
      JDT E (o + (3 * k + f0)) (L - (3 * k + f0)) c1 Post (T - (3 * k + f0)))
    (hf0 : f0 ≤ 1 := by pm_omega) (hL : 3 * k + f0 ≤ L := by pm_omega) (hT : 3 * k + f0 ≤ T := by pm_omega) :
    JDT E o L c Post T := by
  induction k generalizing o L T ptr c with
  | zero =>
    rcases f0 with _ | _ | f0
    · exact detTAt_reidx (hCont (by simpa [navCode] using hb) c hJ hu1 rfl) (by pm_omega) (by pm_omega) (by pm_omega)
    · exact jAt_step0 hb hok hJ hu1 (fun hb1 c1 hJ1 hu1_1 hF1 =>
        detTAt_reidx (hCont (by simpa using hb1) c1 hJ1 hu1_1 hF1) (by pm_omega) (by pm_omega) (by pm_omega)) (by pm_omega) (by pm_omega)
    · pm_omega
  | succ k ih =>
    exact jAt_step1 hb hok.1 hJ hu1 (fun hb1 c1 hJ1 hu1_1 hF1 =>
      ih hb1 hok.2 hJ1 hu1_1 (fun hb2 c2 hJ2 hu1_2 hF2 =>
        detTAt_reidx (hCont (by simpa only [show o + 3 + (3 * k + f0) = o + (3 * (k + 1) + f0) by pm_omega] using hb2)
          c2 hJ2 hu1_2 (hF2.trans hF1)) (by pm_omega) (by pm_omega) (by pm_omega)) (by pm_omega) (by pm_omega)) (by pm_omega) (by pm_omega)

private theorem jNav (slot : Fin 12) (k f0 o' : Nat) {o L T ptr target : Nat} {rest : RIs}
    {Post : RAMCfg numRegs → Prop} (hb : BlockAt p o (rdScr slot u1 ++ navCode k f0 rest))
    (hs : s slot = ptr) (hok : NavOk E.hp E.m0 ptr k f0) (ht : navPtr E.m0 ptr k f0 = target) (hJ : JSt E s bs c)
    (hCont : BlockAt p o' rest → ∀ c1, JSt E s bs c1 → c1.data.regs u1 = target →
      c1.data.regs xF = c.data.regs xF → JDT E o' (L - (3 + 3 * k + f0)) c1 Post (T - (3 + 3 * k + f0)))
    (hf0 : f0 ≤ 1 := by pm_omega) (ho : o + (3 + 3 * k + f0) = o' := by pm_omega)
    (hL : 3 + 3 * k + f0 ≤ L := by pm_omega) (hT : 3 + 3 * k + f0 ≤ T := by pm_omega) : JDT E o L c Post T :=
  jAt_rdScr slot u1 hb (by decide) hJ (fun hb1 c1 hJ1 hu1_1 hr1 =>
    jAt_nav k f0 hb1 hok hJ1 (hu1_1.trans hs) (fun hb2 c2 hJ2 hu1_2 hF2 =>
      detTAt_reidx (hCont (by rw [← ho]; simpa only [show o + 3 + (3 * k + f0) = o + (3 + 3 * k + f0) by pm_omega] using hb2)
        c2 hJ2 (hu1_2.trans ht) (hF2.trans (hr1 xF (by decide) (by decide)))) (by pm_omega) (by pm_omega) (by pm_omega))
      hf0 (by pm_omega) (by pm_omega)) (by pm_omega) (by pm_omega)

private theorem jNavB (slot : Fin 12) (k f0 oSub : Nat) {o L T la tA ptr target : Nat}
    {sub rest : RIs} {Mid Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (rdScr slot u1 ++ navCode k f0 (sub ++ rest)))
    (hs : s slot = ptr) (hok : NavOk E.hp E.m0 ptr k f0) (ht : navPtr E.m0 ptr k f0 = target) (hJ : JSt E s bs c)
    (hA : BlockAt p oSub sub → ∀ c1, JSt E s bs c1 → c1.data.regs u1 = target →
      c1.data.regs xF = c.data.regs xF → JDT E oSub la c1 Mid tA)
    (hB : BlockAt p (oSub + la) rest → ∀ c2, Mid c2 →
      JDT E (oSub + la) (L - (3 + 3 * k + f0 + la)) c2 Post (T - (3 + 3 * k + f0 + tA)))
    (hf0 : f0 ≤ 1 := by pm_omega) (hoSub : o + (3 + 3 * k + f0) = oSub := by pm_omega)
    (hla : sub.length = la := by simp)
    (hL : 3 + 3 * k + f0 + la ≤ L := by pm_omega) (hT : 3 + 3 * k + f0 + tA ≤ T := by pm_omega) : JDT E o L c Post T :=
  jNav slot k f0 oSub hb hs hok ht hJ (fun hbSR c1 hJ1 hu1 hF1 =>
    jSB hbSR (fun hbS => hA hbS c1 hJ1 hu1 hF1) (fun hbR c2 hm =>
      detTAt_reidx (hB hbR c2 hm) rfl (by pm_omega) (by pm_omega)) hla (by pm_omega) (by pm_omega))
    hf0 hoSub (by pm_omega) (by pm_omega)

local macro "jsb" hb:term "," sub:term "=>" hbR:Lean.Parser.Term.funBinder pat:Lean.Parser.Term.funBinder : tactic =>
  `(tactic| refine jSB $hb $sub fun $hbR _ $pat => ?_)

local macro "jnb" sl:term "," k:term "," f0:term "," oS:term "," hb:term "," hs:term ","
    "[" ns:Lean.Parser.Tactic.simpLemma,* "]" "," hJ:term ":" sub:term "=>" hbR:Lean.Parser.Term.funBinder pat:Lean.Parser.Term.funBinder : tactic =>
  `(tactic| refine jNavB $sl $k $f0 $oS $hb $hs (by jnav_ok [$ns,*]) (by jnav_ptr [$ns,*]) $hJ $sub fun $hbR _ $pat => ?_)

local macro "jne" sl:term "," k:term "," f0:term "," oS:term "," hb:term "," hs:term ","
    "[" ns:Lean.Parser.Tactic.simpLemma,* "]" "," hJ:term "=>" hbR:Lean.Parser.Term.funBinder hJ':Lean.Parser.Term.funBinder hu1':Lean.Parser.Term.funBinder hF':Lean.Parser.Term.funBinder : tactic =>
  `(tactic| refine jNav $sl $k $f0 $oS $hb $hs (by jnav_ok [$ns,*]) (by jnav_ptr [$ns,*]) $hJ fun $hbR _ $hJ' $hu1' $hF' => ?_)

private theorem jAt_opt {α : Type} {P : Nat → α → Prop} {o L T pOpt : Nat} {opt? : Option α}
    (body : RIs) {Post : RAMCfg numRegs → Prop} (hb : BlockAt p o ([.const u4 0] ++ whenNeZero u1 u4 body (o + 1)))
    (hopt : OptAt P E.hp E.m0 pOpt opt?) (hJ : JSt E s bs c) (hu1 : c.data.regs u1 = pOpt)
    (hlb : body.length = L - 3)
    (hNone : opt? = none → ∀ c1, JSt E s bs c1 → c1.data.regs xF = c.data.regs xF → Post c1)
    (hSome : ∀ x, opt? = some x → pOpt < E.hp → P (E.m0 pOpt) x → BlockAt p (o + 2) body →
      ∀ c1, JSt E s bs c1 → c1.data.regs u1 = pOpt → c1.data.regs xF = c.data.regs xF →
      JDT E (o + 2) (L - 3) c1 Post (T - 3))
    (hPost_goto : ∀ c' pc', Post c' → Post (goto c' pc') := by intro _ _ h; exact h)
    (hL : 3 ≤ L := by pm_omega) (hT : 3 ≤ T := by pm_omega) : JDT E o L c Post T :=
  jAt_whenZero u1 u4 body hb (by decide) (by decide) hJ hu1 hlb
    (fun hp0 c1 hJ1 hr1 => by
      cases opt? with | none => exact hNone rfl c1 hJ1 (hr1 xF (by decide)) | some _ => exact absurd hp0 (by have := hopt.1; pm_omega))
    (fun hpne hbB c1 hJ1 hu1_1 hr1 => by
      cases opt? with | none => exact absurd hopt hpne | some x => exact hSome x rfl hopt.2.1 hopt.2.2 hbB c1 hJ1 hu1_1 (hr1 xF (by decide)))
    hPost_goto hL hT

private theorem jAt_optStep0 {α : Type} {P : Nat → α → Prop} {o L T pOpt : Nat} {opt? : Option α}
    (body : RIs) {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o ([.const u4 0] ++ whenNeZero u1 u4 (step0 ++ body) (o + 1)))
    (hopt : OptAt P E.hp E.m0 pOpt opt?) (hJ : JSt E s bs c) (hu1 : c.data.regs u1 = pOpt)
    (hlb : body.length = L - 4)
    (hNone : opt? = none → ∀ c1, JSt E s bs c1 → Post c1)
    (hSome : ∀ x, opt? = some x → P (E.m0 pOpt) x → BlockAt p (o + 3) body →
      ∀ c1, JSt E s bs c1 → c1.data.regs u1 = E.m0 pOpt → JDT E (o + 3) (L - 4) c1 Post (T - 4))
    (hPost_goto : ∀ c' pc', Post c' → Post (goto c' pc') := by intro _ _ h; exact h)
    (hL : 4 ≤ L := by pm_omega) (hT : 4 ≤ T := by pm_omega) : JDT E o L c Post T :=
  jAt_opt (step0 ++ body) hb hopt hJ hu1 (by simp [hlb]; pm_omega) (fun h c1 hJ1 _ => hNone h c1 hJ1)
    (fun x hx hp_lt hP hbB c1 hJ1 hu1_1 _ =>
      jAt_step0 hbB hp_lt hJ1 hu1_1 (fun hb1 c2 hJ2 hu1_2 _ =>
        detTAt_reidx (hSome x hx hP (by simpa only [Nat.add_assoc] using hb1) c2 hJ2 hu1_2)
          (by pm_omega) (by pm_omega) (by pm_omega)) (by pm_omega) (by pm_omega))
    hPost_goto (by pm_omega) (by pm_omega)

private theorem jAt_rdOptStep0 {α : Type} {P : Nat → α → Prop} (slot : Fin 12) {o L T : Nat}
    {opt? : Option α} (body : RIs) {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (rdScr slot u1 ++ ([.const u4 0] ++ whenNeZero u1 u4 (step0 ++ body) (o + 4))))
    (hopt : OptAt P E.hp E.m0 (s slot) opt?) (hJ : JSt E s bs c) (hlb : body.length = L - 7)
    (hNone : opt? = none → ∀ c1, JSt E s bs c1 → Post c1)
    (hSome : ∀ x, opt? = some x → P (E.m0 (s slot)) x → BlockAt p (o + 6) body →
      ∀ c1, JSt E s bs c1 → c1.data.regs u1 = E.m0 (s slot) → JDT E (o + 6) (L - 7) c1 Post (T - 7))
    (hPost_goto : ∀ c' pc', Post c' → Post (goto c' pc') := by intro _ _ h; exact h)
    (hL : 7 ≤ L := by pm_omega) (hT : 7 ≤ T := by pm_omega) : JDT E o L c Post T :=
  jAt_rdScr slot u1 hb (by decide) hJ (fun hb1 c1 hJ1 hu1_1 _ =>
    jAt_optStep0 body (by simpa only [Nat.add_assoc] using hb1) hopt hJ1 hu1_1 (by pm_omega) hNone
      (fun x hx hP hb2 c2 hJ2 hu1_2 =>
        detTAt_reidx (hSome x hx hP (by simpa only [Nat.add_assoc] using hb2) c2 hJ2 hu1_2)
          (by pm_omega) (by pm_omega) (by pm_omega)) hPost_goto (by pm_omega) (by pm_omega)) (by pm_omega) (by pm_omega)

private theorem openJoin_at (dst o f0 : Nat) (hb : BlockAt p o (openJoin w dst))
    (parts : PartsData) (L : PartsAt w E.fp E.hp E.hb0 dst E.m0 parts)
    (hfh13 : Fits w (E.hp + 13)) (hB14 : E.hp + 14 ≤ E.B) (hPre : ProPre E.fp E.hp E.m0 E.q0 f0 c) :
    ∃ s0 : Fin 12 → Nat, OptAt (BytesAt w E.hb0 E.hp E.m0) E.hp E.m0 (s0 slotV1Opt) parts.1 ∧
      OptAt (VnAt w E.hb0 E.hp E.m0) E.hp E.m0 (s0 slotVnOpt) parts.2.1 ∧
      OptAt (ChainAt w E.hb0 E.hp E.m0) E.hp E.m0 (s0 slotChOpt) parts.2.2 ∧
      JDT E o 32 c (JSt E s0 []) 32 := by
  obtain ⟨hdst, hhb, p0, p1, hp0, hp1, hm_arg, hm_p0, hV1, hVn, hCh⟩ := L
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 18) hb (by simp)
  let s0 : Fin 12 → Nat := fun k =>
    if k.val = 0 then E.m0 p0 else if k.val = 1 then E.m0 p1
    else if k.val = 2 then E.m0 (p1 + 1) else E.m0 (E.hp + k.val)
  have hm_eq : Function.update (Function.update (Function.update E.m0 E.hp (E.m0 p0)) (E.hp + 1) (E.m0 p1))
      (E.hp + 2) (E.m0 (p1 + 1)) = mscr E.m0 E.hp s0 := by
    funext a; unfold mscr s0
    by_cases h2 : a = E.hp + 2; · subst h2; simp
    rw [Function.update_of_ne h2]; by_cases h1 : a = E.hp + 1; · subst h1; simp
    rw [Function.update_of_ne h1]; by_cases h0 : a = E.hp; · subst h0; simp
    rw [Function.update_of_ne h0]; split_ifs <;> dsimp only at * <;> first | rfl | pm_omega | exact congrArg E.m0 (by pm_omega)
  refine ⟨s0, hV1, hVn, hCh, ?_⟩; obtain ⟨hq, hF, hH, hm, hFf⟩ := hPre
  have hne1 : p0 + 1 ≠ E.hp := by pm_omega
  have hne2 : p1 ≠ E.hp := by pm_omega
  have hne3 : p1 + 1 ≠ E.hp := by pm_omega
  have hne4 : p1 + 1 ≠ E.hp + 1 := by pm_omega
  refine detTAt_csym 18 hb1 (by dsimp only [initScr, ldArg, step1]; csym_run)
    (by csym_eval [hF, hH, hm, hm_arg, hm_p0, Function.update_of_ne hne1, Function.update_of_ne hne2,
          Function.update_of_ne hne3, Function.update_of_ne hne4]; jfits)
    (by csym_eval [hF, hH, hm, hm_arg, hm_p0, Function.update_of_ne hne1, Function.update_of_ne hne2,
          Function.update_of_ne hne3, Function.update_of_ne hne4]; jtch) fun c1 hq1 hr1 hm1 => ?_
  have hPre1 : ProPre E.fp (E.hp + 12) (mscr E.m0 E.hp s0) E.q0 f0 c1 :=
    ⟨hq1.trans hq, (csym_reg_keep hr1 regFp).trans hF, by csym_reg hr1 [hH],
      by csym_eval [hF, hH, hm, hm_arg, hm_p0, Function.update_of_ne hne1, Function.update_of_ne hne2,
           Function.update_of_ne hne3, Function.update_of_ne hne4] at hm1
         rw [hm1, show E.hp + 1 + 1 = E.hp + 2 by pm_omega]; exact hm_eq, (csym_reg_keep hr1 xF).trans hFf⟩
  exact sTBe (openOut_detTB (spec := spec) (M := M) (o + 18) hb2 E.fp (E.hp + 12) E.B
    (mscr E.m0 E.hp s0) E.q0 f0 E.hw hfh13 (by pm_omega)) hPre1 (fun _ h => h)

private theorem closeJoin_at (dst o : Nat) (hb : BlockAt p o (closeClamp spqrJoinCap dst))
    (hdst : E.fp + dst < E.hb0) (hhb : E.hb0 ≤ E.hp)
    (hfL : Fits w (9 * bs.length + 1)) (hfh : Fits w ((E.hp + 12) + 9 * bs.length / w + 2))
    (hB : (E.hp + 12) + 1 + 9 * bs.length / w < E.B) (hJ : JSt E s bs c) :
    JDT E o 27 c (fun c' => c'.queries = E.q0 ∧ c'.data.regs regFp = E.fp ∧
      c'.data.regs regHp = (E.hp + 12) + 1 + wordsFor w (9 * (bs.take spqrJoinCap).length + 1) ∧
      (∀ x, x < E.hp → x ≠ E.fp + dst → c'.data.mem x = E.m0 x) ∧ c'.data.mem (E.fp + dst) = E.hp + 12 ∧
      BlobAt w c'.data.mem E.hb0 (c'.data.regs regHp) (E.hp + 12) (BitCodec.encode (bs.take spqrJoinCap))) 27 :=
  sTBe (closeClamp_detTB (spec := spec) (M := M) spqrJoinCap dst o hb E.fp (E.hp + 12) E.hb0 E.B
    (mscr E.m0 E.hp s) E.q0 bs E.hw hdst (by pm_omega) (fits_64 E.hw (by unfold spqrJoinCap; decide)) hfL hfh hB)
    hJ fun _ ⟨hq, hF, hH, hlow, hdst_eq, hm1, hlo, hhi, hunp⟩ =>
      ⟨hq, hF, hH, fun x hx hne => by rw [hlow x (by pm_omega) hne, mscr_lt hx], hdst_eq, hm1, hlo, by rw [hH]; exact hhi, hunp⟩

/-! ## 5. Primitive & length-calculator specs -/

private theorem loadU32_at {o ptr u : Nat} (hb : BlockAt p o maskLoad32) (hu : U32At E.hp E.m0 ptr u)
    (hJ : JSt E s bs c) (hu1 : c.data.regs u1 = ptr) :
    JDT E o 7 c (fun c' => JSt E s bs c' ∧ c'.data.regs xA = u ∧ c'.data.regs xF = c.data.regs xF) 7 := by
  obtain ⟨hptr, hu_lt, hmod⟩ := hu; have hm32 : E.m0 (ptr + 1) &&& (2 ^ 32 - 1) = u := by rw [and_two_pow_sub_one, hmod]
  exact jAt_sym_end hb hJ (by csym_run_d maskLoad32) (by csym_eval [hu1, joinSt_mem_lt hJ hptr, shl_32, hm32]; jfits)
    (by csym_eval [hu1]; jtch) fun _ hJ' hr' => ⟨hJ', by csym_reg hr' [hu1, joinSt_mem_lt hJ hptr, shl_32, hm32], csym_reg_keep hr' xF⟩

private theorem lenBlob_at {o ptr : Nat} {src : List (BitVec 8)} (hb : BlockAt p o lenBlob)
    (hsrc : BytesAt w E.hb0 E.hp E.m0 ptr src) (hJ : JSt E s bs c) (hu1 : c.data.regs u1 = ptr) :
    JDT E o 5 c (fun c' => JSt E s bs c' ∧ c'.data.regs xA = src.length ∧ c'.data.regs xF = c.data.regs xF) 5 := by
  obtain ⟨hblob, hfS⟩ := hsrc; obtain ⟨hLv, _, hhi⟩ := blob_facts (by have := E.hw; pm_omega) hblob
  have hptr : ptr < E.hp := by have := Nat.zero_le (9 * src.length / w); pm_omega
  have hdiv : (9 * src.length + 1 - 1) / 9 = src.length := by pm_omega
  exact jAt_sym_end hb hJ (by csym_run_d lenBlob) (by csym_eval [hu1, joinSt_mem_lt hJ hptr, hLv, hdiv]; jfits)
    (by csym_eval [hu1]; jtch) fun _ hJ' hr' => ⟨hJ', by csym_reg hr' [hu1, joinSt_mem_lt hJ hptr, hLv, hdiv], csym_reg_keep hr' xF⟩

private theorem m64_at {o n : Nat} (hb : BlockAt p o m64Code) (hJ : JSt E s bs c) (hA : c.data.regs xA = n) :
    JDT E o 7 c (fun c' => JSt E s bs c' ∧ c'.data.regs xA = n % 2 ^ 64 ∧ c'.data.regs xF = c.data.regs xF) 7 := by
  have hm64 : n &&& (2 ^ 64 - 1) = n % 2 ^ 64 := and_two_pow_sub_one n 64
  have hlt := Nat.mod_lt n (by decide : 0 < 2 ^ 64)
  exact jAt_sym_end hb hJ (by csym_run_d m64Code) (by csym_eval [hA, shl_32, mul_mask_64, hm64]; jfits) (by trivial)
    fun _ hJ' hr' => ⟨hJ', by csym_reg hr' [hA, shl_32, mul_mask_64, hm64], csym_reg_keep hr' xF⟩

private theorem loadU64_at {o ptr u : Nat} (hb : BlockAt p o loadU64) (hu : U64At E.hp E.m0 ptr u)
    (hJ : JSt E s bs c) (hu1 : c.data.regs u1 = ptr) :
    JDT E o 10 c (fun c' => JSt E s bs c' ∧ c'.data.regs xA = u ∧ c'.data.regs xF = c.data.regs xF) 10 := by
  obtain ⟨hptr, hu_lt, hmod⟩ := hu; have hm64 : E.m0 (ptr + 1) &&& (2 ^ 64 - 1) = u := by rw [and_two_pow_sub_one, hmod]
  exact jAt_sym_end hb hJ (by dsimp only [loadU64, m64Code]; csym_run)
    (by csym_eval [hu1, joinSt_mem_lt hJ hptr, shl_32, mul_mask_64, hm64]; jfits) (by csym_eval [hu1]; jtch)
    fun _ hJ' hr' => ⟨hJ', by csym_reg hr' [hu1, joinSt_mem_lt hJ hptr, shl_32, mul_mask_64, hm64], csym_reg_keep hr' xF⟩

private theorem sext32_at {o u : Nat} (hb : BlockAt p o sext32Code) (hu : u < 2 ^ 32)
    (hJ : JSt E s bs c) (hA : c.data.regs xA = u) :
    JDT E o 10 c (fun c' => JSt E s bs c' ∧ c'.data.regs xA = sext32 u ∧ c'.data.regs xF = c.data.regs xF) 10 := by
  have hev := sext32_eval hu; have hlt := sext32_lt hu; have hsr : u >>> 31 ≤ 1 := by rw [Nat.shiftRight_eq_div_pow]; pm_omega
  have hmul : (u >>> 31) * (2 ^ 32 - 1) < 2 ^ 64 := by rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsr with h | h <;> rw [h] <;> decide
  have hshl : ((u >>> 31) * (2 ^ 32 - 1)) <<< 32 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsr with h | h <;> rw [h] <;> decide
  exact jAt_sym_end hb hJ (by csym_run_d sext32Code) (by csym_eval [hA, shl_32, hev]; jfits) (by trivial)
    fun _ hJ' hr' => ⟨hJ', by csym_reg hr' [hA, shl_32, hev], csym_reg_keep hr' xF⟩

private theorem varLen_at {oV n acc : Nat} (hb : BlockAt p oV (varLenCode oV)) (hfn : Fits w n)
    (hfF : Fits w (acc + (leb n).length)) (hJ : JSt E s bs c) (hA : c.data.regs xA = n) (hFf : c.data.regs xF = acc) :
    JDT E oV 9 c (JRF E s bs (acc + (leb n).length)) (7 * (leb n).length + 3) := by
  obtain ⟨hv_pos, _, hv_last, hv_cont⟩ := (leb_facts n).1; let N := (leb n).length
  obtain ⟨hbr, hbody, hj⟩ := loopParts 5 hb.right
  let Inv (k : Nat) (c' : RAMCfg numRegs) : Prop :=
    k ≤ N ∧ JSt E s bs c' ∧ c'.data.regs xA = n / 128 ^ (N - k) ∧
    c'.data.regs xF = acc + (N - k) ∧ c'.data.regs xE = 0 ∧ (c'.data.regs xS = 0 ↔ k = 0)
  refine jAt_sym 2 hb.left hJ (by csym_run) (by csym_eval []; jfits) (by trivial) fun c0 hJ0 hr0 => ?_
  have hI0 : Inv N c0 := ⟨le_rfl, hJ0, by rw [csym_reg_keep hr0 xA, hA]; simp [N],
    by rw [csym_reg_keep hr0 xF, hFf]; simp [N], by csym_reg hr0 [],
    by have hS0 : c0.data.regs xS = 1 := (by csym_reg hr0 []); simp [hS0, show N ≠ 0 by pm_omega]⟩
  refine detTAt_while (.eq xS xE) Inv (fun k => k) (fun k => 7 * k + 1) hbr hj
    (fun _ _ _ h => ⟨h.1, outSt_goto _ _ h.2.1, h.2.2⟩) N hI0
    (fun k hk => ⟨by pm_omega, fun _ _ hc => by subst hk; simp [condHolds, hc.2.2.2.2.1, hc.2.2.2.2.2.2 rfl]⟩)
    (fun k hk => ⟨fun c' _ hc => by
        have hS : c'.data.regs xS ≠ 0 := by
          intro h0; exact absurd (hc.2.2.2.2.2.1 h0) (by pm_omega)
        simp [condHolds, hS, hc.2.2.2.2.1],
      k - 1, 5, by pm_omega, by pm_omega, fun c' ⟨hkle, hJc, hAc, hFc, hEc, _⟩ => by
        set d := N - k
        have hshr : (n / 128 ^ d) >>> 7 = n / 128 ^ (d + 1) := by
          rw [Nat.shiftRight_eq_div_pow, show 2 ^ 7 = 128 from rfl, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
        exact jAt_sym_end hbody hJc (by csym_run_d varLenBody)
          (by csym_eval [hAc, hFc, hshr]
              exact ⟨fits_mono hfn (Nat.div_le_self _ _), fits_64 E.hw (by decide), fits_mono hfF (by pm_omega), fits_64 E.hw (by decide)⟩)
          (by trivial) fun c1 hJ1 hr1 => ⟨by pm_omega, hJ1, by csym_reg hr1 [hAc, hshr, show d + 1 = N - (k - 1) by pm_omega],
            by csym_reg hr1 [hFc]; pm_omega, (csym_reg_keep hr1 xE).trans hEc, by
              have hS1 : c1.data.regs xS = n / 128 ^ (d + 1) := (by csym_reg hr1 [hAc, hshr])
              rw [hS1]
              rcases Nat.eq_zero_or_pos (k - 1) with hk0 | hkpos
              · simp only [hk0, iff_true]; rw [show d + 1 = N - 1 + 1 by pm_omega, Nat.pow_succ, ← Nat.div_div_eq_div_mul]; exact Nat.div_eq_of_lt hv_last
              · simp only [show k - 1 ≠ 0 by pm_omega, iff_false]; have := hv_cont d (by pm_omega); rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]; pm_omega⟩⟩)
    (fun k_end _ hk_end hc => by subst hk_end; exact detTAt_done (by simpa [N] using ⟨hc.2.1, hc.2.2.2.1⟩)) (by pm_omega) (by pm_omega)

private theorem addTagVarLen_at {o v acc : Nat}
    (hb : BlockAt p o ([.const u5 1, .bin .add xF xF u5] ++ varLenCode (o + 2)))
    (hfv : Fits w v) (hfF : Fits w (acc + (1 + (leb v).length)))
    (hJ : JSt E s bs c) (hA : c.data.regs xA = v) (hF : c.data.regs xF = acc) :
    JDT E o 11 c (JRF E s bs (acc + (1 + (leb v).length))) (7 * (leb v).length + 5) := by
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 2) hb (by simp)
  refine jAt_sym 2 hb1 hJ (by csym_run) (by csym_eval [hF]; jfits) (by trivial) fun _ hJ1 hr1 => ?_
  exact jMono (varLen_at (acc := acc + 1) hb2 hfv (fits_mono hfF (by pm_omega)) hJ1
    ((csym_reg_keep hr1 xA).trans hA) (by csym_reg hr1 [hF])) (fun _ ⟨hj, hF'⟩ => ⟨hj, by pm_omega⟩) rfl (by pm_omega)

private theorem addScalarLen_at {o L T la tA u v acc : Nat} {ldCode body : RIs} {fld : List (BitVec 8)}
    (hb : BlockAt p o (ldCode ++ ([.const xE 0] ++ whenNeZero xA xE body (o + la + 1)))) (hlb : body.length = L - la - 3)
    (hLd : BlockAt p o ldCode → JDT E o la c (fun c1 => JSt E s bs c1 ∧ c1.data.regs xA = u ∧ c1.data.regs xF = acc) tA)
    (h0 : u = 0 → fld.length = 0) (hne : u ≠ 0 → fld.length = 1 + (leb v).length)
    (hBody : u ≠ 0 → BlockAt p (o + la + 2) body → ∀ c1, JSt E s bs c1 → c1.data.regs xA = u →
      c1.data.regs xF = acc → JDT E (o + la + 2) (L - la - 3) c1 (JRF E s bs (acc + (1 + (leb v).length))) (T - tA - 3))
    (hla : ldCode.length = la := by simp) (hL : la + 3 ≤ L := by pm_omega) (hT : tA + 3 ≤ T := by pm_omega) :
    JDT E o L c (JRF E s bs (acc + fld.length)) T :=
  jSB hb hLd (fun hb2 _ ⟨hJ1, hA1, hF1⟩ =>
    jAt_whenZero xA xE body hb2 (by decide) (by decide) hJ1 hA1 (by pm_omega)
      (fun hu0 _ hJ' hr' => ⟨hJ', by rw [h0 hu0, Nat.add_zero]; exact (hr' xF (by decide)).trans hF1⟩)
      (fun hu0 hbB c2 hJ2 hA2 hr2 => jMono (hBody hu0 (by simpa only [Nat.add_assoc] using hbB) c2 hJ2 hA2
        ((hr2 xF (by decide)).trans hF1)) (fun _ ⟨hj, hF'⟩ => ⟨hj, by rw [hne hu0]; exact hF'⟩) (by pm_omega) (by pm_omega))
      (by intro _ _ h; exact h) (by pm_omega) (by pm_omega)) hla (by pm_omega) (by pm_omega)

private theorem addU32Len_at (tag : BitVec 8) {o ptr u acc : Nat} (hb : BlockAt p o (addU32Len o))
    (hu : U32At E.hp E.m0 ptr u) (hfF : Fits w (acc + (encU32Field tag u).length))
    (hJ : JSt E s bs c) (hu1 : c.data.regs u1 = ptr) (hF : c.data.regs xF = acc) :
    JDT E o 21 c (JRF E s bs (acc + (encU32Field tag u).length)) 60 :=
  addScalarLen_at (tA := 7) (v := u) (fld := encU32Field tag u) (by unfold addU32Len at hb; simpa only [List.append_assoc] using hb)
    (by simp) (fun hb1 => jMono (loadU32_at hb1 hu hJ hu1) (fun _ ⟨hj, ha, hf⟩ => ⟨hj, ha, hf.trans hF⟩))
    (fun h0 => by simp [encU32Field, h0]) (fun hne => by simp [encU32Field, hne]; pm_omega)
    (fun hne hbB _ hJ' hA' hF' => by
      have hl : (encU32Field tag u).length = 1 + (leb u).length := by simp [encU32Field, hne]; pm_omega
      have := leb_len_u32 hu.2.1
      exact jMono (addTagVarLen_at (by simpa only [Nat.add_assoc] using hbB) (fits_64 E.hw (lt_trans hu.2.1 (by decide)))
        (by rwa [← hl]) hJ' hA' hF') (fun _ h => h) rfl (by pm_omega))

private theorem addI32Len_at (tag : BitVec 8) {o ptr u acc : Nat} (hb : BlockAt p o (addI32Len o))
    (hu : U32At E.hp E.m0 ptr u) (hfF : Fits w (acc + (encI32Field tag u).length))
    (hJ : JSt E s bs c) (hu1 : c.data.regs u1 = ptr) (hF : c.data.regs xF = acc) :
    JDT E o 31 c (JRF E s bs (acc + (encI32Field tag u).length)) 100 :=
  addScalarLen_at (tA := 7) (v := sext32 u) (fld := encI32Field tag u) (by unfold addI32Len at hb; simpa only [List.append_assoc] using hb)
    (by simp) (fun hb1 => jMono (loadU32_at hb1 hu hJ hu1) (fun _ ⟨hj, ha, hf⟩ => ⟨hj, ha, hf.trans hF⟩))
    (fun h0 => by simp [encI32Field, h0]) (fun hne => by simp [encI32Field, hne]; pm_omega)
    (fun hne hbB _ hJ' hA' hF' => by
      have hl : (encI32Field tag u).length = 1 + (leb (sext32 u)).length := by simp [encI32Field, hne]; pm_omega
      have := leb_len_u64 (sext32_lt hu.2.1)
      jsb (by simpa only [List.append_assoc, Nat.add_assoc] using hbB), (fun hbS => sext32_at hbS hu.2.1 hJ' hA') => hbV ⟨hJ2, hA2, hF2⟩
      exact jMono (addTagVarLen_at (by simpa only [Nat.add_assoc] using hbV) (fits_64 E.hw (sext32_lt hu.2.1))
        (by rwa [← hl]) hJ2 hA2 (hF2.trans hF')) (fun _ h => h) rfl (by pm_omega))

private theorem addU64Len_at (tag : BitVec 8) {o ptr u acc : Nat} (hb : BlockAt p o (addU64Len o))
    (hu : U64At E.hp E.m0 ptr u) (hfF : Fits w (acc + (encU64Field tag u).length))
    (hJ : JSt E s bs c) (hu1 : c.data.regs u1 = ptr) (hF : c.data.regs xF = acc) :
    JDT E o 24 c (JRF E s bs (acc + (encU64Field tag u).length)) 100 :=
  addScalarLen_at (tA := 10) (v := u) (fld := encU64Field tag u) (by unfold addU64Len at hb; simpa only [List.append_assoc] using hb)
    (by simp) (fun hb1 => jMono (loadU64_at hb1 hu hJ hu1) (fun _ ⟨hj, ha, hf⟩ => ⟨hj, ha, hf.trans hF⟩))
    (fun h0 => by simp [encU64Field, h0]) (fun hne => by simp [encU64Field, hne]; pm_omega)
    (fun hne hbB _ hJ' hA' hF' => by
      have hl : (encU64Field tag u).length = 1 + (leb u).length := by simp [encU64Field, hne]; pm_omega
      have := leb_len_u64 hu.2.1
      exact jMono (addTagVarLen_at (by simpa only [Nat.add_assoc] using hbB) (fits_64 E.hw hu.2.1)
        (by rwa [← hl]) hJ' hA' hF') (fun _ h => h) rfl (by pm_omega))

private theorem addM64VarLen_at {o L acc : Nat} (hb : BlockAt p o (m64Code ++ varLenCode (o + 7)))
    (hfF : Fits w (acc + (leb (L % 2 ^ 64)).length)) (hJ : JSt E s bs c) (hA : c.data.regs xA = L)
    (hF : c.data.regs xF = acc) : JDT E o 16 c (JRF E s bs (acc + (leb (L % 2 ^ 64)).length)) 80 := by
  have := leb_len_mod64 L
  jsb hb, (fun hb2 => m64_at (n := L) hb2 hJ hA) => hb3 ⟨hJ2, hA2, hF2⟩
  exact jMono (varLen_at (acc := acc) hb3 (fits_64 E.hw (Nat.mod_lt _ (by decide))) hfF hJ2 hA2 (hF2.trans hF))
    (fun _ h => h) rfl (by pm_omega)

private theorem addSubLenFromScr_at (slot : Fin 12) {o rawL acc : Nat}
    (hb : BlockAt p o (rdScr slot u3 ++ ([.copy xA xF, .const u5 1, .bin .add xF xF u5, .bin .add xF xF u3] ++
      (m64Code ++ varLenCode (o + 14)))))
    (hs : s slot = acc) (hfF : Fits w (acc + (1 + (leb (rawL % 2 ^ 64)).length + rawL)))
    (hJ : JSt E s bs c) (hF : c.data.regs xF = rawL) :
    JDT E o 23 c (JRF E s bs (acc + (1 + (leb (rawL % 2 ^ 64)).length + rawL))) 90 := by
  refine jAt_rdScr slot u3 hb (by decide) hJ fun hb1 c1 hJ1 hu3 hr1 => ?_
  have hF1 : c1.data.regs xF = rawL := (hr1 xF (by decide) (by decide)).trans hF
  have hu3' : c1.data.regs u3 = acc := hu3.trans hs
  obtain ⟨hb2, hb3⟩ := blkSplit (oB := o + 7) hb1 (by simp)
  refine jAt_sym 4 hb2 hJ1 (by csym_run) (by csym_eval [hu3', hF1]; jfits) (by trivial) fun _ hJ2 hr2 => ?_
  exact jMono (addM64VarLen_at (L := rawL) (acc := rawL + 1 + acc) (by simpa only [Nat.add_assoc] using hb3)
    (fits_mono hfF (by pm_omega)) hJ2 (by csym_reg hr2 [hF1]) (by csym_reg hr2 [hu3', hF1]))
    (fun _ ⟨hj, hF'⟩ => ⟨hj, by pm_omega⟩) rfl (by pm_omega)

private theorem addLenField_at (tag : BitVec 8) {o L T la tA acc : Nat} {src : List (BitVec 8)} {ldCode : RIs}
    (hb : BlockAt p o (ldCode ++ ([.const xE 0] ++ whenNeZero xA xE
      ([.const u5 1, .bin .add xF xF u5, .bin .add xF xF xA] ++ m64Code ++ varLenCode (o + la + 12)) (o + la + 1))))
    (hfF : Fits w (acc + (encBytesField tag src).length))
    (hLd : BlockAt p o ldCode → JDT E o la c (fun c1 => JSt E s bs c1 ∧ c1.data.regs xA = src.length ∧ c1.data.regs xF = acc) tA)
    (hla : ldCode.length = la := by simp) (hL : la + 22 = L := by pm_omega) (hT : tA + 86 ≤ T := by pm_omega) :
    JDT E o L c (JRF E s bs (acc + (encBytesField tag src).length)) T :=
  jSB hb hLd (fun hb2 _ ⟨hJ1, hA1, hF1⟩ =>
    jAt_whenZero xA xE _ hb2 (by decide) (by decide) hJ1 hA1 (by simp; pm_omega)
      (fun h0 _ hJ' hr' => ⟨hJ', by simpa [List.eq_nil_of_length_eq_zero h0, encBytesField] using (hr' xF (by decide)).trans hF1⟩)
      (fun hne hbB _ hJ' hA' hr' => by
        have hl : (encBytesField tag src).length = 1 + (leb (src.length % 2 ^ 64)).length + src.length := by
          cases src with | nil => exact absurd rfl hne | cons _ _ => simp [encBytesField, encBytesUncond]; pm_omega
        obtain ⟨hbP, hbM⟩ := blkSplit (oB := o + la + 5) (by simpa only [Nat.add_assoc, List.append_assoc] using hbB :
          BlockAt p (o + la + 2) ([.const u5 1, .bin .add xF xF u5, .bin .add xF xF xA] ++ (m64Code ++ varLenCode (o + la + 12)))) (by simp)
        have hF' := (hr' xF (by decide)).trans hF1
        refine jAt_sym 3 hbP hJ' (by csym_run) (by csym_eval [hA', hF']; rw [hl] at hfF; jfits) (by trivial) fun _ hJ2 hr2 => ?_
        exact jMono (addM64VarLen_at (L := src.length) (acc := acc + 1 + src.length)
          (by simpa only [Nat.add_assoc] using hbM) (fits_mono hfF (by pm_omega)) hJ2
          ((csym_reg_keep hr2 xA).trans hA') (by csym_reg hr2 [hA', hF']))
          (fun _ ⟨hj, hF2⟩ => ⟨hj, by pm_omega⟩) (by pm_omega) (by pm_omega))
      (by intro _ _ h; exact h) (by pm_omega) (by pm_omega)) hla (by pm_omega) (by pm_omega)

private theorem addBytesLen_at (tag : BitVec 8) {o ptr acc : Nat} {src : List (BitVec 8)}
    (hb : BlockAt p o (addBytesLen o)) (hsrc : BytesAt w E.hb0 E.hp E.m0 ptr src)
    (hfF : Fits w (acc + (encBytesField tag src).length)) (hJ : JSt E s bs c)
    (hu1 : c.data.regs u1 = ptr) (hF : c.data.regs xF = acc) :
    JDT E o 27 c (JRF E s bs (acc + (encBytesField tag src).length)) 100 :=
  addLenField_at (tA := 5) tag (by unfold addBytesLen at hb; simpa only [List.append_assoc] using hb) hfF
    fun hb1 => jMono (lenBlob_at hb1 hsrc hJ hu1) (fun _ ⟨hj, ha, hf⟩ => ⟨hj, ha, hf.trans hF⟩)

private theorem calcPrevLen_at {o p2 : Nat} {tail : List (BitVec 8)} {entries : List PrevEntry}
    (hb : BlockAt p o calcPrevLen) (hp2 : p2 + 1 < E.hp)
    (hent : ListAt (PrevEntryAt w E.hb0 E.hp E.m0) w E.hp E.m0 (E.m0 p2) entries)
    (htail : BytesAt w E.hb0 E.hp E.m0 (E.m0 (p2 + 1)) tail) (hfPv : Fits w (36 * entries.length + 35))
    (hJ : JSt E s bs c) (hu1 : c.data.regs u1 = p2) :
    JDT E o 16 c (fun c' => JSt E s bs c' ∧ c'.data.regs xA = (encPrev entries tail).length ∧ c'.data.regs xF = c.data.regs xF) 16 := by
  obtain ⟨hpL, hmL, _, _⟩ := hent
  obtain ⟨hblob, hfS⟩ := htail; obtain ⟨hLv, _, hhi⟩ := blob_facts (by have := E.hw; pm_omega) hblob
  have hptr : E.m0 (p2 + 1) < E.hp := by have := Nat.zero_le (9 * tail.length / w); pm_omega
  have hdiv : (9 * tail.length + 1 - 1) / 9 = tail.length := by pm_omega
  have hm1 := joinSt_mem_lt hJ (by pm_omega : p2 < E.hp); have hm2 := joinSt_mem_lt hJ (by pm_omega : E.m0 p2 < E.hp)
  have hm3 := joinSt_mem_lt hJ hp2; have hm4 := joinSt_mem_lt hJ hptr
  exact jAt_sym_end hb hJ (by dsimp only [calcPrevLen, step1, lenBlob]; csym_run)
    (by csym_eval [hu1, hm1, hm2, hm3, hm4, hmL, hLv, hdiv]; jfits) (by csym_eval [hu1, hm1, hm3]; jtch)
    fun _ hJ' hr' => ⟨hJ', by csym_reg hr' [hu1, hm1, hm2, hm3, hm4, hmL, hLv, hdiv]; rw [encPrev_length]; pm_omega, csym_reg_keep hr' xF⟩

private theorem addPrevLen_at {o p2 acc : Nat} {tail : List (BitVec 8)} {entries : List PrevEntry}
    (hb : BlockAt p o (addPrevLen o)) (hp2 : p2 + 1 < E.hp)
    (hent : ListAt (PrevEntryAt w E.hb0 E.hp E.m0) w E.hp E.m0 (E.m0 p2) entries)
    (htail : BytesAt w E.hb0 E.hp E.m0 (E.m0 (p2 + 1)) tail) (hfPv : Fits w (36 * entries.length + 35))
    (hfF : Fits w (acc + (encBytesField 0x1a#8 (encPrev entries tail)).length))
    (hJ : JSt E s bs c) (hu1 : c.data.regs u1 = p2) (hF : c.data.regs xF = acc) :
    JDT E o 38 c (JRF E s bs (acc + (encBytesField 0x1a#8 (encPrev entries tail)).length)) 110 :=
  addLenField_at (tA := 16) 0x1a#8 (by unfold addPrevLen at hb; simpa only [List.append_assoc] using hb) hfF
    fun hb1 => jMono (calcPrevLen_at hb1 hp2 hent htail hfPv hJ hu1) (fun _ ⟨hj, ha, hf⟩ => ⟨hj, ha, hf.trans hF⟩)

private theorem paramsRawLen_at {o pP : Nat} {pm : ParamsData} (hb : BlockAt p o (paramsRawLen o))
    (hpm : ParamsAt E.hp E.m0 pP pm) (hJ : JSt E s bs c) (hu1 : c.data.regs u1 = pP) :
    JDT E o 53 c (JRS E 11 s bs (encParamsRaw pm).length) 140 := by
  obtain ⟨hpP, hu1_pm, hu2_pm⟩ := hpm; have hpm_le := encParamsRaw_len_le hu1_pm.2.1 hu2_pm.2.1
  unfold paramsRawLen at hb; simp only [List.append_assoc] at hb
  refine jAt_wrInit0 slotTmp hb (by pm_omega) hJ hu1 fun hb _ hJ2 hu1_2 hF2 => ?_
  jsb hb, (fun hb => addU32Len_at 0x08#8 hb hu1_pm (fits_64 E.hw (by have := encU32Field_len_le 0x08#8 hu1_pm.2.1; pm_omega)) hJ2 hu1_2 hF2) => hbR1 ⟨hJ3, hF3⟩
  jne slotTmp, 1, 0, (o + 32), hbR1, (Function.update_self ..), [], hJ3 => hb hJ5 hu1_5 hF5
  exact jMono (addU32Len_at 0x10#8 (acc := (encU32Field 0x08#8 pm.1).length) hb hu2_pm
    (fits_64 E.hw (by unfold encParamsRaw at hpm_le; rw [List.length_append] at hpm_le; pm_omega)) hJ5 hu1_5 (hF5.trans (by simpa using hF3)))
    (fun _ ⟨hj, hF'⟩ => ⟨_, jk_u s slotTmp pP, hj, by simpa [encParamsRaw] using hF'⟩) rfl (by pm_omega)

private theorem addOptParamsLen_at (tag : BitVec 8) {o pOpt acc : Nat} {cp? : Option ParamsData}
    (hb : BlockAt p o (addOptParamsLen o)) (hcp : OptAt (ParamsAt E.hp E.m0) E.hp E.m0 pOpt cp?)
    (hfF : Fits w (acc + (encOptParams tag cp?).length)) (hJ : JSt E s bs c)
    (hu1 : c.data.regs u1 = pOpt) (hF : c.data.regs xF = acc) :
    JDT E o 66 c (JRS E 8 s bs (acc + (encOptParams tag cp?).length)) 160 :=
  jAt_opt _ hb hcp hJ hu1 (by simp)
    (fun h _ hJ' hF' => ⟨s, fun _ _ => rfl, hJ', by simpa [h, encOptParams] using hF'.trans hF⟩)
    (fun pm hpm_eq hp_lt hpm hbB _ hJ0 hu1_0 hF0 => by
      have hlen_eq := encOptParams_len_eq tag hpm.2.1.2.1 hpm.2.2.2.1; simp only [List.append_assoc] at hbB
      refine jAt_wrScr slotDirPtr xF hbB (by decide) hJ0 fun hb _ hJ1 hr1 => ?_
      refine jAt_step0 hb hp_lt (by rwa [hF0.trans hF] at hJ1) ((hr1 u1 (by decide)).trans hu1_0) fun hb _ hJ2 hu1_2 _ => ?_
      jsb hb, (fun hbP => paramsRawLen_at hbP hpm hJ2 hu1_2) => hbR2 ⟨s2, hk2, hJ3, hF3⟩
      refine jAt_rdScr slotDirPtr u3 hbR2 (by decide) hJ3 fun hb c4 hJ4 hu3_4 hr4 => ?_
      have hF4 : c4.data.regs xF = (encParamsRaw pm).length := (hr4 xF (by decide) (by decide)).trans hF3
      have hu3' : c4.data.regs u3 = acc := by rw [hu3_4, hk2 slotDirPtr (by decide)]; simp
      exact jAt_sym_end hb hJ4 (by csym_run) (by csym_eval [hu3', hF4]; rw [hpm_eq, hlen_eq] at hfF; jfits) (by trivial)
        fun _ hJ' hr' => ⟨s2, jk_step (jk_u s slotDirPtr acc) hk2, hJ', by csym_reg hr' [hu3', hF4]; rw [hpm_eq, hlen_eq]; pm_omega⟩)

private theorem dirRawLen_at {o pDir : Nat} {d : DirData} (hb : BlockAt p o (dirRawLen o))
    (hd : DirAt w E.hb0 E.hp E.m0 pDir d) (hfD : Fits w (dirExtra d)) (hJ : JSt E s bs c) (hu1 : c.data.regs u1 = pDir) :
    JDT E o 107 c (JRF E (Function.update s slotDirPtr pDir) bs (encDirRaw d).length) 320 := by
  have hd_le := encDirRaw_len_le hd; obtain ⟨p1, p2, hp0, hp1, hp2, hm1, hm2, huCtr, hNext, hEnt, hTail⟩ := hd
  unfold dirRawLen at hb; simp only [List.append_assoc] at hb
  let L1 := (encU32Field 0x08#8 d.1).length; let L2 := L1 + (encBytesField 0x12#8 d.2.1).length
  have hraw : (encDirRaw d).length = L2 + (encBytesField 0x1a#8 (encPrev d.2.2.1 d.2.2.2)).length := by simp [encDirRaw, L2, L1, Nat.add_assoc]
  refine jAt_wrInit0 slotDirPtr hb (by pm_omega) hJ hu1 fun hb _ hJ2 hu1_2 hF2 => ?_
  jsb hb, (fun hb1 => addU32Len_at 0x08#8 hb1 huCtr (fits_mono hfD (by pm_omega)) hJ2 hu1_2 hF2) => hbR1 ⟨hJ3, hF3⟩
  jnb slotDirPtr, 1, 1, (o + 33), hbR1, (Function.update_self ..), [hm1], hJ3 :
    (fun hb2 _ hJ hu1 hF => addBytesLen_at 0x12#8 (acc := L1) hb2 hNext (fits_mono hfD (by pm_omega)) hJ hu1 (hF.trans (by simpa [L1] using hF3))) => hbR2 ⟨hJ7, hF7⟩
  jne slotDirPtr, 2, 0, (o + 69), hbR2, (Function.update_self ..), [hm1, hm2], hJ7 => hb hJ10 hu1_10 hF10
  exact jMono (addPrevLen_at (acc := L2) hb hp2 hEnt hTail (fits_mono hfD (by simp only [dirExtra]; pm_omega))
    (fits_mono hfD (by pm_omega)) hJ10 hu1_10 (hF10.trans hF7)) (fun _ ⟨hj, hF'⟩ => ⟨hj, by rwa [hraw]⟩) rfl (by pm_omega)

private theorem addOptDirLen_at (tag : BitVec 8) {o pOpt acc : Nat} {d? : Option DirData}
    (hb : BlockAt p o (addOptDirLen o)) (hd : OptAt (DirAt w E.hb0 E.hp E.m0) E.hp E.m0 pOpt d?)
    (hfD : Fits w (optDirExtra d?)) (hfF : Fits w (acc + (encOptDir tag d?).length))
    (hJ : JSt E s bs c) (hu1 : c.data.regs u1 = pOpt) (hF : c.data.regs xF = acc) :
    JDT E o 137 c (JRS E 8 s bs (acc + (encOptDir tag d?).length)) 420 :=
  jAt_opt _ hb hd hJ hu1 (by simp)
    (fun h _ hJ' hF' => ⟨s, fun _ _ => rfl, hJ', by simpa [h, encOptDir] using hF'.trans hF⟩)
    (fun d hd_eq hp_lt hDir hbB _ hJ0 hu1_0 hF0 => by
      have hlen_eq : (encOptDir tag (some d)).length = 1 + (leb ((encDirRaw d).length % 2 ^ 64)).length + (encDirRaw d).length := by
        simp [encOptDir, encSubMsg]; pm_omega
      simp only [List.append_assoc] at hbB
      refine jAt_wrScr slotTmp xF hbB (by decide) hJ0 fun hb _ hJ1 hr1 => ?_
      refine jAt_step0 hb hp_lt (by rwa [hF0.trans hF] at hJ1) ((hr1 u1 (by decide)).trans hu1_0) fun hb _ hJ2 hu1_2 _ => ?_
      jsb hb, (fun hbD => dirRawLen_at hbD hDir (by simpa [hd_eq, optDirExtra] using hfD) hJ2 hu1_2) => hbSub ⟨hJ3, hF3⟩
      exact jMono (addSubLenFromScr_at slotTmp (acc := acc) (by simpa only [List.append_assoc, Nat.add_assoc] using hbSub)
        (by simp [slotDirPtr, slotTmp]) (by rw [hd_eq, hlen_eq] at hfF; exact hfF) hJ3 hF3)
        (fun _ ⟨hj, hF'⟩ => ⟨_, jk_upd (jk_u s slotTmp acc) slotDirPtr _, hj, by rw [hd_eq, hlen_eq]; exact hF'⟩) rfl (by pm_omega))

private theorem linkRawLen_at {o pLk : Nat} {lk : LinkData} (hb : BlockAt p o (linkRawLen o))
    (hlk : LinkAt w E.hb0 E.hp E.m0 pLk lk) (hfLk : Fits w (linkExtra lk)) (hJ : JSt E s bs c) (hu1 : c.data.regs u1 = pLk) :
    JDT E o 285 c (fun c' => ∃ s', JKeep 7 s s' ∧ s' slotLinkPtr = pLk ∧ JSt E s' bs c' ∧ c'.data.regs xF = (encLinkRaw lk).length) 860 := by
  have hlk_le := (encLinkRaw_len_le hlk).2; obtain ⟨hpLk, hs1_opt, hs2_opt⟩ := hlk
  unfold linkRawLen at hb; simp only [List.append_assoc] at hb; let L1 := (encOptDir 0x0a#8 lk.1).length
  refine jAt_wrInit0 slotLinkPtr hb (by pm_omega) hJ hu1 fun hb _ hJ2 hu1_2 hF2 => ?_
  jsb hb, (fun hb1 => addOptDirLen_at 0x0a#8 hb1 hs1_opt (fits_mono hfLk (by simp only [linkExtra]; pm_omega))
    (fits_mono hfLk (by simp only [encLinkRaw, List.length_append] at hlk_le; pm_omega)) hJ2 hu1_2 hF2) => hbR ⟨s2, hk2, hJ3, hF3⟩
  have hs2 : s2 slotLinkPtr = pLk := by rw [hk2 slotLinkPtr (by decide)]; simp
  jne slotLinkPtr, 1, 0, (o + 148), hbR, hs2, [], hJ3 => hb hJ5 hu1_5 hF5
  exact jMono (addOptDirLen_at 0x12#8 (acc := L1) hb hs2_opt (fits_mono hfLk (by simp only [linkExtra]; pm_omega))
    (fits_mono hfLk (by simp only [encLinkRaw, List.length_append] at hlk_le; pm_omega)) hJ5 hu1_5 (hF5.trans (by simpa [L1] using hF3)))
    (fun _ ⟨s3, hk3, hj, hF'⟩ => ⟨s3, jk_step (jk_step (jk_u s slotLinkPtr pLk) hk2) hk3,
      by rw [hk3 slotLinkPtr (by decide), hs2], hj, by simpa [encLinkRaw, L1] using hF'⟩) rfl (by pm_omega)

private theorem jAt_listInit (slotRem slotCell : Fin 12) {o L T pL N : Nat} {rest : RIs} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (([.load xS u1] ++ (wrScr slotRem xS ++ (step1 ++ (wrScr slotCell u1 ++ [.const xE 0])))) ++ rest))
    (hpL : pL + 1 < E.hp) (hmL : E.m0 pL = N) (hJ : JSt E s bs c) (hu1 : c.data.regs u1 = pL)
    (hCont : BlockAt p (o + 11) rest → ∀ c1,
      JSt E (Function.update (Function.update s slotRem N) slotCell (E.m0 (pL + 1))) bs c1 →
      c1.data.regs xS = N → c1.data.regs xE = 0 → JDT E (o + 11) (L - 11) c1 Post (T - 11))
    (hL : 11 ≤ L := by pm_omega) (hT : 11 ≤ T := by pm_omega) : JDT E o L c Post T := by
  have hsR : E.hp + 12 - (12 - slotRem.val) = E.hp + slotRem.val := by have := slotRem.isLt; pm_omega
  have hsC : E.hp + 12 - (12 - slotCell.val) = E.hp + slotCell.val := by have := slotCell.isLt; pm_omega
  have hm0 := joinSt_mem_lt hJ (by pm_omega : pL < E.hp)
  obtain ⟨hb1, hbR⟩ := blkSplit (oB := o + 4) (by simpa only [List.append_assoc] using hb :
    BlockAt p o (([.load xS u1] ++ wrScr slotRem xS) ++ ((step1 ++ (wrScr slotCell u1 ++ [.const xE 0])) ++ rest))) (by simp)
  obtain ⟨hb2, hb3⟩ := blkSplit (oB := o + 11) hbR (by simp)
  refine detTAt_csym 4 hb1 (by dsimp only [wrScr]; csym_run)
    (by csym_eval [hJ.2.2.1, hu1, hsR]; have := slotRem.isLt; jfits)
    (by csym_eval [hJ.2.2.1, hu1, hsR]; have := slotRem.isLt; jtch) (fun c1 hq1 hr1 hm1 => ?_) rfl rfl (by pm_omega) (by pm_omega)
  have hJ1 := joinSt_upd_csym hJ hq1 hr1 (by csym_eval [hJ.2.2.1, hu1, hsR, hm0, hmL] at hm1; exact hm1)
  have hu1_1 : c1.data.regs u1 = pL := (csym_reg_keep hr1 u1).trans hu1
  have hS1 : c1.data.regs xS = N := by csym_reg hr1 [hu1, hm0, hmL]
  have hm1' := joinSt_mem_lt hJ1 hpL
  refine detTAt_csym 7 hb2 (by dsimp only [step1, wrScr]; csym_run)
    (by csym_eval [hJ1.2.2.1, hu1_1, hsC]; have := slotCell.isLt; jfits)
    (by csym_eval [hJ1.2.2.1, hu1_1, hsC]; have := slotCell.isLt; jtch) (fun c2 hq2 hr2 hm2 => ?_) rfl rfl (by pm_omega) (by pm_omega)
  exact detTAt_reidx (hCont hb3 c2
    (joinSt_upd_csym hJ1 hq2 hr2 (by csym_eval [hJ1.2.2.1, hu1_1, hsC, hm1'] at hm2; exact hm2))
    ((csym_reg_keep hr2 xS).trans hS1) (by csym_reg hr2 [])) (by pm_omega) (by pm_omega) (by pm_omega)

private def listPopCode (slotCell slotRem : Fin 12) : RIs :=
  rdScr slotCell u1 ++ ([.load u2 u1] ++ (step1 ++ (wrScr slotCell u1 ++
    (rdScr slotRem u3 ++ ([.const u5 1, .bin .sub u3 u3 u5] ++ wrScr slotRem u3)))))

private theorem jAt_listPop (slotCell slotRem : Fin 12) (hne : slotCell ≠ slotRem)
    {o L T cell k : Nat} {rest : RIs} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (listPopCode slotCell slotRem ++ rest))
    (hcell : cell + 1 < E.hp) (hfk : Fits w (k + 1)) (hs_cell : s slotCell = cell)
    (hs_rem : s slotRem = k + 1) (hJ : JSt E s bs c)
    (hCont : BlockAt p (o + 18) rest → ∀ c1,
      JSt E (Function.update (Function.update s slotCell (E.m0 (cell + 1))) slotRem k) bs c1 →
      c1.data.regs u2 = E.m0 cell → JDT E (o + 18) (L - 18) c1 Post (T - 18))
    (hL : 18 ≤ L := by pm_omega) (hT : 18 ≤ T := by pm_omega) : JDT E o L c Post T := by
  have hsC : E.hp + 12 - (12 - slotCell.val) = E.hp + slotCell.val := by have := slotCell.isLt; pm_omega
  have hsR : E.hp + 12 - (12 - slotRem.val) = E.hp + slotRem.val := by have := slotRem.isLt; pm_omega
  have hmS_c := (joinSt_mem_slot hJ slotCell).trans hs_cell
  have hm0 := joinSt_mem_lt hJ (by pm_omega : cell < E.hp); have hm1 := joinSt_mem_lt hJ hcell
  obtain ⟨hb1, hbR⟩ := blkSplit (oB := o + 10) (by unfold listPopCode at hb; simpa only [List.append_assoc] using hb :
    BlockAt p o ((rdScr slotCell u1 ++ ([.load u2 u1] ++ (step1 ++ wrScr slotCell u1))) ++
      ((rdScr slotRem u3 ++ ([.const u5 1, .bin .sub u3 u3 u5] ++ wrScr slotRem u3)) ++ rest))) (by simp)
  obtain ⟨hb2, hb3⟩ := blkSplit (oB := o + 18) hbR (by simp)
  refine detTAt_csym 10 hb1 (by dsimp only [rdScr, wrScr, step1]; csym_run)
    (by csym_eval [hJ.2.2.1, hsC, hmS_c]; have := slotCell.isLt; jfits)
    (by csym_eval [hJ.2.2.1, hsC, hmS_c]; have := slotCell.isLt; jtch) (fun c1 hq1 hr1 hm1' => ?_) rfl rfl (by pm_omega) (by pm_omega)
  have hJ1 := joinSt_upd_csym hJ hq1 hr1 (by csym_eval [hJ.2.2.1, hsC, hmS_c, hm1] at hm1'; exact hm1')
  have hu2_1 : c1.data.regs u2 = E.m0 cell := by csym_reg hr1 [hJ.2.2.1, hsC, hmS_c, hm0]
  have hmS_r : c1.data.mem (E.hp + slotRem.val) = k + 1 := by
    rw [joinSt_mem_slot hJ1 slotRem, Function.update_of_ne hne.symm, hs_rem]
  refine detTAt_csym 8 hb2 (by dsimp only [rdScr, wrScr]; csym_run)
    (by csym_eval [hJ1.2.2.1, hsR, hmS_r]; have := slotRem.isLt; jfits)
    (by csym_eval [hJ1.2.2.1, hsR]; have := slotRem.isLt; jtch) (fun c2 hq2 hr2 hm2 => ?_) rfl rfl (by pm_omega) (by pm_omega)
  exact detTAt_reidx (hCont hb3 c2
    (joinSt_upd_csym hJ1 hq2 hr2 (by csym_eval [hJ1.2.2.1, hsR, hmS_r] at hm2; rw [hm2, Nat.add_sub_cancel]))
    ((csym_reg_keep hr2 u2).trans hu2_1)) (by pm_omega) (by pm_omega) (by pm_omega)

private theorem jAt_listWhile {α : Type} {Elem : Nat → α → Prop} (slotCell slotRem : Fin 12)
    (hne : slotCell ≠ slotRem) (keepK : Nat) {o bodyLen T pL : Nat} {xs : List α} {s0 sInit : Fin 12 → Nat}
    (bsOf : Nat → List (BitVec 8)) (Extra : (Fin 12 → Nat) → Nat → Prop) (cost stepT : Nat → Nat) (body mid : RIs)
    (hb : BlockAt p o (([.load xS u1] ++ (wrScr slotRem xS ++ (step1 ++ (wrScr slotCell u1 ++ [.const xE 0])))) ++
      (.branch (.eq xS xE) (o + 11 + bodyLen + 2) :: (body ++ [.jump (o + 11)]))))
    (hbody_eq : body = listPopCode slotCell slotRem ++ (mid ++ (rdScr slotRem xS ++ [.const xE 0])))
    (hlst : ListAt Elem w E.hp E.m0 pL xs) (hk0 : JKeep keepK s0 sInit)
    (hEx0 : Extra (Function.update (Function.update sInit slotRem xs.length) slotCell (E.m0 (pL + 1))) 0)
    (hJ : JSt E sInit (bsOf 0) c) (hu1 : c.data.regs u1 = pL) (hc0 : 1 ≤ cost 0)
    (hcStep : ∀ k, 0 < k → k ≤ xs.length → stepT (xs.length - k) + cost (k - 1) + 2 ≤ cost k) (hcN : 11 + cost xs.length ≤ T)
    (hStep : ∀ d (hd : d < xs.length),
      let cell := cellPtr E.m0 (E.m0 (pL + 1)) d; let k := xs.length - d
      Elem (E.m0 cell) xs[d] → ∀ s, JKeep keepK s0 s → s slotRem = k → s slotCell = cell → Extra s d →
      let s1 := Function.update (Function.update s slotCell (E.m0 (cell + 1))) slotRem (k - 1)
      JKeep keepK s0 s1 → s1 slotRem = k - 1 → s1 slotCell = cellPtr E.m0 (E.m0 (pL + 1)) (d + 1) →
      BlockAt p (o + 30) mid → ∀ c1, JSt E s1 (bsOf d) c1 → c1.data.regs u2 = E.m0 cell →
      JDT E (o + 30) (bodyLen - 22) c1 (fun c2 => ∃ s', JKeep keepK s0 s' ∧ s' slotRem = k - 1 ∧
        s' slotCell = cellPtr E.m0 (E.m0 (pL + 1)) (d + 1) ∧ Extra s' (d + 1) ∧ JSt E s' (bsOf (d + 1)) c2) (stepT d - 22))
    (hkCell : keepK ≤ slotCell.val := by decide) (hkRem : keepK ≤ slotRem.val := by decide)
    (hblen : body.length = bodyLen := by simp) (hmlen : mid.length = bodyLen - 22 := by simp)
    (hStepT : ∀ d, d < xs.length → 22 ≤ stepT d := by intro _ _; pm_omega) :
    JDT E o (11 + bodyLen + 2) c (fun c' => ∃ s', JKeep keepK s0 s' ∧ Extra s' xs.length ∧ JSt E s' (bsOf xs.length) c') T := by
  obtain ⟨hpL, hmL, hfN, hcells⟩ := hlst
  refine jAt_listInit slotRem slotCell hb hpL hmL hJ hu1 (fun hbW c1 hJ1 hS1 hE1 => ?_) (by pm_omega) (by pm_omega)
  obtain ⟨hbr, hbody, hjmp⟩ := loopParts bodyLen hbW hblen
  have hblen22 : 22 ≤ bodyLen := by have := congrArg List.length hbody_eq; unfold listPopCode at this; simp at this; pm_omega
  let Inv (k : Nat) (c' : RAMCfg numRegs) : Prop :=
    ∃ s, JSt E s (bsOf (xs.length - k)) c' ∧ JKeep keepK s0 s ∧ k ≤ xs.length ∧
      s slotRem = k ∧ s slotCell = cellPtr E.m0 (E.m0 (pL + 1)) (xs.length - k) ∧ Extra s (xs.length - k) ∧
      c'.data.regs xS = k ∧ c'.data.regs xE = 0
  let cost' (k : Nat) : Nat := if k ≤ xs.length then cost k else cost xs.length + 2 * (k - xs.length)
  have hI0 : Inv xs.length c1 := ⟨_, by simpa using hJ1, jk_upd (jk_upd hk0 slotRem _ hkRem) slotCell _ hkCell,
    le_rfl, by simp [Function.update_of_ne hne.symm], by simp [cellPtr], by simpa using hEx0, hS1, hE1⟩
  refine detTAt_while (.eq xS xE) Inv (fun k => k) cost' hbr hjmp
    (fun _ _ _ ⟨s, hj, h1, h2, h3, h4, h5, hS, hE⟩ => ⟨s, outSt_goto _ _ hj, h1, h2, h3, h4, h5, hS, hE⟩) xs.length hI0
    (fun k hk => ⟨by subst hk; dsimp only [cost']; simp [hc0], fun _ _ ⟨_, _, _, _, _, _, _, hS, hE⟩ => by subst hk; simp [condHolds, hS, hE]⟩)
    (fun k hk => ⟨fun _ _ ⟨_, _, _, _, _, _, _, hS, hE⟩ => by simp [condHolds, hS, hE, show k ≠ 0 by pm_omega],
      k - 1, if k ≤ xs.length then stepT (xs.length - k) else 0, by pm_omega, by
        dsimp only [cost']; split_ifs with h1 h2
        · have := hcStep k hk h1; pm_omega
        · pm_omega
        · rw [show k - 1 = xs.length by pm_omega]; pm_omega
        · pm_omega,
      fun c' ⟨s, hJc, hk_s, hkle, hs_rem, hs_cell, hEx, _, _⟩ => ?_⟩)
    (fun k_end _ hk_end ⟨s', hj', hk', _, _, _, hEx', _⟩ => by
      subst hk_end; exact detTAt_reidx (detTAt_done (spec := spec) (T := 0) (B := E.B)
        ⟨s', hk', by simpa using hEx', by simpa using hj'⟩) rfl (by pm_omega) (Nat.zero_le _))
    (by pm_omega) (by dsimp only [cost']; simp only [le_rfl, ↓reduceIte]; pm_omega)
  simp only [hkle, ↓reduceIte]; let d := xs.length - k; have hd_lt : d < xs.length := by pm_omega
  have hd1 : d + 1 = xs.length - (k - 1) := by pm_omega
  obtain ⟨hcell_lt, hElem⟩ := hcells d hd_lt; let cell := cellPtr E.m0 (E.m0 (pL + 1)) d; have hstep22 := hStepT d hd_lt
  refine jAt_listPop slotCell slotRem hne (hbody_eq ▸ hbody) hcell_lt (fits_mono hfN (by pm_omega))
    hs_cell (by pm_omega : s slotRem = (xs.length - d - 1) + 1) hJc (fun hbRest c2 hJ2 hu2_2 => ?_) (by pm_omega)
    (by dsimp only [d] at hstep22; pm_omega)
  let s1 := Function.update (Function.update s slotCell (E.m0 (cell + 1))) slotRem (xs.length - d - 1)
  have hk1 : JKeep keepK s0 s1 := jk_upd (jk_upd hk_s slotCell _ hkCell) slotRem _ hkRem
  have hs1_cell : s1 slotCell = cellPtr E.m0 (E.m0 (pL + 1)) (d + 1) := by
    dsimp only [s1]; rw [Function.update_of_ne hne, Function.update_self, cellPtr_succ_right]
  refine jSB hbRest (fun hbMid => detTAt_reidx (hStep d hd_lt hElem s hk_s (by pm_omega) hs_cell hEx hk1 (by simp) hs1_cell
      (by simpa only [show o + 11 + 1 + 18 = o + 30 by pm_omega] using hbMid) c2 hJ2 hu2_2) (by pm_omega) rfl le_rfl)
    (fun hbRel _ ⟨s', hk', hs'_rem, hs'_cell, hEx', hJ3⟩ =>
      jAt_rdScr slotRem xS hbRel (by decide) hJ3 (fun hb2 _ hJ4 hS4 _ =>
        jAt_sym_end hb2 hJ4 (by csym_run) (by csym_eval []; exact fits_64 E.hw (by decide)) (by trivial)
          (fun _ hJ5 hr5 => ⟨s', by rwa [← hd1], hk', by pm_omega, by rw [hs'_rem]; pm_omega, by rwa [← hd1], by rwa [← hd1],
            (csym_reg_keep hr5 xS).trans (hS4.trans (by rw [hs'_rem]; pm_omega)), by csym_reg hr5 []⟩) (by rfl) (by change 1 = bodyLen - 18 - (bodyLen - 22) - 3; pm_omega) rfl
          (by dsimp only [d] at hstep22 ⊢; pm_omega)) (by pm_omega) (by dsimp only [d] at hstep22 ⊢; pm_omega))
    hmlen (by pm_omega) (by dsimp only [d] at hstep22 ⊢; pm_omega)

private theorem linksLenLoop_at {o pLks acc : Nat} {s0 : Fin 12 → Nat} {lks : List LinkData}
    (hb : BlockAt p o (linksLenLoop o)) (hlks : ListAt (LinkAt w E.hb0 E.hp E.m0) w E.hp E.m0 pLks lks)
    (hfLks : ∀ j (hj : j < lks.length), Fits w (linkExtra lks[j])) (hfF : Fits w (acc + (encLinks lks).length))
    (hJ : JSt E s0 bs c) (hu1 : c.data.regs u1 = pLks) (hF : c.data.regs xF = acc) :
    JDT E o 353 c (JRS E 4 s0 bs (acc + (encLinks lks).length)) (1000 * lks.length + 30) := by
  have hb' : BlockAt p o (wrScr slotChAcc xF ++
      ((([.load xS u1] ++ (wrScr slotLinkRem xS ++ (step1 ++ (wrScr slotLinkCell u1 ++ [.const xE 0])))) ++
      linksLenWhile (o + 14)) ++ rdScr slotChAcc xF)) := by
    unfold linksLenLoop linksLenInit at hb; simpa only [List.append_assoc] using hb
  refine jAt_wrScr slotChAcc xF hb' (by decide) hJ (fun hbR _ hJ1 hr1 => ?_) (by pm_omega) (by pm_omega)
  let oP := o + 14 + 1 + 304
  let mid : RIs := [.copy u1 u2] ++ (linkRawLen (o + 14 + 1 + 19) ++
    ((rdScr slotChAcc u3 ++ ([.copy xA xF, .const u5 1, .bin .add xF xF u5, .bin .add xF xF u3] ++
      (m64Code ++ varLenCode (oP + 14)))) ++ wrScr slotChAcc xF))
  refine jSB hbR (fun hbLoop => jAt_listWhile (o := o + 3) (bodyLen := 334) (T := 1000 * lks.length + 20)
      (sInit := Function.update s0 slotChAcc acc) slotLinkCell slotLinkRem (by decide) 4
      (fun _ => bs) (fun s d => s slotChAcc = acc + (encLinks (lks.take d)).length)
      (fun k => 982 * k + 1) (fun _ => 980) (linksLenBody (o + 14 + 1)) mid
      (by unfold linksLenWhile at hbLoop; simpa only [show o + 3 + 11 = o + 14 by pm_omega] using hbLoop)
      (by unfold linksLenBody linksLenStepPre linksLenStepPost listPopCode; dsimp only [mid, oP]; simp only [List.append_assoc])
      hlks (jk_u s0 slotChAcc acc) (by simp [encLinks, slotLinkCell, slotLinkRem, slotChAcc]) (by rwa [hF] at hJ1)
      ((hr1 u1 (by decide)).trans hu1) (by pm_omega) (fun _ _ _ => by pm_omega) (by pm_omega)
      (fun d hd hlk_d s _ _ _ hs_acc hk1 hs1_rem hs1_cell hbMid _ hJ2 hu2_2 => by
        let acc_d := acc + (encLinks (lks.take d)).length; let rawL := (encLinkRaw lks[d]).length
        have hacc_next : acc + (encLinks (lks.take (d + 1))).length = acc_d + (1 + (leb (rawL % 2 ^ 64)).length + rawL) := by
          rw [show encLinks (lks.take (d + 1)) = encLinks (lks.take d) ++ encSubMsg 0x1a#8 (encLinkRaw lks[d]) from
            take_succ_flatMap _ lks hd, List.length_append]
          simp only [acc_d, rawL, encSubMsg, List.length_append, List.length_singleton]; pm_omega
        have hsub_le := take_flatMap_len_le (fun lk => encSubMsg 0x1a#8 (encLinkRaw lk)) lks (d + 1)
        obtain ⟨hbCp, hbR1⟩ := blkSplit (oB := o + 14 + 1 + 19) hbMid (by simp)
        refine jAt_sym 1 hbCp hJ2 (by csym_run) (by trivial) (by trivial) fun _ hJ2' hr2' => ?_
        jsb hbR1, (fun hbLen => detTAt_reidx (linkRawLen_at hbLen hlk_d (hfLks d hd) hJ2' (by csym_reg hr2' [hu2_2])) (by pm_omega) rfl le_rfl) => hbPost ⟨s2, hk2, _, hJ3, hF3⟩
        jsb hbPost, (fun hpSub => detTAt_reidx (addSubLenFromScr_at slotChAcc (rawL := rawL) (acc := acc_d)
            (by simpa only [show o + 14 + 1 + 19 + 285 = oP by pm_omega] using hpSub)
            (by rw [hk2 slotChAcc (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hs_acc)
            (fits_mono hfF (by unfold encLinks at hacc_next ⊢; pm_omega)) hJ3 hF3) (by pm_omega) rfl le_rfl) => hpWr ⟨hJ4, hF4⟩
        refine jAt_wrScr slotChAcc xF (by rw [List.append_nil]; exact hpWr) (by decide) hJ4
          (fun _ _ hJ5 _ => detTAt_done ⟨Function.update s2 slotChAcc (acc + (encLinks (lks.take (d + 1))).length),
            jk_upd (jk_step hk1 hk2) slotChAcc _,
            by rw [Function.update_of_ne (by decide), hk2 slotLinkRem (by decide), hs1_rem],
            by rw [Function.update_of_ne (by decide), hk2 slotLinkCell (by decide), hs1_cell],
            by simp, by simpa [hacc_next, hF4] using hJ5⟩) (by pm_omega) (by pm_omega))
      (hmlen := by dsimp only [mid]; simp))
    (fun hbEnd _ ⟨s_end, hk_end, hAcc_end, hJ_end⟩ =>
      jAt_rdScr slotChAcc xF (by rw [List.append_nil]; exact hbEnd) (by decide) hJ_end
        (fun _ _ hJ_fin hF_fin _ => detTAt_done ⟨s_end, hk_end, hJ_fin, by simpa using hF_fin.trans hAcc_end⟩) (by pm_omega) (by pm_omega))
    (by simp) (by pm_omega) (by pm_omega)

private theorem vnRawLen_at {o pVn : Nat} {vn : VnData} (hb : BlockAt p o (vnRawLen o))
    (hvn : VnAt w E.hb0 E.hp E.m0 pVn vn) (hfVn : Fits w (vnExtra (some vn))) (hJ : JSt E s bs c) (hu1 : c.data.regs u1 = pVn) :
    JDT E o 189 c (fun c' => ∃ s', JKeep 3 s s' ∧ s' slotCur = pVn ∧ JSt E s' bs c' ∧ c'.data.regs xF = (encVnRaw vn).length) 500 := by
  obtain ⟨p1, p2, hp0, hp1, hp2, hm1, hm2, hAuth, hDir, hMin, hCp⟩ := hvn
  have hvn_le : (encVnRaw vn).length ≤ vn.1.length + 48 := by
    have := encBytesField_len_le 0x0a#8 vn.1; have := encI32Field_len_le 0x10#8 hDir.2.1; have := encI32Field_len_le 0x18#8 hMin.2.1
    have := encOptParams_len_le 0x22#8 vn.2.2.2 fun pm hp' => by rw [hp'] at hCp; exact ⟨hCp.2.2.2.1.2.1, hCp.2.2.2.2.2.1⟩
    simp only [encVnRaw, List.length_append] at *; pm_omega
  unfold vnRawLen at hb; simp only [List.append_assoc] at hb
  let L1 := (encBytesField 0x0a#8 vn.1).length; let L2 := L1 + (encI32Field 0x10#8 vn.2.1).length; let L3 := L2 + (encI32Field 0x18#8 vn.2.2.1).length
  have hraw : (encVnRaw vn).length = L3 + (encOptParams 0x22#8 vn.2.2.2).length := by simp [encVnRaw, L3, L2, L1, Nat.add_assoc]
  refine jAt_wrInit0 slotCur hb (by pm_omega) hJ hu1 fun hb _ hJ2 hu1_2 hF2 => ?_
  jsb hb, (fun hb1 => addBytesLen_at 0x0a#8 hb1 hAuth (fits_mono hfVn (by simp only [vnExtra]; pm_omega)) hJ2 hu1_2 hF2) => hbR1 ⟨hJ3, hF3⟩
  jnb slotCur, 1, 1, (o + 39), hbR1, (Function.update_self ..), [hm1], hJ3 :
    (fun hb2 _ hJ hu1 hF => addI32Len_at 0x10#8 (acc := L1) hb2 hDir (fits_mono hfVn (by simp only [vnExtra]; pm_omega)) hJ hu1 (hF.trans (by simpa [L1] using hF3))) => hbR2 ⟨hJ7, hF7⟩
  jnb slotCur, 2, 1, (o + 80), hbR2, (Function.update_self ..), [hm1, hm2], hJ7 :
    (fun hb3 _ hJ hu1 hF => addI32Len_at 0x18#8 (acc := L2) hb3 hMin (fits_mono hfVn (by simp only [vnExtra]; pm_omega)) hJ hu1 (hF.trans hF7)) => hbR3 ⟨hJ12, hF12⟩
  jne slotCur, 3, 0, (o + 123), hbR3, (Function.update_self ..), [hm1, hm2], hJ12 => hb hJ16 hu1_16 hF16
  exact jMono (addOptParamsLen_at 0x22#8 (acc := L3) hb hCp (fits_mono hfVn (by simp only [vnExtra]; pm_omega)) hJ16 hu1_16 (hF16.trans hF12))
    (fun _ ⟨s2, hk2, hj, hF'⟩ => ⟨s2, jk_step (jk_u s slotCur pVn) hk2, by rw [hk2 slotCur (by decide)]; simp, hj, by rwa [hraw]⟩) rfl (by pm_omega)

private theorem chRawLen_at {o pCh : Nat} {ch : ChainData} (hb : BlockAt p o (chRawLen o))
    (hch : ChainAt w E.hb0 E.hp E.m0 pCh ch) (hfCh : Fits w (chExtra (some ch))) (hJ : JSt E s bs c) (hu1 : c.data.regs u1 = pCh) :
    JDT E o 594 c (fun c' => ∃ s', JKeep 3 s s' ∧ s' slotCur = pCh ∧ JSt E s' bs c' ∧ c'.data.regs xF = (encChainRaw ch).length)
      (1000 * ch.2.2.1.length + 720) := by
  obtain ⟨p1, p2, p3, p4, hp0, hp1, hp2, hp3, hp4, hm1, hm2, hm3, hm4, hDir, hCe, hLks, hNr, hSe, hCp⟩ := hch
  have hlks_bnd := encLinks_len_le hLks
  have hch_le : 9 * (encChainRaw ch).length + 100 ≤ chExtra (some ch) := by
    have := encI32Field_len_le 0x08#8 hDir.2.1; have := encU64Field_len_le 0x10#8 hCe.2.1
    have := encBytesField_len_le 0x22#8 ch.2.2.2.1; have := encU64Field_len_le 0x28#8 hSe.2.1
    have := encOptParams_len_le 0x32#8 ch.2.2.2.2.2 fun pm hp' => by rw [hp'] at hCp; exact ⟨hCp.2.2.2.1.2.1, hCp.2.2.2.2.2.1⟩
    simp only [encChainRaw, List.length_append, chExtra] at *; pm_omega
  have hf_lks : ∀ j (hj : j < ch.2.2.1.length), Fits w (linkExtra ch.2.2.1[j]) := fun j hj =>
    fits_mono hfCh (by have := List.le_sum_of_mem (List.mem_map_of_mem (f := linkExtra) (List.getElem_mem hj)); simp only [chExtra]; pm_omega)
  unfold chRawLen at hb; simp only [List.append_assoc] at hb
  let L1 := (encI32Field 0x08#8 ch.1).length; let L2 := L1 + (encU64Field 0x10#8 ch.2.1).length
  let L3 := L2 + (encLinks ch.2.2.1).length; let L4 := L3 + (encBytesField 0x22#8 ch.2.2.2.1).length; let L5 := L4 + (encU64Field 0x28#8 ch.2.2.2.2.1).length
  have hraw : (encChainRaw ch).length = L5 + (encOptParams 0x32#8 ch.2.2.2.2.2).length := by simp [encChainRaw, L5, L4, L3, L2, L1, Nat.add_assoc]
  refine jAt_wrInit0 slotCur hb (by pm_omega) hJ hu1 fun hb _ hJ2 hu1_2 hF2 => ?_
  jsb hb, (fun hb1 => addI32Len_at 0x08#8 hb1 hDir (fits_mono hfCh (by pm_omega)) hJ2 hu1_2 hF2) => hbR1 ⟨hJ3, hF3⟩
  jnb slotCur, 1, 1, (o + 43), hbR1, (Function.update_self ..), [hm1], hJ3 :
    (fun hb2 _ hJ hu1 hF => addU64Len_at 0x10#8 (acc := L1) hb2 hCe (fits_mono hfCh (by pm_omega)) hJ hu1 (hF.trans (by simpa [L1] using hF3))) => hbR2 ⟨hJ7, hF7⟩
  jnb slotCur, 2, 1, (o + 77), hbR2, (Function.update_self ..), [hm1, hm2], hJ7 :
    (fun hb3 _ hJ hu1 hF => linksLenLoop_at (acc := L2) hb3 hLks hf_lks (fits_mono hfCh (by pm_omega)) hJ hu1 (hF.trans hF7)) => hbR3 ⟨s2, hk2, hJ12, hF12⟩
  have hs2 : s2 slotCur = pCh := by rw [hk2 slotCur (by decide)]; simp
  jnb slotCur, 3, 1, (o + 443), hbR3, hs2, [hm1, hm2, hm3], hJ12 :
    (fun hb4 _ hJ hu1 hF => addBytesLen_at 0x22#8 (acc := L3) hb4 hNr (fits_mono hfCh (by pm_omega)) hJ hu1 (hF.trans hF12)) => hbR4 ⟨hJ18, hF18⟩
  jnb slotCur, 4, 1, (o + 486), hbR4, hs2, [hm1, hm2, hm3, hm4], hJ18 :
    (fun hb5 _ hJ hu1 hF => addU64Len_at 0x28#8 (acc := L4) hb5 hSe (fits_mono hfCh (by pm_omega)) hJ hu1 (hF.trans hF18)) => hbR5 ⟨hJ25, hF25⟩
  jne slotCur, 5, 0, (o + 528), hbR5, hs2, [hm1, hm2, hm3, hm4], hJ25 => hb hJ31 hu1_31 hF31
  exact jMono (addOptParamsLen_at 0x32#8 (acc := L5) hb hCp (fits_mono hfCh (by pm_omega)) hJ31 hu1_31 (hF31.trans hF25))
    (fun _ ⟨s3, hk3, hj, hF'⟩ => ⟨s3, jk_step (jk_step (jk_u s slotCur pCh) hk2) hk3, by rw [hk3 slotCur (by decide), hs2], hj, by rwa [hraw]⟩) rfl (by pm_omega)

/-! ## 5b. Field and submessage emitters -/

private theorem jEmit1_at (b : BitVec 8) {o : Nat} (hb : BlockAt p o (emit1 b))
    (hr : JRoom E (bs.length + 1)) (hJ : JSt E s bs c) :
    JDT E o 24 c (fun c' => JSt E s (bs ++ [b]) c' ∧ c'.data.regs xA = c.data.regs xA) 24 :=
  have ⟨h1, h2, h3⟩ := jRoom_wr hr
  sTBe (emit1_detTB b o hb E.fp (E.hp + 12) E.B (mscr E.m0 E.hp s) E.q0 bs E.hw h1 h2 h3) hJ (fun _ h => h)

private theorem jEmitVar_at {oV n : Nat} (hb : BlockAt p oV (emitVar oV)) (hfn : Fits w n)
    (hr : JRoom E (bs.length + (leb n).length)) (hJ : JSt E s bs c) (hA : c.data.regs xA = n) :
    JDT E oV 32 c (JSt E s (bs ++ leb n)) (30 * (leb n).length + 3) := by
  obtain ⟨h1, h2, h3, h4⟩ := (leb_facts n).1; obtain ⟨r1, r2, r3⟩ := jRoom_out hr
  exact sTBe (emitVar_detTB oV hb E.fp (E.hp + 12) n E.B (mscr E.m0 E.hp s) E.q0 bs (leb n) E.hw hfn h1 h2 h3 h4 r1 r2 r3) ⟨hJ, hA⟩ (fun _ h => h)

private theorem jCopyAll_at {oC pSrc : Nat} {src : List (BitVec 8)} (hb : BlockAt p oC (copyAll oC))
    (hsrc : BytesAt w E.hb0 E.hp E.m0 pSrc src) (hr : JRoom E (bs.length + src.length)) (hJ : JSt E s bs c) (hu1 : c.data.regs u1 = pSrc) :
    JDT E oC 44 c (JSt E s (bs ++ src)) (38 * src.length + 7) :=
  have ⟨r1, r2, r3⟩ := jRoom_out hr
  sTBe (copyAll_detTB oC hb E.fp (E.hp + 12) E.hb0 pSrc E.B (mscr E.m0 E.hp s) E.q0 bs src E.hw
    (blobAt_mscr (by have := E.hw; pm_omega) hsrc.1) hsrc.2 r1 r2 r3) ⟨hJ, hu1⟩ (fun _ h => h)

private theorem emitTagVar_at (tag : BitVec 8) {o v : Nat} (hb : BlockAt p o (emit1 tag ++ emitVar (o + 24)))
    (hfv : Fits w v) (hr : JRoom E (bs.length + 1 + (leb v).length)) (hJ : JSt E s bs c) (hA : c.data.regs xA = v) :
    JDT E o 56 c (JSt E s (bs ++ ([tag] ++ leb v))) (30 * (leb v).length + 27) :=
  jSB hb (fun hb1 => jEmit1_at tag hb1 (by jr) hJ) fun hb2 _ ⟨hJ1, hA1⟩ =>
    jMono (jEmitVar_at hb2 hfv (by jr) hJ1 (hA1.trans hA)) (fun _ hj => by simpa only [List.append_assoc] using hj) rfl (by pm_omega)

private theorem emitSubHdr_at (tag : BitVec 8) {o L : Nat} (hb : BlockAt p o (emitSubHdr tag o))
    (hr : JRoom E (bs.length + 1 + (leb (L % 2 ^ 64)).length)) (hJ : JSt E s bs c) (hF : c.data.regs xF = L) :
    JDT E o 64 c (JSt E s (bs ++ ([tag] ++ leb (L % 2 ^ 64)))) 350 := by
  have hb' : BlockAt p o ([.copy xA xF] ++ (m64Code ++ (emit1 tag ++ emitVar (o + 32)))) := by
    unfold emitSubHdr at hb; simpa only [List.append_assoc] using hb
  obtain ⟨hb1, hbR⟩ := blkSplit (oB := o + 1) hb' (by simp)
  refine jAt_sym 1 hb1 hJ (by csym_run) (by trivial) (by trivial) fun _ hJ1 hr1 => ?_
  jsb hbR, (fun hb2 => m64_at (n := L) hb2 hJ1 (by csym_reg hr1 [hF])) => hb3 ⟨hJ2, hA2, _⟩
  have := leb_len_mod64 L
  exact jMono (emitTagVar_at tag (by simpa only [Nat.add_assoc] using hb3) (fits_64 E.hw (Nat.mod_lt _ (by decide))) hr hJ2 hA2) (fun _ h => h) rfl (by pm_omega)

private theorem emitScalarField_at (tag : BitVec 8) {o L T la tA u v : Nat} {fld : List (BitVec 8)} {ldCode body : RIs}
    (hb : BlockAt p o (ldCode ++ ([.const xE 0] ++ whenNeZero xA xE body (o + la + 1)))) (hlb : body.length = L - la - 3)
    (hLd : BlockAt p o ldCode → JDT E o la c (fun c1 => JSt E s bs c1 ∧ c1.data.regs xA = u) tA)
    (h0 : u = 0 → fld = []) (hne : u ≠ 0 → fld = [tag] ++ leb v)
    (hBody : u ≠ 0 → BlockAt p (o + la + 2) body → ∀ c1, JSt E s bs c1 → c1.data.regs xA = u →
      JDT E (o + la + 2) (L - la - 3) c1 (JSt E s (bs ++ ([tag] ++ leb v))) (T - tA - 3))
    (hla : ldCode.length = la := by simp) (hL : la + 3 ≤ L := by pm_omega) (hT : tA + 3 ≤ T := by pm_omega) :
    JDT E o L c (JSt E s (bs ++ fld)) T :=
  jSB hb hLd (fun hb2 _ ⟨hJ1, hA1⟩ =>
    jAt_whenZero xA xE body hb2 (by decide) (by decide) hJ1 hA1 (by pm_omega)
      (fun hu0 _ hJ' _ => by simpa [h0 hu0] using hJ')
      (fun hu0 hbB c2 hJ2 hA2 _ => jMono (hBody hu0 (by simpa only [Nat.add_assoc] using hbB) c2 hJ2 hA2)
        (fun _ hj => by rwa [hne hu0]) (by pm_omega) (by pm_omega))
      (fun _ _ hj => outSt_goto _ _ hj) (by pm_omega) (by pm_omega)) hla (by pm_omega) (by pm_omega)

private theorem emitU32Field_at (tag : BitVec 8) {o ptr u : Nat} (hb : BlockAt p o (emitU32Field tag o))
    (hu : U32At E.hp E.m0 ptr u) (hr : JRoom E (bs.length + (encU32Field tag u).length)) (hJ : JSt E s bs c) (hu1 : c.data.regs u1 = ptr) :
    JDT E o 66 c (JSt E s (bs ++ encU32Field tag u)) 200 :=
  emitScalarField_at (tA := 7) tag (v := u) (fld := encU32Field tag u) (by unfold emitU32Field at hb; simpa only [List.append_assoc] using hb)
    (by simp) (fun hb1 => jMono (loadU32_at hb1 hu hJ hu1) (fun _ ⟨hj, ha, _⟩ => ⟨hj, ha⟩))
    (fun h0 => by simp [encU32Field, h0]) (fun hne => by simp [encU32Field, hne])
    (fun hne hbB _ hJ' hA' => by
      have hl : (encU32Field tag u).length = 1 + (leb u).length := by simp [encU32Field, hne]; pm_omega
      have := leb_len_u32 hu.2.1
      exact jMono (emitTagVar_at tag (by simpa only [Nat.add_assoc] using hbB) (fits_64 E.hw (lt_trans hu.2.1 (by decide))) (by jr) hJ' hA') (fun _ h => h) rfl (by pm_omega))

private theorem emitI32Field_at (tag : BitVec 8) {o ptr u : Nat} (hb : BlockAt p o (emitI32Field tag o))
    (hu : U32At E.hp E.m0 ptr u) (hr : JRoom E (bs.length + (encI32Field tag u).length)) (hJ : JSt E s bs c) (hu1 : c.data.regs u1 = ptr) :
    JDT E o 76 c (JSt E s (bs ++ encI32Field tag u)) 360 :=
  emitScalarField_at (tA := 7) tag (v := sext32 u) (fld := encI32Field tag u) (by unfold emitI32Field at hb; simpa only [List.append_assoc] using hb)
    (by simp) (fun hb1 => jMono (loadU32_at hb1 hu hJ hu1) (fun _ ⟨hj, ha, _⟩ => ⟨hj, ha⟩))
    (fun h0 => by simp [encI32Field, h0]) (fun hne => by simp [encI32Field, hne])
    (fun hne hbB _ hJ' hA' => by
      have hl : (encI32Field tag u).length = 1 + (leb (sext32 u)).length := by simp [encI32Field, hne]; pm_omega
      have := leb_len_u64 (sext32_lt hu.2.1)
      jsb (by simpa only [List.append_assoc, Nat.add_assoc] using hbB), (fun hbS => sext32_at hbS hu.2.1 hJ' hA') => hbTV ⟨hJ2, hA2, _⟩
      exact jMono (emitTagVar_at tag (by simpa only [Nat.add_assoc] using hbTV) (fits_64 E.hw (sext32_lt hu.2.1)) (by jr) hJ2 hA2) (fun _ h => h) rfl (by pm_omega))

private theorem emitU64Field_at (tag : BitVec 8) {o ptr u : Nat} (hb : BlockAt p o (emitU64Field tag o))
    (hu : U64At E.hp E.m0 ptr u) (hr : JRoom E (bs.length + (encU64Field tag u).length)) (hJ : JSt E s bs c) (hu1 : c.data.regs u1 = ptr) :
    JDT E o 69 c (JSt E s (bs ++ encU64Field tag u)) 360 :=
  emitScalarField_at (tA := 10) tag (v := u) (fld := encU64Field tag u) (by unfold emitU64Field at hb; simpa only [List.append_assoc] using hb)
    (by simp) (fun hb1 => jMono (loadU64_at hb1 hu hJ hu1) (fun _ ⟨hj, ha, _⟩ => ⟨hj, ha⟩))
    (fun h0 => by simp [encU64Field, h0]) (fun hne => by simp [encU64Field, hne])
    (fun hne hbB _ hJ' hA' => by
      have hl : (encU64Field tag u).length = 1 + (leb u).length := by simp [encU64Field, hne]; pm_omega
      have := leb_len_u64 hu.2.1
      exact jMono (emitTagVar_at tag (by simpa only [Nat.add_assoc] using hbB) (fits_64 E.hw hu.2.1) (by jr) hJ' hA') (fun _ h => h) rfl (by pm_omega))

private theorem emitBytesBody_at (tag : BitVec 8) {o ptr : Nat} {src : List (BitVec 8)}
    (hb : BlockAt p o (m64Code ++ ((emit1 tag ++ emitVar (o + 31)) ++ (rdScr slotTmp u1 ++ copyAll (o + 66)))))
    (hs : s slotTmp = ptr) (hsrc : BytesAt w E.hb0 E.hp E.m0 ptr src)
    (hr : JRoom E (bs.length + (encBytesUncond tag src).length)) (hJ : JSt E s bs c) (hA : c.data.regs xA = src.length) :
    JDT E o 110 c (JSt E s (bs ++ encBytesUncond tag src)) (38 * src.length + 345) := by
  have hlen : (encBytesUncond tag src).length = 1 + (leb (src.length % 2 ^ 64)).length + src.length := by simp [encBytesUncond]; pm_omega
  have := leb_len_mod64 src.length
  jsb hb, (fun hb1 => m64_at hb1 hJ hA) => hbR1 ⟨hJ1, hA1, _⟩
  jsb hbR1, (fun hb2 => emitTagVar_at tag (by simpa only [Nat.add_assoc] using hb2) (fits_64 E.hw (Nat.mod_lt _ (by decide))) (by jr) hJ1 hA1) => hb3 hJ2
  refine jAt_rdScr slotTmp u1 hb3 (by decide) hJ2 fun hb4 _ hJ3 hu1_3 _ => ?_
  exact jMono (jCopyAll_at (by simpa only [Nat.add_assoc] using hb4) hsrc (by jr) hJ3 (hu1_3.trans hs))
    (fun _ hj => by simpa [encBytesUncond, List.append_assoc] using hj) rfl (by pm_omega)

private theorem emitBytesUncond_at (tag : BitVec 8) {o ptr : Nat} {src : List (BitVec 8)}
    (hb : BlockAt p o (emitBytesUncond tag o)) (hsrc : BytesAt w E.hb0 E.hp E.m0 ptr src)
    (hr : JRoom E (bs.length + (encBytesUncond tag src).length)) (hJ : JSt E s bs c) (hu1 : c.data.regs u1 = ptr) :
    JDT E o 118 c (JSO E 11 s bs (encBytesUncond tag src)) (38 * src.length + 360) := by
  have hb' : BlockAt p o (wrScr slotTmp u1 ++ (lenBlob ++
      (m64Code ++ ((emit1 tag ++ emitVar (o + 39)) ++ (rdScr slotTmp u1 ++ copyAll (o + 74)))))) := by
    unfold emitBytesUncond at hb; simpa only [List.append_assoc] using hb
  refine jAt_wrScr slotTmp u1 hb' (by decide) hJ fun hb1 _ hJ1 hr1 => ?_; rw [hu1] at hJ1
  jsb hb1, (fun hbL => lenBlob_at hbL hsrc hJ1 ((hr1 u1 (by decide)).trans hu1)) => hbB ⟨hJ2, hA2, _⟩
  exact jMono (emitBytesBody_at tag (by simpa only [Nat.add_assoc] using hbB) (by simp) hsrc hr hJ2 hA2)
    (fun _ hj => ⟨_, jk_u s slotTmp ptr, hj⟩) rfl (by pm_omega)

private theorem emitBytesField_at (tag : BitVec 8) {o ptr : Nat} {src : List (BitVec 8)}
    (hb : BlockAt p o (emitBytesField tag o)) (hsrc : BytesAt w E.hb0 E.hp E.m0 ptr src)
    (hr : JRoom E (bs.length + (encBytesField tag src).length)) (hJ : JSt E s bs c) (hu1 : c.data.regs u1 = ptr) :
    JDT E o 121 c (JSO E 11 s bs (encBytesField tag src)) (38 * src.length + 370) := by
  have hb' : BlockAt p o (wrScr slotTmp u1 ++ (lenBlob ++ ([.const xE 0] ++ whenNeZero xA xE
      (m64Code ++ emit1 tag ++ emitVar (o + 41) ++ rdScr slotTmp u1 ++ copyAll (o + 76)) (o + 9)))) := by
    unfold emitBytesField at hb; simpa only [List.append_assoc] using hb
  refine jAt_wrScr slotTmp u1 hb' (by decide) hJ fun hb1 _ hJ1 hr1 => ?_; rw [hu1] at hJ1
  jsb hb1, (fun hbL => lenBlob_at hbL hsrc hJ1 ((hr1 u1 (by decide)).trans hu1)) => hbW ⟨hJ2, hA2, _⟩
  refine jAt_whenZero xA xE _ hbW (by decide) (by decide) hJ2 hA2 (by simp)
    (fun h0 _ hJ' _ => ⟨_, jk_u s slotTmp ptr, by simpa [List.eq_nil_of_length_eq_zero h0, encBytesField] using hJ'⟩)
    (fun hne hbB _ hJ' hA' _ => ?_) (fun _ _ ⟨s', hk, hj⟩ => ⟨s', hk, outSt_goto _ _ hj⟩)
  have hEq : encBytesField tag src = encBytesUncond tag src := by cases src with | nil => exact absurd rfl hne | cons _ _ => simp [encBytesField]
  exact jMono (emitBytesBody_at tag (by simpa only [List.append_assoc, Nat.add_assoc] using hbB)
    (by simp) hsrc (by rwa [← hEq]) hJ' hA') (fun _ hj => ⟨_, jk_u s slotTmp ptr, by rwa [hEq]⟩) rfl (by pm_omega)

private theorem emitOptParams_at (tag : BitVec 8) {o pOpt : Nat} {cp? : Option ParamsData}
    (hb : BlockAt p o (emitOptParams tag o)) (hcp : OptAt (ParamsAt E.hp E.m0) E.hp E.m0 pOpt cp?)
    (hr : JRoom E (bs.length + (encOptParams tag cp?).length)) (hJ : JSt E s bs c) (hu1 : c.data.regs u1 = pOpt) :
    JDT E o 266 c (JSO E 8 s bs (encOptParams tag cp?)) 950 := by
  unfold emitOptParams at hb; simp only [List.append_assoc] at hb
  refine jAt_optStep0 _ hb hcp hJ hu1 (by simp) (fun h _ hJ' => ⟨s, fun _ _ => rfl, by simpa [h, encOptParams] using hJ'⟩)
    (fun pm hpm_eq ⟨hpP, hu1_pm, hu2_pm⟩ hb _ hJ1 hu1_1 => ?_) (fun _ _ ⟨s', hk, hj⟩ => ⟨s', hk, outSt_goto _ _ hj⟩)
  have hlen : (encOptParams tag cp?).length = 1 + (leb ((encParamsRaw pm).length % 2 ^ 64)).length +
      (encU32Field 0x08#8 pm.1).length + (encU32Field 0x10#8 pm.2).length := by simp [hpm_eq, encOptParams, encSubMsg, encParamsRaw]; pm_omega
  refine jAt_wrScr slotDirPtr u1 hb (by decide) hJ1 fun hb _ hJ2 hr2 => ?_; rw [hu1_1] at hJ2
  jsb hb, (fun hbLen => paramsRawLen_at hbLen ⟨hpP, hu1_pm, hu2_pm⟩ hJ2 ((hr2 u1 (by decide)).trans hu1_1)) => hbR ⟨s2, hk2, hJ3, hF3⟩
  have hs2 : s2 slotDirPtr = E.m0 pOpt := by rw [hk2 slotDirPtr (by decide)]; simp
  jsb hbR, (fun hbH => emitSubHdr_at tag hbH (by jr) hJ3 hF3) => hbR1 hJ4
  jnb slotDirPtr, 0, 1, (o + 127), hbR1, hs2, [], hJ4 : (fun hbF1 _ hJ hu1 _ => emitU32Field_at 0x08#8 hbF1 hu1_pm (by jr) hJ hu1) => hbR2 hJ7
  jne slotDirPtr, 1, 0, (o + 199), hbR2, hs2, [], hJ7 => hb hJ9 hu1_9 _
  exact jMono (emitU32Field_at 0x10#8 hb hu2_pm (by jr) hJ9 hu1_9)
    (fun _ hj => ⟨s2, jk_step (jk_u s slotDirPtr (E.m0 pOpt)) hk2, by simpa [hpm_eq, encOptParams, encSubMsg, encParamsRaw, List.append_assoc] using hj⟩) rfl (by pm_omega)

private theorem emitBeByte_at (sh : Nat) {o u : Nat} (hb : BlockAt p o (emitBeByte sh)) (hsh : sh < 64)
    (hfu : Fits w u) (hr : JRoom E (bs.length + 1)) (hJ : JSt E s bs c) (hA : c.data.regs xA = u) :
    let b := BitVec.ofNat 8 ((u / 2 ^ sh) % 256)
    JDT E o 23 c (fun c' => JSt E s (bs ++ [b]) c' ∧ c'.data.regs xA = u) 23 := by
  intro b; unfold emitBeByte at hb; simp only [List.append_assoc] at hb
  obtain ⟨hb1, hbR⟩ := blkSplit (oB := o + 2) hb (by simp); obtain ⟨hb2, hb3⟩ := blkSplit (oB := o + 7) hbR (by simp)
  refine jAt_sym 2 hb1 hJ (by csym_run) (by csym_eval [hA]; exact ⟨fits_mono hfu (Nat.shiftRight_le _ _), fits_64 E.hw (by pm_omega)⟩) (by trivial) fun _ hJ1 hr1 => ?_
  refine jStepNoMem (fix_det (w := w) (o + 2) hb2 (u / 2 ^ sh) (by have := E.hw; pm_omega))
    ⟨hJ1.2.2.2.2.2.1, by csym_reg hr1 [hA, Nat.shiftRight_eq_div_pow]⟩ (fun _ ⟨hq, hm, hkeep, hu3⟩ => ?_) (by decide) rfl (by pm_omega) (by pm_omega)
  have ⟨r1, r2, r3⟩ := jRoom_wr hr
  exact sTBe (wrStep9_detTB (spec := spec) (M := M) (o + 7) (by simpa only [List.append_assoc] using hb3)
    E.fp (E.hp + 12) E.B (mscr E.m0 E.hp s) E.q0 bs b E.hw r1 r2 r3)
    ⟨joinSt_of_keep hJ1 hq hm hkeep, hu3.trans (by rw [frameV_eq]; simp [b])⟩
    fun _ ⟨hj, hA', _⟩ => ⟨hj, hA'.trans ((hkeep xA (by decide)).trans ((csym_reg_keep hr1 xA).trans hA))⟩

private theorem emitBe4_at {o u : Nat} (hb : BlockAt p o emitBe4) (hfu : Fits w u)
    (hr : JRoom E (bs.length + 4)) (hJ : JSt E s bs c) (hA : c.data.regs xA = u) : JDT E o 92 c (JSt E s (bs ++ be4 u)) 92 := by
  unfold emitBe4 at hb; simp only [List.append_assoc] at hb
  jsb hb, (fun hb => emitBeByte_at 24 hb (by decide) hfu (by jr) hJ hA) => hb ⟨hJ1, hA1⟩
  jsb hb, (fun hb => emitBeByte_at 16 hb (by decide) hfu (by jr) hJ1 hA1) => hb ⟨hJ2, hA2⟩
  jsb hb, (fun hb => emitBeByte_at 8 hb (by decide) hfu (by jr) hJ2 hA2) => hb ⟨hJ3, hA3⟩
  exact jMono (emitBeByte_at 0 hb (by decide) hfu (by jr) hJ3 hA3) (fun _ ⟨hj, _⟩ => by simpa [be4, List.append_assoc] using hj) rfl le_rfl

private theorem emitKey32_at {o pKey : Nat} {key : BitVec 256} (hb : BlockAt p o (emitKey32 o))
    (hkey : Key256At w E.hb0 E.hp E.m0 pKey key) (hr : JRoom E (bs.length + 32)) (hJ : JSt E s bs c) (hu1 : c.data.regs u1 = pKey) :
    JDT E o 50 c (JSt E s (bs ++ le32 key)) 1415 := by
  have hw0 : 0 < w := by have := E.hw; pm_omega
  have hp_lt : pKey < E.hp := by
    have := hkey.2.2.1; have := div_lt_wordsFor hw0 (w := w) (i := 0) (L := (BitCodec.encode key).length) (by rw [encode_bv_length]; pm_omega); pm_omega
  obtain ⟨hbP, hbL⟩ := blkSplit (oB := o + 6) hb (by simp)
  refine jAt_sym 6 hbP hJ (by csym_run_d emitKey32Prep) (by csym_eval [hu1]; jfits) (by trivial) fun c0 hJ0 hr0 => ?_
  let Inv (k : Nat) (c' : RAMCfg numRegs) : Prop :=
    k ≤ 32 ∧ JSt E s (bs ++ (le32 key).take (32 - k)) c' ∧ c'.data.regs xA = pKey + 1 ∧ c'.data.regs xS = 8 * (32 - k) ∧ c'.data.regs xE = 256
  have hI0 : Inv 32 c0 := ⟨le_rfl, by simpa using hJ0, by csym_reg hr0 [hu1], by csym_reg hr0 [], by csym_reg hr0 []⟩
  obtain ⟨hbr, hbody, hjmp⟩ := loopParts 42 hbL
  refine detTAt_while (.eq xS xE) Inv (fun k => k) (fun k => 44 * k + 1) hbr hjmp
    (fun _ _ _ h => ⟨h.1, outSt_goto _ _ h.2.1, h.2.2⟩) 32 hI0
    (fun k hk => ⟨by pm_omega, fun _ _ ⟨_, _, _, hS, hE⟩ => by subst hk; simp [condHolds, hS, hE]⟩)
    (fun k hk => ⟨fun _ _ ⟨_, _, _, hS, hE⟩ => by simp [condHolds, hS, hE]; pm_omega, k - 1, 42, by pm_omega, by pm_omega, fun c' ⟨hkle, hj, hA, hS, hE⟩ => ?_⟩)
    (fun k_end _ hk_end ⟨_, hj, _⟩ => by subst hk_end; exact detTAt_done (by simpa [List.take_of_length_le (by simp : (le32 key).length ≤ 32)] using hj))
    (by pm_omega) (by pm_omega)
  let d := 32 - k; have hd_lt : d < 32 := by pm_omega
  let b : BitVec 8 := (le32 key)[d]'(by rw [le32_length]; exact hd_lt)
  have hb_eq : b = key.extractLsb' (8 * d) 8 := List.getElem_ofFn (f := fun j : Fin 32 => key.extractLsb' (8 * j.val) 8) (i := d) (by simp [hd_lt])
  let bs_d := bs ++ (le32 key).take d
  have hcur_len : bs_d.length = bs.length + d := by simp only [bs_d, List.length_append, List.length_take, le32_length]; pm_omega
  have htk_succ : bs ++ (le32 key).take (32 - (k - 1)) = bs_d ++ [b] := by
    rw [show 32 - (k - 1) = d + 1 by pm_omega, List.take_add_one, List.getElem?_eq_getElem (by rw [le32_length]; exact hd_lt), Option.toList_some, List.append_assoc]
  have hbC : BlockAt p (o + 6 + 1) (rdCode ++ (fixCode ++ ((wrCode ++ [.const u5 9, .bin .add xP xP u5]) ++ [.const u5 8, .bin .add xS xS u5]))) := by
    unfold cbodyCode step8Code at hbody; simpa only [List.append_assoc, List.cons_append, List.nil_append] using hbody
  obtain ⟨hb1, hbR1⟩ := blkSplit (oB := o + 6 + 1 + 19) hbC (by simp)
  obtain ⟨hb2, hbR2⟩ := blkSplit (oB := o + 6 + 1 + 24) hbR1 (by simp); obtain ⟨hb3, hb4⟩ := blkSplit (oB := o + 6 + 1 + 40) hbR2 (by simp)
  have hfa : (pKey + 1) + (8 * d) / w + 1 ≤ E.hp := by
    have := div_lt_wordsFor hw0 (i := 8 * d) (L := (BitCodec.encode key).length) (by rw [encode_bv_length]; pm_omega); have := hkey.2.2.1; pm_omega
  let gVal := rdVal w (c'.data.mem ((pKey + 1) + (8 * d) / w)) (c'.data.mem ((pKey + 1) + (8 * d) / w + 1)) ((8 * d) % w) 9
  have hg_byte : gVal % 256 = b.toNat := Nat.eq_of_testBit_eq fun t => by
    rw [show 256 = 2 ^ 8 from rfl, ← and_two_pow_sub_one, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    by_cases ht : t < 8
    · simp only [ht, decide_true, Bool.and_true]; dsimp only [gVal]
      have := E.hw
      rw [rdVal_sb hw0 c'.data.mem (pKey + 1) (8 * d) 9 t (by pm_omega) (by pm_omega)]
      have hlt_hp : (pKey + 1) + (8 * d + t) / w < E.hp := by
        have := div_lt_wordsFor hw0 (i := 8 * d + t) (L := (BitCodec.encode key).length) (by rw [encode_bv_length]; pm_omega); have := hkey.2.2.1; pm_omega
      have hsb_eq : sb w c'.data.mem (pKey + 1) (8 * d + t) = sb w E.m0 (pKey + 1) (8 * d + t) := by unfold sb; rw [joinSt_mem_lt hj hlt_hp]
      rw [hsb_eq, ((unpackWords_eq_iff_sb hw0) _ _ _).mp hkey.2.2.2 (8 * d + t) (by rw [encode_bv_length]; pm_omega),
        show (BitCodec.encode key)[8 * d + t]'(by rw [encode_bv_length]; pm_omega) = (BitCodec.encode key).getD (8 * d + t) false by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [encode_bv_length]; pm_omega), Option.getD_some],
        encode_bv_getD, hb_eq, BitVec.extractLsb'_toNat, ← and_two_pow_sub_one, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
      simp only [ht, decide_true, Bool.and_true]; rfl
    · simp only [ht, decide_false, Bool.and_false]; symm
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) (by pm_omega)))
  refine detTAt_step_detBT4 (rdCode_detBT4 (o := o + 6 + 1) (N := 9) hb1 (pKey + 1) (8 * d) E.B (by have := E.hw; pm_omega)
      (fits_mono E.hfh.1 (by pm_omega)) (fits_64 E.hw (by pm_omega)) (by have := E.hfh.2; pm_omega) le_rfl)
    ⟨hj.2.2.2.1, hj.2.2.2.2.1, hA, hS, hj.2.2.2.2.2.1⟩ le_rfl (fun _ ⟨hq1, hm1, hk1, hu3_1⟩ => ?_) rfl (by simp) (by pm_omega)
  have hJ1 := joinSt_of_keep hj hq1 hm1 hk1
  refine jStepNoMem (fix_det (w := w) (o + 6 + 1 + 19) hb2 gVal (by have := E.hw; pm_omega)) ⟨hJ1.2.2.2.2.2.1, hu3_1⟩
    (fun _ ⟨hq2, hm2, hk2, hu3_2⟩ => ?_) (by decide) (by simp) (by simp) (by pm_omega)
  have ⟨r1, r2, r3⟩ := jRoom_wr (jRoom_mono hr (by pm_omega : bs_d.length + 1 ≤ bs.length + 32))
  refine sTB (wrStep9_detTB (spec := spec) (M := M) (o + 6 + 1 + 24) hb3 E.fp (E.hp + 12) E.B (mscr E.m0 E.hp s) E.q0 bs_d b E.hw
      r1 r2 r3) ⟨joinSt_of_keep hJ1 hq2 hm2 hk2, hu3_2.trans (by rw [frameV_eq, hg_byte])⟩ (fun _ ⟨hJ3, hA3, hS3, hE3, _⟩ => ?_)
    rfl (by simp only [rdCode_length]; pm_omega) (by pm_omega)
  have hA3' := hA3.trans ((hk2 xA (by decide)).trans ((hk1 xA (by decide)).trans hA))
  have hS3' := hS3.trans ((hk2 xS (by decide)).trans ((hk1 xS (by decide)).trans hS))
  have hE3' := hE3.trans ((hk2 xE (by decide)).trans ((hk1 xE (by decide)).trans hE))
  exact jAt_sym_end hb4 hJ3 (by csym_run) (by csym_eval [hS3']; jfits) (by trivial)
    (fun _ hJ4 hr4 => ⟨by pm_omega, by rwa [htk_succ], (csym_reg_keep hr4 xA).trans hA3',
      by csym_reg hr4 [hS3']; pm_omega, (csym_reg_keep hr4 xE).trans hE3'⟩) (by rfl) (by simp only [rdCode_length]) (by pm_omega) (by simp only [rdCode_length]; pm_omega)

private theorem copyTake35_at {o pSrc : Nat} {src : List (BitVec 8)} (hb : BlockAt p o (copyTake35 o))
    (hsrc : BytesAt w E.hb0 E.hp E.m0 pSrc src) (hr : JRoom E (bs.length + (src.take 35).length))
    (hJ : JSt E s bs c) (hu1 : c.data.regs u1 = pSrc) : JDT E o 52 c (JSt E s (bs ++ src.take 35)) 1350 := by
  have hw0 : 0 < w := by have := E.hw; pm_omega
  have hblob := blobAt_mscr (s := s) hw0 hsrc.1; have hfS := hsrc.2; obtain ⟨hLv, _, hsh⟩ := blob_facts hw0 hblob
  let n₁ := 35 - (35 - src.length); have htk_len : (src.take 35).length = n₁ := by rw [List.length_take]; dsimp only [n₁]; pm_omega
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 14) hb (by simp)
  have hdiv9 : (9 * src.length + 1 - 1) / 9 = src.length := by pm_omega
  have hps_lt : pSrc + 1 < E.hp + 12 := by have := Nat.zero_le (9 * src.length / w); pm_omega
  have hm1 : c.data.mem pSrc = 9 * src.length + 1 := by rw [hJ.2.2.2.2.2.2.2.2.1 _ (by pm_omega), hLv]
  have ⟨r1, r2, r3⟩ := jRoom_out hr; have h9eq : 9 * bs.length + 9 * n₁ = 9 * (bs.length + (src.take 35).length) := by rw [htk_len]; pm_omega
  refine jAt_sym 14 hb1 hJ (by csym_run_d prepClamp) (by csym_eval [hu1, hm1, hdiv9]; jfits) (by csym_eval [hu1]; jtch) fun _ hJ1 hr1 => ?_
  exact detTAt_step_detBT4Ex_end (seg_loop_detBT4 (oL := o + 14) (Nbound := o + 14 + 38) hb2 E.fp (E.hp + 12) 0 E.B
      (mscr E.m0 E.hp s) E.q0 (fun i => (fl bs).getD i false) (9 * bs.length) (pSrc + 1) 0 n₁ (9 * n₁) (by have := E.hw; pm_omega)
      (by rw [Nat.zero_add]; exact fits_64 E.hw (by pm_omega))
      (by rw [Nat.zero_add]; exact fits_mono E.hfh.1 (by have : 9 * n₁ / w ≤ 9 * src.length / w := Nat.div_le_div_right (by pm_omega); pm_omega))
      (h9eq ▸ r1) (h9eq ▸ r2) (fun i hi => by have : i / w ≤ 9 * src.length / w := Nat.div_le_div_right (by pm_omega); pm_omega) (h9eq ▸ r3) le_rfl)
    ⟨hJ1, by csym_reg hr1 [hu1], by csym_reg hr1 [], by csym_reg hr1 [hu1, hm1, hdiv9]; dsimp only [n₁]; pm_omega,
      by csym_reg hr1 [hu1, hm1, hdiv9]; dsimp only [n₁]; pm_omega⟩ le_rfl
    (fun _ ⟨hseg, _⟩ => by
      rw [show 9 * bs.length + 9 * n₁ = 9 * (bs ++ src.take 35).length by rw [List.length_append, htk_len]; pm_omega] at hseg
      refine segSt_congr hseg fun i hi => ?_; rw [List.length_append, htk_len] at hi; rw [fl_append]; split
      · rename_i hlt; rw [gD_app_l (by rw [fl_length]; exact hlt)]
      · rename_i hge; rw [Nat.zero_add, sb_blob_fl hw0 hblob (i - 9 * bs.length) (by pm_omega), gD_app_r (by rw [fl_length]; pm_omega), fl_length, fl_take, gD_take (by dsimp only [n₁] at hi; pm_omega)])
    rfl (by simp) (by pm_omega)

private theorem emitPrevEntries_at {o pEnt : Nat} {s0 : Fin 12 → Nat} {entries : List PrevEntry}
    (hb : BlockAt p o (emitPrevEntries o)) (hent : ListAt (PrevEntryAt w E.hb0 E.hp E.m0) w E.hp E.m0 pEnt entries)
    (hr : JRoom E (bs.length + 36 * entries.length)) (hJ : JSt E s0 bs c) (hu1 : c.data.regs u1 = pEnt) :
    JDT E o 195 c (JSO E 9 s0 bs (entries.flatMap fun e => be4 e.1 ++ le32 e.2)) (1600 * entries.length + 20) := by
  let mid : RIs := wrScr slotTmp u2 ++ ([.copy u1 u2] ++ (step0 ++ (maskLoad32 ++
    (emitBe4 ++ (rdScr slotTmp u1 ++ (step1 ++ emitKey32 (o + 11 + 1 + 128)))))))
  have hb' : BlockAt p o (([.load xS u1] ++ (wrScr slotEntRem xS ++ (step1 ++ (wrScr slotEntCell u1 ++ [.const xE 0])))) ++
      (.branch (.eq xS xE) (o + 11 + 182 + 2) :: (entBody (o + 11 + 1) ++ [.jump (o + 11)]))) := by
    unfold emitPrevEntries entInit entWhile at hb; simpa only [List.append_assoc] using hb
  refine jMono (jAt_listWhile (o := o) (bodyLen := 182) (T := 1600 * entries.length + 20) slotEntCell slotEntRem (by decide) 9
    (fun d => bs ++ (entries.take d).flatMap (fun e => be4 e.1 ++ le32 e.2)) (fun _ _ => True)
    (fun k => 1582 * k + 1) (fun _ => 1580) (entBody (o + 11 + 1)) mid hb'
    (by unfold entBody entStepPre listPopCode; dsimp only [mid]; simp only [List.append_assoc])
    hent (fun _ _ => rfl) trivial (by simpa using hJ) hu1 (by pm_omega) (fun _ _ _ => by pm_omega) (by pm_omega)
    (fun d hd ⟨hpE, huIdx, hKey⟩ _ _ _ _ _ hk1 hs1_rem hs1_cell hbMid _ hJ2 hu2_2 => by
      let cell := cellPtr E.m0 (E.m0 (pEnt + 1)) d; let bs_d := bs ++ (entries.take d).flatMap (fun e => be4 e.1 ++ le32 e.2)
      have hbs_d_len : bs_d.length = bs.length + 36 * d := by simp only [bs_d, List.length_append, prevEntries_flat_len, List.length_take]; pm_omega
      have hbs_next : bs ++ (entries.take (d + 1)).flatMap (fun e => be4 e.1 ++ le32 e.2) = (bs_d ++ be4 entries[d].1) ++ le32 entries[d].2 := by
        rw [take_succ_flatMap _ entries hd]; simp only [bs_d, List.append_assoc]
      refine jAt_wrScr slotTmp u2 hbMid (by decide) hJ2 fun hbR1 _ hJ3 hr3 => ?_; rw [hu2_2] at hJ3
      obtain ⟨hbCp, hbR2⟩ := blkSplit (oB := o + 34) hbR1 (by simp)
      refine jAt_sym 1 hbCp hJ3 (by csym_run) (by trivial) (by trivial) fun _ hJ3' hr3' => ?_
      refine jAt_step0 (ptr := E.m0 cell) hbR2 (by dsimp only [cell]; pm_omega) hJ3' (by csym_reg hr3' [(hr3 u2 (by decide)).trans hu2_2]; rfl) fun hbR3 _ hJ4 hu1_4 _ => ?_
      jsb hbR3, (fun hbU => loadU32_at hbU huIdx hJ4 hu1_4) => hbR4 ⟨hJ5, hA5, _⟩
      jsb hbR4, (fun hbBe => emitBe4_at hbBe (fits_64 E.hw (lt_trans huIdx.2.1 (by decide))) (jRoom_mono hr (by dsimp only [bs_d] at hbs_d_len; pm_omega)) hJ5 hA5) => hbR5 hJ6
      jne slotTmp, 1, 0, (o + 140), hbR5, (Function.update_self ..), [], hJ6 => hbK hJ8 hu1_8 _
      exact jMono (emitKey32_at (by unfold emitKey32; simpa only [show o + 11 + 1 + 128 = o + 140 by pm_omega] using hbK) hKey
        (jRoom_mono hr (by dsimp only [bs_d] at hbs_d_len; simp; pm_omega)) hJ8 hu1_8)
        (fun _ hj => ⟨_, jk_upd hk1 slotTmp _, by rw [Function.update_of_ne (by decide), hs1_rem],
          by rw [Function.update_of_ne (by decide), hs1_cell], trivial, by rw [hbs_next]; exact hj⟩) rfl (by pm_omega))
    (hmlen := by dsimp only [mid]; simp)) (fun _ ⟨s', hk, _, hj⟩ => ⟨s', hk, by simpa using hj⟩) rfl le_rfl

private theorem emitPrevField_at {o pDir p1 p2 : Nat} {tail : List (BitVec 8)} {entries : List PrevEntry}
    (hb : BlockAt p o (emitPrevField o)) (hp0 : pDir + 1 < E.hp) (hp1 : p1 + 1 < E.hp) (hp2 : p2 + 1 < E.hp)
    (hm1 : E.m0 (pDir + 1) = p1) (hm2 : E.m0 (p1 + 1) = p2) (hs_dir : s slotDirPtr = pDir)
    (hent : ListAt (PrevEntryAt w E.hb0 E.hp E.m0) w E.hp E.m0 (E.m0 p2) entries)
    (htail : BytesAt w E.hb0 E.hp E.m0 (E.m0 (p2 + 1)) tail) (hfPv : Fits w (36 * entries.length + 35))
    (hr : JRoom E (bs.length + (encBytesField 0x1a#8 (encPrev entries tail)).length))
    (hJ : JSt E s bs c) (hu1 : c.data.regs u1 = p2) :
    JDT E o 353 c (JSO E 9 s bs (encBytesField 0x1a#8 (encPrev entries tail))) (1600 * entries.length + 1800) := by
  jsb hb, (fun hb1 => calcPrevLen_at hb1 hp2 hent htail hfPv hJ hu1) => hb2 ⟨hJ1, hA1, _⟩
  refine jAt_whenZero xA xE _ hb2 (by decide) (by decide) hJ1 hA1 (by simp)
    (fun h0 _ hJ' _ => ⟨s, fun _ _ => rfl, by simpa [List.eq_nil_of_length_eq_zero h0, encBytesField] using hJ'⟩)
    (fun hne hbB _ hJ' hA' _ => ?_) (fun _ _ ⟨s', hk, hj⟩ => ⟨s', hk, outSt_goto _ _ hj⟩)
  have hne' : (encPrev entries tail).isEmpty = false := Bool.eq_false_iff.mpr fun h => hne (by simp [List.isEmpty_iff.mp h])
  have hpv_eq : encBytesField 0x1a#8 (encPrev entries tail) =
      ([0x1a#8] ++ leb ((encPrev entries tail).length % 2 ^ 64)) ++ (entries.flatMap fun e => be4 e.1 ++ le32 e.2) ++ tail.take 35 := by
    simp only [encBytesField, hne', Bool.false_eq_true, ↓reduceIte, encBytesUncond]; unfold encPrev; simp only [List.append_assoc]
  have hpv_len : (encBytesField 0x1a#8 (encPrev entries tail)).length =
      1 + (leb ((encPrev entries tail).length % 2 ^ 64)).length + 36 * entries.length + (tail.take 35).length := by
    rw [hpv_eq]; simp only [List.length_append, List.length_singleton, prevEntries_flat_len]
  unfold emitPrevBody at hbB; simp only [List.append_assoc, Nat.add_assoc] at hbB
  obtain ⟨hbCp, hbR1⟩ := blkSplit (oB := o + 19) hbB (by simp)
  refine jAt_sym 1 hbCp hJ' (by csym_run) (by trivial) (by trivial) fun _ hJ1' hr1' => ?_
  jsb hbR1, (fun hbHdr => emitSubHdr_at 0x1a#8 (L := (encPrev entries tail).length) hbHdr (by jr) hJ1' (by csym_reg hr1' [hA'])) => hbR2 hJ2
  jnb slotDirPtr, 2, 1, (o + 93), hbR2, hs_dir, [hm1, hm2], hJ2 : (fun hbEnt _ hJ hu1 _ => emitPrevEntries_at hbEnt hent (by jr) hJ hu1) => hbTail ⟨s1, hk1, hJ7⟩
  have hs1 : s1 slotDirPtr = pDir := by rw [hk1 slotDirPtr (by decide), hs_dir]
  jne slotDirPtr, 3, 0, (o + 300), hbTail, hs1, [hm1, hm2], hJ7 => hb hJ11 hu1_11 _
  exact jMono (copyTake35_at hb htail (jRoom_mono hr (by simp only [List.length_append, List.length_singleton, prevEntries_flat_len]; pm_omega)) hJ11 hu1_11)
    (fun _ hj => ⟨s1, hk1, by rw [hpv_eq]; simpa [List.append_assoc] using hj⟩) rfl (by pm_omega)

private theorem emitOptDir_at (tag : BitVec 8) {o pOpt : Nat} {d? : Option DirData}
    (hb : BlockAt p o (emitOptDir tag o)) (hd : OptAt (DirAt w E.hb0 E.hp E.m0) E.hp E.m0 pOpt d?)
    (hfD : Fits w (optDirExtra d?)) (hr : JRoom E (bs.length + (encOptDir tag d?).length))
    (hJ : JSt E s bs c) (hu1 : c.data.regs u1 = pOpt) : JDT E o 738 c (JSO E 8 s bs (encOptDir tag d?)) (optDirExtra d?) := by
  unfold emitOptDir at hb; simp only [List.append_assoc] at hb
  refine jAt_optStep0 _ hb hd hJ hu1 (by simp) (fun h _ hJ' => ⟨s, fun _ _ => rfl, by simpa [h, encOptDir] using hJ'⟩)
    (fun d hd_eq hDir hb _ hJ1 hu1_1 => ?_) (fun _ _ ⟨s', hk, hj⟩ => ⟨s', hk, outSt_goto _ _ hj⟩) (by pm_omega) (by cases d? <;> simp [optDirExtra, dirExtra])
  have hfDir : Fits w (dirExtra d) := by simpa [hd_eq, optDirExtra] using hfD
  let pDir := E.m0 pOpt; obtain ⟨p1, p2, hp0, hp1, hp2, hm1, hm2, huCtr, hNext, hEnt, hTailD⟩ := hDir
  have hdir_eq : encOptDir tag d? = ([tag] ++ leb ((encDirRaw d).length % 2 ^ 64)) ++ encU32Field 0x08#8 d.1 ++
      encBytesField 0x12#8 d.2.1 ++ encBytesField 0x1a#8 (encPrev d.2.2.1 d.2.2.2) := by simp [hd_eq, encOptDir, encSubMsg, encDirRaw, List.append_assoc]
  have hdir_len : (encOptDir tag d?).length = 1 + (leb ((encDirRaw d).length % 2 ^ 64)).length +
      (encU32Field 0x08#8 d.1).length + (encBytesField 0x12#8 d.2.1).length + (encBytesField 0x1a#8 (encPrev d.2.2.1 d.2.2.2)).length := by
    rw [hdir_eq]; simp only [List.length_append, List.length_singleton]
  have hTd : 40 * d.2.1.length + 2000 * d.2.2.1.length + 4000 = optDirExtra d? := by simp [hd_eq, optDirExtra, dirExtra]
  refine jAt_wrScr slotDirPtr u1 hb (by decide) hJ1 (fun hb _ hJ2 hr2 => ?_) (by pm_omega) (by pm_omega); rw [hu1_1] at hJ2
  jsb hb, (fun hbLen => dirRawLen_at hbLen ⟨p1, p2, hp0, hp1, hp2, hm1, hm2, huCtr, hNext, hEnt, hTailD⟩ hfDir hJ2 ((hr2 u1 (by decide)).trans hu1_1)) => hbR1 ⟨hJ3, hF3⟩
  have hs1_id : Function.update (Function.update s slotDirPtr pDir) slotDirPtr pDir = Function.update s slotDirPtr pDir := by
    funext j; by_cases hj : j = slotDirPtr <;> simp [hj]
  jsb hbR1, (fun hbHdr => emitSubHdr_at tag (bs := bs) hbHdr (by jr) (by rwa [hs1_id] at hJ3) hF3) => hbR2 hJ4
  jnb slotDirPtr, 0, 1, (o + 181), hbR2, (Function.update_self ..), [], hJ4 : (fun hbU _ hJ hu1 _ => emitU32Field_at 0x08#8 hbU huCtr (by jr) hJ hu1) => hbR3 hJ7
  jnb slotDirPtr, 1, 1, (o + 254), hbR3, (Function.update_self ..), [pDir, hm1], hJ7 : (fun hbB2 _ hJ hu1 _ => emitBytesField_at 0x12#8 hbB2 hNext (by jr) hJ hu1) => hbR4 ⟨s2, hk2, hJ11⟩
  have hs2 : s2 slotDirPtr = pDir := by rw [hk2 slotDirPtr (by decide)]; simp
  jne slotDirPtr, 2, 0, (o + 384), hbR4, hs2, [pDir, hm1, hm2], hJ11 => hb hJ14 hu1_14 _
  exact jMono (emitPrevField_at hb hp0 hp1 hp2 hm1 hm2 hs2 hEnt hTailD (fits_mono hfDir (by simp only [dirExtra]; pm_omega)) (by jr) hJ14 hu1_14)
    (fun _ ⟨s3, hk3, hj⟩ => ⟨s3, jk_step (jk_step (jk_u s slotDirPtr pDir) hk2) hk3, by rw [hdir_eq]; simpa [List.append_assoc] using hj⟩) rfl (by pm_omega)

private theorem emitLinksLoop_at {o pLks : Nat} {s0 : Fin 12 → Nat} {lks : List LinkData}
    (hb : BlockAt p o (emitLinksLoop o)) (hlks : ListAt (LinkAt w E.hb0 E.hp E.m0) w E.hp E.m0 pLks lks)
    (hfLks : ∀ j (hj : j < lks.length), Fits w (linkExtra lks[j])) (hr : JRoom E (bs.length + (encLinks lks).length))
    (hJ : JSt E s0 bs c) (hu1 : c.data.regs u1 = pLks) :
    JDT E o 1871 c (JSO E 5 s0 bs (encLinks lks)) ((lks.map linkExtra).sum + 2 * lks.length + 20) := by
  let oB := o + 11 + 1
  let mid : RIs := [.copy u1 u2] ++ (linkRawLen (oB + 19) ++ (emitSubHdr 0x1a#8 (oB + 304) ++
    (rdScr slotLinkPtr u1 ++ (step0 ++ (emitOptDir 0x0a#8 (oB + 372) ++ (rdScr slotLinkPtr u1 ++ (step1 ++ emitOptDir 0x12#8 (oB + 1116))))))))
  have hb' : BlockAt p o (([.load xS u1] ++ (wrScr slotLinkRem xS ++ (step1 ++ (wrScr slotLinkCell u1 ++ [.const xE 0])))) ++
      (.branch (.eq xS xE) (o + 11 + 1858 + 2) :: (emitLinksBody oB ++ [.jump (o + 11)]))) := by
    unfold emitLinksLoop emitLinksInit emitLinksWhile at hb; dsimp only [oB]; simpa only [List.append_assoc] using hb
  refine jMono (jAt_listWhile (o := o) (bodyLen := 1858) (T := (lks.map linkExtra).sum + 2 * lks.length + 20)
    slotLinkCell slotLinkRem (by decide) 5 (fun d => bs ++ encLinks (lks.take d)) (fun _ _ => True)
    (fun k => ((lks.drop (lks.length - k)).map linkExtra).sum + 2 * k + 1)
    (fun d => if h : d < lks.length then linkExtra lks[d] else 0) (emitLinksBody oB) mid hb'
    (by unfold emitLinksBody linksLenStepPre listPopCode; dsimp only [mid, oB]; simp only [List.append_assoc])
    hlks (fun _ _ => rfl) trivial (by simpa [encLinks] using hJ) hu1 (by pm_omega)
    (fun k hk hkN => by
      have hd : lks.length - k < lks.length := (by pm_omega)
      simp only [hd, ↓reduceDIte]
      have hdrop : lks.drop (lks.length - k) = lks[lks.length - k] :: lks.drop (lks.length - (k - 1)) := by
        rw [show lks.length - (k - 1) = (lks.length - k) + 1 by pm_omega]; exact List.drop_eq_getElem_cons hd
      rw [hdrop, List.map_cons, List.sum_cons]; pm_omega) (by simp; pm_omega)
    (fun d hd ⟨hpLk, hs1_opt, hs2_opt⟩ _ _ _ _ _ hk1 hs1_rem hs1_cell hbMid _ hJ2 hu2_2 => by
      simp only [hd, ↓reduceDIte]; have hf_lk := hfLks d hd; let cell := cellPtr E.m0 (E.m0 (pLks + 1)) d; let bs_d := bs ++ encLinks (lks.take d)
      have hsub_le := take_flatMap_len_le (fun lk => encSubMsg 0x1a#8 (encLinkRaw lk)) lks (d + 1)
      have hbs_next : bs ++ encLinks (lks.take (d + 1)) = ((bs_d ++ ([0x1a#8] ++ leb ((encLinkRaw lks[d]).length % 2 ^ 64))) ++ encOptDir 0x0a#8 lks[d].1) ++ encOptDir 0x12#8 lks[d].2 := by
        rw [show encLinks (lks.take (d + 1)) = encLinks (lks.take d) ++ encSubMsg 0x1a#8 (encLinkRaw lks[d]) from take_succ_flatMap _ lks hd]
        simp only [bs_d, encSubMsg, encLinkRaw, List.append_assoc]
      have hlen_next : bs.length + (encLinks (lks.take (d + 1))).length = bs_d.length + 1 + (leb ((encLinkRaw lks[d]).length % 2 ^ 64)).length +
          (encOptDir 0x0a#8 lks[d].1).length + (encOptDir 0x12#8 lks[d].2).length := by
        have := congrArg List.length hbs_next; simp only [List.length_append, List.length_singleton] at this; pm_omega
      have hTlk : 1800 + optDirExtra lks[d].1 + optDirExtra lks[d].2 = linkExtra lks[d] := rfl
      obtain ⟨hbCp, hbR1⟩ := blkSplit (oB := oB + 19) hbMid (by simp [oB])
      refine jAt_sym 1 hbCp hJ2 (by csym_run) (by trivial) (by trivial) fun _ hJ2' hr2' => ?_
      jsb hbR1, (fun hbLen => detTAt_reidx (linkRawLen_at hbLen ⟨hpLk, hs1_opt, hs2_opt⟩ hf_lk hJ2' (by csym_reg hr2' [hu2_2])) (by pm_omega) rfl le_rfl) => hbR2 ⟨s2, hk2, hs2, hJ3, hF3⟩
      jsb hbR2, (fun hbH => detTAt_reidx (emitSubHdr_at 0x1a#8 (bs := bs_d) (by simpa only [show oB + 19 + 285 = oB + 304 by pm_omega] using hbH) (by unfold encLinks at hr hlen_next; jr) hJ3 hF3) (by pm_omega) rfl le_rfl) => hbR3 hJ4
      jnb slotLinkPtr, 0, 1, (oB + 372), hbR3, hs2, [], hJ4 : (fun hbD1 _ hJ hu1 _ => emitOptDir_at 0x0a#8 hbD1 hs1_opt (fits_mono hf_lk (by pm_omega)) (by unfold encLinks at hr hlen_next; jr) hJ hu1) => hbR4 ⟨s3, hk3, hJ7⟩
      have hs3 : s3 slotLinkPtr = E.m0 cell := by rw [hk3 slotLinkPtr (by decide), hs2]
      jne slotLinkPtr, 1, 0, (oB + 1116), hbR4, hs3, [], hJ7 => hbD2 hJ9 hu1_9 _
      exact jMono (emitOptDir_at 0x12#8 hbD2 hs2_opt (fits_mono hf_lk (by pm_omega)) (by unfold encLinks at hr hlen_next; jr) hJ9 hu1_9)
        (fun _ ⟨s4, hk4, hj⟩ => ⟨s4, jk_step (jk_step (jk_step hk1 hk2) hk3) hk4,
          by rw [hk4 slotLinkRem (by decide), hk3 slotLinkRem (by decide), hk2 slotLinkRem (by decide), hs1_rem],
          by rw [hk4 slotLinkCell (by decide), hk3 slotLinkCell (by decide), hk2 slotLinkCell (by decide), hs1_cell],
          trivial, by rw [hbs_next]; exact hj⟩) rfl (by pm_omega))
    (hmlen := by dsimp only [mid]; simp) (hStepT := fun d hd => by simp only [hd, ↓reduceDIte, linkExtra]; pm_omega))
    (fun _ ⟨s', hk, _, hj⟩ => ⟨s', hk, by simpa using hj⟩) rfl le_rfl

/-! ## 6. Top-level segments (`segVn`, `segCh`, `segV1`) and `spqrJoin_detTB` -/

private theorem segVn_at {o : Nat} {vn? : Option VnData} (hb : BlockAt p o (segVn o))
    (hvn : OptAt (VnAt w E.hb0 E.hp E.m0) E.hp E.m0 (s slotVnOpt) vn?) (hfVn : Fits w (vnExtra vn?))
    (hr : JRoom E (bs.length + (encOptVn vn?).length)) (hJ : JSt E s bs c) : JDT E o 832 c (JSO E 3 s bs (encOptVn vn?)) (vnExtra vn?) := by
  unfold segVn at hb; simp only [List.append_assoc] at hb
  refine jAt_rdOptStep0 slotVnOpt _ hb hvn hJ (by simp) (fun h _ hJ' => ⟨s, fun _ _ => rfl, by simpa [h, encOptVn] using hJ'⟩)
    (fun vn hvn_eq ⟨p1, p2, hp0, hp1, hp2, hm1, hm2, hAuth, hDir, hMin, hCp⟩ hb _ hJ2 hu1_2 => ?_)
    (fun _ _ ⟨s', hk, hj⟩ => ⟨s', hk, outSt_goto _ _ hj⟩) (by pm_omega) (by cases vn? <;> simp [vnExtra])
  let pVn := E.m0 (s slotVnOpt)
  have hvn_eq' : encOptVn vn? = ([0x0a#8] ++ leb ((encVnRaw vn).length % 2 ^ 64)) ++ encBytesField 0x0a#8 vn.1 ++
      encI32Field 0x10#8 vn.2.1 ++ encI32Field 0x18#8 vn.2.2.1 ++ encOptParams 0x22#8 vn.2.2.2 := by simp [hvn_eq, encOptVn, encSubMsg, encVnRaw, List.append_assoc]
  have hvn_len : (encOptVn vn?).length = 1 + (leb ((encVnRaw vn).length % 2 ^ 64)).length + (encBytesField 0x0a#8 vn.1).length +
      (encI32Field 0x10#8 vn.2.1).length + (encI32Field 0x18#8 vn.2.2.1).length + (encOptParams 0x22#8 vn.2.2.2).length := by
    rw [hvn_eq']; simp only [List.length_append, List.length_singleton]
  have hTv : 40 * vn.1.length + 3000 = vnExtra vn? := by simp [hvn_eq, vnExtra]
  jsb hb, (fun hbLen => vnRawLen_at hbLen ⟨p1, p2, hp0, hp1, hp2, hm1, hm2, hAuth, hDir, hMin, hCp⟩ (by simpa [hvn_eq] using hfVn) hJ2 hu1_2) => hbR1 ⟨s1, hk1, hs1, hJ3, hF3⟩
  jsb hbR1, (fun hbHdr => emitSubHdr_at 0x0a#8 hbHdr (by jr) hJ3 hF3) => hbR2 hJ4
  jnb slotCur, 0, 1, (o + 263), hbR2, hs1, [], hJ4 : (fun hbB1 _ hJ hu1 _ => emitBytesField_at 0x0a#8 hbB1 hAuth (by jr) hJ hu1) => hbR3 ⟨s2, hk2, hJ7⟩
  have hs2 : s2 slotCur = pVn := by rw [hk2 slotCur (by decide), hs1]
  jnb slotCur, 1, 1, (o + 391), hbR3, hs2, [pVn, hm1], hJ7 : (fun hbI1 _ hJ hu1 _ => emitI32Field_at 0x10#8 hbI1 hDir (by jr) hJ hu1) => hbR4 hJ11
  jnb slotCur, 2, 1, (o + 477), hbR4, hs2, [pVn, hm1, hm2], hJ11 : (fun hbI2 _ hJ hu1 _ => emitI32Field_at 0x18#8 hbI2 hMin (by jr) hJ hu1) => hbR5 hJ16
  jne slotCur, 3, 0, (o + 565), hbR5, hs2, [pVn, hm1, hm2], hJ16 => hb hJ20 hu1_20 _
  exact jMono (emitOptParams_at 0x22#8 hb hCp (by jr) hJ20 hu1_20)
    (fun _ ⟨s3, hk3, hj⟩ => ⟨s3, jk_step (jk_step hk1 hk2) hk3, by rw [hvn_eq']; simpa [List.append_assoc] using hj⟩) rfl (by pm_omega)

private theorem segCh_at {o : Nat} {ch? : Option ChainData} (hb : BlockAt p o (segCh o))
    (hch : OptAt (ChainAt w E.hb0 E.hp E.m0) E.hp E.m0 (s slotChOpt) ch?) (hfCh : Fits w (chExtra ch?))
    (hr : JRoom E (bs.length + (encOptChain ch?).length)) (hJ : JSt E s bs c) : JDT E o 3205 c (JSO E 3 s bs (encOptChain ch?)) (chExtra ch?) := by
  unfold segCh at hb; simp only [List.append_assoc] at hb
  refine jAt_rdOptStep0 slotChOpt _ hb hch hJ (by simp) (fun h _ hJ' => ⟨s, fun _ _ => rfl, by simpa [h, encOptChain] using hJ'⟩)
    (fun ch hch_eq ⟨p1, p2, p3, p4, hp0, hp1, hp2, hp3, hp4, hm1, hm2, hm3, hm4, hDir, hCe, hLks, hNr, hSe, hCp⟩ hb _ hJ2 hu1_2 => ?_)
    (fun _ _ ⟨s', hk, hj⟩ => ⟨s', hk, outSt_goto _ _ hj⟩) (by pm_omega) (by cases ch? <;> simp [chExtra])
  let pCh := E.m0 (s slotChOpt)
  have hf_lks : ∀ j (hj : j < ch.2.2.1.length), Fits w (linkExtra ch.2.2.1[j]) := fun j hj =>
    fits_mono hfCh (by have := List.le_sum_of_mem (List.mem_map_of_mem (f := linkExtra) (List.getElem_mem hj)); simp only [hch_eq, chExtra]; pm_omega)
  have hch_eq' : encOptChain ch? = ([0x12#8] ++ leb ((encChainRaw ch).length % 2 ^ 64)) ++ encI32Field 0x08#8 ch.1 ++
      encU64Field 0x10#8 ch.2.1 ++ encLinks ch.2.2.1 ++ encBytesField 0x22#8 ch.2.2.2.1 ++
      encU64Field 0x28#8 ch.2.2.2.2.1 ++ encOptParams 0x32#8 ch.2.2.2.2.2 := by simp [hch_eq, encOptChain, encSubMsg, encChainRaw, List.append_assoc]
  have hch_len : (encOptChain ch?).length = 1 + (leb ((encChainRaw ch).length % 2 ^ 64)).length + (encI32Field 0x08#8 ch.1).length +
      (encU64Field 0x10#8 ch.2.1).length + (encLinks ch.2.2.1).length + (encBytesField 0x22#8 ch.2.2.2.1).length +
      (encU64Field 0x28#8 ch.2.2.2.2.1).length + (encOptParams 0x32#8 ch.2.2.2.2.2).length := by rw [hch_eq']; simp only [List.length_append, List.length_singleton]
  have hTc : 40 * ch.2.2.2.1.length + 1200 * ch.2.2.1.length + (ch.2.2.1.map linkExtra).sum + 5000 = chExtra ch? := by simp [hch_eq, chExtra]
  jsb hb, (fun hbLen => chRawLen_at hbLen ⟨p1, p2, p3, p4, hp0, hp1, hp2, hp3, hp4, hm1, hm2, hm3, hm4, hDir, hCe, hLks, hNr, hSe, hCp⟩ (by simpa [hch_eq] using hfCh) hJ2 hu1_2) => hbR1 ⟨s1, hk1, hs1, hJ3, hF3⟩
  jsb hbR1, (fun hbHdr => emitSubHdr_at 0x12#8 hbHdr (by jr) hJ3 hF3) => hbR2 hJ4
  jnb slotCur, 0, 1, (o + 668), hbR2, hs1, [], hJ4 : (fun hbF1 _ hJ hu1 _ => emitI32Field_at 0x08#8 hbF1 hDir (by jr) hJ hu1) => hbR3 hJ7
  jnb slotCur, 1, 1, (o + 751), hbR3, hs1, [hm1], hJ7 : (fun hbF2 _ hJ hu1 _ => emitU64Field_at 0x10#8 hbF2 hCe (by jr) hJ hu1) => hbR4 hJ11
  jnb slotCur, 2, 1, (o + 830), hbR4, hs1, [hm1, hm2], hJ11 : (fun hbLk _ hJ hu1 _ => emitLinksLoop_at hbLk hLks hf_lks (by jr) hJ hu1) => hbR5 ⟨s2, hk2, hJ16⟩
  have hs2 : s2 slotCur = pCh := by rw [hk2 slotCur (by decide), hs1]
  jnb slotCur, 3, 1, (o + 2714), hbR5, hs2, [pCh, hm1, hm2, hm3], hJ16 : (fun hbNr _ hJ hu1 _ => emitBytesField_at 0x22#8 hbNr hNr (by jr) hJ hu1) => hbR6 ⟨s3, hk3, hJ22⟩
  have hs3 : s3 slotCur = pCh := by rw [hk3 slotCur (by decide), hs2]
  jnb slotCur, 4, 1, (o + 2851), hbR6, hs3, [pCh, hm1, hm2, hm3, hm4], hJ22 : (fun hbSe _ hJ hu1 _ => emitU64Field_at 0x28#8 hbSe hSe (by jr) hJ hu1) => hbR7 hJ29
  jne slotCur, 5, 0, (o + 2938), hbR7, hs3, [pCh, hm1, hm2, hm3, hm4], hJ29 => hb hJ35 hu1_35 _
  exact jMono (emitOptParams_at 0x32#8 hb hCp (by jr) hJ35 hu1_35)
    (fun _ ⟨s4, hk4, hj⟩ => ⟨s4, jk_step (jk_step (jk_step hk1 hk2) hk3) hk4, by rw [hch_eq']; simpa [List.append_assoc] using hj⟩) rfl (by pm_omega)

private theorem segV1_at {o : Nat} {v1? : Option (List (BitVec 8))} (hb : BlockAt p o (segV1 o))
    (hv1 : OptAt (BytesAt w E.hb0 E.hp E.m0) E.hp E.m0 (s slotV1Opt) v1?)
    (hr : JRoom E (bs.length + (encOptV1 v1?).length)) (hJ : JSt E s bs c) : JDT E o 125 c (JSO E 11 s bs (encOptV1 v1?)) (v1Extra v1?) := by
  unfold segV1 at hb; simp only [List.append_assoc] at hb
  exact jAt_rdOptStep0 slotV1Opt _ hb hv1 hJ (by simp) (fun h _ hJ' => ⟨s, fun _ _ => rfl, by simpa [h, encOptV1] using hJ'⟩)
    (fun v1 hv1_eq hBytes hb _ hJ2 hu1_2 =>
      jMono (emitBytesUncond_at 0x1a#8 hb hBytes (by simpa [hv1_eq, encOptV1] using hr) hJ2 hu1_2)
        (fun _ h => by simpa [hv1_eq, encOptV1] using h) rfl (by simp only [hv1_eq, v1Extra]; pm_omega))
    (fun _ _ ⟨s', hk, hj⟩ => ⟨s', hk, outSt_goto _ _ hj⟩) (by pm_omega) (by cases v1? <;> simp [v1Extra])

/-- **Deterministic block + touched-address spec of `spqrJoinFin`.** -/
public theorem spqrJoin_detTB (dst o : Nat) (hb : BlockAt p o (spqrJoinFin w dst o))
    (fp hp hb0 : Nat) (m0 : Nat → Nat) (q0 f0 : Nat) (parts : PartsData)
    (L : PartsAt w fp hp hb0 dst m0 parts) (hw : 64 ≤ w) (hdst : fp + dst < hb0)
    (hfit : Fits w (hp + spqrJoinExtra parts)) :
    DetTB (spec := spec) w M p o 4221 (ProPre fp hp m0 q0 f0)
      (fun _ c' =>
        c'.queries = q0 ∧ c'.data.regs regFp = fp ∧
        c'.data.regs regHp = (hp + 12) + 1 + wordsFor w (9 * ((encJoinRaw parts).take spqrJoinCap).length + 1) ∧
        (∀ x, x < hp → x ≠ fp + dst → c'.data.mem x = m0 x) ∧ c'.data.mem (fp + dst) = hp + 12 ∧
        BlobAt w c'.data.mem hb0 (c'.data.regs regHp) (hp + 12) (BitCodec.encode ((encJoinRaw parts).take spqrJoinCap)))
      (spqrJoinExtra parts) (fun _ => hp + spqrJoinExtra parts) := detTAt_intro fun c hPre => by
  have hlen_bnd := encJoinRaw_len_bound L; have hhb : hb0 ≤ hp := L.2.1; let Bnd := hp + spqrJoinExtra parts
  have hTs : 5000 + v1Extra parts.1 + vnExtra parts.2.1 + chExtra parts.2.2 = spqrJoinExtra parts := rfl
  let E : JC w := ⟨fp, hp, hb0, q0, Bnd, m0, hw, ⟨fits_mono hfit (by pm_omega), by dsimp only [Bnd]; pm_omega⟩⟩
  have hr_all : JRoom E (encJoinRaw parts).length := ⟨fits_mono hfit (by dsimp only [E]; pm_omega), by dsimp only [E, Bnd]; pm_omega⟩
  have hraw_len : (encJoinRaw parts).length = (encOptVn parts.2.1).length + (encOptChain parts.2.2).length + (encOptV1 parts.1).length := by
    simp [encJoinRaw]; pm_omega
  unfold spqrJoinFin at hb; simp only [List.append_assoc] at hb
  obtain ⟨hb0', hbR1⟩ := blkSplit (oB := o + 32) hb (by simp)
  obtain ⟨s0, hV1, hVn, hCh, d0⟩ := openJoin_at (spec := spec) (E := E) dst o f0 hb0' parts L (fits_mono hfit (by dsimp only [E]; pm_omega)) (by dsimp only [E, Bnd]; pm_omega) hPre
  refine jBind d0 (fun _ hJ1 => ?_) (by pm_omega) (by pm_omega)
  jsb hbR1, (fun hb1 => segVn_at hb1 hVn (fits_mono hfit (by pm_omega)) (jRoom_mono hr_all (by simp; pm_omega)) hJ1) => hbR2 ⟨s1, hk1, hJ2⟩
  jsb hbR2, (fun hb2 => segCh_at (ch? := parts.2.2) hb2 (by rw [hk1 slotChOpt (by decide)]; exact hCh) (fits_mono hfit (by pm_omega)) (jRoom_mono hr_all (by simp only [List.nil_append]; pm_omega)) hJ2) => hbR3 ⟨s2, hk2, hJ3⟩
  jsb hbR3, (fun hb3 => segV1_at (v1? := parts.1) hb3 (by rw [hk2 slotV1Opt (by decide), hk1 slotV1Opt (by decide)]; exact hV1) (jRoom_mono hr_all (by simp only [List.nil_append, List.length_append]; pm_omega)) hJ3) => hb4 ⟨s3, _, hJ4⟩
  exact jMono (closeJoin_at (E := E) dst (o + 4194) (by simpa only [Nat.add_assoc] using hb4) hdst hhb
    (fits_mono hfit (by pm_omega)) (fits_mono hfit (by have := Nat.div_le_self (9 * (encJoinRaw parts).length) w; dsimp only [E]; pm_omega))
    (by have := Nat.div_le_self (9 * (encJoinRaw parts).length) w; dsimp only [E, Bnd]; pm_omega)
    (by simpa [encJoinRaw, List.append_assoc] using hJ4)) (fun _ h => h) rfl (by pm_omega)

end Primitives

end JoinState

end Computational.Proofs.WordRAM.Compile.Templates.SpqrStateJoin
