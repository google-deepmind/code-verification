/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble
meta import Lean
import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Compile.Templates.BytesOps
import Computational.Proofs.WordRAM.Compile.AutoCodec.Micro

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParsePrologue

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_queries)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (InstrTouchedBelow InstrsTouchedBelow)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one shift_one_lt shift_mask_full shift_mask_full_lt)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (blob_facts)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (fits_64 DetTAt DetTB
  detT_straight_mk detTAt_intro detTAt_done detTAt_mono detTAt_step_detTB detTAt_reidx
  detTAt_while detTAt_ite_true_seq detTAt_ite_false_seq csym_reg_keep detTAt_csym
  detTAt_csym_end detTAt_csym_ns detTAt_csym_ns_end)
open Computational.Proofs.WordRAM.Compile.Templates.SignalMsgParse (rW rMask rPtr rBuf rRem rEnd rPos rDepth rMode rAcc rShift t1 t2 t3)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes (spqrMInit)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse (rowOf encMT encCtx unkWtEntry keyTableCell rowMeta126 rowFlagSlot KeyTableAt
  isV1ScalarSlot SpqrStateInv spqrMInit_inv spqrMInit_fusedInv KeepReg keepReg_csym spqr_split
  proHdr proZ8 proZ9 proZLoop proMeta proMaskSetupA proMaskSetupB
  proMaskInit proWriteUnk proInnerPre proInnerPost proInner15 proOuterMid proOuterPost proOuter21 proRow3Pre proRow3Body proRow3
  proPatch1 proPatch2 proPatch3 proPatch4 proPatch5 proPatch6 proPatch7 proPatch8
  proPatch9 proPatch10 proPatch11 proPatch12 proPatch13 proPatch14 proPatch15 proPatch16
  proPatchAll proPatchRest proSetup proSetup_length proFin spqrPrologue)
open Computational.Proofs.WordRAM.Compile.AutoCodec.Micro (loopParts)

local notation "RIs" => List (RAMInstr numRegs)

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

/-! ## 1. Bitmask and base-table definitions -/

section Helpers

private theorem shr_and_one {m j : Nat} : ((m >>> j) &&& 1) = if m.testBit j then 1 else 0 := by
  apply Nat.eq_of_testBit_eq; intro i; cases i with
  | zero => rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_zero]; cases m.testBit j <;> rfl
  | succ i =>
    have h1 : (1 : Nat).testBit (i + 1) = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by pm_omega))
    rw [Nat.testBit_and, h1, Bool.and_false]; cases m.testBit j <;> simp [Nat.zero_testBit, h1]

private theorem shr_succ {m j : Nat} : (m >>> j) >>> 1 = m >>> (j + 1) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, ← Nat.pow_add]

private def rowMask (r : Nat) : Nat :=
  [7, 15, 63, 2047, 3, 3, 3, 1, 3, 3, 5, 7, 7, 7, 3, 7, 15, 31, 7, 15, 3].getD r 0

private theorem rowMask_le (r : Nat) : rowMask r ≤ 2047 := by
  unfold rowMask; by_cases h : r < 21
  · interval_cases r <;> decide
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; pm_omega)]; decide

private def baseCell (r key : Nat) : Nat :=
  if key < 8 then 0 else if (rowMask r).testBit (key / 8 - 1) then 0 else unkWtEntry (key % 8)

private def afterRow3Aux (off : Nat) : Nat :=
  if 394 ≤ off ∧ off ≤ 474 ∧ (off - 394) % 8 = 0 then 221 + (off - 394) / 8
  else baseCell (off / 128) (off % 128)

end Helpers

/-! ## 2. Verified symbolic straight-line evaluator for `proPatchAll ++ proPatchRest` -/

section SymEval

private inductive SymVal where | const (c : Nat) | hpOff (c : Nat) | auxOff (c : Nat) deriving DecidableEq

private def SymVal.beq : SymVal → SymVal → Bool
  | .const a, .const b | .hpOff a, .hpOff b | .auxOff a, .auxOff b => Nat.beq a b
  | _, _ => false

private theorem SymVal.eq_of_beq {v1 v2 : SymVal} (h : SymVal.beq v1 v2 = true) : v1 = v2 := by
  cases v1 <;> cases v2 <;> simp [SymVal.beq, Nat.beq_eq] at h <;> subst h <;> rfl

private def SymVal.eval (hp aux : Nat) : SymVal → Nat
  | .const c => c | .hpOff c => hp + c | .auxOff c => aux + c

private def SymVal.wf : SymVal → Bool | .const c | .hpOff c | .auxOff c => Nat.ble c 2700

private theorem SymVal.fits_of_wf {w hp n : Nat} {v : SymVal}
    (hfit : Fits w (hp + 9 * n + 3200)) (hwf : v.wf = true) : Fits w (v.eval hp (hp + 400 + 3 * n)) := by
  cases v <;> simp only [SymVal.wf, Nat.ble_eq] at hwf <;> exact fits_mono hfit (by dsimp [SymVal.eval]; pm_omega)

private inductive Trie where | empty | leaf (v : SymVal) | node (l r : Trie)

private def Trie.get : Nat → Trie → Nat → Option SymVal
  | _, .empty, _ => none | 0, .leaf v, _ => some v
  | d + 1, .node l r, k => if Nat.beq (k % 2) 0 then Trie.get d l (k / 2) else Trie.get d r (k / 2)
  | _, _, _ => none

private def Trie.setM : Nat → Trie → Nat → SymVal → Option Trie
  | 0, _, _, v => some (.leaf v)
  | d + 1, .node l r, k, v =>
    if Nat.beq (k % 2) 0 then (Trie.setM d l (k / 2) v).map (fun l' => .node l' r)
    else (Trie.setM d r (k / 2) v).map (fun r' => .node l r')
  | d + 1, _, k, v =>
    if Nat.beq (k % 2) 0 then (Trie.setM d .empty (k / 2) v).map (fun l' => .node l' .empty)
    else (Trie.setM d .empty (k / 2) v).map (fun r' => .node .empty r')

private theorem Trie.get_setM : ∀ (d : Nat) {t t' : Trie} {k q : Nat} {v : SymVal},
    Trie.setM d t k v = some t' → k < 2 ^ d → q < 2 ^ d →
    Trie.get d t' q = if q = k then some v else Trie.get d t q
  | 0, _, _, k, q, _, hs, hk, hq => by injection hs with hs'; subst hs'; simp [Trie.get, show q = k by pm_omega]
  | d + 1, t, t', k, q, v, hs, hk, hq => by
    have hk2 : k / 2 < 2 ^ d := by rw [Nat.pow_succ] at hk; pm_omega
    have hq2 : q / 2 < 2 ^ d := by rw [Nat.pow_succ] at hq; pm_omega
    have step (l r : Trie)
        (h : (if Nat.beq (k % 2) 0 then (Trie.setM d l (k / 2) v).map (fun l' => Trie.node l' r)
              else (Trie.setM d r (k / 2) v).map (fun r' => Trie.node l r')) = some t') :
        Trie.get (d + 1) t' q = if q = k then some v else Trie.get (d + 1) (.node l r) q := by
      by_cases hk0 : k % 2 = 0 <;> simp only [Nat.beq_eq, hk0, ↓reduceIte, Option.map_eq_some_iff] at h
      · obtain ⟨l', hl', rfl⟩ := h; by_cases hq0 : q % 2 = 0 <;> simp only [Trie.get, Nat.beq_eq, hq0, ↓reduceIte]
        · rw [Trie.get_setM d hl' hk2 hq2]; split_ifs <;> first | rfl | pm_omega
        · simp [show q ≠ k by pm_omega]
      · obtain ⟨r', hr', rfl⟩ := h; by_cases hq0 : q % 2 = 0 <;> simp only [Trie.get, Nat.beq_eq, hq0, ↓reduceIte]
        · simp [show q ≠ k by pm_omega]
        · rw [Trie.get_setM d hr' hk2 hq2]; split_ifs <;> first | rfl | pm_omega
    cases t with | node l r => exact step l r hs | empty | leaf _ => simpa [Trie.get] using step .empty .empty hs

private structure PSymState where
  regs : Trie
  hpMem : Trie
  auxMem : Trie

private def symAdd : SymVal → SymVal → Option SymVal
  | .const a, .const b => some (.const (a + b))
  | .hpOff a, .const b | .const a, .hpOff b => some (.hpOff (a + b))
  | .auxOff a, .const b | .const a, .auxOff b => some (.auxOff (a + b))
  | _, _ => none

private theorem symAdd_eval {hp aux : Nat} {v1 v2 v : SymVal} (h : symAdd v1 v2 = some v) :
    v.eval hp aux = v1.eval hp aux + v2.eval hp aux := by
  cases v1 <;> cases v2 <;> simp [symAdd] at h <;> subst h <;> dsimp [SymVal.eval] <;> pm_omega

private def symSetReg (st : PSymState) (rd : Fin numRegs) (v : SymVal) : Option PSymState :=
  if v.wf then (Trie.setM 4 st.regs rd.val v).map fun r' => { st with regs := r' } else none

private def symStep (i : RAMInstr numRegs) (st : PSymState) : Option PSymState :=
  match i with
  | .const rd c => symSetReg st rd (.const c)
  | .bin .add rd r1 r2 =>
    match Trie.get 4 st.regs r1.val, Trie.get 4 st.regs r2.val with
    | some v1, some v2 => (symAdd v1 v2).bind (symSetReg st rd)
    | _, _ => none
  | .bin .mul rd r1 r2 =>
    match Trie.get 4 st.regs r1.val, Trie.get 4 st.regs r2.val with
    | some (.const a), some (.const b) => symSetReg st rd (.const (a * b))
    | _, _ => none
  | .store ra rv =>
    match Trie.get 4 st.regs ra.val, Trie.get 4 st.regs rv.val with
    | some (.hpOff off), some vv =>
      if vv.wf && Nat.ble 119 off && Nat.ble off 129 then
        (Trie.setM 9 st.hpMem off vv).map fun m' => { st with hpMem := m' } else none
    | some (.auxOff off), some vv =>
      if vv.wf && Nat.ble (off + 1) 2700 then
        (Trie.setM 12 st.auxMem off vv).map fun m' => { st with auxMem := m' } else none
    | _, _ => none
  | _ => none

private def symExec : RIs → PSymState → Option PSymState
  | [], st => some st | i :: is, st => (symStep i st).bind (symExec is)

private structure SymMatch (hp n : Nat) (rBase : Fin numRegs → Nat) (mBase : Nat → Nat)
    (st : PSymState) (c : RAMCfg numRegs) : Prop where
  reg_match : ∀ r : Fin numRegs, match Trie.get 4 st.regs r.val with
    | some v => c.data.regs r = v.eval hp (hp + 400 + 3 * n) ∧ v.wf = true
    | none => c.data.regs r = rBase r
  mem_out : ∀ a : Nat,
    (a < hp + 119 ∨ (hp + 129 < a ∧ a < hp + 400 + 3 * n) ∨ (hp + 400 + 3 * n) + 2700 ≤ a) →
    c.data.mem a = mBase a
  mem_hp : ∀ off : Nat, 119 ≤ off → off ≤ 129 → c.data.mem (hp + off) =
    match Trie.get 9 st.hpMem off with | some v => v.eval hp (hp + 400 + 3 * n) | none => mBase (hp + off)
  mem_aux : ∀ off : Nat, off < 2700 → c.data.mem ((hp + 400 + 3 * n) + off) =
    match Trie.get 12 st.auxMem off with | some v => v.eval hp (hp + 400 + 3 * n) | none => mBase ((hp + 400 + 3 * n) + off)

private theorem symStep_sound {w hp n : Nat} {rBase : Fin numRegs → Nat} {mBase : Nat → Nat}
    {i : RAMInstr numRegs} {st st' : PSymState} {c : RAMCfg numRegs}
    (hfit : Fits w (hp + 9 * n + 3200)) (hm : SymMatch hp n rBase mBase st c) (hs : symStep i st = some st') :
    Safe w i c ∧ InstrTouchedBelow (hp + 9 * n + 3200) i c ∧ SymMatch hp n rBase mBase st' (exec i c) := by
  have regOk (rd : Fin numRegs) (v : SymVal) (val : Nat) (hsr : symSetReg st rd v = some st')
      (hrEq : (exec i c).data.regs = Function.update c.data.regs rd val) (hmEq : (exec i c).data.mem = c.data.mem)
      (hSafe : Safe w i c ↔ Fits w val) (hT : InstrTouchedBelow (hp + 9 * n + 3200) i c)
      (hev : val = v.eval hp (hp + 400 + 3 * n)) :
      Safe w i c ∧ InstrTouchedBelow (hp + 9 * n + 3200) i c ∧ SymMatch hp n rBase mBase st' (exec i c) := by
    unfold symSetReg at hsr; split_ifs at hsr with hwf; rw [Option.map_eq_some_iff] at hsr
    obtain ⟨r', hrM, rfl⟩ := hsr
    refine ⟨hSafe.mpr (hev ▸ SymVal.fits_of_wf hfit hwf), hT, fun r => ?_,
      fun a h => hmEq ▸ hm.mem_out a h, fun q h1 h2 => hmEq ▸ hm.mem_hp q h1 h2, fun q h => hmEq ▸ hm.mem_aux q h⟩
    rw [Trie.get_setM 4 hrM rd.isLt r.isLt, hrEq]; by_cases hr : r = rd
    · subst hr; simp [hev, hwf]
    · simp only [show r.val ≠ rd.val from fun h => hr (Fin.ext h), ite_false, Function.update_of_ne hr]; exact hm.reg_match r
  cases i with
  | const rd k => exact regOk rd (.const k) k hs (by simp [exec, set_regs]) rfl Iff.rfl True.intro rfl
  | bin bop rd r1 r2 =>
    cases bop with
    | add =>
      simp only [symStep] at hs
      cases h1 : Trie.get 4 st.regs r1.val with | none => simp [h1] at hs | some v1 =>
      cases h2 : Trie.get 4 st.regs r2.val with | none => simp [h1, h2] at hs | some v2 =>
      simp only [h1, h2, Option.bind_eq_some_iff] at hs; obtain ⟨v, ha, hsr⟩ := hs
      have hr1 := hm.reg_match r1; rw [h1] at hr1; have hr2 := hm.reg_match r2; rw [h2] at hr2
      exact regOk rd v _ hsr (by simp [exec, set_regs]) rfl Iff.rfl True.intro
        (by dsimp [RAMBinOp.eval]; rw [hr1.1, hr2.1, ← symAdd_eval ha])
    | mul =>
      simp only [symStep] at hs
      cases h1 : Trie.get 4 st.regs r1.val with | none => simp [h1] at hs | some v1 =>
      rw [h1] at hs; cases v1 with | hpOff _ | auxOff _ => simp at hs | const a =>
      cases h2 : Trie.get 4 st.regs r2.val with | none => simp [h2] at hs | some v2 =>
      rw [h2] at hs; cases v2 with | hpOff _ | auxOff _ => simp at hs | const b =>
      have hr1 := hm.reg_match r1; rw [h1] at hr1; have hr2 := hm.reg_match r2; rw [h2] at hr2
      exact regOk rd (.const (a * b)) _ hs (by simp [exec, set_regs]) rfl Iff.rfl True.intro
        (by dsimp [RAMBinOp.eval]; rw [hr1.1, hr2.1]; rfl)
    | _ => simp [symStep] at hs
  | store ra rv =>
    simp only [symStep] at hs
    cases ha : Trie.get 4 st.regs ra.val with | none => simp [ha] at hs | some va =>
    rw [ha] at hs; cases hv : Trie.get 4 st.regs rv.val with | none => cases va <;> simp [hv] at hs | some vv =>
    rw [hv] at hs; have hra := hm.reg_match ra; rw [ha] at hra; have hrv := hm.reg_match rv; rw [hv] at hrv
    cases va with
    | const _ => simp at hs
    | hpOff off =>
      dsimp only at hs; split_ifs at hs with hcond; simp only [Bool.and_eq_true, Nat.ble_eq] at hcond
      rw [Option.map_eq_some_iff] at hs; obtain ⟨m', hm9, rfl⟩ := hs
      refine ⟨True.intro, by simp only [InstrTouchedBelow, hra.1, SymVal.eval]; pm_omega, hm.reg_match,
        fun a hout => by simp only [exec, hra.1, SymVal.eval]; rw [Function.update_of_ne (by pm_omega)]; exact hm.mem_out a hout,
        fun q hq1 hq2 => by
          simp only [exec, hra.1, SymVal.eval]; rw [Trie.get_setM 9 hm9 (by pm_omega) (by pm_omega)]
          by_cases hqk : q = off
          · subst hqk; simp only [ite_true, Function.update_self]; exact hrv.1
          · simp only [hqk, ite_false]; rw [Function.update_of_ne (by pm_omega)]; exact hm.mem_hp q hq1 hq2,
        fun q hq => by simp only [exec, hra.1, SymVal.eval]; rw [Function.update_of_ne (by pm_omega)]; exact hm.mem_aux q hq⟩
    | auxOff off =>
      dsimp only at hs; split_ifs at hs with hcond; simp only [Bool.and_eq_true, Nat.ble_eq] at hcond
      rw [Option.map_eq_some_iff] at hs; obtain ⟨m', hm12, rfl⟩ := hs
      refine ⟨True.intro, by simp only [InstrTouchedBelow, hra.1, SymVal.eval]; pm_omega, hm.reg_match,
        fun a hout => by simp only [exec, hra.1, SymVal.eval]; rw [Function.update_of_ne (by pm_omega)]; exact hm.mem_out a hout,
        fun q hq1 hq2 => by simp only [exec, hra.1, SymVal.eval]; rw [Function.update_of_ne (by pm_omega)]; exact hm.mem_hp q hq1 hq2,
        fun q hq => by
          simp only [exec, hra.1, SymVal.eval]; rw [Trie.get_setM 12 hm12 (by pm_omega) (by pm_omega)]
          by_cases hqk : q = off
          · subst hqk; simp only [ite_true, Function.update_self]; exact hrv.1
          · simp only [hqk, ite_false]; rw [Function.update_of_ne (by pm_omega)]; exact hm.mem_aux q hq⟩
  | _ => simp [symStep] at hs

private theorem symExec_sound {w hp n : Nat} {rBase : Fin numRegs → Nat} {mBase : Nat → Nat} :
    ∀ (code : RIs) {st st' : PSymState} {c : RAMCfg numRegs},
      Fits w (hp + 9 * n + 3200) → SymMatch hp n rBase mBase st c → symExec code st = some st' →
      SafeAll w code c ∧ InstrsTouchedBelow (hp + 9 * n + 3200) code c ∧ SymMatch hp n rBase mBase st' (execs code c)
  | [], _, _, _, _, hm, hs => by injection hs with hs'; subst hs'; exact ⟨True.intro, True.intro, hm⟩
  | i :: is, _, _, _, hfit, hm, hs => by
    simp only [symExec, Option.bind_eq_some_iff] at hs; obtain ⟨st1, h1, hs'⟩ := hs
    obtain ⟨hS1, hT1, hm1⟩ := symStep_sound hfit hm h1
    obtain ⟨hSR, hTR, hmR⟩ := symExec_sound is hfit hm1 hs'; exact ⟨⟨hS1, hSR⟩, ⟨hT1, hTR⟩, hmR⟩

private def symExecChunks : List RIs → PSymState → Option PSymState
  | [], st => some st | c :: cs, st => (symExec c st).bind (symExecChunks cs)

private theorem execs_app (a b : RIs) (c : RAMCfg numRegs) : execs (a ++ b) c = execs b (execs a c) := by
  induction a generalizing c with | nil => rfl | cons i is ih => exact ih (exec i c)
private theorem safe_app {w : Nat} (a b : RIs) (c : RAMCfg numRegs) :
    SafeAll w (a ++ b) c ↔ SafeAll w a c ∧ SafeAll w b (execs a c) := by
  induction a generalizing c with | nil => simp [SafeAll, execs] | cons _ _ ih => simp only [List.cons_append, SafeAll, execs_cons, ih, and_assoc]
private theorem touch_app {B : Nat} (a b : RIs) (c : RAMCfg numRegs) :
    InstrsTouchedBelow B (a ++ b) c ↔ InstrsTouchedBelow B a c ∧ InstrsTouchedBelow B b (execs a c) := by
  induction a generalizing c with | nil => simp [InstrsTouchedBelow, execs] | cons _ _ ih => simp only [List.cons_append, InstrsTouchedBelow, execs_cons, ih, and_assoc]

private theorem symExecChunks_sound {w hp n : Nat} {rBase : Fin numRegs → Nat} {mBase : Nat → Nat} :
    ∀ (cs : List RIs) {st st' : PSymState} {c : RAMCfg numRegs},
      Fits w (hp + 9 * n + 3200) → SymMatch hp n rBase mBase st c → symExecChunks cs st = some st' →
      SafeAll w cs.flatten c ∧ InstrsTouchedBelow (hp + 9 * n + 3200) cs.flatten c ∧ SymMatch hp n rBase mBase st' (execs cs.flatten c)
  | [], _, _, _, _, hm, hs => by injection hs with hs'; subst hs'; exact ⟨True.intro, True.intro, hm⟩
  | hd :: tl, _, _, _, hfit, hm, hs => by
    simp only [symExecChunks, Option.bind_eq_some_iff] at hs; obtain ⟨st1, h1, h2⟩ := hs
    obtain ⟨hSL, hTL, hmL⟩ := symExec_sound hd hfit hm h1
    obtain ⟨hSR, hTR, hmR⟩ := symExecChunks_sound tl hfit hmL h2
    simp only [List.flatten_cons, safe_app, touch_app, execs_app]; exact ⟨⟨hSL, hSR⟩, ⟨hTL, hTR⟩, hmR⟩

private def symInit : PSymState :=
  ⟨.node (.node (.node (.node (.leaf (.hpOff 0)) .empty) (.node .empty (.leaf (.const 1)))) .empty)
         (.node .empty (.node (.node .empty (.leaf (.auxOff 0))) .empty)), .empty, .empty⟩
private def symPatchChunks : List RIs :=
  [proPatch1, proPatch2, proPatch3, proPatch4, proPatch5, proPatch6, proPatch7, proPatch8,
   proPatch9, proPatch10, proPatch11, proPatch12, proPatch13, proPatch14, proPatch15, proPatch16]
private def symPatchCode : RIs := proPatchAll ++ proPatchRest
private theorem symPatchCode_length : symPatchCode.length = 380 := by simp [symPatchCode]
private theorem symPatchChunks_flatten : symPatchChunks.flatten = symPatchCode := by
  simp [symPatchChunks, symPatchCode, proPatchAll, proPatchRest, List.append_assoc]
private def symFinalOpt : Option PSymState := symExecChunks symPatchChunks symInit

private def allTree : Nat → Nat → (Nat → Bool) → Bool
  | 0, lo, f => f lo | d + 1, lo, f => allTree d lo f && allTree d (lo + 2 ^ d) f

private theorem allTree_iff : ∀ (d lo : Nat) (f : Nat → Bool),
    allTree d lo f = true ↔ ∀ k, lo ≤ k → k < lo + 2 ^ d → f k = true
  | 0, lo, f => by simp only [allTree, Nat.pow_zero]; exact ⟨fun h k h1 h2 => (show k = lo by pm_omega) ▸ h, fun h => h lo le_rfl (by pm_omega)⟩
  | d + 1, lo, f => by
    simp only [allTree, Bool.and_eq_true, allTree_iff d]
    refine ⟨fun ⟨h1, h2⟩ k hk1 hk2 => if hm : k < lo + 2 ^ d then h1 k hk1 hm else h2 k (by pm_omega) (by rw [Nat.pow_succ] at hk2; pm_omega),
      fun h => ⟨fun k h1 h2 => h k h1 (by rw [Nat.pow_succ]; pm_omega), fun k h1 h2 => h k (by pm_omega) (by rw [Nat.pow_succ]; pm_omega)⟩⟩

private def Trie.allAt : Nat → Nat → Nat → Trie → (Nat → SymVal → Bool) → Bool
  | _, _, _, .empty, _ => true
  | 0, k, _, .leaf v, p => p k v
  | d + 1, k, step, .node l r, p =>
    Trie.allAt d k (2 * step) l p && Trie.allAt d (k + step) (2 * step) r p
  | _, _, _, _, _ => true

private theorem Trie.allAt_spec : ∀ (d k step : Nat) (t : Trie) (p : Nat → SymVal → Bool)
    (off : Nat) (v : SymVal),
    Trie.allAt d k step t p = true → Trie.get d t off = some v → off < 2 ^ d →
    p (k + step * off) v = true
  | _, _, _, .empty, _, _, _, _, hg, _ => by simp [Trie.get] at hg
  | 0, k, step, .leaf w, p, off, v, ha, hg, hoff => by
    have hoff0 : off = 0 := by pm_omega
    subst hoff0; simp only [Trie.get, Option.some.injEq] at hg; subst hg
    simpa only [Trie.allAt, Nat.mul_zero, Nat.add_zero] using ha
  | d + 1, k, step, .node l r, p, off, v, ha, hg, hoff => by
    simp only [Trie.allAt, Bool.and_eq_true] at ha
    simp only [Trie.get] at hg
    by_cases hpar : off % 2 = 0
    · simp only [Nat.beq_eq.mpr hpar, ↓reduceIte] at hg
      have h := Trie.allAt_spec d k (2 * step) l p (off / 2) v ha.1 hg (by rw [Nat.pow_succ] at hoff; pm_omega)
      have heq : 2 * step * (off / 2) = step * off := by
        rw [Nat.mul_comm 2 step, Nat.mul_assoc]; congr 1; pm_omega
      rwa [heq] at h
    · have hne : Nat.beq (off % 2) 0 = false := by cases hb : Nat.beq (off % 2) 0 <;> simp_all [Nat.beq_eq]
      simp only [hne] at hg
      have h := Trie.allAt_spec d (k + step) (2 * step) r p (off / 2) v ha.2 hg (by rw [Nat.pow_succ] at hoff; pm_omega)
      have heq : step + 2 * step * (off / 2) = step * off := by
        have h1 : step + 2 * step * (off / 2) = step * (1 + 2 * (off / 2)) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm 2 step, Nat.mul_assoc]
        rw [h1]; congr 1; pm_omega
      rwa [Nat.add_assoc, heq] at h
  | 0, _, _, .node _ _, _, _, _, _, hg, _ => by simp [Trie.get] at hg
  | _ + 1, _, _, .leaf _, _, _, _, _, hg, _ => by simp [Trie.get] at hg

private def pickTag (tag : Nat) (unk : SymVal) : List (Nat × SymVal) → SymVal
  | [] => unk | (t, v) :: ps => if Nat.beq tag t then v else pickTag tag unk ps

private def fastUnkWt (wt : Nat) : Nat :=
  if Nat.beq wt 0 then 103 else if Nat.beq wt 1 then 3 else if Nat.beq wt 2 then 361
  else if Nat.beq wt 3 then 1 else if Nat.beq wt 5 then 2 else 0

private def symKeyTableCell (r key : Nat) : SymVal :=
  if Nat.ble (key + 1) 8 then .const 0
  else
    let tag := key >>> 3; let wt := key &&& 7; let unk := SymVal.const (fastUnkWt wt)
    let rv (v : Nat) := if Nat.beq wt 0 then SymVal.const v else .const 0
    let rc (v : Nat) := if Nat.beq wt 2 then SymVal.const v else .const 0
    let ra (row : Nat) := if Nat.beq wt 2 then SymVal.auxOff (128 * row) else .const 0
    let pk := pickTag tag unk; let eq := Nat.beq r
    if eq 0 then pk [(1, ra 1), (2, ra 2), (3, ra 3)]
    else if eq 1 then pk [(1, rc 252), (2, rv 114), (3, rv 115), (4, ra 4)]
    else if eq 2 then pk [(1, rv 121), (2, rv 105), (3, ra 6), (4, rc 263), (5, rv 106), (6, rc 233)]
    else if eq 3 then if Nat.ble tag 11 then rc (220 + tag) else unk
    else if eq 4 then pk [(1, rv 117), (2, rv 118)]
    else if eq 5 then pk [(1, rv 127), (2, rv 128)]
    else if eq 6 then pk [(1, ra 12), (2, ra 13)]
    else if eq 7 then pk [(1, rc 232)]
    else if eq 8 then pk [(1, rc 232), (2, ra 18)]
    else if eq 9 then pk [(1, rc 232), (2, ra 19)]
    else if eq 10 then pk [(1, rc 232), (3, ra 19)]
    else if eq 11 then pk [(1, rc 232), (2, ra 18), (3, ra 19)]
    else if eq 12 then pk [(1, rv 212), (2, rc 352), (3, rc 354)]
    else if eq 13 then pk [(1, rv 218), (2, rc 358), (3, rc 360)]
    else if eq 14 then pk [(1, rv 107), (2, ra 20)]
    else if eq 15 then pk [(1, rv 107), (2, ra 20), (3, rc 339)]
    else if eq 16 then pk [(1, rv 107), (2, ra 20), (3, rc 339), (4, rc 341)]
    else if eq 17 then pk [(1, rv 107), (2, ra 20), (3, rc 339), (4, rc 341), (5, rc 343)]
    else if eq 18 then pk [(1, rv 206), (2, rc 97), (3, rc 98)]
    else if eq 19 then pk [(1, rv 210), (2, rv 211), (3, rc 102), (4, rv 104)]
    else pk [(1, rc 335), (2, rc 337)]

private def fastBaseCell (r key : Nat) : Nat :=
  if Nat.ble (key + 1) 8 then 0 else if (rowMask r).testBit (key / 8 - 1) then 0 else fastUnkWt (key % 8)
private def fastAfterRow3Aux (off : Nat) : Nat :=
  if Nat.ble 394 off && Nat.ble off 474 && Nat.beq ((off - 394) % 8) 0 then 221 + (off - 394) / 8
  else fastBaseCell (off / 128) (off % 128)
private def fastRowMeta (r : Nat) : Nat :=
  if Nat.beq r 18 then 1 else if Nat.beq r 19 then 2 else if Nat.beq r 20 then 3 else if Nat.beq r 6 then 4
  else if Nat.ble 1 r && Nat.ble r 5 then 8 else if Nat.beq r 12 then 20 else if Nat.beq r 13 then 26 else 0
private def fastRowFlag (r : Nat) : Nat :=
  if Nat.beq r 1 then 1 else if Nat.beq r 2 then 10 else if Nat.beq r 3 then 80 else if Nat.beq r 4 then 6 else 16
private def fastRowOf7 (vt : Nat) : Nat := [7, 7, 8, 11, 8, 10, 9, 9, 11, 8, 9, 8].getD vt 7
private def fastRowOf10 (vt : Nat) : Nat := [14, 14, 16, 15, 16, 16, 14, 15, 17, 17, 17, 14].getD vt 14

private def allKeyPatchOffs : List Nat :=
  [ 10, 18, 26,
    138, 144, 152, 162,
    264, 272, 282, 290, 296, 306,
    520, 528,
    648, 656,
    778, 786,
    906,
    1034, 1042,
    1162, 1170,
    1290, 1306,
    1418, 1426, 1434,
    1544, 1554, 1562,
    1672, 1682, 1690,
    1800, 1810,
    1928, 1938, 1946,
    2056, 2066, 2074, 2082,
    2184, 2194, 2202, 2210, 2218,
    2312, 2322, 2330,
    2440, 2448, 2458, 2464,
    2570, 2578 ]

private def auxSymOf (sf : PSymState) (off : Nat) : SymVal :=
  (Trie.get 12 sf.auxMem off).getD (.const (fastAfterRow3Aux off))
private def hpSymOf (sf : PSymState) (off : Nat) : SymVal :=
  (Trie.get 9 sf.hpMem off).getD (.const 0)

private def chkSymFinal (sf : PSymState) : Bool :=
  allTree 3 0 (fun wt => SymVal.beq (auxSymOf sf (912 + wt)) (.const (fastUnkWt wt))) &&
  allTree 5 0 (fun r => if Nat.ble r 20 then SymVal.beq (auxSymOf sf (128 * r + 126)) (.const (fastRowMeta r)) else true) &&
  allTree 3 0 (fun r => if Nat.ble 1 r && Nat.ble r 5 then SymVal.beq (auxSymOf sf (128 * r + 127)) (.hpOff (fastRowFlag r)) else true) &&
  allTree 4 0 (fun vt => if Nat.ble 1 vt && Nat.ble vt 11 then SymVal.beq (hpSymOf sf (118 + vt)) (.auxOff (128 * fastRowOf7 vt)) else true) &&
  allTree 4 0 (fun vt => if Nat.ble vt 11 then SymVal.beq (auxSymOf sf (2688 + vt)) (.auxOff (128 * fastRowOf10 vt)) else true) &&
  allTree 4 0 (fun vt => if Nat.ble vt 11 then (Trie.get 12 sf.auxMem (2688 + vt)).isSome else true) &&
  (match Trie.get 4 sf.regs 0 with | some v => SymVal.beq v (.hpOff 0) | none => false) &&
  (match Trie.get 4 sf.regs 11 with | some v => SymVal.beq v (.auxOff 0) | none => false) &&
  (Trie.get 4 sf.regs 3).isNone &&
  Trie.allAt 12 0 1 sf.auxMem (fun off v =>
    if Nat.ble (off / 128) 20 && Nat.ble (off % 128 + 1) 126 then
      SymVal.beq v (symKeyTableCell (off / 128) (off % 128))
    else true) &&
  allKeyPatchOffs.all (fun off => (Trie.get 12 sf.auxMem off).isSome)

private theorem symFinalOpt_ok :
    (match symFinalOpt with | some sf => chkSymFinal sf | none => false) = true := by decide

private theorem symFinal_isSome : symFinalOpt.isSome = true := by
  have h := symFinalOpt_ok; cases hopt : symFinalOpt <;> simp [hopt] at h ⊢
private def symFinal : PSymState := symFinalOpt.get symFinal_isSome
private theorem symExecChunks_patch_eq : symExecChunks symPatchChunks symInit = some symFinal := (Option.some_get symFinal_isSome).symm
private def finalHpSym (off : Nat) : SymVal := (Trie.get 9 symFinal.hpMem off).getD (.const 0)
private def finalAuxSym (off : Nat) : SymVal := (Trie.get 12 symFinal.auxMem off).getD (.const (afterRow3Aux off))
private def fastFinalAuxSym (off : Nat) : SymVal := auxSymOf symFinal off

private theorem symFinal_chk : chkSymFinal symFinal = true := by
  have h : (match symExecChunks symPatchChunks symInit with | some sf => chkSymFinal sf | none => false) = true := symFinalOpt_ok
  rw [symExecChunks_patch_eq] at h; exact h

private theorem fastUnkWt_eq (wt : Nat) : fastUnkWt wt = unkWtEntry wt := by
  unfold fastUnkWt unkWtEntry; simp only [Nat.beq_eq]
private theorem fastFinalAuxSym_eq (off : Nat) : fastFinalAuxSym off = finalAuxSym off := by
  have hbc : ∀ r key, fastBaseCell r key = baseCell r key := fun r key => by
    unfold fastBaseCell baseCell; simp only [fastUnkWt_eq, Nat.ble_eq]; split_ifs <;> first | rfl | pm_omega
  unfold fastFinalAuxSym auxSymOf finalAuxSym fastAfterRow3Aux afterRow3Aux
  rw [hbc]; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, and_assoc]
private theorem symKeyTableCell_eval (hp aux r key : Nat) : (symKeyTableCell r key).eval hp aux = keyTableCell aux r key := by
  unfold symKeyTableCell keyTableCell; dsimp only; simp only [fastUnkWt_eq, Nat.ble_eq, Nat.beq_eq]
  by_cases hk8 : key < 8; · simp [hk8, SymVal.eval]
  simp only [show ¬ key + 1 ≤ 8 by pm_omega, hk8, ↓reduceIte]
  by_cases hr20 : r < 20
  · interval_cases r <;> simp +decide only [pickTag, Nat.beq_eq, ↓reduceIte] <;> (repeat split_ifs) <;> simp only [SymVal.eval]
  · repeat rw [ite_eq_right (show r ≠ _ by pm_omega)]
    simp only [pickTag, Nat.beq_eq]; (repeat split_ifs) <;> rfl
private theorem fastRowMeta_eq (r : Nat) : fastRowMeta r = rowMeta126 r := by
  unfold fastRowMeta rowMeta126; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
private theorem fastRowFlag_eq (r : Nat) : fastRowFlag r = rowFlagSlot r := by
  unfold fastRowFlag rowFlagSlot; simp only [Nat.beq_eq]
private theorem fastRowOf7_eq {vt : Nat} (h1 : 1 ≤ vt) (h11 : vt ≤ 11) : fastRowOf7 vt = rowOf 7 vt := by
  interval_cases vt <;> decide
private theorem fastRowOf10_eq {vt : Nat} (h11 : vt ≤ 11) : fastRowOf10 vt = rowOf 10 vt := by
  interval_cases vt <;> decide

private theorem chk_unk_cells : allTree 3 0 (fun wt => SymVal.beq (fastFinalAuxSym (912 + wt)) (.const (fastUnkWt wt))) = true := by
  have h := symFinal_chk; unfold chkSymFinal at h; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1
private theorem chk_meta_cells : allTree 5 0 (fun r => if Nat.ble r 20 then SymVal.beq (fastFinalAuxSym (128 * r + 126)) (.const (fastRowMeta r)) else true) = true := by
  have h := symFinal_chk; unfold chkSymFinal at h; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.2
private theorem chk_flag_cells : allTree 3 0 (fun r => if Nat.ble 1 r && Nat.ble r 5 then SymVal.beq (fastFinalAuxSym (128 * r + 127)) (.hpOff (fastRowFlag r)) else true) = true := by
  have h := symFinal_chk; unfold chkSymFinal at h; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.2
private theorem chk_chk_ptrs : allTree 4 0 (fun vt => if Nat.ble 1 vt && Nat.ble vt 11 then SymVal.beq (finalHpSym (118 + vt)) (.auxOff (128 * fastRowOf7 vt)) else true) = true := by
  have h := symFinal_chk; unfold chkSymFinal at h; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.2
private theorem chk_uc_ptrs : allTree 4 0 (fun vt => if Nat.ble vt 11 then SymVal.beq (fastFinalAuxSym (2688 + vt)) (.auxOff (128 * fastRowOf10 vt)) else true) = true := by
  have h := symFinal_chk; unfold chkSymFinal at h; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.2
private theorem chk_uc_some : allTree 4 0 (fun vt => if Nat.ble vt 11 then (Trie.get 12 symFinal.auxMem (2688 + vt)).isSome else true) = true := by
  have h := symFinal_chk; unfold chkSymFinal at h; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.2
private theorem symFinal_regHp : Trie.get 4 symFinal.regs 0 = some (.hpOff 0) := by
  have h := symFinal_chk; unfold chkSymFinal at h; simp only [Bool.and_eq_true] at h
  have h0 := h.1.1.1.1.2; cases hg : Trie.get 4 symFinal.regs 0 with
  | none => simp [hg] at h0
  | some v => simp only [hg] at h0; rw [SymVal.eq_of_beq h0]
private theorem symFinal_rAcc : Trie.get 4 symFinal.regs 11 = some (.auxOff 0) := by
  have h := symFinal_chk; unfold chkSymFinal at h; simp only [Bool.and_eq_true] at h
  have h0 := h.1.1.1.2; cases hg : Trie.get 4 symFinal.regs 11 with
  | none => simp [hg] at h0
  | some v => simp only [hg] at h0; rw [SymVal.eq_of_beq h0]
private theorem symFinal_rMask : Trie.get 4 symFinal.regs 3 = none := by
  have h := symFinal_chk; unfold chkSymFinal at h; simp only [Bool.and_eq_true] at h
  exact Option.isNone_iff_eq_none.mp h.1.1.2

private def pickTagEntry (tag : Nat) : List (Nat × Nat × SymVal) → Option (Nat × SymVal)
  | [] => none
  | (t, wt0, v) :: ps => if Nat.beq tag t then some (wt0, v) else pickTagEntry tag ps

private def rowTagEntry (r tag : Nat) : Option (Nat × SymVal) :=
  let eq := Nat.beq r
  let pk := pickTagEntry tag
  if eq 0 then pk [(1, 2, .auxOff 128), (2, 2, .auxOff 256), (3, 2, .auxOff 384)]
  else if eq 1 then pk [(1, 2, .const 252), (2, 0, .const 114), (3, 0, .const 115), (4, 2, .auxOff 512)]
  else if eq 2 then pk [(1, 0, .const 121), (2, 0, .const 105), (3, 2, .auxOff 768), (4, 2, .const 263), (5, 0, .const 106), (6, 2, .const 233)]
  else if eq 3 then none
  else if eq 4 then pk [(1, 0, .const 117), (2, 0, .const 118)]
  else if eq 5 then pk [(1, 0, .const 127), (2, 0, .const 128)]
  else if eq 6 then pk [(1, 2, .auxOff 1536), (2, 2, .auxOff 1664)]
  else if eq 7 then pk [(1, 2, .const 232)]
  else if eq 8 then pk [(1, 2, .const 232), (2, 2, .auxOff 2304)]
  else if eq 9 then pk [(1, 2, .const 232), (2, 2, .auxOff 2432)]
  else if eq 10 then pk [(1, 2, .const 232), (3, 2, .auxOff 2432)]
  else if eq 11 then pk [(1, 2, .const 232), (2, 2, .auxOff 2304), (3, 2, .auxOff 2432)]
  else if eq 12 then pk [(1, 0, .const 212), (2, 2, .const 352), (3, 2, .const 354)]
  else if eq 13 then pk [(1, 0, .const 218), (2, 2, .const 358), (3, 2, .const 360)]
  else if eq 14 then pk [(1, 0, .const 107), (2, 2, .auxOff 2560)]
  else if eq 15 then pk [(1, 0, .const 107), (2, 2, .auxOff 2560), (3, 2, .const 339)]
  else if eq 16 then pk [(1, 0, .const 107), (2, 2, .auxOff 2560), (3, 2, .const 339), (4, 2, .const 341)]
  else if eq 17 then pk [(1, 0, .const 107), (2, 2, .auxOff 2560), (3, 2, .const 339), (4, 2, .const 341), (5, 2, .const 343)]
  else if eq 18 then pk [(1, 0, .const 206), (2, 2, .const 97), (3, 2, .const 98)]
  else if eq 19 then pk [(1, 0, .const 210), (2, 0, .const 211), (3, 2, .const 102), (4, 0, .const 104)]
  else pk [(1, 2, .const 335), (2, 2, .const 337)]

private theorem symKeyTableCell_eq_rowTagEntry (r key : Nat) (hr : r ≤ 20) (hr3 : r ≠ 3) (hk8 : ¬ key < 8) :
    symKeyTableCell r key =
      match rowTagEntry r (key / 8) with
      | none => .const (fastUnkWt (key % 8))
      | some (wt0, v) => if key % 8 = wt0 then v else .const 0 := by
  have hshr : key >>> 3 = key / 8 := Nat.shiftRight_eq_div_pow key 3
  have hand : key &&& 7 = key % 8 := by simpa using (Nat.and_two_pow_sub_one_eq_mod key 3)
  unfold symKeyTableCell rowTagEntry
  simp only [hshr, hand, Nat.ble_eq, show ¬ key + 1 ≤ 8 by pm_omega, ↓reduceIte]
  interval_cases r
  all_goals (try contradiction)
  all_goals (
    simp only [Nat.beq_eq, Nat.reduceEqDiff, Nat.reduceMul, ↓reduceIte, pickTagEntry, pickTag]
    split_ifs <;> simp [*])

private theorem chk_rowTagDef :
    allTree 5 0 (fun r =>
      if Nat.ble r 20 && !Nat.beq r 3 then
        allTree 4 0 (fun tag =>
          if Nat.ble 1 tag then
            match rowTagEntry r tag with
            | none => !(rowMask r).testBit (tag - 1)
            | some (wt0, _) => (rowMask r).testBit (tag - 1) && allKeyPatchOffs.contains (128 * r + 8 * tag + wt0)
          else true)
      else true) = true := by decide

private theorem key_default_eq (r key : Nat) (hr : r ≤ 20) (hk : key < 126)
    (hnp : ∀ off ∈ allKeyPatchOffs, 128 * r + key ≠ off) :
    SymVal.const (fastAfterRow3Aux (128 * r + key)) = symKeyTableCell r key := by
  have hdiv : (128 * r + key) / 128 = r := by pm_omega
  have hmod : (128 * r + key) % 128 = key := by pm_omega
  by_cases hk8 : key < 8
  · have h394 : ¬(394 ≤ 128 * r + key ∧ 128 * r + key ≤ 474 ∧ (128 * r + key - 394) % 8 = 0) := by pm_omega
    unfold fastAfterRow3Aux fastBaseCell symKeyTableCell
    simp only [Nat.ble_eq, Nat.beq_eq, Bool.and_eq_true, hmod, show key + 1 ≤ 8 by pm_omega, ↓reduceIte]
    split_ifs with h
    · exfalso; exact h394 ⟨h.1.1, h.1.2, h.2⟩
    · rfl
  · by_cases hr3 : r = 3
    · subst hr3
      have hshr : key >>> 3 = key / 8 := Nat.shiftRight_eq_div_pow key 3
      have hand : key &&& 7 = key % 8 := by simpa using (Nat.and_two_pow_sub_one_eq_mod key 3)
      unfold fastAfterRow3Aux fastBaseCell symKeyTableCell
      simp only [hshr, hand, Nat.ble_eq, Nat.beq_eq, Nat.reduceEqDiff, Bool.and_eq_true, hdiv, hmod,
        show ¬ key + 1 ≤ 8 by pm_omega, ↓reduceIte]
      have hmask3 : ∀ t, t < 11 → (rowMask 3).testBit t = true := by decide
      have hmask3_hi : ∀ t, 11 ≤ t → t < 16 → (rowMask 3).testBit t = false := by decide
      by_cases ht11 : key / 8 ≤ 11
      · have htb : (rowMask 3).testBit (key / 8 - 1) = true := hmask3 _ (by pm_omega)
        simp only [ht11, htb, ↓reduceIte]
        by_cases hwt2 : key % 8 = 2
        · have hk10 : 10 ≤ key := by pm_omega
          have hcond : (394 ≤ 128 * 3 + key ∧ 128 * 3 + key ≤ 474) ∧ (128 * 3 + key - 394) % 8 = 0 :=
            ⟨⟨by pm_omega, by pm_omega⟩, by pm_omega⟩
          simp only [hwt2, hcond, and_self, ↓reduceIte]; congr 1; pm_omega
        · have hcond : ¬((394 ≤ 128 * 3 + key ∧ 128 * 3 + key ≤ 474) ∧ (128 * 3 + key - 394) % 8 = 0) := by pm_omega
          simp only [hwt2, hcond, ↓reduceIte]
      · have htb : (rowMask 3).testBit (key / 8 - 1) = false := hmask3_hi _ (by pm_omega) (by pm_omega)
        have hcond : ¬((394 ≤ 128 * 3 + key ∧ 128 * 3 + key ≤ 474) ∧ (128 * 3 + key - 394) % 8 = 0) := by pm_omega
        simp only [ht11, htb, hcond, Bool.false_eq_true, ↓reduceIte]
    · rw [symKeyTableCell_eq_rowTagEntry r key hr hr3 hk8]
      have h394 : ¬((394 ≤ 128 * r + key ∧ 128 * r + key ≤ 474) ∧ (128 * r + key - 394) % 8 = 0) := by pm_omega
      unfold fastAfterRow3Aux fastBaseCell
      simp only [Nat.ble_eq, Nat.beq_eq, Bool.and_eq_true, hdiv, hmod, h394,
        show ¬ key + 1 ≤ 8 by pm_omega, ↓reduceIte]
      have hrt := (allTree_iff 5 0 _).mp chk_rowTagDef r (by pm_omega) (by pm_omega)
      have hne3 : Nat.beq r 3 = false := by cases hb : Nat.beq r 3 <;> simp_all [Nat.beq_eq]
      have hrcond : (Nat.ble r 20 && !Nat.beq r 3) = true := by simp [Nat.ble_eq, hr, hne3]
      simp only [hrcond, ↓reduceIte] at hrt
      have htag := (allTree_iff 4 0 _).mp hrt (key / 8) (by pm_omega) (by pm_omega)
      have htcond : Nat.ble 1 (key / 8) = true := by simp [Nat.ble_eq]; pm_omega
      simp only [htcond, ↓reduceIte] at htag
      cases he : rowTagEntry r (key / 8) with
      | none =>
        simp only [he, Bool.not_eq_true'] at htag
        simp [htag]
      | some p =>
        rcases p with ⟨wt0, v⟩
        simp only [he, Bool.and_eq_true] at htag
        simp only [htag.1, ↓reduceIte]
        by_cases hwt : key % 8 = wt0
        · exfalso
          have hmem : 128 * r + 8 * (key / 8) + wt0 ∈ allKeyPatchOffs := List.contains_iff_mem.mp htag.2
          exact hnp _ hmem (by pm_omega)
        · simp [hwt]

private theorem key_cells_eq (r key : Nat) (hr : r ≤ 20) (hk : key < 126) :
    fastFinalAuxSym (128 * r + key) = symKeyTableCell r key := by
  have h := symFinal_chk; unfold chkSymFinal at h; simp only [Bool.and_eq_true] at h
  have hall := h.1.2; have hpat := h.2
  unfold fastFinalAuxSym auxSymOf
  cases hg : Trie.get 12 symFinal.auxMem (128 * r + key) with
  | some v =>
    simp only [Option.getD_some]
    have hp := Trie.allAt_spec 12 0 1 symFinal.auxMem _ (128 * r + key) v hall hg (by pm_omega)
    simp only [Nat.one_mul, Nat.zero_add, show (128 * r + key) / 128 = r by pm_omega,
      show (128 * r + key) % 128 = key by pm_omega, Nat.ble_eq,
      hr, show key + 1 ≤ 126 by pm_omega, and_self, ↓reduceIte] at hp
    exact SymVal.eq_of_beq hp
  | none =>
    simp only [Option.getD_none]
    refine key_default_eq r key hr hk fun off hoff heq => ?_
    have hs := List.all_eq_true.mp hpat off hoff
    rw [← heq, hg] at hs; simp at hs

end SymEval

/-! ## 3. Step-by-step `DetTB` proofs of `proSetup`, `symPatchCode`, `proFin`, and `spqrPrologue` -/

section PrologueProof

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs} {fp hp x n q0 : Nat} {m0 : Nat → Nat}

local notation "PDT" => DetTAt (spec := spec) w M p
local notation "PTB" => DetTB (spec := spec) w M p

local macro "psafe" hw:term:max hfit:term:max "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (csym_eval [$ls,*]; (try repeat' with_reducible refine And.intro ?_ ?_); all_goals first
    | exact True.intro | with_reducible assumption | (apply fits_mono $hfit; pm_omega) | (apply fits_64 $hw; pm_omega)))

local macro "ptouch" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (csym_eval [$ls,*]; (try repeat' with_reducible refine And.intro ?_ ?_); all_goals first | exact True.intro | pm_omega))

local macro "pstep" la:term:max hb:term:max hw:term:max hfit:term:max "[" ds:Lean.Parser.Tactic.simpLemma,* "]"
    "[" ls:Lean.Parser.Tactic.simpLemma,* "]" " => " c1:ident hq:ident hr:ident hm:ident : tactic =>
  `(tactic| refine detTAt_csym $la $hb (by (try dsimp only [$ds,*]); csym_run)
      (by psafe $hw $hfit [$ls,*]) (by ptouch [$ls,*]) (fun $c1 $hq $hr $hm => ?_))

local macro "pstep_ns" la:term:max hb:term:max hw:term:max hfit:term:max "[" ds:Lean.Parser.Tactic.simpLemma,* "]"
    "[" ls:Lean.Parser.Tactic.simpLemma,* "]" " => " c1:ident hq:ident hr:ident hm:ident : tactic =>
  `(tactic| refine detTAt_csym_ns $la $hb (by (try dsimp only [$ds,*]); csym_run)
      (by psafe $hw $hfit [$ls,*]) (by ptouch [$ls,*]) (fun $c1 $hq $hr $hm => ?_))

local macro "pend" hb:term:max hw:term:max hfit:term:max "[" ds:Lean.Parser.Tactic.simpLemma,* "]"
    "[" ls:Lean.Parser.Tactic.simpLemma,* "]" " => " c1:ident hq:ident hr:ident hm:ident : tactic =>
  `(tactic| refine detTAt_csym_end $hb (by (try dsimp only [$ds,*]); csym_run)
      (by psafe $hw $hfit [$ls,*]) (by ptouch [$ls,*]) (fun $c1 $hq $hr $hm => ?_)
      (hL := by first | rfl | simp) (hT := by first | pm_omega | (simp; try pm_omega)))

local macro "pend_ns" hb:term:max hw:term:max hfit:term:max "[" ds:Lean.Parser.Tactic.simpLemma,* "]"
    "[" ls:Lean.Parser.Tactic.simpLemma,* "]" " => " c1:ident hq:ident hr:ident hm:ident : tactic =>
  `(tactic| refine detTAt_csym_ns_end $hb (by (try dsimp only [$ds,*]); csym_run)
      (by psafe $hw $hfit [$ls,*]) (by ptouch [$ls,*]) (fun $c1 $hq $hr $hm => ?_)
      (hL := by first | rfl | simp) (hT := by first | pm_omega | (simp; try pm_omega)))

private theorem upd8_out {m : Nat → Nat} {b v0 v1 v2 v3 v4 v5 v6 v7 a : Nat} (h : a < b ∨ b + 8 ≤ a) :
    Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update m b v0) (b + 1) v1) (b + 2) v2)
        (b + 3) v3) (b + 4) v4) (b + 5) v5) (b + 6) v6) (b + 7) v7 a = m a := by
  repeat rw [Function.update_of_ne (by pm_omega)]

private theorem upd8_in {m : Nat → Nat} {b v0 v1 v2 v3 v4 v5 v6 v7 a : Nat} (h1 : b ≤ a) (h2 : a < b + 8) :
    Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update m b v0) (b + 1) v1) (b + 2) v2)
        (b + 3) v3) (b + 4) v4) (b + 5) v5) (b + 6) v6) (b + 7) v7 a =
    match a - b with | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4 | 5 => v5 | 6 => v6 | _ => v7 := by
  have hd : a - b < 8 := by pm_omega
  have ha : a = b + (a - b) := by pm_omega
  generalize a - b = k at hd ha; subst ha
  interval_cases k <;> simp (discharger := pm_omega) only [Nat.add_zero, Function.update_of_ne, Function.update_self]

private structure ScratchAfterMeta (hp fp x n : Nat) (m0 mem : Nat → Nat) : Prop where
  mem_low : ∀ a, a < hp → mem a = m0 a
  mem_gen : mem hp = 1
  mem_z1  : ∀ k, 1 ≤ k → k ≤ 113 → mem (hp + k) = 0
  mem_114 : mem (hp + 114) = n
  mem_115 : mem (hp + 115) = fp
  mem_116 : mem (hp + 116) = hp
  mem_117 : mem (hp + 117) = x + 1
  mem_118 : mem (hp + 118) = hp + 400 + 3 * n
  mem_z2  : ∀ k, 119 ≤ k → k ≤ 152 → mem (hp + k) = 0
  mem_254 : mem (hp + 254) = (hp + 400 + 3 * n) + 912
  mem_255 : mem (hp + 255) = (hp + 400 + 3 * n) + 2688

private theorem ScratchAfterMeta.of_eq {m1 m2 : Nat → Nat} (hs : ScratchAfterMeta hp fp x n m0 m1)
    (h : ∀ a, a ≤ hp + 152 ∨ a = hp + 254 ∨ a = hp + 255 → m2 a = m1 a) : ScratchAfterMeta hp fp x n m0 m2 :=
  ⟨fun a ha => (h a (by pm_omega)).trans (hs.mem_low a ha), (h hp (by pm_omega)).trans hs.mem_gen,
   fun j h1 h2 => (h _ (by pm_omega)).trans (hs.mem_z1 j h1 h2), (h _ (by pm_omega)).trans hs.mem_114,
   (h _ (by pm_omega)).trans hs.mem_115, (h _ (by pm_omega)).trans hs.mem_116, (h _ (by pm_omega)).trans hs.mem_117,
   (h _ (by pm_omega)).trans hs.mem_118, fun j h1 h2 => (h _ (by pm_omega)).trans (hs.mem_z2 j h1 h2),
   (h _ (by pm_omega)).trans hs.mem_254, (h _ (by pm_omega)).trans hs.mem_255⟩

private structure ProBase (w fp hp x n q0 : Nat) (m0 : Nat → Nat)
    (q : Nat) (regs : Fin numRegs → Nat) (mem : Nat → Nat) : Prop where
  q_eq : q = q0
  hp_ : regs regHp = hp
  mask : regs rMask = 2 ^ w - 1
  acc : regs rAcc = hp + 400 + 3 * n
  shift : regs rShift = 1
  buf : regs rBuf = 0
  scr : ScratchAfterMeta hp fp x n m0 mem

private structure ProLoopC (hp : Nat) (regs : Fin numRegs → Nat) (mem : Nat → Nat) : Prop where
  pos : regs rPos = 103
  end_ : regs rEnd = 3
  ptr : regs rPtr = 361
  fp_ : regs regFp = 2
  masks : ∀ r, r < 21 → mem (hp + 200 + r) = rowMask r

private def proBaseRegs : List (Fin numRegs) := [regHp, rMask, rAcc, rShift, rBuf]
private def proLoopRegs : List (Fin numRegs) := [rPos, rEnd, rPtr, regFp]
private def innerKeepRegs : List (Fin numRegs) :=
  [regHp, rMask, rAcc, rShift, rBuf, rPos, rEnd, rPtr, regFp, rMode, rRem, t2, rW]

private theorem proBase_csym {regs : RamSymExec.SymExec.SymRegs numRegs} {c c1 : RAMCfg numRegs}
    (hB : ProBase w fp hp x n q0 m0 c.queries c.data.regs c.data.mem) (hq : c1.queries = c.queries)
    (hr : c1.data.regs = RamSymExec.SymExec.SymRegs.eval regs c.data) (hScr : ScratchAfterMeta hp fp x n m0 c1.data.mem)
    (hk : proBaseRegs.all (fun r => !RamSymExec.SymExec.SymRegs.hasReg regs r) = true := by rfl) :
    ProBase w fp hp x n q0 m0 c1.queries c1.data.regs c1.data.mem :=
  let kp := keepReg_csym (rs := proBaseRegs) hr hk
  ⟨hq.trans hB.q_eq, (kp.get regHp).trans hB.hp_, (kp.get rMask).trans hB.mask,
   (kp.get rAcc).trans hB.acc, (kp.get rShift).trans hB.shift, (kp.get rBuf).trans hB.buf, hScr⟩

private theorem proLoopC_csym {regs : RamSymExec.SymExec.SymRegs numRegs} {c c1 : RAMCfg numRegs}
    (hL : ProLoopC hp c.data.regs c.data.mem) (hr : c1.data.regs = RamSymExec.SymExec.SymRegs.eval regs c.data)
    (hM : ∀ r, r < 21 → c1.data.mem (hp + 200 + r) = rowMask r)
    (hk : proLoopRegs.all (fun r => !RamSymExec.SymExec.SymRegs.hasReg regs r) = true := by rfl) :
    ProLoopC hp c1.data.regs c1.data.mem :=
  let kp := keepReg_csym (rs := proLoopRegs) hr hk
  ⟨(kp.get rPos).trans hL.pos, (kp.get rEnd).trans hL.end_, (kp.get rPtr).trans hL.ptr, (kp.get regFp).trans hL.fp_, hM⟩

private theorem proLoop_detTAt {o oL lb L tB T B : Nat} {rCnt : Fin numRegs}
    {body : RIs} {c : RAMCfg numRegs} (Inv : Nat → RAMCfg numRegs → Prop)
    {Post : RAMCfg numRegs → Prop} (hb : BlockAt p oL (SpqrStateParse.loopCode (.eq rCnt rBuf) body oL))
    (hlb : body.length = lb := by rfl) (hcnt : ∀ k c', Inv k c' → c'.data.regs rCnt = k ∧ c'.data.regs rBuf = 0)
    (hgoto : ∀ k c' pc', Inv k c' → Inv k (goto c' pc')) (m : Nat) (h0 : Inv m c)
    (hbody : ∀ k c', k < m → Inv (k + 1) c' → BlockAt p (oL + 1) body → PDT (oL + 1) lb c' (Inv k) tB B)
    (hCont : ∀ c1, Inv 0 c1 → PDT (oL + (lb + 2)) (L - (lb + 2)) c1 Post (T - ((tB + 2) * m + 1)) B)
    (ho : oL = o := by pm_omega) (hL : lb + 2 ≤ L := by pm_omega) (hT : (tB + 2) * m + 1 ≤ T := by pm_omega) :
    PDT o L c Post T B := by
  subst ho; obtain ⟨hbr, hbB, hjmp⟩ := loopParts lb (by simpa only [SpqrStateParse.loopCode, hlb] using hb) hlb
  exact detTAt_while (.eq rCnt rBuf) (fun k c' => k ≤ m ∧ Inv k c') (fun k => k) (fun k => (tB + 2) * k + 1)
    hbr hjmp (fun _ _ _ ⟨hle, hi⟩ => ⟨hle, hgoto _ _ _ hi⟩) m ⟨le_rfl, h0⟩
    (fun a ha => ⟨by pm_omega, fun c' _ ⟨_, hi⟩ => by obtain ⟨h1, h2⟩ := hcnt a c' hi; simp [condHolds, h1, h2, ha]⟩)
    (fun a hpos => ⟨fun c' _ ⟨_, hi⟩ => by obtain ⟨h1, h2⟩ := hcnt a c' hi; simp [condHolds, h1, h2]; pm_omega,
      a - 1, tB, by pm_omega, by cases a with | zero => pm_omega | succ _ => simp [Nat.mul_add]; pm_omega,
      fun c' ⟨_, hi⟩ => detTAt_mono (hbody (a - 1) c' (by pm_omega) (by rwa [Nat.sub_add_cancel hpos]) hbB)
        (fun _ h' => ⟨by pm_omega, h'⟩) rfl le_rfl le_rfl⟩)
    (fun _ c1 h0' ⟨_, hi⟩ => hCont c1 (h0' ▸ hi)) hL hT

private def InvZ (w fp hp x n q0 : Nat) (m0 : Nat → Nat) (rem : Nat) (c : RAMCfg numRegs) : Prop :=
  rem ≤ 19 ∧ c.queries = q0 ∧ c.data.regs regHp = hp ∧ c.data.regs rW = w ∧ c.data.regs rMask = 2 ^ w - 1 ∧
  c.data.regs rDepth = n ∧ c.data.regs rEnd = fp ∧ c.data.regs rPos = x + 1 ∧ c.data.regs rShift = 1 ∧
  c.data.regs rBuf = 0 ∧ c.data.regs rRem = rem ∧ c.data.regs t1 = hp + 1 + 8 * (19 - rem) ∧
  c.data.mem hp = 1 ∧ (∀ k, 1 ≤ k → k ≤ 8 * (19 - rem) → c.data.mem (hp + k) = 0) ∧ (∀ a, a < hp → c.data.mem a = m0 a)

private def InvOuter (w fp hp x n q0 : Nat) (m0 : Nat → Nat) (rem : Nat) (c : RAMCfg numRegs) : Prop :=
  let aux := hp + 400 + 3 * n
  rem ≤ 21 ∧ ProBase w fp hp x n q0 m0 c.queries c.data.regs c.data.mem ∧ ProLoopC hp c.data.regs c.data.mem ∧
  c.data.regs rMode = hp + 200 + (21 - rem) ∧ c.data.regs t1 = aux + 128 * (21 - rem) ∧ c.data.regs rRem = rem ∧
  (∀ r key, r < 21 - rem → key < 128 → c.data.mem (aux + 128 * r + key) = baseCell r key)

private def InvInner (w fp hp x n q0 r outerRem : Nat) (m0 : Nat → Nat) (wrem : Nat) (c : RAMCfg numRegs) : Prop :=
  let aux := hp + 400 + 3 * n
  wrem ≤ 15 ∧ ProBase w fp hp x n q0 m0 c.queries c.data.regs c.data.mem ∧ ProLoopC hp c.data.regs c.data.mem ∧
  c.data.regs rMode = hp + 200 + r ∧ c.data.regs rRem = outerRem ∧
  c.data.regs t1 = aux + 128 * r + 8 + 8 * (15 - wrem) ∧ c.data.regs t2 = (rowMask r) >>> (15 - wrem) ∧ c.data.regs rW = wrem ∧
  (∀ r' key, r' < r → key < 128 → c.data.mem (aux + 128 * r' + key) = baseCell r' key) ∧
  (∀ key, key < 8 + 8 * (15 - wrem) → c.data.mem (aux + 128 * r + key) = baseCell r key)

private def InvRow3 (w fp hp x n q0 : Nat) (m0 : Nat → Nat) (rem : Nat) (c : RAMCfg numRegs) : Prop :=
  let aux := hp + 400 + 3 * n
  rem ≤ 11 ∧ ProBase w fp hp x n q0 m0 c.queries c.data.regs c.data.mem ∧ c.data.regs rPos = 8 ∧
  c.data.regs t2 = aux + 394 + 8 * (11 - rem) ∧ c.data.regs t3 = 221 + (11 - rem) ∧ c.data.regs rRem = rem ∧
  (∀ off, off < 2688 → c.data.mem (aux + off) =
    if 394 ≤ off ∧ off < 394 + 8 * (11 - rem) ∧ (off - 394) % 8 = 0 then 221 + (off - 394) / 8
    else baseCell (off / 128) (off % 128))

private def proMeta1 := proMeta.take 14
private def proMeta2 := proMeta.drop 14
private def proMaskA1 := proMaskSetupA.take 12
private def proMaskA2 := proMaskSetupA.drop 12
private def proMaskB1 := proMaskSetupB.take 14
private def proMaskB2 := proMaskSetupB.drop 14

private theorem proMeta_detTB (o : Nat) (hb : BlockAt p o proMeta) (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * n + 3200)) :
    PTB o 27 (InvZ w fp hp x n q0 m0 0)
      (fun _ c' => ProBase w fp hp x n q0 m0 c'.queries c'.data.regs c'.data.mem) 27 (fun _ => hp + 9 * n + 3200) := by
  have _ := hw
  have haux : hp + (n * 3 + 400) = hp + 400 + 3 * n := by pm_omega
  have h2688 : 21 * 128 = 2688 := rfl
  obtain ⟨hbM1, hbM2⟩ := spqr_split (oB := o + 14) (la := 14) (show BlockAt p o (proMeta1 ++ proMeta2) from hb)
  refine detTAt_intro fun c0 ⟨_, hq, hH, _, hM, hD, hE, hP, hS, hB, _, _, hgen, hz, hlow⟩ => ?_
  pstep 14 hbM1 hw hfit [proMeta1, proMeta, List.take] [hH, hD, hS, haux] => c1a hq1a hr1a hm1a
  csym_eval [hH, hD, hE, hP, hS, Nat.add_assoc, Nat.reduceAdd] at hm1a
  have hH1a := (csym_reg_keep hr1a regHp).trans hH; have hM1a := (csym_reg_keep hr1a rMask).trans hM
  have hS1a := (csym_reg_keep hr1a rShift).trans hS; have hB1a := (csym_reg_keep hr1a rBuf).trans hB
  have ht2_1a : c1a.data.regs t2 = hp + 117 := by csym_reg hr1a [hH, hS, Nat.add_assoc, Nat.reduceAdd]
  have hA1a : c1a.data.regs rAcc = hp + 400 + 3 * n := by csym_reg hr1a [hH, hD, haux]
  pend hbM2 hw hfit [proMeta2, proMeta, List.drop] [hH1a, hS1a, ht2_1a, hA1a, h2688] => c1 hq1 hr1 hm1
  csym_eval [hH1a, hS1a, ht2_1a, hA1a, h2688, Nat.add_assoc, Nat.reduceAdd] at hm1
  have hne : ∀ a, a < hp + 114 ∨ (hp + 118 < a ∧ a < hp + 254) → c1.data.mem a = c0.data.mem a :=
    fun a ha => by rw [hm1, hm1a]; simp (discharger := pm_omega) only [Function.update_of_ne]
  exact ⟨hq1.trans (hq1a.trans hq), (csym_reg_keep hr1 regHp).trans hH1a, (csym_reg_keep hr1 rMask).trans hM1a,
    (csym_reg_keep hr1 rAcc).trans hA1a, (csym_reg_keep hr1 rShift).trans hS1a, (csym_reg_keep hr1 rBuf).trans hB1a,
    ⟨fun a ha => (hne a (by pm_omega)).trans (hlow a ha), (hne hp (by pm_omega)).trans hgen,
     fun k h1 h2 => (hne _ (by pm_omega)).trans (hz k h1 (by pm_omega)),
     by rw [hm1, hm1a]; simp (discharger := pm_omega) only [Function.update_of_ne, Function.update_self],
     by rw [hm1, hm1a]; simp (discharger := pm_omega) only [Function.update_of_ne, Function.update_self],
     by rw [hm1, hm1a]; simp (discharger := pm_omega) only [Function.update_of_ne, Function.update_self],
     by rw [hm1, hm1a]; simp (discharger := pm_omega) only [Function.update_of_ne, Function.update_self],
     by rw [hm1]; simp (discharger := pm_omega) only [Function.update_of_ne, Function.update_self]; clear * -; pm_omega,
     fun k h1 h2 => (hne _ (by pm_omega)).trans (hz k (by pm_omega) h2),
     by rw [hm1]; simp (discharger := pm_omega) only [Function.update_of_ne, Function.update_self]; clear * -; pm_omega,
     by rw [hm1, Function.update_self]; clear * -; pm_omega⟩⟩

private theorem proMask_detTB (o : Nat) (hb : BlockAt p o (proMaskSetupA ++ proMaskSetupB ++ proMaskInit))
    (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * n + 3200)) :
    PTB o 60 (fun c => ProBase w fp hp x n q0 m0 c.queries c.data.regs c.data.mem)
      (fun _ c' => InvOuter w fp hp x n q0 m0 21 c') 60 (fun _ => hp + 9 * n + 3200) := by
  have _ := hw; have h2048 : 1 <<< 11 = 2048 := rfl
  obtain ⟨hbAB, hbInit⟩ := spqr_split (oB := o + 52) (la := 52) hb
  obtain ⟨hbA, hbB⟩ := spqr_split (oB := o + 24) (la := 24) hbAB
  obtain ⟨hbA1, hbA2⟩ := spqr_split (oB := o + 12) (la := 12) (show BlockAt p o (proMaskA1 ++ proMaskA2) from hbA)
  obtain ⟨hbB1, hbB2⟩ := spqr_split (oB := o + 38) (la := 14) (show BlockAt p (o + 24) (proMaskB1 ++ proMaskB2) from hbB)
  refine detTAt_intro fun c1 hB1 => ?_
  pstep 12 hbA1 hw hfit [proMaskA1, proMaskSetupA, List.take] [hB1.hp_, hB1.shift] => c2a hq2a hr2a hm2a
  csym_eval [hB1.hp_, hB1.shift, Nat.add_assoc, Nat.reduceAdd] at hm2a
  have hB2a := proBase_csym hB1 hq2a hr2a (hB1.scr.of_eq fun a ha => by rw [hm2a]; simp (discharger := pm_omega) only [Function.update_of_ne])
  have ht1_2a : c2a.data.regs t1 = hp + 203 := by csym_reg hr2a [hB1.hp_, hB1.shift, Nat.add_assoc, Nat.reduceAdd]
  have hP2a : c2a.data.regs rPos = 15 := by csym_reg hr2a []
  have hE2a : c2a.data.regs rEnd = 7 := by csym_reg hr2a []
  have hPtr2a : c2a.data.regs rPtr = 3 := by csym_reg hr2a []
  pstep 12 hbA2 hw hfit [proMaskA2, proMaskSetupA, List.drop] [hB2a.shift, ht1_2a, h2048] => c2 hq2 hr2 hm2
  csym_eval [hB2a.shift, ht1_2a, hPtr2a, h2048, Nat.add_assoc, Nat.reduceAdd] at hm2
  have hB2 := proBase_csym hB2a hq2 hr2 (hB2a.scr.of_eq fun a ha => by rw [hm2]; simp (discharger := pm_omega) only [Function.update_of_ne])
  have ht1_2 : c2.data.regs t1 = hp + 207 := by csym_reg hr2 [hB2a.shift, ht1_2a, Nat.add_assoc, Nat.reduceAdd]
  have hP2 := (csym_reg_keep hr2 rPos).trans hP2a; have hE2 := (csym_reg_keep hr2 rEnd).trans hE2a
  have hPtr2 := (csym_reg_keep hr2 rPtr).trans hPtr2a
  have hm8 : ∀ r, r < 8 → c2.data.mem (hp + 200 + r) = rowMask r := fun r hr => by
    rw [hm2, hm2a]; interval_cases r <;> simp only [Nat.add_assoc, Nat.reduceAdd] <;>
      simp (discharger := pm_omega) only [Function.update_of_ne, Function.update_self] <;> decide
  pstep 14 hbB1 hw hfit [proMaskB1, proMaskSetupB, List.take] [hB2.shift, ht1_2] => c3a hq3a hr3a hm3a
  csym_eval [hB2.shift, ht1_2, hE2, hPtr2, Nat.add_assoc, Nat.reduceAdd] at hm3a
  have hB3a := proBase_csym hB2 hq3a hr3a (hB2.scr.of_eq fun a ha => by rw [hm3a]; simp (discharger := pm_omega) only [Function.update_of_ne])
  have ht1_3a : c3a.data.regs t1 = hp + 214 := by csym_reg hr3a [hB2.shift, ht1_2, Nat.add_assoc, Nat.reduceAdd]
  have hP3a := (csym_reg_keep hr3a rPos).trans hP2; have hE3a := (csym_reg_keep hr3a rEnd).trans hE2
  have hPtr3a := (csym_reg_keep hr3a rPtr).trans hPtr2
  pstep 14 hbB2 hw hfit [proMaskB2, proMaskSetupB, List.drop] [hB3a.shift, ht1_3a] => c3 hq3 hr3 hm3
  csym_eval [hB3a.shift, ht1_3a, hP3a, hE3a, hPtr3a, Nat.add_assoc, Nat.reduceAdd] at hm3
  have hB3 := proBase_csym hB3a hq3 hr3 (hB3a.scr.of_eq fun a ha => by rw [hm3]; simp (discharger := pm_omega) only [Function.update_of_ne])
  have hm21 : ∀ r, r < 21 → c3.data.mem (hp + 200 + r) = rowMask r := fun r hr => by
    rw [hm3, hm3a]; if hr8 : r < 8 then simp (discharger := pm_omega) only [Function.update_of_ne]; exact hm8 r hr8
    else interval_cases r <;> simp only [Nat.add_assoc, Nat.reduceAdd] <;>
      simp (discharger := pm_omega) only [Function.update_of_ne, Function.update_self] <;> decide
  pend_ns hbInit hw hfit [proMaskInit] [hB3.hp_] => c4 hq4 hr4 hm4
  exact ⟨le_rfl, proBase_csym hB3 hq4 hr4 (hm4 ▸ hB3.scr),
    ⟨by csym_reg hr4 [], by csym_reg hr4 [], by csym_reg hr4 [], by csym_reg hr4 [], hm4 ▸ hm21⟩,
    by csym_reg hr4 [hB3.hp_], by csym_reg hr4 [hB3.acc]; pm_omega, by csym_reg hr4 [], fun _ _ _ => by pm_omega⟩

private theorem proInner15_detTB (o : Nat) (hb : BlockAt p o (proInner15 o)) (r outerRem : Nat)
    (hr : r < 21) (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * n + 3200)) :
    PTB o 39 (InvInner w fp hp x n q0 r outerRem m0 15)
      (fun _ c' => InvInner w fp hp x n q0 r outerRem m0 0 c') 346 (fun _ => hp + 9 * n + 3200) := by
  set B := hp + 9 * n + 3200
  refine detTAt_intro fun c0 h0 =>
    proLoop_detTAt (lb := 37) (tB := 21) (InvInner w fp hp x n q0 r outerRem m0) hb rfl
      (fun _ _ h => ⟨h.2.2.2.2.2.2.2.1, h.2.1.buf⟩) (fun _ _ _ h => h) 15 h0 (fun k c1 _ h1 hbBody => ?_)
      (fun _ hEnd => detTAt_done hEnd) rfl (by pm_omega) (by pm_omega)
  obtain ⟨hbPreIte, hbPost⟩ := spqr_split (oB := o + 36) (la := 35) hbBody
  obtain ⟨hbPre, hbIte⟩ := spqr_split (oB := o + 2) (la := 1) hbPreIte
  obtain ⟨hle, hB, hL, hMd, hR, ht1, ht2, hW, hprev, hcur⟩ := h1
  set base := (hp + 400 + 3 * n) + 128 * r + 8 + 8 * (15 - (k + 1))
  have hbit_fit : Fits w (if (rowMask r).testBit (15 - (k + 1)) then 1 else 0) := by
    split_ifs <;> exact fits_64 hw (by decide)
  pstep_ns 1 hbPre hw hfit [proInnerPre] [hB.shift, ht2, shr_and_one, hbit_fit] => c1' hq1 hr1 hm1
  have hB1 := proBase_csym hB hq1 hr1 (hm1 ▸ hB.scr); have hL1 := proLoopC_csym hL hr1 (hm1 ▸ hL.masks)
  have ht3_1 : c1'.data.regs t3 = if (rowMask r).testBit (15 - (k + 1)) then 1 else 0 := by csym_reg hr1 [hB.shift, ht2, shr_and_one]
  have hMd1 := (csym_reg_keep hr1 rMode).trans hMd; have hR1 := (csym_reg_keep hr1 rRem).trans hR
  have ht1_1 : c1'.data.regs t1 = base := (csym_reg_keep hr1 t1).trans ht1
  have ht2_1 := (csym_reg_keep hr1 t2).trans ht2; have hW1 := (csym_reg_keep hr1 rW).trans hW
  have hWrap (c2 : RAMCfg numRegs) (T' : Nat) (regs : RamSymExec.SymExec.SymRegs numRegs)
      (f : RAMCfg numRegs → RAMCfg numRegs) (hf : ∀ c, (f c).queries = c.queries ∧ (f c).data = c.data)
      (hT' : 2 ≤ T') (hq2 : c2.queries = c1'.queries) (hr2 : c2.data.regs = RamSymExec.SymExec.SymRegs.eval regs c1'.data)
      (hKeep : innerKeepRegs.all (fun reg => !RamSymExec.SymExec.SymRegs.hasReg regs reg) = true)
      (hMemLo : ∀ a, a < base → c2.data.mem a = c1'.data.mem a) (ht1' : c2.data.regs t1 = base + 8)
      (hNew : ∀ key, 8 + 8 * (15 - (k + 1)) ≤ key → key < 8 + 8 * (15 - k) →
        c2.data.mem ((hp + 400 + 3 * n) + 128 * r + key) = baseCell r key) :
      PDT (o + 2 + 34) (37 - 1 - 34) (f c2) (InvInner w fp hp x n q0 r outerRem m0 k) T' B := by
    have kp := keepReg_csym (rs := innerKeepRegs) hr2 hKeep; obtain ⟨hfq, hfd⟩ := hf c2
    have hB2 : ProBase w fp hp x n q0 m0 (f c2).queries (f c2).data.regs (f c2).data.mem :=
      hfq.symm ▸ hfd.symm ▸ ⟨hq2.trans hB1.q_eq, (kp.get regHp).trans hB1.hp_, (kp.get rMask).trans hB1.mask,
        (kp.get rAcc).trans hB1.acc, (kp.get rShift).trans hB1.shift, (kp.get rBuf).trans hB1.buf,
        hB1.scr.of_eq fun a ha => hMemLo a (by pm_omega)⟩
    have hL2 : ProLoopC hp (f c2).data.regs (f c2).data.mem :=
      hfd.symm ▸ ⟨(kp.get rPos).trans hL1.pos, (kp.get rEnd).trans hL1.end_, (kp.get rPtr).trans hL1.ptr,
        (kp.get regFp).trans hL1.fp_, fun r' hr' => (hMemLo _ (by pm_omega)).trans (hL1.masks r' hr')⟩
    have ht2_2 : (f c2).data.regs t2 = (rowMask r) >>> (15 - (k + 1)) := hfd.symm ▸ (kp.get t2).trans ht2_1
    have hW2 : (f c2).data.regs rW = k + 1 := hfd.symm ▸ (kp.get rW).trans hW1
    have hshr_fit : Fits w ((rowMask r) >>> (15 - (k + 1)) >>> 1) :=
      fits_64 hw (lt_of_le_of_lt (le_trans (Nat.shiftRight_le _ _) (le_trans (Nat.shiftRight_le _ _) (rowMask_le r))) (by decide))
    refine detTAt_reidx (o' := o + 36) (L' := 2) (T' := 2) ?_ (by pm_omega) (by pm_omega) hT'
    pend_ns hbPost hw hfit [proInnerPost] [hB2.shift, ht2_2, hW2, hshr_fit] => c3 hq3 hr3 hm3
    exact ⟨by pm_omega, proBase_csym hB2 hq3 hr3 (hm3 ▸ hB2.scr), proLoopC_csym hL2 hr3 (hm3 ▸ hL2.masks),
      (csym_reg_keep hr3 rMode).trans (hfd.symm ▸ (kp.get rMode).trans hMd1),
      (csym_reg_keep hr3 rRem).trans (hfd.symm ▸ (kp.get rRem).trans hR1),
      by rw [csym_reg_keep hr3 t1, hfd, ht1']; dsimp only [base]; pm_omega,
      by csym_reg hr3 [hB2.shift, ht2_2, shr_succ, show (15 - (k + 1)) + 1 = 15 - k by pm_omega],
      by csym_reg hr3 [hB2.shift, hW2, Nat.add_sub_cancel],
      fun r' key hr' hkey => hm3 ▸ hfd.symm ▸ (hMemLo _ (by pm_omega)).trans (hm1 ▸ hprev r' key hr' hkey),
      fun key hkey => hm3 ▸ hfd.symm ▸
        if hold : key < 8 + 8 * (15 - (k + 1)) then (hMemLo _ (by pm_omega)).trans (hm1 ▸ hcur key hold) else hNew key (by pm_omega) hkey⟩
  by_cases hbit : (rowMask r).testBit (15 - (k + 1)) = true
  · refine detTAt_ite_false_seq (lIte := 34) (tE := 16) hbIte
      (by simp only [condHolds, ht3_1, hbit, hB1.buf, ↓reduceIte]; decide) (fun hbZ8 => ?_) rfl rfl (by pm_omega) (by pm_omega)
    pend hbZ8 hw hfit [proZ8] [hB1.shift, ht1_1, Nat.add_assoc, Nat.reduceAdd] => c2 hq2 hr2 hm2
    csym_eval [hB1.shift, hB1.buf, ht1_1, Nat.add_assoc, Nat.reduceAdd] at hm2
    exact hWrap c2 _ _ (goto · (o + 2 + 34)) (fun _ => ⟨rfl, rfl⟩) (by pm_omega) hq2 hr2 rfl
      (fun a ha => by rw [hm2]; exact upd8_out (Or.inl ha)) (by csym_reg hr2 [hB1.shift, ht1_1, Nat.add_assoc, Nat.reduceAdd])
      (fun key h1 h2 => by
        rw [show baseCell r key = 0 by unfold baseCell; simp only [show ¬ key < 8 by pm_omega, ↓reduceIte, show key / 8 - 1 = 15 - (k + 1) by pm_omega, hbit],
          hm2, upd8_in (by pm_omega) (by pm_omega)]; split <;> rfl)
  · have hbf : (rowMask r).testBit (15 - (k + 1)) = false := Bool.eq_false_iff.mpr hbit
    refine detTAt_ite_true_seq (lIte := 34) (tT := 16) hbIte
      (by simp only [condHolds, ht3_1, hbf, Bool.false_eq_true, ↓reduceIte, hB1.buf]; decide) (fun hbU => ?_) rfl rfl (by pm_omega) (by pm_omega)
    pend hbU hw hfit [proWriteUnk] [hB1.shift, ht1_1, Nat.add_assoc, Nat.reduceAdd] => c2 hq2 hr2 hm2
    csym_eval [hB1.shift, hB1.buf, hL1.pos, hL1.end_, hL1.ptr, hL1.fp_, ht1_1, Nat.add_assoc, Nat.reduceAdd] at hm2
    exact hWrap c2 _ _ id (fun _ => ⟨rfl, rfl⟩) (by pm_omega) hq2 hr2 rfl
      (fun a ha => by rw [hm2]; exact upd8_out (Or.inl ha)) (by csym_reg hr2 [hB1.shift, ht1_1, Nat.add_assoc, Nat.reduceAdd])
      (fun key h1 h2 => by
        rw [show baseCell r key = unkWtEntry (key % 8) by unfold baseCell; simp only [show ¬ key < 8 by pm_omega, ↓reduceIte, show key / 8 - 1 = 15 - (k + 1) by pm_omega, hbf]; rfl,
          hm2, upd8_in (by pm_omega) (by pm_omega), show (hp + 400 + 3 * n) + 128 * r + key - base = key % 8 by pm_omega]
        have : key % 8 < 8 := Nat.mod_lt _ (by decide); generalize key % 8 = j at this; interval_cases j <;> decide)

private theorem proOuter21_detTB (o : Nat) (hb : BlockAt p o (proOuter21 o)) (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * n + 3200)) :
    PTB o 61 (InvOuter w fp hp x n q0 m0 21)
      (fun _ c' => InvOuter w fp hp x n q0 m0 0 c') 7729 (fun _ => hp + 9 * n + 3200) := by
  refine detTAt_intro fun c0 h0 =>
    proLoop_detTAt (lb := 59) (tB := 366) (InvOuter w fp hp x n q0 m0) hb rfl
      (fun _ _ h => ⟨h.2.2.2.2.2.1, h.2.1.buf⟩) (fun _ _ _ h => h) 21 h0 (fun k c1 _ h1 hbBody => ?_)
      (fun _ hEnd => detTAt_done hEnd) rfl (by pm_omega) (by pm_omega)
  obtain ⟨hb123, hbPost⟩ := spqr_split (oB := o + 58) (la := 57) hbBody
  obtain ⟨hb12, hbIn⟩ := spqr_split (oB := o + 19) (la := 18) hb123
  obtain ⟨_, hB, hL, hMd, ht1, hR, hprev⟩ := h1; have hr21 : 21 - (k + 1) < 21 := by pm_omega
  set base := (hp + 400 + 3 * n) + 128 * (21 - (k + 1)); have ht1' : c1.data.regs t1 = base := ht1
  pstep 18 hb12 hw hfit [proZ8, proOuterMid] [hB.shift, hMd, ht1', Nat.add_assoc, Nat.reduceAdd] => c1' hq1 hr1 hm1
  csym_eval [hB.shift, hB.buf, ht1', Nat.add_assoc, Nat.reduceAdd] at hm1
  have hInPre : InvInner w fp hp x n q0 (21 - (k + 1)) (k + 1) m0 15 c1' :=
    ⟨le_rfl, proBase_csym hB hq1 hr1 (hB.scr.of_eq fun a ha => by rw [hm1]; exact upd8_out (Or.inl (by pm_omega))),
      proLoopC_csym hL hr1 fun r' hr' => by rw [hm1, upd8_out (Or.inl (by pm_omega))]; exact hL.masks r' hr',
      (csym_reg_keep hr1 rMode).trans hMd, (csym_reg_keep hr1 rRem).trans hR,
      by csym_reg hr1 [hB.shift, ht1', Nat.add_assoc, Nat.reduceAdd]; dsimp only [base]; pm_omega,
      by csym_reg hr1 [hB.shift, hB.buf, hMd, ht1', Nat.add_assoc, Nat.reduceAdd]
         rw [← Nat.add_assoc hp 200, upd8_out (Or.inl (by pm_omega)), hL.masks _ hr21, Nat.sub_self, Nat.shiftRight_zero],
      by csym_reg hr1 [], fun r' key hr' hkey => by rw [hm1, upd8_out (Or.inl (by pm_omega))]; exact hprev r' key hr' hkey,
      fun key hkey => by rw [show baseCell (21 - (k + 1)) key = 0 by unfold baseCell; simp [show key < 8 by pm_omega], hm1, upd8_in (by pm_omega) (by pm_omega)]; split <;> rfl⟩
  refine detTAt_step_detTB (proInner15_detTB (o + 19) hbIn (21 - (k + 1)) (k + 1) hr21 hw hfit)
    hInPre le_rfl (fun _ ⟨_, hB2, hL2, hMd2, hR2, ht1_2, _, _, hprev2, hcur2⟩ => ?_) (by pm_omega) (by pm_omega) (by pm_omega)
  pend_ns hbPost hw hfit [proOuterPost] [hB2.shift, hMd2, hR2] => c3 hq3 hr3 hm3
  exact ⟨by pm_omega, proBase_csym hB2 hq3 hr3 (hm3 ▸ hB2.scr), proLoopC_csym hL2 hr3 (hm3 ▸ hL2.masks),
    by csym_reg hr3 [hB2.shift, hMd2]; pm_omega, by rw [csym_reg_keep hr3 t1, ht1_2]; pm_omega,
    by csym_reg hr3 [hB2.shift, hR2, Nat.add_sub_cancel],
    fun r' key hr' hkey => by rw [hm3]; exact if hlt : r' < 21 - (k + 1) then hprev2 r' key hlt hkey else by rw [show r' = 21 - (k + 1) by pm_omega]; exact hcur2 key (by pm_omega)⟩

private theorem proRow3_detTB (o : Nat) (hb : BlockAt p o (proRow3 o)) (hw : 64 ≤ w) (hfit : Fits w (hp + 9 * n + 3200)) :
    PTB o 11 (InvOuter w fp hp x n q0 m0 0)
      (fun _ c' => ProBase w fp hp x n q0 m0 c'.queries c'.data.regs c'.data.mem ∧
        (∀ off, off < 2688 → c'.data.mem ((hp + 400 + 3 * n) + off) = afterRow3Aux off)) 72 (fun _ => hp + 9 * n + 3200) := by
  have _ := hw; obtain ⟨hbPre, hbLp⟩ := spqr_split (oB := o + 5) (la := 5) hb
  refine detTAt_intro fun c0 ⟨_, hB0, _, _, _, _, hcells⟩ => ?_
  pstep_ns 5 hbPre hw hfit [proRow3Pre] [hB0.acc] => c1 hq1 hr1 hm1
  have hR0 : InvRow3 w fp hp x n q0 m0 11 c1 :=
    ⟨le_rfl, proBase_csym hB0 hq1 hr1 (hm1 ▸ hB0.scr), by csym_reg hr1 [], by csym_reg hr1 [hB0.acc], by csym_reg hr1 [], by csym_reg hr1 [],
      fun off hoff => by
        rw [hm1, show (hp + 400 + 3 * n) + off = (hp + 400 + 3 * n) + 128 * (off / 128) + (off % 128) by pm_omega]
        simp only [show ¬(394 ≤ off ∧ off < 394 + 8 * (11 - 11) ∧ (off - 394) % 8 = 0) by pm_omega, ↓reduceIte]
        exact hcells (off / 128) (off % 128) (by pm_omega) (by pm_omega)⟩
  refine proLoop_detTAt (lb := 4) (tB := 4) (InvRow3 w fp hp x n q0 m0) hbLp rfl
    (fun _ _ h => ⟨h.2.2.2.2.2.1, h.2.1.buf⟩) (fun _ _ _ h => h) 11 hR0 (fun k c2 hk ⟨_, hB, hP, ht2, ht3, hR, hoff_eq⟩ hbBody => ?_)
    (fun _ ⟨_, hB', _, _, _, _, hoff_eq⟩ => detTAt_done ⟨hB', fun off hoff => by rw [hoff_eq off hoff]; unfold afterRow3Aux; split_ifs <;> first | rfl | pm_omega⟩) (by pm_omega) (by pm_omega) (by pm_omega)
  pend hbBody hw hfit [proRow3Body] [hB.shift, hP, ht2, ht3, hR] => c3 hq3 hr3 hm3; csym_eval [ht2, ht3] at hm3
  exact ⟨by pm_omega, proBase_csym hB hq3 hr3 (hm3 ▸ hB.scr.of_eq fun a ha => Function.update_of_ne (by pm_omega) _ _),
    (csym_reg_keep hr3 rPos).trans hP, by csym_reg hr3 [hP, ht2]; pm_omega, by csym_reg hr3 [hB.shift, ht3]; pm_omega,
    by csym_reg hr3 [hB.shift, hR, Nat.add_sub_cancel],
    fun off hoff => by
      rw [hm3]; by_cases hhit : off = 394 + 8 * (11 - (k + 1))
      · subst hhit; rw [show hp + 400 + 3 * n + (394 + 8 * (11 - (k + 1))) = hp + 400 + 3 * n + 394 + 8 * (11 - (k + 1)) by pm_omega, Function.update_self]
        have hcond : 394 ≤ 394 + 8 * (11 - (k + 1)) ∧ 394 + 8 * (11 - (k + 1)) < 394 + 8 * (11 - k) ∧ (394 + 8 * (11 - (k + 1)) - 394) % 8 = 0 := ⟨by pm_omega, by pm_omega, by pm_omega⟩
        simp only [hcond, and_self, ↓reduceIte]; pm_omega
      · rw [Function.update_of_ne (by pm_omega), hoff_eq off hoff]; split_ifs <;> first | rfl | pm_omega⟩

private structure PostPatch (w fp hp x n q0 : Nat) (m0 : Nat → Nat) (c : RAMCfg numRegs) : Prop where
  q : c.queries = q0
  hp_ : c.data.regs regHp = hp
  mask : c.data.regs rMask = 2 ^ w - 1
  acc : c.data.regs rAcc = hp + 400 + 3 * n
  low : ∀ a, a < hp → c.data.mem a = m0 a
  gen : c.data.mem hp = 1
  z1 : ∀ k, 1 ≤ k → k ≤ 113 → c.data.mem (hp + k) = 0
  m114 : c.data.mem (hp + 114) = n
  m115 : c.data.mem (hp + 115) = fp
  m116 : c.data.mem (hp + 116) = hp
  m117 : c.data.mem (hp + 117) = x + 1
  z2 : ∀ k, 130 ≤ k → k ≤ 152 → c.data.mem (hp + k) = 0
  tbl : KeyTableAt c.data.mem hp (hp + 400 + 3 * n)

private theorem proPatch_detTB (o : Nat) (hb : BlockAt p o symPatchCode) (hfit : Fits w (hp + 9 * n + 3200)) :
    PTB o 380
      (fun c => ProBase w fp hp x n q0 m0 c.queries c.data.regs c.data.mem ∧
        (∀ off, off < 2688 → c.data.mem ((hp + 400 + 3 * n) + off) = afterRow3Aux off))
      (fun _ c' => PostPatch w fp hp x n q0 m0 c') 380 (fun _ => hp + 9 * n + 3200) := by
  have hSound : ∀ c : RAMCfg numRegs, c.data.regs regHp = hp → c.data.regs rAcc = hp + 400 + 3 * n → c.data.regs rShift = 1 →
      SafeAll w symPatchCode c ∧ InstrsTouchedBelow (hp + 9 * n + 3200) symPatchCode c ∧
        SymMatch hp n c.data.regs c.data.mem symFinal (execs symPatchCode c) := fun c hH hA hS => by
    have hInitReg : ∀ r : Fin numRegs, match Trie.get 4 symInit.regs r.val with
        | some v => c.data.regs r = v.eval hp (hp + 400 + 3 * n) ∧ v.wf = true
        | none => c.data.regs r = c.data.regs r := fun ⟨rv, hrv⟩ => by
      have : rv < 16 := hrv; interval_cases rv
      all_goals (dsimp only [symInit, Trie.get]; first
        | exact ⟨by simpa [SymVal.eval, regHp, rAcc, rShift] using hH, rfl⟩
        | exact ⟨by simpa [SymVal.eval, regHp, rAcc, rShift] using hA, rfl⟩
        | exact ⟨by simpa [SymVal.eval, regHp, rAcc, rShift] using hS, rfl⟩ | rfl)
    simpa only [symPatchChunks_flatten] using symExecChunks_sound symPatchChunks hfit
      ⟨hInitReg, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩ symExecChunks_patch_eq
  refine ⟨execs symPatchCode, detT_straight_mk hb symPatchCode_length
    (fun c ⟨hB, _⟩ => (hSound c hB.hp_ hB.acc hB.shift).1) (fun c ⟨hB, _⟩ => (hSound c hB.hp_ hB.acc hB.shift).2.1) (fun c ⟨hB, haux⟩ => ?_)⟩
  obtain ⟨_, _, hmF⟩ := hSound c hB.hp_ hB.acc hB.shift; let aux := hp + 400 + 3 * n; set c' := execs symPatchCode c
  have hrH := hmF.reg_match regHp; have hrA := hmF.reg_match rAcc; have hrM := hmF.reg_match rMask
  simp only [regHp, rAcc, rMask, symFinal_regHp, symFinal_rAcc, symFinal_rMask] at hrH hrA hrM
  have hAuxCell : ∀ off, off < 2688 → c'.data.mem (aux + off) = (fastFinalAuxSym off).eval hp aux := fun off hoff => by
    rw [fastFinalAuxSym_eq, hmF.mem_aux off (by pm_omega)]; unfold finalAuxSym
    cases Trie.get 12 symFinal.auxMem off <;> simp [SymVal.eval, aux, haux off hoff]
  have hHpCell : ∀ off, 119 ≤ off → off ≤ 129 → c'.data.mem (hp + off) = (finalHpSym off).eval hp aux := fun off h1 h2 => by
    rw [hmF.mem_hp off h1 h2]; unfold finalHpSym; cases Trie.get 9 symFinal.hpMem off <;> simp [SymVal.eval, aux, hB.scr.mem_z2 off h1 (by pm_omega)]
  have hlo (a : Nat) (h : a < hp + 119) := hmF.mem_out a (Or.inl h)
  have hmid (a : Nat) (h1 : hp + 129 < a) (h2 : a < aux) := hmF.mem_out a (Or.inr (Or.inl ⟨h1, h2⟩))
  exact ⟨(execs_queries symPatchCode c).trans hB.q_eq, by simpa [SymVal.eval, regHp] using hrH.1, hrM.trans hB.mask,
    by simpa [SymVal.eval, rAcc] using hrA.1,
    fun a ha => (hlo a (by pm_omega)).trans (hB.scr.mem_low a ha), (hlo hp (by pm_omega)).trans hB.scr.mem_gen,
    fun k h1 h2 => (hlo _ (by pm_omega)).trans (hB.scr.mem_z1 k h1 h2),
    (hlo _ (by pm_omega)).trans hB.scr.mem_114, (hlo _ (by pm_omega)).trans hB.scr.mem_115,
    (hlo _ (by pm_omega)).trans hB.scr.mem_116, (hlo _ (by pm_omega)).trans hB.scr.mem_117,
    fun k h1 h2 => (hmid _ (by pm_omega) (by pm_omega)).trans (hB.scr.mem_z2 k (by pm_omega) h2),
    { aux_cached := (hlo _ (by pm_omega)).trans hB.scr.mem_118
      unk_cached := (hmid _ (by pm_omega) (by pm_omega)).trans hB.scr.mem_254
      uc_cached := (hmid _ (by pm_omega) (by pm_omega)).trans hB.scr.mem_255
      unk_cells := fun wt hwt => by
        rw [show aux + 912 + wt = aux + (912 + wt) by pm_omega, hAuxCell _ (by pm_omega),
          SymVal.eq_of_beq ((allTree_iff 3 0 _).mp chk_unk_cells wt (by pm_omega) (by pm_omega)), ← fastUnkWt_eq]; rfl
      key_cells := fun r key hr hk => by
        rw [show aux + 128 * r + key = aux + (128 * r + key) by pm_omega, hAuxCell _ (by pm_omega),
          key_cells_eq r key hr hk, symKeyTableCell_eval]
      meta_cells := fun r hr => by
        rw [show aux + 128 * r + 126 = aux + (128 * r + 126) by pm_omega, hAuxCell _ (by pm_omega)]
        have h := (allTree_iff 5 0 _).mp chk_meta_cells r (by pm_omega) (by pm_omega); simp only [Nat.ble_eq.mpr hr, ↓reduceIte] at h
        rw [SymVal.eq_of_beq h, ← fastRowMeta_eq]; rfl
      flag_cells := fun r hr1 hr5 => by
        rw [show aux + 128 * r + 127 = aux + (128 * r + 127) by pm_omega, hAuxCell _ (by pm_omega)]
        have h := (allTree_iff 3 0 _).mp chk_flag_cells r (by pm_omega) (by pm_omega)
        simp only [show (Nat.ble 1 r && Nat.ble r 5) = true by simp [Nat.ble_eq, hr1, hr5], ↓reduceIte] at h
        rw [SymVal.eq_of_beq h, ← fastRowFlag_eq]; rfl
      chk_ptrs := fun vt hvt1 hvt11 => by
        rw [show hp + 118 + vt = hp + (118 + vt) by pm_omega, hHpCell _ (by pm_omega) (by pm_omega)]
        have h := (allTree_iff 4 0 _).mp chk_chk_ptrs vt (by pm_omega) (by pm_omega)
        simp only [show (Nat.ble 1 vt && Nat.ble vt 11) = true by simp [Nat.ble_eq, hvt1, hvt11], ↓reduceIte] at h
        rw [SymVal.eq_of_beq h, fastRowOf7_eq hvt1 hvt11]; rfl
      uc_ptrs := fun vt hvt => by
        rw [show aux + 2688 + vt = aux + (2688 + vt) by pm_omega, hmF.mem_aux _ (by pm_omega)]
        have hsome := (allTree_iff 4 0 _).mp chk_uc_some vt (by pm_omega) (by pm_omega)
        have hptr := (allTree_iff 4 0 _).mp chk_uc_ptrs vt (by pm_omega) (by pm_omega)
        simp only [Nat.ble_eq.mpr hvt, ↓reduceIte] at hsome hptr; have heq := SymVal.eq_of_beq hptr; unfold fastFinalAuxSym auxSymOf at heq
        cases hg : Trie.get 12 symFinal.auxMem (2688 + vt) with
        | none => simp [hg] at hsome
        | some v => simp only [hg, Option.getD_some] at heq; rw [heq, fastRowOf10_eq hvt]; rfl }⟩

public section

/-- Unified `DetTB` specification of `spqrPrologue` (606 instructions, `≤ 8678` steps,
touching `< hp + 9 * bs.length + 3200`). -/
theorem spqrPrologue_detTB (dst o : Nat) (hb : BlockAt p o (spqrPrologue w dst o))
    {hb0 fp hp x q0 : Nat} {m0 : Nat → Nat} {bs : Bytes}
    (hw : 64 ≤ w) (hfp : fp + dst + 1 < hp) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hfit : Fits w (hp + 9 * bs.length + 3200)) :
    DetTB (spec := spec) w M p o 606
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem (fp + dst + 1) = x ∧ ∀ a, a < hp → c.data.mem a = m0 a)
      (fun _ c' => SpqrStateInv w fp hp x bs.length q0 m0 (spqrMInit bs.length) c')
      8678 (fun _ => hp + 9 * bs.length + 3200) := by
  obtain ⟨hbSP, hbFin⟩ := spqr_split (oB := o + 581) (la := 581)
    (show BlockAt p o ((proSetup w dst o ++ symPatchCode) ++ proFin w) by simpa only [spqrPrologue, symPatchCode, List.append_assoc] using hb)
    (by simp only [List.length_append, proSetup_length, symPatchCode_length])
  obtain ⟨hbSet, hbPat⟩ := spqr_split (oB := o + 201) (la := 201) hbSP (proSetup_length w dst o)
  obtain ⟨hbSO, hbR3⟩ := spqr_split (oB := o + 190) (la := 190)
    (show BlockAt p o ((proHdr w dst ++ proZLoop (o + 23) ++ proMeta ++ (proMaskSetupA ++ proMaskSetupB ++ proMaskInit) ++ proOuter21 (o + 129)) ++ proRow3 (o + 190)) by
      simpa only [proSetup, List.append_assoc] using hbSet)
    (by simp only [List.length_append, SpqrStateParse.proHdr_length, SpqrStateParse.proZLoop_length, SpqrStateParse.proOuter21_length]; rfl)
  obtain ⟨hbSM, hbO21⟩ := spqr_split (oB := o + 129) (la := 129) hbSO (by simp only [List.length_append, SpqrStateParse.proHdr_length, SpqrStateParse.proZLoop_length]; rfl)
  obtain ⟨hbHM, hbMask⟩ := spqr_split (oB := o + 69) (la := 69) hbSM (by simp only [List.length_append, SpqrStateParse.proHdr_length, SpqrStateParse.proZLoop_length]; rfl)
  obtain ⟨hbHZ, hbMeta⟩ := spqr_split (oB := o + 42) (la := 42) hbHM (by simp only [List.length_append, SpqrStateParse.proHdr_length, SpqrStateParse.proZLoop_length])
  obtain ⟨hbHdr, hbZ⟩ := spqr_split (oB := o + 23) (la := 23) hbHZ
  have hw1 : 1 ≤ w := by pm_omega
  obtain ⟨hmx_len, _, hxh⟩ := blob_facts (by pm_omega) hBlob
  have hx_lt_hp : x + 1 < hp := by generalize (9 * bs.length) / w = qd at hxh; pm_omega
  have hsh_lt : Fits w (1 <<< (w - 1)) := shift_one_lt (by pm_omega); have hw_lt : Fits w w := Nat.lt_two_pow_self
  have hwm1_lt : Fits w (w - 1) := lt_of_le_of_lt (Nat.sub_le w 1) hw_lt
  have hsh1_lt : Fits w ((1 <<< (w - 1)) - 1) := lt_of_le_of_lt (Nat.sub_le _ 1) hsh_lt
  have hfull_lt : Fits w ((1 <<< (w - 1)) + ((1 <<< (w - 1)) - 1)) := shift_mask_full_lt hw1
  refine detTAt_intro fun c0 ⟨hq, hF, hH, hm_arg, hlow⟩ => ?_
  have hm_arg' : c0.data.mem (fp + (dst + 1)) = x := by rwa [← Nat.add_assoc]
  have hmx : c0.data.mem x = 9 * bs.length + 1 := by rw [hlow x (by pm_omega), hmx_len]
  have hdiv9 : (9 * bs.length + 1 - 1) / 9 = bs.length := by pm_omega
  pstep 23 hbHdr hw hfit [proHdr] [hF, hH, hm_arg', hmx, hdiv9] => cH hqH hrH hmH; csym_eval [hH] at hmH
  have hZ0 : InvZ w fp hp x bs.length q0 m0 19 cH :=
    ⟨le_rfl, hqH.trans hq, (csym_reg_keep hrH regHp).trans hH, by csym_reg hrH [], by csym_reg hrH [shift_mask_full hw1],
      by csym_reg hrH [hF, hm_arg', hmx, hdiv9], by csym_reg hrH [hF], by csym_reg hrH [hF, hm_arg'],
      by csym_reg hrH [], by csym_reg hrH [], by csym_reg hrH [], by csym_reg hrH [hH],
      by rw [hmH, Function.update_self], fun _ _ _ => by pm_omega, fun a ha => by rw [hmH, Function.update_of_ne (by pm_omega)]; exact hlow a ha⟩
  refine proLoop_detTAt (lb := 17) (tB := 17) (InvZ w fp hp x bs.length q0 m0) hbZ rfl
    (fun _ _ h => ⟨h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩) (fun _ _ _ h => h) 19 hZ0
    (fun k cz _ ⟨_, hqz, hHz, hWz, hMz, hDz, hEz, hPz, hSz, hBz, hRz, ht1z, hgenz, hzz, hlowz⟩ hbBody => ?_)
    (fun _ hZEnd => detTAt_step_detTB (proMeta_detTB (o + 42) hbMeta hw hfit) hZEnd le_rfl
      (fun _ hM => detTAt_step_detTB (proMask_detTB (o + 69) hbMask hw hfit) hM le_rfl
        (fun _ hO21 => detTAt_step_detTB (proOuter21_detTB (o + 129) hbO21 hw hfit) hO21 le_rfl
          (fun _ hO0 => detTAt_step_detTB (proRow3_detTB (o + 190) hbR3 hw hfit) hO0 le_rfl
            (fun _ hR3 => detTAt_step_detTB (proPatch_detTB (o + 201) hbPat hfit) hR3 le_rfl
              (fun c5 hP5 => ?_) (by pm_omega) (by pm_omega) (by pm_omega))
            (by pm_omega) (by pm_omega) (by pm_omega)) (by pm_omega) (by pm_omega) (by pm_omega)) (by pm_omega) (by pm_omega) (by pm_omega))
      (by pm_omega) (by pm_omega) (by pm_omega)) (by pm_omega) (by pm_omega) (by pm_omega)
  · set base := hp + 1 + 8 * (19 - (k + 1)); have ht1z' : cz.data.regs t1 = base := ht1z
    pend hbBody hw hfit [proZ9] [hSz, hRz, ht1z', Nat.add_assoc, Nat.reduceAdd] => cz' hqz' hrz' hmz'
    csym_eval [hSz, hBz, ht1z', Nat.add_assoc, Nat.reduceAdd] at hmz'
    exact ⟨by pm_omega, hqz'.trans hqz, (csym_reg_keep hrz' regHp).trans hHz, (csym_reg_keep hrz' rW).trans hWz,
      (csym_reg_keep hrz' rMask).trans hMz, (csym_reg_keep hrz' rDepth).trans hDz, (csym_reg_keep hrz' rEnd).trans hEz,
      (csym_reg_keep hrz' rPos).trans hPz, (csym_reg_keep hrz' rShift).trans hSz, (csym_reg_keep hrz' rBuf).trans hBz,
      by csym_reg hrz' [hSz, hRz]; pm_omega, by csym_reg hrz' [hSz, ht1z']; dsimp only [base]; pm_omega,
      by rw [hmz', upd8_out (Or.inl (by pm_omega))]; exact hgenz,
      fun j hj1 hj2 => by
        rw [hmz']; if hjold : j ≤ 8 * (19 - (k + 1)) then rw [upd8_out (Or.inl (by pm_omega))]; exact hzz j hj1 hjold
        else rw [upd8_in (by pm_omega) (by pm_omega)]; split <;> rfl,
      fun a ha => by rw [hmz', upd8_out (Or.inl (by pm_omega))]; exact hlowz a ha⟩
  · have hmw : Fits w (c5.data.mem (x + 1) &&& (2 ^ w - 1)) := by rw [Fits, and_two_pow_sub_one]; exact Nat.mod_lt _ (Nat.two_pow_pos w)
    have hmx1 : c5.data.mem (x + 1) = m0 (x + 1) := hP5.low (x + 1) hx_lt_hp
    pend_ns hbFin hw hfit [proFin] [hP5.hp_, hP5.mask, hP5.m114, hP5.m117, Nat.mul_zero, Nat.zero_div, Nat.zero_mod, Nat.sub_zero, Nat.add_zero, Nat.shiftRight_zero] => cF hqF hrF hmF
    have hFpF : cF.data.regs regFp = hp + 256 := by csym_reg hrF [hP5.hp_]
    have hz1 := hP5.z1; have hg := hP5.gen
    have hz2 : ∀ k, 82 ≤ k → k ≤ 103 → c5.data.mem (hp + 49 + k) = 0 := fun k h1 h2 => by
      rw [show hp + 49 + k = hp + (49 + k) by pm_omega]; exact hP5.z2 (49 + k) (by pm_omega) (by pm_omega)
    refine ⟨spqrMInit_inv bs.length, spqrMInit_fusedInv bs.length,
      { queries_eq := hqF.trans hP5.q, reg_hp := (csym_reg_keep hrF regHp).trans hP5.hp_, hp_dyn_lo := by rw [hFpF]
        hp_dyn_hi := by rw [hFpF]; simp [spqrMInit], reg_w := by csym_reg hrF [], reg_mask := (csym_reg_keep hrF rMask).trans hP5.mask
        reg_end := by csym_reg hrF [spqrMInit, hP5.hp_]; pm_omega, reg_pos := by csym_reg hrF [spqrMInit]
        reg_depth := by csym_reg hrF [spqrMInit, hP5.hp_, hP5.m114], reg_mode := by csym_reg hrF [spqrMInit, encMT]
        reg_acc := by rw [csym_reg_keep hrF rAcc, hP5.acc]; simp [spqrMInit, encCtx, rowOf], reg_shift := by csym_reg hrF [spqrMInit]
        mem_low := hmF ▸ hP5.low, vn_slots := fun k h1 h2 => hmF ▸ hz1 k h1 (by pm_omega), ch_slots := fun k h1 h2 => hmF ▸ hz1 k (by pm_omega) (by pm_omega)
        acc_slot := hmF ▸ hz1 9 (by decide) (by decide), err_slot := hmF ▸ hz1 112 (by decide) (by decide)
        saved_ctx := fun hg => by simp [spqrMInit] at hg, top_slot := hmF ▸ hP5.m114, fp_slot := hmF ▸ hP5.m115
        link_slot := by rw [hmF, spqrMInit]; simpa using hP5.m116, x1_slot := hmF ▸ hP5.m117, msg_stk := True.intro
        grp_stk := fun _ _ hj2 => by simp [spqrMInit] at hj2; pm_omega
        v1_rel := by
          rw [hmF]
          refine ⟨⟨by rw [hg], by rw [hg]; simp [spqrMInit]⟩, hz1 80 (by decide) (by decide), hz1 81 (by decide) (by decide),
            fun k h1 h2 => by rw [hz2 k h1 h2, hg]; decide,
            fun k hk => by
              have : 82 ≤ k ∧ k ≤ 103 := by unfold isV1ScalarSlot at hk; pm_omega
              rw [hz2 k this.1 this.2, hg]; exact ⟨fun h => absurd h (by decide), fun _ => ⟨rfl, fun _ => hz1 k (by pm_omega) (by pm_omega)⟩⟩,
            by rw [hz1 95 (by decide) (by decide), hg]; decide, fun h => by simp [spqrMInit] at h,
            fun _ => by rw [hz1 95 (by decide) (by decide), hg]; exact ⟨by decide, fun _ => ⟨rfl, hz1 97 (by decide) (by decide), hz1 98 (by decide) (by decide)⟩⟩,
            by rw [hz1 99 (by decide) (by decide), hg]; decide, fun h => by simp [spqrMInit] at h,
            fun _ => by rw [hz1 99 (by decide) (by decide), hg]; exact ⟨by decide, fun _ => ⟨rfl, hz1 102 (by decide) (by decide)⟩⟩⟩
        tbl_rel := hmF ▸ hP5.tbl },
      fun _ => ⟨by csym_reg hrF [spqrMInit, hP5.hp_, hP5.m117],
        by csym_reg hrF [spqrMInit, hP5.hp_, hP5.mask, hP5.m117, hmx1, Nat.mul_zero, Nat.zero_div, Nat.zero_mod, Nat.add_zero, Nat.shiftRight_zero],
        by csym_reg hrF [spqrMInit]⟩⟩

end

end PrologueProof

end Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParsePrologue
