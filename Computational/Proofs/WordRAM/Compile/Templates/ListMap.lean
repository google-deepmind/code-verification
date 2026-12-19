/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.ListLoops  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ExprCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Fits  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeCompile  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
meta import Lean

/-! # Templates.ListMap: bounded list loops `mapB K l f` and `foldrB K l z f` -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.ListMap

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

private meta def pmOmegaCore (g : Lean.MVarId) (maxTier : Nat := 3) : Lean.MetaM Unit := do
  let initTy ← Lean.instantiateMVars (← g.getType)
  let cleanTy := initTy.cleanupAnnotations
  if cleanTy.isAppOfArity ``Ne 3 then
    let args := cleanTy.getAppArgs
    if args[1]! == args[2]! then throwError "pm_omega: identical ne"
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
  let isFalseGoal := cleanTy.isConstOf ``False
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
      let mut fvs1 := seed0
      for (e, fvs, nonAnd, nonRam) in cands do
        if (nonRam || goalRam) && fvarsOverlap fvs seed0 then
          if nonAnd then t1a := t1a.push e
          fvs1 := fvs.foldl (init := fvs1) fun acc fv => acc.insert fv
      if t1a.size > 1 && (← tryFacts t1a.toList) then return
      if maxTier ≤ 1 then throwError "pm_omega_t1 failed"
      let mut t2 : Array Lean.Expr := #[negExpr]
      for (e, fvs, nonAnd, nonRam) in cands do
        if nonAnd && (nonRam || goalRam) && fvarsOverlap fvs fvs1 then
          t2 := t2.push e
      if t2.size > t1a.size && (← tryFacts t2.toList) then return
      if maxTier ≤ 2 then throwError "pm_omega_upd failed"
      let mut t3 : Array Lean.Expr := #[negExpr]
      for (e, _, _, nonRam) in cands do
        if nonRam then t3 := t3.push e
      if t3.size > t2.size && (← tryFacts t3.toList) then return
    else
      if maxTier ≤ 2 then throwError "pm_omega_fast failed"
      let mut t3 : Array Lean.Expr := #[]
      for (e, _, _, nonRam) in cands do
        if nonRam then t3 := t3.push e
      if t3.size > 0 && (← tryFacts t3.toList) then return
    let allHyps := (← Lean.getLocalHyps).toList
    let g' ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar type
    Lean.Elab.Tactic.Omega.omega allHyps g'.mvarId! {}
    let prf ← Lean.instantiateMVars g'
    g.assign prf

local syntax (name := pmOmegaTac) "pm_omega" : tactic

@[local tactic pmOmegaTac]
private meta def elabPmOmega : Lean.Elab.Tactic.Tactic
  | `(tactic| pm_omega) => Lean.Elab.Tactic.liftMetaFinishingTactic (pmOmegaCore · 3)
  | _ => Lean.Elab.throwUnsupportedSyntax


open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMCond RAMBinOp Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr bits)
open RamLib.Spec (BlockAt)
open RamLib.Instr (goto goto_data condHolds)
open Interface (numRegs regHp regFp Slots FrameDiscipline ValFitsW exprFitsW cellPtr)
open Spec (FramePre ExprOK)
open Fits (exprFitsW_val foldr_prop)
open Prims (exec execs SafeAll AgreeOn Repr_transfer cellPtr_congr cellPtr_succ execs_queries)
open Compose (Mid pre_of_mid disc_repr FramePre.mono_head repr_keep)
open MacroWord.Nav (set_regs set_mem)
open ExprCompile (Gen GenOK loopX foldrX blockAt_cast)
open CodeSize (wideSum wideSum_append)
open CodeSizeCompile (SmallF SmallP wideSum_of_smallP wideSum_lit wideSum_branch GenW offs_cons)
open Templates.Scalar (pre_fits fits_one)
open Templates.ListLoops (DetEx sum_map_add_const gen_cost_aux agree_of_mid toOKAndTouched GenOKM)
open Touched.Basic (TouchedBelow InstrTouchedBelow InstrsTouchedBelow execs_touchedBelow ExprTouched GenOKT)

local notation "r2" => (⟨2, by decide⟩ : Fin numRegs)
local notation "r3" => (⟨3, by decide⟩ : Fin numRegs)
local notation "r4" => (⟨4, by decide⟩ : Fin numRegs)
local notation "r5" => (⟨5, by decide⟩ : Fin numRegs)
local notation "r6" => (⟨6, by decide⟩ : Fin numRegs)
local notation "r7" => (⟨7, by decide⟩ : Fin numRegs)
local notation "r8" => (⟨8, by decide⟩ : Fin numRegs)
local notation "r9" => (⟨9, by decide⟩ : Fin numRegs)
local notation "r10" => (⟨10, by decide⟩ : Fin numRegs)
local notation "r11" => (⟨11, by decide⟩ : Fin numRegs)
local notation "r12" => (⟨12, by decide⟩ : Fin numRegs)
local notation "r13" => (⟨13, by decide⟩ : Fin numRegs)
local notation "Cfg" => RAMCfg numRegs
local notation "Prog" => RAMProgram numRegs
local notation "RIs" => List (RAMInstr numRegs)
local notation "Upd" => Function.update
local notation "TB" => TouchedBelow
local notation "ITB" => InstrsTouchedBelow
local notation "tGR" => TouchedBelow.goto_right
local macro "Enc" s:term:max : term => `((b : ($s : Sig).Base) → ($s : Sig).den b → List Bool)
local macro:max "rfp" c:term:max : term => `(($c).data.regs regFp)
local macro:max "rhp" c:term:max : term => `(($c).data.regs regHp)
local macro:max "rg" c:term:max r:term:max : term => `(($c).data.regs $r)
local macro:max "mm" c:term:max : term => `(($c).data.mem)

local macro "upd_ne" : tactic => `(tactic| repeat rw [Function.update_of_ne (by first | decide | omega)])
local macro "sp_tac" : tactic => `(tactic| (
  simp only [SmallP, SmallF, List.cons_append, List.nil_append, List.append_assoc, true_and, and_true]; try pm_omega))
local syntax "pop_blks " ident " => " ident,+ : tactic
local macro_rules
  | `(tactic| pop_blks $h => $b) => `(tactic| (have $b := BlockAt.right $h; replace $h := BlockAt.left $h))
  | `(tactic| pop_blks $h => $b, $bs,*) =>
      `(tactic| (have $b := BlockAt.right $h; replace $h := BlockAt.left $h; pop_blks $h => $bs,*))
local macro "lm_exec" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  dsimp +zetaDelta only; repeat' apply And.intro
  all_goals first | exact execs_queries _ _ |
    simp +decide only [Prims.execs_cons, Prims.execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
      Function.update_self, Function.update_apply, ite_true, ite_false, goto_data, Nat.add_assoc, $ls,*]))
local macro "lm_safe" id:term : tactic => `(tactic| (
  simp +decide only [$id:term, SafeAll, Prims.Safe, Prims.execs_cons, Prims.execs_nil, exec, RAMBinOp.eval,
    set_regs, set_mem, Function.update_self, Function.update_apply, ite_true, ite_false,
    true_and, and_true, regFp, regHp, goto_data, Fits, Nat.add_assoc]
  try simp only [Fits, regFp, regHp, goto_data] at *
  try (repeat' apply And.intro; all_goals first | assumption | omega | (simp_all; omega) | (rintro rfl; simp_all))))
local macro "lm_tch" id:term : tactic => `(tactic| (
  simp +decide only [$id:term, goto_data, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
    set_regs, set_mem, Function.update_self, Function.update_apply, ite_true, ite_false, true_and, and_true, Nat.add_assoc]
  try simp only [goto_data] at *
  try (repeat' apply And.intro; all_goals first | exact trivial | assumption | omega | (simp_all; omega))))

@[expose] def fillBody : RIs :=
  [.bin .add r8 r8 r6, .load r8 r8, .load r7 r8, .bin .add regHp regHp r6, .store regHp r7]
@[expose] def initDW : RIs := [.store r3 regHp, .bin .add r5 r5 r6, .store r5 r7]
@[expose] def mapEntry (K dst : Nat) : RIs :=
  [.const r2 dst, .bin .add r2 regFp r2, .const r6 1, .load r8 r2, .load r5 r8,
   .const r9 K, .bin .sub r12 r9 r5, .bin .sub r12 r9 r12, .const r9 0]
@[expose] def mapFillPre : RIs :=
  [.store r2 r9, .store regHp r12, .bin .add r3 r2 r6, .bin .add r5 r3 r6, .store r5 regHp, .bin .add r12 regHp r12]
@[expose] def mapPost (dst : Nat) : RIs :=
  [.const r2 dst, .bin .add r2 regFp r2, .const r6 1, .bin .add r3 r2 r6, .bin .add r4 r3 r6,
   .bin .add r5 r4 r6, .bin .add r7 r5 r6, .load r7 r7, .load r9 r2, .load r8 r3, .load r10 r4,
   .bin .sub r11 r8 r6, .load r12 r11, .store regHp r7, .bin .add r13 regHp r6, .store r13 r9,
   .copy r9 regHp, .store r2 r9, .bin .add regHp r13 r6, .store r3 r11, .store r5 r12]
@[expose] def mapExit : RIs :=
  [.store regHp r12, .bin .add r7 regHp r6, .store r7 r9, .store r2 regHp, .bin .add regHp r7 r6]
@[expose] def foldrEntry (K dst : Nat) : RIs :=
  [.const r2 dst, .bin .add r2 regFp r2, .const r6 1, .bin .add r3 r2 r6,
   .load r8 r3, .load r5 r8, .const r9 K, .bin .sub r12 r9 r5, .bin .sub r12 r9 r12]
@[expose] def foldrFillPre : RIs := [.bin .add r5 r3 r6, .store r5 regHp, .bin .add r12 regHp r12]
@[expose] def foldrPost (dst : Nat) : RIs :=
  [.const r2 dst, .bin .add r2 regFp r2, .const r6 1, .bin .add r3 r2 r6, .bin .add r4 r3 r6,
   .bin .add r5 r4 r6, .bin .add r7 r5 r6, .load r7 r7, .load r8 r3, .load r10 r4,
   .bin .sub r11 r8 r6, .load r12 r11, .store r2 r7, .store r3 r11, .store r5 r12]

theorem fillBody_length : fillBody.length = 5 := rfl
theorem initDW_length : initDW.length = 3 := rfl
theorem foldrEntry_length (K dst : Nat) : (foldrEntry K dst).length = 9 := rfl
theorem foldrFillPre_length : foldrFillPre.length = 3 := rfl
theorem foldrPost_length (dst : Nat) : (foldrPost dst).length = 15 := rfl

local macro "blen" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [List.length_append, List.length_cons, List.length_nil, fillBody_length, initDW_length,
    foldrEntry_length, foldrFillPre_length, foldrPost_length, mapEntry, mapFillPre, mapPost, mapExit, $ls,*]
  try pm_omega))
local macro "bc" b:ident "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : term => `(blockAt_cast _ $b (by blen [$ls,*]))
private theorem brSing {p : Prog} {o o' t t' : Nat} {c : RAMCond numRegs}
    (hb : BlockAt p o [.branch c t]) (ho : o = o') (ht : t = t') : p[o']? = some (.branch c t') := by
  subst ho ht; exact BlockAt.singleton hb
local macro "bs" b:ident "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : term => `(brSing $b (by blen [$ls,*]) (by pm_omega))

section Helpers
variable {α β : Type}

private abbrev revAt (l : List α) {k : Nat} (hk : k < l.length) : α := l.reverse[k]'(by simpa using hk)
private def foldrAcc (step : α → β → β) (Ls : List α) (z0 : β) (m : Nat) : β := (Ls.drop (Ls.length - m)).foldr step z0

private theorem drop_rev_step (l : List α) {m : Nat} (hm : m < l.length) :
    l.drop (l.length - (m + 1)) = l[l.length - 1 - m]'(by pm_omega) :: l.drop (l.length - m) := by
  rw [show l.length - (m + 1) = l.length - 1 - m by pm_omega, show l.length - m = (l.length - 1 - m) + 1 by pm_omega]
  exact List.drop_eq_getElem_cons (by pm_omega)

private theorem foldrX_add_const (step : α → β → β) (g : α → β → Nat) (c : Nat) :
    ∀ (l : List α) (z : β), foldrX step (fun x a => g x a + c) l z = foldrX step g l z + c * l.length
  | [], _ => by simp [foldrX]
  | _ :: xs, z => by simp only [foldrX, List.length_cons, foldrX_add_const step g c xs z, Nat.mul_succ]; pm_omega

private theorem foldrX_le_linear (step : α → β → β) {g X : α → β → Nat} {c : Nat}
    (hle : ∀ x a, g x a ≤ c + X x a) : ∀ (l : List α) (z : β), foldrX step g l z ≤ c * l.length + foldrX step X l z
  | [], _ => by simp [foldrX]
  | x :: xs, z => by
    simp only [foldrX, List.length_cons, Nat.mul_succ]
    have := hle x (xs.foldr step z); have := foldrX_le_linear step hle xs z; pm_omega

private theorem foldrX_unit (g : α → Nat) : ∀ (l : List α), foldrX (fun _ (_ : Unit) => ()) (fun x _ => g x) l () = (l.map g).sum
  | [] => rfl | _ :: xs => by simp [foldrX, foldrX_unit g xs]

private theorem sum_range_foldrX (step : α → β → β) (g : α → β → Nat) (c : Nat) (Ls : List α) (z0 : β) :
    ∀ m ≤ Ls.length,
      ((List.range m).map (fun k => if hk : k < Ls.length then g (revAt Ls hk) (foldrAcc step Ls z0 k) + c else 0)).sum =
      foldrX step (fun x a => g x a + c) (Ls.drop (Ls.length - m)) z0
  | 0, _ => by simp [foldrX]
  | m + 1, hm => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_range_foldrX step g c Ls z0 m (by pm_omega),
      drop_rev_step Ls (by pm_omega), foldrX]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dite_eq_left (by pm_omega : m < Ls.length),
      revAt, List.getElem_reverse]; dsimp only [foldrAcc]; pm_omega

private def revAlloc (step : α → β → β) (g : α → β → Nat) (Ls : List α) (z0 : β) : Nat → Nat
  | 0 => Ls.length
  | m + 1 => revAlloc step g Ls z0 m + if hm : m < Ls.length then g (revAt Ls hm) (foldrAcc step Ls z0 m) else 0

private theorem revAlloc_le (step : α → β → β) (g : α → β → Nat) (Ls : List α) (z0 : β) (m : Nat) :
    revAlloc step g Ls z0 m ≤ Ls.length + foldrX step g Ls z0 := by
  have hle : ∀ k, revAlloc step g Ls z0 k ≤ Ls.length + foldrX step g (Ls.drop (Ls.length - k)) z0 := fun k => by
    induction k with
    | zero => simp [revAlloc, foldrX]
    | succ k ih =>
      simp only [revAlloc]; split_ifs with hk
      · rw [drop_rev_step Ls hk, foldrX, revAt, List.getElem_reverse]; dsimp only [foldrAcc]; pm_omega
      · rw [show Ls.length - (k + 1) = 0 by pm_omega]; rw [show Ls.length - k = 0 by pm_omega] at ih; pm_omega
  have hmono : ∀ (l : List α) n, foldrX step g (l.drop n) z0 ≤ foldrX step g l z0 := fun l => by
    induction l with
    | nil => intro _; simp [foldrX]
    | cons _ _ ih => rintro (_ | n); exact le_rfl; simp only [List.drop_succ_cons, foldrX]; have := ih n; pm_omega
  exact (hle m).trans (Nat.add_le_add_left (hmono Ls (Ls.length - m)) _)

private theorem back_cost_le {B K fc cStep cBase : Nat} (step : α → β → β) {tf Xf : α → β → Nat}
    {L : List α} {z0 : β} (hbF : ∀ x a, tf x a ≤ B * fc + Xf x a) (hB : cStep ≤ B) (hc : cBase ≤ B) :
    foldrX step (fun x a => tf x a + cStep) (L.take K) z0 + cBase ≤
      B * (K * (fc + 1) + 1) + foldrX step Xf (L.take K) z0 := by
  have := foldrX_le_linear step (g := fun x a => tf x a + cStep) (X := Xf) (c := B * fc + cStep)
    (fun x a => by have := hbF x a; pm_omega) (L.take K) z0
  have := gen_cost_aux (fc := fc) hB (List.length_take_le K L)
  simp only [Nat.mul_add, Nat.mul_one] at *; pm_omega

end Helpers

section Main

variable {S : Sig} {O : Ops S} {w B : Nat} {M : RAMMacros} {enc : Enc S} {Γ : List (Ty S)} {t u : Ty S}

local notation "FP" => FramePre w enc
local notation "RP" => Interface.Repr w enc
local notation "FD" => FrameDiscipline w enc
local notation "GO" => GenOK w M enc
local notation "GOT" => GenOKT w M enc

private def CC (hb hp : Nat) (mem : Nat → Nat) {v : Ty S} (ys : List v.denote) (ch : Nat) : Prop :=
  ∀ k (hk : k < ys.length), hb ≤ cellPtr mem ch k ∧ cellPtr mem ch k + 2 ≤ hp ∧
    RP hb hp mem v (ys.get ⟨k, hk⟩) (mem (cellPtr mem ch k))

private theorem cc_transfer {hb hp hp' ch : Nat} {mem mem' : Nat → Nat} {ys : List u.denote}
    (hc : CC (w := w) (enc := enc) hb hp mem ys ch) (hag : AgreeOn hb hp mem mem') (hhp : hp ≤ hp') :
    CC (w := w) (enc := enc) hb hp' mem' ys ch := fun k hk => by
  rw [cellPtr_congr hag ch k (fun j hj => ⟨(hc j (by pm_omega)).1, (hc j (by pm_omega)).2.1⟩)]
  obtain ⟨h1, h2, h3⟩ := hc k hk
  exact ⟨h1, by pm_omega, by rw [hag _ h1 (by pm_omega)]; exact Repr_transfer w enc hag hhp u _ _ h3⟩

private theorem cc_cons {hb hp hp' val ch z : Nat} {mem mem' : Nat → Nat} {a : u.denote} {ys : List u.denote}
    (hc : CC (w := w) (enc := enc) hb hp mem ys ch) (ha : RP hb hp mem u a val) (hag : AgreeOn hb hp mem mem')
    (hbh : hb ≤ hp) (hz : hp ≤ z) (hz2 : z + 2 ≤ hp') (hz0 : mem' z = val) (hz1 : mem' (z + 1) = ch) :
    CC (w := w) (enc := enc) hb hp' mem' (a :: ys) z := fun k hk => by
  cases k with
  | zero => simp only [cellPtr]; exact ⟨by pm_omega, hz2, by rw [hz0]; exact Repr_transfer w enc hag (by pm_omega) u a val ha⟩
  | succ k =>
    rw [show cellPtr mem' z (k + 1) = cellPtr mem' ch k by simp [cellPtr, hz1]]
    simpa using cc_transfer (hp' := hp') hc hag (by pm_omega) k (by simp at hk; pm_omega)

private def cellWord (mem : Nat → Nat) (hdr k : Nat) : Nat := mem (cellPtr mem (mem (hdr + 1)) k)
private def fillCur (mem : Nat → Nat) (hdr : Nat) : Nat → Nat | 0 => hdr | k + 1 => cellPtr mem (mem (hdr + 1)) k

private def FillBase (c₁ c₀ : Cfg) (hdr k : Nat) (c : Cfg) : Prop :=
  c.queries = c₀.queries ∧ rfp c = rfp c₀ ∧ rhp c = rhp c₁ + k ∧ rg c r3 = rg c₀ r3 ∧
  rg c r5 = rg c₀ r5 ∧ rg c r6 = 1 ∧ (∀ a ≤ rhp c₁, mm c a = mm c₀ a) ∧
  ∀ j < k, mm c (rhp c₁ + 1 + j) = cellWord (mm c₁) hdr j

private abbrev FillPost (c₁ c₀ : Cfg) (hdr n : Nat) (c : Cfg) : Prop :=
  FillBase c₁ c₀ hdr n c ∧ rg c r7 = cellWord (mm c₁) hdr (n - 1)

private structure BackSt (dst room hdr : Nat) (c₁ : Cfg) (Ls : List t.denote) (alloc : Nat → Nat)
    (Acc : Nat → RAMData numRegs → Prop) (m : Nat) (c : Cfg) : Prop where
  q : c.queries = c₁.queries
  mid : Mid dst room (alloc m) c₁ c
  hp : rhp c₁ + (Ls.length - m) ≤ rhp c
  acc : Acc m c.data
  buf : ∀ j, j + 1 < Ls.length - m → mm c (rhp c₁ + 1 + j) = cellWord (mm c₁) hdr j
  s2 : mm c (rfp c + (dst + 2)) = rhp c₁
  slots : m < Ls.length → mm c (rfp c + (dst + 1)) = rhp c₁ + (Ls.length - m) ∧
    mm c (rfp c + (dst + 3)) = cellWord (mm c₁) hdr (Ls.length - 1 - m)

private theorem rev_elem_repr {hb dst room s hdr m K : Nat} {c₁ c : Cfg} {L Ls : List t.denote}
    (hrL : RP hb (rhp c₁) (mm c₁) (.list t) L hdr) (hLs : Ls = L.take K) (hmid : Mid dst room s c₁ c)
    (hwin : rfp c₁ + dst + room ≤ hb) (hm : m < Ls.length)
    (hslot : mm c (rfp c + (dst + 3)) = cellWord (mm c₁) hdr (Ls.length - 1 - m)) :
    RP hb (rhp c) (mm c) t (revAt Ls hm) (mm c (rfp c + (dst + 3))) := by
  have hjL : Ls.length - 1 - m < L.length := by rw [hLs] at hm ⊢; simp at hm ⊢; pm_omega
  rw [hslot, show revAt Ls hm = L.get ⟨Ls.length - 1 - m, hjL⟩ by
    rw [revAt, List.getElem_reverse]; simp only [List.get_eq_getElem, hLs, List.getElem_take]]
  exact Repr_transfer w enc (agree_of_mid hmid hwin) hmid.2.1 t _ _ (hrL.2.2.2.2.2 _ hjL).2.2

private theorem back_preF {ρ : Env Γ} {offs : Slots} {hb dst room H s tm ceil : Nat} {c₁ c : Cfg}
    (hpre : FP ρ offs hb dst room H c₁) (hmid : Mid dst room s c₁ c) (hroom : 5 ≤ room)
    (hs : s + tm ≤ H) (hcl : rhp c₁ + H ≤ ceil) :
    Interface.FrameRepr w enc hb (rhp c) (mm c) (rfp c) ρ offs ∧ (∀ o' ∈ offs, o' < dst + 4) ∧
    0 < hb ∧ rfp c + (dst + 4) + (room - 4) ≤ hb ∧ hb ≤ rhp c ∧ Fits w (rhp c + tm) ∧
    Interface.EnvFitsW w enc ρ ∧ rhp c + tm ≤ ceil := by
  obtain ⟨hf0, ho0, hb0, hw, hbh, hfit, he0⟩ :=
    pre_of_mid (dst' := dst + 4) (room' := room - 4) hpre hmid (by pm_omega) (by pm_omega) (by pm_omega)
  exact ⟨hf0, ho0, hb0, hw, hbh, by unfold Fits at hfit ⊢; pm_omega, he0, by have := hmid.2.2.1; pm_omega⟩

private theorem back_step_gen {ρ : Env Γ} {offs : Slots} {hb dst room H hdr stepT dhp m : Nat}
    {c₁ c c' : Cfg} {Ls : List t.denote} {alloc : Nat → Nat} {Acc : Nat → RAMData numRegs → Prop}
    {res : u.denote} {Ex' : Cfg → Prop} (post : RIs) (hroom : 5 ≤ room)
    (hpre : FP ρ offs hb dst room H c₁) (hst : BackSt dst room hdr c₁ Ls alloc Acc m c)
    (hm : m < Ls.length) (hnH : Ls.length ≤ H) (halloc : alloc m + (stepT + dhp) ≤ alloc (m + 1))
    (hq : c'.queries = c.queries) (hd : FD u hb (dst + 4) (room - 4) stepT c res c')
    (hPost :
      rfp c' = rfp c₁ → rhp c₁ + (Ls.length - m) ≤ rhp c' →
      mm c' (rfp c₁ + dst) = mm c (rfp c₁ + dst) →
      mm c' (rfp c₁ + (dst + 1)) = rhp c₁ + (Ls.length - m) → mm c' (rfp c₁ + (dst + 2)) = rhp c₁ →
      (∀ a, rhp c₁ ≤ a → a < rhp c₁ + (Ls.length - m) → mm c' a = mm c a) →
      Fits w dst → Fits w 1 → rfp c' + (dst + 4) < 2 ^ w → mm c' (rfp c' + (dst + 1)) < 2 ^ w →
      rfp c' + (dst + 4) < rhp c₁ + H → mm c' (rfp c' + (dst + 1)) - 1 < rhp c₁ + H →
      let c'' := execs post c'
      SafeAll w post c' ∧ ITB (rhp c₁ + H) post c' ∧ Mid dst room dhp c' c'' ∧ Acc (m + 1) c''.data ∧
      (∀ j, j + 1 < Ls.length - (m + 1) → mm c'' (rhp c₁ + 1 + j) = mm c' (rhp c₁ + 1 + j)) ∧
      mm c'' (rfp c'' + (dst + 2)) = rhp c₁ ∧
      mm c'' (rfp c'' + (dst + 1)) = rhp c₁ + (Ls.length - (m + 1)) ∧
      mm c'' (rfp c'' + (dst + 3)) = mm c' (rhp c₁ + (Ls.length - (m + 1))) ∧ Ex' c'') :
    let c'' := execs post c'
    SafeAll w post c' ∧ ITB (rhp c₁ + H) post c' ∧ BackSt dst room hdr c₁ Ls alloc Acc (m + 1) c'' ∧ Ex' c'' := by
  obtain ⟨hkf, hhf, _, hwin, hbh⟩ := pre_fits hpre; have := hst.hp
  have hmd := (Mid.ofDisc hd).widen (dst := dst) (room := room) (by pm_omega) (by pm_omega)
  have hfp := hst.mid.1; have hfp' := hmd.1.trans hfp; have hhp1 := hst.mid.2.1
  have ks : ∀ i < 4, mm c' (rfp c₁ + (dst + i)) = mm c (rfp c₁ + (dst + i)) :=
    fun i hi => by rw [← hfp]; exact hd.2.2.2.2 _ (by pm_omega) (Or.inl (by pm_omega))
  have k1 : mm c' (rfp c₁ + (dst + 1)) = rhp c₁ + (Ls.length - m) := by rw [ks 1 (by pm_omega), ← hfp, (hst.slots hm).1]
  have hkl : ∀ a, rhp c₁ ≤ a → a < rhp c₁ + (Ls.length - m) → mm c' a = mm c a :=
    fun a _ _ => hd.2.2.2.2 a (by pm_omega) (Or.inr (by pm_omega))
  have hHfit := hhf H le_rfl; unfold Fits at hHfit
  obtain ⟨hPs, hPt, hmidP, hAcc, hbuf', hs2, hs1, hs3, hEx⟩ :=
    hPost hfp' (le_trans hst.hp hmd.2.1) (by simpa using ks 0 (by pm_omega)) k1 (by rw [ks 2 (by pm_omega), ← hfp, hst.s2]) hkl
      (by simpa using (hkf 0 (by pm_omega)).1) (fits_one hpre) (by rw [hfp']; exact (hkf 4 (by pm_omega)).2)
      (by rw [hfp', k1]; pm_omega) (by rw [hfp']; pm_omega) (by rw [hfp', k1]; pm_omega)
  exact ⟨hPs, hPt, ⟨(execs_queries _ _).trans (hq.trans hst.q), ((hst.mid.trans hmd).trans hmidP).mono (by pm_omega),
    by have := hmidP.2.1; have := hmd.2.1; pm_omega, hAcc,
    fun j hj => by rw [hbuf' j hj, hkl _ (by pm_omega) (by pm_omega)]; exact hst.buf j (by pm_omega), hs2,
    fun _ => ⟨hs1, by rw [hs3, show rhp c₁ + (Ls.length - (m + 1)) = rhp c₁ + 1 + (Ls.length - 1 - (m + 1)) by pm_omega,
      hkl _ (by pm_omega) (by pm_omega)]; exact hst.buf _ (by pm_omega)⟩⟩, hEx⟩

section Loops

variable {p : Prog} {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)]

local macro "DE" : term => `(DetEx (spec := spec) w M p)

private theorem seq_eq {o l1 l2 l12 t1 t2 : Nat} {c0 c1 : Cfg} {Q : Cfg → Cfg → Prop}
    (h1 : DE o l1 (· = c0) (fun _ c' => c' = c1) t1) (h2 : DE (o + l1) l2 (· = c1) Q t2) (hl : l1 + l2 = l12) :
    DE o l12 (· = c0) (fun _ c' => Q c1 c') (t1 + t2) :=
  h1.seq h2 hl (fun _ _ _ _ h => h) (fun _ _ _ _ _ h1 h2 => h1 ▸ h2) le_rfl

private abbrev FillInv (c₁ c₀ : Cfg) (hdr n k : Nat) (c : Cfg) : Prop :=
  FillBase c₁ c₀ hdr k c ∧ rg c r8 = fillCur (mm c₁) hdr k ∧ rg c r12 = rhp c₁ + n ∧ TB (rhp c₁ + n + 1) c₀ c

private theorem fill_spec {hb oF hdr n : Nat} {L : List t.denote} (c₁ c₀ : Cfg)
    (hbody : BlockAt p oF fillBody) (hbr : p[oF + 5]? = some (.branch (.lt regHp r12) oF))
    (hrL : RP hb (rhp c₁) (mm c₁) (.list t) L hdr) (hn1 : 1 ≤ n) (hnL : n ≤ L.length) (hhp0 : rhp c₀ = rhp c₁)
    (hr6 : rg c₀ r6 = 1) (hr8 : rg c₀ r8 = hdr) (hr12 : rg c₀ r12 = rhp c₁ + n)
    (hag : AgreeOn hb (rhp c₁) (mm c₁) (mm c₀)) (hfit : Fits w (rhp c₁ + n)) :
    DE oF 6 (· = c₀) (fun c c' => FillPost c₁ c₀ hdr n c' ∧ TB (rhp c₁ + n + 1) c c') (6 * n) := by
  obtain ⟨_, hLb, hLp, _, _, hcells⟩ := hrL
  have hcurB : ∀ k < n, hb ≤ fillCur (mm c₁) hdr k ∧ fillCur (mm c₁) hdr k + 2 ≤ rhp c₁ := fun k hk =>
    match k with | 0 => ⟨hLb, hLp⟩ | j + 1 => ⟨(hcells j (by pm_omega)).1, (hcells j (by pm_omega)).2.1⟩
  refine (DetEx.dw_nat (spec := spec) (w := w) (M := M) (p := p) (o := oF) (lb := 5) (n := n) (.lt regHp r12)
    (fun _ => 5) (FillInv c₁ c₀ hdr n) (fun k c => FillInv c₁ c₀ hdr n (k + 1) c ∧ rg c r7 = cellWord (mm c₁) hdr k)
    (fun c => FillPost c₁ c₀ hdr n c ∧ TB (rhp c₁ + n + 1) c₀ c) hbr (by pm_omega) hn1
    (fun k hkn => DetEx.straight fillBody hbody fillBody_length
      (fun c _ ⟨⟨_, _, hhp, _, _, h6, _, _⟩, h8, _, _⟩ => by have := (hcurB k hkn).2; lm_safe fillBody)
      (fun c _ ⟨⟨hq, hfp, hhp, h3, h5, h6, hlow, hbuf⟩, h8, h12, htb⟩ => by
        obtain ⟨hc1, hc2⟩ := hcurB k hkn; obtain ⟨p1, p2, _⟩ := hcells k (by pm_omega); let c' := execs fillBody c
        have ⟨fm, ffp, fhp, f3, f5, f6, f7, f8, f12⟩ :
            mm c' = Upd (mm c) (rhp c + rg c r6) (mm c (mm c (rg c r8 + rg c r6))) ∧ rfp c' = rfp c ∧
            rhp c' = rhp c + rg c r6 ∧ rg c' r3 = rg c r3 ∧ rg c' r5 = rg c r5 ∧ rg c' r6 = rg c r6 ∧
            rg c' r7 = mm c (mm c (rg c r8 + rg c r6)) ∧ rg c' r8 = mm c (rg c r8 + rg c r6) ∧
            rg c' r12 = rg c r12 := by lm_exec [fillBody]
        have hnext : mm c₁ (fillCur (mm c₁) hdr k + 1) = fillCur (mm c₁) hdr (k + 1) := by
          cases k with | zero => rfl | succ k => exact (cellPtr_succ ..).symm
        have hptr1 : mm c (rg c r8 + rg c r6) = fillCur (mm c₁) hdr (k + 1) := by
          rw [h8, h6, hlow _ (by pm_omega), hag _ (by pm_omega) (by pm_omega), hnext]
        have hval : mm c (mm c (rg c r8 + rg c r6)) = cellWord (mm c₁) hdr k := by
          rw [hptr1]; simp only [fillCur]; rw [hlow _ (by pm_omega), hag _ p1 (by pm_omega)]; rfl
        have htB : TB (rhp c₁ + n + 1) c c' := execs_touchedBelow (by
          have h2 : mm c (rg c r8 + rg c r6) < rhp c₁ + n + 1 := by rw [hptr1]; simp only [fillCur]; pm_omega
          lm_tch fillBody)
        refine ⟨⟨⟨(execs_queries _ _).trans hq, ffp.trans hfp, by rw [fhp, hhp, h6, Nat.add_assoc], f3.trans h3,
          f5.trans h5, f6.trans h6, fun a ha => by rw [fm, hhp, h6, Function.update_of_ne (by pm_omega), hlow a ha],
          fun j hjk => by
            rw [fm, hval, hhp, h6]; by_cases hjeq : j = k
            · subst hjeq; rw [show rhp c₁ + 1 + j = rhp c₁ + j + 1 by pm_omega, Function.update_self]
            · rw [Function.update_of_ne (by pm_omega)]; exact hbuf j (by pm_omega)⟩,
          by rw [f8, hptr1], f12.trans h12, htb.trans htB⟩, by rw [f7, hval]⟩))
    (fun _ ⟨⟨hb, _, h12, htb⟩, e7⟩ =>
      have heq : n - 1 + 1 = n := by pm_omega
      ⟨by simp [condHolds, hb.2.2.1, h12]; pm_omega, ⟨by simpa [FillBase, goto, heq] using hb, e7⟩, tGR.2 htb⟩)
    (fun _ _ _ ⟨⟨hb, h8, h12, htb⟩, _⟩ => ⟨by simp [condHolds, hb.2.2.1, h12]; pm_omega, hb, h8, h12, tGR.2 htb⟩)).mono rfl
    (fun _ _ hc => by
      subst hc
      exact ⟨⟨rfl, rfl, by simpa using hhp0, rfl, rfl, hr6, fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩,
        by simpa [fillCur] using hr8, hr12, TouchedBelow.refl _ _⟩)
    (fun _ _ _ hc h => by subst hc; exact h) (by simp; pm_omega)

private abbrev LoopBlks (p : Prog) (oE lf lFP lP : Nat) (entry fillPre post : RIs) : Prop :=
  BlockAt p oE entry ∧ p[oE + 9]? = some (.branch (.lt r12 r6) (oE + (lf + (lFP + lP + 20)))) ∧
  BlockAt p (oE + 10) fillPre ∧ BlockAt p (oE + (lFP + 10)) fillBody ∧
  p[oE + (lFP + 15)]? = some (.branch (.lt regHp r12) (oE + (lFP + 10))) ∧
  BlockAt p (oE + (lFP + 16)) initDW ∧ BlockAt p (oE + (lFP + 19) + lf) post ∧
  p[oE + (lFP + 19) + (lf + lP)]? = some (.branch (.lt r10 r11) (oE + (lFP + 19)))

private def FillPreOk (w dst room hdr n ceil : Nat) (tr : Bool) (fillPre : RIs)
    (c₁ cB cFP : Cfg) (Acc : Nat → RAMData numRegs → Prop) : Prop :=
  SafeAll w fillPre cB ∧ (tr = true → ITB ceil fillPre cB ∧ rhp c₁ + n < ceil) ∧
  cFP.queries = c₁.queries ∧ rfp cFP = rfp c₁ ∧ rhp cFP = rhp c₁ ∧
  rg cFP r3 = rfp c₁ + (dst + 1) ∧ rg cFP r5 = rfp c₁ + (dst + 2) ∧ rg cFP r6 = 1 ∧
  rg cFP r8 = hdr ∧ rg cFP r12 = rhp c₁ + n ∧ mm cFP (rfp c₁ + (dst + 2)) = rhp c₁ ∧
  (∀ a < rhp c₁, a < rfp c₁ + dst ∨ rfp c₁ + dst + room ≤ a → mm cFP a = mm c₁ a) ∧
  Fits w (rhp c₁ + n) ∧
  ∀ cF, FillPost c₁ cFP hdr n cF → Mid dst room n c₁ (execs initDW cF) →
    mm (execs initDW cF) = Upd (Upd (mm cF) (rfp c₁ + (dst + 1)) (rhp c₁ + n))
      (rfp c₁ + (dst + 3)) (cellWord (mm c₁) hdr (n - 1)) → Acc 0 (execs initDW cF).data

private theorem backLoop_core {Δ : List (Ty S)} {β : Type} {hb dst room oE lf lFP lP H hdr Tbt : Nat}
    {ρ : Env Γ} {offs offsF : Slots} {L Ls : List t.denote} {c₁ : Cfg}
    (step : t.denote → β → β) (z0 : β) (tfA tfE : t.denote → β → Nat) (entry fillPre post : RIs)
    (hlE : entry.length = 9) (hlFP : fillPre.length = lFP) (hlP : post.length = lP) (hlPpos : 0 < lP)
    (hroom : 5 ≤ room) (hpre : FP ρ offs hb dst room H c₁) (hrL : RP hb (rhp c₁) (mm c₁) (.list t) L hdr)
    (hnL : Ls.length ≤ L.length) (bl : LoopBlks p oE lf lFP lP entry fillPre post)
    (fBody : Expr O Δ u) (tFB : Env Δ → Nat) (tr : Bool) (ceil : Nat)
    (hFok : ExprOK w M enc p (oE + (lFP + 19)) lf fBody offsF (dst + 4) (room - 4) tFB ∧
      (tr = true → ExprTouched w M enc p (oE + (lFP + 19)) lf fBody offsF (dst + 4) (room - 4) tFB))
    (envF : (k : Nat) → k < Ls.length → Env Δ)
    (htfEq : ∀ k (hk : k < Ls.length), tFB (envF k hk) = tfE (revAt Ls hk) (foldrAcc step Ls z0 k))
    (Acc : Nat → RAMData numRegs → Prop) (Ex : Nat → Cfg → Prop) (Exit : Cfg → Prop)
    (hEsafe : SafeAll w entry c₁) (er6 : rg (execs entry c₁) r6 = 1) (er12 : rg (execs entry c₁) r12 = Ls.length)
    (hNil : Ls = [] → Exit (goto (execs entry c₁) (oE + (lf + (lFP + lP + 20)))) ∧ 10 ≤ Tbt)
    (hEtch : tr = true → ITB ceil entry c₁) (hcl : rhp c₁ + H ≤ ceil)
    (hFP_ok : 1 ≤ Ls.length → FillPreOk w dst room hdr Ls.length ceil tr fillPre c₁
      (goto (execs entry c₁) (oE + 10)) (execs fillPre (goto (execs entry c₁) (oE + 10))) Acc)
    (hPreF : ∀ k (hk : k < Ls.length) c, BackSt dst room hdr c₁ Ls (revAlloc step tfA Ls z0) Acc k c →
      FP (envF k hk) offsF hb (dst + 4) (room - 4) (tFB (envF k hk)) c ∧
      exprFitsW w enc fBody (envF k hk) ∧ rhp c + tFB (envF k hk) ≤ ceil)
    (hStep : ∀ k (hk : k < Ls.length) c c', BackSt dst room hdr c₁ Ls (revAlloc step tfA Ls z0) Acc k c →
      c'.queries = c.queries → FD u hb (dst + 4) (room - 4) (tFB (envF k hk)) c (fBody.eval (envF k hk)) c' →
      SafeAll w post c' ∧ (tr = true → ITB ceil post c') ∧
      BackSt dst room hdr c₁ Ls (revAlloc step tfA Ls z0) Acc (k + 1) (execs post c') ∧
      Ex (k + 1) (execs post c') ∧ rg (execs post c') r10 = rhp c₁ ∧
      rg (execs post c') r11 = rhp c₁ + (Ls.length - (k + 1)))
    (hExit : ∀ c, BackSt dst room hdr c₁ Ls (revAlloc step tfA Ls z0) Acc Ls.length c → Ex Ls.length c →
      Exit (goto c (oE + (lFP + 19) + (lf + lP + 1))))
    (hTime : 1 ≤ Ls.length → 13 + lFP + foldrX step (fun x a => tfE x a + (lP + 7)) Ls z0 ≤ Tbt) :
    DE oE (lf + (lFP + lP + 20)) (· = c₁) (fun c c' => Exit c' ∧ (tr = true → TB ceil c c')) Tbt := by
  obtain ⟨bE, br0, bFP, bFB, brF, bInit, bPost, br1⟩ := bl
  let St := BackSt dst room hdr c₁ Ls (revAlloc step tfA Ls z0) Acc
  have hent := DetEx.str_pt (spec := spec) (M := M) entry bE hlE hEsafe
  rcases Nat.eq_zero_or_pos Ls.length with hL0 | hn1
  · have hLs0 : Ls = [] := List.eq_nil_of_length_eq_zero hL0; obtain ⟨hEx0, hT0⟩ := hNil hLs0
    refine hent.seq_pw (fun _ _ hc => by
      subst hc; exact (DetEx.brT_pt (spec := spec) (len := lf + (lFP + lP + 11)) (.lt r12 r6) br0 (by pm_omega) (by pm_omega)
        (by simp [condHolds, er12, er6, hLs0])).mono rfl (fun _ _ h => h) (fun _ _ _ _ h => by
          subst h; rw [show oE + 9 + (lf + (lFP + lP + 11)) = oE + (lf + (lFP + lP + 20)) by pm_omega]
          exact ⟨hEx0, fun ht => tGR.2 (execs_touchedBelow (hEtch ht))⟩) le_rfl) (by pm_omega) (by pm_omega)
  · obtain ⟨fps, fpt, fpq, fpfp, fphp, fp3, fp5, fp6, fp8, fp12, fps2, fpmid, fpfit, fpacc⟩ := hFP_ok hn1
    let cB := goto (execs entry c₁) (oE + 10); let cFP := execs fillPre cB
    have hEFP := seq_eq (seq_eq hent (DetEx.brF_pt (spec := spec) (M := M) (.lt r12 r6) br0 (by pm_omega)
      (by simp only [condHolds, er12, er6, decide_eq_false_iff_not]; pm_omega)) rfl)
      (DetEx.str_pt (spec := spec) (M := M) fillPre bFP hlFP fps) (show 9 + 1 + lFP = lFP + 10 by pm_omega)
    have hEFill := seq_eq hEFP (fill_spec c₁ cFP bFB (by rw [show oE + (lFP + 10) + 5 = oE + (lFP + 15) by pm_omega]; exact brF)
      hrL hn1 hnL fphp fp6 fp8 fp12 (fun a _ h2 => fpmid a h2 (Or.inr (by have := hpre.2.2.2.1; pm_omega))) fpfit)
      (show lFP + 10 + 6 = lFP + 16 by pm_omega)
    have hInit_of : ∀ cF, FillPost c₁ cFP hdr Ls.length cF →
        SafeAll w initDW cF ∧ ITB (rhp c₁ + H) initDW cF ∧ St 0 (execs initDW cF) := by
      rintro cF ⟨⟨hqF, hfpF, hhpF, hr3F, hr5F, hr6F, hlowF, hbufF⟩, hr7F⟩
      obtain ⟨hkf, -, -, hwin, hbh⟩ := pre_fits hpre; let cI := execs initDW cF
      have ⟨im, ifp, ihp⟩ : mm cI = Upd (Upd (mm cF) (rg cF r3) (rhp cF)) (rg cF r5 + rg cF r6) (rg cF r7) ∧
          rfp cI = rfp cF ∧ rhp cI = rhp cF := by lm_exec [initDW]
      rw [hr3F, hr5F, hr6F, hr7F, hhpF, fp3, fp5, show rfp c₁ + (dst + 2) + 1 = rfp c₁ + (dst + 3) by pm_omega] at im
      have hmid0 : Mid dst room Ls.length c₁ cI := ⟨ifp.trans (hfpF.trans fpfp), by rw [ihp, hhpF]; pm_omega, by rw [ihp, hhpF],
        fun a ha hw => by rw [im]; upd_ne; rw [hlowF a (by pm_omega)]; exact fpmid a ha hw⟩
      have h3f := (hkf 3 (by pm_omega)).2
      exact ⟨by lm_safe initDW; rw [hr5F, hr6F, fp5]; pm_omega,
        by lm_tch initDW; rw [hr3F, hr5F, hr6F, fp3, fp5]; exact ⟨by pm_omega, by pm_omega⟩,
        (execs_queries _ _).trans (hqF.trans fpq), hmid0, by rw [ihp, hhpF]; pm_omega,
        fpacc cF ⟨⟨hqF, hfpF, hhpF, hr3F, hr5F, hr6F, hlowF, hbufF⟩, hr7F⟩ hmid0 im,
        fun j hj => by rw [im]; upd_ne; exact hbufF j (by pm_omega),
        by rw [hmid0.1, im]; upd_ne; rw [hlowF _ (by pm_omega), fps2],
        fun _ => by rw [hmid0.1]; exact ⟨by rw [im]; upd_ne; rw [Function.update_self]; pm_omega, by rw [im, Function.update_self]; rfl⟩⟩
    have hSetup := hEFill.seq_pw (Q2 := fun _ c' => St 0 c' ∧ (tr = true → TB ceil c₁ c')) (fun cF _ ⟨hF, hTF⟩ =>
      (DetEx.str_pt (spec := spec) (M := M) initDW bInit initDW_length (hInit_of cF hF).1).mono rfl (fun _ _ h => h)
        (fun _ _ _ _ hc => by
          subst hc; exact ⟨(hInit_of cF hF).2.2, fun ht => let ⟨hFPt, _⟩ := fpt ht
            (tGR.2 (execs_touchedBelow (hEtch ht))).trans
              ((execs_touchedBelow hFPt).trans ((hTF.mono (by pm_omega)).trans (execs_touchedBelow ((hInit_of cF hF).2.1.mono hcl))))⟩) le_rfl)
      (show lFP + 16 + 3 = lFP + 19 by pm_omega) le_rfl
    have hdw := DetEx.dw_nat (spec := spec) (w := w) (M := M) (p := p) (o := oE + (lFP + 19)) (lb := lf + lP)
      (n := Ls.length) (.lt r10 r11) (fun k => if hk : k < Ls.length then tFB (envF k hk) + lP else 0)
      (fun k c => St k c ∧ (tr = true → TB ceil c₁ c))
      (fun k c => (St (k + 1) c ∧ (tr = true → TB ceil c₁ c)) ∧ Ex (k + 1) c ∧
        rg c r10 = rhp c₁ ∧ rg c r11 = rhp c₁ + (Ls.length - (k + 1)))
      (fun c => Exit c ∧ (tr = true → TB ceil c₁ c)) br1 (by pm_omega) hn1
      (fun k hk => DetEx.of_pointwise fun c _ hI => by
        obtain ⟨hPr, hFt, hCl⟩ := hPreF k hk c hI.1
        refine (DetEx.expr_pt (spec := spec) (ceil := ceil) hFok hPr hFt hCl).seq_pw (l2 := lP) (t2 := lP) (fun c' _ ⟨hq, hd, hTf⟩ => ?_)
          rfl (by simp only [dite_eq_left hk]; exact le_rfl)
        obtain ⟨hPs, hPt, hst', hex', g10, g11⟩ := hStep k hk c c' hI.1 hq hd
        exact (DetEx.str_pt (spec := spec) post bPost hlP hPs).mono rfl (fun _ _ h => h) (fun _ _ _ _ hc => by
          subst hc; exact ⟨⟨hst', fun ht => (hI.2 ht).trans ((hTf ht).trans (execs_touchedBelow (hPt ht)))⟩, hex', g10, g11⟩) le_rfl)
      (fun c ⟨⟨hs, hT⟩, hex, g10, g11⟩ => by
        have heq : Ls.length - 1 + 1 = Ls.length := by pm_omega
        rw [heq] at hs hex; exact ⟨by simp [condHolds, g10, g11, heq], hExit c hs hex, fun ht => tGR.2 (hT ht)⟩)
      (fun _ hk c ⟨⟨hs, hT⟩, _, g10, g11⟩ => ⟨by simp [condHolds, g10, g11]; pm_omega,
        ⟨hs.q, hs.mid, hs.hp, hs.acc, hs.buf, hs.s2, hs.slots⟩, fun ht => tGR.2 (hT ht)⟩)
    refine hSetup.seq hdw (by pm_omega) (fun _ _ _ _ h => h) (fun _ _ _ _ hc _ h => hc ▸ h) ?_
    have hsum : ((List.range Ls.length).map (fun k => if hk : k < Ls.length then tFB (envF k hk) + lP else 0)).sum =
        foldrX step (fun x a => tfE x a + lP) Ls z0 := by
      have h1 := sum_range_foldrX step tfE lP Ls z0 Ls.length le_rfl; rw [Nat.sub_self, List.drop_zero] at h1
      rw [← h1]; congr 1; exact List.map_congr_left fun k _ => by by_cases hkl : k < Ls.length <;> simp [hkl, htfEq]
    have := foldrX_add_const step tfE lP Ls z0; have := foldrX_add_const step tfE (lP + 7) Ls z0
    have := Nat.add_mul lP 7 Ls.length; have := hTime hn1; rw [hsum]; pm_omega

end Loops

private def mapT {α : Type} (tf : α → Nat) (Ls : List α) : Nat := (Ls.map (fun x => tf x + 28)).sum + 24
private abbrev mapAlloc {α : Type} (tf : α → Nat) (Ls : List α) : Nat → Nat :=
  revAlloc (fun _ (_ : Unit) => ()) (fun x _ => tf x + 2) Ls ()

private theorem mapAlloc_le {α : Type} (tf : α → Nat) (Ls : List α) (m : Nat) : mapAlloc tf Ls m + 2 ≤ mapT tf Ls := by
  have h1 := revAlloc_le (fun _ (_ : Unit) => ()) (fun x _ => tf x + 2) Ls () m
  rw [foldrX_unit] at h1; dsimp only [mapAlloc]; simp only [mapT, sum_map_add_const] at h1 ⊢; pm_omega

private def MapAcc (hb dst : Nat) (c₁ : Cfg) (Ls : List t.denote) (F : t.denote → u.denote) (m : Nat) (d : RAMData numRegs) : Prop :=
  CC (w := w) (enc := enc) hb (d.regs regHp) d.mem ((Ls.drop (Ls.length - m)).map F) (d.mem (d.regs regFp + dst)) ∧ d.mem (rhp c₁) = Ls.length

@[expose] def codeMapB (K : Nat) (gl : Gen) (ll : Nat) (gf : Gen) (lf : Nat) : Gen := fun offs dst o =>
  gl offs dst o ++ mapEntry K dst ++ ([.branch (.lt r12 r6) (o + ll + lf + 47)] : RIs) ++
    mapFillPre ++ fillBody ++ ([.branch (.lt regHp r12) (o + ll + 16)] : RIs) ++ initDW ++
    gf ((dst + 3) :: offs) (dst + 4) (o + ll + 25) ++ mapPost dst ++ ([.branch (.lt r10 r11) (o + ll + 25)] : RIs) ++ mapExit
@[expose] def mapBLen (_ ll lf : Nat) : Nat := ll + lf + 52
@[expose] def mapBReq (_ rl rf : Nat) : Nat := max 5 (max rl (rf + 4))

private theorem mapPost_step {hb dst room m : Nat} {Ls : List t.denote} {F : t.denote → u.denote}
    {tf' : t.denote → Nat} {c₁ c c' : Cfg}
    (hroom : 5 ≤ room) (hm : m < Ls.length) (hwin : rfp c₁ + dst + room ≤ hb) (hbh : hb ≤ rhp c₁)
    (hhf : ∀ j ≤ mapT tf' Ls, Fits w (rhp c₁ + j))
    (halloc : mapAlloc tf' Ls (m + 1) ≤ mapT tf' Ls)
    (halloc_s : mapAlloc tf' Ls (m + 1) = mapAlloc tf' Ls m + (tf' (revAt Ls hm) + 2))
    (hst : BackSt dst room (mm c₁ (rfp c₁ + dst)) c₁ Ls (mapAlloc tf' Ls) (MapAcc (w := w) (enc := enc) hb dst c₁ Ls F) m c)
    (hd : FD u hb (dst + 4) (room - 4) (tf' (revAt Ls hm)) c (F (revAt Ls hm)) c')
    (hfp' : rfp c' = rfp c₁) (hhp' : rhp c₁ + (Ls.length - m) ≤ rhp c')
    (ks0 : mm c' (rfp c₁ + dst) = mm c (rfp c₁ + dst))
    (k1 : mm c' (rfp c₁ + (dst + 1)) = rhp c₁ + (Ls.length - m))
    (ks2 : mm c' (rfp c₁ + (dst + 2)) = rhp c₁)
    (kl : ∀ a, rhp c₁ ≤ a → a < rhp c₁ + (Ls.length - m) → mm c' a = mm c a)
    (f0 : Fits w dst) (f1 : Fits w 1) (f4 : rfp c' + (dst + 4) < 2 ^ w) (fp1 : mm c' (rfp c' + (dst + 1)) < 2 ^ w)
    (b4 : rfp c' + (dst + 4) < rhp c₁ + mapT tf' Ls) (bp1 : mm c' (rfp c' + (dst + 1)) - 1 < rhp c₁ + mapT tf' Ls) :
    let c'' := execs (mapPost dst) c'
    SafeAll w (mapPost dst) c' ∧ ITB (rhp c₁ + mapT tf' Ls) (mapPost dst) c' ∧ Mid dst room 2 c' c'' ∧
    MapAcc (w := w) (enc := enc) hb dst c₁ Ls F (m + 1) c''.data ∧
    (∀ j, j + 1 < Ls.length - (m + 1) → mm c'' (rhp c₁ + 1 + j) = mm c' (rhp c₁ + 1 + j)) ∧
    mm c'' (rfp c'' + (dst + 2)) = rhp c₁ ∧ mm c'' (rfp c'' + (dst + 1)) = rhp c₁ + (Ls.length - (m + 1)) ∧
    mm c'' (rfp c'' + (dst + 3)) = mm c' (rhp c₁ + (Ls.length - (m + 1))) ∧
    ((rg c'' r2 = rfp c₁ + dst ∧ rg c'' r6 = 1 ∧ rg c'' r9 = mm c'' (rfp c₁ + dst) ∧
      (m + 1 = Ls.length → rg c'' r12 = Ls.length)) ∧ rg c'' r10 = rhp c₁ ∧ rg c'' r11 = rhp c₁ + (Ls.length - (m + 1))) := by
  have hmd := (Mid.ofDisc hd).widen (dst := dst) (room := room) (by pm_omega) (by pm_omega)
  have ⟨hch, hmH0⟩ := hst.acc; rw [hst.mid.1] at hch; have hres := disc_repr hd
  have hc'_H0 : mm c' (rhp c₁) = Ls.length := by rw [kl (rhp c₁) le_rfl (by pm_omega), hmH0]
  have hch' := cc_transfer hch (agree_of_mid hmd (by rw [hst.mid.1]; exact hwin)) hmd.2.1; let c'' := execs (mapPost dst) c'
  have ⟨pm, pfp, php, pr2, pr6, pr9, pr10, pr11, pr12⟩ :
      mm c'' = Upd (Upd (Upd (Upd (Upd (mm c') (rhp c') (mm c' (rfp c' + (dst + 4)))) (rhp c' + 1) (mm c' (rfp c' + dst)))
        (rfp c' + dst) (rhp c')) (rfp c' + (dst + 1)) (mm c' (rfp c' + (dst + 1)) - 1))
        (rfp c' + (dst + 3)) (mm c' (mm c' (rfp c' + (dst + 1)) - 1)) ∧
      rfp c'' = rfp c' ∧ rhp c'' = rhp c' + 2 ∧ rg c'' r2 = rfp c' + dst ∧ rg c'' r6 = 1 ∧ rg c'' r9 = rhp c' ∧
      rg c'' r10 = mm c' (rfp c' + (dst + 2)) ∧ rg c'' r11 = mm c' (rfp c' + (dst + 1)) - 1 ∧
      rg c'' r12 = mm c' (mm c' (rfp c' + (dst + 1)) - 1) := by lm_exec [mapPost]
  have hhp_c'2 : rhp c' + 2 ≤ rhp c₁ + mapAlloc tf' Ls (m + 1) := by have := hst.mid.2.2.1; have := hmd.2.2.1; pm_omega
  have hh2 : rhp c' + 2 < 2 ^ w := by have := hhf (mapT tf' Ls) le_rfl; unfold Fits at this; pm_omega
  have hPs : SafeAll w (mapPost dst) c' := by lm_safe mapPost
  have hPt : ITB (rhp c₁ + mapT tf' Ls) (mapPost dst) c' := by lm_tch mapPost
  rw [hfp'] at pm pfp pr2 pr10 pr11 pr12 hres; rw [ks2] at pr10
  rw [ks0, k1, show rhp c₁ + (Ls.length - m) - 1 = rhp c₁ + (Ls.length - (m + 1)) by pm_omega] at pm
  rw [k1, show rhp c₁ + (Ls.length - m) - 1 = rhp c₁ + (Ls.length - (m + 1)) by pm_omega] at pr11 pr12
  have hmidP : Mid dst room 2 c' c'' := ⟨pfp.trans hfp'.symm, by pm_omega, by pm_omega, fun _ _ hw => by rw [hfp'] at hw; rw [pm]; upd_ne⟩
  have hcc0 : mm c'' (rfp c'' + dst) = rhp c' := by rw [pfp, pm]; upd_ne; exact Function.update_self ..
  refine ⟨hPs, hPt, hmidP, ⟨?_, by rw [pm]; upd_ne; exact hc'_H0⟩, fun _ _ => by rw [pm]; upd_ne,
    by rw [pfp, pm]; upd_ne; exact ks2, by rw [pfp, pm]; upd_ne; exact Function.update_self ..,
    by rw [pfp, pm, Function.update_self],
    ⟨pr2, pr6, by rw [pr9, ← pfp, hcc0],
      fun hm1 => by rw [pr12, show rhp c₁ + (Ls.length - (m + 1)) = rhp c₁ by pm_omega, hc'_H0]⟩, pr10, pr11⟩
  rw [hcc0, drop_rev_step Ls hm, List.map_cons]; rw [revAt, List.getElem_reverse] at hres
  exact cc_cons hch' hres (agree_of_mid hmidP (by rw [hfp']; exact hwin)) (by pm_omega) le_rfl
    (by dsimp only [c''] at php; rw [php]) (by rw [pm]; upd_ne; exact Function.update_self ..) (by rw [pm]; upd_ne; exact Function.update_self ..)

private theorem gen_mapB_M (tr : Bool) (K : Nat) (l : Expr O Γ (.list t)) (f : Expr O (t :: Γ) u)
    {gl gf : Gen} {ll rl lf rf : Nat} {Xl : Env Γ → Nat} {Xf : Env (t :: Γ) → Nat}
    (hl : GenOKM w M enc B tr gl ll rl Xl l) (hf : GenOKM w M enc B tr gf lf rf Xf f) (hB28 : 28 ≤ B) :
    GenOKM w M enc B tr (codeMapB K gl ll gf lf) (mapBLen K ll lf) (mapBReq K rl rf)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xf (.cons x ρ))) (.mapB K l f) := by
  obtain ⟨hlL, tL, hbL, okL⟩ := hl; obtain ⟨hlF, tF, hbF, okF⟩ := hf
  refine ⟨fun _ _ _ => by simp only [codeMapB, mapBLen]; blen [hlL, hlF],
    fun ρ => tL ρ + mapT (fun x => tF (.cons x ρ)) ((l.eval ρ).take K), fun ρ => by
      have h1 := back_cost_le (K := K) (fc := f.cost) (cStep := 28) (cBase := 24) (fun _ (_ : Unit) => ())
        (tf := fun x _ => tF (.cons x ρ)) (Xf := fun x _ => Xf (.cons x ρ)) (L := l.eval ρ) (z0 := ()) (fun x _ => hbF (.cons x ρ)) hB28 (by pm_omega)
      rw [foldrX_unit, foldrX_unit] at h1; have := hbL ρ; simp only [mapT, Expr.cost, loopX, Nat.mul_add] at h1 ⊢; pm_omega,
    fun p offs dst room o hr hblk => by
      simp only [mapBReq] at hr; simp only [codeMapB] at hblk; pop_blks hblk => b10, b9, b8, b7, b6, b5, b4, b3, b2, b1
      have h1 := okL p offs dst room o (by pm_omega) hblk
      have h2 := okF p ((dst + 3) :: offs) (dst + 4) (room - 4) (o + ll + 25) (by pm_omega) (bc b7 [hlL])
      exact toOKAndTouched fun ρ hb _ spec _ _ => DetEx.of_pointwise fun c₀ _ ⟨hF0, hK, hfl, hff⟩ => by
        set L := l.eval ρ; set Ls := L.take K; set tf' : t.denote → Nat := fun x => tF (.cons x ρ)
        set F : t.denote → u.denote := fun x => f.eval (.cons x ρ); set T := tL ρ + mapT tf' Ls; set ceil := rhp c₀ + T
        refine (DetEx.expr_pt (spec := spec) (ceil := ceil) h1 (FramePre.mono_head hF0 (by pm_omega)) hfl (by pm_omega)).seq_pw
          (l2 := lf + 52) (t2 := mapT tf' Ls) (fun c₁ _ ⟨hqL, hdL, htL⟩ => ?_)
          (show ll + (lf + 52) = mapBLen K ll lf by simp only [mapBLen]; pm_omega) le_rfl
        have hmL := Mid.ofDisc hdL; have hrL := disc_repr hdL
        have hpre : FP ρ offs hb dst room (mapT tf' Ls) c₁ := FramePre.mono_head (pre_of_mid hF0 hmL (by pm_omega) le_rfl le_rfl) (by pm_omega)
        have hval : ∀ x ∈ Ls, ValFitsW w enc t x := fun x hx => (exprFitsW_val w enc l ρ hF0.2.2.2.2.2.2 hfl).2 x (List.mem_of_mem_take hx)
        have hcl : rhp c₁ + mapT tf' Ls ≤ ceil := by have := hmL.2.2.1; pm_omega
        obtain ⟨hkf, hhf, _, hwin, hbh⟩ := pre_fits hpre
        have hlenLs : Ls.length = K - (K - L.length) := by simp only [Ls, List.length_take]; pm_omega
        let cE := execs (mapEntry K dst) c₁
        have ⟨em, efp, ehp, er2, er6, er8, er9, er12⟩ :
            mm cE = mm c₁ ∧ rfp cE = rfp c₁ ∧ rhp cE = rhp c₁ ∧ rg cE r2 = rfp c₁ + dst ∧ rg cE r6 = 1 ∧
            rg cE r8 = mm c₁ (rfp c₁ + dst) ∧ rg cE r9 = 0 ∧ rg cE r12 = K - (K - mm c₁ (mm c₁ (rfp c₁ + dst))) := by lm_exec [mapEntry]
        rw [hrL.2.2.2.1, ← hlenLs] at er12; dsimp only [cE, Ls, L] at em efp ehp er2 er6 er8 er9 er12
        let ExitP (c : Cfg) := c.queries = c₁.queries ∧ Mid dst room (mapT tf' Ls - 2) c₁ c ∧
          rg c r2 = rfp c₁ + dst ∧ rg c r6 = 1 ∧ rg c r12 = Ls.length ∧ CC (w := w) (enc := enc) hb (rhp c) (mm c) (Ls.map F) (rg c r9)
        have hnH0 : Ls.length + 2 ≤ mapT tf' Ls := by have := mapAlloc_le tf' Ls 0; simp only [mapAlloc, revAlloc] at this; pm_omega
        have hbt := backLoop_core (spec := spec) (oE := o + ll) (lf := lf) (lFP := 6) (lP := 21) (Tbt := mapT tf' Ls - 5)
          (fun _ (_ : Unit) => ()) () (fun x _ => tf' x + 2) (fun x _ => tf' x) (mapEntry K dst) mapFillPre (mapPost dst)
          rfl rfl rfl (by pm_omega) (by pm_omega) hpre hrL (by simp [Ls, L])
          ⟨bc b1 [hlL], bs b2 [hlL], bc b3 [hlL], bc b4 [hlL], bs b5 [hlL], bc b6 [hlL], bc b8 [hlL, hlF], bs b9 [hlL, hlF]⟩
          f tF tr ceil (by rw [show o + ll + (6 + 19) = o + ll + 25 by pm_omega]; exact h2) (fun k hk => .cons (revAt Ls hk) ρ) (fun _ _ => rfl)
          (MapAcc (w := w) (enc := enc) hb dst c₁ Ls F)
          (fun m c => rg c r2 = rfp c₁ + dst ∧ rg c r6 = 1 ∧ rg c r9 = mm c (rfp c₁ + dst) ∧ (m = Ls.length → rg c r12 = Ls.length)) ExitP
          (by have := (hkf 0 (by pm_omega)).1; have := (hkf 0 (by pm_omega)).2; have := fits_one hpre; lm_safe mapEntry) er6 er12
          (fun h0 => ⟨⟨execs_queries _ _, ⟨efp, by rw [show rhp (goto cE _) = rhp c₁ from ehp],
            by rw [show rhp (goto cE _) = rhp c₁ from ehp]; pm_omega, fun _ _ _ => congrFun em _⟩,
            er2, er6, by dsimp only [Ls, L] at h0 ⊢; simp only [goto_data, er12, h0], by rw [h0]; simp only [List.map_nil, goto_data]; exact fun _ hk => absurd hk (Nat.not_lt_zero _)⟩, by simp [mapT]⟩)
          (fun _ => by have := hrL.2.2.1; unfold mapT at hcl; lm_tch mapEntry) hcl
          (fun hn1 => by
            let cB := goto cE (o + ll + 10); let cFP := execs mapFillPre cB
            have ⟨fpm, fpfp, fphp, fpr3, fpr5, fpr6, fpr8, fpr12⟩ :
                mm cFP = Upd (Upd (Upd (mm c₁) (rfp c₁ + dst) 0) (rhp c₁) Ls.length) ((rfp c₁ + dst + 1) + 1) (rhp c₁) ∧
                rfp cFP = rfp c₁ ∧ rhp cFP = rhp c₁ ∧ rg cFP r3 = rfp c₁ + dst + 1 ∧ rg cFP r5 = (rfp c₁ + dst + 1) + 1 ∧
                rg cFP r6 = 1 ∧ rg cFP r8 = mm c₁ (rfp c₁ + dst) ∧ rg cFP r12 = rhp c₁ + Ls.length := by
              lm_exec [mapFillPre, em, efp, ehp, er2, er6, er8, er9, er12]
            have h1f := (hkf 1 (by pm_omega)).2; have h2f := (hkf 2 (by pm_omega)).2; have hLf := hhf Ls.length (by pm_omega)
            exact ⟨by lm_safe mapFillPre; exact ⟨by rw [er2, er6]; pm_omega, by rw [er2, er6]; pm_omega, by rw [ehp, er12]; exact hLf⟩,
              fun _ => ⟨by lm_tch mapFillPre, by pm_omega⟩, (execs_queries _ _).trans (execs_queries _ _),
              fpfp, fphp, by rw [fpr3]; pm_omega, by rw [fpr5]; pm_omega, fpr6, fpr8, fpr12,
              by rw [fpm, show rfp c₁ + dst + 1 + 1 = rfp c₁ + (dst + 2) by pm_omega, Function.update_self],
              fun _ _ _ => by rw [fpm]; upd_ne, hLf, fun cF hFill _ im =>
                ⟨by simp only [Nat.sub_zero, List.drop_length, List.map_nil]; exact fun _ hk => absurd hk (Nat.not_lt_zero _),
                  by rw [im]; upd_ne; rw [hFill.1.2.2.2.2.2.2.1 _ le_rfl, fpm]; upd_ne; exact Function.update_self ..⟩⟩)
          (fun m hm c hst => by
            have halloc : mapAlloc tf' Ls m + tf' (revAt Ls hm) ≤ mapT tf' Ls := by
              have := mapAlloc_le tf' Ls (m + 1); simp only [mapAlloc, revAlloc, dite_eq_left hm] at this; dsimp only [mapAlloc]; pm_omega
            have hmem : revAt Ls hm ∈ Ls := List.mem_reverse.mp (List.getElem_mem (by simpa using hm))
            obtain ⟨hf0, ho0, hb0, hw, hbh, hfit, he0, hC⟩ := back_preF (tm := tf' _) hpre hst.mid (by pm_omega) halloc hcl
            exact ⟨⟨⟨rev_elem_repr hrL rfl hst.mid hwin hm (hst.slots hm).2, hf0⟩,
              fun o' ho' => by rcases List.mem_cons.mp ho' with rfl | ho' <;> [pm_omega; (have := ho0 o' ho'; pm_omega)],
              hb0, hw, hbh, hfit, ⟨hval _ hmem, he0⟩⟩, hff _ hmem, hC⟩)
          (fun m hm c c' hst hq' hd => by
            have halloc := mapAlloc_le tf' Ls (m + 1)
            have halloc_s : mapAlloc tf' Ls (m + 1) = mapAlloc tf' Ls m + (tf' (revAt Ls hm) + 2) := by simp [mapAlloc, revAlloc, hm]
            obtain ⟨hPs, hPt, hst', hex, g10, g11⟩ := back_step_gen (mapPost dst) (dhp := 2)
              (Ex' := fun c'' => (rg c'' r2 = rfp c₁ + dst ∧ rg c'' r6 = 1 ∧ rg c'' r9 = mm c'' (rfp c₁ + dst) ∧
                (m + 1 = Ls.length → rg c'' r12 = Ls.length)) ∧ rg c'' r10 = rhp c₁ ∧ rg c'' r11 = rhp c₁ + (Ls.length - (m + 1)))
              (by pm_omega) hpre hst hm (by pm_omega) (by dsimp only [mapAlloc, tf'] at halloc_s ⊢; pm_omega) hq' hd
              (mapPost_step (by pm_omega) hm hwin hbh hhf (by pm_omega) halloc_s hst hd)
            exact ⟨hPs, fun _ => hPt.mono hcl, hst', hex, g10, g11⟩)
          (fun _ hst ⟨g2, g6, g9, g12⟩ => by
            have hch' := hst.acc.1; simp only [Nat.sub_self, List.drop_zero] at hch' ⊢
            have hml := mapAlloc_le tf' Ls Ls.length; dsimp only [mapAlloc] at hml
            exact ⟨hst.q, hst.mid.mono (by pm_omega), g2, g6, g12 rfl, by simp only [goto_data, g9, ← hst.mid.1]; exact hch'⟩)
          (fun _ => by rw [foldrX_unit]; simp only [mapT, show (21 : Nat) + 7 = 28 from rfl]; pm_omega)
        refine hbt.seq_pw (l2 := 5) (t2 := 5) (fun cM _ ⟨⟨hqT, hmT, er2, er6, er12, hch⟩, hT1⟩ => ?_) (by pm_omega) (by simp only [mapT]; pm_omega)
        have hExS : SafeAll w mapExit cM := by
          have := hmT.2.2.1; have : 2 ≤ mapT tf' Ls := by simp [mapT]
          have := hhf (mapT tf' Ls) le_rfl; lm_safe mapExit
        refine (DetEx.str_pt (spec := spec) mapExit (blockAt_cast (o + ll + (lf + 47)) b10 (by blen [hlL, hlF])) rfl hExS).mono
          rfl (fun _ _ h => h) (fun _ _ cX _ hcX => ?_) le_rfl
        subst hcX; let cX := execs mapExit cM
        have ⟨xm, xfp, xhp⟩ : mm cX = Upd (Upd (Upd (mm cM) (rhp cM) (rg cM r12)) (rhp cM + rg cM r6) (rg cM r9)) (rg cM r2) (rhp cM) ∧
            rfp cX = rfp cM ∧ rhp cX = (rhp cM + rg cM r6) + rg cM r6 := by lm_exec [mapExit]
        rw [er2, er6, er12] at xm; rw [er6, Nat.add_assoc] at xhp; have : 2 ≤ mapT tf' Ls := by simp [mapT]
        have hmEx : Mid dst room 2 cM cX := ⟨xfp, by rw [xhp]; exact Nat.le_add_right _ _, by rw [xhp], fun _ _ hw => by rw [hmT.1] at hw; rw [xm]; upd_ne⟩
        have hT2 : tr = true → TB ceil cM cX := fun _ => execs_touchedBelow (by have := hmT.2.2.1; lm_tch mapExit)
        refine ⟨((execs_queries _ _).trans hqT).trans hqL, ((hmL.trans ((hmT.trans hmEx).mono (by pm_omega))).mono le_rfl).discipline le_rfl ?_,
          fun ht => (htL ht).trans ((hT1 ht).trans (hT2 ht))⟩
        change RP hb (rhp cX) (mm cX) (.list u) (Ls.map F) (mm cX (rfp c₀ + dst))
        rw [show mm cX (rfp c₀ + dst) = rhp cM by rw [← hmL.1, xm, Function.update_self]]
        have := hmT.2.1; have := List.length_take_le K L
        refine ⟨by pm_omega, by pm_omega, by rw [xhp], by rw [xm]; upd_ne; rw [Function.update_self]; simp,
          by simp only [List.length_map, Fits] at hK this ⊢; pm_omega,
          fun k hk => by rw [show mm cX (rhp cM + 1) = rg cM r9 by rw [xm]; upd_ne; exact Function.update_self ..]
                         exact cc_transfer hch (fun _ _ _ => by rw [xm]; upd_ne) (by rw [xhp]; pm_omega) k hk⟩⟩

local macro "MapBT" G:term:max K:term:max l:term:max f:term:max gl:term:max ll:term:max rl:term:max Xl:term:max gf:term:max lf:term:max rf:term:max Xf:term:max : term =>
  `($G $gl $ll $rl $Xl $l → $G $gf $lf $rf $Xf $f → $G (codeMapB $K $gl $ll $gf $lf) (mapBLen $K $ll $lf) (mapBReq $K $rl $rf)
      (fun ρ => $Xl ρ + loopX $K (($l).eval ρ) (fun x => $Xf (.cons x ρ))) (.mapB $K $l $f))

theorem gen_mapB (K : Nat) (l : Expr O Γ (.list t)) (f : Expr O (t :: Γ) u) {gl gf ll rl lf rf Xl Xf}
    (hl : GO B gl ll rl Xl l) (hf : GO B gf lf rf Xf f) (hB : 28 ≤ B) :
    GO B (codeMapB K gl ll gf lf) (mapBLen K ll lf) (mapBReq K rl rf)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xf (.cons x ρ))) (.mapB K l f) :=
  (gen_mapB_M false K l f (.ofOK hl) (.ofOK hf) hB).toOK
theorem gen_mapB_OKT (K : Nat) (l : Expr O Γ (.list t)) (f : Expr O (t :: Γ) u) {gl gf ll rl lf rf Xl Xf}
    (hl : GOT B gl ll rl Xl l) (hf : GOT B gf lf rf Xf f) (hB : 28 ≤ B) :
    GOT B (codeMapB K gl ll gf lf) (mapBLen K ll lf) (mapBReq K rl rf)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xf (.cons x ρ))) (.mapB K l f) :=
  (gen_mapB_M true K l f (.ofOKT hl) (.ofOKT hf) hB).toOKT
theorem mapB_ok (K : Nat) (l : Expr O Γ (.list t)) (f : Expr O (t :: Γ) u) gl ll rl Xl gf lf rf Xf :
    MapBT (GO 28) K l f gl ll rl Xl gf lf rf Xf := fun hl hf => gen_mapB K l f hl hf (by pm_omega)

private def foldrT {α β : Type} (step : α → β → β) (tf : α → β → Nat) (Ls : List α) (z0 : β) : Nat :=
  foldrX step (fun x a => tf x a + 22) Ls z0 + 16
private theorem foldrAlloc_le {α β : Type} (step : α → β → β) (tf : α → β → Nat) (Ls : List α) (z0 : β) (m : Nat) :
    revAlloc step tf Ls z0 m ≤ foldrT step tf Ls z0 := by
  have := revAlloc_le step tf Ls z0 m; have := foldrX_add_const step tf 22 Ls z0; unfold foldrT; pm_omega

@[expose] def codeFoldrB (K : Nat) (gl : Gen) (ll : Nat) (gz : Gen) (lz : Nat) (gf : Gen) (lf : Nat) : Gen := fun offs dst o =>
  gz offs dst o ++ gl offs (dst + 1) (o + lz) ++ foldrEntry K dst ++ ([.branch (.lt r12 r6) (o + lz + ll + lf + 38)] : RIs) ++
    foldrFillPre ++ fillBody ++ ([.branch (.lt regHp r12) (o + lz + ll + 13)] : RIs) ++ initDW ++
    gf ((dst + 3) :: dst :: offs) (dst + 4) (o + lz + ll + 22) ++ foldrPost dst ++ ([.branch (.lt r10 r11) (o + lz + ll + 22)] : RIs)
@[expose] def foldrBLen (_ ll lz lf : Nat) : Nat := ll + lz + lf + 38
@[expose] def foldrBReq (_ rl rz rf : Nat) : Nat := max 5 (max rz (max (rl + 1) (rf + 4)))

set_option maxHeartbeats 400000 in
private theorem gen_foldrB_M (tr : Bool) (K : Nat) (l : Expr O Γ (.list t)) (z : Expr O Γ u) (f : Expr O (t :: u :: Γ) u)
    {gl gz gf : Gen} {ll rl lz rz lf rf : Nat} {Xl Xz : Env Γ → Nat} {Xf : Env (t :: u :: Γ) → Nat}
    (hl : GenOKM w M enc B tr gl ll rl Xl l) (hz : GenOKM w M enc B tr gz lz rz Xz z) (hf : GenOKM w M enc B tr gf lf rf Xf f) (hB22 : 22 ≤ B) :
    GenOKM w M enc B tr (codeFoldrB K gl ll gz lz gf lf) (foldrBLen K ll lz lf) (foldrBReq K rl rz rf)
      (fun ρ => Xl ρ + Xz ρ + foldrX (fun x a => f.eval (.cons x (.cons a ρ)))
        (fun x a => Xf (.cons x (.cons a ρ))) ((l.eval ρ).take K) (z.eval ρ)) (.foldrB K l z f) := by
  obtain ⟨hlL, tL, hbL, okL⟩ := hl; obtain ⟨hlZ, tZ, hbZ, okZ⟩ := hz; obtain ⟨hlF, tF, hbF, okF⟩ := hf
  refine ⟨fun _ _ _ => by simp only [codeFoldrB, foldrBLen]; blen [hlL, hlZ, hlF],
    fun ρ => tZ ρ + tL ρ + foldrT (fun x a => f.eval (.cons x (.cons a ρ))) (fun x a => tF (.cons x (.cons a ρ))) ((l.eval ρ).take K) (z.eval ρ),
    fun ρ => by
      have h1 := back_cost_le (K := K) (fc := f.cost) (cStep := 22) (cBase := 16) (fun x a => f.eval (.cons x (.cons a ρ)))
        (tf := fun x a => tF (.cons x (.cons a ρ))) (Xf := fun x a => Xf (.cons x (.cons a ρ))) (L := l.eval ρ) (z0 := z.eval ρ)
        (fun x a => hbF (.cons x (.cons a ρ))) hB22 (by pm_omega)
      have := hbL ρ; have := hbZ ρ; simp only [foldrT, Expr.cost, Nat.mul_add] at h1 ⊢; pm_omega,
    fun p offs dst room o hr hblk => by
      simp only [foldrBReq] at hr; simp only [codeFoldrB] at hblk; pop_blks hblk => b10, b9, b8, b7, b6, b5, b4, b3, b2, b1
      have h1 := okZ p offs dst room o (by pm_omega) hblk
      have h2 := okL p offs (dst + 1) (room - 1) (o + lz) (by pm_omega) (bc b1 [hlZ])
      have h3 := okF p ((dst + 3) :: dst :: offs) (dst + 4) (room - 4) (o + lz + ll + 22) (by pm_omega) (bc b8 [hlZ, hlL])
      exact toOKAndTouched fun ρ hb _ spec _ _ => DetEx.of_pointwise fun c₀ _ ⟨hF0, hK, hfl, hfz, hff⟩ => by
        set L := l.eval ρ; set Ls := L.take K; set z0 := z.eval ρ
        set step : t.denote → u.denote → u.denote := fun x a => f.eval (.cons x (.cons a ρ))
        set tf' : t.denote → u.denote → Nat := fun x a => tF (.cons x (.cons a ρ))
        set T := tZ ρ + tL ρ + foldrT step tf' Ls z0; set ceil := rhp c₀ + T
        refine (DetEx.expr_pt (spec := spec) (ceil := ceil) h1 (FramePre.mono_head hF0 (by pm_omega)) hfz (by pm_omega)).seq_pw
          (l2 := ll + (lf + 38)) (t2 := tL ρ + foldrT step tf' Ls z0) (fun cZ _ ⟨hqZ, hdZ, htZ⟩ => ?_)
          (show lz + (ll + (lf + 38)) = foldrBLen K ll lz lf by simp only [foldrBLen]; pm_omega) (by pm_omega)
        have hmZ := Mid.ofDisc hdZ
        refine (DetEx.expr_pt (spec := spec) (ceil := ceil) h2 (FramePre.mono_head (pre_of_mid hF0 hmZ (by pm_omega) (by pm_omega) (by pm_omega)) (by pm_omega)) hfl
          (by have := hmZ.2.2.1; pm_omega)).seq_pw (l2 := lf + 38) (t2 := foldrT step tf' Ls z0) (fun c₁ _ ⟨hqL, hdL, htL⟩ => ?_) rfl le_rfl
        have hmL_sub := Mid.ofDisc hdL; have hmL := hmL_sub.widen (dst := dst) (room := room) (by pm_omega) (by pm_omega)
        have hpre : FP ρ offs hb dst room (foldrT step tf' Ls z0) c₁ := FramePre.mono_head (pre_of_mid hF0 (hmZ.trans hmL) (by pm_omega) le_rfl le_rfl) (by pm_omega)
        have hrZ := repr_keep (j := dst) (dst' := dst + 1) (by pm_omega) (by rw [hdZ.1]; have := hF0.2.2.2.1; pm_omega)
          (by have := hF0.2.2.2.2.1; have := hmZ.2.1; pm_omega) hmL_sub (disc_repr hdZ)
        have hrL := disc_repr hdL
        have hvL : ∀ x ∈ Ls, ValFitsW w enc t x := fun x hx => (exprFitsW_val w enc l ρ hF0.2.2.2.2.2.2 hfl).2 x (List.mem_of_mem_take hx)
        have hvZ : ValFitsW w enc u z0 := exprFitsW_val w enc z ρ hF0.2.2.2.2.2.2 hfz
        have hcl : rhp c₁ + foldrT step tf' Ls z0 ≤ ceil := by have := hmZ.2.2.1; have := hmL.2.2.1; pm_omega
        obtain ⟨hkf, hhf, _, hwin, _⟩ := pre_fits hpre
        have hlenLs : Ls.length = K - (K - L.length) := by simp only [Ls, List.length_take]; pm_omega
        let cE := execs (foldrEntry K dst) c₁
        have ⟨em, efp, ehp, er3, er6, er8, er12⟩ :
            mm cE = mm c₁ ∧ rfp cE = rfp c₁ ∧ rhp cE = rhp c₁ ∧ rg cE r3 = rfp c₁ + (dst + 1) ∧ rg cE r6 = 1 ∧
            rg cE r8 = mm c₁ (rfp c₁ + (dst + 1)) ∧ rg cE r12 = K - (K - mm c₁ (mm c₁ (rfp c₁ + (dst + 1)))) := by lm_exec [foldrEntry]
        rw [hrL.2.2.2.1, ← hlenLs] at er12; dsimp only [cE, Ls, L] at em efp ehp er3 er6 er8 er12
        have hnH0 : Ls.length + 1 ≤ foldrT step tf' Ls z0 := by have := foldrX_add_const step tf' 22 Ls z0; simp only [foldrT]; pm_omega
        have hbt := backLoop_core (spec := spec) (oE := o + lz + ll) (lf := lf) (lFP := 3) (lP := 15) (Tbt := foldrT step tf' Ls z0)
          step z0 tf' tf' (foldrEntry K dst) foldrFillPre (foldrPost dst) rfl rfl rfl (by pm_omega) (by pm_omega) hpre hrL (by simp [Ls, L])
          ⟨bc b2 [hlZ, hlL], bs b3 [hlZ, hlL], bc b4 [hlZ, hlL], bc b5 [hlZ, hlL], bs b6 [hlZ, hlL], bc b7 [hlZ, hlL], bc b9 [hlZ, hlL, hlF], bs b10 [hlZ, hlL, hlF]⟩
          f tF tr ceil (by rw [show o + lz + ll + (3 + 19) = o + lz + ll + 22 by pm_omega]; exact h3)
          (fun k hk => .cons (revAt Ls hk) (.cons (foldrAcc step Ls z0 k) ρ)) (fun _ _ => rfl)
          (fun m d => RP hb (d.regs regHp) d.mem u (foldrAcc step Ls z0 m) (d.mem (d.regs regFp + dst))) (fun _ _ => True)
          (fun c => c.queries = c₁.queries ∧ FD u hb dst room (foldrT step tf' Ls z0) c₁ (Ls.foldr step z0) c)
          (by have := (hkf 0 (by pm_omega)).1; have := fits_one hpre; have := (hkf 1 (by pm_omega)).2; lm_safe foldrEntry) er6 er12
          (fun h0 => ⟨⟨execs_queries _ _, (show Mid dst room (foldrT step tf' Ls z0) c₁ (goto cE _) from ⟨efp, by rw [show rhp (goto cE _) = rhp c₁ from ehp],
            by rw [show rhp (goto cE _) = rhp c₁ from ehp]; pm_omega, fun _ _ _ => by rw [show mm (goto cE _) = mm c₁ from em]⟩).discipline le_rfl
              (by simp only [h0, List.foldr_nil, goto_data]; dsimp only [cE]; rw [ehp, em]; exact hrZ)⟩, by simp [foldrT]⟩)
          (fun _ => by have := hrL.2.2.1; unfold foldrT at hcl; lm_tch foldrEntry) hcl
          (fun hn1 => by
            let cB := goto cE (o + lz + ll + 10); let cFP := execs foldrFillPre cB
            have ⟨fpm, fpfp, fphp, fpr3, fpr5, fpr6, fpr8, fpr12⟩ :
                mm cFP = Upd (mm c₁) (rfp c₁ + (dst + 1) + 1) (rhp c₁) ∧ rfp cFP = rfp c₁ ∧ rhp cFP = rhp c₁ ∧
                rg cFP r3 = rfp c₁ + (dst + 1) ∧ rg cFP r5 = rfp c₁ + (dst + 1) + 1 ∧ rg cFP r6 = 1 ∧
                rg cFP r8 = mm c₁ (rfp c₁ + (dst + 1)) ∧ rg cFP r12 = rhp c₁ + Ls.length := by
              lm_exec [foldrFillPre, em, efp, ehp, er3, er6, er8, er12]
            rw [show rfp c₁ + (dst + 1) + 1 = rfp c₁ + (dst + 2) by pm_omega] at fpm fpr5
            have h2f := (hkf 2 (by pm_omega)).2; have hLf := hhf Ls.length (by pm_omega)
            exact ⟨by lm_safe foldrFillPre; exact ⟨by rw [er3, er6]; pm_omega, by rw [ehp, er12]; exact hLf⟩,
              fun _ => ⟨by lm_tch foldrFillPre; try (rw [er3, er6]; pm_omega), by pm_omega⟩,
              (execs_queries _ _).trans (execs_queries _ _), fpfp, fphp, fpr3, fpr5, fpr6, fpr8, fpr12,
              by rw [fpm, Function.update_self], fun _ _ _ => by rw [fpm]; upd_ne, hLf, fun cF hFill hmid0 im => by
                simp only [foldrAcc, Nat.sub_zero, List.drop_length, List.foldr_nil]
                rw [hmid0.1, show mm (execs initDW cF) (rfp c₁ + dst) = mm c₁ (rfp c₁ + dst) by rw [im]; upd_ne; rw [hFill.1.2.2.2.2.2.2.1 _ (by pm_omega), fpm]; upd_ne]
                exact Repr_transfer w enc (agree_of_mid hmid0 hwin) hmid0.2.1 u _ _ hrZ⟩)
          (fun m hm c hst => by
            have halloc : revAlloc step tf' Ls z0 m + tf' (revAt Ls hm) (foldrAcc step Ls z0 m) ≤ foldrT step tf' Ls z0 := by
              have := foldrAlloc_le step tf' Ls z0 (m + 1); simp only [revAlloc, dite_eq_left hm] at this; exact this
            let j := Ls.length - 1 - m; have hjLs : j < Ls.length := by pm_omega
            have hmem : revAt Ls hm ∈ Ls := List.mem_reverse.mp (List.getElem_mem (by simpa using hm))
            obtain ⟨hf0, ho0, hb0, hw, hbh, hfit, henv, hC⟩ := back_preF (tm := tf' _ _) hpre hst.mid (by pm_omega) halloc hcl
            refine ⟨⟨⟨rev_elem_repr hrL rfl hst.mid hwin hm (hst.slots hm).2, hst.acc, hf0⟩,
              fun o' ho' => by rcases List.mem_cons.mp ho' with rfl | ho'; pm_omega; rcases List.mem_cons.mp ho' with rfl | ho' <;> [pm_omega; (have := ho0 o' ho'; pm_omega)],
              hb0, hw, hbh, hfit, ⟨hvL _ hmem, foldr_prop (ValFitsW w enc u) step z0 hvZ (Ls.drop (Ls.length - m))
                (fun i x hxi hacc => by rw [List.getElem?_drop] at hxi; rw [List.drop_drop, ← Nat.add_assoc] at hacc ⊢
                                        exact exprFitsW_val w enc f _ ⟨hvL x (List.mem_of_getElem? hxi), hacc, henv⟩ (hff (Ls.length - m + i) x hxi)), henv⟩⟩, ?_, hC⟩
            have hffj := hff j Ls[j] (List.getElem?_eq_getElem hjLs); rw [show j + 1 = Ls.length - m by pm_omega] at hffj; dsimp only [foldrAcc]; rwa [revAt, List.getElem_reverse])
          (fun k hk c c' hst hq' hd => by
            obtain ⟨hPs, hPt, hst', g10, g11⟩ := back_step_gen (foldrPost dst) (dhp := 0)
              (Ex' := fun c'' => rg c'' r10 = rhp c₁ ∧ rg c'' r11 = rhp c₁ + (Ls.length - (k + 1))) (by pm_omega) hpre hst hk (by pm_omega)
              (by simp only [revAlloc, dite_eq_left hk]; dsimp only [tf']; pm_omega) hq' hd
              fun hfp' hhp' _ k1 ks2 _ f0 f1 f4 fp1 b4 bp1 => by
                have hres := disc_repr hd; let c'' := execs (foldrPost dst) c'
                have ⟨pm, pfp, php, pr10, pr11⟩ :
                    mm c'' = Upd (Upd (Upd (mm c') (rfp c' + dst) (mm c' (rfp c' + (dst + 4)))) (rfp c' + (dst + 1)) (mm c' (rfp c' + (dst + 1)) - 1))
                      (rfp c' + (dst + 3)) (mm c' (mm c' (rfp c' + (dst + 1)) - 1)) ∧ rfp c'' = rfp c' ∧ rhp c'' = rhp c' ∧
                    rg c'' r10 = mm c' (rfp c' + (dst + 2)) ∧ rg c'' r11 = mm c' (rfp c' + (dst + 1)) - 1 := by lm_exec [foldrPost]
                have hPs : SafeAll w (foldrPost dst) c' := by lm_safe foldrPost
                have hPt : ITB (rhp c₁ + foldrT step tf' Ls z0) (foldrPost dst) c' := by lm_tch foldrPost
                rw [hfp'] at pm pfp pr10 pr11 hres; rw [ks2] at pr10
                rw [k1, show rhp c₁ + (Ls.length - k) - 1 = rhp c₁ + (Ls.length - (k + 1)) by pm_omega] at pm pr11
                have hmidP : Mid dst room 0 c' c'' := ⟨pfp.trans hfp'.symm, by rw [php], by rw [php]; exact le_rfl, fun _ _ hw => by rw [hfp'] at hw; rw [pm]; upd_ne⟩
                refine ⟨hPs, hPt, hmidP, ?_, fun _ _ => by rw [pm]; upd_ne, by rw [pfp, pm]; upd_ne; exact ks2,
                  by rw [pfp, pm]; upd_ne; exact Function.update_self .., by rw [pfp, pm, Function.update_self], pr10, pr11⟩
                rw [show mm c'' (rfp c'' + dst) = mm c' (rfp c₁ + (dst + 4)) by rw [pfp, pm]; upd_ne; exact Function.update_self .., php,
                  show foldrAcc step Ls z0 (k + 1) = step (revAt Ls hk) (foldrAcc step Ls z0 k) by
                    simp only [foldrAcc, drop_rev_step Ls hk, List.foldr_cons, revAt, List.getElem_reverse]]
                exact Repr_transfer w enc (agree_of_mid hmidP (by rw [hfp']; exact hwin)) le_rfl u _ _ hres
            exact ⟨hPs, fun _ => hPt.mono hcl, hst', trivial, g10, g11⟩)
          (fun c hst _ => by
            have hr' := hst.acc; simp only [foldrAcc, Nat.sub_self, List.drop_zero] at hr'; rw [hst.mid.1] at hr'
            have := foldrAlloc_le step tf' Ls z0 Ls.length
            exact ⟨hst.q, (show Mid dst room (foldrT step tf' Ls z0) c₁ (goto c _) from
              ⟨hst.mid.1, hst.mid.2.1, by simp only [goto_data]; have := hst.mid.2.2.1; pm_omega, fun a ha hw => hst.mid.2.2.2 a ha hw⟩).discipline le_rfl hr'⟩)
          (fun _ => by simp only [foldrT, show (15 : Nat) + 7 = 22 from rfl]; pm_omega)
        exact hbt.mono (by pm_omega) (fun _ _ h => h) (fun _ _ _ hc ⟨⟨hqT, hdT⟩, hTT⟩ => by
          subst hc; have hmT := Mid.ofDisc hdT; have hrOut := disc_repr hdT; rw [hmT.1, hmL.1, hmZ.1] at hrOut
          exact ⟨hqT.trans (hqL.trans hqZ), (((hmZ.trans hmL).trans hmT).mono (by pm_omega)).discipline le_rfl hrOut,
            fun ht => (htZ ht).trans ((htL ht).trans (hTT ht))⟩) le_rfl⟩

local macro "FoldrBT" G:term:max K:term:max l:term:max z:term:max f:term:max gl:term:max ll:term:max rl:term:max Xl:term:max gz:term:max lz:term:max rz:term:max Xz:term:max gf:term:max lf:term:max rf:term:max Xf:term:max : term =>
  `($G $gl $ll $rl $Xl $l → $G $gz $lz $rz $Xz $z → $G $gf $lf $rf $Xf $f →
    $G (codeFoldrB $K $gl $ll $gz $lz $gf $lf) (foldrBLen $K $ll $lz $lf) (foldrBReq $K $rl $rz $rf)
      (fun ρ => $Xl ρ + $Xz ρ + foldrX (fun x a => ($f).eval (.cons x (.cons a ρ)))
        (fun x a => $Xf (.cons x (.cons a ρ))) ((($l).eval ρ).take $K) (($z).eval ρ)) (.foldrB $K $l $z $f))

theorem gen_foldrB (K : Nat) (l : Expr O Γ (.list t)) (z : Expr O Γ u) (f : Expr O (t :: u :: Γ) u) {gl gz gf ll rl lz rz lf rf Xl Xz Xf}
    (hl : GO B gl ll rl Xl l) (hz : GO B gz lz rz Xz z) (hf : GO B gf lf rf Xf f) (hB : 22 ≤ B) :
    GO B (codeFoldrB K gl ll gz lz gf lf) (foldrBLen K ll lz lf) (foldrBReq K rl rz rf)
      (fun ρ => Xl ρ + Xz ρ + foldrX (fun x a => f.eval (.cons x (.cons a ρ)))
        (fun x a => Xf (.cons x (.cons a ρ))) ((l.eval ρ).take K) (z.eval ρ)) (.foldrB K l z f) :=
  (gen_foldrB_M false K l z f (.ofOK hl) (.ofOK hz) (.ofOK hf) hB).toOK
theorem gen_foldrB_OKT (K : Nat) (l : Expr O Γ (.list t)) (z : Expr O Γ u) (f : Expr O (t :: u :: Γ) u) {gl gz gf ll rl lz rz lf rf Xl Xz Xf}
    (hl : GOT B gl ll rl Xl l) (hz : GOT B gz lz rz Xz z) (hf : GOT B gf lf rf Xf f) (hB : 22 ≤ B) :
    GOT B (codeFoldrB K gl ll gz lz gf lf) (foldrBLen K ll lz lf) (foldrBReq K rl rz rf)
      (fun ρ => Xl ρ + Xz ρ + foldrX (fun x a => f.eval (.cons x (.cons a ρ)))
        (fun x a => Xf (.cons x (.cons a ρ))) ((l.eval ρ).take K) (z.eval ρ)) (.foldrB K l z f) :=
  (gen_foldrB_M true K l z f (.ofOKT hl) (.ofOKT hz) (.ofOKT hf) hB).toOKT
theorem foldrB_ok (K : Nat) (l : Expr O Γ (.list t)) (z : Expr O Γ u) (f : Expr O (t :: u :: Γ) u) gl ll rl Xl gz lz rz Xz gf lf rf Xf :
    FoldrBT (GO 28) K l z f gl ll rl Xl gz lz rz Xz gf lf rf Xf := fun hl hz hf => gen_foldrB K l z f hl hz hf (by pm_omega)

local macro "ws0" hN:ident e:term : term =>
  `(wideSum_of_smallP $hN (show SmallP _ $e by simp only [mapFillPre, fillBody, initDW, mapPost, mapExit, foldrFillPre, foldrPost]; sp_tac))

theorem genW_mapB {N : Nat} (hN : 15 ≤ N) (K : Nat) gl ll rl Ll gf lf rf Lf (hL : GenW N gl ll rl Ll) (hF : GenW N gf lf rf Lf) :
    GenW N (codeMapB K gl ll gf lf) (mapBLen K ll lf) (mapBReq K rl rf) (2 * bits K + 2 + Ll + Lf) := fun offs dst o ho hd hl => by
  simp only [mapBLen, mapBReq] at hd hl ⊢
  obtain ⟨h1, h2⟩ := hL offs dst o ho (by pm_omega) (by pm_omega)
  obtain ⟨h3, h4⟩ := hF ((dst + 3) :: offs) (dst + 4) (o + ll + 25) (offs_cons (by pm_omega) ho) (by pm_omega) (by pm_omega)
  have eE : wideSum N (mapEntry K dst) ≤ 2 * bits K + 2 :=
    wideSum_lit hN r9 K (a := [.const r2 dst, .bin .add r2 regFp r2, .const r6 1, .load r8 r2, .load r5 r8])
      (b := [.bin .sub r12 r9 r12, .const r9 0]) (by sp_tac) trivial (by sp_tac)
  simp only [codeMapB, List.length_append, List.length_cons, List.length_nil, wideSum_append, h1, h3,
    wideSum_branch hN (.lt r12 r6) (t := o + ll + lf + 47) (by pm_omega), wideSum_branch hN (.lt regHp r12) (t := o + ll + 16) (by pm_omega),
    wideSum_branch hN (.lt r10 r11) (t := o + ll + 25) (by pm_omega), ws0 hN mapFillPre, ws0 hN fillBody, ws0 hN initDW, ws0 hN (mapPost dst), ws0 hN mapExit]
  simp only [mapEntry, mapFillPre, fillBody, initDW, mapPost, mapExit, List.length_cons, List.length_nil] at *; exact ⟨by pm_omega, by pm_omega⟩

theorem genW_foldrB {N : Nat} (hN : 15 ≤ N) (K : Nat) gl ll rl Ll gz lz rz Lz gf lf rf Lf
    (hL : GenW N gl ll rl Ll) (hZ : GenW N gz lz rz Lz) (hF : GenW N gf lf rf Lf) :
    GenW N (codeFoldrB K gl ll gz lz gf lf) (foldrBLen K ll lz lf) (foldrBReq K rl rz rf) (2 * bits K + 2 + Ll + Lz + Lf) := fun offs dst o ho hd hl => by
  simp only [foldrBLen, foldrBReq] at hd hl ⊢
  obtain ⟨h1, h2⟩ := hZ offs dst o ho (by pm_omega) (by pm_omega)
  obtain ⟨h3, h4⟩ := hL offs (dst + 1) (o + lz) ho (by pm_omega) (by pm_omega)
  obtain ⟨h5, h6⟩ := hF ((dst + 3) :: dst :: offs) (dst + 4) (o + lz + ll + 22) (offs_cons (by pm_omega) (offs_cons (by pm_omega) ho)) (by pm_omega) (by pm_omega)
  have eE : wideSum N (foldrEntry K dst) ≤ 2 * bits K + 2 :=
    wideSum_lit hN r9 K (a := [.const r2 dst, .bin .add r2 regFp r2, .const r6 1, .bin .add r3 r2 r6, .load r8 r3, .load r5 r8])
      (b := [.bin .sub r12 r9 r12]) (by sp_tac) trivial (by sp_tac)
  simp only [codeFoldrB, List.length_append, List.length_cons, List.length_nil, wideSum_append, h1, h3, h5,
    foldrEntry_length, foldrFillPre_length, fillBody_length, initDW_length, foldrPost_length,
    wideSum_branch hN (.lt r12 r6) (t := o + lz + ll + lf + 38) (by pm_omega), wideSum_branch hN (.lt regHp r12) (t := o + lz + ll + 13) (by pm_omega),
    wideSum_branch hN (.lt r10 r11) (t := o + lz + ll + 22) (by pm_omega), ws0 hN foldrFillPre, ws0 hN fillBody, ws0 hN initDW, ws0 hN (foldrPost dst)]
  exact ⟨by pm_omega, by pm_omega⟩

end Main
end Computational.Proofs.WordRAM.Compile.Templates.ListMap
