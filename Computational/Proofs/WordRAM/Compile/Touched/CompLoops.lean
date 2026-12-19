/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC  -- proof-setup: allow-public-import
meta import Lean

/-! # Touched-address sidecar: computation combinators and monadic loops (`CompLoops`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.CompLoops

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

private meta def fvarsSubset (a b : Lean.FVarIdSet) : Bool :=
  a.all fun fv => b.contains fv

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
      if !isArithProp ty then continue
      if !(← Lean.Meta.isProp ty) then continue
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
      let mut t1s : Array Lean.Expr := #[negExpr]
      let mut t1a : Array Lean.Expr := #[negExpr]
      let mut t1b : Array Lean.Expr := #[negExpr]
      let mut fvs1 := seed0
      for (e, fvs, nonAnd, nonRam) in cands do
        if (nonRam || goalRam) && fvarsOverlap fvs seed0 then
          t1b := t1b.push e
          if nonAnd then
            t1a := t1a.push e
            if fvarsSubset fvs seed0 then t1s := t1s.push e
          fvs1 := fvs.foldl (init := fvs1) fun acc fv => acc.insert fv
      if t1s.size > 1 && t1s.size < t1a.size && (← tryFacts t1s.toList) then return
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


open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface iterM foldML)
open RamLib.Run (InR)
open RamLib.Spec (BlockSpec BlockAt)
open RamLib.Instr (goto goto_data condHolds)
open Interface (numRegs regHp regFp exprFitsW ValFitsW EnvFitsW wireSpec wireEval AnsPred gsupp)
open Spec (FramePre compFitsW)
open Prims (exec execs SafeAll constR loadSlot storeSlot loadOff AgreeOn)
open Compose (Mid FramePre.mono_head pre_of_mid disc_repr repr_keep straight_det seq_det)
open SpecG (JSpec)
open Fits (exprFitsW_val)
open Templates.Scalar (r2 r3 r4 r5 pre_fits fits_one constFin copyFin copyFin_length)
open Templates.Branch (iteHead iteHead_length iteHead_safe iteHead_facts sumHead sumHead_length
  sumHead_safe sumHead_facts payloadCopy payloadCopy_length payloadCopy_spec caseOptArm caseSumArm
  repr_opt_some repr_sum_inl repr_sum_inr framePre_congr mid_congr)
open Templates.Comp (fits_bind armBind_keyP bind_keyK CompOKG_bind CompOKG_ite CompOKG_caseOpt CompOKG_caseSum)
open Templates.Loop (loopFn)
open Templates.ListAppend (r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 appBody)
open ExprCompile (Gen ExtCode codeLet codeIte codeCaseOpt codeCaseSum loopX blockAt_cast)
open CompGen (codePrim eq_of_mem_gsupp_ret)
open CompIter (iterInit iterInit_length iterDec iterDec_length IterInv iter_init iterRound codeIter)
open CompListLoop (ChainAt listLoopInit listLoopInit_length stepCursor stepCursor_length cntDec cntDec_length chain_keep)
open CompFoldM (FoldInv codeFoldM foldMLen foldMReq)
open CompMapM (mapMInitPre mapMInitPre_length mapMPushTail mapMPushTail_length mapMPre mapMPre_length
  mapMPostA mapMPostA_length mapMExitLoad mapMRevBody mapMHdrFin iterDw revItems RevInv MapPreJ MapInv
  codeMapM mapMLen mapMReq)
open CompConsumeFirst (cfmSearchTime cfmListTime cfmCopyInit cfmCopyInit_length nfCore nfCore_length
  foundSetup foundFin foundTailG FoundTailPre CfmCopyInv CfmSearchInv codeConsumeFirstM consumeFirstMLen consumeFirstMReq)
open ExtAssembleC (SampCode QueryCode CompMapCfmCode asmExtCodeC)
open Form1.RestrictSupport (supportWhere supportWhere_subset_support)
open Touched.Basic (TouchedBelow isSimpleAll InstrTouchedBelow InstrsTouchedBelow instrsTouchedBelow_append
  execs_touchedBelow framePre_win_lt_hp BlockTouched blockTouched_of_det simple_blockTouched ExprOKT GenOKT)
open Touched.RunOrHalt (HaltOrExit outCfg runInOrHalt runInOrHalt_simple_tail inl_of_blockSpec inl_of_jspec
  sub_exits out_exits branch_elim jump_elim BlockExitsHaltTouchedWhere BlockHaltTouchedWhere
  blockExitsHaltTouchedWhere_of_det simple_blockExitsHaltTouchedWhere blockExitsHaltTouchedWhere_seq
  blockHaltTouchedWhere_seq blockExitsHaltTouchedWhere_ite blockExitsHaltTouchedWhere_loop
  blockExitsHaltTouchedWhere_midLoop CompHaltTouchedWhere CompOKGHT CompOKGHT_ret GenOKCFHT GenOKCHT
  PrimOKCHT QueryCodeOKOnHT ExtOKCHaltOn ExtOKCAtHT)

local notation "Cfg" => RAMCfg numRegs
local notation "Prog" => RAMProgram numRegs
local notation "Instr" => RAMInstr numRegs
local notation "TB" => TouchedBelow
local notation "ITB" => InstrsTouchedBelow
local notation "HOE" => HaltOrExit numRegs
local notation "tGL" => TouchedBelow.goto_left
local notation "tGR" => TouchedBelow.goto_right
local notation "tGS" => TouchedBelow.goto_self
local macro "Enc" s:term:max : term => `((b : ($s : Sig).Base) → ($s : Sig).den b → List Bool)
local macro "WPred" i:term:max : term => `(∀ q : (wireSpec $i).Domain, (wireSpec $i).Range q → Prop)
local macro "OC" i:term:max a:term:max : term => `(OracleComp (unifSpec + wireSpec $i) $a)
local macro:max "rfp" c:term:max : term => `(($c).data.regs regFp)
local macro:max "rhp" c:term:max : term => `(($c).data.regs regHp)
local macro:max "rg" c:term:max r:term:max : term => `(($c).data.regs $r)
local macro:max "mm" c:term:max : term => `(($c).data.mem)

local macro "tch_simp" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp only [r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, regFp, regHp, goto_data] at *
    simp [InstrsTouchedBelow, InstrTouchedBelow, exec, _root_.MainSecurity.RAMData.set, Function.update, RAMBinOp.eval,
      r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, regFp, regHp, goto_data, $ls,*]
    <;> repeat' (first | exact trivial | pm_omega | apply And.intro)))
local macro "blen" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp [List.length_append, List.length_cons, List.length_nil, copyFin_length, iteHead_length,
      sumHead_length, payloadCopy_length, iterInit_length, iterDec_length, listLoopInit_length,
      stepCursor_length, cntDec_length, mapMInitPre_length, mapMPushTail_length, mapMPre_length,
      mapMPostA_length, cfmCopyInit_length, nfCore_length, $ls,*]
    try pm_omega))
local syntax "pop_blks " ident " => " ident,+ : tactic
local macro_rules
  | `(tactic| pop_blks $h => $b) => `(tactic| (have $b := BlockAt.right $h; replace $h := BlockAt.left $h))
  | `(tactic| pop_blks $h => $b, $bs,*) =>
      `(tactic| (have $b := BlockAt.right $h; replace $h := BlockAt.left $h; pop_blks $h => $bs,*))
local macro "bc" b:ident "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : term => `(blockAt_cast _ $b (by blen [$ls,*]))
local macro "bcA" o:term:max b:ident "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : term => `(blockAt_cast $o $b (by blen [$ls,*]))
local macro "bs" b:ident "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : term => `(BlockAt.singleton (blockAt_cast _ $b (by blen [$ls,*])))
local macro "bsA" o:term:max b:ident "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : term => `(BlockAt.singleton (blockAt_cast $o $b (by blen [$ls,*])))

section StraightHelpers

@[simp] theorem copyFin_isSimpleAll (k dst : Nat) : isSimpleAll (copyFin k dst) = true := rfl
@[simp] theorem iteHead_isSimpleAll (dst : Nat) : isSimpleAll (iteHead dst) = true := rfl
@[simp] theorem iterInit_isSimpleAll (n dst : Nat) : isSimpleAll (iterInit n dst) = true := rfl
@[simp] theorem iterDec_isSimpleAll (dst : Nat) : isSimpleAll (iterDec dst) = true := rfl

theorem copyFin_instrsTouchedBelow {B : Nat} (k dst : Nat) {c : Cfg} (hk : rfp c + k < B) (hd : rfp c + dst < B) :
    ITB B (copyFin k dst) c := by tch_simp [copyFin, loadSlot, storeSlot]
theorem iteHead_instrsTouchedBelow {B : Nat} (dst : Nat) {c : Cfg} (hd : rfp c + (dst + 1) < B) :
    ITB B (iteHead dst) c := by tch_simp [iteHead, loadSlot, constR]
theorem iterInit_instrsTouchedBelow {B : Nat} (n dst : Nat) {c : Cfg} (hd : rfp c + (dst + 2) < B) :
    ITB B (iterInit n dst) c := by tch_simp [iterInit, constFin, storeSlot, constR]
theorem iterDec_instrsTouchedBelow {B : Nat} (dst : Nat) {c : Cfg} (hd : rfp c + (dst + 2) < B) :
    ITB B (iterDec dst) c := by tch_simp [iterDec, loadSlot, storeSlot, constR]
private theorem listLoopInit_tch {B : Nat} (K cur cnt : Nat) {c : Cfg} (h1 : rfp c + cur < B) (h2 : rfp c + cnt < B)
    (h3 : mm c (rfp c + cur) + 1 < B) : ITB B (listLoopInit K cur cnt) c := by tch_simp [listLoopInit]
private theorem stepCursor_tch {B : Nat} (cur el : Nat) {c : Cfg} (h1 : rfp c + cur < B) (h2 : rfp c + el < B)
    (h3 : mm c (rfp c + cur) + 1 < B) : ITB B (stepCursor cur el) c := by tch_simp [stepCursor]
private theorem cntDec_tch {B : Nat} (cnt : Nat) {c : Cfg} (h1 : rfp c + cnt < B) :
    ITB B (cntDec cnt) c := by tch_simp [cntDec]
private theorem copyFin_fp (k dst : Nat) (c : Cfg) : rfp (execs (copyFin k dst) c) = rfp c := by
  simp [copyFin, loadSlot, storeSlot, exec, _root_.MainSecurity.RAMData.set, r2, r4, regFp]
private theorem lin_cost_le {n B c Y k : Nat} (hB : k ≤ B) :
    n * (B * c + Y + k) ≤ n * (B * c + B) + n * Y := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left n (by pm_omega)
private theorem drop_ne_nil {α : Type} {L : List α} {k : Nat} (hk : k + 1 ≤ L.length)
    (h : L.drop (L.length - (k + 1)) = []) : False := by
  have := CompListLoop.drop_sub_succ L hk; rw [h] at this; simp at this

end StraightHelpers

section Main

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

section MicroCombinators

variable {w : Nat} {M : RAMMacros} {enc : Enc S} {A : AnsPred I} {p : Prog} {B : Nat}
  {Γ : List (Ty S)} {d t u v : Ty S}

local notation "FP" => FramePre w enc
local notation "RP" => Interface.Repr w enc
local notation "cFW" => compFitsW w enc A
local notation "BS" => BlockSpec (spec := wireSpec I) w M
local notation "JS" => JSpec (spec := wireSpec I) w M
local notation "GT" => GenOKT w M enc
local notation "rH" => runInOrHalt (spec := wireSpec I) w M
local notation "BA" => BlockAt p
local notation "ExP" => ExprOKT w M enc p
local notation "BT" => BlockTouched (spec := wireSpec I) w M
local macro "sdet" is:term:max h:term:max : term => `(straight_det (spec := wireSpec I) (w := w) (M := M) $is $h)
local macro "BrLt" a:term:max b:term:max : term => `(p[$a]? = some (.branch (.lt r3 r2) $b))
local macro "Jmp" a:term:max b:term:max : term => `(p[$a]? = some (.jump $b))
local macro "ExRes" hi:term:max B0:term:max c:term:max res:term:max : term =>
  `((∀ c', $res = .inl c' → c'.pc = $hi) ∧ TB $B0 $c (outCfg $res))
local macro "PtDet" P:term:max o:term:max le:term:max tm:term:max B0:term:max c0:term:max g:term:max : term =>
  `(BS p $o $le (· = $c0) (fun c c' => c' = $g c ∧ True) $tm (fun c => pure (some ($g c))) ∧
    BlockExitsHaltTouchedWhere (spec := wireSpec I) $P w M p $o $le (· = $c0) (fun _ => $B0))
local macro "CasePre" cm:term:max e:term:max offs:term:max dst:term:max room:term:max tm:term:max ρ:term:max hb:term:max : term =>
  `(fun c : Cfg => FP $ρ $offs $hb $dst $room $tm c ∧ cFW $cm $ρ ∧
    RP $hb (rhp c) (mm c) _ (($e).eval $ρ) (mm c (rfp c + ($dst + 1))))

section PrivHelpers
variable {P : WPred I}
local notation "BH" => BlockHaltTouchedWhere (spec := wireSpec I) P w M
local notation "BE" => BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M
local notation "OKH" => CompOKGHT P w M enc A
local notation "SW" => supportWhere P

private theorem pre_shift {ρ : Env Γ} {offs hb dst room tm Tt} {c : Cfg}
    (hP : FP ρ offs hb dst room Tt c) (hr : 1 ≤ room) (ht : tm ≤ Tt) :
    FP ρ offs hb (dst + 1) (room - 1) tm c :=
  FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) hP (Mid.refl dst room c)
    (Nat.zero_le _) (by pm_omega) (by pm_omega)) ht

private theorem simBE {o l} (is : List Instr) (hl : is.length = l) (hblk : BA o is) (hs : isSimpleAll is = true)
    {Pre : Cfg → Prop} {Bf : Cfg → Nat} (ht : ∀ c, c.pc = o → Pre c → ITB (Bf c) is c) : BE p o l Pre Bf :=
  hl ▸ simple_blockExitsHaltTouchedWhere (P := P) is hblk hs ht

private theorem behSeq {o la lb tA} {PreA PreB : Cfg → Prop} {PostA : Cfg → Cfg → Prop} {BA' BB B : Cfg → Nat}
    {fA : Cfg → OC I (Option Cfg)} (hSA : BS p o la PreA PostA tA fA) (hTA : BH p o la PreA BA')
    (hTB : BE p (o + la) lb PreB BB) (hBA : ∀ c, c.pc = o → PreA c → BA' c ≤ B c)
    (hmid : ∀ c c₁, c.pc = o → PreA c → c₁.pc = o + la → some c₁ ∈ SW (fA c) → PostA c c₁ → PreB c₁ ∧ BB c₁ ≤ B c) :
    BE p o (la + lb) PreA B := blockExitsHaltTouchedWhere_seq hSA hTA hTB (fun _ _ h => h) hBA hmid

private theorem copyFin_ex {o k dst} {Pre : Cfg → Prop} {Bf : Cfg → Nat} (hblk : BA o (copyFin k dst))
    (hB : ∀ c, Pre c → rfp c + k < Bf c ∧ rfp c + dst < Bf c) : BE p o 6 Pre Bf :=
  simBE (copyFin k dst) (copyFin_length ..) hblk rfl fun c _ h => copyFin_instrsTouchedBelow k dst (hB c h).1 (hB c h).2

private theorem comp_copyFin_ex {k : Comp O I Γ u} {offs dst src room o lk Tk} {tk : Env Γ → Nat} {ρ : Env Γ} {hb}
    (htk : tk ρ ≤ Tk) (hdst : dst ≤ src) (hk : OKH p o lk k offs src room tk) (hfin : BA (o + lk) (copyFin src dst)) :
    BE p o (lk + 6) (fun c => FP ρ offs hb src room (tk ρ) c ∧ cFW k ρ) (fun c => rhp c + (Tk + 6)) :=
  let ⟨_, _, hJk⟩ := hk.1 ρ hb
  behSeq hJk.toBlockSpec (hk.2 ρ hb)
    (copyFin_ex hfin (Bf := fun c => rhp c + 6) (Pre := fun c => rfp c + src < rhp c + 6) fun _ h => ⟨h, by pm_omega⟩)
    (fun _ _ _ => by pm_omega) fun _ _ _ ⟨hP, _⟩ _ _ ⟨_, _, hd, _⟩ => by
      have := hd.1; have := hd.2.1; have := hd.2.2.1; have := hP.2.2.2.1; have := hP.2.2.2.2.1; exact ⟨by pm_omega, by pm_omega⟩

private theorem pt1 {o le tm B0} {Pre : Cfg → Prop} {Q : Cfg → Cfg → Prop} {g : Cfg → Cfg} {c0 : Cfg}
    (hg : BS p o le Pre Q tm (fun c => pure (some (g c)))) (hT : BT p o le Pre (fun c => rhp c + tm))
    (hP : Pre c0) (hB : rhp c0 + tm ≤ B0) : PtDet P o le tm B0 c0 g :=
  ⟨⟨fun c ⟨hpc, hc⟩ T hT' => hg.run c ⟨hpc, hc ▸ hP⟩ T hT', fun c ⟨hpc, hc⟩ c' hr => by
      subst hc; have := hg.post c ⟨hpc, hP⟩ c' hr; simp at hr; exact ⟨⟨this.1.1, hr, trivial⟩, this.2⟩⟩,
   (blockExitsHaltTouchedWhere_of_det (P := P) hg hT (fun _ _ h => h)).mono (fun _ _ hc => hc ▸ hP) (fun _ _ hc => hc ▸ hB)⟩

private theorem ptSeq {o l1 l2 t1 t2 B0} {g1 g2 : Cfg → Cfg} {c0 : Cfg}
    (h1 : PtDet P o l1 t1 B0 c0 g1) (h2 : PtDet P (o + l1) l2 t2 B0 (g1 c0) g2) :
    PtDet P o (l1 + l2) (t1 + t2) B0 c0 (fun c => g2 (g1 c)) :=
  ⟨(seq_det h1.1 h2.1 (fun _ _ hc _ => hc ▸ rfl)).mono (fun _ h => h) (fun _ _ _ ⟨hpc, hc', _⟩ => ⟨hpc, hc', trivial⟩) le_rfl,
   behSeq h1.1 h1.2.toBlockHaltTouchedWhere h2.2 (fun _ _ _ => le_rfl)
     (fun _ _ _ hc _ _ ⟨hc1, _⟩ => by subst hc hc1; exact ⟨rfl, le_rfl⟩)⟩

private theorem ptSimp {o l1 l2 t1 B0} {g1 : Cfg → Cfg} {c0 : Cfg} (is : List Instr) (hlen : is.length = l2)
    (hsimp : isSimpleAll is = true) (h1 : PtDet P o l1 t1 B0 c0 g1) (h2 : BA (o + l1) is)
    (hsafe : SafeAll w is (g1 c0)) (htch : ITB B0 is (g1 c0)) :
    PtDet P o (l1 + l2) (t1 + l2) B0 c0 (fun c => execs is (g1 c)) :=
  ptSeq h1 ⟨(hlen ▸ sdet is h2).mono (Pre' := fun c1 => c1.pc = o + l1 ∧ c1 = g1 c0) (fun _ ⟨h, hc1⟩ => ⟨h, hc1 ▸ hsafe⟩)
    (fun _ _ _ h => h) le_rfl, simBE is hlen h2 hsimp fun _ _ hc1 => hc1 ▸ htch⟩

private theorem round_body_ht {o lPre lB lPost tB B0} {α : Type} {Pre PreB PrePost : Cfg → Prop}
    {QB : Cfg → α → Cfg → Prop} {FB : Cfg → OC I (Option (α × Cfg))} (pre post : List Instr)
    (hlPre : pre.length = lPre) (hlPost : post.length = lPost) (hsPre : isSimpleAll pre = true)
    (hsPost : isSimpleAll post = true) (hPreB : BA o pre) (hPostB : BA (o + lPre + lB) post)
    (hJ : JS p (o + lPre) lB PreB QB tB FB) (hTB : BH p (o + lPre) lB PreB (fun c => rhp c + tB))
    (hpre_ok : ∀ c, Pre c → SafeAll w pre c ∧ ITB B0 pre c ∧ PreB (execs pre c) ∧ rhp (execs pre c) + tB ≤ B0 ∧
      ∀ c1 b, QB (execs pre c) b c1 → PrePost c1)
    (htchPost : ∀ c2, PrePost c2 → ITB B0 post c2) : BH p o (lPre + lB + lPost) Pre (fun _ => B0) := by
  have hPS := (hlPre ▸ sdet pre hPreB).mono (Pre' := fun c => c.pc = o ∧ Pre c)
    (Post' := fun c c1 => c1.pc = o + lPre ∧ c1 = execs pre c ∧ Pre c)
    (fun c ⟨hpc, h⟩ => ⟨hpc, (hpre_ok c h).1⟩) (fun _ _ h hq => ⟨hq.1, hq.2.1, h.2⟩) le_rfl
  have hBPEx := blockExitsHaltTouchedWhere_seq (PreA := fun c1 => ∃ c, Pre c ∧ c1 = execs pre c) (B := fun _ => B0)
    hJ.toBlockSpec (hTB.mono (fun _ _ ⟨c, h, e⟩ => e ▸ (hpre_ok c h).2.2.1) (fun _ _ ⟨c, h, e⟩ => e ▸ (hpre_ok c h).2.2.2.1))
    (simBE post hlPost hPostB hsPost fun c2 _ h => htchPost c2 h) (fun _ _ ⟨c, h, e⟩ => e ▸ (hpre_ok c h).2.2.1)
    (fun _ _ _ => le_rfl) (fun _ _ _ ⟨c, h, e⟩ _ _ ⟨b, _, hq⟩ => ⟨(hpre_ok c h).2.2.2.2 _ b (e ▸ hq), le_rfl⟩)
  simpa [Nat.add_assoc] using (behSeq hPS (simBE (P := P) pre hlPre hPreB hsPre fun c _ h => (hpre_ok c h).2.1).toBlockHaltTouchedWhere
    hBPEx (fun _ _ _ => le_rfl) (fun c _ _ _ _ _ ⟨e, h⟩ => ⟨⟨c, h, e⟩, le_rfl⟩)).toBlockHaltTouchedWhere

private theorem pre_loop_fin_ht {σ : Type} {o lPre lb lTot tPre K kSrc dst B0 Td} {Inv : Nat → σ → Cfg → Prop}
    {s0 : Cfg → σ} {gPre : Cfg → Cfg} {tB : Nat → Nat} {FB : σ → Cfg → OC I (Option (σ × Cfg))} {c0 : Cfg} {res : HOE}
    (hlen : lPre + ((lb + 2) + 6) = lTot) (hPre : PtDet P o lPre tPre B0 c0 gPre)
    (hbr : p[o + lPre]? = some (.branch (.eq r2 r3) (o + lPre + lb + 2))) (hjmp : Jmp (o + lPre + lb + 1) (o + lPre))
    (hInvData : ∀ k s c c', c.data = c'.data → Inv k s c → Inv k s c')
    (h0 : ∀ s c, Inv 0 s c → condHolds c (.eq r2 r3) = true) (hS : ∀ k s c, Inv (k + 1) s c → condHolds c (.eq r2 r3) = false)
    (hRS : ∀ k s, JS p (o + lPre + 1) lb (fun c => Inv (k + 1) s c ∧ condHolds c (.eq r2 r3) = false) (fun _ s' c' => Inv k s' c') (tB k) (FB s))
    (hRT : ∀ k s, BH p (o + lPre + 1) lb (fun c => Inv (k + 1) s c ∧ condHolds c (.eq r2 r3) = false) (fun _ => B0))
    (hfin : BA (o + lPre + (lb + 2)) (copyFin kSrc dst)) (hfinB : rfp c0 + kSrc < B0 ∧ rfp c0 + dst < B0)
    (hInvFp : ∀ k s c, Inv k s c → rfp c = rfp c0) (hInit : Inv K (s0 (gPre c0)) (gPre c0))
    (hpc0 : c0.pc = o) (hres : some res ∈ SW (rH p o (o + lTot) Td c0)) : TB B0 c0 (outCfg res) := by
  have hLF := behSeq (CompIter.JSpec_loopN (K := K) (s0 := s0) hbr hjmp hInvData h0 hS hRS).toBlockSpec
    (blockExitsHaltTouchedWhere_loop (P := P) (K := K) (s0 := s0) (.eq r2 r3) (B := B0) hbr hjmp hInvData h0 hRS hRT).toBlockHaltTouchedWhere
    (copyFin_ex hfin (Pre := fun c => rfp c = rfp c0) (Bf := fun _ => B0) fun _ h => h ▸ hfinB)
    (fun _ _ _ => le_rfl) fun _ _ _ _ _ _ ⟨_, _, _, _, hI0, _, hc_ex⟩ => by
      subst hc_ex; exact ⟨by simp only [goto_data]; exact hInvFp _ _ _ hI0, le_rfl⟩
  exact (hlen ▸ (behSeq hPre.1 hPre.2.toBlockHaltTouchedWhere hLF (fun _ _ _ => le_rfl)
    fun c _ _ hc _ _ ⟨hc1, _⟩ => by subst c hc1; exact ⟨hInit, le_rfl⟩).toBlockHaltTouchedWhere) Td c0 res ⟨hpc0, rfl⟩ hres

private theorem step_ex {lo hi a len Td B0} {c : Cfg} {res : HOE} (hsub : lo ≤ a ∧ a + len ≤ hi)
    (hres : some res ∈ SW (rH p lo hi Td c))
    (hB : ∀ r, some r ∈ SW (rH p a (a + len) Td c) → TB B0 c (outCfg r) ∧
      ∀ c', r = .inl c' → some res ∈ SW (rH p lo hi Td c') → ExRes hi B0 c' res) : ExRes hi B0 c res :=
  sub_exits hsub hres (fun r hr => (hB r hr).1) fun c' hr t1 hc => ((hB (.inl c') hr).2 c' rfl hc).imp id (t1.trans ·)

private theorem sim_step {lo hi a l Td B0} (is : List Instr) (hblk : BA a is) (hl : is.length = l)
    (hsimp : isSimpleAll is = true) (hsub : lo ≤ a ∧ a + l ≤ hi) {c : Cfg} {res : HOE} (hpc : c.pc = a)
    (htch : ITB B0 is c) (hres : some res ∈ SW (rH p lo hi Td c))
    (hK : (execs is c).pc = a + l → some res ∈ SW (rH p lo hi Td (execs is c)) → ExRes hi B0 (execs is c) res) :
    ExRes hi B0 c res := by
  subst hl; exact step_ex hsub hres fun r hr => by
    obtain ⟨-, rfl⟩ := runInOrHalt_simple_tail w M p a Td is a c r le_rfl hpc hblk hsimp (supportWhere_subset_support P _ hr)
    exact ⟨execs_touchedBelow htch, fun _ h hc => by cases h; exact hK (by simp [hpc]) hc⟩

private theorem js_step {α : Type} {lo hi a len tm Td B0} {Pre : Cfg → Prop} {Q : Cfg → α → Cfg → Prop}
    {F : Cfg → OC I (Option (α × Cfg))} {c : Cfg} {res : HOE} (hJ : JS p a len Pre Q tm F)
    (hT : BH p a len Pre (fun c => rhp c + tm)) (hsub : lo ≤ a ∧ a + len ≤ hi) (hpc : c.pc = a) (hP : Pre c)
    (hB : rhp c + tm ≤ B0) (hres : some res ∈ SW (rH p lo hi Td c))
    (hK : ∀ b c', some (b, c') ∈ support (F c) → c'.pc = a + len → Q c b c' →
      some res ∈ SW (rH p lo hi Td c') → ExRes hi B0 c' res) : ExRes hi B0 c res :=
  step_ex hsub hres fun r hr => ⟨(hT Td c r ⟨hpc, hP⟩ hr).mono hB, fun c' h hc => by
    subst h; obtain ⟨b, ho', hpc', hq⟩ := inl_of_jspec hJ hpc hP hr; exact hK b c' ho' hpc' hq hc⟩

private theorem det_step {lo hi a len tm Td B0} {Pre : Cfg → Prop} {Q : Cfg → Cfg → Prop} {Bblk : Cfg → Nat}
    {g : Cfg → Cfg} {c : Cfg} {res : HOE} (hg : BS p a len Pre Q tm (fun c => pure (some (g c))))
    (hT : BT p a len Pre Bblk) (hsub : lo ≤ a ∧ a + len ≤ hi) (hpc : c.pc = a) (hP : Pre c) (hB : Bblk c ≤ B0)
    (hres : some res ∈ SW (rH p lo hi Td c))
    (hK : (g c).pc = a + len → Q c (g c) → some res ∈ SW (rH p lo hi Td (g c)) → ExRes hi B0 (g c) res) :
    ExRes hi B0 c res :=
  step_ex hsub hres fun r hr =>
    ⟨((blockExitsHaltTouchedWhere_of_det (P := P) hg hT (fun _ _ h => h)) Td c r hpc hP hr).2.mono hB, fun c' h hc => by
      subst h; obtain ⟨hf, hpc', hq⟩ := inl_of_blockSpec hg ⟨hpc, hP⟩ hr
      have : c' = g c := by simpa using supportWhere_subset_support P _ hf
      subst this; exact hK hpc' hq hc⟩

private theorem cfmNf_done {oLo oNf oEnd dst Td B0} {c : Cfg} {res : HOE} (hnf : BA oNf (nfCore dst))
    (hjnf : Jmp (oNf + 17) oEnd) (hsub : oLo ≤ oNf ∧ oNf + 18 ≤ oEnd) (hd2 : rfp c + (dst + 2) < B0)
    (hhp : rhp c + 3 < B0) (hres : some res ∈ SW (rH p oLo oEnd Td (goto c oNf))) : ExRes oEnd B0 c res :=
  (sim_step (nfCore dst) hnf (nfCore_length dst) rfl ⟨hsub.1, by pm_omega⟩ rfl (by tch_simp [nfCore]) hres fun hpc4 hres4 =>
    out_exits rfl (tGS B0 _ oEnd) (jump_elim (by simp [InR]; pm_omega) (hpc4 ▸ hjnf) hres4)).imp id tGL.1

private theorem armBindC_exitsHT {ts : Ty S} {ρ : Env Γ} {hb} {e : Expr O Γ ts} {v : t.denote} {cm : Comp O I Γ u}
    {s : Comp O I (t :: Γ) u} {offs dst room o i ls Tt} {tS : Env (t :: Γ) → Nat} (hroom : 4 ≤ room) (hi : i ≤ 1)
    (hT : 9 + tS (.cons v ρ) + 6 ≤ Tt)
    (hQ : ∀ c : Cfg, RP hb (rhp c) (mm c) ts (e.eval ρ) (mm c (rfp c + (dst + 1))) →
      mm c (rfp c + (dst + 1)) + i + 1 ≤ rhp c ∧ RP hb (rhp c) (mm c) t v (mm c (mm c (rfp c + (dst + 1)) + i)))
    (hfit_e : cFW cm ρ → exprFitsW w enc e ρ ∧ cFW s (.cons v ρ)) (hv_of : ValFitsW w enc ts (e.eval ρ) → ValFitsW w enc t v)
    (hpc : BA o (payloadCopy dst i 2)) (hS : OKH p (o + 9) ls s ((dst + 2) :: offs) (dst + 3) (room - 3) tS)
    (hfin : BA (o + 9 + ls) (copyFin (dst + 3) dst)) :
    BE p o (9 + ls + 6) (CasePre cm e offs dst room Tt ρ hb) (fun c => rhp c + Tt) := by
  have keyPC := fun c (hF : FP ρ offs hb dst room Tt c) hq => let hpf := pre_fits hF; let ⟨hxh, hrx⟩ := hQ c hq
    payloadCopy_spec dst room i 2 hb v c (by pm_omega) (by pm_omega) hpf.1 hpf.2.2.2.1 hpf.2.2.2.2
      (by have := fits_one hF; unfold Fits at this ⊢; pm_omega) (by have := hpf.2.1 0 (Nat.zero_le _); unfold Fits at this ⊢; pm_omega) hrx
  have hPS := (payloadCopy_length dst i 2 ▸ sdet (payloadCopy dst i 2) hpc).mono
    (Pre' := fun c : Cfg => c.pc = o ∧ (CasePre cm e offs dst room Tt ρ hb) c)
    (Post' := fun c c' => c'.pc = o + 9 ∧ c' = execs (payloadCopy dst i 2) c ∧ Mid dst room 0 c c' ∧
      RP hb (rhp c') (mm c') t v (mm c' (rfp c' + (dst + 2))))
    (fun c h => ⟨h.1, (keyPC c h.2.1 h.2.2.2).1⟩)
    (fun c _ h ⟨hpc', hc', _⟩ => by subst hc'; exact ⟨hpc', rfl, (keyPC c h.2.1 h.2.2.2).2⟩) le_rfl
  simpa [Nat.add_assoc] using behSeq (B := fun c => rhp c + Tt) hPS
    (simBE (P := P) (payloadCopy dst i 2) (payloadCopy_length ..) hpc rfl
      (Pre := CasePre cm e offs dst room Tt ρ hb) (Bf := fun c => rhp c + 9) fun c _ ⟨hF, _, hq⟩ => by
        have := framePre_win_lt_hp hF (j := 2) (by pm_omega); have := (hQ c hq).1
        tch_simp [payloadCopy, loadSlot, loadOff, storeSlot]).toBlockHaltTouchedWhere
    (comp_copyFin_ex (ρ := .cons v ρ) (hb := hb) (dst := dst) (src := dst + 3) le_rfl (by pm_omega) hS
      (by simpa [Nat.add_assoc] using hfin))
    (fun _ _ _ => by pm_omega) fun c _ _ ⟨hF, hfit, _⟩ _ _ ⟨hc1, hm, hr⟩ => by
      subst hc1; have ⟨hfe, hcs⟩ := hfit_e hfit
      exact ⟨⟨armBind_keyP (cm := cm) (Q := fun _ => True) hroom hT
        (fun _ _ _ henv => hv_of (exprFitsW_val w enc e ρ henv hfe)) hF hfit trivial hm hr, hcs⟩,
        by have := hm.2.2.1; pm_omega⟩

private theorem caseGenC_HT {ts : Ty S} (cm : Comp O I Γ t) (e : Expr O Γ ts) (bsel : Env Γ → Bool)
    (head : List Instr) (dec : (Nat → Nat) → Nat → Nat) {offs dst room o ls hl le lt} {tS tArm : Env Γ → Nat}
    (hroom : 2 ≤ room) (hfits : ∀ ρ, cFW cm ρ → exprFitsW w enc e ρ) (hS : ExP o ls e offs (dst + 1) (room - 1) tS)
    (hhead : BA (o + ls) head) (hhl : head.length = hl) (hsimp : isSimpleAll head = true)
    (hheadF : ∀ c : Cfg, mm (execs head c) = mm c ∧ rfp (execs head c) = rfp c ∧ rhp (execs head c) = rhp c ∧
      rg (execs head c) r2 = dec (mm c) (rfp c) ∧ rg (execs head c) r3 = 0)
    (hdec : ∀ ρ hb (c : Cfg), RP hb (rhp c) (mm c) ts (e.eval ρ) (mm c (rfp c + (dst + 1))) →
      (0 < dec (mm c) (rfp c) ↔ bsel ρ = true))
    (hsafe : ∀ ρ hb (c : Cfg), FP ρ offs hb dst room hl c →
      RP hb (rhp c) (mm c) ts (e.eval ρ) (mm c (rfp c + (dst + 1))) → SafeAll w head c ∧ ITB (rhp c + hl) head c)
    (hbr : BrLt (o + (ls + hl)) (o + (ls + hl) + le + 2))
    (hE : ∀ ρ hb, bsel ρ = false → BE p (o + (ls + hl) + 1) le (CasePre cm e offs dst room (tArm ρ) ρ hb) (fun c => rhp c + tArm ρ))
    (hj : Jmp (o + (ls + hl) + 1 + le) (o + (ls + hl) + (le + 2 + lt)))
    (hT : ∀ ρ hb, bsel ρ = true → BE p (o + (ls + hl) + le + 2) lt (CasePre cm e offs dst room (tArm ρ) ρ hb) (fun c => rhp c + tArm ρ)) :
    CompHaltTouchedWhere P w M enc A p o (ls + hl + (le + 2 + lt)) cm offs dst room (fun ρ => tS ρ + (hl + (tArm ρ + 2))) := by
  intro ρ hb; obtain ⟨_, hSSpec⟩ := hS.1 ρ hb (spec := wireSpec I)
  let PAt tm := CasePre cm e offs dst room tm ρ hb
  let hPreS (c : Cfg) (h : FP ρ offs hb dst room (tS ρ + (hl + (tArm ρ + 2))) c ∧ cFW cm ρ) :=
    (⟨pre_shift h.1 (by pm_omega) (by pm_omega), hfits ρ h.2⟩ : FP ρ offs hb (dst + 1) (room - 1) (tS ρ) c ∧ exprFitsW w enc e ρ)
  have hBrEx := blockExitsHaltTouchedWhere_ite (P := P) (.lt r3 r2)
    (Pre := fun c2 => PAt (tArm ρ + 2) c2 ∧ rg c2 r3 = 0 ∧ rg c2 r2 = dec (mm c2) (rfp c2))
    (PreT := fun c => bsel ρ = true ∧ PAt (tArm ρ) c) (PreE := fun c => bsel ρ = false ∧ PAt (tArm ρ) c)
    (B := fun c2 => rhp c2 + (tArm ρ + 2)) hbr hj
    (fun Td c res hpc hc hres => hT ρ hb hc.1 Td c res hpc hc.2 hres)
    (fun Td c res hpc hc hres => hE ρ hb hc.1 Td c res hpc hc.2 hres)
    (fun c2 _ ⟨⟨hF, hf, hr⟩, h3c, h2c⟩ hcnd => by
      simp only [condHolds, h3c, h2c, decide_eq_true_eq] at hcnd
      exact ⟨⟨(hdec ρ hb c2 hr).1 hcnd, FramePre.mono_head hF (by pm_omega), hf, hr⟩, by simp only [goto_data]; pm_omega⟩)
    (fun c2 _ ⟨⟨hF, hf, hr⟩, h3c, h2c⟩ hcnd => by
      simp only [condHolds, h3c, h2c, decide_eq_false_iff_not] at hcnd
      exact ⟨⟨Bool.eq_false_iff.mpr fun h => hcnd ((hdec ρ hb c2 hr).2 h), FramePre.mono_head hF (by pm_omega), hf, hr⟩,
        by simp only [goto_data]; pm_omega⟩)
  have hHB := behSeq (B := fun c1 => rhp c1 + (hl + (tArm ρ + 2)))
    ((hhl ▸ sdet head hhead).mono (Pre' := fun c1 => c1.pc = o + ls ∧ PAt (hl + (tArm ρ + 2)) c1)
      (Post' := fun c1 c2 => c2.pc = o + ls + hl ∧ c2 = execs head c1 ∧ PAt (hl + (tArm ρ + 2)) c1)
      (fun c1 ⟨hpc1, hc1⟩ => ⟨hpc1, (hsafe ρ hb c1 (FramePre.mono_head hc1.1 (by pm_omega)) hc1.2.2).1⟩)
      (fun _ _ h hq => ⟨hq.1, hq.2.1, h.2⟩) le_rfl)
    (simBE (P := P) head hhl hhead hsimp (Pre := PAt (hl + (tArm ρ + 2)))
      fun c1 _ hc1 => (hsafe ρ hb c1 (FramePre.mono_head hc1.1 (by pm_omega)) hc1.2.2).2).toBlockHaltTouchedWhere
    (by simpa [Nat.add_assoc] using hBrEx) (fun _ _ _ => by pm_omega) fun c1 _ _ ⟨hF1, hf1, hr1⟩ _ _ ⟨hc2, _⟩ => by
      subst hc2; obtain ⟨hmem, hfp, hhp, h2, h3⟩ := hheadF c1
      exact ⟨⟨⟨FramePre.mono_head (framePre_congr hfp hhp hmem hF1) (by pm_omega), hf1, by rw [hhp, hmem, hfp]; exact hr1⟩,
        h3, by rw [h2, hmem, hfp]⟩, by rw [hhp]; pm_omega⟩
  simpa [Nat.add_assoc] using (behSeq (B := fun c => rhp c + (tS ρ + (hl + (tArm ρ + 2))))
    (hSSpec.mono (Pre' := fun c => c.pc = o ∧ FP ρ offs hb dst room (tS ρ + (hl + (tArm ρ + 2))) c ∧ cFW cm ρ)
      (fun c h => ⟨h.1, hPreS c h.2⟩) (fun _ _ _ h => h) le_rfl)
    ((blockExitsHaltTouchedWhere_of_det (P := P) hSSpec (hS.2 ρ hb (spec := wireSpec I))
      (fun _ _ h => h)).toBlockHaltTouchedWhere.mono (fun c _ h => hPreS c h) (fun _ _ _ => le_rfl))
    hHB (fun _ _ _ => by pm_omega) fun _ _ _ ⟨hP, hfit⟩ _ _ ⟨hc1, _, hdS⟩ => by
      subst hc1; have hm := (Mid.ofDisc hdS).widen (dst := dst) (room := room) (by pm_omega) (by pm_omega)
      exact ⟨⟨FramePre.mono_head (pre_of_mid hP hm (by pm_omega) le_rfl le_rfl) (by pm_omega), hfit, disc_repr hdS⟩,
        by have := hdS.2.2.1; pm_omega⟩).toBlockHaltTouchedWhere

private theorem iteHead_ok {ρ : Env Γ} {offs hb dst room} {c : Cfg} (hroom : 2 ≤ room) (hF : FP ρ offs hb dst room 4 c) :
    SafeAll w (iteHead dst) c ∧ ITB (rhp c + 4) (iteHead dst) c := by
  have hpf := pre_fits hF; have := framePre_win_lt_hp hF (j := 1) (by pm_omega)
  exact ⟨iteHead_safe dst _ (hpf.1 1 (by pm_omega)).1 (hpf.1 1 (by pm_omega)).2
    (by have := fits_one hF; unfold Fits at this ⊢; pm_omega), iteHead_instrsTouchedBelow dst (by pm_omega)⟩

private theorem iterDw_mapMRevBody_touched {ρ : Env Γ} {offs} {acc : List u.denote} {ws : List Nat}
    {n hb dst room s0 Tt o e B0} {c0 : Cfg} (hT : s0 + 2 * (n + 1) ≤ Tt) (hB0 : rhp c0 + Tt ≤ B0)
    (hP : FP ρ offs hb dst room Tt c0) :
    ∀ (items : List (Nat × List Nat)) (y : Nat × List Nat) (c : Cfg), RevInv w enc acc ws n hb dst room s0 c0 y items c →
      TB B0 c (iterDw o e (execs mapMRevBody) items.length c) ∧
      rg (iterDw o e (execs mapMRevBody) items.length c) r11 = rfp c0 + dst
  | [], y, c, hI => by
    obtain ⟨hlen, -, -, h6, h11, hrc_in, -, -, hm⟩ := hI; simp only [List.length_nil] at hlen ⊢
    cases hrc_in with | cons _ hr10hp _ _ =>
      have := hm.2.2.1; obtain ⟨-, -, -, -, -, -, -, rb11⟩ := CompMapM.mapMRevBody_facts c h6
      exact ⟨tGR.2 (execs_touchedBelow (by tch_simp [mapMRevBody, h6])), by simp only [iterDw, goto_data]; rw [rb11, h11, hm.1]⟩
  | z :: zs, y, c, hI => by
    have hpost := (CompMapM.revBody_step hT hP hI).2; obtain ⟨hlen, -, -, h6, -, hrc_in, -, -, hm⟩ := hI
    cases hrc_in with | cons _ hr10hp _ _ =>
      have := hm.2.2.1; have ht1 : TB B0 c (execs mapMRevBody c) := execs_touchedBelow (by tch_simp [mapMRevBody, h6])
      obtain ⟨-, ⟨hout_eq, htr_z⟩, h3', h6', h11', hrc_in', hrc_out', hrw', hm'⟩ := hpost
      obtain ⟨ht2, hr11⟩ := iterDw_mapMRevBody_touched hT hB0 hP zs z (goto (execs mapMRevBody c) o)
        ⟨by rw [hout_eq, List.length_cons]; simp only [List.length_cons] at hlen; pm_omega,
         htr_z, h3', h6', h11', hrc_in', hout_eq ▸ hrc_out', hrw',
         (by rw [hout_eq, List.length_cons] : s0 + 2 * (y.2.length + 1) = s0 + 2 * z.2.length) ▸ hm'⟩
      exact ⟨ht1.trans (tGL.1 ht2), hr11⟩

private theorem loopFn_appBody_touched {fp P0 q0 q' yw j o e B0} {m0 : Nat → Nat} (hB0 : P0 + 6 + 2 * j ≤ B0) :
    ∀ k (c : Cfg), CfmCopyInv w fp P0 q0 q' yw j m0 k c.data →
      TB B0 c (loopFn o e appBody k c) ∧ CfmCopyInv w fp P0 q0 q' yw j m0 0 (loopFn o e appBody k c).data
  | 0, c, hI => ⟨tGS B0 c e, hI⟩
  | k + 1, c, hI => by
    obtain ⟨-, -, h6, -, -, -, -, hk, -, hcb, hhp, h14, h15, -, -⟩ := id hI; have := hcb (j - (k + 1)) (by pm_omega)
    have ht1 : TB B0 c (execs appBody (goto c (o + 1))) := tGL.1 (execs_touchedBelow (by tch_simp [appBody, h6]))
    obtain ⟨ht2, hI0⟩ := loopFn_appBody_touched hB0 k (goto (execs appBody (goto c (o + 1))) o)
      (CompConsumeFirst.cfmCopy_step (goto c (o + 1)) hI).2
    exact ⟨ht1.trans (tGL.1 ht2), hI0⟩

private theorem foundTailG_touchedBelow {ρ : Env Γ} {offs hb dst room s Td oFt B0} {pref xs : List t.denote}
    {x y : t.denote} {c0 c : Cfg} (hroom : 7 ≤ room) (hB0 : rhp c0 + Td ≤ B0)
    (hft : FoundTailPre (w := w) (enc := enc) ρ offs hb dst room s Td pref xs x y c0 c) :
    TB B0 c (foundTailG dst oFt c) := by
  set j := pref.length; obtain ⟨hP, hm, hs, -, hs2, hs4, hcL, -, -⟩ := hft
  have := hm.2.2.1; have := hm.1; have := framePre_win_lt_hp hP (j := 6) (by pm_omega)
  have ht_setup := execs_touchedBelow (B := B0) (c := c) (is := foundSetup dst) (by tch_simp [foundSetup])
  set sc := execs (foundSetup dst) c; obtain ⟨e1, _, e3, _, e5, e6, e7, e8, _, e10, e11⟩ := CompConsumeFirst.foundSetup_exec dst c
  have hj_eq : rg sc r9 = j := by rw [e6, hs2, hs4]; simp [j]
  have hh_all := (pre_fits (pre_of_mid hP hm (by pm_omega) le_rfl le_rfl)).2.1 (6 + 2 * j) (by pm_omega); simp only [Fits] at hh_all
  have hInv_sc : CfmCopyInv w (rfp sc) (rhp c) (rg sc r15) (rg sc r12) (rg sc r5) j (mm sc) j sc.data := by
    have := hP.2.2.2.1; have := hP.2.2.2.2.1; have := hm.2.1
    refine ⟨rfl, rfl, e5, e7, e8, rfl, hj_eq, le_rfl, by pm_omega, fun i hi => ?_, by rw [e3]; pm_omega,
      by rw [e10]; pm_omega, by simp [Interface.cellPtr], fun _ _ => rfl, fun _ _ => by pm_omega⟩
    have hag0 : AgreeOn hb (rhp c) (mm c) (mm sc) := fun a _ _ => by dsimp only [sc]; rw [e1]; repeat rw [Function.update_of_ne (by pm_omega)]
    rw [e11, Prims.cellPtr_congr hag0 _ i fun u hu => ⟨(hcL u (by simp at hi ⊢; pm_omega)).1, (hcL u (by simp at hi ⊢; pm_omega)).2.1⟩]
    exact (hcL i (by simp at hi ⊢; pm_omega)).2.1
  obtain ⟨ht_loop, hInv_end⟩ := loopFn_appBody_touched (o := oFt + 24) (e := oFt + 34) (B0 := B0) (by pm_omega) j sc hInv_sc
  rw [← hj_eq] at ht_loop hInv_end; obtain ⟨-, -, g6, -, -, -, -, -, -, -, ghp, g14, -, -, -⟩ := hInv_end
  exact (ht_setup.trans ht_loop).trans (execs_touchedBelow (by tch_simp [foundFin, g6]))

omit [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] in
private theorem mapM_exit_touched {ρ : Env Γ} {offs} {fM : t.denote → OC I u.denote} {L : List t.denote}
    {tfM : t.denote → Nat} {acc : List u.denote} {xs : List t.denote} {hb dst room tl oE Ttot : Nat} {c0 ce : Cfg}
    (hroom : 4 ≤ room) (hTb : tl + (L.map tfM).sum + L.length * 4 + 4 ≤ Ttot) (hP0 : FP ρ offs hb dst room Ttot c0)
    (hI' : MapInv w enc A fM L tfM hb dst room tl c0 0 (acc, xs) ce) :
    TB (rhp c0 + Ttot) ce (execs mapMHdrFin
      (iterDw (oE + 1) (oE + 1 + 9) (execs mapMRevBody) L.length (execs mapMExitLoad ce))) := by
  have hs0 : CompMapM.mapAlloc L tfM tl 0 + 2 = tl + (L.map tfM).sum + L.length * 2 + 2 := by rw [CompMapM.mapAlloc_zero]
  obtain ⟨-, hacc, -, -, -, h2_0, h3_0, h6_0, h11_0, h12_0, -, -, -, -, ⟨ws, hrw0, hrc0⟩, hm0⟩ := hI'
  simp only [Nat.sub_zero] at hacc; have hws : ws.length = L.length := hrw0.length_eq.symm.trans hacc
  rcases hfull : ws ++ [L.length] with _ | ⟨v0, vs0⟩; · exact absurd hfull (by simp)
  have hvs0 : vs0.length = L.length := by have := congrArg List.length hfull; simp [hws] at this; pm_omega
  have hys0 : (revItems [] v0 vs0).length = L.length := by simp [hvs0]
  have htr0 : CompMapM.RevTrace (L.length :: ws.reverse) (v0, []) (revItems [] v0 vs0) := by
    have hrev : (ws ++ [L.length]).reverse = L.length :: ws.reverse := by simp
    rw [hfull, List.reverse_cons] at hrev; simpa [hrev] using CompMapM.revTrace_revItems vs0 v0 []
  have hw := framePre_win_lt_hp hP0 (j := 3) (by pm_omega)
  have ht_load := execs_touchedBelow (B := rhp c0 + Ttot) (c := ce) (is := mapMExitLoad) (by have := hm0.1; tch_simp [mapMExitLoad])
  obtain ⟨elM, elFp, elHp, el2, el3, el6, el10, el11⟩ := CompMapM.mapMExitLoad_facts ce
  obtain ⟨ht_dw, hr11_dw⟩ := iterDw_mapMRevBody_touched (o := oE + 1) (e := (oE + 1) + 9)
    (s0 := CompMapM.mapAlloc L tfM tl 0 + 2) (by pm_omega) le_rfl hP0 (revItems [] v0 vs0) (v0, []) (execs mapMExitLoad ce)
    ⟨by simp [hys0]; pm_omega, htr0, el3.trans h3_0, el6.trans h6_0, by rw [el11, elFp, h11_0],
     by simp only [CompMapM.revItems_map_fst]; rw [elHp, elM, el10, h12_0, ← hfull]; exact hrc0,
     by rw [el2, h2_0]; exact .nil, by rw [elHp, elM]; exact hrw0, by simpa using mid_congr hm0 elFp elHp elM⟩
  rw [hys0] at ht_dw hr11_dw
  exact (ht_load.trans ht_dw).trans (execs_touchedBelow (by tch_simp [mapMHdrFin]))

end PrivHelpers

variable (P : WPred I)
local notation "BH" => BlockHaltTouchedWhere (spec := wireSpec I) P w M
local notation "BE" => BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M
local notation "OKH" => CompOKGHT P w M enc A
local notation "GCF" => GenOKCFHT P w M enc A
local notation "GCH" => GenOKCHT P w M enc A
local notation "SW" => supportWhere P

theorem CompOKGHT_bind (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u) offs dst room o lc lk
    (tc : Env Γ → Nat) (tk : Env (t :: Γ) → Nat) (tK : Env Γ → Nat)
    (hroom : 3 ≤ room) (htk : ∀ ρ x, x ∈ gsupp I A (wireEval c ρ) → tk (.cons x ρ) ≤ tK ρ)
    (hc : OKH p o lc c offs (dst + 1) (room - 1) tc)
    (hk : OKH p (o + lc) lk k ((dst + 1) :: offs) (dst + 2) (room - 2) tk)
    (hfin : BA (o + lc + lk) (copyFin (dst + 2) dst)) :
    OKH p o (lc + lk + 6) (Comp.bind c k) offs dst room (fun ρ => tc ρ + tK ρ + 6) := by
  refine ⟨CompOKG_bind c k offs dst room o lc lk tc tk tK hroom htk hc.1 hk.1 hfin, fun ρ hb => ?_⟩
  obtain ⟨_, -, hJc⟩ := hc.1 ρ hb
  let hPreC (c0 : Cfg) (h : FP ρ offs hb dst room (tc ρ + tK ρ + 6) c0 ∧ cFW (Comp.bind c k) ρ) :=
    (⟨pre_shift h.1 (by pm_omega) (by pm_omega), (fits_bind.1 h.2).1⟩ : FP ρ offs hb (dst + 1) (room - 1) (tc ρ) c0 ∧ cFW c ρ)
  have hKF : BE p (o + lc) (lk + 6)
      (fun c1 => ∃ x ∈ gsupp I A (wireEval c ρ),
        FP (.cons x ρ) ((dst + 1) :: offs) hb (dst + 2) (room - 2) (tk (.cons x ρ)) c1 ∧ cFW k (.cons x ρ))
      (fun c1 => rhp c1 + (tK ρ + 6)) := fun Td c1 res hpc1 ⟨x, hx, hP1, hfit1⟩ hres =>
    comp_copyFin_ex (dst := dst) (src := dst + 2) (htk ρ x hx) (by pm_omega) hk
      (by simpa [Nat.add_assoc] using hfin) Td c1 res hpc1 ⟨hP1, hfit1⟩ hres
  simpa [Nat.add_assoc] using blockHaltTouchedWhere_seq (B := fun c0 => rhp c0 + (tc ρ + tK ρ + 6))
    hJc.toBlockSpec ((hc.2 ρ hb).mono (fun c0 _ h => hPreC c0 h) (fun _ _ _ => le_rfl)) hKF
    (fun c0 _ h => hPreC c0 h) (fun _ _ _ => by pm_omega) fun _ _ _ ⟨hP0, hfit0⟩ _ _ ⟨a, _, hdc, hga⟩ => by
      have hv := (fits_bind.1 hfit0).2 a hga; have := htk ρ a hga; have := hdc.2.2.1
      exact ⟨⟨a, hga, bind_keyK (tB := tk (.cons a ρ)) hroom (by pm_omega) hP0 hdc hv.1, hv.2⟩, by pm_omega⟩

theorem genCFHT_bind (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u) {gc gk lc lk rc rk Fc Fk} (Y : Env Γ → Nat)
    (hC : GCF gc lc rc Fc c) (hK : GCF gk lk rk Fk k) (hY : ∀ ρ, ∀ x ∈ gsupp I A (wireEval c ρ), Fk (.cons x ρ) ≤ Y ρ) :
    GCF (codeLet gc gk lc lk) (lc + lk + 6) (max 3 (max (rc + 1) (rk + 2))) (fun ρ => Fc ρ + Y ρ + 6) (Comp.bind c k) := by
  obtain ⟨hlC, tc, hbC, okC⟩ := hC; obtain ⟨hlK, tk, hbK, okK⟩ := hK
  refine ⟨fun _ _ _ => by blen [codeLet, hlC, hlK], fun ρ => tc ρ + Y ρ + 6,
    fun ρ => by have := hbC ρ; dsimp only; pm_omega, fun p offs dst room o hr hblk => ?_⟩
  simp only [codeLet] at hblk; pop_blks hblk => b2, b1
  exact CompOKGHT_bind P c k offs dst room o lc lk tc tk Y (by pm_omega)
    (fun ρ x hx => (hbK (.cons x ρ)).trans (hY ρ x hx)) (okC p offs (dst + 1) (room - 1) o (by pm_omega) hblk)
    (okK p ((dst + 1) :: offs) (dst + 2) (room - 2) (o + lc) (by pm_omega) (bc b1 [hlC])) (bc b2 [hlC, hlK])

theorem genCHT_bind (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u) {gc gk lc lk rc rk Xc Xk} {X : Env Γ → Nat}
    (hC : GCH B gc lc rc Xc c) (hK : GCH B gk lk rk Xk k)
    (hX : ∀ ρ, Xc ρ ≤ X ρ ∧ ∀ x ∈ gsupp I A (wireEval c ρ), Xc ρ + Xk (.cons x ρ) ≤ X ρ) (hB6 : 6 ≤ B) :
    GCH B (codeLet gc gk lc lk) (lc + lk + 6) (max 3 (max (rc + 1) (rk + 2))) X (Comp.bind c k) :=
  (genCFHT_bind P c k (fun ρ => B * k.cost + (X ρ - Xc ρ)) hC hK (fun ρ x hx => by have := (hX ρ).2 x hx; pm_omega)).mono
    fun ρ => by have := (hX ρ).1; simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; pm_omega

theorem CompOKGHT_ite (x : Expr O Γ .bool) (a b : Comp O I Γ t) offs dst room o lc la lb
    (tC tA tB : Env Γ → Nat) (hroom : 2 ≤ room) (hC : ExP o lc x offs (dst + 1) (room - 1) tC)
    (hhead : BA (o + lc) (iteHead dst)) (hbr : BrLt (o + (lc + 4)) (o + (lc + 4) + lb + 2))
    (hB : OKH p (o + (lc + 4) + 1) lb b offs dst room tB)
    (hj : Jmp (o + (lc + 4) + 1 + lb) (o + (lc + 4) + (lb + 2 + la)))
    (hA : OKH p (o + (lc + 4) + lb + 2) la a offs dst room tA) :
    OKH p o (lc + 4 + (lb + 2 + la)) (Comp.ite x a b) offs dst room (fun ρ => tC ρ + (if x.eval ρ then tA ρ else tB ρ) + 6) :=
  ⟨CompOKG_ite x a b offs dst room o lc la lb tC tA tB hroom hC.1 hhead hbr hB.1 hj hA.1,
   CompHaltTouchedWhere.mono_time
     (caseGenC_HT (Comp.ite x a b) x (fun ρ => x.eval ρ) (iteHead dst) (fun m fp => m (fp + (dst + 1)))
       (tArm := fun ρ => if x.eval ρ then tA ρ else tB ρ) hroom (fun _ h => h.1) hC hhead
       (iteHead_length dst) rfl (iteHead_facts dst)
       (fun ρ _ c hr => by cases hx : x.eval ρ <;> rw [hx] at hr <;> simp [Interface.Repr] at hr <;> simp [hr])
       (fun _ _ _ hF _ => iteHead_ok hroom hF) hbr
       (fun ρ hb hx => (hB.blockExits ρ hb).mono (fun _ _ ⟨hF, hf, _⟩ => ⟨by simpa [hx] using hF, by simpa [hx] using hf.2⟩) (fun _ _ _ => by simp [hx])) hj
       (fun ρ hb hx => (hA.blockExits ρ hb).mono (fun _ _ ⟨hF, hf, _⟩ => ⟨by simpa [hx] using hF, by simpa [hx] using hf.2⟩) (fun _ _ _ => by simp [hx])))
     (fun _ => by pm_omega)⟩

theorem CompOKGHT_caseOpt (e : Expr O Γ (.opt t)) (n : Comp O I Γ u) (s : Comp O I (t :: Γ) u) offs dst room o ls ln lsb
    (tE tN : Env Γ → Nat) (tSo : Env (t :: Γ) → Nat) (hroom : 4 ≤ room) (hS : ExP o ls e offs (dst + 1) (room - 1) tE)
    (hhead : BA (o + ls) (iteHead dst)) (hbr : BrLt (o + (ls + 4)) (o + (ls + 4) + ln + 2))
    (hN : OKH p (o + (ls + 4) + 1) ln n offs dst room tN)
    (hj : Jmp (o + (ls + 4) + 1 + ln) (o + (ls + 4) + (ln + 2 + (9 + lsb + 6))))
    (hpc : BA (o + (ls + 4) + ln + 2) (payloadCopy dst 0 2))
    (hB : OKH p (o + (ls + 4) + ln + 2 + 9) lsb s ((dst + 2) :: offs) (dst + 3) (room - 3) tSo)
    (hfin : BA (o + (ls + 4) + ln + 2 + 9 + lsb) (copyFin (dst + 3) dst)) :
    OKH p o (ls + 4 + (ln + 2 + (9 + lsb + 6))) (Comp.caseOpt e n s) offs dst room
      (fun ρ => tE ρ + (4 + (caseOptArm e tN tSo ρ + 2))) :=
  ⟨CompOKG_caseOpt e n s offs dst room o ls ln lsb tE tN tSo hroom hS.1 hhead hbr hN.1 hj hpc hB.1 hfin,
   caseGenC_HT (Comp.caseOpt e n s) e (fun ρ => (e.eval ρ).isSome) (iteHead dst) (fun m fp => m (fp + (dst + 1)))
     (tArm := caseOptArm e tN tSo) (by pm_omega) (fun _ h => h.1) hS hhead (iteHead_length dst) rfl (iteHead_facts dst)
     (fun ρ _ c hr => by cases hev : e.eval ρ with
       | none => rw [hev] at hr; have : mm c (rfp c + (dst + 1)) = 0 := hr; simp [this]
       | some _ => rw [hev] at hr; simp [(repr_opt_some hr).1])
     (fun _ _ _ hF _ => iteHead_ok (by pm_omega) hF) hbr
     (fun ρ hb hx => by
       refine match hev : e.eval ρ with
         | none => (hN.blockExits ρ hb).mono
             (fun _ _ ⟨hF, hf, _⟩ => ⟨by simpa [caseOptArm, hev] using hF, by simp only [compFitsW, hev] at hf; exact hf.2⟩)
             (fun _ _ _ => by simp [caseOptArm, hev])
         | some _ => absurd (by simp [hev] at hx) id) hj
     (fun ρ hb hx => by
       refine match hev : e.eval ρ with
         | none => absurd (by simp [hev] at hx) id
         | some v => by
             rw [← hev]; exact armBindC_exitsHT (v := v) (tS := tSo) hroom (Nat.zero_le _) (by simp [caseOptArm, hev]; pm_omega)
               (fun _ hq => by rw [hev] at hq; let ⟨_, _, hxh, hrx⟩ := repr_opt_some hq; exact ⟨by pm_omega, by simpa using hrx⟩)
               (fun hf => ⟨hf.1, by simp only [compFitsW, hev] at hf; exact hf.2⟩) (by rw [hev]; exact id) hpc hB hfin)⟩

theorem CompOKGHT_caseSum (e : Expr O Γ (.sum t u)) (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v)
    offs dst room o ls ll lr (tE : Env Γ → Nat) (tL : Env (t :: Γ) → Nat) (tR : Env (u :: Γ) → Nat) (hroom : 4 ≤ room)
    (hS : ExP o ls e offs (dst + 1) (room - 1) tE) (hhead : BA (o + ls) (sumHead dst))
    (hbr : BrLt (o + (ls + 7)) (o + (ls + 7) + (9 + ll + 6) + 2))
    (hpcL : BA (o + (ls + 7) + 1) (payloadCopy dst 1 2))
    (hL : OKH p (o + (ls + 7) + 1 + 9) ll l ((dst + 2) :: offs) (dst + 3) (room - 3) tL)
    (hfinL : BA (o + (ls + 7) + 1 + 9 + ll) (copyFin (dst + 3) dst))
    (hj : Jmp (o + (ls + 7) + 1 + (9 + ll + 6)) (o + (ls + 7) + ((9 + ll + 6) + 2 + (9 + lr + 6))))
    (hpcR : BA (o + (ls + 7) + (9 + ll + 6) + 2) (payloadCopy dst 1 2))
    (hR : OKH p (o + (ls + 7) + (9 + ll + 6) + 2 + 9) lr r ((dst + 2) :: offs) (dst + 3) (room - 3) tR)
    (hfinR : BA (o + (ls + 7) + (9 + ll + 6) + 2 + 9 + lr) (copyFin (dst + 3) dst)) :
    OKH p o (ls + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6))) (Comp.caseSum e l r) offs dst room
      (fun ρ => tE ρ + (7 + (caseSumArm e tL tR ρ + 2))) :=
  ⟨CompOKG_caseSum e l r offs dst room o ls ll lr tE tL tR hroom hS.1 hhead hbr hpcL hL.1 hfinL hj hpcR hR.1 hfinR,
   caseGenC_HT (Comp.caseSum e l r) e (fun ρ => (e.eval ρ).isRight) (sumHead dst)
     (fun m fp => m (m (fp + (dst + 1)))) (tArm := caseSumArm e tL tR) (by pm_omega) (fun _ h => h.1)
     hS hhead (sumHead_length dst) rfl (sumHead_facts dst)
     (fun ρ _ _ hr => by cases hev : e.eval ρ <;> rw [hev] at hr; simp [(repr_sum_inl hr).2.2.2.1]; simp [(repr_sum_inr hr).2.2.2.1])
     (fun ρ _ c hF hr => by
       have hpf := pre_fits hF; have := framePre_win_lt_hp hF (j := 1) (by pm_omega)
       have hxb : mm c (rfp c + (dst + 1)) + 2 ≤ rhp c := by
         cases hev : e.eval ρ <;> rw [hev] at hr; exact (repr_sum_inl hr).2.2.1; exact (repr_sum_inr hr).2.2.1
       exact ⟨sumHead_safe dst c (hpf.1 1 (by pm_omega)).1 (hpf.1 1 (by pm_omega)).2
         (by have := fits_one hF; unfold Fits at this ⊢; pm_omega) (by have := hpf.2.1 0 (Nat.zero_le _); unfold Fits at this ⊢; pm_omega),
         by tch_simp [sumHead, loadSlot, loadOff, constR]⟩) hbr
     (fun ρ hb hx => by
       refine match hev : e.eval ρ with
         | .inl a => by
             rw [← hev]; exact armBindC_exitsHT (v := a) (tS := tL) hroom le_rfl (by simp [caseSumArm, hev]; pm_omega)
               (fun _ hq => by rw [hev] at hq; let ⟨_, _, hxh, _, hrx⟩ := repr_sum_inl hq; exact ⟨by pm_omega, hrx⟩)
               (fun hf => ⟨hf.1, by simp only [compFitsW, hev] at hf; exact hf.2⟩) (by rw [hev]; exact id) hpcL hL hfinL
         | .inr _ => absurd (by simp [hev] at hx) id) hj
     (fun ρ hb hx => by
       refine match hev : e.eval ρ with
         | .inl _ => absurd (by simp [hev] at hx) id
         | .inr b => by
             rw [← hev]; exact armBindC_exitsHT (v := b) (tS := tR) hroom le_rfl (by simp [caseSumArm, hev]; pm_omega)
               (fun _ hq => by rw [hev] at hq; let ⟨_, _, hxh, _, hrx⟩ := repr_sum_inr hq; exact ⟨by pm_omega, hrx⟩)
               (fun hf => ⟨hf.1, by simp only [compFitsW, hev] at hf; exact hf.2⟩) (by rw [hev]; exact id) hpcR hR hfinR)⟩

local macro "case_cost_mono" c1:term:max c2:term:max : tactic =>
  `(tactic| (have := Nat.mul_le_mul_left B (le_max_left ($c1).cost ($c2).cost)
             have := Nat.mul_le_mul_left B (le_max_right ($c1).cost ($c2).cost)
             simp only [Comp.cost, Nat.mul_add, Nat.mul_one]))

private theorem genCFHT_ite (b : Expr O Γ .bool) (c d : Comp O I Γ t) {gb gc gd lb rb lc rc ld rd Xb Fc Fd}
    (hBc : GT B gb lb rb Xb b) (hC : GCF gc lc rc Fc c) (hD : GCF gd ld rd Fd d) (hB6 : 6 ≤ B) :
    GCF (codeIte gb gc gd lb lc ld) (lb + 4 + (ld + 2 + lc)) (max 2 (max (rb + 1) (max rc rd)))
      (fun ρ => B * b.cost + Xb ρ + (if b.eval ρ then Fc ρ else Fd ρ) + B) (Comp.ite b c d) := by
  obtain ⟨hlB, tB, hbB, okB⟩ := hBc; obtain ⟨hlC, tC, hbC, okC⟩ := hC; obtain ⟨hlD, tD, hbD, okD⟩ := hD
  refine ⟨fun _ _ _ => by blen [codeIte, hlB, hlC, hlD], fun ρ => tB ρ + (if b.eval ρ then tC ρ else tD ρ) + 6,
    fun ρ => by have := hbB ρ; have := hbC ρ; have := hbD ρ; dsimp only; split_ifs <;> pm_omega, fun p offs dst room o hr hblk => ?_⟩
  simp only [codeIte] at hblk; pop_blks hblk => b5, b4, b3, b2, b1
  exact CompOKGHT_ite P b c d offs dst room o lb lc ld tB tC tD (by pm_omega)
    (okB p offs (dst + 1) (room - 1) o (by pm_omega) hblk) (bc b1 [hlB]) (bs b2 [hlB])
    (okD p offs dst room _ (by pm_omega) (bc b3 [hlB])) (bs b4 [hlB, hlD]) (okC p offs dst room _ (by pm_omega) (bc b5 [hlB, hlD]))

theorem genCHT_ite (b : Expr O Γ .bool) (c d : Comp O I Γ t) {gb gc gd lb rb lc rc ld rd Xb Xc Xd}
    (hBc : GT B gb lb rb Xb b) (hC : GCH B gc lc rc Xc c) (hD : GCH B gd ld rd Xd d) (hB6 : 6 ≤ B) :
    GCH B (codeIte gb gc gd lb lc ld) (lb + 4 + (ld + 2 + lc)) (max 2 (max (rb + 1) (max rc rd)))
      (fun ρ => Xb ρ + if b.eval ρ then Xc ρ else Xd ρ) (Comp.ite b c d) :=
  (genCFHT_ite P b c d hBc hC hD hB6).mono fun ρ => by case_cost_mono c d; cases b.eval ρ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> pm_omega

private theorem genCFHT_caseOpt (e : Expr O Γ (.opt t)) (n : Comp O I Γ u) (s : Comp O I (t :: Γ) u)
    {ge gn gs le ln ls re rn rs Xe Fn Fs} (hE : GT B ge le re Xe e) (hN : GCF gn ln rn Fn n) (hS : GCF gs ls rs Fs s) (hB21 : 21 ≤ B) :
    GCF (codeCaseOpt ge gn gs le ln ls) (le + 4 + (ln + 2 + (9 + ls + 6))) (max 4 (max (re + 1) (max rn (rs + 3))))
      (fun ρ => B * e.cost + Xe ρ + Option.elim (e.eval ρ) (Fn ρ) (fun v => Fs (.cons v ρ)) + B) (Comp.caseOpt e n s) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE; obtain ⟨hlN, tN, hbN, okN⟩ := hN; obtain ⟨hlS, tS, hbS, okS⟩ := hS
  refine ⟨fun _ _ _ => by blen [codeCaseOpt, hlE, hlN, hlS], fun ρ => tE ρ + (4 + (caseOptArm e tN tS ρ + 2)), fun ρ => by
      have := hbE ρ; dsimp only; unfold caseOptArm
      cases e.eval ρ with | none => have := hbN ρ; simp only [Option.elim]; pm_omega | some v => have := hbS (.cons v ρ); simp only [Option.elim]; pm_omega,
    fun p offs dst room o hr hblk => ?_⟩
  simp only [codeCaseOpt] at hblk; pop_blks hblk => b7, b6, b5, b4, b3, b2, b1
  exact CompOKGHT_caseOpt P e n s offs dst room o le ln ls tE tN tS (by pm_omega)
    (okE p offs (dst + 1) (room - 1) o (by pm_omega) hblk) (bc b1 [hlE]) (bs b2 [hlE])
    (okN p offs dst room _ (by pm_omega) (bc b3 [hlE])) (bs b4 [hlE, hlN]) (bc b5 [hlE, hlN])
    (okS p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by pm_omega) (bc b6 [hlE, hlN])) (bc b7 [hlE, hlN, hlS])

theorem genCHT_caseOpt (e : Expr O Γ (.opt t)) (n : Comp O I Γ u) (s : Comp O I (t :: Γ) u)
    {ge gn gs le ln ls re rn rs Xe Xn Xs} (hE : GT B ge le re Xe e) (hN : GCH B gn ln rn Xn n) (hS : GCH B gs ls rs Xs s) (hB21 : 21 ≤ B) :
    GCH B (codeCaseOpt ge gn gs le ln ls) (le + 4 + (ln + 2 + (9 + ls + 6))) (max 4 (max (re + 1) (max rn (rs + 3))))
      (fun ρ => Xe ρ + Option.elim (e.eval ρ) (Xn ρ) (fun v => Xs (.cons v ρ))) (Comp.caseOpt e n s) :=
  (genCFHT_caseOpt P e n s hE hN hS hB21).mono fun ρ => by case_cost_mono n s; cases e.eval ρ <;> simp only [Option.elim] <;> pm_omega

private theorem genCFHT_caseSum (e : Expr O Γ (.sum t u)) (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v)
    {ge gl gr le ll lr re rl rr Xe Fl Fr} (hE : GT B ge le re Xe e) (hL : GCF gl ll rl Fl l) (hR : GCF gr lr rr Fr r) (hB24 : 24 ≤ B) :
    GCF (codeCaseSum ge gl gr le ll lr) (le + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6))) (max 4 (max (re + 1) (max (rl + 3) (rr + 3))))
      (fun ρ => B * e.cost + Xe ρ + Sum.elim (fun a => Fl (.cons a ρ)) (fun b => Fr (.cons b ρ)) (e.eval ρ) + B) (Comp.caseSum e l r) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE; obtain ⟨hlL, tL, hbL, okL⟩ := hL; obtain ⟨hlR, tR, hbR, okR⟩ := hR
  refine ⟨fun _ _ _ => by blen [codeCaseSum, hlE, hlL, hlR], fun ρ => tE ρ + (7 + (caseSumArm e tL tR ρ + 2)), fun ρ => by
      have := hbE ρ; dsimp only; unfold caseSumArm
      cases e.eval ρ with | inl a => have := hbL (.cons a ρ); simp only [Sum.elim_inl]; pm_omega | inr b => have := hbR (.cons b ρ); simp only [Sum.elim_inr]; pm_omega,
    fun p offs dst room o hr hblk => ?_⟩
  simp only [codeCaseSum] at hblk; pop_blks hblk => b9, b8, b7, b6, b5, b4, b3, b2, b1
  exact CompOKGHT_caseSum P e l r offs dst room o le ll lr tE tL tR (by pm_omega)
    (okE p offs (dst + 1) (room - 1) o (by pm_omega) hblk) (bc b1 [hlE]) (bs b2 [hlE]) (bc b3 [hlE])
    (okL p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by pm_omega) (bc b4 [hlE])) (bc b5 [hlE, hlL])
    (bs b6 [hlE, hlL]) (bc b7 [hlE, hlL])
    (okR p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by pm_omega) (bc b8 [hlE, hlL])) (bc b9 [hlE, hlL, hlR])

theorem genCHT_caseSum (e : Expr O Γ (.sum t u)) (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v)
    {ge gl gr le ll lr re rl rr Xe Xl Xr} (hE : GT B ge le re Xe e) (hL : GCH B gl ll rl Xl l) (hR : GCH B gr lr rr Xr r) (hB24 : 24 ≤ B) :
    GCH B (codeCaseSum ge gl gr le ll lr) (le + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6))) (max 4 (max (re + 1) (max (rl + 3) (rr + 3))))
      (fun ρ => Xe ρ + Sum.elim (fun a => Xl (.cons a ρ)) (fun b => Xr (.cons b ρ)) (e.eval ρ)) (Comp.caseSum e l r) :=
  (genCFHT_caseSum P e l r hE hL hR hB24).mono fun ρ => by case_cost_mono l r; cases e.eval ρ <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> pm_omega

theorem asmExtOKCAtHT (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode) (hB : 24 ≤ B) :
    ExtOKCAtHT (O := O) P w M enc A B (asmExtCodeC sc qc mc) where
  ite_okF b c d _ _ _ _ _ _ _ _ _ _ _ _ hb hc hd := genCFHT_ite P b c d hb hc hd (by pm_omega)
  caseOpt_okF e n s _ _ _ _ _ _ _ _ _ _ _ _ he hn hs := genCFHT_caseOpt P e n s he hn hs (by pm_omega)
  caseSum_okF e l r _ _ _ _ _ _ _ _ _ _ _ _ he hl hr := genCFHT_caseSum P e l r he hl hr hB

theorem genCHT_prim (e : Expr O Γ d) (cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u) (cm : Comp O I Γ u)
    {gE gP lE rE lP rP XE} {X : Env Γ → Nat} {Y : d.denote → Nat} (hE : GT B gE lE rE XE e)
    (hP : PrimOKCHT P w M enc A gP lP rP cmP Y) (hW : ∀ ρ, wireEval (Comp.bind (Comp.ret e) (cmP Γ)) ρ = wireEval cm ρ)
    (hfit : ∀ ρ, EnvFitsW w enc ρ → cFW cm ρ → cFW (Comp.bind (Comp.ret e) (cmP Γ)) ρ)
    (hX : ∀ ρ, B * e.cost + XE ρ + Y (e.eval ρ) + 6 ≤ B * cm.cost + X ρ) :
    GCH B (codePrim gE lE gP) (lE + lP + 6) (max 3 (max (rE + 1) (rP + 2))) X cm := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE; obtain ⟨hlP, hPΓ⟩ := hP; obtain ⟨tP, hbP, okP⟩ := hPΓ Γ
  refine ⟨fun _ _ _ => by blen [codePrim, hlE, hlP], fun ρ => tE ρ + tP (.cons (e.eval ρ) ρ) + 6,
    fun ρ => by have := hbE ρ; have := hbP (e.eval ρ) ρ; have := hX ρ; dsimp only; pm_omega, fun p offs dst room o hr hblk => ?_⟩
  simp only [codePrim] at hblk; pop_blks hblk => b2, b1
  exact CompOKGHT.congr (CompOKGHT_bind P (Comp.ret e) (cmP Γ) offs dst room o lE lP tE tP
    (fun ρ => tP (.cons (e.eval ρ) ρ)) (by pm_omega) (fun _ _ hx => by rw [eq_of_mem_gsupp_ret hx])
    (CompOKGHT_ret P e (okE p offs (dst + 1) (room - 1) o (by pm_omega) hblk))
    (okP p ((dst + 1) :: offs) (dst + 2) (room - 2) (o + lE) (by pm_omega) (bc b1 [hlE])) (bc b2 [hlE, hlP])) hW hfit

@[expose] def SampOKHT (B : Nat) (gS : I.smp.Samp → Gen) (lS rS : I.smp.Samp → Nat)
    (XS : (s : I.smp.Samp) → (I.smp.sDom s).denote → Nat) : Prop :=
  ∀ s, PrimOKCHT (O := O) P w M enc A (gS s) (lS s) (rS s) (fun _ => Comp.sample s (.var .zero))
    (fun x => B * I.smp.sCost s + XS s x)
@[expose] def SampCodeOKHT (B : Nat) (sc : SampCode I) : Prop :=
  SampOKHT (O := O) P (w := w) (M := M) (enc := enc) (A := A) B sc.gS sc.lS sc.rS sc.XS

private theorem prim_var0 (e : Expr O Γ d) (cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u) (cm : Comp O I Γ u)
    {ge le re Xe gP lP rP cP} {XP : d.denote → Nat} (hE : GT B ge le re Xe e)
    (hP : PrimOKCHT P w M enc A gP lP rP cmP (fun x => B * cP + XP x))
    (hW : ∀ ρ, wireEval (Comp.bind (Comp.ret e) (cmP Γ)) ρ = wireEval cm ρ)
    (hfit : ∀ ρ, cFW cm ρ → exprFitsW w enc e ρ ∧ cFW (cmP Γ) (.cons (e.eval ρ) ρ)) (hcost : cm.cost = e.cost + cP) :
    GCH B (codePrim ge le gP) (le + lP + 6) (max 3 (max (re + 1) (rP + 2))) (fun ρ => Xe ρ + (XP (e.eval ρ) + 6)) cm :=
  genCHT_prim P e cmP cm hE hP hW
    (fun ρ he hc => let ⟨hx, hs⟩ := hfit ρ hc
      ⟨hx, fun _ h => by obtain rfl := eq_of_mem_gsupp_ret h; exact ⟨exprFitsW_val w enc e ρ he hx, hs⟩⟩)
    (fun _ => by rw [hcost, Nat.mul_add]; pm_omega)

theorem genCHT_sample (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s)) {ge le re Xe gS lS rS XS}
    (hS : SampOKHT (O := O) P (w := w) (M := M) (enc := enc) (A := A) B gS lS rS XS) (hE : GT B ge le re Xe e) :
    GCH B (codePrim ge le (gS s)) (le + lS s + 6) (max 3 (max (re + 1) (rS s + 2)))
      (fun ρ => Xe ρ + (XS s (e.eval ρ) + 6)) (Comp.sample s e) :=
  prim_var0 P e (fun _ => Comp.sample s (.var .zero)) _ hE (hS s)
    (fun _ => by simp [wireEval, Expr.eval, Env.get]) (fun _ ⟨hx, hs⟩ => ⟨hx, trivial, hs⟩) rfl

theorem genCHT_query_on {U : I.Tag → Prop} {qc : QueryCode I} (g : I.Tag) (e : Expr O Γ (I.dom g)) {ge le re Xe}
    (hQ : QueryCodeOKOnHT (O := O) P w M enc A B U qc) (hg : U g) (hE : GT B ge le re Xe e) :
    GCH B (codePrim ge le (qc.gQ g)) (le + qc.lQ g + 6) (max 3 (max (re + 1) (qc.rQ g + 2)))
      (fun ρ => Xe ρ + (qc.XQ g (e.eval ρ) + 6)) (Comp.query g e) :=
  prim_var0 P e (fun _ => Comp.query g (.var .zero)) _ hE (hQ g hg) (fun _ => rfl) (fun _ ⟨hx, hs⟩ => ⟨hx, trivial, hs⟩) rfl

theorem genCHT_iter (n : Nat) (e : Expr O Γ t) (body : Comp O I (t :: Γ) t) {ge gb le re lb rb Xe Xb} (Y : Env Γ → Nat)
    (hE : GT B ge le re Xe e) (hB : GCH B gb lb rb Xb body)
    (hY : ∀ ρ, ∀ k < n, ∀ a ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)), Xb (.cons a ρ) ≤ Y ρ)
    (hB17 : 17 ≤ B) :
    GCH B (codeIter n ge le gb lb) (le + lb + 28) (max 3 (max (re + 1) (rb + 3)))
      (fun ρ => Xe ρ + n * Y ρ) (Comp.iter n e body) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE; obtain ⟨hlB, tb, hbB, okB⟩ := hB; let tK ρ := B * body.cost + Y ρ
  refine ⟨fun _ _ _ => by blen [codeIter, hlE, hlB], fun ρ => tE ρ + n * (tK ρ + 17) + 12, fun ρ => by
      have := hbE ρ; have := lin_cost_le (n := n) (c := body.cost) (Y := Y ρ) hB17
      have : B * (Comp.iter n e body).cost = B * e.cost + n * (B * body.cost + B) + B := by simp only [Comp.cost]; ring
      dsimp only [tK] at *; pm_omega, fun p offs dst room o hr hblk => ?_⟩
  simp only [codeIter] at hblk; pop_blks hblk => b6, b5, b4, b3, b2, b1
  have htk : ∀ ρ, ∀ j < n, ∀ a ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)), tb (.cons a ρ) ≤ tK ρ :=
    fun ρ j hj a ha => by have := hbB (.cons a ρ); have := hY ρ j hj a ha; dsimp only [tK] at *; pm_omega
  let oL := o + (le + 5)
  have hEo := okE p offs (dst + 1) (room - 1) o (by pm_omega) hblk
  have hi := bcA (o + le) b1 [hlE]; have hbr := bsA oL b2 [hlE]
  have hBo := okB p ((dst + 1) :: offs) (dst + 3) (room - 3) (oL + 1) (by pm_omega) (bc b3 [hlE])
  have hst := bcA (oL + 1 + lb) b4 [hlE, hlB]; have hj := bsA (oL + (lb + 15) + 1) b5 [hlE, hlB]
  have hf := bcA (oL + (lb + 15 + 2)) b6 [hlE, hlB]
  refine ⟨CompIter.CompOKG_iter n e body offs dst room o le lb tE tb tK (by pm_omega) htk hEo.1 hi hbr hBo.1 hst hj hf, ?_⟩
  intro ρ hb Td c0 res ⟨hpc0, hP0, hfit0⟩ hres; dsimp only at hP0
  set Ttot := tE ρ + n * (tK ρ + 17) + 12; set B0 := rhp c0 + Ttot
  obtain ⟨gE, hgE⟩ := hEo.1 ρ hb (spec := wireSpec I); choose Fb hB' using fun s : t.denote => hBo.1 (.cons s ρ) hb
  obtain ⟨hn, hfe, hfb⟩ := CompIter.fits_iter.1 hfit0; let fsem a := wireEval body (.cons a ρ)
  let II := IterInv w enc A fsem (e.eval ρ) n hb dst room (tE ρ) (tK ρ + 17) c0
  have hPe := pre_shift hP0 (by pm_omega) (by pm_omega : tE ρ ≤ Ttot)
  obtain ⟨⟨-, -, -, hdE⟩, -⟩ := hgE.post c0 ⟨hpc0, hPe, hfe⟩ (gE c0) (by simp)
  have hw := framePre_win_lt_hp hP0 (j := 2) (by pm_omega)
  obtain ⟨hInSafe, hInInv⟩ := iter_init (A := A) fsem (X := tK ρ + 17) (by pm_omega) (by pm_omega) hn hP0 hdE
  have hPre := ptSimp (iterInit n dst) (iterInit_length ..) rfl
    (pt1 (P := P) (B0 := B0) hgE (hEo.2 ρ hb (spec := wireSpec I)) ⟨hPe, hfe⟩ (by pm_omega)) hi hInSafe
    (by have := hdE.1; exact iterInit_instrsTouchedBelow n dst (by pm_omega))
  exact pre_loop_fin_ht (Inv := II) (s0 := fun _ => e.eval ρ) (tB := fun _ => tK ρ + 15) (FB := iterRound dst Fb)
    (B0 := B0) (by pm_omega) hPre hbr hj (fun _ _ _ _ => IterInv.data)
    (fun _ _ ⟨_, _, h2, h3, _⟩ => by simp [condHolds, h2, h3]) (fun _ _ _ ⟨_, _, h2, h3, _⟩ => by simp [condHolds, h2, h3])
    (CompIter.iterRound_JSpec n e body offs dst room o le lb tE tb tK (by pm_omega) htk hst ρ hb c0 hP0 hfit0 hB')
    (fun k s => by
      obtain ⟨_, -, hJb⟩ := hBo.1 (.cons s ρ) hb
      simpa [Nat.zero_add] using round_body_ht (lPre := 0) (lB := lb) (lPost := 15)
        (Pre := fun c => II (k + 1) s c ∧ condHolds c (.eq r2 r3) = false) (PrePost := fun c2 => rfp c2 = rfp c0)
        [] (copyFin (dst + 3) (dst + 1) ++ iterDec dst) rfl (by simp) rfl rfl (fun _ hi => by cases hi) (by simpa using hst)
        ((Nat.add_zero _).symm ▸ hJb) ((Nat.add_zero _).symm ▸ hBo.2 (.cons s ρ) hb)
        (fun c ⟨hI, _⟩ => by
          obtain ⟨hk, hs, -, -, -, -, hm⟩ := id hI; obtain ⟨hvs, hcs⟩ := hfb (n - (k + 1)) (by pm_omega) s hs
          have := htk ρ _ (by pm_omega) s hs; have := CompIter.mul_sub_succ n k (tK ρ + 17) hk
          have := CompIter.mul_sub_le n k (tK ρ + 17); have := hm.2.2.1
          exact ⟨trivial, trivial, ⟨CompIter.iter_bodyPre (X := tK ρ + 17) (by pm_omega) (by pm_omega) (by pm_omega) hP0 hI hvs, hcs⟩,
            by simp only [execs]; pm_omega, fun _ _ hq => hq.1.1.trans hm.1⟩)
        (fun c2 hfp2 => by
          have := copyFin_fp (dst + 3) (dst + 1) c2
          exact (instrsTouchedBelow_append ..).2
            ⟨copyFin_instrsTouchedBelow (dst + 3) (dst + 1) (by pm_omega) (by pm_omega), iterDec_instrsTouchedBelow dst (by pm_omega)⟩))
    hf ⟨by pm_omega, by pm_omega⟩ (fun _ _ _ hI0 => hI0.2.2.2.2.2.2.1) hInInv hpc0 hres

theorem genCHT_foldM (K : Nat) (l : Expr O Γ (.list t)) (z : Expr O Γ u) (f : Comp O I (t :: u :: Γ) u)
    {gl gz gf ll rl lz rz lf rf Xl Xz Xf} (Y : Env Γ → Nat) (hL : GT B gl ll rl Xl l) (hZ : GT B gz lz rz Xz z)
    (hF : GCH B gf lf rf Xf f)
    (hY : ∀ ρ, ∀ k < K, ∀ x ∈ (l.eval ρ).take K,
      ∀ acc ∈ gsupp I A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take k)),
      Xf (.cons x (.cons acc ρ)) ≤ Y ρ) (hB26 : 26 ≤ B) :
    GCH B (codeFoldM K gl ll gz lz gf lf) (foldMLen K ll lz lf) (foldMReq K rl rz rf)
      (fun ρ => Xl ρ + Xz ρ + K * Y ρ) (Comp.foldM K l z f) := by
  obtain ⟨hlL, tL, hbL, okL⟩ := hL; obtain ⟨hlZ, tZ, hbZ, okZ⟩ := hZ
  obtain ⟨hlF, tf, hbF, okF⟩ := hF; let tK ρ := B * f.cost + Y ρ
  refine ⟨fun _ _ _ => by blen [codeFoldM, foldMLen, hlL, hlZ, hlF],
    fun ρ => tL ρ + tZ ρ + ((l.eval ρ).take K).length * (tK ρ + 26) + 22, fun ρ => by
      have := hbL ρ; have := hbZ ρ; have := lin_cost_le (n := K) (c := f.cost) (Y := Y ρ) hB26
      have := Nat.mul_le_mul_right (tK ρ + 26) (show ((l.eval ρ).take K).length ≤ K by rw [List.length_take]; pm_omega)
      have : B * (Comp.foldM K l z f).cost = B * l.cost + B * z.cost + K * (B * f.cost + B) + B := by simp only [Comp.cost]; ring
      dsimp only [tK] at *; pm_omega, fun p offs dst room o hr hblk => ?_⟩
  simp only [codeFoldM, foldMReq] at hr hblk; pop_blks hblk => b8, b7, b6, b5, b4, b3, b2, b1
  have htk : ∀ ρ, ∀ j < K, ∀ x ∈ (l.eval ρ).take K,
      ∀ acc ∈ gsupp I A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take j)),
      tf (.cons x (.cons acc ρ)) ≤ tK ρ :=
    fun ρ j hj x hx acc hacc => by have := hbF (.cons x (.cons acc ρ)); have := hY ρ j hj x hx acc hacc; dsimp only [tK] at *; pm_omega
  let oL := o + (ll + lz + 15)
  have hLo := okL p offs (dst + 1) (room - 1) o (by pm_omega) hblk
  have hZo := okZ p offs (dst + 2) (room - 2) (o + ll) (by pm_omega) (bc b1 [hlL])
  have hi := bcA (o + (ll + lz)) b2 [hlL, hlZ]; have hbr := bsA oL b3 [hlL, hlZ]; have hp := bcA (oL + 1) b4 [hlL, hlZ]
  have hFo := okF p ((dst + 4) :: (dst + 2) :: offs) (dst + 5) (room - 5) (oL + 12) (by pm_omega) (bc b5 [hlL, hlZ])
  have hst := bcA (oL + 12 + lf) b6 [hlL, hlZ, hlF]; have hj := bsA (oL + (11 + lf + 13) + 1) b7 [hlL, hlZ, hlF]
  have hf := bcA (oL + (11 + lf + 13 + 2)) b8 [hlL, hlZ, hlF]
  refine ⟨by simpa only [foldMLen] using (CompFoldM.CompOKG_foldM K l z f offs dst room o ll lz lf tL tZ tf tK
    (by pm_omega) htk hLo.1 hZo.1 hi hbr hp hFo.1 hst hj hf), ?_⟩
  intro ρ hb Td c0 res ⟨hpc0, hP0, hfit0⟩ hres; dsimp only at hP0
  set L := (l.eval ρ).take K; set Ttot := tL ρ + tZ ρ + L.length * (tK ρ + 26) + 22; set B0 := rhp c0 + Ttot
  obtain ⟨gL, hgL⟩ := hLo.1 ρ hb (spec := wireSpec I); obtain ⟨gZ, hgZ⟩ := hZo.1 ρ hb (spec := wireSpec I)
  choose Fb hF' using fun (x : t.denote) (acc : u.denote) => hFo.1 (.cons x (.cons acc ρ)) hb
  obtain ⟨hK_fit, hfl, hfz, -⟩ := CompFoldM.fits_foldM.1 hfit0; let fsem x acc := wireEval f (.cons x (.cons acc ρ))
  let FI := FoldInv w enc A fsem L (z.eval ρ) hb dst room (tL ρ + tZ ρ) (tK ρ + 26) c0
  have hPl := pre_shift hP0 (by pm_omega) (by pm_omega : tL ρ ≤ Ttot)
  obtain ⟨⟨hpc1, -, -, hdL⟩, -⟩ := hgL.post c0 ⟨hpc0, hPl, hfl⟩ (gL c0) (by simp)
  have hPz := CompFoldM.fold_pre_z (tZ := tZ ρ) (by pm_omega) (by pm_omega) hP0 hdL
  obtain ⟨⟨-, -, -, hdZ⟩, -⟩ := hgZ.post (gL c0) ⟨hpc1, hPz, hfz⟩ (gZ (gL c0)) (by simp)
  have hw := framePre_win_lt_hp hP0 (j := 5) (by pm_omega)
  obtain ⟨hInSafe, hInInv⟩ := CompFoldM.fold_init (A := A) fsem (X := tK ρ + 26) (by pm_omega) hK_fit (by simp only [Ttot, L]; pm_omega) hP0 hdL hdZ
  have hPre := ptSimp (listLoopInit K (dst + 1) (dst + 3)) (listLoopInit_length ..) rfl
    (ptSeq (pt1 (P := P) (B0 := B0) hgL (hLo.2 ρ hb (spec := wireSpec I)) ⟨hPl, hfl⟩ (by pm_omega))
      (pt1 (P := P) (B0 := B0) hgZ (hZo.2 ρ hb (spec := wireSpec I)) ⟨hPz, hfz⟩ (by have := hdL.2.2.1; pm_omega))) hi hInSafe
    (by have := (repr_keep (j := dst + 1) (by pm_omega) hPz.2.2.2.1 hPz.2.2.2.2.1 (Mid.ofDisc hdZ) (disc_repr hdL)).2.2.1
        have := hdZ.1.trans hdL.1; have := hdL.2.2.1; have := hdZ.2.2.1
        exact listLoopInit_tch K (dst + 1) (dst + 3) (by pm_omega) (by pm_omega) (by pm_omega))
  exact pre_loop_fin_ht (lPre := ll + lz + 15) (lb := 11 + lf + 13) (Inv := FI) (s0 := fun _ => (z.eval ρ, L))
    (tB := fun _ => 11 + (tK ρ + 13)) (FB := CompFoldM.foldRound dst Fb) (B0 := B0) (by simp only [foldMLen]; pm_omega)
    hPre hbr hj (fun _ _ _ _ => FoldInv.data)
    (fun _ _ ⟨_, _, _, h2, h3, _⟩ => by simp [condHolds, h2, h3]) (fun _ _ _ ⟨_, _, _, h2, h3, _⟩ => by simp [condHolds, h2, h3])
    (CompFoldM.foldRound_JSpec K l z f offs dst room o ll lz lf tL tZ tf tK (by pm_omega) htk hp hst ρ hb c0 hP0 hfit0 hF')
    (fun k s => by
      rcases s with ⟨acc, _ | ⟨x, xs'⟩⟩
      · intro _ _ _ ⟨_, hI, _⟩ _; exact (drop_ne_nil hI.1 hI.2.1.symm).elim
      · obtain ⟨_, -, hJb⟩ := hFo.1 (.cons x (.cons acc ρ)) hb; have h12 : (oL + 1) + 11 = oL + 12 := by pm_omega
        exact round_body_ht (lPre := 11) (lB := lf) (lPost := 13)
          (Pre := fun c => FI (k + 1) (acc, x :: xs') c ∧ condHolds c (.eq r2 r3) = false) (PrePost := fun c2 => rfp c2 = rfp c0)
          (stepCursor (dst + 1) (dst + 4)) (copyFin (dst + 5) (dst + 2) ++ cntDec (dst + 3)) (stepCursor_length ..) (by simp)
          rfl rfl hp (by simpa [h12] using hst) (by simpa [h12] using hJb) (by simpa [h12] using hFo.2 (.cons x (.cons acc ρ)) hb)
          (fun c ⟨hI, _⟩ => by
            obtain ⟨hvx, hvacc, hcf, htf⟩ := CompFoldM.fold_bodyFits htk hP0 hfit0 hI
            obtain ⟨hsafe, hPb, hm1, -, -⟩ := CompFoldM.fold_pre_body (by pm_omega) (by pm_omega) (by pm_omega) hP0 hI hvx hvacc
              (tf_val := tf (.cons x (.cons acc ρ)))
            obtain ⟨hk, -, -, -, -, -, hchain, -, hm⟩ := id hI
            have := CompIter.mul_sub_succ L.length k (tK ρ + 26) hk; have := CompIter.mul_sub_le L.length k (tK ρ + 26)
            obtain ⟨_, hqhp, _, _⟩ := ChainAt.uncons w enc hchain; have := hm.1; have := hm.2.2.1; have := hm1.2.2.1
            exact ⟨hsafe, stepCursor_tch (dst + 1) (dst + 4) (by pm_omega) (by pm_omega) (by pm_omega), ⟨hPb, hcf⟩, by pm_omega,
              fun _ _ hq => hq.1.1.trans hm1.1⟩)
          (fun c2 hfp2 => by
            have := copyFin_fp (dst + 5) (dst + 2) c2
            exact (instrsTouchedBelow_append ..).2
              ⟨copyFin_instrsTouchedBelow (dst + 5) (dst + 2) (by pm_omega) (by pm_omega), cntDec_tch (dst + 3) (by pm_omega)⟩))
    hf ⟨by pm_omega, by pm_omega⟩ (fun _ _ _ hI0 => hI0.2.2.2.2.2.2.2.2.1) hInInv hpc0 hres

theorem genCHT_mapM (K : Nat) (l : Expr O Γ (.list t)) (f : Comp O I (t :: Γ) u) {gl gf ll rl lf rf Xl Xf}
    (hL : GT B gl ll rl Xl l) (hF : GCH B gf lf rf Xf f) (hB35 : 35 ≤ B) :
    GCH B (codeMapM K gl ll gf lf) (mapMLen K ll lf) (mapMReq K rl rf)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xf (.cons x ρ))) (Comp.mapM K l f) := by
  obtain ⟨hlL, tl, hbL, okL⟩ := hL; obtain ⟨hlF, tf, hbF, okF⟩ := hF
  refine ⟨fun _ _ _ => by blen [codeMapM, mapMLen, hlL, hlF],
    fun ρ => tl ρ + 35 * ((l.eval ρ).take K).length + loopX K (l.eval ρ) (fun x => tf (.cons x ρ)) + 35, fun ρ => by
      have := hbL ρ
      have := CompMapM.map_sum_le_add (fun x => tf (.cons x ρ)) (fun x => Xf (.cons x ρ)) (B * f.cost)
        (fun x => hbF (.cons x ρ)) ((l.eval ρ).take K)
      have := Nat.mul_le_mul (show ((l.eval ρ).take K).length ≤ K by rw [List.length_take]; pm_omega)
        (by pm_omega : B * f.cost + 35 ≤ B * f.cost + B)
      have : ((l.eval ρ).take K).length * (B * f.cost + 35) =
        ((l.eval ρ).take K).length * (B * f.cost) + 35 * ((l.eval ρ).take K).length := by ring
      have : B * (Comp.mapM K l f).cost = B * l.cost + K * (B * f.cost + B) + B := by simp only [Comp.cost]; ring
      dsimp only [loopX, Ty.denote] at *; pm_omega, fun p offs dst room o hr hblk => ?_⟩
  simp only [mapMReq, codeMapM] at hr hblk; pop_blks hblk => b8, b7, b6, b5, b4, b3, b2, b1
  let oJ := o + (ll + 15); let lb := (2 + lf) + 14; let oE := oJ + (8 + lb + 2); have hoE : o + (ll + 15) + (lf + 26) = oE := by pm_omega
  have hLo := okL p offs dst room o (by pm_omega) hblk; have hi := bcA (o + ll) b1 [hlL]; have hpu := bcA oJ b2 [hlL]
  have hbr := bsA (oJ + 8) b3 [hlL]; have hp := bcA (oJ + 9) b4 [hlL]
  have hFo := okF p ((dst + 3) :: offs) (dst + 4) (room - 4) (oJ + 11) (by pm_omega) (bc b5 [hlL])
  have hpo := bcA (oJ + 11 + lf) b6 [hlL, hlF]; have hj := bsA (oJ + 9 + (2 + lf + 14)) b7 [hlL, hlF]
  have hex := bcA (oJ + (lf + 26)) b8 [hlL, hlF]
  refine ⟨CompMapM.CompOKG_mapM K l f offs dst room o ll lf tl tf (by pm_omega) hLo.1 hi hpu hbr hp hFo.1 hpo hj hex, ?_⟩
  intro ρ hb Td c0 res ⟨hpc0, hP0, hfit0⟩ hres; dsimp only at hP0
  let L := (l.eval ρ).take K; let n := L.length; let fM x := wireEval f (.cons x ρ); let tfM x := tf (.cons x ρ)
  set Ttot := tl ρ + 35 * n + loopX K (l.eval ρ) tfM + 35; let B0 := rhp c0 + Ttot
  have hTb : tl ρ + (L.map tfM).sum + n * 4 + 4 ≤ Ttot := by simp only [Ttot, n, L, loopX]; pm_omega
  let MP := MapPreJ w enc A fM L tfM hb dst room (tl ρ) c0; let MI := MapInv w enc A fM L tfM hb dst room (tl ρ) c0
  obtain ⟨gL, hgL⟩ := hLo.1 ρ hb (spec := wireSpec I); choose Fb hF' using fun x : t.denote => hFo.1 (.cons x ρ) hb
  obtain ⟨hK_fit, hfl, _⟩ := CompMapM.fits_mapM.1 hfit0; have hPl : FP ρ offs hb dst room (tl ρ) c0 := FramePre.mono_head hP0 (by pm_omega)
  obtain ⟨⟨-, -, -, hdL⟩, -⟩ := hgL.post c0 ⟨hpc0, hPl, hfl⟩ (gL c0) (by simp); have hw := framePre_win_lt_hp hP0 (j := 3) (by pm_omega)
  obtain ⟨hInSafe, hInInv⟩ := CompMapM.mapM_init (A := A) (u := u) fM tfM (by pm_omega) (by pm_omega) hK_fit hP0 hdL
  have hPre := ptSimp (mapMInitPre K dst) (mapMInitPre_length ..) rfl
    (pt1 (P := P) (B0 := B0) hgL (hLo.2 ρ hb (spec := wireSpec I)) ⟨hPl, hfl⟩ (by pm_omega)) hi hInSafe
    (by have := hdL.1; have := (disc_repr hdL).2.2.1; have := hdL.2.2.1; tch_simp [mapMInitPre, B0])
  have hPushB : ∀ k s, BS p oJ 8 (MP k s) (fun c c' => c' = execs mapMPushTail c ∧ MI k s c') 8
      (fun c => pure (some (execs mapMPushTail c))) := fun k s =>
    (mapMPushTail_length ▸ sdet mapMPushTail hpu).mono (fun c h => ⟨h.1, (CompMapM.mapM_push (by pm_omega) (by pm_omega) hP0 h.2).1⟩)
      (fun c _ h hq => ⟨hq.1, hq.2.1, hq.2.1 ▸ (CompMapM.mapM_push (by pm_omega) (by pm_omega) hP0 h.2).2⟩) le_rfl
  have hPushTch : ∀ k s, BT p oJ 8 (MP k s) (fun _ => B0) := fun k s => by
    simpa [mapMPushTail_length] using simple_blockTouched (Pre := MP k s) mapMPushTail hpu rfl fun c _ hPre => by
      obtain ⟨-, -, -, -, -, h11, h12, h13, -, h6, -, -, -, hm⟩ := hPre
      have := CompMapM.mapAlloc_le L tfM (tl ρ) k; have := hm.1; have := hm.2.2.1; tch_simp [mapMPushTail, h6, B0]
  have hBodyTch : ∀ k s, BH p (oJ + 8 + 1) lb (fun c => MI (k + 1) s c ∧ condHolds c (.eq r2 r3) = false) (fun _ => B0) := fun k s => by
    rcases s with ⟨acc, _ | ⟨x, xs⟩⟩
    · intro _ _ _ ⟨_, hI, _⟩ _; exact (drop_ne_nil hI.1 hI.2.2.1.symm).elim
    · obtain ⟨_, -, hJb⟩ := hFo.1 (.cons x ρ) hb
      exact round_body_ht (lPre := 2) (lB := lf) (lPost := 14)
        (Pre := fun c => MI (k + 1) (acc, x :: xs) c ∧ condHolds c (.eq r2 r3) = false)
        (PrePost := fun c2 => rfp c2 = rfp c0 ∧ mm c2 (rfp c2 + dst) + 1 < B0) mapMPre (mapMPostA dst)
        mapMPre_length (mapMPostA_length dst) rfl rfl hp hpo hJb (hFo.2 (.cons x ρ) hb)
        (fun c ⟨hI, _⟩ => by
          obtain ⟨hk, -, -, -, -, -, -, -, -, -, h4, h7, -, hch, -, hm⟩ := id hI
          have := CompMapM.mapAlloc_le L tfM (tl ρ) (k + 1); obtain ⟨_, hqhp, _, _⟩ := ChainAt.uncons w enc hch
          have := hm.1; have := hm.2.2.1
          obtain ⟨hx_eq, _, hFPb, hcfb, hm1, _, _, hch1, _⟩ :=
            CompMapM.mapM_bodyPre (by pm_omega) (by dsimp only [n, L] at hTb; pm_omega) hP0 hfit0 hI
          have hstep := CompMapM.mapAlloc_step L tfM (tl ρ) k hk; rw [← hx_eq] at hstep
          have := CompMapM.mapAlloc_le L tfM (tl ρ) k; have := hm1.2.2.1
          refine ⟨CompMapM.mapMPre_safe c, by tch_simp [mapMPre, B0], ⟨hFPb, hcfb⟩,
            by dsimp only [n, L, tfM, B0, Ttot] at *; pm_omega, fun _ _ hq => by
              obtain ⟨_, hq2, _, _⟩ := ChainAt.uncons w enc (chain_keep w enc (by pm_omega) hFPb.2.2.2.1 hFPb.2.2.2.2.1 (Mid.ofDisc hq.1) hch1)
              have := hq.1.2.2.1; exact ⟨hq.1.1.trans hm1.1, by dsimp only [n, L, tfM, B0, Ttot] at *; pm_omega⟩⟩)
        (fun c2 ⟨hfp2, hq1⟩ => by have := hP0.2.2.2.1; have := hP0.2.2.2.2.1; dsimp only [B0, Ttot] at hq1 ⊢; tch_simp [mapMPostA])
  have hbr' : p[oJ + 8]? = some (.branch (.eq r2 r3) oE) := by simpa only [hoE] using hbr
  have hBodySpec := CompMapM.mapMRound_JSpec K l f offs dst room o ll lf tl tf (by pm_omega) hp hpo ρ hb c0 hP0 hfit0 hF'
  have h0M : ∀ s c, MI 0 s c → condHolds c (.eq r2 r3) = true := fun _ _ ⟨_, _, _, _, _, h2, h3, _⟩ => by simp [condHolds, h2, h3]
  have hLE := behSeq (PreB := fun ce => ∃ se, MI 0 se ce)
    (CompMapM.JSpec_midLoopN (K := n) (s0 := fun _ => ([], L)) hPushB hbr' hj (fun _ _ _ _ => MapPreJ.data)
      (fun _ _ _ _ => MapInv.data) h0M (fun _ _ _ ⟨_, _, _, _, _, h2, h3, _⟩ => by simp [condHolds, h2, h3]) hBodySpec).toBlockSpec
    (blockExitsHaltTouchedWhere_midLoop (P := P) (K := n) (.eq r2 r3) (s0 := fun _ => ([], L)) (B := B0) hPushB hPushTch
      hbr' hj (fun _ _ _ _ => MapPreJ.data) (fun _ _ _ _ => MapInv.data) h0M hBodySpec hBodyTch).toBlockHaltTouchedWhere
    (fun Td' ce res' hpcE ⟨se, hI0⟩ hres' => by
      have hExS := CompMapM.mapM_exit_spec (I := I) (M := M) (A := A) (fM := fM) (p := p) (oE := oE) (acc := se.1) (xs := se.2) (by pm_omega) hTb hP0 (hoE ▸ hex)
      exact (blockExitsHaltTouchedWhere_of_det (P := P) hExS
        (blockTouched_of_det (B := fun _ => B0) hExS fun _ _ hI' => mapM_exit_touched (by pm_omega) hTb hP0 hI')
        (fun _ _ h => h)) Td' ce res' hpcE hI0 hres')
    (fun _ _ _ => le_rfl) fun _ _ _ _ _ _ ⟨se, _, c1, hI0, hc_ex⟩ => by
      subst hc_ex; exact ⟨⟨se, MapInv.data (goto_data c1 oE).symm hI0⟩, le_rfl⟩
  have hAll := (behSeq hPre.1 hPre.2.toBlockHaltTouchedWhere hLE (fun _ _ _ => le_rfl)
    fun c _ _ hc _ _ ⟨hc1, _⟩ => by subst c hc1; exact ⟨hInInv, le_rfl⟩).toBlockHaltTouchedWhere
  rw [show (ll + 15) + ((8 + lb + 2) + 11) = mapMLen K ll lf by simp only [lb, mapMLen]; pm_omega] at hAll
  exact hAll Td c0 res ⟨hpc0, rfl⟩ hres

theorem genCHT_consumeFirstM (K : Nat) (l : Expr O Γ (.list t)) (pComp : Comp O I (t :: Γ) .bool) (mk : Expr O (t :: Γ) t)
    {gl gp gm ll rl lp rp lm rm Xl Xp Xm} (hL : GT B gl ll rl Xl l) (hP : GCH B gp lp rp Xp pComp)
    (hM : GT B gm lm rm Xm mk) (hB35 : 35 ≤ B) :
    GCH B (codeConsumeFirstM K gl ll gp lp gm lm) (consumeFirstMLen K ll lp lm) (consumeFirstMReq K rl rp rm)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ) + Xm (.cons x ρ)))
      (Comp.consumeFirstM K l pComp mk) := by
  obtain ⟨hlL, tL, hbL, okL⟩ := hL; obtain ⟨hlP, tp, hbP, okP⟩ := hP; obtain ⟨hlM, tm, hbM, okM⟩ := hM
  refine ⟨fun _ _ _ => by blen [codeConsumeFirstM, consumeFirstMLen, hlL, hlP, hlM],
    fun ρ => tL ρ + cfmListTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ)) ((l.eval ρ).take K), fun ρ => by
      have := hbL ρ
      have h2 := CompConsumeFirst.cfmListTime_le K (l.eval ρ) (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ))
        (fun u => Xp (.cons u ρ)) (fun u => Xm (.cons u ρ)) B pComp.cost mk.cost hB35 (CompConsumeFirst.expr_cost_pos mk)
        (fun u _ => ⟨hbP (.cons u ρ), hbM (.cons u ρ)⟩)
      have : B * (Comp.consumeFirstM K l pComp mk).cost = B * l.cost + K * (B * (pComp.cost + mk.cost + 1)) + B := by
        simp only [Comp.cost]; ring
      dsimp only [Ty.denote] at h2 ⊢; pm_omega, fun p offs dst room o hr hblk => ?_⟩
  simp only [consumeFirstMReq, codeConsumeFirstM] at hr hblk
  pop_blks hblk => b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1
  have hLo := okL p offs (dst + 1) (room - 1) o (by pm_omega) hblk
  have hi := bcA (o + ll) b1 [hlL]; have hb0 := bsA (o + ll + 15) b2 [hlL]; have hcp := bcA (o + ll + 16) b3 [hlL]
  have hsc := bcA (o + ll + 23) b4 [hlL]
  have hPo := okP p ((dst + 5) :: offs) (dst + 6) (room - 6) (o + ll + 34) (by pm_omega) (bc b5 [hlL])
  have hit := bcA (o + ll + 34 + lp) b6 [hlL, hlP]; have hbF := bsA (o + ll + 38 + lp) b7 [hlL, hlP]
  have hdc := bcA (o + ll + 39 + lp) b8 [hlL, hlP]; have hbB := bsA (o + ll + 46 + lp) b9 [hlL, hlP]
  have hnf := bcA (o + ll + 47 + lp) b10 [hlL, hlP]; have hjn := bsA (o + ll + 64 + lp) b11 [hlL, hlP]
  have hMo := okM p ((dst + 5) :: offs) (dst + 6) (room - 6) (o + ll + 65 + lp) (by pm_omega) (bc b12 [hlL, hlP])
  have hft := bcA (o + ll + 65 + lp + lm) b13 [hlL, hlP, hlM]
  refine ⟨by simpa only [consumeFirstMLen] using (CompConsumeFirst.CompOKG_consumeFirstM K l pComp mk offs dst room
    o ll lp lm tL tp tm (by pm_omega) hLo.1 hi hb0 hcp hsc hPo.1 hit hbF hdc hbB hnf hjn hMo.1 hft), ?_⟩
  intro ρ hb Td_run c0 res ⟨hpc0, hP0, hfit0⟩ hres; dsimp only at hP0; simp only [consumeFirstMLen] at hres
  let oL := o + ll + 23; let oF := o + ll + 65 + lp; let oE := o + (ll + lp + lm + 104)
  let Td := tL ρ + cfmListTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ)) ((l.eval ρ).take K); let B0 := rhp c0 + Td
  obtain ⟨gL, hgL⟩ := hLo.1 ρ hb (spec := wireSpec I); choose Fp hP' using fun u : t.denote => hPo.1 (.cons u ρ) hb
  choose gM hgM using fun u : t.denote => hMo.1 (.cons u ρ) hb (spec := wireSpec I)
  obtain ⟨hK_fit, hfl, _⟩ := id hfit0; have hw := framePre_win_lt_hp hP0 (j := 6) (by pm_omega)
  have hL_pos : 34 ≤ cfmListTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ)) ((l.eval ρ).take K) := by
    rcases (l.eval ρ).take K with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp only [cfmListTime, cfmSearchTime] <;> pm_omega
  have hSrch : ∀ (xs pref : List t.denote) (y : t.denote) (s : Nat) (c : Cfg) (resS : HOE), c.pc = oL →
      CfmSearchInv (w := w) (enc := enc) (A := A) pComp mk tp tm ρ offs hb dst room s Td pref y xs c0 c →
      some resS ∈ SW (rH p oL oE Td_run c) → ExRes oE B0 c resS := by
    intro xs; induction hn : xs.length using Nat.strong_induction_on generalizing xs with
    | _ n ih =>
      intro pref y s c resS hpc hInv hresS; obtain ⟨_, hm, hs, hfitL, hs2, hs4, hcL, hc_cur, hall⟩ := id hInv
      have hmx1 : tp (.cons y ρ) + 16 + (tm (.cons y ρ) + 30 + 10 * pref.length) ≤
          cfmSearchTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ)) pref.length y xs := by
        cases xs <;> simp only [cfmSearchTime] <;> pm_omega
      obtain ⟨hvy, hcpy, hmky⟩ := hall y (List.mem_cons_self ..); obtain ⟨_, hqhp, _, _⟩ := ChainAt.uncons w enc hc_cur
      refine sim_step (stepCursor (dst + 3) (dst + 5)) hsc (stepCursor_length ..) rfl ⟨le_rfl, by pm_omega⟩ hpc
        (stepCursor_tch (dst + 3) (dst + 5) (by rw [hm.1]; pm_omega) (by rw [hm.1]; pm_omega) (by have := hm.2.2.1; pm_omega))
        hresS fun hpc1 hres1 => ?_
      set c1 := execs (stepCursor (dst + 3) (dst + 5)) c; obtain ⟨_, hPreP, _⟩ := CompConsumeFirst.cfm_stepPre (by pm_omega) hpc hInv
      obtain ⟨_, hm1, hry1, hcxs1, hfp1, hhp1, hag1, hoth1⟩ :=
        CompListLoop.stepCursor_chain (curSlot := dst + 3) (elemSlot := dst + 5) (T := Td)
          (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega) hP0 hm hc_cur
      refine js_step (hP' y).2 (hPo.2 (.cons y ρ) hb) ⟨by pm_omega, by pm_omega⟩ (by pm_omega) ⟨hPreP, hcpy⟩
        (by rw [hhp1]; have := hm.2.2.1; pm_omega) hres1 fun b cp ho' hp_pc ⟨hdP, _⟩ hcontP => ?_
      have hmP := Mid.ofDisc hdP; have hmCP := hm1.trans (hmP.widen (dst := dst) (room := room) (by pm_omega) (by pm_omega))
      refine sim_step (iteHead (dst + 5)) hit (iteHead_length ..) rfl ⟨by pm_omega, by pm_omega⟩ hp_pc
        (iteHead_instrsTouchedBelow (dst + 5) (by rw [hmCP.1, show (dst + 5) + 1 = dst + 6 by pm_omega]; pm_omega))
        hcontP fun hpc2 hres2 => ?_
      set c2 := execs (iteHead (dst + 5)) cp; obtain ⟨im, ifp, ihp, ir2, ir3⟩ := iteHead_facts (dst + 5) cp
      have hcnd : condHolds c2 (.lt r3 r2) = b := by
        have h6 : mm cp (rfp cp + ((dst + 5) + 1)) = if b then 1 else 0 := by rw [show (dst + 5) + 1 = dst + 6 by pm_omega]; exact disc_repr hdP
        simp only [c2, condHolds, ir2, ir3, h6]; cases b <;> decide
      have hres2' := branch_elim (by simp only [InR]; pm_omega) ((show c2.pc = o + ll + 38 + lp by pm_omega) ▸ hbF) hres2
      rw [hcnd] at hres2'; have hm2 : Mid dst room (s + tp (.cons y ρ)) c0 c2 := mid_congr hmCP ifp ihp im
      obtain ⟨-, -, -, hw1, hbh1, -, -⟩ := hPreP
      have hsk : ∀ k < 6, k ≠ 3 → k ≠ 5 → mm c2 (rfp c2 + (dst + k)) = mm c (rfp c + (dst + k)) := fun k hk h3 h5 => by
        rw [im, ifp, hmP.1, hmP.2.2.2 _ (by rw [hfp1, hhp1, hm.1]; have := hm.2.1; pm_omega) (Or.inl (by pm_omega)), hfp1, hoth1 _ (by pm_omega) (by pm_omega)]
      have hs4_2 : mm c2 (rfp c2 + (dst + 4)) = (y :: xs).length := (hsk 4 (by pm_omega) (by pm_omega) (by pm_omega)).trans hs4
      cases b with
      | true =>
        simp only [↓reduceIte] at hres2'; set c3 := goto c2 oF
        have hPreM := CompConsumeFirst.child_framePre (by pm_omega) (by pm_omega) hP0 hm2
          (by rw [im, ifp, ihp]; exact repr_keep (j := dst + 5) (by pm_omega) hw1 hbh1 hmP hry1) hvy (head := tm (.cons y ρ))
        refine (det_step (lo := oL) (hi := oE) (c := c3) (hgM y) (hMo.2 (.cons y ρ) hb (spec := wireSpec I))
          ⟨by pm_omega, by pm_omega⟩ rfl ⟨hPreM, hmky⟩ (by dsimp only [c3, goto_data]; have := hm2.2.2.1; pm_omega)
          hres2' fun hm_pc ⟨_, _, hdM⟩ hcontM => ?_).imp id tGL.1
        have hmD := Mid.ofDisc hdM; have hm4 := hm2.trans (hmD.widen (by pm_omega) (by pm_omega))
        have hms : ∀ k < 6, mm (gM y c3) (rfp (gM y c3) + (dst + k)) = mm c2 (rfp c2 + (dst + k)) := fun k hk => by
          rw [hmD.1, hmD.2.2.2 _ (by dsimp only [c3, goto_data]; have := hm2.1; have := hm2.2.1; pm_omega) (Or.inl (by pm_omega))]; rfl
        have hck : ∀ {cs xs'}, cs < dst + 6 → ChainAt w enc hb (rhp c1) (mm c1) t xs' (mm c1 (rfp c1 + cs)) →
            ChainAt w enc hb (rhp (gM y c3)) (mm (gM y c3)) t xs' (mm (gM y c3) (rfp (gM y c3) + cs)) := fun hcs hch =>
          chain_keep w enc hcs hPreM.2.2.2.1 hPreM.2.2.2.2.1 hmD (by rw [im, ifp, ihp]; exact chain_keep w enc hcs hw1 hbh1 hmP hch)
        have hcL1 : ChainAt w enc hb (rhp c1) (mm c1) t (pref ++ (y :: xs)) (mm c1 (rfp c1 + (dst + 1))) := by
          rw [hfp1, hhp1, hoth1 _ (by pm_omega) (by pm_omega)]; exact ChainAt.stable w enc hag1 hcL
        have hFTSpec := CompConsumeFirst.foundTail_spec (w := w) (enc := enc) (spec := wireSpec I) (M := M) (ρ := ρ) (offs := offs)
          (hb := hb) (room := room) (s := s + tp (.cons y ρ) + tm (.cons y ρ)) (T := Td) (pref := pref) (xs := xs) (x := y) (y := mk.eval (.cons y ρ))
          (c₀ := c0) (by pm_omega) hft
        exact det_step hFTSpec (blockTouched_of_det hFTSpec fun _ _ h => foundTailG_touchedBelow (by pm_omega) le_rfl h)
          ⟨by pm_omega, by pm_omega⟩ hm_pc
          ⟨hP0, hm4, by pm_omega, hfitL, (hms 2 (by pm_omega)).trans ((hsk 2 (by pm_omega) (by pm_omega) (by pm_omega)).trans hs2),
            (hms 4 (by pm_omega)).trans hs4_2, hck (by pm_omega) hcL1, hck (by pm_omega) hcxs1, disc_repr hdM⟩
          le_rfl hcontM fun hft_pc _ hcontFt => out_exits (by pm_omega) (TouchedBelow.refl B0 _) hcontFt
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hres2'
        rw [show c2.pc + 1 = o + ll + 39 + lp by pm_omega] at hres2'; set c3p := goto c2 (o + ll + 39 + lp)
        refine (sim_step (c := c3p) (cntDec (dst + 4)) hdc (cntDec_length ..) rfl ⟨by pm_omega, by pm_omega⟩ rfl
          (cntDec_tch (dst + 4) (by change rfp c2 + (dst + 4) < B0; rw [hm2.1]; pm_omega)) hres2' fun hpc3 hres3 => ?_).imp id tGL.1
        set c3 := execs (cntDec (dst + 4)) c3p; obtain ⟨_, dfp, dhp, dr2, dr3⟩ := CompListLoop.cntDec_facts (dst + 4) c3p
        have hres3' := branch_elim (by simp only [InR]; pm_omega) ((show c3.pc = o + ll + 46 + lp by pm_omega) ▸ hbB) hres3
        have hcndB : condHolds c3 (.lt r3 r2) = decide (0 < xs.length) := by
          have : mm c3p (rfp c3p + (dst + 4)) - 1 = xs.length := by change mm c2 (rfp c2 + (dst + 4)) - 1 = xs.length; rw [hs4_2]; simp
          simp [c3, condHolds, dr2, dr3, this]
        cases xs with
        | nil =>
          simp only [cfmSearchTime] at hs; simp [hcndB] at hres3'; rw [show c3.pc + 1 = o + ll + 47 + lp by pm_omega] at hres3'
          exact cfmNf_done hnf (by convert hjn using 2; pm_omega) ⟨by pm_omega, by pm_omega⟩
            (by rw [dfp]; change rfp c2 + (dst + 2) < B0; rw [hm2.1]; pm_omega)
            (by rw [dhp]; change rhp c2 + 3 < B0; have := hm2.2.2.1; pm_omega) hres3'
        | cons z zs =>
          simp [hcndB] at hres3'
          have hNext := CompConsumeFirst.cfm_falseNext (by pm_omega)
            (fun u => by rw [show oL + 11 = o + ll + 34 by pm_omega]; exact (hP' u).2) hpc hInv ho'
          exact (ih zs.length (by simp [← hn]) zs rfl (pref ++ [y]) z (s + tp (.cons y ρ)) (goto c3 oL) resS hNext.1 hNext.2 hres3').imp id tGL.1
  change TB B0 c0 (outCfg res)
  refine (det_step hgL (hLo.2 ρ hb (spec := wireSpec I)) ⟨le_rfl, by pm_omega⟩ hpc0
    ⟨pre_shift hP0 (by pm_omega) (by pm_omega : tL ρ ≤ Td), hfl⟩ (by pm_omega) hres fun hl_pc ⟨_, _, hdL⟩ hcontL => ?_).2
  have hmL := (Mid.ofDisc hdL).widen (dst := dst) (room := room) (by pm_omega) (by pm_omega); have hrL := disc_repr hdL
  obtain ⟨_, hmI, _, _, hr2I, hr3I, hfpI, _, _, _⟩ :=
    CompListLoop.listLoopInit_chain (curSlot := dst + 1) (cntSlot := dst + 2) (T := Td)
      hK_fit (by pm_omega : tL ρ ≤ Td) (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega) (by pm_omega) hP0 hmL hrL
  refine sim_step (listLoopInit K (dst + 1) (dst + 2)) hi (listLoopInit_length ..) rfl ⟨by pm_omega, by pm_omega⟩ hl_pc
    (listLoopInit_tch K (dst + 1) (dst + 2) (by rw [hmL.1]; pm_omega) (by rw [hmL.1]; pm_omega)
      (by have := hrL.2.2.1; have := hmL.2.2.1; pm_omega)) hcontL fun hpcI hresI => ?_
  set cI := execs (listLoopInit K (dst + 1) (dst + 2)) (gL c0)
  have hresI' := branch_elim (by simp only [InR]; pm_omega) ((show cI.pc = o + ll + 15 by pm_omega) ▸ hb0) hresI
  cases hLk : (l.eval ρ).take K with
  | nil =>
    have hcnd0 : condHolds cI (.eq r2 r3) = true := by simp [cI, condHolds, hr2I, hr3I, hLk]
    simp only [hcnd0, ↓reduceIte] at hresI'
    exact cfmNf_done hnf (by convert hjn using 2; pm_omega) ⟨by pm_omega, by pm_omega⟩ (by rw [hmI.1]; pm_omega) (by have := hmI.2.2.1; pm_omega) hresI'
  | cons y xs =>
    have hcnd0 : condHolds cI (.eq r2 r3) = false := by simp [cI, condHolds, hr2I, hr3I, hLk]
    simp only [hcnd0, Bool.false_eq_true, ↓reduceIte] at hresI'
    rw [show cI.pc + 1 = o + ll + 16 by pm_omega] at hresI'; set cCp0 := goto cI (o + ll + 16)
    have hr4I : rg cI r4 = rfp cI + (dst + 2) := by dsimp only [cI]; rw [hfpI]; exact CompConsumeFirst.listLoopInit_r4 K (dst + 1) (dst + 2) (gL c0)
    refine (sim_step (c := cCp0) cfmCopyInit hcp cfmCopyInit_length rfl ⟨by pm_omega, by pm_omega⟩ rfl
      (by have := hmI.1; tch_simp [cfmCopyInit, cCp0, hr4I, B0]) hresI' fun _ hresCp => ?_).imp id tGL.1
    obtain ⟨hcLoopPc, hInv0⟩ := (CompConsumeFirst.CompOKG_consumeFirstM_of K l pComp mk offs dst room o ll lp lm tL tp tm
      (by pm_omega) ρ hb hgL hi hb0 hcp hsc hP' hit hbF hdc hbB hnf hjn hgM hft).2 c0 y xs hpc0 hP0 hfit0 hLk
    have hS0 := fun rS hrS => hSrch xs [] y (tL ρ) (execs cfmCopyInit cCp0) rS hcLoopPc hInv0 hrS
    exact sub_exits (B0 := B0) ⟨by pm_omega, le_rfl⟩ hresCp (fun rS hrS => (hS0 rS hrS).2)
      (fun cEnd hrS htS hcontS => out_exits ((hS0 (.inl cEnd) hrS).1 cEnd rfl) htS hcontS)

end MicroCombinators

section Assemble

variable (P : WPred I) (w : Nat) (M : RAMMacros) (enc : Enc S) (A : AnsPred I) (B : Nat)
local notation "gt" => GenOKT w M enc B
local notation "ght" => GenOKCHT P w M enc A B

structure CompMapCfmOKHT (mc : CompMapCfmCode) : Prop where
  mapM_ok : ∀ {Γ t u} K (l : Expr O Γ (.list t)) (f : Comp O I (t :: Γ) u) gl ll rl Xl gf lf rf Xf,
    gt gl ll rl Xl l → ght gf lf rf Xf f → ght (mc.mapM K gl ll gf lf) (mc.mapMLen K ll lf) (mc.mapMReq K rl rf)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xf (.cons x ρ))) (.mapM K l f)
  consumeFirstM_ok : ∀ {Γ t} K (l : Expr O Γ (.list t)) (p : Comp O I (t :: Γ) .bool) (mk : Expr O (t :: Γ) t)
    gl ll rl Xl gp lp rp Xp gm lm rm Xm, gt gl ll rl Xl l → ght gp lp rp Xp p → gt gm lm rm Xm mk →
    ght (mc.consumeFirstM K gl ll gp lp gm lm) (mc.consumeFirstMLen K ll lp lm) (mc.consumeFirstMReq K rl rp rm)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ) + Xm (.cons x ρ))) (.consumeFirstM K l p mk)

end Assemble

theorem concreteCompMapCfmCode_okHT (P : WPred I) {w B : Nat} {M : RAMMacros} {enc : Enc S} {A : AnsPred I} (hB35 : 35 ≤ B) :
    CompMapCfmOKHT (O := O) P w M enc A B ExtAssembleC.concreteCompMapCfmCode where
  mapM_ok K l f _ _ _ _ _ _ _ _ hL hF := genCHT_mapM P K l f hL hF hB35
  consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ hL hP hM := genCHT_consumeFirstM P K l p mk hL hP hM hB35

local macro "FindAnySig" P:term:max w:term:max M:term:max enc:term:max A:term:max B:term:max
    g:ident l:ident r:ident c:ident sc:ident qc:ident mc:ident : term =>
  `(∀ {Γ t} K (l : Expr O Γ (.list t)) (p : Comp O I (t :: Γ) .bool) gl ll rl Xl gp lp rp Xp,
    GenOKT $w $M $enc $B gl ll rl Xl l → GenOKCHT $P $w $M $enc $A $B gp lp rp Xp p →
    GenOKCHT $P $w $M $enc $A $B ((asmExtCodeC (O := O) $sc $qc $mc).$g K gl ll gp lp)
      ((asmExtCodeC (O := O) $sc $qc $mc).$l K ll lp) ((asmExtCodeC (O := O) $sc $qc $mc).$r K rl rp)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ))) ($c K l p))

theorem asmExtOKCHaltOn_of_findAny (P : WPred I) (U : I.Tag → Prop) {w B : Nat} {M : RAMMacros} {enc : Enc S}
    {A : AnsPred I} {E : ExtCode O} (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode) (hB : 26 ≤ B)
    (hsc : SampCodeOKHT (O := O) P (w := w) (M := M) (enc := enc) (A := A) B sc)
    (hqc : QueryCodeOKOnHT (O := O) P w M enc A B U qc) (hmc : CompMapCfmOKHT (O := O) P w M enc A B mc)
    (hfind : FindAnySig P w M enc A B findM findMLen findMReq Comp.findM sc qc mc)
    (hany : FindAnySig P w M enc A B anyM anyMLen anyMReq Comp.anyM sc qc mc) :
    ExtOKCHaltOn P U w M enc A B E (asmExtCodeC sc qc mc) where
  ite_ok b c d _ _ _ _ _ _ _ _ _ _ _ _ hb ihc ihd := genCHT_ite P b c d hb ihc ihd (by pm_omega)
  caseOpt_ok e n s _ _ _ _ _ _ _ _ _ _ _ _ he ihn ihs := genCHT_caseOpt P e n s he ihn ihs (by pm_omega)
  caseSum_ok e l r _ _ _ _ _ _ _ _ _ _ _ _ he ihl ihr := genCHT_caseSum P e l r he ihl ihr (by pm_omega)
  sample_ok s e _ _ _ _ he := genCHT_sample P s e hsc he
  query_ok g e _ _ _ _ hg he := genCHT_query_on P g e hqc hg he
  iter_ok n e body _ _ _ _ _ _ _ _ Y he ihb hY := genCHT_iter P n e body Y he ihb hY (by pm_omega)
  findM_ok := hfind
  anyM_ok := hany
  mapM_ok := hmc.mapM_ok
  consumeFirstM_ok := hmc.consumeFirstM_ok
  foldM_ok K l z f _ _ _ _ _ _ _ _ _ _ _ _ Y hl hz ihf hY := genCHT_foldM P K l z f Y hl hz ihf hY hB

end Main
end Computational.Proofs.WordRAM.Compile.Touched.CompLoops
