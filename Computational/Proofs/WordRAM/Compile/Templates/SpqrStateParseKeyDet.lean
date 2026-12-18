/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble
import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Compile.Templates.BytesOps
import Computational.Proofs.WordRAM.Compile.AutoCodec.Ite
meta import Lean

/-!
# `DetTB` Proofs for Key Dispatch, Varint Merging & Pop Tail (`SpqrStateParseKeyDet`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseKeyDet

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
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec (SymRegs)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (blob_facts)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode fits_64 DetTAt
  DetTB detTAt_intro detTAt_done detTAt_reidx detTAt_step_detTB detTAt_step_detTB_end
  detTAt_ite_true_seq detTAt_ite_false_seq iteCode_length csym_reg_keep detTAt_csym_end
  detTAt_csym_ns detTAt_csym_ns_end)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes (v1MaxBytesTag v1EncTag
  v1DecTag SpqrMState spqrMFail spqrSkipNonEnd spqrDispatchSchema spqrFinishKey spqrMStep)
open Computational.Proofs.WordRAM.Compile.Templates.SignalMsgParse (rW rMask rEnd rPos rDepth
  rMode rAcc rShift t1 t2 t3 readByteBlock SmBufSync readByte_detTB)
open Computational.Proofs.WordRAM.Compile.AutoCodec.Ite (iteThenBlk)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse (
  orderedEnds_le_top validMsgTiers_len ValidModeTarget SpqrMInv spqrMInv_curEnd_le spqrMInv_msgDepth_le
  spqrMStep_preserves spqrPopAll spqrFailCode spqrContOkCode c63_t3 spqrContArm spqrMergeOkCode
  c1_t3 spqrMerge63Disp spqrMergeShiftBlock popOneCode popLvl3 popLvl2 popLvl1 spqrPopGuardPre
  spqrPopActive spqrPopSlowPre spqrPopSlow spqrPopTail unkLookupCode contFirstCode c128_t2
  fuseRead2Inner c0_t2 fusePosChk subPosPre skipFixedOk skipFixedBy keyStartGroup0 c8_t2 c4_t2
  skipFixedArm keyTailOtherIte keyTailSchema shr32_t2 c0_rMode keyGe128Check keyGe126Schema
  c126_t2 tblHitCode schemaLookupIte c96_t2 schemaDispBody endGrpSubCode endGrpTopCode endGroupMatch
  groupStartCode groupOtherWt wt3Pre groupNonEndOk grpDepthPre grpDepthCheck grpHi32Check c7_t2
  groupNotEnd grpLoadTop groupDispBody keyDisp rowOf rowOf_le_twenty encMTMode3 encMT
  encMT_eq_zero_iff encCtx unkWtEntry keyTableCell MsgStkMem_upd SpqrCoreInv SpqrErrInv
  SpqrCoreOrErr spqrCoreOrErr_of_core spqrErrInv_of_err spqrCore_of_advPos spqrNoModeRegL
  spqrNoShiftRegL keepReg_csym smBufSync_sym spqrCore_sameMem spqrCore_sym_ns spqrCoreOrErr_sym_ns
  spqrCore_updScratch spqrFailCode_sym spqr_split spqr_iteT spqr_iteF
  spqrFailCode_length spqrMerge63Disp_length keyGe128Check_length keyTailSchema_length fusePosChk_length groupOtherTailIte_length groupNotEnd_length endGroupMatch_length grpHi32Check_length grpDepthCheck_length groupNonEndOk_length groupOtherWt_length groupStartCode_length groupDispBody_length schemaDispBody_length skipFixedArm_length spqrPopGuardIte fuseContIte keyGe128Ite schemaPostIte grpHi32Ite grpDepthIte groupNonEndIte)

local macro "kfits" hw:term:max hfit:term:max : tactic =>
  `(tactic| ((try repeat' with_reducible refine And.intro ?_ ?_); all_goals first
    | exact True.intro | with_reducible assumption | (apply fits_mono $hfit; pm_omega) | (apply fits_64 $hw; first | decide | pm_omega)))

local macro "ktouch" : tactic =>
  `(tactic| ((try repeat' with_reducible refine And.intro ?_ ?_); all_goals first | exact True.intro | pm_omega))

section KeyDetProofs

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs} {fp hp x q0 : Nat} {m0 : Nat → Nat}

local notation "KDT" => DetTAt (spec := spec) w M p
local notation "KTB" => DetTB (spec := spec) w M p
local macro "KB" n:term:max : term => `((hp + 9 * $n + 3200))
local macro "KA" n:term:max : term => `((hp + 400 + 3 * $n))
local macro "KC" n:term:max s:term:max c:term:max : term =>
  `(SpqrCoreInv w fp hp x $n q0 m0 $s ($c).queries ($c).data.regs ($c).data.mem)
local macro "KU" n:term:max s:term:max c:term:max : term =>
  `(SpqrCoreInv w fp hp x $n q0 m0 $s ($c).queries (Function.update ($c).data.regs rMode 0) ($c).data.mem)
local macro "KE" n:term:max s:term:max c:term:max : term =>
  `(SpqrCoreOrErr w fp hp x $n q0 m0 $s ($c).queries ($c).data.regs ($c).data.mem)
local macro "BS" n:term:max pos:term:max c:term:max : term =>
  `($pos < $n → SmBufSync w x m0 $pos $c)

/-! ## 1. Compact `rMode`-updated & constant-load combinators -/

private theorem ku_reg {r : Fin numRegs} {regs : Fin numRegs → Nat} {v : Nat}
    (hne : r ≠ rMode) (h : Function.update regs rMode 0 r = v) : regs r = v := by
  rwa [Function.update_of_ne hne] at h

private theorem spqrCore_upd0_sym_ns {n : Nat} {s : SpqrMState}
    {regs : SymRegs numRegs} {c c' : RAMCfg numRegs}
    (hc : KU n s c) (hq : c'.queries = c.queries)
    (hr : c'.data.regs = SymRegs.eval regs c.data) (hm : c'.data.mem = c.data.mem)
    (hk : spqrNoModeRegL.all (fun r => !SymRegs.hasReg regs r) = true := by rfl) :
    KU n s c' :=
  let kp := keepReg_csym (rs := spqrNoModeRegL) hr hk
  have hu : ∀ r, r ≠ rMode → r ∈ spqrNoModeRegL →
      Function.update c'.data.regs rMode 0 r = Function.update c.data.regs rMode 0 r :=
    fun r hne hm => by rw [Function.update_of_ne hne, Function.update_of_ne hne, kp r hm]
  spqrCore_sameMem hc hq hm (hu regHp (by decide) (by decide)) (hu regFp (by decide) (by decide))
    (hu rW (by decide) (by decide)) (hu rMask (by decide) (by decide))
    ((hu rEnd (by decide) (by decide)).trans hc.reg_end) ((hu rPos (by decide) (by decide)).trans hc.reg_pos)
    ((hu rDepth (by decide) (by decide)).trans hc.reg_depth)
    (by simp only [Function.update_self]; simpa only [Function.update_self] using hc.reg_mode)
    ((hu rAcc (by decide) (by decide)).trans hc.reg_acc) ((hu rShift (by decide) (by decide)).trans hc.reg_shift)

private theorem spqrCore_to_upd0_sym {n : Nat} {s : SpqrMState}
    {regs : SymRegs numRegs} {c c' : RAMCfg numRegs}
    (hc : KC n s c) (hm0 : s.mode = 0) (hq : c'.queries = c.queries)
    (hr : c'.data.regs = SymRegs.eval regs c.data) (hm : c'.data.mem = c.data.mem)
    (hk : spqrNoModeRegL.all (fun r => !SymRegs.hasReg regs r) = true := by rfl) :
    KU n s c' :=
  let kp := keepReg_csym (rs := spqrNoModeRegL) hr hk
  have hu : ∀ r, r ≠ rMode → r ∈ spqrNoModeRegL → Function.update c'.data.regs rMode 0 r = c.data.regs r :=
    fun r hne hm => by rw [Function.update_of_ne hne, kp r hm]
  spqrCore_sameMem hc hq hm (hu regHp (by decide) (by decide)) (hu regFp (by decide) (by decide))
    (hu rW (by decide) (by decide)) (hu rMask (by decide) (by decide))
    ((hu rEnd (by decide) (by decide)).trans hc.reg_end) ((hu rPos (by decide) (by decide)).trans hc.reg_pos)
    ((hu rDepth (by decide) (by decide)).trans hc.reg_depth) (by simp [encMT, hm0])
    ((hu rAcc (by decide) (by decide)).trans hc.reg_acc) ((hu rShift (by decide) (by decide)).trans hc.reg_shift)

private theorem spqrCore_restore_rMode {n m tgt vt : Nat}
    {s0 : SpqrMState} {c : RAMCfg numRegs} (hc : KU n s0 c)
    (hrm : c.data.regs rMode = encMT (KA n) { s0 with mode := m, target := tgt, nextVarTag := vt }) :
    KC n { s0 with mode := m, target := tgt, nextVarTag := vt } c :=
  let u (r : Fin numRegs) (hne : r ≠ rMode) := (Function.update_of_ne hne 0 c.data.regs).symm
  spqrCore_sameMem hc rfl rfl (u regHp (by decide)) (u regFp (by decide)) (u rW (by decide)) (u rMask (by decide))
    ((u rEnd (by decide)).trans hc.reg_end) ((u rPos (by decide)).trans hc.reg_pos)
    ((u rDepth (by decide)).trans hc.reg_depth) hrm
    ((u rAcc (by decide)).trans hc.reg_acc) ((u rShift (by decide)).trans hc.reg_shift)

private theorem spqrCore_sym_upd_acc_shift {n acc' sh' : Nat}
    {s : SpqrMState} {regs : SymRegs numRegs} {c c' : RAMCfg numRegs}
    (hc : KC n s c) (hq : c'.queries = c.queries)
    (hr : c'.data.regs = SymRegs.eval regs c.data)
    (hm : c'.data.mem = Function.update c.data.mem (hp + 9) acc') (hsh : c'.data.regs rShift = sh')
    (hk : spqrNoShiftRegL.all (fun r => !SymRegs.hasReg regs r) = true := by rfl) :
    KC n { s with acc := acc', shift := sh' } c' :=
  let kp := keepReg_csym (rs := spqrNoShiftRegL) hr hk
  have hag : ∀ a, a ≠ hp + 9 → c'.data.mem a = c.data.mem a := fun a ha => by rw [hm, Function.update_of_ne ha]
  spqrCore_updScratch hc (· = hp + 9) hag (fun _ h => Or.inl h) hq
    (kp.get regHp) (kp.get regFp) (kp.get rW) (kp.get rMask)
    ((kp.get rEnd).trans hc.reg_end) ((kp.get rPos).trans hc.reg_pos) ((kp.get rDepth).trans hc.reg_depth)
    ((kp.get rMode).trans hc.reg_mode) ((kp.get rAcc).trans hc.reg_acc) hsh
    (by rw [hm, Function.update_self]) ((hag _ (by pm_omega)).trans hc.err_slot)
    (fun hgd => (hag _ (by pm_omega)).trans (hc.saved_ctx hgd))
    (by rw [hm]; exact MsgStkMem_upd hc.msg_stk (Or.inl (by pm_omega)))
    (fun j h1 h2 => (hag _ (by pm_omega)).trans (hc.grp_stk j h1 h2))

private theorem kAt_const {o L T B n v : Nat} {s : SpqrMState}
    {rd : Fin numRegs} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o [.const rd v]) (hw : 64 ≤ w) (hc : KC n s c)
    (hCont : ∀ c1, KC n s c1 → c1.data.regs rd = v → c1.data.regs t1 = c.data.regs t1 →
      c1.data.regs regFp = c.data.regs regFp → c1.data.mem = c.data.mem →
      (∀ p', SmBufSync w x m0 p' c → SmBufSync w x m0 p' c1) → KDT (o + 1) (L - 1) c1 Post (T - 1) B)
    (hrd : rd = t2 ∨ rd = t3 := by decide) (hv : v < 2 ^ 64 := by pm_omega)
    (hL : 1 ≤ L := by pm_omega) (hT : 1 ≤ T := by pm_omega) : KDT o L c Post T B := by
  rcases hrd with rfl | rfl <;>
    exact detTAt_csym_ns 1 hb (by csym_run) (by csym_eval []; exact fits_64 hw hv) (by csym_eval [])
      (fun c1 hq1 hr1 hm1 => hCont c1 (spqrCore_sym_ns hc hq1 hr1 hm1) (by csym_reg hr1 [])
        (csym_reg_keep hr1 t1) (csym_reg_keep hr1 regFp) hm1 (fun _ hs => smBufSync_sym hs hr1)) rfl rfl hL hT

private theorem kAt_const_upd0 {o L T B n v : Nat} {s : SpqrMState}
    {rd : Fin numRegs} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o [.const rd v]) (hw : 64 ≤ w) (hc : KU n s c)
    (hCont : ∀ c1, KU n s c1 → c1.data.regs rd = v → c1.data.regs rMode = c.data.regs rMode →
      c1.data.regs t1 = c.data.regs t1 → (∀ p', SmBufSync w x m0 p' c → SmBufSync w x m0 p' c1) →
      KDT (o + 1) (L - 1) c1 Post (T - 1) B)
    (hrd : rd = t2 ∨ rd = t3 := by decide) (hv : v < 2 ^ 64 := by pm_omega)
    (hL : 1 ≤ L := by pm_omega) (hT : 1 ≤ T := by pm_omega) : KDT o L c Post T B := by
  rcases hrd with rfl | rfl <;>
    exact detTAt_csym_ns 1 hb (by csym_run) (by csym_eval []; exact fits_64 hw hv) (by csym_eval [])
      (fun c1 hq1 hr1 hm1 => hCont c1 (spqrCore_upd0_sym_ns hc hq1 hr1 hm1) (by csym_reg hr1 [])
        (csym_reg_keep hr1 rMode) (csym_reg_keep hr1 t1) (fun _ hs => smBufSync_sym hs hr1)) rfl rfl hL hT

private theorem kAt_const_err {o L T B n v : Nat} {s : SpqrMState}
    {rd : Fin numRegs} {c : RAMCfg numRegs} {Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o [.const rd v]) (hw : 64 ≤ w) (hc : KE n s c)
    (hCont : ∀ c1, KE n s c1 → c1.data.regs rd = v → c1.data.regs t1 = c.data.regs t1 →
      KDT (o + 1) (L - 1) c1 Post (T - 1) B)
    (hrd : rd = t2 ∨ rd = t3 := by decide) (hv : v < 2 ^ 64 := by pm_omega)
    (hL : 1 ≤ L := by pm_omega) (hT : 1 ≤ T := by pm_omega) : KDT o L c Post T B := by
  rcases hrd with rfl | rfl <;>
    exact detTAt_csym_ns 1 hb (by csym_run) (by csym_eval []; exact fits_64 hw hv) (by csym_eval [])
      (fun c1 hq1 hr1 hm1 => hCont c1 (spqrCoreOrErr_sym_ns hc hq1 hr1 hm1) (by csym_reg hr1 [])
        (csym_reg_keep hr1 t1)) rfl rfl hL hT

/-! ## 2. Varint continuation (`spqrContArm_detTB`) & multi-byte merge (`spqrMergeShiftBlock_detTB`) -/

private theorem sub_128_eq_and_127 {b : Nat} (h128 : 128 ≤ b) (h256 : b < 256) : b - 128 = b &&& 127 := by
  have : b &&& 127 = b % 128 := by simpa using and_two_pow_sub_one b 7
  pm_omega

private theorem shift_cont_lt_64 {x sh vi : Nat} (hx : x < 128) (hvi : vi ≤ 9) (hsh : sh = 7 * vi)
    (hne : sh ≠ 63) : x <<< sh < 2 ^ 64 := by
  rw [Nat.shiftLeft_eq]
  have h1 := Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos sh)
  have h2 := Nat.mul_le_mul_left 128 (Nat.pow_le_pow_right (by pm_omega : 0 < 2) (by pm_omega : sh ≤ 56))
  pm_omega

private theorem shift_merge_lt_64 {b sh vi : Nat} (hb : b < 128) (hvi : vi ≤ 9) (hsh : sh = 7 * vi)
    (hovf : ¬ (sh = 63 ∧ 1 < b)) : b <<< sh < 2 ^ 64 := by
  by_cases h63 : sh = 63
  · rw [h63, Nat.shiftLeft_eq]; rcases (show b = 0 ∨ b = 1 by pm_omega) with rfl | rfl <;> decide
  · exact shift_cont_lt_64 hb hvi hsh h63

theorem spqrContArm_detTB (o : Nat) (hb : BlockAt p o (spqrContArm o))
    (bs : Bytes) (s : SpqrMState)
    (hw : 64 ≤ w) (hfit : Fits w (KB bs.length)) (hinv : SpqrMInv bs.length s)
    (hlt : s.pos < s.curEnd) (hb_ge : 128 ≤ (bs.getD s.pos 0#8).toNat) :
    let b := (bs.getD s.pos 0#8).toNat; let sOut := spqrMStep bs bs.length s
    KTB o 27
      (fun c => KC bs.length { s with pos := s.pos + 1 } c ∧ c.data.regs t1 = b ∧ BS bs.length (s.pos + 1) c)
      (fun _ c' => KE bs.length sOut c' ∧ BS bs.length sOut.pos c')
      (if s.shift = 63 then 16 else 13) (fun _ => KB bs.length) := by
  dsimp only; set b := (bs.getD s.pos 0#8).toNat
  have hb_lt : b < 256 := (bs.getD s.pos 0#8).isLt; have hce := spqrMInv_curEnd_le hinv
  rw [show spqrMStep bs bs.length s = if s.shift = 63 then spqrMFail bs.length s
      else { s with pos := s.pos + 1, acc := s.acc ||| ((b &&& 127) <<< s.shift), shift := s.shift + 7 } by
    unfold spqrMStep; rw [ite_eq_left hlt]; dsimp only; rw [ite_eq_right (by pm_omega)]]
  obtain ⟨hbPre, hbIte⟩ := spqr_split (oB := o + 1) (la := 1) hb
  refine detTAt_intro fun c0 ⟨hc0, ht1_0, hbs0⟩ =>
    kAt_const hbPre hw hc0 (fun c1 hc1 ht3_1 ht1_1 _ _ hsync1 => ?_) (hT := by split_ifs <;> pm_omega)
  have ht1_1' : c1.data.regs t1 = b := ht1_1.trans ht1_0
  by_cases h63 : s.shift = 63
  · rw [ite_eq_left h63, ite_eq_left h63]
    exact spqr_iteT hbIte (by simp [condHolds, hc1.reg_shift, ht3_1, h63]) (fun hbT =>
      spqrFailCode_sym hbT hw hfit (by dsimp; pm_omega) hc1 (fun _ _ => rfl)
        (fun _ hce' _ _ _ _ => ⟨hce', fun hlt' => by simp [spqrMFail] at hlt'⟩) rfl (by pm_omega))
  · rw [ite_eq_right h63, ite_eq_right h63]
    obtain ⟨vi, hvi, hsh_vi, _⟩ := hinv.shift_ok
    have hsh_lt := shift_cont_lt_64 (x := b - 128) (by pm_omega) hvi hsh_vi h63
    have hsh_fit : Fits w ((b - 128) <<< s.shift) := fits_64 hw hsh_lt
    have hor_fit : Fits w (s.acc ||| ((b - 128) <<< s.shift)) := fits_64 hw (Nat.or_lt_two_pow hinv.acc_lt hsh_lt)
    refine spqr_iteF hbIte (by simp [condHolds, hc1.reg_shift, ht3_1, h63]) (fun hbE => ?_)
    refine detTAt_csym_end hbE (by csym_run_d spqrContOkCode)
      (by csym_eval [goto, hc1.reg_hp, hc1.reg_shift, ht1_1', hc1.acc_slot]; kfits hw hfit)
      (by csym_eval [goto, hc1.reg_hp]; ktouch) (fun c2 hq2 hr2 hm2 => ?_) rfl rfl (by decide)
    csym_eval [goto, hc1.reg_hp, hc1.reg_shift, ht1_1', hc1.acc_slot, sub_128_eq_and_127 hb_ge hb_lt] at hm2
    exact ⟨spqrCoreOrErr_of_core (spqrCore_sym_upd_acc_shift hc1 hq2 hr2 hm2 (by csym_reg hr2 [goto, hc1.reg_shift])),
      fun h => smBufSync_sym (hsync1 _ (hbs0 h)) hr2⟩

theorem spqrMergeShiftBlock_detTB (o : Nat) (hb : BlockAt p o (spqrMergeShiftBlock o))
    {b : Nat} (bs : Bytes) (s : SpqrMState)
    (hw : 64 ≤ w) (hfit : Fits w (KB bs.length)) (hinv : SpqrMInv bs.length s)
    (hlt : s.pos < s.curEnd) (hb_lt : b < 128) :
    let val := s.acc ||| (b <<< s.shift)
    KTB o 34
      (fun c => KC bs.length { s with pos := s.pos + 1 } c ∧
        c.data.regs regFp ≤ hp + 256 + 3 * s.pos ∧ c.data.mem hp ≤ 1 + s.pos ∧ c.data.regs t1 = b ∧ BS bs.length (s.pos + 1) c)
      (fun _ c' =>
        if s.shift = 63 ∧ 1 < b then
          KE bs.length (spqrMFail bs.length s) c' ∧
          c'.data.regs rMode = 0 ∧ c'.data.regs rShift = 0 ∧ c'.data.regs t1 = 0 ∧ c'.data.regs t2 = 0
        else
          KC bs.length { s with pos := s.pos + 1, acc := 0, shift := 0 } c' ∧
          c'.data.regs regFp ≤ hp + 256 + 3 * s.pos ∧ c'.data.mem hp ≤ 1 + s.pos ∧
          c'.data.regs t1 = val ∧ val < 2 ^ 64 ∧ c'.data.regs t2 = hp + 9 ∧ BS bs.length (s.pos + 1) c')
      (if s.shift = 63 ∧ 1 < b then 20 else if s.shift = 63 then 13 else 9) (fun _ => KB bs.length) := by
  dsimp only; have hce := spqrMInv_curEnd_le hinv; obtain ⟨vi, hvi, hsh_vi, _⟩ := hinv.shift_ok
  obtain ⟨hbPre, hbOuter⟩ := spqr_split (oB := o + 1) (la := 1) hb
  let Post (c' : RAMCfg numRegs) :=
    if s.shift = 63 ∧ 1 < b then
      KE bs.length (spqrMFail bs.length s) c' ∧
      c'.data.regs rMode = 0 ∧ c'.data.regs rShift = 0 ∧ c'.data.regs t1 = 0 ∧ c'.data.regs t2 = 0
    else
      KC bs.length { s with pos := s.pos + 1, acc := 0, shift := 0 } c' ∧
      c'.data.regs regFp ≤ hp + 256 + 3 * s.pos ∧ c'.data.mem hp ≤ 1 + s.pos ∧
      c'.data.regs t1 = (s.acc ||| (b <<< s.shift)) ∧ (s.acc ||| (b <<< s.shift)) < 2 ^ 64 ∧
      c'.data.regs t2 = hp + 9 ∧ BS bs.length (s.pos + 1) c'
  have hOkAt : ∀ (oM : Nat) (c : RAMCfg numRegs), BlockAt p oM spqrMergeOkCode → ¬ (s.shift = 63 ∧ 1 < b) →
      KC bs.length { s with pos := s.pos + 1 } c →
      c.data.regs regFp ≤ hp + 256 + 3 * s.pos → c.data.mem hp ≤ 1 + s.pos →
      c.data.regs t1 = b → BS bs.length (s.pos + 1) c → KDT oM 7 c Post 7 (KB bs.length) := by
    intro oM c hbM hno hc hfp hgen ht1 hbs
    have hsh_lt := shift_merge_lt_64 hb_lt hvi hsh_vi hno
    have hor_lt : (s.acc ||| (b <<< s.shift)) < 2 ^ 64 := Nat.or_lt_two_pow hinv.acc_lt hsh_lt
    have hsh_fit : Fits w (b <<< s.shift) := fits_64 hw hsh_lt; have hor_fit : Fits w (s.acc ||| (b <<< s.shift)) := fits_64 hw hor_lt
    refine detTAt_csym_end hbM (by csym_run_d spqrMergeOkCode)
      (by csym_eval [hc.reg_hp, hc.reg_shift, ht1, hc.acc_slot]; kfits hw hfit)
      (by csym_eval [hc.reg_hp]; ktouch) (fun c' hq' hr' hm' => ?_) rfl rfl le_rfl
    csym_eval [hc.reg_hp] at hm'; dsimp only [Post]; rw [ite_eq_right hno]
    exact ⟨spqrCore_sym_upd_acc_shift hc hq' hr' hm' (by csym_reg hr' []), (csym_reg_keep hr' regFp).symm ▸ hfp,
      by rw [hm', Function.update_of_ne (by pm_omega)]; exact hgen, by csym_reg hr' [hc.reg_hp, hc.reg_shift, ht1, hc.acc_slot],
      hor_lt, by csym_reg hr' [hc.reg_hp], fun h => smBufSync_sym (hbs h) hr'⟩
  refine detTAt_intro fun c0 ⟨hc0, hfp0, hgen0, ht1_0, hbs0⟩ =>
    kAt_const hbPre hw hc0 (fun c1 hc1 ht3_1 ht1_1 hfp1 hm1 hsync1 => ?_) (hT := by split_ifs <;> pm_omega)
  have ht1_1' : c1.data.regs t1 = b := ht1_1.trans ht1_0
  have hfp1' : c1.data.regs regFp ≤ hp + 256 + 3 * s.pos := hfp1.symm ▸ hfp0
  have hgen1 : c1.data.mem hp ≤ 1 + s.pos := hm1.symm ▸ hgen0
  have hbs1 : BS bs.length (s.pos + 1) c1 := fun h => hsync1 _ (hbs0 h)
  by_cases hlt63 : s.shift < 63
  · have h63_ne : s.shift ≠ 63 := by pm_omega
    have hno : ¬ (s.shift = 63 ∧ 1 < b) := fun h => h63_ne h.1
    rw [ite_eq_right hno, ite_eq_right h63_ne]
    exact spqr_iteT hbOuter (by simp [condHolds, hc1.reg_shift, ht3_1, hlt63]) (fun hbT =>
      detTAt_reidx (hOkAt (o + 27) _ (by simpa only [spqrMerge63Disp_length, Nat.add_assoc] using hbT)
        hno hc1 hfp1' hgen1 ht1_1' hbs1) (by simp only [spqrMerge63Disp_length]) rfl (by pm_omega))
  · have h63 : s.shift = 63 := by pm_omega
    refine spqr_iteF hbOuter (by simp [condHolds, hc1.reg_shift, ht3_1, hlt63]) (fun hb63 => ?_) (hT2 := by split_ifs <;> pm_omega)
    obtain ⟨hb63L, hb63R⟩ := spqr_split (oB := o + 3) (la := 1)
      (show BlockAt p (o + 2) (c1_t3 ++ iteCode (.lt t3 t1) spqrMergeOkCode spqrFailCode (o + 3)) from hb63)
    simp only [spqrMerge63Disp_length]
    refine kAt_const hb63L hw hc1 (fun c2 hc2 ht3_2 ht1_2 hfp2 hm2 hsync2 => ?_) (hT := by split_ifs <;> pm_omega)
    have ht1_2' : c2.data.regs t1 = b := ht1_2.trans ht1_1'
    by_cases hb1 : 1 < b
    · have hovf : s.shift = 63 ∧ 1 < b := ⟨h63, hb1⟩; rw [ite_eq_left hovf]
      exact spqr_iteT hb63R (by simp [condHolds, ht3_2, ht1_2', hb1]) (fun hbF =>
        spqrFailCode_sym hbF hw hfit (by dsimp; pm_omega) hc2 (fun _ _ => rfl)
          (fun _ hce' hm' hs' h1' h2' => by rw [ite_eq_left hovf]; exact ⟨hce', hm', hs', h1', h2'⟩) rfl (by pm_omega))
    · have hno : ¬ (s.shift = 63 ∧ 1 < b) := fun h => hb1 h.2; rw [ite_eq_right hno, ite_eq_left h63]
      exact spqr_iteF hb63R (by simp [condHolds, ht3_2, ht1_2', hb1]) (fun hbOk =>
        detTAt_reidx (hOkAt (o + 4) _ hbOk hno hc2 (hfp2.symm ▸ hfp1') (hm2.symm ▸ hgen1) ht1_2' (fun h => hsync2 _ (hbs1 h))) rfl rfl (by pm_omega))

/-! ## 3. Pure `21 × 128` key-table classification (`KeyCodeSpec` & `schemaKeyCode_spec`) -/

private def schemaKeyCode (auxBase : Nat) (s0 : SpqrMState) (key : Nat) : Nat :=
  if key < 126 then keyTableCell auxBase (rowOf s0.ctx (s0.slots 81)) key
  else if key < 128 then 0 else if key >>> 32 = 0 then unkWtEntry (key &&& 7) else 0

private inductive KeyCodeSpec (auxBase topEnd p1 key : Nat) (s0 : SpqrMState) : SpqrMState → Nat → Prop
  | fail : KeyCodeSpec auxBase topEnd p1 key s0 (spqrMFail topEnd s0) 0
  | startGrp (hge8 : 8 ≤ key) (hhi : key >>> 32 = 0) (hwt : key &&& 7 = 3) :
      KeyCodeSpec auxBase topEnd p1 key s0 { s0 with grpDepth := s0.grpDepth + 1, grpStk := (key >>> 3) :: s0.grpStk } 1
  | fixed32 (hge8 : 8 ≤ key) (hhi : key >>> 32 = 0) (hwt : key &&& 7 = 5) :
      KeyCodeSpec auxBase topEnd p1 key s0 (if s0.curEnd - p1 < 4 then spqrMFail topEnd s0 else { s0 with pos := p1 + 4 }) 2
  | fixed64 (hge8 : 8 ≤ key) (hhi : key >>> 32 = 0) (hwt : key &&& 7 = 1) :
      KeyCodeSpec auxBase topEnd p1 key s0 (if s0.curEnd - p1 < 8 then spqrMFail topEnd s0 else { s0 with pos := p1 + 8 }) 3
  | enterMode (m tgt vt : Nat) (hm : m ≠ 0) (hgt : 96 < encMT auxBase { s0 with mode := m, target := tgt, nextVarTag := vt }) :
      KeyCodeSpec auxBase topEnd p1 key s0 { s0 with mode := m, target := tgt, nextVarTag := vt }
        (encMT auxBase { s0 with mode := m, target := tgt, nextVarTag := vt })

private theorem key_and_7_lt {key : Nat} : (key &&& 7) < 8 := by
  have : key &&& 7 = key % 8 := by simpa using and_two_pow_sub_one key 3
  pm_omega

private theorem unk_skip_spec {auxBase topEnd p1 key : Nat} {s0 : SpqrMState}
    (hge8 : 8 ≤ key) (hhi : key >>> 32 = 0) (hwt5 : (key &&& 7) ≤ 5) (hwt4 : (key &&& 7) ≠ 4) :
    KeyCodeSpec auxBase topEnd p1 key s0 (spqrSkipNonEnd topEnd p1 (key >>> 3) (key &&& 7) s0) (unkWtEntry (key &&& 7)) := by
  generalize hwt : key &&& 7 = wt at hwt5 hwt4 ⊢
  interval_cases wt <;> simp +decide only [spqrSkipNonEnd, unkWtEntry, ↓reduceIte]
  · simpa [encMT] using KeyCodeSpec.enterMode (auxBase := auxBase) (topEnd := topEnd) (p1 := p1) (key := key) (s0 := s0) 1 s0.target s0.nextVarTag (by decide) (by simp [encMT])
  · exact KeyCodeSpec.fixed64 hge8 hhi hwt
  · simpa [encMT] using KeyCodeSpec.enterMode (auxBase := auxBase) (topEnd := topEnd) (p1 := p1) (key := key) (s0 := s0) 2 s0.target s0.nextVarTag (by decide) (by simp [encMT])
  · exact KeyCodeSpec.startGrp hge8 hhi hwt
  · exact absurd rfl hwt4
  · exact KeyCodeSpec.fixed32 hge8 hhi hwt

private theorem unk_keyCodeSpec {auxBase topEnd p1 key : Nat} {s0 : SpqrMState}
    (hge8 : 8 ≤ key) (hhi : key >>> 32 = 0) (hwt5 : (key &&& 7) ≤ 5) (hgd : s0.grpDepth = 0) (hmd : s0.msgDepth ≤ 4) :
    KeyCodeSpec auxBase topEnd p1 key s0
      (if (key &&& 7) = 4 then spqrMFail topEnd s0 else if s0.msgDepth + s0.grpDepth = 100 then spqrMFail topEnd s0
       else spqrSkipNonEnd topEnd p1 (key >>> 3) (key &&& 7) s0) (unkWtEntry (key &&& 7)) := by
  by_cases h4 : (key &&& 7) = 4
  · rw [ite_eq_left h4, h4]; exact KeyCodeSpec.fail
  · rw [ite_eq_right h4, ite_eq_right (by pm_omega)]; exact unk_skip_spec hge8 hhi hwt5 h4

private theorem schemaKeyCode_ctx7_10 {auxBase topEnd p1 key : Nat} {s0 : SpqrMState}
    (hk8 : ¬ key < 8) (hhi : key >>> 32 = 0) (hwt5 : ¬ 5 < (key &&& 7))
    (h100 : s0.msgDepth + s0.grpDepth ≠ 100) (hvt0 : s0.slots 81 ≤ 11) (hctx : s0.ctx = 7 ∨ s0.ctx = 10) :
    KeyCodeSpec auxBase topEnd p1 key s0 (spqrDispatchSchema topEnd p1 (key >>> 3) (key &&& 7) s0)
      (keyTableCell auxBase (rowOf s0.ctx (s0.slots 81)) key) := by
  have em : ∀ (m tgt v : Nat), m ≠ 0 →
      encMT auxBase { s0 with mode := m, target := tgt, nextVarTag := s0.nextVarTag } = v → 96 < v →
      KeyCodeSpec auxBase topEnd p1 key s0 { s0 with mode := m, target := tgt } v :=
    fun m tgt v hm henc hgt => henc ▸ KeyCodeSpec.enterMode m tgt s0.nextVarTag hm (by rw [henc]; exact hgt)
  have hwt4_k : (key &&& 7) = 4 → KeyCodeSpec auxBase topEnd p1 key s0 (spqrMFail topEnd s0) (unkWtEntry (key &&& 7)) :=
    fun h4 => by rw [h4]; exact KeyCodeSpec.fail
  have hskip_k : (key &&& 7) ≠ 4 → KeyCodeSpec auxBase topEnd p1 key s0 (spqrSkipNonEnd topEnd p1 (key >>> 3) (key &&& 7) s0) (unkWtEntry (key &&& 7)) :=
    unk_skip_spec (by pm_omega) hhi (by pm_omega)
  unfold spqrDispatchSchema keyTableCell; rw [ite_eq_right hk8]; dsimp only
  rcases hctx with hc | hc
  · have h7 : (v1EncTag (s0.slots 81) = 0 ∧ v1DecTag (s0.slots 81) = 0) ∨ (v1EncTag (s0.slots 81) = 2 ∧ v1DecTag (s0.slots 81) = 0) ∨
        (v1EncTag (s0.slots 81) = 0 ∧ v1DecTag (s0.slots 81) = 2) ∨ (v1EncTag (s0.slots 81) = 0 ∧ v1DecTag (s0.slots 81) = 3) ∨
        (v1EncTag (s0.slots 81) = 2 ∧ v1DecTag (s0.slots 81) = 3) := by
      generalize s0.slots 81 = v at hvt0; interval_cases v <;> simp [v1EncTag, v1DecTag]
    rcases h7 with ⟨he, hd⟩ | ⟨he, hd⟩ | ⟨he, hd⟩ | ⟨he, hd⟩ | ⟨he, hd⟩ <;>
      (rw [hc] at em; simp +decide only [rowOf, hc, he, hd, h100, ne_eq, true_and, false_and, ↓reduceIte];
       split_ifs <;> first | exact KeyCodeSpec.fail | exact hwt4_k ‹_› | exact hskip_k ‹_› | (apply em _ _ _ (by decide) (by simp +decide only [encMT, encMTMode3, ↓reduceIte]) (by pm_omega)))
  · have h10 : v1MaxBytesTag (s0.slots 81) = 0 ∨ v1MaxBytesTag (s0.slots 81) = 2 ∨ v1MaxBytesTag (s0.slots 81) = 3 ∨
        v1MaxBytesTag (s0.slots 81) = 4 ∨ v1MaxBytesTag (s0.slots 81) = 5 := by
      generalize s0.slots 81 = v at hvt0; interval_cases v <;> simp [v1MaxBytesTag]
    rcases h10 with hmb | hmb | hmb | hmb | hmb <;>
      (rw [hc] at em; simp +decide only [rowOf, hc, hmb, h100, and_true, and_false, ↓reduceIte];
       split_ifs <;> first | exact KeyCodeSpec.fail | exact hwt4_k ‹_› | exact hskip_k ‹_› | (apply em _ _ _ (by decide) (by simp +decide only [encMT, encMTMode3, ↓reduceIte]) (by pm_omega)))

private theorem schemaKeyCode_spec {auxBase topEnd p1 key : Nat} {s : SpqrMState}
    (hgd : s.grpDepth = 0) (hmd : s.msgDepth ≤ 4) (hctx : s.ctx ≤ 13) (hvt : s.slots 81 ≤ 11) (hli : s.curLinkIdx ≤ 4) :
    let s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
    KeyCodeSpec auxBase topEnd p1 key s0 (spqrFinishKey topEnd p1 key s) (schemaKeyCode auxBase s0 key) := by
  dsimp only
  rw [show spqrFinishKey topEnd p1 key s =
      let s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
      if key < 8 then spqrMFail topEnd s0 else if 0 < (key >>> 32) then spqrMFail topEnd s0
      else if 5 < (key &&& 7) then spqrMFail topEnd s0 else spqrDispatchSchema topEnd p1 (key >>> 3) (key &&& 7) s0 by
    unfold spqrFinishKey; dsimp only; split_ifs <;> simp_all]
  set s0 : SpqrMState := { s with pos := p1, acc := 0, shift := 0, mode := 0 }; dsimp only
  have hgd0 : s0.grpDepth = 0 := hgd; have hmd0 : s0.msgDepth ≤ 4 := hmd
  have hctx0 : s0.ctx ≤ 13 := hctx; have hvt0 : s0.slots 81 ≤ 11 := hvt; have hli0 : s0.curLinkIdx ≤ 4 := hli
  clear_value s0; clear s hgd hmd hctx hvt hli
  have em : ∀ (m tgt v : Nat), m ≠ 0 →
      encMT auxBase { s0 with mode := m, target := tgt, nextVarTag := s0.nextVarTag } = v → 96 < v →
      KeyCodeSpec auxBase topEnd p1 key s0 { s0 with mode := m, target := tgt } v :=
    fun m tgt v hm henc hgt => henc ▸ KeyCodeSpec.enterMode m tgt s0.nextVarTag hm (by rw [henc]; exact hgt)
  by_cases hk126 : key < 126
  · unfold schemaKeyCode; rw [ite_eq_left hk126]
    by_cases hk8 : key < 8
    · unfold keyTableCell; dsimp only; rw [ite_eq_left hk8, ite_eq_left hk8]; exact KeyCodeSpec.fail
    · have hhi : key >>> 32 = 0 := by rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by pm_omega)]
      rw [ite_eq_right hk8, ite_eq_right (show ¬ 0 < key >>> 32 by pm_omega)]
      by_cases hwt5 : 5 < (key &&& 7)
      · rw [ite_eq_left hwt5]
        have hkt0 : keyTableCell auxBase (rowOf s0.ctx (s0.slots 81)) key = 0 := by
          unfold keyTableCell; rw [ite_eq_right hk8]; dsimp only
          have hw0 : (key &&& 7) ≠ 0 := by pm_omega
          have hw2 : (key &&& 7) ≠ 2 := by pm_omega
          have hunk0 : unkWtEntry (key &&& 7) = 0 := by unfold unkWtEntry; split_ifs <;> pm_omega
          have hr20 := rowOf_le_twenty (vt := s0.slots 81) hctx0
          generalize rowOf s0.ctx (s0.slots 81) = r at hr20; interval_cases r <;> (simp +decide only [hw0, hw2, hunk0, ↓reduceIte]; split_ifs <;> rfl)
        rw [hkt0]; exact KeyCodeSpec.fail
      · rw [ite_eq_right hwt5]
        have hunk := unk_keyCodeSpec (auxBase := auxBase) (topEnd := topEnd) (p1 := p1) (key := key) (by pm_omega) hhi (by pm_omega) hgd0 hmd0
        have h100 : s0.msgDepth + s0.grpDepth ≠ 100 := by pm_omega
        have hwt4_k : (key &&& 7) = 4 → KeyCodeSpec auxBase topEnd p1 key s0 (spqrMFail topEnd s0) (unkWtEntry (key &&& 7)) :=
          fun h4 => by rw [h4]; exact KeyCodeSpec.fail
        have hskip_k : (key &&& 7) ≠ 4 → KeyCodeSpec auxBase topEnd p1 key s0 (spqrSkipNonEnd topEnd p1 (key >>> 3) (key &&& 7) s0) (unkWtEntry (key &&& 7)) :=
          unk_skip_spec (by pm_omega) hhi (by pm_omega)
        have htag_pos : 1 ≤ key >>> 3 := by rw [Nat.shiftRight_eq_div_pow]; pm_omega
        by_cases hc710 : s0.ctx = 7 ∨ s0.ctx = 10
        · exact schemaKeyCode_ctx7_10 hk8 hhi hwt5 h100 hvt0 hc710
        unfold spqrDispatchSchema keyTableCell; rw [ite_eq_right hk8]; dsimp only
        rcases (show (s0.ctx = 0 ∨ s0.ctx = 1 ∨ s0.ctx = 2 ∨ s0.ctx = 4 ∨ s0.ctx = 5 ∨ s0.ctx = 6 ∨
            s0.ctx = 11 ∨ s0.ctx = 12 ∨ s0.ctx = 13) ∨ (s0.ctx = 8 ∨ s0.ctx = 9) ∨ s0.ctx = 3 by pm_omega) with hStd | hLk | hc
        · rcases hStd with hc | hc | hc | hc | hc | hc | hc | hc | hc <;>
            (rw [hc] at em; simp +decide only [rowOf, hc, h100, ↓reduceIte]; split_ifs <;> first | exact KeyCodeSpec.fail | exact hwt4_k ‹_› | exact hskip_k ‹_› | (apply em _ _ _ (by decide) (by simp +decide only [encMT, encMTMode3, ↓reduceIte]) (by pm_omega)))
        · rcases hLk with hc | hc <;>
            (rw [hc] at em; simp +decide only [rowOf, hc, h100, ↓reduceIte]; split_ifs <;> first | exact KeyCodeSpec.fail | exact hwt4_k ‹_› | exact hskip_k ‹_› | (apply em _ _ _ (by decide) (by unfold encMT; simp +decide only [↓reduceIte]; split_ifs <;> pm_omega) (by decide)))
        · simp +decide only [rowOf, hc, ↓reduceIte]
          by_cases ht11 : key >>> 3 ≤ 11
          · rw [ite_eq_left ⟨htag_pos, ht11⟩, ite_eq_left ht11]
            by_cases hw2 : (key &&& 7) = 2
            · rw [ite_eq_left hw2, ite_eq_left hw2]
              simpa [encMT, encMTMode3, hc] using KeyCodeSpec.enterMode (auxBase := auxBase) (topEnd := topEnd) (p1 := p1) (key := key) (s0 := s0) 3 7 (key >>> 3) (by decide) (by simp [encMT, encMTMode3]; pm_omega)
            · rw [ite_eq_right hw2, ite_eq_right hw2]; exact KeyCodeSpec.fail
          · rw [ite_eq_right (fun h => ht11 h.2), ite_eq_right ht11]; exact hunk
  · unfold schemaKeyCode; rw [ite_eq_right hk126]; have hk8 : ¬ (key < 8) := by pm_omega
    by_cases hk128 : key < 128
    · rw [ite_eq_left hk128]
      have hwt_gt5 : 5 < (key &&& 7) := by rcases (show key = 126 ∨ key = 127 by pm_omega) with rfl | rfl <;> decide
      have hhi : key >>> 32 = 0 := by rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by pm_omega)]
      rw [ite_eq_right hk8, ite_eq_right (by pm_omega), ite_eq_left hwt_gt5]; exact KeyCodeSpec.fail
    · rw [ite_eq_right hk128]
      by_cases hhi0 : key >>> 32 = 0
      · rw [ite_eq_left hhi0, ite_eq_right hk8, ite_eq_right (by pm_omega)]
        by_cases hwt5 : 5 < (key &&& 7)
        · rw [ite_eq_left hwt5, show unkWtEntry (key &&& 7) = 0 by unfold unkWtEntry; split_ifs <;> pm_omega]; exact KeyCodeSpec.fail
        · rw [ite_eq_right hwt5]; have htag16 : 16 ≤ key >>> 3 := by rw [Nat.shiftRight_eq_div_pow]; pm_omega
          have hvt_enc : v1EncTag (s0.slots 81) ≤ 2 := by unfold v1EncTag; split <;> pm_omega
          have hvt_dec : v1DecTag (s0.slots 81) ≤ 3 := by unfold v1DecTag; split <;> pm_omega
          have hd_eq : spqrDispatchSchema topEnd p1 (key >>> 3) (key &&& 7) s0 =
              (if (key &&& 7) = 4 then spqrMFail topEnd s0 else if s0.msgDepth + s0.grpDepth = 100 then spqrMFail topEnd s0 else spqrSkipNonEnd topEnd p1 (key >>> 3) (key &&& 7) s0) := by
            unfold spqrDispatchSchema; dsimp only
            rcases (show s0.ctx = 0 ∨ s0.ctx = 1 ∨ s0.ctx = 2 ∨ s0.ctx = 3 ∨ s0.ctx = 4 ∨ s0.ctx = 5 ∨ s0.ctx = 6 ∨
                s0.ctx = 7 ∨ s0.ctx = 8 ∨ s0.ctx = 9 ∨ s0.ctx = 10 ∨ s0.ctx = 11 ∨ s0.ctx = 12 ∨ s0.ctx = 13 by pm_omega) with
              hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc <;> (simp +decide only [hc, ↓reduceIte]; repeat rw [ite_eq_right (by pm_omega)])
          rw [hd_eq]; exact unk_keyCodeSpec (by pm_omega) hhi0 (by pm_omega) hgd0 hmd0
      · rw [ite_eq_right hhi0, ite_eq_right hk8, ite_eq_left (by pm_omega)]; exact KeyCodeSpec.fail

/-! ## 4. 4-level unrolled submessage pop tail (`spqrPopTail_detTB`) -/

@[expose] def popRemSteps (bs : Bytes) (topEnd : Nat) : Nat → SpqrMState → Nat
  | 0, _ => 4
  | k + 1, s =>
    let s1 := spqrMStep bs topEnd s
    if s1.pos < s1.curEnd then 6 else if 0 < s1.msgDepth then 6 + popRemSteps bs topEnd k s1 else 7

@[expose] def popTailStepBound (bs : Bytes) (topEnd : Nat) (sMid : SpqrMState) : Nat :=
  if sMid.err ≠ 0 then 6 else if sMid.pos < sMid.curEnd then 1 else if sMid.msgDepth = 0 then 6
  else if ¬ (sMid.shift = 0 ∧ sMid.mode = 0 ∧ sMid.grpDepth = 0) then 26 else 11 + popRemSteps bs topEnd 3 sMid

private theorem encMT_le_bound {n : Nat} {s : SpqrMState} (auxBase : Nat) (hinv : SpqrMInv n s) :
    encMT auxBase s ≤ auxBase + 2600 := by
  have hm3 : encMTMode3 auxBase s.target s.nextVarTag ≤ auxBase + 2600 := by have := hinv.var_tag.2; unfold encMTMode3; split_ifs <;> pm_omega
  have hmt := hinv.mt_ok; unfold ValidModeTarget at hmt; have hlc := hinv.link_cnt.1
  have : s.mode = 4 → s.target ≤ 101 := fun h => by have := (hmt.2.2.2.1 h).1; pm_omega
  have : s.mode = 7 → s.target ≤ 93 := fun h => by have := (hmt.2.2.2.2.2.2.1 h).1; pm_omega
  unfold encMT; split_ifs <;> first | exact hm3 | pm_omega

local macro "PopInv" n:term:max s:term:max : term =>
  `((fun c => KC $n $s c ∧ c.data.regs t1 = 1 ∧ c.data.regs t3 = hp + 104 ∧ BS $n ($s).pos c))

private theorem popOne_detTB (o : Nat) (hb : BlockAt p o popOneCode)
    {n : Nat} (bs : Bytes) (s : SpqrMState) (hfit : Fits w (KB n)) (hinv : SpqrMInv n s)
    (hnlt : ¬ s.pos < s.curEnd) (hmd : 0 < s.msgDepth) (hsh : s.shift = 0) (hmo : s.mode = 0) (hgd : s.grpDepth = 0) :
    KTB o 4 (PopInv n s) (fun _ => PopInv n (spqrMStep bs n s)) 4 (fun _ => KB n) := by
  have hmd_le := spqrMInv_msgDepth_le hinv; have hlen := validMsgTiers_len hinv.tiers_ok
  rcases hstk : s.msgStk with _ | ⟨⟨pCtx, pEnd⟩, rest⟩
  · rw [hstk] at hlen; simp at hlen; pm_omega
  have hrest_len : rest.length = s.msgDepth - 1 := by rw [hstk, List.length_cons] at hlen; pm_omega
  have hpEnd_le : pEnd ≤ n := by have h := hinv.ends_ord; rw [hstk] at h; exact orderedEnds_le_top h.2.2
  rw [show spqrMStep bs n s = { s with ctx := pCtx, curEnd := pEnd, msgDepth := s.msgDepth - 1, msgStk := rest } by
    unfold spqrMStep; rw [ite_eq_right hnlt, ite_eq_left ⟨hsh, hmo, hgd⟩, hstk]; simp [hpEnd_le]]
  refine detTAt_intro fun c ⟨hc, ht1, ht3, hbs⟩ =>
    detTAt_csym_ns_end hb (by csym_run_d popOneCode)
      (by csym_eval [hc.reg_end, ht1]; (try repeat' with_reducible refine And.intro ?_ ?_); all_goals first | exact True.intro | (apply fits_mono hfit; pm_omega))
      (by csym_eval [hc.reg_end, ht1]; ktouch) (fun c1 hq1 hr1 hm1 => ?_) rfl rfl le_rfl
  have hms := hc.msg_stk; rw [hstk] at hms; obtain ⟨hm_ctx, hm_end, hms_rest⟩ := hms
  have ha1 : hp + 104 + 2 * s.msgDepth - 1 = hp + 104 + 2 * rest.length + 1 := by pm_omega
  have ha0 : hp + 104 + 2 * rest.length + 1 - 1 = hp + 104 + 2 * rest.length := by pm_omega
  exact ⟨spqrCore_sameMem hc hq1 hm1 (csym_reg_keep hr1 regHp) (csym_reg_keep hr1 regFp) (csym_reg_keep hr1 rW) (csym_reg_keep hr1 rMask)
      (by csym_reg hr1 [hc.reg_end, ht1]; pm_omega) ((csym_reg_keep hr1 rPos).trans hc.reg_pos)
      (by csym_reg hr1 [hc.reg_end, ht1]; rw [ha1]; exact hm_end) ((csym_reg_keep hr1 rMode).trans hc.reg_mode)
      (by csym_reg hr1 [hc.reg_end, ht1]; simp only [encCtx, hgd, ↓reduceIte]; rw [ha1, ha0]; exact hm_ctx)
      ((csym_reg_keep hr1 rShift).trans hc.reg_shift) (hSaved := fun h => absurd hgd h) (hMsg := hms_rest),
    (csym_reg_keep hr1 t1).trans ht1, (csym_reg_keep hr1 t3).trans ht3, fun h => smBufSync_sym (hbs h) hr1⟩

private theorem popStepIte_detTB {next : List (RAMInstr numRegs)} {nl : Nat} (k o : Nat)
    (hb : BlockAt p o (popOneCode ++ iteCode (.eq rPos rDepth) ([]) (iteCode (.lt t3 rEnd) ([]) next (o + 6)) (o + 4)))
    {n : Nat} (bs : Bytes) (s : SpqrMState) (hfit : Fits w (KB n)) (hinv : SpqrMInv n s)
    (herr : s.err = 0) (hnlt : ¬ s.pos < s.curEnd) (hmd : 0 < s.msgDepth) (hsh : s.shift = 0) (hmo : s.mode = 0) (hgd : s.grpDepth = 0)
    (hnl : next.length = nl := by rfl)
    (hNext : ∀ s1, s1 = spqrMStep bs n s → SpqrMInv n s1 → s1.err = 0 → ¬ s1.pos < s1.curEnd → 0 < s1.msgDepth →
      s1.shift = 0 → s1.mode = 0 → s1.grpDepth = 0 →
      KTB (o + 8) nl (PopInv n s1) (fun _ => PopInv n (spqrPopAll bs n (k + 1) s1))
        (popRemSteps bs n k s1) (fun _ => KB n)) :
    KTB o (8 + nl) (PopInv n s) (fun _ => PopInv n (spqrPopAll bs n (k + 2) s))
      (popRemSteps bs n (k + 1) s) (fun _ => KB n) := by
  set s1 := spqrMStep bs n s
  rw [show spqrPopAll bs n (k + 2) s = spqrPopAll bs n (k + 1) s1 by simp [spqrPopAll, hnlt, hmd, s1]]
  have hinv1 : SpqrMInv n s1 := (spqrMStep_preserves bs hinv (Or.inr hmd)).1
  have hf1 : s1.err = 0 ∧ s1.shift = 0 ∧ s1.mode = 0 ∧ s1.grpDepth = 0 := by
    dsimp only [s1]; unfold spqrMStep; rw [ite_eq_right hnlt, ite_eq_left ⟨hsh, hmo, hgd⟩]
    rcases s.msgStk.headD (0, n) with ⟨_, _⟩; exact ⟨herr, hsh, hmo, hgd⟩
  obtain ⟨hbPop, hbIte⟩ := spqr_split (oB := o + 4) (la := 4) hb
  change KTB _ _ _ _ (if s1.pos < s1.curEnd then 6 else if 0 < s1.msgDepth then 6 + popRemSteps bs n k s1 else 7) _
  refine detTAt_intro fun c0 h0 => detTAt_step_detTB (popOne_detTB (spec := spec) (M := M) o hbPop bs s hfit hinv hnlt hmd hsh hmo hgd)
    h0 le_rfl (fun c1 ⟨hc1, ht1_1, ht3_1, hbs1⟩ => ?_) rfl (by pm_omega) (by split_ifs <;> pm_omega)
  by_cases hlt1 : s1.pos < s1.curEnd
  · rw [show spqrPopAll bs n (k + 1) s1 = s1 by simp [spqrPopAll, hlt1], ite_eq_left hlt1]
    exact spqr_iteF hbIte (by simp only [condHolds, hc1.reg_pos, hc1.reg_depth, decide_eq_false_iff_not]; dsimp only [s1] at hlt1; pm_omega)
      (fun _ => detTAt_done ⟨hc1, ht1_1, ht3_1, hbs1⟩) rfl (by simp only [List.length_nil, iteCode_length, hnl]; try pm_omega)
  · rw [ite_eq_right hlt1]; have heq1 : s1.pos = s1.curEnd := by have := hinv1.pos_le; pm_omega
    refine spqr_iteT hbIte (by simp [condHolds, hc1.reg_pos, hc1.reg_depth]; dsimp only [s1] at heq1; exact heq1)
      (fun hbIn => ?_) rfl (by simp only [List.length_nil, iteCode_length, hnl]; try pm_omega) (by split_ifs <;> pm_omega)
    by_cases hmd1 : 0 < s1.msgDepth
    · rw [ite_eq_left hmd1]
      exact spqr_iteT hbIn (by simp [condHolds, ht3_1, hc1.reg_end]; dsimp only [s1] at hmd1; pm_omega)
        (fun _ => detTAt_step_detTB_end (hNext s1 rfl hinv1 hf1.1 hlt1 hmd1 hf1.2.1 hf1.2.2.1 hf1.2.2.2)
          ⟨hc1, ht1_1, ht3_1, hbs1⟩ le_rfl (fun _ h => h) (by simp only [List.length_nil]; try pm_omega) hnl.symm (by pm_omega))
        (by simp only [List.length_nil]; try pm_omega) (by simp only [List.length_nil, iteCode_length, hnl]; try pm_omega)
    · rw [ite_eq_right hmd1, show spqrPopAll bs n (k + 1) s1 = s1 by simp [spqrPopAll, hlt1, hmd1]]
      exact spqr_iteF hbIn (by simp [condHolds, ht3_1, hc1.reg_end]; dsimp only [s1] at hmd1; pm_omega)
        (fun _ => detTAt_done ⟨hc1, ht1_1, ht3_1, hbs1⟩) (by simp only [List.length_nil]; try pm_omega)
        (by simp only [List.length_nil, iteCode_length, hnl]; try pm_omega)

private theorem popLvl1_detTB (o : Nat) (hb : BlockAt p o (popLvl1 o))
    {n : Nat} (bs : Bytes) (s : SpqrMState) (hfit : Fits w (KB n)) (hinv : SpqrMInv n s)
    (herr : s.err = 0) (hnlt : ¬ s.pos < s.curEnd) (hmd : 0 < s.msgDepth) (hsh : s.shift = 0) (hmo : s.mode = 0) (hgd : s.grpDepth = 0) :
    KTB o 28 (PopInv n s) (fun _ => PopInv n (spqrPopAll bs n 4 s))
      (popRemSteps bs n 3 s) (fun _ => KB n) :=
  have hb2 : BlockAt p (o + 8) (popLvl2 (o + 8)) := iteThenBlk (iteThenBlk hb.right (by simp)) (by simp)
  have hb3 : BlockAt p (o + 16) (popLvl3 (o + 16)) := iteThenBlk (iteThenBlk hb2.right (by simp)) (by simp)
  have hb4 : BlockAt p (o + 24) popOneCode := iteThenBlk (iteThenBlk hb3.right (by simp)) (by simp)
  popStepIte_detTB (nl := 20) 2 o hb bs s hfit hinv herr hnlt hmd hsh hmo hgd rfl fun s1 _ hi1 he1 hn1 hm1 hs1 hmo1 hg1 =>
    popStepIte_detTB (nl := 12) 1 (o + 8) hb2 bs s1 hfit hi1 he1 hn1 hm1 hs1 hmo1 hg1 rfl fun s2 _ hi2 he2 hn2 hm2 hs2 hmo2 hg2 =>
      popStepIte_detTB (nl := 4) 0 (o + 16) hb3 bs s2 hfit hi2 he2 hn2 hm2 hs2 hmo2 hg2 rfl fun s3 _ hi3 _ hn3 hm3 hs3 hmo3 hg3 => by
        rw [show spqrPopAll bs n 1 s3 = spqrMStep bs n s3 by simp [spqrPopAll, hn3, hm3]]
        exact popOne_detTB (spec := spec) (M := M) (o + 24) hb4 bs s3 hfit hi3 hn3 hm3 hs3 hmo3 hg3

theorem spqrPopTail_detTB (o : Nat) (hb : BlockAt p o (spqrPopTail o))
    (bs : Bytes) (sMid : SpqrMState)
    (hw : 64 ≤ w) (hfit : Fits w (KB bs.length)) (hinv : SpqrMInv bs.length sMid) :
    let sOut := spqrPopAll bs bs.length 4 sMid
    KTB o 55 (fun c => KE bs.length sMid c ∧ BS bs.length sMid.pos c)
      (fun _ c' => KE bs.length sOut c' ∧ BS bs.length sOut.pos c')
      (popTailStepBound bs bs.length sMid) (fun _ => KB bs.length) := by
  dsimp only; refine detTAt_intro fun c0 ⟨hc0, hbs0⟩ => ?_
  by_cases herr_ne : sMid.err ≠ 0
  · obtain ⟨hpos, hce, hmd0, _⟩ := hinv.fail_state (by have := hinv.err_le; pm_omega)
    have hdone : spqrPopAll bs bs.length 4 sMid = sMid := by simp [spqrPopAll, show ¬ sMid.pos < sMid.curEnd by pm_omega, hmd0]
    unfold popTailStepBound; rw [ite_eq_left herr_ne]; have he0 := spqrErrInv_of_err hinv herr_ne hc0
    refine spqr_iteF hb (by simp [condHolds, he0.reg_pos, he0.reg_depth]) (fun hbS => ?_)
    obtain ⟨hbSL, hbSR⟩ := spqr_split (oB := o + 3) (la := 2)
      (show BlockAt p (o + 1) (spqrPopSlowPre ++ iteCode (.lt t3 rEnd) ([]) (spqrPopActive (o + 5)) (o + 3)) from hbS)
    refine detTAt_csym_ns 2 hbSL (by csym_run_d spqrPopSlowPre) (by csym_eval [goto, he0.reg_hp]; kfits hw hfit) (by csym_eval []) (fun c1 hq1 hr1 hm1 => ?_)
      rfl rfl (by change 2 ≤ 53; pm_omega)
    have hc1 := spqrCoreOrErr_sym_ns (c := goto c0 (o + 1)) hc0 hq1 hr1 hm1
    have he1' := spqrErrInv_of_err hinv herr_ne hc1; have ht3_1 : c1.data.regs t3 = hp + 104 := by csym_reg hr1 [goto, he0.reg_hp]
    exact spqr_iteF hbSR (by simp [condHolds, ht3_1, he1'.reg_end]) (fun _ => detTAt_done (by rw [hdone]; exact ⟨hc1, fun h => smBufSync_sym (hbs0 h) hr1⟩))
  · have herr : sMid.err = 0 := Classical.not_not.mp herr_ne; have hce := spqrMInv_curEnd_le hinv
    have hc0' : KC bs.length sMid c0 := by unfold SpqrCoreOrErr at hc0; rwa [ite_eq_left herr] at hc0
    unfold popTailStepBound; rw [ite_eq_right herr_ne]
    by_cases hlt : sMid.pos < sMid.curEnd
    · rw [ite_eq_left hlt, show spqrPopAll bs bs.length 4 sMid = sMid by simp [spqrPopAll, hlt]]
      exact spqr_iteT hb (by simp [condHolds, hc0'.reg_pos, hc0'.reg_depth, hlt]) (fun _ => detTAt_done ⟨hc0, hbs0⟩)
    · rw [ite_eq_right hlt]
      refine spqr_iteF hb (by simp [condHolds, hc0'.reg_pos, hc0'.reg_depth, hlt]) (fun hbS => ?_) (hT2 := by split_ifs <;> pm_omega)
      obtain ⟨hbSL, hbSR⟩ := spqr_split (oB := o + 3) (la := 2)
        (show BlockAt p (o + 1) (spqrPopSlowPre ++ iteCode (.lt t3 rEnd) ([]) (spqrPopActive (o + 5)) (o + 3)) from hbS)
      refine detTAt_csym_ns 2 hbSL (by csym_run_d spqrPopSlowPre) (by csym_eval [goto, hc0'.reg_hp]; kfits hw hfit) (by csym_eval []) (fun c1 hq1 hr1 hm1 => ?_)
        rfl rfl (by change 2 ≤ 53; pm_omega) (by split_ifs <;> pm_omega)
      have hc1 := spqrCore_sym_ns (c := goto c0 (o + 1)) hc0' hq1 hr1 hm1
      have ht3_1 : c1.data.regs t3 = hp + 104 := by csym_reg hr1 [goto, hc0'.reg_hp]
      have hbs1 : BS bs.length sMid.pos c1 := fun h => smBufSync_sym (hbs0 h) hr1
      by_cases hmd0 : sMid.msgDepth = 0
      · rw [ite_eq_left hmd0, show spqrPopAll bs bs.length 4 sMid = sMid by simp [spqrPopAll, hlt, hmd0]]
        exact spqr_iteF hbSR (by simp [condHolds, ht3_1, hc1.reg_end, hmd0]) (fun _ => detTAt_done ⟨spqrCoreOrErr_of_core hc1, hbs1⟩)
      · rw [ite_eq_right hmd0]; have hmd_pos : 0 < sMid.msgDepth := by pm_omega
        have hencMT_le := encMT_le_bound (KA bs.length) hinv; obtain ⟨vi, hvi, hsh_vi, _⟩ := hinv.shift_ok
        have hor2 : Fits w (((254 - encCtx (KA bs.length) sMid) ||| sMid.shift) ||| encMT (KA bs.length) sMid) :=
          Nat.or_lt_two_pow (Nat.or_lt_two_pow (fits_64 hw (by pm_omega)) (fits_64 hw (by pm_omega))) (fits_mono hfit (by pm_omega))
        have hor1 : Fits w ((254 - encCtx (KA bs.length) sMid) ||| sMid.shift) :=
          Nat.or_lt_two_pow (fits_64 hw (by pm_omega)) (fits_64 hw (by pm_omega))
        let gval := ((254 - encCtx (KA bs.length) sMid) ||| sMid.shift) ||| encMT (KA bs.length) sMid
        have hgval_iff : gval < 1 ↔ (sMid.shift = 0 ∧ sMid.mode = 0 ∧ sMid.grpDepth = 0) := by
          have := hinv.depth_le
          have hsub0 : 254 - encCtx (KA bs.length) sMid = 0 ↔ sMid.grpDepth = 0 := by
            unfold encCtx; by_cases hgd : sMid.grpDepth = 0 <;> [rw [ite_eq_left hgd]; rw [ite_eq_right hgd]] <;> constructor <;> intro <;> pm_omega
          rw [show (gval < 1) ↔ gval = 0 by pm_omega]; dsimp only [gval]
          rw [Nat.or_eq_zero_iff, Nat.or_eq_zero_iff, hsub0, encMT_eq_zero_iff hinv.mt_ok.1]; tauto
        refine spqr_iteT hbSR (by simp [condHolds, ht3_1, hc1.reg_end]; pm_omega) (fun hbA => ?_) (hT1 := by split_ifs <;> pm_omega)
        obtain ⟨hbAL, hbAR⟩ := spqr_split (oB := o + 10) (la := 5)
          (by simpa only [spqrPopActive, spqrPopGuardIte, List.length_nil, Nat.add_zero, Nat.add_assoc] using hbA :
            BlockAt p (o + 5) (spqrPopGuardPre ++ iteCode (.lt t2 t1) spqrFailCode (popLvl1 (o + 26)) (o + 10)))
        refine detTAt_reidx (o' := o + 5) (L' := 49) (T' := _) ?_ (by simp only [List.length_nil]) rfl le_rfl
        refine detTAt_csym_ns 5 hbAL (by csym_run_d spqrPopGuardPre)
          (by csym_eval [goto, hc1.reg_acc, hc1.reg_shift, hc1.reg_mode]; kfits hw hfit) (by csym_eval []) (fun c2 hq2 hr2 hm2 => ?_)
          rfl rfl (by pm_omega) (by split_ifs <;> pm_omega)
        have hc2 := spqrCore_sym_ns (c := goto c1 (o + 5)) hc1 hq2 hr2 hm2
        have ht1_2 : c2.data.regs t1 = 1 := by csym_reg hr2 []
        have ht2_2 : c2.data.regs t2 = gval := by csym_reg hr2 [goto, hc1.reg_acc, hc1.reg_shift, hc1.reg_mode, gval]
        have ht3_2 : c2.data.regs t3 = hp + 104 := (csym_reg_keep hr2 t3).trans ht3_1
        have hbs2 : BS bs.length sMid.pos c2 := fun h => smBufSync_sym (hbs1 h) hr2
        by_cases hok : sMid.shift = 0 ∧ sMid.mode = 0 ∧ sMid.grpDepth = 0
        · rw [ite_eq_right (not_not.mpr hok)]
          exact spqr_iteT hbAR (by simp [condHolds, ht2_2, ht1_2, hgval_iff.mpr hok]) (fun hbL1 =>
            detTAt_step_detTB_end (popLvl1_detTB (spec := spec) (M := M) (o + 26)
              (by simpa only [spqrFailCode_length, Nat.add_assoc] using hbL1) bs sMid hfit hinv herr hlt hmd_pos hok.1 hok.2.1 hok.2.2)
            ⟨hc2, ht1_2, ht3_2, hbs2⟩ le_rfl (fun _ ⟨hc', _, _, hbs'⟩ => ⟨spqrCoreOrErr_of_core hc', hbs'⟩)
            (by change o + 10 + 14 + 2 = o + 26; pm_omega) rfl (by pm_omega))
        · rw [ite_eq_left hok]
          have hpop_fail : spqrPopAll bs bs.length 4 sMid = spqrMFail bs.length sMid := by
            simp only [spqrPopAll, hlt, not_false_eq_true, hmd_pos, and_self, ↓reduceIte]
            rw [show spqrMStep bs bs.length sMid = spqrMFail bs.length sMid by unfold spqrMStep; rw [ite_eq_right hlt, ite_eq_right hok]]; simp [spqrMFail]
          exact spqr_iteF hbAR (by simp [condHolds, ht2_2, ht1_2]; exact fun h => hok (hgval_iff.mp (by pm_omega))) (fun hbF =>
            spqrFailCode_sym hbF hw hfit (le_trans hinv.pos_le hce) hc2 (fun _ _ => rfl)
              (fun _ hce' _ _ _ _ => by rw [hpop_fail]; exact ⟨hce', fun h => by simp [spqrMFail] at h⟩) rfl (by pm_omega))

/-! ## 5. Key dispatch (`fusePosChk`, `skipFixedArm`, `schemaDispBody`, `groupDispBody`, `keyDisp`) -/

@[expose] def KeyDispPost (w fp hp x q0 : Nat) (m0 : Nat → Nat) (bs : Bytes) (s1 : SpqrMState) (c' : RAMCfg numRegs) : Prop :=
  if s1.err = 0 ∧ s1.mode ≠ 0 ∧ s1.pos < s1.curEnd ∧ (bs.getD s1.pos 0#8).toNat < 128 then
    SpqrCoreInv w fp hp x bs.length q0 m0 { s1 with pos := s1.pos + 1 } c'.queries c'.data.regs c'.data.mem ∧
    c'.data.regs regFp ≤ hp + 256 + 3 * s1.pos ∧ c'.data.mem hp ≤ 1 + s1.pos ∧
    c'.data.regs t1 = (bs.getD s1.pos 0#8).toNat ∧ c'.data.regs t2 = 128 ∧
    (s1.pos + 1 < bs.length → SmBufSync w x m0 (s1.pos + 1) c')
  else
    let sMid := if s1.err = 0 ∧ s1.mode ≠ 0 ∧ s1.pos < s1.curEnd then spqrMStep bs bs.length s1 else s1
    SpqrCoreOrErr w fp hp x bs.length q0 m0 sMid c'.queries c'.data.regs c'.data.mem ∧
    c'.data.regs t2 = 0 ∧ (sMid.pos < bs.length → SmBufSync w x m0 sMid.pos c')

local notation "KP" => KeyDispPost w fp hp x q0 m0

@[expose] def keyDispStepBound (w : Nat) (bs : Bytes) (key : Nat) (s : SpqrMState) : Nat :=
  let p1 := s.pos + 1; let s1 := spqrFinishKey bs.length p1 key s; let wt := key &&& 7
  let rb := if 9 < w - (9 * p1) % w then 10 else 20; let b2 := (bs.getD p1 0#8).toNat
  if s1.err ≠ 0 then 54
  else if s.grpDepth = 0 then
    let lk := if key < 126 then 0 else 12
    if s1.mode ≠ 0 then if ¬ (p1 < s.curEnd) then 11 + lk else if b2 < 128 then 11 + lk + rb else 18 + lk + rb
    else if wt = 3 then 20 + lk else if wt = 5 then 37 + lk else 38 + lk
  else
    if wt = 4 then 12 else if wt = 3 then 27
    else if s1.mode ≠ 0 then if ¬ (p1 < s.curEnd) then 34 else if b2 < 128 then 34 + rb else 41 + rb
    else if wt = 5 then 57 else 58

private theorem keyDispPost_of_fail {bs : Bytes} {s0 : SpqrMState} {c' : RAMCfg numRegs}
    (hce : KE bs.length (spqrMFail bs.length s0) c') (ht2 : c'.data.regs t2 = 0) :
    KP bs (spqrMFail bs.length s0) c' := by
  unfold KeyDispPost; simp only [spqrMFail, Nat.one_ne_zero, false_and, ↓reduceIte]; exact ⟨hce, ht2, fun h => by pm_omega⟩

private theorem keyDispPost_of_modeZero {bs : Bytes} {s1 : SpqrMState} {c' : RAMCfg numRegs}
    (hm0 : s1.mode = 0) (hc : KC bs.length s1 c') (ht2 : c'.data.regs t2 = 0) (hbs : BS bs.length s1.pos c') :
    KP bs s1 c' := by
  unfold KeyDispPost; simp only [hm0, ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte]; exact ⟨spqrCoreOrErr_of_core hc, ht2, hbs⟩

private theorem kAt_fail {o L T : Nat} {bs : Bytes} {s0 s1 : SpqrMState} {c : RAMCfg numRegs}
    (hb : BlockAt p o spqrFailCode) (hw : 64 ≤ w) (hfit : Fits w (KB bs.length)) (hpos : s0.pos ≤ bs.length)
    (hs1 : s1 = spqrMFail bs.length s0) (hc : KC bs.length s0 c) (hL : 14 = L := by pm_omega) (hT : 14 ≤ T := by pm_omega) :
    KDT o L c (KP bs s1) T (KB bs.length) :=
  spqrFailCode_sym hb hw hfit hpos hc (fun _ _ => rfl) (fun _ hce' _ _ _ ht2 => by rw [hs1]; exact keyDispPost_of_fail hce' ht2) hL hT

private theorem tag_shl3_or4 (g : Nat) : ((g <<< 3) ||| 4) = 8 * g + 4 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  rcases i with _ | _ | _ | k
  · simp [Nat.testBit_zero]; pm_omega
  · simp [Nat.testBit_succ, Nat.testBit_zero, show (8 * g + 4) / 2 = 4 * g + 2 by pm_omega]; pm_omega
  · simp [Nat.testBit_succ, Nat.testBit_zero, show (8 * g + 4) / 2 = 4 * g + 2 by pm_omega, show (4 * g + 2) / 2 = 2 * g + 1 by pm_omega]
  · simp [Nat.testBit_succ, show (8 * g + 4) / 2 = 4 * g + 2 by pm_omega, show (4 * g + 2) / 2 = 2 * g + 1 by pm_omega, show (2 * g + 1) / 2 = g by pm_omega]

private theorem startGrp_key_add1 {key : Nat} (hwt : key &&& 7 = 3) : key + 1 = (((key >>> 3) <<< 3) ||| 4) := by
  have hm : key % 8 = 3 := by have h := and_two_pow_sub_one key 3; simp at h; pm_omega
  rw [tag_shl3_or4, Nat.shiftRight_eq_div_pow]; have := Nat.div_add_mod key 8; pm_omega

private theorem endGrp_key_iff {key g : Nat} (hg1 : 1 ≤ g) (hg29 : g < 2 ^ 29) :
    key = ((g <<< 3) ||| 4) ↔ (8 ≤ key ∧ key >>> 32 = 0 ∧ (key &&& 7) = 4 ∧ key >>> 3 = g) := by
  rw [tag_shl3_or4, show key &&& 7 = key % 8 by simpa using and_two_pow_sub_one key 3, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  exact ⟨fun hk => by subst hk; pm_omega, fun ⟨_, _, hm, hd⟩ => by have := Nat.div_add_mod key 8; pm_omega⟩

private theorem unkLookup_detTB (o : Nat) (hb : BlockAt p o unkLookupCode)
    {n : Nat} (key : Nat) (s0 : SpqrMState) (hw : 64 ≤ w) (hfit : Fits w (KB n)) (hm0 : s0.mode = 0) :
    KTB o 7 (fun c => KC n s0 c ∧ c.data.regs t1 = key ∧ BS n s0.pos c)
      (fun _ c' => KU n s0 c' ∧ c'.data.regs rMode = unkWtEntry (key &&& 7) ∧ c'.data.regs t1 = key ∧ BS n s0.pos c')
      7 (fun _ => KB n) :=
  let _ := hw
  detTAt_intro fun c ⟨hc, ht1, hbs⟩ =>
    detTAt_csym_ns_end hb (by csym_run_d unkLookupCode)
      (by have : (key &&& 7) < 8 := key_and_7_lt; csym_eval [hc.reg_hp, ht1, hc.tbl_rel.unk_cached]; kfits hw hfit)
      (by have : (key &&& 7) < 8 := key_and_7_lt; csym_eval [hc.reg_hp, ht1, hc.tbl_rel.unk_cached]; ktouch)
      (fun _ hq1 hr1 hm1 => ⟨spqrCore_to_upd0_sym hc hm0 hq1 hr1 hm1,
        by csym_reg hr1 [hc.reg_hp, ht1, hc.tbl_rel.unk_cached, hc.tbl_rel.unk_cells (key &&& 7) key_and_7_lt],
        (csym_reg_keep hr1 t1).trans ht1, fun h => smBufSync_sym (hbs h) hr1⟩) rfl rfl le_rfl

private theorem fusePosChk_detTB (o : Nat) (hb : BlockAt p o (fusePosChk o))
    {hb0 : Nat} (bs : Bytes) (s1 : SpqrMState)
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs)) (hfit : Fits w (KB bs.length))
    (herr : s1.err = 0) (hm : s1.mode ≠ 0) (hsh : s1.shift = 0) (hacc : s1.acc = 0) (hce : s1.curEnd ≤ bs.length) :
    let rb := if 9 < w - (9 * s1.pos) % w then 10 else 20; let b2 := (bs.getD s1.pos 0#8).toNat
    KTB o 38 (fun c => KC bs.length s1 c ∧ BS bs.length s1.pos c)
      (fun _ c' => KP bs s1 c')
      (if ¬ (s1.pos < s1.curEnd) then 3 else if b2 < 128 then 3 + rb else 10 + rb) (fun _ => KB bs.length) := by
  dsimp only; set rb := if 9 < w - (9 * s1.pos) % w then 10 else 20
  refine detTAt_intro fun c0 ⟨hc0, hbs0⟩ => ?_
  by_cases hlt : s1.pos < s1.curEnd
  · rw [ite_eq_right (not_not.mpr hlt)]; have hpos_lt : s1.pos < bs.length := lt_of_lt_of_le hlt hce
    set b2 := (bs.getD s1.pos 0#8).toNat; have hb2_lt256 : b2 < 256 := (bs.getD s1.pos 0#8).isLt
    have hrb_ge : 10 ≤ rb := by dsimp only [rb]; split_ifs <;> decide
    refine spqr_iteT hb (by simp [condHolds, hc0.reg_pos, hc0.reg_depth, hlt]) (fun hbIn => ?_) (hT1 := by split_ifs <;> pm_omega)
    obtain ⟨hbInL, hbInR⟩ := spqr_split (oB := o + 30) (la := 27)
      (by unfold fuseRead2Inner fuseContIte at hbIn; simpa only [c0_t2, List.length_cons, List.length_nil, List.append_assoc, Nat.add_assoc] using hbIn :
        BlockAt p (o + 3) ((readByteBlock (o + 3) ++ c128_t2) ++ iteCode (.lt t1 t2) contFirstCode ([]) (o + 30)))
    obtain ⟨hbRB, hb128⟩ := spqr_split (oB := o + 29) (la := 26) hbInL
    refine detTAt_step_detTB (readByte_detTB (spec := spec) (M := M) (o + 3) hbRB (B := KB bs.length) hw hBlob hpos_lt (fits_mono hfit (by pm_omega)) (by pm_omega))
      ⟨hc0.reg_w, hc0.reg_mask, hc0.reg_pos, hbs0 hpos_lt, hc0.mem_low⟩ le_rfl (fun c1 ⟨hq, hmem, hP, ht1, hk, hbs1⟩ => ?_)
      (by change o + 1 + 2 = o + 3; pm_omega) (by change 26 ≤ 35; pm_omega) (by dsimp only [rb]; split_ifs <;> pm_omega)
    have hc1 := spqrCore_of_advPos hc0 hq hmem hP (by pm_omega) hk
    refine detTAt_reidx (o' := o + 29) (L' := 9) (T' := _) ?_ (by pm_omega) (by simp only [SpqrStateParse.fuseRead2Inner_length]) le_rfl
    refine kAt_const hb128 hw hc1 (fun c2 hc2 ht2_2 ht1_2 hfp2 hm2 hsync2 => ?_) (hT := by dsimp only [rb]; split_ifs <;> pm_omega)
    have ht1_2' : c2.data.regs t1 = b2 := ht1_2.trans ht1
    by_cases hb2_lt : b2 < 128
    · rw [ite_eq_left hb2_lt]
      exact spqr_iteT hbInR (by simp [condHolds, ht1_2', ht2_2, hb2_lt]) (fun _ => detTAt_done (by
        unfold KeyDispPost; rw [ite_eq_left ⟨herr, hm, hlt, hb2_lt⟩]; dsimp only [goto]
        exact ⟨hc2, by rw [hfp2, hk.2.1]; exact hc0.hp_dyn_hi, by rw [hm2, hmem]; exact hc0.v1_rel.gen_pos.2, ht1_2', ht2_2, fun _ => hsync2 _ hbs1⟩))
        (hT1 := by dsimp only [rb]; split_ifs <;> pm_omega)
    · rw [ite_eq_right hb2_lt]
      have hstep_eq : spqrMStep bs bs.length s1 = { s1 with pos := s1.pos + 1, acc := b2 - 128, shift := 7 } := by
        unfold spqrMStep; rw [ite_eq_left hlt]; dsimp only
        rw [ite_eq_right hb2_lt, ite_eq_right (show s1.shift ≠ 63 by pm_omega), hacc, hsh, ← sub_128_eq_and_127 (by pm_omega) hb2_lt256]; simp
      refine spqr_iteF hbInR (by simp [condHolds, ht1_2', ht2_2, hb2_lt]) (fun hbCF => ?_) (hT2 := by dsimp only [rb]; split_ifs <;> pm_omega)
      refine detTAt_csym_end hbCF (by csym_run_d contFirstCode) (by csym_eval [goto, hc2.reg_hp, ht1_2', ht2_2]; kfits hw hfit)
        (by csym_eval [goto, hc2.reg_hp]; ktouch) (fun c3 hq3 hr3 hm3 => ?_) rfl rfl (by simp only [SpqrStateParse.contFirstCode_length]; dsimp only [rb]; split_ifs <;> pm_omega)
      csym_eval [goto, hc2.reg_hp, ht1_2', ht2_2] at hm3
      unfold KeyDispPost; rw [ite_eq_right (fun h => hb2_lt h.2.2.2)]; dsimp only; rw [ite_eq_left ⟨herr, hm, hlt⟩, hstep_eq]
      exact ⟨spqrCoreOrErr_of_core (spqrCore_sym_upd_acc_shift hc2 hq3 hr3 hm3 (by csym_reg hr3 [])), by csym_reg hr3 [], fun _ => smBufSync_sym (hsync2 _ hbs1) hr3⟩
  · rw [ite_eq_left hlt]
    refine spqr_iteF hb (by simp [condHolds, hc0.reg_pos, hc0.reg_depth, hlt]) (fun hb0 => ?_)
    refine detTAt_csym_ns_end hb0 (by csym_run_d c0_t2) (by csym_eval []; exact fits_64 hw (by pm_omega)) (by csym_eval []) (fun c1 hq1 hr1 hm1 => ?_) rfl rfl le_rfl
    unfold KeyDispPost; rw [ite_eq_right (fun h => hlt h.2.2.1)]; dsimp only; rw [ite_eq_right (fun h => hlt h.2.2)]
    exact ⟨spqrCoreOrErr_of_core (spqrCore_sym_ns hc0 hq1 hr1 hm1), by csym_reg hr1 [], fun h => smBufSync_sym (hbs0 h) hr1⟩

private theorem skipFixedBy_detTB (o : Nat) (hb : BlockAt p o (skipFixedBy o))
    {hb0 : Nat} (k rm : Nat) (bs : Bytes) (s0 : SpqrMState)
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs)) (hfit : Fits w (KB bs.length))
    (hm0 : s0.mode = 0) (hpos_le : s0.pos ≤ s0.curEnd) (hce : s0.curEnd ≤ bs.length) (hk8 : k ≤ 8) :
    let s1 := if s0.curEnd - s0.pos < k then spqrMFail bs.length s0 else { s0 with pos := s0.pos + k }
    KTB o 34 (fun c => KU bs.length s0 c ∧ c.data.regs rMode = rm ∧ c.data.regs t2 = k)
      (fun _ c' => KP bs s1 c') (if s0.curEnd - s0.pos < k then 16 else 20) (fun _ => KB bs.length) := by
  dsimp only; have hw0 : 0 < w := by pm_omega
  obtain ⟨_, _, hxh⟩ := blob_facts hw0 hBlob
  obtain ⟨hbPre, hbIte⟩ := spqr_split (oB := o + 1) (la := 1) hb
  refine detTAt_intro fun c0 ⟨hc0, _, ht2_0⟩ => ?_
  have hD0 := ku_reg (by decide) hc0.reg_depth; have hP0 := ku_reg (by decide) hc0.reg_pos
  refine detTAt_csym_ns 1 hbPre (by csym_run_d subPosPre) (by csym_eval [hD0, hP0]; exact fits_mono hfit (by pm_omega))
    (by csym_eval []) (fun c1 hq1 hr1 hm1 => ?_) rfl rfl (by pm_omega) (by split_ifs <;> pm_omega)
  have hc1 := spqrCore_upd0_sym_ns hc0 hq1 hr1 hm1
  have ht2_1 : c1.data.regs t2 = k := (csym_reg_keep hr1 t2).trans ht2_0
  have ht3_1 : c1.data.regs t3 = s0.curEnd - s0.pos := by csym_reg hr1 [hD0, hP0]
  by_cases hlt : s0.curEnd - s0.pos < k
  · rw [ite_eq_left hlt, ite_eq_left hlt]
    exact spqr_iteT hbIte (by simp [condHolds, ht3_1, ht2_1, hlt]) (fun hbF =>
      spqrFailCode_sym hbF hw hfit (le_trans hpos_le hce) hc1 (fun u hu => (Function.update_of_ne hu _ _).symm)
        (fun _ hce' _ _ _ ht2 => keyDispPost_of_fail hce' ht2) rfl (by pm_omega))
  · rw [ite_eq_right hlt, ite_eq_right hlt]
    have hH1 := ku_reg (by decide) hc1.reg_hp; have hW1 := ku_reg (by decide) hc1.reg_w
    have hM1 := ku_reg (by decide) hc1.reg_mask; have hP1 := ku_reg (by decide) hc1.reg_pos
    have hle_div : (9 * (s0.pos + k)) / w ≤ (9 * bs.length) / w := Nat.div_le_div_right (by pm_omega)
    have hmem_src := hc1.mem_low _ (show x + 1 + (9 * (s0.pos + k)) / w < hp by pm_omega)
    have hmod_lt : (9 * (s0.pos + k)) % w < w := Nat.mod_lt _ hw0; have hfp : Fits w (9 * (s0.pos + k)) := fits_mono hfit (by pm_omega)
    have hmw : (c1.data.mem (x + 1 + (9 * (s0.pos + k)) / w) &&& (2 ^ w - 1)) < 2 ^ w := by rw [and_two_pow_sub_one]; exact Nat.mod_lt _ (Nat.two_pow_pos w)
    refine spqr_iteF hbIte (by simp [condHolds, ht3_1, ht2_1, hlt]) (fun hbOk => ?_)
    refine detTAt_csym_ns_end hbOk (by csym_run_d skipFixedOk)
      (by csym_eval [goto, hH1, hW1, hM1, hP1, ht2_1, hc1.x1_slot]
          (try repeat' with_reducible refine And.intro ?_ ?_); all_goals first
            | exact True.intro | exact hmw | exact fits_mono hmw (Nat.shiftRight_le _ _) | exact fits_mono hfp (Nat.div_le_self _ _)
            | exact fits_mono Nat.lt_two_pow_self (le_of_lt hmod_lt) | exact fits_mono Nat.lt_two_pow_self (Nat.sub_le _ _) | (apply fits_mono hfit; pm_omega))
      (by csym_eval [goto, hH1, hW1, hP1, ht2_1, hc1.x1_slot]; ktouch) (fun c2 hq2 hr2 hm2 => ?_) rfl rfl le_rfl
    dsimp only [goto] at hq2 hr2 hm2
    exact keyDispPost_of_modeZero hm0
      (spqrCore_sameMem hc1 hq2 hm2 (by rw [csym_reg_keep hr2 regHp, Function.update_of_ne (by decide)])
        (by rw [csym_reg_keep hr2 regFp, Function.update_of_ne (by decide)]) (by rw [csym_reg_keep hr2 rW, Function.update_of_ne (by decide)])
        (by rw [csym_reg_keep hr2 rMask, Function.update_of_ne (by decide)]) ((csym_reg_keep hr2 rEnd).trans (ku_reg (by decide) hc1.reg_end))
        (by csym_reg hr2 [hP1, ht2_1]) ((csym_reg_keep hr2 rDepth).trans (ku_reg (by decide) hc1.reg_depth))
        (by csym_reg hr2 []; simp [encMT, hm0]) ((csym_reg_keep hr2 rAcc).trans (ku_reg (by decide) hc1.reg_acc))
        ((csym_reg_keep hr2 rShift).trans (ku_reg (by decide) hc1.reg_shift))
        (hPosLe := by dsimp; pm_omega) (hSaved := hc1.saved_ctx) (hMsg := hc1.msg_stk) (hGrp := hc1.grp_stk))
      (by csym_reg hr2 [])
      (fun _ => ⟨by csym_reg hr2 [hH1, hW1, hM1, hP1, ht2_1, hc1.x1_slot, hmem_src],
        by csym_reg hr2 [hH1, hW1, hM1, hP1, ht2_1, hc1.x1_slot, hmem_src],
        by csym_reg hr2 [hH1, hW1, hM1, hP1, ht2_1, hc1.x1_slot, hmem_src]⟩)

private theorem skipFixedArm_detTB (o : Nat) (hb : BlockAt p o (skipFixedArm o))
    {hb0 : Nat} (rm : Nat) (bs : Bytes) (s0 : SpqrMState)
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs)) (hfit : Fits w (KB bs.length))
    (hm0 : s0.mode = 0) (hpos_le : s0.pos ≤ s0.curEnd) (hce : s0.curEnd ≤ bs.length) :
    let k := if rm = 2 then 4 else 8
    let s1 := if s0.curEnd - s0.pos < k then spqrMFail bs.length s0 else { s0 with pos := s0.pos + k }
    KTB o 39 (fun c => KU bs.length s0 c ∧ c.data.regs rMode = rm)
      (fun _ c' => KP bs s1 c')
      (if s0.curEnd - s0.pos < k then (if rm = 2 then 19 else 20) else (if rm = 2 then 23 else 24)) (fun _ => KB bs.length) := by
  dsimp only; set k := if rm = 2 then 4 else 8; have hk8 : k ≤ 8 := by dsimp [k]; split_ifs <;> decide
  obtain ⟨hbPre, hbBy⟩ := spqr_split (oB := o + 5) (la := 5) hb; obtain ⟨hbC, hbCh⟩ := spqr_split (oB := o + 1) (la := 1) hbPre
  refine detTAt_intro fun c0 ⟨hc0, hrm0⟩ => kAt_const_upd0 hbC hw hc0 (fun c1 hc1 ht3_1 hrm1 _ _ => ?_) (hT := by split_ifs <;> pm_omega)
  have hrm1' : c1.data.regs rMode = rm := hrm1.trans hrm0
  have hArm : ∀ (pcA T : Nat) (wrap : RAMCfg numRegs → RAMCfg numRegs), (∀ c, (wrap c).queries = c.queries ∧ (wrap c).data = c.data) →
      BlockAt p pcA [.const t2 k] → (if s0.curEnd - s0.pos < k then 16 else 20) ≤ T →
      KDT pcA 1 (goto c1 pcA) (fun c2 => KDT (o + 1 + 4) 34 (wrap c2)
        (KP bs (if s0.curEnd - s0.pos < k then spqrMFail bs.length s0 else { s0 with pos := s0.pos + k })) T (KB bs.length)) 1 (KB bs.length) := by
    intro pcA T wrap hwr hbK hTK
    refine detTAt_csym_ns_end hbK (by csym_run) (by csym_eval []; exact fits_64 hw (by pm_omega)) (by csym_eval []) (fun c2 hq2 hr2 hm2 => ?_) rfl rfl le_rfl
    have ⟨hwq, hwd⟩ := hwr c2
    exact detTAt_reidx (detTAt_step_detTB_end (skipFixedBy_detTB (spec := spec) (M := M) (o + 5) hbBy k rm bs s0 hw hBlob hfit hm0 hpos_le hce hk8)
      ⟨by rw [hwq, hwd]; exact spqrCore_upd0_sym_ns hc1 hq2 hr2 hm2,
       by rw [hwd]; exact (csym_reg_keep hr2 rMode).trans hrm1', by rw [hwd]; csym_reg hr2 []⟩ le_rfl (fun _ h => h) rfl rfl hTK) (by pm_omega) rfl le_rfl
  by_cases h2 : rm = 2
  · exact detTAt_ite_true_seq (lIte := 4) (tT := 1) hbCh (by simp [condHolds, hrm1', ht3_1, h2])
      (fun hb4 => hArm _ _ id (fun _ => ⟨rfl, rfl⟩) (by simpa [k, h2, c4_t2] using hb4) (by simp only [h2, ↓reduceIte]; split_ifs <;> pm_omega))
      rfl rfl (by pm_omega) (by simp only [h2, ↓reduceIte]; split_ifs <;> pm_omega)
  · exact detTAt_ite_false_seq (lIte := 4) (tE := 1) hbCh (by simp [condHolds, hrm1', ht3_1, h2])
      (fun hb8 => hArm _ _ (fun c => goto c (o + 1 + 4)) (fun _ => ⟨rfl, rfl⟩) (by simpa [k, h2, c8_t2] using hb8) (by simp only [h2, ↓reduceIte]; split_ifs <;> pm_omega))
      rfl rfl (by pm_omega) (by simp only [h2, ↓reduceIte]; split_ifs <;> pm_omega)

private theorem keyTailOtherIte_detTB (o : Nat)
    (hb : BlockAt p o (iteCode (.eq rMode rShift) (skipFixedArm (o + 1)) spqrFailCode o))
    {hb0 : Nat} (rm : Nat) (bs : Bytes) (s0 : SpqrMState)
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs)) (hfit : Fits w (KB bs.length))
    (hm0 : s0.mode = 0) (hsh0 : s0.shift = 0) (hpos_le : s0.pos ≤ s0.curEnd) (hce : s0.curEnd ≤ bs.length) (hrm : rm = 0 ∨ rm = 2 ∨ rm = 3) :
    let s1 := if rm = 0 then spqrMFail bs.length s0 else let k := if rm = 2 then 4 else 8
              if s0.curEnd - s0.pos < k then spqrMFail bs.length s0 else { s0 with pos := s0.pos + k }
    KTB o 55 (fun c => KU bs.length s0 c ∧ c.data.regs rMode = rm) (fun _ c' => KP bs s1 c')
      (if rm = 0 then 15 else let k := if rm = 2 then 4 else 8
       if s0.curEnd - s0.pos < k then (if rm = 2 then 21 else 22) else (if rm = 2 then 25 else 26)) (fun _ => KB bs.length) := by
  dsimp only; refine detTAt_intro fun c0 ⟨hc0, hrm0⟩ => ?_
  have hSh : c0.data.regs rShift = 0 := (ku_reg (by decide) hc0.reg_shift).trans hsh0
  rcases hrm with rfl | h23
  · simp only [↓reduceIte]
    have hc0' : KC bs.length s0 c0 := by
      rwa [show Function.update c0.data.regs rMode 0 = c0.data.regs by ext r; by_cases hr : r = rMode <;> simp [hr, hrm0]] at hc0
    exact spqr_iteT hb (by simp [condHolds, hrm0, hSh]) (fun hbF => kAt_fail hbF hw hfit (le_trans hpos_le hce) rfl hc0' rfl (by pm_omega))
  · have hrm_ne0 : rm ≠ 0 := by pm_omega
    rw [ite_eq_right hrm_ne0, ite_eq_right hrm_ne0]
    exact spqr_iteF hb (by simp [condHolds, hrm0, hSh, hrm_ne0]) (fun hbS =>
      detTAt_step_detTB_end (skipFixedArm_detTB (spec := spec) (M := M) (o + 1) hbS rm bs s0 hw hBlob hfit hm0 hpos_le hce)
        ⟨hc0, hrm0⟩ le_rfl (fun _ h => h) rfl rfl (by split_ifs <;> pm_omega)) (hT2 := by split_ifs <;> pm_omega)

private theorem schemaLookupIte_detTB (o : Nat) (hb : BlockAt p o (schemaLookupIte o))
    {n : Nat} (key : Nat) (s0 : SpqrMState) (hw : 64 ≤ w) (hfit : Fits w (KB n))
    (hk_lt64 : key < 2 ^ 64) (hgd0 : s0.grpDepth = 0) (hm0 : s0.mode = 0) (hsh0 : s0.shift = 0) (hctx : s0.ctx ≤ 13) :
    KTB o 20 (fun c => KC n s0 c ∧ c.data.regs t1 = key ∧ c.data.regs t2 = 126 ∧ BS n s0.pos c)
      (fun _ c' => KU n s0 c' ∧ c'.data.regs rMode = schemaKeyCode (KA n) s0 key ∧ c'.data.regs t1 = key ∧ BS n s0.pos c')
      (if key < 126 then 3 else 15) (fun _ => KB n) := by
  have hC0At : ∀ (o0 : Nat) (c : RAMCfg numRegs), BlockAt p o0 c0_rMode → schemaKeyCode (KA n) s0 key = 0 →
      KC n s0 c → c.data.regs t1 = key → BS n s0.pos c →
      KDT o0 1 c (fun c' => KU n s0 c' ∧ c'.data.regs rMode = schemaKeyCode (KA n) s0 key ∧ c'.data.regs t1 = key ∧ BS n s0.pos c') 1 (KB n) :=
    fun _ _ hb0 hcode0 hc ht1 hbs =>
      detTAt_csym_ns_end hb0 (by csym_run_d c0_rMode) (by csym_eval []; exact fits_64 hw (by pm_omega)) (by csym_eval [])
        (fun _ hq' hr' hm' => ⟨spqrCore_to_upd0_sym hc hm0 hq' hr' hm', by rw [hcode0]; csym_reg hr' [],
          (csym_reg_keep hr' t1).trans ht1, fun h => smBufSync_sym (hbs h) hr'⟩) rfl rfl le_rfl
  refine detTAt_intro fun c0 ⟨hc0, ht1_0, ht2_0, hbs0⟩ => ?_
  by_cases hk126 : key < 126
  · rw [ite_eq_left hk126]; have hr_le20 := rowOf_le_twenty (vt := s0.slots 81) hctx
    have hAcc := hc0.reg_acc; unfold encCtx at hAcc; rw [ite_eq_left hgd0] at hAcc
    exact spqr_iteT hb (by simp [condHolds, ht1_0, ht2_0, hk126]) (fun hbH =>
      detTAt_csym_ns_end hbH (by csym_run_d tblHitCode) (by csym_eval [goto, hAcc, ht1_0]; exact fits_mono hfit (by pm_omega))
        (by csym_eval [goto, hAcc, ht1_0]; ktouch) (fun _ hq1 hr1 hm1 => ⟨spqrCore_to_upd0_sym hc0 hm0 hq1 hr1 hm1,
          by unfold schemaKeyCode; rw [ite_eq_left hk126]; csym_reg hr1 [goto, hAcc, ht1_0, hc0.tbl_rel.key_cells _ key hr_le20 hk126],
          (csym_reg_keep hr1 t1).trans ht1_0, fun h => smBufSync_sym (hbs0 h) hr1⟩) rfl rfl le_rfl)
  · rw [ite_eq_right hk126]
    refine spqr_iteF hb (by simp [condHolds, ht1_0, ht2_0, hk126]) (fun hbGe => ?_)
    obtain ⟨hbGeL, hbGeR⟩ := spqr_split (oB := o + 2) (la := 1)
      (show BlockAt p (o + 1) (c128_t2 ++ iteCode (.lt t1 t2) (keyGe128Check (o + 3)) c0_rMode (o + 2)) from hbGe)
    refine detTAt_reidx (o' := o + 1) (L' := 16) (T' := 13) ?_ rfl rfl le_rfl
    refine kAt_const hbGeL hw hc0 (fun c1 hc1 ht2_1 ht1_1 _ _ hsync1 => ?_)
    have ht1_1' : c1.data.regs t1 = key := ht1_1.trans ht1_0; have hbs1 : BS n s0.pos c1 := fun h => hsync1 _ (hbs0 h)
    by_cases hk128 : key < 128
    · exact spqr_iteT hbGeR (by simp [condHolds, ht1_1', ht2_1, hk128]) (fun hb0 =>
        detTAt_reidx (hC0At (o + 16) _ (by simpa only [keyGe128Check_length, Nat.add_assoc] using hb0)
          (by unfold schemaKeyCode; rw [ite_eq_right hk126, ite_eq_left hk128]) hc1 ht1_1' hbs1) (by change o + 2 + 12 + 2 = o + 16; pm_omega) rfl (by pm_omega))
    · refine spqr_iteF hbGeR (by simp [condHolds, ht1_1', ht2_1, hk128]) (fun hbChk => ?_)
      obtain ⟨hbChkL, hbChkR⟩ := spqr_split (oB := o + 5) (la := 2)
        (by unfold keyGe128Check keyGe128Ite at hbChk; simpa only [Nat.add_assoc] using hbChk :
          BlockAt p (o + 3) (shr32_t2 ++ iteCode (.eq t2 rShift) c0_rMode unkLookupCode (o + 5)))
      have hshr_fit : Fits w (key >>> 32) := fits_64 hw (lt_of_le_of_lt (Nat.shiftRight_le _ _) hk_lt64)
      refine detTAt_reidx (o' := o + 3) (L' := 12) (T' := 10) ?_ rfl rfl le_rfl
      refine detTAt_csym_ns 2 hbChkL (by csym_run_d shr32_t2) (by csym_eval [goto, ht1_1']; kfits hw hfit) (by csym_eval []) (fun c2 hq2 hr2 hm2 => ?_)
      have hc2 := spqrCore_sym_ns (c := goto c1 (o + 3)) hc1 hq2 hr2 hm2
      have ht1_2 : c2.data.regs t1 = key := (csym_reg_keep hr2 t1).trans ht1_1'
      have ht2_2 : c2.data.regs t2 = key >>> 32 := by csym_reg hr2 [goto, ht1_1']
      have hbs2 : BS n s0.pos c2 := fun h => smBufSync_sym (hbs1 h) hr2
      by_cases hhi0 : key >>> 32 = 0
      · exact spqr_iteT hbChkR (by simp [condHolds, ht2_2, hc2.reg_shift, hsh0, hhi0]) (fun hbU =>
          detTAt_step_detTB_end (unkLookup_detTB (spec := spec) (M := M) (o + 8)
            (by simpa only [c0_rMode, List.length_cons, List.length_nil, Nat.add_assoc] using hbU) key s0 hw hfit hm0)
            ⟨hc2, ht1_2, hbs2⟩ le_rfl (fun _ ⟨hc', hrm, ht1', hbs'⟩ =>
              ⟨hc', by unfold schemaKeyCode; rw [ite_eq_right hk126, ite_eq_right hk128, ite_eq_left hhi0]; exact hrm, ht1', hbs'⟩)
            (by change o + 5 + 1 + 2 = o + 8; pm_omega) rfl (by pm_omega))
      · exact spqr_iteF hbChkR (by simp [condHolds, ht2_2, hc2.reg_shift, hsh0, hhi0])
          (fun hb0 => detTAt_reidx (hC0At (o + 6) _ hb0 (by unfold schemaKeyCode; rw [ite_eq_right hk126, ite_eq_right hk128, ite_eq_right hhi0]) hc2 ht1_2 hbs2) rfl rfl (by pm_omega))

private theorem schemaDispBody_detTB (o : Nat) (hb : BlockAt p o (schemaDispBody o))
    {hb0 : Nat} (key : Nat) (bs : Bytes) (s : SpqrMState)
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs)) (hfit : Fits w (KB bs.length))
    (hinv : SpqrMInv bs.length s) (herr : s.err = 0) (hlt : s.pos < s.curEnd) (hgd0 : s.grpDepth = 0) (hk_lt64 : key < 2 ^ 64) :
    let p1 := s.pos + 1; let s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
    KTB o 129 (fun c => KC bs.length s0 c ∧ c.data.regs t1 = key ∧ BS bs.length p1 c)
      (fun _ c' => KP bs (spqrFinishKey bs.length p1 key s) c') (keyDispStepBound w bs key s - 2) (fun _ => KB bs.length) := by
  dsimp only; set p1 := s.pos + 1; set s0 : SpqrMState := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
  have hce := spqrMInv_curEnd_le hinv; have hmd_le4 := spqrMInv_msgDepth_le hinv; have hctx13 := (hinv.ctx_ok herr).1
  obtain ⟨hbPre, hbPost⟩ := spqr_split (oB := o + 22) (la := 22) hb
  obtain ⟨hbLkAll, hb96⟩ := spqr_split (oB := o + 21) (la := 21) hbPre
  obtain ⟨hb126, hbLk⟩ := spqr_split (oB := o + 1) (la := 1) hbLkAll
  have hspec := schemaKeyCode_spec (auxBase := KA bs.length) (topEnd := bs.length) (p1 := p1) (key := key) hgd0 hmd_le4 hctx13 hinv.var_tag.1 hinv.link_cnt.2.1
  have hBndGe : 2 + (if key < 126 then 3 else 15) ≤ keyDispStepBound w bs key s - 2 := by unfold keyDispStepBound; dsimp only; split_ifs <;> pm_omega
  refine detTAt_intro fun c0 ⟨hc0, ht1_0, hbs0⟩ => kAt_const hb126 hw hc0 (fun c1 hc1 ht2_1 ht1_1 _ _ hsync1 => ?_) (hT := by pm_omega)
  refine detTAt_step_detTB (schemaLookupIte_detTB (spec := spec) (M := M) (o + 1) hbLk key s0 hw hfit hk_lt64 hgd0 rfl rfl hctx13)
    ⟨hc1, ht1_1.trans ht1_0, ht2_1, fun h => hsync1 _ (hbs0 h)⟩ le_rfl (fun c2 ⟨hc2, hrm2, ht1_2, hbs2⟩ => ?_) rfl (by pm_omega) (by pm_omega)
  refine kAt_const_upd0 hb96 hw hc2 (fun c3 hc3 ht2_3 hrm3 ht1_3 hsync3 => ?_) (hT := by pm_omega)
  have hrm3' : c3.data.regs rMode = schemaKeyCode (KA bs.length) s0 key := hrm3.trans hrm2
  have hOther : ∀ (rm : Nat) (s1 : SpqrMState), rm = 0 ∨ rm = 2 ∨ rm = 3 → c3.data.regs rMode = rm →
      s1 = (if rm = 0 then spqrMFail bs.length s0 else let k := if rm = 2 then 4 else 8
            if s0.curEnd - s0.pos < k then spqrMFail bs.length s0 else { s0 with pos := s0.pos + k }) →
      (if rm = 0 then 15 else let k := if rm = 2 then 4 else 8
       if s0.curEnd - s0.pos < k then (if rm = 2 then 21 else 22) else (if rm = 2 then 25 else 26)) + 5 ≤
        keyDispStepBound w bs key s - 2 - (if key < 126 then 3 else 15) - 2 →
      KDT (o + 22) 107 c3 (KP bs s1) (keyDispStepBound w bs key s - 2 - (if key < 126 then 3 else 15) - 2) (KB bs.length) := by
    intro rm s1 hrm_or hrm_eq hs1 hT
    refine spqr_iteF hbPost (by simp [condHolds, ht2_3, hrm_eq]; pm_omega) (fun hbT => ?_) (hL := by simp only [keyTailSchema_length, fusePosChk_length])
    obtain ⟨hbTL, hbTR⟩ := spqr_split (oB := o + 24) (la := 1)
      (show BlockAt p (o + 23) (c1_t3 ++ iteCode (.eq rMode t3) (keyTailOtherIte (o + 25)) keyStartGroup0 (o + 24)) from hbT)
    refine detTAt_reidx (o' := o + 23) (L' := 67) (T' := _) ?_ rfl rfl le_rfl
    refine kAt_const_upd0 hbTL hw hc3 (fun c4 hc4 ht3_4 hrm4 _ _ => ?_) (hT := by pm_omega)
    exact spqr_iteF hbTR (by simp [condHolds, hrm4.trans hrm_eq, ht3_4]; pm_omega) (fun hbO =>
      detTAt_step_detTB_end (keyTailOtherIte_detTB (spec := spec) (M := M) (o + 25) hbO rm bs s0 hw hBlob hfit rfl rfl (by dsimp [s0]; pm_omega) hce hrm_or)
      ⟨hc4, hrm4.trans hrm_eq⟩ le_rfl (fun _ h => by rwa [← hs1] at h) rfl rfl (by pm_omega))
  change KeyCodeSpec (KA bs.length) bs.length p1 key s0 (spqrFinishKey bs.length p1 key s) (schemaKeyCode (KA bs.length) s0 key) at hspec
  generalize hs1_eq : spqrFinishKey bs.length p1 key s = s1 at hspec ⊢
  generalize hcode_cval : schemaKeyCode (KA bs.length) s0 key = cval at hspec hrm3'
  refine detTAt_reidx (o' := o + 22) (L' := 107) (T' := keyDispStepBound w bs key s - 2 - (if key < 126 then 3 else 15) - 2) ?_ (by pm_omega) (by pm_omega) (by pm_omega)
  cases hspec with
  | fail => exact hOther 0 _ (Or.inl rfl) hrm3' rfl (by unfold keyDispStepBound; dsimp; rw [hs1_eq]; simp [spqrMFail]; split_ifs <;> pm_omega)
  | fixed32 _ _ hwt =>
    exact hOther 2 _ (Or.inr (Or.inl rfl)) hrm3' rfl (by
      unfold keyDispStepBound; dsimp only [s0] at *; rw [hs1_eq]; by_cases h4 : s.curEnd - p1 < 4 <;>
        [simp only [h4, ↓reduceIte, spqrMFail, ne_eq, Nat.one_ne_zero, not_false_eq_true]; simp only [h4, ↓reduceIte, herr, hgd0, hwt, ne_eq, not_true_eq_false]] <;> split_ifs <;> pm_omega)
  | fixed64 _ _ hwt =>
    exact hOther 3 _ (Or.inr (Or.inr rfl)) hrm3' rfl (by
      unfold keyDispStepBound; dsimp only [s0] at *; rw [hs1_eq]; by_cases h8 : s.curEnd - p1 < 8 <;>
        [simp only [h8, ↓reduceIte, spqrMFail, ne_eq, Nat.one_ne_zero, not_false_eq_true]; simp only [h8, ↓reduceIte, herr, hgd0, hwt, ne_eq, not_true_eq_false]] <;> split_ifs <;> pm_omega)
  | startGrp _ hhi hwt =>
    have hk_lt32 : key < 2 ^ 32 := by rw [Nat.shiftRight_eq_div_pow] at hhi; pm_omega
    have hBnd : 15 + (if key < 126 then 3 else 15) ≤ keyDispStepBound w bs key s - 2 := by
      unfold keyDispStepBound; dsimp; rw [hs1_eq]; simp only [s0, herr, hgd0, hwt, not_true_eq_false, ↓reduceIte]; split_ifs <;> pm_omega
    refine spqr_iteF hbPost (by simp [condHolds, ht2_3, hrm3']) (fun hbT => ?_) (hL := by simp only [keyTailSchema_length, fusePosChk_length])
    obtain ⟨hbTL, hbTR⟩ := spqr_split (oB := o + 24) (la := 1)
      (show BlockAt p (o + 23) (c1_t3 ++ iteCode (.eq rMode t3) (keyTailOtherIte (o + 25)) keyStartGroup0 (o + 24)) from hbT)
    refine detTAt_reidx (o' := o + 23) (L' := 67) (T' := _) ?_ rfl rfl le_rfl
    refine kAt_const_upd0 hbTL hw hc3 (fun c4 hc4 ht3_4 hrm4 ht1_4 hsync4 => ?_) (hT := by pm_omega)
    have hrm4' : c4.data.regs rMode = 1 := hrm4.trans hrm3'; have ht1_4' : c4.data.regs t1 = key := ht1_4.trans (ht1_3.trans ht1_2)
    have hH4 := ku_reg (by decide) hc4.reg_hp; have hAcc4 := ku_reg (by decide) hc4.reg_acc; have hSh4 : c4.data.regs rShift = 0 := ku_reg (by decide) hc4.reg_shift
    refine spqr_iteT hbTR (by simp [condHolds, hrm4', ht3_4]) (fun hbSG => ?_)
    refine detTAt_csym_end hbSG (by csym_run_d keyStartGroup0) (by csym_eval [goto, hH4, hrm4', ht1_4']; kfits hw hfit)
      (by csym_eval [goto, hH4]; ktouch) (fun c5 hq5 hr5 hm5 => ?_) rfl rfl (by simp only [SpqrStateParse.keyStartGroup0_length]; pm_omega)
    csym_eval [goto, hH4, hrm4', ht1_4', hAcc4] at hm5
    have hag : ∀ a, ¬ (a = hp + 113 ∨ a = hp + 153) → c5.data.mem a = c4.data.mem a := fun a ha => by rw [hm5, Function.update_of_ne (by pm_omega), Function.update_of_ne (by pm_omega)]
    exact keyDispPost_of_modeZero rfl
      (spqrCore_updScratch hc4 (fun a => a = hp + 113 ∨ a = hp + 153) hag (fun _ h => by rcases h with h | h <;> pm_omega) hq5
        (by rw [Function.update_of_ne (by decide : regHp ≠ rMode)]; exact csym_reg_keep hr5 regHp)
        (by rw [Function.update_of_ne (by decide : regFp ≠ rMode)]; exact csym_reg_keep hr5 regFp)
        (by rw [Function.update_of_ne (by decide : rW ≠ rMode)]; exact csym_reg_keep hr5 rW)
        (by rw [Function.update_of_ne (by decide : rMask ≠ rMode)]; exact csym_reg_keep hr5 rMask)
        ((csym_reg_keep hr5 rEnd).trans (ku_reg (by decide) hc4.reg_end)) ((csym_reg_keep hr5 rPos).trans (ku_reg (by decide) hc4.reg_pos))
        ((csym_reg_keep hr5 rDepth).trans (ku_reg (by decide) hc4.reg_depth))
        (by csym_reg hr5 [goto, hSh4]; simp [encMT, s0]) (by csym_reg hr5 []; simp [encCtx, s0, hgd0]) ((csym_reg_keep hr5 rShift).trans hSh4)
        ((hag _ (by pm_omega)).trans hc4.acc_slot) ((hag _ (by pm_omega)).trans hc4.err_slot)
        (fun _ => by rw [hm5, Function.update_of_ne (by pm_omega), Function.update_self]; simp [encCtx, s0, hgd0])
        (by have hmlen : s0.msgStk.length ≤ 4 := by dsimp [s0]; rw [validMsgTiers_len hinv.tiers_ok]; exact hmd_le4
            dsimp only; rw [hm5]; exact MsgStkMem_upd (MsgStkMem_upd hc4.msg_stk (Or.inr (by pm_omega))) (Or.inr (by pm_omega)))
        (fun j hj1 hj2 => by obtain rfl : j = 1 := by dsimp [s0] at hj2; pm_omega
                             rw [hm5, Function.update_self, startGrp_key_add1 hwt]; simp [s0, hgd0]))
      (by csym_reg hr5 []) (fun h => smBufSync_sym (hsync4 _ (hsync3 _ (hbs2 h))) hr5)
  | enterMode m tgt vt hm hgt =>
    let sM : SpqrMState := { s0 with mode := m, target := tgt, nextVarTag := vt }
    have hBnd : 3 + (if key < 126 then 3 else 15) +
        (if ¬ (sM.pos < sM.curEnd) then 3 else if (bs.getD sM.pos 0#8).toNat < 128 then 3 + (if 9 < w - (9 * sM.pos) % w then 10 else 20)
         else 10 + (if 9 < w - (9 * sM.pos) % w then 10 else 20)) ≤ keyDispStepBound w bs key s - 2 := by
      unfold keyDispStepBound; dsimp; rw [hs1_eq]; simp only [sM, s0, herr, hgd0, hm, not_true_eq_false, not_false_eq_true, ↓reduceIte]; split_ifs <;> pm_omega
    exact spqr_iteT hbPost (by simp [condHolds, ht2_3, hrm3', hgt]) (fun hbF =>
      detTAt_step_detTB_end (fusePosChk_detTB (spec := spec) (M := M) (o + 91)
        (by simpa only [keyTailSchema_length, Nat.add_assoc] using hbF) bs sM hw hBlob hfit herr hm rfl rfl hce)
      ⟨spqrCore_restore_rMode hc3 hrm3', fun h => hsync3 _ (hbs2 h)⟩ le_rfl (fun _ h => h)
      (by simp only [keyTailSchema_length]) rfl (by pm_omega))
      (hL := by simp only [keyTailSchema_length, fusePosChk_length])

private theorem endGroupMatch_detTB (o : Nat) (hb : BlockAt p o (endGroupMatch o))
    (bs : Bytes) (s0 : SpqrMState) (hw : 64 ≤ w) (hfit : Fits w (KB bs.length))
    (hm0 : s0.mode = 0) (hgd_pos : 0 < s0.grpDepth) (hgd_le : s0.grpDepth ≤ 100) (hglen : s0.grpStk.length = s0.grpDepth) :
    let s1 := { s0 with grpDepth := s0.grpDepth - 1, grpStk := s0.grpStk.tail }
    KTB o 10 (fun c => KC bs.length s0 c ∧ BS bs.length s0.pos c) (fun _ c' => KP bs s1 c') 6 (fun _ => KB bs.length) := by
  dsimp only; let s1 : SpqrMState := { s0 with grpDepth := s0.grpDepth - 1, grpStk := s0.grpStk.tail }
  obtain ⟨hbPre, hbIte⟩ := spqr_split (oB := o + 1) (la := 1) hb
  have htail_grp : ∀ j, 1 ≤ j → j ≤ s0.grpDepth - 1 → s0.grpStk.tail.getD (s0.grpDepth - 1 - j) 0 = s0.grpStk.getD (s0.grpDepth - j) 0 := by
    intro j hj1 hj2; rcases hstk : s0.grpStk with _ | ⟨_, _⟩
    · rw [hstk] at hglen; simp at hglen; pm_omega
    · simp only [List.tail_cons]; rw [show s0.grpDepth - j = (s0.grpDepth - 1 - j) + 1 by pm_omega, List.getD_cons_succ]
  refine detTAt_intro fun c0 ⟨hc0, hbs0⟩ => kAt_const hbPre hw hc0 (fun c1 hc1 ht3_1 _ _ _ hsync1 => ?_)
  by_cases hgd1 : s0.grpDepth = 1
  · exact spqr_iteT hbIte (by simp [condHolds, hc1.reg_acc, ht3_1, encCtx, hgd1]) (fun hbT =>
      detTAt_csym_ns_end hbT (by csym_run_d endGrpTopCode) (by csym_eval [goto, hc1.reg_hp]; kfits hw hfit) (by csym_eval [goto, hc1.reg_hp]; ktouch)
        (fun _ hq2 hr2 hm2 => keyDispPost_of_modeZero hm0
          (spqrCore_sameMem hc1 hq2 hm2 (csym_reg_keep hr2 regHp) (csym_reg_keep hr2 regFp) (csym_reg_keep hr2 rW) (csym_reg_keep hr2 rMask)
            ((csym_reg_keep hr2 rEnd).trans hc1.reg_end) ((csym_reg_keep hr2 rPos).trans hc1.reg_pos)
            ((csym_reg_keep hr2 rDepth).trans hc1.reg_depth) ((csym_reg_keep hr2 rMode).trans hc1.reg_mode)
            (by csym_reg hr2 [goto, hc1.reg_hp, hc1.saved_ctx (by pm_omega)]; simp [encCtx, hgd1]) ((csym_reg_keep hr2 rShift).trans hc1.reg_shift)
            (hSaved := fun h => by dsimp [s1] at h; pm_omega) (hMsg := hc1.msg_stk) (hGrp := fun _ _ hj2 => by dsimp [s1] at hj2; pm_omega))
          (by csym_reg hr2 []) (fun h => smBufSync_sym (hsync1 _ (hbs0 h)) hr2)) rfl rfl le_rfl)
  · have hnz : s0.grpDepth ≠ 0 := by pm_omega
    have hnz1 : s0.grpDepth - 1 ≠ 0 := by pm_omega
    have hAcc := hc1.reg_acc; unfold encCtx at hAcc; rw [ite_eq_right hnz] at hAcc
    exact spqr_iteF hbIte (by simp [condHolds, hc1.reg_acc, ht3_1]; unfold encCtx; split_ifs <;> pm_omega) (fun hbS =>
      detTAt_csym_ns_end hbS (by csym_run_d endGrpSubCode) (by csym_eval [goto, hAcc]; kfits hw hfit) (by csym_eval [])
        (fun _ hq2 hr2 hm2 => keyDispPost_of_modeZero hm0
          (spqrCore_sameMem hc1 hq2 hm2 (csym_reg_keep hr2 regHp) (csym_reg_keep hr2 regFp) (csym_reg_keep hr2 rW) (csym_reg_keep hr2 rMask)
            ((csym_reg_keep hr2 rEnd).trans hc1.reg_end) ((csym_reg_keep hr2 rPos).trans hc1.reg_pos)
            ((csym_reg_keep hr2 rDepth).trans hc1.reg_depth) ((csym_reg_keep hr2 rMode).trans hc1.reg_mode)
            (by csym_reg hr2 [goto, hAcc]; simp only [encCtx, hnz1, ↓reduceIte]; pm_omega) ((csym_reg_keep hr2 rShift).trans hc1.reg_shift)
            (hSaved := fun _ => hc1.saved_ctx hnz) (hMsg := hc1.msg_stk)
            (hGrp := fun j hj1 hj2 => by dsimp [s1] at hj2 ⊢; rw [htail_grp j hj1 hj2]; exact hc1.grp_stk j hj1 (by pm_omega)))
          (by csym_reg hr2 []) (fun h => smBufSync_sym (hsync1 _ (hbs0 h)) hr2)) rfl rfl le_rfl)

private theorem groupOtherWt_detTB (o : Nat) (hb : BlockAt p o (groupOtherWt o))
    {hb0 : Nat} (key : Nat) (bs : Bytes) (s0 : SpqrMState)
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs)) (hfit : Fits w (KB bs.length))
    (herr : s0.err = 0) (hm0 : s0.mode = 0) (hsh0 : s0.shift = 0) (hacc0 : s0.acc = 0)
    (hpos_le : s0.pos ≤ s0.curEnd) (hce : s0.curEnd ≤ bs.length) (hwt_ne3 : (key &&& 7) ≠ 3) :
    let wt := key &&& 7
    let s1 := if wt = 4 ∨ 5 < wt then spqrMFail bs.length s0 else spqrSkipNonEnd bs.length s0.pos (key >>> 3) wt s0
    let rb := if 9 < w - (9 * s0.pos) % w then 10 else 20; let b2 := (bs.getD s0.pos 0#8).toNat
    KTB o 103 (fun c => KC bs.length s0 c ∧ c.data.regs t1 = key ∧ BS bs.length s0.pos c)
      (fun _ c' => KP bs s1 c')
      (if s1.err ≠ 0 then 32 else if s1.mode ≠ 0 then if ¬ (s0.pos < s0.curEnd) then 12 else if b2 < 128 then 12 + rb else 19 + rb
       else if wt = 5 then 35 else 36) (fun _ => KB bs.length) := by
  dsimp only; set wt := key &&& 7; have hwt_lt8 : wt < 8 := key_and_7_lt
  obtain ⟨hbPre, hbPost⟩ := spqr_split (oB := o + 8) (la := 8) hb; obtain ⟨hbUnk, hb96⟩ := spqr_split (oB := o + 7) (la := 7) hbPre
  refine detTAt_intro fun c0 ⟨hc0, ht1_0, hbs0⟩ =>
    detTAt_step_detTB (unkLookup_detTB (spec := spec) (M := M) o hbUnk key s0 hw hfit hm0)
      ⟨hc0, ht1_0, hbs0⟩ le_rfl (fun c1 ⟨hc1, hrm1, _, hbs1⟩ => ?_) rfl (by pm_omega) (by split_ifs <;> pm_omega)
  refine kAt_const_upd0 hb96 hw hc1 (fun c2 hc2 ht2_2 hrm2 _ hsync2 => ?_) (hT := by split_ifs <;> pm_omega)
  have hrm2' : c2.data.regs rMode = unkWtEntry wt := hrm2.trans hrm1
  set sOut := if wt = 4 ∨ 5 < wt then spqrMFail bs.length s0 else spqrSkipNonEnd bs.length s0.pos (key >>> 3) wt s0
  set T2 := (if sOut.err ≠ 0 then 32 else if sOut.mode ≠ 0 then
    if ¬ (s0.pos < s0.curEnd) then 12 else if (bs.getD s0.pos 0#8).toNat < 128 then 12 + (if 9 < w - (9 * s0.pos) % w then 10 else 20)
    else 19 + (if 9 < w - (9 * s0.pos) % w then 10 else 20) else if wt = 5 then 35 else 36) - 7 - 1
  have hFuse : ∀ m : Nat, m = 1 ∨ m = 2 → unkWtEntry wt = encMT (KA bs.length) { s0 with mode := m } →
      sOut = { s0 with mode := m } → KDT (o + 8) 95 c2 (KP bs sOut) T2 (KB bs.length) := by
    intro m hm hrm_m hs1; dsimp only [T2]; rw [hs1, ite_eq_right (by simp [herr]), ite_eq_left (by rcases hm with rfl | rfl <;> simp)]
    have hgt : 96 < unkWtEntry wt := by rw [hrm_m]; rcases hm with rfl | rfl <;> simp [encMT]
    exact spqr_iteT hbPost (by simp [condHolds, ht2_2, hrm2', hgt]) (fun hbF =>
      detTAt_step_detTB_end (fusePosChk_detTB (spec := spec) (M := M) (o + 65)
        (by simpa only [groupOtherTailIte_length, Nat.add_assoc] using hbF) bs { s0 with mode := m } hw hBlob hfit herr (by rcases hm with rfl | rfl <;> simp) hsh0 hacc0 hce)
      ⟨spqrCore_restore_rMode (m := m) (tgt := s0.target) (vt := s0.nextVarTag) hc2 (hrm2'.trans hrm_m), fun h => hsync2 _ (hbs1 h)⟩
      le_rfl (fun _ h => h) (by simp only [groupOtherTailIte_length]) rfl (by split_ifs <;> pm_omega))
      (hL := by simp only [groupOtherTailIte_length, fusePosChk_length]) (hT1 := by split_ifs <;> pm_omega)
  have hTail : ∀ rm : Nat, rm = 0 ∨ rm = 2 ∨ rm = 3 → unkWtEntry wt = rm →
      sOut = (if rm = 0 then spqrMFail bs.length s0 else let k := if rm = 2 then 4 else 8
              if s0.curEnd - s0.pos < k then spqrMFail bs.length s0 else { s0 with pos := s0.pos + k }) →
      (if rm = 0 then 15 else let k := if rm = 2 then 4 else 8
       if s0.curEnd - s0.pos < k then (if rm = 2 then 21 else 22) else (if rm = 2 then 25 else 26)) + 2 ≤ T2 →
      KDT (o + 8) 95 c2 (KP bs sOut) T2 (KB bs.length) := by
    intro rm hrm hrm_u hs1 hT; rw [hs1]
    exact spqr_iteF hbPost (by simp [condHolds, ht2_2, hrm2', hrm_u]; pm_omega) (fun hbT =>
      detTAt_step_detTB_end (keyTailOtherIte_detTB (spec := spec) (M := M) (o + 9) hbT rm bs s0 hw hBlob hfit hm0 hsh0 hpos_le hce hrm)
      ⟨hc2, hrm2'.trans hrm_u⟩ le_rfl (fun _ h => h) rfl rfl (by pm_omega))
      (hL := by simp only [groupOtherTailIte_length, fusePosChk_length])
  rcases (show wt = 0 ∨ wt = 2 ∨ wt = 5 ∨ wt = 1 ∨ (wt = 4 ∨ 5 < wt) by pm_omega) with hw0 | hw2 | hw5 | hw1 | hwFail
  · exact hFuse 1 (Or.inl rfl) (by simp [unkWtEntry, encMT, hw0]) (by simp [sOut, spqrSkipNonEnd, hw0])
  · exact hFuse 2 (Or.inr rfl) (by simp [unkWtEntry, encMT, hw2]) (by simp [sOut, spqrSkipNonEnd, hw2])
  · exact hTail 2 (Or.inr (Or.inl rfl)) (by simp [unkWtEntry, hw5]) (by simp [sOut, spqrSkipNonEnd, hw5])
      (by dsimp only [T2, sOut]; by_cases h4 : s0.curEnd - s0.pos < 4 <;> simp [h4, spqrSkipNonEnd, spqrMFail, herr, hm0, hw5])
  · exact hTail 3 (Or.inr (Or.inr rfl)) (by simp [unkWtEntry, hw1]) (by simp [sOut, spqrSkipNonEnd, hw1])
      (by dsimp only [T2, sOut]; by_cases h8 : s0.curEnd - s0.pos < 8 <;> simp [h8, spqrSkipNonEnd, spqrMFail, herr, hm0, hw1])
  · exact hTail 0 (Or.inl rfl) (by unfold unkWtEntry; split_ifs <;> pm_omega) (by dsimp [sOut]; rw [ite_eq_left hwFail])
      (by simp only [T2, sOut, hwFail, ↓reduceIte, spqrMFail, ne_eq, Nat.one_ne_zero, not_false_eq_true]; pm_omega)

private theorem groupDispBody_detTB (o : Nat) (hb : BlockAt p o (groupDispBody o))
    {hb0 : Nat} (key : Nat) (bs : Bytes) (s : SpqrMState)
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs)) (hfit : Fits w (KB bs.length))
    (hinv : SpqrMInv bs.length s) (herr : s.err = 0) (hlt : s.pos < s.curEnd) (hgd_pos : 0 < s.grpDepth) (hk_lt64 : key < 2 ^ 64) :
    let p1 := s.pos + 1; let s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
    KTB o 183 (fun c => KC bs.length s0 c ∧ c.data.regs t1 = key ∧ BS bs.length p1 c)
      (fun _ c' => KP bs (spqrFinishKey bs.length p1 key s) c') (keyDispStepBound w bs key s - 3) (fun _ => KB bs.length) := by
  dsimp only; set p1 := s.pos + 1; set s0 : SpqrMState := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
  have hce := spqrMInv_curEnd_le hinv; have hd_le100 := hinv.depth_le
  have hgd_le100 : s.grpDepth ≤ 100 := by pm_omega
  have hgd_nz : s.grpDepth ≠ 0 := by pm_omega
  have hglen := hinv.grp_len; rcases hstk : s.grpStk with _ | ⟨gTop, gRest⟩
  · rw [hstk] at hglen; simp at hglen; pm_omega
  obtain ⟨hg1, hg29⟩ := hinv.grp_tags gTop (by rw [hstk]; exact List.Mem.head _); let expEnd := (gTop <<< 3) ||| 4
  obtain ⟨hbLoad, hbDispIte⟩ := spqr_split (oB := o + 2) (la := 2) hb
  have hBndGe9 : 9 ≤ keyDispStepBound w bs key s - 3 := by unfold keyDispStepBound; dsimp only; split_ifs <;> pm_omega
  have hFailArm : ∀ {o1 L1 T1 : Nat} {cnd : RAMCond numRegs} {t : List (RAMInstr numRegs)} {c : RAMCfg numRegs},
      BlockAt p o1 (iteCode cnd spqrFailCode t o1) → condHolds c cnd = false →
      spqrFinishKey bs.length p1 key s = spqrMFail bs.length s0 → KC bs.length s0 c →
      14 + 2 + t.length = L1 → keyDispStepBound w bs key s - 3 - 35 ≤ T1 →
      KDT o1 L1 c (KP bs (spqrFinishKey bs.length p1 key s)) T1 (KB bs.length) := by
    intro o1 L1 T1 cnd t c hbI hcnd hs1 hc hL1 hT1
    have hB51 : keyDispStepBound w bs key s - 3 = 51 := by unfold keyDispStepBound; dsimp; rw [hs1]; simp [spqrMFail]
    exact spqr_iteF hbI hcnd (fun hbF => kAt_fail hbF hw hfit (by dsimp [s0]; pm_omega) hs1 hc rfl (by clear * - hB51 hT1; pm_omega))
      rfl (by simpa only [spqrFailCode_length] using hL1) (by clear * - hB51 hT1; pm_omega)
  refine detTAt_intro fun c0 ⟨hc0, ht1_0, hbs0⟩ => ?_
  have hAcc0 := hc0.reg_acc; unfold encCtx at hAcc0; dsimp only [s0] at hAcc0; rw [ite_eq_right hgd_nz] at hAcc0
  have htop0 : c0.data.mem (hp + (152 + s.grpDepth)) = expEnd := by
    have hg := hc0.grp_stk s.grpDepth hgd_pos le_rfl; dsimp only [s0] at hg
    rw [Nat.sub_self, hstk, List.getD_cons_zero] at hg; rwa [show hp + (152 + s.grpDepth) = hp + 152 + s.grpDepth by pm_omega]
  refine detTAt_csym_ns 2 hbLoad (by csym_run_d grpLoadTop) (by csym_eval [hc0.reg_hp, hAcc0]; exact fits_mono hfit (by pm_omega))
    (by csym_eval [hc0.reg_hp, hAcc0]; ktouch) (fun c1 hq1 hr1 hm1 => ?_)
  have hc1 := spqrCore_sym_ns hc0 hq1 hr1 hm1; have ht1_1 : c1.data.regs t1 = key := (csym_reg_keep hr1 t1).trans ht1_0
  have ht2_1 : c1.data.regs t2 = expEnd := by csym_reg hr1 [hc0.reg_hp, hAcc0, htop0]
  have hbs1 : BS bs.length p1 c1 := fun h => smBufSync_sym (hbs0 h) hr1
  by_cases hend : key = expEnd
  · obtain ⟨hk8, hhi0, hwt4, htag_eq⟩ := (endGrp_key_iff hg1 hg29).mp hend
    have hs1_eq : spqrFinishKey bs.length p1 key s = { s0 with grpDepth := s0.grpDepth - 1, grpStk := s0.grpStk.tail } := by
      unfold spqrFinishKey; dsimp only; rw [ite_eq_right (by pm_omega), ite_eq_right (by pm_omega), ite_eq_right (by pm_omega), ite_eq_right hgd_nz, ite_eq_left hwt4, hstk, List.headD_cons, ite_eq_left htag_eq]
    exact spqr_iteT hbDispIte (by simp [condHolds, ht1_1, ht2_1, hend]) (fun hbE =>
      detTAt_step_detTB_end (endGroupMatch_detTB (spec := spec) (M := M) (o + 173)
        (by simpa only [groupNotEnd_length, Nat.add_assoc] using hbE) bs s0 hw hfit rfl hgd_pos hgd_le100 hglen)
      ⟨hc1, hbs1⟩ le_rfl (fun _ h => by dsimp only [p1] at h hs1_eq ⊢; rwa [hs1_eq]) (by simp only [groupNotEnd_length]) rfl (by pm_omega))
      (hL := by simp only [groupNotEnd_length, endGroupMatch_length])
  · refine spqr_iteF hbDispIte (by simp [condHolds, ht1_1, ht2_1, hend]) (fun hbNE => ?_)
      (hL := by simp only [groupNotEnd_length, endGroupMatch_length])
    obtain ⟨hbNEL, hbNER⟩ := spqr_split (oB := o + 4) (la := 1)
      (show BlockAt p (o + 3) (c7_t2 ++ iteCode (.lt t2 t1) spqrFailCode (grpHi32Check (o + 20)) (o + 4)) from hbNE)
    refine detTAt_reidx (o' := o + 3) (L' := 169) (T' := _) ?_ rfl (groupNotEnd_length (o + 3)).symm le_rfl
    refine kAt_const hbNEL hw hc1 (fun c2 hc2 ht2_2 ht1_2 _ _ hsync2 => ?_) (hT := by pm_omega)
    have ht1_2' : c2.data.regs t1 = key := ht1_2.trans ht1_1; have hbs2 : BS bs.length p1 c2 := fun h => hsync2 _ (hbs1 h)
    by_cases hk7 : 7 < key
    · refine spqr_iteT hbNER (by simp [condHolds, ht2_2, ht1_2', hk7]) (fun hbHi => ?_)
        (hL := by simp only [spqrFailCode_length, grpHi32Check_length])
      obtain ⟨hbHiL, hbHiR⟩ := spqr_split (oB := o + 22) (la := 2)
        (by unfold grpHi32Check grpHi32Ite at hbHi; simpa only [spqrFailCode_length, Nat.add_assoc] using hbHi :
          BlockAt p (o + 20) (shr32_t2 ++ iteCode (.eq t2 rShift) spqrFailCode (grpDepthCheck (o + 38)) (o + 22)))
      have hshr_fit : Fits w (key >>> 32) := fits_64 hw (lt_of_le_of_lt (Nat.shiftRight_le _ _) hk_lt64)
      refine detTAt_reidx (o' := o + 20) (L' := 152) (T' := _) ?_ (by simp only [spqrFailCode_length]) (grpHi32Check_length (o + 20)).symm le_rfl
      refine detTAt_csym_ns 2 hbHiL (by csym_run_d shr32_t2) (by csym_eval [goto, ht1_2']; kfits hw hfit) (by csym_eval []) (fun c3 hq3 hr3 hm3 => ?_)
      have hc3 := spqrCore_sym_ns (c := goto c2 (o + 20)) hc2 hq3 hr3 hm3
      have ht1_3 : c3.data.regs t1 = key := (csym_reg_keep hr3 t1).trans ht1_2'; have ht2_3 : c3.data.regs t2 = key >>> 32 := by csym_reg hr3 [goto, ht1_2']
      have hbs3 : BS bs.length p1 c3 := fun h => smBufSync_sym (hbs2 h) hr3
      by_cases hhi0 : key >>> 32 = 0
      · have hwt4_fail : (key &&& 7) = 4 → spqrFinishKey bs.length p1 key s = spqrMFail bs.length s0 := fun hwt4 => by
          have htag_ne : key >>> 3 ≠ gTop := fun ht => hend ((endGrp_key_iff hg1 hg29).mpr ⟨by pm_omega, hhi0, hwt4, ht⟩)
          unfold spqrFinishKey; dsimp only; rw [ite_eq_right (by pm_omega), ite_eq_right (by pm_omega), ite_eq_right (by pm_omega), ite_eq_right hgd_nz, ite_eq_left hwt4, hstk, List.headD_cons, ite_eq_right htag_ne]; simp only [← hstk]; rfl
        have hBndGe24 : 24 ≤ keyDispStepBound w bs key s - 3 := by
          by_cases hwt4 : (key &&& 7) = 4
          · unfold keyDispStepBound; dsimp; rw [hwt4_fail hwt4]; simp [spqrMFail]
          · unfold keyDispStepBound; dsimp; split_ifs <;> pm_omega
        refine spqr_iteT hbHiR (by simp [condHolds, ht2_3, hc3.reg_shift, hhi0, s0]) (fun hbDC => ?_)
          (hL := by simp only [spqrFailCode_length, grpDepthCheck_length]) (hT1 := by clear * - hBndGe24; pm_omega)
        obtain ⟨hbDCL, hbDCR⟩ := spqr_split (oB := o + 42) (la := 4)
          (by unfold grpDepthCheck grpDepthIte at hbDC; simpa only [spqrFailCode_length, Nat.add_assoc] using hbDC :
            BlockAt p (o + 38) (grpDepthPre ++ iteCode (.lt t2 t3) spqrFailCode (groupNonEndOk (o + 58)) (o + 42)))
        have hAcc3 := hc3.reg_acc; unfold encCtx at hAcc3; dsimp only [s0] at hAcc3; rw [ite_eq_right hgd_nz] at hAcc3
        refine detTAt_reidx (o' := o + 38) (L' := 134) (T' := _) ?_ (by simp only [spqrFailCode_length]) (grpDepthCheck_length (o + 38)).symm le_rfl
        refine detTAt_csym_ns 4 hbDCL (by csym_run_d grpDepthPre) (by csym_eval [goto, hc3.reg_end, hc3.reg_hp, hAcc3, s0]; kfits hw hfit)
          (by csym_eval []) (fun c4 hq4 hr4 hm4 => ?_) rfl rfl (by pm_omega) (by clear * - hBndGe24; pm_omega)
        have hc4 := spqrCore_sym_ns (c := goto c3 (o + 38)) hc3 hq4 hr4 hm4; let dval := 408 + 2 * (s.msgDepth + s.grpDepth)
        have ht1_4 : c4.data.regs t1 = key := (csym_reg_keep hr4 t1).trans ht1_3
        have ht2_4 : c4.data.regs t2 = dval := by csym_reg hr4 [goto, hc3.reg_end, hc3.reg_hp, hAcc3, s0]; dsimp [dval]; pm_omega
        have ht3_4 : c4.data.regs t3 = 608 := by csym_reg hr4 []
        have hbs4 : BS bs.length p1 c4 := fun h => smBufSync_sym (hbs3 h) hr4
        by_cases hd100 : s.msgDepth + s.grpDepth < 100
        · have hd_lt608 : dval < 608 := by dsimp [dval]; pm_omega
          have hd_ne100 : s.msgDepth + s.grpDepth ≠ 100 := by pm_omega
          refine spqr_iteT hbDCR (by simp [condHolds, ht2_4, ht3_4, hd_lt608]) (fun hbNOk => ?_)
            (hL := by simp only [spqrFailCode_length, groupNonEndOk_length]) (hT1 := by clear * - hBndGe24; pm_omega)
          obtain ⟨hbNOkL, hbNOkR⟩ := spqr_split (oB := o + 61) (la := 3)
            (by unfold groupNonEndOk groupNonEndIte at hbNOk; simpa only [spqrFailCode_length, Nat.add_assoc] using hbNOk :
              BlockAt p (o + 58) (wt3Pre ++ iteCode (.eq t3 t2) (groupOtherWt (o + 62)) groupStartCode (o + 61)))
          have hlt8 : (key &&& 7) < 8 := key_and_7_lt
          refine detTAt_reidx (o' := o + 58) (L' := 114) (T' := _) ?_ (by simp only [spqrFailCode_length]) (groupNonEndOk_length (o + 58)).symm le_rfl
          refine detTAt_csym_ns 3 hbNOkL (by csym_run_d wt3Pre) (by csym_eval [goto, ht1_4]; kfits hw hfit) (by csym_eval [])
            (fun c5 hq5 hr5 hm5 => ?_) rfl rfl (by pm_omega) (by clear * - hBndGe24; pm_omega)
          have hc5 := spqrCore_sym_ns (c := goto c4 (o + 58)) hc4 hq5 hr5 hm5
          have ht1_5 : c5.data.regs t1 = key := (csym_reg_keep hr5 t1).trans ht1_4
          have ht2_5 : c5.data.regs t2 = 3 := by csym_reg hr5 []
          have ht3_5 : c5.data.regs t3 = (key &&& 7) := by csym_reg hr5 [goto, ht1_4]
          have hbs5 : BS bs.length p1 c5 := fun h => smBufSync_sym (hbs4 h) hr5
          by_cases hwt3 : (key &&& 7) = 3
          · have hk_lt32 : key < 2 ^ 32 := by rw [Nat.shiftRight_eq_div_pow] at hhi0; pm_omega
            have hs1_eq : spqrFinishKey bs.length p1 key s = { s0 with grpDepth := s0.grpDepth + 1, grpStk := (key >>> 3) :: s0.grpStk } := by
              unfold spqrFinishKey; dsimp only; rw [ite_eq_right (by pm_omega), ite_eq_right (by pm_omega), ite_eq_right (by pm_omega), ite_eq_right hgd_nz, ite_eq_right (by pm_omega), ite_eq_right hd_ne100]; simp only [spqrSkipNonEnd, hwt3, ↓reduceIte]; rfl
            have hBnd24 : keyDispStepBound w bs key s = 27 := by unfold keyDispStepBound; dsimp; rw [hs1_eq]; simp only [s0, herr, hgd_nz, hwt3, not_true_eq_false, ↓reduceIte]; rfl
            have hAcc5 := hc5.reg_acc; unfold encCtx at hAcc5; dsimp only [s0] at hAcc5; rw [ite_eq_right hgd_nz] at hAcc5
            refine spqr_iteT hbNOkR (by simp [condHolds, ht3_5, ht2_5, hwt3]) (fun hbGS => ?_)
              (hL := by simp only [groupOtherWt_length, groupStartCode_length]) (hT1 := by rw [hBnd24]; decide)
            refine detTAt_csym_end hbGS (by csym_run_d groupStartCode) (by csym_eval [goto, hc5.reg_hp, hAcc5, ht1_5]; kfits hw hfit)
              (by csym_eval [goto, hc5.reg_hp, hAcc5]; ktouch) (fun c6 hq6 hr6 hm6 => ?_) rfl rfl (by simp only [groupStartCode_length, hBnd24]; decide)
            csym_eval [goto, hc5.reg_hp, hAcc5, ht1_5] at hm6
            have hmlen : s0.msgStk.length ≤ 4 := by have := validMsgTiers_len hinv.tiers_ok; have := spqrMInv_msgDepth_le hinv; dsimp [s0]; pm_omega
            have hag : ∀ a, a ≠ hp + (152 + s.grpDepth + 1) → c6.data.mem a = c5.data.mem a := fun a ha => by rw [hm6, Function.update_of_ne ha]
            rw [hs1_eq]
            exact keyDispPost_of_modeZero rfl
              (spqrCore_updScratch hc5 (· = hp + (152 + s.grpDepth + 1)) hag (fun _ h => Or.inr (Or.inr (Or.inr (by pm_omega)))) hq6
                (csym_reg_keep hr6 regHp) (csym_reg_keep hr6 regFp) (csym_reg_keep hr6 rW) (csym_reg_keep hr6 rMask)
                ((csym_reg_keep hr6 rEnd).trans hc5.reg_end) ((csym_reg_keep hr6 rPos).trans hc5.reg_pos)
                ((csym_reg_keep hr6 rDepth).trans hc5.reg_depth) ((csym_reg_keep hr6 rMode).trans hc5.reg_mode)
                (by csym_reg hr6 [goto, hAcc5]; simp only [encCtx, s0, Nat.succ_ne_zero, ↓reduceIte]; pm_omega)
                ((csym_reg_keep hr6 rShift).trans hc5.reg_shift) ((hag _ (by pm_omega)).trans hc5.acc_slot) ((hag _ (by pm_omega)).trans hc5.err_slot)
                (fun _ => (hag _ (by pm_omega)).trans (hc5.saved_ctx hgd_nz)) (by dsimp; rw [hm6]; exact MsgStkMem_upd hc5.msg_stk (Or.inr (by pm_omega)))
                (fun j hj1 hj2 => by
                  dsimp only [s0] at hj2 ⊢; by_cases hjeq : j = s.grpDepth + 1
                  · subst hjeq; rw [hm6, show hp + 152 + (s.grpDepth + 1) = hp + (152 + s.grpDepth + 1) by pm_omega, Function.update_self, Nat.sub_self, List.getD_cons_zero, startGrp_key_add1 hwt3]
                  · rw [hm6, Function.update_of_ne (by pm_omega), show s.grpDepth + 1 - j = (s.grpDepth - j) + 1 by pm_omega, List.getD_cons_succ]; exact hc5.grp_stk j hj1 (by dsimp [s0]; pm_omega)))
              (by csym_reg hr6 []) (fun h => smBufSync_sym (hbs5 h) hr6)
          · have hs1_eq : spqrFinishKey bs.length p1 key s =
                (if (key &&& 7) = 4 ∨ 5 < (key &&& 7) then spqrMFail bs.length s0 else spqrSkipNonEnd bs.length p1 (key >>> 3) (key &&& 7) s0) := by
              by_cases h4 : (key &&& 7) = 4
              · rw [ite_eq_left (Or.inl h4)]; exact hwt4_fail h4
              · unfold spqrFinishKey; dsimp only; rw [ite_eq_right (by pm_omega), ite_eq_right (by pm_omega)]
                by_cases h5 : 5 < (key &&& 7)
                · rw [ite_eq_left h5, ite_eq_left (Or.inr h5)]
                · rw [ite_eq_right h5, ite_eq_right hgd_nz, ite_eq_right h4, ite_eq_right hd_ne100, ite_eq_right (by pm_omega)]
            exact spqr_iteF hbNOkR (by simp [condHolds, ht3_5, ht2_5, hwt3]) (fun hbOW =>
              detTAt_step_detTB_end (groupOtherWt_detTB (spec := spec) (M := M) (o + 62) hbOW key bs s0 hw hBlob hfit herr rfl rfl rfl (by dsimp [s0]; pm_omega) hce hwt3)
              ⟨hc5, ht1_5, hbs5⟩ le_rfl (fun _ h => by dsimp only [p1, s0] at h hs1_eq ⊢; rwa [hs1_eq]) rfl (groupOtherWt_length (o + 62)).symm (by
                clear * - hgd_nz hwt3 hs1_eq herr; unfold keyDispStepBound; dsimp only [s0]; rw [hs1_eq]
                by_cases he1 : (if (key &&& 7) = 4 ∨ 5 < (key &&& 7) then spqrMFail bs.length s0 else spqrSkipNonEnd bs.length p1 (key >>> 3) (key &&& 7) s0).err ≠ 0
                · rw [ite_eq_left he1, ite_eq_left he1]
                · have hne4 : (key &&& 7) ≠ 4 := fun h => he1 (by rw [ite_eq_left (Or.inl h)]; simp only [spqrMFail]; decide)
                  rw [ite_eq_right he1, ite_eq_right he1, ite_eq_right hgd_nz, ite_eq_right hne4, ite_eq_right hwt3]; split_ifs <;> pm_omega))
              (hL := by simp only [groupOtherWt_length, groupStartCode_length]) (hT2 := by clear * - hBndGe24; pm_omega)
        · exact hFailArm hbDCR (by simp [condHolds, ht2_4, ht3_4, dval]; pm_omega) (by
            by_cases hwt4 : (key &&& 7) = 4; exact hwt4_fail hwt4
            unfold spqrFinishKey; dsimp only; rw [ite_eq_right (by pm_omega), ite_eq_right (by pm_omega)]
            by_cases h5 : 5 < (key &&& 7); exact ite_eq_left h5; rw [ite_eq_right h5, ite_eq_right hgd_nz, ite_eq_right hwt4, ite_eq_left (by pm_omega)])
            hc4 (by simp only [groupNonEndOk_length]) (by pm_omega)
      · exact hFailArm hbHiR (by simp [condHolds, ht2_3, hc3.reg_shift, hhi0, s0])
          (by unfold spqrFinishKey; dsimp only; rw [ite_eq_right (by pm_omega), ite_eq_left (by pm_omega)]) hc3 (by simp only [grpDepthCheck_length]) (by pm_omega)
    · exact hFailArm hbNER (by simp [condHolds, ht2_2, ht1_2', hk7])
        (by unfold spqrFinishKey; dsimp only; rw [ite_eq_left (by pm_omega)]) hc2 (by simp only [grpHi32Check_length]) (by pm_omega)

theorem keyDisp_detTB (o : Nat) (hb : BlockAt p o (keyDisp o))
    {hb0 key : Nat} (bs : Bytes) (s : SpqrMState)
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs)) (hfit : Fits w (KB bs.length))
    (hinv : SpqrMInv bs.length s) (herr : s.err = 0) (hlt : s.pos < s.curEnd) (hk_lt64 : key < 2 ^ 64) :
    let p1 := s.pos + 1; let s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
    KTB o 315 (fun c => KC bs.length s0 c ∧ c.data.regs t1 = key ∧ BS bs.length p1 c)
      (fun _ c' => KP bs (spqrFinishKey bs.length p1 key s) c') (keyDispStepBound w bs key s) (fun _ => KB bs.length) := by
  dsimp only; set p1 := s.pos + 1; set s0 : SpqrMState := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
  obtain ⟨hbPre, hbIte⟩ := spqr_split (oB := o + 1) (la := 1) hb
  have hk_ge3 : 3 ≤ keyDispStepBound w bs key s := by unfold keyDispStepBound; dsimp only; split_ifs <;> pm_omega
  refine detTAt_intro fun c0 ⟨hc0, ht1_0, hbs0⟩ => kAt_const hbPre hw hc0 (fun c1 hc1 ht2_1 ht1_1 _ _ hsync1 => ?_) (hT := by pm_omega)
  by_cases hgd0 : s.grpDepth = 0
  · exact spqr_iteT hbIte (by simp [condHolds, ht2_1, hc1.reg_acc, encCtx, s0, hgd0]; pm_omega) (fun hbS =>
      detTAt_step_detTB_end (schemaDispBody_detTB (spec := spec) (M := M) (o + 186)
        (by simpa only [groupDispBody_length, Nat.add_assoc] using hbS) key bs s hw hBlob hfit hinv herr hlt hgd0 hk_lt64)
      ⟨hc1, ht1_1.trans ht1_0, fun h => hsync1 _ (hbs0 h)⟩ le_rfl (fun _ h => h) (by simp only [groupDispBody_length])
      (schemaDispBody_length (o + 186)).symm (by pm_omega))
      (hL := by simp only [groupDispBody_length, schemaDispBody_length])
  · have := hinv.depth_le
    exact spqr_iteF hbIte (by simp [condHolds, ht2_1, hc1.reg_acc, encCtx, s0, hgd0]; pm_omega) (fun hbG =>
      detTAt_step_detTB_end (groupDispBody_detTB (spec := spec) (M := M) (o + 2) hbG key bs s hw hBlob hfit hinv herr hlt (by pm_omega) hk_lt64)
      ⟨hc1, ht1_1.trans ht1_0, fun h => hsync1 _ (hbs0 h)⟩ le_rfl (fun _ h => h) rfl (groupDispBody_length (o + 2)).symm (by pm_omega))
      (hL := by simp only [groupDispBody_length, schemaDispBody_length])

theorem keyDisp_err_zero_detTB (o : Nat) (hb : BlockAt p o (keyDisp o))
    (bs : Bytes) (s : SpqrMState)
    (hw : 64 ≤ w) (hfit : Fits w (KB bs.length)) (hinv : SpqrMInv bs.length s) (herr0 : s.err = 0) :
    let sf := spqrMFail bs.length s
    KTB o 315 (fun c => KE bs.length sf c ∧ c.data.regs t1 = 0)
      (fun _ c' => KE bs.length sf c' ∧ c'.data.regs t2 = 0) 27 (fun _ => KB bs.length) := by
  dsimp only; set sf := spqrMFail bs.length s
  have hsf_err : sf.err ≠ 0 := by simp [sf, spqrMFail]
  have hctx13 : sf.ctx ≤ 13 := (hinv.ctx_ok herr0).1
  have unpack : ∀ {c : RAMCfg numRegs}, KE bs.length sf c → KC bs.length { sf with acc := c.data.mem (hp + 9) } c :=
    fun h => by unfold SpqrCoreOrErr at h; rwa [ite_eq_right hsf_err] at h
  obtain ⟨hbPre, hbIte⟩ := spqr_split (oB := o + 1) (la := 1) hb
  have hFailSf : ∀ (oF : Nat) (c : RAMCfg numRegs) (T : Nat), BlockAt p oF spqrFailCode → KE bs.length sf c → 14 ≤ T →
      KDT oF 14 c (fun c' => KE bs.length sf c' ∧ c'.data.regs t2 = 0) T (KB bs.length) :=
    fun _ c _ hbF hce hT => spqrFailCode_sym hbF hw hfit (by simp [sf, spqrMFail]) (unpack hce) (fun _ _ => rfl)
      (fun _ hce' _ _ _ ht2 => by rw [show spqrMFail bs.length { sf with acc := c.data.mem (hp + 9) } = sf by simp [sf, spqrMFail]] at hce'; exact ⟨hce', ht2⟩) rfl hT
  refine detTAt_intro fun c0 ⟨hc0, ht1_0⟩ => kAt_const_err hbPre hw hc0 (fun c1 hc1 ht2_1 ht1_1 => ?_)
  have hc1' := unpack hc1; have ht1_1' : c1.data.regs t1 = 0 := ht1_1.trans ht1_0
  by_cases hgd0 : s.grpDepth = 0
  · refine spqr_iteT hbIte (by simp [condHolds, ht2_1, hc1'.reg_acc, encCtx, sf, spqrMFail, hgd0]; pm_omega) (fun hbSch => ?_)
      (hL := by simp only [groupDispBody_length, schemaDispBody_length])
    have hbSch' : BlockAt p (o + 186) (((c126_t2 ++ schemaLookupIte (o + 187)) ++ c96_t2) ++
        iteCode (.lt t2 rMode) (keyTailSchema (o + 209)) (fusePosChk (o + 277)) (o + 208)) := by
      unfold schemaDispBody schemaPostIte at hbSch; simpa only [groupDispBody_length, List.append_assoc, Nat.add_assoc] using hbSch
    obtain ⟨hbSPre, hbSchR⟩ := spqr_split (oB := o + 208) (la := 22) hbSch'
    obtain ⟨hbSLkAll, hb96⟩ := spqr_split (oB := o + 207) (la := 21) hbSPre
    obtain ⟨hb126, hbSLk⟩ := spqr_split (oB := o + 187) (la := 1) hbSLkAll
    refine detTAt_reidx (o' := o + 186) (L' := 129) (T' := 25) ?_ (by simp only [groupDispBody_length]) (schemaDispBody_length (o + 186)).symm le_rfl
    refine kAt_const_err hb126 hw hc1 (fun c2 hc2 ht2_2 ht1_2 => ?_)
    have hc2' := unpack hc2; have ht1_2' : c2.data.regs t1 = 0 := ht1_2.trans ht1_1'
    refine detTAt_ite_true_seq (lIte := 20) (tT := 2) hbSLk (by simp [condHolds, ht1_2', ht2_2]) (fun hbHit => ?_) rfl rfl (by pm_omega) (by pm_omega)
    have hr20 : rowOf s.ctx (s.slots 81) ≤ 20 := rowOf_le_twenty hctx13
    have hAcc2 := hc2'.reg_acc; simp only [encCtx, sf, spqrMFail, hgd0, ↓reduceIte] at hAcc2
    have hcell0 : c2.data.mem ((KA bs.length) + 128 * rowOf s.ctx (s.slots 81) + 0) = 0 := by rw [hc2'.tbl_rel.key_cells _ 0 hr20 (by decide)]; rfl
    refine detTAt_csym_ns_end hbHit (by csym_run_d tblHitCode) (by csym_eval [goto, hAcc2, ht1_2']; exact fits_mono hfit (by pm_omega))
      (by csym_eval [goto, hAcc2, ht1_2']; ktouch) (fun c3 hq3 hr3 hm3 => ?_) rfl rfl le_rfl
    have hc3 : KE bs.length sf c3 := by
      unfold SpqrCoreOrErr; rw [ite_eq_right hsf_err, congrFun hm3 (hp + 9)]
      exact spqrCore_sameMem hc2' hq3 hm3 (csym_reg_keep hr3 regHp) (csym_reg_keep hr3 regFp) (csym_reg_keep hr3 rW) (csym_reg_keep hr3 rMask)
        ((csym_reg_keep hr3 rEnd).trans hc2'.reg_end) ((csym_reg_keep hr3 rPos).trans hc2'.reg_pos) ((csym_reg_keep hr3 rDepth).trans hc2'.reg_depth)
        (by csym_reg hr3 [goto, hAcc2, ht1_2', hcell0]; simp [encMT, sf, spqrMFail]) ((csym_reg_keep hr3 rAcc).trans hc2'.reg_acc)
        ((csym_reg_keep hr3 rShift).trans hc2'.reg_shift) (hSaved := hc2'.saved_ctx) (hMsg := hc2'.msg_stk) (hGrp := hc2'.grp_stk)
    refine detTAt_reidx (o' := o + 207) (L' := 108) (T' := 21) ?_ (by pm_omega) (by pm_omega) (by pm_omega)
    refine kAt_const_err hb96 hw hc3 (fun c4 hc4 ht2_4 _ => ?_); have hc4' := unpack hc4
    refine spqr_iteF hbSchR (by simp [condHolds, ht2_4, hc4'.reg_mode, encMT, sf, spqrMFail]) (fun hbT => ?_)
      (hL := by simp only [keyTailSchema_length, fusePosChk_length])
    obtain ⟨hbTL, hbTR⟩ := spqr_split (oB := o + 210) (la := 1)
      (show BlockAt p (o + 209) (c1_t3 ++ iteCode (.eq rMode t3) (keyTailOtherIte (o + 211)) keyStartGroup0 (o + 210)) from hbT)
    refine detTAt_reidx (o' := o + 209) (L' := 67) (T' := 18) ?_ rfl rfl le_rfl
    refine kAt_const_err hbTL hw hc4 (fun c5 hc5 ht3_5 _ => ?_); have hc5' := unpack hc5
    exact spqr_iteF hbTR (by simp [condHolds, hc5'.reg_mode, ht3_5, encMT, sf, spqrMFail]) (fun hbO =>
      spqr_iteT hbO (by simp [condHolds, hc5'.reg_mode, hc5'.reg_shift, encMT, sf, spqrMFail]) (fun hbF =>
        detTAt_reidx (hFailSf (o + 252) _ 14 (by simpa only [skipFixedArm_length, Nat.add_assoc] using hbF) hc5 le_rfl)
          (by change o + 211 + 39 + 2 = o + 252; pm_omega) rfl le_rfl))
  · have hgd_pos : 0 < s.grpDepth := by pm_omega
    have hgd_le100 : s.grpDepth ≤ 100 := by have := hinv.depth_le; pm_omega
    have hglen := hinv.grp_len; rcases hstk : s.grpStk with _ | ⟨gTop, _⟩
    · rw [hstk] at hglen; simp at hglen; pm_omega
    obtain ⟨hg1, _⟩ := hinv.grp_tags gTop (by rw [hstk]; exact List.Mem.head _)
    have hexp_pos : 0 < ((gTop <<< 3) ||| 4) := by rw [tag_shl3_or4]; pm_omega
    refine spqr_iteF hbIte (by simp [condHolds, ht2_1, hc1'.reg_acc, encCtx, sf, spqrMFail, hgd0]; pm_omega) (fun hbGrp => ?_)
      (hL := by simp only [groupDispBody_length, schemaDispBody_length])
    obtain ⟨hbGrpL, hbGrpR⟩ := spqr_split (oB := o + 4) (la := 2)
      (show BlockAt p (o + 2) (grpLoadTop ++ iteCode (.eq t1 t2) (groupNotEnd (o + 5)) (endGroupMatch (o + 175)) (o + 4)) from hbGrp)
    have hAcc1 := hc1'.reg_acc; simp only [encCtx, sf, spqrMFail, hgd0, ↓reduceIte] at hAcc1
    have htop1 : c1.data.mem (hp + (152 + s.grpDepth)) = ((gTop <<< 3) ||| 4) := by
      have hg := hc1'.grp_stk s.grpDepth hgd_pos le_rfl; dsimp only [sf, spqrMFail] at hg
      rw [Nat.sub_self, hstk, List.getD_cons_zero] at hg; rwa [show hp + (152 + s.grpDepth) = hp + 152 + s.grpDepth by pm_omega]
    refine detTAt_reidx (o' := o + 2) (L' := 183) (T' := 24) ?_ rfl (groupDispBody_length (o + 2)).symm le_rfl
    refine detTAt_csym_ns 2 hbGrpL (by csym_run_d grpLoadTop) (by csym_eval [goto, hc1'.reg_hp, hAcc1]; exact fits_mono hfit (by pm_omega))
      (by csym_eval [goto, hc1'.reg_hp, hAcc1]; ktouch) (fun c2 hq2 hr2 hm2 => ?_)
    have hc2 := spqrCoreOrErr_sym_ns (c := goto c1 (o + 2)) hc1 hq2 hr2 hm2
    have ht1_2 : c2.data.regs t1 = 0 := (csym_reg_keep hr2 t1).trans ht1_1'
    have ht2_2 : c2.data.regs t2 = ((gTop <<< 3) ||| 4) := by csym_reg hr2 [goto, hc1'.reg_hp, hAcc1, htop1]
    refine spqr_iteF hbGrpR (by simp [condHolds, ht1_2, ht2_2]; pm_omega) (fun hbNE => ?_)
      (hL := by simp only [groupNotEnd_length, endGroupMatch_length])
    obtain ⟨hbNEL, hbNER⟩ := spqr_split (oB := o + 6) (la := 1)
      (show BlockAt p (o + 5) (c7_t2 ++ iteCode (.lt t2 t1) spqrFailCode (grpHi32Check (o + 22)) (o + 6)) from hbNE)
    refine detTAt_reidx (o' := o + 5) (L' := 169) (T' := 20) ?_ rfl (groupNotEnd_length (o + 5)).symm le_rfl
    exact kAt_const_err hbNEL hw hc2 (fun c3 hc3 ht2_3 ht1_3 =>
      spqr_iteF hbNER (by simp [condHolds, ht2_3, ht1_3.trans ht1_2]) (fun hbF =>
        detTAt_reidx (hFailSf (o + 7) _ 14 hbF hc3 le_rfl) rfl rfl (by pm_omega))
        (hL := by simp only [spqrFailCode_length, grpHi32Check_length]))

end KeyDetProofs

end Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseKeyDet
