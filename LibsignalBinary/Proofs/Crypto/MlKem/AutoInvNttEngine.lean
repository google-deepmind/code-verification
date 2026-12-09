/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvUnrolledSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvStageFold -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvSlice -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.AutoMlKemEngine -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvUnrolledSpec -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvStageFold -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvSlice -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoMlKemEngine -- proof-setup: allow-public-import

/-!
# Automated Unrolled `InvNTT` Proof Engine (`AutoInvNttEngine`)

Provides inline CPS multi-segment chaining and `MetaM` automation replacing boilerplate across all
unrolled `InvNTT` proofs:
- `reaches_cps_subslice_inline`: relocation-free CPS sub-atom lift keeping `CodeAtomLoaded bigAtom pl`
  in place without intermediate `midMem*` definitions or per-segment spec lemmas.
- `mlkem_inv_unpack`: unpacks register-preservation predicate, destructs `MachineRegs`/`SimdRegs`,
  and substitutes concrete register bindings.
- `mlkem_gen_dead [...]`: generalizes `pstate`, `fpsr`, and dead GPR/SIMD registers directly on
  `Reaches onExit pc (C ∗ regsOwn rb ∗ MR) post`.
- `simp_inv_auto`: auto-discovers stage equalities (`stage*Vec32`/`barrettVec32`) and `truncate 16`
  hypotheses in context, loads all `fold_s*` / `invMont_k*` / `simdBarrett8h_eq_mla` /
  `bv_*_truncate16` rules, and runs linear topological `let`-folding (`zetaDelta := false`).
- `mlkem_clear_inv_lets`, `mlkem_exit_cps`, `mlkem_inv_seg`: full inline segment execution macro.
- `mlkem_bupd_chain` & `mlkem_bupd_perm`: permutation-aware `|==>` entailment closers.
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.AutoInvNttEngine

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp sepConj Entails Reaches)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoMlKemEngine (bupd_pair)

/-- Apply a `|==>` update to the memory tail `M1 ⊢ |==> M2` while keeping `C ∗ regsOwn rb` fixed
    so continuation `hcont` immediately receives the exact final `rb`. -/
theorem reaches_bupd_body {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C : SepProp} {rb : AtomSep.MachineRegs} {M1 M2 : SepProp} {post : BitVec 64 → SepProp}
    (hupd : M1 ⊢ |==> M2)
    (hcont : Reaches onExit pc (C ∗ AtomSep.regsOwn rb ∗ M2) post) :
    Reaches onExit pc (C ∗ AtomSep.regsOwn rb ∗ M1) post :=
  Reaches.bupd_left
    (bupd_pair (AtomSep.bupd_intro C) (bupd_pair (AtomSep.bupd_intro (AtomSep.regsOwn rb)) hupd))
    hcont

/-- Inline relocation-free CPS sub-atom lift placing `CodeAtomLoaded sub plCode ∗ CodeAtomLoaded bigAtom pl`
    at the front so multi-segment proofs chain directly without intermediate `midMem*` definitions. -/
theorem reaches_cps_subslice_inline
    {onExit : ProcessOutcome → Prop}
    {bigAtom sub : AtomSep.ObjLink.CodeAtom} {pl : LinkPlacement}
    {totalLen idx start len endOff : Nat}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (halen : bigAtom.bytes.length = totalLen)
    (hsub : sub = subAtom idx sub.bytes)
    (hbs : sub.bytes = (bigAtom.bytes.drop start).take len)
    (hlen4 : len % 4 = 0)
    (hstart4 : start % 4 = 0)
    (halign : Nat.max bigAtom.align 4 % 4 = 0)
    (hbnd : start + len ≤ totalLen)
    (hend : start + len = endOff)
    (hrel : bigAtom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true)
    (hcps : ∀ (plCode : LinkPlacement),
      (∀ (Q : SepProp),
        Reaches onExit (pl.atomAddr bigAtom.id + BitVec.ofNat 64 endOff)
          (CodeAtomLoaded bigAtom pl ∗ Q) post →
        Reaches onExit (plCode.atomAddr sub.id + BitVec.ofNat 64 len)
          (CodeAtomLoaded sub plCode ∗ CodeAtomLoaded bigAtom pl ∗ Q) post) →
      Reaches onExit (plCode.atomAddr sub.id + 0#64)
        (CodeAtomLoaded sub plCode ∗ CodeAtomLoaded bigAtom pl ∗ P) post) :
    Reaches onExit (pl.atomAddr bigAtom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded bigAtom pl ∗ P) post := by
  have hsubLoad := codeAtomLoaded_subslice_noRelocs (atom := bigAtom) (pl := pl) (idx := idx)
    (bs := sub.bytes) halen hbs hlen4 hstart4 halign hbnd hrel
  rw [← hsub] at hsubLoad
  have hpre : (CodeAtomLoaded bigAtom pl ∗ P) ⊢
      (CodeAtomLoaded sub (shiftPl pl (pl.atomAddr bigAtom.id + BitVec.ofNat 64 start)) ∗
        CodeAtomLoaded bigAtom pl ∗ P) := by
    conv => lhs; rw [AtomSep.pers_dup_left (CodeAtomLoaded bigAtom pl) P]
    exact AtomSep.sepConj_mono_left _ hsubLoad
  refine Reaches.mono_pre hpre ?_
  have hpc0 : pl.atomAddr bigAtom.id + BitVec.ofNat 64 start =
      (shiftPl pl (pl.atomAddr bigAtom.id + BitVec.ofNat 64 start)).atomAddr sub.id + 0#64 := by
    change _ = (pl.atomAddr bigAtom.id + BitVec.ofNat 64 start) + 0#64
    rw [BitVec.add_zero]
  conv => arg 2; rw [hpc0]
  refine hcps (shiftPl pl (pl.atomAddr bigAtom.id + BitVec.ofNat 64 start)) (fun Q hQ => ?_)
  have hpc1 : (shiftPl pl (pl.atomAddr bigAtom.id + BitVec.ofNat 64 start)).atomAddr sub.id +
      BitVec.ofNat 64 len = pl.atomAddr bigAtom.id + BitVec.ofNat 64 endOff := by
    change (pl.atomAddr bigAtom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 len = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hend]
  rw [hpc1]
  exact Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) hQ

section InvMeta

open Lean Meta Elab Tactic
open AtomSep (SepProp sepConj Entails Reaches regsOwn MachineRegs SimdRegs ptsToU128 ptsToUninit)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (simdBarrett8h_eq_mla)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvUnrolledSpec (
  stage8Vec32 stage16Vec32 stage32Vec32 stage64Vec32 stage128Vec32 barrettVec32
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvSlice (ensureCodeAndRegsFront)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoMlKemEngine (
  bv_movw_truncate16 bv_ofNat64_truncate16 u128_to_uninit bupd_pair
)

private meta def isBv64Or128 (ty : Expr) : Bool :=
  let c := ty.cleanupAnnotations
  if c.isAppOfArity ``BitVec 1 then
    match (c.getArg! 0).nat? with
    | some 64 | some 128 => true
    | _ => false
  else
    false

private meta def gprNames : Array Name :=
  #[`x0, `x1, `x2, `x3, `x4, `x5, `x6, `x7, `x8, `x9, `x10, `x11, `x12, `x13, `x14, `x15,
    `x16, `x17, `x18, `x19, `x20, `x21, `x22, `x23, `x24, `x25, `x26, `x27, `x28, `x29, `x30, `sp]

private meta def vregNames : Array Name :=
  #[`v0, `v1, `v2, `v3, `v4, `v5, `v6, `v7, `v8, `v9, `v10, `v11, `v12, `v13, `v14, `v15,
    `v16, `v17, `v18, `v19, `v20, `v21, `v22, `v23, `v24, `v25, `v26, `v27, `v28, `v29, `v30, `v31]

private meta def pad2 (i : Nat) : String :=
  if i < 10 then s!"0{i}" else s!"{i}"

private meta partial def splitAnds (g : MVarId) (fid : FVarId) : MetaM MVarId := do
  let ty ← g.withContext (instantiateMVars (← fid.getType))
  if ty.cleanupAnnotations.isAppOfArity ``And 2 then
    let sub ← g.cases fid
    if h : sub.size = 1 then
      let s := sub[0]
      let mut gCur := s.mvarId
      for f in s.fields do
        if f.isFVar then
          gCur ← splitAnds gCur f.fvarId!
      return gCur
    else return g
  else
    return g

/-- Destruct `rb` and `rb.simd`, simplify projections, and substitute equalities on destructed fields. -/
private meta def destructAndSubstRb (gStart : MVarId) (rbName : Name) : MetaM MVarId := do
  let rbFVar ← gStart.withContext do
    let some d := (← getLCtx).findFromUserName? rbName
      | throwError "mlkem_inv_unpack: `{rbName}` not found"
    pure d.fvarId
  let subs1 ← gStart.cases rbFVar
  let some s1 := subs1[0]? | throwError "mlkem_inv_unpack: unexpected cases on MachineRegs"
  let mut regFVars : Std.HashSet FVarId := {}
  let mut simdFVar? : Option FVarId := none
  for i in [0 : s1.fields.size] do
    let f := s1.fields[i]!
    if f.isFVar then
      if i == s1.fields.size - 1 then
        simdFVar? := some f.fvarId!
      else
        regFVars := regFVars.insert f.fvarId!
  let some simdFVar := simdFVar? | throwError "mlkem_inv_unpack: simd field not found"
  let subs2 ← s1.mvarId.cases simdFVar
  let some s2 := subs2[0]? | throwError "mlkem_inv_unpack: unexpected cases on SimdRegs"
  for f in s2.fields do
    if f.isFVar then regFVars := regFVars.insert f.fvarId!
  let mut gCur := s2.mvarId
  let dsimpCfg : Simp.Config := {
    beta := true, zeta := false, iota := true, proj := true, decide := false
  }
  let ctx ← gCur.withContext do Simp.mkContext dsimpCfg #[] {}
  let eqDecls ← gCur.withContext do
    let mut acc : Array FVarId := #[]
    for d in (← getLCtx) do
      if !d.isImplementationDetail && !d.isLet then
        let ty ← instantiateMVars d.type
        if ty.cleanupAnnotations.isAppOfArity ``Eq 3 then
          acc := acc.push d.fvarId
    pure acc
  gCur ← gCur.withContext do
    let mut g := gCur
    for fid in eqDecls do
      g ← g.withContext do
        if let some d := (← getLCtx).find? fid then
          let (ty', _) ← dsimp d.type ctx
          g.replaceLocalDeclDefEq fid ty'
        else pure g
    let (tgt', _) ← dsimp (← g.getType) ctx
    g.replaceTargetDefEq tgt'
  let mut changed := true
  while changed do
    changed := false
    let cand? ← gCur.withContext do
      for d in (← getLCtx) do
        if !d.isImplementationDetail && !d.isLet then
          let ty ← instantiateMVars d.type
          let tc := ty.cleanupAnnotations
          if tc.isAppOfArity ``Eq 3 then
            let lhs := (tc.getArg! 1).cleanupAnnotations
            let rhs := (tc.getArg! 2).cleanupAnnotations
            if lhs.isFVar && regFVars.contains lhs.fvarId! && !rhs.containsFVar lhs.fvarId! then
              return some (d.fvarId, false)
            if rhs.isFVar && regFVars.contains rhs.fvarId! && !lhs.containsFVar rhs.fvarId! then
              return some (d.fvarId, true)
      return none
    if let some (eqFid, symm) := cand? then
      let (_, gNext) ← Lean.Meta.substCore gCur eqFid (symm := symm)
      gCur := gNext
      changed := true
  return gCur

/-- Destruct `rb` and `rb.simd` and substitute concrete register equalities (without `hpres`). -/
elab "mlkem_inv_unpack_rb" ppSpace rbId:ident : tactic => do
  let gCur ← destructAndSubstRb (← getMainGoal) rbId.getId
  replaceMainGoal [gCur]

/-- Unpack `hpres`, destruct `rb` and its `SimdRegs`, simplify projections, and substitute all
    equalities whose LHS is one of the destructed `rb`/`simd` field variables. -/
elab "mlkem_inv_unpack" ppSpace rbId:ident ppSpace hpresId:ident : tactic => do
  let g0 ← getMainGoal
  let hpresFVar ← g0.withContext do
    let some d := (← getLCtx).findFromUserName? hpresId.getId
      | throwError "mlkem_inv_unpack: hypothesis `{hpresId}` not found"
    pure d.fvarId
  let gUnf ← g0.withContext do
    let ty ← instantiateMVars (← hpresFVar.getType)
    let ty' ← match ← unfoldDefinition? ty.cleanupAnnotations with
      | some u => pure u
      | none => pure ty
    g0.replaceLocalDeclDefEq hpresFVar ty'
  let gSplit ← splitAnds gUnf hpresFVar
  let gCur ← destructAndSubstRb gSplit rbId.getId
  replaceMainGoal [gCur]

/-- Generalize `pstate`, `fpsr`, and listed dead registers (`x0..x30`, `sp`, `v0..v31`, or `allV`)
    directly inside `Reaches onExit pc (C ∗ regsOwn rb ∗ MR) post`. -/
elab "mlkem_gen_dead" "[" regs:ident,* "]" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let mut deadGpr : Std.HashSet Nat := {}
    let mut deadVreg : Std.HashSet Nat := {}
    for id in regs.getElems do
      let nm := id.getId
      if nm == `allV then
        for i in [0 : 32] do deadVreg := deadVreg.insert i
      else if let some idx := gprNames.idxOf? nm then
        deadGpr := deadGpr.insert idx
      else if let some idx := vregNames.idxOf? nm then
        deadVreg := deadVreg.insert idx
      else
        throwError "mlkem_gen_dead: unknown register `{nm}`"
    let tgt ← instantiateMVars (← g.getType)
    let tc := tgt.cleanupAnnotations
    unless tc.isAppOfArity ``Reaches 4 do
      throwError "mlkem_gen_dead: goal is not `Reaches`"
    let onExit := tc.getArg! 0
    let pc := tc.getArg! 1
    let pre := (tc.getArg! 2).cleanupAnnotations
    let post := tc.getArg! 3
    unless pre.isAppOfArity ``sepConj 2 do
      throwError "mlkem_gen_dead: precondition is not `C ∗ regsOwn rb ∗ MR`"
    let cExpr := pre.getArg! 0
    let rest := (pre.getArg! 1).cleanupAnnotations
    unless rest.isAppOfArity ``sepConj 2 do
      throwError "mlkem_gen_dead: precondition tail is not `regsOwn rb ∗ MR`"
    let regApp := (rest.getArg! 0).cleanupAnnotations
    let mrExpr := rest.getArg! 1
    unless regApp.isAppOfArity ``regsOwn 1 do
      throwError "mlkem_gen_dead: expected `regsOwn rb`"
    let rbExpr := (← whnf (regApp.getArg! 0)).cleanupAnnotations
    unless rbExpr.isAppOfArity ``MachineRegs.mk 35 do
      throwError "mlkem_gen_dead: expected `MachineRegs.mk`"
    let f35 := rbExpr.getAppArgs
    let simdExpr := (← whnf f35[34]!).cleanupAnnotations
    unless simdExpr.isAppOfArity ``SimdRegs.mk 32 do
      throwError "mlkem_gen_dead: expected `SimdRegs.mk`"
    let sv32 := simdExpr.getAppArgs
    let bv64Ty := mkApp (mkConst ``BitVec) (mkNatLit 64)
    let bv128Ty := mkApp (mkConst ``BitVec) (mkNatLit 128)
    let mut binders : Array (Name × Expr × Expr) := #[
      (`_dpst, mkConst ``Arm64.PState, f35[32]!),
      (`_dfpsr, mkApp (mkConst ``BitVec) (mkNatLit 32), f35[33]!)
    ]
    let mut gprBIdx : Std.HashMap Nat Nat := {}
    let mut vregBIdx : Std.HashMap Nat Nat := {}
    for i in [0 : 32] do
      if deadGpr.contains i then
        gprBIdx := gprBIdx.insert i binders.size
        binders := binders.push (Name.mkSimple s!"_dx{i}", bv64Ty, f35[i]!)
    for i in [0 : 32] do
      if deadVreg.contains i then
        vregBIdx := vregBIdx.insert i binders.size
        binders := binders.push (Name.mkSimple s!"_dv{i}", bv128Ty, sv32[i]!)
    let total := binders.size
    let bvarFor (idx : Nat) : Expr := mkBVar (total - 1 - idx)
    let mut newGprs := f35.extract 0 32
    for (i, bIdx) in gprBIdx.toList do
      newGprs := newGprs.set! i (bvarFor bIdx)
    let mut newVs := sv32
    for (i, bIdx) in vregBIdx.toList do
      newVs := newVs.set! i (bvarFor bIdx)
    let newSimd := mkAppN (mkConst ``SimdRegs.mk) newVs
    let newRb := mkAppN (mkConst ``MachineRegs.mk)
      (newGprs ++ #[bvarFor 0, bvarFor 1, newSimd])
    let newPre := mkApp2 (mkConst ``sepConj) cExpr
      (mkApp2 (mkConst ``sepConj) (mkApp (mkConst ``regsOwn) newRb) mrExpr)
    let body := mkApp4 (mkConst ``Reaches) onExit pc newPre post
    let mut forallTy := body
    let mut k := total
    while k > 0 do
      k := k - 1
      let (nm, ty, _) := binders[k]!
      forallTy := mkForall nm .default ty forallTy
    let mvar ← mkFreshExprSyntheticOpaqueMVar forallTy (← g.getTag)
    let origVals := binders.map (·.2.2)
    g.assign (mkAppN mvar origVals)
    let (_, gIntro) ← mvar.mvarId!.introNP total
    replaceMainGoal [gIntro]

/-- Automatic stage-folding linear `let`-simplifier for unrolled Kyber-1024 `InvNTT` segments.
    Discovers all `stage*Vec32` / `barrettVec32` and `BitVec.truncate 16 _ = _` hypotheses in
    context and folds DAG lets topologically (`zetaDelta := false`). -/
elab "simp_inv_auto" : tactic =>
  withMainContext do
    let mut curGoal ← getMainGoal
    let cfg : Simp.Config := {
      zetaDelta := false
      proj := true
      iota := true
      beta := true
      zeta := true
      decide := false
    }
    let simprocs ← Simp.getSimprocs
    let mut thms : SimpTheorems := {}
    let mut ruleIdx : Nat := 0
    let addRule (thms : SimpTheorems) (idx : Nat) (prf : Expr) : MetaM (SimpTheorems × Nat) := do
      let thms' ← thms.add (.other (Name.num `_inv_auto idx)) #[] prf
      pure (thms', idx + 1)
    for nm in #[``bv_movw_truncate16, ``bv_ofNat64_truncate16, ``simdBarrett8h_eq_mla] do
      let (t', i') ← addRule thms ruleIdx (mkConst nm)
      thms := t'; ruleIdx := i'
    for k in [1 : 32] do
      let nm := Name.mkStr
        `LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvUnrolledSpec s!"invMont_k{pad2 k}"
      let (t', i') ← addRule thms ruleIdx (mkConst nm)
      thms := t'; ruleIdx := i'
    let stageMap : Array (Name × String) := #[
      (``stage8Vec32, "fold_s1_"),
      (``stage16Vec32, "fold_s2_"),
      (``stage32Vec32, "fold_s3_"),
      (``stage64Vec32, "fold_s4_"),
      (``stage128Vec32, "fold_s5_"),
      (``barrettVec32, "fold_s6_")
    ]
    for decl in (← getLCtx) do
      if !decl.isImplementationDetail && !decl.isLet then
        let ty := (← instantiateMVars decl.type).cleanupAnnotations
        if ty.isAppOfArity ``Eq 3 then
          let lhs := (ty.getArg! 1).cleanupAnnotations
          for (fnNm, pfx) in stageMap do
            if lhs.isAppOfArity fnNm 1 then
              for j in [0 : 32] do
                let foldNm := Name.mkStr
                  `LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvStageFold s!"{pfx}{pad2 j}"
                let prf ← mkAppM foldNm #[decl.toExpr]
                let (t', i') ← addRule thms ruleIdx prf
                thms := t'; ruleIdx := i'
          -- Also auto-discover `BitVec.truncate 16 _ = _` / `BitVec.setWidth 16 _ = _` hypotheses
          if lhs.isAppOfArity ``BitVec.truncate 3 || lhs.isAppOfArity ``BitVec.setWidth 3 then
            let (t', i') ← addRule thms ruleIdx decl.toExpr
            thms := t'; ruleIdx := i'
    let mut letDecls : Array (FVarId × Nat × Expr) := #[]
    for decl in (← getLCtx) do
      if decl.isLet then
        let ty ← instantiateMVars decl.type
        if isBv64Or128 ty then
          if let some val := decl.value? then
            letDecls := letDecls.push (decl.fvarId, decl.index, ← instantiateMVars val)
    let targetExpr ← instantiateMVars (← curGoal.getType)
    let mut liveSt := Lean.collectFVars {} targetExpr
    let mut iRev := letDecls.size
    while iRev > 0 do
      iRev := iRev - 1
      let (fid, _, val) := letDecls[iRev]!
      if liveSt.fvarSet.contains fid then
        liveSt := Lean.collectFVars liveSt val
    for (letFid, idx, val) in letDecls do
      if liveSt.fvarSet.contains letFid then
        let (gNext, thmsNext) ← curGoal.withContext do
          let ctx ← Simp.mkContext cfg #[thms] {}
          let (res, _) ← Lean.Meta.simp val ctx #[simprocs]
          if res.expr.containsFVar letFid then
            Pure.pure (curGoal, thms)
          else
            let prfVal ← match res.proof? with
              | some p => Pure.pure p
              | none => mkEqRefl val
            let eqTy ← mkEq (.fvar letFid) res.expr
            let prfTyped ← mkExpectedTypeHint prfVal eqTy
            let g1 ← curGoal.assert (Name.num `_hlet idx) eqTy prfTyped
            let (hFid, g2) ← g1.intro1P
            let thms' ← g2.withContext do
              thms.add (.fvar hFid) #[] (.fvar hFid)
            Pure.pure (g2, thms')
        curGoal := gNext
        thms := thmsNext
    curGoal.withContext do
      let ctxFinal ← Simp.mkContext cfg #[thms] {}
      let (res?, _) ← simpGoal curGoal ctxFinal #[simprocs]
        (simplifyTarget := true) (fvarIdsToSimp := #[])
      match res? with
      | none => replaceMainGoal []
      | some (_, gFinal) => replaceMainGoal [gFinal]

/-- Clear dead `_hlet_*` equalities and dead `BitVec 64/128` `let` bindings after `simp_inv_auto`
    so inline multi-segment proofs keep `O(1)` local context size. -/
elab "mlkem_clear_inv_lets" : tactic => do
  let mut g ← getMainGoal
  let cands ← g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    let live := (Lean.collectFVars {} tgt).fvarSet
    let mut acc : Array FVarId := #[]
    for d in (← getLCtx) do
      if !d.isImplementationDetail && !live.contains d.fvarId then
        let isHlet := match d.userName with
          | .num `_hlet _ => true
          | _ => false
        if isHlet || (d.isLet && isBv64Or128 (← instantiateMVars d.type)) then
          acc := acc.push d.fvarId
    pure acc
  let mut i := cands.size
  while i > 0 do
    i := i - 1
    try
      g ← g.clear cands[i]!
    catch _ => pure ()
  replaceMainGoal [g]

/-- Exit a `reaches_cps_subslice_inline` sub-atom segment by rearranging
    `CodeAtomLoaded sub plCode ∗ CodeAtomLoaded bigAtom pl ∗ Q` and applying `hback`. -/
elab "mlkem_exit_cps" ppSpace hbackId:ident ppSpace plSegId:ident : tactic => do
  let g0 ← getMainGoal
  let (gNext, hbackFid, plSegFid) ← g0.withContext do
    let some hbackDecl := (← getLCtx).findFromUserName? hbackId.getId
      | throwError "mlkem_exit_cps: `{hbackId}` not found"
    let some plSegDecl := (← getLCtx).findFromUserName? plSegId.getId
      | throwError "mlkem_exit_cps: `{plSegId}` not found"
    let hbackTy ← instantiateMVars hbackDecl.type
    -- hbackTy : ∀ (Q : SepProp), Reaches onExit pcBig (bigCtx ∗ Q) post → Reaches onExit pcEnd (subCtx ∗ bigCtx ∗ Q) post
    let .forallE _ _ body1 _ := hbackTy
      | throwError "mlkem_exit_cps: unexpected hback type"
    let .forallE _ hQTy retTy _ := body1
      | throwError "mlkem_exit_cps: unexpected hback inner type"
    let hQTyC := hQTy.cleanupAnnotations
    let retTyC := retTy.cleanupAnnotations
    let pcBig := hQTyC.getArg! 1
    let bigCtx := (hQTyC.getArg! 2).cleanupAnnotations.getArg! 0
    let subCtx := (retTyC.getArg! 2).cleanupAnnotations.getArg! 0
    let tgt ← instantiateMVars (← g0.getType)
    let tc := tgt.cleanupAnnotations
    unless tc.isAppOfArity ``Reaches 4 do
      throwError "mlkem_exit_cps: goal is not `Reaches`"
    let onExit := tc.getArg! 0
    let pc := tc.getArg! 1
    let P := tc.getArg! 2
    let post := tc.getArg! 3
    let flat ← AtomSep.flattenSepConj P
    let mut subIdx? : Option Nat := none
    let mut bigIdx? : Option Nat := none
    for i in [0 : flat.atoms.size] do
      let a := flat.atoms[i]!
      if subIdx?.isNone then
        if ← isDefEq a subCtx then subIdx? := some i; continue
      if bigIdx?.isNone then
        if ← isDefEq a bigCtx then bigIdx? := some i; continue
    let some iSub := subIdx? | throwError "mlkem_exit_cps: sub-atom context not found in goal"
    let some iBig := bigIdx? | throwError "mlkem_exit_cps: big-atom context not found in goal"
    let (gArr, frameExpr) ← AtomSep.SymExecImpl.rearrangeReachesGoal g0 onExit pc pc none P post
      #[subCtx, bigCtx] flat.atoms #[iSub, iBig]
    let nextPre := mkApp2 (mkConst ``sepConj) bigCtx frameExpr
    let mNext ← mkFreshExprSyntheticOpaqueMVar
      (mkApp4 (mkConst ``Reaches) onExit pcBig nextPre post) (← g0.getTag)
    gArr.assign (mkApp2 hbackDecl.toExpr frameExpr mNext)
    let gFront ← ensureCodeAndRegsFront mNext.mvarId!
    pure (gFront, hbackDecl.fvarId, plSegDecl.fvarId)
  let mut gClean := gNext
  try gClean ← gClean.clear hbackFid catch _ => pure ()
  try gClean ← gClean.clear plSegFid catch _ => pure ()
  replaceMainGoal [gClean]

/-- Execute one relocation-free unrolled `InvNTT` sub-atom segment completely inline:
    lift sub-atom -> `sym_inv_seg` -> `mlkem_gen_dead` -> `simp_inv_auto` ->
    `mlkem_clear_inv_lets` -> return to parent atom. -/
elab "mlkem_inv_seg" ppSpace halenId:ident ppSpace subId:ident
    ppSpace subLenId:ident ppSpace subNorelId:ident ppSpace subAlignId:ident
    ppSpace startStx:num ppSpace lenStx:num ppSpace endStx:num
    ppSpace "[" regs:ident,* "]" : tactic => do
  let plSeg := mkIdent `_plSeg
  let hbackSeg := mkIdent `_hbackSeg
  evalTactic (← `(tactic| (
    refine reaches_cps_subslice_inline $halenId:ident (sub := $subId:ident)
      (start := $startStx:num) (len := $lenStx:num) (endOff := $endStx:num)
      rfl (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (fun $plSeg $hbackSeg => ?_)
    sym_inv_seg $subId:ident $subLenId:ident $subNorelId:ident $subAlignId:ident to $lenStx:num
    mlkem_gen_dead [$regs,*]
    simp_inv_auto
    mlkem_clear_inv_lets
    mlkem_exit_cps $hbackSeg $plSeg
  )))

private meta partial def evalBv64Lit? (e : Expr) : Option Nat :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``OfNat.ofNat 3 then
    (c.getArg! 1).nat?.map (· % (2 ^ 64))
  else if c.isAppOfArity ``BitVec.ofNat 2 then
    (c.getArg! 1).nat?.map (· % (2 ^ 64))
  else if c.isAppOfArity ``HAdd.hAdd 6 then
    match evalBv64Lit? (c.getArg! 4), evalBv64Lit? (c.getArg! 5) with
    | some a, some b => some ((a + b) % (2 ^ 64))
    | _, _ => none
  else none

private meta partial def splitBaseOff? (e : Expr) : Expr × Nat :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``HAdd.hAdd 6 then
    match evalBv64Lit? (c.getArg! 5) with
    | some off =>
      let (b, o0) := splitBaseOff? (c.getArg! 4)
      (b, (o0 + off) % (2 ^ 64))
    | none => (c, 0)
  else if c.isAppOfArity ``Add.add 4 then
    match evalBv64Lit? (c.getArg! 3) with
    | some off =>
      let (b, o0) := splitBaseOff? (c.getArg! 2)
      (b, (o0 + off) % (2 ^ 64))
    | none => (c, 0)
  else
    (c, 0)

private meta def fastAddrEq (a b : Expr) : MetaM Bool := do
  if a == b then return true
  let (ba, oa) := splitBaseOff? a
  let (bb, ob) := splitBaseOff? b
  if ba == bb then
    return oa == ob
  isDefEq a b

private meta def extractPts128? (e : Expr) : Option (Expr × Expr × Expr) :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``ptsToU128 3 then
    some (c.getArg! 0, c.getArg! 1, c.getArg! 2)
  else if c.isAppOfArity ``AtomSep.ptsTo 3 then
    let bs := (c.getArg! 2).cleanupAnnotations
    if bs.isAppOfArity ``Arm64.leBytes128 1 then
      some (c.getArg! 0, c.getArg! 1, bs.getArg! 0)
    else none
  else none

private meta def bupdAtomEq (p q : Expr) : MetaM Bool := do
  if p == q then return true
  let pc := p.cleanupAnnotations
  let qc := q.cleanupAnnotations
  if pc == qc then return true
  if let (some (a1, d1, v1), some (a2, d2, v2)) := (extractPts128? pc, extractPts128? qc) then
    if !(← fastAddrEq a1 a2) then return false
    if !(d1 == d2) then
      if !(← isDefEq d1 d2) then return false
    if v1 == v2 then return true
    return ← isDefEq v1 v2
  if pc.getAppFn != qc.getAppFn then return false
  if pc.isAppOfArity ``ptsToUninit 2 && qc.isAppOfArity ``ptsToUninit 2 then
    if !(← fastAddrEq (pc.getArg! 0) (qc.getArg! 0)) then return false
    if pc.getArg! 1 == qc.getArg! 1 then return true
    isDefEq (pc.getArg! 1) (qc.getArg! 1)
  else if pc.isAppOfArity ``AtomSep.ptsTo 3 && qc.isAppOfArity ``AtomSep.ptsTo 3 then
    if !(← fastAddrEq (pc.getArg! 0) (qc.getArg! 0)) then return false
    if !(pc.getArg! 1 == qc.getArg! 1) then
      if !(← isDefEq (pc.getArg! 1) (qc.getArg! 1)) then return false
    if pc.getArg! 2 == qc.getArg! 2 then return true
    isDefEq (pc.getArg! 2) (qc.getArg! 2)
  else
    isDefEq pc qc

private meta partial def proveBupdChain (lhs rhs : Expr) : MetaM Expr := do
  let lc := lhs.cleanupAnnotations
  let rc := rhs.cleanupAnnotations
  if lc.isAppOfArity ``sepConj 2 && rc.isAppOfArity ``sepConj 2 then
    let l1 := lc.getArg! 0; let l2 := lc.getArg! 1
    let r1 := rc.getArg! 0; let r2 := rc.getArg! 1
    let p1 ← proveBupdChain l1 r1
    let p2 ← proveBupdChain l2 r2
    return mkApp6 (mkConst ``bupd_pair) l1 r1 l2 r2 p1 p2
  else if lc == rc then
    return mkApp (mkConst ``AtomSep.bupd_intro) lc
  else if rc.isAppOfArity ``ptsToUninit 2 then
    match extractPts128? lc with
    | some (a, _, v) => return mkApp2 (mkConst ``u128_to_uninit) a v
    | none =>
      if ← bupdAtomEq lc rc then return mkApp (mkConst ``AtomSep.bupd_intro) lc
      else throwError "mlkem_bupd_chain: cannot match {lc} ⊢ |==> {rc}"
  else if ← bupdAtomEq lc rc then
    return mkApp (mkConst ``AtomSep.bupd_intro) lc
  else
    throwError "mlkem_bupd_chain: cannot match {lc} ⊢ |==> {rc}"

/-- Close `P1 ∗ ... ∗ Pn ⊢ |==> Q1 ∗ ... ∗ Qn` where each leaf is either identical or
    `ptsToU128 a .full v ⊢ |==> ptsToUninit a 16`. -/
elab "mlkem_bupd_chain" : tactic => do
  let g ← getMainGoal
  g.withContext <| AtomSep.SepTacImpl.withSepRecDepth do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    unless tgt.isAppOfArity ``Entails 2 do
      throwError "mlkem_bupd_chain: expected `P ⊢ |==> Q`"
    let lhs := tgt.getArg! 0
    let bupdApp := (tgt.getArg! 1).cleanupAnnotations
    unless bupdApp.isAppOfArity ``AtomSep.bupd 1 do
      throwError "mlkem_bupd_chain: RHS is not `|==> Q`"
    let rhs := bupdApp.getArg! 0
    let prf ← proveBupdChain lhs rhs
    g.assign prf
  replaceMainGoal []

/-- Permutation-aware `|==>` entailment closer: matches every atom in `Q` to an atom in `P`
    (either definitionally equal or `ptsToU128 a .full v ⊢ |==> ptsToUninit a 16`), proves the
    permutations via `SepTacImpl.proveSepPermEq`, and closes with `proveBupdChain`. -/
elab "mlkem_bupd_perm" : tactic => do
  let g ← getMainGoal
  g.withContext <| AtomSep.SepTacImpl.withSepRecDepth do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    unless tgt.isAppOfArity ``Entails 2 do
      throwError "mlkem_bupd_perm: expected `P ⊢ |==> Q`"
    let lhs := tgt.getArg! 0
    let bupdApp := (tgt.getArg! 1).cleanupAnnotations
    unless bupdApp.isAppOfArity ``AtomSep.bupd 1 do
      throwError "mlkem_bupd_perm: RHS is not `|==> Q`"
    let rhs := bupdApp.getArg! 0
    let flatP ← AtomSep.flattenSepConj lhs
    let flatQ ← AtomSep.flattenSepConj rhs
    unless flatP.atoms.size == flatQ.atoms.size do
      throwError "mlkem_bupd_perm: atom count mismatch ({flatP.atoms.size} vs {flatQ.atoms.size})"
    let mut used : Array Bool := Array.replicate flatP.atoms.size false
    let mut matchedP : Array Expr := Array.mkEmpty flatQ.atoms.size
    for q in flatQ.atoms do
      let mut found? : Option Nat := none
      -- Pass 0: O(1) syntactic equality
      for i in [0 : flatP.atoms.size] do
        if !used[i]! && flatP.atoms[i]! == q then
          found? := some i; break
      -- Pass 1: structured defeq match (never unfolds `ptsToU128`/`ptsToUninit`/`ptsTo`)
      if found?.isNone then
        for i in [0 : flatP.atoms.size] do
          if !used[i]! then
            if ← bupdAtomEq flatP.atoms[i]! q then
              found? := some i; break
      -- Pass 2: `ptsToU128 a .full v` or `ptsTo a .full (leBytes128 v)` matching `ptsToUninit a 16`
      if found?.isNone then
        let qc := q.cleanupAnnotations
        if qc.isAppOfArity ``ptsToUninit 2 then
          let qa := qc.getArg! 0
          for i in [0 : flatP.atoms.size] do
            if !used[i]! then
              if let some (pa, _, _) := extractPts128? flatP.atoms[i]! then
                if ← fastAddrEq pa qa then
                  found? := some i; break
      let some idx := found?
        | do
          let rem := (List.range flatP.atoms.size).filter (fun i => !used[i]!) |>.map (fun i => flatP.atoms[i]!)
          throwError "mlkem_bupd_perm: could not match target atom `{q}` among remaining: {rem}"
      used := used.set! idx true
      matchedP := matchedP.push flatP.atoms[idx]!
    let (pReord, _) := AtomSep.unflattenSepBig matchedP
    let (qReord, _) := AtomSep.unflattenSepBig flatQ.atoms
    let some hP ← AtomSep.SepTacImpl.proveSepPermEq lhs pReord
      | throwError "mlkem_bupd_perm: failed proving LHS permutation"
    let some hQ ← AtomSep.SepTacImpl.proveSepPermEq qReord rhs
      | throwError "mlkem_bupd_perm: failed proving RHS permutation"
    let hBupd ← proveBupdChain pReord qReord
    let hEntP := mkApp3 (mkConst ``AtomSep.Entails.of_eq) lhs pReord hP
    let hEntQ := mkApp3 (mkConst ``AtomSep.bupd_mono) qReord rhs
      (mkApp3 (mkConst ``AtomSep.Entails.of_eq) qReord rhs hQ)
    let bQ := mkApp (mkConst ``AtomSep.bupd) qReord
    let bR := mkApp (mkConst ``AtomSep.bupd) rhs
    let hTail := mkApp5 (mkConst ``AtomSep.Entails.trans) pReord bQ bR hBupd hEntQ
    let prf := mkApp5 (mkConst ``AtomSep.Entails.trans) lhs pReord bR hEntP hTail
    g.assign prf
  replaceMainGoal []

end InvMeta

end LibsignalBinary.Proofs.Crypto.MlKem.AutoInvNttEngine
